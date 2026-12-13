"""Separate exact-arithmetic replication of the archived two-benchmark plan.

Use python -B TQM/validation/replicate.py [--rows]
The optional output lists each test case in hash order with a one-based source
row and zero-based reference, centroid and plurality predictions.
No fitting libraries, study software or study result files are read.
"""
from collections import Counter
from decimal import Decimal
from hashlib import sha256
from fractions import Fraction
from math import comb, lcm
from pathlib import Path
from zipfile import ZipFile
import argparse
import json

HERE = Path(__file__).resolve().parent
ARCHIVES = HERE.parents[1] / "output" / "tqm"
EXPECTED = {
    "steel": "cb8eb9859198b63f053e443513036b401746fa517ef58bd17c846c6741c93919",
    "digits": "0d7b054fea010270e9b3f06411c654c5e59547732ad626381980baffe0a23fb0",
    "draws.json": "d3adaefddb09981ad87f41847603753947246ff88dada2aff7f9837c41659fe3",
    "protocol.md": "082b5b1b1e5de32458713cd1652bf99dd0c5d06d4a15c56facbe4ded9d0edec6",
}


def require(valid, message):
    if not valid:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def load(dataset):
    path = ARCHIVES / ("uci-" + dataset + ".zip")
    require(digest(path.read_bytes()) == EXPECTED[dataset], dataset+" archive digest")
    with ZipFile(path) as z:
        if dataset == "steel":
            cases = []
            for i, line in enumerate(z.read("Faults.NNA").decode("ascii").splitlines(), 1):
                cols = line.split("\t")
                require(len(cols) == 34, f"steel columns {i}")
                labels = tuple(map(int, cols[-7:]))
                require(set(labels) == {0,1} and sum(labels) == 1, f"steel label {i}")
                features = [Decimal(v)*10000 for v in cols[:27]]
                require(all(x.is_finite() and int(x) == x for x in features), f"steel data {i}")
                cases.append((i, tuple(map(int, features)), labels.index(1)))
            require(len(cases) == 1941, "steel count")
            train = None
        else:
            def read_digits(member):
                entries = []
                for i, line in enumerate(z.read(member).splitlines(), 1):
                    fields = list(map(int, line.split(b",")))
                    require(len(fields) == 65 and fields[-1] in range(10) and
                            all(v in range(17) for v in fields[:-1]), f"digits {member} {i}")
                    entries.append((i, tuple(fields[:-1]), fields[-1]))
                return entries
            train, cases = read_digits("optdigits.tra"), read_digits("optdigits.tes")
            require((len(train), len(cases)) == (3823,1797), "digits counts")
    print("source feature duplicates", duplicate_count((train or []) + cases))
    ranked = sorted(cases, key=lambda r: digest(f"{dataset}/{r[0]}".encode("ascii")))
    test = ranked[:400]
    if train is None:
        train = sorted(ranked[400:])
    print("train count",len(train),"test count",len(test))
    print("within train/test extra copies",duplicate_count(train),duplicate_count(test))
    train_vectors = {x for _,x,_ in train}
    print("test vectors seen in training",sum(x in train_vectors for _,x,_ in test))
    return train, test


def duplicate_count(records):
    return len(records) - len({x for _,x,_ in records})


def classify(dataset, train, test):
    n = len(train)
    columns = list(zip(*(x for _,x,_ in train)))
    if dataset == "steel":
        # In a nonconstant column the population variance is V/n^2 in
        # scaled integer coordinates. Centering cancels in each difference.
        # For a constant feature the protocol uses raw scale one.
        v = [n*sum(x*x for x in col)-sum(col)**2 for col in columns]
        print("constant steel columns",v.count(0))
        v = [a or (10000*n)**2 for a in v]
        denominator = lcm(*v)
        weights = [denominator//a for a in v]
    else:
        weights = [1]*len(columns)
    classes = list(range(7 if dataset == "steel" else 10))
    centers = []
    for label in classes:
        group = [x for _,x,y in train if y == label]
        require(group, "missing training category")
        centers.append((len(group),list(map(sum, zip(*group)))))
    mult = lcm(*(size**2 for size, _ in centers))
    center_ties = distance_ties = vote_ties = 0
    for idx, x, y in test:
        distances = [(mult//size**2)*sum(w*(size*a-b)**2 for a,b,w in zip(x,totals,weights))
                     for size,totals in centers]
        pred0 = distances.index(min(distances))
        center_ties += distances.count(min(distances)) > 1
        if dataset == "digits":
            ranked = sorted((sum((a-b)**2 for a,b in zip(x,z)), row, tag)
                            for row,z,tag in train)
        else:
            ranked = sorted((sum(w*(a-b)**2 for a,b,w in zip(x,z,weights)), row, tag)
                            for row,z,tag in train)
        distance_ties += ranked[4][0] == ranked[5][0]
        votes = Counter(tag for _,_,tag in ranked[:5])
        vote_ties += sum(v == max(votes.values()) for v in votes.values()) > 1
        pred1 = min(votes, key=lambda tag: (-votes[tag], tag))
        yield idx, y, pred0, pred1
    print("ties at centroid minimum, 5th/6th distance, vote maximum",
          center_ties, distance_ties, vote_ties)


def screen(c, t):
    return max(0,4*c-5*t)**2 >= 52*(c+t)+90


def assignment_counts(x, y, z):
    """Exact binomial weights. Apply both screens directly at each count pair."""
    scores = [[0]*(y+z+1) for _ in range(x+z+1)]
    for u in range(x+1):
        for v in range(y+1):
            m = comb(x, u)*comb(y, v)
            for w in range(z+1):
                scores[u+w][v+z-w] += m*comb(z, w)
    den = 2**(x+y+z)
    require(sum(map(sum, scores)) == den, "incorrect assignment count")
    g = Fraction(62550881, 50000000)
    r = Fraction(3557259257, 5150000000)
    rpow = [r**t for t in range(y+z+1)]
    old = new = 0
    for c, row in enumerate(scores):
        gp = g**c
        for t, mass in enumerate(row):
            if mass and gp*rpow[t] >= 20:
                old += mass
            if screen(c,t):
                new += mass
    print("assignment credit, v1 and v2", f"{old/den:.10%}", f"{new/den:.10%}")
    return Fraction(old,den), Fraction(new,den)


def audit(c, t, manifest, cap):
    """Advance surviving traces by one symbol and debit all completions.

    For the current j misses, each live prefix at this stage can accept.
    Discard them together only if every hidden-total budget allows it.
    No future threshold may precede the current one.
    """
    m = len(manifest)
    H = sum(manifest)
    def budget(h):
        num = 1000 if screen(c,t+h) else 50 if screen(c,max(t+h-1,0)) else 1
        return comb(m,h)*num//1000
    remaining = [budget(h) for h in range(m+1)]
    live = [1]
    stages = []
    n_max = min(m, cap)
    j = 0
    last = max((h for h in range(m+1) if screen(c,t+h)), default=-1)
    for n in range(n_max+1):
        while j <= min(n,last):
            costs = [live[j]*comb(m-n,h) for h in range(m-n+1)]
            if any(k > remaining[j+i] for i,k in enumerate(costs)):
                break
            for i,k in enumerate(costs):
                remaining[j+i] -= k
            stages.append(n)
            live[j] = 0
            j += 1
        if n < n_max:
            live = [a+b for a,b in zip([0]+live,live+[0])]
    for h in range(m+1):
        survivors = sum(v*comb(m-n_max,h-i) for i,v in enumerate(live) if i <= h)
        require(survivors + budget(h) - remaining[h] == comb(m,h), "trace accounting")
    prob = Fraction(budget(H)-remaining[H],comb(m,H))
    # Entry failure at a cap is skipped. When a later threshold is
    # unaffordable the audit runs until exhaustion or too many misses.
    accepted = False
    inspected = 0
    if stages:
        misses = 0
        for n in range(n_max+1):
            if n:
                misses += manifest[n-1]
            inspected = n
            if misses > last:
                break
            if misses < len(stages) and n >= stages[misses]:
                accepted = True
                break
    print("cap",cap,"stages",stages,"pass",accepted,"checks",inspected,
          "conditional",str(prob),f"{float(prob):.12g}")
    return stages,accepted,inspected,prob


def rollouts(records, draws, negative=False):
    bits = []
    for key in ("assignment","logging"):
        require(len(draws[key]) == 100, "hex width")
        bits.append(list(map(int, format(int(draws[key], 16),"0400b"))))
    assign, logging = bits
    order = draws["permutation"]
    require(sorted(order) == list(range(400)), "bad permutation")
    ctrl = [a != y for _,y,a,_ in records]
    trt = ctrl if negative else [b != y for _,y,_,b in records]
    pairs = Counter(zip(ctrl,trt))
    x,y,z = pairs[1,0],pairs[0,1],pairs[1,1]
    print("negative control" if negative else "planned treatment")
    print("paired prevented, caused, persistent, neither", x,y,z,pairs[0,0])
    print("potential errors",sum(ctrl),sum(trt),"relative reduction",1-sum(trt)/sum(ctrl))
    assignment_counts(x,y,z)
    c = sum(e and not a for e,a in zip(ctrl,assign))
    print("treated units",sum(assign),"control errors",c)
    for stress in (False,True):
        charged = [assign[i] and trt[i] and (logging[i] or not stress) for i in range(400)]
        passed = [i for i in order if assign[i] and not charged[i]]
        hidden = [k for k,i in enumerate(passed,1) if trt[i]]
        print("stress" if stress else "complete","charged, manifest, hidden",
              sum(charged),len(passed),len(hidden),"1-based positions",hidden)
        for cap in (127,400):
            audit(c,sum(charged),[trt[i] for i in passed],cap)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", action="store_true")
    args = parser.parse_args()
    for f in ("draws.json","protocol.md"):
        require(digest((HERE/f).read_bytes().replace(b"\r\n", b"\n")) == EXPECTED[f], f)
    inputs = json.loads((HERE/"draws.json").read_text(encoding="ascii"))
    for task in ("steel","digits"):
        print(task,flush=True)
        records = list(classify(task, *load(task)))
        rows = "".join(f"{i},{y},{a},{b}\n" for i,y,a,b in records)
        print("predictions SHA256",digest(rows.encode("ascii")))
        if args.rows:
            print(rows,end="")
        rollouts(records,inputs[task])
        rollouts(records,inputs[task],True)


if __name__ == "__main__":
    main()
