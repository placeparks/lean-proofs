"""Check the published CSVs against an independent implementation with integer arithmetic."""
import csv, json
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
from replicate import classify, load, audit, assignment_counts, EXPECTED, digest

ROOT=Path(__file__).resolve().parent


def read(name):
    with (ROOT/name).open(encoding="utf8") as f:
        return list(csv.DictReader(f))


def main():
    if not __debug__:
        raise RuntimeError("Use regular Python without -O")
    for name in ("protocol.md","draws.json"):
        assert digest((ROOT/name).read_bytes().replace(b"\r\n",b"\n"))==EXPECTED[name]
    p=read("predictions.csv")
    audits=read("audits.csv")
    power=read("power.csv")
    assert (len(p),len(audits),len(power))==(800,16,4)
    for key in ("steel","digits"):
        expected=[tuple(int(r[k]) for k in ("source_row","reference","centroid","five_nn"))
                  for r in p if r["task"]==key]
        data=list(classify(key,*load(key)))
        assert len(data)==400 and data==expected
        draw=json.loads((ROOT/"draws.json").read_text())[key]
        a,l=[list(map(int,format(int(draw[k],16),"0400b"))) for k in ("assignment","logging")]
        for mode in ("change","no_change"):
            x=[y!=c for _,y,c,b in data]
            y=[y!=b for _,y,c,b in data] if mode=="change" else x
            pair=Counter(zip(x,y))
            counts=[pair[k] for k in [(1,0),(0,1),(1,1),(0,0)]]
            row,=[r for r in power if (r["task"],r["case"])==(key,mode)]
            assert counts==[int(row[k]) for k in ("x","y","z","neutral")]
            assert assignment_counts(*counts[:3])==tuple(
                F(int(row[k]),int(row["denominator"])) for k in ("v1_pass_count","v2_pass_count"))
            current=[r for r in audits if (r["task"],r["case"])==(key,mode)]
            assert {(r["report"],r["cap"]) for r in current}=={
                (k,c) for k in ("full","stress") for c in ("127","all")}
            for r in current:
                k=400 if r["cap"]=="all" else 127
                C=sum(bool(v and not a[i]) for i,v in enumerate(x))
                charged=[v and a[i] and (r["report"]=="full" or l[i]) for i,v in enumerate(y)]
                stream=[y[i] for i in draw["permutation"] if a[i] and not charged[i]]
                assert [C,sum(charged),len(stream),sum(stream)]==[
                    int(r[n]) for n in ("control_errors","charged","M","hidden")]
                stages,passed,checks,prob=audit(C,sum(charged),stream,k)
                assert stages==[int(t) for t in r["thresholds"].split() if int(t)<=k]
                assert (passed,checks,prob)==(r["decision"]=="passes research test",
                    int(r["checks"]),F(int(r["pass_numerator"]),int(r["pass_denominator"])))
    print("PASS 800 paired predictions, 4 complete assignment distributions,")
    print("16 audit schedules, observed decisions, inspection counts and exact conditional probabilities.")


if __name__=="__main__":
    main()
