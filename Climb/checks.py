"""Small direct tests of the reduction and exact checks for the entropy margin."""


def successful(y, rmax, numerator, denominator):
    # Test g > numerator/denominator by enumerating individual backward moves.
    pending = [(y, 0, denominator, numerator)]
    while pending:
        v, odds, a, b = pending.pop()
        if a > b:
            return True
        if odds == rmax or a*3**(rmax-odds) <= b*2**(rmax-odds):
            continue
        pending.append((2*v, odds, a, b*2))
        if v % 3 == 2:
            pending.append(((2*v-1)//3, odds+1, a*3, b*2))
    return False


def offsets(k, j):
    # Only these e can be repaid in at most j further odd moves.
    ans = []
    e = 0
    while 2**(e+j) < 3**j:
        for b in range(1, 2**e+1, 2):
            v, evens = -b, 0
            for _ in range(k+e):
                evens += int(v % 2 == 0)
                v = (3*v+1)//2 if v % 2 else v//2
            if v == -1 and evens == e:
                ans.append((e,b))
        e += 1
    return ans


def check():
    # alpha > 6309/10000 and H_2(6309/10000) < 94999/100000.
    if not (3**6309 < 2**10000 and
            10000**100000 < 2**94999 * 6309**63090 * 3691**36910 and
            9999 * (100000-94999) > 50000000):
        raise ArithmeticError("entropy margin")
    tests = 0
    for k in range(6):
        for j in range(1, 8):
            pairs = offsets(k, j)
            survivors = 0
            for m in range(1, 2*3**j, 2):
                x = 2**k*m-1
                if x % 3 == 0:
                    continue
                y = 3**k*m-1
                direct = successful(y, k+j, 3**k, 2**k)
                reduced = any(successful(2**e*(x+1)-b, j, 2**e, 1)
                              for e,b in pairs)
                if direct != reduced:
                    raise ArithmeticError((k,j,x,y))
                tests += 1
                survivors += int(not direct)
            if k == 5 and j == 6 and survivors != 150:
                raise ArithmeticError("paper 100 table 6.1 mismatch")
    print("Entropy margin verified. Direct and reduced tests agree on", tests, "cases.")


if __name__ == "__main__":
    check()
