"""Independent standard-library check using single moves and the forward 3x-1 map."""
from array import array
from fractions import Fraction


def offsets():
    pairs = [(0, 1)]
    for b in range(3, 2**18, 2):
        v, e = b, 0
        while v != 1 and e <= 18:
            if v & 1:
                v = (3*v-1)//2
            else:
                v //= 2
                e += 1
        if v == 1 and e <= 18:
            pairs.append((e, b))
    return pairs


def arrays():
    scale = 2**32
    weights = [scale]
    times = [0]
    peaks = [-100]
    for j in range(1, 15):
        m, q = 3**(j-1), 3**j
        w = array('Q', [0])*q
        t = array('H', [1024])*q
        u = array('b', [-100])*q
        # Follow successive inverse doublings around the whole unit group.
        x = pow(2, 40, q)
        a, c = scale*q, 1024
        for step in range(40 + 2*m):
            x = (x + (x & 1)*q)//2
            c = min(1024, c+1)
            if x % 3 == 2:
                y = ((2*x-1)//3) % m
                a += 9*weights[y]
                c = min(c, 1+times[y])
            a = (a+3)//4
            if step >= 40:
                w[x], t[x] = a, c
                u[x] = max(peaks[x % m], q.bit_length()-1-c)
        if x != 1 or w.count(0) != m:
            raise ArithmeticError("incomplete unit orbit")
        weights, times, peaks = w, t, u
    return scale, weights, peaks


def main():
    scale, w, u = arrays()
    q = len(w)
    pairs = offsets()
    extra = Fraction(3, 2)*(sum(Fraction(1,4**e) for e,b in pairs if e > 9)
                            + Fraction(1,2**19))
    prefix = [(e,b) for e,b in pairs if e <= 9]
    for name, keys, tail, lo, hi in [
            ("A", [(0,1)], 0, 29442, 29955),
            ("A*", prefix, extra, 28318, 29158)]:
        survived = error = 0
        for x in range(1,q):
            if x % 3 == 0:
                continue
            loss = 0
            for e,b in keys:
                z = ((x+1)*2**e-b) % q
                if u[z] >= e:
                    break
                loss += (w[z]+4**e-1)//4**e
            else:
                survived += 1
                error += min(loss, scale)
        total = 2*q//3
        upper = Fraction(survived,total)
        lower = upper - tail - Fraction(error,scale*total)
        print(name, "classes", survived, "of", total, "bounds", lower, upper)
        if not Fraction(lo,100000) < lower <= upper < Fraction(hi,100000):
            raise ArithmeticError("incorrect enclosure")


if __name__ == "__main__":
    main()
