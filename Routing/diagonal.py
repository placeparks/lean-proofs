"""Integer checks for the diagonal construction. Python 3, standard library only."""
from random import Random


def alphabet(width):
    m = 2**(width-2)
    lookup = {(s*3**j) % 2**width: (s,j)
              for s in (-1,1) for j in range(1,m+1)}
    assert set(lookup) == set(range(1,2**width,2))
    return lookup


def encode(v, bits, rows, width, lookup):
    m = len(lookup)//2
    powers = {(s,j): [] for s in (-1,1) for j in range(1,m+1)}
    left = v
    p = 0
    while p < bits:
        if left % 2 == 0:
            left //= 2
            p += 1
        else:
            key = lookup[left % 2**width]
            powers[key].append(p)
            s,j = key
            left -= s*3**j
            assert left % 2**width == 0
            left //= 2**width
            p += width
    for side in powers.values():
        assert len(side) < rows <= bits
        side.append(bits-1)
        while len(side) < rows:
            pos = side.pop()
            assert pos > 0
            side.extend([pos-1,pos-1])
    signed = sum(s*3**j*sum(2**p for p in side) for (s,j),side in powers.items())
    assert (v-signed) % 2**bits == 0
    return powers, signed


def bundles(x, digits, bits, rows, width, lookup, cache):
    m = len(lookup)//2
    Q = 3**(m+3)
    left = Q*x
    data = []
    for i in range(digits):
        v = left % 2**bits
        if v not in cache:
            cache[v] = encode(v, bits, rows, width, lookup)
        cols, signed = cache[v]
        data.append(cols)
        left -= signed
        assert left % 2**bits == 0
        left //= 2**bits

    def make(r, row, s):
        b = []
        for j in range(1,m+1):
            i = r-j
            if i < 0:
                p = m+i
            elif i >= digits:
                p = m+digits*bits+i-digits
            else:
                p = m+i*bits+data[i][s,j][row]
            assert p > 0 and (not b or b[-1] > p)
            b.append(p)
        return tuple(b)

    for r in range(1,digits+m):
        for row in range(rows):
            yield make(r,row,+1), make(r,row,-1)


def small_model():
    # Four inverse steps per block, four windows of four bits.
    # Exhaustively check completed translations and actual carries.
    n, Q, L = 128, 3**5, 2*3**4
    z, y = 1, 2
    lookup, cache = alphabet(3), {}
    base = 2**(4*n)*z-3**4*y
    logs = {pow(2,i,Q):i for i in range(L)}

    def tr(b, bound):
        tail = 3*2**b[0]+9*2**b[1]+27
        p = bound+1+(logs[(base-tail) % Q]-bound-1) % L
        assert 4*n > p > b[0] > b[1] > 0
        v, rem = divmod(base-2**p-tail, Q)
        assert rem == 0
        return v

    corrections = []
    for j in range(17, 17+180):
        c = tr((j+3,j+1), j+70)-tr((j+7,j+4), j+70)
        assert c == 2**(j+1)
        corrections.append(c)
    table = {(i,j): tr((i,j),20) for i in range(2,21) for j in range(1,i)}
    for x in range(2**16):
        diff = sum(table[b]-table[a] for a,b in bundles(x,4,4,3,3,lookup,cache))
        c, rem = divmod(diff-4*x, 2**18)
        assert rem == 0 and abs(c).bit_length() <= len(corrections)
        corr = sum(corrections[i] for i in range(abs(c).bit_length()) if abs(c)>>i & 1)
        assert diff + (-corr if c > 0 else corr) == 4*x
    print("All 65536 small-model targets passed with integrality and exact carry repair")


def full_alphabet():
    # 66 steps, 64 active columns. Reduced window counts and widths.
    lookup, cache, rng = alphabet(8), {}, Random(360)
    Q, L = 3**67, 2*3**66
    digits, bits, rows = 5, 128, 17
    M = digits*bits
    top = M+128
    z = 5
    base = (pow(2,4*2**121,Q)*z-2*3**66) % Q
    completed = {}

    def tail(b):
        if b not in completed:
            low = sum(3**j*2**p for j,p in enumerate(b,1))+3**65
            u = (base-low) % Q
            # Lift the leading discrete logarithm one trit at a time.
            e, order = int(u % 3 == 2), 2
            for r in range(2,68):
                modulus = 3**r
                e = next(e+i*order for i in range(3)
                         if pow(2,e+i*order,modulus) == u % modulus)
                order *= 3
            p = top+1+(e-top-1) % L
            assert top < p <= top+L and p > b[0]
            assert (base-low-pow(2,p,Q)) % Q == 0
            completed[b] = low
        return completed[b]

    for _ in range(8):
        x = rng.getrandbits(M)
        diff = sum(tail(a)-tail(b) for a,b in
                   bundles(x,digits,bits,rows,8,lookup,cache))
        assert (diff-2**64*Q*x) % 2**(M+64) == 0
    print("Eight 66-step samples passed low-bit and mod 3^67 checks.",
          len(completed), "distinct block completions.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    small_model()
    full_alphabet()
