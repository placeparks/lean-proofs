"""A fixed-operation formula for MathOverflow 510456. Positive m, base n >= 2."""


def geom(x, length):
    """Digits 1,1,...,1 in radix x."""
    return (x**length - 1) // (x - 1)


def ramp(x, length):
    """Coefficients 1,2,...,length from low to high."""
    return (length * x**length - geom(x, length)) // (x - 1)


def cover(n, m):
    """Return the first prefix length whose multiples cover every digit.

    The formula uses a fixed number of integer operations.
    """
    if n < 2 or m < 1:
        raise ValueError("Require n >= 2 and m >= 1")
    B = n * (n-1)
    J = ((B*m).bit_length()-1) // (n.bit_length()-1) + 1
    T = n**J
    H = 1 << (2 * T.bit_length())
    R = 2 * H**2
    Y = R**J
    X = Y**n
    limit = X**B
    U = (limit-1)//(R-1)
    blocks = geom(X, B)
    digits = geom(Y, n)
    places = geom(R, J)

    # j is the fast index, then d, then k, which starts at 1.
    C = (H+T-1)//T
    powers = n * (Y-T)//(R-n)
    W = m * C * powers * digits * ramp(X, B)
    high = (R-H)*U
    Q = (W & high)//H
    Qnext = ((W//n) & high)//H
    D = Q - n*Qnext
    E = places * (ramp(Y,n) - digits) * blocks
    valid = (H-1)*U + Q
    hits = (valid & (H*U+D-E) & (H*U+E-D) & (H*U))//H

    # Read just the last place in each group after each convolution.
    counts = (hits * places * blocks) % limit
    last = (Y//R)*digits*blocks
    missing = ((H*U-counts) & (H*last))//H
    total = (missing * digits) % limit
    end = (X//R)*blocks
    incomplete = (((H-1)*U + total) & (H*end))//H
    return 1 + incomplete % (R-1)
