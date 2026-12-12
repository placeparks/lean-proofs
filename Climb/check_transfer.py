"""Exhaustive small checks for the integer lift in Windows.md.

The checks do not test a mixing rate or any infinite-scale conclusion.
"""

from itertools import combinations


def first_word(n, k):
    word = []
    for _ in range(k):
        z = 3 * n + 1
        a = (z & -z).bit_length() - 1
        n = z >> a
        word.append(a)
    return tuple(word), n


def all_words(k, total):
    for cuts in combinations(range(1, total), k - 1):
        ends = (0,) + cuts + (total,)
        yield tuple(b - a for a, b in zip(ends, ends[1:]))


def predicted_endpoints(word, start, length):
    # Here the affine endpoint equals (3**k * n + offset) / 2**sum(word).
    offset, den, slope = 0, 1, 1
    for a in word:
        offset = 3 * offset + den
        den <<= a
        slope *= 3
    low = (slope * start + offset + den - 1) // den
    high = (slope * (start + length) + offset + den - 1) // den
    residue = offset * pow(den, -1, slope) % slope
    if residue % 2 == 0:
        residue += slope
    first = low + (residue - low) % (2 * slope)
    return list(range(first, high, 2 * slope))


def check_cell(start, length, k):
    total = 2 * k
    observed = {}
    for n in range(start | 1, start + length, 2):
        word, y = first_word(n, k)
        if sum(word) == total:
            observed.setdefault(word, []).append(y)
    words = 0
    for word in all_words(k, total):
        predicted = predicted_endpoints(word, start, length)
        if predicted != observed.pop(word, []):
            raise AssertionError((start, length, word, predicted))
        words += 1
    if observed:
        raise AssertionError("unmatched words")
    return words


if __name__ == "__main__":
    checks = 0
    for k in range(1, 9):
        period = 1 << (2 * k + 1)
        for start, length in ((period, 2 * period), (period + 3, period + 17),
                              (period - 1, period // 3)):
            checks += check_cell(start, length, k)
    print(f"{checks} word and interval combinations passed")
