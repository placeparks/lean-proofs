"""Independent check using ordinary base conversion and a running digit set."""
import unittest

from digit_cover import cover


def reference(n, m):
    # The loop deliberately uses no upper bound from the formula.
    seen = set()
    k = 0
    while len(seen) < n:
        k += 1
        value = k*m
        while value:
            value, digit = divmod(value, n)
            seen.add(digit)
    return k


class DigitCoverTests(unittest.TestCase):
    def test_grid(self):
        for n in range(2, 10):
            for m in range(1, 41):
                with self.subTest(n=n, m=m):
                    self.assertEqual(cover(n, m), reference(n, m))

    def test_special_cases(self):
        for n, m in [(10, 2), (10, 11), (10, 37), (10, 1023456789),
                     (3, 3**12-1), (3, 3**12), (3, 3**12+1),
                     (2, 2**60-1), (2, 2**60), (2, 2**60+1),
                     (5, 5**8), (12, 17)]:
            with self.subTest(n=n, m=m):
                self.assertEqual(cover(n, m), reference(n, m))

    def test_known_answers(self):
        self.assertEqual(cover(10, 2), 45)
        self.assertEqual(cover(6, 12), 15)
        self.assertEqual(cover(10, 1023456789), 1)

    def test_domain(self):
        for n, m in [(1, 10), (0, 1), (10, 0), (3, -1)]:
            with self.assertRaises(ValueError):
                cover(n, m)


if __name__ == "__main__":
    unittest.main()
