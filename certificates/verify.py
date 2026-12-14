"""Replay the exact small checks in the paper. Run with ordinary Python 3."""
from array import array
from fractions import Fraction
from functools import reduce
from operator import xor
from pathlib import Path

from interior_overlaps import minimal_triples, verify_deletions, verify_examples


def log_bounds(value):
    """Enclose the natural logarithm using 42 terms of twice atanh(z)."""
    value = Fraction(value)
    z = (value - 1) / (value + 1)
    estimate = 2 * sum(z**i / i for i in range(1, 84, 2))
    error = 2 * abs(z)**85 / (85 * (1 - z*z))
    return estimate - error, estimate + error


def log_form(terms):
    lower = upper = Fraction(0)
    for coefficient, value in terms:
        a, b = log_bounds(value)
        endpoints = (coefficient * a, coefficient * b)
        lower += min(endpoints)
        upper += max(endpoints)
    return lower, upper


def check_exponents():
    alpha = Fraction(61396890, 5*13643749)
    lower_alpha = Fraction(61396851, 5*13643749)
    eta = Fraction(16978, 10000)
    g = alpha * Fraction(18377, 10000) / eta
    target = Fraction(90977, 100000)

    def above_main(t, rate, threshold):
        return log_form([(1 - threshold, 5), (t, rate)])

    def discrepancy(t, threshold):
        return log_form([(t/2, 5*eta), (t-1, g), (-threshold, 5)])

    t = Fraction(51, 37)
    assert above_main(t, alpha, target)[1] < 0
    assert discrepancy(t, target)[1] < 0
    t = Fraction(11, 8)
    assert above_main(t, lower_alpha, Fraction(90998, 100000))[0] > 0
    assert discrepancy(t, Fraction(90752, 100000))[1] < 0
    assert log_form([(1, 5*alpha), (-Fraction(93454, 100000), 5)])[1] < 0
    target = Fraction(91032, 100000)
    assert log_form([((1-target)/2, 5*eta), (target, alpha)])[1] < 0
    print("All six rational logarithm comparisons passed.")


def check_polynomial_table():
    p = 5**38
    i = 41831634154208781861608307
    assert i % 5 == 2 and (i*i + 1) % p == 0
    centers = [(1, (2, 2, 2, 3)), (-1, (38, 9, 9, 9)),
               (i, (5, 10, 10, 12)), (-i, (18, 6, 22, 22))]
    modulus = 5**39
    dyadic = 2**39
    inverse = pow(dyadic, -1, modulus)
    for z, indices in centers:
        words = []
        for r in range(4):
            value = dyadic * ((2**r * pow(16, z % p, modulus) * inverse) % modulus)
            words.append(str(value).zfill(39))
        assert tuple(word[::-1].index("0") for word in words) == indices
        print("Center", z, "width-39 word", words[0], "first zero indices", indices)
    c = 81787109376
    assert c == 1 + 67 * 5**13 == 2**13 * 9983778
    assert 8*c < 10**12 and str(2*c) == "163574218752"


def check_small_powers():
    expected = [0,1,2,3,4,5,6,7,8,9,13,14,15,16,18,19,24,25,
                27,28,31,32,33,34,35,36,37,39,49,51,67,72,76,77,81,86]
    assert [n for n in range(1536) if "0" not in str(1 << n)] == expected
    cases = 0
    for step in range(1, 16):
        v = 2 if step % 5 == 0 else 1
        for start in range(4 * (v + 2)):
            assert any("0" in str(1 << (start + t*step)) for t in range(25))
            cases += 1
    assert cases == 192
    assert pow(2, 1838, 10**6) == 138944 and pow(2, 1841, 10**6) == 111552
    for n, pair in [(64341, 9), (114341, 5), (164341, 1)]:
        assert pow(2, n, 10**8) == pair * 10**6 + 111552
    assert pow(2, 52533170623, 10**18) == 690000000000196608
    verify_examples()
    assert len(minimal_triples()) == 12
    for h in (4, 8, 12, 16, 24, 32):
        verify_deletions(h)
    print("Small powers, all 192 progressions, ending examples and multi-step witnesses passed.")


def check_scan_ledger():
    ledger = Path(__file__).with_name("range_10_13.txt")
    rows = []
    for line in ledger.read_text().splitlines():
        fields = line.split()
        if len(fields) == 10 and fields[0].isdigit():
            rows.append([int(field) for field in fields])
    assert len(rows) == 10 and rows[0][0] == 0 and rows[-1][1] == 10**13
    assert all(current[0] == previous[1] + 1 for previous, current in zip(rows, rows[1:]))
    assert sum(row[2] for row in rows) == 10**13 + 1
    assert sum(row[3] for row in rows) == 15422492
    assert sum(row[4] for row in rows) % 2**64 == 3313113147706248294
    assert reduce(xor, (row[5] for row in rows)) == 5153472018394
    for row in rows:
        lo, hi, count, _, _, _, index, n, _, _ = row
        assert count == hi - lo + 1 and lo <= n <= hi
        ending = str(pow(2, n, 10**335)).zfill(335)
        assert ending[::-1].index("0") == index
    assert max((row[6], -row[7]) for row in rows) == (308, -7879942137257)
    ending = str(pow(2, 103233492954, 10**260)).zfill(260)
    assert ending[::-1].index("0") == 249
    print("Scan intervals, checksums and all ten maximizing exponents passed.")


def check_dimension_certificate():
    previous = array("I", [1])
    for width in range(1, 7):
        period = len(previous)
        current = array("I", [0]) * (10 * period)
        for carry in range(len(current)):
            count = 0
            for digit in range(1, 10):
                value = 109376 * digit + carry
                if value % 10:
                    count += previous[(value // 10) % period]
            current[carry] = count
        if width == 6:
            assert all(29349 * count <= 237870 * previous[carry % period]
                       for carry, count in enumerate(current))
            assert current[359392] == 237870 and previous[59392] == 29349
        previous = current
    print("The six-digit dimension certificate passed at every carry.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run these checks without Python's optimization flag.")
    check_exponents()
    check_polynomial_table()
    check_small_powers()
    check_scan_ledger()
    check_dimension_certificate()

