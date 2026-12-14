"""Verify fixed-position horizontal and cross-row restrictions for doubling."""

import argparse
import sys
from collections import deque
from math import gcd

from overlap_completion import exponent_for_ending


def widths(steps):
    multiplier = 1 << steps
    places, modulus, repunit = 0, 1, 0
    synchronized = None
    while repunit < multiplier:
        places += 1
        modulus *= 10
        repunit = 10 * repunit + 1
        if synchronized is None and repunit + gcd(multiplier, modulus) >= multiplier:
            synchronized = places
    return synchronized + 1, places


def allowed(word, steps):
    """Round the bottom of the output interval to its next zero-free word."""
    start = (int(word) << steps) % 10**len(word)
    digits = str(start).zfill(len(word))
    zero = digits.find("0")
    if zero < 0:
        return True
    next_clean = int(digits[:zero] + "1" * (len(word) - zero))
    return next_clean < start + (1 << steps)


def direct_mask(width, steps):
    """Enumerate output residues independently and slide a circular carry interval."""
    modulus, multiplier = 10**width, 1 << steps
    if multiplier >= modulus:
        return bytearray([1]) * modulus
    clean = bytearray("0" not in str(i).zfill(width) for i in range(modulus))
    count = sum(clean[:multiplier])
    start_allowed = bytearray(modulus)
    for i in range(modulus):
        start_allowed[i] = count > 0
        count += clean[(i + multiplier) % modulus] - clean[i]
    return bytearray(start_allowed[multiplier * p % modulus] for p in range(modulus))


def minimal_counts(steps):
    _, r = widths(steps)
    multiplier, modulus = 1 << steps, 10**r
    boundary = (modulus - 1) // 9 - multiplier
    divisor = gcd(multiplier, modulus)
    shorter = divisor * (1 + boundary // divisor)
    longer = 0
    for digit in range(10):
        for wrap in (0, 10*modulus):
            low = max(boundary + 1, (wrap + boundary + 10 - multiplier*digit) // 10)
            high = min(modulus - 1, (wrap + modulus - 1 - multiplier*digit) // 10)
            longer += divisor * max(0, high // divisor - (low - 1) // divisor)
    return shorter, longer


def verify_widths():
    for steps in range(1, 11):
        cutoff, r = widths(steps)
        previous = direct_mask(cutoff - 1, steps)
        current = direct_mask(cutoff, steps)
        tail_modulus = len(previous)
        new_count = sum(not ok and previous[p // 10] and previous[p % tail_modulus]
                        for p, ok in enumerate(current))
        assert new_count > 0
        expected = (previous.count(0), new_count) if cutoff > r else (current.count(0), 0)
        assert minimal_counts(steps) == expected
        # Check the larger overlaps exhaustively at the smaller depths.
        if steps <= 7:
            larger = direct_mask(cutoff + 1, steps)
            assert all(ok == (current[p // 10] and current[p % len(current)])
                       for p, ok in enumerate(larger))
    for steps in range(1, 1001):
        cutoff, r = widths(steps)
        assert cutoff == (2 if steps == 1 else 1 + len(str(9 << steps)))
        if cutoff == r:
            word = "0" * r
        else:
            modulus, divisor = 10**r, 1 << r
            start = 10**(r - 1) - (1 << (r - 1))
            reduced = modulus // divisor
            a = (start // divisor) * pow(1 << (steps - r), -1, reduced) % reduced
            word = str(a).zfill(r) + "0"
        assert len(word) == cutoff and not allowed(word, steps)
        assert allowed(word[1:], steps) and allowed(word[:-1], steps)
    example = "1" * 29 + "5239"
    assert widths(100)[0] == len(example) == 33 and not allowed(example, 100)
    assert allowed(example[:-1], 100) and allowed(example[1:], 100)
    assert minimal_counts(100) == (9843460510882881709615362342912, 372627836422827281240068980736)
    listed = {p for p in range(1000) if 10 <= p % 250 <= 12 or 126 <= p % 250 <= 137}
    pairs, triples = direct_mask(2, 3), direct_mask(3, 3)
    assert {p for p in range(100) if not pairs[p]} == {0, 25, 50, 75}
    assert {p for p in range(1000) if not triples[p] and pairs[p // 10] and pairs[p % 100]} == listed
    print("Sharp-width witnesses verified for depths 1 through 1000, including the 33-digit nonzero example.")


def without(triple, index):
    return triple[:index] + triple[index + 1:]


def minimal_triples():
    attainable, clean = set(), set()
    for word in range(100):
        for carry in range(8):
            rows = [((word << i) + (carry >> (3 - i))) % 100 for i in range(4)]
            triple = rows[0] % 10, rows[1] // 10, rows[2] % 10
            attainable.add(triple)
            if rows[3] >= 10 and rows[3] % 10:
                clean.add(triple)
    pairs = [{without(t, i) for t in clean} for i in range(3)]
    minimal = {t for t in attainable - clean if all(without(t, i) in pairs[i] for i in range(3))}
    assert len(attainable) == 200 and len(clean) == 180 and len(minimal) == 12
    assert (7, 7, 1) in minimal
    return minimal


def verify_examples():
    examples = {32: (87, 74, 48, 96), 49: (17, 35, 71, 42),
                77: (85, 70, 41, 83), 125: (37, 75, 51, 2)}
    for n, expected in examples.items():
        assert tuple((1 << e) // 10**4 % 100 for e in range(n - 3, n + 1)) == expected
        assert ("0" not in str(1 << n)) == (n != 125)


def verify_deletions(h):
    """Build genuine orbits with the full pattern and with each single condition dropped."""
    t = 2*h + 3
    place, fives, denominator = 10**t, 5**t, 32 * 8**h
    # 0 denotes the initial 5, 1..h the marked 9s, h+1 the final 3.
    for omitted in [None, *range(h + 2)]:
        group_bits = 8**h - 1
        if omitted is not None and 1 <= omitted <= h:
            group_bits -= 8**(h - omitted)
        low = 21 if omitted == h + 1 else 10
        left = 6 if omitted == 0 else 5
        interval_start = (32 * group_bits + low) * fives
        u = interval_start // denominator + 1
        while u % 2 != left % 2 or u % 5 == 0:
            u += 1
        assert u * denominator < interval_start + fives
        n = exponent_for_ending(left * place + (u << t), t + 1)
        value = pow(2, n, 10 * place)
        observations = [value // place == 5]
        for time in range(3*h + 1):
            right = value // (place // 10) % 10
            if time == 3*h:
                observations.append(right == 3)
            elif time % 3 == 0:
                observations.append(right == 9)
            value = 2 * value % (10 * place)
        assert value == pow(2, n + 3*h + 1, 10 * place)
        assert all(pass_test == (i != omitted) for i, pass_test in enumerate(observations))
        assert (value // place == 0) == (omitted is None)
        assert value // (place // 10) % 10 != 0


def central_scan(limit, patterns):
    rows = deque(maxlen=4)
    horizontal_misses, triple_misses = [], []
    for n in range(limit + 1):
        rows.append(str(1 << n)[::-1].encode("ascii"))
        if n < 87:
            continue
        a, b, c, endpoint = rows
        edge = len(endpoint) // 3
        stop = len(endpoint) - edge
        for j in range(edge, stop - 1):
            pair = 10 * (a[j+1] - 48) + a[j] - 48
            if pair % 25 == 0:
                assert 48 in endpoint[j:j+2]
                break
            if j+2 < stop:
                residue = (100 * (a[j+2] - 48) + pair) % 250
                if 10 <= residue <= 12 or 126 <= residue <= 137:
                    assert 48 in endpoint[j:j+3]
                    break
        else:
            horizontal_misses.append(n)
        for j in range(edge, stop - 1):
            if (a[j] - 48, b[j+1] - 48, c[j] - 48) in patterns:
                assert endpoint[j+1] == 48
                break
        else:
            triple_misses.append(n)
    if limit == 20000:
        assert len(horizontal_misses) == 50 and horizontal_misses[-1] == 388
        assert len(triple_misses) == 95 and triple_misses[-1] == 811
    for label, missed in (("Horizontal", horizontal_misses), ("Across three rows", triple_misses)):
        print(f"{label} in the middle third through {limit}: {len(missed)} misses, last {missed[-1] if missed else None}.")


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan-to", type=int, default=20000)
    args = parser.parse_args()
    verify_widths()
    verify_examples()
    patterns = minimal_triples()
    for groups in (4, 8, 12, 24):
        verify_deletions(groups)
    print("Verified the 12 aligned triples, all four example powers, and every single deletion at 4, 8, 12 and 24 groups.")
    central_scan(args.scan_to, patterns)
