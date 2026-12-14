"""Find a power on a prescribed exponent progression realizing a decimal word."""

import argparse
import sys
from math import gcd


def word_witness(start, step, word):
    if start < 0 or step <= 0 or not word or not all("0" <= c <= "9" for c in word):
        raise ValueError("use a nonnegative start, a positive step, and an ASCII decimal word")
    h = len(word)
    m, cycle, word_count = 0, 1, 10**h
    while cycle < word_count:
        m += 1
        cycle *= 5
    v, unit = 1, step
    while unit % 5 == 0:
        unit //= 5
        v += 1
    phase_count = 4 // gcd(4, step)
    first_index = 4 * (m + 1)
    first_n = start + step * first_index
    low_word = pow(2, first_n, 10**v)
    parity_modulus = 2**m
    residue = -(low_word // 2**v) * pow(5**v, -1, parity_modulus)
    desired = 0
    for i in range(0, h, 18):
        part = word[i:i + 18]
        desired = desired * 10**len(part) + int(part)
    lower = desired * 10**(m - h)
    block = lower + (residue - lower) % parity_modulus
    assert lower <= block < lower + 10**(m - h)
    ending = low_word + 10**v * block

    # Lift the parameter of this cycle one base-five digit at a time.
    modulus = 5**(v + m)
    remainder = ending * pow(2, -first_n, modulus) % modulus
    backwards = pow(2, -phase_count * step, modulus)
    index, place, precision = 0, 1, 5**v
    for _ in range(m):
        assert remainder % precision == backwards % precision == 1
        slope = (backwards - 1) // precision
        digit = -((remainder - 1) // precision) * pow(slope, -1, 5) % 5
        index += digit * place
        remainder = remainder * pow(backwards, digit, modulus) % modulus
        backwards = pow(backwards, 5, modulus)
        place *= 5
        precision *= 5
    assert remainder == 1
    offset = first_index + phase_count * index
    exponent = start + step * offset
    assert offset < 20 * word_count and exponent >= 4 * (v + m)
    assert pow(2, exponent, 10**(v + m)) == ending
    return offset, exponent, v + m - h + 1, v + m


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int)
    parser.add_argument("step", type=int)
    parser.add_argument("word")
    args = parser.parse_args()
    offset, exponent, low, high = word_witness(args.start, args.step, args.word)
    print(f"index={offset}\nexponent={exponent}\npositions_from_right={low}..{high}")
