"""Construct a true power-of-two witness for a prescribed surviving overlap."""

import argparse
import sys
from functools import cache


@cache
def cover_length(extra_bits):
    """A sufficient number of decimal digits for the covering lemma."""
    if extra_bits < 0:
        raise ValueError("the number of surplus bits must be nonnegative")
    if extra_bits <= 2:
        return 1
    old = cover_length(extra_bits - 1)
    target = 1 << (old + extra_bits)
    low, power = 0, 1
    while power <= target:
        low += 1
        power *= 5
    return old + low


def flexible_pair(target, width, difference):
    """Build two zero-free words of the given difference in one binary class."""
    assert 0 < 2 * difference < 10**width
    quotient = difference
    baseline = 0
    place = 1
    for index in range(width):
        quotient, signed_digit = divmod(quotient, 10)
        if signed_digit > 5:
            signed_digit -= 10
            quotient += 1
        smallest = max(1, 1 - signed_digit)
        parity = ((target - baseline) >> index) & 1
        digit = smallest + ((parity - smallest) & 1)
        assert digit <= min(9, 9 - signed_digit)
        baseline += digit * place
        place *= 10
    assert quotient == 0 and (baseline - target) % (1 << width) == 0
    return baseline, baseline + difference


def cover_word(target, width, extra_bits):
    """Represent target modulo 2^(width+extra_bits) with nonzero digits."""
    minimum = cover_length(extra_bits)
    if width < minimum:
        raise ValueError(f"the constructive bound requires width >= {minimum}")
    target %= 1 << (width + extra_bits)
    if width > minimum:
        # Match the lowest surplus decimal places, using one binary bit each.
        padding = width - minimum
        lower = 0
        place = 1
        for index in range(padding):
            parity = ((target - lower) >> index) & 1
            lower += (1 if parity else 2) * place
            place *= 10
        modulus = 1 << (minimum + extra_bits)
        upper_target = ((target - lower) >> padding) * pow(pow(5, padding, modulus), -1, modulus)
        return lower + place * cover_word(upper_target, minimum, extra_bits)
    if extra_bits <= 2:
        return target if target else 1 << (width + extra_bits)

    upper_width = cover_length(extra_bits - 1)
    lower_width = width - upper_width
    toggle = 1 << (width + extra_bits - 1)
    lower, alternative = flexible_pair(target, lower_width, toggle)
    upper_modulus = 1 << (upper_width + extra_bits - 1)
    upper_target = ((target - lower) >> lower_width) * pow(5**lower_width, -1, upper_modulus)
    upper = 10**lower_width * cover_word(upper_target, upper_width, extra_bits - 1)
    if (upper + lower - target) & toggle:
        lower = alternative
    return upper + lower


def exponent_for_ending(ending, width):
    """Lift a discrete logarithm of the ending one quinary place at a time."""
    if ending % (1 << width) or ending % 5 == 0:
        raise ValueError("the ending must be divisible by 2^width and prime to 5")
    exponent = next(n for n in range(4) if (1 << n) % 5 == ending % 5)
    modulus = 5**width
    period = 4
    precision = 5
    remainder = ending * pow(2, -exponent, modulus) % modulus
    backwards = pow(2, -4, modulus)
    for _ in range(1, width):
        slope = (backwards - 1) // precision
        digit = -((remainder - 1) // precision) * pow(slope, -1, 5) % 5
        exponent += period * digit
        remainder = remainder * pow(backwards, digit, modulus) % modulus
        backwards = pow(backwards, 5, modulus)
        period *= 5
        precision *= 5
    assert remainder == 1
    # Ensure all width positions are ordinary digits of the power.
    if exponent < 4 * width:
        exponent += ((4 * width - exponent + period - 1) // period) * period
    assert pow(2, exponent, 10**width) == ending
    return exponent


def append_block(ancestor, prior_width, block, steps, carry, spacer_width):
    """Keep the previous ancestor ending and put the block above a clean spacer."""
    if not block or any(d not in "0123456789" for d in block):
        raise ValueError("the block must be a nonempty string of decimal digits")
    if steps < 0 or not 0 <= carry < 1 << steps:
        raise ValueError("the incoming carry must be between 0 and 2^steps - 1")
    width = len(block)
    product = (int(block) << steps) + carry
    output = str(product % 10**width).zfill(width)
    if "0" in output:
        raise ValueError(f"the prescribed overlap produces the forbidden output {output}")
    if not 0 <= ancestor < 10**prior_width or ancestor % (1 << prior_width):
        raise ValueError("the previously fixed ending must fit and satisfy its binary divisibility")
    extra_bits = width + steps
    if spacer_width < cover_length(extra_bits):
        raise ValueError(f"the constructive bound requires width >= {cover_length(extra_bits)}")
    if prior_width and spacer_width < steps + 2:
        raise ValueError("use at least steps + 2 spacer digits when extending an existing ending")
    place = 10**spacer_width
    old_place = 10**prior_width
    old_carry = (ancestor << steps) // old_place
    modulus = 1 << (width + spacer_width)
    required = -(ancestor >> prior_width) * pow(pow(5, prior_width, modulus), -1, modulus) % modulus
    right = cover_word(old_carry + (required << steps) - product * place, spacer_width, extra_bits)
    lower = (carry * place + right - old_carry) >> steps
    assert 0 <= lower < place and (lower << steps) + old_carry == carry * place + right
    extended = ancestor + old_place * (int(block) * place + lower)
    total = prior_width + spacer_width + width
    assert extended % (1 << total) == 0 and extended % 5
    return extended, total


def overlap_witness(block, steps, carry, tail_width=None):
    if tail_width is None:
        tail_width = cover_length(len(block) + steps)
    ancestor, width = append_block(0, 0, block, steps, carry, tail_width)
    exponent = exponent_for_ending(ancestor, width)
    endpoint = pow(2, exponent + steps, 10**width)
    assert "0" not in str(endpoint).zfill(width)
    return exponent, ancestor, endpoint


def exact_coverage(width, extra_bits):
    """Independent enumeration as a cyclic residue bit set, starting at zero."""
    modulus = 1 << (width + extra_bits)
    mask = (1 << modulus) - 1

    def rotate(bits, step):
        step %= modulus
        return ((bits << step) & mask) | (bits >> (modulus - step))

    occupied = 1
    place = 1
    for _ in range(width):
        old = occupied
        for multiple in (1, 2, 4):
            occupied |= rotate(occupied, multiple * place)
        occupied |= rotate(old, 8 * place)
        occupied = rotate(occupied, place)
        place = 10 * place % modulus
    return occupied == mask


def verify():
    minima = []
    for extra_bits in range(1, 16):
        minima.append(next(width for width in range(1, 11) if exact_coverage(width, extra_bits)))
    assert minima == [1, 1, 2, 3, 3, 4, 5, 5, 5, 6, 7, 7, 8, 8, 9]
    for extra_bits in range(9):
        for width in (cover_length(extra_bits), cover_length(extra_bits) + 2):
            modulus = 1 << (width + extra_bits)
            targets = range(modulus) if modulus <= 16384 else [
                0, 1, modulus - 1, *[(modulus * i) // 257 for i in range(1, 257)]
            ]
            for target in targets:
                word = cover_word(target, width, extra_bits)
                assert 10**(width - 1) <= word < 10**width
                assert "0" not in str(word) and word % modulus == target
    examples = 0
    for block in ("0", "03", "31", "137", "138", "999"):
        for steps in range(5):
            for carry in range(1 << steps):
                output = str(((int(block) << steps) + carry) % 10**len(block)).zfill(len(block))
                if "0" in output:
                    continue
                exponent, ancestor, endpoint = overlap_witness(block, steps, carry)
                size = len(block) + cover_length(len(block) + steps)
                assert str(ancestor).zfill(size).startswith(block)
                assert str(endpoint).startswith(output) and "0" not in str(endpoint)
                assert pow(2, exponent + steps, 10**size) == endpoint
                examples += 1
    assert pow(2, 1838, 10**6) == 138944 and pow(2, 1841, 10**6) == 111552

    # Embed every allowed two-digit ancestor block and incoming carry at depth one.
    combined, size = 0, 0
    prescribed = []
    for p in range(100):
        for carry in (0, 1):
            output = str((2*p + carry) % 100).zfill(2)
            if "0" not in output:
                prescribed.append((p, carry))
                combined, size = append_block(combined, size, str(p).zfill(2), 1, carry, 3)
    joint_exponent = exponent_for_ending(combined, size)
    actual = pow(2, joint_exponent, 10**size)
    output = str(pow(2, joint_exponent + 1, 10**size)).zfill(size)
    assert len(prescribed) == 162 and size == 810 and "0" not in output
    wider_output = str(pow(2, joint_exponent + 1, 10**813)).zfill(813)
    assert wider_output[0] == "0" and "0" not in wider_output[1:]
    for i, (p, carry) in enumerate(prescribed):
        cut = 10**(5*i + 3)
        assert actual // cut % 100 == p and 2*(actual % cut) // cut == carry
    all_pairs_exponent = 13037596432151135242337821342909908924228975818644889022776859757904944907482737587918
    sample = str(pow(2, all_pairs_exponent, 10**132)).zfill(132)
    ending = sample[-122:]
    assert ending == ("1121314151617181922324252627282933435363738394454647484955657585966768697787988991"
                      "1698395377356125139321533584242999558144")
    assert len({ending[i:i+2] for i in range(81)}) == 81 and "0" not in sample[1:] and sample[0] == "0"

    depths = [(3, "138", 7), (0, "93", 0), (2, "288", 1), (1, "05", 1)]
    earliest = max(steps for steps, _, _ in depths)
    mixed, size = 0, 0
    offsets = []
    for steps, block, carry in depths:
        original_offset = cover_length(len(block) + steps)
        n, _, _ = overlap_witness(block, steps, carry)
        cut = 10**original_offset
        earlier = pow(2, n - (earliest - steps), cut * 10**len(block))
        earlier_block = str(earlier // cut).zfill(len(block))
        earlier_carry = ((earlier % cut) << earliest) // cut
        spacer = max(earliest + 2, cover_length(earliest + len(block)))
        offsets.append(size + spacer)
        mixed, size = append_block(mixed, size, earlier_block, earliest, earlier_carry, spacer)
    first = exponent_for_ending(mixed, size)
    assert "0" not in str(pow(2, first + earliest, 10**size)).zfill(size)
    for offset, (steps, block, carry) in zip(offsets, depths):
        cut = 10**offset
        current = pow(2, first + earliest - steps, cut * 10**len(block))
        assert current // cut == int(block) and ((current % cut) << steps) // cut == carry

    def repeated_ending(word, width):
        modulus = 10**width
        return int(word) * pow(1 - 10**len(word), -1, modulus) % modulus

    period = str(1 << 86)
    ending = repeated_ending(period, 86)
    assert "0" not in str(ending).zfill(86)
    exponent_for_ending(ending, 86)
    assert repeated_ending(period, 87) % (1 << 87) == 1 << 86
    small_periods = [j for j in range(1, 27) if "0" not in str(1 << ((10**j).bit_length() - 1))]
    assert small_periods == [1, 2, 3, 4, 5, 6, 10, 11, 12, 15, 23, 26]
    for k in range(1, 65):
        j = 1
        while 5**j <= 1 << k:
            j += 1
        word = str(1 << (j + k)).zfill(j)
        ending = repeated_ending(word, j + k)
        assert ending % 10**k == (ending // 10**j) % 10**k
        exponent_for_ending(ending, j + k)
    print("Minimum covering widths for 1 through 15 surplus bits:", *minima)
    print(f"Checked {examples} true-power overlaps, the 86/87 cutoff, and 64 sharp collision thresholds.")
    print("All 162 two-digit block-and-carry pairs in one ancestor. The 810 prescribed digits pass. First zero at 813.")
    print("Verified prescribed blocks on four different backward rows in one trajectory.")


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="action", required=True)
    subs.add_parser("verify")
    witness = subs.add_parser("witness")
    witness.add_argument("block")
    witness.add_argument("steps", type=int)
    witness.add_argument("carry", type=int)
    witness.add_argument("--tail-width", type=int)
    args = parser.parse_args()
    if args.action == "verify":
        verify()
    else:
        try:
            n, ancestor, endpoint = overlap_witness(args.block, args.steps, args.carry, args.tail_width)
        except ValueError as error:
            parser.error(str(error))
        total = len(args.block) + (args.tail_width if args.tail_width is not None
                                   else cover_length(len(args.block) + args.steps))
        print(f"ancestor exponent = {n}\nancestor ending = {str(ancestor).zfill(total)}")
        print(f"endpoint exponent = {n + args.steps}\nendpoint ending = {str(endpoint).zfill(total)}")
