// Exhaust an inclusive exponent interval with a packed decimal suffix and GMP.
// Build: g++ -O3 -std=c++17 -march=native -fopenmp scan86.cpp -lgmpxx -lgmp -o scan86
#include <gmpxx.h>
#include <immintrin.h>
#include <omp.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Count = unsigned long;
constexpr unsigned width = 128;
constexpr Count direct_end = 1536;
constexpr Count chunk_size = 1UL << 22;

mpz_class decimal_modulus(unsigned digits) {
    mpz_class value;
    mpz_ui_pow_ui(value.get_mpz_t(), 10, digits);
    return value;
}

std::string suffix(Count n, const mpz_class& modulus, unsigned digits) {
    mpz_class value;
    const mpz_class two = 2;
    mpz_powm_ui(value.get_mpz_t(), two.get_mpz_t(), n, modulus.get_mpz_t());
    std::string word = value.get_str();
    return std::string(digits - word.size(), '0') + word;
}

__m512i packed(const std::string& word) {
    alignas(64) std::array<unsigned char, 64> bytes{};
    for (unsigned i = 0; i < width; ++i)
        bytes[i / 2] |= (word[width - 1 - i] - '0') << (4 * (i % 2));
    return _mm512_load_si512(bytes.data());
}

inline __m512i twice(__m512i digits) {
    // Adding three before shifting makes each digit >=5 carry in base ten.
    const __m512i flag = _mm512_and_si512(
        _mm512_add_epi64(digits, _mm512_set1_epi8(0x33)), _mm512_set1_epi8(-120));
    const __m512i fix = _mm512_or_si512(_mm512_srli_epi64(flag, 2), _mm512_srli_epi64(flag, 3));
    const __m512i corrected = _mm512_add_epi64(digits, fix);
    const __m512i previous = _mm512_maskz_permutexvar_epi64(
        0xfe, _mm512_set_epi64(6,5,4,3,2,1,0,0), corrected);
    return _mm512_shldi_epi64(corrected, previous, 1);
}

inline bool all_nonzero(__m512i digits) {
    const auto low = _mm512_testn_epi8_mask(digits, _mm512_set1_epi8(0x0f));
    const auto high = _mm512_testn_epi8_mask(digits, _mm512_set1_epi8(-16));
    return (low | high) == 0;
}

struct Row {
    Count count = 0, passed = 0, sum = 0, xor_value = 0, deepest_n = 0;
    unsigned deepest = 0;
    std::vector<Count> solutions;

    void observe(Count n, const std::string& word) {
        const auto z = word.rfind('0');
        if (z == std::string::npos) {
            solutions.push_back(n);
            return;
        }
        const unsigned place = word.size() - 1 - z;
        if (place > deepest || (place == deepest && n < deepest_n)) {
            deepest = place;
            deepest_n = n;
        }
    }

    void merge(const Row& other) {
        count += other.count;
        passed += other.passed;
        sum += other.sum;
        xor_value ^= other.xor_value;
        if (other.deepest > deepest || (other.deepest == deepest && other.deepest_n < deepest_n)) {
            deepest = other.deepest;
            deepest_n = other.deepest_n;
        }
        solutions.insert(solutions.end(), other.solutions.begin(), other.solutions.end());
    }
};

void check_survivor(Count n, const mpz_class& mod384, Row& local, int& failed) {
    ++local.passed;
    local.sum += n;
    local.xor_value ^= n;
    unsigned length = 384;
    std::string word = suffix(n, mod384, length);
    if (word.find('0', length - width) != std::string::npos) failed = 1;
    while (word.find('0') == std::string::npos && n >= 8UL * length && length < 3072) {
        length *= 2;
        word = suffix(n, decimal_modulus(length), length);
    }
    if (word.find('0') == std::string::npos) {
        if (n >= 8UL * length) {
            #pragma omp critical
            std::cerr << "unresolved exponent " << n << " at width " << length << '\n';
            failed = 1;
            return;
        }
        mpz_class exact = 1;
        mpz_mul_2exp(exact.get_mpz_t(), exact.get_mpz_t(), n);
        word = exact.get_str();
    }
    local.observe(n, word);
}

int main(int argc, char** argv) {
    if (argc != 3) { std::cerr << "usage: scan86 FIRST LAST (inclusive)\n"; return 2; }
    const Count first = std::stoul(argv[1]), last = std::stoul(argv[2]);
    if (first > last || last > 10000000000000000UL) return 2;
    const auto mod128 = decimal_modulus(width), mod384 = decimal_modulus(384);
    Row total;
    for (Count n = first; n < std::min(last + 1, direct_end); ++n) {
        mpz_class value = 1;
        mpz_mul_2exp(value.get_mpz_t(), value.get_mpz_t(), n);
        total.observe(n, value.get_str());
        ++total.count;
    }
    const Count start = std::max(first, direct_end);
    const Count chunks = last < start ? 0 : (last - start) / chunk_size + 1;
    int failed = 0;
    #pragma omp parallel reduction(|:failed)
    {
        Row local;
        #pragma omp for schedule(dynamic, 1)
        for (Count c = 0; c < chunks; ++c) {
            const Count lo = start + c * chunk_size, hi = std::min(last + 1, lo + chunk_size);
            // The four disjoint pieces hide the latency of successive packed doublings.
            constexpr Count pieces = 4;
            const Count stride = (hi - lo) / pieces;
            __m512i digits[pieces];
            for (Count i = 0; i < pieces; ++i)
                digits[i] = packed(suffix(lo + i * stride, mod128, width));
            for (Count offset = 0; offset < stride; ++offset) {
                #pragma GCC unroll 4
                for (Count i = 0; i < pieces; ++i) {
                    if (all_nonzero(digits[i]))
                        check_survivor(lo + i * stride + offset, mod384, local, failed);
                    digits[i] = twice(digits[i]);
                }
            }
            for (Count i = 0; i + 1 < pieces; ++i) {
                const __m512i end = packed(suffix(lo + (i + 1) * stride, mod128, width));
                if (_mm512_cmpneq_epi64_mask(digits[i], end)) failed = 1;
            }
            auto tail = digits[pieces - 1];
            for (Count n = lo + pieces * stride; n < hi; ++n, tail = twice(tail))
                if (all_nonzero(tail)) check_survivor(n, mod384, local, failed);
            if (_mm512_cmpneq_epi64_mask(tail, packed(suffix(hi, mod128, width)))) failed = 1;
            local.count += hi - lo;
        }
        #pragma omp critical
        total.merge(local);
    }
    std::sort(total.solutions.begin(), total.solutions.end());
    std::cout << "interval=[" << first << ',' << last << "] count=" << total.count
              << " packed128_survivors=" << total.passed << " sum_mod_2^64=" << total.sum
              << " xor=" << total.xor_value << " checked_chunk_ends=" << chunks << '\n';
    std::cout << "deepest_zero_index_among_direct_and_survivors=" << total.deepest
              << " first_attained_at=" << total.deepest_n << "\nzero_free_exponents=";
    for (const Count n : total.solutions) std::cout << ' ' << n;
    std::cout << "\nverification=" << (failed || total.count != last - first + 1 ? "FAILED" : "OK") << std::endl;
    return failed || total.count != last - first + 1;
}
