// Independent coverage check. Assign actual digits of floor(n/4), low to high.
// No infinite tails, negative exponents, or first-zero deadlines enter this search.
// g++ -O3 -std=c++17 -fopenmp check_prefix.cpp -lgmpxx -lgmp -o check_prefix
// ./check_prefix weight|runs BUDGET DECIMAL_WIDTH BASE5_DIGITS_PER_BLOCK
#include <gmpxx.h>
#include <omp.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

struct Prefix {
    mpz_class word;
    unsigned assigned, used, previous;
};

struct Check {
    bool runs;
    unsigned limit, width, stride, base = 1;
    mpz_class modulus;
    std::vector<std::vector<mpz_class>> factors;

    Check(bool runs, unsigned limit, unsigned width, unsigned stride)
        : runs(runs), limit(limit), width(width), stride(stride) {
        for (unsigned i = 0; i < stride; ++i) base *= 5;
        mpz_ui_pow_ui(modulus.get_mpz_t(), 10, width);
        mpz_class step = 16;
        for (unsigned i = 0; i * stride < width - 1; ++i) {
            std::vector<mpz_class> powers(base);
            powers[0] = 1;
            for (unsigned d = 1; d < base; ++d)
                powers[d] = powers[d-1] * step % modulus;
            step = powers.back() * step % modulus;
            factors.push_back(std::move(powers));
        }
    }

    // At depth i the units digit and the following stride*i digits are fixed.
    // Returns a count of unresolved full-width prefixes.
    std::uint64_t visit(const Prefix& node, std::vector<Prefix>* seeds) const {
        if (seeds && node.assigned >= (3 + stride - 1) / stride) {
            seeds->push_back(node);
            return 0;
        }
        if (node.assigned == factors.size()) return 1;
        const std::string old_digits = node.word.get_str();
        if (node.used == limit && (!runs || node.previous == 0)) {
            // Every remaining parameter digit must be zero.
            return old_digits.size() == width && old_digits.find('0') == std::string::npos;
        }
        const unsigned begin = node.assigned * stride + 1;
        const unsigned end = std::min(width, begin + stride);
        std::uint64_t unresolved = 0;
        for (unsigned d = 0; d < base; ++d) {
            const unsigned spent = node.used + (d != 0 && (!runs || d != node.previous));
            if (spent > limit) continue;
            mpz_class word = node.word;
            std::string digits;
            if (d != 0) {
                word = word * factors[node.assigned][d] % modulus;
                digits = word.get_str();
            }
            const std::string& decimal = d == 0 ? old_digits : digits;
            if (end > decimal.size()) continue;
            bool good = true;
            for (unsigned place = begin; place < end; ++place)
                if (decimal[decimal.size() - 1 - place] == '0') good = false;
            if (good)
                unresolved += visit({std::move(word), node.assigned + 1, spent, d}, seeds);
        }
        return unresolved;
    }

    std::uint64_t run() const {
        // Compute each root directly by CRT, independent of the period-offset roots.
        mpz_class five, inv, dyadic;
        mpz_ui_pow_ui(five.get_mpz_t(), 5, width);
        mpz_ui_pow_ui(dyadic.get_mpz_t(), 2, width);
        mpz_invert(inv.get_mpz_t(), dyadic.get_mpz_t(), five.get_mpz_t());
        std::vector<Prefix> seeds;
        std::uint64_t unresolved = 0;
        for (unsigned r = 0; r < 4; ++r) {
            mpz_class word = dyadic * ((inv * (1U << r)) % five);
            if (word % 10 == 0) continue;
            unresolved += visit({word, 0, 0, 0}, &seeds);
        }
        #pragma omp parallel for reduction(+:unresolved) schedule(dynamic, 1)
        for (std::size_t i = 0; i < seeds.size(); ++i)
            unresolved += visit(seeds[i], nullptr);
        std::cout << "width=" << width << " parameter_base=" << base
                  << (runs ? " runs=" : " weight=") << limit << " seeds=" << seeds.size()
                  << " surviving_prefixes=" << unresolved << '\n';
        return unresolved;
    }
};

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    const std::string mode = argv[1];
    const unsigned limit = std::stoul(argv[2]), width = std::stoul(argv[3]);
    const unsigned stride = std::stoul(argv[4]);
    if ((mode != "weight" && mode != "runs") || limit > 8 || width < 2 ||
        width > 4096 || stride == 0 || stride > 4) return 2;
    return Check(mode == "runs", limit, width, stride).run() == 0 ? 0 : 1;
}
