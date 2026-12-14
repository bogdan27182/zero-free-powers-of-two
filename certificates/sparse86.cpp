// Exhaust a base-5 weight or a number of constant nonzero runs using decimal residues.
// Build: g++ -O3 -std=c++17 -fopenmp sparse86.cpp -lgmpxx -lgmp -o sparse86
// Run: OMP_NUM_THREADS=16 ./sparse86 weight 5 336
//      OMP_NUM_THREADS=16 ./sparse86 runs 3 336
//      OMP_NUM_THREADS=16 ./sparse86 runs 2 336 2  (base 25)
#include <gmpxx.h>
#include <omp.h>

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

struct Row {
    std::uint64_t count = 0;
    unsigned largest_zero = 0;
    std::uint64_t unresolved = 0;
};

struct Seed {
    mpz_class word;
    unsigned next;
    unsigned digit;
};

class Search {
public:
    Search(bool runs, unsigned budget, unsigned width, unsigned stride)
        : count_runs(runs), limit(budget), places(width), stride(stride) {
        base = 1;
        for (unsigned i = 0; i < stride; ++i) base *= 5;
        const unsigned cap_digit = base - 1;
        jump.assign((width + stride - 1) / stride,
                    std::vector<mpz_class>(2 * cap_digit + 1));
        mpz_ui_pow_ui(modulus.get_mpz_t(), 10, places);
        mpz_class five, step = 16, inverse;
        mpz_ui_pow_ui(five.get_mpz_t(), 5, places);
        if (count_runs) {
            // T = 4/(base-1) mod 5^(places-1), T = 0 mod 4.
            const mpz_class quotient = cap_digit / 4, period_five = five / 5, two = 2;
            mpz_class t;
            mpz_invert(t.get_mpz_t(), quotient.get_mpz_t(), period_five.get_mpz_t());
            t += ((4 - mpz_fdiv_ui(t.get_mpz_t(), 4)) % 4) * period_five;
            mpz_powm(step.get_mpz_t(), two.get_mpz_t(), t.get_mpz_t(), five.get_mpz_t());
        }
        for (auto& row : jump) {
            row[cap_digit] = 1;
            mpz_invert(inverse.get_mpz_t(), step.get_mpz_t(), five.get_mpz_t());
            for (unsigned d = 1; d <= cap_digit; ++d) {
                row[cap_digit+d] = (row[cap_digit+d-1] * step) % five;
                row[cap_digit-d] = (row[cap_digit-d+1] * inverse) % five;
            }
            step = (row.back() * step) % five;
        }
    }

    bool run() const {
        std::vector<Row> total(limit + 1);
        std::vector<Seed> seeds;
        mpz_class period;
        mpz_ui_pow_ui(period.get_mpz_t(), 5, places - 1);
        period *= 4;
        for (unsigned r = 0; r < 4; ++r) {
            mpz_class word, exponent = period + r;
            mpz_class two = 2;
            mpz_powm(word.get_mpz_t(), two.get_mpz_t(), exponent.get_mpz_t(),
                     modulus.get_mpz_t());
            visit(word, 0, 0, 0, total, &seeds);
        }
        #pragma omp parallel
        {
            std::vector<Row> rows(limit + 1);
            #pragma omp for schedule(dynamic, 1)
            for (std::size_t i = 0; i < seeds.size(); ++i)
                visit(seeds[i].word, seeds[i].next, seeds[i].digit, 2, rows, nullptr);
            #pragma omp critical
            for (unsigned h = 0; h <= limit; ++h) {
                total[h].count += rows[h].count;
                total[h].unresolved += rows[h].unresolved;
                total[h].largest_zero = std::max(total[h].largest_zero,
                                                  rows[h].largest_zero);
            }
        }
        bool complete = true;
        std::cout << "width=" << places << " parameter_base=" << base
                  << " " << (count_runs ? "runs=" : "weight=") << limit << '\n';
        for (unsigned h = 0; h <= limit; ++h) {
            const auto& row = total[h];
            std::cout << "h=" << h << " partial_exponents=" << row.count
                      << " largest_first_zero=" << row.largest_zero
                      << " unresolved=" << row.unresolved << '\n';
            complete = complete && row.unresolved == 0;
        }
        std::cout << "direct solutions below " << 4 * places << ':';
        mpz_class power = 1;
        for (unsigned e = 0; e < 4 * places; ++e, power *= 2) {
            unsigned h = 0, previous = 0;
            for (unsigned u = e / 4; u > 0; u /= base) {
                const unsigned digit = u % base;
                h += digit != 0 && (!count_runs || digit != previous);
                previous = digit;
            }
            if (h <= limit && power.get_str().find('0') == std::string::npos)
                std::cout << ' ' << e;
        }
        std::cout << '\n';
        return complete;
    }

private:
    bool count_runs;
    unsigned limit, places, stride, base;
    mpz_class modulus;
    std::vector<std::vector<mpz_class>> jump;

    void visit(const mpz_class& word, unsigned next, unsigned digit, unsigned h,
               std::vector<Row>& rows, std::vector<Seed>* seeds) const {
        if (seeds && h == 2) {
            seeds->push_back({word, next, digit});
            return;
        }
        auto& row = rows[h];
        ++row.count;
        const std::string digits = word.get_str();
        const auto last = digits.rfind('0');
        const unsigned zero = last == std::string::npos ? digits.size()
                                                        : digits.size() - 1 - last;
        if (zero == places) {
            ++row.unresolved;
            return;
        }
        row.largest_zero = std::max(row.largest_zero, zero);
        if (h == limit && digit == 0) return;
        const unsigned cap_digit = base - 1;
        for (unsigned i = next; stride * i < zero; ++i) {
            if (!count_runs) {
                for (unsigned d = 1; d < base; ++d) {
                    mpz_class child = (word * jump[i][cap_digit+d]) % modulus;
                    visit(child, i + 1, 0, h + 1, rows, seeds);
                }
                continue;
            }
            for (unsigned new_digit = 0; new_digit < base; ++new_digit) {
                if (new_digit == digit || (h == limit && new_digit != 0)) continue;
                mpz_class child = (word * jump[i][cap_digit+digit-new_digit]) % modulus;
                visit(child, i + 1, new_digit, h + (new_digit != 0), rows, seeds);
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 4 && argc != 5) {
        std::cerr << "usage: sparse86 weight|runs BUDGET DECIMAL_WIDTH [BASE5_DIGITS_PER_BLOCK]\n";
        return 2;
    }
    const std::string mode = argv[1];
    if (mode != "weight" && mode != "runs") return 2;
    const unsigned weight = std::stoul(argv[2]);
    const unsigned places = std::stoul(argv[3]);
    const unsigned stride = argc == 5 ? std::stoul(argv[4]) : 1;
    if (weight > 8 || places < 2 || places > 4096 || stride < 1 || stride > 4) return 2;
    return Search(mode == "runs", weight, places, stride).run() ? 0 : 1;
}
