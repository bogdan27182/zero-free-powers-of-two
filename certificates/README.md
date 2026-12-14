# Certificates

The integer certificates used in the paper, both implementations of the
exponent search with the results for each of its ten intervals, and the
inputs for the four finite sparse-exponent exclusions. Section and theorem
numbers refer to the paper.

## What each file supports

| File | Used for |
|---|---|
| `verify_fibres_l1.py` | Certificates 1 (fibres) and 2 (L¹ norm) |
| `affine_fourier.cpp` | Certificates 3 (one residue class) and 4 (affine sums) |
| `verify.py` | the rational logarithm comparisons behind the exponents in Sections 2 and 4, the 192 small progressions of Theorem 4.2, the table of Theorem 5.1, the worked examples, the six-digit certificate of Theorem 7.1, and the scan totals of Section 8 |
| `interior_overlaps.py` | width and classification checks for Theorems 3.2–3.3, the deletion witnesses of Theorem 3.10 |
| `overlap_completion.py` | covering widths (Lemma 3.9), realization examples (Theorem 3.4), overlap thresholds (Section 3.6) |
| `word_witness.py` | the constructive witness after Corollary 4.3 |
| `check_prefix.cpp`, `sparse86.cpp` | Proposition 5.4, two independent implementations |
| `scan86.cpp`, `check_scan86.cpp` | the two exhaustive scans through exponent 10^13 (Section 8) |
| `range_10_13.txt` | scan ledger: interval endpoints, per-interval results, replay commands |
| `logs/` | recorded outputs of the checks below |

## Requirements

The Python scripts use only the standard library (Python 3.9 or later) and
must run with assertions enabled, from this folder: `verify.py` imports
`interior_overlaps.py`, which imports `overlap_completion.py`. The C++
certificate needs a C++17 compiler with OpenMP. The sparse-exponent and scan
programs also need GMP. The large scan programs use AVX-512 VBMI/VBMI2
instructions.

## Replaying the checks

### 1. Small checks and the six-digit carry certificate

```
python3 verify.py
python3 interior_overlaps.py --scan-to 128
python3 overlap_completion.py verify
python3 word_witness.py 87 1 0000000000
```

`verify.py` checks the six rational logarithm comparisons in Sections 2
and 4, every entry in the polynomial table, the 192 small progressions, and
all ten row maxima. It also checks the examples in the same fixed columns
after removing each observation at h = 4, 8, 12, 16, 24 and 32. Checking
binary carries for all one million states gives the fractional digit bound
in Section 7. These finite checks complement the proofs for arbitrary
exponents and widths.

### 2. Counting certificates

```
python3 verify_fibres_l1.py
g++ -O3 -std=c++17 -fopenmp affine_fourier.cpp -o affine_fourier
OMP_NUM_THREADS=8 ./affine_fourier 16978 10000
```

Full affine coverage has weight 31250/31250. Its printed exponent uses the
affine estimate alone. The paper's frequency-band averaging gives the
stronger bound; `verify.py` checks that final balance.

### 3. Sparse-exponent certificates

```
g++ -O3 -std=c++17 -fopenmp check_prefix.cpp -lgmpxx -lgmp -o check_prefix
g++ -O3 -std=c++17 -fopenmp sparse86.cpp -lgmpxx -lgmp -o sparse86
export OMP_NUM_THREADS=6
./check_prefix weight 5 336 1
./check_prefix runs   3 336 1
./check_prefix runs   2 336 2
./check_prefix runs   2 336 3
./sparse86 weight 5 336 1
./sparse86 runs   3 336 1
./sparse86 runs   2 336 2
./sparse86 runs   2 336 3
```

A zero survivor count (direct prefix search) and zero unresolved states
(change-of-digit search) close each finite search tree.

### 4. Exhaustive scan through exponent 10^13

`range_10_13.txt` gives the inclusive input endpoints, two compilation and
replay commands, hardware requirements and the original per-interval
results of the two complete runs. The large search was verified against
this ledger. To reproduce the search itself, use the ledger's two scan
commands on suitable hardware.

`OMP_NUM_THREADS` can be adjusted. Timings depend on the machine.
