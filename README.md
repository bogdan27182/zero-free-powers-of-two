# Zero-free powers of two

Companion repository to the paper *Powers of two without a decimal zero* by
Bogdan Dumitru.
The 86 conjecture itself, that every $2^n$ with $n>86$ has a decimal zero,
remains open.

| Folder | Contents |
|---|---|
| [`certificates/`](certificates/) | the programs behind the computer-checked steps of the paper, with replay instructions and recorded outputs |
| [`lean/`](lean/) | Lean 4 formalization of the paper's results except the search through 10^13 of Section 8, with no `sorry`; four published results not in Mathlib enter as explicit hypotheses (status table in `lean/README.md`) |
