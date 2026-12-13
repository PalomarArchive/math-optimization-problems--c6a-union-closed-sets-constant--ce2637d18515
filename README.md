# Lower Bound for Frankl's Union-Closed Sets Conjecture (`C_6a`: $C_6 \ge 0.38288$)

Lean 4.36.0 (+ Mathlib v4.36.0) unconditional formalization proving a machine-checked lower bound on the union-closed sets constant $C_6$ ([`teorth/optimizationproblems` constant `6a`](https://teorth.github.io/optimizationproblems/constants/6a.html)).

## Contents

| Directory | Bound | Main Theorem | Palomar Config |
| :--- | :--- | :--- | :--- |
| [`lower-bound-lean/`](lower-bound-lean/) | $C_6 \ge 38288 / 100000 = 0.38288$ | `C6a.c6a_union_closed_lower_bound` | `lower-bound-lean/comparator.json` |

This repository provides an independent, self-contained Lean 4.36.0 proof of $C_6 \ge 38288 / 100000 = 0.38288$ and $C_6 \le 1 / 2$ (using only Lean's standard axioms `propext`, `Quot.sound`, `Classical.choice`, without relying on the two numerical assumptions of Liu 2023). Stronger unconditional lower bounds have already been proved in the literature (marked with `*` as unrefereed preprints/candidates on `teorth/optimizationproblems`), notably Yunjiang Jiang (`[Jia2026]`, `arXiv:2609.08291`, $1531541 / 4000000 = 0.38288525^*$) and Simone Costa and Ankan Sadhu (`[CS2026]`, `arXiv:2610.02295`, Theorem 1.2, $0.3828852549667978^*$, who also removed Liu's assumptions unconditionally).

See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for mathematical background, proof architecture, and build instructions.

## Building

```bash
cd lower-bound-lean
lake build Challenge Solution AxiomAudit
```

## AI Assistance

Prepared with AI assistance.

## License

This work is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
