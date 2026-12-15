# Lower Bound `C_6 >= 0.38288` for Frankl's Union-Closed Sets Conjecture

We prove in Lean that every finite union-closed family $\mathcal{F}$ of subsets of a finite ground set containing at least one nonempty set has an element belonging to at least $38288 / 100000 = 0.38288$ of the sets in $\mathcal{F}$. Consequently, the union-closed sets constant $C_6$ ([`teorth/optimizationproblems` entry `6a`](https://teorth.github.io/optimizationproblems/constants/6a.html)) satisfies

$$C_6 \ge \frac{38288}{100000} = 0.38288$$

(alongside the elementary upper bound $C_6 \le 1/2$ from $\{\emptyset, \{0\}\}$, used to show the supremum is bounded above). Main theorem: `C6a.c6a_union_closed_lower_bound` (stated in `Challenge.lean`, proved in `Solution.lean`).

## Selected Prior Bounds (December 2026)

Selected prior bounds on $C_6$ (on `teorth/optimizationproblems`, an asterisk `*` indicates limited independent verification; this formalization is likewise unreviewed):

| Source | Lower Bound | Notes |
| :--- | :--- | :--- |
| J. Gilmer (2022, `arXiv:2211.09055`) | $0.01$ | First constant lower bound via entropy coupling |
| R. Alweiss, B. Huang, M. Sellke (2022, `arXiv:2211.11731`); Z. Chase, S. Lovett; W. Sawin | $(3 - \sqrt{5})/2 \approx 0.381966$ | Independent-coupling threshold |
| W. Sawin (2022); S. Cambie (`arXiv:2212.12500`), L. Yu (`arXiv:2212.00658`) | $0.38234$ | Sawin introduced dependent sampling; Cambie and Yu obtained `0.38234` |
| J. Liu (2023, `arXiv:2306.08824`, Thm. 13) | $\approx 0.3827090879$ | Conditionally i.i.d. coupling (conditional on two numerical hypotheses) |
| Y. Jiang (`[Jia2026]`, `arXiv:2609.08291`, Thm. 1.1) | $1531541 / 4000000 = 0.38288525^*$ | Computer-assisted coupling bound |
| S. Costa, A. Sadhu (`[CS2026]`, `arXiv:2610.02295`, Thm. 1.1–1.2) | $0.3828852549667978^*$ | Perturbation $f_\ell(s) = \ell s(1-s)$ with $\ell = 1409/2000$ without Liu's hypotheses |
| J. Qian (`[Qian2026]`, 2026-12-13, [`constants/6a.md`](https://teorth.github.io/optimizationproblems/constants/6a.html)) | $3556098190011 / 8890000000000 > 0.4000110449^*$ | Candidate listed on `constants/6a.md` |
| **This formalization** | **$38288 / 100000 = 0.38288$** | Lean-verified analytic kernel bound and 456-rectangle certificate |

Other public Lean formalizations report stronger numerical bounds, including [`qch7/union-closed-lean`](https://github.com/qch7/union-closed-lean) (`0.38318` for families with at least two sets) and [`Asaka-Astronage/frankl-3850905`](https://github.com/Asaka-Astronage/frankl-3850905) (`0.3850905` per-family bound); this repository contributes a Lean formalization of the `0.38288` perturbation proof rather than a numerical record.

This formalization adapts Liu's conditionally i.i.d. coupling and the perturbation $f_\ell(s) = \ell s(1 - s)$ of Costa–Sadhu with rational parameters $\ell = 7/10$, mixture weight $\beta = 189/1000$, and Lagrange multiplier $\lambda = 16205/10000$. The conjunction in `Challenge.lean` also includes `38271 / 100000 < C_6` solely as an explicit numeric comparison against Liu's `0.3827090879` threshold.

## Proof Sketch and Modules

For a finite union-closed family $\mathcal{F}$ containing a nonempty set, single-member families are handled directly. For $|\mathcal{F}| \ge 2$, the conditionally i.i.d. coupling preserves marginals while union-closure bounds the output entropy by $\log |\mathcal{F}|$. Assuming every element has frequency strictly below $c$, each coordinate contributes a nonnegative surplus $\lambda (c - S_i) H_i$ (`EntropyCoupling.lean`); since the uniform distribution on $\mathcal{F}$ has strictly positive entropy, at least one coordinate contribution is strictly positive, contradicting maximum entropy.

The first pointwise kernel inequality $h(P_{70}(s, t)) \ge u_2(s) u_2(t)$ (where $u_2(s) = \sqrt{h(P_{70}(s, s))}$) is proved analytically via a degree-6 polynomial factorization. For the second kernel inequality, concavity of $u_2$ together with chord and tangent bounds on binary entropy yields a bilinear lower bound on each rectangle, whose nonnegativity is checked at the four corners across 456 rectangles in 58 vertical strips, with continuity closing the diagonal $s = t$.

- `Challenge.lean`: problem statement (`IsUnionClosed`, `AdmissibleBound`, `C_6`, `TargetStatement`, `c6a_union_closed_lower_bound`) over `Finset`.
- `UnionClosedLowerBound/EntropyCoupling.lean`: finite-distribution Shannon entropy and the conditionally i.i.d. coupling reduction `union_closed_lb_of_kernels`.
- `UnionClosedLowerBound/RankOneInequality.lean`: analytic proof of Pointwise Inequality 1 via a mixed partial derivative bound and a degree-6 polynomial inequality.
- `UnionClosedLowerBound/IntervalArithmetic.lean`: fixed-point interval arithmetic (`SCALE = 10^14` over arbitrary-precision `Nat`/`Int`) for `Real.log`, binary entropy, the derivative of binary entropy, and vertical-strip rectangle-cover checkers.
- `UnionClosedLowerBound/RectangleCover.lean`: 456 rational rectangles across 58 contiguous vertical strips covering $(1/4096, c + 1/\lambda)^2 \cap \{s < t\}$, checked by `decide`.
- `UnionClosedLowerBound/LogEnclosures.lean`: analytic soundness linking integer enclosures to `Real.log` and binary entropy.
- `UnionClosedLowerBound/KernelInequalityAndMain.lean`: concavity of $u_2$ on $(0, 1)$, boundary estimates, certificate soundness (`checkLeaf_sound`), Pointwise Inequality 2 (`ineq2_f70`), and main assembly.
- `Solution.lean`: proves `C6a.c6a_union_closed_lower_bound` without importing `Challenge.lean`.
- `AxiomAudit.lean`: checks the main theorem's axiom dependencies via `#guard_msgs`.

## Verification and Building

Toolchain: Lean 4.36.0 with Mathlib v4.36.0 (9 `.lean` files total).

- `Solution.lean` and its 6 proof modules contain no `sorry`, custom axioms, or `native_decide`; the main theorem depends only on `propext`, `Classical.choice`, and `Quot.sound` (verified by `AxiomAudit.lean`).
- Offline parameter-search and rectangle-subdivision scripts are not included; correctness depends solely on the Lean kernel verification of the supplied cover and analytic inequalities.
- `SHA256SUMS.txt` covers the 18 files in `lower-bound-lean/` other than itself. Comparator configuration is provided in `comparator.json`.

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Challenge Solution AxiomAudit
lake env lean -DwarningAsError=true Solution.lean
```

`Challenge.lean` carries the single intentional Comparator `sorry` placeholder (one expected warning during `lake build`).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE).
