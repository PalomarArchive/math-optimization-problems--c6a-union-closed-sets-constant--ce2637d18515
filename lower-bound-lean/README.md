# Unconditional Lower Bound for Frankl's Union-Closed Sets Conjecture (`C_6a`: $C_6 \ge 38288 / 100000 = 0.38288$)

This directory contains a self-contained, unconditional Lean 4.36.0 (+ Mathlib v4.36.0) formalization proving

$$C_6 \ge \frac{38288}{100000} = 0.38288, \qquad C_6 \le \frac{1}{2}$$

for the union-closed sets constant $C_6$ (`teorth/optimizationproblems` constant `6a`), stated directly from Mathlib's `Finset` types and proved using only Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`) with zero `sorry`, zero custom `axiom`, and zero `native_decide`.

## Mathematical Context

- **Prior bounds** (an asterisk `*` denotes an unrefereed preprint/candidate entry on `teorth/optimizationproblems`): Gilmer (2022, arXiv:2211.09055) established the first constant lower bound $C_6 \ge 0.01$ via information-theoretic coupling. Alweiss, Huang, and Sellke (2022, arXiv:2211.11731) improved the independent-coupling bound to $(3 - \sqrt{5})/2 \approx 0.381966$, and Cambie (2022) and Yu (2022) reached $0.38234$. Liu (2023, arXiv:2306.08824) introduced conditionally-i.i.d. coupling to obtain $\approx 0.38271$ ($0.3827090879\ldots$) conditional on two numerical hypotheses. Subsequently, stronger unconditional lower bounds were proved by Yunjiang Jiang (`[Jia2026]`, arXiv:2609.08291, Theorem 1.1, $1531541 / 4000000 = 0.38288525^*$) and Simone Costa and Ankan Sadhu (`[CS2026]`, arXiv:2610.02295, Theorem 1.1 giving $c_L > 0.3827090879^*$ unconditionally and Theorem 1.2 giving $0.3828852549667978^*$, removing Liu's assumptions unconditionally).
- **This formalization**: Adapting the conditionally-i.i.d. coupling and Liu Example 5 perturbation framework ($\ell s(1-s)$ with $\ell = 7/10$, cf. Costa–Sadhu Theorem 1.2 with $\ell \approx 0.7045$), `C6a.c6a_union_closed_lower_bound` provides a self-contained Lean 4.36.0 proof establishing `AdmissibleBound (38288 / 100000)`, `38288 / 100000 ≤ C_6`, `38271 / 100000 < C_6`, `BddAbove {c : ℝ | AdmissibleBound c}`, and the elementary upper bound `C_6 ≤ 1 / 2` unconditionally (without relying on Liu's two numerical assumptions). Numerically, `0.38288` lies below the stronger unconditional bounds of Jiang (`0.38288525*`) and Costa–Sadhu (`0.3828852549667978*`).

## Proof Architecture

- `Challenge.lean`: Standalone problem statement (`C6a.IsUnionClosed`, `C6a.AdmissibleBound`, `C6a.C_6`, `C6a.TargetStatement`, `C6a.c6a_union_closed_lower_bound`) using pure Mathlib `Finset` types.
- `UnionClosedLowerBound/EntropyCoupling.lean`: Finite-distribution Shannon entropy, binary entropy Jensen inequality, product factorization, chain-rule conditioning, and conditionally-i.i.d. coupling master reduction `union_closed_lb_of_kernels` (zero measure theory).
- `UnionClosedLowerBound/RankOneInequality.lean`: Analytic proof of Pointwise Inequality 1 ($h(P_{70}(s, t)) \ge u_2(s) u_2(t)$ on $[0, 1]^2$) via exact polynomial cancellation and a degree-6 polynomial factorization and nonnegativity estimate on the relevant interval (controlling the mixed partial derivative case).
- `UnionClosedLowerBound/IntervalArithmetic.lean`: Pure-integer ($10^{-14}$ scale) interval enclosures for `Real.log`, `binEnt`, `binEnt'`, and flat vertical-strip rectangular cover checkers (`RectTile`, `VerticalStrip`, `checkStripChain`, `checkStripPartition`).
- `UnionClosedLowerBound/RectangleCover.lean`: Flat table of 456 rational rectangles across 58 contiguous vertical strips covering $(1/4096, c + 1/\lambda)^2 \cap \{s < t\}$, verified by `decide`.
- `UnionClosedLowerBound/LogEnclosures.lean`: Analytic soundness linking pure-integer `logBoundsNat`, `binEntBoundsNat`, and `hpBoundsNat` to `Real.log` and `binEnt`.
- `UnionClosedLowerBound/KernelInequalityAndMain.lean`: Global concavity of $u_2$ on $(0, 1)$, left/right boundary strips (with the left strip discharging four numerical checks on $u_2(1/64)$, two binary entropies, and $\log(195/100)$), flat strip-cover soundness (`checkStripPartition_sound`), Pointwise Inequality 2 (`ineq2_f70`), and main assembly.
- `Solution.lean`: Proves `C6a.c6a_union_closed_lower_bound` without importing `Challenge`.
- `AxiomAudit.lean`: Checks `#print axioms C6a.c6a_union_closed_lower_bound`.

## Building

```bash
lake build Challenge Solution AxiomAudit
lake env lean -DwarningAsError=true Solution.lean
```

## AI Assistance

Prepared with AI assistance.

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE).
