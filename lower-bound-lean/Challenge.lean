module

public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Palomar Challenge: Lower Bound for Frankl's Union-Closed Sets Conjecture (`C_6a`)

Exact standalone specification matching `teorth/optimizationproblems` constant `6a`:
`C_6` is the largest constant such that every finite nonempty union-closed family of sets
on an `N`-element ground set (containing at least one nonempty set) has an element
contained in at least a `C_6` fraction of the sets.

The target theorem establishes unconditionally:
- `BddAbove {c : ℝ | AdmissibleBound c}` (well-definedness of the supremum),
- `AdmissibleBound (38288 / 100000)` (every union-closed family has an element in `≥ 0.38288` fraction),
- `38288 / 100000 ≤ C_6`,
- `38271 / 100000 < C_6`,
- `C_6 ≤ 1 / 2` (the elementary upper bound; Frankl's conjecture asserts equality `C_6 = 1 / 2`).
-/

@[expose] public section

namespace C6a

/-- A family `F` of subsets of `Fin N` is union-closed if `A ∪ B ∈ F` whenever `A, B ∈ F`. -/
def IsUnionClosed {N : ℕ} (F : Finset (Finset (Fin N))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- A real number `c` is an admissible lower bound for the union-closed sets conjecture if every
nonempty union-closed family `F` containing at least one nonempty set has an element `i : Fin N`
belonging to at least `c * |F|` sets of `F`. -/
def AdmissibleBound (c : ℝ) : Prop :=
  ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    F.Nonempty → (∃ A ∈ F, A.Nonempty) → IsUnionClosed F →
    ∃ i : Fin N, c * (F.card : ℝ) ≤ ((F.filter (fun A => i ∈ A)).card : ℝ)

/-- The `teorth/optimizationproblems` constant `C_6` (`6a`): the supremum of all admissible
universal lower bounds for the union-closed sets conjecture. -/
noncomputable def C_6 : ℝ :=
  sSup {c : ℝ | AdmissibleBound c}

/-- Principal target statement for `C_6a`. -/
abbrev TargetStatement : Prop :=
  BddAbove {c : ℝ | AdmissibleBound c} ∧
  AdmissibleBound ((38288 : ℝ) / (100000 : ℝ)) ∧
  (38288 : ℝ) / (100000 : ℝ) ≤ C_6 ∧
  (38271 : ℝ) / (100000 : ℝ) < C_6 ∧
  C_6 ≤ (1 : ℝ) / (2 : ℝ)

/-- Palomar challenge stub (proved unconditionally in `Solution.lean`). -/
theorem c6a_union_closed_lower_bound : TargetStatement := by
  sorry

end C6a
