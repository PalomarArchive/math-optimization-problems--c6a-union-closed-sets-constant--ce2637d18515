module

public import UnionClosedLowerBound.KernelInequalityAndMain


@[expose] public section

namespace C6a

abbrev TargetStatement : Prop :=
  BddAbove {c : ℝ | AdmissibleBound c} ∧
  AdmissibleBound ((38288 : ℝ) / (100000 : ℝ)) ∧
  (38288 : ℝ) / (100000 : ℝ) ≤ C_6 ∧
  (38271 : ℝ) / (100000 : ℝ) < C_6 ∧
  C_6 ≤ (1 : ℝ) / (2 : ℝ)

theorem c6a_union_closed_lower_bound : TargetStatement := by
  have hbdd := bddAbove_admissible
  have hadm := admissibleBound_38288
  have hge := C_6_ge_exact
  have hgt : (38271 : ℝ) / (100000 : ℝ) < C_6 := lt_of_lt_of_le (by norm_num) hge
  have hle := C_6_le_half
  exact ⟨hbdd, hadm, hge, hgt, hle⟩

end C6a
