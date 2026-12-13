module

public import UnionClosedLowerBound.IntervalArithmetic
public import UnionClosedLowerBound.RankOneInequality


@[expose] public section

namespace C6a

open scoped BigOperators


lemma SCALE_pos : (0 : ℝ) < (SCALE : ℝ) := by
  rw [SCALE]; norm_num

lemma nat_div_le_div (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  (le_div_iff₀ (Nat.cast_pos.mpr hb)).2 (by exact_mod_cast Nat.div_mul_le_self a b)

lemma div_le_natCdiv (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (natCdiv a b : ℝ) := by
  refine (div_le_iff₀ (Nat.cast_pos.mpr hb)).2 ?_
  have hbound : a ≤ natCdiv a b * b := by
    unfold natCdiv
    have hq := Nat.div_add_mod (a + b - 1) b
    have hr := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm]
    omega
  exact_mod_cast hbound

private lemma nat_cast_toNat {a : Int} (ha : 0 ≤ a) :
    ((a.toNat : Nat) : ℝ) = (a : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg ha

lemma div_le_intCdivPos (a : Int) (b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (intCdivPos a b : ℝ) := by
  unfold intCdivPos
  by_cases ha : a ≥ 0
  · simp only [ha, ↓reduceIte]
    have hc := div_le_natCdiv a.toNat b hb
    rw [nat_cast_toNat ha] at hc
    simpa [Int.ofNat_eq_natCast] using hc
  · simp only [ha, ↓reduceIte]
    have hneg : 0 ≤ -a := by omega
    have hf := nat_div_le_div (-a).toNat b hb
    rw [nat_cast_toNat hneg, Int.cast_neg, neg_div] at hf
    have hcast : ((-(Int.ofNat ((-a).toNat / b)) : Int) : ℝ) = -((((-a).toNat / b : Nat) : ℝ)) := by
      push_cast; rfl
    rw [hcast]
    linarith

private lemma monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
      exact hnn x hx)


noncomputable def oddAtanhSum (N : Nat) (z : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range N, z ^ (2 * k + 1) / ((2 * k + 1 : Nat) : ℝ)

private lemma hasDerivAt_oddAtanhSum (N : Nat) (z : ℝ) :
    HasDerivAt (oddAtanhSum N) (2 * ∑ k ∈ Finset.range N, z ^ (2 * k)) z := by
  unfold oddAtanhSum
  have hterm : ∀ k ∈ Finset.range N,
      HasDerivAt (fun x : ℝ => x ^ (2 * k + 1) / ((2 * k + 1 : Nat) : ℝ)) (z ^ (2 * k)) z := by
    intro k _
    have hk : ((2 * k + 1 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h := (hasDerivAt_pow (2 * k + 1) z).div_const ((2 * k + 1 : Nat) : ℝ)
    convert h using 1
    simp only [Nat.add_sub_cancel]
    field_simp
  exact (HasDerivAt.fun_sum hterm).const_mul 2

private lemma geom_even_sum (N : Nat) (x : ℝ) :
    (1 - x ^ 2) * (∑ k ∈ Finset.range N, x ^ (2 * k)) = 1 - x ^ (2 * N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp : x ^ (2 * (n + 1)) = x ^ (2 * n) * x ^ 2 := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    rw [hp]; ring

theorem log_ratio_enclosure {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 5) :
    oddAtanhSum 8 z ≤ Real.log ((1 + z) / (1 - z)) ∧
    Real.log ((1 + z) / (1 - z)) ≤ oddAtanhSum 8 z + (25 / 204 : ℝ) * z ^ 17 := by
  have hd_log : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 5),
      HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
    intro x ⟨hx0, hx1⟩
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
    have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    have hq := (h1.fun_div h2 (by linarith)).log (div_ne_zero (by linarith) (by linarith))
    convert hq using 1
    have h1p : (1 : ℝ) + x ≠ 0 := by linarith
    have h1m : (1 : ℝ) - x ≠ 0 := by linarith
    have hden : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith
    field_simp; ring
  let rem : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - oddAtanhSum 8 x
  have hd_rem : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 5),
      HasDerivAt rem (2 * x ^ 16 / (1 - x ^ 2)) x := by
    intro x hx
    have hsub := (hd_log x hx).fun_sub (hasDerivAt_oddAtanhSum 8 x)
    convert hsub using 1
    have hden : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hg := geom_even_sum 8 x
    have : 2 * ∑ k ∈ Finset.range 8, x ^ (2 * k) = 2 * (1 - x ^ 16) / (1 - x ^ 2) := by
      rw [eq_div_iff hden]
      calc (2 * ∑ k ∈ Finset.range 8, x ^ (2 * k)) * (1 - x ^ 2)
          = 2 * ((1 - x ^ 2) * ∑ k ∈ Finset.range 8, x ^ (2 * k)) := by ring
        _ = 2 * (1 - x ^ 16) := by rw [hg]
    rw [this]; field_simp; ring
  have hrem0 : rem 0 = 0 := by
    simp [rem, oddAtanhSum]
  refine ⟨?_, ?_⟩
  · have hm := monotoneOn_of_hasDerivAt_nonneg hd_rem (fun x ⟨hx0, hx1⟩ =>
      div_nonneg (by positivity) (by nlinarith))
    have := hm ⟨le_rfl, by norm_num⟩ ⟨hz0, hz1⟩ hz0
    dsimp only [rem] at this hrem0; linarith
  · let slack : ℝ → ℝ := fun x => (25 / 204 : ℝ) * x ^ 17 - rem x
    have hd_sl : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 5),
        HasDerivAt slack ((25 / 12 : ℝ) * x ^ 16 - 2 * x ^ 16 / (1 - x ^ 2)) x := by
      intro x hx
      have hp : HasDerivAt (fun t : ℝ => (25 / 204 : ℝ) * t ^ 17) ((25 / 12 : ℝ) * x ^ 16) x := by
        convert (hasDerivAt_pow 17 x).const_mul (25 / 204 : ℝ) using 1; ring
      exact hp.fun_sub (hd_rem x hx)
    have hm := monotoneOn_of_hasDerivAt_nonneg hd_sl (fun x ⟨hx0, hx1⟩ => by
      have hden : (0 : ℝ) < 1 - x ^ 2 := by nlinarith
      have h24 : (24 / 25 : ℝ) ≤ 1 - x ^ 2 := by nlinarith
      have hle : 2 * x ^ 16 / (1 - x ^ 2) ≤ (25 / 12 : ℝ) * x ^ 16 :=
        (div_le_iff₀ hden).2 (by nlinarith [pow_nonneg (le_of_lt hx0) 16])
      linarith)
    have := hm ⟨le_rfl, by norm_num⟩ ⟨hz0, hz1⟩ hz0
    have hsl0 : slack 0 = 0 := by dsimp only [slack]; rw [hrem0]; ring
    dsimp only [slack, rem] at this hsl0; linarith

theorem log2_bounds :
    (LN2_LO : ℝ) / (SCALE : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (LN2_HI : ℝ) / (SCALE : ℝ) := by
  have hlog : Real.log 2 = 3 * Real.log ((1 + (1 : ℝ) / 9) / (1 - (1 : ℝ) / 9)) +
      Real.log ((1 + (3 : ℝ) / 253) / (1 - (3 : ℝ) / 253)) := by
    have hsplit : (2 : ℝ) = ((1 + (1 : ℝ) / 9) / (1 - (1 : ℝ) / 9)) ^ 3 *
        ((1 + (3 : ℝ) / 253) / (1 - (3 : ℝ) / 253)) := by norm_num
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have e1 := log_ratio_enclosure (z := (1 : ℝ) / 9) (by norm_num) (by norm_num)
  have e2 := log_ratio_enclosure (z := (3 : ℝ) / 253) (by norm_num) (by norm_num)
  rw [hlog]
  simp only [oddAtanhSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at e1 e2
  unfold LN2_LO LN2_HI SCALE
  constructor <;> norm_num at e1 e2 ⊢ <;> linarith


private lemma reduceLog_invariant : ∀ fuel p q k0, 0 < p → 0 < q →
    let (num, den, k) := reduceLog fuel p q k0
    0 < num ∧ 0 < den ∧
    Real.log ((p : ℝ) / (q : ℝ)) =
      Real.log ((num : ℝ) / (den : ℝ)) + ((k - k0 : Int) : ℝ) * Real.log 2
  | 0, p, q, k0, hp, hq => by simp [reduceLog, hp, hq]
  | fuel + 1, p, q, k0, hp, hq => by
    dsimp only [reduceLog]
    have hpq : (p : ℝ) / (q : ℝ) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    split_ifs with h1 h2
    · have ih := reduceLog_invariant fuel (2 * p) q (k0 - 1) (by omega) hq
      rcases hred : reduceLog fuel (2 * p) q (k0 - 1) with ⟨num, den, k⟩
      rw [hred] at ih; dsimp only at ih ⊢
      refine ⟨ih.1, ih.2.1, ?_⟩
      have hlog : Real.log (((2 * p : Nat) : ℝ) / (q : ℝ)) =
          Real.log ((p : ℝ) / (q : ℝ)) + Real.log 2 := by
        rw [show ((2 * p : Nat) : ℝ) / (q : ℝ) = 2 * ((p : ℝ) / (q : ℝ)) by push_cast; ring,
            Real.log_mul (by norm_num) hpq]; ring
      have hk : ((k - (k0 - 1) : Int) : ℝ) = ((k - k0 : Int) : ℝ) + 1 := by push_cast; ring
      have hih := ih.2.2; rw [hk] at hih; linarith
    · have ih := reduceLog_invariant fuel p (2 * q) (k0 + 1) hp (by omega)
      rcases hred : reduceLog fuel p (2 * q) (k0 + 1) with ⟨num, den, k⟩
      rw [hred] at ih; dsimp only at ih ⊢
      refine ⟨ih.1, ih.2.1, ?_⟩
      have hlog : Real.log ((p : ℝ) / ((2 * q : Nat) : ℝ)) =
          Real.log ((p : ℝ) / (q : ℝ)) - Real.log 2 := by
        rw [show (p : ℝ) / ((2 * q : Nat) : ℝ) = ((p : ℝ) / (q : ℝ)) / 2 by push_cast; ring,
            Real.log_div hpq (by norm_num)]
      have hk : ((k - (k0 + 1) : Int) : ℝ) = ((k - k0 : Int) : ℝ) - 1 := by push_cast; ring
      have hih := ih.2.2; rw [hk] at hih; linarith
    · simp [hp, hq]

private lemma atanhLoop_invariant {a b : Nat} (hb : 0 < b) :
    ∀ (steps m tLo tHi sumLo sumHi : Nat), 1 ≤ m →
      (tLo : ℝ) / (SCALE : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ (2 * m - 1) →
      ((a : ℝ) / (b : ℝ)) ^ (2 * m - 1) ≤ (tHi : ℝ) / (SCALE : ℝ) →
      let z : ℝ := (a : ℝ) / (b : ℝ)
      let res := atanhLoop steps m (a * a) (b * b) tLo tHi sumLo sumHi
      (res.1 : ℝ) / (SCALE : ℝ) - (sumLo : ℝ) / (SCALE : ℝ) ≤
        ∑ j ∈ Finset.range steps, z ^ (2 * (m + j) + 1) / ((2 * (m + j) + 1 : Nat) : ℝ) ∧
      ∑ j ∈ Finset.range steps, z ^ (2 * (m + j) + 1) / ((2 * (m + j) + 1 : Nat) : ℝ) ≤
        (res.2 : ℝ) / (SCALE : ℝ) - (sumHi : ℝ) / (SCALE : ℝ)
  | 0, m, tLo, tHi, sumLo, sumHi, _, _, _ => by
    simp [atanhLoop]
  | steps + 1, m, tLo, tHi, sumLo, sumHi, hm, htLo, htHi => by
    intro z
    dsimp only [atanhLoop]
    have hS := SCALE_pos
    have hb2 : 0 < b * b := Nat.mul_pos hb hb
    have hd : 0 < 2 * m + 1 := by omega
    have hpow : z ^ (2 * m + 1) = z ^ (2 * m - 1) * (((a * a : Nat) : ℝ) / ((b * b : Nat) : ℝ)) := by
      dsimp only [z]
      rw [show 2 * m + 1 = (2 * m - 1) + 2 by omega, pow_add]; push_cast; ring
    let tLo' := (tLo * (a * a)) / (b * b)
    let tHi' := natCdiv (tHi * (a * a)) (b * b)
    have htLo' : (tLo' : ℝ) / (SCALE : ℝ) ≤ z ^ (2 * m + 1) := by
      have h1 := div_le_div_of_nonneg_right (nat_div_le_div (tLo * (a * a)) (b * b) hb2) (le_of_lt hS)
      rw [show ((tLo * (a * a) : Nat) : ℝ) / ((b * b : Nat) : ℝ) / (SCALE : ℝ) =
          ((tLo : ℝ) / (SCALE : ℝ)) * (((a * a : Nat) : ℝ) / ((b * b : Nat) : ℝ)) by push_cast; ring] at h1
      exact le_trans h1 (by rw [hpow]; exact mul_le_mul_of_nonneg_right htLo (by positivity))
    have htHi' : z ^ (2 * m + 1) ≤ (tHi' : ℝ) / (SCALE : ℝ) := by
      have h1 := div_le_div_of_nonneg_right (div_le_natCdiv (tHi * (a * a)) (b * b) hb2) (le_of_lt hS)
      rw [show ((tHi * (a * a) : Nat) : ℝ) / ((b * b : Nat) : ℝ) / (SCALE : ℝ) =
          ((tHi : ℝ) / (SCALE : ℝ)) * (((a * a : Nat) : ℝ) / ((b * b : Nat) : ℝ)) by push_cast; ring] at h1
      exact le_trans (by rw [hpow]; exact mul_le_mul_of_nonneg_right htHi (by positivity)) h1
    have htermLo : ((tLo' / (2 * m + 1) : Nat) : ℝ) / (SCALE : ℝ) ≤
        z ^ (2 * m + 1) / ((2 * m + 1 : Nat) : ℝ) := by
      have h1 := div_le_div_of_nonneg_right (nat_div_le_div tLo' (2 * m + 1) hd) (le_of_lt hS)
      rw [show (tLo' : ℝ) / ((2 * m + 1 : Nat) : ℝ) / (SCALE : ℝ) =
          ((tLo' : ℝ) / (SCALE : ℝ)) / ((2 * m + 1 : Nat) : ℝ) by ring] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right htLo' (by positivity))
    have htermHi : z ^ (2 * m + 1) / ((2 * m + 1 : Nat) : ℝ) ≤
        (natCdiv tHi' (2 * m + 1) : ℝ) / (SCALE : ℝ) := by
      have h1 := div_le_div_of_nonneg_right (div_le_natCdiv tHi' (2 * m + 1) hd) (le_of_lt hS)
      rw [show (tHi' : ℝ) / ((2 * m + 1 : Nat) : ℝ) / (SCALE : ℝ) =
          ((tHi' : ℝ) / (SCALE : ℝ)) / ((2 * m + 1 : Nat) : ℝ) by ring] at h1
      exact le_trans (div_le_div_of_nonneg_right htHi' (by positivity)) h1
    have htLo'_m1 : (tLo' : ℝ) / (SCALE : ℝ) ≤ z ^ (2 * (m + 1) - 1) := by
      simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using htLo'
    have htHi'_m1 : z ^ (2 * (m + 1) - 1) ≤ (tHi' : ℝ) / (SCALE : ℝ) := by
      simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using htHi'
    have ih := atanhLoop_invariant hb steps (m + 1) tLo' tHi'
      (sumLo + tLo' / (2 * m + 1)) (sumHi + natCdiv tHi' (2 * m + 1)) (by omega) htLo'_m1 htHi'_m1
    have hsum_shift :
        ∑ j ∈ Finset.range (steps + 1), z ^ (2 * (m + j) + 1) / ((2 * (m + j) + 1 : Nat) : ℝ) =
        z ^ (2 * m + 1) / ((2 * m + 1 : Nat) : ℝ) +
        ∑ j ∈ Finset.range steps, z ^ (2 * (m + 1 + j) + 1) / ((2 * (m + 1 + j) + 1 : Nat) : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [add_zero, add_comm, add_left_comm]
    rw [hsum_shift]
    dsimp only at ih ⊢
    constructor
    · have hadd : ((sumLo + tLo' / (2 * m + 1) : Nat) : ℝ) / (SCALE : ℝ) =
          (sumLo : ℝ) / (SCALE : ℝ) + ((tLo' / (2 * m + 1) : Nat) : ℝ) / (SCALE : ℝ) := by
        push_cast; ring
      linarith [ih.1, htermLo]
    · have hadd : ((sumHi + natCdiv tHi' (2 * m + 1) : Nat) : ℝ) / (SCALE : ℝ) =
          (sumHi : ℝ) / (SCALE : ℝ) + (natCdiv tHi' (2 * m + 1) : ℝ) / (SCALE : ℝ) := by
        push_cast; ring
      linarith [ih.2, htermHi]


theorem logBoundsNat_sound {p q : Nat} {lo hi : Int}
    (h : logBoundsNat p q = some (lo, hi)) :
    0 < p ∧ 0 < q ∧
    (lo : ℝ) / (SCALE : ℝ) ≤ Real.log ((p : ℝ) / (q : ℝ)) ∧
    Real.log ((p : ℝ) / (q : ℝ)) ≤ (hi : ℝ) / (SCALE : ℝ) := by
  unfold logBoundsNat at h
  by_cases hpq : (p == 0 || q == 0) = true
  · simp [hpq] at h
  have hp : 0 < p := by
    have : p ≠ 0 := fun h0 => by simp [h0] at hpq
    omega
  have hq : 0 < q := by
    have : q ≠ 0 := fun h0 => by simp [h0] at hpq
    omega
  simp only [hpq, Bool.false_eq_true, ↓reduceIte] at h
  have hspec := reduceLog_invariant 64 p q 0 hp hq
  rcases hred : reduceLog 64 p q 0 with ⟨num, den, k⟩
  rw [hred] at h hspec; dsimp only at h hspec
  obtain ⟨hnum, hden, hlog_eq⟩ := hspec
  rw [sub_zero] at hlog_eq
  by_cases hrange : (decide (2 * den ≤ 3 * num) && decide (3 * num ≤ 4 * den)) = true
  · simp only [hrange, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
    set a := if num < den then den - num else num - den
    set b := num + den
    have hb : 0 < b := by omega
    have ha5 : 5 * a ≤ b := by dsimp only [a, b]; split_ifs <;> omega
    set z : ℝ := (a : ℝ) / (b : ℝ)
    have hz0 : 0 ≤ z := by positivity
    have hz1 : z ≤ 1 / 5 := (div_le_div_iff₀ (Nat.cast_pos.mpr hb) (by norm_num)).2 <| by
      have : (5 : ℝ) * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast ha5
      linarith
    have hS := SCALE_pos
    set tLo0 := (SCALE * a) / b
    set tHi0 := natCdiv (SCALE * a) b
    have hmulz : ((SCALE * a : Nat) : ℝ) / (b : ℝ) / (SCALE : ℝ) = z := by
      dsimp only [z]; push_cast; field_simp
    have ht0Lo : (tLo0 : ℝ) / (SCALE : ℝ) ≤ z ^ 1 := by
      rw [pow_one, ← hmulz]; exact div_le_div_of_nonneg_right (nat_div_le_div (SCALE * a) b hb) (le_of_lt hS)
    have ht0Hi : z ^ 1 ≤ (tHi0 : ℝ) / (SCALE : ℝ) := by
      rw [pow_one, ← hmulz]; exact div_le_div_of_nonneg_right (div_le_natCdiv (SCALE * a) b hb) (le_of_lt hS)
    have hloop := atanhLoop_invariant hb 7 1 tLo0 tHi0 tLo0 tHi0 (by omega) ht0Lo ht0Hi
    set loopRes := atanhLoop 7 1 (a * a) (b * b) tLo0 tHi0 tLo0 tHi0
    have hodd8 : oddAtanhSum 8 z =
        2 * (z + ∑ j ∈ Finset.range 7, z ^ (2 * (1 + j) + 1) / ((2 * (1 + j) + 1 : Nat) : ℝ)) := by
      unfold oddAtanhSum
      rw [Finset.sum_range_succ']
      congr 1; simp [add_comm]
    have hsum_lo : (2 * loopRes.1 : ℝ) / (SCALE : ℝ) ≤ oddAtanhSum 8 z := by
      rw [hodd8, mul_div_assoc]; dsimp only [loopRes, z] at hloop ht0Lo ⊢; rw [pow_one] at ht0Lo; linarith [hloop.1]
    have hsum_hi : oddAtanhSum 8 z ≤ (2 * loopRes.2 : ℝ) / (SCALE : ℝ) := by
      rw [hodd8, mul_div_assoc]; dsimp only [loopRes, z] at hloop ht0Hi ⊢; rw [pow_one] at ht0Hi; linarith [hloop.2]
    have hlog_z := log_ratio_enclosure hz0 hz1
    have hrem : (25 / 204 : ℝ) * z ^ 17 ≤ (20 : ℝ) / (SCALE : ℝ) := by
      have := pow_le_pow_left₀ hz0 hz1 17; unfold SCALE; nlinarith
    set lyPair : Int × Int :=
      if num < den then (-Int.ofNat (2 * loopRes.2 + 20), -Int.ofNat (2 * loopRes.1))
      else (Int.ofNat (2 * loopRes.1), Int.ofNat (2 * loopRes.2 + 20))
    have hly : (lyPair.1 : ℝ) / (SCALE : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) ∧
        Real.log ((num : ℝ) / (den : ℝ)) ≤ (lyPair.2 : ℝ) / (SCALE : ℝ) := by
      have hnum' : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr hnum
      have hden' : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
      have h1mz : (1 : ℝ) - z ≠ 0 := by linarith
      by_cases hlt : num < den
      · have hlyeq : lyPair = (-Int.ofNat (2 * loopRes.2 + 20), -Int.ofNat (2 * loopRes.1)) := by
          dsimp only [lyPair]; simp only [hlt, ↓reduceIte]
        have ha_eq : (a : ℝ) = (den : ℝ) - (num : ℝ) := by
          dsimp only [a]; simp only [hlt, ↓reduceIte]; rw [Nat.cast_sub (le_of_lt hlt)]
        have hrat : (1 + z) / (1 - z) = (den : ℝ) / (num : ℝ) := by
          dsimp only [z, b]; rw [ha_eq]; push_cast
          have : (num : ℝ) + (den : ℝ) - ((den : ℝ) - (num : ℝ)) ≠ 0 := by linarith
          field_simp; ring
        have hlneg : Real.log ((num : ℝ) / (den : ℝ)) = -Real.log ((1 + z) / (1 - z)) := by
          rw [hrat, Real.log_div (ne_of_gt hnum') (ne_of_gt hden'),
              Real.log_div (ne_of_gt hden') (ne_of_gt hnum')]; ring
        rw [hlyeq, hlneg]; dsimp only
        have hc1 : ((-Int.ofNat (2 * loopRes.2 + 20) : Int) : ℝ) / (SCALE : ℝ) =
            -(2 * (loopRes.2 : ℝ) / (SCALE : ℝ) + 20 / (SCALE : ℝ)) := by
          simp only [Int.ofNat_eq_natCast]; push_cast; ring
        have hc2 : ((-Int.ofNat (2 * loopRes.1) : Int) : ℝ) / (SCALE : ℝ) =
            -(2 * (loopRes.1 : ℝ) / (SCALE : ℝ)) := by
          simp only [Int.ofNat_eq_natCast]; push_cast; ring
        rw [hc1, hc2]
        constructor <;> linarith [hlog_z.1, hlog_z.2, hsum_lo, hsum_hi, hrem]
      · have hlyeq : lyPair = (Int.ofNat (2 * loopRes.1), Int.ofNat (2 * loopRes.2 + 20)) := by
          dsimp only [lyPair]; simp only [hlt, ↓reduceIte]
        have ha_eq : (a : ℝ) = (num : ℝ) - (den : ℝ) := by
          dsimp only [a]; simp only [hlt, ↓reduceIte]; rw [Nat.cast_sub (by omega)]
        have hrat : (1 + z) / (1 - z) = (num : ℝ) / (den : ℝ) := by
          dsimp only [z, b]; rw [ha_eq]; push_cast
          have : (num : ℝ) + (den : ℝ) - ((num : ℝ) - (den : ℝ)) ≠ 0 := by linarith
          field_simp; ring
        rw [hlyeq, ← hrat]; dsimp only
        have hc1 : ((Int.ofNat (2 * loopRes.1) : Int) : ℝ) / (SCALE : ℝ) =
            2 * (loopRes.1 : ℝ) / (SCALE : ℝ) := by
          simp only [Int.ofNat_eq_natCast]; push_cast; ring
        have hc2 : ((Int.ofNat (2 * loopRes.2 + 20) : Int) : ℝ) / (SCALE : ℝ) =
            2 * (loopRes.2 : ℝ) / (SCALE : ℝ) + 20 / (SCALE : ℝ) := by
          simp only [Int.ofNat_eq_natCast]; push_cast; ring
        rw [hc1, hc2]
        constructor <;> linarith [hlog_z.1, hlog_z.2, hsum_lo, hsum_hi, hrem]
    have hl2 := log2_bounds
    refine ⟨hp, hq, ?_⟩
    rw [hlog_eq]
    by_cases hk : k ≥ 0
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast; simp only [add_div, mul_div_assoc]
      exact ⟨by linarith [hly.1, mul_le_mul_of_nonneg_left hl2.1 hk'],
             by linarith [hly.2, mul_le_mul_of_nonneg_left hl2.2 hk']⟩
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
      push_cast; simp only [add_div, mul_div_assoc]
      exact ⟨by linarith [hly.1, mul_le_mul_of_nonpos_left hl2.2 hk'],
             by linarith [hly.2, mul_le_mul_of_nonpos_left hl2.1 hk']⟩
  · simp [hrange] at h

theorem binEntBoundsNat_sound {p q lo hi : Nat}
    (h : binEntBoundsNat p q = some (lo, hi)) :
    0 < p ∧ p < q ∧
    (lo : ℝ) / (SCALE : ℝ) ≤ binEnt ((p : ℝ) / (q : ℝ)) ∧
    binEnt ((p : ℝ) / (q : ℝ)) ≤ (hi : ℝ) / (SCALE : ℝ) := by
  unfold binEntBoundsNat at h
  by_cases hpq : (p == 0 || decide (p ≥ q)) = true
  · simp [hpq] at h
  have hp : 0 < p := by
    have : p ≠ 0 := fun h0 => by simp [h0] at hpq
    omega
  have hlt : p < q := by
    have : ¬ (p ≥ q) := fun hg => by simp [hg] at hpq
    omega
  have hq : 0 < q := by omega
  simp only [hpq, Bool.false_eq_true, ↓reduceIte] at h
  rcases h1 : logBoundsNat q p with _ | ⟨l1Lo, l1Hi⟩
  · simp [h1] at h
  rcases h2 : logBoundsNat q (q - p) with _ | ⟨l2Lo, l2Hi⟩
  · simp [h1, h2] at h
  simp only [h1, h2] at h
  by_cases hnn : (decide (l1Lo ≥ 0) && decide (l2Lo ≥ 0) && decide (l1Hi ≥ 0) && decide (l2Hi ≥ 0)) = true
  · simp only [hnn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnn
    obtain ⟨⟨⟨h1l, h2l⟩, h1h⟩, h2h⟩ := hnn
    rcases h with ⟨rfl, rfl⟩
    have hb1 := logBoundsNat_sound h1
    have hb2 := logBoundsNat_sound h2
    have hS := SCALE_pos
    have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hp' : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hqp' : (0 : ℝ) < ((q - p : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbe : binEnt ((p : ℝ) / (q : ℝ)) =
        ((p : ℝ) / (q : ℝ)) * Real.log ((q : ℝ) / (p : ℝ)) +
        (((q - p : Nat) : ℝ) / (q : ℝ)) * Real.log ((q : ℝ) / ((q - p : Nat) : ℝ)) := by
      unfold binEnt nml
      rw [show 1 - (p : ℝ) / (q : ℝ) = ((q - p : Nat) : ℝ) / (q : ℝ) by
            rw [Nat.cast_sub (le_of_lt hlt)]; field_simp,
          Real.log_div (ne_of_gt hp') (ne_of_gt hq'),
          Real.log_div (ne_of_gt hq') (ne_of_gt hp'),
          Real.log_div (ne_of_gt hqp') (ne_of_gt hq'),
          Real.log_div (ne_of_gt hq') (ne_of_gt hqp')]; ring
    refine ⟨hp, hlt, ?_, ?_⟩
    · rw [hbe]; push_cast; rw [add_div]
      have hterm : ∀ (c : Nat) (l : Int) (hl : 0 ≤ l) (r : ℝ),
          (l : ℝ) / (SCALE : ℝ) ≤ r →
          (((c * l.toNat / q : Nat) : ℝ) / (SCALE : ℝ)) ≤ ((c : ℝ) / (q : ℝ)) * r := by
        intro c l hl r hlr
        have hd := div_le_div_of_nonneg_right (nat_div_le_div (c * l.toNat) q hq) (le_of_lt hS)
        rw [show ((c * l.toNat : Nat) : ℝ) / (q : ℝ) / (SCALE : ℝ) =
            ((c : ℝ) / (q : ℝ)) * ((l : ℝ) / (SCALE : ℝ)) by
              push_cast; rw [nat_cast_toNat hl]; ring] at hd
        exact le_trans hd (mul_le_mul_of_nonneg_left hlr (by positivity))
      linarith [hterm p l1Lo h1l _ hb1.2.2.1, hterm (q - p) l2Lo h2l _ hb2.2.2.1]
    · rw [hbe]; push_cast; rw [add_div]
      have hterm : ∀ (c : Nat) (l : Int) (hl : 0 ≤ l) (r : ℝ),
          r ≤ (l : ℝ) / (SCALE : ℝ) →
          ((c : ℝ) / (q : ℝ)) * r ≤ (natCdiv (c * l.toNat) q : ℝ) / (SCALE : ℝ) := by
        intro c l hl r hlr
        have hd := div_le_div_of_nonneg_right (div_le_natCdiv (c * l.toNat) q hq) (le_of_lt hS)
        rw [show ((c * l.toNat : Nat) : ℝ) / (q : ℝ) / (SCALE : ℝ) =
            ((c : ℝ) / (q : ℝ)) * ((l : ℝ) / (SCALE : ℝ)) by
              push_cast; rw [nat_cast_toNat hl]; ring] at hd
        exact le_trans (mul_le_mul_of_nonneg_left hlr (by positivity)) hd
      linarith [hterm p l1Hi h1h _ hb1.2.2.2, hterm (q - p) l2Hi h2h _ hb2.2.2.2]
  · simp [hnn] at h

theorem hpBoundsNat_sound {p q : Nat} {lo hi : Int}
    (h : hpBoundsNat p q = some (lo, hi)) :
    0 < p ∧ p < q ∧
    (lo : ℝ) / (SCALE : ℝ) ≤ Real.log ((1 - (p : ℝ) / (q : ℝ)) / ((p : ℝ) / (q : ℝ))) ∧
    Real.log ((1 - (p : ℝ) / (q : ℝ)) / ((p : ℝ) / (q : ℝ))) ≤ (hi : ℝ) / (SCALE : ℝ) := by
  unfold hpBoundsNat at h
  by_cases hpq : (p == 0 || decide (p ≥ q)) = true
  · simp [hpq] at h
  have hp : 0 < p := by
    have : p ≠ 0 := fun h0 => by simp [h0] at hpq
    omega
  have hlt : p < q := by
    have : ¬ (p ≥ q) := fun hg => by simp [hg] at hpq
    omega
  simp only [hpq, Bool.false_eq_true, ↓reduceIte] at h
  have hb := logBoundsNat_sound h
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (1 - (p : ℝ) / (q : ℝ)) / ((p : ℝ) / (q : ℝ)) = ((q - p : Nat) : ℝ) / (p : ℝ) by
    rw [Nat.cast_sub (le_of_lt hlt)]; field_simp]
  exact ⟨hp, hlt, hb.2.2.1, hb.2.2.2⟩

theorem checkU2Witness_sound {p q v : Nat} (hp : 0 < p) (hlt : p < q)
    (h : checkU2Witness p q v = true) :
    (v : ℝ) / (SCALE : ℝ) ≤ Real.sqrt (binEnt (P70 ((p : ℝ) / (q : ℝ)) ((p : ℝ) / (q : ℝ)))) := by
  unfold checkU2Witness q70Frac at h; dsimp only at h
  set num := (q - p) * (q - p) * (100 * q * q + 49 * p * p)
  set den := 100 * q * q * q * q
  rcases hb : binEntBoundsNat num den with _ | ⟨hqLo, _⟩
  · simp [hb] at h
  simp only [hb, decide_eq_true_eq] at h
  have hbe := binEntBoundsNat_sound hb
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show P70 ((p : ℝ) / (q : ℝ)) ((p : ℝ) / (q : ℝ)) = (num : ℝ) / (den : ℝ) by
    unfold P70 f70; dsimp only [num, den]; push_cast; rw [Nat.cast_sub (le_of_lt hlt)]; field_simp; ring]
  have hS := SCALE_pos
  have hv : ((v : ℝ) ^ 2) ≤ (SCALE : ℝ) * (hqLo : ℝ) := by
    have : ((v * v : Nat) : ℝ) ≤ ((SCALE * hqLo : Nat) : ℝ) := by exact_mod_cast h
    push_cast at this; nlinarith
  have hsq : ((v : ℝ) / (SCALE : ℝ)) ^ 2 ≤ binEnt ((num : ℝ) / (den : ℝ)) :=
    le_trans (by rw [div_pow, div_le_div_iff₀ (pow_pos hS 2) hS]; nlinarith) hbe.2.2.1
  simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (v : ℝ) / (SCALE : ℝ))] using Real.sqrt_le_sqrt hsq

end C6a
