module

public import UnionClosedLowerBound.LogEnclosures
public import UnionClosedLowerBound.RectangleCover
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv


@[expose] public section

section KernelInequality

namespace C6a


noncomputable def betaC : ℝ := (189 : ℝ) / 1000
noncomputable def lamC : ℝ := (16205 : ℝ) / 10000
noncomputable def cC : ℝ := (38288 : ℝ) / 100000
noncomputable def tRC : ℝ := (TR_NUM : ℝ) / (TR_DEN : ℝ)

noncomputable def u2 (s : ℝ) : ℝ := Real.sqrt (binEnt (P70 s s))

noncomputable def M_ker (s t : ℝ) : ℝ :=
  (1 - betaC) * binEnt ((1 - s) * (1 - t)) +
  betaC * (u2 s * u2 t) +
  (lamC / 2) * ((s - cC) * binEnt t + (t - cC) * binEnt s) -
  (binEnt s + binEnt t) / 2

lemma M_ker_symm (s t : ℝ) : M_ker s t = M_ker t s := by
  unfold M_ker
  have h1 : (1 - s) * (1 - t) = (1 - t) * (1 - s) := by ring
  rw [h1]; ring

lemma u2_nonneg (s : ℝ) : 0 ≤ u2 s := Real.sqrt_nonneg _

lemma tRC_eq : tRC = cC + 1 / lamC := by
  unfold tRC TR_NUM TR_DEN cC lamC; norm_num

lemma tRC_lt_one : tRC < 1 := by
  unfold tRC TR_NUM TR_DEN; norm_num

lemma sMin_lt_tRC : (1 : ℝ) / (S_MIN_DEN : ℝ) < tRC := by
  unfold S_MIN_DEN tRC TR_NUM TR_DEN; norm_num


lemma binEnt_chord_ge {a x b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hax : a ≤ x) (hxb : x ≤ b) :
    ((b - x) / (b - a)) * binEnt a + ((x - a) / (b - a)) * binEnt b ≤ binEnt x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let w : Bool → ℝ := fun c => if c then (b - x) / (b - a) else (x - a) / (b - a)
  let p : Bool → ℝ := fun c => if c then a else b
  have hw0 : ∀ i ∈ (Finset.univ : Finset Bool), 0 ≤ w i := by
    intro i _; cases i <;> dsimp only [w] <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact div_nonneg (by linarith) (le_of_lt hba)
    · exact div_nonneg (by linarith) (le_of_lt hba)
  have hw1 : ∑ i ∈ (Finset.univ : Finset Bool), w i = 1 := by
    rw [Fintype.sum_bool]
    dsimp only [w]; simp only [↓reduceIte, Bool.false_eq_true]
    field_simp; ring
  have hp0 : ∀ i ∈ (Finset.univ : Finset Bool), 0 ≤ p i := by
    intro i _; cases i <;> dsimp only [p] <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  have hp1 : ∀ i ∈ (Finset.univ : Finset Bool), p i ≤ 1 := by
    intro i _; cases i <;> dsimp only [p] <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  have hj := binEnt_jensen Finset.univ w p hw0 hw1 hp0 hp1
  rw [Fintype.sum_bool, Fintype.sum_bool] at hj
  dsimp only [w, p] at hj
  simp only [↓reduceIte, Bool.false_eq_true] at hj
  have hcomb : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by
    field_simp; ring
  rw [hcomb] at hj
  linarith

lemma binEnt_mul_ge {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - s) * binEnt t ≤ binEnt ((1 - s) * (1 - t)) := by
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simp [binEnt_one, binEnt_zero]
  have hch := binEnt_chord_ge (a := 0) (x := (1 - s) * (1 - t)) (b := 1 - t)
    le_rfl (by linarith) (by linarith) (by nlinarith) (by nlinarith)
  rw [binEnt_zero, binEnt_symm] at hch
  have h1t : (1 - t) ≠ 0 := by linarith
  have hsimp : ((1 - s) * (1 - t) - 0) / (1 - t - 0) = 1 - s := by
    field_simp; ring
  rw [hsimp] at hch
  linarith

lemma binEnt_tangent_le {m x : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binEnt x ≤ binEnt m + Real.log ((1 - m) / m) * (x - m) := by
  have h1m : 0 < 1 - m := by linarith
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · rw [binEnt_zero]
    unfold binEnt nml
    rw [Real.log_div (ne_of_gt h1m) (ne_of_gt hm0)]
    have hlog1m : Real.log (1 - m) ≤ 0 := Real.log_nonpos (le_of_lt h1m) (by linarith)
    nlinarith
  rcases eq_or_lt_of_le hx1 with rfl | hx1'
  · rw [binEnt_one]
    unfold binEnt nml
    rw [Real.log_div (ne_of_gt h1m) (ne_of_gt hm0)]
    have hlogm : Real.log m ≤ 0 := Real.log_nonpos (le_of_lt hm0) (by linarith)
    nlinarith
  have h1x : 0 < 1 - x := by linarith
  have hkl1 : Real.log (m / x) ≤ m / x - 1 := Real.log_le_sub_one_of_pos (div_pos hm0 hx0')
  have hkl2 : Real.log ((1 - m) / (1 - x)) ≤ (1 - m) / (1 - x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1m h1x)
  have h1 : x * Real.log (m / x) ≤ m - x := by
    have := mul_le_mul_of_nonneg_left hkl1 (le_of_lt hx0')
    have heq : x * (m / x - 1) = m - x := by field_simp
    rwa [heq] at this
  have h2 : (1 - x) * Real.log ((1 - m) / (1 - x)) ≤ (1 - m) - (1 - x) := by
    have := mul_le_mul_of_nonneg_left hkl2 (le_of_lt h1x)
    have heq : (1 - x) * ((1 - m) / (1 - x) - 1) = (1 - m) - (1 - x) := by field_simp
    rwa [heq] at this
  have hsum : x * Real.log (m / x) + (1 - x) * Real.log ((1 - m) / (1 - x)) ≤ 0 := by linarith
  unfold binEnt nml
  rw [Real.log_div (ne_of_gt h1m) (ne_of_gt hm0)]
  rw [Real.log_div (ne_of_gt hm0) (ne_of_gt hx0'),
      Real.log_div (ne_of_gt h1m) (ne_of_gt h1x)] at hsum
  linarith

lemma binEnt_mono_half {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEnt x ≤ binEnt y := by
  rcases eq_or_lt_of_le hxy with rfl | hxy'
  · exact le_rfl
  have hch2 := binEnt_chord_ge (a := x) (x := y) (b := 1 - x) hx0 (by linarith) (by linarith)
    (le_of_lt hxy') (by linarith)
  rw [binEnt_symm] at hch2
  have hden : (1 - x - x) ≠ 0 := by linarith
  have hsum : (1 - x - y) / (1 - x - x) + (y - x) / (1 - x - x) = 1 := by
    field_simp; ring
  have hlhs : (1 - x - y) / (1 - x - x) * binEnt x + (y - x) / (1 - x - x) * binEnt x = binEnt x := by
    rw [← add_mul, hsum, one_mul]
  linarith

lemma binEnt_elementary_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * Real.log (1 / x) + x * (1 - x) ≤ binEnt x ∧
    binEnt x ≤ x * Real.log (1 / x) + x := by
  have h1x : 0 < 1 - x := by linarith
  have hlog_x : Real.log (1 / x) = -Real.log x := by rw [Real.log_div one_ne_zero (ne_of_gt hx0), Real.log_one, zero_sub]
  have h1 : Real.log (1 - x) ≤ -x := by
    have := Real.log_le_sub_one_of_pos h1x
    linarith
  have h2 : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos h1x)
  have h2' : -Real.log (1 - x) ≤ x / (1 - x) := by
    rw [Real.log_div one_ne_zero (ne_of_gt h1x), Real.log_one, zero_sub] at h2
    have heq : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
    rwa [heq] at h2
  have hmul1 : x * (1 - x) ≤ -(1 - x) * Real.log (1 - x) := by nlinarith
  have hmul2 : -(1 - x) * Real.log (1 - x) ≤ x := by
    have := mul_le_mul_of_nonneg_left h2' (le_of_lt h1x)
    have heq : (1 - x) * (x / (1 - x)) = x := by field_simp
    rw [heq] at this
    linarith
  unfold binEnt nml
  rw [hlog_x]
  constructor <;> linarith


private noncomputable def q70 (s : ℝ) : ℝ := P70 s s
private noncomputable def q70' (s : ℝ) : ℝ :=
  -2 * (1 - s) + ((49 : ℝ) / 50) * s * (1 - s) * (1 - 2 * s)
private noncomputable def q70'' (s : ℝ) : ℝ :=
  2 + ((49 : ℝ) / 50) * (1 - 6 * s + 6 * s ^ 2)

private lemma q70_eq_poly (s : ℝ) :
    q70 s = (1 - s) ^ 2 + ((49 : ℝ) / 100) * s ^ 2 * (1 - s) ^ 2 := by
  unfold q70 P70 f70; ring

private lemma hasDerivAt_q70 (s : ℝ) : HasDerivAt q70 (q70' s) s := by
  have hfun : q70 = fun x : ℝ =>
      (1 - x) * (1 - x) + ((49 : ℝ) / 100) * (x * x) * ((1 - x) * (1 - x)) := by
    funext x; rw [q70_eq_poly]; ring
  rw [hfun]
  have h1m : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
  have hsq1 := h1m.fun_mul h1m
  have hsq2 := (hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)
  have hprod := (hsq2.const_mul ((49 : ℝ) / 100)).fun_mul hsq1
  convert hsq1.fun_add hprod using 1
  unfold q70'; ring

private lemma hasDerivAt_q70' (s : ℝ) : HasDerivAt q70' (q70'' s) s := by
  have hfun : q70' = fun x : ℝ =>
      -2 * (1 - x) + ((49 : ℝ) / 50) * (x - 3 * x ^ 2 + 2 * x ^ 3) := by
    funext x; unfold q70'; ring
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ => -2 * (1 - x)) 2 s := by
    have := ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).const_mul (-2 : ℝ)
    convert this using 1; ring
  have h2 : HasDerivAt (fun x : ℝ => x - 3 * x ^ 2 + 2 * x ^ 3) (1 - 6 * s + 6 * s ^ 2) s := by
    have ha := hasDerivAt_id' s
    have hb : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (6 * s) s := by
      have := (hasDerivAt_pow 2 s).const_mul (3 : ℝ); convert this using 1; ring
    have hc : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (6 * s ^ 2) s := by
      have := (hasDerivAt_pow 3 s).const_mul (2 : ℝ); convert this using 1; ring
    exact (ha.fun_sub hb).fun_add hc
  convert h1.fun_add (h2.const_mul ((49 : ℝ) / 50)) using 1
  unfold q70''; ring

private lemma hasDerivAt_binEnt_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEnt (Real.log ((1 - x) / x)) x := by
  have h1x : 0 < 1 - x := by linarith
  have hfun : binEnt = fun t : ℝ => -(t * Real.log t) + -((1 - t) * Real.log (1 - t)) := by
    funext t; unfold binEnt nml; rfl
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ => -(t * Real.log t)) (-(Real.log x + 1)) x := by
    have h := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log (ne_of_gt hx0))
    convert h.fun_neg using 1
    field_simp
  have hd2 : HasDerivAt (fun t : ℝ => -((1 - t) * Real.log (1 - t))) (Real.log (1 - x) + 1) x := by
    have h1m : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    have hlog := h1m.log (ne_of_gt h1x)
    have h := h1m.fun_mul hlog
    convert h.fun_neg using 1
    field_simp
    ring
  convert hd1.fun_add hd2 using 1
  rw [Real.log_div (ne_of_gt h1x) (ne_of_gt hx0)]
  ring

private lemma hasDerivAt_binEnt' {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ => Real.log ((1 - t) / t)) (-(1 / (x * (1 - x)))) x := by
  have h1x : 0 < 1 - x := by linarith
  have hnum : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
  have hq := (hnum.fun_div (hasDerivAt_id' x) (ne_of_gt hx0)).log
    (div_ne_zero (ne_of_gt h1x) (ne_of_gt hx0))
  convert hq using 1
  field_simp
  ring

private noncomputable def u2' (s : ℝ) : ℝ :=
  Real.log ((1 - q70 s) / q70 s) * q70' s / (2 * u2 s)

private lemma hasDerivAt_real_sqrt {y : ℝ} (hy : 0 < y) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := by
  have hfun : Real.sqrt =ᶠ[nhds y] fun x : ℝ => x ^ ((1 : ℝ) / 2) := by
    filter_upwards [Ioi_mem_nhds hy] with x _
    exact Real.sqrt_eq_rpow x
  have hd := Real.hasDerivAt_rpow_const (x := y) (p := (1 : ℝ) / 2) (Or.inl (ne_of_gt hy))
  have hd' := hd.congr_of_eventuallyEq hfun
  refine hd'.congr_deriv ?_
  have h1 : y ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt y)⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (le_of_lt hy),
        ← Real.sqrt_eq_rpow]
  rw [h1]; ring

private lemma hasDerivAt_u2 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt u2 (u2' s) s := by
  have ⟨hq0, hq1⟩ := P70_mem_Ioo hs0 hs1 hs0 hs1
  change 0 < q70 s at hq0
  change q70 s < 1 at hq1
  have hBpos : 0 < binEnt (q70 s) := binEnt_pos_of_mem_Ioo hq0 hq1
  have hcomp : HasDerivAt (fun x : ℝ => binEnt (q70 x))
      (Real.log ((1 - q70 s) / q70 s) * q70' s) s :=
    (hasDerivAt_binEnt_of_Ioo hq0 hq1).comp s (hasDerivAt_q70 s)
  have hsq : HasDerivAt (fun x : ℝ => Real.sqrt (binEnt (q70 x)))
      (1 / (2 * Real.sqrt (binEnt (q70 s))) * (Real.log ((1 - q70 s) / q70 s) * q70' s)) s :=
    (hasDerivAt_real_sqrt hBpos).comp s hcomp
  have hfun : u2 = fun x : ℝ => Real.sqrt (binEnt (q70 x)) := rfl
  rw [hfun]
  refine hsq.congr_deriv ?_
  unfold u2' u2 q70
  ring

private lemma hasDerivAt_u2' {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt u2'
      ((2 * binEnt (q70 s) *
          (-(q70' s ^ 2 / (q70 s * (1 - q70 s))) + Real.log ((1 - q70 s) / q70 s) * q70'' s) -
        (Real.log ((1 - q70 s) / q70 s) * q70' s) ^ 2) /
       (4 * binEnt (q70 s) * u2 s)) s := by
  have ⟨hq0, hq1⟩ := P70_mem_Ioo hs0 hs1 hs0 hs1
  change 0 < q70 s at hq0
  change q70 s < 1 at hq1
  have hBpos : 0 < binEnt (q70 s) := binEnt_pos_of_mem_Ioo hq0 hq1
  have hu2pos : 0 < u2 s := Real.sqrt_pos.mpr hBpos
  have hu2sq : u2 s ^ 2 = binEnt (q70 s) := Real.sq_sqrt (le_of_lt hBpos)
  have hhp : HasDerivAt (fun x : ℝ => Real.log ((1 - q70 x) / q70 x))
      (-(1 / (q70 s * (1 - q70 s))) * q70' s) s :=
    (hasDerivAt_binEnt' hq0 hq1).comp s (hasDerivAt_q70 s)
  have hnum := hhp.fun_mul (hasDerivAt_q70' s)
  have hden : HasDerivAt (fun x : ℝ => 2 * u2 x) (2 * u2' s) s :=
    (hasDerivAt_u2 hs0 hs1).const_mul 2
  have hq := hnum.fun_div hden (by positivity)
  have hfun : u2' = fun y : ℝ => Real.log ((1 - q70 y) / q70 y) * q70' y / (2 * u2 y) := rfl
  rw [hfun]
  refine hq.congr_deriv ?_
  unfold u2'
  have hqne : q70 s ≠ 0 := ne_of_gt hq0
  have h1qne : 1 - q70 s ≠ 0 := ne_of_gt (by linarith)
  have hBne : binEnt (q70 s) ≠ 0 := ne_of_gt hBpos
  have hu2ne : u2 s ≠ 0 := ne_of_gt hu2pos
  rw [← hu2sq]
  field_simp
  ring

private lemma u2_num_nonpos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    2 * binEnt (q70 s) *
      (-(q70' s ^ 2 / (q70 s * (1 - q70 s))) + Real.log ((1 - q70 s) / q70 s) * q70'' s) -
    (Real.log ((1 - q70 s) / q70 s) * q70' s) ^ 2 ≤ 0 := by
  have ⟨hq0, hq1⟩ := P70_mem_Ioo hs0 hs1 hs0 hs1
  change 0 < q70 s at hq0
  change q70 s < 1 at hq1
  have hBpos : 0 < binEnt (q70 s) := binEnt_pos_of_mem_Ioo hq0 hq1
  have h1q : 0 < 1 - q70 s := by linarith
  have hqpp_pos : 0 < q70'' s := by
    unfold q70''
    nlinarith [sq_nonneg (s - 1 / 2)]
  set q := q70 s
  set qp := q70' s
  set qpp := q70'' s
  set hp := Real.log ((1 - q) / q)
  by_cases hqhalf : 1 / 2 ≤ q
  ·
    have hhp_nonpos : hp ≤ 0 := by
      apply Real.log_nonpos (le_of_lt (div_pos h1q hq0))
      rw [div_le_one hq0]; linarith
    have h1 : -(qp ^ 2 / (q * (1 - q))) ≤ 0 :=
      neg_nonpos.mpr (div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hq0) (le_of_lt h1q)))
    have h2 : hp * qpp ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hhp_nonpos (le_of_lt hqpp_pos)
    nlinarith [sq_nonneg (hp * qp)]
  ·
    push Not at hqhalf
    have hhp_pos : 0 < hp := by
      apply Real.log_pos
      rw [one_lt_div hq0]; linarith
    by_cases hs13 : s ≤ 1 / 3
    ·
      have hs310 : 3 / 10 < s := by
        by_contra hle; push Not at hle
        have hqge : 1 / 2 ≤ q := by
          dsimp only [q]; rw [q70_eq_poly]
          have h1s : 7 / 10 ≤ 1 - s := by linarith
          nlinarith [sq_nonneg s, sq_nonneg (1 - s), sq_nonneg (s * (1 - s))]
        linarith
      have hq49 : 4 / 9 ≤ q := by
        dsimp only [q]; rw [q70_eq_poly]
        have h1s : 2 / 3 ≤ 1 - s := by linarith
        nlinarith [sq_nonneg (1 - s), sq_nonneg (s * (1 - s))]
      have hhp_ub : hp ≤ 1 / 4 := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos h1q hq0)
        have h2 : (1 - q) / q - 1 ≤ 1 / 4 := by
          rw [sub_le_iff_le_add, div_le_iff₀ hq0]; linarith
        exact le_trans h1 h2
      have hqpp_ub : qpp ≤ 2 := by
        dsimp only [qpp]; unfold q70''
        nlinarith
      have hqp_sq : 1 ≤ qp ^ 2 := by
        have hprod : s * (1 - s) * (1 - 2 * s) ≤ 1 / 10 := by
          have h1 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
          have h2 : 1 - 2 * s ≤ 4 / 10 := by linarith
          nlinarith
        have hqp_le : qp ≤ -1 := by
          dsimp only [qp]; unfold q70'; linarith
        nlinarith
      have hq1q : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
      have hfrac : 4 ≤ qp ^ 2 / (q * (1 - q)) := by
        rw [le_div_iff₀ (mul_pos hq0 h1q)]; nlinarith
      have hterm : hp * qpp ≤ qp ^ 2 / (q * (1 - q)) := by nlinarith
      nlinarith [sq_nonneg (hp * qp)]
    ·
      push Not at hs13
      have hpoly : qp ^ 2 - 2 * q * qpp =
          ((49 : ℝ) / 1250) * (1 - s) ^ 3 * (49 * s ^ 3 + 150 * s - 50) := by
        dsimp only [q, qp, qpp]; rw [q70_eq_poly]; unfold q70' q70''; ring
      have hqp_ge : 2 * q * qpp ≤ qp ^ 2 := by
        have h1s : 0 < 1 - s := by linarith
        have hcub : 0 ≤ 49 * s ^ 3 + 150 * s - 50 := by
          have : 0 ≤ s ^ 3 := pow_nonneg (le_of_lt hs0) 3
          linarith
        have hnn : 0 ≤ ((49 : ℝ) / 1250) * (1 - s) ^ 3 * (49 * s ^ 3 + 150 * s - 50) := by
          positivity
        linarith
      have hB_id : binEnt q = q * hp - Real.log (1 - q) := by
        unfold binEnt nml
        dsimp only [hp]
        rw [Real.log_div (ne_of_gt h1q) (ne_of_gt hq0)]
        ring
      have hneglog_ge : q ≤ -Real.log (1 - q) := by
        have := Real.log_le_sub_one_of_pos h1q; linarith
      have hneglog_le : -Real.log (1 - q) ≤ q / (1 - q) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos h1q)
        rw [Real.log_div one_ne_zero (ne_of_gt h1q), Real.log_one, zero_sub] at h1
        have heq : 1 / (1 - q) - 1 = q / (1 - q) := by field_simp; ring
        rwa [heq] at h1
      have hB_ge : q * hp ≤ binEnt q := by linarith
      have hB_le : binEnt q ≤ q * hp + q / (1 - q) := by linarith
      have hL : 2 * binEnt q * (hp * qpp) ≤
          2 * q * qpp * hp ^ 2 + 2 * (q * qpp / (1 - q)) * hp := by
        have h1 := mul_le_mul_of_nonneg_right hB_le (by positivity : 0 ≤ 2 * (hp * qpp))
        have heq : (q * hp + q / (1 - q)) * (2 * (hp * qpp)) =
            2 * q * qpp * hp ^ 2 + 2 * (q * qpp / (1 - q)) * hp := by ring
        linarith
      have hR : 2 * (qp ^ 2 / (1 - q)) * hp ≤ 2 * binEnt q * (qp ^ 2 / (q * (1 - q))) := by
        have h1 := mul_le_mul_of_nonneg_right hB_ge
          (by positivity : 0 ≤ 2 * (qp ^ 2 / (q * (1 - q))))
        have heq : (q * hp) * (2 * (qp ^ 2 / (q * (1 - q)))) =
            2 * (qp ^ 2 / (1 - q)) * hp := by
          have hqne : q ≠ 0 := ne_of_gt hq0
          have h1qne : 1 - q ≠ 0 := ne_of_gt h1q
          field_simp
        linarith
      have hdiff1 : 2 * q * qpp * hp ^ 2 ≤ qp ^ 2 * hp ^ 2 :=
        mul_le_mul_of_nonneg_right hqp_ge (sq_nonneg hp)
      have hdiff2 : 2 * (q * qpp / (1 - q)) * hp ≤ 2 * (qp ^ 2 / (1 - q)) * hp := by
        have hqpp_le : q * qpp ≤ qp ^ 2 := by nlinarith
        have hdiv := div_le_div_of_nonneg_right hqpp_le (le_of_lt h1q)
        nlinarith
      nlinarith

theorem u2_concave_Ioo : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) u2 := by
  apply concaveOn_of_deriv2_nonpos (convex_Ioo 0 1)
  · exact fun s hs => (hasDerivAt_u2 hs.1 hs.2).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun s hs => (hasDerivAt_u2 hs.1 hs.2).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro s hs
    have heq : deriv u2 =ᶠ[nhds s] u2' := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
      exact (hasDerivAt_u2 hx.1 hx.2).deriv
    exact (heq.differentiableAt_iff.mpr (hasDerivAt_u2' hs.1 hs.2).differentiableAt).differentiableWithinAt
  · rw [interior_Ioo]
    intro s hs
    have heq : deriv u2 =ᶠ[nhds s] u2' := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
      exact (hasDerivAt_u2 hx.1 hx.2).deriv
    have hd2 : deriv^[2] u2 s = deriv u2' s := by
      change deriv (deriv u2) s = deriv u2' s
      exact heq.deriv_eq
    rw [hd2, (hasDerivAt_u2' hs.1 hs.2).deriv]
    have ⟨hq0, hq1⟩ := P70_mem_Ioo hs.1 hs.2 hs.1 hs.2
    have hBpos : 0 < binEnt (q70 s) := binEnt_pos_of_mem_Ioo hq0 hq1
    have hu2pos : 0 < u2 s := Real.sqrt_pos.mpr hBpos
    exact div_nonpos_of_nonpos_of_nonneg (u2_num_nonpos hs.1 hs.2) (by positivity)

lemma u2_chord_ge {a x b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hax : a ≤ x) (hxb : x ≤ b) :
    ((b - x) / (b - a)) * u2 a + ((x - a) / (b - a)) * u2 b ≤ u2 x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hwa : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith) (le_of_lt hba)
  have hwb : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) (le_of_lt hba)
  have hwsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp; ring
  have hc := u2_concave_Ioo.2 (⟨ha0, by linarith⟩ : a ∈ Set.Ioo (0 : ℝ) 1)
    (⟨by linarith, hb1⟩ : b ∈ Set.Ioo (0 : ℝ) 1) hwa hwb hwsum
  have hcomb : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by
    field_simp; ring
  simpa [smul_eq_mul, hcomb] using hc


lemma core_ht_nonneg {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (1 - betaC) * binEnt ((1 - s) * (1 - t)) +
        ((lamC / 2) * (s - cC) - 1 / 2) * binEnt t := by
  have hmul := binEnt_mul_ge hs0 hs1 ht0 ht1
  have hbt := binEnt_nonneg ht0 ht1
  have hcoef : 0 ≤ (1 - betaC) * (1 - s) + ((lamC / 2) * (s - cC) - 1 / 2) := by
    unfold betaC lamC cC; linarith
  have h1 : (1 - betaC) * ((1 - s) * binEnt t) ≤ (1 - betaC) * binEnt ((1 - s) * (1 - t)) := by
    apply mul_le_mul_of_nonneg_left hmul
    unfold betaC; norm_num
  nlinarith

theorem ineq2_right_strip {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (htR : tRC ≤ t) (ht1 : t ≤ 1) :
    0 ≤ M_ker s t := by
  have ht0 : 0 ≤ t := le_trans (by unfold tRC TR_NUM TR_DEN; norm_num) htR
  have hcore := core_ht_nonneg hs0 hs1 ht0 ht1
  have hAt : 0 ≤ (lamC / 2) * (t - cC) - 1 / 2 := by
    rw [tRC_eq] at htR
    unfold lamC cC at htR ⊢
    nlinarith
  have hbs := binEnt_nonneg hs0 hs1
  have hu2 : 0 ≤ betaC * (u2 s * u2 t) := by
    unfold betaC; exact mul_nonneg (by norm_num) (mul_nonneg (u2_nonneg s) (u2_nonneg t))
  unfold M_ker
  nlinarith


private lemma check_u2_1_64 : checkU2Witness 1 64 37000000000000 = true := by decide

private lemma u2_1_64_ge : (37 : ℝ) / 100 ≤ u2 ((1 : ℝ) / 64) := by
  have h := checkU2Witness_sound (p := 1) (q := 64) (v := 37000000000000)
    (by omega) (by omega) check_u2_1_64
  unfold SCALE at h
  unfold u2
  have h1 : ((1 : Nat) : ℝ) / ((64 : Nat) : ℝ) = (1 : ℝ) / 64 := by norm_num
  rw [h1] at h
  norm_num at h
  exact h

private lemma check_binEnt_1_4096 :
    (match binEntBoundsNat 1 4096 with
     | some (_, hi) => decide (hi ≤ 230000000000)
     | none => false) = true := by decide

private lemma binEnt_1_4096_le : binEnt ((1 : ℝ) / 4096) ≤ (23 : ℝ) / 10000 := by
  have h := check_binEnt_1_4096
  rcases hb : binEntBoundsNat 1 4096 with _ | ⟨lo, hi⟩
  · simp [hb] at h
  simp only [hb, decide_eq_true_eq] at h
  have hs := binEntBoundsNat_sound hb
  have h1 : ((1 : Nat) : ℝ) / ((4096 : Nat) : ℝ) = (1 : ℝ) / 4096 := by norm_num
  rw [h1] at hs
  have hhi : (hi : ℝ) / (SCALE : ℝ) ≤ (23 : ℝ) / 10000 := by
    unfold SCALE
    have : (hi : ℝ) ≤ 230000000000 := by exact_mod_cast h
    linarith
  exact le_trans hs.2.2.2 hhi

private lemma check_binEnt_1_256 :
    (match binEntBoundsNat 1 256 with
     | some (lo, _) => decide (2500000000000 ≤ lo)
     | none => false) = true := by decide

private lemma binEnt_1_256_ge : (25 : ℝ) / 1000 ≤ binEnt ((1 : ℝ) / 256) := by
  have h := check_binEnt_1_256
  rcases hb : binEntBoundsNat 1 256 with _ | ⟨lo, hi⟩
  · simp [hb] at h
  simp only [hb, decide_eq_true_eq] at h
  have hs := binEntBoundsNat_sound hb
  have h1 : ((1 : Nat) : ℝ) / ((256 : Nat) : ℝ) = (1 : ℝ) / 256 := by norm_num
  rw [h1] at hs
  have hlo : (25 : ℝ) / 1000 ≤ (lo : ℝ) / (SCALE : ℝ) := by
    unfold SCALE
    have : (2500000000000 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast h
    linarith
  exact le_trans hlo hs.2.2.1

private lemma check_log_195_100 :
    (match logBoundsNat 195 100 with
     | some (_, hi) => decide (hi ≤ 67000000000000)
     | none => false) = true := by decide

private lemma log_195_100_le : Real.log ((195 : ℝ) / 100) ≤ (67 : ℝ) / 100 := by
  have h := check_log_195_100
  rcases hb : logBoundsNat 195 100 with _ | ⟨lo, hi⟩
  · simp [hb] at h
  simp only [hb, decide_eq_true_eq] at h
  have hs := logBoundsNat_sound hb
  have h1 : ((195 : Nat) : ℝ) / ((100 : Nat) : ℝ) = (195 : ℝ) / 100 := by norm_num
  rw [h1] at hs
  have hhi : (hi : ℝ) / (SCALE : ℝ) ≤ (67 : ℝ) / 100 := by
    unfold SCALE
    have : (hi : ℝ) ≤ 67000000000000 := by exact_mod_cast h
    linarith
  exact le_trans hs.2.2.2 hhi

private lemma log_64_ge : (415 : ℝ) / 100 ≤ Real.log 64 := by
  have h2 := log2_bounds.1
  have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    have : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
    rw [this, Real.log_pow]; norm_num
  rw [h64]; unfold LN2_LO SCALE at h2; linarith

private lemma log_256_ge : (554 : ℝ) / 100 ≤ Real.log 256 := by
  have h2 := log2_bounds.1
  have h256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    have : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
    rw [this, Real.log_pow]; norm_num
  rw [h256]; unfold LN2_LO SCALE at h2; linarith

private lemma u2_sq_ge_small {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 64) :
    (8 / 5 : ℝ) * binEnt x ≤ u2 x ^ 2 := by
  have hq_nn : 0 ≤ binEnt (P70 x x) :=
    binEnt_nonneg (P70_mem_Icc (le_of_lt hx0) (by linarith) (le_of_lt hx0) (by linarith)).1
                  (P70_mem_Icc (le_of_lt hx0) (by linarith) (le_of_lt hx0) (by linarith)).2
  rw [show u2 x ^ 2 = binEnt (P70 x x) from Real.sq_sqrt hq_nn]
  rw [← binEnt_symm (P70 x x)]
  have h1q_ge : (195 / 100 : ℝ) * x ≤ 1 - P70 x x := by
    have hpoly : 1 - P70 x x = x * (2 - x - (49 / 100 : ℝ) * x * (1 - x) ^ 2) := by
      unfold P70 f70; ring
    have hbr : (195 / 100 : ℝ) ≤ 2 - x - (49 / 100 : ℝ) * x * (1 - x) ^ 2 := by
      have hsq : (1 - x) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    rw [hpoly]; nlinarith
  have h1q_le : 1 - P70 x x ≤ 1 / 2 := by
    have hpoly : 1 - P70 x x = x * (2 - x - (49 / 100 : ℝ) * x * (1 - x) ^ 2) := by
      unfold P70 f70; ring
    have hbr : 2 - x - (49 / 100 : ℝ) * x * (1 - x) ^ 2 ≤ 2 := by
      have : 0 ≤ (49 / 100 : ℝ) * x * (1 - x) ^ 2 := by positivity
      linarith
    rw [hpoly]; nlinarith
  have hmono := binEnt_mono_half (by positivity) h1q_ge h1q_le
  have hbe_195 := (binEnt_elementary_bounds (x := (195 / 100 : ℝ) * x)
    (by positivity) (by linarith)).1
  have hbe_x := (binEnt_elementary_bounds hx0 (by linarith)).2
  have hbe_x_lo := (binEnt_elementary_bounds hx0 (by linarith)).1
  have hlog_split : Real.log (1 / ((195 / 100 : ℝ) * x)) =
      Real.log (1 / x) - Real.log ((195 : ℝ) / 100) := by
    have : 1 / ((195 / 100 : ℝ) * x) = (1 / x) / ((195 : ℝ) / 100) := by field_simp
    rw [this, Real.log_div (by positivity) (by norm_num)]
  rw [hlog_split] at hbe_195
  have hlogx : (415 / 100 : ℝ) ≤ Real.log (1 / x) := by
    have : (64 : ℝ) ≤ 1 / x := by rw [le_div_iff₀ hx0]; linarith
    exact le_trans log_64_ge (Real.log_le_log (by norm_num) this)
  have hx_le_h : (415 / 100 : ℝ) * x ≤ binEnt x := by nlinarith
  have hlog195 := log_195_100_le
  have h1 : (195 / 100 : ℝ) * x * (1 - (195 / 100 : ℝ) * x) ≥
      (195 / 100 : ℝ) * x - (4 / 100 : ℝ) * (195 / 100 : ℝ) * x := by
    nlinarith
  have hstep : (8 / 5 : ℝ) * binEnt x ≤ binEnt ((195 / 100 : ℝ) * x) := by
    have hmul : (195 / 100 : ℝ) * (x * Real.log (1 / x) + x) -
        (195 / 100 : ℝ) * x * Real.log ((195 : ℝ) / 100) -
        (4 / 100 : ℝ) * (195 / 100 : ℝ) * x ≤ binEnt ((195 / 100 : ℝ) * x) := by linarith
    have hmul2 : (195 / 100 : ℝ) * binEnt x - (195 / 100 : ℝ) * ((67 / 100 : ℝ) + 4 / 100) * x ≤
        binEnt ((195 / 100 : ℝ) * x) := by nlinarith
    nlinarith
  exact le_trans hstep hmono

theorem ineq2_left_strip {s t : ℝ} (hs0 : 0 < s) (hsMin : s ≤ (1 : ℝ) / (S_MIN_DEN : ℝ))
    (hst : s ≤ t) (htR : t ≤ tRC) :
    0 ≤ M_ker s t := by
  have hs4096 : s ≤ 1 / 4096 := by unfold S_MIN_DEN at hsMin; exact hsMin
  have hs1 : s ≤ 1 := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le hs0 hst
  have ht1 : t < 1 := lt_of_le_of_lt htR tRC_lt_one
  have hcore := core_ht_nonneg (le_of_lt hs0) hs1 (le_of_lt ht0) (le_of_lt ht1)
  have hbs_nn : 0 ≤ binEnt s := binEnt_nonneg (le_of_lt hs0) hs1
  have hbt_nn : 0 ≤ binEnt t := binEnt_nonneg (le_of_lt ht0) (le_of_lt ht1)
  have hAt_neg : (lamC / 2) * (t - cC) - 1 / 2 ≤ 0 := by
    rw [tRC_eq] at htR; unfold lamC cC at htR ⊢; nlinarith
  by_cases ht64 : (1 : ℝ) / 64 ≤ t
  ·
    have hA_tR : 1 / 2 - (lamC / 2) * (tRC - cC) = 0 := by
      rw [tRC_eq]; unfold lamC cC; norm_num
    have hA_164 : 1 / 2 - (lamC / 2) * ((1 : ℝ) / 64 - cC) ≤ 8 / 10 := by
      unfold lamC cC; norm_num
    have hu2_t_ge : (85 / 1000 : ℝ) * (1 / 2 - (lamC / 2) * (t - cC)) ≤ betaC * u2 t := by
      have hch := u2_chord_ge (a := (1 : ℝ) / 64) (x := t) (b := tRC)
        (by norm_num) (by unfold tRC TR_NUM TR_DEN; norm_num) tRC_lt_one ht64 htR
      have hden : 0 < tRC - 1 / 64 := by unfold tRC TR_NUM TR_DEN; norm_num
      have hlin : 1 / 2 - (lamC / 2) * (t - cC) =
          ((tRC - t) / (tRC - 1 / 64)) * (1 / 2 - (lamC / 2) * ((1 : ℝ) / 64 - cC)) +
          ((t - 1 / 64) / (tRC - 1 / 64)) * (1 / 2 - (lamC / 2) * (tRC - cC)) := by
        rw [hA_tR]; field_simp; rw [tRC_eq]; unfold lamC cC; ring
      rw [hlin, hA_tR, mul_zero, add_zero]
      have hend1 : (85 / 1000 : ℝ) * (1 / 2 - (lamC / 2) * ((1 : ℝ) / 64 - cC)) ≤
          betaC * u2 ((1 : ℝ) / 64) := by
        have h1 := u2_1_64_ge
        unfold betaC; linarith
      have hw1 : 0 ≤ (tRC - t) / (tRC - 1 / 64) := div_nonneg (by linarith) (le_of_lt hden)
      have hw2 : 0 ≤ (t - 1 / 64) / (tRC - 1 / 64) := div_nonneg (by linarith) (le_of_lt hden)
      have hu2R : 0 ≤ betaC * u2 tRC := by unfold betaC; exact mul_nonneg (by norm_num) (u2_nonneg _)
      have hbeta : 0 ≤ betaC := by unfold betaC; norm_num
      nlinarith
    have hu2_s_sq := u2_sq_ge_small hs0 (by linarith)
    have hbs_ub : binEnt s ≤ (23 : ℝ) / 10000 :=
      le_trans (binEnt_mono_half (le_of_lt hs0) hs4096 (by norm_num)) binEnt_1_4096_le
    have hu2_s_ge : binEnt s ≤ (85 / 1000 : ℝ) * u2 s := by
      have hsq : binEnt s ^ 2 ≤ ((85 / 1000 : ℝ) * u2 s) ^ 2 := by
        rw [mul_pow]; nlinarith
      nlinarith [u2_nonneg s]
    have hprod : (1 / 2 - (lamC / 2) * (t - cC)) * binEnt s ≤ betaC * (u2 s * u2 t) := by
      have h1 := mul_le_mul_of_nonneg_left hu2_s_ge
        (by linarith : 0 ≤ 1 / 2 - (lamC / 2) * (t - cC))
      have h2 := mul_le_mul_of_nonneg_right hu2_t_ge (u2_nonneg s)
      linarith
    unfold M_ker
    linarith
  ·
    push Not at ht64
    have hu2s_sq := u2_sq_ge_small hs0 (by linarith)
    have hu2t_sq := u2_sq_ge_small ht0 (le_of_lt ht64)
    have hu2_prod_sq : ((8 / 5 : ℝ) * Real.sqrt (binEnt s * binEnt t)) ^ 2 ≤ (u2 s * u2 t) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hbs_nn hbt_nn)]
      have : (8 / 5 : ℝ) * binEnt s * ((8 / 5 : ℝ) * binEnt t) ≤ u2 s ^ 2 * u2 t ^ 2 :=
        mul_le_mul hu2s_sq hu2t_sq (by positivity) (sq_nonneg _)
      linarith
    have hu2_prod : (8 / 5 : ℝ) * Real.sqrt (binEnt s * binEnt t) ≤ u2 s * u2 t := by
      have h := Real.sqrt_le_sqrt hu2_prod_sq
      rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (mul_nonneg (u2_nonneg s) (u2_nonneg t))] at h
      exact h
    by_cases hratio : 8 * binEnt s ≤ binEnt t
    ·
      have hsqrt8 : (28 / 10 : ℝ) * binEnt s ≤ Real.sqrt (binEnt s * binEnt t) := by
        have hsq : ((28 / 10 : ℝ) * binEnt s) ^ 2 ≤ binEnt s * binEnt t := by nlinarith
        have h := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at h
      have hbeat : (1 / 2 - (lamC / 2) * (t - cC)) * binEnt s ≤ betaC * (u2 s * u2 t) := by
        have hAt_ub : 1 / 2 - (lamC / 2) * (t - cC) ≤ 81025 / 100000 := by
          unfold lamC cC; linarith
        unfold betaC at *
        nlinarith
      unfold M_ker
      linarith
    ·
      push Not at hratio
      have hbs_ub : binEnt s ≤ (23 : ℝ) / 10000 :=
        le_trans (binEnt_mono_half (le_of_lt hs0) hs4096 (by norm_num)) binEnt_1_4096_le
      have hbt_ub : binEnt t < (25 : ℝ) / 1000 := by linarith
      have ht256 : t ≤ 1 / 256 := by
        by_contra hgt; push Not at hgt
        have hge := binEnt_mono_half (by norm_num) (le_of_lt hgt) (by linarith)
        linarith [binEnt_1_256_ge]
      set u := s + t - s * t
      have hu_eq : 1 - (1 - s) * (1 - t) = u := by dsimp only [u]; ring
      have hu_ge : (1 - s) * (s + t) ≤ u := by dsimp only [u]; nlinarith
      have hu_le : u ≤ s + t := by dsimp only [u]; nlinarith
      have hu_pos : 0 < u := by dsimp only [u]; nlinarith
      have hu_ub : u ≤ 1 / 128 := by dsimp only [u]; linarith
      have hbu_lo := (binEnt_elementary_bounds hu_pos (by linarith)).1
      have hst_pos : 0 < s + t := by linarith
      have hfrac0 : 0 < s / (s + t) := div_pos hs0 hst_pos
      have hfrac1 : s / (s + t) < 1 := by rw [div_lt_one hst_pos]; linarith
      have hbe_frac_le : binEnt (s / (s + t)) ≤ Real.log 2 := by
        have h := binEnt_tangent_le (m := 1 / 2) (x := s / (s + t))
          (by norm_num) (by norm_num) (le_of_lt hfrac0) (le_of_lt hfrac1)
        have hhalf : binEnt (1 / 2 : ℝ) = Real.log 2 := by
          unfold binEnt nml
          have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
          rw [h12, Real.log_div one_ne_zero (by norm_num), Real.log_one]
          ring
        have hhp0 : Real.log (((1 : ℝ) - 1 / 2) / (1 / 2)) = 0 := by norm_num
        rw [hhalf, hhp0, zero_mul, add_zero] at h
        exact h
      have hlog_sub : (s + t) * Real.log (1 / (s + t)) =
          s * Real.log (1 / s) + t * Real.log (1 / t) - (s + t) * binEnt (s / (s + t)) := by
        unfold binEnt nml
        have h1m : 1 - s / (s + t) = t / (s + t) := by field_simp; ring
        rw [h1m, Real.log_div (ne_of_gt hs0) (ne_of_gt hst_pos),
            Real.log_div (ne_of_gt ht0) (ne_of_gt hst_pos),
            Real.log_div one_ne_zero (ne_of_gt hs0),
            Real.log_div one_ne_zero (ne_of_gt ht0),
            Real.log_div one_ne_zero (ne_of_gt hst_pos), Real.log_one]
        field_simp
        ring
      have hlog_u : Real.log (1 / (s + t)) ≤ Real.log (1 / u) :=
        Real.log_le_log (div_pos one_pos hst_pos)
          (div_le_div_of_nonneg_left zero_le_one hu_pos hu_le)
      have hlog_st_pos : 0 < Real.log (1 / (s + t)) := by
        apply Real.log_pos; rw [one_lt_div hst_pos]; linarith
      have hbu_1 : (1 - s) * (s + t) * Real.log (1 / (s + t)) ≤ u * Real.log (1 / u) :=
        mul_le_mul hu_ge hlog_u (le_of_lt hlog_st_pos) (le_of_lt hu_pos)
      have hbu_2 : (1 - s) * (1 - 1 / 128) * (s + t) ≤ u * (1 - u) := by
        have h1 : (1 - s) * (s + t) * (1 - 1 / 128) ≤ u * (1 - u) :=
          mul_le_mul hu_ge (by linarith : 1 - 1 / 128 ≤ 1 - u) (by norm_num) (le_of_lt hu_pos)
        linarith only [h1]
      have hlog2_ub : Real.log 2 ≤ 7 / 10 := by
        have := log2_bounds.2; unfold LN2_HI SCALE at this; linarith
      have hs_be := (binEnt_elementary_bounds hs0 (by linarith)).2
      have ht_be := (binEnt_elementary_bounds ht0 (by linarith)).2
      have hst_le_h : (65 / 10 : ℝ) * (s + t) ≤ binEnt s + binEnt t := by
        have hs_lo := (binEnt_elementary_bounds hs0 (by linarith only [hs4096])).1
        have ht_lo := (binEnt_elementary_bounds ht0 (by linarith only [ht256])).1
        have hls : (554 / 100 : ℝ) ≤ Real.log (1 / s) :=
          le_trans log_256_ge (Real.log_le_log (by norm_num)
            (by rw [le_div_iff₀ hs0]; linarith only [hs4096]))
        have hlt : (554 / 100 : ℝ) ≤ Real.log (1 / t) :=
          le_trans log_256_ge (Real.log_le_log (by norm_num)
            (by rw [le_div_iff₀ ht0]; linarith only [ht256]))
        have hm1 : (554 / 100 : ℝ) * s ≤ s * Real.log (1 / s) :=
          (mul_le_mul_of_nonneg_right hls (le_of_lt hs0)).trans_eq (mul_comm _ _)
        have hm2 : (554 / 100 : ℝ) * t ≤ t * Real.log (1 / t) :=
          (mul_le_mul_of_nonneg_right hlt (le_of_lt ht0)).trans_eq (mul_comm _ _)
        have hs1m : (255 / 256 : ℝ) * s ≤ s * (1 - s) :=
          (mul_le_mul_of_nonneg_right (by linarith only [hs4096] : (255 / 256 : ℝ) ≤ 1 - s)
            (le_of_lt hs0)).trans_eq (mul_comm _ _)
        have ht1m : (255 / 256 : ℝ) * t ≤ t * (1 - t) :=
          (mul_le_mul_of_nonneg_right (by linarith only [ht256] : (255 / 256 : ℝ) ≤ 1 - t)
            (le_of_lt ht0)).trans_eq (mul_comm _ _)
        linarith only [hs_lo, ht_lo, hm1, hm2, hs1m, ht1m, hs0, ht0]
      have hbu_3 : (4095 / 4096 : ℝ) * (binEnt s + binEnt t - (71 / 100 : ℝ) * (s + t)) ≤
          binEnt ((1 - s) * (1 - t)) := by
        rw [← binEnt_symm ((1 - s) * (1 - t)), hu_eq]
        have hstep0 : (s + t) * binEnt (s / (s + t)) ≤ (s + t) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hbe_frac_le (le_of_lt hst_pos)
        have hstep1 : binEnt s + binEnt t - (Real.log 2 + 1 / 128) * (s + t) ≤
            (s + t) * Real.log (1 / (s + t)) + (1 - 1 / 128) * (s + t) := by
          linarith only [hlog_sub, hs_be, ht_be, hstep0]
        have hstep2 : (1 - s) * (binEnt s + binEnt t - (Real.log 2 + 1 / 128) * (s + t)) ≤
            binEnt u := by
          have hm := mul_le_mul_of_nonneg_left hstep1 (by linarith only [hs4096] : 0 ≤ 1 - s)
          linarith only [hm, hbu_1, hbu_2, hbu_lo]
        have hbr1 : binEnt s + binEnt t - (71 / 100 : ℝ) * (s + t) ≤
            binEnt s + binEnt t - (Real.log 2 + 1 / 128) * (s + t) := by
          have h1 : (Real.log 2 + 1 / 128) * (s + t) ≤ (71 / 100 : ℝ) * (s + t) :=
            mul_le_mul_of_nonneg_right (by linarith only [hlog2_ub]) (le_of_lt hst_pos)
          linarith only [h1]
        have hbr2 : (4095 / 4096 : ℝ) ≤ 1 - s := by linarith only [hs4096]
        have hpos_br : 0 ≤ binEnt s + binEnt t - (71 / 100 : ℝ) * (s + t) := by
          linarith only [hst_le_h, hs0, ht0]
        have hm3 := mul_le_mul hbr2 hbr1 hpos_br (by linarith only [hs4096] : 0 ≤ 1 - s)
        linarith only [hm3, hstep2]
      have hbt_ge_bs : binEnt s ≤ binEnt t :=
        binEnt_mono_half (le_of_lt hs0) hst (by linarith only [ht256])
      have hsqrt_am : (28 / 90 : ℝ) * (binEnt s + binEnt t) ≤ Real.sqrt (binEnt s * binEnt t) := by
        have hpoly : 8 * (binEnt s + binEnt t) ^ 2 ≤ 81 * (binEnt s * binEnt t) := by
          have hmul : 0 ≤ (8 * binEnt s - binEnt t) * (8 * binEnt t - binEnt s) :=
            mul_nonneg (by linarith only [hratio]) (by linarith only [hbt_ge_bs, hbs_nn])
          have hid : 81 * (binEnt s * binEnt t) - 8 * (binEnt s + binEnt t) ^ 2 =
            (8 * binEnt s - binEnt t) * (8 * binEnt t - binEnt s) := by ring
          linarith only [hmul, hid]
        have hsq : ((28 / 90 : ℝ) * (binEnt s + binEnt t)) ^ 2 ≤ binEnt s * binEnt t := by
          have hnn : 0 ≤ (binEnt s + binEnt t) ^ 2 := sq_nonneg _
          have hcoef : (28 / 90 : ℝ) ^ 2 ≤ 8 / 81 := by norm_num
          have h1 := mul_le_mul_of_nonneg_right hcoef hnn
          rw [mul_pow]; linarith only [h1, hpoly]
        have h := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at h
      have hAt_lb : -(81025 / 100000 : ℝ) * binEnt s ≤ ((lamC / 2) * (t - cC) - 1 / 2) * binEnt s :=
        mul_le_mul_of_nonneg_right (by unfold lamC cC; linarith only [ht0]) hbs_nn
      have hAs_lb : -(81025 / 100000 : ℝ) * binEnt t ≤ ((lamC / 2) * (s - cC) - 1 / 2) * binEnt t :=
        mul_le_mul_of_nonneg_right (by unfold lamC cC; linarith only [hs0]) hbt_nn
      have hbu_4 : (89 / 100 : ℝ) * (binEnt s + binEnt t) ≤ binEnt ((1 - s) * (1 - t)) := by
        linarith only [hbu_3, hst_le_h, hbs_nn, hbt_nn]
      have hu2_5 : (8 / 5 : ℝ) * ((28 / 90 : ℝ) * (binEnt s + binEnt t)) ≤ u2 s * u2 t := by
        linarith only [hu2_prod, hsqrt_am]
      unfold M_ker betaC at *
      linarith only [hAt_lb, hAs_lb, hbu_4, hu2_5, hbs_nn, hbt_nn]


private lemma bilinear_4corner_id
    (c1 c2 a b p q hU0 hU1 vs0 vs1 vt0 vt1 hs0 hs1 ht0 ht1 As0 As1 At0 At1
      w00 w01 w10 w11 z00 z01 z10 z11 : ℝ) :
    c1 * ((a * p * w00 + a * q * w01 + b * p * w10 + b * q * w11) * hU0 +
          (a * p * z00 + a * q * z01 + b * p * z10 + b * q * z11) * hU1) +
    c2 * ((a * vs0 + b * vs1) * (p * vt0 + q * vt1)) +
    (p * At0 + q * At1) * (a * hs0 + b * hs1) +
    (a * As0 + b * As1) * (p * ht0 + q * ht1) =
    a * p * (c1 * (w00 * hU0 + z00 * hU1) + c2 * (vs0 * vt0) + At0 * hs0 + As0 * ht0) +
    a * q * (c1 * (w01 * hU0 + z01 * hU1) + c2 * (vs0 * vt1) + At1 * hs0 + As0 * ht1) +
    b * p * (c1 * (w10 * hU0 + z10 * hU1) + c2 * (vs1 * vt0) + At0 * hs1 + As1 * ht0) +
    b * q * (c1 * (w11 * hU0 + z11 * hU1) + c2 * (vs1 * vt1) + At1 * hs1 + As1 * ht1) := by
  ring

private lemma checkCorner_sound
    {sd td uLoN uHiN du hUloLo hUhiLo sn tn vs vt hsUb htUb : Nat}
    (hsd : 0 < sd) (htd : 0 < td)
    (huLo : uLoN ≤ (sd - sn) * (td - tn)) (huHi : (sd - sn) * (td - tn) ≤ uHiN)
    (hdu_pos : 0 < du)
    (hAs : TR_DEN * sn ≤ TR_NUM * sd) (hAt : TR_DEN * tn ≤ TR_NUM * td)
    (hcc : checkCorner sd td uLoN uHiN du hUloLo hUhiLo sn tn vs vt hsUb htUb = true) :
    0 ≤ (1 - betaC) *
          ((((uHiN : ℝ) - (((sd - sn) * (td - tn) : Nat) : ℝ)) / (du : ℝ)) * ((hUloLo : ℝ) / (SCALE : ℝ)) +
           ((((((sd - sn) * (td - tn) : Nat) : ℝ) - (uLoN : ℝ)) / (du : ℝ)) * ((hUhiLo : ℝ) / (SCALE : ℝ)))) +
        betaC * (((vs : ℝ) / (SCALE : ℝ)) * ((vt : ℝ) / (SCALE : ℝ))) +
        ((lamC / 2) * ((tn : ℝ) / (td : ℝ) - cC) - 1 / 2) * ((hsUb : ℝ) / (SCALE : ℝ)) +
        ((lamC / 2) * ((sn : ℝ) / (sd : ℝ) - cC) - 1 / 2) * ((htUb : ℝ) / (SCALE : ℝ)) := by
  unfold checkCorner at hcc
  simp only [decide_eq_true_eq] at hcc
  have hS := SCALE_pos
  have hsd' : (0 : ℝ) < (sd : ℝ) := Nat.cast_pos.mpr hsd
  have htd' : (0 : ℝ) < (td : ℝ) := Nat.cast_pos.mpr htd
  have hdu' : (0 : ℝ) < (du : ℝ) := Nat.cast_pos.mpr hdu_pos
  set uN := (sd - sn) * (td - tn)
  set aSNum := TR_NUM * sd - TR_DEN * sn
  set aTNum := TR_NUM * td - TR_DEN * tn
  set k1Lb := ((uHiN - uN) * hUloLo + (uN - uLoN) * hUhiLo) / du
  set u2Lb := (vs * vt) / SCALE
  have hk1 : (k1Lb : ℝ) / (SCALE : ℝ) ≤
      (((uHiN : ℝ) - (uN : ℝ)) / (du : ℝ)) * ((hUloLo : ℝ) / (SCALE : ℝ)) +
      (((uN : ℝ) - (uLoN : ℝ)) / (du : ℝ)) * ((hUhiLo : ℝ) / (SCALE : ℝ)) := by
    have h1 := nat_div_le_div ((uHiN - uN) * hUloLo + (uN - uLoN) * hUhiLo) du hdu_pos
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    have hrew : (((uHiN - uN) * hUloLo + (uN - uLoN) * hUhiLo : Nat) : ℝ) / (du : ℝ) / (SCALE : ℝ) =
        (((uHiN : ℝ) - (uN : ℝ)) / (du : ℝ)) * ((hUloLo : ℝ) / (SCALE : ℝ)) +
        (((uN : ℝ) - (uLoN : ℝ)) / (du : ℝ)) * ((hUhiLo : ℝ) / (SCALE : ℝ)) := by
      push_cast
      rw [Nat.cast_sub huHi, Nat.cast_sub huLo]
      ring
    rwa [hrew] at h2
  have hu2 : (u2Lb : ℝ) / (SCALE : ℝ) ≤ ((vs : ℝ) / (SCALE : ℝ)) * ((vt : ℝ) / (SCALE : ℝ)) := by
    have h1 := nat_div_le_div (vs * vt) SCALE (by unfold SCALE; omega)
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    have hrew : ((vs * vt : Nat) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) =
        ((vs : ℝ) / (SCALE : ℝ)) * ((vt : ℝ) / (SCALE : ℝ)) := by push_cast; ring
    rwa [hrew] at h2
  have hAt_eq : 1000 * (1 / 2 - (lamC / 2) * ((tn : ℝ) / (td : ℝ) - cC)) =
      (aTNum : ℝ) / (25000 * (td : ℝ)) := by
    dsimp only [aTNum]
    rw [Nat.cast_sub hAt]
    unfold TR_NUM TR_DEN lamC cC
    push_cast
    field_simp; ring
  have hAs_eq : 1000 * (1 / 2 - (lamC / 2) * ((sn : ℝ) / (sd : ℝ) - cC)) =
      (aSNum : ℝ) / (25000 * (sd : ℝ)) := by
    dsimp only [aSNum]
    rw [Nat.cast_sub hAs]
    unfold TR_NUM TR_DEN lamC cC
    push_cast
    field_simp; ring
  have hr1 : 1000 * (1 / 2 - (lamC / 2) * ((tn : ℝ) / (td : ℝ) - cC)) * ((hsUb : ℝ) / (SCALE : ℝ)) ≤
      (natCdiv (aTNum * hsUb) (25000 * td) : ℝ) / (SCALE : ℝ) := by
    rw [hAt_eq]
    have h1 := div_le_natCdiv (aTNum * hsUb) (25000 * td) (by omega)
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    have hrew : ((aTNum * hsUb : Nat) : ℝ) / ((25000 * td : Nat) : ℝ) / (SCALE : ℝ) =
        (aTNum : ℝ) / (25000 * (td : ℝ)) * ((hsUb : ℝ) / (SCALE : ℝ)) := by
      push_cast; ring
    rwa [hrew] at h2
  have hr2 : 1000 * (1 / 2 - (lamC / 2) * ((sn : ℝ) / (sd : ℝ) - cC)) * ((htUb : ℝ) / (SCALE : ℝ)) ≤
      (natCdiv (aSNum * htUb) (25000 * sd) : ℝ) / (SCALE : ℝ) := by
    rw [hAs_eq]
    have h1 := div_le_natCdiv (aSNum * htUb) (25000 * sd) (by omega)
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    have hrew : ((aSNum * htUb : Nat) : ℝ) / ((25000 * sd : Nat) : ℝ) / (SCALE : ℝ) =
        (aSNum : ℝ) / (25000 * (sd : ℝ)) * ((htUb : ℝ) / (SCALE : ℝ)) := by
      push_cast; ring
    rwa [hrew] at h2
  have hcc' : (natCdiv (aTNum * hsUb) (25000 * td) : ℝ) / (SCALE : ℝ) +
      (natCdiv (aSNum * htUb) (25000 * sd) : ℝ) / (SCALE : ℝ) ≤
      811 * ((k1Lb : ℝ) / (SCALE : ℝ)) + 189 * ((u2Lb : ℝ) / (SCALE : ℝ)) := by
    have h1 : ((natCdiv (aTNum * hsUb) (25000 * td) + natCdiv (aSNum * htUb) (25000 * sd) : Nat) : ℝ) ≤
        ((811 * k1Lb + 189 * u2Lb : Nat) : ℝ) := by exact_mod_cast hcc
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    push_cast at h2
    have hl : ((natCdiv (aTNum * hsUb) (25000 * td) : ℝ) +
        (natCdiv (aSNum * htUb) (25000 * sd) : ℝ)) / (SCALE : ℝ) =
        (natCdiv (aTNum * hsUb) (25000 * td) : ℝ) / (SCALE : ℝ) +
        (natCdiv (aSNum * htUb) (25000 * sd) : ℝ) / (SCALE : ℝ) := by ring
    have hr : (811 * (k1Lb : ℝ) + 189 * (u2Lb : ℝ)) / (SCALE : ℝ) =
        811 * ((k1Lb : ℝ) / (SCALE : ℝ)) + 189 * ((u2Lb : ℝ) / (SCALE : ℝ)) := by ring
    linarith
  unfold betaC
  linarith

private lemma binEnt_box_tangent_ub {a0n a1n d hMidHi : Nat} {gLo gHi : Int} {x : ℝ}
    (ha0 : 0 < a0n) (ha01 : a0n < a1n) (ha1 : a1n < d)
    (hx0 : (a0n : ℝ) / (d : ℝ) ≤ x) (hx1 : x ≤ (a1n : ℝ) / (d : ℝ))
    (hbe : binEnt (((a0n + a1n : Nat) : ℝ) / ((2 * d : Nat) : ℝ)) ≤ (hMidHi : ℝ) / (SCALE : ℝ))
    (hgp_lo : (gLo : ℝ) / (SCALE : ℝ) ≤
      Real.log ((1 - ((a0n + a1n : Nat) : ℝ) / ((2 * d : Nat) : ℝ)) /
                (((a0n + a1n : Nat) : ℝ) / ((2 * d : Nat) : ℝ))))
    (hgp_hi : Real.log ((1 - ((a0n + a1n : Nat) : ℝ) / ((2 * d : Nat) : ℝ)) /
                        (((a0n + a1n : Nat) : ℝ) / ((2 * d : Nat) : ℝ))) ≤ (gHi : ℝ) / (SCALE : ℝ))
    (hnn0 : (Int.ofNat hMidHi +
        intCdivPos ((intCdivPos (gHi - gLo + 1) 2 - (gLo + gHi) / 2) * Int.ofNat (a1n - a0n)) (2 * d)) ≥ 0)
    (hnn1 : (Int.ofNat hMidHi +
        intCdivPos ((intCdivPos (gHi - gLo + 1) 2 + (gLo + gHi) / 2) * Int.ofNat (a1n - a0n)) (2 * d)) ≥ 0) :
    binEnt x ≤
      (((a1n : ℝ) / (d : ℝ) - x) / ((a1n : ℝ) / (d : ℝ) - (a0n : ℝ) / (d : ℝ))) *
        (((Int.ofNat hMidHi + intCdivPos ((intCdivPos (gHi - gLo + 1) 2 - (gLo + gHi) / 2) * Int.ofNat (a1n - a0n)) (2 * d)).toNat : ℝ) / (SCALE : ℝ)) +
      ((x - (a0n : ℝ) / (d : ℝ)) / ((a1n : ℝ) / (d : ℝ) - (a0n : ℝ) / (d : ℝ))) *
        (((Int.ofNat hMidHi + intCdivPos ((intCdivPos (gHi - gLo + 1) 2 + (gLo + gHi) / 2) * Int.ofNat (a1n - a0n)) (2 * d)).toNat : ℝ) / (SCALE : ℝ)) := by
  have hd : 0 < d := by omega
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hS := SCALE_pos
  set r0 : ℝ := (a0n : ℝ) / (d : ℝ)
  set r1 : ℝ := (a1n : ℝ) / (d : ℝ)
  set gMid : Int := (gLo + gHi) / 2
  set gErr : Int := intCdivPos (gHi - gLo + 1) 2
  set dN : Int := Int.ofNat (a1n - a0n)
  set u0I : Int := Int.ofNat hMidHi + intCdivPos ((gErr - gMid) * dN) (2 * d)
  set u1I : Int := Int.ofNat hMidHi + intCdivPos ((gErr + gMid) * dN) (2 * d)
  have hr0_pos : 0 < r0 := div_pos (Nat.cast_pos.mpr ha0) hd'
  have hr01 : r0 < r1 := div_lt_div_of_pos_right (Nat.cast_lt.mpr ha01) hd'
  have hr1_lt : r1 < 1 := (div_lt_one hd').mpr (Nat.cast_lt.mpr ha1)
  have hm_eq : ((a0n + a1n : Nat) : ℝ) / ((2 * d : Nat) : ℝ) = (r0 + r1) / 2 := by
    dsimp only [r0, r1]; push_cast; ring
  rw [hm_eq] at hbe hgp_lo hgp_hi
  set m := (r0 + r1) / 2
  have htan := binEnt_tangent_le (m := m) (x := x)
    (by dsimp only [m]; linarith) (by dsimp only [m]; linarith) (by linarith) (by linarith)
  have hmid_err : |Real.log ((1 - m) / m) - (gMid : ℝ) / (SCALE : ℝ)| ≤ (gErr : ℝ) / (SCALE : ℝ) := by
    have hdiv2 : ((gLo + gHi : Int) : ℝ) - 1 ≤ 2 * (gMid : ℝ) ∧
        2 * (gMid : ℝ) ≤ ((gLo + gHi : Int) : ℝ) := by
      have h1 : gLo + gHi - 1 ≤ 2 * gMid := by dsimp only [gMid]; omega
      have h2 : 2 * gMid ≤ gLo + gHi := by dsimp only [gMid]; omega
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have herr_ge := div_le_intCdivPos (gHi - gLo + 1) 2 (by omega)
    push_cast at hdiv2 herr_ge
    rw [abs_le]
    have he1 : ((gHi : ℝ) - (gLo : ℝ) + 1) / 2 / (SCALE : ℝ) ≤ (gErr : ℝ) / (SCALE : ℝ) :=
      div_le_div_of_nonneg_right herr_ge (le_of_lt hS)
    constructor
    · have h1 : -(((gHi : ℝ) - (gLo : ℝ) + 1) / 2) ≤ (gLo : ℝ) - (gMid : ℝ) := by
        linarith only [hdiv2.2]
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
      rw [neg_div, sub_div] at h2
      linarith only [h2, he1, hgp_lo]
    · have h1 : (gHi : ℝ) - (gMid : ℝ) ≤ ((gHi : ℝ) - (gLo : ℝ) + 1) / 2 := by
        linarith only [hdiv2.1]
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hS)
      rw [sub_div] at h2
      linarith only [h2, he1, hgp_hi]
  have hm_dx : |x - m| ≤ (r1 - r0) / 2 := by
    rw [abs_le]; dsimp only [m]; constructor <;> linarith
  have hprod_err : (Real.log ((1 - m) / m) - (gMid : ℝ) / (SCALE : ℝ)) * (x - m) ≤
      ((gErr : ℝ) / (SCALE : ℝ)) * ((r1 - r0) / 2) := by
    have h1 := le_abs_self ((Real.log ((1 - m) / m) - (gMid : ℝ) / (SCALE : ℝ)) * (x - m))
    rw [abs_mul] at h1
    exact le_trans h1 (mul_le_mul hmid_err hm_dx (abs_nonneg _) (le_trans (abs_nonneg _) hmid_err))
  have hstep1 : binEnt x ≤ (hMidHi : ℝ) / (SCALE : ℝ) +
      ((gErr : ℝ) / (SCALE : ℝ)) * ((r1 - r0) / 2) +
      ((gMid : ℝ) / (SCALE : ℝ)) * (x - m) := by linarith [hbe, htan, hprod_err]
  have hc0 : (hMidHi : ℝ) / (SCALE : ℝ) + ((gErr : ℝ) / (SCALE : ℝ)) * ((r1 - r0) / 2) +
      ((gMid : ℝ) / (SCALE : ℝ)) * (r0 - m) ≤ (u0I.toNat : ℝ) / (SCALE : ℝ) := by
    have hto : ((u0I.toNat : Nat) : ℝ) = (u0I : ℝ) := by
      have h : (u0I.toNat : Int) = u0I := Int.toNat_of_nonneg hnn0
      rw [← h]; norm_cast
    rw [hto]
    have hcd := div_le_intCdivPos ((gErr - gMid) * dN) (2 * d) (by omega)
    have hcd' := div_le_div_of_nonneg_right hcd (le_of_lt hS)
    have hrew : (((gErr - gMid) * dN : Int) : ℝ) / ((2 * d : Nat) : ℝ) / (SCALE : ℝ) =
        ((gErr : ℝ) / (SCALE : ℝ)) * ((r1 - r0) / 2) + ((gMid : ℝ) / (SCALE : ℝ)) * (r0 - m) := by
      dsimp only [dN, m, r0, r1]
      simp only [Int.ofNat_eq_natCast]; push_cast; rw [Nat.cast_sub (le_of_lt ha01)]; field_simp; ring
    dsimp only [u0I]
    simp only [Int.ofNat_eq_natCast]; push_cast; rw [add_div]
    linarith
  have hc1 : (hMidHi : ℝ) / (SCALE : ℝ) + ((gErr : ℝ) / (SCALE : ℝ)) * ((r1 - r0) / 2) +
      ((gMid : ℝ) / (SCALE : ℝ)) * (r1 - m) ≤ (u1I.toNat : ℝ) / (SCALE : ℝ) := by
    have hto : ((u1I.toNat : Nat) : ℝ) = (u1I : ℝ) := by
      have h : (u1I.toNat : Int) = u1I := Int.toNat_of_nonneg hnn1
      rw [← h]; norm_cast
    rw [hto]
    have hcd := div_le_intCdivPos ((gErr + gMid) * dN) (2 * d) (by omega)
    have hcd' := div_le_div_of_nonneg_right hcd (le_of_lt hS)
    have hrew : (((gErr + gMid) * dN : Int) : ℝ) / ((2 * d : Nat) : ℝ) / (SCALE : ℝ) =
        ((gErr : ℝ) / (SCALE : ℝ)) * ((r1 - r0) / 2) + ((gMid : ℝ) / (SCALE : ℝ)) * (r1 - m) := by
      dsimp only [dN, m, r0, r1]
      simp only [Int.ofNat_eq_natCast]; push_cast; rw [Nat.cast_sub (le_of_lt ha01)]; field_simp; ring
    dsimp only [u1I]
    simp only [Int.ofNat_eq_natCast]; push_cast; rw [add_div]
    linarith
  have hlin_id : (hMidHi : ℝ) / (SCALE : ℝ) + ((gErr : ℝ) / (SCALE : ℝ)) * ((r1 - r0) / 2) +
      ((gMid : ℝ) / (SCALE : ℝ)) * (x - m) =
      ((r1 - x) / (r1 - r0)) * ((hMidHi : ℝ) / (SCALE : ℝ) +
        ((gErr : ℝ) / (SCALE : ℝ)) * ((r1 - r0) / 2) + ((gMid : ℝ) / (SCALE : ℝ)) * (r0 - m)) +
      ((x - r0) / (r1 - r0)) * ((hMidHi : ℝ) / (SCALE : ℝ) +
        ((gErr : ℝ) / (SCALE : ℝ)) * ((r1 - r0) / 2) + ((gMid : ℝ) / (SCALE : ℝ)) * (r1 - m)) := by
    have hne : r1 - r0 ≠ 0 := ne_of_gt (sub_pos.mpr hr01)
    field_simp; ring
  have hw0_nn : 0 ≤ (r1 - x) / (r1 - r0) := div_nonneg (by linarith) (sub_pos.mpr hr01).le
  have hw1_nn : 0 ≤ (x - r0) / (r1 - r0) := div_nonneg (by linarith) (sub_pos.mpr hr01).le
  rw [hlin_id] at hstep1
  exact le_trans hstep1 (add_le_add (mul_le_mul_of_nonneg_left hc0 hw0_nn)
                                    (mul_le_mul_of_nonneg_left hc1 hw1_nn))

private lemma bilinear_box_nonneg
    {rs0 rs1 rt0 rt1 ruLo ruHi hU0 hU1 vs0 vs1 vt0 vt1 hs0 hs1 ht0 ht1 s t : ℝ}
    (hrs01 : rs0 < rs1) (hrt01 : rt0 < rt1)
    (hs_lo : rs0 ≤ s) (hs_hi : s ≤ rs1) (ht_lo : rt0 ≤ t) (ht_hi : t ≤ rt1)
    (hAs_neg : (lamC / 2) * (s - cC) - 1 / 2 ≤ 0)
    (hAt_neg : (lamC / 2) * (t - cC) - 1 / 2 ≤ 0)
    (hk1 : ((ruHi - (1 - s) * (1 - t)) / (ruHi - ruLo)) * hU0 +
           (((1 - s) * (1 - t) - ruLo) / (ruHi - ruLo)) * hU1 ≤ binEnt ((1 - s) * (1 - t)))
    (hu2 : (((rs1 - s) / (rs1 - rs0)) * vs0 + ((s - rs0) / (rs1 - rs0)) * vs1) *
           (((rt1 - t) / (rt1 - rt0)) * vt0 + ((t - rt0) / (rt1 - rt0)) * vt1) ≤ u2 s * u2 t)
    (hHs : binEnt s ≤ ((rs1 - s) / (rs1 - rs0)) * hs0 + ((s - rs0) / (rs1 - rs0)) * hs1)
    (hHt : binEnt t ≤ ((rt1 - t) / (rt1 - rt0)) * ht0 + ((t - rt0) / (rt1 - rt0)) * ht1)
    (h00 : 0 ≤ (1 - betaC) * (((ruHi - (1 - rs0) * (1 - rt0)) / (ruHi - ruLo)) * hU0 +
                              (((1 - rs0) * (1 - rt0) - ruLo) / (ruHi - ruLo)) * hU1) +
               betaC * (vs0 * vt0) + ((lamC / 2) * (rt0 - cC) - 1 / 2) * hs0 +
               ((lamC / 2) * (rs0 - cC) - 1 / 2) * ht0)
    (h01 : 0 ≤ (1 - betaC) * (((ruHi - (1 - rs0) * (1 - rt1)) / (ruHi - ruLo)) * hU0 +
                              (((1 - rs0) * (1 - rt1) - ruLo) / (ruHi - ruLo)) * hU1) +
               betaC * (vs0 * vt1) + ((lamC / 2) * (rt1 - cC) - 1 / 2) * hs0 +
               ((lamC / 2) * (rs0 - cC) - 1 / 2) * ht1)
    (h10 : 0 ≤ (1 - betaC) * (((ruHi - (1 - rs1) * (1 - rt0)) / (ruHi - ruLo)) * hU0 +
                              (((1 - rs1) * (1 - rt0) - ruLo) / (ruHi - ruLo)) * hU1) +
               betaC * (vs1 * vt0) + ((lamC / 2) * (rt0 - cC) - 1 / 2) * hs1 +
               ((lamC / 2) * (rs1 - cC) - 1 / 2) * ht0)
    (h11 : 0 ≤ (1 - betaC) * (((ruHi - (1 - rs1) * (1 - rt1)) / (ruHi - ruLo)) * hU0 +
                              (((1 - rs1) * (1 - rt1) - ruLo) / (ruHi - ruLo)) * hU1) +
               betaC * (vs1 * vt1) + ((lamC / 2) * (rt1 - cC) - 1 / 2) * hs1 +
               ((lamC / 2) * (rs1 - cC) - 1 / 2) * ht1) :
    0 ≤ M_ker s t := by
  have hds_pos : 0 < rs1 - rs0 := sub_pos.mpr hrs01
  have hdt_pos : 0 < rt1 - rt0 := sub_pos.mpr hrt01
  set a := (rs1 - s) / (rs1 - rs0)
  set b := (s - rs0) / (rs1 - rs0)
  set p := (rt1 - t) / (rt1 - rt0)
  set q := (t - rt0) / (rt1 - rt0)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hs_hi) hds_pos.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hs_lo) hds_pos.le
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr ht_hi) hdt_pos.le
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr ht_lo) hdt_pos.le
  have hab1 : a + b = 1 := by dsimp only [a, b]; field_simp; ring
  have hpq1 : p + q = 1 := by dsimp only [p, q]; field_simp; ring
  have hs_eq : s = a * rs0 + b * rs1 := by dsimp only [a, b]; field_simp; ring
  have ht_eq : t = p * rt0 + q * rt1 := by dsimp only [p, q]; field_simp; ring
  have hkey : (1 - s) * (1 - t) =
      a * p * ((1 - rs0) * (1 - rt0)) + a * q * ((1 - rs0) * (1 - rt1)) +
      b * p * ((1 - rs1) * (1 - rt0)) + b * q * ((1 - rs1) * (1 - rt1)) := by
    rw [hs_eq, ht_eq]
    have h1a : 1 - (a * rs0 + b * rs1) = a * (1 - rs0) + b * (1 - rs1) := by
      calc 1 - (a * rs0 + b * rs1) = (a + b) - (a * rs0 + b * rs1) := by rw [hab1]
        _ = a * (1 - rs0) + b * (1 - rs1) := by ring
    have h1p : 1 - (p * rt0 + q * rt1) = p * (1 - rt0) + q * (1 - rt1) := by
      calc 1 - (p * rt0 + q * rt1) = (p + q) - (p * rt0 + q * rt1) := by rw [hpq1]
        _ = p * (1 - rt0) + q * (1 - rt1) := by ring
    rw [h1a, h1p]; ring
  have h1ap : a * p + a * q + b * p + b * q = 1 := by
    calc a * p + a * q + b * p + b * q = (a + b) * (p + q) := by ring
      _ = 1 := by rw [hab1, hpq1, mul_one]
  have hterm1 : (ruHi - (1 - s) * (1 - t)) / (ruHi - ruLo) =
      a * p * ((ruHi - (1 - rs0) * (1 - rt0)) / (ruHi - ruLo)) +
      a * q * ((ruHi - (1 - rs0) * (1 - rt1)) / (ruHi - ruLo)) +
      b * p * ((ruHi - (1 - rs1) * (1 - rt0)) / (ruHi - ruLo)) +
      b * q * ((ruHi - (1 - rs1) * (1 - rt1)) / (ruHi - ruLo)) := by
    have hnum : ruHi - (1 - s) * (1 - t) =
        a * p * (ruHi - (1 - rs0) * (1 - rt0)) + a * q * (ruHi - (1 - rs0) * (1 - rt1)) +
        b * p * (ruHi - (1 - rs1) * (1 - rt0)) + b * q * (ruHi - (1 - rs1) * (1 - rt1)) := by
      calc ruHi - (1 - s) * (1 - t)
          = (a * p + a * q + b * p + b * q) * ruHi - (1 - s) * (1 - t) := by rw [h1ap, one_mul]
        _ = _ := by rw [hkey]; ring
    rw [hnum]; ring
  have hterm2 : ((1 - s) * (1 - t) - ruLo) / (ruHi - ruLo) =
      a * p * (((1 - rs0) * (1 - rt0) - ruLo) / (ruHi - ruLo)) +
      a * q * (((1 - rs0) * (1 - rt1) - ruLo) / (ruHi - ruLo)) +
      b * p * (((1 - rs1) * (1 - rt0) - ruLo) / (ruHi - ruLo)) +
      b * q * (((1 - rs1) * (1 - rt1) - ruLo) / (ruHi - ruLo)) := by
    have hnum : (1 - s) * (1 - t) - ruLo =
        a * p * ((1 - rs0) * (1 - rt0) - ruLo) + a * q * ((1 - rs0) * (1 - rt1) - ruLo) +
        b * p * ((1 - rs1) * (1 - rt0) - ruLo) + b * q * ((1 - rs1) * (1 - rt1) - ruLo) := by
      calc (1 - s) * (1 - t) - ruLo
          = (1 - s) * (1 - t) - (a * p + a * q + b * p + b * q) * ruLo := by rw [h1ap, one_mul]
        _ = _ := by rw [hkey]; ring
    rw [hnum]; ring
  have hterm3 : (lamC / 2) * (t - cC) - 1 / 2 =
      p * ((lamC / 2) * (rt0 - cC) - 1 / 2) + q * ((lamC / 2) * (rt1 - cC) - 1 / 2) := by
    rw [ht_eq]
    have hc : cC = (p + q) * cC := by rw [hpq1, one_mul]
    have hhalf : (1 : ℝ) / 2 = (p + q) * (1 / 2) := by rw [hpq1, one_mul]
    conv_lhs => rw [hc, hhalf]
    ring
  have hterm4 : (lamC / 2) * (s - cC) - 1 / 2 =
      a * ((lamC / 2) * (rs0 - cC) - 1 / 2) + b * ((lamC / 2) * (rs1 - cC) - 1 / 2) := by
    rw [hs_eq]
    have hc : cC = (a + b) * cC := by rw [hab1, one_mul]
    have hhalf : (1 : ℝ) / 2 = (a + b) * (1 / 2) := by rw [hab1, one_mul]
    conv_lhs => rw [hc, hhalf]
    ring
  have hconv_nn :
      0 ≤ (1 - betaC) *
            (((ruHi - (1 - s) * (1 - t)) / (ruHi - ruLo)) * hU0 +
             (((1 - s) * (1 - t) - ruLo) / (ruHi - ruLo)) * hU1) +
          betaC * ((a * vs0 + b * vs1) * (p * vt0 + q * vt1)) +
          ((lamC / 2) * (t - cC) - 1 / 2) * (a * hs0 + b * hs1) +
          ((lamC / 2) * (s - cC) - 1 / 2) * (p * ht0 + q * ht1) := by
    rw [hterm1, hterm2, hterm3, hterm4, bilinear_4corner_id]
    exact add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg ha hp) h00) (mul_nonneg (mul_nonneg ha hq) h01))
        (mul_nonneg (mul_nonneg hb hp) h10))
      (mul_nonneg (mul_nonneg hb hq) h11)
  have h1 := mul_le_mul_of_nonneg_left hk1 (by unfold betaC; norm_num : (0 : ℝ) ≤ 1 - betaC)
  have h2 := mul_le_mul_of_nonneg_left hu2 (by unfold betaC; norm_num : (0 : ℝ) ≤ betaC)
  have h3 := mul_le_mul_of_nonpos_left hHs hAt_neg
  have h4 := mul_le_mul_of_nonpos_left hHt hAs_neg
  unfold M_ker
  linarith only [hconv_nn, h1, h2, h3, h4]

theorem checkLeaf_sound {s0n s1n sd t0n t1n td vs0 vs1 vt0 vt1 : Nat}
    (hleaf : checkLeaf s0n s1n sd t0n t1n td vs0 vs1 vt0 vt1 = true)
    {s t : ℝ} (hs0 : (s0n : ℝ) / (sd : ℝ) ≤ s) (hs1 : s ≤ (s1n : ℝ) / (sd : ℝ))
    (ht0 : (t0n : ℝ) / (td : ℝ) ≤ t) (ht1 : t ≤ (t1n : ℝ) / (td : ℝ)) :
    0 ≤ M_ker s t := by
  unfold checkLeaf at hleaf
  by_cases hdom : (decide (0 < s0n) && decide (s0n < s1n) && decide (s1n ≤ sd) &&
      decide (0 < t0n) && decide (t0n < t1n) && decide (t1n ≤ td)) = true
  swap
  · simp [hdom] at hleaf
  simp only [hdom, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
  have ⟨⟨⟨⟨⟨hs0p, hs01⟩, hs1d⟩, ht0p⟩, ht01⟩, ht1d⟩ := hdom
  have hsd : 0 < sd := by omega
  have htd : 0 < td := by omega
  by_cases htr : (decide (TR_DEN * t1n > TR_NUM * td) || decide (TR_DEN * s1n > TR_NUM * sd)) = true
  · simp [htr] at hleaf
  simp only [htr, Bool.false_eq_true, ↓reduceIte] at hleaf
  have ht1R : TR_DEN * t1n ≤ TR_NUM * td := by
    by_contra hgt; push Not at hgt; simp [hgt] at htr
  have hs1R : TR_DEN * s1n ≤ TR_NUM * sd := by
    by_contra hgt; push Not at hgt; simp [hgt] at htr
  have ht0R : TR_DEN * t0n ≤ TR_NUM * td :=
    le_trans (Nat.mul_le_mul_left TR_DEN (le_of_lt ht01)) ht1R
  have hs0R : TR_DEN * s0n ≤ TR_NUM * sd :=
    le_trans (Nat.mul_le_mul_left TR_DEN (le_of_lt hs01)) hs1R
  have hs1lt : s1n < sd := by unfold TR_NUM TR_DEN at hs1R; omega
  have ht1lt : t1n < td := by unfold TR_NUM TR_DEN at ht1R; omega
  by_cases hu2w : (checkU2Witness s0n sd vs0 && checkU2Witness s1n sd vs1 &&
      checkU2Witness t0n td vt0 && checkU2Witness t1n td vt1) = true
  swap
  · simp [hu2w] at hleaf
  simp only [hu2w, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
  simp only [Bool.and_eq_true] at hu2w
  have ⟨⟨⟨hws0, hws1⟩, hwt0⟩, hwt1⟩ := hu2w
  set uLoN := (sd - s1n) * (td - t1n)
  set uHiN := (sd - s0n) * (td - t0n)
  set ud := sd * td
  by_cases hu : (decide (0 < uLoN) && decide (uLoN < uHiN) && decide (uHiN < ud)) = true
  swap
  · simp [hu] at hleaf
  simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
  have ⟨⟨huLo_pos, huLo_lt⟩, huHi_lt⟩ := hu
  rcases hbuLo : binEntBoundsNat uLoN ud with _ | ⟨hUloLo, hUloHi⟩
  · simp [hbuLo] at hleaf
  rcases hbuHi : binEntBoundsNat uHiN ud with _ | ⟨hUhiLo, hUhiHi⟩
  · simp [hbuLo, hbuHi] at hleaf
  rcases hbsm : binEntBoundsNat (s0n + s1n) (2 * sd) with _ | ⟨hSmLo, hSmHi⟩
  · simp [hbuLo, hbuHi, hbsm] at hleaf
  rcases hbtm : binEntBoundsNat (t0n + t1n) (2 * td) with _ | ⟨hTmLo, hTmHi⟩
  · simp [hbuLo, hbuHi, hbsm, hbtm] at hleaf
  rcases hgps : hpBoundsNat (s0n + s1n) (2 * sd) with _ | ⟨gsLo, gsHi⟩
  · simp [hbuLo, hbuHi, hbsm, hbtm, hgps] at hleaf
  rcases hgpt : hpBoundsNat (t0n + t1n) (2 * td) with _ | ⟨gtLo, gtHi⟩
  · simp [hbuLo, hbuHi, hbsm, hbtm, hgps, hgpt] at hleaf
  simp only [hbuLo, hbuHi, hbsm, hbtm, hgps, hgpt] at hleaf
  set du := uHiN - uLoN
  set gsMid : Int := (gsLo + gsHi) / 2
  set gsErr : Int := intCdivPos (gsHi - gsLo + 1) 2
  set gtMid : Int := (gtLo + gtHi) / 2
  set gtErr : Int := intCdivPos (gtHi - gtLo + 1) 2
  set dsN : Int := Int.ofNat (s1n - s0n)
  set dtN : Int := Int.ofNat (t1n - t0n)
  set hsUb0I : Int := Int.ofNat hSmHi + intCdivPos ((gsErr - gsMid) * dsN) (2 * sd)
  set hsUb1I : Int := Int.ofNat hSmHi + intCdivPos ((gsErr + gsMid) * dsN) (2 * sd)
  set htUb0I : Int := Int.ofNat hTmHi + intCdivPos ((gtErr - gtMid) * dtN) (2 * td)
  set htUb1I : Int := Int.ofNat hTmHi + intCdivPos ((gtErr + gtMid) * dtN) (2 * td)
  by_cases hnn : (decide (hsUb0I ≥ 0) && decide (hsUb1I ≥ 0) &&
      decide (htUb0I ≥ 0) && decide (htUb1I ≥ 0)) = true
  swap
  · simp [hnn] at hleaf
  simp only [hnn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnn
  have ⟨⟨⟨hhs0nn, hhs1nn⟩, hht0nn⟩, hht1nn⟩ := hnn
  simp only [Bool.and_eq_true] at hleaf
  have ⟨⟨⟨hc00, hc01⟩, hc10⟩, hc11⟩ := hleaf
  have hsd' : (0 : ℝ) < (sd : ℝ) := Nat.cast_pos.mpr hsd
  have htd' : (0 : ℝ) < (td : ℝ) := Nat.cast_pos.mpr htd
  set rs0 : ℝ := (s0n : ℝ) / (sd : ℝ)
  set rs1 : ℝ := (s1n : ℝ) / (sd : ℝ)
  set rt0 : ℝ := (t0n : ℝ) / (td : ℝ)
  set rt1 : ℝ := (t1n : ℝ) / (td : ℝ)
  have hrs0_pos : 0 < rs0 := div_pos (Nat.cast_pos.mpr hs0p) hsd'
  have hrs01 : rs0 < rs1 := div_lt_div_of_pos_right (Nat.cast_lt.mpr hs01) hsd'
  have hrs1_lt : rs1 < 1 := (div_lt_one hsd').mpr (Nat.cast_lt.mpr hs1lt)
  have hrt0_pos : 0 < rt0 := div_pos (Nat.cast_pos.mpr ht0p) htd'
  have hrt01 : rt0 < rt1 := div_lt_div_of_pos_right (Nat.cast_lt.mpr ht01) htd'
  have hrt1_lt : rt1 < 1 := (div_lt_one htd').mpr (Nat.cast_lt.mpr ht1lt)
  have hv0 := checkU2Witness_sound hs0p (by omega) hws0
  have hv1 := checkU2Witness_sound (by omega) hs1lt hws1
  have hw0 := checkU2Witness_sound ht0p (by omega) hwt0
  have hw1 := checkU2Witness_sound (by omega) ht1lt hwt1
  have hbuLo_s := binEntBoundsNat_sound hbuLo
  have hbuHi_s := binEntBoundsNat_sound hbuHi
  set ruLo : ℝ := (uLoN : ℝ) / (ud : ℝ)
  set ruHi : ℝ := (uHiN : ℝ) / (ud : ℝ)
  have hruLo_eq : ruLo = (1 - rs1) * (1 - rt1) := by
    dsimp only [ruLo, uLoN, ud, rs1, rt1]
    push_cast; rw [Nat.cast_sub hs1d, Nat.cast_sub ht1d]; field_simp
  have hruHi_eq : ruHi = (1 - rs0) * (1 - rt0) := by
    dsimp only [ruHi, uHiN, ud, rs0, rt0]
    push_cast; rw [Nat.cast_sub (by omega : s0n ≤ sd), Nat.cast_sub (by omega : t0n ≤ td)]; field_simp
  have hdu_pos : 0 < du := by omega
  have hru_diff : ruHi - ruLo = (du : ℝ) / (ud : ℝ) := by
    dsimp only [ruHi, ruLo, du]; rw [Nat.cast_sub (le_of_lt huLo_lt)]; ring
  have hu_ge_lo : ruLo ≤ (1 - s) * (1 - t) := by
    rw [hruLo_eq]
    exact mul_le_mul (by linarith only [hs1]) (by linarith only [ht1])
      (by linarith only [hrt1_lt]) (by linarith only [hs1, hrs1_lt])
  have hu_le_hi : (1 - s) * (1 - t) ≤ ruHi := by
    rw [hruHi_eq]
    exact mul_le_mul (by linarith only [hs0]) (by linarith only [ht0])
      (by linarith only [ht1, hrt1_lt]) (by linarith only [hrs01, hrs1_lt])
  have hk1_bound :
      ((ruHi - (1 - s) * (1 - t)) / (ruHi - ruLo)) * ((hUloLo : ℝ) / (SCALE : ℝ)) +
      (((1 - s) * (1 - t) - ruLo) / (ruHi - ruLo)) * ((hUhiLo : ℝ) / (SCALE : ℝ)) ≤
      binEnt ((1 - s) * (1 - t)) := by
    have hch := binEnt_chord_ge (a := ruLo) (x := (1 - s) * (1 - t)) (b := ruHi)
      (by positivity)
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr huLo_lt) (Nat.cast_pos.mpr (Nat.mul_pos hsd htd)))
      (le_of_lt ((div_lt_one (Nat.cast_pos.mpr (Nat.mul_pos hsd htd))).mpr (Nat.cast_lt.mpr huHi_lt)))
      hu_ge_lo hu_le_hi
    have hdiff_pos : 0 < ruHi - ruLo := by rw [hru_diff]; positivity
    have hw1_nn : 0 ≤ (ruHi - (1 - s) * (1 - t)) / (ruHi - ruLo) :=
      div_nonneg (by linarith only [hu_le_hi]) (le_of_lt hdiff_pos)
    have hw2_nn : 0 ≤ ((1 - s) * (1 - t) - ruLo) / (ruHi - ruLo) :=
      div_nonneg (by linarith only [hu_ge_lo]) (le_of_lt hdiff_pos)
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hbuLo_s.2.2.1 hw1_nn)
                               (mul_le_mul_of_nonneg_left hbuHi_s.2.2.1 hw2_nn)) hch
  set Ls : ℝ := ((rs1 - s) / (rs1 - rs0)) * ((vs0 : ℝ) / (SCALE : ℝ)) +
      ((s - rs0) / (rs1 - rs0)) * ((vs1 : ℝ) / (SCALE : ℝ))
  set Lt : ℝ := ((rt1 - t) / (rt1 - rt0)) * ((vt0 : ℝ) / (SCALE : ℝ)) +
      ((t - rt0) / (rt1 - rt0)) * ((vt1 : ℝ) / (SCALE : ℝ))
  have hLs_le : Ls ≤ u2 s := by
    have hch := u2_chord_ge hrs0_pos hrs01 hrs1_lt hs0 hs1
    have h1 : 0 ≤ (rs1 - s) / (rs1 - rs0) := div_nonneg (by linarith only [hs1]) (sub_pos.mpr hrs01).le
    have h2 : 0 ≤ (s - rs0) / (rs1 - rs0) := div_nonneg (by linarith only [hs0]) (sub_pos.mpr hrs01).le
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hv0 h1) (mul_le_mul_of_nonneg_left hv1 h2)) hch
  have hLt_le : Lt ≤ u2 t := by
    have hch := u2_chord_ge hrt0_pos hrt01 hrt1_lt ht0 ht1
    have h1 : 0 ≤ (rt1 - t) / (rt1 - rt0) := div_nonneg (by linarith only [ht1]) (sub_pos.mpr hrt01).le
    have h2 : 0 ≤ (t - rt0) / (rt1 - rt0) := div_nonneg (by linarith only [ht0]) (sub_pos.mpr hrt01).le
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hw0 h1) (mul_le_mul_of_nonneg_left hw1 h2)) hch
  have hLt_nn : 0 ≤ Lt := by
    dsimp only [Lt]; have h1 : 0 < rt1 - rt0 := sub_pos.mpr hrt01
    exact add_nonneg (mul_nonneg (div_nonneg (by linarith only [ht1]) h1.le) (by positivity))
                     (mul_nonneg (div_nonneg (by linarith only [ht0]) h1.le) (by positivity))
  have hu2_bound :
      (((rs1 - s) / (rs1 - rs0)) * ((vs0 : ℝ) / (SCALE : ℝ)) +
        ((s - rs0) / (rs1 - rs0)) * ((vs1 : ℝ) / (SCALE : ℝ))) *
      (((rt1 - t) / (rt1 - rt0)) * ((vt0 : ℝ) / (SCALE : ℝ)) +
        ((t - rt0) / (rt1 - rt0)) * ((vt1 : ℝ) / (SCALE : ℝ))) ≤ u2 s * u2 t :=
    mul_le_mul hLs_le hLt_le hLt_nn (u2_nonneg s)
  have hbsm_s := binEntBoundsNat_sound hbsm
  have hbtm_s := binEntBoundsNat_sound hbtm
  have hgps_s := hpBoundsNat_sound hgps
  have hgpt_s := hpBoundsNat_sound hgpt
  have hHs_lin : binEnt s ≤
      ((rs1 - s) / (rs1 - rs0)) * ((hsUb0I.toNat : ℝ) / (SCALE : ℝ)) +
      ((s - rs0) / (rs1 - rs0)) * ((hsUb1I.toNat : ℝ) / (SCALE : ℝ)) :=
    binEnt_box_tangent_ub hs0p hs01 hs1lt hs0 hs1 hbsm_s.2.2.2 hgps_s.2.2.1 hgps_s.2.2.2 hhs0nn hhs1nn
  have hHt_lin : binEnt t ≤
      ((rt1 - t) / (rt1 - rt0)) * ((htUb0I.toNat : ℝ) / (SCALE : ℝ)) +
      ((t - rt0) / (rt1 - rt0)) * ((htUb1I.toNat : ℝ) / (SCALE : ℝ)) :=
    binEnt_box_tangent_ub ht0p ht01 ht1lt ht0 ht1 hbtm_s.2.2.2 hgpt_s.2.2.1 hgpt_s.2.2.2 hht0nn hht1nn
  have hAt_neg : (lamC / 2) * (t - cC) - 1 / 2 ≤ 0 := by
    have htR : t ≤ tRC := by
      have h1 : rt1 ≤ tRC := by
        dsimp only [rt1]; unfold tRC
        rw [div_le_div_iff₀ htd' (by unfold TR_DEN; norm_num), mul_comm (t1n : ℝ)]
        exact_mod_cast ht1R
      linarith only [ht1, h1]
    rw [tRC_eq] at htR; unfold lamC cC at htR ⊢; linarith only [htR]
  have hAs_neg : (lamC / 2) * (s - cC) - 1 / 2 ≤ 0 := by
    have hsR : s ≤ tRC := by
      have h1 : rs1 ≤ tRC := by
        dsimp only [rs1]; unfold tRC
        rw [div_le_div_iff₀ hsd' (by unfold TR_DEN; norm_num), mul_comm (s1n : ℝ)]
        exact_mod_cast hs1R
      linarith only [hs1, h1]
    rw [tRC_eq] at hsR; unfold lamC cC at hsR ⊢; linarith only [hsR]
  have hcorner_eq : ∀ (sn tn vs vt hsU htU : Nat),
      sn ≤ sd → tn ≤ td →
      uLoN ≤ (sd - sn) * (td - tn) → (sd - sn) * (td - tn) ≤ uHiN →
      TR_DEN * sn ≤ TR_NUM * sd → TR_DEN * tn ≤ TR_NUM * td →
      checkCorner sd td uLoN uHiN du hUloLo hUhiLo sn tn vs vt hsU htU = true →
      0 ≤ (1 - betaC) *
            (((ruHi - (1 - (sn : ℝ) / (sd : ℝ)) * (1 - (tn : ℝ) / (td : ℝ))) / (ruHi - ruLo)) *
              ((hUloLo : ℝ) / (SCALE : ℝ)) +
             (((1 - (sn : ℝ) / (sd : ℝ)) * (1 - (tn : ℝ) / (td : ℝ)) - ruLo) / (ruHi - ruLo)) *
              ((hUhiLo : ℝ) / (SCALE : ℝ))) +
          betaC * (((vs : ℝ) / (SCALE : ℝ)) * ((vt : ℝ) / (SCALE : ℝ))) +
          ((lamC / 2) * ((tn : ℝ) / (td : ℝ) - cC) - 1 / 2) * ((hsU : ℝ) / (SCALE : ℝ)) +
          ((lamC / 2) * ((sn : ℝ) / (sd : ℝ) - cC) - 1 / 2) * ((htU : ℝ) / (SCALE : ℝ)) := by
    intro sn tn vs vt hsU htU hsn htn hu1 hu2 hAs hAt hcc
    have hc := checkCorner_sound hsd htd hu1 hu2 hdu_pos hAs hAt hcc
    have hud_ne : (ud : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.mul_pos hsd htd))
    have h1 : (ruHi - (1 - (sn : ℝ) / (sd : ℝ)) * (1 - (tn : ℝ) / (td : ℝ))) / (ruHi - ruLo) =
        ((uHiN : ℝ) - (((sd - sn) * (td - tn) : Nat) : ℝ)) / (du : ℝ) := by
      rw [hru_diff]; dsimp only [ruHi, ud]
      push_cast; rw [Nat.cast_sub hsn, Nat.cast_sub htn]; field_simp
    have h2 : ((1 - (sn : ℝ) / (sd : ℝ)) * (1 - (tn : ℝ) / (td : ℝ)) - ruLo) / (ruHi - ruLo) =
        ((((sd - sn) * (td - tn) : Nat) : ℝ) - (uLoN : ℝ)) / (du : ℝ) := by
      rw [hru_diff]; dsimp only [ruLo, ud]
      push_cast; rw [Nat.cast_sub hsn, Nat.cast_sub htn]; field_simp
    rw [h1, h2]
    exact hc
  have hB00 := hcorner_eq s0n t0n vs0 vt0 hsUb0I.toNat htUb0I.toNat
    (by omega) (by omega) (by dsimp only [uLoN]; exact Nat.mul_le_mul (by omega) (by omega))
    le_rfl hs0R ht0R hc00
  have hB01 := hcorner_eq s0n t1n vs0 vt1 hsUb0I.toNat htUb1I.toNat
    (by omega) ht1d (by dsimp only [uLoN]; exact Nat.mul_le_mul (by omega) le_rfl)
    (by dsimp only [uHiN]; exact Nat.mul_le_mul le_rfl (by omega)) hs0R ht1R hc01
  have hB10 := hcorner_eq s1n t0n vs1 vt0 hsUb1I.toNat htUb0I.toNat
    hs1d (by omega) (by dsimp only [uLoN]; exact Nat.mul_le_mul le_rfl (by omega))
    (by dsimp only [uHiN]; exact Nat.mul_le_mul (by omega) le_rfl) hs1R ht0R hc10
  have hB11 := hcorner_eq s1n t1n vs1 vt1 hsUb1I.toNat htUb1I.toNat
    hs1d ht1d le_rfl (by dsimp only [uHiN]; exact Nat.mul_le_mul (by omega) (by omega))
    hs1R ht1R hc11
  exact @bilinear_box_nonneg
    rs0 rs1 rt0 rt1 ruLo ruHi
    ((hUloLo : ℝ) / (SCALE : ℝ)) ((hUhiLo : ℝ) / (SCALE : ℝ))
    ((vs0 : ℝ) / (SCALE : ℝ)) ((vs1 : ℝ) / (SCALE : ℝ))
    ((vt0 : ℝ) / (SCALE : ℝ)) ((vt1 : ℝ) / (SCALE : ℝ))
    ((hsUb0I.toNat : ℝ) / (SCALE : ℝ)) ((hsUb1I.toNat : ℝ) / (SCALE : ℝ))
    ((htUb0I.toNat : ℝ) / (SCALE : ℝ)) ((htUb1I.toNat : ℝ) / (SCALE : ℝ))
    s t
    hrs01 hrt01 hs0 hs1 ht0 ht1 hAs_neg hAt_neg
    hk1_bound hu2_bound hHs_lin hHt_lin hB00 hB01 hB10 hB11


private lemma div_le_div_of_nat_mul {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : (a : ℝ) / (b : ℝ) ≤ (c : ℝ) / (d : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_div_iff₀ hb' hd']
  exact_mod_cast h

private lemma checkStripChain_sound :
    ∀ (refs : List (Nat × Nat)) (x0n x1n xd cn cd : Nat),
      0 < xd → 0 < cd →
      checkStripChain lookupTile x0n x1n xd cn cd refs = true →
      ∀ {s t : ℝ},
        (x0n : ℝ) / (xd : ℝ) ≤ s → s ≤ (x1n : ℝ) / (xd : ℝ) →
        (cn : ℝ) / (cd : ℝ) ≤ t → t < tRC →
        0 ≤ M_ker s t
  | [], _, _, _, cn, cd, _, hcd, hchk, _, t, _, _, hct, htR => by
      have h1 : TR_NUM * cd ≤ cn * TR_DEN := of_decide_eq_true hchk
      have hTRd : 0 < TR_DEN := by unfold TR_DEN; decide
      have hle : tRC ≤ (cn : ℝ) / (cd : ℝ) := by
        unfold tRC
        exact div_le_div_of_nat_mul hTRd hcd h1
      linarith only [hct, htR, hle]
  | (pg, idx) :: rest, x0n, x1n, xd, cn, cd, hxd, hcd, hchk, s, t, hs0, hs1, hct, htR => by
      unfold checkStripChain at hchk
      cases hget : lookupTile pg idx with
      | none =>
          rw [hget] at hchk
          exact Bool.noConfusion hchk
      | some b =>
          rw [hget] at hchk
          rw [Bool.and_eq_true] at hchk
          rcases hchk with ⟨hcond, hrest⟩
          rcases of_decide_eq_true hcond with ⟨hbsd, hbtd, hbs0, hbs1, hbt0⟩
          rcases le_total t ((b.t1n : ℝ) / (b.td : ℝ)) with htle | htge
          · have hs0' : (b.s0n : ℝ) / (b.sd : ℝ) ≤ s :=
              le_trans (div_le_div_of_nat_mul hbsd hxd hbs0) hs0
            have hs1' : s ≤ (b.s1n : ℝ) / (b.sd : ℝ) :=
              le_trans hs1 (div_le_div_of_nat_mul hxd hbsd hbs1)
            have ht0' : (b.t0n : ℝ) / (b.td : ℝ) ≤ t :=
              le_trans (div_le_div_of_nat_mul hbtd hcd hbt0) hct
            exact checkLeaf_sound (lookupTile_valid hget) hs0' hs1' ht0' htle
          · exact checkStripChain_sound rest x0n x1n xd b.t1n b.td hxd hbtd hrest hs0 hs1 htge htR

theorem checkStripPartition_sound :
    ∀ (strips : List VerticalStrip) (cn cd : Nat),
      0 < cd →
      checkStripPartition lookupTile cn cd strips = true →
      ∀ {s t : ℝ},
        (cn : ℝ) / (cd : ℝ) ≤ s → s < t → t < tRC →
        0 ≤ M_ker s t
  | [], cn, cd, hcd, hchk, s, t, hcs, hst, htR => by
      have h1 : TR_NUM * cd ≤ cn * TR_DEN := of_decide_eq_true hchk
      have hTRd : 0 < TR_DEN := by unfold TR_DEN; decide
      have hle : tRC ≤ (cn : ℝ) / (cd : ℝ) := by
        unfold tRC
        exact div_le_div_of_nat_mul hTRd hcd h1
      linarith only [hcs, hst, htR, hle]
  | st :: rest, cn, cd, hcd, hchk, s, t, hcs, hst, htR => by
      unfold checkStripPartition at hchk
      rw [Bool.and_eq_true, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨hcond, hchain⟩, hrest⟩
      rcases of_decide_eq_true hcond with ⟨hxd, hx0⟩
      have hs0 : (st.x0n : ℝ) / (st.xd : ℝ) ≤ s :=
        le_trans (div_le_div_of_nat_mul hxd hcd hx0) hcs
      rcases le_total s ((st.x1n : ℝ) / (st.xd : ℝ)) with hsle | hsge
      · exact checkStripChain_sound st.refs st.x0n st.x1n st.xd st.x0n st.xd hxd hxd
          hchain hs0 hsle (le_of_lt (lt_of_le_of_lt hs0 hst)) htR
      · exact checkStripPartition_sound rest st.x1n st.xd hxd hrest hsge hst htR

private lemma ineq2_interior_lt {s t : ℝ}
    (hsmin : (1 : ℝ) / (S_MIN_DEN : ℝ) < s) (hst : s < t) (htR : t < tRC) :
    0 ≤ M_ker s t :=
  checkStripPartition_sound verticalStrips 1 S_MIN_DEN (by unfold S_MIN_DEN; decide)
    stripCover_valid (by simpa using le_of_lt hsmin) hst htR


private lemma continuousAt_M_ker_right {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ContinuousAt (fun t : ℝ => M_ker s t) s := by
  unfold M_ker
  have h1s : 0 < 1 - s := by linarith
  have hprod0 : 0 < (1 - s) * (1 - s) := mul_pos h1s h1s
  have hprod1 : (1 - s) * (1 - s) < 1 := by nlinarith
  have hg1 : ContinuousAt (fun t : ℝ => (1 - s) * (1 - t)) s :=
    (continuousAt_const.sub continuousAt_id).const_mul (1 - s)
  have hc1 : ContinuousAt (fun t : ℝ => binEnt ((1 - s) * (1 - t))) s :=
    ContinuousAt.comp (g := binEnt) (f := fun t : ℝ => (1 - s) * (1 - t))
      (hasDerivAt_binEnt_of_Ioo hprod0 hprod1).continuousAt hg1
  have hc2 : ContinuousAt u2 s := (hasDerivAt_u2 hs0 hs1).continuousAt
  have hc3 : ContinuousAt binEnt s := (hasDerivAt_binEnt_of_Ioo hs0 hs1).continuousAt
  have hA : ContinuousAt (fun t : ℝ => (1 - betaC) * binEnt ((1 - s) * (1 - t))) s :=
    hc1.const_mul (1 - betaC)
  have hB : ContinuousAt (fun t : ℝ => betaC * (u2 s * u2 t)) s :=
    (hc2.const_mul (u2 s)).const_mul betaC
  have hC1 : ContinuousAt (fun t : ℝ => (s - cC) * binEnt t) s :=
    hc3.const_mul (s - cC)
  have hC2 : ContinuousAt (fun t : ℝ => (t - cC) * binEnt s) s :=
    (continuousAt_id.sub continuousAt_const).mul_const (binEnt s)
  have hC : ContinuousAt (fun t : ℝ => (lamC / 2) * ((s - cC) * binEnt t + (t - cC) * binEnt s)) s :=
    (hC1.add hC2).const_mul (lamC / 2)
  have hD : ContinuousAt (fun t : ℝ => (binEnt s + binEnt t) / 2) s :=
    (continuousAt_const.add hc3).div_const 2
  exact ((hA.add hB).add hC).sub hD

private lemma ineq2_interior_diag {s : ℝ}
    (hsmin : (1 : ℝ) / (S_MIN_DEN : ℝ) < s) (hsR : s < tRC) :
    0 ≤ M_ker s s := by
  have hs0 : 0 < s := lt_trans (by unfold S_MIN_DEN; norm_num) hsmin
  have hs1 : s < 1 := lt_trans hsR tRC_lt_one
  have hcont := continuousAt_M_ker_right hs0 hs1
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ t in nhds s, M_ker s t < 0 := hcont.eventually (gt_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hεpos, hε⟩
  set δ := min (ε / 2) ((tRC - s) / 2)
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hdist : dist (s + δ) s < ε := by
    rw [Real.dist_eq, show s + δ - s = δ by ring, abs_of_pos hδpos]
    linarith [min_le_left (ε / 2) ((tRC - s) / 2)]
  have hneg := hε hdist
  have hpos := ineq2_interior_lt (t := s + δ) hsmin (by linarith)
    (by linarith [min_le_right (ε / 2) ((tRC - s) / 2)])
  linarith


private lemma M_ker_nonneg_ordered {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    0 ≤ M_ker s t := by
  have hs1 : s ≤ 1 := le_trans hst ht1
  have ht0 : 0 ≤ t := le_trans hs0 hst
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · unfold M_ker
    rw [binEnt_zero]
    have h1 : (1 - (0 : ℝ)) * (1 - t) = 1 - t := by ring
    rw [h1, binEnt_symm]
    have hu2 : 0 ≤ betaC * (u2 0 * u2 t) := by
      unfold betaC; exact mul_nonneg (by norm_num) (mul_nonneg (u2_nonneg _) (u2_nonneg _))
    have hbt := binEnt_nonneg ht0 ht1
    have hcoef : 0 ≤ (1 - betaC) + (lamC / 2) * (0 - cC) - 1 / 2 := by
      unfold betaC lamC cC; norm_num
    nlinarith
  by_cases htR : tRC ≤ t
  · exact ineq2_right_strip (le_of_lt hs0') hs1 htR ht1
  push Not at htR
  by_cases hsMin : s ≤ (1 : ℝ) / (S_MIN_DEN : ℝ)
  · exact ineq2_left_strip hs0' hsMin hst (le_of_lt htR)
  push Not at hsMin
  rcases eq_or_lt_of_le hst with rfl | hst'
  · exact ineq2_interior_diag hsMin htR
  · exact ineq2_interior_lt hsMin hst' htR

theorem ineq2_f70 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    (1 - betaC) * binEnt ((1 - s) * (1 - t)) +
    betaC * (Real.sqrt (binEnt ((1 - s) ^ 2 + f70 s ^ 2)) *
             Real.sqrt (binEnt ((1 - t) ^ 2 + f70 t ^ 2))) +
    (lamC / 2) * ((s - cC) * binEnt t + (t - cC) * binEnt s) ≥
    (binEnt s + binEnt t) / 2 := by
  intro s ⟨hs0, hs1⟩ t ⟨ht0, ht1⟩
  have hM : 0 ≤ M_ker s t := by
    rcases le_total s t with hst | hts
    · exact M_ker_nonneg_ordered hs0 hst ht1
    · rw [M_ker_symm]; exact M_ker_nonneg_ordered ht0 hts hs1
  unfold M_ker u2 at hM
  rw [P70_diag s, P70_diag t] at hM
  linarith

end C6a

end KernelInequality

section MainAssembly

namespace C6a

theorem admissibleBound_38288 : AdmissibleBound ((38288 : ℝ) / (100000 : ℝ)) := by
  have h := union_closed_lb_of_kernels (f := f70) (β := betaC) (lam := lamC) (c := cC)
    (by unfold betaC; norm_num)
    (by unfold betaC; norm_num)
    (by unfold lamC; norm_num)
    (by unfold cC; norm_num)
    (fun s hs => f70_bounds hs.1 hs.2)
    ineq1_f70
    ineq2_f70
  unfold cC at h
  exact h

theorem C_6_ge_exact : (38288 : ℝ) / (100000 : ℝ) ≤ C_6 :=
  le_csSup bddAbove_admissible admissibleBound_38288

end C6a

end MainAssembly
