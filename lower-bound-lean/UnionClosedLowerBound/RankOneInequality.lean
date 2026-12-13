module

public import UnionClosedLowerBound.EntropyCoupling
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real


@[expose] public section

namespace C6a

noncomputable def f70 (s : ℝ) : ℝ := ((7 : ℝ) / 10) * s * (1 - s)

noncomputable def P70 (s t : ℝ) : ℝ := (1 - s) * (1 - t) + f70 s * f70 t

private noncomputable def dPu (u v : ℝ) : ℝ :=
  -(1 - v) * (1 - ((49 : ℝ) / 100) * v * (1 - 2 * u))

private noncomputable def dPv (u v : ℝ) : ℝ :=
  -(1 - u) * (1 - ((49 : ℝ) / 100) * u * (1 - 2 * v))

private noncomputable def dPuv (u v : ℝ) : ℝ :=
  1 + ((49 : ℝ) / 100) * (1 - 2 * u) * (1 - 2 * v)

private lemma mvt_mono {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hd x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
      exact hnn x hx)

private lemma mvt_anti {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) :
    AntitoneOn f (Set.Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hd x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
      exact hnp x hx)

theorem f70_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ f70 s ∧ f70 s ≤ min s (1 - s) := by
  unfold f70
  exact ⟨by nlinarith, le_min (by nlinarith) (by nlinarith)⟩

theorem P70_diag (s : ℝ) : P70 s s = (1 - s) ^ 2 + f70 s ^ 2 := by
  unfold P70; ring

theorem P70_mem_Icc {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ P70 s t ∧ P70 s t ≤ 1 := by
  obtain ⟨hfs0, hfs1⟩ := f70_bounds hs0 hs1
  obtain ⟨hft0, hft1⟩ := f70_bounds ht0 ht1
  have := le_trans hfs1 (min_le_left _ _)
  have := le_trans hft1 (min_le_left _ _)
  have := le_trans hfs1 (min_le_right _ _)
  have := le_trans hft1 (min_le_right _ _)
  unfold P70; exact ⟨by nlinarith, by nlinarith⟩

theorem P70_mem_Ioo {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < P70 s t ∧ P70 s t < 1 := by
  unfold P70 f70
  have h1s : 0 < 1 - s := by linarith
  have h1t : 0 < 1 - t := by linarith
  refine ⟨by positivity, ?_⟩
  have hgap : 1 - ((1 - s) * (1 - t) + 7 / 10 * s * (1 - s) * (7 / 10 * t * (1 - t))) =
      s * (1 - t) + t * (1 - s) + s * t * (1 - (49 / 100) * ((1 - s) * (1 - t))) := by ring
  have : 0 < s * (1 - t) := mul_pos hs0 h1t
  have : 0 < t * (1 - s) := mul_pos ht0 h1s
  have : 0 < s * t * (1 - (49 / 100) * ((1 - s) * (1 - t))) :=
    mul_pos (mul_pos hs0 ht0) (by nlinarith)
  linarith

theorem binEnt_pos_of_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < binEnt p := by
  unfold binEnt nml
  have := Real.log_neg hp0 hp1
  have := Real.log_neg (show 0 < 1 - p by linarith) (show 1 - p < 1 by linarith)
  nlinarith


private lemma ratio_bound {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    P70 u v * dPuv u v ≤ (1 + P70 u v) * (dPu u v * dPv u v) := by
  have hdet : P70 u v * dPuv u v - dPu u v * dPv u v =
      ((49 : ℝ) / 100) * ((1 - u) * (1 - v)) ^ 2 := by
    unfold P70 f70 dPuv dPu dPv; ring
  have hfac : (51 : ℝ) / 100 ≤
      (1 - ((49 : ℝ) / 100) * v * (1 - 2 * u)) * (1 - ((49 : ℝ) / 100) * u * (1 - 2 * v)) := by
    by_cases ha : 1 - 2 * u ≤ 0
    · have h1 : 1 ≤ 1 - ((49 : ℝ) / 100) * v * (1 - 2 * u) := by nlinarith
      have h2 : (51 : ℝ) / 100 ≤ 1 - ((49 : ℝ) / 100) * u * (1 - 2 * v) := by nlinarith
      nlinarith
    · by_cases hb : 1 - 2 * v ≤ 0
      · have h1 : (51 : ℝ) / 100 ≤ 1 - ((49 : ℝ) / 100) * v * (1 - 2 * u) := by nlinarith
        have h2 : 1 ≤ 1 - ((49 : ℝ) / 100) * u * (1 - 2 * v) := by nlinarith
        nlinarith
      · have h1 : (75 : ℝ) / 100 ≤ 1 - ((49 : ℝ) / 100) * v * (1 - 2 * u) := by nlinarith
        have h2 : (75 : ℝ) / 100 ≤ 1 - ((49 : ℝ) / 100) * u * (1 - 2 * v) := by nlinarith
        nlinarith
  have huv_nn : 0 ≤ (1 - u) * (1 - v) := by nlinarith
  have hprod : ((51 : ℝ) / 100) * ((1 - u) * (1 - v)) ≤ dPu u v * dPv u v := by
    have heq : dPu u v * dPv u v = ((1 - u) * (1 - v)) *
        ((1 - ((49 : ℝ) / 100) * v * (1 - 2 * u)) * (1 - ((49 : ℝ) / 100) * u * (1 - 2 * v))) := by
      unfold dPu dPv; ring
    have := mul_le_mul_of_nonneg_left hfac huv_nn
    linarith
  have hPge : (1 - u) * (1 - v) ≤ P70 u v := by
    unfold P70 f70
    have : 0 < 1 - u := by linarith
    have : 0 < 1 - v := by linarith
    have : 0 ≤ 7 / 10 * u * (1 - u) * (7 / 10 * v * (1 - v)) := by positivity
    linarith
  have hmul : ((1 - u) * (1 - v)) * (((51 : ℝ) / 100) * ((1 - u) * (1 - v))) ≤
      P70 u v * (dPu u v * dPv u v) :=
    mul_le_mul hPge hprod (by nlinarith) (by nlinarith)
  nlinarith [sq_nonneg ((1 - u) * (1 - v))]

private lemma log1sub_sandwich {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    p + p ^ 2 / 2 ≤ -Real.log (1 - p) ∧ -Real.log (1 - p) ≤ p * (2 - p) / (2 * (1 - p)) := by
  constructor
  · have hd : ∀ x ∈ Set.Icc (0 : ℝ) p,
        HasDerivAt (fun t => -Real.log (1 - t) - (t + t ^ 2 / 2)) (x ^ 2 / (1 - x)) x := by
      intro x hx
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have h1 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := by
        simpa using ((hasDerivAt_id' x).const_sub (1 : ℝ)).log h1x
      have h2 : HasDerivAt (fun t => t + t ^ 2 / 2) (1 + x) x := by
        convert (hasDerivAt_id' x).fun_add ((hasDerivAt_pow 2 x).div_const 2) using 1; ring
      convert h1.fun_neg.fun_sub h2 using 1; field_simp; ring
    have hle := mvt_mono hd (fun x hx => div_nonneg (sq_nonneg x) (by linarith [hx.2]))
      ⟨le_rfl, hp0⟩ ⟨hp0, le_rfl⟩ hp0
    simp at hle; linarith
  · have hd : ∀ x ∈ Set.Icc (0 : ℝ) p,
        HasDerivAt (fun t => t * (2 - t) / (2 * (1 - t)) + Real.log (1 - t))
          (x ^ 2 / (2 * (1 - x) ^ 2)) x := by
      intro x hx
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have hnum : HasDerivAt (fun t => t * (2 - t)) (2 - 2 * x) x := by
        convert (hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub (2 : ℝ)) using 1; ring
      have hden : HasDerivAt (fun t => 2 * (1 - t)) (-2) x := by
        convert ((hasDerivAt_id' x).const_sub (1 : ℝ)).const_mul (2 : ℝ) using 1; ring
      have hl : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := by
        simpa using ((hasDerivAt_id' x).const_sub (1 : ℝ)).log h1x
      convert (hnum.fun_div hden (by linarith [hx.2])).fun_add hl using 1
      field_simp; ring
    have hle := mvt_mono hd (fun x _ => by positivity) ⟨le_rfl, hp0⟩ ⟨hp0, le_rfl⟩ hp0
    simp at hle; linarith

private lemma univariate_mixed_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ (1 : ℝ) / 2) :
    (1 + p) * Real.log ((1 - p) / p) * binEnt p ≤
      binEnt p / (1 - p) + p * (Real.log ((1 - p) / p)) ^ 2 := by
  have h1p : 0 < 1 - p := by linarith
  have hlt1 : p < 1 := by linarith
  set L := -Real.log p
  set M := -Real.log (1 - p)
  have hL : 0 < L := by dsimp only [L]; linarith [Real.log_neg hp0 hlt1]
  obtain ⟨hMlo, hMhi⟩ := log1sub_sandwich (le_of_lt hp0) hlt1
  have hbin : binEnt p = p * L + (1 - p) * M := by unfold binEnt nml L M; ring
  have hdh : Real.log ((1 - p) / p) = L - M := by
    rw [Real.log_div (ne_of_gt h1p) (ne_of_gt hp0)]; unfold L M; ring
  have hrew : binEnt p / (1 - p) + p * (Real.log ((1 - p) / p)) ^ 2 -
      (1 + p) * Real.log ((1 - p) / p) * binEnt p =
      (p / (1 - p) - M) * L + M * (1 + M + p * (1 - p) * M) -
        p * (1 - 2 * p) * M * L - p ^ 2 * L ^ 2 := by
    rw [hbin, hdh]; field_simp; ring
  set t := p ^ ((1 : ℝ) / 6)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hp0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one (le_of_lt hp0) (le_of_lt hlt1) (by norm_num)
  have ht6 : t ^ 6 = p := by
    rw [← Real.rpow_natCast t 6]; dsimp only [t]
    rw [← Real.rpow_mul (le_of_lt hp0)]; norm_num
  have hLhi : L ≤ 6 * (1 - t) / t := by
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht0)
    have h2 : L = 6 * Real.log (1 / t) := by
      dsimp only [L]
      rw [← ht6, Real.log_pow, Real.log_div one_ne_zero (ne_of_gt ht0), Real.log_one]; ring
    rw [h2, show 6 * (1 - t) / t = 6 * (1 / t - 1) by field_simp]; linarith
  have ht1_nn : 0 ≤ (p / (1 - p) - M) * L := by
    have : p * (2 - p) / (2 * (1 - p)) ≤ p / (1 - p) :=
      (div_le_div_iff₀ (by linarith) h1p).2 (by nlinarith)
    exact mul_nonneg (by linarith) (le_of_lt hL)
  have ht2_ge : p * (1 + (3 : ℝ) / 2 * p) ≤ M * (1 + M + p * (1 - p) * M) := by
    have : 0 ≤ p * (1 - p) * M ^ 2 := by positivity
    nlinarith
  have h12pM : (1 - 2 * p) * M ≤ p := by
    have h1 : (1 - 2 * p) * (p * (2 - p) / (2 * (1 - p))) ≤ p := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < 2 * (1 - p))]; nlinarith
    have := mul_le_mul_of_nonneg_left hMhi (show 0 ≤ 1 - 2 * p by linarith)
    linarith
  have ht3_le : p * (1 - 2 * p) * M * L ≤ p * (6 * t ^ 5 * (1 - t)) := by
    have hA : p * (1 - 2 * p) * M ≤ p ^ 2 := by nlinarith
    have hB : p * (1 - 2 * p) * M * L ≤ p ^ 2 * (6 * (1 - t) / t) :=
      le_trans (mul_le_mul_of_nonneg_right hA (le_of_lt hL)) (mul_le_mul_of_nonneg_left hLhi (sq_nonneg p))
    have htne : t ≠ 0 := ne_of_gt ht0
    rwa [show p ^ 2 * (6 * (1 - t) / t) = p * (6 * t ^ 5 * (1 - t)) by rw [← ht6]; field_simp] at hB
  have ht4_le : p ^ 2 * L ^ 2 ≤ p * (36 * t ^ 4 * (1 - t) ^ 2) := by
    have hB : p ^ 2 * L ^ 2 ≤ p ^ 2 * (6 * (1 - t) / t) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg p)
    have htne : t ≠ 0 := ne_of_gt ht0
    rwa [show p ^ 2 * (6 * (1 - t) / t) ^ 2 = p * (36 * t ^ 4 * (1 - t) ^ 2) by
      rw [← ht6]; field_simp; ring] at hB
  have hpoly : 0 ≤ 1 + (3 : ℝ) / 2 * t ^ 6 - 6 * t ^ 5 * (1 - t) - 36 * t ^ 4 * (1 - t) ^ 2 := by
    have hid : 243 * (2 * (1 + (3 : ℝ) / 2 * t ^ 6 - 6 * t ^ 5 * (1 - t) - 36 * t ^ 4 * (1 - t) ^ 2)) =
        (3 * t - 2) ^ 2 * (112 + 336 * t + 756 * t ^ 2 + 1512 * t ^ 3 - 1539 * t ^ 4) + 38 := by ring
    have : t ^ 4 ≤ t ^ 3 := by nlinarith [pow_nonneg (le_of_lt ht0) 3]
    have : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
    have : 0 ≤ 112 + 336 * t + 756 * t ^ 2 + 1512 * t ^ 3 - 1539 * t ^ 4 := by
      nlinarith [pow_nonneg (le_of_lt ht0) 4]
    have : 0 ≤ (3 * t - 2) ^ 2 * (112 + 336 * t + 756 * t ^ 2 + 1512 * t ^ 3 - 1539 * t ^ 4) :=
      mul_nonneg (sq_nonneg _) this
    linarith
  have hp_poly := mul_nonneg (le_of_lt hp0) hpoly
  rw [ht6] at hp_poly
  linarith


private lemma deriv_binEnt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt binEnt (Real.log ((1 - p) / p)) p := by
  have h1p : 0 < 1 - p := by linarith
  have h1 : HasDerivAt (fun x => x * Real.log x) (Real.log p + 1) p := by
    convert (hasDerivAt_id' p).fun_mul (Real.hasDerivAt_log (ne_of_gt hp0)) using 1; field_simp
  have hsub : HasDerivAt (fun x => 1 - x) (-1) p := by
    simpa using (hasDerivAt_id' p).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - p) + 1)) p := by
    convert hsub.fun_mul (hsub.log (ne_of_gt h1p)) using 1; field_simp; ring
  have hcomb : HasDerivAt binEnt (-(Real.log p + 1) + -(-(Real.log (1 - p) + 1))) p :=
    h1.fun_neg.fun_add h2.fun_neg
  convert hcomb using 1
  rw [Real.log_div (ne_of_gt h1p) (ne_of_gt hp0)]; ring

private lemma deriv_P70_u (u v : ℝ) : HasDerivAt (fun x => P70 x v) (dPu u v) u := by
  unfold P70 f70 dPu
  have h1 := ((hasDerivAt_id' u).const_sub (1 : ℝ)).mul_const (1 - v)
  have hx := ((hasDerivAt_id' u).const_mul ((7 : ℝ) / 10)).fun_mul ((hasDerivAt_id' u).const_sub (1 : ℝ))
  convert h1.fun_add (hx.mul_const (7 / 10 * v * (1 - v))) using 1; ring

private lemma deriv_P70_v (u v : ℝ) : HasDerivAt (fun y => P70 u y) (dPv u v) v := by
  have : (fun y => P70 u y) = (fun y => P70 y u) := funext fun y => by unfold P70 f70; ring
  rw [this]; simpa [dPu, dPv] using deriv_P70_u v u

private lemma deriv_dPu_v (u v : ℝ) : HasDerivAt (fun y => dPu u y) (dPuv u v) v := by
  unfold dPu dPuv
  have h1 := ((hasDerivAt_id' v).const_sub (1 : ℝ)).fun_neg
  have h2 := (((hasDerivAt_id' v).const_mul ((49 : ℝ) / 100)).mul_const (1 - 2 * u)).const_sub (1 : ℝ)
  convert h1.fun_mul h2 using 1; ring

private noncomputable def logEntDerivU (u v : ℝ) : ℝ :=
  Real.log ((1 - P70 u v) / P70 u v) * dPu u v / binEnt (P70 u v)

private lemma deriv_log_binEnt_u {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    HasDerivAt (fun x => Real.log (binEnt (P70 x v))) (logEntDerivU u v) u := by
  obtain ⟨hP0, hP1⟩ := P70_mem_Ioo hu0 hu1 hv0 hv1
  exact (HasDerivAt.comp u (deriv_binEnt hP0 hP1) (deriv_P70_u u v)).log
    (ne_of_gt (binEnt_pos_of_mem_Ioo hP0 hP1))

private lemma deriv_logEntDerivU_v_nonpos {u v : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    ∃ d : ℝ, HasDerivAt (fun y => logEntDerivU u y) d v ∧ d ≤ 0 := by
  obtain ⟨hP0, hP1⟩ := P70_mem_Ioo hu0 hu1 hv0 hv1
  have h1P : 0 < 1 - P70 u v := by linarith
  have hB := binEnt_pos_of_mem_Ioo hP0 hP1
  set p := P70 u v; set pu := dPu u v; set pv := dPv u v; set puv := dPuv u v
  set H := binEnt p; set Hp := Real.log ((1 - p) / p)
  have hdP := deriv_P70_v u v
  have hdH : HasDerivAt (fun y => binEnt (P70 u y)) (Hp * pv) v :=
    HasDerivAt.comp v (deriv_binEnt hP0 hP1) hdP
  have hdHp : HasDerivAt (fun y => Real.log ((1 - P70 u y) / P70 u y))
      (-(1 / (p * (1 - p))) * pv) v := by
    have hq : HasDerivAt (fun y => (1 - P70 u y) / P70 u y) (-(pv / p ^ 2)) v := by
      convert (hdP.const_sub (1 : ℝ)).fun_div hdP (ne_of_gt hP0) using 1
      change -(pv / p ^ 2) = (-pv * p - (1 - p) * pv) / p ^ 2; field_simp; ring
    convert hq.log (ne_of_gt (div_pos h1P hP0)) using 1
    change -(1 / (p * (1 - p))) * pv = -(pv / p ^ 2) / ((1 - p) / p); field_simp
  have hdg := (hdHp.fun_mul (deriv_dPu_v u v)).fun_div hdH (ne_of_gt hB)
  refine ⟨_, hdg, div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg H)⟩
  have hpu : pu < 0 := by
    unfold pu dPu
    have : 0 < 1 - ((49 : ℝ) / 100) * v * (1 - 2 * u) := by nlinarith
    nlinarith
  have hpv : pv < 0 := by
    unfold pv dPv
    have : 0 < 1 - ((49 : ℝ) / 100) * u * (1 - 2 * v) := by nlinarith
    nlinarith
  have hprod : 0 < pu * pv := mul_pos_of_neg_of_neg hpu hpv
  have hpuv : 0 < puv := by
    unfold puv dPuv
    have : -(1 : ℝ) < (1 - 2 * u) * (1 - 2 * v) := by nlinarith
    nlinarith
  by_cases hph : p ≤ (1 : ℝ) / 2
  · have hHp_nn : 0 ≤ Hp := Real.log_nonneg ((one_le_div hP0).2 (by linarith))
    have huni := univariate_mixed_bound hP0 hph
    have hrat := ratio_bound hu0 hu1 hv0 hv1
    have hnum : (((-(1 / (p * (1 - p))) * pv) * pu + Hp * puv) * H - (Hp * pu) * (Hp * pv)) * p =
        (p * puv) * (Hp * H) - (pu * pv) * (H / (1 - p) + p * Hp ^ 2) := by
      field_simp; ring
    have hle : (p * puv) * (Hp * H) - (pu * pv) * (H / (1 - p) + p * Hp ^ 2) ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_right hrat (mul_nonneg hHp_nn (le_of_lt hB))
      have h2 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hprod) (show (1 + p) * Hp * H - (H / (1 - p) + p * Hp ^ 2) ≤ 0 by linarith)
      nlinarith
    nlinarith
  · have hHp_np : Hp ≤ 0 := Real.log_nonpos (le_of_lt (div_pos h1P hP0)) ((div_le_one hP0).2 (by linarith))
    have ht1 : 0 < (1 / (p * (1 - p))) * (pu * pv) * H :=
      mul_pos (mul_pos (one_div_pos.2 (mul_pos hP0 h1P)) hprod) hB
    have ht2 : Hp * puv * H ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hHp_np (le_of_lt hpuv)) (le_of_lt hB)
    have ht3 : 0 ≤ (Hp * pu) * (Hp * pv) := by
      rw [show (Hp * pu) * (Hp * pv) = Hp ^ 2 * (pu * pv) by ring]
      exact mul_nonneg (sq_nonneg Hp) (le_of_lt hprod)
    linarith

private lemma log_binEnt_submod {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) :
    Real.log (binEnt (P70 s s)) + Real.log (binEnt (P70 t t)) ≤ 2 * Real.log (binEnt (P70 s t)) := by
  have hg_anti : ∀ u ∈ Set.Ioo (0 : ℝ) 1, logEntDerivU u t ≤ logEntDerivU u s := by
    intro u ⟨hu0, hu1⟩
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun y hy => (deriv_logEntDerivU_v_nonpos hu0 hu1 (lt_of_lt_of_le hs0 hy.1) (lt_of_le_of_lt hy.2 ht1)).choose_spec.1.continuousAt.continuousWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        exact (deriv_logEntDerivU_v_nonpos hu0 hu1 (lt_trans hs0 hy.1) (lt_trans hy.2 ht1)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        obtain ⟨d, hd, hle⟩ := deriv_logEntDerivU_v_nonpos hu0 hu1 (lt_trans hs0 hy.1) (lt_trans hy.2 ht1)
        rwa [hd.deriv])
    exact hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hφ_anti := mvt_anti
    (f := fun u => Real.log (binEnt (P70 u t)) - Real.log (binEnt (P70 u s)))
    (f' := fun u => logEntDerivU u t - logEntDerivU u s)
    (fun u hu => (deriv_log_binEnt_u (lt_of_lt_of_le hs0 hu.1) (lt_of_le_of_lt hu.2 ht1)
        (lt_of_lt_of_le hs0 hst) ht1).fun_sub
      (deriv_log_binEnt_u (lt_of_lt_of_le hs0 hu.1) (lt_of_le_of_lt hu.2 ht1)
        hs0 (lt_of_le_of_lt hst ht1)))
    (fun u hu => by linarith [hg_anti u ⟨lt_trans hs0 hu.1, lt_trans hu.2 ht1⟩])
  have hle := hφ_anti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  dsimp only at hle
  have hsym : P70 t s = P70 s t := by unfold P70 f70; ring
  rw [hsym] at hle; linarith

theorem ineq1_f70 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    binEnt ((1 - s) * (1 - t) + f70 s * f70 t) ≥
      Real.sqrt (binEnt ((1 - s) ^ 2 + f70 s ^ 2)) *
      Real.sqrt (binEnt ((1 - t) ^ 2 + f70 t ^ 2)) := by
  intro s ⟨hs0, hs1⟩ t ⟨ht0, ht1⟩
  change Real.sqrt (binEnt ((1 - s) ^ 2 + f70 s ^ 2)) *
      Real.sqrt (binEnt ((1 - t) ^ 2 + f70 t ^ 2)) ≤ binEnt (P70 s t)
  rw [← P70_diag s, ← P70_diag t]
  have hBst_nn := binEnt_nonneg (P70_mem_Icc hs0 hs1 ht0 ht1).1 (P70_mem_Icc hs0 hs1 ht0 ht1).2
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · rw [show P70 0 0 = 1 by unfold P70 f70; norm_num, binEnt_one, Real.sqrt_zero, zero_mul]; exact hBst_nn
  rcases eq_or_lt_of_le hs1 with rfl | hs1'
  · rw [show P70 1 1 = 0 by unfold P70 f70; norm_num, binEnt_zero, Real.sqrt_zero, zero_mul]; exact hBst_nn
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · rw [show P70 0 0 = 1 by unfold P70 f70; norm_num, binEnt_one, Real.sqrt_zero, mul_zero]; exact hBst_nn
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · rw [show P70 1 1 = 0 by unfold P70 f70; norm_num, binEnt_zero, Real.sqrt_zero, mul_zero]; exact hBst_nn
  have hsub : Real.log (binEnt (P70 s s)) + Real.log (binEnt (P70 t t)) ≤ 2 * Real.log (binEnt (P70 s t)) := by
    rcases le_total s t with hst | hts
    · exact log_binEnt_submod hs0' hst ht1'
    · rw [add_comm, show P70 s t = P70 t s by unfold P70 f70; ring]
      exact log_binEnt_submod ht0' hts hs1'
  have hss := binEnt_pos_of_mem_Ioo (P70_mem_Ioo hs0' hs1' hs0' hs1').1 (P70_mem_Ioo hs0' hs1' hs0' hs1').2
  have htt := binEnt_pos_of_mem_Ioo (P70_mem_Ioo ht0' ht1' ht0' ht1').1 (P70_mem_Ioo ht0' ht1' ht0' ht1').2
  have hst := binEnt_pos_of_mem_Ioo (P70_mem_Ioo hs0' hs1' ht0' ht1').1 (P70_mem_Ioo hs0' hs1' ht0' ht1').2
  have hexp := Real.exp_le_exp.mpr hsub
  rw [Real.exp_add, Real.exp_log hss, Real.exp_log htt, two_mul, Real.exp_add, Real.exp_log hst, ← sq] at hexp
  have hsq : (Real.sqrt (binEnt (P70 s s)) * Real.sqrt (binEnt (P70 t t))) ^ 2 ≤ (binEnt (P70 s t)) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (le_of_lt hss), Real.sq_sqrt (le_of_lt htt)]
  nlinarith [Real.sqrt_nonneg (binEnt (P70 s s)), Real.sqrt_nonneg (binEnt (P70 t t))]

end C6a
