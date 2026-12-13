module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic


@[expose] public section

namespace C6a

open Finset


def IsUnionClosed {N : ℕ} (F : Finset (Finset (Fin N))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def AdmissibleBound (c : ℝ) : Prop :=
  ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    F.Nonempty → (∃ A ∈ F, A.Nonempty) → IsUnionClosed F →
    ∃ i : Fin N, c * (F.card : ℝ) ≤ ((F.filter (fun A => i ∈ A)).card : ℝ)

noncomputable def C_6 : ℝ :=
  sSup {c : ℝ | AdmissibleBound c}


theorem admissibleBound_le_half {c : ℝ} (hc : AdmissibleBound c) : c ≤ (1 : ℝ) / 2 := by
  let F : Finset (Finset (Fin 1)) := {∅, {0}}
  have hne : F.Nonempty := ⟨∅, by simp [F]⟩
  have hneA : ∃ A ∈ F, A.Nonempty := ⟨{0}, by simp [F], ⟨0, by simp⟩⟩
  have huc : IsUnionClosed F := by
    intro A hA B hB
    simp only [F, mem_insert, mem_singleton] at hA hB ⊢
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp
  obtain ⟨i, hi⟩ := hc 1 F hne hneA huc
  have hi0 : i = 0 := Subsingleton.elim i 0
  subst hi0
  have hcard : F.card = 2 := by decide
  have hfilt : (F.filter (fun A => (0 : Fin 1) ∈ A)).card = 1 := by decide
  rw [hcard, hfilt] at hi
  norm_num at hi
  linarith

theorem bddAbove_admissible : BddAbove {c : ℝ | AdmissibleBound c} :=
  ⟨(1 : ℝ) / 2, fun _ hc => admissibleBound_le_half hc⟩

theorem admissibleBound_zero : AdmissibleBound 0 := by
  intro N F _ ⟨A, _, a, _⟩ _
  exact ⟨a, by simp⟩

theorem C_6_le_half : C_6 ≤ (1 : ℝ) / 2 :=
  csSup_le ⟨0, admissibleBound_zero⟩ fun _ hc => admissibleBound_le_half hc


noncomputable def nml (x : ℝ) : ℝ := -(x * Real.log x)

noncomputable def binEnt (x : ℝ) : ℝ := nml x + nml (1 - x)

theorem nml_zero : nml 0 = 0 := by simp [nml]
theorem nml_one : nml 1 = 0 := by simp [nml]

theorem nml_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ nml x := by
  unfold nml
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · have hlog : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt hpos) hx1
    nlinarith

theorem binEnt_zero : binEnt 0 = 0 := by simp [binEnt, nml]
theorem binEnt_one : binEnt 1 = 0 := by simp [binEnt, nml]
theorem binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  unfold binEnt; ring_nf

theorem binEnt_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEnt x :=
  add_nonneg (nml_nonneg hx0 hx1) (nml_nonneg (by linarith) (by linarith))

theorem nml_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    nml (a * b) = b * nml a + a * nml b := by
  unfold nml
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp
  rw [Real.log_mul (ne_of_gt ha') (ne_of_gt hb')]
  ring

theorem nml_add_mul_log_le {x μ : ℝ} (hx0 : 0 ≤ x) (hμ0 : 0 < μ) :
    nml x + x * Real.log μ ≤ μ - x := by
  unfold nml
  rcases eq_or_lt_of_le hx0 with rfl | hx'
  · simp; linarith
  · have hdiv : Real.log (μ / x) ≤ μ / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hμ0 hx')
    rw [Real.log_div (ne_of_gt hμ0) (ne_of_gt hx')] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hx')
    have hxne : x ≠ 0 := ne_of_gt hx'
    have hsimp : x * (μ / x - 1) = μ - x := by field_simp
    linarith

theorem binEnt_jensen {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    ∑ i ∈ s, w i * binEnt (x i) ≤ binEnt (∑ i ∈ s, w i * x i) := by
  set μ := ∑ i ∈ s, w i * x i
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hx0 i hi)
  have hμ1 : μ ≤ 1 := by
    calc μ ≤ ∑ i ∈ s, w i * 1 :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx1 i hi) (hw i hi)
      _ = 1 := by simpa using hsum
  rcases eq_or_lt_of_le hμ0 with hμ_eq0 | hμ_pos
  · have hall : ∀ i ∈ s, w i * binEnt (x i) = 0 := by
      intro i hi
      have hterm : w i * x i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hw j hj) (hx0 j hj)).mp
          hμ_eq0.symm i hi
      rcases mul_eq_zero.mp hterm with hwi | hxi
      · simp [hwi]
      · simp [hxi, binEnt_zero]
    rw [Finset.sum_eq_zero hall, ← hμ_eq0, binEnt_zero]
  rcases eq_or_lt_of_le hμ1 with hμ_eq1 | hμ_lt1
  · have h1m : ∑ i ∈ s, w i * (1 - x i) = 0 := by
      have : ∑ i ∈ s, w i * (1 - x i) = (∑ i ∈ s, w i) - ∑ i ∈ s, w i * x i := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hall : ∀ i ∈ s, w i * binEnt (x i) = 0 := by
      intro i hi
      have hterm : w i * (1 - x i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
          mul_nonneg (hw j hj) (by linarith [hx1 j hj])).mp h1m i hi
      rcases mul_eq_zero.mp hterm with hwi | hxi
      · simp [hwi]
      · have : x i = 1 := by linarith
        simp [this, binEnt_one]
    rw [Finset.sum_eq_zero hall, hμ_eq1, binEnt_one]
  have h1μ : 0 < 1 - μ := by linarith
  have hterm : ∀ i ∈ s,
      w i * binEnt (x i) + w i * x i * Real.log μ + w i * (1 - x i) * Real.log (1 - μ) ≤ 0 := by
    intro i hi
    have h1 := nml_add_mul_log_le (hx0 i hi) hμ_pos
    have h2 := nml_add_mul_log_le (by linarith [hx1 i hi] : 0 ≤ 1 - x i) h1μ
    have hsum12 : binEnt (x i) + x i * Real.log μ + (1 - x i) * Real.log (1 - μ) ≤ 0 := by
      unfold binEnt; linarith
    have := mul_le_mul_of_nonneg_left hsum12 (hw i hi)
    linarith
  have htot := Finset.sum_le_sum hterm
  simp only [Finset.sum_const_zero, Finset.sum_add_distrib, ← Finset.sum_mul] at htot
  have h1mx : ∑ i ∈ s, w i * (1 - x i) = 1 - μ := by
    have : ∑ i ∈ s, w i * (1 - x i) = (∑ i ∈ s, w i) - ∑ i ∈ s, w i * x i := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  rw [h1mx] at htot
  have hdef : binEnt μ = -(μ * Real.log μ) + -((1 - μ) * Real.log (1 - μ)) := rfl
  linarith

theorem binEnt_jensen_unnorm {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    ∑ i ∈ s, w i * binEnt (x i) ≤
      (∑ i ∈ s, w i) * binEnt (if ∑ i ∈ s, w i = 0 then 0 else (∑ i ∈ s, w i * x i) / (∑ i ∈ s, w i)) := by
  set W := ∑ i ∈ s, w i
  have hW0 : 0 ≤ W := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hW0 with hW | hWpos
  · have hall : ∀ i ∈ s, w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW.symm
    have hL : ∑ i ∈ s, w i * binEnt (x i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hall i hi]
    rw [hL, ← hW, zero_mul]
  · have hWne : W ≠ 0 := ne_of_gt hWpos
    simp only [hWne, ↓reduceIte]
    have hnorm := binEnt_jensen s (fun i => w i / W) x
      (fun i hi => div_nonneg (hw i hi) (le_of_lt hWpos))
      (by rw [← Finset.sum_div, div_self hWne])
      hx0 hx1
    have harg : (∑ i ∈ s, (w i / W) * x i) = (∑ i ∈ s, w i * x i) / W := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [harg] at hnorm
    have hmul := mul_le_mul_of_nonneg_left hnorm (le_of_lt hWpos)
    have hlhs : W * ∑ i ∈ s, (w i / W) * binEnt (x i) = ∑ i ∈ s, w i * binEnt (x i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by field_simp
    linarith


noncomputable def shannonEnt {α : Type*} [Fintype α] (P : α → ℝ) : ℝ :=
  ∑ x : α, nml (P x)

theorem shannonEnt_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → ℝ) :
    shannonEnt (P ∘ e) = shannonEnt P := by
  unfold shannonEnt
  exact Fintype.sum_equiv e (fun a => nml (P (e a))) (fun b => nml (P b)) (fun _ => rfl)

theorem shannonEnt_le_log_card {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hSne : S.Nonempty) (P : α → ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hPsum : ∑ x, P x = 1) (hsupp : ∀ x, x ∉ S → P x = 0) :
    shannonEnt P ≤ Real.log (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hinv_pos : (0 : ℝ) < 1 / (S.card : ℝ) := one_div_pos.mpr hcard_pos
  have hsumS : ∑ x ∈ S, P x = 1 := by
    rw [← hPsum]
    exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hsupp x hx
  have hentS : shannonEnt P = ∑ x ∈ S, nml (P x) := by
    unfold shannonEnt
    symm
    exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by rw [hsupp x hx, nml_zero]
  rw [hentS]
  have hterm : ∀ x ∈ S, nml (P x) + P x * Real.log (1 / (S.card : ℝ)) ≤ 1 / (S.card : ℝ) - P x :=
    fun x _ => nml_add_mul_log_le (hP0 x) hinv_pos
  have htot := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumS,
    Finset.sum_const, nsmul_eq_mul, one_mul] at htot
  have hcancel : (S.card : ℝ) * (1 / (S.card : ℝ)) = 1 := by field_simp
  have hlog : Real.log (1 / (S.card : ℝ)) = -Real.log (S.card : ℝ) := by
    rw [Real.log_div one_ne_zero (ne_of_gt hcard_pos), Real.log_one, zero_sub]
  rw [hcancel, hlog] at htot
  linarith

theorem shannonEnt_unif {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hSne : S.Nonempty) :
    shannonEnt (fun x => if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) = Real.log (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hne : (S.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  unfold shannonEnt
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by simp [hx, nml_zero])]
  have hcongr : ∑ x ∈ S, nml (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) =
      ∑ _x ∈ S, nml (1 / (S.card : ℝ)) :=
    Finset.sum_congr rfl fun x hx => by simp [hx]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  unfold nml
  have hlog : Real.log (1 / (S.card : ℝ)) = -Real.log (S.card : ℝ) := by
    rw [Real.log_div one_ne_zero hne, Real.log_one, zero_sub]
  rw [hlog]
  field_simp

def margFst {α : Type*} (P : α × Bool → ℝ) (a : α) : ℝ :=
  P (a, false) + P (a, true)

noncomputable def condTrue {α : Type*} (P : α × Bool → ℝ) (a : α) : ℝ :=
  if margFst P a = 0 then 0 else P (a, true) / margFst P a

theorem margFst_nonneg {α : Type*} {P : α × Bool → ℝ} (hP : ∀ p, 0 ≤ P p) (a : α) :
    0 ≤ margFst P a := add_nonneg (hP (a, false)) (hP (a, true))

theorem condTrue_mem_Icc {α : Type*} {P : α × Bool → ℝ} (hP : ∀ p, 0 ≤ P p) (a : α) :
    0 ≤ condTrue P a ∧ condTrue P a ≤ 1 := by
  unfold condTrue
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < margFst P a := lt_of_le_of_ne (margFst_nonneg hP a) (Ne.symm h)
    refine ⟨div_nonneg (hP (a, true)) (le_of_lt hpos), ?_⟩
    rw [div_le_one hpos]
    unfold margFst; linarith [hP (a, false)]

theorem shannonEnt_prod_bool {α : Type*} [Fintype α] (P : α × Bool → ℝ)
    (hP : ∀ p, 0 ≤ P p) :
    shannonEnt P = shannonEnt (margFst P) + ∑ a : α, margFst P a * binEnt (condTrue P a) := by
  unfold shannonEnt
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  set W := margFst P a
  have hW0 : 0 ≤ W := margFst_nonneg hP a
  rcases eq_or_lt_of_le hW0 with hW | hWpos
  · have hW' : P (a, false) + P (a, true) = 0 := hW.symm
    have hf : P (a, false) = 0 := by linarith [hP (a, false), hP (a, true)]
    have ht : P (a, true) = 0 := by linarith [hP (a, false), hP (a, true)]
    rw [hf, ht, ← hW]; simp [nml_zero]
  · have hWne : margFst P a ≠ 0 := ne_of_gt hWpos
    set s := condTrue P a
    have hs_eq : s = P (a, true) / W := by
      unfold s condTrue; simp only [hWne, ↓reduceIte]; rfl
    have hpt : P (a, true) = W * s := by rw [hs_eq]; field_simp
    have hpf : P (a, false) = W * (1 - s) := by
      have : P (a, false) + P (a, true) = W := rfl
      linarith
    have ⟨hs0, hs1⟩ := condTrue_mem_Icc hP a
    rw [hpt, hpf, nml_mul hW0 hs0, nml_mul hW0 (by linarith : 0 ≤ 1 - s)]
    unfold binEnt
    ring

def pushFst {β γ : Type*} [Fintype β] [DecidableEq γ] (π : β → γ) (J : β × Bool → ℝ) :
    γ × Bool → ℝ :=
  fun p => ∑ b : β, if π b = p.1 then J (b, p.2) else 0

theorem pushFst_nonneg {β γ : Type*} [Fintype β] [DecidableEq γ] (π : β → γ)
    {J : β × Bool → ℝ} (hJ : ∀ p, 0 ≤ J p) (p : γ × Bool) :
    0 ≤ pushFst π J p :=
  Finset.sum_nonneg fun b _ => by split_ifs <;> [exact hJ (b, p.2); exact le_rfl]

theorem condEnt_pushFst_ge {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq γ]
    (π : β → γ) (J : β × Bool → ℝ) (hJ : ∀ p, 0 ≤ J p) :
    ∑ b : β, margFst J b * binEnt (condTrue J b) ≤
      ∑ c : γ, margFst (pushFst π J) c * binEnt (condTrue (pushFst π J) c) := by
  have hpart : ∑ b : β, margFst J b * binEnt (condTrue J b) =
      ∑ c : γ, ∑ b ∈ Finset.univ.filter (fun b => π b = c),
        margFst J b * binEnt (condTrue J b) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_le_sum fun c _ => ?_
  let S := Finset.univ.filter (fun b : β => π b = c)
  have hjen := binEnt_jensen_unnorm S (margFst J) (condTrue J)
    (fun b _ => margFst_nonneg hJ b)
    (fun b _ => (condTrue_mem_Icc hJ b).1)
    (fun b _ => (condTrue_mem_Icc hJ b).2)
  have hW : ∑ b ∈ S, margFst J b = margFst (pushFst π J) c := by
    unfold margFst pushFst S
    rw [← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
  have hT : ∑ b ∈ S, margFst J b * condTrue J b = pushFst π J (c, true) := by
    unfold pushFst S
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · unfold condTrue
      split_ifs with h0
      · unfold margFst at h0; linarith [hJ (b, false), hJ (b, true)]
      · field_simp
    · rfl
  rw [hW, hT] at hjen
  exact hjen


def snocEquiv (N : ℕ) : (Fin (N + 1) → Bool) ≃ (Fin N → Bool) × Bool where
  toFun x := (Fin.init x, x (Fin.last N))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by
    rcases p with ⟨x, b⟩
    ext i
    · simp [Fin.init, Fin.snoc]
    · simp [Fin.snoc]

def marginInit {N : ℕ} (P : (Fin (N + 1) → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  P (Fin.snoc x false) + P (Fin.snoc x true)

noncomputable def condLast {N : ℕ} (P : (Fin (N + 1) → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  if marginInit P x = 0 then 0 else P (Fin.snoc x true) / marginInit P x

theorem marginInit_nonneg {N : ℕ} {P : (Fin (N + 1) → Bool) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (x : Fin N → Bool) : 0 ≤ marginInit P x :=
  add_nonneg (hP _) (hP _)

theorem marginInit_sum {N : ℕ} (P : (Fin (N + 1) → Bool) → ℝ) :
    ∑ x : Fin N → Bool, marginInit P x = ∑ x : Fin (N + 1) → Bool, P x := by
  have he := Fintype.sum_equiv (snocEquiv N).symm
    (fun p : (Fin N → Bool) × Bool => P (Fin.snoc p.1 p.2)) P (fun _ => rfl)
  rw [← he, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  unfold marginInit; ring

theorem condLast_mem_Icc {N : ℕ} {P : (Fin (N + 1) → Bool) → ℝ} (hP : ∀ x, 0 ≤ P x)
    (x : Fin N → Bool) : 0 ≤ condLast P x ∧ condLast P x ≤ 1 := by
  unfold condLast
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < marginInit P x := lt_of_le_of_ne (marginInit_nonneg hP x) (Ne.symm h)
    refine ⟨div_nonneg (hP _) (le_of_lt hpos), ?_⟩
    rw [div_le_one hpos]
    unfold marginInit; linarith [hP (Fin.snoc x false)]

def stepFactor (f : ℝ → ℝ) (s : ℝ) (uBit xBit : Bool) : ℝ :=
  let δ := if uBit then f s else -(f s)
  if xBit then s - δ else (1 - s) + δ

theorem stepFactor_nonneg {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s ∧ f s ≤ min s (1 - s))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (uBit xBit : Bool) :
    0 ≤ stepFactor f s uBit xBit := by
  have ⟨hf0, hf1⟩ := hf s ⟨hs0, hs1⟩
  have hfs : f s ≤ s := le_trans hf1 (min_le_left _ _)
  have hf1s : f s ≤ 1 - s := le_trans hf1 (min_le_right _ _)
  cases uBit <;> cases xBit <;> simp only [stepFactor, ↓reduceIte, Bool.false_eq_true] <;> linarith

theorem stepFactor_sum_xBit (f : ℝ → ℝ) (s : ℝ) (uBit : Bool) :
    stepFactor f s uBit false + stepFactor f s uBit true = 1 := by
  cases uBit <;> simp only [stepFactor, ↓reduceIte, Bool.false_eq_true] <;> ring

theorem stepFactor_avg_uBit (f : ℝ → ℝ) (s : ℝ) (xBit : Bool) :
    (stepFactor f s false xBit + stepFactor f s true xBit) / 2 =
      if xBit then s else 1 - s := by
  cases xBit <;> simp only [stepFactor, ↓reduceIte, Bool.false_eq_true] <;> ring

theorem stepFactor_or_false_avg (f : ℝ → ℝ) (s t : ℝ) :
    (stepFactor f s false false * stepFactor f t false false +
      stepFactor f s true false * stepFactor f t true false) / 2 =
      (1 - s) * (1 - t) + f s * f t := by
  simp only [stepFactor, ↓reduceIte, Bool.false_eq_true]; ring

noncomputable def protoLaw (f : ℝ → ℝ) :
    ∀ {N : ℕ}, ((Fin N → Bool) → ℝ) → (Fin N → Bool) → (Fin N → Bool) → ℝ
  | 0, _, _, _ => 1
  | _ + 1, P, u, x =>
    protoLaw f (marginInit P) (Fin.init u) (Fin.init x) *
      stepFactor f (condLast P (Fin.init x)) (u (Fin.last _)) (x (Fin.last _))

theorem protoLaw_nonneg {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s ∧ f s ≤ min s (1 - s)) :
    ∀ {N : ℕ} (P : (Fin N → Bool) → ℝ), (∀ x, 0 ≤ P x) →
      ∀ u x, 0 ≤ protoLaw f P u x
  | 0, _, _, _, _ => zero_le_one
  | N + 1, P, hP, u, x => by
    unfold protoLaw
    have ⟨hs0, hs1⟩ := condLast_mem_Icc hP (Fin.init x)
    exact mul_nonneg
      (protoLaw_nonneg hf (marginInit P) (marginInit_nonneg hP) (Fin.init u) (Fin.init x))
      (stepFactor_nonneg hf hs0 hs1 _ _)

theorem protoLaw_sum_x {f : ℝ → ℝ} :
    ∀ {N : ℕ} (P : (Fin N → Bool) → ℝ) (u : Fin N → Bool),
      ∑ x : Fin N → Bool, protoLaw f P u x = 1
  | 0, _, _ => by simp [protoLaw]
  | N + 1, P, u => by
    have he := Fintype.sum_equiv (snocEquiv N).symm
      (fun p : (Fin N → Bool) × Bool => protoLaw f P u (Fin.snoc p.1 p.2))
      (fun x => protoLaw f P u x) (fun _ => rfl)
    rw [← he, Fintype.sum_prod_type]
    have hinner : ∀ x0 : Fin N → Bool,
        ∑ b : Bool, protoLaw f P u (Fin.snoc x0 b) =
          protoLaw f (marginInit P) (Fin.init u) x0 := by
      intro x0
      rw [Fintype.sum_bool]
      simp only [protoLaw, Fin.init_snoc, Fin.snoc_last]
      rw [← mul_add, add_comm (stepFactor _ _ _ true), stepFactor_sum_xBit, mul_one]
    simp_rw [hinner]
    exact protoLaw_sum_x (marginInit P) (Fin.init u)

theorem protoLaw_avg_u {f : ℝ → ℝ} :
    ∀ {N : ℕ} (P : (Fin N → Bool) → ℝ), (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
      ∀ x : Fin N → Bool, (∑ u : Fin N → Bool, protoLaw f P u x) / ((2 : ℝ) ^ N) = P x
  | 0, P, _, hsum, x => by
    have huniq : ∑ y : Fin 0 → Bool, P y = P x := by
      rw [Fintype.sum_unique]; congr 1; exact Subsingleton.elim _ _
    have hPx : P x = 1 := by linarith
    rw [Fintype.sum_unique]
    simp [protoLaw, hPx]
  | N + 1, P, hP, hsum, x => by
    have he := Fintype.sum_equiv (snocEquiv N).symm
      (fun p : (Fin N → Bool) × Bool => protoLaw f P (Fin.snoc p.1 p.2) x)
      (fun u => protoLaw f P u x) (fun _ => rfl)
    rw [← he, Fintype.sum_prod_type]
    have hinner : ∀ u0 : Fin N → Bool,
        ∑ ub : Bool, protoLaw f P (Fin.snoc u0 ub) x =
          protoLaw f (marginInit P) u0 (Fin.init x) *
            (2 * (if x (Fin.last N) then condLast P (Fin.init x) else 1 - condLast P (Fin.init x))) := by
      intro u0
      rw [Fintype.sum_bool]
      simp only [protoLaw, Fin.init_snoc, Fin.snoc_last]
      have havg := stepFactor_avg_uBit f (condLast P (Fin.init x)) (x (Fin.last N))
      have h2 : stepFactor f (condLast P (Fin.init x)) true (x (Fin.last N)) +
          stepFactor f (condLast P (Fin.init x)) false (x (Fin.last N)) =
          2 * (if x (Fin.last N) then condLast P (Fin.init x) else 1 - condLast P (Fin.init x)) := by
        linarith
      rw [← mul_add, h2]
    simp_rw [hinner]
    rw [← Finset.sum_mul]
    have hih := protoLaw_avg_u (f := f) (marginInit P) (marginInit_nonneg hP)
      (by rw [marginInit_sum, hsum]) (Fin.init x)
    have hpow : (2 : ℝ) ^ (N + 1) = (2 : ℝ) ^ N * 2 := by ring
    rw [hpow]
    have hcalc : (∑ u0 : Fin N → Bool, protoLaw f (marginInit P) u0 (Fin.init x)) *
        (2 * (if x (Fin.last N) then condLast P (Fin.init x) else 1 - condLast P (Fin.init x))) /
        ((2 : ℝ) ^ N * 2) =
        marginInit P (Fin.init x) *
          (if x (Fin.last N) then condLast P (Fin.init x) else 1 - condLast P (Fin.init x)) := by
      rw [← hih]; ring
    rw [hcalc]
    set W := marginInit P (Fin.init x)
    have hW0 : 0 ≤ W := marginInit_nonneg hP (Fin.init x)
    rcases eq_or_lt_of_le hW0 with hW | hWpos
    · have hW' : P (Fin.snoc (Fin.init x) false) + P (Fin.snoc (Fin.init x) true) = 0 := hW.symm
      have hf : P (Fin.snoc (Fin.init x) false) = 0 := by
        linarith [hP (Fin.snoc (Fin.init x) false), hP (Fin.snoc (Fin.init x) true)]
      have ht : P (Fin.snoc (Fin.init x) true) = 0 := by
        linarith [hP (Fin.snoc (Fin.init x) false), hP (Fin.snoc (Fin.init x) true)]
      rw [← hW, zero_mul]
      have hx : x = Fin.snoc (Fin.init x) (x (Fin.last N)) := (Fin.snoc_init_self x).symm
      conv_rhs => rw [hx]
      cases x (Fin.last N) <;> [exact hf.symm; exact ht.symm]
    · have hWne : marginInit P (Fin.init x) ≠ 0 := ne_of_gt hWpos
      have hs : condLast P (Fin.init x) = P (Fin.snoc (Fin.init x) true) / W := by
        unfold condLast; simp only [hWne, ↓reduceIte]; rfl
      have hx : x = Fin.snoc (Fin.init x) (x (Fin.last N)) := (Fin.snoc_init_self x).symm
      conv_rhs => rw [hx]
      cases x (Fin.last N)
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hs]
        have hWne' : W ≠ 0 := ne_of_gt hWpos
        field_simp; unfold W marginInit; ring
      · simp only [↓reduceIte]; rw [hs]; field_simp

theorem protoLaw_eq_zero_of_P_eq_zero {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s ∧ f s ≤ min s (1 - s))
    {N : ℕ} {P : (Fin N → Bool) → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hPsum : ∑ x, P x = 1)
    {x : Fin N → Bool} (hPx : P x = 0) (u : Fin N → Bool) :
    protoLaw f P u x = 0 := by
  have havg := protoLaw_avg_u (f := f) P hP0 hPsum x
  rw [hPx] at havg
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hsum0 : ∑ v : Fin N → Bool, protoLaw f P v x = 0 := by
    have := (div_eq_zero_iff.mp havg).resolve_right (ne_of_gt h2pos)
    exact this
  exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => protoLaw_nonneg hf P hP0 v x).mp
    hsum0 u (Finset.mem_univ u)


def bitOr {N : ℕ} (x y : Fin N → Bool) : Fin N → Bool :=
  fun i => x i || y i

noncomputable def orDist (f : ℝ → ℝ) {N : ℕ} (P : (Fin N → Bool) → ℝ)
    (z : Fin N → Bool) : ℝ :=
  (∑ u : Fin N → Bool, ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
    if bitOr x y = z then protoLaw f P u x * protoLaw f P u y else 0) / ((2 : ℝ) ^ N)

theorem orDist_nonneg {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s ∧ f s ≤ min s (1 - s))
    {N : ℕ} (P : (Fin N → Bool) → ℝ) (hP0 : ∀ x, 0 ≤ P x) (z : Fin N → Bool) :
    0 ≤ orDist f P z := by
  unfold orDist
  refine div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => ?_) (by positivity)
  split_ifs
  · exact mul_nonneg (protoLaw_nonneg hf P hP0 u x) (protoLaw_nonneg hf P hP0 u y)
  · exact le_rfl

theorem orDist_sum_one (f : ℝ → ℝ) {N : ℕ} (P : (Fin N → Bool) → ℝ) :
    ∑ z : Fin N → Bool, orDist f P z = 1 := by
  unfold orDist
  rw [← Finset.sum_div]
  have hswap : ∑ z : Fin N → Bool, ∑ u : Fin N → Bool, ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
      (if bitOr x y = z then protoLaw f P u x * protoLaw f P u y else 0) =
      ∑ u : Fin N → Bool, ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
        protoLaw f P u x * protoLaw f P u y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => by simp
  rw [hswap]
  have hprod : ∀ u : Fin N → Bool,
      ∑ x : Fin N → Bool, ∑ y : Fin N → Bool, protoLaw f P u x * protoLaw f P u y = 1 := by
    intro u
    simp_rw [← Finset.mul_sum, protoLaw_sum_x, mul_one]
    exact protoLaw_sum_x P u
  simp_rw [hprod]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
  exact div_self h2ne

theorem orDist_marginInit (f : ℝ → ℝ) {N : ℕ} (P : (Fin (N + 1) → Bool) → ℝ)
    (z0 : Fin N → Bool) :
    marginInit (orDist f P) z0 = orDist f (marginInit P) z0 := by
  unfold marginInit orDist
  rw [← add_div, ← Finset.sum_add_distrib]
  have heU := Fintype.sum_equiv (snocEquiv N).symm
    (fun p : (Fin N → Bool) × Bool =>
      (∑ x : Fin (N + 1) → Bool, ∑ y : Fin (N + 1) → Bool,
        if bitOr x y = Fin.snoc z0 false then
          protoLaw f P (Fin.snoc p.1 p.2) x * protoLaw f P (Fin.snoc p.1 p.2) y else 0) +
      (∑ x : Fin (N + 1) → Bool, ∑ y : Fin (N + 1) → Bool,
        if bitOr x y = Fin.snoc z0 true then
          protoLaw f P (Fin.snoc p.1 p.2) x * protoLaw f P (Fin.snoc p.1 p.2) y else 0))
    (fun u =>
      (∑ x : Fin (N + 1) → Bool, ∑ y : Fin (N + 1) → Bool,
        if bitOr x y = Fin.snoc z0 false then protoLaw f P u x * protoLaw f P u y else 0) +
      (∑ x : Fin (N + 1) → Bool, ∑ y : Fin (N + 1) → Bool,
        if bitOr x y = Fin.snoc z0 true then protoLaw f P u x * protoLaw f P u y else 0))
    (fun _ => rfl)
  rw [← heU, Fintype.sum_prod_type]
  have hinner : ∀ u0 : Fin N → Bool, ∀ ub : Bool,
      (∑ x : Fin (N + 1) → Bool, ∑ y : Fin (N + 1) → Bool,
        if bitOr x y = Fin.snoc z0 false then
          protoLaw f P (Fin.snoc u0 ub) x * protoLaw f P (Fin.snoc u0 ub) y else 0) +
      (∑ x : Fin (N + 1) → Bool, ∑ y : Fin (N + 1) → Bool,
        if bitOr x y = Fin.snoc z0 true then
          protoLaw f P (Fin.snoc u0 ub) x * protoLaw f P (Fin.snoc u0 ub) y else 0) =
      ∑ x0 : Fin N → Bool, ∑ y0 : Fin N → Bool,
        if bitOr x0 y0 = z0 then
          protoLaw f (marginInit P) u0 x0 * protoLaw f (marginInit P) u0 y0 else 0 := by
    intro u0 ub
    rw [← Finset.sum_add_distrib]
    have hcomb : ∀ x : Fin (N + 1) → Bool,
        (∑ y : Fin (N + 1) → Bool,
          if bitOr x y = Fin.snoc z0 false then
            protoLaw f P (Fin.snoc u0 ub) x * protoLaw f P (Fin.snoc u0 ub) y else 0) +
        (∑ y : Fin (N + 1) → Bool,
          if bitOr x y = Fin.snoc z0 true then
            protoLaw f P (Fin.snoc u0 ub) x * protoLaw f P (Fin.snoc u0 ub) y else 0) =
        ∑ y : Fin (N + 1) → Bool,
          if bitOr (Fin.init x) (Fin.init y) = z0 then
            protoLaw f P (Fin.snoc u0 ub) x * protoLaw f P (Fin.snoc u0 ub) y else 0 := by
      intro x
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hiff : bitOr (Fin.init x) (Fin.init y) = z0 ↔
          bitOr x y = Fin.snoc z0 false ∨ bitOr x y = Fin.snoc z0 true := by
        constructor
        · intro h
          cases hlast : (x (Fin.last N) || y (Fin.last N))
          · left; funext i; refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [bitOr, hlast]
            · have := congr_fun h j; simpa [bitOr, Fin.init] using this
          · right; funext i; refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [bitOr, hlast]
            · have := congr_fun h j; simpa [bitOr, Fin.init] using this
        · rintro (h | h) <;> (funext j; have := congr_fun h (Fin.castSucc j); simpa [bitOr, Fin.init] using this)
      have hne_ft : ¬(bitOr x y = Fin.snoc z0 false ∧ bitOr x y = Fin.snoc z0 true) := by
        rintro ⟨h1, h2⟩
        have := congr_fun (h1.symm.trans h2) (Fin.last N)
        simp at this
      have hft : Fin.snoc (α := fun _ => Bool) z0 false ≠ Fin.snoc (α := fun _ => Bool) z0 true :=
        fun h => by have := congr_fun h (Fin.last N); simp at this
      by_cases h0 : bitOr (Fin.init x) (Fin.init y) = z0
      · rcases hiff.mp h0 with h1 | h2
        · simp only [h0, h1, hft, ↓reduceIte, add_zero]
        · simp only [h0, h2, hft.symm, ↓reduceIte, zero_add]
      · have h1 : bitOr x y ≠ Fin.snoc z0 false := fun h => h0 (hiff.mpr (Or.inl h))
        have h2 : bitOr x y ≠ Fin.snoc z0 true := fun h => h0 (hiff.mpr (Or.inr h))
        simp only [h0, h1, h2, ↓reduceIte, add_zero]
    simp_rw [hcomb]
    have heX := Fintype.sum_equiv (snocEquiv N).symm
      (fun px : (Fin N → Bool) × Bool => ∑ y : Fin (N + 1) → Bool,
        if bitOr (Fin.init ((snocEquiv N).symm px)) (Fin.init y) = z0 then
          protoLaw f P (Fin.snoc u0 ub) ((snocEquiv N).symm px) * protoLaw f P (Fin.snoc u0 ub) y else 0)
      (fun x => ∑ y : Fin (N + 1) → Bool,
        if bitOr (Fin.init x) (Fin.init y) = z0 then
          protoLaw f P (Fin.snoc u0 ub) x * protoLaw f P (Fin.snoc u0 ub) y else 0)
      (fun _ => rfl)
    rw [← heX, Fintype.sum_prod_type]
    dsimp only [snocEquiv, Equiv.coe_fn_symm_mk]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    have heY : ∀ xb : Bool,
        (∑ y : Fin (N + 1) → Bool,
          if bitOr x0 (Fin.init y) = z0 then
            protoLaw f P (Fin.snoc u0 ub) (Fin.snoc x0 xb) * protoLaw f P (Fin.snoc u0 ub) y else 0) =
        ∑ y0 : Fin N → Bool, ∑ yb : Bool,
          if bitOr x0 y0 = z0 then
            protoLaw f P (Fin.snoc u0 ub) (Fin.snoc x0 xb) *
              protoLaw f P (Fin.snoc u0 ub) (Fin.snoc y0 yb) else 0 := by
      intro xb
      have h := Fintype.sum_equiv (snocEquiv N).symm
        (fun py : (Fin N → Bool) × Bool =>
          if bitOr x0 (Fin.init ((snocEquiv N).symm py)) = z0 then
            protoLaw f P (Fin.snoc u0 ub) (Fin.snoc x0 xb) *
              protoLaw f P (Fin.snoc u0 ub) ((snocEquiv N).symm py) else 0)
        (fun y =>
          if bitOr x0 (Fin.init y) = z0 then
            protoLaw f P (Fin.snoc u0 ub) (Fin.snoc x0 xb) * protoLaw f P (Fin.snoc u0 ub) y else 0)
        (fun _ => rfl)
      rw [← h, Fintype.sum_prod_type]
      dsimp only [snocEquiv, Equiv.coe_fn_symm_mk]
      simp only [Fin.init_snoc]
    simp only [Fin.init_snoc]
    simp_rw [heY]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y0 _ => ?_
    by_cases hor : bitOr x0 y0 = z0
    · simp only [hor, ↓reduceIte, Fintype.sum_bool, protoLaw, Fin.init_snoc, Fin.snoc_last]
      have hxsum := stepFactor_sum_xBit f (condLast P x0) ub
      have hysum := stepFactor_sum_xBit f (condLast P y0) ub
      calc
        protoLaw f (marginInit P) u0 x0 * stepFactor f (condLast P x0) ub true *
            (protoLaw f (marginInit P) u0 y0 * stepFactor f (condLast P y0) ub true) +
          protoLaw f (marginInit P) u0 x0 * stepFactor f (condLast P x0) ub true *
            (protoLaw f (marginInit P) u0 y0 * stepFactor f (condLast P y0) ub false) +
          (protoLaw f (marginInit P) u0 x0 * stepFactor f (condLast P x0) ub false *
            (protoLaw f (marginInit P) u0 y0 * stepFactor f (condLast P y0) ub true) +
          protoLaw f (marginInit P) u0 x0 * stepFactor f (condLast P x0) ub false *
            (protoLaw f (marginInit P) u0 y0 * stepFactor f (condLast P y0) ub false))
          = protoLaw f (marginInit P) u0 x0 * protoLaw f (marginInit P) u0 y0 *
              ((stepFactor f (condLast P x0) ub false + stepFactor f (condLast P x0) ub true) *
               (stepFactor f (condLast P y0) ub false + stepFactor f (condLast P y0) ub true)) := by ring
        _ = protoLaw f (marginInit P) u0 x0 * protoLaw f (marginInit P) u0 y0 := by
              rw [hxsum, hysum]; ring
    · simp [hor]
  simp_rw [hinner]
  simp only [Fintype.sum_bool]
  have hpow : (2 : ℝ) ^ (N + 1) = (2 : ℝ) ^ N * 2 := by ring
  rw [hpow]
  have hdouble : ∀ a : ℝ, (a + a) / ((2 : ℝ) ^ N * 2) = a / (2 : ℝ) ^ N := fun a => by ring
  rw [Finset.sum_add_distrib]
  exact hdouble _


noncomputable def sumCoordH : ∀ {N : ℕ}, ((Fin N → Bool) → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, P =>
    sumCoordH (marginInit P) + ∑ x : Fin _ → Bool, marginInit P x * binEnt (condLast P x)

noncomputable def sumCoordK1 : ∀ {N : ℕ}, ((Fin N → Bool) → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, P =>
    sumCoordK1 (marginInit P) +
      ∑ x : Fin _ → Bool, ∑ y : Fin _ → Bool,
        marginInit P x * marginInit P y * binEnt ((1 - condLast P x) * (1 - condLast P y))

noncomputable def sumCoordU2Sq (f : ℝ → ℝ) : ∀ {N : ℕ}, ((Fin N → Bool) → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, P =>
    sumCoordU2Sq f (marginInit P) +
      (∑ x : Fin _ → Bool,
        marginInit P x * Real.sqrt (binEnt ((1 - condLast P x) ^ 2 + f (condLast P x) ^ 2))) ^ 2

theorem shannonEnt_eq_sumCoordH :
    ∀ {N : ℕ} (P : (Fin N → Bool) → ℝ), (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
      shannonEnt P = sumCoordH P
  | 0, P, _, hsum => by
    unfold shannonEnt sumCoordH
    rw [Fintype.sum_unique] at hsum ⊢
    rw [hsum, nml_one]
  | N + 1, P, hP0, hsum => by
    rw [← shannonEnt_equiv (snocEquiv N).symm P]
    have hcr := shannonEnt_prod_bool (P ∘ (snocEquiv N).symm) (fun p => hP0 _)
    have hmf : margFst (P ∘ (snocEquiv N).symm) = marginInit P := by
      funext x; rfl
    have hct : condTrue (P ∘ (snocEquiv N).symm) = condLast P := by
      funext x; rfl
    rw [hmf, hct] at hcr
    rw [hcr, shannonEnt_eq_sumCoordH (marginInit P) (marginInit_nonneg hP0) (by rw [marginInit_sum, hsum])]
    rfl

theorem avg_sq_ge_sq_avg {N : ℕ} (g : (Fin N → Bool) → ℝ) :
    ((∑ u : Fin N → Bool, g u) / ((2 : ℝ) ^ N)) ^ 2 ≤
      (∑ u : Fin N → Bool, (g u) ^ 2) / ((2 : ℝ) ^ N) := by
  set M : ℝ := (2 : ℝ) ^ N
  have hMpos : 0 < M := by positivity
  set μ := (∑ u : Fin N → Bool, g u) / M
  have hnn : 0 ≤ ∑ u : Fin N → Bool, (g u - μ) ^ 2 :=
    Finset.sum_nonneg fun u _ => sq_nonneg _
  have hexp : ∑ u : Fin N → Bool, (g u - μ) ^ 2 =
      (∑ u : Fin N → Bool, (g u) ^ 2) - 2 * μ * (∑ u : Fin N → Bool, g u) + M * μ ^ 2 := by
    have hcard : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have h1 : ∑ u : Fin N → Bool, (g u - μ) ^ 2 =
        (∑ u, (g u) ^ 2) - 2 * μ * (∑ u, g u) + ∑ _u : Fin N → Bool, μ ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [h1, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hsum_eq : ∑ u : Fin N → Bool, g u = M * μ := by
    unfold μ; field_simp
  rw [hexp, hsum_eq] at hnn
  have hle : M * μ ^ 2 ≤ ∑ u : Fin N → Bool, (g u) ^ 2 := by linarith
  rw [le_div_iff₀ hMpos]
  linarith

theorem orDist_cond_ge_proto {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s ∧ f s ≤ min s (1 - s))
    {N : ℕ} (P : (Fin (N + 1) → Bool) → ℝ) (hP0 : ∀ x, 0 ≤ P x) :
    (∑ u : Fin N → Bool, ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
      protoLaw f (marginInit P) u x * protoLaw f (marginInit P) u y *
        binEnt ((1 - condLast P x) * (1 - condLast P y) + f (condLast P x) * f (condLast P y))) /
        ((2 : ℝ) ^ N) ≤
      ∑ z0 : Fin N → Bool, marginInit (orDist f P) z0 * binEnt (condLast (orDist f P) z0) := by
  let J : ((Fin N → Bool) × (Fin N → Bool) × (Fin N → Bool)) × Bool → ℝ := fun p =>
    let u0 := p.1.1; let x0 := p.1.2.1; let y0 := p.1.2.2; let zb := p.2
    let p0 := protoLaw f (marginInit P) u0 x0 * protoLaw f (marginInit P) u0 y0 / ((2 : ℝ) ^ N)
    let q00 := (1 - condLast P x0) * (1 - condLast P y0) + f (condLast P x0) * f (condLast P y0)
    p0 * (if zb then 1 - q00 else q00)
  have hq00_bounds : ∀ x0 y0 : Fin N → Bool,
      let q00 := (1 - condLast P x0) * (1 - condLast P y0) + f (condLast P x0) * f (condLast P y0)
      0 ≤ q00 ∧ q00 ≤ 1 := by
    intro x0 y0
    have ⟨hx0, hx1⟩ := condLast_mem_Icc hP0 x0
    have ⟨hy0, hy1⟩ := condLast_mem_Icc hP0 y0
    have ⟨hfx0, hfx1⟩ := hf _ ⟨hx0, hx1⟩
    have ⟨hfy0, hfy1⟩ := hf _ ⟨hy0, hy1⟩
    have hfx_s : f (condLast P x0) ≤ condLast P x0 := le_trans hfx1 (min_le_left _ _)
    have hfy_s : f (condLast P y0) ≤ condLast P y0 := le_trans hfy1 (min_le_left _ _)
    have hfx_1s : f (condLast P x0) ≤ 1 - condLast P x0 := le_trans hfx1 (min_le_right _ _)
    have hfy_1s : f (condLast P y0) ≤ 1 - condLast P y0 := le_trans hfy1 (min_le_right _ _)
    refine ⟨add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hfx0 hfy0), ?_⟩
    nlinarith
  have hJ0 : ∀ p, 0 ≤ J p := by
    intro ⟨⟨u0, x0, y0⟩, zb⟩
    have hp0 : 0 ≤ protoLaw f (marginInit P) u0 x0 * protoLaw f (marginInit P) u0 y0 / ((2 : ℝ) ^ N) :=
      div_nonneg (mul_nonneg (protoLaw_nonneg hf _ (marginInit_nonneg hP0) u0 x0)
        (protoLaw_nonneg hf _ (marginInit_nonneg hP0) u0 y0)) (by positivity)
    have ⟨hq0, hq1⟩ := hq00_bounds x0 y0
    cases zb <;> simp only [J, ↓reduceIte, Bool.false_eq_true] <;>
      [exact mul_nonneg hp0 hq0; exact mul_nonneg hp0 (by linarith)]
  let π : (Fin N → Bool) × (Fin N → Bool) × (Fin N → Bool) → (Fin N → Bool) :=
    fun t => bitOr t.2.1 t.2.2
  have hdp := condEnt_pushFst_ge π J hJ0
  have hpush : pushFst π J = (orDist f P) ∘ (snocEquiv N).symm := by
    funext ⟨z0, zb⟩
    unfold pushFst orDist
    dsimp only [Function.comp_apply, snocEquiv, Equiv.coe_fn_symm_mk]
    simp_rw [Fintype.sum_prod_type]
    have heU := Fintype.sum_equiv (snocEquiv N).symm
      (fun pu : (Fin N → Bool) × Bool => ∑ x : Fin (N + 1) → Bool, ∑ y : Fin (N + 1) → Bool,
        if bitOr x y = Fin.snoc z0 zb then
          protoLaw f P (Fin.snoc pu.1 pu.2) x * protoLaw f P (Fin.snoc pu.1 pu.2) y else 0)
      (fun u => ∑ x : Fin (N + 1) → Bool, ∑ y : Fin (N + 1) → Bool,
        if bitOr x y = Fin.snoc z0 zb then protoLaw f P u x * protoLaw f P u y else 0)
      (fun _ => rfl)
    rw [← heU, Fintype.sum_prod_type]
    have hpow : (2 : ℝ) ^ (N + 1) = (2 : ℝ) ^ N * 2 := by ring
    rw [hpow, ← div_div, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    rw [Fintype.sum_bool]
    have hsplit : ∀ ub : Bool,
        (∑ x : Fin (N + 1) → Bool, ∑ y : Fin (N + 1) → Bool,
          if bitOr x y = Fin.snoc z0 zb then
            protoLaw f P (Fin.snoc u0 ub) x * protoLaw f P (Fin.snoc u0 ub) y else 0) =
        ∑ x0 : Fin N → Bool, ∑ y0 : Fin N → Bool,
          if bitOr x0 y0 = z0 then
            protoLaw f (marginInit P) u0 x0 * protoLaw f (marginInit P) u0 y0 *
              (∑ xb : Bool, ∑ yb : Bool,
                if (xb || yb) = zb then
                  stepFactor f (condLast P x0) ub xb * stepFactor f (condLast P y0) ub yb else 0)
          else 0 := by
      intro ub
      have heX := Fintype.sum_equiv (snocEquiv N).symm
        (fun px : (Fin N → Bool) × Bool => ∑ y : Fin (N + 1) → Bool,
          if bitOr (Fin.snoc px.1 px.2) y = Fin.snoc z0 zb then
            protoLaw f P (Fin.snoc u0 ub) (Fin.snoc px.1 px.2) *
              protoLaw f P (Fin.snoc u0 ub) y else 0)
        (fun x => ∑ y : Fin (N + 1) → Bool,
          if bitOr x y = Fin.snoc z0 zb then
            protoLaw f P (Fin.snoc u0 ub) x * protoLaw f P (Fin.snoc u0 ub) y else 0)
        (fun _ => rfl)
      rw [← heX, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      have heY : ∀ xb : Bool,
          (∑ y : Fin (N + 1) → Bool,
            if bitOr (Fin.snoc x0 xb) y = Fin.snoc z0 zb then
              protoLaw f P (Fin.snoc u0 ub) (Fin.snoc x0 xb) *
                protoLaw f P (Fin.snoc u0 ub) y else 0) =
          ∑ y0 : Fin N → Bool, ∑ yb : Bool,
            if bitOr x0 y0 = z0 ∧ (xb || yb) = zb then
              protoLaw f P (Fin.snoc u0 ub) (Fin.snoc x0 xb) *
                protoLaw f P (Fin.snoc u0 ub) (Fin.snoc y0 yb) else 0 := by
        intro xb
        have h := Fintype.sum_equiv (snocEquiv N).symm
          (fun py : (Fin N → Bool) × Bool =>
            if bitOr (Fin.snoc x0 xb) (Fin.snoc py.1 py.2) = Fin.snoc z0 zb then
              protoLaw f P (Fin.snoc u0 ub) (Fin.snoc x0 xb) *
                protoLaw f P (Fin.snoc u0 ub) (Fin.snoc py.1 py.2) else 0)
          (fun y =>
            if bitOr (Fin.snoc x0 xb) y = Fin.snoc z0 zb then
              protoLaw f P (Fin.snoc u0 ub) (Fin.snoc x0 xb) *
                protoLaw f P (Fin.snoc u0 ub) y else 0)
          (fun _ => rfl)
        rw [← h, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun yb _ => ?_
        have hiff : bitOr (Fin.snoc x0 xb) (Fin.snoc y0 yb) = Fin.snoc z0 zb ↔
            bitOr x0 y0 = z0 ∧ (xb || yb) = zb := by
          constructor
          · intro heq
            refine ⟨funext fun j => ?_, ?_⟩
            · have := congr_fun heq (Fin.castSucc j); simpa [bitOr] using this
            · have := congr_fun heq (Fin.last N); simpa [bitOr] using this
          · rintro ⟨h1, h2⟩
            funext i; refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [bitOr, h2]
            · have := congr_fun h1 j; simpa [bitOr] using this
        simp only [hiff]
      simp_rw [heY]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y0 _ => ?_
      by_cases hor : bitOr x0 y0 = z0
      · simp only [hor, true_and, ↓reduceIte, protoLaw, Fin.init_snoc, Fin.snoc_last]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xb _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun yb _ => ?_
        split_ifs <;> ring
      · simp [hor]
    rw [hsplit true, hsplit false, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun y0 _ => ?_
    dsimp only [π, J]
    by_cases hor : bitOr x0 y0 = z0
    · simp only [hor, ↓reduceIte]
      have hsf_avg :
          ((∑ xb : Bool, ∑ yb : Bool,
              if (xb || yb) = zb then
                stepFactor f (condLast P x0) true xb * stepFactor f (condLast P y0) true yb else 0) +
           (∑ xb : Bool, ∑ yb : Bool,
              if (xb || yb) = zb then
                stepFactor f (condLast P x0) false xb * stepFactor f (condLast P y0) false yb else 0)) / 2 =
          if zb then 1 - ((1 - condLast P x0) * (1 - condLast P y0) + f (condLast P x0) * f (condLast P y0))
          else (1 - condLast P x0) * (1 - condLast P y0) + f (condLast P x0) * f (condLast P y0) := by
        cases zb
        · simp only [Fintype.sum_bool, Bool.or_true, Bool.or_false, Bool.true_eq_false,
            Bool.false_eq_true, ↓reduceIte, zero_add]
          have h := stepFactor_or_false_avg f (condLast P x0) (condLast P y0)
          linarith
        · simp only [Fintype.sum_bool, Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
            add_zero]
          have hxT := stepFactor_sum_xBit f (condLast P x0) true
          have hyT := stepFactor_sum_xBit f (condLast P y0) true
          have hxF := stepFactor_sum_xBit f (condLast P x0) false
          have hyF := stepFactor_sum_xBit f (condLast P y0) false
          have h00 := stepFactor_or_false_avg f (condLast P x0) (condLast P y0)
          nlinarith
      have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
      calc
        protoLaw f (marginInit P) u0 x0 * protoLaw f (marginInit P) u0 y0 / (2 : ℝ) ^ N *
          (if zb then 1 - ((1 - condLast P x0) * (1 - condLast P y0) + f (condLast P x0) * f (condLast P y0))
           else (1 - condLast P x0) * (1 - condLast P y0) + f (condLast P x0) * f (condLast P y0))
            = protoLaw f (marginInit P) u0 x0 * protoLaw f (marginInit P) u0 y0 / (2 : ℝ) ^ N *
              (((∑ xb : Bool, ∑ yb : Bool,
                  if (xb || yb) = zb then
                    stepFactor f (condLast P x0) true xb * stepFactor f (condLast P y0) true yb else 0) +
                (∑ xb : Bool, ∑ yb : Bool,
                  if (xb || yb) = zb then
                    stepFactor f (condLast P x0) false xb * stepFactor f (condLast P y0) false yb else 0)) / 2) := by
              rw [hsf_avg]
        _ = (protoLaw f (marginInit P) u0 x0 * protoLaw f (marginInit P) u0 y0 *
              (∑ xb : Bool, ∑ yb : Bool,
                if (xb || yb) = zb then
                  stepFactor f (condLast P x0) true xb * stepFactor f (condLast P y0) true yb else 0) +
             protoLaw f (marginInit P) u0 x0 * protoLaw f (marginInit P) u0 y0 *
              (∑ xb : Bool, ∑ yb : Bool,
                if (xb || yb) = zb then
                  stepFactor f (condLast P x0) false xb * stepFactor f (condLast P y0) false yb else 0)) /
              (2 : ℝ) ^ N / 2 := by ring
    · simp [hor]
  rw [hpush] at hdp
  have hmf : margFst ((orDist f P) ∘ (snocEquiv N).symm) = marginInit (orDist f P) := rfl
  have hct : condTrue ((orDist f P) ∘ (snocEquiv N).symm) = condLast (orDist f P) := rfl
  rw [hmf, hct] at hdp
  have hlhs : ∑ t : (Fin N → Bool) × (Fin N → Bool) × (Fin N → Bool),
      margFst J t * binEnt (condTrue J t) =
      (∑ u : Fin N → Bool, ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
        protoLaw f (marginInit P) u x * protoLaw f (marginInit P) u y *
          binEnt ((1 - condLast P x) * (1 - condLast P y) + f (condLast P x) * f (condLast P y))) /
        ((2 : ℝ) ^ N) := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y0 _ => ?_
    set p0 := protoLaw f (marginInit P) u0 x0 * protoLaw f (marginInit P) u0 y0 / ((2 : ℝ) ^ N)
    set q00 := (1 - condLast P x0) * (1 - condLast P y0) + f (condLast P x0) * f (condLast P y0)
    have hmfJ : margFst J (u0, x0, y0) = p0 := by
      simp only [margFst, J, ↓reduceIte, Bool.false_eq_true]; ring
    rw [hmfJ]
    by_cases hp : p0 = 0
    · simp only [hp, zero_mul]
      have : protoLaw f (marginInit P) u0 x0 * protoLaw f (marginInit P) u0 y0 = 0 := by
        have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
        exact (div_eq_zero_iff.mp hp).resolve_right h2ne
      simp [this]
    · have hprod_ne : protoLaw f (marginInit P) u0 x0 * protoLaw f (marginInit P) u0 y0 ≠ 0 :=
        fun h => hp (by unfold p0; rw [h, zero_div])
      have hctJ : condTrue J (u0, x0, y0) = 1 - q00 := by
        unfold condTrue; rw [hmfJ]; simp only [hp, ↓reduceIte, J]; unfold p0 q00
        have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
        field_simp
        exact mul_div_cancel_left₀ _ hprod_ne
      rw [hctJ, binEnt_symm]
      unfold p0 q00; ring
  linarith

theorem shannonEnt_orDist_zero_ge :
    ∀ {N : ℕ} (P : (Fin N → Bool) → ℝ), (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
      sumCoordK1 P ≤ shannonEnt (orDist (fun _ => 0) P)
  | 0, P, _, _ => by
    unfold sumCoordK1 shannonEnt
    have h1 := orDist_sum_one (fun _ => 0) P
    rw [Fintype.sum_unique] at h1 ⊢
    rw [h1, nml_one]
  | N + 1, P, hP0, hsum => by
    have hf0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ min s (1 - s) := by
      intro s ⟨hs0, hs1⟩; exact ⟨le_rfl, le_min hs0 (by linarith)⟩
    rw [← shannonEnt_equiv (snocEquiv N).symm (orDist (fun _ => 0) P)]
    have hcr := shannonEnt_prod_bool ((orDist (fun _ => 0) P) ∘ (snocEquiv N).symm)
      (fun _ => orDist_nonneg hf0 P hP0 _)
    have hmf : margFst ((orDist (fun _ => 0) P) ∘ (snocEquiv N).symm) =
        orDist (fun _ => 0) (marginInit P) := by
      funext z0; exact orDist_marginInit (fun _ => 0) P z0
    have hct : condTrue ((orDist (fun _ => 0) P) ∘ (snocEquiv N).symm) =
        condLast (orDist (fun _ => 0) P) := rfl
    have hmf' : margFst ((orDist (fun _ => 0) P) ∘ (snocEquiv N).symm) =
        marginInit (orDist (fun _ => 0) P) := rfl
    have hih := shannonEnt_orDist_zero_ge (marginInit P) (marginInit_nonneg hP0)
      (by rw [marginInit_sum, hsum])
    have hstep := orDist_cond_ge_proto hf0 P hP0
    have hproto0 : ∀ {M : ℕ} (Q : (Fin M → Bool) → ℝ), (∀ x, 0 ≤ Q x) → (∑ x, Q x = 1) →
        ∀ u x, protoLaw (fun _ => 0) Q u x = Q x := by
      intro M Q hQ0 hQsum u x
      have hindep : ∀ {K : ℕ} (R : (Fin K → Bool) → ℝ) (u1 u2 x : Fin K → Bool),
          protoLaw (fun _ => 0) R u1 x = protoLaw (fun _ => 0) R u2 x := by
        intro K
        induction K with
        | zero => intro _ _ _ _; rfl
        | succ K ih =>
          intro R u1 u2 x
          unfold protoLaw
          rw [ih (marginInit R) (Fin.init u1) (Fin.init u2) (Fin.init x)]
          congr 1
          unfold stepFactor
          cases u1 (Fin.last K) <;> cases u2 (Fin.last K) <;> cases x (Fin.last K) <;> simp
      have havg := protoLaw_avg_u (f := fun _ => 0) Q hQ0 hQsum x
      have hconst : ∑ v : Fin M → Bool, protoLaw (fun _ => 0) Q v x =
          ((2 : ℝ) ^ M) * protoLaw (fun _ => 0) Q u x := by
        have hcongr : ∑ v : Fin M → Bool, protoLaw (fun _ => 0) Q v x =
            ∑ _v : Fin M → Bool, protoLaw (fun _ => 0) Q u x :=
          Finset.sum_congr rfl fun v _ => hindep Q v u x
        rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hconst] at havg
      have h2ne : ((2 : ℝ) ^ M) ≠ 0 := by positivity
      rwa [mul_div_cancel_left₀ _ h2ne] at havg
    have hsimp : (∑ u : Fin N → Bool, ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
        protoLaw (fun _ => 0) (marginInit P) u x * protoLaw (fun _ => 0) (marginInit P) u y *
          binEnt ((1 - condLast P x) * (1 - condLast P y) + 0 * 0)) / ((2 : ℝ) ^ N) =
        ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
          marginInit P x * marginInit P y * binEnt ((1 - condLast P x) * (1 - condLast P y)) := by
      have hm1 : ∑ x : Fin N → Bool, marginInit P x = 1 := by rw [marginInit_sum, hsum]
      have hcongr : ∀ u : Fin N → Bool,
          (∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
            protoLaw (fun _ => 0) (marginInit P) u x * protoLaw (fun _ => 0) (marginInit P) u y *
              binEnt ((1 - condLast P x) * (1 - condLast P y) + 0 * 0)) =
          ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
            marginInit P x * marginInit P y * binEnt ((1 - condLast P x) * (1 - condLast P y)) := by
        intro u
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [hproto0 (marginInit P) (marginInit_nonneg hP0) hm1 u x,
            hproto0 (marginInit P) (marginInit_nonneg hP0) hm1 u y]
        ring_nf
      simp_rw [hcongr]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
      exact mul_div_cancel_left₀ _ h2ne
    rw [hsimp] at hstep
    unfold sumCoordK1
    rw [hcr, hct]
    have hfst : shannonEnt (margFst ((orDist (fun _ => 0) P) ∘ (snocEquiv N).symm)) =
        shannonEnt (orDist (fun _ => 0) (marginInit P)) := by rw [hmf]
    rw [hfst, hmf']
    linarith

theorem shannonEnt_orDist_proto_ge {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s ∧ f s ≤ min s (1 - s))
    (hIneq1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      binEnt ((1 - s) * (1 - t) + f s * f t) ≥
        Real.sqrt (binEnt ((1 - s) ^ 2 + f s ^ 2)) * Real.sqrt (binEnt ((1 - t) ^ 2 + f t ^ 2))) :
    ∀ {N : ℕ} (P : (Fin N → Bool) → ℝ), (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
      sumCoordU2Sq f P ≤ shannonEnt (orDist f P)
  | 0, P, _, _ => by
    unfold sumCoordU2Sq shannonEnt
    have h1 := orDist_sum_one f P
    rw [Fintype.sum_unique] at h1 ⊢
    rw [h1, nml_one]
  | N + 1, P, hP0, hsum => by
    rw [← shannonEnt_equiv (snocEquiv N).symm (orDist f P)]
    have hcr := shannonEnt_prod_bool ((orDist f P) ∘ (snocEquiv N).symm)
      (fun _ => orDist_nonneg hf P hP0 _)
    have hmf : margFst ((orDist f P) ∘ (snocEquiv N).symm) = orDist f (marginInit P) := by
      funext z0; exact orDist_marginInit f P z0
    have hct : condTrue ((orDist f P) ∘ (snocEquiv N).symm) = condLast (orDist f P) := rfl
    have hmf' : margFst ((orDist f P) ∘ (snocEquiv N).symm) = marginInit (orDist f P) := rfl
    have hih := shannonEnt_orDist_proto_ge hf hIneq1 (marginInit P) (marginInit_nonneg hP0)
      (by rw [marginInit_sum, hsum])
    have hstep := orDist_cond_ge_proto hf P hP0
    let u2 : (Fin N → Bool) → ℝ := fun x =>
      Real.sqrt (binEnt ((1 - condLast P x) ^ 2 + f (condLast P x) ^ 2))
    have hsq_u : ∀ u0 : Fin N → Bool,
        (∑ x : Fin N → Bool, protoLaw f (marginInit P) u0 x * u2 x) ^ 2 ≤
        ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
          protoLaw f (marginInit P) u0 x * protoLaw f (marginInit P) u0 y *
            binEnt ((1 - condLast P x) * (1 - condLast P y) + f (condLast P x) * f (condLast P y)) := by
      intro u0
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hx := condLast_mem_Icc hP0 x
      have hy := condLast_mem_Icc hP0 y
      have h1 := hIneq1 _ hx _ hy
      have hpx := protoLaw_nonneg hf (marginInit P) (marginInit_nonneg hP0) u0 x
      have hpy := protoLaw_nonneg hf (marginInit P) (marginInit_nonneg hP0) u0 y
      have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hpx hpy)
      dsimp only [u2]
      linarith
    have havg_sq : ((∑ u0 : Fin N → Bool, ∑ x : Fin N → Bool,
        protoLaw f (marginInit P) u0 x * u2 x) / ((2 : ℝ) ^ N)) ^ 2 ≤
        (∑ u0 : Fin N → Bool, ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
          protoLaw f (marginInit P) u0 x * protoLaw f (marginInit P) u0 y *
            binEnt ((1 - condLast P x) * (1 - condLast P y) + f (condLast P x) * f (condLast P y))) /
          ((2 : ℝ) ^ N) := by
      calc ((∑ u0, ∑ x, protoLaw f (marginInit P) u0 x * u2 x) / ((2 : ℝ) ^ N)) ^ 2
          ≤ (∑ u0, (∑ x, protoLaw f (marginInit P) u0 x * u2 x) ^ 2) / ((2 : ℝ) ^ N) :=
            avg_sq_ge_sq_avg _
        _ ≤ _ := div_le_div_of_nonneg_right (Finset.sum_le_sum fun u0 _ => hsq_u u0) (by positivity)
    have havg_eq : (∑ u0 : Fin N → Bool, ∑ x : Fin N → Bool,
        protoLaw f (marginInit P) u0 x * u2 x) / ((2 : ℝ) ^ N) =
        ∑ x : Fin N → Bool, marginInit P x * u2 x := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul, mul_div_right_comm]
      rw [protoLaw_avg_u (marginInit P) (marginInit_nonneg hP0) (by rw [marginInit_sum, hsum]) x]
    rw [havg_eq] at havg_sq
    unfold sumCoordU2Sq
    rw [hcr, hct]
    have hfst : shannonEnt (margFst ((orDist f P) ∘ (snocEquiv N).symm)) =
        shannonEnt (orDist f (marginInit P)) := by rw [hmf]
    rw [hfst, hmf']
    linarith


def coordMean {N : ℕ} (P : (Fin N → Bool) → ℝ) (i : Fin N) : ℝ :=
  ∑ x : Fin N → Bool, if x i = true then P x else 0

theorem coordMean_init {N : ℕ} (P : (Fin (N + 1) → Bool) → ℝ) (j : Fin N) :
    coordMean (marginInit P) j = coordMean P (Fin.castSucc j) := by
  unfold coordMean marginInit
  have he := Fintype.sum_equiv (snocEquiv N).symm
    (fun p : (Fin N → Bool) × Bool =>
      if ((snocEquiv N).symm p) (Fin.castSucc j) = true then P ((snocEquiv N).symm p) else 0)
    (fun x => if x (Fin.castSucc j) = true then P x else 0) (fun _ => rfl)
  rw [← he, Fintype.sum_prod_type]
  dsimp only [snocEquiv, Equiv.coe_fn_symm_mk]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  rw [Fintype.sum_bool]
  simp only [Fin.snoc_castSucc]
  by_cases h : x0 j = true
  · simp [h]; ring
  · simp [h]

theorem coordMean_last {N : ℕ} (P : (Fin (N + 1) → Bool) → ℝ) (hP0 : ∀ x, 0 ≤ P x) :
    ∑ x : Fin N → Bool, marginInit P x * condLast P x = coordMean P (Fin.last N) := by
  unfold coordMean
  have he := Fintype.sum_equiv (snocEquiv N).symm
    (fun p : (Fin N → Bool) × Bool =>
      if ((snocEquiv N).symm p) (Fin.last N) = true then P ((snocEquiv N).symm p) else 0)
    (fun x => if x (Fin.last N) = true then P x else 0) (fun _ => rfl)
  rw [← he, Fintype.sum_prod_type]
  dsimp only [snocEquiv, Equiv.coe_fn_symm_mk]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  rw [Fintype.sum_bool]
  simp only [Fin.snoc_last, ↓reduceIte, Bool.false_eq_true, add_zero]
  unfold condLast
  split_ifs with h0
  · unfold marginInit at h0; linarith [hP0 (Fin.snoc x0 false), hP0 (Fin.snoc x0 true)]
  · field_simp

theorem combined_coord_strict {f : ℝ → ℝ} {β lam c : ℝ}
    (hlam : 0 < lam)
    (hIneq2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - β) * binEnt ((1 - s) * (1 - t)) +
      β * (Real.sqrt (binEnt ((1 - s) ^ 2 + f s ^ 2)) *
           Real.sqrt (binEnt ((1 - t) ^ 2 + f t ^ 2))) +
      (lam / 2) * ((s - c) * binEnt t + (t - c) * binEnt s) ≥
      (binEnt s + binEnt t) / 2) :
    ∀ {N : ℕ} (P : (Fin N → Bool) → ℝ),
      (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
      (∀ i : Fin N, coordMean P i < c) →
      (1 - β) * sumCoordK1 P + β * sumCoordU2Sq f P ≥ sumCoordH P ∧
      (0 < sumCoordH P → sumCoordH P < (1 - β) * sumCoordK1 P + β * sumCoordU2Sq f P)
  | 0, _, _, _, _ => ⟨by simp [sumCoordK1, sumCoordU2Sq, sumCoordH], by simp [sumCoordH]⟩
  | N + 1, P, hP0, hsum, hlt => by
    have hm_sum : ∑ x : Fin N → Bool, marginInit P x = 1 := by rw [marginInit_sum, hsum]
    have hih := combined_coord_strict hlam hIneq2 (marginInit P) (marginInit_nonneg hP0) hm_sum
      (fun j => by rw [coordMean_init]; exact hlt (Fin.castSucc j))
    set H_last := ∑ x : Fin N → Bool, marginInit P x * binEnt (condLast P x)
    set K1_last := ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
      marginInit P x * marginInit P y * binEnt ((1 - condLast P x) * (1 - condLast P y))
    set U2_last := (∑ x : Fin N → Bool,
      marginInit P x * Real.sqrt (binEnt ((1 - condLast P x) ^ 2 + f (condLast P x) ^ 2))) ^ 2
    set S_last := ∑ x : Fin N → Bool, marginInit P x * condLast P x
    have hS_lt : S_last < c := by
      have := coordMean_last P hP0
      linarith [hlt (Fin.last N)]
    have hH_nn : 0 ≤ H_last :=
      Finset.sum_nonneg fun x _ => mul_nonneg (marginInit_nonneg hP0 x)
        (binEnt_nonneg (condLast_mem_Icc hP0 x).1 (condLast_mem_Icc hP0 x).2)
    have hstep_ineq :
        H_last + lam * (c - S_last) * H_last ≤ (1 - β) * K1_last + β * U2_last := by
      have hpair : ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
          marginInit P x * marginInit P y *
            ((binEnt (condLast P x) + binEnt (condLast P y)) / 2) ≤
          ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
          marginInit P x * marginInit P y *
            ((1 - β) * binEnt ((1 - condLast P x) * (1 - condLast P y)) +
             β * (Real.sqrt (binEnt ((1 - condLast P x) ^ 2 + f (condLast P x) ^ 2)) *
                  Real.sqrt (binEnt ((1 - condLast P y) ^ 2 + f (condLast P y) ^ 2))) +
             (lam / 2) * ((condLast P x - c) * binEnt (condLast P y) +
                          (condLast P y - c) * binEnt (condLast P x))) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left
          (hIneq2 _ (condLast_mem_Icc hP0 x) _ (condLast_mem_Icc hP0 y))
          (mul_nonneg (marginInit_nonneg hP0 x) (marginInit_nonneg hP0 y))
      have hLHS : ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
          marginInit P x * marginInit P y *
            ((binEnt (condLast P x) + binEnt (condLast P y)) / 2) = H_last := by
        have h1 : ∀ x y : Fin N → Bool,
            marginInit P x * marginInit P y * ((binEnt (condLast P x) + binEnt (condLast P y)) / 2) =
            (marginInit P x * binEnt (condLast P x)) * marginInit P y / 2 +
            marginInit P x * (marginInit P y * binEnt (condLast P y)) / 2 := fun x y => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hm_sum, mul_one,
          ← Finset.sum_mul, hm_sum, one_mul]
        ring
      have hLag : ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
          marginInit P x * marginInit P y *
            ((lam / 2) * ((condLast P x - c) * binEnt (condLast P y) +
                          (condLast P y - c) * binEnt (condLast P x))) =
          lam * (S_last - c) * H_last := by
        have hSc : ∑ x : Fin N → Bool, marginInit P x * (condLast P x - c) = S_last - c := by
          have : ∑ x : Fin N → Bool, marginInit P x * (condLast P x - c) =
              (∑ x, marginInit P x * condLast P x) - c * (∑ x, marginInit P x) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [this, hm_sum, mul_one]
        have h1 : ∀ x y : Fin N → Bool,
            marginInit P x * marginInit P y *
              ((lam / 2) * ((condLast P x - c) * binEnt (condLast P y) +
                            (condLast P y - c) * binEnt (condLast P x))) =
            (lam / 2) * ((marginInit P x * (condLast P x - c)) * (marginInit P y * binEnt (condLast P y))) +
            (lam / 2) * ((marginInit P x * binEnt (condLast P x)) * (marginInit P y * (condLast P y - c))) :=
          fun x y => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hSc]
        ring
      have hU2 : ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
          marginInit P x * marginInit P y *
            (β * (Real.sqrt (binEnt ((1 - condLast P x) ^ 2 + f (condLast P x) ^ 2)) *
                  Real.sqrt (binEnt ((1 - condLast P y) ^ 2 + f (condLast P y) ^ 2)))) =
          β * U2_last := by
        unfold U2_last; rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hK1 : ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
          marginInit P x * marginInit P y *
            ((1 - β) * binEnt ((1 - condLast P x) * (1 - condLast P y))) =
          (1 - β) * K1_last := by
        unfold K1_last; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hRHS : ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
          marginInit P x * marginInit P y *
            ((1 - β) * binEnt ((1 - condLast P x) * (1 - condLast P y)) +
             β * (Real.sqrt (binEnt ((1 - condLast P x) ^ 2 + f (condLast P x) ^ 2)) *
                  Real.sqrt (binEnt ((1 - condLast P y) ^ 2 + f (condLast P y) ^ 2))) +
             (lam / 2) * ((condLast P x - c) * binEnt (condLast P y) +
                          (condLast P y - c) * binEnt (condLast P x))) =
          (1 - β) * K1_last + β * U2_last + lam * (S_last - c) * H_last := by
        have h3 : ∀ x y : Fin N → Bool,
            marginInit P x * marginInit P y *
              ((1 - β) * binEnt ((1 - condLast P x) * (1 - condLast P y)) +
               β * (Real.sqrt (binEnt ((1 - condLast P x) ^ 2 + f (condLast P x) ^ 2)) *
                    Real.sqrt (binEnt ((1 - condLast P y) ^ 2 + f (condLast P y) ^ 2))) +
               (lam / 2) * ((condLast P x - c) * binEnt (condLast P y) +
                            (condLast P y - c) * binEnt (condLast P x))) =
            marginInit P x * marginInit P y *
              ((1 - β) * binEnt ((1 - condLast P x) * (1 - condLast P y))) +
            marginInit P x * marginInit P y *
              (β * (Real.sqrt (binEnt ((1 - condLast P x) ^ 2 + f (condLast P x) ^ 2)) *
                    Real.sqrt (binEnt ((1 - condLast P y) ^ 2 + f (condLast P y) ^ 2)))) +
            marginInit P x * marginInit P y *
              ((lam / 2) * ((condLast P x - c) * binEnt (condLast P y) +
                            (condLast P y - c) * binEnt (condLast P x))) := fun _ _ => by ring
        simp_rw [h3, Finset.sum_add_distrib]
        rw [hK1, hU2, hLag]
      rw [hLHS, hRHS] at hpair
      linarith
    have hslack_nn : 0 ≤ lam * (c - S_last) * H_last :=
      mul_nonneg (mul_nonneg (le_of_lt hlam) (by linarith)) hH_nn
    unfold sumCoordK1 sumCoordU2Sq sumCoordH
    constructor
    · linarith [hih.1]
    · intro hHpos
      rcases eq_or_lt_of_le hH_nn with hH0 | hHlast_pos
      · have hinit_pos : 0 < sumCoordH (marginInit P) := by linarith
        linarith [hih.2 hinit_pos]
      · have hslack_pos : 0 < lam * (c - S_last) * H_last :=
          mul_pos (mul_pos hlam (by linarith)) hHlast_pos
        linarith [hih.1]


def setToVec {N : ℕ} (A : Finset (Fin N)) : Fin N → Bool :=
  fun i => decide (i ∈ A)

def vecToSet {N : ℕ} (x : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun i => x i = true)

theorem vecToSet_setToVec {N : ℕ} (A : Finset (Fin N)) : vecToSet (setToVec A) = A := by
  ext i; simp [vecToSet, setToVec]

theorem setToVec_vecToSet {N : ℕ} (x : Fin N → Bool) : setToVec (vecToSet x) = x := by
  funext i; simp [setToVec, vecToSet]

theorem setToVec_union {N : ℕ} (A B : Finset (Fin N)) :
    setToVec (A ∪ B) = bitOr (setToVec A) (setToVec B) := by
  funext i; simp [setToVec, bitOr]

theorem union_closed_lb_of_kernels
    {f : ℝ → ℝ} {β lam c : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hlam : 0 < lam) (hc1 : c ≤ 1)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s ∧ f s ≤ min s (1 - s))
    (hIneq1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      binEnt ((1 - s) * (1 - t) + f s * f t) ≥
        Real.sqrt (binEnt ((1 - s) ^ 2 + f s ^ 2)) * Real.sqrt (binEnt ((1 - t) ^ 2 + f t ^ 2)))
    (hIneq2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - β) * binEnt ((1 - s) * (1 - t)) +
      β * (Real.sqrt (binEnt ((1 - s) ^ 2 + f s ^ 2)) *
           Real.sqrt (binEnt ((1 - t) ^ 2 + f t ^ 2))) +
      (lam / 2) * ((s - c) * binEnt t + (t - c) * binEnt s) ≥
      (binEnt s + binEnt t) / 2) :
    AdmissibleBound c := by
  intro N F hFne ⟨A0, hA0, a0, ha0⟩ huc
  by_cases hcard1 : F.card ≤ 1
  ·
    refine ⟨a0, ?_⟩
    have hcard_eq : F.card = 1 := le_antisymm hcard1 hFne.card_pos
    have hfilt_ge : 1 ≤ (F.filter (fun A => a0 ∈ A)).card :=
      Finset.card_pos.mpr ⟨A0, Finset.mem_filter.mpr ⟨hA0, ha0⟩⟩
    have hcast : (1 : ℝ) ≤ ((F.filter (fun A => a0 ∈ A)).card : ℝ) := by exact_mod_cast hfilt_ge
    rw [hcard_eq]; simp; linarith
  ·
    have hcard2 : 2 ≤ F.card := by omega
    by_contra hnone
    push Not at hnone
    let S : Finset (Fin N → Bool) := F.image setToVec
    have hinj : Function.Injective (setToVec (N := N)) :=
      Function.LeftInverse.injective vecToSet_setToVec
    have hScard : S.card = F.card := Finset.card_image_of_injective F hinj
    have hSne : S.Nonempty := hFne.image setToVec
    let P : (Fin N → Bool) → ℝ := fun x => if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    have hP0 : ∀ x, 0 ≤ P x := fun x => by dsimp only [P]; split_ifs <;> positivity
    have hPsum : ∑ x : Fin N → Bool, P x = 1 := by
      dsimp only [P]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by simp [hx])]
      have hcongr : ∑ x ∈ S, (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) =
          ∑ _x ∈ S, (1 : ℝ) / (S.card : ℝ) := Finset.sum_congr rfl fun x hx => by simp [hx]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      field_simp
    have hmeans : ∀ i : Fin N, coordMean P i < c := by
      intro i
      have hfi := hnone i
      have hmean_eq : coordMean P i =
          ((F.filter (fun A => i ∈ A)).card : ℝ) / (F.card : ℝ) := by
        unfold coordMean
        dsimp only [P]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by simp [hx])]
        have hSfilt : ∑ x ∈ S, (if x i = true then if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0 else 0) =
            ∑ x ∈ S, (if x i = true then (1 : ℝ) / (S.card : ℝ) else 0) :=
          Finset.sum_congr rfl fun x hx => by simp [hx]
        rw [hSfilt, Finset.sum_image (fun a _ b _ h => hinj h)]
        have hFfilt : ∑ A ∈ F, (if setToVec A i = true then (1 : ℝ) / (S.card : ℝ) else 0) =
            ∑ A ∈ F.filter (fun A => i ∈ A), (1 : ℝ) / (S.card : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun A _ => by simp [setToVec]
        rw [hFfilt, Finset.sum_const, nsmul_eq_mul, hScard]
        ring
      rw [hmean_eq, div_lt_iff₀ (by exact_mod_cast hFne.card_pos : (0 : ℝ) < (F.card : ℝ))]
      linarith
    have hsupp_or : ∀ (g : ℝ → ℝ),
        (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g s ∧ g s ≤ min s (1 - s)) →
        ∀ z : Fin N → Bool, z ∉ S → orDist g P z = 0 := by
      intro g hg z hz
      unfold orDist
      suffices hnum : ∑ u : Fin N → Bool, ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
          (if bitOr x y = z then protoLaw g P u x * protoLaw g P u y else 0) = 0 by
        rw [hnum, zero_div]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun x _ =>
        Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hor
      · by_cases hx : x ∈ S
        · by_cases hy : y ∈ S
          · exfalso
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hy
            have hAB : A ∪ B ∈ F := huc A hA B hB
            have hzmem : z ∈ S := by
              rw [← hor, ← setToVec_union]
              exact Finset.mem_image.mpr ⟨A ∪ B, hAB, rfl⟩
            exact hz hzmem
          · have hPy : P y = 0 := by dsimp only [P]; simp [hy]
            rw [protoLaw_eq_zero_of_P_eq_zero hg hP0 hPsum hPy u, mul_zero]
        · have hPx : P x = 0 := by dsimp only [P]; simp [hx]
          rw [protoLaw_eq_zero_of_P_eq_zero hg hP0 hPsum hPx u, zero_mul]
      · rfl
    have hf0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ min s (1 - s) :=
      fun s ⟨hs0, hs1⟩ => ⟨le_rfl, le_min hs0 (by linarith)⟩
    have hH_P : shannonEnt P = Real.log (S.card : ℝ) := shannonEnt_unif S hSne
    have hH_pos : 0 < shannonEnt P := by
      rw [hH_P]
      apply Real.log_pos
      have : (2 : ℝ) ≤ (S.card : ℝ) := by rw [hScard]; exact_mod_cast hcard2
      linarith
    have hU1 : shannonEnt (orDist (fun _ => 0) P) ≤ shannonEnt P := by
      rw [hH_P]
      exact shannonEnt_le_log_card S hSne _ (orDist_nonneg hf0 P hP0) (orDist_sum_one _ P)
        (hsupp_or _ hf0)
    have hU2 : shannonEnt (orDist f P) ≤ shannonEnt P := by
      rw [hH_P]
      exact shannonEnt_le_log_card S hSne _ (orDist_nonneg hf P hP0) (orDist_sum_one _ P)
        (hsupp_or _ hf)
    have hL1 := shannonEnt_orDist_zero_ge P hP0 hPsum
    have hL2 := shannonEnt_orDist_proto_ge hf hIneq1 P hP0 hPsum
    have hcomb := (combined_coord_strict hlam hIneq2 P hP0 hPsum hmeans).2
      (by rwa [← shannonEnt_eq_sumCoordH P hP0 hPsum])
    rw [← shannonEnt_eq_sumCoordH P hP0 hPsum] at hcomb
    have hupper : (1 - β) * shannonEnt (orDist (fun _ => 0) P) +
        β * shannonEnt (orDist f P) ≤ shannonEnt P := by
      nlinarith
    have hlower : (1 - β) * sumCoordK1 P + β * sumCoordU2Sq f P ≤
        (1 - β) * shannonEnt (orDist (fun _ => 0) P) + β * shannonEnt (orDist f P) := by
      nlinarith
    linarith

end C6a
