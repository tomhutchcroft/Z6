module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec9
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw

/-!
# Monotone comparison and a moment bound for the clock

The conditional theorem takes the two inputs (increasing lower bound, smoothed square comparison) as
hypotheses and carries out the clipping argument of the proof in the paper.
-/

public section

open MeasureTheory UnitAddTorus Classical
open MeasureTheory UnitAddTorus Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary680

/-- The smoothed square on the reals. -/
noncomputable def Dr (a x : ℝ) : ℝ := (1 - Real.exp (-a * x)) ^ 2 / a ^ 2

/-- The clipping of a coordinate to `[σ, 1/a]`. -/
noncomputable def cl (σ a x : ℝ) : ℝ := max σ (min x (1 / a))

lemma exp_neg_ge_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ 1 - Real.exp (-x) := by
  have h := Real.add_one_le_exp x
  have he : Real.exp (-x) * (1 + x) ≤ 1 := by
    have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-x)]
  have he1 : Real.exp (-x) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  nlinarith [Real.exp_pos (-x), mul_nonneg (sub_nonneg.2 he1) (sub_nonneg.2 h1)]

lemma exp_neg_ge_third {y : ℝ} (h1 : y ≤ 1) : 1 / 3 ≤ Real.exp (-y) := by
  have h3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9; linarith
  have h2 : Real.exp (-1) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-1), Real.exp_pos 1]

lemma exp_neg_le_half {y : ℝ} (h1 : 1 ≤ y) : Real.exp (-y) ≤ 1 / 2 := by
  have h2 : Real.exp (-y) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have h := Real.add_one_le_exp (1 : ℝ)
  have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-1), Real.exp_pos 1]

lemma Dr_sub_lower {a σ u v : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hσu : σ ≤ u) (huv : u ≤ v)
    (hv : a * v ≤ 1) : σ * (v - u) / 6 ≤ Dr a v - Dr a u := by
  unfold Dr
  set wu := Real.exp (-a * u) with hwu
  set wv := Real.exp (-a * v) with hwv
  have hsplit : wv = wu * Real.exp (-(a * (v - u))) := by
    rw [hwu, hwv, ← Real.exp_add]; congr 1; ring
  have hy0 : 0 ≤ a * (v - u) := mul_nonneg ha.le (by linarith)
  have hy1 : a * (v - u) ≤ 1 := by nlinarith
  have h1 := exp_neg_ge_half hy0 hy1
  have hwu3 : 1 / 3 ≤ wu := by rw [hwu, neg_mul]; exact exp_neg_ge_third (y := a * u) (by nlinarith)
  have hA : a * (v - u) / 6 ≤ wu - wv := by
    rw [hsplit]; nlinarith [Real.exp_pos (-(a * (v - u)))]
  have hwuσ : wu ≤ Real.exp (-(a * σ)) := by
    rw [hwu]; apply Real.exp_le_exp.2; nlinarith
  have hwvu : wv ≤ wu := by
    rw [hwu, hwv]; apply Real.exp_le_exp.2; nlinarith
  have haσ1 : a * σ ≤ 1 := by nlinarith
  have h2 := exp_neg_ge_half (mul_nonneg ha.le hσ.le) haσ1
  have hB : a * σ ≤ 2 - wu - wv := by linarith
  have hnn : 0 ≤ wu - wv := by linarith
  have hprod := mul_le_mul hA hB (by positivity) hnn
  have hdiff : (1 - wv) ^ 2 / a ^ 2 - (1 - wu) ^ 2 / a ^ 2
      = (wu - wv) * (2 - wu - wv) / a ^ 2 := by ring
  rw [hdiff, le_div_iff₀ (by positivity)]
  nlinarith

lemma cl_lo {σ a x : ℝ} (h : x ≤ σ) : cl σ a x = σ := by
  unfold cl
  exact max_eq_left (le_trans (min_le_left _ _) h)

lemma cl_mid {σ a x : ℝ} (h : σ ≤ x) (h' : x ≤ 1 / a) : cl σ a x = x := by
  unfold cl
  rw [min_eq_left h']
  exact max_eq_right h

lemma cl_hi {σ a x : ℝ} (hσ : σ ≤ 1 / a) (h : 1 / a ≤ x) : cl σ a x = 1 / a := by
  unfold cl
  rw [min_eq_right h]
  exact max_eq_right hσ

lemma cl_ge {σ a x : ℝ} : σ ≤ cl σ a x := le_max_left _ _

lemma cl_le {σ a x : ℝ} (hσ : σ ≤ 1 / a) : cl σ a x ≤ 1 / a :=
  max_le hσ (min_le_right _ _)

lemma cl_mono {σ a x y : ℝ} (h : x ≤ y) : cl σ a x ≤ cl σ a y := by
  unfold cl
  exact max_le_max le_rfl (min_le_min h le_rfl)

lemma cl_dist_le {σ a x : ℝ} (hσ0 : 0 ≤ σ) (hx : 0 ≤ x) :
    |x - cl σ a x| ≤ σ ∨ 1 / a < x := by
  rcases lt_or_ge (1 / a) x with h | h
  · exact Or.inr h
  · left
    rcases lt_or_ge x σ with h2 | h2
    · rw [cl_lo h2.le, abs_le]; constructor <;> linarith
    · rw [cl_mid h2 h]; simpa using hσ0

lemma cl_sub_le {σ a x y : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hσa : σ ≤ 1 / a)
    (hx : 0 ≤ x) (hxy : x ≤ y)
    (hD : ∀ p q : ℝ, 0 ≤ p → p ≤ q → Dr a p ≤ Dr a q) :
    cl σ a y - cl σ a x ≤ (6 / σ) * (Dr a y - Dr a x) := by
  have hy : 0 ≤ y := hx.trans hxy
  have hσ0 : 0 ≤ σ := hσ.le
  have h1 : Dr a (cl σ a y) - Dr a (cl σ a x) ≤ Dr a y - Dr a x := by
    have cls : ∀ p : ℝ, p < σ ∨ (σ ≤ p ∧ p ≤ 1 / a) ∨ 1 / a < p := by
      intro p
      rcases lt_or_ge p σ with h | h
      · exact Or.inl h
      · rcases le_or_gt p (1 / a) with h' | h'
        · exact Or.inr (Or.inl ⟨h, h'⟩)
        · exact Or.inr (Or.inr h')
    rcases cls x with hx1 | ⟨hx1, hx2⟩ | hx1 <;> rcases cls y with hy1 | ⟨hy1, hy2⟩ | hy1
    all_goals try (exfalso; linarith)
    · rw [cl_lo hx1.le, cl_lo hy1.le]; have := hD x y hx hxy; linarith
    · rw [cl_lo hx1.le, cl_mid hy1 hy2]; have := hD x σ hx hx1.le; linarith
    · rw [cl_lo hx1.le, cl_hi hσa hy1.le]
      have := hD x σ hx hx1.le; have := hD (1 / a) y (by positivity) hy1.le; linarith
    · rw [cl_mid hx1 hx2, cl_mid hy1 hy2]
    · rw [cl_mid hx1 hx2, cl_hi hσa hy1.le]
      have := hD (1 / a) y (by positivity) hy1.le; linarith
    · rw [cl_hi hσa hx1.le, cl_hi hσa hy1.le]; have := hD x y hx hxy; linarith
  have h2 : σ * (cl σ a y - cl σ a x) / 6 ≤ Dr a (cl σ a y) - Dr a (cl σ a x) :=
    Dr_sub_lower ha hσ cl_ge (cl_mono hxy) (by
      have := cl_le (σ := σ) (a := a) (x := y) hσa
      rw [le_div_iff₀ ha] at this; linarith)
  have h3 : cl σ a y - cl σ a x ≤ (6 / σ) * (σ * (cl σ a y - cl σ a x) / 6) := by
    field_simp; exact le_rfl
  have h4 : 0 ≤ 6 / σ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h1) h4]

lemma Dr_continuous (a : ℝ) : Continuous (Dr a) := by
  unfold Dr; fun_prop

lemma Dr_nonneg (a x : ℝ) : 0 ≤ Dr a x := by
  unfold Dr; positivity

lemma intB {X : Type*} [MeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] {F : X → ℝ}
    (hF : Measurable F) {K : ℝ} (hK : ∀ x, |F x| ≤ K) : Integrable F ρ :=
  Integrable.of_bound hF.aestronglyMeasurable K
    (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hK x))

lemma meas_proj {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (i : Fin k) :
    Measurable (fun p : Ω × (Fin k → ℝ≥0) => ((p.2 i : ℝ≥0) : ℝ)) :=
  (measurable_coe_nnreal_real).comp ((measurable_pi_apply i).comp measurable_snd)

lemma meas_D {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (a : ℝ) (i : Fin k) :
    Measurable (fun p : Ω × (Fin k → ℝ≥0) => Dr a ((p.2 i : ℝ≥0) : ℝ)) :=
  (Dr_continuous a).measurable.comp (meas_proj i)

lemma lin_identity {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (ρ : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure ρ] (a σ c : ℝ)
    (b : Ω → ℝ) (h0 : (Fin k → ℝ≥0) → ℝ) (hb : Measurable b)
    (hb1 : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1) (hh : Measurable h0) (hh1 : ∀ s, |h0 s| ≤ 1)
    (hDle : ∀ s : ℝ≥0, Dr a (s : ℝ) ≤ (a ^ 2)⁻¹) :
    ∫ p, b p.1 * (1 + (6 / σ) * ∑ i, Dr a ((p.2 i : ℝ≥0) : ℝ) + c * h0 p.2) ∂ρ
      = ∫ p, b p.1 ∂ρ + (6 / σ) * ∑ i, ∫ p, b p.1 * Dr a ((p.2 i : ℝ≥0) : ℝ) ∂ρ
        + c * ∫ p, b p.1 * h0 p.2 ∂ρ := by
  have hbm : Measurable (fun p : Ω × (Fin k → ℝ≥0) => b p.1) := hb.comp measurable_fst
  have hI1 : Integrable (fun p : Ω × (Fin k → ℝ≥0) => b p.1) ρ :=
    intB ρ hbm (K := 1) (fun x => by
      rw [abs_le]; constructor <;> linarith [(hb1 x.1).1, (hb1 x.1).2])
  have hI2 : ∀ i : Fin k, Integrable
      (fun p : Ω × (Fin k → ℝ≥0) => b p.1 * Dr a ((p.2 i : ℝ≥0) : ℝ)) ρ := by
    intro i
    refine intB ρ (hbm.mul (meas_D a i)) (K := (a ^ 2)⁻¹) (fun x => ?_)
    rw [abs_mul, abs_of_nonneg (Dr_nonneg _ _), abs_of_nonneg (hb1 x.1).1]
    have h1 := hDle (x.2 i)
    have h2 := Dr_nonneg a ((x.2 i : ℝ≥0) : ℝ)
    nlinarith [(hb1 x.1).2, (hb1 x.1).1]
  have hI3 : Integrable (fun p : Ω × (Fin k → ℝ≥0) => b p.1 * h0 p.2) ρ :=
    intB ρ (hbm.mul (hh.comp measurable_snd)) (K := 1) (fun x => by
      rw [abs_mul, abs_of_nonneg (hb1 x.1).1]
      nlinarith [(hb1 x.1).2, (hb1 x.1).1, hh1 x.2, abs_nonneg (h0 x.2)])
  have e : (fun p : Ω × (Fin k → ℝ≥0) =>
        b p.1 * (1 + (6 / σ) * ∑ i, Dr a ((p.2 i : ℝ≥0) : ℝ) + c * h0 p.2))
      = fun p => (b p.1 + (6 / σ) * ∑ i, b p.1 * Dr a ((p.2 i : ℝ≥0) : ℝ))
          + c * (b p.1 * h0 p.2) := by
    funext p
    have : ∑ i, b p.1 * Dr a ((p.2 i : ℝ≥0) : ℝ) = b p.1 * ∑ i, Dr a ((p.2 i : ℝ≥0) : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    rw [this]; ring
  have hS : Integrable (fun p : Ω × (Fin k → ℝ≥0) =>
      ∑ i, b p.1 * Dr a ((p.2 i : ℝ≥0) : ℝ)) ρ := integrable_finsetSum _ (fun i _ => hI2 i)
  have hL : Integrable (fun p : Ω × (Fin k → ℝ≥0) =>
      b p.1 + (6 / σ) * ∑ i, b p.1 * Dr a ((p.2 i : ℝ≥0) : ℝ)) ρ := hI1.add (hS.const_mul _)
  rw [e, integral_add hL (hI3.const_mul _), integral_add hI1 (hS.const_mul _),
    integral_const_mul, integral_finsetSum _ (fun i _ => hI2 i), integral_const_mul]

/-- Clip every coordinate of a point to `[σ, 1/a]`. -/
noncomputable def clipV {k : ℕ} (σ a : ℝ) (s : Fin k → ℝ≥0) : Fin k → ℝ≥0 :=
  fun i => Real.toNNReal (cl σ a (s i))

lemma coe_clipV {k : ℕ} {σ a : ℝ} (hσ : 0 ≤ σ) (s : Fin k → ℝ≥0) (i : Fin k) :
    ((clipV σ a s i : ℝ≥0) : ℝ) = cl σ a (s i) :=
  Real.coe_toNNReal _ (hσ.trans cl_ge)

lemma meas_clipV {k : ℕ} (σ a : ℝ) : Measurable (clipV (k := k) σ a) := by
  have hc : Continuous fun x : ℝ => cl σ a x := by unfold cl; fun_prop
  refine measurable_pi_iff.2 (fun i => ?_)
  exact (continuous_real_toNNReal.comp (hc.comp NNReal.continuous_coe)).measurable.comp
    (measurable_pi_apply i)

lemma mono_f {k : ℕ} {a σ c : ℝ} (h : (Fin k → ℝ≥0) → ℝ) (ha : 0 < a) (hσ : 0 < σ)
    (hσa : σ ≤ 1 / a) (hc : |c| ≤ 1)
    (hlip : ∀ s t, |h s - h t| ≤ ∑ i, |((s i : ℝ≥0) : ℝ) - (t i : ℝ≥0)|)
    (hD : ∀ p q : ℝ, 0 ≤ p → p ≤ q → Dr a p ≤ Dr a q) :
    Monotone (fun s : Fin k → ℝ≥0 =>
      1 + (6 / σ) * ∑ i, Dr a ((s i : ℝ≥0) : ℝ) + c * h (clipV σ a s)) := by
  intro s t hst
  have hkey : ∀ i : Fin k, cl σ a ((t i : ℝ≥0) : ℝ) - cl σ a ((s i : ℝ≥0) : ℝ)
      ≤ (6 / σ) * (Dr a ((t i : ℝ≥0) : ℝ) - Dr a ((s i : ℝ≥0) : ℝ)) := fun i =>
    cl_sub_le ha hσ hσa (s i).coe_nonneg (NNReal.coe_le_coe.2 (hst i)) hD
  have hsum : ∑ i, (cl σ a ((t i : ℝ≥0) : ℝ) - cl σ a ((s i : ℝ≥0) : ℝ))
      ≤ (6 / σ) * ∑ i, Dr a ((t i : ℝ≥0) : ℝ) - (6 / σ) * ∑ i, Dr a ((s i : ℝ≥0) : ℝ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hkey i)
  have hL := hlip (clipV σ a s) (clipV σ a t)
  have hL' : |h (clipV σ a s) - h (clipV σ a t)|
      ≤ ∑ i, (cl σ a ((t i : ℝ≥0) : ℝ) - cl σ a ((s i : ℝ≥0) : ℝ)) := by
    refine hL.trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_)))
    rw [coe_clipV hσ.le, coe_clipV hσ.le, abs_of_nonpos]
    · ring
    · linarith [cl_mono (σ := σ) (a := a) (NNReal.coe_le_coe.2 (hst i))]
  have hc2 : |c * (h (clipV σ a s) - h (clipV σ a t))| ≤ |h (clipV σ a s) - h (clipV σ a t)| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc
  have := (abs_le.1 (hc2.trans hL')).2
  show _ ≤ _
  simp only
  nlinarith

lemma meas_f {k : ℕ} (a σ c : ℝ) (h : (Fin k → ℝ≥0) → ℝ) (hh : Measurable h) :
    Measurable (fun s : Fin k → ℝ≥0 =>
      1 + (6 / σ) * ∑ i, Dr a ((s i : ℝ≥0) : ℝ) + c * h (clipV σ a s)) := by
  have hm : ∀ i : Fin k, Measurable (fun s : Fin k → ℝ≥0 => Dr a ((s i : ℝ≥0) : ℝ)) := fun i =>
    (Dr_continuous a).measurable.comp (measurable_coe_nnreal_real.comp (measurable_pi_apply i))
  have hsum : Measurable (fun s : Fin k → ℝ≥0 => ∑ i, Dr a ((s i : ℝ≥0) : ℝ)) :=
    Finset.measurable_sum _ (fun i _ => hm i)
  exact ((measurable_const.add (hsum.const_mul _))).add
    ((hh.comp (meas_clipV σ a)).const_mul _)

lemma h0_bound {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ ν : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {δ a σ err : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hσa : σ ≤ 1 / a)
    (hA1 : ∀ b : Ω → ℝ, Measurable b → (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) →
      |(∫ p, b p.1 ∂μ) - ∫ p, b p.1 ∂ν| ≤ 2 * δ)
    (hA2 : ∀ (b : Ω → ℝ) (f : (Fin k → ℝ≥0) → ℝ) (M : ℝ), Measurable b →
      (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) → Measurable f → Monotone f → (∀ s, 0 ≤ f s ∧ f s ≤ M) →
      -(3 * δ * M) ≤ (∫ p, b p.1 * f p.2 ∂μ) - ∫ p, b p.1 * f p.2 ∂ν)
    (hD : ∀ p q : ℝ, 0 ≤ p → p ≤ q → Dr a p ≤ Dr a q)
    (hDle : ∀ s : ℝ≥0, Dr a (s : ℝ) ≤ (a ^ 2)⁻¹)
    (b : Ω → ℝ) (h : (Fin k → ℝ≥0) → ℝ) (hb : Measurable b)
    (hb1 : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1) (hh : Measurable h) (hh1 : ∀ s, |h s| ≤ 1)
    (hlip : ∀ s t, |h s - h t| ≤ ∑ i, |((s i : ℝ≥0) : ℝ) - (t i : ℝ≥0)|)
    (hBb : ∀ i : Fin k, (∫ p, b p.1 * Dr a ((p.2 i : ℝ≥0) : ℝ) ∂μ)
      - (∫ p, b p.1 * Dr a ((p.2 i : ℝ≥0) : ℝ) ∂ν) ≤ err) :
    |(∫ p, b p.1 * h (clipV σ a p.2) ∂μ) - ∫ p, b p.1 * h (clipV σ a p.2) ∂ν|
      ≤ 3 * δ * (2 + (6 / σ) * (k * (a ^ 2)⁻¹)) + 2 * δ + (6 / σ) * (k * err) := by
  set M : ℝ := 2 + (6 / σ) * (k * (a ^ 2)⁻¹) with hM
  have hb1' : ∀ ω, 0 ≤ b ω ∧ b ω ≤ 1 := fun ω => ⟨(hb1 ω).1, (hb1 ω).2⟩
  have hh0 : Measurable (fun s : Fin k → ℝ≥0 => h (clipV σ a s)) := hh.comp (meas_clipV σ a)
  have hh01 : ∀ s : Fin k → ℝ≥0, |h (clipV σ a s)| ≤ 1 := fun s => hh1 _
  set X := (∫ p, b p.1 ∂μ) - ∫ p, b p.1 ∂ν with hX
  set Z := (∫ p, b p.1 * h (clipV σ a p.2) ∂μ) - ∫ p, b p.1 * h (clipV σ a p.2) ∂ν with hZ
  set S := ∑ i : Fin k, ((∫ p, b p.1 * Dr a ((p.2 i : ℝ≥0) : ℝ) ∂μ)
      - (∫ p, b p.1 * Dr a ((p.2 i : ℝ≥0) : ℝ) ∂ν)) with hS
  have hSle : S ≤ k * err := by
    calc S ≤ ∑ _i : Fin k, err := Finset.sum_le_sum (fun i _ => hBb i)
      _ = k * err := by simp
  have hX2 := hA1 b hb hb1'
  have key : ∀ c : ℝ, |c| ≤ 1 → -(3 * δ * M) ≤ X + (6 / σ) * S + c * Z := by
    intro c hc
    have hcc := abs_le.1 hc
    have hmono := mono_f (c := c) h ha hσ hσa hc hlip hD
    have hfm := meas_f a σ c h hh
    have hbd : ∀ s : Fin k → ℝ≥0, 0 ≤ 1 + (6 / σ) * ∑ i, Dr a ((s i : ℝ≥0) : ℝ)
        + c * h (clipV σ a s) ∧ 1 + (6 / σ) * ∑ i, Dr a ((s i : ℝ≥0) : ℝ)
        + c * h (clipV σ a s) ≤ M := by
      intro s
      have h1 := abs_le.1 (hh01 s)
      have hc1 : |c * h (clipV σ a s)| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul hc (hh01 s) (abs_nonneg _) zero_le_one).trans (by norm_num)
      have hc2 := abs_le.1 hc1
      have hsum0 : 0 ≤ ∑ i, Dr a ((s i : ℝ≥0) : ℝ) :=
        Finset.sum_nonneg (fun i _ => Dr_nonneg _ _)
      have hsum1 : ∑ i, Dr a ((s i : ℝ≥0) : ℝ) ≤ k * (a ^ 2)⁻¹ := by
        calc ∑ i, Dr a ((s i : ℝ≥0) : ℝ) ≤ ∑ _i : Fin k, (a ^ 2)⁻¹ :=
              Finset.sum_le_sum (fun i _ => hDle (s i))
          _ = k * (a ^ 2)⁻¹ := by simp
      have h6 : 0 < 6 / σ := by positivity
      constructor
      · nlinarith [mul_nonneg h6.le hsum0]
      · rw [hM]; nlinarith [mul_le_mul_of_nonneg_left hsum1 h6.le]
    have := hA2 b _ M hb hb1' hfm hmono hbd
    rw [lin_identity μ a σ c b _ hb hb1 hh0 hh01 hDle,
      lin_identity ν a σ c b _ hb hb1 hh0 hh01 hDle] at this
    have hSeq : S = (∑ i : Fin k, ∫ p, b p.1 * Dr a ((p.2 i : ℝ≥0) : ℝ) ∂μ)
        - ∑ i : Fin k, ∫ p, b p.1 * Dr a ((p.2 i : ℝ≥0) : ℝ) ∂ν := by
      rw [hS, Finset.sum_sub_distrib]
    rw [hSeq]
    simp only [hX, hZ] at *
    linarith
  have hk0 : 0 ≤ (6 / σ) := by positivity
  have hk1 := key 1 (by simp)
  have hk2 := key (-1) (by simp)
  have hX2' := abs_le.1 hX2
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hSle hk0]
  · nlinarith [mul_le_mul_of_nonneg_left hSle hk0]

lemma pt_clip {k : ℕ} {a σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ)
    (hg0 : ∀ x, 0 ≤ g x) (hg2 : ∀ x, 1 / a < x → 2 ≤ g x)
    (h : (Fin k → ℝ≥0) → ℝ) (hh1 : ∀ s, |h s| ≤ 1)
    (hlip : ∀ s t, |h s - h t| ≤ ∑ i, |((s i : ℝ≥0) : ℝ) - (t i : ℝ≥0)|)
    (s : Fin k → ℝ≥0) :
    |h s - h (clipV σ a s)| ≤ ∑ i, (σ + g ((s i : ℝ≥0) : ℝ)) := by
  by_cases hall : ∀ i, ((s i : ℝ≥0) : ℝ) ≤ 1 / a
  · refine (hlip s (clipV σ a s)).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [coe_clipV hσ.le]
    rcases cl_dist_le (σ := σ) (a := a) hσ.le (s i).coe_nonneg with h1 | h1
    · linarith [hg0 ((s i : ℝ≥0) : ℝ)]
    · exact absurd (hall i) (not_le.2 h1)
  · obtain ⟨j, hj⟩ := not_forall.1 hall
    have hj := not_le.1 hj
    have h2 : |h s - h (clipV σ a s)| ≤ 2 := by
      calc |h s - h (clipV σ a s)| ≤ |h s| + |h (clipV σ a s)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hh1 _) (hh1 _)
        _ = 2 := by norm_num
    have h3 : σ + g ((s j : ℝ≥0) : ℝ) ≤ ∑ i, (σ + g ((s i : ℝ≥0) : ℝ)) :=
      Finset.single_le_sum (f := fun i => σ + g ((s i : ℝ≥0) : ℝ))
        (fun i _ => by linarith [hg0 ((s i : ℝ≥0) : ℝ)]) (Finset.mem_univ j)
    linarith [hg2 _ hj]

lemma clip_bound {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (ρ : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure ρ] {a σ M₁ Mg : ℝ}
    (hσ : 0 < σ) (g : ℝ → ℝ)
    (hg0 : ∀ x, 0 ≤ g x) (hg2 : ∀ x, 1 / a < x → 2 ≤ g x)
    (hgint : ∀ i : Fin k, Integrable (fun p : Ω × (Fin k → ℝ≥0) => g ((p.2 i : ℝ≥0) : ℝ)) ρ)
    (hmass : ∀ _i : Fin k, ρ.real Set.univ ≤ M₁)
    (hgbd : ∀ i : Fin k, ∫ p, g ((p.2 i : ℝ≥0) : ℝ) ∂ρ ≤ Mg)
    (b : Ω → ℝ) (h : (Fin k → ℝ≥0) → ℝ) (hb : Measurable b)
    (hb1 : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1) (hh : Measurable h) (hh1 : ∀ s, |h s| ≤ 1)
    (hlip : ∀ s t, |h s - h t| ≤ ∑ i, |((s i : ℝ≥0) : ℝ) - (t i : ℝ≥0)|) :
    |(∫ p, b p.1 * h p.2 ∂ρ) - ∫ p, b p.1 * h (clipV σ a p.2) ∂ρ|
      ≤ k * (σ * M₁ + Mg) := by
  have hbm : Measurable (fun p : Ω × (Fin k → ℝ≥0) => b p.1) := hb.comp measurable_fst
  have hI : ∀ F : (Fin k → ℝ≥0) → ℝ, Measurable F → (∀ s, |F s| ≤ 1) →
      Integrable (fun p : Ω × (Fin k → ℝ≥0) => b p.1 * F p.2) ρ := by
    intro F hF hF1
    refine intB ρ (hbm.mul (hF.comp measurable_snd)) (K := 1) (fun x => ?_)
    rw [abs_mul, abs_of_nonneg (hb1 x.1).1]
    nlinarith [(hb1 x.1).2, (hb1 x.1).1, hF1 x.2, abs_nonneg (F x.2)]
  have hI1 := hI h hh hh1
  have hI2 := hI (fun s => h (clipV σ a s)) (hh.comp (meas_clipV σ a)) (fun s => hh1 _)
  set G : Ω × (Fin k → ℝ≥0) → ℝ := fun p => ∑ i, (σ + g ((p.2 i : ℝ≥0) : ℝ)) with hG
  have hGi : ∀ i : Fin k, Integrable
      (fun p : Ω × (Fin k → ℝ≥0) => σ + g ((p.2 i : ℝ≥0) : ℝ)) ρ :=
    fun i => (integrable_const σ).add (hgint i)
  have hGint : Integrable G ρ := integrable_finsetSum _ (fun i _ => hGi i)
  have hdiff : (∫ p, b p.1 * h p.2 ∂ρ) - ∫ p, b p.1 * h (clipV σ a p.2) ∂ρ
      = ∫ p, (b p.1 * h p.2 - b p.1 * h (clipV σ a p.2)) ∂ρ := (integral_sub hI1 hI2).symm
  rw [hdiff]
  have h1 : ‖∫ p, (b p.1 * h p.2 - b p.1 * h (clipV σ a p.2)) ∂ρ‖ ≤ ∫ p, G p ∂ρ := by
    refine norm_integral_le_of_norm_le hGint (Filter.Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hb1 p.1).1]
    have := pt_clip hσ g hg0 hg2 h hh1 hlip p.2
    have hG0 : 0 ≤ G p := le_trans (abs_nonneg _) this
    nlinarith [(hb1 p.1).2, (hb1 p.1).1, abs_nonneg (h p.2 - h (clipV σ a p.2))]
  have h2 : ∫ p, G p ∂ρ = ∑ i : Fin k, (σ * ρ.real Set.univ + ∫ p, g ((p.2 i : ℝ≥0) : ℝ) ∂ρ) := by
    rw [hG]; simp only
    rw [integral_finsetSum _ (fun i _ => hGi i)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_add (integrable_const σ) (hgint i), integral_const]
    simp [mul_comm]
  have h3 : ∫ p, G p ∂ρ ≤ k * (σ * M₁ + Mg) := by
    rw [h2]
    calc _ ≤ ∑ _i : Fin k, (σ * M₁ + Mg) :=
          Finset.sum_le_sum (fun i _ => by
            have := hmass i; have := hgbd i; nlinarith)
      _ = _ := by simp; ring
  rw [Real.norm_eq_abs] at h1
  exact h1.trans h3

lemma Dr_ge_of_big {a x : ℝ} (ha : 0 < a) (hx : 1 / a < x) : 2 ≤ 8 * a ^ 2 * Dr a x := by
  have h1 : 1 ≤ a * x := by
    have := (div_lt_iff₀ ha).1 (by simpa [mul_comm] using hx : 1 / a < x)
    rw [div_lt_iff₀ ha] at *; nlinarith
  have h2 := exp_neg_le_half (y := a * x) h1
  have h3 : Real.exp (-a * x) ≤ 1 / 2 := by rw [neg_mul]; exact h2
  have h4 : 1 / 2 ≤ 1 - Real.exp (-a * x) := by linarith
  unfold Dr
  have ha2 : 0 < a ^ 2 := by positivity
  rw [mul_div_assoc', le_div_iff₀ ha2]
  nlinarith [sq_nonneg (1 - Real.exp (-a * x) - 1 / 2)]

lemma core {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ ν : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {δ a σ err M₁ M₂ M₃ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hσa : σ ≤ 1 / a)
    (hA1 : ∀ b : Ω → ℝ, Measurable b → (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) →
      |(∫ p, b p.1 ∂μ) - ∫ p, b p.1 ∂ν| ≤ 2 * δ)
    (hA2 : ∀ (b : Ω → ℝ) (f : (Fin k → ℝ≥0) → ℝ) (M : ℝ), Measurable b →
      (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) → Measurable f → Monotone f → (∀ s, 0 ≤ f s ∧ f s ≤ M) →
      -(3 * δ * M) ≤ (∫ p, b p.1 * f p.2 ∂μ) - ∫ p, b p.1 * f p.2 ∂ν)
    (hD : ∀ p q : ℝ, 0 ≤ p → p ≤ q → Dr a p ≤ Dr a q)
    (hDle : ∀ s : ℝ≥0, Dr a (s : ℝ) ≤ (a ^ 2)⁻¹)
    (hBb : ∀ (b : Ω → ℝ), Measurable b → (∀ x, b x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ i : Fin k, (∫ p, b p.1 * Dr a ((p.2 i : ℝ≥0) : ℝ) ∂μ)
      - (∫ p, b p.1 * Dr a ((p.2 i : ℝ≥0) : ℝ) ∂ν) ≤ err)
    (hν3 : ∀ i : Fin k, ∫ p, Dr a ((p.2 i : ℝ≥0) : ℝ) ∂ν ≤ M₃)
    (hμ1 : ∀ _i : Fin k, μ.real Set.univ ≤ M₁) (hν1 : ∀ _i : Fin k, ν.real Set.univ ≤ M₁)
    (hμint : ∀ i : Fin k, Integrable (fun p : Ω × (Fin k → ℝ≥0) => ((p.2 i : ℝ≥0) : ℝ) ^ 2) μ)
    (hμ2 : ∀ i : Fin k, ∫ p, ((p.2 i : ℝ≥0) : ℝ) ^ 2 ∂μ ≤ M₂)
    (b : Ω → ℝ) (h : (Fin k → ℝ≥0) → ℝ) (hb : Measurable b)
    (hb1 : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1) (hh : Measurable h) (hh1 : ∀ s, |h s| ≤ 1)
    (hlip : ∀ s t, |h s - h t| ≤ ∑ i, |((s i : ℝ≥0) : ℝ) - (t i : ℝ≥0)|) :
    |(∫ p, b p.1 * h p.2 ∂μ) - ∫ p, b p.1 * h p.2 ∂ν|
      ≤ (3 * δ * (2 + (6 / σ) * (k * (a ^ 2)⁻¹)) + 2 * δ + (6 / σ) * (k * err))
        + (k * (σ * M₁ + 2 * a ^ 2 * M₂) + k * (σ * M₁ + 8 * a ^ 2 * M₃)) := by
  have ha2 : 0 ≤ a ^ 2 := by positivity
  have h0 := h0_bound μ ν ha hσ hσa hA1 hA2 hD hDle b h hb hb1 hh hh1 hlip (hBb b hb hb1)
  have hcμ := clip_bound μ hσ (a := a) (fun x => 2 * a ^ 2 * x ^ 2)
    (fun x => by positivity)
    (fun x hx => by
      have h1 : 1 < a * x := by
        have := (div_lt_iff₀ ha).1 hx; linarith
      nlinarith)
    (fun i => (hμint i).const_mul _) hμ1
    (fun i => by
      have := hμ2 i
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left this (by positivity))
    b h hb hb1 hh hh1 hlip
  have hcν := clip_bound ν hσ (a := a) (fun x => 8 * a ^ 2 * Dr a x)
    (fun x => by have := Dr_nonneg a x; positivity)
    (fun x hx => Dr_ge_of_big ha hx)
    (fun i => by
      refine intB ν (((meas_D a i).const_mul _)) (K := 8) (fun p => ?_)
      have h1 := hDle (p.2 i)
      have h2 := Dr_nonneg a ((p.2 i : ℝ≥0) : ℝ)
      rw [abs_of_nonneg (by positivity)]
      have : 8 * a ^ 2 * Dr a ((p.2 i : ℝ≥0) : ℝ) ≤ 8 * a ^ 2 * (a ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have e : 8 * a ^ 2 * (a ^ 2)⁻¹ = 8 := by field_simp
      linarith)
    hν1
    (fun i => by
      have := hν3 i
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left this (by positivity))
    b h hb hb1 hh hh1 hlip
  set Iμ := ∫ p, b p.1 * h p.2 ∂μ
  set Iν := ∫ p, b p.1 * h p.2 ∂ν
  set Iμ0 := ∫ p, b p.1 * h (clipV σ a p.2) ∂μ
  set Iν0 := ∫ p, b p.1 * h (clipV σ a p.2) ∂ν
  have e1 := abs_le.1 hcμ
  have e2 := abs_le.1 hcν
  have e3 := abs_le.1 h0
  rw [abs_le]
  constructor <;> linarith

lemma sq_le_cube_sum {k : ℕ} (s : Fin k → ℝ≥0) (i : Fin k) :
    ((s i : ℝ≥0) : ℝ) ^ 2 ≤ 1 + ∑ j, ((s j : ℝ≥0) : ℝ) ^ 3 := by
  have h1 : ((s i : ℝ≥0) : ℝ) ^ 3 ≤ ∑ j, ((s j : ℝ≥0) : ℝ) ^ 3 :=
    Finset.single_le_sum (f := fun j => ((s j : ℝ≥0) : ℝ) ^ 3)
      (fun j _ => pow_nonneg (s j).coe_nonneg 3) (Finset.mem_univ i)
  have h0 := (s i).coe_nonneg
  set x : ℝ := ((s i : ℝ≥0) : ℝ)
  rcases le_total x 1 with h | h
  · nlinarith [pow_nonneg h0 3]
  · nlinarith [pow_nonneg h0 2, mul_nonneg h0 (sub_nonneg.2 h)]

lemma pi_sq_lint {k : ℕ} (π : Measure (Fin k → ℝ≥0)) {C₀ : ℝ} (i : Fin k)
    (h1π : ∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ) ^ 3)) ∂π ≤ ENNReal.ofReal C₀) :
    ∫⁻ s, ENNReal.ofReal (((s i : ℝ≥0) : ℝ) ^ 2) ∂π ≤ ENNReal.ofReal C₀ :=
  (lintegral_mono (fun s => ENNReal.ofReal_le_ofReal (sq_le_cube_sum s i))).trans h1π

lemma pi_real_le {k : ℕ} (π : Measure (Fin k → ℝ≥0)) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h1π : ∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ) ^ 3)) ∂π ≤ ENNReal.ofReal C₀) :
    π.real Set.univ ≤ C₀ := by
  have h1 : π Set.univ ≤ ENNReal.ofReal C₀ := by
    calc π Set.univ = ∫⁻ _s, 1 ∂π := by simp
      _ ≤ ∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ) ^ 3)) ∂π := by
          refine lintegral_mono (fun s => ?_)
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
              pow_nonneg (s i).coe_nonneg 3)])
      _ ≤ _ := h1π
  exact ENNReal.toReal_le_of_le_ofReal hC₀ h1

lemma pi_sq_int_le {k : ℕ} (π : Measure (Fin k → ℝ≥0)) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (i : Fin k)
    (h1π : ∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ) ^ 3)) ∂π ≤ ENNReal.ofReal C₀) :
    ∫ s, ((s i : ℝ≥0) : ℝ) ^ 2 ∂π ≤ C₀ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun s => sq_nonneg _))
    (by
      have : Measurable (fun s : Fin k → ℝ≥0 => ((s i : ℝ≥0) : ℝ) ^ 2) :=
        ((measurable_coe_nnreal_real.comp (measurable_pi_apply i))).pow_const 2
      exact this.aestronglyMeasurable)]
  exact ENNReal.toReal_le_of_le_ofReal hC₀ (pi_sq_lint π i h1π)

lemma mu_sq_facts {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {C₀ ε : ℝ} (hC₀ : 0 ≤ C₀)
    (hε1 : ε ≤ 1)
    (μ : Measure (Ω × (Fin k → ℝ≥0))) (π : Measure (Fin k → ℝ≥0)) (i : Fin k)
    (h1π : ∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ) ^ 3)) ∂π ≤ ENNReal.ofReal C₀)
    (h3 : (∫⁻ p, ENNReal.ofReal ((p.2 i : ℝ) ^ 2) ∂μ) ≤
          (∫⁻ s, ENNReal.ofReal ((s i : ℝ) ^ 2) ∂π) + ENNReal.ofReal (C₀ * ε)) :
    Integrable (fun p : Ω × (Fin k → ℝ≥0) => ((p.2 i : ℝ≥0) : ℝ) ^ 2) μ ∧
      ∫ p, ((p.2 i : ℝ≥0) : ℝ) ^ 2 ∂μ ≤ 2 * C₀ := by
  have hle : (∫⁻ p, ENNReal.ofReal ((p.2 i : ℝ) ^ 2) ∂μ) ≤ ENNReal.ofReal (2 * C₀) := by
    refine h3.trans ?_
    refine (add_le_add (pi_sq_lint π i h1π) (ENNReal.ofReal_le_ofReal
      (show C₀ * ε ≤ C₀ by nlinarith))).trans ?_
    rw [← ENNReal.ofReal_add hC₀ hC₀]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hm : Measurable (fun p : Ω × (Fin k → ℝ≥0) => ((p.2 i : ℝ≥0) : ℝ) ^ 2) :=
    (meas_proj i).pow_const 2
  constructor
  · have := integrable_toReal_of_lintegral_ne_top (μ := μ)
      (f := fun p : Ω × (Fin k → ℝ≥0) => ENNReal.ofReal (((p.2 i : ℝ≥0) : ℝ) ^ 2))
      (ENNReal.measurable_ofReal.comp hm).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
    refine this.congr (Filter.Eventually.of_forall (fun p => ?_))
    simp only
    rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun s => sq_nonneg _))
      hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hle

lemma mass_bounds {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {C₀ ε : ℝ} (hC₀ : 0 ≤ C₀)
    (hε1 : ε ≤ 1) (i : Fin k)
    (μ ν : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Measure (Fin k → ℝ≥0))
    (h1π : ∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ) ^ 3)) ∂π ≤ ENNReal.ofReal C₀)
    (h1 : |μ.real Set.univ - ν.real Set.univ| ≤ C₀ * ε)
    (h4 : ∀ i : Fin k, ∀ a' ∈ Set.Ioc (0 : ℝ) (1 / 4),
        ∀ a : ℝ, a = 0 ∨ a = a' ∨ a = 2 * a' →
        |(∫ p, Real.exp (-a * p.2 i) ∂ν) - (∫ s, Real.exp (-a * s i) ∂π)| ≤
          C₀ * ε / a' ^ 4) :
    ν.real Set.univ ≤ 257 * C₀ ∧ μ.real Set.univ ≤ 258 * C₀ := by
  have h := h4 i (1 / 4) ⟨by norm_num, by norm_num⟩ 0 (Or.inl rfl)
  simp only [neg_zero, zero_mul, Real.exp_zero, integral_const, smul_eq_mul, mul_one] at h
  have hπ := pi_real_le π hC₀ h1π
  have h' := (abs_le.1 h).2
  have h1' := (abs_le.1 h1).2
  have e : C₀ * ε / (1 / 4 : ℝ) ^ 4 = 256 * (C₀ * ε) := by ring
  rw [e] at h'
  have : C₀ * ε ≤ C₀ := by nlinarith
  constructor <;> nlinarith

/-- The error bound of the clipping argument. -/
noncomputable def Bd (k : ℕ) (C₀ C₂ ε a σ : ℝ) : ℝ :=
  (3 * (C₀ * ε) * (2 + (6 / σ) * (k * (a ^ 2)⁻¹)) + 2 * (C₀ * ε)
      + (6 / σ) * (k * (C₂ * (a + ε / a ^ 6))))
    + (k * (σ * (258 * C₀) + 2 * a ^ 2 * (2 * C₀))
      + k * (σ * (258 * C₀) + 8 * a ^ 2 * (C₀ + C₂ * (a + ε / a ^ 6))))

lemma Bd_small (k : ℕ) {C₀ C₂ t : ℝ} (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (ht : 0 < t) (ht1 : t ≤ 1) :
    Bd k C₀ C₂ (t ^ 16) (t ^ 2) t ≤ (8 * C₀ + 546 * k * C₀ + 28 * k * C₂) * t := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : Bd k C₀ C₂ (t ^ 16) (t ^ 2) t
      = (6 * C₀ + 2 * C₀) * t ^ 16 + (18 * C₀ * k) * t ^ 11 + (6 * k * C₂) * t
        + (6 * k * C₂) * t ^ 3 + (516 * k * C₀) * t + (12 * k * C₀) * t ^ 4
        + (8 * k * C₂) * t ^ 6 + (8 * k * C₂) * t ^ 8 := by
    unfold Bd
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
    ring
  have p : ∀ n : ℕ, n ≠ 0 → t ^ n ≤ t := fun n hn => pow_le_of_le_one ht.le ht1 hn
  have q : ∀ (c : ℝ) (n : ℕ), 0 ≤ c → n ≠ 0 → c * t ^ n ≤ c * t := fun c n hc hn =>
    mul_le_mul_of_nonneg_left (p n hn) hc
  rw [e]
  have := q (6 * C₀ + 2 * C₀) 16 (by positivity) (by norm_num)
  have := q (18 * C₀ * k) 11 (by positivity) (by norm_num)
  have := q (6 * k * C₂) 3 (by positivity) (by norm_num)
  have := q (12 * k * C₀) 4 (by positivity) (by norm_num)
  have := q (8 * k * C₂) 6 (by positivity) (by norm_num)
  have := q (8 * k * C₂) 8 (by positivity) (by norm_num)
  nlinarith

lemma Bd_big (k : ℕ) {C₀ C₂ ε : ℝ} (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hε1 : ε ≤ 1) :
    Bd k C₀ C₂ ε (1 / 4) (1 / 2) ≤ Bd k C₀ C₂ 1 (1 / 4) (1 / 2) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold Bd
  gcongr

end Auxiliary680

universe u_1

/-- Conditional form of `clock_monotone_measure_transfer`: the increasing lower bound and the
smoothed square comparison are hypotheses. The lower bound is used for the two parts of the
increasing-function step, applied to the clipped test and to the smoothed squares; the
comparison supplies the monotone smoothed square and its error bounds. -/
theorem clock_monotone_measure_transfer_of_inputs
    (h_increasing_lower_bound : ∀ (Ω : Type u_1) (_ : MeasurableSpace Ω) (k : ℕ)
      (μ ν : Measure (Ω × (Fin k → ℝ≥0))) (_ : IsFiniteMeasure μ) (_ : IsFiniteMeasure ν)
      (π : Measure (Fin k → ℝ≥0)) (C₀ ε : ℝ), 0 < ε → ε ≤ 1 →
      ∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ)) ^ 3) ∂π ≤ ENNReal.ofReal C₀ →
      |(μ Set.univ).toReal - (ν Set.univ).toReal| ≤ C₀ * ε →
      (∀ (b : Ω → ℝ) (hfun : (Fin k → ℝ≥0) → ℝ), Measurable b → (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) →
        Measurable hfun → Antitone hfun → (∀ s, 0 ≤ hfun s ∧ hfun s ≤ 1) →
        (∫ p, b p.1 * hfun p.2 ∂μ) - ∫ p, b p.1 * hfun p.2 ∂ν ≤ C₀ * ε) →
      (∀ b : Ω → ℝ, Measurable b → (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) →
        |(∫ p, b p.1 ∂μ) - ∫ p, b p.1 ∂ν| ≤ 2 * C₀ * ε) ∧
      (∀ (b : Ω → ℝ) (f : (Fin k → ℝ≥0) → ℝ) (M : ℝ), Measurable b →
        (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) → Measurable f → Monotone f → (∀ s, 0 ≤ f s ∧ f s ≤ M) →
        -(3 * C₀ * ε * M) ≤ (∫ p, b p.1 * f p.2 ∂μ) - ∫ p, b p.1 * f p.2 ∂ν))
    (h_clock_smoothed_square_measure_comparison : ∀ (k : ℕ) (C₀ : ℝ), 0 ≤ C₀ →
      ∃ C > (0 : ℝ), ∀ (Ω : Type u_1) [MeasurableSpace Ω],
      ∀ (μ ν : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ (π : Measure (Fin k → ℝ≥0)) (ε : ℝ), 0 < ε → ε ≤ 1 →
      (∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ) ^ 3)) ∂π) ≤ ENNReal.ofReal C₀ →
      |μ.real Set.univ - ν.real Set.univ| ≤ C₀ * ε →
      (∀ (b : Ω → ℝ) (h : (Fin k → ℝ≥0) → ℝ),
        Measurable b → Measurable h → Antitone h →
        (∀ x, b x ∈ Set.Icc 0 1) → (∀ s, h s ∈ Set.Icc 0 1) →
        (∫ p, b p.1 * h p.2 ∂μ) - (∫ p, b p.1 * h p.2 ∂ν) ≤ C₀ * ε) →
      (∀ i : Fin k,
        (∫⁻ p, ENNReal.ofReal ((p.2 i : ℝ) ^ 2) ∂μ) ≤
          (∫⁻ s, ENNReal.ofReal ((s i : ℝ) ^ 2) ∂π) + ENNReal.ofReal (C₀ * ε)) →
      (∀ i : Fin k, ∀ a' ∈ Set.Ioc (0 : ℝ) (1 / 4),
        ∀ a : ℝ, a = 0 ∨ a = a' ∨ a = 2 * a' →
        |(∫ p, Real.exp (-a * p.2 i) ∂ν) - (∫ s, Real.exp (-a * s i) ∂π)| ≤
          C₀ * ε / a' ^ 4) →
      ∀ a ∈ Set.Ioc (0 : ℝ) (1 / 4),
        let D (s : ℝ≥0) := (1 - Real.exp (-a * s)) ^ 2 / a ^ 2
        let err := C * (a + ε / a ^ 6)
        Monotone D ∧ (∀ s : ℝ≥0,
          (s : ℝ) ^ 2 * (1 - a * s) ≤ D s ∧ D s ≤ (s : ℝ) ^ 2 ∧ D s ≤ (a ^ 2)⁻¹) ∧
        ∀ i : Fin k,
          Integrable (fun s => (s i : ℝ) ^ 2) π ∧
          |(∫ p, D (p.2 i) ∂ν) - (∫ s, (s i : ℝ) ^ 2 ∂π)| ≤ err ∧
          ∀ b : Ω → ℝ, Measurable b → (∀ x, b x ∈ Set.Icc 0 1) →
            (∫ p, b p.1 * D (p.2 i) ∂μ) - (∫ p, b p.1 * D (p.2 i) ∂ν) ≤ err)
    (k : ℕ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C > (0 : ℝ), ∀ (Ω : Type u_1) [MeasurableSpace Ω],
      ∀ (μ ν : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ (π : Measure (Fin k → ℝ≥0)) (ε : ℝ), 0 < ε → ε ≤ 1 →
      (∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ) ^ 3)) ∂π) ≤ ENNReal.ofReal C₀ →
      |μ.real Set.univ - ν.real Set.univ| ≤ C₀ * ε →
      (∀ (b : Ω → ℝ) (h : (Fin k → ℝ≥0) → ℝ),
        Measurable b → Measurable h → Antitone h →
        (∀ x, b x ∈ Set.Icc 0 1) → (∀ s, h s ∈ Set.Icc 0 1) →
        (∫ p, b p.1 * h p.2 ∂μ) - (∫ p, b p.1 * h p.2 ∂ν) ≤ C₀ * ε) →
      (∀ i : Fin k,
        (∫⁻ p, ENNReal.ofReal ((p.2 i : ℝ) ^ 2) ∂μ) ≤
          (∫⁻ s, ENNReal.ofReal ((s i : ℝ) ^ 2) ∂π) + ENNReal.ofReal (C₀ * ε)) →
      (∀ i : Fin k, ∀ a' ∈ Set.Ioc (0 : ℝ) (1 / 4),
        ∀ a : ℝ, a = 0 ∨ a = a' ∨ a = 2 * a' →
        |(∫ p, Real.exp (-a * p.2 i) ∂ν) - (∫ s, Real.exp (-a * s i) ∂π)| ≤
          C₀ * ε / a' ^ 4) →
      ∀ (b : Ω → ℝ) (h : (Fin k → ℝ≥0) → ℝ),
        Measurable b → Measurable h →
        (∀ x, b x ∈ Set.Icc 0 1) → (∀ s, |h s| ≤ 1) →
        (∀ s t, |h s - h t| ≤ ∑ i, |(s i : ℝ) - t i|) →
        |(∫ p, b p.1 * h p.2 ∂μ) - (∫ p, b p.1 * h p.2 ∂ν)| ≤ C * ε ^ (1 / 16 : ℝ) := by
  obtain ⟨C₂, hC₂, hBC⟩ := h_clock_smoothed_square_measure_comparison k C₀ hC₀
  have hBd1 : 0 ≤ Auxiliary680.Bd k C₀ C₂ 1 (1 / 4) (1 / 2) := by
    unfold Auxiliary680.Bd; have := hC₂.le; positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨(8 * C₀ + 546 * k * C₀ + 28 * k * C₂) + 2 * Auxiliary680.Bd k C₀ C₂ 1 (1 / 4) (1 / 2) + 1,
    by have := hC₂.le; positivity, ?_⟩
  intro Ω inst μ ν i1 i2 π ε hε hε1 h1π h1 h2 h3 h4 b h hb hh hb1 hh1 hlip
  obtain ⟨hA1, hA2⟩ := h_increasing_lower_bound Ω inst k μ ν i1 i2 π C₀ ε hε hε1 h1π h1
    (fun b f hb hb1 hf hanti hf1 => h2 b f hb hf hanti hb1 hf1)
  have hA1' : ∀ b : Ω → ℝ, Measurable b → (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) →
      |(∫ p, b p.1 ∂μ) - ∫ p, b p.1 ∂ν| ≤ 2 * (C₀ * ε) := by
    intro b hb hb1; have := hA1 b hb hb1; linarith
  have hA2' : ∀ (b : Ω → ℝ) (f : (Fin k → ℝ≥0) → ℝ) (M : ℝ), Measurable b →
      (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) → Measurable f → Monotone f → (∀ s, 0 ≤ f s ∧ f s ≤ M) →
      -(3 * (C₀ * ε) * M) ≤ (∫ p, b p.1 * f p.2 ∂μ) - ∫ p, b p.1 * f p.2 ∂ν := by
    intro b f M hb hb1 hf hm hfb; have := hA2 b f M hb hb1 hf hm hfb; linarith
  have main : ∀ a ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ σ : ℝ, 0 < σ → σ ≤ 1 / a →
      |(∫ p, b p.1 * h p.2 ∂μ) - (∫ p, b p.1 * h p.2 ∂ν)| ≤ Auxiliary680.Bd k C₀ C₂ ε a σ := by
    intro a ha σ hσ hσa
    have hBa := hBC Ω μ ν π ε hε hε1 h1π h1 h2 h3 h4 a ha
    dsimp only at hBa
    obtain ⟨hmono, hbd, hi⟩ := hBa
    have hD : ∀ p q : ℝ, 0 ≤ p → p ≤ q → Auxiliary680.Dr a p ≤ Auxiliary680.Dr a q := fun p q hp hpq =>
      hmono (show (⟨p, hp⟩ : ℝ≥0) ≤ ⟨q, hp.trans hpq⟩ from hpq)
    have hDle : ∀ s : ℝ≥0, Auxiliary680.Dr a (s : ℝ) ≤ (a ^ 2)⁻¹ := fun s => (hbd s).2.2
    have hBb : ∀ (b : Ω → ℝ), Measurable b → (∀ x, b x ∈ Set.Icc (0 : ℝ) 1) →
        ∀ i : Fin k, (∫ p, b p.1 * Auxiliary680.Dr a ((p.2 i : ℝ≥0) : ℝ) ∂μ)
          - (∫ p, b p.1 * Auxiliary680.Dr a ((p.2 i : ℝ≥0) : ℝ) ∂ν) ≤ C₂ * (a + ε / a ^ 6) :=
      fun b hb hb1 i => (hi i).2.2 b hb hb1
    have hν3 : ∀ i : Fin k, ∫ p, Auxiliary680.Dr a ((p.2 i : ℝ≥0) : ℝ) ∂ν
        ≤ C₀ + C₂ * (a + ε / a ^ 6) := by
      intro i
      have h5 := (abs_le.1 (hi i).2.1).2
      have h6 := Auxiliary680.pi_sq_int_le π hC₀ i h1π
      have h7 : (∫ p, Auxiliary680.Dr a ((p.2 i : ℝ≥0) : ℝ) ∂ν)
          - ∫ s, ((s i : ℝ≥0) : ℝ) ^ 2 ∂π ≤ C₂ * (a + ε / a ^ 6) := h5
      linarith
    have hm := fun i => Auxiliary680.mass_bounds (k := k) hC₀ hε1 i μ ν π h1π h1 h4
    have hμ := fun i => Auxiliary680.mu_sq_facts hC₀ hε1 μ π i h1π (h3 i)
    have := Auxiliary680.core μ ν ha.1 hσ hσa hA1' hA2' hD hDle hBb hν3
      (fun i => (hm i).2) (fun i => (hm i).1.trans (by linarith)) (fun i => (hμ i).1) (fun i => (hμ i).2)
      b h hb hb1 hh hh1 hlip
    unfold Auxiliary680.Bd
    exact this
  have ht0 : 0 < ε ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hε _
  have ht1 : ε ^ (1 / 16 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε1 (by norm_num)
  have hteq : (ε ^ (1 / 16 : ℝ)) ^ 16 = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
  generalize ε ^ (1 / 16 : ℝ) = t at ht0 ht1 hteq ⊢
  rcases le_or_gt t (1 / 2) with htc | htc
  · have hk1 := main (t ^ 2) ⟨by positivity, by nlinarith⟩ t ht0
      (by rw [le_div_iff₀ (by positivity)]; nlinarith [pow_pos ht0 3])
    rw [← hteq] at hk1
    have := Auxiliary680.Bd_small k hC₀ hC₂.le ht0 ht1
    have h8 : 0 ≤ (8 * C₀ + 546 * k * C₀ + 28 * k * C₂) * t := by
      have := hC₂.le; positivity
    nlinarith
  · have hk1 := main (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 2) (by norm_num) (by norm_num)
    have := Auxiliary680.Bd_big k hC₀ hC₂.le hε1
    have h8 : 0 ≤ (8 * C₀ + 546 * k * C₀ + 28 * k * C₂) * t := by
      have := hC₂.le; positivity
    nlinarith

end Z6
