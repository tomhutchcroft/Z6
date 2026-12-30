module

public import Mathlib
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
import Z6.Foundations.Brackets

/-!
# Volume-biased moments tend to the odd double factorial

Orders zero and one are exact identities; for `j ≥ 2` the marked transform at zero frequency is
the volume-biased moment, and the pendant-induction tree limit evaluates to the tree count.
-/

public section

open MeasureTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Nat ComplexConjugate

namespace Z6
namespace Auxiliary785

private theorem chiReal_coe' (L : ℕ) (β : ℝ≥0) :
    chiReal L (β : ℝ) = (susceptibility L β).toReal := by
  simp [chiReal]

private theorem chi_pos {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < chiReal L (β : ℝ) :=
  chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])

private theorem zeta_pos {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < zetaReal L (β : ℝ) :=
  zero_lt_one.trans_le (one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal]))

private theorem fourierMark_zero_finset (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) :
    fourierMark 0 (A : Set (Fin 6 → ℤ)) = 1 := by
  unfold fourierMark
  have h1 : ∀ x : (Fin 6 → ℤ), mFourier x (0 : UnitAddTorus (Fin 6)) = 1 := by
    intro x
    simp [mFourier]
  simp only [h1]
  rw [Set.encard_coe_eq_coe_finsetCard]
  have : ∑' x : (A : Set (Fin 6 → ℤ)), (1 : ℂ) = (A.card : ℂ) := by
    rw [tsum_fintype]
    simp
  rw [this]
  have hc : (A.card : ℂ) ≠ 0 := by
    exact_mod_cast hA.card_pos.ne'
  simp [hc]

/-- The real integrand of the `j`-th volume-biased moment. -/
private noncomputable def momentFun (L : ℕ) (β : ℝ≥0) (j : ℕ) (ω : Bond → Bool) : ℝ :=
  ((cluster ω 0).encard : ℝ≥0∞).toReal * normalizedVolume L β (cluster ω 0) ^ j

private theorem measurable_momentFun (L : ℕ) (β : ℝ≥0) (j : ℕ) :
    Measurable (momentFun L β j) := by
  have h : Measurable fun ω : Bond → Bool => (((cluster ω 0).encard : ℝ≥0∞)).toReal :=
    measurable_encard_cluster.ennreal_toReal
  unfold momentFun normalizedVolume
  exact h.mul ((h.div_const _).pow_const j)

/-- At zero frequency the transform is the real moment integral over `χ`. -/
private theorem transform_zero {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (hh : ∑ i : Fin (n + 2), (fun _ => (0 : UnitAddTorus (Fin 6))) i = 0) :
    markedTransform L β (fun _ => 0) hh =
      (((∫ ω, momentFun L β n ω ∂percolationMeasure L β) / chiReal L (β : ℝ) : ℝ) : ℂ) := by
  unfold markedTransform volumeBiasedComplex
  have hae : (fun ω : Bond → Bool => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      finLift (markedClusterTest L β (fun i : Fin (n + 1) => (fun _ => (0 : UnitAddTorus (Fin 6))) i.succ)
        Finset.univ Finset.univ_nonempty) (cluster ω 0)) =ᵐ[percolationMeasure L β]
      fun ω => ((momentFun L β n ω : ℝ) : ℂ) := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have hfin : (cluster ω 0).Finite := Set.encard_ne_top_iff.1 (by intro h; apply hω; simp [h])
    have hne : hfin.toFinset.Nonempty := by
      have h1 := one_le_encard_cluster ω
      have h2 : 0 < (cluster ω 0).encard := by
        have : (0 : ℝ≥0∞) < ((cluster ω 0).encard : ℝ≥0∞) := zero_lt_one.trans_le h1
        exact_mod_cast this
      obtain ⟨x, hx⟩ := Set.encard_pos.1 h2
      exact ⟨x, by simpa using hx⟩
    have e1 : finLift (markedClusterTest L β (fun i : Fin (n + 1) => (fun _ => (0 : UnitAddTorus (Fin 6))) i.succ)
        Finset.univ Finset.univ_nonempty) (cluster ω 0) =
        (normalizedVolume L β (cluster ω 0) : ℂ) ^ n := by
      have hc : cluster ω 0 = ((hfin.toFinset : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) := by
        simp
      rw [hc, finLift_coe]
      unfold markedClusterTest
      rw [← hc]
      have hf : fourierMark 0 (cluster ω 0) = 1 := by
        rw [hc]; exact fourierMark_zero_finset _ hne
      beta_reduce
      simp [hf]
    rw [e1]
    unfold momentFun
    push_cast
    rfl
  rw [integral_congr_ae hae, integral_complex_ofReal]
  push_cast
  rfl

private theorem normalizedVolume_nonneg {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Set (Fin 6 → ℤ)) :
    0 ≤ normalizedVolume L β A :=
  div_nonneg ENNReal.toReal_nonneg (zeta_pos hβ).le

private theorem lintegral_moment_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) :
    (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
        ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) ^ n ∂percolationMeasure L β) =
      ∫⁻ ω, ENNReal.ofReal (momentFun L β n ω) ∂percolationMeasure L β := by
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
  beta_reduce
  unfold momentFun
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_pow (normalizedVolume_nonneg hβ _),
    ENNReal.ofReal_toReal h]

private theorem moment_dichotomy {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) :
    (volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) < ⊤ →
      (volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n)).toReal =
        (∫ ω, momentFun L β n ω ∂percolationMeasure L β) / chiReal L (β : ℝ)) ∧
    (¬ volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) < ⊤ →
      ∫ ω, momentFun L β n ω ∂percolationMeasure L β = 0) := by
  have hmeas := measurable_momentFun L β n
  have hnn : 0 ≤ᵐ[percolationMeasure L β] momentFun L β n :=
    Filter.Eventually.of_forall fun ω => mul_nonneg ENNReal.toReal_nonneg
      (pow_nonneg (normalizedVolume_nonneg hβ _) _)
  have hsus : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hdiv : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) =
      (∫⁻ ω, ENNReal.ofReal (momentFun L β n ω) ∂percolationMeasure L β) /
        susceptibility L β := by
    unfold volumeBiased
    rw [lintegral_moment_eq hβ n]
  rw [hdiv]
  have hiff : (∫⁻ ω, ENNReal.ofReal (momentFun L β n ω) ∂percolationMeasure L β) ≠ ⊤ ↔
      Integrable (momentFun L β n) (percolationMeasure L β) :=
    lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnn
  constructor
  · intro hlt
    have hI : (∫⁻ ω, ENNReal.ofReal (momentFun L β n ω) ∂percolationMeasure L β) ≠ ⊤ := by
      intro h
      rw [h] at hlt
      exact (ENNReal.top_div_of_ne_top hsus ▸ hlt).ne rfl
    have hint := hiff.1 hI
    rw [ENNReal.toReal_div, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), ← chiReal_coe']
  · intro hnlt
    have hI : (∫⁻ ω, ENNReal.ofReal (momentFun L β n ω) ∂percolationMeasure L β) = ⊤ := by
      by_contra h
      apply hnlt
      exact ENNReal.div_lt_top h (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    exact integral_undef fun hint => (hiff.2 hint) hI

private theorem moment_zero {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 0) = 1 := by
  unfold volumeBiased
  simp only [pow_zero, mul_one]
  exact ENNReal.div_self (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    (susceptibility_lt_top hβ).ne

private theorem moment_one {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 1) < ⊤ ∧
    (volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 1)).toReal = 1 := by
  have hζ := zeta_pos hβ
  have hχ := chi_pos hβ
  have hae : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
        ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) ^ 1 ∂percolationMeasure L β) =
      volumeSecondMoment L β * ENNReal.ofReal (zetaReal L (β : ℝ))⁻¹ := by
    unfold volumeSecondMoment
    rw [← lintegral_mul_const _ (measurable_encard_cluster.pow_const 2)]
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
    beta_reduce
    unfold normalizedVolume
    rw [div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h,
      pow_one]
    ring
  have hm2 : volumeSecondMoment L β < ⊤ := by
    rw [← volumeMoment_two]; exact volumeMoment_lt_top hβ 2
  have hM : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 1) =
      (volumeSecondMoment L β * ENNReal.ofReal (zetaReal L (β : ℝ))⁻¹) /
        susceptibility L β := by
    unfold volumeBiased
    rw [hae]
  have hsus : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hsus0 : susceptibility L β ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  rw [hM]
  refine ⟨ENNReal.div_lt_top (ENNReal.mul_ne_top hm2.ne ENNReal.ofReal_ne_top) hsus0, ?_⟩
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hζ.le),
    volumeSecondMoment_toReal_eq hβ, ← chiReal_coe']
  field_simp

private theorem transform_congr {L : ℕ} {β : ℝ≥0} {n : ℕ}
    (h h' : Fin (n + 2) → UnitAddTorus (Fin 6)) (e : h = h') (hh : ∑ i, h i = 0)
    (hh' : ∑ i, h' i = 0) : markedTransform L β h hh = markedTransform L β h' hh' := by
  subst e; rfl

private theorem card_trees (j : ℕ) : (trivalentTrees j).card = (2 * j - 1)‼ := by
  unfold trivalentTrees
  rw [card_binaryHierarchies (by omega)]
  congr 1

private theorem tree_sum_zero (j : ℕ) :
    (∑ T : ↥(trivalentTrees j), ∏ A : ↥T.1,
      profilePsi (trivalentEdgeFrequency (0 : Fin (j + 2) → EuclideanSpace ℝ (Fin 6)) T A) : ℝ)
      = ((2 * j - 1)‼ : ℝ) := by
  have : ∀ (T : ↥(trivalentTrees j)) (A : ↥T.1),
      profilePsi (trivalentEdgeFrequency (0 : Fin (j + 2) → EuclideanSpace ℝ (Fin 6)) T A) = 1 := by
    intro T A
    simp [trivalentEdgeFrequency, profilePsi]
  simp only [this, Finset.prod_const_one, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    card_trees, nsmul_eq_mul, mul_one]

end Auxiliary785

theorem volume_biased_moments_tend_to_odd_double_factorial_of_inputs
    (h_marked_transform_tree_limit_by_pendant_induction :
    (∀ n : ℕ, 2 ≤ n → ∀ (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6))
        (T : ↥(trivalentTrees n)),
      let E := T.1.attach.filter fun A => 2 ≤ A.1.card ∧ A.1 ≠ univ
      let m := n - 1
      let p := fun (r : ℝ) (A : ↥T.1) =>
        profilePsi (Real.sqrt r • trivalentEdgeFrequency w T A)
      let f := fun (r : ℝ) => r ^ (m - 1) * (∏ A ∈ E, p r A) * (∑ A ∈ E, p r A)
      E.card = m ∧
      (∀ r > (0 : ℝ), HasDerivAt (fun r => r ^ m * ∏ A ∈ E, p r A) (f r) r) ∧
      IntervalIntegrable f volume 0 1 ∧ (∫ r in (0 : ℝ)..1, f r) = ∏ A ∈ E, p 1 A) ∧
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, 2 ≤ n → ∀ R ≥ (0 : ℝ),
      (∃ C > (0 : ℝ), ∀ H ≥ (0 : ℝ), ∃ t₀ : ℝ,
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L βt →
          ∃ βs : ℝ≥0, βs ≤ βt ∧ flowTime L βs = flowTime L βt - H ∧
            ∀ (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
              (∀ i, ‖w i‖ ≤ R) →
              let h := fun i => F19.rescaledTorusFrequency (corrLength L βt) (w i)
              ∃ hh : ∑ i, h i = 0,
                let ψ := fun (b : ℝ) i => F22.psiAtFrequency L b.toNNReal (h i)
                let a := fun b : ℝ =>
                  ((n : ℝ) - 1 + (n : ℝ) * vRate L b - uRate L b * ∑ i, (1 - ψ b i)) *
                    (flowG L b * chiReal L b)
                let Y := markedTransform L βs h hh / ((∏ i, ψ βs i : ℝ) : ℂ)
                IntervalIntegrable a volume (βs : ℝ) (βt : ℝ) ∧
                ‖Real.exp (-(∫ b in (βs : ℝ)..(βt : ℝ), a b)) • Y‖ ≤
                  C * Real.exp (-((n : ℝ) - 1) * H)) ∧
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β →
          ∀ (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
          (∀ i, ‖w i‖ ≤ R) →
          let h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
          ∃ hh : ∑ i, h i = 0,
            0 < corrLength L β ∧
            ‖markedTransform L β h hh -
              ((∑ T : ↥(trivalentTrees n), ∏ A : ↥T.1,
                profilePsi (trivalentEdgeFrequency w T A) : ℝ) : ℂ)‖ < ε)
    :
    (∀ j : ℕ, (trivalentTrees j).card = (2 * j - 1)‼) ∧
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ j : ℕ, ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0,
      (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
        let M := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ j)
        M < ⊤ ∧ |M.toReal - ((2 * j - 1)‼ : ℝ)| < ε := by
  obtain ⟨L₀, hL⟩ := h_marked_transform_tree_limit_by_pendant_induction.2
  refine ⟨Auxiliary785.card_trees, L₀, fun L hL' j ε hε => ?_⟩
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · refine ⟨0, fun β hβ _ => ?_⟩
      simp only [Auxiliary785.moment_zero hβ]
      simp [hε]
    · refine ⟨0, fun β hβ _ => ?_⟩
      obtain ⟨h1, h2⟩ := Auxiliary785.moment_one hβ
      refine ⟨h1, ?_⟩
      rw [h2]
      simp [hε]
  · have hc : (1 : ℝ) ≤ ((2 * j - 1)‼ : ℝ) := by
      exact_mod_cast Nat.doubleFactorial_pos _
    obtain ⟨-, hlim⟩ := hL L hL' j hj 0 le_rfl
    obtain ⟨t₀, ht⟩ := hlim (min ε (1 / 2)) (lt_min hε (by norm_num))
    refine ⟨t₀, fun β hβ hβt => ?_⟩
    obtain ⟨hh, -, hlt⟩ := ht β hβ hβt 0 (by simp) (by simp)
    have h0 : (fun i => F19.rescaledTorusFrequency (corrLength L β)
        ((0 : Fin (j + 2) → EuclideanSpace ℝ (Fin 6)) i)) = fun _ => (0 : UnitAddTorus (Fin 6)) := by
      funext i
      funext k
      simp [F19.rescaledTorusFrequency]
    rw [Auxiliary785.transform_congr _ (fun _ => (0 : UnitAddTorus (Fin 6))) h0 hh (by simp),
      Auxiliary785.transform_zero hβ, Auxiliary785.tree_sum_zero, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hlt
    obtain ⟨hd1, hd2⟩ := Auxiliary785.moment_dichotomy hβ j
    by_cases hM : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ j) < ⊤
    · refine ⟨hM, ?_⟩
      rw [hd1 hM]
      exact lt_of_lt_of_le hlt (min_le_left _ _)
    · exfalso
      rw [hd2 hM, zero_div, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at hlt
      have := lt_of_lt_of_le hlt (min_le_right _ _)
      linarith

end Z6
