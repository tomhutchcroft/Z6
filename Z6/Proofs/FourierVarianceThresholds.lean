module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Foundations.Brackets
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Fourier variance thresholds

ana:thresholds
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary265

section L2

variable {L : ℕ} {β : ℝ≥0}

/-- The squared norm `Ê |f|²` of a cluster function. -/
noncomputable def nsq (L : ℕ) (β : ℝ≥0) (f : Set (Fin 6 → ℤ) → ℂ) : ℝ≥0∞ :=
  volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2)

theorem aemeasurable_real_comp_cluster (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G : Set (Fin 6 → ℤ) → ℝ) :
    AEMeasurable (fun ω => G (cluster ω 0)) (percolationMeasure L β) := by
  have h1 := (aemeasurable_comp_cluster' hβ (fun K => ENNReal.ofReal (G K))).ennreal_toReal
  have h2 := (aemeasurable_comp_cluster' hβ (fun K => ENNReal.ofReal (-G K))).ennreal_toReal
  refine (h1.sub h2).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [ENNReal.toReal_ofReal', Pi.sub_apply]
  rcases le_total 0 (G (cluster ω 0)) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem aestronglyMeasurable_comp_cluster (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set (Fin 6 → ℤ) → ℂ) :
    AEStronglyMeasurable (fun ω => F (cluster ω 0)) (percolationMeasure L β) := by
  have h1 := Complex.measurable_ofReal.comp_aemeasurable
    (aemeasurable_real_comp_cluster hβ (fun K => (F K).re))
  have h2 := Complex.measurable_ofReal.comp_aemeasurable
    (aemeasurable_real_comp_cluster hβ (fun K => (F K).im))
  refine (h1.add (h2.mul_const Complex.I)).aestronglyMeasurable.congr
    (Filter.Eventually.of_forall fun ω => ?_)
  simp [Complex.re_add_im]

theorem susceptibility_ne_zero' (L : ℕ) (β : ℝ≥0) : susceptibility L β ≠ 0 :=
  (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'

theorem lintegral_eq_nsq_mul (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0) ∂percolationMeasure L β =
      volumeBiased L β F * susceptibility L β := by
  rw [volumeBiased, ENNReal.div_mul_cancel (susceptibility_ne_zero' L β)
    (susceptibility_lt_top hβ).ne]

/-- Cauchy-Schwarz for the weighted lintegral. -/
theorem lintegral_cs (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * (f (cluster ω 0) * g (cluster ω 0))
        ∂percolationMeasure L β ≤
      (volumeBiased L β (fun K => f K ^ 2)) ^ (1 / 2 : ℝ) *
        (volumeBiased L β (fun K => g K ^ 2)) ^ (1 / 2 : ℝ) * susceptibility L β := by
  set c : (Bond → Bool) → ℝ≥0∞ := fun ω => ((cluster ω 0).encard : ℝ≥0∞) with hc
  have hcm : AEMeasurable c (percolationMeasure L β) := measurable_encard_cluster.aemeasurable
  have hF : AEMeasurable (fun ω => c ω ^ (1 / 2 : ℝ) * f (cluster ω 0))
      (percolationMeasure L β) :=
    (hcm.pow_const _).mul (aemeasurable_comp_cluster' hβ f)
  have hG : AEMeasurable (fun ω => c ω ^ (1 / 2 : ℝ) * g (cluster ω 0))
      (percolationMeasure L β) :=
    (hcm.pow_const _).mul (aemeasurable_comp_cluster' hβ g)
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (percolationMeasure L β)
    (Real.HolderConjugate.two_two) hF hG
  have hsq : ∀ h : Set (Fin 6 → ℤ) → ℝ≥0∞, ∀ ω,
      (c ω ^ (1 / 2 : ℝ) * h (cluster ω 0)) ^ (2 : ℝ) = c ω * h (cluster ω 0) ^ 2 := by
    intro h ω
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have hmul : ∀ ω, (c ω ^ (1 / 2 : ℝ) * f (cluster ω 0)) * (c ω ^ (1 / 2 : ℝ) * g (cluster ω 0)) =
      c ω * (f (cluster ω 0) * g (cluster ω 0)) := by
    intro ω
    have : c ω = c ω ^ (1 / 2 : ℝ) * c ω ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    conv_rhs => rw [this]
    ring
  simp only [Pi.mul_apply, hmul, hsq] at key
  have e1 : ∫⁻ ω, c ω * f (cluster ω 0) ^ 2 ∂percolationMeasure L β =
      volumeBiased L β (fun K => f K ^ 2) * susceptibility L β :=
    lintegral_eq_nsq_mul hβ (fun K => f K ^ 2)
  have e2 : ∫⁻ ω, c ω * g (cluster ω 0) ^ 2 ∂percolationMeasure L β =
      volumeBiased L β (fun K => g K ^ 2) * susceptibility L β :=
    lintegral_eq_nsq_mul hβ (fun K => g K ^ 2)
  rw [e1, e2] at key
  refine key.trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have hs : susceptibility L β ^ (1 / 2 : ℝ) * susceptibility L β ^ (1 / 2 : ℝ) =
      susceptibility L β := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  refine le_of_eq ?_
  calc _ = (volumeBiased L β fun K => f K ^ 2) ^ (1 / 2 : ℝ) *
        (volumeBiased L β fun K => g K ^ 2) ^ (1 / 2 : ℝ) *
        (susceptibility L β ^ (1 / 2 : ℝ) * susceptibility L β ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [hs]

theorem enorm_weight_mul_le (c : ℝ≥0∞) (a b : ℂ) :
    ‖((c.toReal : ℝ) : ℂ) * (conj a * b)‖ₑ ≤ c * (‖a‖ₑ * ‖b‖ₑ) := by
  rw [eNorm_mul, eNorm_mul, show ‖((c.toReal : ℝ) : ℂ)‖ₑ = ‖c.toReal‖ₑ by simp [eNorm], RCLike.eNorm_conj]
  refine mul_le_mul_left ?_ _
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

theorem lintegral_enorm_inner_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : Set (Fin 6 → ℤ) → ℂ) :
    ∫⁻ ω, ‖((((cluster ω 0).encard : ℝ≥0∞).toReal : ℝ) : ℂ) *
        (conj (f (cluster ω 0)) * g (cluster ω 0))‖ₑ ∂percolationMeasure L β ≤
      (nsq L β f) ^ (1 / 2 : ℝ) * (nsq L β g) ^ (1 / 2 : ℝ) * susceptibility L β := by
  refine le_trans (lintegral_mono fun ω => enorm_weight_mul_le _ _ _) ?_
  exact lintegral_cs hβ (fun K => ‖f K‖ₑ) (fun K => ‖g K‖ₑ)

theorem integrable_inner (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {f g : Set (Fin 6 → ℤ) → ℂ} (hf : nsq L β f ≠ ⊤) (hg : nsq L β g ≠ ⊤) :
    Integrable (fun ω => ((((cluster ω 0).encard : ℝ≥0∞).toReal : ℝ) : ℂ) *
        (conj (f (cluster ω 0)) * g (cluster ω 0))) (percolationMeasure L β) := by
  refine ⟨aestronglyMeasurable_comp_cluster hβ
    (fun K => ((((K.encard : ℝ≥0∞).toReal : ℝ) : ℂ) * (conj (f K) * g K))), ?_⟩
  refine lt_of_le_of_lt (lintegral_enorm_inner_le hβ f g) ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hg)) (susceptibility_lt_top hβ)

theorem norm_inner_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {f g : Set (Fin 6 → ℤ) → ℂ} (hf : nsq L β f ≠ ⊤) (hg : nsq L β g ≠ ⊤) :
    ‖clusterInner L β f g‖ ≤
      ((nsq L β f).toReal) ^ (1 / 2 : ℝ) * ((nsq L β g).toReal) ^ (1 / 2 : ℝ) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hint := integrable_inner hβ hf hg
  have h1 : ‖clusterInner L β f g‖ = ‖∫ ω, ((((cluster ω 0).encard : ℝ≥0∞).toReal : ℝ) : ℂ) *
        (conj (f (cluster ω 0)) * g (cluster ω 0)) ∂percolationMeasure L β‖ / chiReal L β := by
    rw [clusterInner, volumeBiasedComplex, norm_div, Complex.norm_real, Real.norm_of_nonneg hχ.le]
  rw [h1, div_le_iff₀ hχ]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hg)) (susceptibility_lt_top hβ).ne)
    (lintegral_enorm_inner_le hβ f g)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← chiReal_coe] at h2
  exact h2

theorem inner_add_right (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {f g h : Set (Fin 6 → ℤ) → ℂ} (hf : nsq L β f ≠ ⊤) (hg : nsq L β g ≠ ⊤)
    (hh : nsq L β h ≠ ⊤) :
    clusterInner L β f (fun K => g K + h K) = clusterInner L β f g + clusterInner L β f h := by
  simp only [clusterInner, volumeBiasedComplex]
  rw [← add_div, ← integral_add (integrable_inner hβ hf hg) (integrable_inner hβ hf hh)]
  congr 2
  funext ω
  ring

theorem inner_const_mul_right (c : ℂ) (f g : Set (Fin 6 → ℤ) → ℂ) :
    clusterInner L β f (fun K => c * g K) = c * clusterInner L β f g := by
  simp only [clusterInner, volumeBiasedComplex]
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 2
  funext ω
  ring

theorem inner_const_mul_left (c : ℂ) (f g : Set (Fin 6 → ℤ) → ℂ) :
    clusterInner L β (fun K => c * f K) g = conj c * clusterInner L β f g := by
  simp only [clusterInner, volumeBiasedComplex]
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 2
  funext ω
  simp only [map_mul]
  ring

theorem nsq_const_mul (hβ : (β : ℝ≥0∞) < criticalIntensity L) (c : ℂ)
    (f : Set (Fin 6 → ℤ) → ℂ) :
    nsq L β (fun K => c * f K) = (‖c‖₊ : ℝ≥0∞) ^ 2 * nsq L β f := by
  unfold nsq
  rw [← volumeBiased_const_mul hβ]
  congr 1
  funext K
  rw [nnNorm_mul, ENNReal.coe_mul, mul_pow]

theorem volumeBiased_mono' {F G : Set (Fin 6 → ℤ) → ℝ≥0∞} (h : ∀ A, F A ≤ G A) :
    volumeBiased L β F ≤ volumeBiased L β G := by
  unfold volumeBiased
  exact ENNReal.div_le_div_right (lintegral_mono fun ω => by gcongr; exact h _) _

theorem volumeBiased_add' (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun A => F A + G A) = volumeBiased L β F + volumeBiased L β G := by
  rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ,
    ← ENNReal.add_div, ← tsum_add]
  congr 1
  exact tsum_congr fun _ => by ring

theorem nsq_add_le (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f g : Set (Fin 6 → ℤ) → ℂ) :
    nsq L β (fun K => f K + g K) ≤ 2 * nsq L β f + 2 * nsq L β g := by
  have hpt : ∀ K, (‖f K + g K‖₊ : ℝ≥0∞) ^ 2 ≤
      2 * (‖f K‖₊ : ℝ≥0∞) ^ 2 + 2 * (‖g K‖₊ : ℝ≥0∞) ^ 2 := by
    intro K
    have h : ‖f K + g K‖₊ ^ 2 ≤ 2 * ‖f K‖₊ ^ 2 + 2 * ‖g K‖₊ ^ 2 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [mul_self_le_mul_self (norm_nonneg _) (norm_add_le (f K) (g K)),
        sq_nonneg (‖f K‖ - ‖g K‖)]
    exact_mod_cast h
  calc nsq L β (fun K => f K + g K)
      ≤ volumeBiased L β (fun K => 2 * (‖f K‖₊ : ℝ≥0∞) ^ 2 + 2 * (‖g K‖₊ : ℝ≥0∞) ^ 2) :=
        volumeBiased_mono' hpt
    _ = _ := by
      rw [volumeBiased_add' hβ, volumeBiased_const_mul hβ, volumeBiased_const_mul hβ]
      rfl

end L2

section Mark

variable {L : ℕ} {β : ℝ≥0}

theorem norm_fourierMark_le (θ : UnitAddTorus (Fin 6)) (B : Set (Fin 6 → ℤ)) :
    ‖fourierMark θ B‖ ≤ 1 := by
  by_cases h : B.Finite
  · classical
    obtain ⟨s, rfl⟩ := h.exists_finset_coe
    simp only [fourierMark, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, Finset.tsum_subtype' s (fun x => mFourier x θ), norm_mul, norm_inv,
      Complex.norm_real, Real.norm_natCast]
    calc
      _ ≤ (s.card : ℝ)⁻¹ * ∑ x ∈ s, (1 : ℝ) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => Auxiliary23.norm_mFourier_apply_le θ x)
      _ ≤ 1 := by
        by_cases hs : s.card = 0 <;> simp [hs]
  · simp [fourierMark, Set.Infinite.encard_eq h]

theorem isCovariant_fourierMark (θ : UnitAddTorus (Fin 6)) : IsCovariant θ (fourierMark θ) := by
  classical
  intro A hA x
  obtain ⟨s, rfl⟩ := hA.exists_finset_coe
  have hs : x +ᵥ (↑s : Set (Fin 6 → ℤ)) = ↑(x +ᵥ s) := by
    ext y; simp [Set.mem_vadd_set]
  rw [hs]
  simp only [fourierMark, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, Finset.tsum_subtype' s (fun x => mFourier x θ),
    Finset.tsum_subtype' (x +ᵥ s) (fun x => mFourier x θ), Finset.card_vadd_finset]
  rw [Finset.vadd_finset_def, Finset.sum_image (fun a _ b _ h => by simpa using h)]
  simp only [vadd_eq_add, mFourier_add, ← Finset.mul_sum]
  ring

theorem volumeBiasedComplex_const_mul (c : ℂ) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → ℂ) :
    volumeBiasedComplex L β (fun ω A => c * F ω A) = c * volumeBiasedComplex L β F := by
  simp only [volumeBiasedComplex]
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 2
  funext ω
  ring

theorem markedBlock_const_mul (c : ℂ) (f : ContactMultiplier) (g : Set (Fin 6 → ℤ) → ℂ) :
    markedBlock L β f (fun K => c * g K) = fun K => c * markedBlock L β f g K := by
  funext K
  simp only [markedBlock]
  by_cases hK : K.Finite
  · simp only [finLift, hK, ↓reduceDIte]
    rw [← volumeBiasedComplex_const_mul]
    congr 1
    funext ω C
    simp only [finLift]
    split_ifs with hC
    · rw [← mul_div_assoc, ← tsum_mul_left]
      congr 2
      funext z
      ring
    · simp
  · simp [finLift, hK]

theorem volumeBiased_one (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L β (fun _ => 1) = 1 := by
  unfold volumeBiased
  simp only [mul_one]
  exact ENNReal.div_self (susceptibility_ne_zero' L β) (susceptibility_lt_top hβ).ne

theorem nsq_fourierMark_le_one (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) : nsq L β (fourierMark θ) ≤ 1 := by
  rw [← volumeBiased_one hβ]
  refine volumeBiased_mono' fun K => ?_
  have h : ‖fourierMark θ K‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe]; simpa using norm_fourierMark_le θ K
  calc (‖fourierMark θ K‖₊ : ℝ≥0∞) ^ 2 ≤ 1 ^ 2 := by gcongr; exact_mod_cast h
    _ = 1 := one_pow 2

theorem nsq_fourierMark (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    nsq L β (fourierMark θ) = ENNReal.ofReal (phi L β θ) ∧ 0 ≤ phi L β θ := by
  have hfin : nsq L β (fourierMark θ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (nsq_fourierMark_le_one hβ θ)
  have h := Auxiliary49.volumeBiasedReal_eq_toReal hβ
    (fun A => ‖fourierMark θ A‖ ^ 2) (fun K => by positivity)
  have h2 : (fun K => ENNReal.ofReal (‖fourierMark θ K‖ ^ 2)) =
      fun K => (‖fourierMark θ K‖₊ : ℝ≥0∞) ^ 2 := by
    funext K
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  have h3 : phi L β θ = (nsq L β (fourierMark θ)).toReal := by
    rw [← show volumeBiasedReal L β (fun A => ‖fourierMark θ A‖ ^ 2) = phi L β θ from
      fourier_mark_norm hβ θ]
    refine h.trans ?_
    rw [h2]
    rfl
  refine ⟨?_, by rw [h3]; exact ENNReal.toReal_nonneg⟩
  rw [h3, ENNReal.ofReal_toReal hfin]

theorem inner_fourierMark_self (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    clusterInner L β (fourierMark θ) (fourierMark θ) = ((phi L β θ : ℝ) : ℂ) := by
  have h := volumeBiasedComplex_ofReal L β (fun A => ‖fourierMark θ A‖ ^ 2)
  have hn : volumeBiasedReal L β (fun A => ‖fourierMark θ A‖ ^ 2) = phi L β θ :=
    fourier_mark_norm hβ θ
  rw [hn] at h
  rw [clusterInner, ← h]
  congr 1
  funext _ K
  rw [Complex.conj_mul']
  push_cast
  rfl

theorem normalizedMark_eq (θ : UnitAddTorus (Fin 6)) :
    normalizedMark L β θ = fun K => (((Real.sqrt (phi L β θ))⁻¹ : ℝ) : ℂ) * fourierMark θ K := by
  funext K
  simp [normalizedMark, div_eq_inv_mul]

theorem inner_normalizedMark_self (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (hφ : 0 < phi L β θ) :
    clusterInner L β (normalizedMark L β θ) (normalizedMark L β θ) = 1 := by
  rw [normalizedMark_eq, inner_const_mul_right, inner_const_mul_left, inner_fourierMark_self hβ]
  rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hs : 0 < Real.sqrt (phi L β θ) := Real.sqrt_pos.2 hφ
  have : (Real.sqrt (phi L β θ))⁻¹ * (Real.sqrt (phi L β θ))⁻¹ * phi L β θ = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hφ.le, inv_mul_cancel₀ hφ.ne']
  rw [this]; simp

theorem nsq_normalizedMark (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (hφ : 0 < phi L β θ) :
    nsq L β (normalizedMark L β θ) = 1 := by
  rw [normalizedMark_eq, nsq_const_mul hβ, (nsq_fourierMark hβ θ).1]
  have hs : 0 < Real.sqrt (phi L β θ) := Real.sqrt_pos.2 hφ
  have h1 : (‖(((Real.sqrt (phi L β θ))⁻¹ : ℝ) : ℂ)‖₊ : ℝ≥0∞) ^ 2 =
      ENNReal.ofReal ((phi L β θ)⁻¹) := by
    rw [show (‖(((Real.sqrt (phi L β θ))⁻¹ : ℝ) : ℂ)‖₊ : ℝ≥0∞) =
      ENNReal.ofReal ‖(((Real.sqrt (phi L β θ))⁻¹ : ℝ) : ℂ)‖ from (ofReal_norm _).symm,
      ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_pow, Real.sq_sqrt hφ.le]
  rw [h1, ← ENNReal.ofReal_mul (inv_nonneg.2 hφ.le), inv_mul_cancel₀ hφ.ne']
  simp

theorem markProjection_normalizedMark (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (hφ : 0 < phi L β θ) :
    markProjection L β θ (normalizedMark L β θ) = normalizedMark L β θ := by
  funext K
  rw [markProjection, inner_normalizedMark_self hβ θ hφ, one_mul]

theorem rayleigh_sq_mul_le (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (hT : nsq L β (contactOperator L β (fourierMark θ)) ≠ ⊤) :
    ‖markRayleigh L β θ‖ ^ 2 * phi L β θ ≤ (nsq L β (contactOperator L β (fourierMark θ))).toReal := by
  obtain ⟨hn, hφ0⟩ := nsq_fourierMark hβ θ
  rcases hφ0.eq_or_lt with h0 | hφ
  · rw [← h0]; simp only [mul_zero]; exact ENNReal.toReal_nonneg
  have hX : nsq L β (fourierMark θ) ≠ ⊤ := by rw [hn]; exact ENNReal.ofReal_ne_top
  have hcs := norm_inner_le hβ hX hT
  have hr : markRayleigh L β θ =
      clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) / (phi L β θ : ℂ) := rfl
  have h1 : ‖markRayleigh L β θ‖ * phi L β θ ≤
      (phi L β θ) ^ (1 / 2 : ℝ) * ((nsq L β (contactOperator L β (fourierMark θ))).toReal) ^ (1 / 2 : ℝ) := by
    rw [hr, norm_div, Complex.norm_real, Real.norm_of_nonneg hφ.le, div_mul_cancel₀ _ hφ.ne']
    rwa [hn, ENNReal.toReal_ofReal hφ0] at hcs
  set E := (nsq L β (contactOperator L β (fourierMark θ))).toReal with hE
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hφ0, Real.sq_sqrt hE0] at h2
  have h4 : (‖markRayleigh L β θ‖ ^ 2 * phi L β θ) * phi L β θ ≤ E * phi L β θ := by
    nlinarith [h2]
  exact le_of_mul_le_mul_right h4 hφ

theorem markVariance_le (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (hT : nsq L β (contactOperator L β (fourierMark θ)) ≠ ⊤) :
    markVariance L β θ ≤
      ENNReal.ofReal (4 * (nsq L β (contactOperator L β (fourierMark θ))).toReal) := by
  obtain ⟨hn, hφ0⟩ := nsq_fourierMark hβ θ
  have hN : markVariance L β θ = nsq L β (fun K => contactOperator L β (fourierMark θ) K +
      (-markRayleigh L β θ) * fourierMark θ K) := by
    unfold markVariance nsq markResidual
    congr 1
    funext K
    simp only [neg_mul, sub_eq_add_neg]
  have h1 := nsq_add_le hβ (contactOperator L β (fourierMark θ))
    (fun K => (-markRayleigh L β θ) * fourierMark θ K)
  rw [nsq_const_mul hβ, hn] at h1
  rw [hN]
  refine h1.trans ?_
  set E := (nsq L β (contactOperator L β (fourierMark θ))).toReal with hE
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hTE : nsq L β (contactOperator L β (fourierMark θ)) = ENNReal.ofReal E :=
    (ENNReal.ofReal_toReal hT).symm
  have hr := rayleigh_sq_mul_le hβ θ hT
  have h3 : (‖-markRayleigh L β θ‖₊ : ℝ≥0∞) ^ 2 * ENNReal.ofReal (phi L β θ) =
      ENNReal.ofReal (‖markRayleigh L β θ‖ ^ 2 * phi L β θ) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
      nnNorm_neg, show (‖markRayleigh L β θ‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖markRayleigh L β θ‖ from
        (ofReal_norm _).symm]
  rw [h3, hTE]
  calc 2 * ENNReal.ofReal E + 2 * ENNReal.ofReal (‖markRayleigh L β θ‖ ^ 2 * phi L β θ)
      = ENNReal.ofReal (2 * E + 2 * (‖markRayleigh L β θ‖ ^ 2 * phi L β θ)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
        simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

theorem inner_eq_zero_of_nsq_zero (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {f : Set (Fin 6 → ℤ) → ℂ} (g : Set (Fin 6 → ℤ) → ℂ) (hf : nsq L β f = 0) :
    clusterInner L β f g = 0 := by
  have h0 : ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * (‖f (cluster ω 0)‖₊ : ℝ≥0∞) ^ 2
      ∂percolationMeasure L β = 0 := by
    have := lintegral_eq_nsq_mul hβ (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2)
    rw [this]
    change nsq L β f * _ = 0
    rw [hf, zero_mul]
  have hm : AEMeasurable (fun ω => ((cluster ω 0).encard : ℝ≥0∞) *
      (‖f (cluster ω 0)‖₊ : ℝ≥0∞) ^ 2) (percolationMeasure L β) :=
    measurable_encard_cluster.aemeasurable.mul
      (aemeasurable_comp_cluster' hβ (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2))
  have hz := (lintegral_eq_zero_iff' hm).1 h0
  have hint : (∫ ω, ((((cluster ω 0).encard : ℝ≥0∞).toReal : ℝ) : ℂ) *
      (conj (f (cluster ω 0)) * g (cluster ω 0)) ∂percolationMeasure L β) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz] with ω hω
    have hc : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 :=
      (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    have : (‖f (cluster ω 0)‖₊ : ℝ≥0∞) ^ 2 = 0 := by
      simpa [hc] using hω
    have h2 : f (cluster ω 0) = 0 := by simpa using this
    simp [h2]
  rw [clusterInner, volumeBiasedComplex, hint, zero_div]

theorem normalizedMark_mem (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (hφ : 0 < phi L β θ) : normalizedMark L β θ ∈ clusterHilbert L β θ := by
  refine ⟨?_, ?_⟩
  · intro A hA x
    rw [normalizedMark_eq]
    simp only
    rw [isCovariant_fourierMark θ A hA x]
    ring
  · change nsq L β (normalizedMark L β θ) < ⊤
    rw [nsq_normalizedMark hβ θ hφ]; exact ENNReal.one_lt_top

theorem exists_entryJ_small (c₀ x : ℝ) (hx : 0 < x) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ L : ℕ, n ≤ L → c₀⁻¹ * entryJ L ≤ x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (c₀⁻¹ / x)
  refine ⟨n + 1, by omega, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hr : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL1
  have h2 : (2 * L : ℝ) ≤ rangeCount L := by exact_mod_cast two_mul_le_rangeCount L
  have hLn : (n : ℝ) < L := by exact_mod_cast (by omega : n < L)
  unfold entryJ
  rw [mul_inv_le_iff₀ hr]
  have := (div_lt_iff₀ hx).1 hn
  nlinarith

theorem rpow_absorb_above {d φ : ℝ} (hd : 0 < d) (hφ : d ^ 2 ≤ φ) :
    d ^ (1 / 20 : ℝ) * φ ^ (99 / 100 : ℝ) ≤ d ^ (3 / 100 : ℝ) * φ := by
  have hφ0 : 0 < φ := lt_of_lt_of_le (by positivity) hφ
  have h1 : φ ^ (99 / 100 : ℝ) = φ * φ ^ (-1 / 100 : ℝ) := by
    rw [← Real.rpow_one_add' hφ0.le (by norm_num)]
    norm_num
  have h2 : φ ^ (-1 / 100 : ℝ) ≤ (d ^ 2) ^ (-1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hφ (by norm_num)
  have h3 : (d ^ 2) ^ (-1 / 100 : ℝ) = d ^ (-1 / 50 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num
  have h4 : d ^ (1 / 20 : ℝ) * d ^ (-1 / 50 : ℝ) = d ^ (3 / 100 : ℝ) := by
    rw [← Real.rpow_add hd]; norm_num
  rw [h1]
  calc d ^ (1 / 20 : ℝ) * (φ * φ ^ (-1 / 100 : ℝ))
      ≤ d ^ (1 / 20 : ℝ) * (φ * d ^ (-1 / 50 : ℝ)) := by
        rw [← h3]; gcongr
    _ = d ^ (3 / 100 : ℝ) * φ := by rw [← h4]; ring

end Mark

end Auxiliary265

end Z6

end
