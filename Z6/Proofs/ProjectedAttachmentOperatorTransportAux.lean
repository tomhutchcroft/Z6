module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Evolution.AlternatingClusterKernel
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import all Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Proofs.CommonBoundaryWeightForm
import all Z6.Proofs.FourierVarianceThresholds

/-! # Estimates for the projected attachment operator -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary120

open Auxiliary77 (Site Shape shift rep covariant weight rawWeight markUnit sqIntegrable operate pairing)

noncomputable def anchor (A : Shape) : Site :=
  fun i => (A.1.image (fun x => x i)).min' (A.2.image _)

theorem anchor_covariant : covariant anchor := by
  classical
  intro A z
  funext i
  have he : ((shift A z).1.image (fun x => x i)) =
      (A.1.image (fun x => x i)).image (fun n => n + z i) := by
    simp only [shift, Finset.map_eq_image, Finset.image_image, Equiv.toEmbedding_apply,
      Equiv.coe_addRight, Pi.add_apply, Function.comp_def]
  simp only [anchor, Pi.add_apply]
  let S := A.1.image (fun x => x i)
  have hS : S.Nonempty := A.2.image _
  calc
    _ = (S.image (fun n => n + z i)).min' (hS.image _) := by congr 1
    _ = _ := Finset.min'_image (f := fun n : ℤ => n + z i)
      (fun _ _ h => add_le_add_left h _) S (hS.image _)

private theorem coe_shift (A : Shape) (z : Site) :
    ((shift A z).1 : Set Site) = (· + z) '' (A.1 : Set Site) := by
  classical
  simp [shift, Finset.map_eq_image]

theorem eval_shift {f : Set Site → ℂ} {k : UnitAddTorus (Fin 6)}
    (hf : IsCovariant k f) (A : Shape) (z : Site) :
    f (shift A z).1 = mFourier z k * f A.1 := by
  rw [coe_shift, ← show z +ᵥ (A.1 : Set Site) = (· + z) '' (A.1 : Set Site) from by
    ext x
    simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
    simp only [add_comm z]]
  exact hf _ A.1.finite_toSet z

private theorem volumeBiased_shape {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {a : Shape → Site}
    (F : Set Site → ℝ≥0∞) (hF : ∀ A, F (rep a A).1 = F A.1) :
    (∑' A, ENNReal.ofReal (weight L β a A) * F A.1) = volumeBiased L β F := by
  classical
  simp only [weight, ENNReal.ofReal_toReal (Auxiliary77.rawWeight_ne_top hβ a _), Auxiliary77.rawWeight_test hβ]
  rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ]
  congr 1
  apply tsum_congr
  intro A
  by_cases hA : A.Nonempty
  · simp only [finLift_coe, dite_eq_left hA, hF]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

private noncomputable def rootShape (a : Shape → Site) (ω : Bond → Bool) : Shape :=
  (Auxiliary45.finiteCluster 0 ω).elim ⟨{0}, by simp⟩
    (fun C => if h : C.Nonempty then rep a ⟨C, h⟩ else ⟨{0}, by simp⟩)

private instance shapeMeasurable : MeasurableSpace Shape := ⊤
private instance : MeasurableSingletonClass Shape := ⟨fun _ => trivial⟩

private theorem measurable_rootShape (a : Shape → Site) : Measurable (rootShape a) := by
  let r : Option (Finset Site) → Shape := fun C =>
    C.elim ⟨{0}, by simp⟩ (fun D => if h : D.Nonempty then rep a ⟨D, h⟩ else ⟨{0}, by simp⟩)
  exact (measurable_of_countable r).comp (Auxiliary45.measurable_finiteCluster 0)

private noncomputable def biasedConfig (L : ℕ) (β : ℝ≥0) : Measure (Bond → Bool) :=
  (percolationMeasure L β).withDensity
    (fun ω => ((cluster ω 0).encard : ℝ≥0∞) / susceptibility L β)

private theorem lintegral_biasedConfig (L : ℕ) (β : ℝ≥0) {g : (Bond → Bool) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω ∂biasedConfig L β = (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * g ω
      ∂percolationMeasure L β) / susceptibility L β := by
  rw [biasedConfig, lintegral_withDensity_eq_lintegral_mul _
    (measurable_encard_cluster.div_const _) hg]
  simp only [Pi.mul_apply, div_eq_mul_inv]
  simp_rw [mul_right_comm _ (susceptibility L β)⁻¹ (g _)]
  exact lintegral_mul_const _ (measurable_encard_cluster.mul hg)

private theorem ae_rootShape {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site) :
    ∀ᵐ ω ∂percolationMeasure L β, ∃ A : Shape, (A.1 : Set Site) = cluster ω 0 ∧
      rootShape a ω = rep a A := by
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hw
  have hA : (hw 0).toFinset.Nonempty := ⟨0, (hw 0).mem_toFinset.mpr (mem_cluster_self _ _)⟩
  exact ⟨⟨_, hA⟩, (hw 0).coe_toFinset, by simp [rootShape, Auxiliary45.finiteCluster, hw 0, hA]⟩

private theorem shape_mass {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site) (A : Shape) :
    ((biasedConfig L β).map (rootShape a)) {A} = rawWeight L β a A := by
  classical
  let F (C : Shape) : ℝ≥0∞ := if C = A then 1 else 0
  have heval : (∫⁻ C, F C ∂(biasedConfig L β).map (rootShape a)) =
      ((biasedConfig L β).map (rootShape a)) {A} := by
    simpa [F, Set.indicator_apply, eq_comm] using
      (lintegral_indicator_one (μ := (biasedConfig L β).map (rootShape a)) (measurableSet_singleton A))
  rw [← heval, lintegral_map (measurable_of_countable _) (measurable_rootShape a),
    lintegral_biasedConfig L β (g := fun ω => F (rootShape a ω))
      ((measurable_of_countable F).comp (measurable_rootShape a)), rawWeight, volumeBiased]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_rootShape hβ a] with ω ⟨C, hC, hrep⟩
  rw [hrep, ← hC, finLift_coe, dite_eq_left C.2]

theorem shape_integral {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {a : Shape → Site}
    (F : Set Site → ℂ) (hF : ∀ A, F (rep a A).1 = F A.1)
    (habs : Summable fun A => weight L β a A * ‖F A.1‖) :
    volumeBiasedComplex L β (fun _ C => F C) =
      ∑' A, (weight L β a A : ℂ) * F A.1 := by
  let ν := (biasedConfig L β).map (rootShape a)
  let f := fun A : Shape => F A.1
  have hi : Integrable f ν := by
    refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_countable']
    have he : (∑' A : Shape, ‖f A‖ₑ * ν {A}) = ENNReal.ofReal (∑' A, weight L β a A * ‖F A.1‖) := by
      have hn (A : Shape) : 0 ≤ weight L β a A * ‖F A.1‖ :=
        mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
      rw [ENNReal.ofReal_tsum_of_nonneg hn habs]
      apply tsum_congr
      intro A
      rw [show ν {A} = rawWeight L β a A from shape_mass hβ a A,
        ENNReal.ofReal_mul (show 0 ≤ weight L β a A from ENNReal.toReal_nonneg), weight,
        ENNReal.ofReal_toReal (Auxiliary77.rawWeight_ne_top hβ a A), ofReal_norm, mul_comm]
    rw [he]
    exact ENNReal.ofReal_lt_top
  have hs : (∫ A, f A ∂ν) = ∑' A, (weight L β a A : ℂ) * F A.1 := by
    rw [integral_countable hi]
    simp only [measureReal_def, ν, shape_mass hβ a, weight, f, Complex.real_smul]
  rw [← hs]
  dsimp only [ν]
  rw [integral_map (measurable_rootShape a).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, biasedConfig,
    integral_withDensity_eq_integral_toReal_smul (measurable_encard_cluster.div_const _)]
  · unfold volumeBiasedComplex
    rw [div_eq_mul_inv, ← integral_mul_const, chiReal_coe]
    apply integral_congr_ae
    filter_upwards [ae_rootShape hβ a] with ω ⟨C, hC, hrep⟩
    simp only [f, hrep, hF, hC, ENNReal.toReal_div, Complex.real_smul, Complex.ofReal_div]
    ring
  · exact (ae_encard_cluster_ne_top hβ).mono fun ω hω =>
      ENNReal.div_lt_top hω (Auxiliary265.susceptibility_ne_zero' L β)

theorem square_sum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {a : Shape → Site}
    (f : Set Site → ℂ) (hf : ∀ A, ‖f (rep a A).1‖ = ‖f A.1‖) :
    (∑' A, ENNReal.ofReal (weight L β a A) * ‖f A.1‖ₑ ^ 2) =
      volumeBiased L β (fun A => ‖f A‖ₑ ^ 2) := by
  refine volumeBiased_shape hβ (fun A => ‖f A‖ₑ ^ 2) ?_
  intro A
  simp only [← ofReal_norm, hf]

theorem weighted_square_eq {ι : Type*} {w : ι → ℝ} {f : ι → ℂ}
    (hw : ∀ A, 0 ≤ w A) (hf : (∑' A, ENNReal.ofReal (w A) * ‖f A‖ₑ ^ 2) ≠ ⊤) :
    sqIntegrable w f ∧ ENNReal.ofReal (∑' A, w A * ‖f A‖ ^ 2) =
      ∑' A, ENNReal.ofReal (w A) * ‖f A‖ₑ ^ 2 := by
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hw _)] at hf ⊢
  have hs : Summable (fun A => w A * ‖f A‖ ^ 2) := by
    apply (ENNReal.summable_toReal hf).congr
    intro A
    exact ENNReal.toReal_ofReal (mul_nonneg (hw _) (sq_nonneg _))
  exact ⟨hs, ENNReal.ofReal_tsum_of_nonneg (fun A => mul_nonneg (hw A) (sq_nonneg _)) hs⟩

noncomputable def mixed (L : ℕ) (β : ℝ≥0) (k : UnitAddTorus (Fin 6))
    (A C : Shape) : ℂ :=
  (∑' z : Site, mFourier z k * markedContactKernel L β (fun _ _ _ _ => 1) A.1 (shift C z).1) /
    ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)

private theorem contact_eq (L : ℕ) (β : ℝ≥0) (A C : Shape) :
    markedContactKernel L β (fun _ _ _ _ => 1) A.1 C.1 = (Auxiliary77.contact L β A C : ℂ) := by
  rw [Auxiliary257.markedContactKernel_one, Auxiliary77.contact, ENNReal.tsum_toReal_eq]
  · congr 1
    apply tsum_congr
    intro u
    rw [ENNReal.tsum_toReal_eq]
    · exact tsum_congr fun v => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Auxiliary257.attachWeight_nonneg ..),
          ENNReal.toReal_ofReal (Auxiliary257.attachWeight_nonneg ..)]
    · intro v
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((prob_le_one : twoPointOff L β (A.1 ∪ C.1) u v ≤ 1).trans_lt ENNReal.one_lt_top).ne)
        ENNReal.ofReal_ne_top
  · intro u
    have hsum : (∑' v, ENNReal.ofReal (attachWeight L C.1 v)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (Auxiliary257.attachWeight_nonneg L C.1)
        (Auxiliary257.summable_attachWeight L C.1)]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r :=
      attachWeight L A.1 u)) hsum) ?_
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro v
    have hp : twoPointOff L β (A.1 ∪ C.1) u v ≤ 1 := prob_le_one
    simpa only [mul_one] using mul_le_mul_left (mul_le_mul_right hp _) _

private theorem mixed_kernel {L : ℕ} {β : ℝ≥0} (hG : 0 < flowG L β)
    (k : UnitAddTorus (Fin 6)) (A C : Shape) :
    mixed L β k A C = (flowG L β ^ 2 : ℂ) * Auxiliary77.kernel L β k A C := by
  rw [mixed, Auxiliary77.kernel]
  simp_rw [contact_eq]
  have hz : (flowG L β : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hG.ne')
  push_cast
  rw [show (flowG L β : ℂ) ^ 2 * chiReal L β * A.1.card * C.1.card =
      (flowG L β : ℂ) ^ 2 * ((chiReal L β : ℂ) * A.1.card * C.1.card) by ring,
    mul_inv_rev, div_eq_mul_inv]
  calc
    _ = ((flowG L β : ℂ) ^ 2 * ((flowG L β : ℂ) ^ 2)⁻¹) *
      ((∑' z : Site, mFourier z k * (Auxiliary77.contact L β A (shift C z) : ℂ)) *
        ((chiReal L β : ℂ) * A.1.card * C.1.card)⁻¹) := by rw [mul_inv_cancel₀ hz, one_mul]
    _ = _ := by ring

theorem mixed_covariant {L : ℕ} {β : ℝ≥0} (hG : 0 < flowG L β)
    (k : UnitAddTorus (Fin 6)) (A C : Shape) (x y : Site) :
    mixed L β k (shift A x) (shift C y) = mFourier (x - y) k * mixed L β k A C := by
  rw [mixed_kernel hG, Auxiliary77.kernel_translate, mixed_kernel hG]
  ring

theorem mixed_input_bound {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : UnitAddTorus (Fin 6)) (A C : Shape)
    (hm : ‖mixed L β k A C‖ ≤
      (attachMoment L β A.1 1).toReal / (chiReal L β * A.1.card)) :
    ‖mixed L β k A C‖ ≤ 1 := by
  refine hm.trans ((div_le_one ?_).2 ?_)
  · exact mul_pos (chiReal_pos (by simpa using hβ)) (Nat.cast_pos.mpr A.2.card_pos)
  · have hχ := (susceptibility_lt_top hβ).ne
    have hbound := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hχ)
      (Auxiliary49.attachMoment_one_le hL β A.1)
    simpa [ENNReal.toReal_mul, ← chiReal_coe, mul_comm] using hbound

theorem block_shape {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (a : Shape → Site) (k : UnitAddTorus (Fin 6)) (f : Set Site → ℂ)
    (hf : IsCovariant k f) (hf2 : sqIntegrable (weight L β a) (fun C => f C.1))
    (hM : ∀ A C, ‖mixed L β k A C‖ ≤ 1)
    (hblock : ∀ A : Shape, volumeBiasedComplex L β (fun _ C =>
      finLift (fun D => if h : D.Nonempty then mixed L β k A ⟨D, h⟩ * f D else 0) C) =
        (flowG L β ^ 2 : ℂ) * markedBlock L β (fun _ _ _ _ => 1) f A.1)
    (A : Shape) :
    operate (weight L β a) (mixed L β k) (fun C => f C.1) A =
      (flowG L β ^ 2 : ℂ) * markedBlock L β (fun _ _ _ _ => 1) f A.1 := by
  rw [← hblock A]
  symm
  let F := finLift (fun D => if h : D.Nonempty then mixed L β k A ⟨D, h⟩ * f D else 0)
  have hF (C : Shape) : F C.1 = mixed L β k A C * f C.1 := by simp [F, finLift_coe, C.2]
  rw [shape_integral hβ (a := a) F, operate]
  · exact tsum_congr fun C => by rw [hF]; ring
  · intro C
    rw [hF, hF, rep]
    have hh := mixed_covariant hG k A C 0 (-a C)
    rw [Auxiliary77.shift_zero, zero_sub, neg_neg] at hh
    rw [hh, eval_shift hf]
    have hp : mFourier (a C) k * mFourier (-a C) k = 1 := by
      rw [← mFourier_add, add_neg_cancel, mFourier_zero]
      rfl
    linear_combination (mixed L β k A C * f C.1) * hp
  · simp only [hF, norm_mul]
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg ENNReal.toReal_nonneg (mul_nonneg
      (norm_nonneg _) (norm_nonneg _))) (fun i => ?_)
      (Auxiliary77.l1_of_l2 (fun _ => ENNReal.toReal_nonneg) (Auxiliary77.weight_hasSum hβ a) hf2)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hM A i))
      ENNReal.toReal_nonneg

noncomputable def square {ι : Type*} (w : ι → ℝ) (v : ι → ℂ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (w i) * ‖v i‖ₑ ^ 2

theorem half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem row_sq_le {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (w : ι → ℝ) (hw : ∀ A, 0 ≤ w A) (K v : ι → ℂ) :
    ‖∑' C, (w C : ℂ) * K C * v C‖ₑ ^ 2 ≤ square w K * square w v := by
  let r (C : ι) := ENNReal.ofReal (w C) ^ (1 / 2 : ℝ)
  have hr (C : ι) : r C ^ 2 = ENNReal.ofReal (w C) := half_sq _
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ι)
    Real.HolderConjugate.two_two
    (measurable_of_countable (fun C => r C * ‖K C‖ₑ)).aemeasurable
    (measurable_of_countable (fun C => r C * ‖v C‖ₑ)).aemeasurable
  simp only [lintegral_count, ENNReal.rpow_two, mul_pow, hr] at hcs
  have hval : ‖∑' C, (w C : ℂ) * K C * v C‖ₑ ≤
      (square w K) ^ (1 / 2 : ℝ) * (square w v) ^ (1 / 2 : ℝ) := by
    refine eNorm_tsum_le_tsum_eNorm.trans ?_
    have hwc (C : ι) : ‖(w C : ℂ)‖ₑ = ENNReal.ofReal (w C) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hw C)]
    simp only [eNorm_mul, hwc]
    have hf (C : ι) : (r C * ‖K C‖ₑ) * (r C * ‖v C‖ₑ) =
        ENNReal.ofReal (w C) * ‖K C‖ₑ * ‖v C‖ₑ := by
      rw [← hr C]
      ring
    simpa only [Pi.mul_apply, hf, square] using hcs
  simpa only [mul_pow, half_sq] using pow_le_pow_left' hval 2

private theorem hs_apply {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (w : ι → ℝ) (hw : ∀ A, 0 ≤ w A) (J : ι → ι → ℂ) (v : ι → ℂ)
    (hv : square w v ≤ 1) :
    square w (operate w J v) ≤
      ∑' A, ∑' C, ENNReal.ofReal (w A * w C) * ‖J A C‖ₑ ^ 2 := by
  have hmul (A C : ι) : ENNReal.ofReal (w A * w C) =
      ENNReal.ofReal (w A) * ENNReal.ofReal (w C) := ENNReal.ofReal_mul (hw A)
  simp_rw [square, hmul, mul_assoc, ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro A
  apply mul_le_mul_right
  exact (row_sq_le w hw (J A) v).trans (mul_le_of_le_one_right' hv)

theorem square_smul {ι : Type*} (w : ι → ℝ) (c : ℂ) (v : ι → ℂ) :
    square w (fun i => c * v i) = ‖c‖ₑ ^ 2 * square w v := by
  rw [square, square, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => by simp only [eNorm_mul, mul_pow]; ring

private theorem square_add {ι : Type*} (w : ι → ℝ) (f g : ι → ℂ) :
    square w (fun i => f i + g i) ≤ 2 * square w f + 2 * square w g := by
  rw [square, square, square, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  apply tsum_le_tsum
  intro A
  have hr : ‖f A + g A‖ ^ 2 ≤ 2 * (‖f A‖ ^ 2) + 2 * (‖g A‖ ^ 2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f A) (g A)) 2
    nlinarith [sq_nonneg (‖f A‖ - ‖g A‖)]
  have he := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_add (by positivity) (by positivity)] at he
  simp only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, ENNReal.ofReal_ofNat] at he
  simpa only [mul_add, mul_left_comm (ENNReal.ofReal _) 2] using
    mul_le_mul_right he (ENNReal.ofReal (w A))

private theorem square_sub {ι : Type*} (w : ι → ℝ) (f g : ι → ℂ) :
    square w (fun i => f i - g i) ≤ 2 * square w f + 2 * square w g := by
  simpa only [sub_eq_add_neg, square, eNorm_neg] using square_add w f (fun i => -g i)

private theorem pair_smul_right {ι : Type*} (w : ι → ℝ) (u f : ι → ℂ) (c : ℂ) :
    pairing w u (fun i => c * f i) = c * pairing w u f := by
  rw [pairing, pairing, ← tsum_mul_left]
  exact tsum_congr fun _ => by ring

private theorem projection_error {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (w : ι → ℝ) (hw : ∀ A, 0 ≤ w A) (u y : ι → ℂ) (q : ℂ)
    (hu : square w u = 1) (hy : sqIntegrable w y) :
    square w (fun i => y i - pairing w u y * u i) ≤
      4 * square w (fun i => y i - q * u i) := by
  let r := fun i => y i - q * u i
  have hu' := weighted_square_eq hw (show square w u ≠ ⊤ by rw [hu]; exact ENNReal.one_ne_top)
  have hup : pairing w u u = 1 := by
    rw [Auxiliary77.pairing_self]
    have h := hu'.2.trans hu
    have hp : 0 ≤ ∑' A, w A * ‖u A‖ ^ 2 := tsum_nonneg fun A => mul_nonneg (hw A) (sq_nonneg _)
    have := congrArg ENNReal.toReal h
    simpa [ENNReal.toReal_ofReal hp] using congrArg Complex.ofReal this
  have hqu : sqIntegrable w (fun i => q * u i) := by
    apply (hu'.1.mul_left (‖q‖ ^ 2)).congr
    intro i
    rw [norm_mul, mul_pow]
    ring
  have hpair : pairing w u r = pairing w u y - q := by
    have he : pairing w u r = pairing w u y - pairing w u (fun i => q * u i) := by
      simp only [pairing, r, mul_sub]
      exact (Auxiliary77.pair_abs hw hu'.1 hy).tsum_sub (Auxiliary77.pair_abs hw hu'.1 hqu)
    rw [he, pair_smul_right, hup, mul_one]
  have hcs : ‖pairing w u r‖ₑ ^ 2 ≤ square w r := by
    have h := row_sq_le w hw (fun i => conj (u i)) r
    have hk : square w (fun i => conj (u i)) = 1 := by
      simpa only [square, RCLike.eNorm_conj] using hu
    simpa only [pairing, hk, one_mul] using h
  have he (i : ι) : y i - pairing w u y * u i = r i - pairing w u r * u i := by
    rw [hpair]
    change _ = y i - q * u i - _
    ring
  simp_rw [he]
  refine (square_sub w r (fun i => pairing w u r * u i)).trans ?_
  rw [square_smul, hu, mul_one, show (4 : ℝ≥0∞) = 2 + 2 by norm_num, add_mul]
  exact add_le_add_right (mul_le_mul_right hcs _) _

abbrev Sample := (Bond → Bool) × (Bond → Bool)
abbrev present (q : Sample) (e : Bond) := q.1 e || q.2 e
noncomputable abbrev coupling (L : ℕ) (s t : ℝ≥0) :=
  (percolationMeasure L s).prod (percolationMeasure L (t - s))

private theorem measurable_present : Measurable present :=
  measurable_pi_iff.mpr fun e => by
    change Measurable ((fun b : Bool × Bool => b.1 || b.2) ∘ fun q : Sample => (q.1 e, q.2 e))
    exact (measurable_of_finite _).comp
      (((measurable_pi_apply e).comp measurable_fst).prodMk
        ((measurable_pi_apply e).comp measurable_snd))

private theorem map_present (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    (coupling L s t).map present = percolationMeasure L t := by
  let U := fun q : PercLib.Percolation.Bond.Config Site × PercLib.Percolation.Bond.Config Site =>
    q.1 ∪ q.2
  have hU : Measurable U := measurable_fst.union measurable_snd
  simp only [coupling, Bridge.percolationMeasure_eq_map, Measure.map_prod_map _ _
    Bridge.measurable_toBondConfig Bridge.measurable_toBondConfig]
  rw [Measure.map_map measurable_present
    (Bridge.measurable_toBondConfig.prodMap Bridge.measurable_toBondConfig)]
  rw [show present ∘ Prod.map Bridge.toBondConfig Bridge.toBondConfig = Bridge.toBondConfig ∘ U by
    funext q e
    apply Bool.eq_iff_iff.mpr
    simp [present, U, Bridge.toBondConfig_apply]]
  rw [← Measure.map_map Bridge.measurable_toBondConfig hU,
    ← PercLib.Percolation.Bond.law_intensityProfile_add, add_tsub_cancel_of_le hst]

theorem exterior_path (U : Finset Site) (p : Sample)
    (live : Shape → Prop) (hlive : ∀ B, live B → (B.1 : Set Site) ∈ clustersOff U p.1)
    {B E : Shape} {u v : Site} (hu : u ∈ B.1) (hv : v ∈ E.1) (hB : live B)
    (hpath : Relation.ReflTransGen (fun B E => live B ∧ live E ∧
      ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
        p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true) B E) :
    v ∈ clusterOff U (present p) u := by
  have hout (C : Shape) (hC : live C) (x : Site) (hx : x ∈ C.1) : x ∉ U :=
    fun h => (Set.disjoint_left.mp (Auxiliary57.clustersOff_disjoint_seed U p.1 (hlive C hC))) hx h
  have hbase (C : Shape) (hC : live C) (x y : Site) (hx : x ∈ C.1) (hy : y ∈ C.1) :
      y ∈ cluster (closeAt U (present p)) x := by
    have hle : p.1 ≤ present p := fun e => by cases h : p.1 e <;> simp [present, h]
    obtain ⟨z, hz, he⟩ := hlive C hC
    have hx' : x ∈ cluster (closeAt U p.1) z := he ▸ hx
    exact cluster_mono (monotone_closeAt U hle) x (by rwa [cluster_eq_of_mem hx', ← he])
  refine ⟨hout B hB u hu, ?_⟩
  revert v
  induction hpath with
  | refl => exact fun hv => hbase B hB u _ hu hv
  | @tail C D _ hedge ih =>
    intro v hv
    obtain ⟨hC, hD, x, hx, y, hy, hxy, he⟩ := hedge
    have hnot : ¬ ∃ a ∈ U, a ∈ (s(x,y) : Sym2 Site) := by
      rintro ⟨a, ha, h⟩
      rcases Sym2.mem_iff.mp h with heq | heq
      · exact hout C hC x hx (heq ▸ ha)
      · exact hout D hD y hy (heq ▸ ha)
    have hxy' : y ∈ cluster (closeAt U (present p)) x := by
      refine Relation.ReflTransGen.single ⟨hxy, ?_⟩
      rw [closeAt, ite_eq_right hnot]
      simp [present, he]
    exact (ih hx).trans (hxy'.trans (hbase D hD y v hy hv))

theorem restricted_contact_bound {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (A C : Shape) (E : Site → Site → Set Sample)
    (hE : ∀ u v p, p ∈ E u v → v ∈ clusterOff (A.1 ∪ C.1) (present p) u) :
    (∑' u : Site, ∑' v : Site, attachWeight L A.1 u * ((coupling L s t) (E u v)).toReal *
      attachWeight L C.1 v) ≤ Auxiliary77.contact L t A C := by
  classical
  have he (u v : Site) : ((coupling L s t) (E u v)).toReal ≤
      (twoPointOff L t (A.1 ∪ C.1) u v).toReal := by
    apply ENNReal.toReal_mono (prob_le_one.trans_lt ENNReal.one_lt_top).ne
    change _ ≤ percolationMeasure L t {ω | v ∈ clusterOff (A.1 ∪ C.1) ω u}
    rw [← map_present L hst,
      Measure.map_apply measurable_present (Auxiliary257.measurableSet_mem_clusterOff _ _ _)]
    exact measure_mono fun p hp => hE u v p hp
  unfold Auxiliary77.contact
  rw [tsum_eq_sum (s := Auxiliary77.attachCandidates L A.1)
    (fun u hu => by simp [Auxiliary77.attachWeight_zero_of_notMem L A.1 u hu])]
  rw [tsum_eq_sum (s := Auxiliary77.attachCandidates L A.1)
    (fun u hu => by simp [Auxiliary77.attachWeight_zero_of_notMem L A.1 u hu])]
  apply Finset.sum_le_sum
  intro u _
  rw [tsum_eq_sum (s := Auxiliary77.attachCandidates L C.1)
    (fun v hv => by simp [Auxiliary77.attachWeight_zero_of_notMem L C.1 v hv])]
  rw [tsum_eq_sum (s := Auxiliary77.attachCandidates L C.1)
    (fun v hv => by simp [Auxiliary77.attachWeight_zero_of_notMem L C.1 v hv])]
  apply Finset.sum_le_sum
  intro v _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (he u v) (Auxiliary257.attachWeight_nonneg ..))
    (Auxiliary257.attachWeight_nonneg ..)

theorem restricted_kernel_bound {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : UnitAddTorus (Fin 6))
    (D : Shape → Shape → ℝ) (hD : ∀ A C, 0 ≤ D A C)
    (hDom : ∀ A C, D A C ≤ Auxiliary77.contact L β A C) (A C : Shape) :
    ‖(∑' z : Site, mFourier z k * (D A (shift C z) : ℂ)) /
      ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)‖ ≤ 1 := by
  have hdom (z : Site) : ‖mFourier z k * (D A (shift C z) : ℂ)‖ ≤ Auxiliary77.majorant L β A C z := by
    rw [norm_mul, Auxiliary77.phase_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (hD ..)]
    exact (hDom ..).trans (Auxiliary77.contact_shift_le ..)
  have hsum := Summable.of_nonneg_of_le (fun z => norm_nonneg _) hdom
    (Auxiliary77.majorant_summable hβ A C)
  have h := (norm_tsum_le_tsum_norm hsum).trans
    (hsum.tsum_le_tsum hdom (Auxiliary77.majorant_summable hβ A C))
  rw [Auxiliary77.majorant_total hL hβ A C] at h
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have hden := mul_pos (mul_pos hχ
    (Nat.cast_pos.mpr A.2.card_pos)) (Nat.cast_pos.mpr C.2.card_pos)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden.le, div_le_one hden]
  exact h

private theorem operate_sub {ι : Type*} (w : ι → ℝ) (v : ι → ℂ) (M P : ι → ι → ℂ)
    (A : ι) (hM : Summable fun C => (w C : ℂ) * M A C * v C)
    (hP : Summable fun C => (w C : ℂ) * P A C * v C) :
    operate w (fun A C => M A C - P A C) v A = operate w M v A - operate w P v A := by
  simp only [operate, mul_sub, sub_mul]
  exact hM.tsum_sub hP

private theorem operate_sum {ι : Type*} (w : ι → ℝ) (v : ι → ℂ) (M : ι → ι → ℂ)
    (S : ι → Finset ι) (b : ι → ι → ℂ) (A : ι)
    (hM : ∀ E, Summable fun C => (w C : ℂ) * M E C * v C) :
    operate w (fun A C => ∑ E ∈ S A, b A E * M E C) v A =
      ∑ E ∈ S A, b A E * operate w M v E := by
  simp only [operate, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun E _ => (hM E).mul_left (b A E))]
  apply tsum_congr
  intro C
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun E _ => by ring

noncomputable def projectedOperate (w : Shape → ℝ) (M : Shape → Shape → ℂ)
    (u v : Shape → ℂ) (A : Shape) : ℂ :=
  operate w M v A - pairing w u (operate w M v) * u A

private theorem assemble_rows (w : Shape → ℝ) (v : Shape → ℂ) (M P : Shape → Shape → ℂ)
    (S : Shape → Finset Shape) (b : Shape → Shape → ℂ)
    (hs₁ : ∀ A, Summable (fun C => (w C : ℂ) * M A C * v C))
    (hs₂ : ∀ A, Summable (fun C => (w C : ℂ) * P A C * v C)) (A : Shape) :
    operate w M v A = (∑ D ∈ S A, b A D * operate w P v D) +
      (operate w (fun A C => ∑ D ∈ S A, b A D * (M D C - P D C)) v A -
        operate w (fun A C => (∑ D ∈ S A, b A D * M D C) - M A C) v A) := by
  let backM : Shape → Shape → ℂ := fun A C => ∑ D ∈ S A, b A D * M D C
  let V : Shape → Shape → ℂ := fun D C => M D C - P D C
  have hs₃ (D : Shape) : Summable (fun C => (w C : ℂ) * V D C * v C) := by
    simpa only [V, mul_sub, sub_mul] using (hs₁ D).sub (hs₂ D)
  have hs₄ : Summable (fun C => (w C : ℂ) * backM A C * v C) := by
    simp only [backM, Finset.mul_sum, Finset.sum_mul]
    apply summable_sum
    intro D _
    exact ((hs₁ D).mul_left (b A D)).congr (fun _ => by ring)
  change _ = _ + (operate w (fun A C => ∑ D ∈ S A, b A D * V D C) v A -
    operate w (fun A C => backM A C - M A C) v A)
  rw [operate_sum w v V S b A hs₃, operate_sub w v backM M A hs₄ (hs₁ A)]
  have hm : operate w backM v A = ∑ D ∈ S A, b A D * operate w M v D :=
    operate_sum w v M S b A hs₁
  rw [hm]
  have hd (D : Shape) : operate w V v D = operate w M v D - operate w P v D :=
    operate_sub w v M P D (hs₁ D) (hs₂ D)
  simp_rw [hd, mul_sub, Finset.sum_sub_distrib]
  ring

theorem assemble_unit (w : Shape → ℝ) (hw : ∀ A, 0 ≤ w A) (hw1 : HasSum w 1)
    (M P : Shape → Shape → ℂ) (hM : ∀ A C, ‖M A C‖ ≤ 1) (hP : ∀ A C, ‖P A C‖ ≤ 1)
    (S : Shape → Finset Shape) (b : Shape → Shape → ℂ)
    (u v : Shape → ℂ) (hu : square w u = 1) (hv : square w v = 1)
    (E₁ E₂ E₃ : ℝ≥0∞) (q : ℂ)
    (h₁ : (∑' A, ∑' C, ENNReal.ofReal (w A * w C) *
      ‖(∑ D ∈ S A, b A D * M D C) - M A C‖ₑ ^ 2) ≤ E₁)
    (h₂ : (∑' A, ∑' C, ENNReal.ofReal (w A * w C) *
      ‖∑ D ∈ S A, b A D * (M D C - P D C)‖ₑ ^ 2) ≤ E₂)
    (h₃ : square w (fun A => (∑ D ∈ S A, b A D * operate w P v D) - q * u A) ≤ E₃) :
    square w (projectedOperate w M u v) ≤ 16 * (E₁ + E₂ + E₃) := by
  classical
  have hv' := (weighted_square_eq hw (show square w v ≠ ⊤ by rw [hv]; exact ENNReal.one_ne_top)).1
  have hy := (Auxiliary77.output_l2_bound hw hw1 hM hv').1
  let J₁ := fun A C => (∑ D ∈ S A, b A D * M D C) - M A C
  let J₂ := fun A C => ∑ D ∈ S A, b A D * (M D C - P D C)
  let F := fun A => ∑ D ∈ S A, b A D * operate w P v D
  have hs₁ (A : Shape) := (Auxiliary77.row_abs hw hw1 hM hv' A).of_norm
  have hs₂ (A : Shape) := (Auxiliary77.row_abs hw hw1 hP hv' A).of_norm
  have he (A : Shape) : operate w M v A = F A + (operate w J₂ v A - operate w J₁ v A) :=
    assemble_rows w v M P S b hs₁ hs₂ A
  have hJ₁ : square w (operate w J₁ v) ≤ E₁ := (hs_apply w hw J₁ v hv.le).trans h₁
  have hJ₂ : square w (operate w J₂ v) ≤ E₂ := (hs_apply w hw J₂ v hv.le).trans h₂
  have hr (A : Shape) : operate w M v A - q * u A =
      (F A - q * u A) + (operate w J₂ v A - operate w J₁ v A) := by rw [he]; ring
  refine (projection_error w hw u (operate w M v) q hu hy).trans ?_
  simp_rw [hr]
  refine (mul_le_mul_right (square_add w _ _) 4).trans ?_
  calc
    _ ≤ 4 * (2 * E₃ + 2 * (2 * E₂ + 2 * E₁)) :=
      mul_le_mul_right (add_le_add (mul_le_mul_right h₃ _)
        (mul_le_mul_right ((square_sub w (operate w J₂ v) (operate w J₁ v)).trans
          (add_le_add (mul_le_mul_right hJ₂ _) (mul_le_mul_right hJ₁ _))) _)) _
    _ ≤ 4 * (4 * E₃ + 2 * (2 * E₂ + 2 * E₁)) := by gcongr; norm_num
    _ = _ := by ring

private theorem projectedOperate_smul (w : Shape → ℝ) (M : Shape → Shape → ℂ)
    (u v : Shape → ℂ) (c : ℂ) :
    projectedOperate w M u (fun A => c * v A) = fun A => c * projectedOperate w M u v A := by
  have he (A : Shape) : operate w M (fun A => c * v A) A = c * operate w M v A := by
    rw [operate, operate, ← tsum_mul_left]
    exact tsum_congr fun _ => by ring
  funext A
  simp only [projectedOperate]
  rw [show operate w M (fun A => c * v A) = (fun A => c * operate w M v A) from funext he,
    pair_smul_right]
  ring

theorem assemble_ball (w : Shape → ℝ) (hw : ∀ A, 0 ≤ w A) (M : Shape → Shape → ℂ)
    (u : Shape → ℂ) (R : ℝ≥0∞)
    (h : ∀ v, square w v = 1 → square w (projectedOperate w M u v) ≤ R)
    (v : Shape → ℂ) (hv : square w v ≤ 1) :
    square w (projectedOperate w M u v) ≤ R := by
  rcases eq_zero_or_pos (square w v) with hz | hp
  · have hz' (A : Shape) : (w A : ℂ) * v A = 0 := by
      have hpt := le_tsum (fun C => ENNReal.ofReal (w C) * ‖v C‖ₑ ^ 2) A
      change _ ≤ square w v at hpt
      rw [hz] at hpt
      rcases mul_eq_zero.mp (nonpos_iff_eq_zero.mp hpt) with hwA | hvA
      · have := ENNReal.ofReal_eq_zero.mp hwA
        simp [le_antisymm this (hw A)]
      · have := eq_zero_of_pow_eq_zero hvA
        simp [eNorm_eq_zero.mp this]
    have hf (A : Shape) : operate w M v A = 0 := by
      rw [operate]
      simp only [mul_right_comm _ _ (v _), hz', zero_mul, tsum_zero]
    simp [projectedOperate, hf, pairing, square]
  · let m := (square w v).toReal
    have hm : 0 < m := ENNReal.toReal_pos hp.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hv)
    have hmE : ENNReal.ofReal m = square w v :=
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hv)
    let a : ℂ := (Real.sqrt m : ℂ)
    have ha : ‖a‖ₑ ^ 2 = square w v := by
      change ‖(Real.sqrt m : ℂ)‖ₑ ^ 2 = _
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hm.le, hmE]
    let v₀ := fun i => a⁻¹ * v i
    have hne : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm).ne'
    have hv₀ : square w v₀ = 1 := by
      dsimp only [v₀]
      rw [square_smul, eNorm_inv, ← ENNReal.inv_pow, ha,
        ENNReal.inv_mul_cancel hp.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hv)]
      exact hne
    have hvrepr : v = fun i => a * v₀ i := by
      funext i
      simp only [v₀, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    nth_rw 1 [hvrepr]
    rw [projectedOperate_smul, square_smul, ha]
    exact (mul_le_mul_right (h v₀ hv₀) _).trans (mul_le_of_le_one_left' hv)

theorem unit_square {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site)
    (k : UnitAddTorus (Fin 6)) (hφ : 0 < phi L β k) :
    square (weight L β a) (fun A => normalizedMark L β k A.1) = 1 := by
  rw [square, square_sum hβ (normalizedMark L β k)]
  · exact Auxiliary265.nsq_normalizedMark hβ k hφ
  · intro A
    simp only [rep, normalizedMark, Auxiliary77.mark_translate, norm_div, norm_mul, Auxiliary77.phase_norm, one_mul]

private theorem anchored_pairing {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site)
    (k : UnitAddTorus (Fin 6)) (u y : Set Site → ℂ)
    (huz : ∀ A z, u (shift A z).1 = mFourier z k * u A.1)
    (hyz : ∀ A z, y (shift A z).1 = mFourier z k * y A.1)
    (hus : sqIntegrable (weight L β a) (fun A => u A.1))
    (hys : sqIntegrable (weight L β a) (fun A => y A.1)) :
    pairing (weight L β a) (fun A => u A.1) (fun A => y A.1) = clusterInner L β u y := by
  unfold clusterInner
  rw [shape_integral hβ (a := a)]
  · unfold pairing
    exact tsum_congr fun A => by ring
  · intro A
    rw [rep, huz, hyz, map_mul, ← mFourier_neg]
    have he : mFourier (-(-a A)) k * mFourier (-a A) k = 1 := by
      rw [← mFourier_add, neg_add_cancel, mFourier_zero]
      rfl
    linear_combination (conj (u A.1) * y A.1) * he
  · apply Summable.of_nonneg_of_le (fun A => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) _
      (hus.add hys)
    intro A
    rw [norm_mul, Complex.norm_conj, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    nlinarith [sq_nonneg (‖u A.1‖ - ‖y A.1‖)]

private theorem operate_mixed_shift {L : ℕ} {β : ℝ≥0} (hG : 0 < flowG L β)
    (w : Shape → ℝ) (k : UnitAddTorus (Fin 6)) (v : Shape → ℂ) (A : Shape) (z : Site) :
    operate w (mixed L β k) v (shift A z) = mFourier z k * operate w (mixed L β k) v A := by
  rw [operate, operate, ← tsum_mul_left]
  apply tsum_congr
  intro C
  have hz := mixed_covariant hG k A C z 0
  rw [Auxiliary77.shift_zero, sub_zero] at hz
  rw [hz]
  ring

private theorem covariant_energy {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Shape → Site) (k : UnitAddTorus (Fin 6)) (u y : Set Site → ℂ)
    (huz : ∀ A z, u (shift A z).1 = mFourier z k * u A.1)
    (hyz : ∀ A z, y (shift A z).1 = mFourier z k * y A.1) :
    (∑' A, ENNReal.ofReal (weight L β a A) * ‖y A.1 - clusterInner L β u y * u A.1‖ₑ ^ 2) =
      volumeBiased L β (fun A => ‖y A - clusterInner L β u y * u A‖ₑ ^ 2) := by
  apply square_sum hβ (fun A => y A - clusterInner L β u y * u A)
  intro A
  rw [rep, hyz, huz, mul_left_comm (clusterInner L β u y), ← mul_sub, norm_mul, Auxiliary77.phase_norm, one_mul]

private theorem scaled_projected_nsq {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (k : UnitAddTorus (Fin 6)) (Bf : Set Site → ℂ) :
    let c : ℂ := (flowG L β : ℂ) ^ 2
    let u := normalizedMark L β k
    let y := fun A => c * Bf A
    Auxiliary265.nsq L β (fun A => y A - clusterInner L β u y * u A) =
      ENNReal.ofReal (flowG L β ^ 4) *
        Auxiliary265.nsq L β (fun A => Bf A - markProjection L β k Bf A) := by
  intro c u y
  have hEq : (fun A => y A - clusterInner L β u y * u A) =
      fun A => c * (Bf A - markProjection L β k Bf A) := by
    funext A
    change c * Bf A - clusterInner L β u (fun A => c * Bf A) * u A =
      c * (Bf A - clusterInner L β u Bf * u A)
    rw [Auxiliary265.inner_const_mul_right]
    ring
  rw [hEq, Auxiliary265.nsq_const_mul hβ]
  congr 1
  change ‖(flowG L β : ℂ) ^ 2‖ₑ ^ 2 = _
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hG.le]
  congr 1
  ring

theorem projected_shape {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (a : Shape → Site) (k : UnitAddTorus (Fin 6)) (hφ : 0 < phi L β k)
    (f : Set Site → ℂ) (hf : IsCovariant k f)
    (hf2 : sqIntegrable (weight L β a) (fun C => f C.1))
    (hM : ∀ A C, ‖mixed L β k A C‖ ≤ 1)
    (hblock : ∀ A : Shape, volumeBiasedComplex L β (fun _ C =>
      finLift (fun D => if h : D.Nonempty then mixed L β k A ⟨D, h⟩ * f D else 0) C) =
        (flowG L β ^ 2 : ℂ) * markedBlock L β (fun _ _ _ _ => 1) f A.1) :
    square (weight L β a)
      (projectedOperate (weight L β a) (mixed L β k) (fun A => normalizedMark L β k A.1) (fun A => f A.1)) =
      ENNReal.ofReal (flowG L β ^ 4) * volumeBiased L β (fun A =>
        ‖markedBlock L β (fun _ _ _ _ => 1) f A -
          markProjection L β k (markedBlock L β (fun _ _ _ _ => 1) f) A‖ₑ ^ 2) := by
  let u := normalizedMark L β k
  let c : ℂ := (flowG L β : ℂ) ^ 2
  let Bf := markedBlock L β (fun _ _ _ _ => 1) f
  let y := fun A => c * Bf A
  let w := weight L β a
  let v := fun A : Shape => f A.1
  have hy (A : Shape) : operate w (mixed L β k) v A = y A.1 :=
    block_shape hβ hG a k f hf hf2 hM hblock A
  have hyz (A : Shape) (z : Site) : y (shift A z).1 = mFourier z k * y A.1 :=
    (hy (shift A z)).symm.trans ((operate_mixed_shift hG w k v A z).trans
      (congrArg (mFourier z k * ·) (hy A)))
  have huz (A : Shape) (z : Site) : u (shift A z).1 = mFourier z k * u A.1 := by
    simp only [u, normalizedMark, Auxiliary77.mark_translate, mul_div_assoc]
  have hys : sqIntegrable w (fun A => y A.1) := by
    rw [← show operate w (mixed L β k) v = (fun A => y A.1) from funext hy]
    exact (Auxiliary77.output_l2_bound (fun _ => ENNReal.toReal_nonneg) (Auxiliary77.weight_hasSum hβ a) hM hf2).1
  have hus := (weighted_square_eq (w := w) (f := fun A => u A.1) (fun _ => ENNReal.toReal_nonneg)
    (show square w (fun A => u A.1) ≠ ⊤ by rw [unit_square hβ a k hφ]; simp)).1
  have hp := anchored_pairing hβ a k u y huz hyz hus hys
  have hpoint (A : Shape) : projectedOperate w (mixed L β k) (fun A => u A.1) v A =
      y A.1 - clusterInner L β u y * u A.1 := by
    unfold projectedOperate
    rw [show operate w (mixed L β k) v = (fun A => y A.1) from funext hy, hp]
  exact (congrArg (square w) (funext hpoint)).trans
    ((covariant_energy hβ a k u y huz hyz).trans (scaled_projected_nsq hβ hG k Bf))

theorem energy_factor (w χ : ℝ) (hw : 0 ≤ w) (hχ : 0 ≤ χ)
    (n : ℕ) (hn : n ≠ 0) (z : ℂ) :
    ENNReal.ofReal (w * χ / (n : ℝ)^2) * ‖(n : ℂ) * z‖ₑ ^ 2 =
      ENNReal.ofReal χ * (ENNReal.ofReal w * ‖z‖ₑ ^ 2) := by
  simp only [← ofReal_norm, norm_mul, Complex.norm_natCast]
  rw [← ENNReal.ofReal_pow (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg z)),
    ← ENNReal.ofReal_pow (norm_nonneg z),
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hw hχ) (sq_nonneg _)),
    ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul hχ]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  congr 1
  field_simp

end Auxiliary120

end Z6
