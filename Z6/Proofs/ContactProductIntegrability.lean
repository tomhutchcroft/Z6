module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.DeficitPositivityAux

/-!
# Integrability of the contact products in quadratic evolution

Dominate the exterior contact sum by charging each exterior site to its full cluster. The
normalized operators preserve boundedness, so at most two powers of the root volume remain in any
of the four integrands.
-/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6
namespace Auxiliary871

private abbrev Site := Fin 6 → ℤ

private theorem split_mass (L : ℕ) (β : ℝ≥0) (A : Finset Site) (k : ℕ) :
    (∫⁻ ω, ∑' x, ENNReal.ofReal (attachWeight L A x) * ((cluster ω x).encard : ℝ≥0∞) ^ k
      ∂percolationMeasure L β) =
      ∑' x, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β := by
  have hm (x : Site) : Measurable fun ω : Bond → Bool => ((cluster ω x).encard : ℝ≥0∞) ^ k :=
    (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).pow_const k
  rw [lintegral_tsum (f := fun x ω =>
    ENNReal.ofReal (attachWeight L A x) * ((cluster ω x).encard : ℝ≥0∞) ^ k)
    (fun x => (measurable_const.mul (hm x)).aemeasurable)]
  exact tsum_congr fun x => lintegral_const_mul _ (hm x)

private theorem full_mass {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A : Finset Site) (k : ℕ) :
    (∫⁻ ω, ∑' x, ENNReal.ofReal (attachWeight L A x) * ((cluster ω x).encard : ℝ≥0∞) ^ k
      ∂percolationMeasure L β) = A.card * volumeMoment L β k := by
  have hx (x : Site) :
      (∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) =
        volumeMoment L β k := by
    simpa only [zero_add, (add_left_injective x).encard_image, volumeMoment] using
      lintegral_cluster_add L β 0 x (fun K => (K.encard : ℝ≥0∞) ^ k)
  rw [split_mass]
  simp_rw [hx]
  rw [ENNReal.tsum_mul_right]
  congr 1
  have step : ∑' z, ENNReal.ofReal (interaction L z) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
      PercLib.Analysis.tsum_boxStep (by decide) hL, ENNReal.ofReal_one]
  have shift (a : Site) : ∑' x, ENNReal.ofReal (interaction L (x - a)) = 1 :=
    ((Equiv.subRight a).tsum_eq (fun z => ENNReal.ofReal (interaction L z))).trans step
  simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _),
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), shift, Finset.sum_const,
    nsmul_eq_mul, mul_one]

private theorem attachment_mass_le (L : ℕ) (β : ℝ≥0) (A : Finset Site) (k : ℕ) :
    attachMoment L β A k ≤
      ∫⁻ ω, ∑' x, ENNReal.ofReal (attachWeight L A x) * ((cluster ω x).encard : ℝ≥0∞) ^ k
        ∂percolationMeasure L β := by
  rw [split_mass]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective
    (Subtype.val_injective (p := fun x : Site => x ∉ A)) _)
  apply tsum_le_tsum
  intro x
  dsimp only [Function.comp_apply]
  apply mul_le_mul_right
  apply lintegral_mono
  intro ω
  dsimp only
  gcongr
  exact Auxiliary47.clusterOff_subset_cluster A ω x

-- Each exterior block contributes one term per site. The blocks are disjoint,
-- and closing bonds only shrinks the cluster at any such site.
private theorem exterior_mass_le (L : ℕ) (A : Finset Site) (ω : Bond → Bool) :
    (∑' B : clustersOff A ω, ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B) ≤
      ∑' x, ENNReal.ofReal (attachWeight L A x) * ((cluster ω x).encard : ℝ≥0∞) := by
  classical
  have block {B : Set Site} (hB : B ∈ clustersOff A ω) {x : Site} (hx : x ∈ B) :
      cluster (closeAt A ω) x = B := by
    obtain ⟨y, _, rfl⟩ := hB
    exact cluster_eq_of_mem hx
  have hd : (clustersOff A ω).PairwiseDisjoint id := by
    intro B hB C hC hne
    exact Set.disjoint_left.mpr fun _ hb hc =>
      hne ((block hB hb).symm.trans (block hC hc))
  let f := fun x => ENNReal.ofReal (attachWeight L A x) * ((cluster ω x).encard : ℝ≥0∞)
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective
    (Subtype.val_injective (p := fun x => x ∈ ⋃ B ∈ clustersOff A ω, id B)) f)
  rw [tsum_biUnion (f := f) hd]
  apply tsum_le_tsum
  intro B
  have hr : mergeRate L A B =
      ∑' x : (B : Set Site), ENNReal.ofReal (attachWeight L A x) := by
    rw [mergeRate, tsum_comm]
    apply tsum_congr
    intro x
    rw [Finset.tsum_subtype' A (fun a => ENNReal.ofReal (interaction L ((x : Site) - a))),
      attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]
  dsimp only [id_eq]
  rw [hr, mul_comm, ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro x
  apply mul_le_mul_right
  apply ENat.toENNReal_le.mpr
  apply Set.encard_le_encard
  refine (block B.property x.property).symm.subset.trans ?_
  apply cluster_mono
  intro e
  simp only [closeAt]
  split_ifs <;> simp

private theorem contact_integral_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    (f : Set Site → ℂ) {c : ℝ} (hf : ∀ K, ‖f K‖ ≤ c) :
    ‖∫ ω, ∑' B : clustersOff A ω,
      (((B : Set Site).encard : ℝ≥0∞).toReal : ℂ) * ((mergeRate L A B).toReal : ℂ) * f B
      ∂percolationMeasure L β‖ ≤ A.card * chiReal L β * c := by
  have hc := (norm_nonneg _).trans (hf ∅)
  have mass := full_mass hL β A 1
  simp only [pow_one, volumeMoment_one] at mass
  have hfin : (A.card : ℝ≥0∞) * susceptibility L β * ENNReal.ofReal c ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (susceptibility_lt_top hβ).ne)
      ENNReal.ofReal_ne_top
  apply le_trans (norm_integral_le_lintegral_norm _)
  refine le_trans (ENNReal.toReal_mono hfin ?_) ?_
  · rw [← mass, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [ofReal_norm]
    refine eNorm_tsum_le_tsum_eNorm.trans (le_trans ?_
      (mul_le_mul_left (exterior_mass_le L A ω) (ENNReal.ofReal c)))
    rw [← ENNReal.tsum_mul_right]
    apply tsum_le_tsum
    intro B
    dsimp only
    rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact mul_le_mul' (mul_le_mul' ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le)
      (ENNReal.ofReal_le_ofReal (hf B))
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hc,
      chiReal_coe]

-- This handles empty clusters and vanishing normalizers as well.
private theorem normalize {a x c : ℝ} (g : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : x ≤ a * c) : ‖g * a‖⁻¹ * x ≤ ‖g‖⁻¹ * c := by
  rw [norm_mul, Real.norm_of_nonneg ha, mul_inv]
  calc
    _ ≤ ‖g‖⁻¹ * a⁻¹ * (a * c) := by gcongr
    _ = ‖g‖⁻¹ * ((a⁻¹ * a) * c) := by ring
    _ ≤ ‖g‖⁻¹ * (1 * c) := by gcongr; exact inv_mul_le_one
    _ = _ := by rw [one_mul]

private theorem contact_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → ℂ) {c : ℝ} (hf : ∀ K, ‖f K‖ ≤ c) (K : Set Site) :
    ‖contactOperator L β f K‖ ≤ ‖flowG L β‖⁻¹ * c := by
  have hc := (norm_nonneg _).trans (hf ∅)
  by_cases hK : K.Finite
  · obtain ⟨A, rfl⟩ := hK.exists_finset_coe
    rw [contactOperator, finLift_coe, norm_mul, norm_inv, Complex.norm_real,
      mul_assoc (flowG L β), mul_comm (chiReal L β)]
    have hχ : 0 ≤ chiReal L β := by rw [chiReal_coe]; exact ENNReal.toReal_nonneg
    exact normalize _ (by positivity) hc (contact_integral_bound hL hβ A f hf)
  · simp only [contactOperator, finLift, hK, dite_false, norm_zero]
    positivity

private theorem centered_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (b : ℝ) (K : Set Site) :
    ‖finLift (fun A => attachRate L β k A - b) K‖ ≤ ‖flowG L β‖⁻¹ + ‖b‖ := by
  by_cases hK : K.Finite
  · obtain ⟨A, rfl⟩ := hK.exists_finset_coe
    have ht := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp : (A.card : ℝ≥0∞) ≠ ⊤) (volumeMoment_lt_top hβ k).ne)
      ((attachment_mass_le L β A k).trans_eq (full_mass hL β A k))
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at ht
    rw [finLift_coe]
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    rw [attachRate, norm_div, Real.norm_of_nonneg ENNReal.toReal_nonneg, div_eq_inv_mul,
      mul_assoc (flowG L β)]
    simpa only [mul_one] using normalize (flowG L β)
      (a := (A.card : ℝ) * (volumeMoment L β k).toReal) (by positivity)
      zero_le_one (by simpa only [mul_one] using ht)
  · simp only [finLift, hK, dite_false, norm_zero]
    positivity

private theorem fourier_bound (θ : UnitAddTorus (Fin 6)) (K : Set Site) :
    ‖fourierMark θ K‖ ≤ 1 := by
  classical
  by_cases hK : K.Finite
  · obtain ⟨A, rfl⟩ := hK.exists_finset_coe
    rw [fourierMark, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast, Finset.tsum_subtype' A (fun x => mFourier x θ)]
    refine le_trans ?_ (inv_mul_le_one (a := (A.card : ℝ)))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ x ∈ A, ‖mFourier x θ‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ A, (1 : ℝ) := Finset.sum_le_sum fun x _ =>
        ((mFourier x).norm_coe_le_norm θ).trans_eq mFourier_norm
      _ = _ := by simp
  · simp [fourierMark, Set.Infinite.encard_eq hK]

private theorem residual_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (K : Set Site) :
    ‖markResidual L β θ K‖ ≤ ‖flowG L β‖⁻¹ + ‖markRayleigh L β θ‖ := by
  unfold markResidual
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · simpa only [mul_one] using contact_bound hL hβ _ (fourier_bound θ) K
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (fourier_bound θ K)

variable {V : Type} [NormedAddCommGroup V] [CompleteSpace V] [SecondCountableTopology V]
  [MeasurableSpace V] [BorelSpace V]

-- The finite root clusters give a countable partition up to a null set.
private theorem cluster_meas {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → V) :
    AEStronglyMeasurable (fun ω => F (cluster ω 0)) (percolationMeasure L β) := by
  classical
  let g (A : Finset Site) := {ω : Bond → Bool | cluster ω 0 = (A : Set Site)}.indicator
    (fun _ => F A)
  have hg (A : Finset Site) : Measurable (g A) :=
    measurable_const.indicator (measurableSet_cluster_eq _ _)
  have hs : Measurable (fun ω => ∑' A, g A ω) := Measurable.tsum hg
  refine hs.aestronglyMeasurable.congr ?_
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  have hfin : (cluster ω 0).Finite := Set.encard_ne_top_iff.mp (by
    intro he
    exact hω (by rw [he]; rfl))
  obtain ⟨A, hA⟩ := hfin.exists_finset_coe
  rw [tsum_eq_single A]
  · simp [g, ← hA]
  · intro B hB
    exact Set.indicator_of_notMem (fun he => hB
      (Finset.coe_injective ((show cluster ω 0 = (B : Set Site) from he).symm.trans hA.symm))) _

private theorem integrable_of_volume_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → V) (k : ℕ) (c : ℝ)
    (h : ∀ K, ‖F K‖ ≤ (K.encard : ℝ≥0∞).toReal ^ k * c) :
    Integrable (fun ω => F (cluster ω 0)) (percolationMeasure L β) := by
  have hi := integrable_toReal_of_lintegral_ne_top
    (measurable_encard_cluster.pow_const k).aemeasurable (volumeMoment_lt_top hβ k).ne
  refine (hi.mul_const c).mono' (cluster_meas hβ F) (Filter.Eventually.of_forall fun ω => ?_)
  simpa only [ENNReal.toReal_pow] using h (cluster ω 0)

end Auxiliary871

set_option linter.unusedVariables false in
theorem mark_variance_evolution_c6 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let Site := Fin 6 → ℤ
    let N := markResidual L β θ
    let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)
    let loss := fun A C => finLift (fun A' => finLift (fun C' =>
      ℓ A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A
    let far := E (fun A C => ‖N C‖ₑ * loss A C)
    let near := E (fun A C => ‖N A‖ₑ * (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss A C ^ 2)
    Integrable (fun ω =>
      let A := cluster ω 0
      (((A.encard : ℝ≥0∞).toReal : ℂ) * (conj (N A) * contactOperator L β N A)))
      (percolationMeasure L β) := by
  intro Site N Avar E ℓ loss far near sq
  let c := ‖flowG L β‖⁻¹ + ‖markRayleigh L β θ‖
  have hn : ∀ K, ‖N K‖ ≤ c := Auxiliary871.residual_bound hL hβ θ
  have ht := Auxiliary871.contact_bound hL hβ N hn
  refine Auxiliary871.integrable_of_volume_bound hβ
    (fun A => ((A.encard : ℝ≥0∞).toReal : ℂ) * (conj (N A) * contactOperator L β N A))
    1 (c * (‖flowG L β‖⁻¹ * c)) ?_
  intro A
  rw [pow_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hn A) (ht A) (norm_nonneg _) ((norm_nonneg _).trans (hn A)))
    ENNReal.toReal_nonneg

set_option linter.unusedVariables false in
theorem second_attachment_variance_evolution_c7 {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
    let Z := normalizedVolume L β
    let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    let cross₁ := fun A => n₂ A * n₁ A
    let quad := fun A => n₂ A * Tn₂ A
    let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
    (∀ f ∈ ({cross₁, quad, cross₂} : Set (Set Site → ℝ)),
      Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal * f (cluster ω 0))
        (percolationMeasure L β)) := by
  intro Site n₁ n₂ Tn₂ Z eta E ℓ loss near far far₁ sq cross₁ quad cross₂ f hf
  let c₁ := ‖flowG L β‖⁻¹ + ‖(1 : ℝ)‖
  let c₂ := ‖flowG L β‖⁻¹ + ‖volumeBiasedReal L β (finLift (attachRate L β 2))‖
  let t := ‖flowG L β‖⁻¹ * c₂
  have h₁ : ∀ K, ‖n₁ K‖ ≤ c₁ := Auxiliary871.centered_bound hL hβ 1 1
  have h₂ : ∀ K, ‖n₂ K‖ ≤ c₂ :=
    Auxiliary871.centered_bound hL hβ 2 (volumeBiasedReal L β (finLift (attachRate L β 2)))
  have ht (K) : ‖Tn₂ K‖ ≤ t := by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans
      (Auxiliary871.contact_bound hL hβ (fun C => (n₂ C : ℂ))
        (c := c₂) (fun C => by rw [Complex.norm_real]; exact h₂ C) K)
  have hc₂ : 0 ≤ c₂ := (norm_nonneg _).trans (h₂ ∅)
  have ht₀ : 0 ≤ t := (norm_nonneg _).trans (ht ∅)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl
  · refine Auxiliary871.integrable_of_volume_bound hβ
      (fun A => (A.encard : ℝ≥0∞).toReal * cross₁ A) 1 (c₂ * c₁) ?_
    intro A
    simp only [cross₁, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, pow_one]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h₂ A) (h₁ A) (norm_nonneg _) hc₂)
      ENNReal.toReal_nonneg
  · refine Auxiliary871.integrable_of_volume_bound hβ
      (fun A => (A.encard : ℝ≥0∞).toReal * quad A) 1 (c₂ * t) ?_
    intro A
    simp only [quad, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, pow_one]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h₂ A) (ht A) (norm_nonneg _) hc₂)
      ENNReal.toReal_nonneg
  · refine Auxiliary871.integrable_of_volume_bound hβ
      (fun A => (A.encard : ℝ≥0∞).toReal * cross₂ A) 2 (t * (‖zetaReal L β‖⁻¹ * c₁)) ?_
    intro A
    simp only [cross₂, Z, normalizedVolume, norm_mul, norm_div,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    calc
      _ ≤ (A.encard : ℝ≥0∞).toReal *
          (t * ((A.encard : ℝ≥0∞).toReal / ‖zetaReal L β‖ * c₁)) := by
        gcongr
        · exact ht A
        · exact h₁ A
      _ = _ := by ring

end Z6
