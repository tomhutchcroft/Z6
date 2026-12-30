module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw

import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import PercLib.Percolation.Bond.MomentDerivatives
import Z6.Evolution.AlternatingClusterKernel
import Z6.Evolution.PhiBounds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.FourierMarkNorm

/-!
# Unnormalized Fourier residual evolution

Quadratic expansion at a merger and orthogonality of the projected mark.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary875

/-- The change of the squared residual upon merging two clusters. -/
theorem merger_square (u v l : ℂ) :
    ‖u + v - l‖ ^ 2 - ‖u‖ ^ 2 - ‖v‖ ^ 2 =
      2 * (conj u * v).re - 2 * (conj u * l).re - 2 * (conj v * l).re + ‖l‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
  ring

abbrev Site := Fin 6 → ℤ

theorem mark_denominator_ne {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    clusterAverageReal L b (finLift fun A => ‖∑ x ∈ A, mFourier x θ‖^2) ≠ 0 := by
  have hp := phi_bounds_of_inputs (fun _ _ h θ => fourier_mark_norm h θ) hL hb θ
  have hpos := hp.2.2.1.trans_le hp.2.2.2
  rw [← fourier_mark_norm hb θ, volumeBiasedReal] at hpos
  have he (A : Set Site) : (A.encard : ℝ≥0∞).toReal *
      ‖(((A.encard : ℝ≥0∞).toReal : ℂ))⁻¹ * ∑' x : A, mFourier (x : Site) θ‖ ^ 2 =
      finLift (fun B => ‖∑ y ∈ B, mFourier y θ‖^2) A / (A.encard : ℝ≥0∞).toReal := by
    by_cases h : A.Finite
    · obtain ⟨B, rfl⟩ := h.exists_finset_coe
      simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
        Finset.tsum_subtype' B (fun y => mFourier y θ), finLift_coe, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_natCast, mul_pow, inv_pow, div_eq_mul_inv]
      by_cases hn : (B.card : ℝ) = 0 <;> field_simp [hn]
    · simp [Set.encard_eq_top_iff.mpr h, finLift, h]
  simp_rw [he] at hpos
  intro hz
  change (∫ ω, _ ∂percolationMeasure L b) = 0 at hz
  rw [hz, zero_div] at hpos
  exact lt_irrefl _ hpos

/-- Orthogonality of a residual with the per-vertex weight. -/
theorem projected_inner {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F s : Ω → ℂ) (a : Ω → ℝ) (hd : (∫ ω, ‖F ω‖ ^ 2 / a ω ∂μ) ≠ 0)
    (hF : Integrable (fun ω => ‖F ω‖ ^ 2 / a ω) μ)
    (hs : Integrable (fun ω => (conj (F ω) * s ω) / (a ω : ℂ)) μ) :
    let α := (∫ ω, (conj (F ω) * s ω) / (a ω : ℂ) ∂μ) /
      ((∫ ω, ‖F ω‖ ^ 2 / a ω ∂μ : ℝ) : ℂ)
    Integrable (fun ω => conj (s ω - α * F ω) * F ω / (a ω : ℂ)) μ ∧
      (∫ ω, conj (s ω - α * F ω) * F ω / (a ω : ℂ) ∂μ) = 0 := by
  let d := fun ω => ‖F ω‖ ^ 2 / a ω
  let c := fun ω => conj (F ω) * s ω / (a ω : ℂ)
  let α := (∫ ω, c ω ∂μ) / ((∫ ω, d ω ∂μ : ℝ) : ℂ)
  change Integrable _ μ ∧ _ = 0
  have he (ω : Ω) : conj (s ω - α * F ω) * F ω / (a ω : ℂ) =
      conj (c ω - α * (d ω : ℂ)) := by
    simp only [map_sub, map_mul, map_div₀, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
      RingHom.id_apply, d, c, Complex.ofReal_div, Complex.ofReal_pow]
    rw [← Complex.conj_mul', map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hd' : Integrable (fun ω => α * (d ω : ℂ)) μ :=
    (hF.ofReal (𝕜 := ℂ)).const_mul α
  have hc : Integrable (fun ω => c ω - α * (d ω : ℂ)) μ := hs.sub hd'
  change Integrable (fun ω => conj (s ω - α * F ω) * F ω / (a ω : ℂ)) μ ∧
    (∫ ω, conj (s ω - α * F ω) * F ω / (a ω : ℂ) ∂μ) = 0
  simp_rw [he]
  constructor
  · exact RCLike.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hc
  rw [integral_conj, integral_sub hs hd', integral_const_mul, integral_complex_ofReal]
  suffices (∫ ω, c ω ∂μ) - α * ((∫ ω, d ω ∂μ : ℝ) : ℂ) = 0 by simpa only [map_zero] using congrArg (conj : ℂ → ℂ) this
  have hd' : ((∫ ω, d ω ∂μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
  simp [α, hd']

theorem lift_square (f : Finset Site → ℂ) (A : Set Site) :
    finLift (fun B => ‖f B‖^2) A = ‖finLift f A‖^2 := by
  by_cases h : A.Finite <;> simp [finLift, h]

theorem lift_affine (s F : Finset Site → ℂ) (z : ℂ) (A : Set Site) :
    finLift (fun B => s B - z * F B) A = finLift s A - z * finLift F A := by
  by_cases h : A.Finite <;> simp [finLift, h]

private theorem weight_row {L : ℕ} (hL : 1 ≤ L) (A : Finset Site) :
    (∑' x, ENNReal.ofReal (attachWeight L A x)) = A.card := by
  have hrow := fun a : Site => Auxiliary2965.rate_row L a hL
  simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _),
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    hrow, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem complex_toReal_eNorm (p : ℝ≥0∞) : ‖(p.toReal : ℂ)‖ₑ ≤ p := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

private theorem off_first (L : ℕ) (β : ℝ≥0) (U : Finset Site) (x : Site) :
    offMoment L β U 1 x = ∑' y, twoPointOff L β U x y := by
  classical
  let I := fun y => {ω | y ∈ clusterOff U ω x}
  have hm y : MeasurableSet (I y) := Auxiliary2966.off_measurable U x (measurableSet_mem y)
  have he ω : ((clusterOff U ω x).encard : ℝ≥0∞) =
      ∑' y, (I y).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    rw [PercLib.Probability.encard_eq_tsum_indicator]
    refine tsum_congr fun y => ?_
    by_cases hy : y ∈ clusterOff U ω x <;> simp [I, hy]
  simp only [offMoment, pow_one, he, lintegral_tsum (fun y =>
    (measurable_const.indicator (hm y)).aemeasurable)]
  exact tsum_congr fun y => by rw [lintegral_indicator_const (hm y), one_mul]; rfl

theorem attachment_bound {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (A U : Finset Site) :
    ‖∑' x : Site, (attachWeight L A x : ℂ) *
        ∑' z : Site, ((twoPointOff L β U x z).toReal : ℂ) * mFourier z θ‖ₑ ≤
        A.card * susceptibility L β := by
  have hmark (z : Site) : ‖mFourier z θ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Auxiliary23.norm_mFourier_apply_le θ z)
  have hrow (x : Site) :
      ‖∑' z : Site, ((twoPointOff L β U x z).toReal : ℂ) * mFourier z θ‖ₑ ≤
        susceptibility L β := by
    refine (tsum_of_eNorm_bounded (CompleteLattice.summable (f := twoPointOff L β U x)).hasSum
      (fun z => ?_)).trans ?_
    · rw [eNorm_mul]
      exact (mul_le_mul' (complex_toReal_eNorm _) (hmark z)).trans (mul_one _).le
    rw [← off_first]
    by_cases hx : x ∈ U
    · rw [offMoment_of_mem L β hx one_ne_zero]
      exact zero_le
    · exact Auxiliary49.offMoment_one_le_susceptibility L β U x hx
  rw [← weight_row hL A, ← ENNReal.tsum_mul_right]
  apply tsum_of_eNorm_bounded CompleteLattice.summable.hasSum
  intro x
  rw [eNorm_mul]
  apply mul_le_mul' _ (hrow x)
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (attachWeight_nonneg ..)]

theorem measurable_lift_set {E : Type*} [MeasurableSpace E] [Zero E] (f : Finset Site → E) :
    Measurable (finLift f) := Auxiliary52.meas_finLift f

theorem integrable_lift_div_card {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {E : Type*} [RCLike E] (f : Finset Site → E)
    (k : ℕ) (c : ℝ≥0∞) (hc : c ≠ ⊤) (h : ∀ A : Finset Site, A.Nonempty → ‖f A‖ₑ ≤ c * (A.card : ℝ≥0∞) ^ k) :
    Integrable (fun ω => finLift f (cluster ω 0) / (((cluster ω 0).encard : ℝ≥0∞).toReal : E))
      (percolationMeasure L β) := by
  constructor
  · apply Measurable.aestronglyMeasurable
    exact ((measurable_lift_set f).comp (Bridge.measurable_cluster 0)).div
      (RCLike.continuous_ofReal.measurable.comp (ENNReal.measurable_toReal.comp measurable_encard_cluster))
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ω => c * ((cluster ω 0).encard : ℝ≥0∞) ^ k) ?_) ?_
  · filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have hf := Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hω)
    obtain ⟨A, hA⟩ := hf.exists_finset_coe
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨0, by
      change (0 : Site) ∈ (A : Set Site)
      rw [hA]
      exact mem_cluster_self _ _⟩
    change ‖finLift f (cluster ω 0) / (_ : E)‖ₑ ≤ c * ((cluster ω 0).encard : ℝ≥0∞) ^ k
    rw [← hA, finLift_coe]
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]
    refine le_trans ?_ (h A (Finset.card_pos.mp hpos))
    rw [← ofReal_norm, ← ofReal_norm, norm_div, RCLike.norm_ofReal, abs_of_nonneg (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_le_of_lt hpos)
  · rw [lintegral_const_mul c (measurable_encard_cluster.pow_const k)]
    exact ENNReal.mul_lt_top hc.lt_top (volumeMoment_lt_top hβ k)

theorem off_event_meas (A B : Finset Site) :
    MeasurableSet {ω | (B : Set Site) ∈ clustersOff A ω} := by
  have heq : {ω | (B : Set Site) ∈ clustersOff A ω} =
      ⋃ x : {x : Site // x ∉ A}, {ω | cluster (closeAt A ω) x = (B : Set Site)} := by
    ext ω
    simp [clustersOff, eq_comm, and_comm]
  rw [heq]
  exact MeasurableSet.iUnion fun x => (measurableSet_cluster_eq x B).preimage (measurable_closeAt A)

theorem off_finite_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [T2Space E]
    (A : Finset Site) (ω : Bond → Bool) (f : Set Site → E) (hf : ∀ B, ¬B.Finite → f B = 0) :
    (∑' B : clustersOff A ω, f B) = ∑' B : Finset Site, (clustersOff A ω).indicator f B := by
  classical
  rw [tsum_subtype]
  have h : Function.support ((clustersOff A ω).indicator f) ⊆ {B : Set Site | B.Finite} := by
    intro B hm
    by_contra hi
    exact hm (by simp [Set.indicator_apply, hf B hi])
  exact (tsum_subtype_eq_of_support_subset h).symm.trans
    ((OrderIso.finsetSetFinite (α := Site)).toEquiv.tsum_eq _).symm

theorem measurable_off_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [PolishSpace E] [ContinuousAdd E]
    [MeasurableSpace E] [BorelSpace E] (A : Finset Site) (f : Set Site → E) (hf : ∀ B, ¬B.Finite → f B = 0) :
    Measurable (fun ω => ∑' B : clustersOff A ω, f B) := by
  classical
  simp_rw [off_finite_sum A _ f hf]
  exact Measurable.tsum fun B => (measurable_const.ite (off_event_meas A B) measurable_const)

theorem exterior_row_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    (f : Finset Site → ℂ) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hf : ∀ B : Finset Site, B.Nonempty → ‖f B‖ₑ ≤ c * (B.card : ℝ≥0∞) ^ 2) :
    let t := fun ω (B : clustersOff A ω) => ((mergeRate L A B).toReal : ℂ) * finLift f B
    let μ := percolationMeasure L β
    (∀ᵐ ω ∂μ, Summable (t ω)) ∧ Integrable (fun ω => ∑' B, t ω B) μ ∧
      ‖∫ ω, ∑' B, t ω B ∂μ‖ₑ ≤ c * (A.card * volumeMoment L β 2) := by
  intro t μ
  let v := fun ω => ∑' B : clustersOff A ω, (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L A B
  have hv := Auxiliary49.measurable_pair_sum_off L A
  have hbound (ω) (B : clustersOff A ω) :
      ‖t ω B‖ₑ ≤ c * ((B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L A B) := by
    obtain ⟨x, _, hx⟩ := B.2
    have hne : B.1.Nonempty := ⟨x, hx ▸ mem_cluster_self _ _⟩
    dsimp only [t]
    rw [eNorm_mul, mul_left_comm, ← mul_assoc]
    by_cases hfin : B.1.Finite
    · obtain ⟨S, hS⟩ := hfin.exists_finset_coe
      have hn : S.Nonempty := Finset.coe_nonempty.mp (hS ▸ hne)
      rw [← hS, finLift_coe]
      simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      simpa only [mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul' (complex_toReal_eNorm (mergeRate L A S)) (hf S hn)
    · simp [finLift, hfin]
  have hsum (ω) : (∑' B : clustersOff A ω, ‖t ω B‖ₑ) ≤ c * v ω := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum (hbound ω)
  have hsum' (ω) : ‖∑' B, t ω B‖ₑ ≤ c * v ω := eNorm_tsum_le_tsum_eNorm.trans (hsum ω)
  have hi : (∫⁻ ω, c * v ω ∂μ) ≤ c * (A.card * volumeMoment L β 2) := by
    rw [lintegral_const_mul c hv, Auxiliary49.lintegral_pair_sum_off_eq_attachMoment]
    exact mul_le_mul_right (Auxiliary49.attachMoment_le hL β A 2) _
  have ht : (∫⁻ ω, c * v ω ∂μ) < ⊤ := hi.trans_lt
    (ENNReal.mul_lt_top hc.lt_top (ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hβ 2)))
  constructor
  · filter_upwards [ae_lt_top' ((measurable_const.mul hv).aemeasurable) ht.ne] with ω hω
    exact (tsum_eNorm_ne_top_iff_summable_norm.mp ((hsum ω).trans_lt hω).ne).of_norm
  constructor
  · refine ⟨(measurable_off_sum A (fun B => ((mergeRate L A B).toReal : ℂ) * finLift f B) ?_).aestronglyMeasurable, (lintegral_mono hsum').trans_lt ht⟩
    intro B hB
    simp [finLift, hB]
  · exact (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono hsum').trans hi)

theorem exterior_condition {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (P : Set Site → Set Site → ℝ≥0∞)
    (hm : ∀ A : Finset Site, Measurable fun ω => ∑' B : clustersOff A ω, P A B) :
    (∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, P (cluster ω 0) B
      ∂percolationMeasure L β) =
      ∑' A : Finset Site, percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        ∫⁻ ω, ∑' B : clustersOff A ω, P A B ∂percolationMeasure L β := by
  classical
  let μ := percolationMeasure L β
  let Q (A : Finset Site) (ω) := ∑' B : clustersOff A ω, P A B
  let I (A : Finset Site) := {ω | cluster ω 0 = (A : Set Site)}
  have hI A : MeasurableSet (I A) := measurableSet_cluster_eq 0 A
  have he := ae_eq_tsum_indicator_cluster hβ
    (fun ω K => ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ K}, P K B)
  rw [lintegral_congr_ae he, lintegral_tsum]
  · refine tsum_congr fun A => ?_
    have hrow (ω) : (I A).indicator (fun η =>
        ∑' B : {B : Set Site // B ∈ clusters η ∧ B ≠ (A : Set Site)}, P A B) ω =
        Q A (closeAt A ω) * (I A).indicator (fun _ => 1) ω := by
      by_cases hw : ω ∈ I A
      · simp only [hw, Set.indicator_of_mem, mul_one, Q]
        rw [Auxiliary49.clustersOff_closeAt, Auxiliary49.clustersOff_eq_of_root_cluster_eq ω A hw]
        rfl
      · simp [hw]
    change (∫⁻ ω, (I A).indicator _ ω ∂μ) = _
    rw [lintegral_congr hrow]
    rw [Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β A 0
      (fun _ hE => cluster_conditioning_indep L β A 0 hE) (Q A) (hm A), mul_comm]
    congr 1
    apply lintegral_congr
    intro ω
    dsimp only [Q]
    rw [Auxiliary49.clustersOff_closeAt]
  · intro A
    apply AEMeasurable.congr ((hm A).indicator (hI A)).aemeasurable
    filter_upwards with ω
    by_cases hw : ω ∈ I A
    · change (I A).indicator _ ω = (I A).indicator _ ω
      simp only [Set.indicator_of_mem hw]
      rw [Auxiliary49.clustersOff_eq_of_root_cluster_eq ω A hw]
      rfl
    · exact (Set.indicator_of_notMem hw _).trans (Set.indicator_of_notMem hw _).symm

theorem card_ge_one {A : Finset Site} (hA : A.Nonempty) : 1 ≤ (A.card : ℝ≥0∞) := by
  exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr hA)

theorem pair_bracket_finite {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Finset Site → Finset Site → ℝ≥0∞)
    (k : ℕ) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hf : ∀ (A B : Finset Site), A.Nonempty → B.Nonempty →
      f A B ≤ c * (A.card : ℝ≥0∞) ^ k * (B.card : ℝ≥0∞) ^ 2) :
    rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
        finLift (fun A' => finLift (f A') B) A) < ⊤ := by
  let P := fun A B : Set Site => mergeRate L A B * finLift (fun A' => finLift (f A') B) A
  let μ := percolationMeasure L β
  have hmeas (A : Finset Site) : Measurable (fun ω => ∑' B : clustersOff A ω, P A B) := by
    apply measurable_off_sum
    intro B hi
    simp [P, finLift, hi]
  have he (A : Finset Site) : (∫⁻ ω, ∑' B : clustersOff A ω, P A B ∂μ) ≤
      c * volumeMoment L β 2 * (A.card : ℝ≥0∞) ^ (k+1) := by
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp [P, mergeRate]
    have hterm (ω) (B : clustersOff A ω) :
        P A B ≤ (c * (A.card : ℝ≥0∞) ^ k) * ((B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L A B) := by
      dsimp only [P]
      rw [finLift_coe]
      by_cases hfin : B.1.Finite
      · obtain ⟨S,hS⟩ := hfin.exists_finset_coe
        obtain ⟨x, _, hx⟩ := B.2
        have hn : S.Nonempty := Finset.coe_nonempty.mp (show (S : Set Site).Nonempty by
          rw [hS, hx]; exact ⟨x, mem_cluster_self _ _⟩)
        rw [← hS, finLift_coe]
        simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
        simpa only [mul_comm, mul_assoc, mul_left_comm] using
          mul_le_mul_right (hf A S hA hn) (mergeRate L A S)
      · simp [finLift, hfin]
    calc
      _ ≤ ∫⁻ ω, (c * (A.card : ℝ≥0∞) ^ k) *
          ∑' B : clustersOff A ω, (B.1.encard : ℝ≥0∞) ^ 2 * mergeRate L A B ∂μ := by
        apply lintegral_mono
        intro ω
        dsimp only
        rw [← ENNReal.tsum_mul_left]
        exact tsum_le_tsum (hterm ω)
      _ = _ * attachMoment L β A 2 := by
        rw [lintegral_const_mul _ (Auxiliary49.measurable_pair_sum_off L A),
          Auxiliary49.lintegral_pair_sum_off_eq_attachMoment]
      _ ≤ _ := by
        simpa only [pow_succ, mul_comm, mul_assoc, mul_left_comm] using
          mul_le_mul_right (Auxiliary49.attachMoment_le hL β A 2) (c * (A.card : ℝ≥0∞) ^ k)
  have hmass := lintegral_comp_cluster_eq_tsum hβ
    (fun A => c * volumeMoment L β 2 * (A.encard : ℝ≥0∞) ^ (k + 1))
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at hmass
  unfold rootBracket
  calc
    _ ≤ ∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        P (cluster ω 0) B ∂μ := by
      apply lintegral_mono
      intro ω
      apply ENNReal.div_le_of_le_mul
      exact le_mul_of_one_le_right' (by
        simpa using ENat.toENNReal_le.mpr (Set.one_le_encard_iff_nonempty.mpr ⟨0, mem_cluster_self ω 0⟩))
    _ = _ := exterior_condition hβ P hmeas
    _ ≤ _ := tsum_le_tsum (fun A => mul_le_mul_right (he A) (μ {ω | cluster ω 0 = (A : Set Site)}))
    _ = _ := hmass.symm
    _ = c * volumeMoment L β 2 * volumeMoment L β (k+1) := by
      rw [lintegral_const_mul _ (measurable_encard_cluster.pow_const _)]
      rfl
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hc.lt_top (volumeMoment_lt_top hβ 2))
      (volumeMoment_lt_top hβ _)

theorem sum_mark_bound (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    ‖∑ x ∈ A, mFourier x θ‖ₑ ≤ A.card := by
  refine (eNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ A, (1 : ℝ≥0∞) := by
      gcongr with x
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Auxiliary23.norm_mFourier_apply_le θ x)
    _ = _ := by simp

private theorem lift_mul_conj (n f : Finset Site → ℂ) (A : Set Site) :
    finLift (fun B => conj (n B) * f B) A = conj (finLift n A) * finLift f A := by
  by_cases hA : A.Finite <;> simp [finLift, hA]

theorem product_integrable {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n f : Finset Site → ℂ) (c d : ℝ≥0∞) (hc : c ≠ ⊤) (hd : d ≠ ⊤) (k : ℕ)
    (hn : ∀ A, ‖n A‖ₑ ≤ c * A.card)
    (hf : ∀ A : Finset Site, A.Nonempty → ‖f A‖ₑ ≤ d * (A.card : ℝ≥0∞) ^ k) :
    Integrable (fun ω => conj (finLift n (cluster ω 0)) * finLift f (cluster ω 0) /
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ)) (percolationMeasure L β) := by
  simp_rw [← lift_mul_conj]
  apply integrable_lift_div_card hβ _ (k+1) (c*d) (ENNReal.mul_ne_top hc hd)
  intro A hA
  rw [eNorm_mul, ← ofReal_norm (conj _), Complex.norm_conj, ofReal_norm]
  simpa only [mul_assoc, mul_comm, mul_left_comm, pow_succ] using mul_le_mul' (hn A) (hf A hA)

theorem enorm_sub_le (z w : ℂ) : ‖z - w‖ₑ ≤ ‖z‖ₑ + ‖w‖ₑ := by
  simpa only [sub_eq_add_neg, eNorm_neg] using eNorm_add_le z (-w)

private theorem enorm_norm_sq (z : ℂ) : ‖(‖z‖ ^ 2 : ℝ)‖ₑ = ‖z‖ₑ ^ 2 := by
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem sq_integrable {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : Finset Site → ℂ) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hn : ∀ A, ‖n A‖ₑ ≤ c * A.card) :
    Integrable (fun ω => finLift (fun A => ‖n A‖ ^ 2) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) := by
  apply integrable_lift_div_card (E := ℝ) hβ _ 2 (c ^ 2) (ENNReal.pow_ne_top hc)
  intro A _
  rw [enorm_norm_sq, ← mul_pow]
  gcongr
  exact hn A

private theorem loss_row_bound (ℓ : Finset Site → Finset Site → ℂ) (d : ℝ≥0∞)
    (hℓ : ∀ A B, ‖ℓ A B‖ₑ ≤ d * A.card) (A B : Finset Site) (hB : B.Nonempty) :
    ‖ℓ A B + 2 * ℓ B A‖ₑ ≤ d * (A.card + 2) * (B.card : ℝ≥0∞) ^ 2 := by
  have hb := card_ge_one hB
  have hb2 := le_self_pow₀ hb (by decide : 2 ≠ 0)
  have h1 (p : ℝ≥0∞) : p ≤ p * (B.card : ℝ≥0∞) ^ 2 :=
    le_mul_of_one_le_right' (one_le_pow₀ hb)
  calc
    _ ≤ ‖ℓ A B‖ₑ + ‖(2 : ℂ)‖ₑ * ‖ℓ B A‖ₑ := by rw [← eNorm_mul]; exact eNorm_add_le _ _
    _ ≤ d * A.card + 2 * (d * B.card) := by
      simp only [show ‖(2 : ℂ)‖ₑ = 2 by norm_num [← ofReal_norm]]
      gcongr <;> apply hℓ
    _ ≤ d * A.card * (B.card : ℝ≥0∞) ^ 2 + 2 * (d * (B.card : ℝ≥0∞) ^ 2) :=
      add_le_add (h1 _) (by gcongr)
    _ = _ := by ring

/-- Summability, integrability and orthogonality for the unnormalized derivative. -/
theorem residual_estimates {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let Site := Fin 6 → ℤ
    let F := fun (A : Finset Site) => ∑ x ∈ A, mFourier x θ
    let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
      ∑' x : Site, (attachWeight L A x : ℂ) *
        ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
    let s := fun b A => attach b A A
    let α := fun (b : ℝ≥0) =>
      rootBracketComplex L b (fun _ A => conj (finLift F A) * finLift (s b) A) /
        (clusterAverageReal L b (finLift fun A => ‖F A‖ ^ 2) : ℂ)
    let n := fun b A => s b A - α b * F A
    let ℓ := fun A C => s β A - attach β A (A ∪ C)
    let Hterm := fun A ω (C : clustersOff A ω) =>
      ((mergeRate L A C).toReal : ℂ) * finLift (fun C => ℓ A C + 2 * ℓ C A) C
    let H := fun A => ∫ ω, ∑' C : clustersOff A ω, Hterm A ω C ∂percolationMeasure L β
    let Tterm := fun A ω (C : clustersOff A ω) =>
      ((mergeRate L A C).toReal : ℂ) * finLift (n β) C
    let Tn := fun A => ∫ ω, ∑' C : clustersOff A ω, Tterm A ω C ∂percolationMeasure L β
    let μ := percolationMeasure L β
    let a := fun A : Set Site => (A.encard : ℝ≥0∞).toReal
    let Y := rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
        finLift (fun A' => finLift (fun C' => (‖ℓ A' C' + ℓ C' A'‖₊ : ℝ≥0∞) ^ 2) C) A)
    (∀ A,
      (∀ᵐ ω ∂μ, Summable (Hterm A ω) ∧ Summable (Tterm A ω)) ∧
      Integrable (fun ω => ∑' C, Hterm A ω C) μ ∧ Integrable (fun ω => ∑' C, Tterm A ω C) μ) ∧
    Integrable (fun ω => finLift (fun A => ‖n β A‖ ^ 2) (cluster ω 0) / a (cluster ω 0)) μ ∧
    Integrable (fun ω => finLift (fun A => ‖F A‖ ^ 2) (cluster ω 0) / a (cluster ω 0)) μ ∧
    Integrable (fun ω => (conj (finLift F (cluster ω 0)) * finLift (s β) (cluster ω 0)) /
      (a (cluster ω 0) : ℂ)) μ ∧
    Integrable (fun ω => (conj (finLift (n β) (cluster ω 0)) * finLift F (cluster ω 0)) /
      (a (cluster ω 0) : ℂ)) μ ∧
    (∀ f ∈ ({H, Tn} : Set (Finset Site → ℂ)),
      Integrable (fun ω => (conj (finLift (n β) (cluster ω 0)) * finLift f (cluster ω 0)) /
        (a (cluster ω 0) : ℂ)) μ) ∧
    rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift F A) = 0 ∧
    Y < ⊤ := by
  intro S F attach s α n ℓ Hterm H Tterm Tn μ a Y
  let χ := susceptibility L β
  let d := χ + χ
  let c := χ + ‖α β‖ₑ
  let M := volumeMoment L β 2
  have hχ : χ ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hd : d ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hχ,hχ⟩
  have hc : c ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hχ, eNorm_ne_top⟩
  have hM : M ≠ ⊤ := (volumeMoment_lt_top hβ 2).ne
  have hF (A) : ‖F A‖ₑ ≤ A.card := sum_mark_bound θ A
  have hs (A) : ‖s β A‖ₑ ≤ χ * A.card := by
    rw [mul_comm]
    exact attachment_bound hL β θ A A
  have hn (A) : ‖n β A‖ₑ ≤ c * A.card := by
    refine (enorm_sub_le _ _).trans ?_
    rw [eNorm_mul, add_mul]
    exact add_le_add (hs _) (mul_le_mul_right (hF _) _)
  have hℓ (A B) : ‖ℓ A B‖ₑ ≤ d * A.card := by
    refine (enorm_sub_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add (hs _) ((attachment_bound hL β θ A (A ∪ B)).trans (mul_comm _ _).le)
  have hH (A : Finset S) := exterior_row_bound hL hβ A (fun B => ℓ A B + 2 * ℓ B A)
    (d * (A.card + 2)) (ENNReal.mul_ne_top hd (by finiteness)) (loss_row_bound ℓ d hℓ A)
  have hT (A : Finset S) := exterior_row_bound hL hβ A (n β) c hc (fun B hB =>
    (hn B).trans (mul_le_mul_right (le_self_pow₀ (card_ge_one hB) (by decide : 2 ≠ 0)) _))
  have hF' (A : Finset S) : ‖F A‖ₑ ≤ 1 * A.card := by simpa using hF A
  have hiF := sq_integrable hβ F 1 (by simp) hF'
  have hiS := product_integrable hβ F (s β) 1 χ (by simp) hχ 1 hF'
    (fun A _ => by simpa only [pow_one] using hs A)
  have hproj := projected_inner (fun ω => finLift F (cluster ω 0)) (fun ω => finLift (s β) (cluster ω 0))
    (fun ω => a (cluster ω 0)) (by simpa only [clusterAverageReal,lift_square] using mark_denominator_ne hL hβ θ)
    (by simpa only [lift_square] using hiF) hiS
  have hp : Integrable (fun ω => conj (finLift (n β) (cluster ω 0)) * finLift F (cluster ω 0) /
      (a (cluster ω 0) : ℂ)) μ ∧ rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift F A) = 0 := by
    have he (A : Set S) : finLift (n β) A = finLift (s β) A - α β * finLift F A := lift_affine (s β) F (α β) A
    simpa only [rootBracketComplex,he,α,clusterAverageReal,lift_square] using hproj
  refine ⟨fun A => ⟨(hH A).1.and (hT A).1, (hH A).2.1, (hT A).2.1⟩,
    sq_integrable hβ (n β) c hc hn, hiF, hiS, hp.1, ?_, hp.2, ?_⟩
  · intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · apply product_integrable hβ (n β) H c (3*d*M) hc (by finiteness) 2 hn
      intro A hA
      refine (hH A).2.2.trans ?_
      have ha := card_ge_one hA
      have hsum : (A.card : ℝ≥0∞) + 2 ≤ 3 * A.card := by
        calc
          _ ≤ A.card + (2 : ℝ≥0∞) * A.card := by
            gcongr
            exact le_mul_of_one_le_right' ha
          _ = _ := by ring
      calc
        _ ≤ d * (3 * A.card) * (A.card * M) := by gcongr
        _ = _ := by ring
    · obtain rfl := Set.mem_singleton_iff.mp hf
      apply product_integrable hβ (n β) Tn c (c*M) hc (by finiteness) 1 hn
      intro A _
      simpa only [pow_one, M, mul_assoc, mul_comm, mul_left_comm] using (hT A).2.2
  · apply pair_bracket_finite hL hβ _ 2 ((2*d)^2) (by finiteness)
    intro A B hA hB
    have ha := card_ge_one hA
    have hb := card_ge_one hB
    change ‖ℓ A B + ℓ B A‖ₑ ^ 2 ≤ _
    have hsum : ‖ℓ A B + ℓ B A‖ₑ ≤ (2 * d) * A.card * B.card := by
      calc
        _ ≤ d * A.card + d * B.card := (eNorm_add_le _ _).trans (add_le_add (hℓ _ _) (hℓ _ _))
        _ ≤ d * A.card * B.card + d * B.card * A.card := add_le_add
          (le_mul_of_one_le_right' hb) (le_mul_of_one_le_right' ha)
        _ = _ := by ring
    simpa only [mul_pow] using pow_le_pow_left' hsum 2

private theorem off_row_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (x : Site) : offMoment L β A 1 x < ⊤ := by
  by_cases hx : x ∈ A
  · simp [offMoment_of_mem L β hx one_ne_zero]
  · exact (Auxiliary49.offMoment_one_le_susceptibility L β A x hx).trans_lt (susceptibility_lt_top hβ)

theorem off_fourier_expectation {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site)
    (x : Site) :
    let F := fun B : Finset Site => ∑ y ∈ B, mFourier y θ
    let μ := percolationMeasure L β
    Integrable (fun ω => finLift F (clusterOff A ω x)) μ ∧
    (∫ ω, finLift F (clusterOff A ω x) ∂μ) =
      ∑' z : Site, ((twoPointOff L β A x z).toReal : ℂ) * mFourier z θ := by
  classical
  intro F μ
  let K := fun ω => clusterOff A ω x
  let I := fun (z : Site) => {ω | z ∈ K ω}
  let u := fun z => (I z).indicator (fun _ => mFourier z θ)
  have hm z : MeasurableSet (I z) := (Auxiliary2966.off_measurable A x) (measurableSet_mem z)
  have hum z : Measurable (u z) := measurable_const.indicator (hm z)
  have hmK : Measurable (fun ω => ((K ω).encard : ℝ≥0∞)) :=
    Bridge.measurable_coe_encard.comp (Auxiliary2966.off_measurable A x)
  have hmass : (∫⁻ ω, ((K ω).encard : ℝ≥0∞) ∂μ) < ⊤ := by
    simpa only [offMoment, pow_one, K, μ] using off_row_finite hβ A x
  have he : (fun ω => finLift F (K ω)) =ᵐ[μ] fun ω => ∑' z, u z ω := by
    filter_upwards [ae_lt_top' hmK.aemeasurable hmass.ne] with ω hw
    have hK := Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hw.ne)
    obtain ⟨B, hB⟩ := hK.exists_finset_coe
    rw [← hB, finLift_coe, tsum_eq_sum (s := B)]
    · exact Finset.sum_congr rfl fun z hz =>
        (Set.indicator_of_mem (s := I z) (show z ∈ K ω from hB ▸ hz) (fun _ => mFourier z θ)).symm
    · intro z hz
      exact Set.indicator_of_notMem (s := I z) (show z ∉ K ω from hB ▸ hz) _
  constructor
  · refine (integrable_toReal_of_lintegral_ne_top hmK.aemeasurable hmass.ne).mono'
      (((Measurable.tsum hum).aestronglyMeasurable).congr he.symm) ?_
    filter_upwards [ae_lt_top' hmK.aemeasurable hmass.ne] with ω hw
    obtain ⟨B, hB⟩ := (Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hw.ne)).exists_finset_coe
    change ‖finLift F (K ω)‖ ≤ ((K ω).encard : ℝ≥0∞).toReal
    rw [← hB, finLift_coe]
    simpa using ENNReal.toReal_mono (by simp : (B.card : ℝ≥0∞) ≠ ⊤) (sum_mark_bound θ B)
  rw [integral_congr_ae he, integral_tsum (fun z => (hum z).aestronglyMeasurable)]
  · refine tsum_congr fun z => ?_
    rw [integral_indicator_const _ (hm z)]
    rfl
  · refine ne_top_of_le_ne_top (off_row_finite hβ A x).ne ?_
    rw [off_first]
    apply tsum_le_tsum
    intro z
    have heq (ω) : ‖u z ω‖ₑ = (I z).indicator (fun _ => ‖mFourier z θ‖ₑ) ω := by
      by_cases hw : ω ∈ I z <;> simp [u, hw]
    simp_rw [heq]
    rw [lintegral_indicator_const (hm z)]
    have hz : ‖mFourier z θ‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Auxiliary23.norm_mFourier_apply_le θ z)
    exact (mul_le_mul_left hz _).trans (one_mul _).le

theorem off_rows {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : ℕ) (A : Finset Site) (ω : Bond → Bool) (f : Set Site → E) :
    (∑' B : clustersOff A ω, (mergeRate L A B).toReal • f B) =
      ∑' x : ↥((A : Set Site)ᶜ), attachWeight L A x • f (cluster (closeAt A ω) x) := by
  have : (clustersOff A ω).Countable :=
    (Set.countable_range (cluster (closeAt A ω))).mono (by rintro B ⟨x, _, rfl⟩; exact ⟨x,rfl⟩)
  have : Countable (clustersOff A ω) := this.to_subtype
  let w := fun x : ↥((A : Set Site)ᶜ) => ENNReal.ofReal (attachWeight L A x)
  let K := fun x : ↥((A : Set Site)ᶜ) => cluster (closeAt A ω) x
  let m := Measure.sum fun B : clustersOff A ω => mergeRate L A B • Measure.dirac B.1
  let n := Measure.sum fun x => w x • Measure.dirac (K x)
  have he : m = n := by
    apply Measure.ext_of_lintegral
    intro g hg
    simp only [m,n,lintegral_sum_measure,lintegral_smul_measure,smul_eq_mul,lintegral_dirac' _ hg]
    simp_rw [Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_right]
    exact Auxiliary49.tsum_clustersOff_vertices A ω (fun C x => ENNReal.ofReal (attachWeight L A x) * g C)
  have h := congrArg (fun μ => ∫ C, f C ∂μ) he
  simpa only [m,n,integral_sum_dirac (fun B : clustersOff A ω => (Auxiliary57.mergeRate_lt_top L A B).ne),
    integral_sum_dirac (fun x : ↥((A : Set Site)ᶜ) => ENNReal.ofReal_ne_top (r := attachWeight L A x)),w,K,
    ENNReal.toReal_ofReal (attachWeight_nonneg ..)] using h

theorem attachment_eq_exterior_mark {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    let F := fun B : Finset Site => ∑ z ∈ B, mFourier z θ
    (∫ ω, ∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) * finLift F C
      ∂percolationMeasure L β) =
      ∑' x : Site, (attachWeight L A x : ℂ) *
        ∑' z : Site, ((twoPointOff L β A x z).toReal : ℂ) * mFourier z θ := by
  classical
  intro F
  have hf : F ∅ = 0 := by simp [F]
  let S := Auxiliary77.attachCandidates L A
  have he (ω) :
      (∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) * finLift F C) =
      ∑ x ∈ S, (attachWeight L A x : ℂ) * finLift F (clusterOff A ω x) := by
    have e := off_rows L A ω (finLift F)
    simp only [Complex.real_smul] at e
    rw [e,tsum_subtype ((A : Set Site)ᶜ) (fun x => (attachWeight L A x : ℂ) * finLift F (cluster (closeAt A ω) x)),tsum_eq_sum (s := S)]
    · apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ A
      · simp [hx,clusterOff_of_mem,finLift,hf]
      · simp [hx,clusterOff_of_notMem hx]
    · intro x hx
      simp [Auxiliary77.attachWeight_zero_of_notMem L A x hx,Set.indicator]
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => (off_fourier_expectation hβ θ A x).1.const_mul _),
    tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, (off_fourier_expectation hβ θ A x).2]
  · intro x hx
    have hz : attachWeight L A x = 0 := Auxiliary77.attachWeight_zero_of_notMem L A x hx
    simp [hz]

/-- Linearity of the exterior operator on two absolutely integrable rows. -/
theorem exterior_affine (L : ℕ) (β : ℝ≥0) (A : Finset Site) (u v : Finset Site → ℂ) (z : ℂ) :
    let row := fun f ω (B : clustersOff A ω) => ((mergeRate L A B).toReal : ℂ) * finLift f B
    let T := fun f => ∫ ω, ∑' B, row f ω B ∂percolationMeasure L β
    (∀ᵐ ω ∂percolationMeasure L β, Summable (row u ω) ∧ Summable (row v ω)) →
    Integrable (fun ω => ∑' B, row u ω B) (percolationMeasure L β) →
    Integrable (fun ω => ∑' B, row v ω B) (percolationMeasure L β) →
    T (fun B => u B + z * v B) = T u + z * T v := by
  intro row T h hi hj
  have he (B : Set Site) : finLift (fun B => u B + z * v B) B = finLift u B + z * finLift v B := by
    by_cases hB : B.Finite <;> simp [finLift, hB]
  dsimp only [T]
  rw [← integral_const_mul, ← integral_add hi (hj.const_mul z)]
  apply integral_congr_ae
  filter_upwards [h] with ω hs
  rw [← tsum_mul_left, ← hs.1.tsum_add (hs.2.mul_left z)]
  apply tsum_congr
  intro B
  simp only [row, he]
  ring

noncomputable abbrev attachment (L : ℕ) (θ : UnitAddTorus (Fin 6)) (b : ℝ≥0) (A U : Finset Site) :=
  ∑' x : Site, (attachWeight L A x : ℂ) * ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ

noncomputable abbrev exterior (L : ℕ) (b : ℝ≥0) (A : Finset Site) (f : Finset Site → ℂ) :=
  ∫ ω, ∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) * finLift f C ∂percolationMeasure L b

noncomputable abbrev attachmentSlope (L : ℕ) (θ : UnitAddTorus (Fin 6)) (b : ℝ≥0) (A : Finset Site) :=
  exterior L b A (fun B => attachment L θ b B B) -
  exterior L b A (fun B => attachment L θ b B B - attachment L θ b B (B ∪ A))

theorem attachmentSlope_bound {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0} (hbc : b ≤ c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    ‖attachmentSlope L θ b A‖ₑ ≤ (3 * susceptibility L c ^ 4) * A.card := by
  let χ := susceptibility L c
  have hχ : χ ≠ ⊤ := (susceptibility_lt_top hc).ne
  have hb := (ENNReal.coe_le_coe.mpr hbc).trans_lt hc
  have h (B U : Finset Site) (hB : B.Nonempty) : ‖attachment L θ b B U‖ₑ ≤ χ * (B.card : ℝ≥0∞)^2 := by
    refine (attachment_bound hL b θ B U).trans ?_
    rw [mul_comm]
    exact mul_le_mul' (susceptibility_mono L hbc) (le_self_pow₀ (card_ge_one hB) (by decide))
  have H := (exterior_row_bound hL hb A _ χ hχ (fun B hB => h B B hB)).2.2
  have G := (exterior_row_bound hL hb A _ (χ+χ) (by finiteness) (fun B hB =>
    (enorm_sub_le _ _).trans ((add_le_add (h B B hB) (h B (B ∪ A) hB)).trans_eq (add_mul _ _ _).symm))).2.2
  have ht := volumeMoment_le_tree L b (k := 2) (by decide)
  change volumeMoment L b 2 ≤ (1 : ℕ) * susceptibility L b^3 at ht
  have hM : volumeMoment L b 2 ≤ χ^3 := (by simpa only [Nat.cast_one, one_mul] using ht : volumeMoment L b 2 ≤ _).trans (pow_le_pow_left' (susceptibility_mono L hbc) _)
  calc
    _ ≤ χ * (A.card * volumeMoment L b 2) + (χ+χ) * (A.card * volumeMoment L b 2) :=
      (enorm_sub_le _ _).trans (add_le_add H G)
    _ ≤ χ * (A.card * χ^3) + (χ+χ) * (A.card * χ^3) := by gcongr
    _ = _ := by dsimp only [χ]; ring

open PercLib.Percolation.Bond in
theorem boundary_delta (v : Set (Sym2 Site)) (L : ℕ) (g : Set Site → ℝ) (K : Finset Site)
    (hK : PercLib.Percolation.Bond.cluster v 0 = K) :
    (∑' e : Sym2 Site, (Bridge.boxKernel L e : ℝ) * (g (PercLib.Percolation.Bond.cluster (insert e v) 0) - g (PercLib.Percolation.Bond.cluster v 0))) =
      ∑' p : K × ↥((K : Set Site)ᶜ), interaction L ((p.2 : Site) - p.1) *
        (g ((K : Set Site) ∪ PercLib.Percolation.Bond.cluster v p.2) - g K) := by
  classical
  let edge := fun p : K × ↥((K : Set Site)ᶜ) => s((p.1 : Site),(p.2 : Site))
  have hinj : Function.Injective edge := Auxiliary57.boundary_pair_injective K _ disjoint_compl_left
  let d := fun e => (Bridge.boxKernel L e : ℝ) * (g (PercLib.Percolation.Bond.cluster (insert e v) 0) - g (PercLib.Percolation.Bond.cluster v 0))
  have hmem (x : Site) : x ∈ PercLib.Percolation.Bond.cluster v 0 ↔ x ∈ K := by rw [hK]; rfl
  have hz (e) (he : e ∉ Set.range edge) : d e = 0 := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have heq (z : Site) (hz : z ∈ K) : PercLib.Percolation.Bond.cluster v z = PercLib.Percolation.Bond.cluster v 0 := ((cluster_eq_iff_conn v 0 z).2 ((hmem z).2 hz)).symm
      by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
      · have h0 : (0 : Site) ∈ PercLib.Percolation.Bond.cluster v x := (PercLib.Percolation.Bond.mem_cluster_comm v 0 x).1 ((hmem x).2 hx)
        change _ * (g (PercLib.Percolation.Bond.cluster (insert s(x,y) v) 0) - g (PercLib.Percolation.Bond.cluster v 0)) = 0

        rw [cluster_insert_of_mem v x y 0 (Or.inl h0), heq x hx, heq y hy, union_self, sub_self, mul_zero]
      · exact (he ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩).elim
      · exact (he ⟨(⟨y,hy⟩,⟨x,hx⟩),Sym2.eq_swap⟩).elim
      · have h0 : (0 : Site) ∉ PercLib.Percolation.Bond.cluster v x ∪ PercLib.Percolation.Bond.cluster v y := by
          rintro (h|h)
          · exact hx ((hmem x).1 ((PercLib.Percolation.Bond.mem_cluster_comm v x 0).1 h))
          · exact hy ((hmem y).1 ((PercLib.Percolation.Bond.mem_cluster_comm v y 0).1 h))
        simp only [d, cluster_insert_of_not_mem v x y 0 h0, sub_self, mul_zero]
  change (∑' e, d e) = _
  rw [← Function.Injective.tsum_eq hinj (f := d) (fun e h => by_contra fun nh => h (hz e nh))]
  apply tsum_congr
  rintro ⟨a,b⟩
  have ha : (a : Site) ∈ PercLib.Percolation.Bond.cluster v 0 := (hmem a).2 a.2
  have heq : PercLib.Percolation.Bond.cluster v a = K := ((cluster_eq_iff_conn v 0 a).2 ha).symm.trans hK
  have h0 := (PercLib.Percolation.Bond.mem_cluster_comm v 0 a).1 ha

  simp only [d, edge, cluster_insert_of_mem v a b 0 (Or.inl h0), Bridge.coe_boxKernel_mk, heq, hK]

theorem boundary_to_off (L : ℕ) (A : Finset Site) (ω : Bond → Bool)
    (hA : cluster ω 0 = (A : Set Site)) (f : Set Site → ℝ) :
    (∑' p : A × ↥((A : Set Site)ᶜ), interaction L ((p.2 : Site) - p.1) * f (cluster ω p.2)) =
      ∑' B : clustersOff A ω, (mergeRate L A B).toReal * f B := by
  classical
  let X := ↥((A : Set Site)ᶜ)
  let S := Auxiliary77.attachCandidates L A
  have hS : ((Subtype.val : X → Site) ⁻¹' (S : Set Site)).Finite :=
    S.finite_toSet.preimage Subtype.val_injective.injOn
  let J := fun (p : A × X) => interaction L ((p.2 : Site) - p.1) * f (cluster ω p.2)
  have hJ : Summable J := by
    apply summable_of_hasFiniteSupport
    refine (Set.finite_univ (α := A) |>.prod hS).subset ?_
    rintro ⟨a,x⟩ hx
    refine ⟨Set.mem_univ _, ?_⟩
    by_contra h
    have hle : interaction L ((x : Site) - a) ≤ attachWeight L A x :=
      Finset.single_le_sum (fun y _ => Bridge.interaction_nonneg L ((x : Site) - y)) a.2
    rw [Auxiliary77.attachWeight_zero_of_notMem L A x h] at hle
    exact hx (by simp [J, le_antisymm hle (Bridge.interaction_nonneg ..)])
  calc
    _ = ∑' x : X, ∑' a : A, J (a,x) := ((Equiv.prodComm X A).tsum_eq J).symm.trans hJ.prod_symm.tsum_prod
    _ = ∑' x : X, attachWeight L A x * f (cluster (closeAt A ω) x) := by
      refine tsum_congr fun x => ?_
      simp only [J,tsum_fintype, ← Finset.sum_mul, attachWeight,
        Auxiliary49.cluster_closeAt_eq_of_root_cluster_eq ω A hA x.2]
      exact congrArg (· * f (cluster ω x)) (Finset.sum_attach A (fun a => interaction L ((x : Site)-a)))
    _ = _ := by simpa only [smul_eq_mul] using (off_rows L A ω f).symm

noncomputable abbrev openingIntegral (L : ℕ) (b : ℝ≥0) (g : Set Site → ℝ) :=
  ∫ v, ∑' e : Sym2 Site, (Bridge.boxKernel L e : ℝ) *
    (g (PercLib.Percolation.Bond.cluster (insert e v) 0) - g (PercLib.Percolation.Bond.cluster v 0))
    ∂PercLib.Probability.prodBernoulli (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b)

abbrev shiftShape (A : Finset Site) (z : Site) := A.map (Equiv.addRight z).toEmbedding
theorem attachment_shift (L : ℕ) (b : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (A U : Finset Site) (z : Site) :
    attachment L θ b (shiftShape A z) (shiftShape U z) = mFourier z θ * attachment L θ b A U := by
  let e := Equiv.addRight z
  have hw (x : Site) : attachWeight L (shiftShape A z) (x+z) = attachWeight L A x := by
    simp only [shiftShape,attachWeight,Finset.sum_map,Equiv.toEmbedding_apply,Equiv.coe_addRight,add_sub_add_right_eq_sub]
  have hrow (x : Site) : (∑' y : Site, ((twoPointOff L b (shiftShape U z) (x+z) y).toReal : ℂ) * mFourier y θ) =
      (∑' y : Site, ((twoPointOff L b U x y).toReal : ℂ) * mFourier y θ) * mFourier z θ := by
    rw [← e.tsum_eq, ← tsum_mul_right]
    exact tsum_congr fun y => by
      change ((twoPointOff L b (shiftShape U z) (x+z) (y+z)).toReal : ℂ) * mFourier (y+z) θ = _
      rw [Auxiliary77.off_shift, mFourier_add, mul_assoc]
  dsimp only [attachment]
  rw [← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  change (attachWeight L (shiftShape A z) (x+z) : ℂ) * _ = _
  rw [hw,show e x = x+z from rfl, hrow]
  ring

end Z6.Auxiliary875
