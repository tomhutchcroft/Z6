module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
import Z6.Foundations.RootedLaw
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.DeficitPositivityAux
public import Z6.Proofs.LastVisitPairDeletionBoundAux

/-! # The last-visit pair deletion bound -/

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6
namespace Auxiliary227

theorem lintegral_pairs_eq_tsum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hΦ : ∀ A C, ¬A.Finite → Φ A C = 0) :
    (∫⁻ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        Φ B.1 (cluster ω 0) ∂percolationMeasure L β) =
      ∑' C : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (C : Set (Fin 6 → ℤ))} *
          ∫⁻ ω, ∑' B : clustersOff C ω, Φ B.1 (C : Set (Fin 6 → ℤ))
            ∂percolationMeasure L β := by
  let μ := percolationMeasure L β
  let Q (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : ℝ≥0∞ :=
    ∑' B : clustersOff A ω, Φ B.1 (A : Set (Fin 6 → ℤ))
  have hQm (A : Finset (Fin 6 → ℤ)) : Measurable (Q A) :=
    Auxiliary45.measurable_tsum_clustersOff A (fun B => Φ B (A : Set (Fin 6 → ℤ))) (fun B hB => hΦ _ _ hB)
  have hQ : ∀ A ω, Q A (closeAt A ω) = Q A ω := by
    intro A ω
    dsimp [Q]
    rw [Auxiliary45.clustersOff_closeAt A ω]
  have hpoint : (fun ω => ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        Φ B.1 (cluster ω 0)) =ᵐ[μ]
      fun ω => ∑' A : Finset (Fin 6 → ℤ),
        {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator (Q A) ω := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
    have hf : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hfin (by rw [htop]; rfl)
    rw [tsum_eq_single hf.toFinset]
    · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, Set.Finite.coe_toFinset])]
      simp only [Q, Set.Finite.coe_toFinset]
      rw [Auxiliary45.clustersOff_eq_of_root_cluster_eq ω hf.toFinset (by simp)]
      have heq : (hf.toFinset : Set (Fin 6 → ℤ)) = cluster ω 0 := hf.coe_toFinset
      rw [heq]
      rfl
    · intro A hA
      refine Set.indicator_of_notMem (fun h => hA ?_) _
      simp only [Set.mem_ofPred_eq] at h
      rw [← Finset.coe_inj, Set.Finite.coe_toFinset, h]
  rw [lintegral_congr_ae hpoint,
    lintegral_tsum (fun A => ((hQm A).indicator
      (measurableSet_cluster_eq 0 _)).aemeasurable)]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator (measurableSet_cluster_eq 0 _)]
  have hC : MeasurableSet {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} :=
    measurableSet_cluster_eq 0 A
  have h := Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β A 0
    (fun E hE => cluster_conditioning_indep L β A 0 hE) (Q A) (hQm A)
  have hleft :
      (∫⁻ ω in {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}, Q A ω ∂μ) =
      ∫⁻ ω, Q A (closeAt A ω) *
        {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}.indicator
          (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
    rw [← lintegral_indicator hC]
    apply lintegral_congr
    intro ω
    rw [hQ]
    by_cases hc : cluster ω 0 = (A : Set (Fin 6 → ℤ))
    · simp [Set.indicator, hc]
    · simp [Set.indicator, hc]
  rw [hleft, h, lintegral_congr (fun ω => hQ A ω), mul_comm]

theorem lintegral_tsum_cluster_closeAt (L : ℕ) (β : ℝ≥0) (C : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (φ : (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ ω, ∑' a : cluster (closeAt C ω) x, φ a ∂percolationMeasure L β =
      ∑' a, percolationMeasure L β {ω | a ∈ cluster (closeAt C ω) x} * φ a := by
  have hm : ∀ a, MeasurableSet {ω : Bond → Bool | a ∈ cluster (closeAt C ω) x} := fun a =>
    ((Bridge.measurable_cluster x).comp (measurable_closeAt C)) (measurableSet_mem a)
  have h1 : ∀ ω : Bond → Bool, ∑' a : cluster (closeAt C ω) x, φ a =
      ∑' a, {ω' : Bond → Bool | a ∈ cluster (closeAt C ω') x}.indicator (fun _ => φ a) ω := by
    intro ω
    rw [tsum_subtype (cluster (closeAt C ω) x) φ]
    refine tsum_congr fun a => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [h1]
  rw [lintegral_tsum fun a => (measurable_const.indicator (hm a)).aemeasurable]
  refine tsum_congr fun a => ?_
  rw [lintegral_indicator_const (hm a), mul_comm]

theorem exterior_merge_pt (L : ℕ) (C : Finset (Fin 6 → ℤ)) (φ : (Fin 6 → ℤ) → ℝ≥0∞)
    (ω : Bond → Bool) :
    ∑' B : clustersOff C ω, mergeRate L C B.1 * ∑' a : B.1, φ a =
      ∑' x : {x : Fin 6 → ℤ // x ∉ C}, ENNReal.ofReal (attachWeight L C x) *
        ∑' a : cluster (closeAt C ω) x, φ a := by
  calc ∑' B : clustersOff C ω, mergeRate L C B.1 * ∑' a : B.1, φ a
      = ∑' B : clustersOff C ω, ∑' x : B.1,
          ENNReal.ofReal (attachWeight L C x) * ∑' a : B.1, φ a := by
        refine tsum_congr fun B => ?_
        rw [Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_right]
    _ = _ := Auxiliary49.tsum_clustersOff_vertices C ω (fun B x =>
          ENNReal.ofReal (attachWeight L C x) * ∑' a : B, φ a)

theorem measurable_tsum_cluster_closeAt (C : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ)
    (φ : (Fin 6 → ℤ) → ℝ≥0∞) :
    Measurable fun ω : Bond → Bool => ∑' a : cluster (closeAt C ω) x, φ a := by
  have h1 : ∀ ω : Bond → Bool, ∑' a : cluster (closeAt C ω) x, φ a =
      ∑' a, {ω' : Bond → Bool | a ∈ cluster (closeAt C ω') x}.indicator
        (fun _ => φ a) ω := by
    intro ω
    rw [tsum_subtype (cluster (closeAt C ω) x) φ]
    refine tsum_congr fun a => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [h1]
  exact Measurable.tsum fun a => measurable_const.indicator
    (((Bridge.measurable_cluster x).comp (measurable_closeAt C)) (measurableSet_mem a))

theorem measurable_exterior_merge (L : ℕ) (C : Finset (Fin 6 → ℤ)) (φ : (Fin 6 → ℤ) → ℝ≥0∞) :
    Measurable fun ω : Bond → Bool =>
      ∑' B : clustersOff C ω, mergeRate L C B.1 * ∑' a : B.1, φ a := by
  simp_rw [exterior_merge_pt]
  exact Measurable.tsum fun x => measurable_const.mul (measurable_tsum_cluster_closeAt C x.1 φ)

theorem lintegral_exterior_merge (L : ℕ) (β : ℝ≥0) (C : Finset (Fin 6 → ℤ))
    (φ : (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ ω, ∑' B : clustersOff C ω, mergeRate L C B.1 * ∑' a : B.1, φ a
        ∂percolationMeasure L β =
      ∑' x : {x : Fin 6 → ℤ // x ∉ C}, ENNReal.ofReal (attachWeight L C x) *
        ∑' a, twoPointOff L β C x a * φ a := by
  simp_rw [exterior_merge_pt]
  have hm : ∀ x : {x : Fin 6 → ℤ // x ∉ C}, Measurable fun ω : Bond → Bool =>
      ENNReal.ofReal (attachWeight L C x.1) * ∑' a : cluster (closeAt C ω) x.1, φ a :=
    fun x => measurable_const.mul (measurable_tsum_cluster_closeAt C x.1 φ)
  rw [lintegral_tsum fun x => (hm x).aemeasurable]
  refine tsum_congr fun x => ?_
  rw [lintegral_const_mul _ (measurable_tsum_cluster_closeAt C x.1 φ),
    lintegral_tsum_cluster_closeAt]
  congr 1
  refine tsum_congr fun a => ?_
  congr 1
  unfold twoPointOff
  simp only [clusterOff_of_notMem x.2]

/-- The pair weight `W(A, C) f(C) L_1(A, C)` of the statement. -/
noncomputable def pairWeight (L : ℕ) (β : ℝ≥0) (f : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (A C : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  mergeRate L A C * (f C * finLift (fun a => finLift
    (fun c => ENNReal.ofReal (contactLoss L β 1 a c)) C) A)

theorem pairWeight_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set (Fin 6 → ℤ) → ℝ≥0∞) (C : Finset (Fin 6 → ℤ)) (B : Set (Fin 6 → ℤ)) :
    (B.encard : ℝ≥0∞) * pairWeight L β f B (C : Set (Fin 6 → ℤ)) ≤
      mergeRate L C B * (f (C : Set (Fin 6 → ℤ)) *
        ENNReal.ofReal ((flowG L β * chiReal L β)⁻¹) *
          ∑ w ∈ C, exitNum L β C w * ∑' a : B, gFun L β (a - w)) := by
  by_cases hB : B.Finite
  · obtain ⟨B0, rfl⟩ := hB.exists_finset_coe
    unfold pairWeight
    simp only [finLift_coe]
    rw [Auxiliary45.mergeRate_symm]
    have hcard : ((B0 : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) = B0.card := by
      simp [Set.encard_coe_eq_coe_finsetCard]
    rw [hcard]
    have h1 := card_mul_contactLoss_le hβ B0 C
    have h2 : ∀ w : Fin 6 → ℤ, ∑' a : (B0 : Set (Fin 6 → ℤ)), gFun L β (a - w) =
        ∑ a ∈ B0, gFun L β (a - w) := fun w => Finset.tsum_subtype' B0 (fun a => gFun L β (a - w))
    simp only [h2]
    calc (B0.card : ℝ≥0∞) * (mergeRate L (C : Set (Fin 6 → ℤ)) B0 *
          (f C * ENNReal.ofReal (contactLoss L β 1 B0 C)))
        = mergeRate L (C : Set (Fin 6 → ℤ)) B0 * f C *
            ((B0.card : ℝ≥0∞) * ENNReal.ofReal (contactLoss L β 1 B0 C)) := by ring
      _ ≤ mergeRate L (C : Set (Fin 6 → ℤ)) B0 * f C *
            (ENNReal.ofReal ((flowG L β * chiReal L β)⁻¹) *
              ∑ w ∈ C, exitNum L β C w * ∑ a ∈ B0, gFun L β (a - w)) := by gcongr
      _ = _ := by ring
  · have : pairWeight L β f B (C : Set (Fin 6 → ℤ)) = 0 := by
      simp [pairWeight, finLift, hB]
    rw [this, mul_zero]
    exact zero_le

theorem tsum_mul_sum {ι κ : Type*} (s : Finset κ) (W : ι → ℝ≥0∞) (K : ℝ≥0∞) (e : κ → ℝ≥0∞)
    (h : κ → ι → ℝ≥0∞) :
    ∑' i, W i * (K * ∑ w ∈ s, e w * h w i) = K * ∑ w ∈ s, e w * ∑' i, W i * h w i := by
  calc ∑' i, W i * (K * ∑ w ∈ s, e w * h w i)
      = ∑' i, ∑ w ∈ s, K * e w * (W i * h w i) := by
        refine tsum_congr fun i => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ = ∑ w ∈ s, ∑' i, K * e w * (W i * h w i) :=
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)
    _ = ∑ w ∈ s, K * e w * ∑' i, W i * h w i := by
        simp_rw [ENNReal.tsum_mul_left]
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring

theorem exterior_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set (Fin 6 → ℤ) → ℝ≥0∞) (C : Finset (Fin 6 → ℤ)) :
    ∫⁻ ω, ∑' B : clustersOff C ω, (B.1.encard : ℝ≥0∞) *
        pairWeight L β f B.1 (C : Set (Fin 6 → ℤ)) ∂percolationMeasure L β ≤
      f (C : Set (Fin 6 → ℤ)) * ENNReal.ofReal ((flowG L β * chiReal L β)⁻¹) *
        ∑ w ∈ C, exitNum L β C w *
          ∑' x : {x : Fin 6 → ℤ // x ∉ C}, ENNReal.ofReal (attachWeight L C x) *
            ∑' a, twoPointOff L β C x a * gFun L β (a - w) := by
  set K := f (C : Set (Fin 6 → ℤ)) * ENNReal.ofReal ((flowG L β * chiReal L β)⁻¹) with hK
  have hpt : ∀ ω : Bond → Bool, ∑' B : clustersOff C ω, (B.1.encard : ℝ≥0∞) *
        pairWeight L β f B.1 (C : Set (Fin 6 → ℤ)) ≤
      K * ∑ w ∈ C, exitNum L β C w *
        ∑' B : clustersOff C ω, mergeRate L C B.1 * ∑' a : B.1, gFun L β (a - w) := by
    intro ω
    refine (tsum_le_tsum fun B : clustersOff C ω => pairWeight_le hβ f C B.1).trans (le_of_eq ?_)
    exact tsum_mul_sum C (fun B : clustersOff C ω => mergeRate L C B.1) K
      (fun w => exitNum L β C w) (fun w (B : clustersOff C ω) => ∑' a : B.1, gFun L β (a - w))
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  have hmw : ∀ w, Measurable fun ω : Bond → Bool => exitNum L β C w *
      ∑' B : clustersOff C ω, mergeRate L C B.1 * ∑' a : B.1, gFun L β (a - w) := fun w =>
    measurable_const.mul (measurable_exterior_merge L C (fun y => gFun L β (y - w)))
  have hmeas : Measurable fun ω : Bond → Bool => ∑ w ∈ C, exitNum L β C w *
      ∑' B : clustersOff C ω, mergeRate L C B.1 * ∑' a : B.1, gFun L β (a - w) :=
    Finset.measurable_fun_sum _ fun w _ => hmw w
  rw [lintegral_const_mul _ hmeas, lintegral_finsetSum C (fun w _ => hmw w)]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [lintegral_const_mul _ (measurable_exterior_merge L C (fun y => gFun L β (y - w)))]
  congr 1
  exact lintegral_exterior_merge L β C (fun y => gFun L β (y - w))

theorem pairWeight_zero_of_infinite_left (L : ℕ) (β : ℝ≥0) (f : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (A C : Set (Fin 6 → ℤ)) (hA : ¬A.Finite) : pairWeight L β f A C = 0 := by
  simp [pairWeight, finLift, hA]

theorem pairWeight_zero_of_infinite_right (L : ℕ) (β : ℝ≥0) (f : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (A C : Set (Fin 6 → ℤ)) (hC : ¬C.Finite) : pairWeight L β f A C = 0 := by
  unfold pairWeight
  by_cases hA : A.Finite
  · have : finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β 1 a c)) C) A = 0 := by
      simp only [finLift, hA, hC, ↓reduceDIte]
    rw [this]
    simp
  · simp [finLift, hA]

theorem pairWeight_image (L : ℕ) (β : ℝ≥0) (f : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hf : ∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) (z : Fin 6 → ℤ)
    (A C : Set (Fin 6 → ℤ)) :
    pairWeight L β f ((· + z) '' A) ((· + z) '' C) = pairWeight L β f A C := by
  unfold pairWeight
  rw [Auxiliary45.mergeRate_shift, hf, lossAC_image]

theorem measurable_pairWeight_pair (L : ℕ) (β : ℝ≥0) (f : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (x y : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool =>
      if cluster ω x = cluster ω y then 0 else pairWeight L β f (cluster ω x) (cluster ω y) := by
  refine Auxiliary45.measurable_pair_of_zero_infinite
    (fun A B => if A = B then 0 else pairWeight L β f A B) ?_ ?_ x y
  · intro A B hA
    simp [pairWeight_zero_of_infinite_left L β f A B hA]
  · intro A B hB
    simp [pairWeight_zero_of_infinite_right L β f A B hB]

theorem root_pair_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set (Fin 6 → ℤ) → ℝ≥0∞) (hf : ∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) :
    ∫⁻ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * pairWeight L β f (cluster ω 0) B.1 ∂percolationMeasure L β ≤
      ∑' C : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (C : Set (Fin 6 → ℤ))} *
          (f (C : Set (Fin 6 → ℤ)) * ENNReal.ofReal ((flowG L β * chiReal L β)⁻¹) *
            ∑ w ∈ C, exitNum L β C w *
              ∑' x : {x : Fin 6 → ℤ // x ∉ C}, ENNReal.ofReal (attachWeight L C x) *
                ∑' a, twoPointOff L β C x a * gFun L β (a - w)) := by
  rw [Auxiliary45.pair_mass_transport (pairWeight L β f)
    (fun z A B => pairWeight_image L β f hf z A B) (measurable_pairWeight_pair L β f) L β]
  rw [lintegral_pairs_eq_tsum hβ (fun A C => (A.encard : ℝ≥0∞) * pairWeight L β f A C)
    (fun A C hA => by simp [pairWeight_zero_of_infinite_left L β f A C hA])]
  exact tsum_le_tsum fun C => mul_le_mul_right (exterior_bound hβ f C) _

theorem const_identity {G χ : ℝ} (hG : 0 < G) (hχ : 0 < χ) :
    ENNReal.ofReal (G ^ 2 * χ) * ENNReal.ofReal ((G * χ)⁻¹) *
        (ENNReal.ofReal (G * χ ^ 2))⁻¹ = (ENNReal.ofReal χ)⁻¹ * (ENNReal.ofReal χ)⁻¹ := by
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos hχ,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem core {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (f : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hf : ∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) :
    ENNReal.ofReal (flowG L β ^ 2 * chiReal L β) *
        (rootBracket L β (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
              mergeRate L A C * (f C * finLift (fun a => finLift
                (fun c => ENNReal.ofReal (contactLoss L β 1 a c)) C) A)) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2)) ≤
      ∫⁻ p, f p.1 * finLift (fun C => (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
            ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - p.2)))) *
              offMoment L β C 1 x) / susceptibility L β) p.1 *
          explorationRate L β (gFun L β) p.1 p.2 ∂rootedLaw L β := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have hS : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  -- the root bracket as an integral over the root cluster
  have h1 : rootBracket L β (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
              mergeRate L A C * (f C * finLift (fun a => finLift
                (fun c => ENNReal.ofReal (contactLoss L β 1 a c)) C) A)) =
      ∫⁻ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * pairWeight L β f (cluster ω 0) B.1 ∂percolationMeasure L β := by
    rw [← Auxiliary45.lintegral_pair_row_eq_rootBracket hβ
      (fun A C => f C * finLift (fun a => finLift
        (fun c => ENNReal.ofReal (contactLoss L β 1 a c)) C) A)]
    refine lintegral_congr fun ω => tsum_congr fun B => ?_
    unfold pairWeight
    ring
  have h2 := root_pair_bound hβ f hf
  rw [lintegral_rootedLaw]
  rw [h1]
  set X : ℝ≥0∞ := ∑' C : Finset (Fin 6 → ℤ),
    percolationMeasure L β {ω | cluster ω 0 = (C : Set (Fin 6 → ℤ))} *
      ∑ w ∈ C, f (C : Set (Fin 6 → ℤ)) * exitNum L β C w *
        ∑' x : {x : Fin 6 → ℤ // x ∉ C}, ENNReal.ofReal (attachWeight L C x) *
          ∑' a, twoPointOff L β C x a * gFun L β (a - w) with hX
  have h3 : (∑' C : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (C : Set (Fin 6 → ℤ))} *
          (f (C : Set (Fin 6 → ℤ)) * ENNReal.ofReal ((flowG L β * chiReal L β)⁻¹) *
            ∑ w ∈ C, exitNum L β C w *
              ∑' x : {x : Fin 6 → ℤ // x ∉ C}, ENNReal.ofReal (attachWeight L C x) *
                ∑' a, twoPointOff L β C x a * gFun L β (a - w))) =
      ENNReal.ofReal ((flowG L β * chiReal L β)⁻¹) * X := by
    rw [hX, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun C => ?_
    have h4 : ∑ w ∈ C, f (C : Set (Fin 6 → ℤ)) * exitNum L β C w *
        ∑' x : {x : Fin 6 → ℤ // x ∉ C}, ENNReal.ofReal (attachWeight L C x) *
          ∑' a, twoPointOff L β C x a * gFun L β (a - w) =
        f (C : Set (Fin 6 → ℤ)) * ∑ w ∈ C, exitNum L β C w *
        ∑' x : {x : Fin 6 → ℤ // x ∉ C}, ENNReal.ofReal (attachWeight L C x) *
          ∑' a, twoPointOff L β C x a * gFun L β (a - w) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => mul_assoc _ _ _
    rw [h4]
    ring
  have key : ENNReal.ofReal (flowG L β ^ 2 * chiReal L β) *
      ((∫⁻ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * pairWeight L β f (cluster ω 0) B.1 ∂percolationMeasure L β) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2)) ≤ (X * (susceptibility L β)⁻¹) /
            susceptibility L β := by
    calc _ ≤ ENNReal.ofReal (flowG L β ^ 2 * chiReal L β) *
          ((ENNReal.ofReal ((flowG L β * chiReal L β)⁻¹) * X) /
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2)) := by
          gcongr
          exact h2.trans (le_of_eq h3)
      _ = (ENNReal.ofReal (flowG L β ^ 2 * chiReal L β) *
            ENNReal.ofReal ((flowG L β * chiReal L β)⁻¹) *
              (ENNReal.ofReal (flowG L β * chiReal L β ^ 2))⁻¹) * X := by
          rw [div_eq_mul_inv]; ring
      _ = _ := by
          rw [const_identity hG hχ, ← hS, div_eq_mul_inv]; ring
  refine key.trans (le_of_eq ?_)
  congr 2
  rw [hX, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  simp only [finLift_coe, explorationRate]
  rw [Finset.tsum_subtype' A (fun w => f (A : Set (Fin 6 → ℤ)) *
    ((1 + ∑' x : {x : Fin 6 → ℤ // x ∉ A},
      ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - w)))) *
        offMoment L β A 1 x.1) / susceptibility L β) *
    ∑' i : {i : Fin 6 → ℤ // i ∉ A}, ENNReal.ofReal (attachWeight L A i) *
      ∑' v, twoPointOff L β A i v * gFun L β (v - w))]
  rw [mul_assoc, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  unfold exitNum
  rw [div_eq_mul_inv]
  ring

end Auxiliary227

/-- Conditional form: the exit-weight bounds are an extra hypothesis (they are not needed for the
inequality itself). -/
theorem last_visit_pair_deletion_bound_of_inputs
    (h_last_visit_exit_weight_bounds : ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
      (β : ℝ≥0∞) < criticalIntensity L →
        let exitWeight (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
          (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
            ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - w)))) *
              offMoment L β C 1 x) / susceptibility L β
        ∀ C : Finset (Fin 6 → ℤ), C.Nonempty →
          (∀ w ∈ C, exitWeight C w ≤ ENNReal.ofReal ((chiReal L β)⁻¹ + (β : ℝ))) ∧
          (∑ w ∈ C, exitWeight C w) / C.card ≤
            ENNReal.ofReal ((chiReal L β)⁻¹ + (β : ℝ) * flowG L β * attachRate L β 1 C))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        let exitWeight (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
          (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
            ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - w)))) *
              offMoment L β C 1 x) / susceptibility L β
        let g (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) * twoPoint L β (x - z)
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          ENNReal.ofReal (G ^ 2 * χ) * pair (fun A C => f C * lossAC 1 A C) ≤
            ∫⁻ p, f p.1 * finLift (fun C => exitWeight C p.2) p.1 * explorationRate L β g p.1 p.2 ∂rootedLaw L β := by
  have _ := h_last_visit_exit_weight_bounds
  have _ := And.intro hδ (And.intro hc₀ hc₀₁)
  refine ⟨0, fun L _ T _ β hβ _ _ => ?_⟩
  intro G χ pair lossAC exitWeight g f hf
  have hG0 : 0 ≤ flowG L β :=
    flowG_nonneg (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  rcases hG0.eq_or_lt with h0 | hpos
  · show ENNReal.ofReal (flowG L β ^ 2 * chiReal L β) * _ ≤ _
    rw [← h0]
    simp
  · exact Auxiliary227.core hβ hpos f hf

end Z6

end
