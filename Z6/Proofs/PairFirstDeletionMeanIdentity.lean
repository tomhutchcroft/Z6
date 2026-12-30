module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux

/-! # Pair first deletion mean identity -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1018

open Z6.Auxiliary270

/-- The first exterior deletion loss `ℓ₁(A, C)` of the paper. -/
noncomputable def ellF (L : ℕ) (β : ℝ≥0) (A C : Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
    (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)

/-- The normalizing constant of the first loss of a finite set. -/
noncomputable def normF (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A.card)

/-- The loss of the pair first deletion, as a function of two sets. -/
noncomputable def lossF (L : ℕ) (β : ℝ≥0) (A C : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun C' : Finset (Fin 6 → ℤ) =>
    ellF L β A' C' / normF L β A') C) A

theorem lossF_coe (L : ℕ) (β : ℝ≥0) (A : Finset Site) (C : Set Site) :
    lossF L β (A : Set Site) C = finLift (ellF L β A) C * (normF L β A)⁻¹ := by
  unfold lossF
  rw [finLift_coe]
  by_cases hC : C.Finite
  · simp [finLift, hC, div_eq_mul_inv]
  · simp [finLift, hC]

private theorem prb_zero' (L : ℕ) (β : ℝ≥0) (A : Finset Site) (u : Site) (C : ExteriorSet A)
    (hu : u ∉ C.val) : prb L β A u C = 0 := by
  have : clusterEvent A u C.val = ∅ := by
    ext ω
    simp only [clusterEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    exact hu (by
      have := mem_cluster_self (closeAt A ω) u
      rw [h] at this
      exact this)
  simp [prb, this]

theorem offDeficit_zero_of_mem (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u v : Site)
    (h : u ∈ U ∨ v ∈ U) : offDeficit L β U 1 1 u v = 0 := by
  have hD : Auxiliary271.Dis L β U 1 1 u v = 0 := by
    unfold Auxiliary271.Dis
    have : ∀ ω, Auxiliary271.Phi U 1 1 u v ω = 0 := by
      intro ω
      unfold Auxiliary271.Phi
      rcases h with h | h
      · simp [clusterOff_of_mem h]
      · simp [clusterOff_of_mem h]
    simp [this]
  rw [Auxiliary271.offDeficit_eq, hD]
  rcases h with h | h
  · simp [offMoment_of_mem L β h one_ne_zero]
  · simp [offMoment_of_mem L β h one_ne_zero]

theorem Dd_card_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hci : CondInd L β) (A : Finset Site)
    (hmono : ∀ (C : ExteriorSet A) (y : Site), offMoment L β (A ∪ C.val) 1 y ≤ offMoment L β A 1 y)
    (u : Site) (hu : u ∉ A) (y : Site) :
    Dd L β A 1 (fun C : Set Site => (C.encard : ℝ≥0∞)) u y =
      ENNReal.ofReal (offDeficit L β A 1 1 u y) := by
  have h1 := Dd_add_Ss L β A 1 (fun C : Set Site => (C.encard : ℝ≥0∞)) u y (fun C => hmono C y)
  have hFm : Fm L β A (fun C : Set Site => (C.encard : ℝ≥0∞)) u = offMoment L β A 1 u := by
    rw [← lintegral_f_cluster hβ A ⟨u, hu⟩ (fun C : Set Site => (C.encard : ℝ≥0∞))]
    simp only [offMoment, pow_one, clusterOff_of_notMem hu]
  have hSs : Ss L β A 1 (fun C : Set Site => (C.encard : ℝ≥0∞)) u y = Auxiliary271.Dis L β A 1 1 u y := by
    rw [Auxiliary271.Dis_decomp hβ hci A ⟨u, hu⟩ 1 1 one_ne_zero one_ne_zero u y]
    unfold Ss
    refine tsum_congr fun C => ?_
    by_cases hp : prb L β A u C = 0
    · simp [hp]
    · have huC : u ∈ C.val := by
        by_contra h
        exact hp (prb_zero' L β A u C h)
      have hz : Auxiliary271.Dis L β (A ∪ C.val) 1 1 u y = 0 := by
        unfold Auxiliary271.Dis
        have : ∀ ω, Auxiliary271.Phi (A ∪ C.val) 1 1 u y ω = 0 := by
          intro ω
          unfold Auxiliary271.Phi
          simp [clusterOff_of_mem (Finset.mem_union_right A huC)]
        simp [this]
      have h2 : offMoment L β (A ∪ C.val) 1 u = 0 :=
        offMoment_of_mem L β (Finset.mem_union_right A huC) one_ne_zero
      have h3 : restoredVolume 1 C.val u = (((C.val : Finset Site) : Set Site).encard : ℝ≥0∞) := by
        simp [restoredVolume, huC]
      simp only [hz, h2, h3, zero_add, mul_zero, add_zero]
  have hDis_lt := Auxiliary271.Dis_lt_top hβ A 1 1 le_rfl le_rfl u y
  have hle := Auxiliary271.Dis_le_mul L β A 1 1 le_rfl le_rfl u y
  have hDd : Dd L β A 1 (fun C : Set Site => (C.encard : ℝ≥0∞)) u y =
      offMoment L β A 1 u * offMoment L β A 1 y - Auxiliary271.Dis L β A 1 1 u y := by
    refine ENNReal.eq_sub_of_add_eq hDis_lt.ne ?_
    rw [← hSs, h1, hFm]
  have hu_lt := Auxiliary47.offMoment_lt_top hβ A 1 u
  have hy_lt := Auxiliary47.offMoment_lt_top hβ A 1 y
  rw [hDd, Auxiliary271.offDeficit_eq, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hu_lt.ne,
    ENNReal.ofReal_toReal hy_lt.ne, ENNReal.ofReal_toReal hDis_lt.ne]

theorem tsum_subtype_all (A : Finset Site) {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (F : Site → M) (h : ∀ x ∈ A, F x = 0) :
    ∑' x : {x : Site // x ∉ A}, F x = ∑' x, F x := by
  refine tsum_subtype_eq_of_support_subset (s := {x | x ∉ A}) ?_
  intro x hx
  by_contra hxA
  exact hx (h x (not_not.mp hxA))

/-- The boundary deficit with the finite support of the attachment weight made explicit. -/
theorem sums_eq_fin {L : ℕ} {β : ℝ≥0} (A : Finset Site)
    (hdef : ∀ u v : Site, 0 ≤ offDeficit L β A 1 1 u v) :
    (∑' x : {x : Site // x ∉ A}, ∑' y : Site, ENNReal.ofReal
        (attachWeight L A x * attachWeight L A y * offDeficit L β A 1 1 x y)) =
      ENNReal.ofReal (boundaryDeficit L β A 1 1) := by
  classical
  set g : Site → Site → ℝ := fun x y =>
    attachWeight L A x * attachWeight L A y * offDeficit L β A 1 1 x y with hg
  have hg0 : ∀ x y, 0 ≤ g x y := fun x y =>
    mul_nonneg (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L A y)) (hdef x y)
  have hgz : ∀ x y, x ∉ Auxiliary271.Fs L A ∨ y ∉ Auxiliary271.Fs L A → g x y = 0 := by
    intro x y h
    rcases h with h | h
    · simp [hg, Auxiliary271.Fs_zero L A x h]
    · simp [hg, Auxiliary271.Fs_zero L A y h]
  have hgA : ∀ x y, x ∈ A ∨ y ∈ A → g x y = 0 := by
    intro x y h
    simp [hg, offDeficit_zero_of_mem L β A x y h]
  have hR1 : ∀ x : Site, ∑' y : {y : Site // y ∉ A}, g x y = ∑ y ∈ Auxiliary271.Fs L A, g x y := by
    intro x
    rw [tsum_subtype_all A (fun y => g x y) (fun y hy => hgA x y (Or.inr hy)),
      tsum_eq_sum (s := Auxiliary271.Fs L A) (fun y hy => hgz x y (Or.inr hy))]
  have hbd : boundaryDeficit L β A 1 1 =
      ∑ x ∈ Auxiliary271.Fs L A, ∑ y ∈ Auxiliary271.Fs L A, g x y := by
    unfold boundaryDeficit
    change ∑' x : {x : Site // x ∉ A}, ∑' y : {y : Site // y ∉ A}, g x y = _
    simp_rw [hR1]
    rw [tsum_subtype_all A (fun x => ∑ y ∈ Auxiliary271.Fs L A, g x y)
      (fun x hx => Finset.sum_eq_zero fun y _ => hgA x y (Or.inl hx)),
      tsum_eq_sum (s := Auxiliary271.Fs L A)
        (fun x hx => Finset.sum_eq_zero fun y _ => hgz x y (Or.inl hx))]
  have hE1 : ∀ x : Site, ∑' y : Site, ENNReal.ofReal (g x y) =
      ∑ y ∈ Auxiliary271.Fs L A, ENNReal.ofReal (g x y) := fun x =>
    tsum_eq_sum fun y hy => by simp [hgz x y (Or.inr hy)]
  rw [hbd]
  change ∑' x : {x : Site // x ∉ A}, ∑' y : Site, ENNReal.ofReal (g x y) = _
  simp_rw [hE1]
  rw [tsum_subtype_all A (fun x => ∑ y ∈ Auxiliary271.Fs L A, ENNReal.ofReal (g x y))
      (fun x hx => Finset.sum_eq_zero fun y _ => by simp [hgA x y (Or.inl hx)]),
    tsum_eq_sum (s := Auxiliary271.Fs L A)
      (fun x hx => Finset.sum_eq_zero fun y _ => by simp [hgz x y (Or.inl hx)])]
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg fun y _ => hg0 x y)]
  exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_sum_of_nonneg fun y _ => hg0 x y).symm

theorem Z_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hci : CondInd L β)
    (hdef : ∀ (U : Finset Site) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y : Site,
      0 ≤ offDeficit L β U k l x y)
    (hmono : ∀ (A C : Finset Site), Disjoint A C → ∀ y : Site,
      offMoment L β (A ∪ C) 1 y ≤ offMoment L β A 1 y) (A : Finset Site) :
    (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
      finLift (fun C' : Finset Site => ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A 1 x - offMoment L β (A ∪ C') 1 x)) C ∂percolationMeasure L β) =
      ENNReal.ofReal (boundaryDeficit L β A 1 1) := by
  classical
  have h := lhs_eq hβ A 1 (fun C : Set Site => (C.encard : ℝ≥0∞))
  have hcomm : (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
      finLift (fun C' : Finset Site => ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A 1 x - offMoment L β (A ∪ C') 1 x)) C ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * ((C : Set Site).encard : ℝ≥0∞) *
        finLift (fun C' : Finset Site => ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A 1 x - offMoment L β (A ∪ C') 1 x)) C ∂percolationMeasure L β :=
    lintegral_congr fun ω => tsum_congr fun C => by rw [mul_comm ((C : Set Site).encard : ℝ≥0∞)]
  rw [hcomm, h, ← sums_eq_fin A (fun u v => hdef A 1 1 le_rfl le_rfl u v)]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  rw [Dd_card_eq hβ hci A (fun C y => hmono A C.val C.property y) x x.2 y, mul_assoc,
    ENNReal.ofReal_mul (attachWeight_nonneg L A x), ENNReal.ofReal_mul (attachWeight_nonneg L A y)]

theorem measurable_Q {L : ℕ} {β : ℝ≥0} (A : Finset Site) :
    Measurable fun ω : Config => ∑' C : clustersOff A ω,
      (((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C) * lossF L β (A : Set Site) C := by
  refine Auxiliary45.measurable_tsum_clustersOff A
    (fun B => ((B.encard : ℝ≥0∞) * mergeRate L A B) * lossF L β (A : Set Site) B) ?_
  intro B hB
  rw [lossF_coe]
  simp [finLift, hB]

theorem Q_int {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hci : CondInd L β)
    (hdef : ∀ (U : Finset Site) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y : Site,
      0 ≤ offDeficit L β U k l x y)
    (hmono : ∀ (A C : Finset Site), Disjoint A C → ∀ y : Site,
      offMoment L β (A ∪ C) 1 y ≤ offMoment L β A 1 y) (A : Finset Site) :
    (∫⁻ ω, ∑' C : clustersOff A ω,
      (((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C) * lossF L β (A : Set Site) C
        ∂percolationMeasure L β) =
      ENNReal.ofReal (boundaryDeficit L β A 1 1) * (normF L β A)⁻¹ := by
  have hpt : ∀ ω : Config, (∑' C : clustersOff A ω,
      (((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C) * lossF L β (A : Set Site) C) =
      (∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
        finLift (ellF L β A) C) * (normF L β A)⁻¹ := by
    intro ω
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun C => by rw [lossF_coe]; ring
  have hm : Measurable fun ω : Config => ∑' C : clustersOff A ω,
      ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * finLift (ellF L β A) C := by
    refine Auxiliary45.measurable_tsum_clustersOff A
      (fun B => (B.encard : ℝ≥0∞) * mergeRate L A B * finLift (ellF L β A) B) ?_
    intro B hB
    simp [finLift, hB]
  simp_rw [hpt]
  rw [lintegral_mul_const _ hm]
  exact congrArg (· * (normF L β A)⁻¹) (Z_eq hβ hci hdef hmono A)

theorem root_decomp {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hci : CondInd L β)
    (hdef : ∀ (U : Finset Site) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y : Site,
      0 ≤ offDeficit L β U k l x y)
    (hmono : ∀ (A C : Finset Site), Disjoint A C → ∀ y : Site,
      offMoment L β (A ∪ C) 1 y ≤ offMoment L β A 1 y) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
          lossF L β A C) =
      ∑' A : Finset Site, percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        (ENNReal.ofReal (boundaryDeficit L β A 1 1) * (normF L β A)⁻¹) := by
  classical
  rw [← Auxiliary45.lintegral_pair_row_eq_rootBracket hβ (lossF L β)]
  let μ := percolationMeasure L β
  let Q : Finset Site → Config → ℝ≥0∞ := fun A ω => ∑' C : clustersOff A ω,
      (((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C) * lossF L β (A : Set Site) C
  have hQm : ∀ A, Measurable (Q A) := fun A => measurable_Q A
  have hpoint : (fun ω => ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ cluster ω 0},
      ((C.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) C.1) * lossF L β (cluster ω 0) C.1)
      =ᵐ[μ] fun ω => ∑' A : Finset Site,
        {η : Config | cluster η 0 = (A : Set Site)}.indicator (Q A) ω := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
    have hf : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hfin (by rw [htop]; rfl)
    rw [tsum_eq_single hf.toFinset]
    · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, Set.Finite.coe_toFinset])]
      simp only [Q]
      rw [Auxiliary45.clustersOff_eq_of_root_cluster_eq ω hf.toFinset (by simp)]
      have heq : (hf.toFinset : Set Site) = cluster ω 0 := hf.coe_toFinset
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
  have hC : MeasurableSet {ω : Config | cluster ω 0 = (A : Set Site)} :=
    measurableSet_cluster_eq 0 A
  have hQ : ∀ ω, Q A (closeAt A ω) = Q A ω := by
    intro ω
    dsimp only [Q]
    rw [Auxiliary45.clustersOff_closeAt A ω]
  have h := Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β A 0
    (fun E hE => hci A 0 E hE) (Q A) (hQm A)
  have hleft : (∫⁻ ω in {ω : Config | cluster ω 0 = (A : Set Site)}, Q A ω ∂μ) =
      ∫⁻ ω, Q A (closeAt A ω) * {ω : Config | cluster ω 0 = (A : Set Site)}.indicator
        (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
    rw [← lintegral_indicator hC]
    apply lintegral_congr
    intro ω
    rw [hQ]
    by_cases hc : cluster ω 0 = (A : Set Site)
    · simp [Set.indicator, hc]
    · simp [Set.indicator, hc]
  rw [lintegral_indicator hC, hleft, h, mul_comm]
  exact congrArg (μ {ω : Config | cluster ω 0 = (A : Set Site)} * ·)
    ((lintegral_congr hQ).trans (Q_int hβ hci hdef hmono A))

theorem key_mean {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hci : CondInd L β)
    (hdef : ∀ (U : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y : Fin 6 → ℤ,
      0 ≤ offDeficit L β U k l x y)
    (hmono : ∀ (A C : Finset (Fin 6 → ℤ)), Disjoint A C → ∀ y : Fin 6 → ℤ,
      offMoment L β (A ∪ C) 1 y ≤ offMoment L β A 1 y)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (hint : Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β)) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
          finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun C' : Finset (Fin 6 → ℤ) =>
            (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A' x) *
              (offMoment L β A' 1 x - offMoment L β (A' ∪ C') 1 x)) /
            ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      ENNReal.ofReal (lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3)) := by
  classical
  have hbd0 : ∀ A : Finset Site, 0 ≤ boundaryDeficit L β A 1 1 := fun A =>
    tsum_nonneg fun x => tsum_nonneg fun y => mul_nonneg
      (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L A y)) (hdef A 1 1 le_rfl le_rfl x y)
  have hfl0 : ∀ K : Set Site, 0 ≤ finLift (fun A => boundaryDeficit L β A 1 1) K := by
    intro K
    unfold finLift
    split_ifs
    · exact hbd0 _
    · exact le_rfl
  have hχ' : (volumeMoment L β 1).toReal = chiReal L β := by
    rw [volumeMoment_one, chiReal_coe]
  have hGχ : 0 < flowG L β * chiReal L β := mul_pos hG hχ
  have hroot := root_decomp hβ hci hdef hmono
  have hnorm : ∀ A : Finset Site, normF L β A =
      ENNReal.ofReal (flowG L β * chiReal L β) * ENNReal.ofReal (A.card : ℝ) := by
    intro A
    unfold normF
    rw [hχ', ← ENNReal.ofReal_mul hGχ.le]
  have hQeq : ENNReal.ofReal (lossQ L β) = ∑' A : Finset Site,
      percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        ENNReal.ofReal (boundaryDeficit L β A 1 1 / (A.card : ℝ)) := by
    unfold lossQ clusterAverageReal
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω => div_nonneg (hfl0 _) ENNReal.toReal_nonneg)]
    rw [lintegral_comp_cluster_eq_tsum hβ (fun K =>
      ENNReal.ofReal (finLift (fun A => boundaryDeficit L β A 1 1) K / (K.encard : ℝ≥0∞).toReal))]
    refine tsum_congr fun A => ?_
    rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard]
    simp
  have hterm : ∀ A : Finset Site,
      percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        (ENNReal.ofReal (boundaryDeficit L β A 1 1) * (normF L β A)⁻¹) =
      (ENNReal.ofReal (flowG L β * chiReal L β))⁻¹ *
        (percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
          ENNReal.ofReal (boundaryDeficit L β A 1 1 / (A.card : ℝ))) := by
    intro A
    by_cases hA : A = ∅
    · have h0 : percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} = 0 := by
        have : {ω : Config | cluster ω 0 = (A : Set Site)} = ∅ := by
          ext ω
          simp only [hA, Finset.coe_empty, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          have := mem_cluster_self ω 0
          rw [h] at this
          exact this
        rw [this, measure_empty]
      rw [h0]
      simp
    · have hcard : 0 < (A.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
      have hc0 : ENNReal.ofReal (A.card : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hcard).ne'
      have hG0 : ENNReal.ofReal (flowG L β * chiReal L β) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hGχ).ne'
      rw [hnorm, ENNReal.ofReal_div_of_pos hcard, ENNReal.mul_inv (Or.inl hG0)
        (Or.inl ENNReal.ofReal_ne_top), div_eq_mul_inv]
      ring
  have hsum : ∑' A : Finset Site, percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
      (ENNReal.ofReal (boundaryDeficit L β A 1 1) * (normF L β A)⁻¹) =
      (ENNReal.ofReal (flowG L β * chiReal L β))⁻¹ * ENNReal.ofReal (lossQ L β) := by
    rw [hQeq, ← ENNReal.tsum_mul_left]
    exact tsum_congr hterm
  have hrb : rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
          finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun C' : Finset (Fin 6 → ℤ) =>
            (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A' x) *
              (offMoment L β A' 1 x - offMoment L β (A' ∪ C') 1 x)) /
            ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A) =
      (ENNReal.ofReal (flowG L β * chiReal L β))⁻¹ * ENNReal.ofReal (lossQ L β) :=
    hroot.trans hsum
  rw [hrb]
  have hden : 0 < flowG L β ^ 2 * chiReal L β ^ 3 := mul_pos (pow_pos hG 2) (pow_pos hχ 3)
  have hprod : ENNReal.ofReal (flowG L β * chiReal L β) * ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) := by
    rw [← ENNReal.ofReal_mul hGχ.le]
    congr 1
    ring
  have hG0 : ENNReal.ofReal (flowG L β * chiReal L β) ≠ 0 := (ENNReal.ofReal_pos.mpr hGχ).ne'
  have hG1 : ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos hG (pow_pos hχ 2))).ne'
  rw [ENNReal.ofReal_div_of_pos hden, ← hprod, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hG0) (Or.inl ENNReal.ofReal_ne_top)]
  ring

end Auxiliary1018

set_option linter.unusedVariables false in
theorem pair_first_deletion_mean_identity_of_inputs
    (h_g_forcing_identity : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
      lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      gRate L β = 2 * (eta1 L β).toReal -
        ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3))
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
        (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (h_deficit_positivity : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      (∀ (U : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y : Fin 6 → ℤ,
        0 ≤ offDeficit L β U k l x y) ∧
      (∀ (U : Finset (Fin 6 → ℤ)) (x x' y y' : Fin 6 → ℤ), 0 ≤ vertexDeficit L β U x x' y y') ∧
      (∀ (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ),
        Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) => vertexDeficit L β U x p.1 y p.2) ∧
        offDeficit L β U 1 1 x y =
          ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ), vertexDeficit L β U x p.1 y p.2) ∧
      (∀ (A : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l → 0 ≤ boundaryDeficit L β A k l) ∧
      (∀ z : Fin 6 → ℤ, 0 ≤ lossQDisp L β z) ∧
      ∑' z, lossPDisp L β z = lossP L β ∧
      Summable (lossQDisp L β) ∧ ∑' z, lossQDisp L β z = lossQ L β ∧
      0 ≤ lossQ L β)
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (A C : Finset (Fin 6 → ℤ)) (hAC : Disjoint A C) (m : ℕ) (hm : 1 ≤ m),
      let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)
      let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
      let Lm := ℓ.toReal / normalizer
      let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
      (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
      ℓ < ⊤ ∧
      Summable (fun x => attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
      ℓ.toReal = ∑' x, attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
      0 ≤ ℓ.toReal ∧
      mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
      (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      (∀ k : ℕ, 1 ≤ k →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
          ((rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
          (Set.Ici 0) β) ∧
      volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f A) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f B) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      vRate L β = 3 * vbCov L β (attachRate L β 1)
        (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let e := E (loss 1)
          let q := lossQ L β / (G ^ 2 * χ ^ 3)
          let rhs := (eta1 L β).toReal - (gRate L β + (lossP L β).toReal / (G ^ 2 * χ ^ 3)) / 2
          e < ⊤ ∧ lossP L β < ⊤ ∧
          Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
            ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
          e.toReal = q ∧ q = rhs ∧ rhs ≤ 3 * lam := by
  refine ⟨1, ?_⟩
  intro L hL T history β hβ hstart hstop Site G χ lam E ell loss e q rhs
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hβ
  have hχ := chiReal_pos hβ'
  have hG := Auxiliary49.flowG_pos_of_mean_one hβ (h_moment_generator L hL β hβ).2.1
  have hs0 : 0 ≤ entryS0 L := by unfold entryS0; positivity
  have hstart' : entryS0 L / 2 ≤ flowTime L β := by linarith only [hstart, hs0]
  obtain ⟨_, hδ', _, hpb⟩ := history.1
  obtain ⟨hgSlope, _, _, hvar, _⟩ := hpb β β.coe_nonneg hβ' hstart' hstop
  have hLambda : 0 < flowLambda L β := by
    have hLambda_nonneg : 0 ≤ flowLambda L β := by
      unfold flowLambda continuumC4 flowS xiSqReal
      positivity
    refine lt_of_le_of_ne hLambda_nonneg ?_
    intro hzero
    rw [← hzero] at hgSlope
    norm_num at hgSlope
    linarith only [hgSlope, hδ']
  have hη : (eta1 L β).toReal ≤ flowLambda L β := by
    have hη_en : eta1 L β ≤ ENNReal.ofReal (flowLambda L β) := by
      simpa only [Real.toNNReal_coe] using (le_add_right (le_add_right le_rfl)).trans hvar
    simpa only [ENNReal.toReal_ofReal hLambda.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hη_en
  have hg : -4 * flowLambda L β ≤ gRate L β :=
    (le_div_iff₀ hLambda).mp (by linarith only [(abs_le.mp hgSlope).1, hδ'])
  have hden := mul_pos (pow_pos hG 2) (pow_pos hχ 3)
  obtain ⟨_, hP, _, hint, hforcing⟩ := h_g_forcing_identity L hL β hβ
  obtain ⟨hdef, _, _, _, _, _, _, _, hQ⟩ := h_deficit_positivity L hL β hβ
  have hp_nonneg := div_nonneg (ENNReal.toReal_nonneg (a := lossP L β)) hden.le
  have hq_nonneg : 0 ≤ q := div_nonneg hQ hden.le
  have hE : e = ENNReal.ofReal q :=
    Auxiliary1018.key_mean hβ (fun C x E hE => h_cluster_conditioning_indep L β C x E hE) hdef
      (fun A C hAC y =>
        ((h_exterior_deletion_loss_nonneg L hL β hβ A C hAC 1 le_rfl).1 y).1) hG hχ hint
  refine ⟨?_, hP, hint, ?_, ?_, ?_⟩
  · rw [hE]; exact ENNReal.ofReal_lt_top
  · rw [hE, ENNReal.toReal_ofReal hq_nonneg]
  · show lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) =
      (eta1 L β).toReal - (gRate L β + (lossP L β).toReal / (flowG L β ^ 2 * chiReal L β ^ 3)) / 2
    rw [hforcing]
    ring
  · show (eta1 L β).toReal - (gRate L β + (lossP L β).toReal / (flowG L β ^ 2 * chiReal L β ^ 3)) / 2 ≤ 3 * flowLambda L β
    rw [add_div, mul_div_assoc] at hforcing
    linarith only [hforcing, hη, hg, hp_nonneg]

end Z6

end
