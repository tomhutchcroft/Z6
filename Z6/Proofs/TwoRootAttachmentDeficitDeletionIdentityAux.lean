module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
import Z6.Proofs.LastVisitExitWeightBounds
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables

/-! # Two-root attachment deficit deletion identity: helper lemmas (Aux) -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary271

open Z6.Auxiliary270

theorem attach_support_finite (L : ℕ) (A : Finset Site) :
    {u : Site | attachWeight L A u ≠ 0}.Finite := by
  have hsub : {u : Site | attachWeight L A u ≠ 0} ⊆ ⋃ a ∈ A,
      (fun x : Site => x + a) '' (Set.Icc (fun _ => -(L : ℤ)) (fun _ => (L : ℤ))) := by
    intro u hu
    have hu' : ∃ a ∈ A, interaction L (u - a) ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (Finset.sum_eq_zero fun a ha => h a ha)
    obtain ⟨a, ha, hne⟩ := hu'
    rw [interaction_eq_ite] at hne
    have hc : (u - a ≠ 0 ∧ ∀ i, |(u - a) i| ≤ (L : ℤ)) := by
      by_contra h
      exact hne (ite_eq_right_iff.mpr fun h' => absurd h' h)
    refine Set.mem_biUnion ha ⟨u - a, ⟨fun i => ?_, fun i => ?_⟩, by simp⟩
    · exact neg_le_of_abs_le (hc.2 i)
    · exact le_of_abs_le (hc.2 i)
  exact (Set.Finite.biUnion A.finite_toSet fun a _ => (Set.finite_Icc _ _).image _).subset hsub

/-- The integrand of the distinct-cluster term, with the convention `0` off the event. -/
noncomputable def Phi (U : Finset Site) (s p : ℕ) (u v : Site) (ω : Config) : ℝ≥0∞ :=
  if clusterOff U ω u ≠ clusterOff U ω v then
    ((clusterOff U ω u).encard : ℝ≥0∞) ^ s * ((clusterOff U ω v).encard : ℝ≥0∞) ^ p else 0

/-- The distinct-cluster term `𝔼^U[|K_u|^s |K_v|^p; K_u ≠ K_v]`. -/
noncomputable def Dis (L : ℕ) (β : ℝ≥0) (U : Finset Site) (s p : ℕ) (u v : Site) : ℝ≥0∞ :=
  ∫⁻ ω, Phi U s p u v ω ∂percolationMeasure L β

theorem Dis_eq (L : ℕ) (β : ℝ≥0) (U : Finset Site) (s p : ℕ) (u v : Site) :
    Dis L β U s p u v = ∫⁻ ω in {ω | clusterOff U ω u ≠ clusterOff U ω v},
      ((clusterOff U ω u).encard : ℝ≥0∞) ^ s * ((clusterOff U ω v).encard : ℝ≥0∞) ^ p
        ∂percolationMeasure L β := by
  classical
  rw [← lintegral_indicator (Auxiliary47.measurable_off_distinct U u v)]
  refine lintegral_congr fun ω => ?_
  simp only [Phi, Set.indicator_apply, Set.mem_ofPred_eq]

theorem offDeficit_eq (L : ℕ) (β : ℝ≥0) (U : Finset Site) (s p : ℕ) (u v : Site) :
    offDeficit L β U s p u v =
      (offMoment L β U s u).toReal * (offMoment L β U p v).toReal - (Dis L β U s p u v).toReal := by
  rw [Dis_eq]; rfl

theorem measurable_Phi (U : Finset Site) (s p : ℕ) (u v : Site) :
    Measurable (Phi U s p u v) := by
  classical
  have h1 : Measurable fun ω : Config => ((clusterOff U ω u).encard : ℝ≥0∞) ^ s *
      ((clusterOff U ω v).encard : ℝ≥0∞) ^ p :=
    ((Auxiliary47.measurable_clusterOff' U u |> fun h => Bridge.measurable_coe_encard.comp h).pow_const s).mul
      ((Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U v)).pow_const p)
  exact Measurable.ite (Auxiliary47.measurable_off_distinct U u v) h1 measurable_const

theorem closeAt_empty (η : Config) : closeAt (∅ : Finset Site) η = η := by
  funext e
  simp [closeAt]

/-- On the event `K_w^A = C` the distinct-cluster integrand splits. -/
theorem phi_split (A C : Finset Site) (hAC : Disjoint A C) (w : Site) (s p : ℕ)
    (hs : s ≠ 0) (hp : p ≠ 0) (u v : Site) (ω : Config)
    (hω : cluster (closeAt A ω) w = (C : Set Site)) :
    Phi A s p u v ω = Phi (A ∪ C) s p u v ω +
      restoredVolume s C u * ((clusterOff (A ∪ C) ω v).encard : ℝ≥0∞) ^ p +
      restoredVolume p C v * ((clusterOff (A ∪ C) ω u).encard : ℝ≥0∞) ^ s := by
  classical
  have hw : w ∈ C := show w ∈ (C : Set Site) from hω ▸ mem_cluster_self (closeAt A ω) w
  have hdisj (y : Site) (hy : y ∉ A) (hyC : y ∉ C) (v' : Site)
      (hv : v' ∈ cluster (closeAt A ω) y) : v' ∉ C := by
    intro hvC
    have hvx : v' ∈ cluster (closeAt A ω) w := hω.symm ▸ (show v' ∈ (C : Set Site) from hvC)
    have hxy := (cluster_eq_of_mem hv).symm.trans (cluster_eq_of_mem hvx)
    exact hyC (show y ∈ (C : Set Site) from (hxy.trans hω) ▸ mem_cluster_self (closeAt A ω) y)
  have F1 : ∀ y, y ∈ C → clusterOff A ω y = (C : Set Site) ∧ clusterOff (A ∪ C) ω y = ∅ := by
    intro y hy
    have hyA : y ∉ A := fun h => Finset.disjoint_left.mp hAC h hy
    refine ⟨?_, clusterOff_of_mem (Finset.mem_union_right A hy) ω⟩
    rw [clusterOff_of_notMem hyA, cluster_eq_of_mem (hω.symm ▸ (show y ∈ (C : Set Site) from hy)), hω]
  have F2 : ∀ y, y ∉ C → clusterOff A ω y = clusterOff (A ∪ C) ω y ∧
      clusterOff A ω y ≠ (C : Set Site) := by
    intro y hy
    by_cases hyA : y ∈ A
    · refine ⟨by rw [clusterOff_of_mem hyA, clusterOff_of_mem (Finset.mem_union_left C hyA)], ?_⟩
      rw [clusterOff_of_mem hyA]
      intro h
      have : w ∈ (∅ : Set Site) := h ▸ (show w ∈ (C : Set Site) from hw)
      exact this
    · have hyAC : y ∉ A ∪ C := by simp [hyA, hy]
      refine ⟨?_, ?_⟩
      · rw [clusterOff_of_notMem hyA, clusterOff_of_notMem hyAC, ← closeAt_comp A C ω,
          closeAt_preserves_cluster C (closeAt A ω) y (hdisj y hyA hy)]
      · rw [clusterOff_of_notMem hyA]
        intro h
        exact hy (show y ∈ C from by
          have : y ∈ cluster (closeAt A ω) y := mem_cluster_self _ y
          rw [h] at this
          exact this)
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
  · obtain ⟨a1, a2⟩ := F1 u hu
    obtain ⟨b1, b2⟩ := F1 v hv
    simp [Phi, a1, a2, b1, b2, hs, hp]
  · obtain ⟨a1, a2⟩ := F1 u hu
    obtain ⟨b1, b2⟩ := F2 v hv
    have b2' : (C : Set Site) ≠ clusterOff A ω v := fun h => b2 h.symm
    simp [Phi, a1, a2, b2', restoredVolume, hu, hv, ← b1, hs]
  · obtain ⟨a1, a2⟩ := F2 u hu
    obtain ⟨b1, b2⟩ := F1 v hv
    simp [Phi, b1, b2, a2, restoredVolume, hu, hv, ← a1, hp]
    exact mul_comm _ _
  · obtain ⟨a1, a2⟩ := F2 u hu
    obtain ⟨b1, b2⟩ := F2 v hv
    simp [Phi, ← a1, ← b1, restoredVolume, hu, hv]

theorem lintegral_cut {L : ℕ} {β : ℝ≥0} (hci : CondInd L β) (A : Finset Site) (w : Site)
    (C : ExteriorSet A) (Ψ : Config → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ∫⁻ ω in clusterEvent A w C.val, Ψ (closeAt (A ∪ C.val) ω) ∂percolationMeasure L β =
      percolationMeasure L β (clusterEvent A w C.val) *
        ∫⁻ ω, Ψ (closeAt (A ∪ C.val) ω) ∂percolationMeasure L β := by
  let μ := percolationMeasure L β
  have hcut : Measurable (closeAt (A ∪ C.val)) := measurable_closeAt _
  have hmap : (μ.restrict (clusterEvent A w C.val)).map (closeAt (A ∪ C.val)) =
      μ (clusterEvent A w C.val) • μ.map (closeAt (A ∪ C.val)) :=
    Auxiliary59.map_restrict_of_indep μ _ _ hcut
      (exterior_conditioning L β A C.val w C.property (fun E hE => hci C.val w E hE))
  rw [← lintegral_map hΨ hcut, hmap, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hΨ hcut]

theorem clusterOff_cut (U : Finset Site) (x : Site) (hx : x ∉ U) (ω : Config) :
    clusterOff U ω x = clusterOff (∅ : Finset Site) (closeAt U ω) x := by
  rw [clusterOff_of_notMem hx, clusterOff_of_notMem (Finset.notMem_empty x), closeAt_empty]

theorem Phi_cut (U : Finset Site) (s p : ℕ) (hs : s ≠ 0) (hp : p ≠ 0) (u v : Site) (ω : Config) :
    Phi U s p u v ω =
      (if u ∈ U ∨ v ∈ U then 0 else Phi (∅ : Finset Site) s p u v) (closeAt U ω) := by
  classical
  by_cases hu : u ∈ U
  · simp [Phi, clusterOff_of_mem hu, hs, hu]
  by_cases hv : v ∈ U
  · simp [Phi, clusterOff_of_mem hv, hp, hv]
  simp only [hu, hv, or_self, ite_false, Phi, clusterOff_cut U u hu, clusterOff_cut U v hv]

theorem measurable_Phi_cut (U : Finset Site) (s p : ℕ) (u v : Site) :
    Measurable (fun η : Config =>
      (if u ∈ U ∨ v ∈ U then 0 else Phi (∅ : Finset Site) s p u v) η) := by
  by_cases h : u ∈ U ∨ v ∈ U
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact measurable_Phi _ _ _ _ _

theorem off_cut (U : Finset Site) (m : ℕ) (hm : m ≠ 0) (y : Site) (ω : Config) :
    ((clusterOff U ω y).encard : ℝ≥0∞) ^ m =
      (if y ∈ U then 0 else fun η : Config => ((cluster η y).encard : ℝ≥0∞) ^ m)
        (closeAt U ω) := by
  by_cases hy : y ∈ U
  · simp [clusterOff_of_mem hy, hm, hy]
  · simp [hy, clusterOff_of_notMem hy]

theorem measurable_off_cut (U : Finset Site) (m : ℕ) (y : Site) :
    Measurable (fun η : Config =>
      (if y ∈ U then 0 else fun η : Config => ((cluster η y).encard : ℝ≥0∞) ^ m) η) := by
  by_cases hy : y ∈ U
  · simp only [hy, ite_true]; exact measurable_const
  · simp only [hy, ite_false]
    exact (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster y)).pow_const m

theorem Dis_decomp {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hci : CondInd L β) (A : Finset Site) (w : {x : Site // x ∉ A}) (s p : ℕ)
    (hs : s ≠ 0) (hp : p ≠ 0) (u v : Site) :
    Dis L β A s p u v = ∑' C : ExteriorSet A, prb L β A w C *
      (Dis L β (A ∪ C.val) s p u v +
        restoredVolume s C.val u * offMoment L β (A ∪ C.val) p v +
        restoredVolume p C.val v * offMoment L β (A ∪ C.val) s u) := by
  classical
  unfold Dis
  rw [lintegral_exterior_partition hβ A w]
  refine tsum_congr fun C => ?_
  have hE := measurable_clusterEvent A w C.val
  have hm1 : Measurable (Phi (A ∪ C.val) s p u v) := measurable_Phi _ _ _ _ _
  have hm2 : Measurable fun ω : Config => restoredVolume s C.val u *
      ((clusterOff (A ∪ C.val) ω v).encard : ℝ≥0∞) ^ p :=
    measurable_const.mul ((Bridge.measurable_coe_encard.comp
      (Auxiliary47.measurable_clusterOff' _ v)).pow_const p)
  have hm3 : Measurable fun ω : Config => restoredVolume p C.val v *
      ((clusterOff (A ∪ C.val) ω u).encard : ℝ≥0∞) ^ s :=
    measurable_const.mul ((Bridge.measurable_coe_encard.comp
      (Auxiliary47.measurable_clusterOff' _ u)).pow_const s)
  have hmv : Measurable fun ω : Config => ((clusterOff (A ∪ C.val) ω v).encard : ℝ≥0∞) ^ p :=
    (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' _ v)).pow_const p
  have hmu : Measurable fun ω : Config => ((clusterOff (A ∪ C.val) ω u).encard : ℝ≥0∞) ^ s :=
    (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' _ u)).pow_const s
  calc ∫⁻ ω in clusterEvent A w C.val, Phi A s p u v ω ∂percolationMeasure L β
      = ∫⁻ ω in clusterEvent A w C.val, (Phi (A ∪ C.val) s p u v ω +
          restoredVolume s C.val u * ((clusterOff (A ∪ C.val) ω v).encard : ℝ≥0∞) ^ p +
          restoredVolume p C.val v * ((clusterOff (A ∪ C.val) ω u).encard : ℝ≥0∞) ^ s)
          ∂percolationMeasure L β :=
        setLIntegral_congr_fun hE fun ω hω =>
          phi_split A C.val C.property w s p hs hp u v ω hω
    _ = (∫⁻ ω in clusterEvent A w C.val, Phi (A ∪ C.val) s p u v ω ∂percolationMeasure L β) +
        (∫⁻ ω in clusterEvent A w C.val, restoredVolume s C.val u *
          ((clusterOff (A ∪ C.val) ω v).encard : ℝ≥0∞) ^ p ∂percolationMeasure L β) +
        ∫⁻ ω in clusterEvent A w C.val, restoredVolume p C.val v *
          ((clusterOff (A ∪ C.val) ω u).encard : ℝ≥0∞) ^ s ∂percolationMeasure L β := by
        have hm12 : Measurable fun ω : Config => Phi (A ∪ C.val) s p u v ω +
            restoredVolume s C.val u * ((clusterOff (A ∪ C.val) ω v).encard : ℝ≥0∞) ^ p :=
          hm1.add hm2
        rw [lintegral_add_left hm12, lintegral_add_left hm1]
    _ = _ := by
        have e1 : ∫⁻ ω in clusterEvent A w C.val, Phi (A ∪ C.val) s p u v ω
            ∂percolationMeasure L β = prb L β A w C * Dis L β (A ∪ C.val) s p u v := by
          have := lintegral_cut hci A w C _ (measurable_Phi_cut (A ∪ C.val) s p u v)
          simp only [← Phi_cut _ s p hs hp] at this
          exact this
        have e2 : ∀ (y : Site) (m : ℕ), m ≠ 0 →
            ∫⁻ ω in clusterEvent A w C.val, ((clusterOff (A ∪ C.val) ω y).encard : ℝ≥0∞) ^ m
              ∂percolationMeasure L β = prb L β A w C * offMoment L β (A ∪ C.val) m y := by
          intro y m hm
          have := lintegral_cut hci A w C _ (measurable_off_cut (A ∪ C.val) m y)
          simp only [← off_cut _ m hm] at this
          exact this
        rw [e1, lintegral_const_mul _ hmv, lintegral_const_mul _ hmu, e2 v p hp, e2 u s hs]
        rw [show Dis L β (A ∪ C.val) s p u v = ∫⁻ ω, Phi (A ∪ C.val) s p u v ω
          ∂percolationMeasure L β from rfl]
        ring

theorem Dis_le_mul (L : ℕ) (β : ℝ≥0) (U : Finset Site) (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (x y : Site) : Dis L β U k l x y ≤ offMoment L β U k x * offMoment L β U l y := by
  let α := fun a : Fin k → Fin 6 → ℤ =>
    percolationMeasure L β {ω | ∀ i, a i ∈ clusterOff U ω x}
  let δ := fun b : Fin l → Fin 6 → ℤ =>
    percolationMeasure L β {ω | ∀ j, b j ∈ clusterOff U ω y}
  let γ := fun p : (Fin k → Fin 6 → ℤ) × (Fin l → Fin 6 → ℤ) =>
    percolationMeasure L β
      {ω | (∀ i, p.1 i ∈ clusterOff U ω x) ∧
        (∀ j, p.2 j ∈ clusterOff U ω y) ∧
        clusterOff U ω x ≠ clusterOff U ω y}
  have hineq : (∑' p, γ p) ≤ (∑' a, α a) * (∑' b, δ b) := by
    calc
      (∑' p, γ p) ≤
          ∑' p : (Fin k → Fin 6 → ℤ) × (Fin l → Fin 6 → ℤ), α p.1 * δ p.2 := by
        apply tsum_le_tsum
        intro p
        exact Auxiliary47.marked_tuples_le_product L β U hk hl x y p.1 p.2
      _ = _ := Auxiliary47.tsum_pair_mul α δ
  have hα : (∑' a, α a) = offMoment L β U k x :=
    (Auxiliary47.offMoment_eq_tsum_tuples L β U k x).symm
  have hδ : (∑' b, δ b) = offMoment L β U l y :=
    (Auxiliary47.offMoment_eq_tsum_tuples L β U l y).symm
  have hγ : (∑' p, γ p) = Dis L β U k l x y :=
    ((Auxiliary47.offJoint_eq_tsum_tuples L β U k l x y).symm).trans (Dis_eq L β U k l x y).symm
  rw [hα, hδ, hγ] at hineq
  exact hineq

theorem Dis_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site)
    (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) (x y : Site) : Dis L β U k l x y < ⊤ :=
  (Dis_le_mul L β U k l hk hl x y).trans_lt
    (ENNReal.mul_lt_top (Auxiliary47.offMoment_lt_top hβ U k x) (Auxiliary47.offMoment_lt_top hβ U l y))

theorem prb_sum_one {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    (w : {x : Site // x ∉ A}) : ∑' C : ExteriorSet A, prb L β A w C = 1 := by
  have h := lintegral_f_cluster hβ A w (fun _ => (1 : ℝ≥0∞))
  simp only [lintegral_const, measure_univ, mul_one] at h
  simpa [Fm] using h.symm

theorem moment_decomp {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hci : CondInd L β) (A : Finset Site) (w : {x : Site // x ∉ A}) (m : ℕ) (hm : m ≠ 0)
    (y : Site) :
    offMoment L β A m y = ∑' C : ExteriorSet A, prb L β A w C *
      (restoredVolume m C.val y + offMoment L β (A ∪ C.val) m y) := by
  have h := lintegral_f_mul_off hβ A w (fun _ => (1 : ℝ≥0∞)) m hm y hci
  simp only [one_mul] at h
  rw [Rr, Ss, ← tsum_add] at h
  rw [show offMoment L β A m y = ∫⁻ ω, ((clusterOff A ω y).encard : ℝ≥0∞) ^ m
    ∂percolationMeasure L β from rfl, h]
  refine tsum_congr fun C => ?_
  ring

theorem hasSum_toReal_of_ne_top {ι : Type*} (f : ι → ℝ≥0∞) (h : ∑' i, f i ≠ ⊤) :
    HasSum (fun i => (f i).toReal) (∑' i, f i).toReal := by
  rw [ENNReal.tsum_toReal_eq (fun i => ne_top_of_tsum_ne_top h i)]
  exact (ENNReal.summable_toReal h).hasSum

theorem rv_ne_top (m : ℕ) (C : Finset Site) (y : Site) : restoredVolume m C y ≠ ⊤ := by
  classical
  unfold restoredVolume
  split_ifs
  · rw [Set.encard_coe_eq_coe_finsetCard]
    exact ENNReal.pow_ne_top (by simp)
  · exact ENNReal.zero_ne_top

/-- Pure algebra of the three-root identity. -/
theorem key_algebra {a b DA Rs Rp Ea Eb X1 X2 X3 X4 : ℝ}
    (hA : a = Rs + Ea) (hB : b = Rp + Eb) (hDA : DA = X4 + X1 + X2) :
    (a * b - DA) - (X3 - X4) =
      (b * Rs - X1) + (a * Rp - X2) - (a * b - a * Eb - b * Ea + X3) := by
  subst hA hB hDA
  ring

theorem triple_identity {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hci : CondInd L β) (A : Finset Site)
    (hmono : ∀ (C : ExteriorSet A) (m : ℕ), 1 ≤ m → ∀ y,
      offMoment L β (A ∪ C.val) m y ≤ offMoment L β A m y)
    (hdef : ∀ (U : Finset Site) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y,
      0 ≤ offDeficit L β U k l x y)
    (w : {x : Site // x ∉ A}) (s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) (u v : Site) :
    (∑' C : ExteriorSet A, prb L β A w C * (restoredVolume s C.val u *
        (offMoment L β A p v - offMoment L β (A ∪ C.val) p v))) ≠ ⊤ ∧
    (∑' C : ExteriorSet A, prb L β A w C * (restoredVolume p C.val v *
        (offMoment L β A s u - offMoment L β (A ∪ C.val) s u))) ≠ ⊤ ∧
    (∑' C : ExteriorSet A, prb L β A w C * ((offMoment L β A s u - offMoment L β (A ∪ C.val) s u) *
        (offMoment L β A p v - offMoment L β (A ∪ C.val) p v))) ≠ ⊤ ∧
    (∑' C : ExteriorSet A, prb L β A w C * ENNReal.ofReal (offDeficit L β (A ∪ C.val) s p u v))
      ≠ ⊤ ∧
    offDeficit L β A s p u v -
      (∑' C : ExteriorSet A, prb L β A w C *
        ENNReal.ofReal (offDeficit L β (A ∪ C.val) s p u v)).toReal =
    ((∑' C : ExteriorSet A, prb L β A w C * (restoredVolume s C.val u *
        (offMoment L β A p v - offMoment L β (A ∪ C.val) p v))) +
     (∑' C : ExteriorSet A, prb L β A w C * (restoredVolume p C.val v *
        (offMoment L β A s u - offMoment L β (A ∪ C.val) s u)))).toReal -
    (∑' C : ExteriorSet A, prb L β A w C * ((offMoment L β A s u - offMoment L β (A ∪ C.val) s u) *
        (offMoment L β A p v - offMoment L β (A ∪ C.val) p v))).toReal := by
  have hs0 : s ≠ 0 := by omega
  have hp0 : p ≠ 0 := by omega
  set π : ExteriorSet A → ℝ≥0∞ := prb L β A w with hπdef
  set rs : ExteriorSet A → ℝ≥0∞ := fun C => restoredVolume s C.val u with hrs
  set rp : ExteriorSet A → ℝ≥0∞ := fun C => restoredVolume p C.val v with hrp
  set aC : ExteriorSet A → ℝ≥0∞ := fun C => offMoment L β (A ∪ C.val) s u with haC
  set bC : ExteriorSet A → ℝ≥0∞ := fun C => offMoment L β (A ∪ C.val) p v with hbC
  set DC : ExteriorSet A → ℝ≥0∞ := fun C => Dis L β (A ∪ C.val) s p u v with hDC
  set a : ℝ≥0∞ := offMoment L β A s u with ha
  set b : ℝ≥0∞ := offMoment L β A p v with hb
  set DA : ℝ≥0∞ := Dis L β A s p u v with hDA
  have hat : a ≠ ⊤ := (Auxiliary47.offMoment_lt_top hβ A s u).ne
  have hbt : b ≠ ⊤ := (Auxiliary47.offMoment_lt_top hβ A p v).ne
  have hπ1 : ∑' C, π C = 1 := prb_sum_one hβ A w
  have hπt : ∀ C, π C ≠ ⊤ := fun C => measure_ne_top _ _
  have hrst : ∀ C, rs C ≠ ⊤ := fun C => rv_ne_top s C.val u
  have hrpt : ∀ C, rp C ≠ ⊤ := fun C => rv_ne_top p C.val v
  have hmaC : ∀ C, aC C ≤ a := fun C => hmono C s hs u
  have hmbC : ∀ C, bC C ≤ b := fun C => hmono C p hp v
  have R2a : a = ∑' C, π C * (rs C + aC C) := moment_decomp hβ hci A w s hs0 u
  have R2b : b = ∑' C, π C * (rp C + bC C) := moment_decomp hβ hci A w p hp0 v
  have D1 : DA = ∑' C, π C * (DC C + rs C * bC C + rp C * aC C) :=
    Dis_decomp hβ hci A w s p hs0 hp0 u v
  have hconst : ∀ c : ℝ≥0∞, ∑' C, π C * c = c := fun c => by
    rw [ENNReal.tsum_mul_right, hπ1, one_mul]
  have hDCle : ∀ C, DC C ≤ aC C * bC C := fun C => Dis_le_mul L β _ s p hs hp u v
  have hDAle : DA ≤ a * b := Dis_le_mul L β A s p hs hp u v
  have hab : a * b ≠ ⊤ := ENNReal.mul_ne_top hat hbt
  -- finiteness of the sums
  have Frs : ∑' C, π C * rs C ≤ a := by
    rw [R2a]; exact tsum_le_tsum fun C => by gcongr; exact le_self_add
  have Fea : ∑' C, π C * aC C ≤ a := by
    rw [R2a]; exact tsum_le_tsum fun C => by gcongr; exact le_add_self
  have Frp : ∑' C, π C * rp C ≤ b := by
    rw [R2b]; exact tsum_le_tsum fun C => by gcongr; exact le_self_add
  have Feb : ∑' C, π C * bC C ≤ b := by
    rw [R2b]; exact tsum_le_tsum fun C => by gcongr; exact le_add_self
  have Fx3 : ∑' C, π C * (aC C * bC C) ≤ a * b := by
    rw [← hconst (a * b)]; exact tsum_le_tsum fun C => by
      gcongr <;> [exact hmaC C; exact hmbC C]
  have Fx4 : ∑' C, π C * DC C ≤ a * b := by
    rw [← hconst (a * b)]; exact tsum_le_tsum fun C => by
      gcongr; exact (hDCle C).trans (by gcongr <;> [exact hmaC C; exact hmbC C])
  have Fx1 : ∑' C, π C * (rs C * bC C) ≤ a * b := by
    calc _ ≤ ∑' C, (π C * rs C) * b := tsum_le_tsum fun C => by
          rw [mul_assoc]; gcongr; exact hmbC C
      _ = (∑' C, π C * rs C) * b := ENNReal.tsum_mul_right
      _ ≤ a * b := by gcongr
  have Fx2 : ∑' C, π C * (rp C * aC C) ≤ b * a := by
    calc _ ≤ ∑' C, (π C * rp C) * a := tsum_le_tsum fun C => by
          rw [mul_assoc]; gcongr; exact hmaC C
      _ = (∑' C, π C * rp C) * a := ENNReal.tsum_mul_right
      _ ≤ b * a := by gcongr
  have hba : b * a ≠ ⊤ := ENNReal.mul_ne_top hbt hat
  have FP1 : ∑' C, π C * (rs C * (b - bC C)) ≤ a * b := by
    calc _ ≤ ∑' C, (π C * rs C) * b := tsum_le_tsum fun C => by
          rw [mul_assoc]; gcongr; exact tsub_le_self
      _ = (∑' C, π C * rs C) * b := ENNReal.tsum_mul_right
      _ ≤ a * b := by gcongr
  have FP2 : ∑' C, π C * (rp C * (a - aC C)) ≤ b * a := by
    calc _ ≤ ∑' C, (π C * rp C) * a := tsum_le_tsum fun C => by
          rw [mul_assoc]; gcongr; exact tsub_le_self
      _ = (∑' C, π C * rp C) * a := ENNReal.tsum_mul_right
      _ ≤ b * a := by gcongr
  have FP3 : ∑' C, π C * ((a - aC C) * (b - bC C)) ≤ a * b := by
    rw [← hconst (a * b)]; exact tsum_le_tsum fun C => by
      gcongr <;> exact tsub_le_self
  have hdC : ∀ C : ExteriorSet A, offDeficit L β (A ∪ C.val) s p u v =
      (aC C).toReal * (bC C).toReal - (DC C).toReal := fun C => offDeficit_eq _ _ _ _ _ _ _
  have hdCle : ∀ C : ExteriorSet A, offDeficit L β (A ∪ C.val) s p u v ≤ (a * b).toReal := by
    intro C
    rw [hdC C]
    have h1 : (aC C).toReal * (bC C).toReal ≤ (a * b).toReal := by
      rw [ENNReal.toReal_mul]
      exact mul_le_mul (ENNReal.toReal_mono hat (hmaC C)) (ENNReal.toReal_mono hbt (hmbC C))
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_nonneg (a := DC C)]
  have FY : ∑' C, π C * ENNReal.ofReal (offDeficit L β (A ∪ C.val) s p u v) ≤ a * b := by
    rw [← hconst (a * b)]; exact tsum_le_tsum fun C => by
      gcongr
      calc _ ≤ ENNReal.ofReal ((a * b).toReal) := ENNReal.ofReal_le_ofReal (hdCle C)
        _ = a * b := ENNReal.ofReal_toReal hab
  refine ⟨ne_top_of_le_ne_top hab FP1, ne_top_of_le_ne_top hba FP2, ne_top_of_le_ne_top hab FP3,
    ne_top_of_le_ne_top hab FY, ?_⟩
  have T : ∀ (f : ExteriorSet A → ℝ≥0∞) (c : ℝ≥0∞), ∑' C, f C ≤ c → c ≠ ⊤ →
      HasSum (fun C => (f C).toReal) (∑' C, f C).toReal :=
    fun f c h hc => hasSum_toReal_of_ne_top f (ne_top_of_le_ne_top hc h)
  have Hπ : HasSum (fun C => (π C).toReal) 1 := by
    have := hasSum_toReal_of_ne_top π (by rw [hπ1]; exact ENNReal.one_ne_top)
    rwa [hπ1, ENNReal.toReal_one] at this
  have Hrs := T (fun C => π C * rs C) a Frs hat
  have Hrp := T (fun C => π C * rp C) b Frp hbt
  have Hea := T (fun C => π C * aC C) a Fea hat
  have Heb := T (fun C => π C * bC C) b Feb hbt
  have Hx3 := T (fun C => π C * (aC C * bC C)) (a * b) Fx3 hab
  have Hx4 := T (fun C => π C * DC C) (a * b) Fx4 hab
  have Hx1 := T (fun C => π C * (rs C * bC C)) (a * b) Fx1 hab
  have Hx2 := T (fun C => π C * (rp C * aC C)) (b * a) Fx2 hba
  have HP1 := T (fun C => π C * (rs C * (b - bC C))) (a * b) FP1 hab
  have HP2 := T (fun C => π C * (rp C * (a - aC C))) (b * a) FP2 hba
  have HP3 := T (fun C => π C * ((a - aC C) * (b - bC C))) (a * b) FP3 hab
  have HY := T (fun C => π C * ENNReal.ofReal (offDeficit L β (A ∪ C.val) s p u v)) (a * b) FY hab
  simp only [ENNReal.toReal_mul] at Hrs Hrp Hea Heb Hx3 Hx4 Hx1 Hx2 HP1 HP2 HP3 HY
  set Rs := (∑' C, π C * rs C).toReal with hRs
  set Rp := (∑' C, π C * rp C).toReal with hRp
  set Ea := (∑' C, π C * aC C).toReal with hEa
  set Eb := (∑' C, π C * bC C).toReal with hEb
  set X3 := (∑' C, π C * (aC C * bC C)).toReal with hX3
  set X4 := (∑' C, π C * DC C).toReal with hX4
  set X1 := (∑' C, π C * (rs C * bC C)).toReal with hX1
  set X2 := (∑' C, π C * (rp C * aC C)).toReal with hX2
  have hAr : a.toReal = Rs + Ea := by
    have : a = ∑' C, π C * rs C + ∑' C, π C * aC C := by
      rw [R2a, ← tsum_add]; exact tsum_congr fun C => by rw [mul_add]
    rw [this, ENNReal.toReal_add (ne_top_of_le_ne_top hat Frs) (ne_top_of_le_ne_top hat Fea)]
  have hBr : b.toReal = Rp + Eb := by
    have : b = ∑' C, π C * rp C + ∑' C, π C * bC C := by
      rw [R2b, ← tsum_add]; exact tsum_congr fun C => by rw [mul_add]
    rw [this, ENNReal.toReal_add (ne_top_of_le_ne_top hbt Frp) (ne_top_of_le_ne_top hbt Feb)]
  have hDAr : DA.toReal = X4 + X1 + X2 := by
    have : DA = ∑' C, π C * DC C + ∑' C, π C * (rs C * bC C) + ∑' C, π C * (rp C * aC C) := by
      rw [D1, ← tsum_add, ← tsum_add]; exact tsum_congr fun C => by ring
    rw [this, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top hab Fx4,
      ne_top_of_le_ne_top hab Fx1⟩) (ne_top_of_le_ne_top hba Fx2),
      ENNReal.toReal_add (ne_top_of_le_ne_top hab Fx4) (ne_top_of_le_ne_top hab Fx1)]
  have hP1 : (∑' C, π C * (rs C * (b - bC C))).toReal = b.toReal * Rs - X1 := by
    have h1 : HasSum (fun C => b.toReal * ((π C).toReal * (rs C).toReal) -
        (π C).toReal * ((rs C).toReal * (bC C).toReal)) (b.toReal * Rs - X1) :=
      (Hrs.mul_left b.toReal).sub Hx1
    have h2 : (fun C => (π C).toReal * ((rs C).toReal * (b - bC C).toReal)) =
        fun C => b.toReal * ((π C).toReal * (rs C).toReal) -
          (π C).toReal * ((rs C).toReal * (bC C).toReal) := by
      funext C
      rw [ENNReal.toReal_sub_of_le (hmbC C) hbt]; ring
    rw [h2] at HP1
    exact HP1.unique h1
  have hP2 : (∑' C, π C * (rp C * (a - aC C))).toReal = a.toReal * Rp - X2 := by
    have h1 : HasSum (fun C => a.toReal * ((π C).toReal * (rp C).toReal) -
        (π C).toReal * ((rp C).toReal * (aC C).toReal)) (a.toReal * Rp - X2) :=
      (Hrp.mul_left a.toReal).sub Hx2
    have h2 : (fun C => (π C).toReal * ((rp C).toReal * (a - aC C).toReal)) =
        fun C => a.toReal * ((π C).toReal * (rp C).toReal) -
          (π C).toReal * ((rp C).toReal * (aC C).toReal) := by
      funext C
      rw [ENNReal.toReal_sub_of_le (hmaC C) hat]; ring
    rw [h2] at HP2
    exact HP2.unique h1
  have hP3 : (∑' C, π C * ((a - aC C) * (b - bC C))).toReal =
      a.toReal * b.toReal - a.toReal * Eb - b.toReal * Ea + X3 := by
    have h1 : HasSum (fun C => (a.toReal * b.toReal) * (π C).toReal -
        a.toReal * ((π C).toReal * (bC C).toReal) - b.toReal * ((π C).toReal * (aC C).toReal) +
        (π C).toReal * ((aC C).toReal * (bC C).toReal))
        ((a.toReal * b.toReal) * 1 - a.toReal * Eb - b.toReal * Ea + X3) :=
      (((Hπ.mul_left (a.toReal * b.toReal)).sub (Heb.mul_left a.toReal)).sub
        (Hea.mul_left b.toReal)).add Hx3
    have h2 : (fun C => (π C).toReal * ((a - aC C).toReal * (b - bC C).toReal)) =
        fun C => (a.toReal * b.toReal) * (π C).toReal -
        a.toReal * ((π C).toReal * (bC C).toReal) - b.toReal * ((π C).toReal * (aC C).toReal) +
        (π C).toReal * ((aC C).toReal * (bC C).toReal) := by
      funext C
      rw [ENNReal.toReal_sub_of_le (hmaC C) hat, ENNReal.toReal_sub_of_le (hmbC C) hbt]; ring
    rw [h2] at HP3
    have := HP3.unique h1
    rw [this]; ring
  have hY : (∑' C, π C * ENNReal.ofReal (offDeficit L β (A ∪ C.val) s p u v)).toReal =
      X3 - X4 := by
    have h1 : HasSum (fun C => (π C).toReal * ((aC C).toReal * (bC C).toReal) -
        (π C).toReal * (DC C).toReal) (X3 - X4) := Hx3.sub Hx4
    have h2 : (fun C : ExteriorSet A => (π C).toReal * (ENNReal.ofReal
        (offDeficit L β (A ∪ C.val) s p u v)).toReal) =
        fun C => (π C).toReal * ((aC C).toReal * (bC C).toReal) -
          (π C).toReal * (DC C).toReal := by
      funext C
      rw [ENNReal.toReal_ofReal (hdef _ s p hs hp u v), hdC C]; ring
    rw [h2] at HY
    exact HY.unique h1
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hab FP1) (ne_top_of_le_ne_top hba FP2), hP1, hP2,
    hP3, hY, offDeficit_eq]
  have := key_algebra hAr hBr hDAr (X3 := X3)
  linarith

/-! ### Stage 1: reduction of the double sums over roots to finite sums -/

theorem tsum2_fin (Fs : Finset Site) (j : Site → ℝ) (hj : ∀ x, x ∉ Fs → j x = 0)
    (q : Site → Site → ℝ) :
    (∑' u, ∑' v, j u * j v * q u v) = ∑ u ∈ Fs, ∑ v ∈ Fs, j u * j v * q u v ∧
    (∀ u, Summable (fun v => j u * j v * q u v)) ∧
    Summable (fun u => ∑' v, j u * j v * q u v) := by
  have h1 : ∀ u, ∑' v, j u * j v * q u v = ∑ v ∈ Fs, j u * j v * q u v := fun u =>
    tsum_eq_sum (fun v hv => by simp [hj v hv])
  have h2 : ∀ u, u ∉ Fs → ∑' v, j u * j v * q u v = 0 := fun u hu => by
    rw [h1 u]; simp [hj u hu]
  refine ⟨?_, fun u => summable_of_ne_finset_zero (s := Fs) (fun v hv => by simp [hj v hv]),
    summable_of_ne_finset_zero (s := Fs) (fun u hu => h2 u hu)⟩
  rw [tsum_eq_sum (s := Fs) (fun u hu => h2 u hu)]
  exact Finset.sum_congr rfl fun u _ => h1 u

/-- The finite support of the attachment weight. -/
noncomputable def Fs (L : ℕ) (A : Finset Site) : Finset Site := (attach_support_finite L A).toFinset

theorem Fs_zero (L : ℕ) (A : Finset Site) : ∀ x, x ∉ Fs L A → attachWeight L A x = 0 := by
  intro x hx
  by_contra h
  exact hx ((Set.Finite.mem_toFinset _).2 h)

/-- The deficit of the double attachment sum, finite form. -/
noncomputable def Qf (L : ℕ) (β : ℝ≥0) (A : Finset Site) (s p : ℕ) (U : Finset Site) : ℝ :=
  ∑ u ∈ Fs L A, ∑ v ∈ Fs L A, attachWeight L A u * attachWeight L A v *
    offDeficit L β U s p u v

theorem B_facts (L : ℕ) (β : ℝ≥0) (A : Finset Site) (s p : ℕ) (C : Finset Site) :
    (∑' u : Site, ∑' v : Site, attachWeight L A u * attachWeight L A v *
      (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v)) =
      Qf L β A s p A - Qf L β A s p (A ∪ C) ∧
    (∀ u : Site, Summable (fun v : Site => attachWeight L A u * attachWeight L A v *
      (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v))) ∧
    Summable (fun u : Site => ∑' v : Site, attachWeight L A u * attachWeight L A v *
      (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v)) := by
  obtain ⟨h1, h2, h3⟩ := tsum2_fin (Fs L A) (attachWeight L A) (Fs_zero L A)
    (fun u v => offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v)
  refine ⟨?_, h2, h3⟩
  rw [h1]
  simp only [Qf, mul_sub, Finset.sum_sub_distrib]

theorem offMoment_le_vol {L : ℕ} (β : ℝ≥0) (U : Finset Site) (k : ℕ) (hk : k ≠ 0) (x : Site) :
    offMoment L β U k x ≤ volumeMoment L β k := by
  by_cases hx : x ∈ U
  · rw [offMoment_of_mem L β hx hk]; exact bot_le
  · exact Auxiliary226.offMoment_le_volumeMoment L β U k x hx

theorem offDeficit_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site)
    (s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) (u v : Site) :
    offDeficit L β U s p u v ≤ (volumeMoment L β s).toReal * (volumeMoment L β p).toReal := by
  rw [offDeficit_eq]
  have h1 : (offMoment L β U s u).toReal ≤ (volumeMoment L β s).toReal :=
    ENNReal.toReal_mono (volumeMoment_lt_top hβ s).ne (offMoment_le_vol β U s (by omega) u)
  have h2 : (offMoment L β U p v).toReal ≤ (volumeMoment L β p).toReal :=
    ENNReal.toReal_mono (volumeMoment_lt_top hβ p).ne (offMoment_le_vol β U p (by omega) v)
  have h3 := ENNReal.toReal_nonneg (a := Dis L β U s p u v)
  have h4 := mul_le_mul h1 h2 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  linarith

theorem Qf_nonneg {L : ℕ} {β : ℝ≥0}
    (hdef : ∀ (U : Finset Site) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y, 0 ≤ offDeficit L β U k l x y)
    (A : Finset Site) (s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) (U : Finset Site) :
    0 ≤ Qf L β A s p U :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (attachWeight_nonneg L A u) (attachWeight_nonneg L A v))
      (hdef U s p hs hp u v)

/-- A uniform bound for `Qf`. -/
noncomputable def Kb (L : ℕ) (β : ℝ≥0) (A : Finset Site) (s p : ℕ) : ℝ :=
  ∑ u ∈ Fs L A, ∑ v ∈ Fs L A, attachWeight L A u * attachWeight L A v *
    ((volumeMoment L β s).toReal * (volumeMoment L β p).toReal)

theorem Qf_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    (s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) (U : Finset Site) :
    Qf L β A s p U ≤ Kb L β A s p :=
  Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (offDeficit_le hβ U s p hs hp u v)
      (mul_nonneg (attachWeight_nonneg L A u) (attachWeight_nonneg L A v))

/-! ### Stage 2: the left-hand side -/

theorem sumJ_ne_top (L : ℕ) (A : Finset Site) :
    (∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x)) ≠ ⊤ := by
  classical
  have : (∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x)) =
      ∑ x ∈ (Fs L A).subtype (fun x => x ∉ A), ENNReal.ofReal (attachWeight L A x) :=
    tsum_eq_sum (fun x hx => by
      have : x.1 ∉ Fs L A := fun h => hx (Finset.mem_subtype.2 h)
      simp [Fs_zero L A _ this])
  rw [this]
  exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top

theorem lhs_facts {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hdef : ∀ (U : Finset Site) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y, 0 ≤ offDeficit L β U k l x y)
    (A : Finset Site) (s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p)
    (B : Finset Site → ℝ) (hB : ∀ C, B C = Qf L β A s p A - Qf L β A s p (A ∪ C)) :
    (∀ᵐ ω ∂percolationMeasure L β,
      Summable (fun C : clustersOff A ω => (mergeRate L A C).toReal * finLift B C)) ∧
    Integrable (fun ω => ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift B C)
      (percolationMeasure L β) ∧
    (∫ ω, ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift B C
        ∂percolationMeasure L β) =
      Qf L β A s p A * (∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x)).toReal -
      (∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
        ∑' C : ExteriorSet A, prb L β A x C *
          ENNReal.ofReal (Qf L β A s p (A ∪ C.val))).toReal := by
  classical
  set S : ℝ≥0∞ := ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) with hS
  have hSne : S ≠ ⊤ := sumJ_ne_top L A
  set G : Finset Site → ℝ≥0∞ := fun C => ENNReal.ofReal (Qf L β A s p (A ∪ C)) with hG
  have hGle : ∀ K : Set Site, finLift G K ≤ ENNReal.ofReal (Kb L β A s p) := by
    intro K
    unfold finLift
    split_ifs with h
    · exact ENNReal.ofReal_le_ofReal (Qf_le hβ A s p hs hp _)
    · exact bot_le
  have hBK : ∀ K : Set Site, K.Finite →
      finLift B K = Qf L β A s p A - (finLift G K).toReal := by
    intro K hK
    obtain ⟨D, hD⟩ : ∃ D : Finset Site, (D : Set Site) = K := ⟨hK.toFinset, hK.coe_toFinset⟩
    rw [← hD, finLift_coe, finLift_coe, hB, hG]
    simp only [ENNReal.toReal_ofReal (Qf_nonneg hdef A s p hs hp _)]
  set Θ : Config → ℝ≥0∞ := fun ω => ∑' C : clustersOff A ω, mergeRate L A C * finLift G C
    with hΘ
  have hΘ' : ∀ ω, Θ ω = ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
      finLift G (cluster (closeAt A ω) x) := fun ω => cluster_weight_eq_site L A ω (finLift G)
  have hSω : ∀ ω, (∑' C : clustersOff A ω, mergeRate L A C) = S := by
    intro ω
    have := cluster_weight_eq_site L A ω (fun _ => (1 : ℝ≥0∞))
    simpa using this
  have hΘle : ∀ ω, Θ ω ≤ S * ENNReal.ofReal (Kb L β A s p) := by
    intro ω
    rw [← hSω ω, ← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun C => by gcongr; exact hGle _
  have hKne : S * ENNReal.ofReal (Kb L β A s p) ≠ ⊤ := ENNReal.mul_ne_top hSne ENNReal.ofReal_ne_top
  have hΘne : ∀ ω, Θ ω ≠ ⊤ := fun ω => ne_top_of_le_ne_top hKne (hΘle ω)
  have hΘm : Measurable Θ := by
    have : Θ = fun ω => ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
        finLift G (cluster (closeAt A ω) x) := funext hΘ'
    rw [this]
    exact Measurable.tsum fun x => measurable_const.mul (measurable_finLift_exterior A x G)
  have hae : ∀ᵐ ω ∂percolationMeasure L β,
      Summable (fun C : clustersOff A ω => (mergeRate L A C).toReal * finLift B C) ∧
      (∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift B C) =
        Qf L β A s p A * S.toReal - (Θ ω).toReal := by
    filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with ω hω
    have hmne : ∀ C : clustersOff A ω, mergeRate L A C ≠ ⊤ := fun C =>
      ne_top_of_tsum_ne_top (by rw [hSω ω]; exact hSne) C
    have hsum1 : Summable (fun C : clustersOff A ω => (mergeRate L A C).toReal) :=
      ENNReal.summable_toReal (by rw [hSω ω]; exact hSne)
    have hsum1' : (∑' C : clustersOff A ω, (mergeRate L A C).toReal) = S.toReal := by
      rw [← ENNReal.tsum_toReal_eq hmne, hSω ω]
    have hGne : ∀ C : clustersOff A ω, finLift G C ≠ ⊤ := fun C =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hGle _)
    have hsum2 : Summable (fun C : clustersOff A ω => (mergeRate L A C * finLift G C).toReal) :=
      ENNReal.summable_toReal (hΘne ω)
    have hsum2' : (∑' C : clustersOff A ω, (mergeRate L A C * finLift G C).toReal) =
        (Θ ω).toReal :=
      (ENNReal.tsum_toReal_eq (fun C => ENNReal.mul_ne_top (hmne C) (hGne C))).symm
    have hpt : ∀ C : clustersOff A ω, (mergeRate L A C).toReal * finLift B C =
        Qf L β A s p A * (mergeRate L A C).toReal -
          (mergeRate L A C * finLift G C).toReal := by
      intro C
      rw [hBK _ (hω C), ENNReal.toReal_mul]
      ring
    refine ⟨(hsum1.mul_left _ |>.sub hsum2).congr fun C => (hpt C).symm, ?_⟩
    rw [tsum_congr hpt, (hsum1.mul_left _).tsum_sub hsum2, tsum_mul_left, hsum1', hsum2']
  have hint : ∫⁻ ω, Θ ω ∂percolationMeasure L β =
      ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
        ∑' C : ExteriorSet A, prb L β A x C * ENNReal.ofReal (Qf L β A s p (A ∪ C.val)) :=
    lintegral_weighted_cluster_sum hβ A G
  have hintne : ∫⁻ ω, Θ ω ∂percolationMeasure L β ≠ ⊤ := by
    refine ne_top_of_le_ne_top hKne ?_
    calc _ ≤ ∫⁻ _, S * ENNReal.ofReal (Kb L β A s p) ∂percolationMeasure L β :=
          lintegral_mono hΘle
      _ = _ := by simp
  have hinteg : Integrable (fun ω => (Θ ω).toReal) (percolationMeasure L β) :=
    integrable_toReal_of_lintegral_ne_top hΘm.aemeasurable hintne
  have hI : (∫ ω, (Θ ω).toReal ∂percolationMeasure L β) =
      (∫⁻ ω, Θ ω ∂percolationMeasure L β).toReal :=
    integral_toReal hΘm.aemeasurable (ae_of_all _ fun ω => (hΘne ω).lt_top)
  refine ⟨hae.mono fun ω h => h.1,
    ((integrable_const (Qf L β A s p A * S.toReal)).sub hinteg).congr
      (hae.mono fun ω h => h.2.symm), ?_⟩
  rw [integral_congr_ae (hae.mono fun ω h => h.2),
    integral_sub (integrable_const _) hinteg, hI, hint]
  simp

end Auxiliary271
end Z6

end
