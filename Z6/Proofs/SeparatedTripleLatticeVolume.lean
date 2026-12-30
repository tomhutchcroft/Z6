module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec5
import all Z6.Proofs.SeparatedTripleLatticeVolumeAux
import all Z6.Proofs.TripleGeneratorFreeBoxLimit
import all Z6.Proofs.TripleGeneratorFreeBoxLimitAux
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import all Z6.Proofs.MarkedContactShortStretchMoment
import all Z6.Proofs.MarkedContactTestBound
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux

/-! # Lattice volume term of the separated triple generator -/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary888

open Auxiliary839 (Site Config ClockPair cap late joint moved marks contacts weight hhK volK)
open Auxiliary2965 (size)

private noncomputable abbrev openScore (L : ℕ) (M : ℝ) (B : Finset Site) (u : Tuple) (w : Site)
    (p : ClockPair) : ℝ≥0∞ :=
  let σ := late p
  let τ := closeAt B σ
  let A := cluster τ (u 0)
  if cluster σ 0 = (B : Set Site) ∧ u 0 ∉ B ∧ w ∈ A ∧ (∀ i, u i ∈ A) then
    (cap M B / size B) * contactRow L p.1 u B *
      ∑' e : pivotalBonds τ (u 0) w,
        capDensity M (cluster (dropBond e τ) (u 0)) (cluster (dropBond e τ) w)
  else 0

private theorem cutScore_post (L : ℕ) (M : ℝ) (B : Finset Site) (u : Tuple) (w : Site) (p : ClockPair) :
    (∑' e : Bond, if late p e = true then cutScore L M B e u w p else 0) ≤
      openScore L M B u w p := by
  let σ := late p
  let τ := closeAt B σ
  let A := cluster τ (u 0)
  let good := cluster σ 0 = (B : Set Site) ∧ u 0 ∉ B ∧ w ∈ A ∧ (∀ i, u i ∈ A)
  have h (e : Bond) (he : σ e = true) (hroot : cluster (dropBond e σ) 0 = (B : Set Site))
      (hu : u 0 ∉ B) (hw : w ∉ B)
      (hne : cluster (dropBond e σ) w ≠ cluster (dropBond e σ) (u 0))
      (hl : linkAt e (cluster (dropBond e σ) (u 0)) (cluster (dropBond e σ) w))
      (hU : ∀ i, u i ∈ cluster (dropBond e σ) (u 0)) :
      good ∧ e ∈ pivotalBonds τ (u 0) w ∧
        cluster (dropBond e τ) (u 0) = cluster (dropBond e σ) (u 0) ∧
        cluster (dropBond e τ) w = cluster (dropBond e σ) w ∧
        contactRow L (dropBond e p.1) u B = contactRow L p.1 u B := by
    obtain ⟨a, ha, c, hc, heq⟩ := hl
    let θ := dropBond e σ
    have hσ : Function.update θ e true = σ := by
      rw [Function.update_idem, Function.update_eq_self_iff.mpr he.symm]
    have haB := outside_cluster hroot hu ha
    have hcB := outside_cluster hroot hw hc
    have hend : ∀ z ∈ e.1, z ∉ B := by
      intro z hz
      rw [heq, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    have hB' : cluster σ 0 = (B : Set Site) := by
      have hz : ∀ z ∈ e.1, z ∉ cluster θ 0 := fun z hz => by
        change z ∉ cluster (dropBond e σ) 0
        rw [hroot]
        exact hend z hz
      exact hσ ▸ (cluster_update_id_of_missing hz).trans hroot
    have hA' : cluster σ (u 0) = cluster θ (u 0) ∪ cluster θ w := by
      rw [← hσ, Auxiliary631.cluster_update_true_merge heq ha hc]
    have hA : cluster τ (u 0) = cluster σ (u 0) :=
      Auxiliary530.cluster_closeAt_eq_of_disjoint (fun _ => outside_cluster hB' hu)
    have heτ : τ e = true := by
      unfold τ closeAt
      rw [ite_eq_right (fun ⟨z, hzB, hze⟩ => hend z hze hzB), he]
    have hclose (x : Site) (hx : x ∉ B) :
        cluster (dropBond e τ) x = cluster θ x := by
      change cluster (Function.update (closeAt B σ) e false) x = cluster θ x
      rw [Auxiliary530.update_closeAt]
      exact Auxiliary530.cluster_closeAt_eq_of_disjoint (fun _ => outside_cluster hroot hx)
    have hpiv : e ∈ pivotalBonds τ (u 0) w := by
      refine ⟨heτ, ?_, ?_⟩
      · rw [hA, hA']
        exact Or.inr (mem_cluster_self ..)
      · rw [hclose _ hu]
        exact fun hm => hne (cluster_eq_of_mem hm)
    have hU' (i : Fin 3) : u i ∈ A := by
      change u i ∈ cluster τ (u 0)
      rw [hA,hA']
      exact Or.inl (hU i)
    refine ⟨⟨hB', hu, hpiv.2.1, hU'⟩, hpiv, hclose _ hu, hclose _ hw, tsum_congr fun v => ?_⟩
    have hsepU := sep_drop (early_le_late p) heq u hU
      (fun hh => hne ((cluster_eq_of_mem hc).symm.trans (cluster_eq_of_mem hh.2)))
    have hv (i : Fin 3) : (v i).1 ∈ cluster θ 0 := hroot.symm ▸ (v i).2
    have hsepV := sep_drop (early_le_late p) heq (fun i => (v i).1) hv
      (fun hh => haB (Finset.mem_coe.mp (hroot ▸ hh.1)))
    simp only [contacts, hsepU, hsepV]
  by_cases hg : good
  · change _ ≤ if good then _ else _
    rw [ite_eq_left hg, ← ENNReal.tsum_mul_left]
    rw [tsum_subtype (pivotalBonds τ (u 0) w) (fun e => (cap M B / size B) *
      contactRow L p.1 u B * capDensity M (cluster (dropBond e τ) (u 0)) (cluster (dropBond e τ) w))]
    refine tsum_le_tsum fun e => ?_
    by_cases he : σ e = true
    · rw [ite_eq_left he]
      dsimp only [cutScore]
      split_ifs with hc
      · obtain ⟨_, hpiv, hA, hC, hrow⟩ := h e he hc.1 hc.2.1 hc.2.2.1
          hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
        rw [Set.indicator_of_mem hpiv, hA, hC, hrow]
        apply le_of_eq
        ac_rfl
      · exact bot_le
    · rw [ite_eq_right he]
      exact bot_le
  · change _ ≤ if good then _ else _
    rw [ite_eq_right hg]
    apply le_of_eq
    apply tsum_eq_zero_iff.mpr
    intro e
    by_cases he : σ e = true
    · rw [ite_eq_left he]
      dsimp only [cutScore]
      rw [ite_eq_right]
      exact fun hc => hg ((h e he hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
        hc.2.2.2.2.1 hc.2.2.2.2.2).1)
    · exact ite_eq_right he

private theorem expand_next (σ : Config) (A B : Set Site) (F : Set Site → ℝ≥0∞) :
    (∑' C : nextClusters σ A B, F C) = ∑' C : others σ B, if C.1 ≠ A then F C else 0 := by
  let e : nextClusters σ A B ≃ {C : others σ B // C.1 ≠ A} :=
    ⟨fun C => ⟨⟨C, C.2.1, C.2.2.2⟩, C.2.2.1⟩,
      fun C => ⟨C.1.1, C.1.2.1, C.2, C.1.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  refine (e.tsum_eq (fun C => F C.1.1)).trans ?_
  refine (tsum_subtype {C : others σ B | C.1 ≠ A} (fun C => F C.1)).trans ?_
  exact tsum_congr fun C => by by_cases h : C.1 ≠ A <;> simp [h]

private theorem tsum_pair_marks (σ : Config) (B : Set Site) (hB : B ∈ clusters σ)
    (F : Set Site → Set Site → Tuple → Site → ℝ≥0∞) :
    (∑' A : others σ B, ∑' C : nextClusters σ A B,
      ∑' u : Fin 3 → A.1, ∑' w : C.1, F A C (fun i => u i) w) =
    ∑' u : Tuple, ∑' w : Site,
      if u 0 ∉ B ∧ w ∉ B ∧ cluster σ w ≠ cluster σ (u 0) ∧
        (∀ i, u i ∈ cluster σ (u 0)) then F (cluster σ (u 0)) (cluster σ w) u w else 0 := by
  calc
    _ = ∑' A : others σ B, ∑' u : Tuple,
        if ∀ i, u i ∈ A.1 then ∑' C : nextClusters σ A B, ∑' w : C.1, F A C u w else 0 := by
      apply tsum_congr
      intro A
      rw [tsum_comm]
      exact tuple_tsum A.1 (fun u => ∑' C : nextClusters σ A B, ∑' w : C.1, F A C u w)
    _ = ∑' u : Tuple, if u 0 ∉ B ∧ (∀ i, u i ∈ cluster σ (u 0)) then
        (∑' C : nextClusters σ (cluster σ (u 0)) B, ∑' w : C.1,
          F (cluster σ (u 0)) C u w) else 0 := by
      rw [tsum_comm]
      exact tsum_congr fun u => tsum_choose_tuple σ B hB u
        (fun A => ∑' C : nextClusters σ A B, ∑' w : C.1, F A C u w)
    _ = _ := by
      apply tsum_congr
      intro u
      let A := cluster σ (u 0)
      by_cases hu : u 0 ∉ B ∧ (∀ i, u i ∈ A)
      · rw [ite_eq_left hu, expand_next σ A B (fun C => ∑' w : C, F A C u w)]
        conv_lhs =>
          enter [1, C]
          rw [show (if C.1 ≠ A then (∑' w : C.1, F A C u w) else 0) =
            ∑' w : Site, if w ∈ C.1 then (if C.1 ≠ A then F A C u w else 0) else 0 by
            by_cases hC : C.1 ≠ A
            · rw [ite_eq_left hC]
              refine (tsum_subtype C.1 (fun w => F A C u w)).trans ?_
              exact tsum_congr fun w => by by_cases h : w ∈ C.1 <;> simp [hC,h]
            · simp [hC]]
        rw [tsum_comm]
        apply tsum_congr
        intro w
        rw [tsum_choose_cluster σ B hB w (fun C => if C ≠ A then F A C u w else 0)]
        simp [A, hu.1, show ∀ i, u i ∈ cluster σ (u 0) from hu.2, ite_and]
      · rw [ite_eq_right hu, eq_comm]
        exact tsum_eq_zero_iff.mpr fun w => ite_eq_right
          (fun h => hu ⟨h.1, h.2.2.2⟩)

private theorem merge_bonds (L : ℕ) {A C : Set Site} (hA : A.Finite) (hC : C.Finite)
    (hd : Disjoint A C) :
    mergeRate L A C = ∑' e : Bond, if linkAt e A C then ENNReal.ofReal (bondRate L e) else 0 := by
  have h (x : Site) (hx : x ∈ hA.toFinset) : x ∉ hC.toFinset :=
    fun hy => (Set.disjoint_left.mp hd) (hA.mem_toFinset.mp hx) (hC.mem_toFinset.mp hy)
  simpa only [Auxiliary556.link, linkAt, hA.mem_toFinset, hC.mem_toFinset,
    hA.coe_toFinset, hC.coe_toFinset] using Auxiliary556.merge L hA.toFinset hC.toFinset h

private theorem volPair_expand (L : ℕ) (M : ℝ) (p : ClockPair) (B : Finset Site)
    (hB : cluster (late p) 0 = (B : Set Site)) (hfin : ∀ x, (cluster (late p) x).Finite) :
    row p (fun B A => volPair L M p A B) =
      ∑' u : Tuple, ∑' w : Site, ∑' e : Bond,
        ENNReal.ofReal (bondRate L e) *
          (if late p e = false then cutScore L M B e u w p else 0) := by
  let σ := late p
  let F (A C : Set Site) (u : Tuple) (_w : Site) :=
    ∑' e : Bond, if linkAt e A C then ENNReal.ofReal (bondRate L e) *
      ((cap M B / size B) * capDensity M A C * contactRow L p.1 u B) else 0
  have hBc : (B : Set Site) ∈ clusters σ := ⟨0,hB⟩
  calc
    _ = ∑' A : others σ (B : Set Site), ∑' C : nextClusters σ A B,
        ∑' u : Fin 3 → A.1, ∑' w : C.1, F A C (fun i => u i) w := by
      change (∑' A : others σ (cluster σ 0), volPair L M p A (cluster σ 0)) /
        size (cluster σ 0) = _
      rw [hB, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun A => ?_
      dsimp only [volPair]
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun C => ?_
      have hfA : A.1.Finite := by obtain ⟨x,hx⟩ := A.2.1; exact hx ▸ hfin x
      obtain ⟨c,hc⟩ := C.2.1
      have hfC : C.1.Finite := hc ▸ hfin c
      have hd : Disjoint A.1 C.1 := by
        rw [Set.disjoint_left]
        exact fun x ha hc => C.2.2.1 ((label_component C.2.1 hc).symm.trans (label_component A.2.1 ha))
      have hsize : size C.1 * capDensity M A C = cap M (A.1 ∪ C.1) - cap M A := by
        apply ENNReal.mul_div_cancel _ (size_ne_top hfC)
        rw [← hc]
        exact size_ne_zero σ c
      dsimp only [volK, marks, F]
      rw [← hsize, div_eq_mul_inv, merge_bonds L hfA hfC hd]
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun u => ?_
      simp only [ENNReal.tsum_set_const]
      have he (e : Bond) : (if linkAt e A C then ENNReal.ofReal (bondRate L e) else 0) *
          (cap M B * (size B)⁻¹ * capDensity M A C * contactRow L p.1 (fun i => u i) B) =
          if linkAt e A C then ENNReal.ofReal (bondRate L e) *
            (cap M B * (size B)⁻¹ * capDensity M A C * contactRow L p.1 (fun i => u i) B) else 0 := by
        split_ifs <;> simp
      simp only [← he, ENNReal.tsum_mul_right, contactRow, size]
      ac_rfl
    _ = _ := by
      rw [tsum_pair_marks σ (B : Set Site) hBc F]
      refine tsum_congr fun u => tsum_congr fun w => ?_
      let G (e : Bond) := if linkAt e (cluster σ (u 0)) (cluster σ w) then
        ENNReal.ofReal (bondRate L e) * ((cap M B / size B) *
          capDensity M (cluster σ (u 0)) (cluster σ w) * contactRow L p.1 u B) else 0
      let Q := u 0 ∉ (B : Set Site) ∧ w ∉ (B : Set Site) ∧
        cluster σ w ≠ cluster σ (u 0) ∧ (∀ i, u i ∈ cluster σ (u 0))
      trans ∑' e : Bond, if Q then G e else 0
      · by_cases hQ : Q
        · rw [ite_eq_left hQ]
          exact tsum_congr fun e => (ite_eq_left hQ).symm
        · rw [ite_eq_right hQ]
          exact (tsum_eq_zero_iff.mpr fun e => ite_eq_right hQ).symm
      refine tsum_congr fun e => ?_
      dsimp only [G,Q]
      by_cases he : σ e = false
      · have heω : p.1 e = false := Bool.eq_false_iff.mpr
          (fun hh => Bool.false_ne_true (he.symm.trans (by simp [σ,late,hh])))
        have hdrop : Function.update σ e false = σ := Function.update_eq_self_iff.mpr he.symm
        have hdropω : Function.update p.1 e false = p.1 := Function.update_eq_self_iff.mpr heω.symm
        have hroot : cluster σ 0 = (B : Set Site) := hB
        simp only [cutScore, dropBond, show late p = σ from rfl, he, ite_true, hdrop, hdropω, hroot, true_and]
        split_ifs <;> simp_all
      · rw [ite_eq_right he, mul_zero]
        split_ifs with hg hl
        · obtain ⟨a,ha,c,hc,heq⟩ := hl
          have hop : σ e = true := Bool.eq_true_of_not_eq_false he
          have heqσ : Function.update σ e true = σ := Function.update_eq_self_iff.mpr hop.symm
          have hu : cluster σ (u 0) = cluster σ (u 0) ∪ cluster σ w := by
            simpa only [heqσ] using
              Auxiliary631.cluster_update_true_merge heq ha hc
          exact False.elim (hg.2.2.1 (cluster_eq_of_mem
            (hu.symm ▸ Or.inr (mem_cluster_self σ w))))
        · rfl
        · rfl

private theorem marks_meas (L : ℕ) (A B : Set Site) :
    Measurable fun ω => marks A B (contacts L ω) :=
  Measurable.tsum fun u => Measurable.tsum fun v => contacts_meas L (fun i => u i) (fun i => v i)

private theorem volPair_meas {L : ℕ} {y b : ℝ≥0} (hy : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (M : ℝ) (A B : Finset Site) :
    AEMeasurable (fun p => volPair L M p A B) (joint L y b) := by
  let G (C : Finset Site) (p : ClockPair) :=
    if (C : Set Site) ∈ clusters (late p) ∧ C ≠ A ∧ C ≠ B then volK L M p.1 A B C else 0
  have hm (C : Finset Site) : Measurable (G C) := by
    have h : {p : ClockPair | (C : Set Site) ∈ clusters (late p)} =
        ⋃ x : Site, {p : ClockPair | cluster (late p) x = (C : Set Site)} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, clusters, Set.mem_range]
    have h' : MeasurableSet {p : ClockPair | (C : Set Site) ∈ clusters (late p)} := by
      rw [h]
      exact MeasurableSet.iUnion fun x => (measurableSet_cluster_eq x C).preimage Auxiliary243.measurable_late
    exact (measurable_const.mul ((marks_meas L A B).comp measurable_fst)).ite
      (h'.inter (MeasurableSet.const _)) measurable_const
  have hm' : Measurable (fun p => ∑' C : Finset Site, G C p) := Measurable.tsum hm
  refine hm'.aemeasurable.congr ?_
  filter_upwards [ae_finite_late hy hb] with p hp
  let Q : Set (Finset Site) := {C | (C : Set Site) ∈ clusters (late p) ∧ C ≠ A ∧ C ≠ B}
  have hfin (C : nextClusters (late p) A B) : C.1.Finite := by
    obtain ⟨x,hx⟩ := C.2.1
    exact hx ▸ hp x
  let e : nextClusters (late p) A B ≃ Q :=
    ⟨fun C => ⟨(hfin C).toFinset, by
        refine ⟨(hfin C).coe_toFinset.symm ▸ C.2.1, ?_, ?_⟩
        · intro h
          exact C.2.2.1 ((hfin C).coe_toFinset.symm.trans (congrArg (fun D : Finset Site => (D : Set Site)) h))
        · intro h
          exact C.2.2.2.1 ((hfin C).coe_toFinset.symm.trans (congrArg (fun D : Finset Site => (D : Set Site)) h))⟩,
      fun C => ⟨C.1, C.2.1, fun h => C.2.2.1 (Finset.coe_injective h),
        fun h => C.2.2.2 (Finset.coe_injective h), fun n hn => by cases hn⟩,
      fun C => Subtype.ext (hfin C).coe_toFinset, fun C => Subtype.ext
        (Finset.coe_injective (Set.Finite.coe_toFinset _))⟩
  change (∑' C, G C p) = _
  calc
    _ = ∑' C : Q, volK L M p.1 A B C := by
      refine Eq.trans (tsum_congr fun C => ?_) (tsum_subtype Q (fun C => volK L M p.1 A B C)).symm
      change (if C ∈ Q then _ else 0) = Q.indicator (fun C => volK L M p.1 A B C) C
      by_cases hC : C ∈ Q <;> simp [hC]
    _ = _ := by
      refine (e.tsum_eq (fun C : Q => volK L M p.1 A B C.1)).symm.trans ?_
      exact tsum_congr fun C => by simp only [e, Equiv.coe_fn_mk, (hfin C).coe_toFinset]

private theorem volPair_shift (L : ℕ) (M : ℝ) (p : ClockPair) (z : Site) (A B : Set Site) :
    volPair L M (shiftConfig z p.1, shiftConfig z p.2) (moved z A) (moved z B) =
      volPair L M p A B := by
  dsimp only [volPair]
  rw [late_shift]
  apply Auxiliary839.label_sum_shift
  · intro C
    have hP (D : Set Site) : present D := fun n hn => by cases hn
    exact and_congr (not_congr (moved z).injective.eq_iff)
      (and_congr (not_congr (moved z).injective.eq_iff) ⟨fun _ => hP _, fun _ => hP _⟩)
  · intro C
    dsimp only [volK]
    rw [show moved z A ∪ moved z C = moved z (A ∪ C) from (Set.image_union _ _ _).symm,
      Auxiliary839.cap_shift, Auxiliary839.cap_shift, Auxiliary839.cap_shift, Auxiliary839.contacts_shift,
      show mergeRate L (moved z A) (moved z C) = mergeRate L A C from Auxiliary45.mergeRate_shift L A C z]

private theorem hh_shift (L : ℕ) (M : ℝ) (p : ClockPair) (z : Site) (A B : Set Site) :
    hhK L M (shiftConfig z p.1) (moved z A) (moved z B) = hhK L M p.1 A B := by
  dsimp only [hhK]
  rw [Auxiliary839.cap_shift, Auxiliary839.cap_shift, Auxiliary839.contacts_shift]

private theorem root_expand {L : ℕ} {y b : ℝ≥0} (hy : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (G : ClockPair → ℝ≥0∞)
    (F : Finset Site → ClockPair → ℝ≥0∞)
    (h : ∀ p (B : Finset Site), cluster (late p) 0 = (B : Set Site) → (∀ x, (cluster (late p) x).Finite) →
      G p = F B p)
    (hz : ∀ p (B : Finset Site), cluster (late p) 0 ≠ (B : Set Site) → F B p = 0) :
    (∫⁻ p, G p ∂joint L y b) = ∫⁻ p, ∑' B : Finset Site, F B p ∂joint L y b := by
  apply lintegral_congr_ae
  filter_upwards [ae_finite_late hy hb] with p hp
  rw [tsum_eq_single (hp 0).toFinset]
  · exact h p _ (hp 0).coe_toFinset.symm hp
  · exact fun B hB => hz p B fun he => hB (Finset.coe_injective (he.symm.trans (hp 0).coe_toFinset.symm))

private theorem volume_to_open {L : ℕ} {y b : ℝ≥0} (hL : 1 ≤ L) (hy : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hb0 : 0 < b) (M : ℝ) :
    (∫⁻ p, row p (volPair L M p) ∂joint L y b) ≤
      ENNReal.ofReal (switchFactor L b) *
        ∫⁻ p, ∑' B : Finset Site, ∑' u : Tuple, ∑' w : Site, openScore L M B u w p
          ∂joint L y b := by
  let μ := joint L y b
  let V (B : Finset Site) (u : Tuple) (w : Site) (e : Bond) (p : ClockPair) :=
    ENNReal.ofReal (bondRate L e) * (if late p e = false then cutScore L M B e u w p else 0)
  let U (B : Finset Site) (u : Tuple) (w : Site) (e : Bond) (p : ClockPair) :=
    if late p e = true then cutScore L M B e u w p else 0
  have hm (B u w e) (v : Bool) :
      Measurable (fun p => if late p e = v then cutScore L M B e u w p else 0) :=
    (cutScore_meas L M B e u w).ite
      (((measurable_pi_apply e).comp Auxiliary243.measurable_late) (measurableSet_singleton v)) measurable_const
  have hV (B u w e) : Measurable (V B u w e) := measurable_const.mul (hm B u w e false)
  have hU (B u w e) : Measurable (U B u w e) := hm B u w e true
  rw [reroot_pair_joint hy hb (volPair L M) (volPair_meas hy hb M) (volPair_shift L M)]
  rw [root_expand hy hb _ (fun B p => ∑' u, ∑' w, ∑' e, V B u w e p)
    (fun p B h hf => volPair_expand L M p B h hf)]
  · have sum_int (F : Finset Site → Tuple → Site → Bond → ClockPair → ℝ≥0∞)
        (hF : ∀ B u w e, Measurable (F B u w e)) :
        (∫⁻ p, ∑' B, ∑' u, ∑' w, ∑' e, F B u w e p ∂μ) =
          ∑' B, ∑' u, ∑' w, ∑' e, ∫⁻ p, F B u w e p ∂μ := by
      rw [lintegral_tsum fun B => (Measurable.tsum fun u => Measurable.tsum fun w =>
        Measurable.tsum fun e => hF B u w e).aemeasurable]
      refine tsum_congr fun B => ?_
      rw [lintegral_tsum fun u => (Measurable.tsum fun w => Measurable.tsum fun e => hF B u w e).aemeasurable]
      refine tsum_congr fun u => ?_
      rw [lintegral_tsum fun w => (Measurable.tsum fun e => hF B u w e).aemeasurable]
      exact tsum_congr fun w => lintegral_tsum fun e => (hF B u w e).aemeasurable
    calc
      _ = ∑' B, ∑' u, ∑' w, ∑' e, ∫⁻ p, V B u w e p ∂μ := sum_int V hV
      _ ≤ ENNReal.ofReal (switchFactor L b) *
          (∑' B, ∑' u, ∑' w, ∑' e, ∫⁻ p, U B u w e p ∂μ) := by
        simp only [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun B => tsum_le_tsum fun u => tsum_le_tsum fun w => tsum_le_tsum fun e => ?_
        rw [show (∫⁻ p, V B u w e p ∂μ) =
          ENNReal.ofReal (bondRate L e) * ∫⁻ p, (if late p e = false then cutScore L M B e u w p else 0) ∂μ
          from lintegral_const_mul _ (hm B u w e false)]
        exact cutScore_switch hL hy hb0 M B e u w
      _ ≤ _ := by
        rw [← sum_int U hU]
        exact mul_le_mul_of_nonneg_left (lintegral_mono fun p =>
          tsum_le_tsum fun B => tsum_le_tsum fun u => tsum_le_tsum fun w => cutScore_post L M B u w p) (zero_le : 0 ≤ ENNReal.ofReal (switchFactor L b))
  · intro p B hroot
    refine tsum_eq_zero_iff.mpr fun u => tsum_eq_zero_iff.mpr fun w => tsum_eq_zero_iff.mpr fun e => ?_
    by_cases he : late p e = false
    · have hdrop : dropBond e (late p) = late p := Function.update_eq_self_iff.mpr he.symm
      simp [V, cutScore, he, hdrop, hroot]
    · simp [V, he]

private noncomputable abbrev errTest (M : ℝ) (k : ℕ) (R : ℝ) (σ : Config) (u : Tuple) (w : Site) :=
  (pivotalDist σ (u 0) w : ℝ≥0∞) *
    ((if shortStretch σ (u 0) w k R then 1 else 0) + ENNReal.ofReal (Real.exp (-R/M)))

private noncomputable abbrev exteriorRow (L : ℕ) (M : ℝ) (k : ℕ) (R : ℝ) (B : Finset Site) (σ : Config) :=
  ∑' u : Tuple, ∑' w : Site,
    if u 0 ∉ B ∧ w ∈ cluster σ (u 0) ∧ (∀ i, u i ∈ cluster σ (u 0)) then
      (∏ i, ENNReal.ofReal (attachWeight L B (u i))) * errTest M k R σ u w
    else 0

private theorem exterior_meas (L : ℕ) (M : ℝ) (k : ℕ) (R : ℝ) (B : Finset Site) :
    Measurable (exteriorRow L M k R B) := by
  apply Measurable.tsum
  intro u
  apply Measurable.tsum
  intro w
  have hp : Measurable (fun σ : Config => (pivotalDist σ (u 0) w : ℝ≥0∞)) :=
    (measurable_of_countable (f := fun n : ℕ => (n : ℝ≥0∞))).comp (Auxiliary107.pivotalDist_measurable (u 0) w)
  have hg : MeasurableSet {σ : Config | ∀ i, u i ∈ cluster σ (u 0)} := by
    simpa only [← Set.ofPred_forall] using MeasurableSet.iInter
      (fun i : Fin 3 => mem_cluster_meas (u 0) (u i))
  exact (measurable_const.mul (hp.mul ((measurable_const.ite
    (measurableSet_shortStretch (u 0) w k R) measurable_const).add measurable_const))).ite
      ((MeasurableSet.const (u 0 ∉ B)).inter ((mem_cluster_meas (u 0) w).inter hg)) measurable_const

private theorem contactRow_le (L : ℕ) (ω : Config) (u : Tuple) (B : Finset Site) :
    contactRow L ω u B ≤ ∏ i, ENNReal.ofReal (attachWeight L B (u i)) := by
  calc
    _ ≤ ∑' v : Fin 3 → (B : Set Site), weight L u (fun i => (v i).1) :=
      tsum_le_tsum fun v => by unfold contacts; split_ifs <;> simp
    _ = _ := by
      unfold weight
      rw [Auxiliary556.prod_tsum_weights (fun (i : Fin 3) (v : (B : Set Site)) =>
        ENNReal.ofReal (interaction L (v.1 - u i)))]
      apply Finset.prod_congr rfl
      intro i _
      rw [attachWeight, ENNReal.ofReal_sum_of_nonneg]
      · refine (tsum_congr fun v : (B : Set Site) => ?_).trans (Finset.tsum_subtype B _)
        rw [show v.1 - u i = -(u i - v.1) by abel, Bridge.interaction_neg]
      · exact fun v _ => Bridge.interaction_nonneg L _

private noncomputable abbrev errorRow (L : ℕ) (M : ℝ) (k : ℕ) (R : ℝ) (σ : Config) :=
  ∑' B : Finset Site, if cluster σ 0 = (B : Set Site) then exteriorRow L M k R B (closeAt B σ) else 0

private theorem errorRow_meas (L : ℕ) (M : ℝ) (k : ℕ) (R : ℝ) :
    Measurable (errorRow L M k R) :=
  Measurable.tsum fun B => ((exterior_meas L M k R B).comp (measurable_closeAt B)).ite
    (measurableSet_cluster_eq 0 B) measurable_const

private noncomputable abbrev smallScore (L : ℕ) (M : ℝ) (B : Finset Site) (u : Tuple) (w : Site)
    (p : ClockPair) :=
  let A := cluster (closeAt B (late p)) (u 0)
  if cluster (late p) 0 = (B : Set Site) ∧ u 0 ∉ B ∧ w ∈ A ∧ (∀ i, u i ∈ A) then
    (cap M B / size B) * contactRow L p.1 u B * (cap M A / size A)
  else 0

private theorem openScore_split {L : ℕ} {M : ℝ} (hM : 0 < M) {k : ℕ} (hk : 0 < k) (R : ℝ)
    (p : ClockPair) (hp : ∀ x, (cluster (late p) x).Finite) (B : Finset Site) (u : Tuple) (w : Site) :
    openScore L M B u w p ≤ (k : ℝ≥0∞) * smallScore L M B u w p +
      (if cluster (late p) 0 = (B : Set Site) ∧ u 0 ∉ B ∧
        w ∈ cluster (closeAt B (late p)) (u 0) ∧ (∀ i, u i ∈ cluster (closeAt B (late p)) (u 0))
        then (∏ i, ENNReal.ofReal (attachWeight L B (u i))) * errTest M k R (closeAt B (late p)) u w
        else 0) := by
  dsimp only [openScore, smallScore]
  split_ifs with h
  · have hf : (cluster (closeAt B (late p)) (u 0)).Finite :=
      (hp (u 0)).subset (cluster_mono (Auxiliary13.closeAt_le B (late p)) (u 0))
    refine (mul_le_mul_of_nonneg_left (pivotal_density M hM k hk R _ _ _ h.2.2.1 hf) (show 0 ≤ cap M B / size B * contactRow L p.1 u B from bot_le)).trans ?_
    rw [mul_add]
    apply add_le_add
    · apply le_of_eq
      ac_rfl
    · have hcap : cap M B / size B ≤ 1 :=
        (ENNReal.div_le_iff_le_mul (Or.inr (by simp)) (Or.inr (by simp))).2
          (by simpa only [one_mul] using cap_le_size hM (B : Set Site))
      gcongr
      exact (mul_le_mul_of_nonneg_right hcap (show 0 ≤ contactRow L p.1 u B from bot_le)).trans
        ((one_mul _).trans_le (contactRow_le L p.1 u B))
  · simp

private theorem smallScore_sum (L : ℕ) (M : ℝ) (p : ClockPair) (B : Finset Site)
    (hB : cluster (late p) 0 = (B : Set Site)) (hf : ∀ x, (cluster (late p) x).Finite) :
    (∑' u : Tuple, ∑' w : Site, smallScore L M B u w p) =
      row p (fun B A => hhK L M p.1 A B) := by
  let σ := late p
  let G (A : Set Site) (u : Tuple) := (cap M B / size B) * contactRow L p.1 u B * cap M A
  calc
    _ = ∑' u : Tuple, if u 0 ∉ (B : Set Site) ∧ (∀ i, u i ∈ cluster σ (u 0)) then G (cluster σ (u 0)) u else 0 := by
      apply tsum_congr
      intro u
      by_cases hu : u 0 ∉ B
      · have hA := Auxiliary49.cluster_closeAt_eq_of_root_cluster_eq (late p) B hB hu
        simp only [smallScore, hB, hA, hu, true_and]
        have hu' : u 0 ∉ (B : Set Site) := hu
        simp only [hu']
        by_cases hU : ∀ i, u i ∈ cluster σ (u 0)
        · simp only [show ∀ i, u i ∈ cluster (late p) (u 0) from hU, hU]
          let A := cluster σ (u 0)
          let K := (cap M B / size B) * contactRow L p.1 u B
          calc
            _ = ∑' w : A, K * (cap M A / size A) := by
              refine (tsum_congr fun w => ?_).trans
                (tsum_subtype A (fun _ => K * (cap M A / size A))).symm
              by_cases hw : w ∈ A <;> simp [A, σ, hw, K] at hw ⊢
            _ = G A u := by
              rw [ENNReal.tsum_set_const]
              change size A * (K * (cap M A / size A)) = K * cap M A
              rw [mul_left_comm, ENNReal.mul_div_cancel (size_ne_zero σ (u 0)) (size_ne_top (hf (u 0)))]
        · simp only [show ¬ (∀ i, u i ∈ cluster (late p) (u 0)) from hU, hU, and_false, ite_false, tsum_zero]
      · simp [smallScore, hu]
    _ = _ := by
      change _ = (∑' A : others σ (cluster σ 0), hhK L M p.1 A (cluster σ 0)) / size (cluster σ 0)
      rw [hB, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      trans ∑' u : Tuple, ∑' A : others σ (B : Set Site), if ∀ i, u i ∈ A.1 then G A u else 0
      · refine tsum_congr fun u => ?_
        have h := (tsum_choose_tuple σ (B : Set Site) ⟨0,hB⟩ u (fun A => G A u)).symm
        by_cases hu : u 0 ∉ (B : Set Site) ∧ (∀ i, u i ∈ cluster σ (u 0)) <;> simpa [hu] using h
      · rw [tsum_comm]
        refine tsum_congr fun A => ?_
        rw [← tuple_tsum A.1 (G A)]
        simp only [G, hhK, marks, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun u => by
          simp only [div_eq_mul_inv]
          ac_rfl

private theorem open_integral_le {L : ℕ} {y b : ℝ≥0} (hy : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {M : ℝ} (hM : 0 < M) {k : ℕ} (hk : 0 < k) (R : ℝ) :
    (∫⁻ p, ∑' B : Finset Site, ∑' u : Tuple, ∑' w : Site, openScore L M B u w p ∂joint L y b) ≤
      (k : ℝ≥0∞) * (∫⁻ p, row p (fun A B => hhK L M p.1 A B) ∂joint L y b) +
        ∫⁻ σ, errorRow L M k R σ ∂percolationMeasure L b := by
  rw [reroot_pair_joint hy hb (fun p => hhK L M p.1)
    (fun A B => (measurable_const.mul ((marks_meas L A B).comp measurable_fst)).aemeasurable)
    (hh_shift L M)]
  have hmap : (∫⁻ σ, errorRow L M k R σ ∂percolationMeasure L b) =
      ∫⁻ p, errorRow L M k R (late p) ∂joint L y b := by
    rw [← show (joint L y b).map late = percolationMeasure L b from Auxiliary59.superposition_law L y b hy]
    exact lintegral_map (errorRow_meas L M k R) Auxiliary243.measurable_late
  rw [hmap, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top k),
    ← lintegral_add_right _ (show Measurable (fun p => errorRow L M k R (late p)) from
      (errorRow_meas L M k R).comp Auxiliary243.measurable_late)]
  apply lintegral_mono_ae
  filter_upwards [ae_finite_late hy hb] with p hp
  let σ := late p
  let B := (hp 0).toFinset
  have hB : cluster σ 0 = (B : Set Site) := (hp 0).coe_toFinset.symm
  have hne (D : Finset Site) (hD : D ≠ B) : cluster σ 0 ≠ (D : Set Site) :=
    fun h => hD (Finset.coe_injective (h.symm.trans hB))
  unfold errorRow
  rw [tsum_eq_single B (fun D hD => ite_eq_right (hne D hD)), ite_eq_left hB]
  rw [tsum_eq_single B (fun D hD => tsum_eq_zero_iff.mpr fun u =>
    tsum_eq_zero_iff.mpr fun w => ite_eq_right (fun h => hne D hD h.1))]
  rw [← smallScore_sum L M p B hB hp, exteriorRow]
  calc
    _ ≤ ∑' u : Tuple, ∑' w : Site, ((k : ℝ≥0∞) * smallScore L M B u w p +
        (if u 0 ∉ B ∧ w ∈ cluster (closeAt B (late p)) (u 0) ∧ (∀ i, u i ∈ cluster (closeAt B (late p)) (u 0))
          then (∏ i, ENNReal.ofReal (attachWeight L B (u i))) * errTest M k R (closeAt B (late p)) u w else 0)) :=
      tsum_le_tsum fun u => tsum_le_tsum fun w => by
        simpa only [openScore, show cluster (late p) 0 = (B : Set Site) from hB, true_and] using openScore_split (L := L) hM hk R p hp B u w
    _ = _ := by simp only [tsum_add, ENNReal.tsum_mul_left]

private theorem exterior_eq_marked (L : ℕ) (M : ℝ) (k : ℕ) (R : ℝ) (B : Finset Site)
    (ω : Config) :
    exteriorRow L M k R B (closeAt B ω) =
      ∑' A : clustersOff B ω, ∑' u : Fin 3 → A.1,
        (∏ i, ENNReal.ofReal (attachWeight L B (u i))) *
          ∑' w : A.1, errTest M k R (closeAt B ω) (fun i => u i) w := by
  let σ := closeAt B ω
  let F (A : Set Site) (u : Tuple) :=
    (∏ i, ENNReal.ofReal (attachWeight L B (u i))) * ∑' w : A, errTest M k R σ u w
  symm
  calc
    _ = ∑' A : clustersOff B ω, ∑' u : Tuple, if ∀ i, u i ∈ A.1 then F A u else 0 :=
      tsum_congr fun A => tuple_tsum A.1 (F A)
    _ = ∑' u : Tuple, if u 0 ∉ B ∧ (∀ i, u i ∈ cluster σ (u 0)) then F (cluster σ (u 0)) u else 0 := by
      rw [tsum_comm]
      apply tsum_congr
      intro u
      have hcluster (A : clustersOff B ω) (hu : u 0 ∈ A.1) : cluster σ (u 0) = A.1 := by
        obtain ⟨x, _, hA⟩ := A.2
        exact (cluster_eq_of_mem (hA ▸ hu)).trans hA.symm
      by_cases hu : u 0 ∉ B
      · let A : clustersOff B ω := ⟨cluster σ (u 0), u 0, hu, rfl⟩
        rw [tsum_eq_single A]
        · by_cases hU : ∀ i, u i ∈ cluster σ (u 0) <;> simp [A, hu, hU]
        · intro D hD
          exact ite_eq_right (fun hh => hD (Subtype.ext (hcluster D (hh 0)).symm))
      · rw [ite_eq_right (fun h => hu h.1)]
        refine tsum_eq_zero_iff.mpr fun A => ite_eq_right fun h => hu ?_
        obtain ⟨x,hx,hA⟩ := A.2
        exact Auxiliary257.notMem_of_mem_cluster_closeAt hx (hA.symm ▸ h 0)
    _ = _ := by
      apply tsum_congr
      intro u
      by_cases hu : u 0 ∉ B ∧ (∀ i, u i ∈ cluster σ (u 0))
      · rw [ite_eq_left hu]
        simp only [show closeAt B ω = σ from rfl, hu.1, hu.2, F,
          ← ENNReal.tsum_mul_left]
        refine (tsum_subtype (cluster σ (u 0)) (fun w =>
          (∏ i, ENNReal.ofReal (attachWeight L B (u i))) * errTest M k R σ u w)).trans ?_
        exact tsum_congr fun w => by by_cases hw : w ∈ cluster σ (u 0) <;> simp [hw]
      · rw [ite_eq_right hu]
        exact (tsum_eq_zero_iff.mpr fun w => ite_eq_right
          (fun h => hu ⟨h.1,h.2.2⟩)).symm

private theorem error_expose {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (M : ℝ) (k : ℕ) (R : ℝ) :
    (∫⁻ σ, errorRow L M k R σ ∂percolationMeasure L b) =
      rootBracket L b (fun _ B => finLift (fun B : Finset Site =>
        (B.card : ℝ≥0∞) * ∫⁻ ω, ∑' A : clustersOff B ω,
          ∑' u : Fin 3 → A.1, (∏ i, ENNReal.ofReal (attachWeight L B (u i))) *
            ∑' w : A.1, errTest M k R (closeAt B ω) (fun i => u i) w
          ∂percolationMeasure L b) B) := by
  rw [rootBracket_card_finLift hb]
  unfold errorRow
  rw [lintegral_tsum (f := fun B : Finset Site => fun σ =>
    if cluster σ 0 = (B : Set Site) then exteriorRow L M k R B (closeAt B σ) else 0)
    (fun B => (((exterior_meas L M k R B).comp (measurable_closeAt B)).ite
      (measurableSet_cluster_eq 0 B) measurable_const).aemeasurable)]
  apply tsum_congr
  intro B
  rw [show (fun ω : Config => if cluster ω 0 = (B : Set Site) then
        exteriorRow L M k R B (closeAt B ω) else 0) =
      fun ω => exteriorRow L M k R B (closeAt B ω) *
        {σ : Config | cluster σ 0 = (B : Set Site)}.indicator (fun _ => (1 : ℝ≥0∞)) ω by
        funext ω
        by_cases h : cluster ω 0 = (B : Set Site) <;> simp [h]]
  rw [Auxiliary49.lintegral_closeAt_mul_cluster_indicator L b B 0
    (fun E hE => cluster_conditioning_indep L b B 0 hE) _ (exterior_meas L M k R B), mul_comm]
  exact congrArg (_ * ·) (lintegral_congr (exterior_eq_marked L M k R B))

end Auxiliary888

open Auxiliary888
open Auxiliary839 (joint cap hhK)

set_option linter.unusedVariables false in
theorem separated_triple_generator_volume_c2 (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        let n (b : ℝ≥0) := flowG L b * chiReal L b /
          (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1))
        let mV (b : ℝ≥0) := ⌈n b / 100⌉₊
        let RV (b : ℝ≥0) := zetaReal L b * d ^ (2 * ι₀)
        let switch (b : ℝ≥0) := entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
            ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
              if Function.Injective (fun i => cluster ω (u i)) ∧
                  Function.Injective (fun i => cluster ω (v i)) then
                ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
          let box (n : ℕ) := Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ => (n : ℤ))
          let restrictCfg (N : Option ℕ) (ω : Bond → Bool) (e : Bond) :=
            match N with
            | none => ω e
            | some n => if ∀ a ∈ e.1, a ∈ box n then ω e else false
          let present (N : Option ℕ) (A : Set (Fin 6 → ℤ)) :=
            ∀ n, N = some n → A ⊆ (box n : Set (Fin 6 → ℤ))
          let bracket (N : Option ℕ) (b : ℝ≥0)
              (F : (Bond → Bool) → (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            let atRoot (x : Fin 6 → ℤ) :=
              ∫⁻ p, let ω := restrictCfg N p.1
                    let σ := restrictCfg N (late p)
                    let A := cluster σ x
                    (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters σ ∧ B ≠ A ∧ present N B},
                      F ω σ A B) / (A.encard : ℝ≥0∞) ∂joint b
            match N with
            | none => atRoot 0
            | some n => (∑ x ∈ box n, atRoot x) / ((box n).card : ℝ≥0∞)
          let cap (A : Set (Fin 6 → ℤ)) := ENNReal.ofReal
            (M₀ * (1 - Real.exp (-(A.encard : ℝ≥0∞).toReal / M₀)))
          let HH (N : Option ℕ) (b : ℝ≥0) := bracket N b (fun ω _ A B => cap A * cap B * triples ω A B)
          let volTerm (N : Option ℕ) (b : ℝ≥0) := bracket N b (fun ω σ A B =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B ∧ present N C},
              mergeRate L A C * (cap (A ∪ C.1) - cap A) * cap B * triples ω A B)
          let sourceTerm (N : Option ℕ) (b : ℝ≥0) (test : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop) :=
            open Classical in
            6 * bracket N b (fun ω σ A B =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B ∧ present N C},
                cap (A ∪ C.1) * cap B *
                  ∑' u : Fin 3 → (A ∪ C.1 : Set (Fin 6 → ℤ)),
                  ∑' v : Fin 3 → B, ∑' s : C.1,
                    if (u 0).1 ∈ A ∧ (u 1).1 ∈ A ∧ (u 2).1 ∈ C.1 ∧
                        Function.Injective (fun i => cluster ω (u i)) ∧
                        Function.Injective (fun i => cluster ω (v i)) ∧ test σ (u 2) s then
                      (∑' t : A, ENNReal.ofReal (interaction L (s.1 - t.1))) *
                        ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1))
                    else 0)
          let ν₂ (b : ℝ≥0) (F : (Bond → Bool) → (Fin 3 → Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) :=
            rootBracket L b (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
              (C.card : ℝ≥0∞) * ∫⁻ ω, ∑' A : clustersOff C ω,
                ∑' u : Fin 3 → (A : Set (Fin 6 → ℤ)), (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                  ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) (fun i => (u i).1) w
                ∂percolationMeasure L b) C) / ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
          let E (ω : Bond → Bool) (u v : Fin 6 → ℤ) (m : ℕ) (R : ℝ) : Prop :=
            ∃ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
                p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                m ≤ ({e ∈ pivotalBonds ω u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                    p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) u ∧
                  ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                    ℝ≥0∞) ≤ ENNReal.ofReal R
          ∀ b ∈ Set.Icc βy β,
            let J := Set.Ici (βy : ℝ)
            let H (N : Option ℕ) (t : ℝ) := (HH N t.toNNReal).toReal
            let S (N : Option ℕ) := sourceTerm N b (fun _ _ _ => True)
            volTerm none b ≤ ENNReal.ofReal (switch b * mV b) * HH none b +
              ENNReal.ofReal (switch b * flowG L b ^ 3 * chiReal L b ^ 4) *
                ν₂ b (fun σ u w => (pivotalDist σ (u 0) w : ℝ≥0∞) *
                  ((if E σ (u 0) w (mV b) (RV b) then 1 else 0) +
                    ENNReal.ofReal (Real.exp (-(RV b)/M₀)))) := by
  refine ⟨1, fun L hL T _ β hβ hs ht => ?_⟩
  intro d κ ι₀ κM x y M₀ n mV RV switch βy hβy hχy joint late triples box restrictCfg present
    bracket cap HH volTerm sourceTerm ν₂ E b hb J H S
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβ0 : 0 < (β : ℝ) := by
    rcases (NNReal.coe_nonneg β).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have hs0 : 0 < entryS0 L := by
        unfold entryS0
        have := one_le_entryR hL
        positivity
      have h1 : chiReal L (β : ℝ) = 1 := by
        rw [← h0]
        simp [chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]
      have h2 : flowTime L (β : ℝ) = 0 := by rw [flowTime, h1, Real.log_one]
      linarith
  have hd : 0 < d := flowLambda_pos hL hβ0 hβ'
  have hM : 0 < M₀ :=
    mul_pos (zero_lt_one.trans_le (one_le_zetaReal hβ')) (Real.rpow_pos_of_pos hd _)
  obtain ⟨hyb, hbβ⟩ := hb
  have hbcrit : (b : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hbβ) hβ
  by_cases hb0 : 0 < b
  · have hG := Auxiliary243.flowG_pos hL hbcrit
    have hχ : 0 < chiReal L b := chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hbcrit)
    have hswitch : 0 < switch b := div_pos (entryJ_pos hL) (sub_pos.mpr
      (Real.one_lt_exp_iff.mpr (mul_pos (show 0 < (b : ℝ) from hb0) (entryJ_pos hL))))
    have hk : 0 < mV b := Nat.ceil_pos.mpr (div_pos (div_pos (mul_pos hG hχ) hswitch) (by norm_num))
    have hnorm : 0 < flowG L b ^ 3 * chiReal L b ^ 4 := by positivity
    have hv := (volume_to_open hL hyb hbcrit hb0 M₀).trans
      (mul_le_mul_of_nonneg_left (open_integral_le hyb hbcrit hM hk (RV b))
        (zero_le : 0 ≤ ENNReal.ofReal (switch b)))
    rw [error_expose hbcrit, mul_add] at hv
    have hC : ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr hnorm
    have hR : ENNReal.ofReal (switch b * flowG L b ^ 3 * chiReal L b ^ 4) *
        ν₂ b (fun σ u w => (pivotalDist σ (u 0) w : ℝ≥0∞) *
          ((if E σ (u 0) w (mV b) (RV b) then 1 else 0) + ENNReal.ofReal (Real.exp (-(RV b) / M₀)))) =
        ENNReal.ofReal (switch b) * (∫⁻ σ, errorRow L M₀ (mV b) (RV b) σ ∂percolationMeasure L b) := by
      rw [show switch b * flowG L b ^ 3 * chiReal L b ^ 4 =
        switch b * (flowG L b ^ 3 * chiReal L b ^ 4) by ring, ENNReal.ofReal_mul hswitch.le, mul_assoc,
        error_expose hbcrit]
      exact congrArg (_ * ·) (ENNReal.mul_div_cancel hC ENNReal.ofReal_ne_top)
    rw [hR, error_expose hbcrit, ENNReal.ofReal_mul hswitch.le, ENNReal.ofReal_natCast, mul_assoc]
    exact hv
  · have hz : b = 0 := le_antisymm (not_lt.mp hb0) bot_le
    have hy : βy = b := le_antisymm hyb (hz ▸ bot_le)
    change (∫⁻ p, row p (volPair L M₀ p) ∂Auxiliary839.joint L βy b) ≤ _
    rw [← hy, volume_zero]
    exact bot_le

end Z6
