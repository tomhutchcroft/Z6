module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Statements.IsISELaw
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Bridge.Critical
import Z6.Proofs.PivotalShortStretchBoundAux

/-! # Short pivotal stretches -/

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6
namespace Auxiliary108

open Auxiliary2965 (rate rate_row)

private noncomputable def eventWeight (S : Set Config) (ω : Config) : ℝ≥0∞ :=
  S.indicator (fun _ => 1) ω

private theorem measurable_eventWeight {S : Set Config} (hS : MeasurableSet S) :
    Measurable (eventWeight S) :=
  measurable_const.indicator hS

private theorem lintegral_eventWeight (μ : Measure Config) {S : Set Config} (hS : MeasurableSet S) :
    (∫⁻ ω, eventWeight S ω ∂μ) = μ S := by
  exact lintegral_indicator_one hS

private theorem volume_as_sum (U : Finset Site) (u : Site) (ω : Config) :
    ((clusterOff U ω u).encard : ℝ≥0∞) =
      ∑' a : Site, eventWeight {η | a ∈ clusterOff U η u} ω := by
  rw [← ENNReal.tsum_set_one, tsum_subtype (clusterOff U ω u) (fun _ => (1 : ℝ≥0∞))]
  exact tsum_congr fun a => by simp only [eventWeight, Set.indicator_apply, Set.mem_ofPred_eq]

private noncomputable def exposeStep (L : ℕ) (U : Finset Site)
    (P : Finset Site → Site → Set Config) (F : Finset Site → Site → Config → ℝ≥0∞)
    (ω : Config) : ℝ≥0∞ :=
  ∑' a : Site, ∑' A : Finset Site, eventWeight (P A a) ω *
    (∑' b : Site, rate L a b * F (U ∪ A) b (closeAt (U ∪ A) ω))

private theorem measurable_exposeStep (L : ℕ) (U : Finset Site)
    (P : Finset Site → Site → Set Config) (hP : ∀ A a, MeasurableSet (P A a))
    (F : Finset Site → Site → Config → ℝ≥0∞) (hF : ∀ A a, Measurable (F A a)) :
    Measurable (exposeStep L U P F) := by
  exact Measurable.tsum fun a => Measurable.tsum fun A =>
    (measurable_eventWeight (hP A a)).mul (Measurable.tsum fun b =>
      measurable_const.mul ((hF _ b).comp (measurable_closeAt _)))

private theorem exposeStep_le (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (U : Finset Site)
    (P : Finset Site → Site → Set Config) (hP : ∀ A a, MeasurableSet (P A a))
    (hdet : ∀ A a ω ω', (∀ e, Touches A e → ω e = ω' e) → (ω ∈ P A a ↔ ω' ∈ P A a))
    (F : Finset Site → Site → Config → ℝ≥0∞) (hF : ∀ A a, Measurable (F A a))
    (habs : ∀ V b ω, F V b (closeAt V ω) = F V b ω)
    (C : ℝ≥0∞) (hC : ∀ V b, (∫⁻ ω, F V b ω ∂percolationMeasure L β) ≤ C) :
    (∫⁻ ω, exposeStep L U P F ω ∂percolationMeasure L β) ≤
      (∫⁻ ω, ∑' a : Site, ∑' A : Finset Site, eventWeight (P A a) ω
        ∂percolationMeasure L β) * C := by
  let μ := percolationMeasure L β
  let G (A : Finset Site) (a : Site) (η : Config) :=
    ∑' b : Site, rate L a b * F (U ∪ A) b η
  have hG (A : Finset Site) (a : Site) : Measurable (G A a) :=
    Measurable.tsum fun b => measurable_const.mul (hF _ b)
  have hPG (a : Site) (A : Finset Site) :
      Measurable fun ω => eventWeight (P A a) ω * G A a (closeAt (U ∪ A) ω) :=
    (measurable_eventWeight (hP A a)).mul ((hG A a).comp (measurable_closeAt _))
  change (∫⁻ ω, ∑' a : Site, ∑' A : Finset Site,
      eventWeight (P A a) ω * G A a (closeAt (U ∪ A) ω) ∂μ) ≤ _
  rw [lintegral_tsum fun a => (Measurable.tsum (hPG a)).aemeasurable,
    lintegral_tsum fun a => (Measurable.tsum fun A =>
      measurable_eventWeight (hP A a)).aemeasurable, ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro a
  dsimp only
  rw [lintegral_tsum fun A => (hPG a A).aemeasurable,
    lintegral_tsum fun A => (measurable_eventWeight (hP A a)).aemeasurable, ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro A
  dsimp only
  have hrewrite : (fun ω => eventWeight (P A a) ω * G A a (closeAt (U ∪ A) ω)) =
      (P A a).indicator (fun ω => G A a (closeAt (U ∪ A) ω)) := by
    funext ω
    by_cases hω : ω ∈ P A a <;> simp [eventWeight, hω]
  rw [hrewrite, lintegral_indicator (hP A a), lintegral_eventWeight μ (hP A a),
    condition_exterior L β U A (hP A a) (hdet A a) (G A a) (hG A a)]
  apply mul_le_mul_right
  simp only [G, habs]
  have hrow (b : Site) : Measurable fun ω => rate L a b * F (U ∪ A) b ω :=
    measurable_const.mul (hF _ b)
  rw [lintegral_tsum (fun b => (hrow b).aemeasurable)]
  simp_rw [lintegral_const_mul _ (hF _ _)]
  calc
    _ ≤ ∑' b : Site, rate L a b * C := tsum_le_tsum fun b => mul_le_mul_right (hC _ b) _
    _ = C := by rw [ENNReal.tsum_mul_right, rate_row L a hL, one_mul]

private theorem shape_sum_le {U : Finset Site} {u a : Site} {ω : Config} (P : Prop) :
    (∑' A : Finset Site, eventWeight (exitEvent U u A a ∩ { _ω : Config | P}) ω) ≤
      (if a ∈ clusterOff U ω u ∧ P then 1 else 0) := by
  by_cases h : ∃ A : Finset Site, ω ∈ exitEvent U u A a ∩ { _ω : Config | P}
  · obtain ⟨A, hA⟩ := h
    have hlike : a ∈ clusterOff U ω u ∧ P :=
      ⟨hA.1.1.symm ▸ Finset.mem_coe.mpr hA.1.2, hA.2⟩
    rw [tsum_eq_single A]
    · rw [eventWeight, Set.indicator_of_mem hA, ite_eq_left hlike]
    · intro B hBA
      have hB : ω ∉ exitEvent U u B a ∩ { _ω : Config | P} :=
        fun hB => hBA (Finset.coe_inj.mp (hB.1.1.symm.trans hA.1.1))
      simp [eventWeight, hB]
  · have hz (A : Finset Site) : eventWeight (exitEvent U u A a ∩ { _ω : Config | P}) ω = 0 :=
      Set.indicator_of_notMem (fun hA => h ⟨A, hA⟩) _
    simp only [hz, tsum_zero, zero_le]

private theorem offMoment_one_le (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u : Site) :
    offMoment L β U 1 u ≤ susceptibility L β := by
  by_cases hu : u ∈ U
  · rw [offMoment_of_mem L β hu Nat.one_ne_zero]
    exact zero_le
  · exact Auxiliary49.offMoment_one_le_susceptibility L β U u hu

private theorem first_mass_bound (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u : Site) :
    (∫⁻ ω, ∑' a : Site, ∑' A : Finset Site, eventWeight (exitEvent U u A a) ω
      ∂percolationMeasure L β) ≤ susceptibility L β := by
  apply le_trans _ (offMoment_one_le L β U u)
  rw [offMoment]
  simp only [pow_one]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [volume_as_sum]
  apply tsum_le_tsum
  intro a
  simpa only [Set.ofPred_true, Set.inter_univ, and_true, eventWeight, Set.indicator_apply,
    Set.mem_ofPred_eq] using (shape_sum_le (U := U) (u := u) (a := a) (ω := ω) True)

private theorem measurable_expSum (U : Finset Site) (u : Site) (t : ℝ) :
    Measurable fun ω : Config => ∑' v : clusterOff U ω u,
      ENNReal.ofReal (Real.exp (t * pivotalDist (closeAt U ω) u v)) := by
  let w (ω : Config) (v : Site) := ENNReal.ofReal (Real.exp (t * pivotalDist (closeAt U ω) u v))
  have heq : (fun ω => ∑' v : clusterOff U ω u, w ω v) =
      fun ω => ∑' v : Site, (clusterOff U ω u).indicator (w ω) v := by
    funext ω
    exact tsum_subtype (clusterOff U ω u) (w ω)
  change Measurable (fun ω => ∑' v : clusterOff U ω u, w ω v)
  rw [heq]
  apply Measurable.tsum
  intro v
  exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      ((Auxiliary107.pivotalDist_measurable _ _).comp (measurable_closeAt _)))))).indicator
        (Auxiliary107.measurable_connectionOff _ _ _)

private theorem middle_mass_bound (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u : Site)
    (R t : ℝ) (ht : 0 ≤ t) (m : ℕ)
    (hExp : (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
      ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp (t * pivotalDist (closeAt U ω) u v))
        ∂percolationMeasure L β) ≤ ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) :
    (∫⁻ ω, ∑' a : Site, ∑' A : Finset Site, eventWeight (middleExit U u A a m R) ω
      ∂percolationMeasure L β) ≤
      (ENNReal.ofReal (2 * Real.exp 1) * ENNReal.ofReal (Real.exp (-(t * m / 2)))) *
        susceptibility L β := by
  let μ := percolationMeasure L β
  let B : Set Config := {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}
  let gain := ENNReal.ofReal (Real.exp (-(t * m / 2)))
  let w (ω : Config) (v : Site) := ENNReal.ofReal (Real.exp (t * pivotalDist (closeAt U ω) u v))
  let W (ω : Config) := ∑' v : clusterOff U ω u, w ω v
  have hB : MeasurableSet B := measurableSet_le
    (Bridge.measurable_coe_encard.comp (measurable_clusterOff' U u)) measurable_const
  have hpoint (ω : Config) : (∑' a : Site, ∑' A : Finset Site,
      eventWeight (middleExit U u A a m R) ω) ≤ B.indicator (fun ω => gain * W ω) ω := by
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      dsimp only [W]
      rw [tsum_subtype, ← ENNReal.tsum_mul_left]
      apply tsum_le_tsum
      intro a
      have hsum : (∑' A : Finset Site, eventWeight (middleExit U u A a m R) ω) ≤
          (if a ∈ clusterOff U ω u ∧ m ≤ 2 * pivotalDist (closeAt U ω) u a then 1 else 0) := by
        have h := shape_sum_le (U := U) (u := u) (a := a) (ω := ω)
          (((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R ∧
            m ≤ 2 * pivotalDist (closeAt U ω) u a)
        have heq (A : Finset Site) :
            eventWeight (middleExit U u A a m R) ω =
              eventWeight (exitEvent U u A a ∩ {_η : Config |
                ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R ∧
                  m ≤ 2 * pivotalDist (closeAt U ω) u a}) ω := by
          simp only [eventWeight, Set.indicator_apply, middleExit, middleTest, exitEvent,
            Set.mem_inter_iff, Set.mem_ofPred_eq]
          by_cases hA : clusterOff U ω u = (A : Set Site) <;> simp [hA]
        simp_rw [heq]
        simpa only [show ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R from hω,
          true_and] using h
      refine hsum.trans ?_
      split_ifs with hh
      · dsimp only
        rw [Set.indicator_of_mem hh.1]
        have hm : (m : ℝ) ≤ 2 * pivotalDist (closeAt U ω) u a := by exact_mod_cast hh.2
        have he : t * m / 2 ≤ t * pivotalDist (closeAt U ω) u a := by
          linarith [mul_le_mul_of_nonneg_left hm ht]
        dsimp only [gain, w]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by linarith))
      · exact zero_le
    · rw [Set.indicator_of_notMem hω]
      have hz (a : Site) (A : Finset Site) : eventWeight (middleExit U u A a m R) ω = 0 :=
        Set.indicator_of_notMem (fun (h : ω ∈ middleExit U u A a m R) => hω h.2.2.1) _
      simp only [hz, tsum_zero, le_refl]
  calc
    _ ≤ ∫⁻ ω, B.indicator (fun ω => gain * W ω) ω ∂μ := lintegral_mono hpoint
    _ = gain * ∫⁻ ω in B, W ω ∂μ := by
      rw [lintegral_indicator hB, lintegral_const_mul _ (measurable_expSum U u t)]
    _ ≤ gain * (ENNReal.ofReal (2 * Real.exp 1) * susceptibility L β) :=
      mul_le_mul_right (hExp.trans (mul_le_mul_right (offMoment_one_le L β U u) _)) _
    _ = _ := by ac_rfl

private noncomputable def endMass (U : Finset Site) (u : Site) (ω : Config) : ℝ≥0∞ :=
  ((clusterOff U ω u).encard : ℝ≥0∞)

private noncomputable def twoSteps (L : ℕ) (U : Finset Site) (u : Site)
    (m : ℕ) (R : ℝ) (ω : Config) : ℝ≥0∞ :=
  exposeStep L U (exitEvent U u)
    (fun V b => exposeStep L V (fun B c => middleExit V b B c m R) endMass) ω

private theorem measurable_endMass (U : Finset Site) (u : Site) : Measurable (endMass U u) :=
  Bridge.measurable_coe_encard.comp (measurable_clusterOff' U u)

private theorem twoSteps_le (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (U : Finset Site) (u : Site)
    (m : ℕ) (R C : ℝ≥0∞) (r : ℝ)
    (hmiddle : ∀ V b, (∫⁻ ω, ∑' c : Site, ∑' B : Finset Site,
        eventWeight (middleExit V b B c m r) ω ∂percolationMeasure L β) ≤ C * R)
    (hR : susceptibility L β ≤ R) :
    (∫⁻ ω, twoSteps L U u m r ω ∂percolationMeasure L β) ≤ C * R ^ 3 := by
  let F (V : Finset Site) (b : Site) :=
    exposeStep L V (fun B c => middleExit V b B c m r) endMass
  have hF (V : Finset Site) (b : Site) : Measurable (F V b) :=
    measurable_exposeStep L V _ (fun B c => measurable_middleExit V b B c m r) _ measurable_endMass
  have hFabs (V : Finset Site) (b : Site) (ω : Config) : F V b (closeAt V ω) = F V b ω := by
    dsimp only [F, exposeStep]
    refine tsum_congr fun c => tsum_congr fun B => ?_
    have hle : V ⊆ V ∪ B := Finset.subset_union_left
    have hE : closeAt V ω ∈ middleExit V b B c m r ↔ ω ∈ middleExit V b B c m r := by
      change (clusterOff V (closeAt V ω) b = B ∧ c ∈ B) ∧
        middleTest V b c m r (closeAt V ω) ↔ _
      simp only [clusterOff_absorb (Subset.rfl : V ⊆ V), middleTest_absorb (Subset.rfl : V ⊆ V)]
      rfl
    simp only [closeAt_absorb hle, eventWeight, Set.indicator_apply, hE]
  have hbound (V : Finset Site) (b : Site) :
      (∫⁻ ω, F V b ω ∂percolationMeasure L β) ≤ C * R * R := by
    have h := exposeStep_le L hL β V _ (fun B c => measurable_middleExit V b B c m r)
      (fun B c _ _ hag => middleExit_determined V b B c m r hag)
      endMass measurable_endMass
      (fun W d ω => by simp only [endMass, clusterOff_absorb (Subset.rfl : W ⊆ W)])
      R (fun W d => by simpa only [endMass, offMoment, pow_one] using
        (offMoment_one_le L β W d).trans hR)
    exact h.trans (mul_le_mul_left (hmiddle V b) _)
  calc
    _ ≤ (∫⁻ ω, ∑' a : Site, ∑' A : Finset Site, eventWeight (exitEvent U u A a) ω
        ∂percolationMeasure L β) * (C * R * R) :=
      exposeStep_le L hL β U _ (measurable_exitEvent U u)
        (fun A a _ _ hag => exitEvent_determined U u A a hag) _ hF hFabs _ hbound
    _ ≤ R * (C * R * R) := mul_le_mul_left ((first_mass_bound L β U u).trans hR) _
    _ = _ := by rw [pow_succ, pow_two]; ac_rfl

private theorem sums_in_exposure_order
    (f : Site → Site → Site → Site → Site → Finset Site → Finset Site → ℝ≥0∞) :
    (∑' a, ∑' b, ∑' c, ∑' d, ∑' v, ∑' A, ∑' B, f a b c d v A B) =
      ∑' a, ∑' A, ∑' b, ∑' c, ∑' B, ∑' d, ∑' v, f a b c d v A B := by
  apply tsum_congr
  intro a
  calc
    _ = ∑' s : Site × Site × Site × Site, ∑' A, ∑' B,
        f a s.1 s.2.1 s.2.2.1 s.2.2.2 A B := by simp only [tsum_prod']
    _ = ∑' A, ∑' s : Site × Site × Site × Site, ∑' B,
        f a s.1 s.2.1 s.2.2.1 s.2.2.2 A B := tsum_comm
    _ = _ := by
      simp only [tsum_prod']
      refine tsum_congr fun A => tsum_congr fun b => tsum_congr fun c => ?_
      calc
        _ = ∑' s : Site × Site, ∑' B, f a b c s.1 s.2 A B := by rw [tsum_prod']
        _ = ∑' B, ∑' s : Site × Site, f a b c s.1 s.2 A B := tsum_comm
        _ = _ := by simp only [tsum_prod']

private theorem closed_sum_le (L : ℕ) (U : Finset Site) (u : Site) (m : ℕ)
    (R : ℝ) (ω : Config) :
    (∑' v : Site, ∑' p : Contacts, (rate L p.1.1 p.1.2 * rate L p.2.1 p.2.2) *
      eventWeight (closedEvent U u v m R p) ω) ≤ twoSteps L U u m R ω := by
  let term (a b c d v : Site) (A B : Finset Site) :=
    eventWeight (exitEvent U u A a) ω *
      (rate L a b * (eventWeight (middleExit (U ∪ A) b B c m R) (closeAt (U ∪ A) ω) *
        (rate L c d * eventWeight {η | v ∈ clusterOff (U ∪ A ∪ B) η d}
          (closeAt (U ∪ A ∪ B) (closeAt (U ∪ A) ω)))))
  have hterm (a b c d v : Site) :
      (rate L a b * rate L c d) * eventWeight (closedEvent U u v m R ((a,b),(c,d))) ω ≤
        ∑' A, ∑' B, term a b c d v A B := by
    by_cases h : ω ∈ closedEvent U u v m R ((a,b),(c,d))
    · have hclosed := h
      obtain ⟨A, B, hA, ha, hB, hmid, hlast⟩ := h
      have hx : ω ∈ exitEvent U u A a := ⟨hA, ha⟩
      have hs : U ∪ A ⊆ U ∪ A ∪ B := Finset.subset_union_left
      have hy : closeAt (U ∪ A) ω ∈ middleExit (U ∪ A) b B c m R := by
        refine ⟨⟨?_, ?_⟩, (middleTest_absorb Subset.rfl _ _ _ _ _).2 hmid⟩
        · rwa [clusterOff_absorb Subset.rfl]
        · exact Finset.mem_coe.mp (hB ▸ hmid.1)
      have hz : closeAt (U ∪ A ∪ B) (closeAt (U ∪ A) ω) ∈
          {η | v ∈ clusterOff (U ∪ A ∪ B) η d} := by
        simpa only [Set.mem_ofPred_eq, clusterOff_absorb Subset.rfl, clusterOff_absorb hs] using hlast
      calc
        _ = term a b c d v A B := by
          simp only [term, eventWeight, Set.indicator_of_mem hclosed, Set.indicator_of_mem hx,
            Set.indicator_of_mem hy, Set.indicator_of_mem hz, mul_one, one_mul]
        _ ≤ _ := (le_tsum (term a b c d v A) B).trans
          (le_tsum (fun A => ∑' B, term a b c d v A B) A)
    · simp only [eventWeight, Set.indicator_of_notMem h, mul_zero, zero_le]
  rw [tsum_comm (f := fun v p => (rate L p.1.1 p.1.2 * rate L p.2.1 p.2.2) *
    eventWeight (closedEvent U u v m R p) ω)]
  simp only [tsum_prod']
  calc
    _ ≤ ∑' a, ∑' b, ∑' c, ∑' d, ∑' v, ∑' A, ∑' B, term a b c d v A B :=
      tsum_le_tsum fun a => tsum_le_tsum fun b => tsum_le_tsum fun c =>
        tsum_le_tsum fun d => tsum_le_tsum fun v => hterm a b c d v
    _ = ∑' a, ∑' A, ∑' b, ∑' c, ∑' B, ∑' d, ∑' v, term a b c d v A B :=
      sums_in_exposure_order term
    _ = _ := by
      simp only [term, ENNReal.tsum_mul_left, ← volume_as_sum, twoSteps, exposeStep, endMass]

private theorem closed_integral_le (L : ℕ) (β : ℝ≥0) (U : Finset Site)
    (u : Site) (m : ℕ) (R : ℝ) :
    (∑' v : Site, ∑' p : Contacts, (rate L p.1.1 p.1.2 * rate L p.2.1 p.2.2) *
      percolationMeasure L β (closedEvent U u v m R p)) ≤
      ∫⁻ ω, twoSteps L U u m R ω ∂percolationMeasure L β := by
  let μ := percolationMeasure L β
  let F (v : Site) (p : Contacts) (ω : Config) :=
    (rate L p.1.1 p.1.2 * rate L p.2.1 p.2.2) * eventWeight (closedEvent U u v m R p) ω
  have hF (v : Site) (p : Contacts) : Measurable (F v p) :=
    measurable_const.mul (measurable_eventWeight (measurable_closedEvent U u v m R p))
  calc
    _ = ∫⁻ ω, ∑' v : Site, ∑' p : Contacts, F v p ω ∂μ := by
      rw [lintegral_tsum (fun v => (Measurable.tsum (hF v)).aemeasurable)]
      refine tsum_congr fun v => ?_
      rw [lintegral_tsum (fun p => (hF v p).aemeasurable)]
      refine tsum_congr fun p => ?_
      dsimp only [F]
      rw [lintegral_const_mul _ (measurable_eventWeight (measurable_closedEvent _ _ _ _ _ _)),
        lintegral_eventWeight μ (measurable_closedEvent _ _ _ _ _ _)]
    _ ≤ _ := lintegral_mono (closed_sum_le L U u m R)

private theorem contact_rate (L : ℕ) {a b : Site} (hne : a ≠ b) :
    bondRate L (Auxiliary107.contact a b) = interaction L (b - a) := by
  rw [bondRate_eq, Auxiliary107.contact_val hne]
  rfl

private theorem rate_cases (L : ℕ) (e : Bond) : bondRate L e = 0 ∨ bondRate L e = entryJ L := by
  rw [bondRate_eq]
  induction e.1 using Sym2.ind with
  | _ a b =>
    change interaction L (b - a) = 0 ∨ interaction L (b - a) = entryJ L
    unfold interaction
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem open_bond_null {L : ℕ} {β : ℝ≥0} {e : Bond} (he : bondRate L e = 0) :
    percolationMeasure L β {ω | ω e = true} = 0 := by
  have hp : percolationProfile L β e = 0 := by
    apply Subtype.ext
    simp [coe_percolationProfile, he]
  rw [percolationMeasure_eq_bernoulliPi]
  change bernoulliPi (percolationProfile L β) ((fun ω : Config => ω e) ⁻¹' {true}) = 0
  rw [← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton true), bernoulliPi_eq,
    Measure.infinitePi_map_eval]
  rw [hp, ProbabilityTheory.bernoulliMeasure_zero]
  simp

private theorem closed_contacts {U : Finset Site} {u v : Site} {m : ℕ} {R : ℝ}
    {p : Contacts} {ω : Config} (h : ω ∈ closedEvent U u v m R p) :
    p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2 ∧ (cuts p).card = 2 := by
  obtain ⟨A, B, -, ha, hB, hm, hv⟩ := h
  have hb : p.1.2 ∉ U ∪ A := hm.1.1
  have hd : p.2.2 ∉ U ∪ A ∪ B := hv.1
  have hc : p.2.1 ∉ U ∪ A := Auxiliary49.not_mem_of_mem_cluster_closeAt hb hm.1.2
  have haB : p.2.1 ∈ B := Finset.mem_coe.mp (hB ▸ hm.1)
  have hab : p.1.1 ≠ p.1.2 := fun h => hb (Finset.mem_union_right U (h ▸ ha))
  have hcd : p.2.1 ≠ p.2.2 := fun h => hd (Finset.mem_union_right (U ∪ A) (h ▸ haB))
  refine ⟨hab, hcd, ?_⟩
  have hne : Auxiliary107.contact p.1.1 p.1.2 ≠ Auxiliary107.contact p.2.1 p.2.2 := by
    intro h
    have he := congrArg Subtype.val h
    rw [Auxiliary107.contact_val hab, Auxiliary107.contact_val hcd] at he
    have ha' := Sym2.mem_mk_left p.1.1 p.1.2
    rw [he, Sym2.mem_iff] at ha'
    rcases ha' with h | h
    · exact hc (Finset.mem_union_right U (h ▸ ha))
    · exact hd (Finset.mem_union_left B (Finset.mem_union_right U (h ▸ ha)))
  simp [cuts, hne]

private theorem switched_le (L : ℕ) (β : ℝ≥0) (a : ℝ) (ha : 0 ≤ a)
    (hSwitch : ∀ S : Finset Bond, (∀ e ∈ S, bondRate L e = entryJ L) →
      ∀ G : Config → ℝ≥0∞, Measurable G →
      ENNReal.ofReal (entryJ L ^ S.card) *
        (∫⁻ ω, (if ∀ e ∈ S, ω e = false then G (fun e => if e ∈ S then true else ω e)
          else 0) ∂percolationMeasure L β) =
        ENNReal.ofReal (a ^ S.card) *
          ∫⁻ ω, (if ∀ e ∈ S, ω e = true then G ω else 0) ∂percolationMeasure L β)
    (U : Finset Site) (u v : Site) (m : ℕ) (R : ℝ) (p : Contacts) :
    ENNReal.ofReal a ^ 2 * percolationMeasure L β (openEvent U u v m R p) ≤
      (rate L p.1.1 p.1.2 * rate L p.2.1 p.2.2) *
        percolationMeasure L β (closedEvent U u v m R p) := by
  let μ := percolationMeasure L β
  let S := cuts p
  let P := closedEvent U u v m R p
  let G (ω : Config) := eventWeight P (Auxiliary107.setBonds S false ω)
  have hP : MeasurableSet P := measurable_closedEvent U u v m R p
  change ENNReal.ofReal a ^ 2 * μ (openEvent U u v m R p) ≤ _ * μ P
  by_cases hR : ∀ e ∈ S, bondRate L e = entryJ L
  · by_cases hP' : P.Nonempty
    · obtain ⟨η, hη⟩ := hP'
      obtain ⟨hab, hcd, hcard⟩ := closed_contacts hη
      have hG : Measurable G := (measurable_eventWeight hP).comp (measurable_setBonds S false)
      have hO : (fun ω : Config => if ∀ e ∈ S, ω e = true then G ω else 0) =
          eventWeight (openEvent U u v m R p) := by
        funext ω
        simp only [eventWeight, Set.indicator_apply]
        have hmem : ω ∈ openEvent U u v m R p ↔
            (∀ e ∈ S, ω e = true) ∧ Auxiliary107.setBonds S false ω ∈ P := Iff.rfl
        rw [hmem]
        by_cases hc : Auxiliary107.setBonds S false ω ∈ P
        · simp only [G, eventWeight, Set.indicator_apply, hc, ite_true, and_true]
        · simp only [G, eventWeight, Set.indicator_apply, hc, ite_false, and_false, ite_self]
      have hswitch := hSwitch S hR G hG
      rw [hO, lintegral_eventWeight μ (measurable_openEvent _ _ _ _ _ _), show S.card = 2 from hcard,
        ENNReal.ofReal_pow ha] at hswitch
      rw [← hswitch]
      have ha' : interaction L (p.1.2 - p.1.1) = entryJ L :=
        (contact_rate L hab).symm.trans (hR _ (by simp [S, cuts]))
      have hb' : interaction L (p.2.2 - p.2.1) = entryJ L :=
        (contact_rate L hcd).symm.trans (hR _ (by simp [S, cuts]))
      change _ ≤ (ENNReal.ofReal (interaction L (p.1.2 - p.1.1)) *
        ENNReal.ofReal (interaction L (p.2.2 - p.2.1))) * μ P
      rw [ha', hb', ← ENNReal.ofReal_mul (Bridge.interaction_nonneg L _
        |>.trans_eq ha'), ← pow_two, ← lintegral_eventWeight μ hP]
      apply mul_le_mul_right
      apply lintegral_mono
      intro ω
      dsimp only
      by_cases hclosed : ∀ e ∈ S, ω e = false
      · rw [ite_eq_left hclosed]
        have heq : Auxiliary107.setBonds S false (fun e => if e ∈ S then true else ω e) = ω := by
          funext e
          by_cases he : e ∈ S <;> simp [Auxiliary107.setBonds, he, hclosed]
        simp only [G, heq, le_refl]
      · simp only [hclosed, ite_false, zero_le]
    · have hn : openEvent U u v m R p = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hω
        exact hP' ⟨_, hω.2⟩
      simp [hn]
  · obtain ⟨e, he⟩ := not_forall.mp hR
    obtain ⟨he, hn⟩ := not_imp.mp he
    have he0 : bondRate L e = 0 := (rate_cases L e).resolve_right hn
    have hμ : μ (openEvent U u v m R p) = 0 :=
      measure_mono_null (fun _ hω => hω.1 e he) (open_bond_null he0)
    simp [hμ]

private theorem open_integral_le (L : ℕ) (β : ℝ≥0) (U : Finset Site) (u : Site)
    (m : ℕ) (R : ℝ) (F : Config → Site → Prop) (q : ℕ)
    (hF : ∀ᵐ ω ∂percolationMeasure L β, ∀ v ∈ clusterOff U ω u, F ω v →
      (q : ℝ≥0∞) ^ 2 ≤ ∑' p : Contacts, eventWeight (openEvent U u v m R p) ω) :
    (q : ℝ≥0∞) ^ 2 *
      (∫⁻ ω, ∑' v : clusterOff U ω u, (if F ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) ≤
      ∑' v : Site, ∑' p : Contacts, percolationMeasure L β (openEvent U u v m R p) := by
  let μ := percolationMeasure L β
  let f (v : Site) (p : Contacts) (ω : Config) := eventWeight (openEvent U u v m R p) ω
  have hf (v : Site) (p : Contacts) : Measurable (f v p) :=
    measurable_eventWeight (measurable_openEvent U u v m R p)
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
  calc
    _ ≤ ∫⁻ ω, ∑' v : Site, ∑' p : Contacts, f v p ω ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hF] with ω hω
      rw [tsum_subtype (clusterOff U ω u) (fun v : Site => if F ω v then (1 : ℝ≥0∞) else 0),
        ← ENNReal.tsum_mul_left]
      apply tsum_le_tsum
      intro v
      by_cases hmem : v ∈ clusterOff U ω u
      · by_cases hv : F ω v
        · simpa only [Set.indicator_of_mem hmem, hv, ite_true, mul_one] using hω v hmem hv
        · simp [hmem, hv]
      · simp [hmem]
    _ = _ := by
      rw [lintegral_tsum (fun v => (Measurable.tsum (hf v)).aemeasurable)]
      refine tsum_congr fun v => ?_
      rw [lintegral_tsum (fun p => (hf v p).aemeasurable)]
      exact tsum_congr fun p => lintegral_eventWeight μ (measurable_openEvent _ _ _ _ _ _)

private theorem subcritical_of_finite {L : ℕ} {β : ℝ≥0}
    (h : susceptibility L β ≠ ⊤) : (β : ℝ≥0∞) < criticalIntensity L := by
  have hfin : susceptibility L β < ⊤ := lt_top_iff_ne_top.2 h
  rw [Bridge.susceptibility_eq_chi] at hfin
  obtain ⟨ε, hε, hfin'⟩ := PercLib.Percolation.Bond.exists_pos_chi_intensity_add_lt_top
    (Bridge.boxKernel_transitive L 0)
    (PercLib.Percolation.Bond.offDiag_rowSum_lt_top_of_summable _
      (Bridge.boxKernel_summable L) 0) hfin
  have hle : ((β + ε : ℝ≥0) : ℝ≥0∞) ≤ criticalIntensity L :=
    le_iSup₂ (f := fun (γ : ℝ≥0) (_ : susceptibility L γ < ⊤) => (γ : ℝ≥0∞))
      (β + ε) (by rwa [Bridge.susceptibility_eq_chi])
  exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 ((lt_add_iff_pos_right β).2 hε)) hle

private theorem normalize_bound (I χ : ℝ≥0∞) (hχ0 : χ ≠ 0) (hχ : χ ≠ ⊤)
    (a k : ℝ) (ha : 0 < a) (m : ℕ) (hm : 8 ≤ m)
    (h : ENNReal.ofReal a ^ 2 * (((m / 4 : ℕ) : ℝ≥0∞) ^ 2 * I) ≤
      (ENNReal.ofReal (2 * Real.exp 1) * ENNReal.ofReal (Real.exp k)) * χ ^ 3) :
    I / χ ≤ ENNReal.ofReal (128 * Real.exp 1 * Real.exp k) *
      (χ / ENNReal.ofReal (a * m)) ^ 2 := by
  let D := ENNReal.ofReal (a * m)
  let A := ENNReal.ofReal a
  let Q := ((m / 4 : ℕ) : ℝ≥0∞)
  let C := ENNReal.ofReal (2 * Real.exp 1) * ENNReal.ofReal (Real.exp k)
  let M := ENNReal.ofReal (128 * Real.exp 1 * Real.exp k)
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hD₀ : D ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos ha hm')).ne'
  have hDT : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hM : M = 64 * C := by
    calc
      _ = ENNReal.ofReal ((64 : ℝ) * ((2 * Real.exp 1) * Real.exp k)) := by
        dsimp only [M]
        congr 1
        ring
      _ = _ := by
        dsimp only [C]
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.exp 1)]
        norm_num
  have hQ : (m : ℝ≥0∞) ≤ 8 * Q := by
    dsimp only [Q]
    exact_mod_cast (show m ≤ 8 * (m / 4) by omega)
  have hD : D ^ 2 ≤ 64 * (A ^ 2 * Q ^ 2) := by
    calc
      _ = (A * (m : ℝ≥0∞)) ^ 2 := by
        simp only [D, A, ENNReal.ofReal_mul ha.le, ENNReal.ofReal_natCast]
      _ ≤ (A * (8 * Q)) ^ 2 := pow_le_pow_left' (mul_le_mul_right hQ A) _
      _ = _ := by ring
  apply (ENNReal.div_le_iff_le_mul (Or.inl hχ0) (Or.inl hχ)).2
  change I ≤ M * (χ / D) ^ 2 * χ
  apply (ENNReal.mul_le_mul_iff_left (pow_ne_zero _ hD₀) (ENNReal.pow_ne_top hDT)).1
  have hcancel : (χ / D) ^ 2 * D ^ 2 = χ ^ 2 := by
    rw [← mul_pow, ENNReal.div_mul_cancel hD₀ hDT]
  calc
    I * D ^ 2 ≤ I * (64 * (A ^ 2 * Q ^ 2)) := mul_le_mul_right hD I
    _ = 64 * (A ^ 2 * (Q ^ 2 * I)) := by ac_rfl
    _ ≤ 64 * (C * χ ^ 3) := mul_le_mul_right h _
    _ = (M * (χ / D) ^ 2 * χ) * D ^ 2 := by
      rw [hM, show ((64 * C) * (χ / D) ^ 2 * χ) * D ^ 2 =
        (64 * C) * (((χ / D) ^ 2 * D ^ 2) * χ) by ac_rfl, hcancel, ← pow_succ]
      ac_rfl

end Auxiliary108

set_option linter.unusedVariables false in
open Auxiliary108 in
/-- Counting pairs of cuts leaves two ordinary cluster sums and a truncated middle cluster sum. -/
theorem pivotal_short_stretch_bound_of_inputs
    (h_pivotal_path_order :
      ∀ (ω : Bond → Bool) (u v : Fin 6 → ℤ) (huv : v ∈ cluster ω u),
        (∀ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath →
          ∀ e ∈ pivotalBonds ω u v, e.1 ∈ p.edges) ∧
        (∀ p q : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath → q.IsPath →
          ∀ e ∈ pivotalBonds ω u v, ∀ e' ∈ pivotalBonds ω u v,
            p.edges.idxOf e.1 < p.edges.idxOf e'.1 → q.edges.idxOf e.1 < q.edges.idxOf e'.1))
    (h_switching_lemma :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let j : ℝ := entryJ L
      let aβ : ℝ := j / (Real.exp (β * j) - 1)
      (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
        ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
          ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
              ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                  else 0) ∂percolationMeasure L β ∧
            ENNReal.ofReal (j ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                  else 0) ∂percolationMeasure L β =
              ENNReal.ofReal (aβ ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
      (∀ x : Fin 6 → ℤ,
        ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
          (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
            ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
      ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
          chiReal L β = flowG L β * chiReal L β / aβ)
    (h_pivotal_truncated_exponential_bound :
      ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v /
              (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) :
    ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
    ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let E : (Bond → Bool) → (Fin 6 → ℤ) → Prop := fun ω v =>
      let σ := closeAt U ω
      ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
        ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
          p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
          m ≤ ({e ∈ pivotalBonds σ u v |
            p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
              p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
          ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
            ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
              ℝ≥0∞) ≤ ENNReal.ofReal R
    (∫⁻ ω, ∑' v : clusterOff U ω u,
        (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
      ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) *
        (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2 := by
  classical
  intro L hL β hβ U u m R hm hR a E
  by_cases hχ : susceptibility L β = ⊤
  · rw [hχ, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top,
      ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.mul_top (by positivity)]
    exact le_top
  have hχ0 : susceptibility L β ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hsub := subcritical_of_finite hχ
  have ha : 0 < a := div_pos (entryJ_pos hL)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hβ) (entryJ_pos hL))))
  let χ := susceptibility L β
  let μ := percolationMeasure L β
  let t : ℝ := (β : ℝ) * a / (4 * Real.sqrt R)
  let I := ∫⁻ ω, ∑' v : clusterOff U ω u, (if E ω v then 1 else 0 : ℝ≥0∞) ∂μ
  let C := ENNReal.ofReal (2 * Real.exp 1) * ENNReal.ofReal (Real.exp (-(t * m / 2)))
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hcoef : -(t * m / 2) = -((β : ℝ) * a * m / (8 * Real.sqrt R)) := by
    have hs : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    dsimp only [t]
    field_simp [hs]
    norm_num
  rw [← hcoef]
  apply normalize_bound I χ hχ0 hχ a _ ha m hm
  have hcount := open_integral_le L β U u m R E (m / 4) (by
    filter_upwards [Auxiliary2965.ae_finite_clusters hsub] with ω hfin
    intro v hv hEv
    obtain ⟨p, hp, e₀, e₁, h₀, h₁, -, hcard, w, hw, hwu, hsize⟩ := hEv
    have hpaths := (h_pivotal_path_order (closeAt U ω) u v hv.2).1 p hp
    simpa only [eventWeight, Set.indicator_apply] using
      count_openEvent hm hfin hv p hp hpaths h₀ h₁ hcard hw hwu hsize)
  have hswitch := (h_switching_lemma L hL β hβ hsub).1
  calc
    _ ≤ ENNReal.ofReal a ^ 2 * (∑' v : Site, ∑' p : Contacts,
        μ (openEvent U u v m R p)) := mul_le_mul_right hcount _
    _ ≤ ∑' v : Site, ∑' p : Contacts, (Auxiliary2965.rate L p.1.1 p.1.2 * Auxiliary2965.rate L p.2.1 p.2.2) *
        μ (closedEvent U u v m R p) := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun v => tsum_le_tsum fun p =>
        switched_le L β a ha.le (fun S hS G hG => (hswitch S hS G hG).2) U u v m R p
    _ ≤ ∫⁻ ω, twoSteps L U u m R ω ∂μ := closed_integral_le L β U u m R
    _ ≤ C * χ ^ 3 := by
      apply twoSteps_le L hL β U u m χ C R _ le_rfl
      intro V b
      apply middle_mass_bound L β V b R t ht m
      simpa only [t, a, div_mul_eq_mul_div] using
        h_pivotal_truncated_exponential_bound L hL β hβ V b R hR

end Z6
