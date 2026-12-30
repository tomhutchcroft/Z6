module

public import Mathlib
public import Z6.Defs.Sec6
import Z6.Foundations.CovarianceSign
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux

/-! Finiteness of the uncut independent odd-cluster law on an open path. -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2982

namespace AlternatingOpenPathAllEvenLossBound

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
abbrev Row := Site → Site → Site → ℝ≥0∞
abbrev Edge := Site × Site

private def seed {n : ℕ} (x : Site) (l : Fin n → Edge) : Fin (n + 1) → Site :=
  Fin.cases x fun i => (l i).2

private theorem seed_cons {n : ℕ} (x : Site) (e : Edge) (l : Fin n → Edge)
    (i : Fin (n + 1)) : seed x (Fin.cons e l) i.succ = seed e.2 l i := by
  exact Fin.cases rfl (fun _ => rfl) i

private theorem sum_rows_le {n : ℕ} (rows : Fin n → Row) (last : Site → ℝ≥0∞)
    (R : Fin n → ℝ≥0∞) (S : ℝ≥0∞)
    (hrows : ∀ i x, (∑' e : Edge, rows i x e.1 e.2) ≤ R i)
    (hlast : ∀ x, last x ≤ S) (x : Site) :
    (∑' l : Fin n → Edge,
      (∏ i, rows i (seed x l i.castSucc) (l i).1 (l i).2) * last (seed x l (Fin.last n))) ≤
      (∏ i, R i) * S := by
  induction n generalizing x with
  | zero =>
    simpa [seed, tsum_fintype] using hlast x
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Edge)).tsum_eq, tsum_prod',
      ]
    have hzero (l : Fin (n + 1) → Edge) : seed x l (0 : Fin (n + 2)) = x := rfl
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
      Fin.castSucc_zero, hzero, Fin.castSucc_succ, ← Fin.succ_last, seed_cons]
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    refine le_trans (b := ∑' e : Edge, rows 0 x e.1 e.2 * ((∏ i : Fin n, R i.succ) * S)) ?_ ?_
    · refine tsum_le_tsum fun e => ?_
      gcongr
      exact ih (fun i => rows i.succ) (fun i => R i.succ) (fun i y => hrows i.succ y) e.2
    · rw [ENNReal.tsum_mul_right]
      gcongr
      exact hrows 0 x

private theorem volume_at (L : ℕ) (β : ℝ≥0) (d : ℕ) (x : Site) :
    (∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ d ∂percolationMeasure L β) =
      volumeMoment L β d := by
  have he (A : Set Site) : ((fun z : Site => z + x) '' A).encard = A.encard :=
    (add_left_injective x).encard_image A
  simpa only [zero_add, he, volumeMoment] using
    lintegral_cluster_add L β 0 x (fun A => (A.encard : ℝ≥0∞) ^ d)

private theorem pow_cluster_meas (x : Site) (d : ℕ) :
    Measurable fun ω : Config => ((cluster ω x).encard : ℝ≥0∞) ^ d :=
  (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).pow_const d

private noncomputable def visit (x y : Site) (d : ℕ) (ω : Config) : ℝ≥0∞ :=
  if y ∈ cluster ω x then ((cluster ω x).encard : ℝ≥0∞) ^ d else 0

private theorem visit_meas (x y : Site) (d : ℕ) : Measurable (visit x y d) :=
  (pow_cluster_meas x d).indicator ((measurableSet_mem y).preimage (Bridge.measurable_cluster x))

private theorem sum_visit (x : Site) (d : ℕ) (ω : Config) :
    (∑' y, visit x y d ω) = ((cluster ω x).encard : ℝ≥0∞) ^ (d + 1) := by
  unfold visit
  have hh (y : Site) :
      (if y ∈ cluster ω x then ((cluster ω x).encard : ℝ≥0∞) ^ d else 0) =
        ((cluster ω x).encard : ℝ≥0∞) ^ d * (if y ∈ cluster ω x then 1 else 0) := by
    split_ifs <;> simp
  simp_rw [hh, ENNReal.tsum_mul_left, pow_succ]
  congr 1
  rw [← ENNReal.tsum_set_one]
  exact (tsum_subtype _ (fun _ => (1 : ℝ≥0∞))).symm

private theorem interaction_row (L : ℕ) (y : Site) :
    (∑' z : Site, ENNReal.ofReal (interaction L (z - y))) ≤ 1 := by
  rw [← (Equiv.addRight y).tsum_eq]
  change (∑' z : Site, ENNReal.ofReal (interaction L (z + y - y))) ≤ 1
  simp only [add_sub_cancel_right]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [interaction]
  · rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L) (Bridge.summable_interaction L),
      Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) hL]
    simp

private theorem averaged_row (L : ℕ) (β : ℝ≥0) (d : ℕ) (x : Site) :
    (∑' e : Edge, (∫⁻ ω, visit x e.1 d ω ∂percolationMeasure L β) *
      ENNReal.ofReal (interaction L (e.2 - e.1))) ≤ volumeMoment L β (d + 1) := by
  rw [tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  refine le_trans (b := ∑' y, (∫⁻ ω, visit x y d ω ∂percolationMeasure L β) * 1) ?_ ?_
  · refine tsum_le_tsum fun y => ?_
    gcongr
    exact interaction_row L y
  · simp only [mul_one]
    rw [← lintegral_tsum (fun y => (visit_meas x y d).aemeasurable)]
    simp_rw [sum_visit]
    exact (volume_at L β (d + 1) x).le

-- Independence of the positions in the product over Option coordinates.
private theorem integrate_positions {ι : Type*} [Fintype ι] (μ : Measure Config)
    [IsProbabilityMeasure μ] (f : ι → Config → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ ω : Option ι → Config, ∏ i, f i (ω (some i)) ∂Measure.pi fun _ => μ) =
      ∏ i, ∫⁻ ω, f i ω ∂μ := by
  classical
  let F : Option ι → Config → ℝ≥0∞ := Option.elim' (fun _ => 1) f
  have hF (i : Option ι) : Measurable (F i) := by cases i <;> simp [F, hf]
  have h := ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (ω : Option ι → Config) => F i (ω i))
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ => μ) (fun i => (hF i).aemeasurable))
    (fun i => (hF i).comp (measurable_pi_apply i))
  simpa only [(measurePreserving_eval (fun _ => μ) _).lintegral_comp (hF _), Fintype.prod_option, F,
    Option.elim'_none, Option.elim'_some, one_mul, lintegral_const, measure_univ, mul_one] using h

private noncomputable def localWeight {n : ℕ} (L : ℕ) (a : Fin (n + 1) → ℕ)
    (l : Fin n → Edge) (i : Fin (n + 1)) : Config → ℝ≥0∞ :=
  Fin.lastCases
    (fun ω => ((cluster ω (seed 0 l (Fin.last n))).encard : ℝ≥0∞) ^ a (Fin.last n))
    (fun j ω => visit (seed 0 l j.castSucc) (l j).1 (a j.castSucc) ω *
      ENNReal.ofReal (interaction L ((l j).2 - (l j).1))) i

private theorem localWeight_meas {n : ℕ} (L : ℕ) (a : Fin (n + 1) → ℕ) (l : Fin n → Edge)
    (i : Fin (n + 1)) : Measurable (localWeight L a l i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [localWeight, Fin.lastCases_last] using pow_cluster_meas (seed 0 l (Fin.last n)) (a (Fin.last n))
  · simpa only [localWeight, Fin.lastCases_castSucc] using
      (visit_meas (seed 0 l j.castSucc) (l j).1 (a j.castSucc)).mul_const
        (ENNReal.ofReal (interaction L ((l j).2 - (l j).1)))

private theorem envelope_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {n : ℕ} (a : Fin (n + 1) → ℕ) :
    (∫⁻ ω : Option (Fin (n + 1)) → Config, ∑' l : Fin n → Edge,
      ∏ i, localWeight L a l i (ω (some i)) ∂Measure.pi fun _ => percolationMeasure L β) < ⊤ := by
  have hm (l : Fin n → Edge) :
      Measurable (fun ω : Option (Fin (n + 1)) → Config =>
        ∏ i, localWeight L a l i (ω (some i))) := by
    exact Finset.measurable_prod _ fun i _ =>
      (localWeight_meas L a l i).comp (measurable_pi_apply (some i))
  rw [lintegral_tsum (fun l => (hm l).aemeasurable)]
  simp_rw [integrate_positions _ _ (localWeight_meas L a _), Fin.prod_univ_castSucc,
    localWeight, Fin.lastCases_castSucc, Fin.lastCases_last, lintegral_mul_const'' _
      ((visit_meas _ _ _).aemeasurable)]
  refine lt_of_le_of_lt
    (sum_rows_le (fun i x y z => (∫⁻ ω, visit x y (a i.castSucc) ω ∂percolationMeasure L β) *
      ENNReal.ofReal (interaction L (z - y)))
      (fun x => ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ a (Fin.last n) ∂percolationMeasure L β)
      (fun i => volumeMoment L β (a i.castSucc + 1)) (volumeMoment L β (a (Fin.last n)))
      (fun i => averaged_row L β (a i.castSucc)) (fun x => (volume_at L β _ x).le) 0) ?_
  exact ENNReal.mul_lt_top (ENNReal.prod_lt_top fun i _ => volumeMoment_lt_top hβ _)
    (volumeMoment_lt_top hβ _)

private theorem reroot_full {A : Finset Site} {ω : Config} {x : Site}
    (ha : (A : Set Site) ∈ clusters ω) (hx : x ∈ A) :
    cluster ω x = (A : Set Site) := by
  obtain ⟨y, hy⟩ := ha
  have hm : x ∈ cluster ω y := hy.symm ▸ (show x ∈ (A : Set Site) from hx)
  exact (cluster_eq_of_mem hm).trans hy

private theorem reroot_off {U A : Finset Site} {ω : Config} {x : Site}
    (ha : (A : Set Site) ∈ clustersOff U ω) (hx : x ∈ A) :
    cluster (closeAt U ω) x = (A : Set Site) := by
  obtain ⟨y, _, hy⟩ := ha
  exact reroot_full ⟨y, hy.symm⟩ hx

private theorem path_marks_sum {n : ℕ} (a : Fin (n + 1) → ℕ) (A : Fin (n + 1) → Finset Site) :
    (∑' v : (i : Fin (n + 1)) → Fin (a i) → Site,
      ∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) = ∏ i, ((A i).card : ℝ≥0∞) ^ a i := by
  rw [Auxiliary170.prod_tsum_weights (fun i (v : Fin (a i) → Site) => ∏ s, if v s ∈ A i then (1 : ℝ≥0∞) else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Auxiliary170.prod_tsum_weights (fun (_ : Fin (a i)) (x : Site) => if x ∈ A i then (1 : ℝ≥0∞) else 0)]
  rw [tsum_eq_sum (s := A i) (fun x hx => ite_eq_right hx)]
  simp

private theorem all_independent_raw_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {n : ℕ} (b : Bool) (a : Fin (n + 1) → ℕ) :
    let g := ContactGraph.path n b
    exposureSum L β g ⟨0, Nat.zero_lt_succ n⟩
      (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
        ∀ i, g.odd i = true → (A i : Set Site) ∈ clustersOff (g.evenUnion A) (ω (some i)))
      (fun ω A i => if g.odd i then closeAt (g.evenUnion A) (ω (some i)) else ω (some i))
      a (fun _ _ _ _ => 1) < ⊤ := by
  classical
  let g := ContactGraph.path n b
  let law (ω : Option (Fin (n + 1)) → Config) (A : Fin (n + 1) → Finset Site) :=
    (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
    ∀ i, g.odd i = true → (A i : Set Site) ∈ clustersOff (g.evenUnion A) (ω (some i))
  let edgeW (A : Fin (n + 1) → Finset Site) (l : Fin n → Edge) :=
    ∏ e, if (l e).1 ∈ A e.castSucc ∧ (l e).2 ∈ A e.succ then
      ENNReal.ofReal (interaction L ((l e).2 - (l e).1)) else 0
  let markW (A : Fin (n + 1) → Finset Site) := ∏ i, ((A i).card : ℝ≥0∞) ^ a i
  have hweight (A : Fin (n + 1) → Finset Site) (η : Fin (n + 1) → Config) :
      labelledWeight L g a (fun _ _ _ _ => 1) η A =
        ∑' l : Fin n → Edge, edgeW A l * markW A := by
    unfold labelledWeight
    refine tsum_congr fun l => ?_
    change (∑' v : (i : Fin (n + 1)) → Fin (a i) → Site,
      edgeW A l * (∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) * 1) =
      edgeW A l * markW A
    simp only [mul_one, ENNReal.tsum_mul_left, path_marks_sum, markW]
  dsimp only
  unfold exposureSum
  apply lt_of_le_of_lt (lintegral_mono ?_) (envelope_finite hβ a)
  intro ω
  let adm (l : Fin n → Edge) (A : Fin (n + 1) → Finset Site) :=
    (law ω A ∧ (0 : Site) ∈ A 0) ∧ ∀ e, (l e).1 ∈ A e.castSucc ∧ (l e).2 ∈ A e.succ
  let W (A : Fin (n + 1) → Finset Site) (l : Fin n → Edge) :=
    if adm l A then edgeW A l * markW A / ((A 0).card : ℝ≥0∞) else 0
  have hW (A : Fin (n + 1) → Finset Site) :
      (if law ω A ∧ (0 : Site) ∈ A 0 then
        (∑' l : Fin n → Edge, edgeW A l * markW A) / ((A 0).card : ℝ≥0∞) else 0) =
      ∑' l : Fin n → Edge, W A l := by
    by_cases hA : law ω A ∧ (0 : Site) ∈ A 0
    · rw [ite_eq_left hA, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun l => ?_
      by_cases hl : ∀ e, (l e).1 ∈ A e.castSucc ∧ (l e).2 ∈ A e.succ
      · rw [show W A l = edgeW A l * markW A / ((A 0).card : ℝ≥0∞) from ite_eq_left ⟨hA, hl⟩,
          div_eq_mul_inv]
      · obtain ⟨e, he⟩ := not_forall.mp hl
        have hzero : edgeW A l = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)
        simp [W, adm, hl, hzero]
    · simp [W, adm, hA]
  dsimp only
  have hreduce : (∑' A : Fin (n + 1) → Finset Site, ∑' l, W A l) ≤
      ∑' l : Fin n → Edge, ∏ i, localWeight L a l i (ω (some i)) := by
    rw [tsum_comm]
    refine tsum_le_tsum fun l => ?_
    have anchor_mem (A : Fin (n + 1) → Finset Site) (hA : adm l A) (i : Fin (n + 1)) :
        seed 0 l i ∈ A i :=
      Fin.cases hA.1.2 (fun e => (hA.2 e).2) i
    have unique (A B : Fin (n + 1) → Finset Site) (hA : adm l A) (hB : adm l B) : A = B := by
      have he (i : Fin (n + 1)) (hi : g.odd i = false) : A i = B i :=
        Finset.coe_injective ((reroot_full (hA.1.1.1 i hi) (anchor_mem A hA i)).symm.trans
          (reroot_full (hB.1.1.1 i hi) (anchor_mem B hB i)))
      have hU : g.evenUnion A = g.evenUnion B := by
        unfold ContactGraph.evenUnion
        exact Finset.biUnion_congr rfl fun i hi => he i (Finset.mem_filter.mp hi).2
      funext i
      cases hi : g.odd i
      · exact he i hi
      · apply Finset.coe_injective
        rw [← reroot_off (hA.1.1.2 i hi) (anchor_mem A hA i),
          ← reroot_off (hB.1.1.2 i hi) (anchor_mem B hB i), hU]
    by_cases ex : ∃ A, adm l A
    · obtain ⟨A, hA⟩ := ex
      rw [tsum_eq_single A (fun B hB => ite_eq_right (fun hb => hB (unique B A hb hA))),
        ite_eq_left hA]
      have hsub (i : Fin (n + 1)) : (A i : Set Site) ⊆ cluster (ω (some i)) (seed 0 l i) := by
        cases hi : g.odd i
        · rw [reroot_full (hA.1.1.1 i hi) (anchor_mem A hA i)]
        · rw [← reroot_off (hA.1.1.2 i hi) (anchor_mem A hA i)]
          exact cluster_mono (Auxiliary13.closeAt_le _ _) _
      have hcard (i : Fin (n + 1)) :
          ((A i).card : ℝ≥0∞) ≤ ((cluster (ω (some i)) (seed 0 l i)).encard : ℝ≥0∞) := by
        simpa only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using
          (ENat.toENNReal_mono (Set.encard_mono (hsub i)))
      have hden : (1 : ℝ≥0∞) ≤ ((A 0).card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_pos.mpr ⟨0, hA.1.2⟩
      have hdiv : edgeW A l * markW A / ((A 0).card : ℝ≥0∞) ≤ edgeW A l * markW A := by
        simpa only [div_one] using ENNReal.div_le_div_left hden (edgeW A l * markW A)
      refine hdiv.trans ?_
      rw [Fin.prod_univ_castSucc]
      simp only [edgeW, markW, localWeight, Fin.lastCases_castSucc, Fin.lastCases_last,
        visit, hA.2, fun e => hsub e.castSucc (hA.2 e).1, and_self, ite_true]
      rw [Fin.prod_univ_castSucc, Finset.prod_mul_distrib]
      have hprod : (∏ i : Fin n, ((A i.castSucc).card : ℝ≥0∞) ^ a i.castSucc) ≤
          ∏ i : Fin n, ((cluster (ω (some i.castSucc)) (seed 0 l i.castSucc)).encard : ℝ≥0∞) ^ a i.castSucc :=
        Finset.prod_le_prod fun i _ => by gcongr; exact hcard i.castSucc
      have hlast :
          ((A (Fin.last n)).card : ℝ≥0∞) ^ a (Fin.last n) ≤
          ((cluster (ω (some (Fin.last n))) (seed 0 l (Fin.last n))).encard : ℝ≥0∞) ^ a (Fin.last n) := by
        gcongr
        exact hcard (Fin.last n)
      rw [mul_comm (∏ i : Fin n, _ ^ _) (∏ i : Fin n, ENNReal.ofReal (interaction L ((l i).2 - (l i).1))),
        mul_assoc]
      gcongr
    · simp [W, not_exists.mp ex]
  refine le_trans (b := ∑' A : Fin (n + 1) → Finset Site, ∑' l, W A l) ?_ hreduce
  refine le_of_eq (tsum_congr fun A => ?_)
  change (Fin (n + 1) → Finset Site) at A
  split_ifs with ha
  · have ha' : law ω A ∧ (0 : Site) ∈ A (0 : Fin (n + 1)) := ha
    exact (congrArg (fun x => x / ((A (0 : Fin (n + 1))).card : ℝ≥0∞))
      (hweight A _)).trans ((ite_eq_left ha').symm.trans (hW A))
  · have ha' : ¬(law ω A ∧ (0 : Site) ∈ A (0 : Fin (n + 1))) := ha
    exact (ite_eq_right ha').symm.trans (hW A)

theorem cutoff_Iall_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {n : ℕ} (b : Bool) (a : Fin (n + 1) → ℕ) (γ : ℝ)
    (hunit : 0 ≤ exposureUnit L β (ContactGraph.path n b) a) :
    let g := ContactGraph.path n b
    let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
    exposureIall L β g root a (withCutoff L β g a γ fun _ _ _ _ => 1) ≤
      exposureIall L β g root a (fun _ _ _ _ => 1) := by
  dsimp only
  unfold exposureIall
  refine div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (all_independent_raw_finite hβ b a).ne ?_) hunit
  unfold exposureSum
  refine lintegral_mono fun ω => tsum_le_tsum fun A => ?_
  split_ifs
  · refine ENNReal.div_le_div_right ?_ _
    refine tsum_le_tsum fun l => tsum_le_tsum fun v => ?_
    have hcut : cutoffWeight L β (ContactGraph.path n b) γ A ≤ 1 := by
      unfold cutoffWeight
      exact Finset.prod_le_one fun i _ => by split_ifs <;> simp
    simp only [withCutoff, mul_one]
    exact mul_le_of_le_one_right' hcut
  · rfl

end AlternatingOpenPathAllEvenLossBound

end Auxiliary2982

end Z6

end
