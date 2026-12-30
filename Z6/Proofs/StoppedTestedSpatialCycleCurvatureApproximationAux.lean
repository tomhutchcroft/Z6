module
public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Proofs.GenuineCycleTopRankFourierProfile
import all Z6.Proofs.GenuineCycleTopRankFourierProfile
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import Z6.Proofs.ClockOrderedContactSwitchingAux
import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.PathContactPivotalSubsetBijection
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.PathDeficitsLeClosingCycleAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
/-! # Tested cycle measures and contact decomposition -/
public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology RealInnerProductSpace BigOperators
namespace Z6
namespace Auxiliary2991.StoppedTestedSpatialCycleCurvatureApproximation
open Auxiliary370 (X E Part Bdd marks disp test Tuple occ)
noncomputable section
variable {m : ℕ} [NeZero m] {i : Fin (2 * m)}
abbrev Contacts (m : ℕ) := Fin (2 * m) → X × X
abbrev root (m : ℕ) [NeZero m] : Fin (2 * m) :=
  ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
private def contactWeight (L : ℕ) (A : Tuple m) (ell : Contacts m) : ℝ≥0∞ :=
  ∏ e, if (ell e).1 ∈ A e ∧ (ell e).2 ∈ A (finRotate (2 * m) e) then
    ENNReal.ofReal (interaction L ((ell e).2 - (ell e).1)) else 0
private def vertexWeight (A : Tuple m) (v : Auxiliary370.Labels i) : ℝ≥0∞ :=
  ∏ j, ∏ s, if v j s ∈ A j then 1 else 0
private def raw (L : ℕ) (β : ℝ≥0) (t : (Bond → Bool) → Contacts m → ℝ)
    (b : E → ℝ≥0∞) (hi : i ≠ 0) :=
  exposureSum L β (.cycle m) (root m)
    (fun cfg A => (∀ j, (A j : Set X) ∈ clusters (cfg none)) ∧ Function.Injective A)
    (fun cfg _ _ => cfg none) (marks i)
    (fun η _ ell v => ENNReal.ofReal (t (η (root m)) ell) * b (latticeEuclid (disp hi v)))
private def coefficient (L : ℕ) (β : ℝ≥0) (t : (Bond → Bool) → Contacts m → ℝ)
    (A : Tuple m) (ell : Contacts m) (v : Auxiliary370.Labels i) :=
  (contactWeight L A ell * vertexWeight A v / (A 0).card) *
    ∫⁻ ω, (occ A).indicator (fun ω => ENNReal.ofReal (t ω ell)) ω ∂percolationMeasure L β
private def atoms (L : ℕ) (β : ℝ≥0) (t : (Bond → Bool) → Contacts m → ℝ) (hi : i ≠ 0) :
    Measure E :=
  Measure.sum fun A : Tuple m => Measure.sum fun ell : Contacts m =>
    Measure.sum fun v : Auxiliary370.Labels i =>
      coefficient L β t A ell v • Measure.dirac (latticeEuclid (disp hi v))
private theorem atoms_apply (L : ℕ) (β : ℝ≥0) (t : (Bond → Bool) → Contacts m → ℝ)
    (ht : ∀ ell, Measurable fun ω => t ω ell) (hi : i ≠ 0) (b : E → ℝ≥0∞)
    (hb : Measurable b) :
    (∫⁻ x, b x ∂atoms L β t hi) = raw L β t b hi := by
  let f (A : Tuple m) (ell : Contacts m) (v : Auxiliary370.Labels i) (ω : Bond → Bool) :=
    (contactWeight L A ell * vertexWeight A v / (A 0).card) *
      ((occ A).indicator (fun ω => ENNReal.ofReal (t ω ell)) ω * b (latticeEuclid (disp hi v)))
  have hf A ell v : Measurable (f A ell v) :=
    ((ht ell).ennreal_ofReal.indicator (Auxiliary370.meas_occ A)).mul_const _ |>.const_mul _
  have hsum : Measurable (fun ω => ∑' A, ∑' ell, ∑' v, f A ell v ω) :=
    Measurable.tsum fun A => Measurable.tsum fun ell => Measurable.tsum fun v => hf A ell v
  have hmass : ∀ (ω : Bond → Bool) (A : Tuple m), (∑' ell, ∑' v, f A ell v ω) =
      if ω ∈ occ A then
        labelledWeight L (.cycle m) (marks i)
          (fun η _ ell v => ENNReal.ofReal (t (η (root m)) ell) * b (latticeEuclid (disp hi v)))
          (fun _ => ω) A / (A 0).card else 0 := by
    intro ω A
    by_cases h : ω ∈ occ A
    · simp only [h, ite_true, labelledWeight, div_eq_mul_inv]
      simp_rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun ell => tsum_congr fun v => ?_
      simp only [f, indicator_of_mem h, contactWeight, vertexWeight, ContactGraph.cycle,
        div_eq_mul_inv]
      simp only [mul_assoc, mul_left_comm, mul_comm]
      rfl
    · simp [f, h]
  have he : raw L β t b hi =
      ∫⁻ ω, ∑' A, ∑' ell, ∑' v, f A ell v ω ∂percolationMeasure L β := by
    unfold raw exposureSum
    rw [← (measurePreserving_eval (fun _ : Option (Fin (2 * m)) => percolationMeasure L β)
      none).lintegral_comp hsum]
    refine lintegral_congr fun cfg => tsum_congr fun A => ?_
    have h := hmass (cfg none) A
    change _ = ∑' ell, ∑' v, f A ell v (cfg none)
    rw [h]
    have hiff : (((∀ j, (A j : Set X) ∈ clusters (cfg none)) ∧ Function.Injective A) ∧
        (0 : X) ∈ A (root m)) ↔ cfg none ∈ occ A := Iff.rfl
    by_cases h' : cfg none ∈ occ A
    · rw [ite_eq_left (hiff.mpr h'), ite_eq_left h']
      rfl
    · rw [ite_eq_right (hiff.not.mpr h'), ite_eq_right h']
  rw [he]
  simp only [atoms, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ hb]
  rw [lintegral_tsum fun A => (Measurable.tsum fun ell =>
    Measurable.tsum fun v => hf A ell v).aemeasurable]
  refine tsum_congr fun A => ?_
  rw [lintegral_tsum fun ell => (Measurable.tsum fun v => hf A ell v).aemeasurable]
  refine tsum_congr fun ell => ?_
  rw [lintegral_tsum fun v => (hf A ell v).aemeasurable]
  refine tsum_congr fun v => ?_
  have hg := (ht ell).ennreal_ofReal.indicator (Auxiliary370.meas_occ A)
  rw [show f A ell v = fun ω =>
    ((contactWeight L A ell * vertexWeight A v / (A 0).card) *
      (occ A).indicator (fun ω => ENNReal.ofReal (t ω ell)) ω) *
        b (latticeEuclid (disp hi v)) from funext fun _ => by unfold f; rw [mul_assoc]]
  rw [lintegral_mul_const _ (hg.const_mul _), lintegral_const_mul _ hg]
  rfl
private theorem lattice_phase_sum (hi : i ≠ 0) (v : Auxiliary370.Labels i) (k : E) :
    (∑ s : Fin (marks i 0), ∑ t : Fin (marks i i), F16.latticePhase k (v i t - v 0 s)) =
      F16.latticePhase k (disp hi v) := by
  have single {n : ℕ} (hn : n = 1) (f : Fin n → ℂ) :
      ∑ j, f j = f ⟨0, by omega⟩ := by
    subst n
    exact Fintype.sum_unique _
  rw [single (Auxiliary370.mark0 hi), single (Auxiliary370.marki hi)]
  rfl
def testedMeasure (L : ℕ) (β : ℝ≥0) (t : (Bond → Bool) → Contacts m → ℝ)
    (hi : i ≠ 0) : Measure E :=
  ENNReal.ofReal (exposureUnit L β (.cycle m) (marks i))⁻¹ • atoms L β t hi
theorem testedMeasure_moment (L : ℕ) (β : ℝ≥0) (t : (Bond → Bool) → Contacts m → ℝ)
    (ht : ∀ ell, Measurable fun ω => t ω ell) (ht₁ : ∀ ω ell, t ω ell ≤ 1) (hi : i ≠ 0)
    (b : E → ℝ≥0∞) (hb : Measurable b) :
    (∫⁻ x, b x ∂testedMeasure L β t hi) ≤
      ENNReal.ofReal (exposureUnit L β (.cycle m) (marks i))⁻¹ *
        ∫⁻ ω, Auxiliary370.density L i (fun x => b (latticeEuclid x)) ω ∂percolationMeasure L β := by
  rw [testedMeasure, lintegral_smul_measure, smul_eq_mul, atoms_apply _ _ _ ht _ _ hb,
    ← Auxiliary370.raw_eq L β hi]
  apply mul_le_mul_right
  unfold raw
  exact Auxiliary164.exposure_mono L β (.cycle m) _ _ _ _ _ _ fun η A ell v => by
    exact mul_le_of_le_one_left zero_le ((ENNReal.ofReal_le_ofReal (ht₁ _ _)).trans_eq ENNReal.ofReal_one)
theorem tested_charFun (L : ℕ) (β : ℝ≥0) (t : (Bond → Bool) → Contacts m → ℝ)
    (ht : ∀ ell, Measurable fun ω => t ω ell) (ht₀ : ∀ ω ell, 0 ≤ t ω ell) (hi : i ≠ 0)
    (hU : 0 < exposureUnit L β (.cycle m) (marks i))
    [IsFiniteMeasure (testedMeasure L β t hi)] (k : E) :
    charFun (testedMeasure L β t hi) k = Auxiliary370.pack (fun p =>
      exposureG L β (.cycle m) (root m) (marks i) (fun η _ ell v =>
        ENNReal.ofReal (p ((t (η (root m)) ell : ℂ) *
          (∑ s : Fin (marks i 0), ∑ u : Fin (marks i i),
            F16.latticePhase k (v i u - v (root m) s)))))) := by
  let phase (x : E) := Complex.exp ((inner ℝ x k : ℝ) * Complex.I)
  have hp (p : Part) (hm : Measurable p) :
      Measurable fun x => ENNReal.ofReal (p (phase x)) := (hm.comp (show Measurable phase from by unfold phase; fun_prop)).ennreal_ofReal
  have he (p : Part) (hm : Measurable p) (hs : ∀ r : ℝ, ∀ u : ℂ, p ((r : ℂ) * u) = r * p u) :
      exposureG L β (.cycle m) (root m) (marks i) (fun η _ ell v =>
        ENNReal.ofReal (p ((t (η (root m)) ell : ℂ) *
          (∑ s : Fin (marks i 0), ∑ u : Fin (marks i i),
            F16.latticePhase k (v i u - v (root m) s))))) =
      (∫⁻ x, ENNReal.ofReal (p (phase x)) ∂testedMeasure L β t hi).toReal := by
    rw [testedMeasure, lintegral_smul_measure, smul_eq_mul, atoms_apply _ _ _ ht _ _ (hp p hm)]
    unfold exposureG raw
    have hphase (η : Fin (2 * m) → Bond → Bool) (ell : Contacts m) (v : Auxiliary370.Labels i) :
      ENNReal.ofReal (p ((t (η (root m)) ell : ℂ) *
        ∑ s : Fin (marks i 0), ∑ u : Fin (marks i i), F16.latticePhase k (v i u - v 0 s))) =
      ENNReal.ofReal (t (η (root m)) ell) *
        ENNReal.ofReal (p (F16.latticePhase k (disp hi v))) := by
      rw [lattice_phase_sum hi, hs, ENNReal.ofReal_mul (ht₀ _ _)]
    have heq (x : X) : F16.latticePhase k x = phase (latticeEuclid x) := by
      unfold phase F16.latticePhase
      rw [real_inner_comm k, mul_comm Complex.I]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hU.le), div_eq_inv_mul]
    congr 2
    congr 1
    funext η A ell v
    exact (hphase η ell v).trans (congrArg (fun u => ENNReal.ofReal (t (η (root m)) ell) *
      ENNReal.ofReal (p u)) (heq _))
  have hf : ∀ p, Bdd p → (∫⁻ x, ENNReal.ofReal (p (phase x)) ∂testedMeasure L β t hi) ≠ ⊤ := by
    intro p hp'
    have hh : (∫⁻ x, ENNReal.ofReal (p (phase x)) ∂testedMeasure L β t hi) ≤
        ∫⁻ _ : E, 1 ∂testedMeasure L β t hi :=
      lintegral_mono fun x => by
        simpa using ENNReal.ofReal_le_ofReal (hp' _ (by simp [phase]))
    exact ne_top_of_le_ne_top (by simp) hh
  have hpart (p : Part) (hm : Measurable p) (hb : Bdd p) :
      Integrable (fun x => (ENNReal.ofReal (p (phase x))).toReal) (testedMeasure L β t hi) ∧
      (∫ x, (ENNReal.ofReal (p (phase x))).toReal ∂testedMeasure L β t hi) =
        (∫⁻ x, ENNReal.ofReal (p (phase x)) ∂testedMeasure L β t hi).toReal :=
    ⟨integrable_toReal_of_lintegral_ne_top (hp p hm).aemeasurable (hf p hb),
      integral_toReal (hp p hm).aemeasurable (ae_lt_top (hp p hm) (hf p hb))⟩
  obtain ⟨hr, er⟩ := hpart _ (by fun_prop) Auxiliary370.br
  obtain ⟨hnr, enr⟩ := hpart _ (by fun_prop) Auxiliary370.bnr
  obtain ⟨him, eim⟩ := hpart _ (by fun_prop) Auxiliary370.bi
  obtain ⟨hni, eni⟩ := hpart _ (by fun_prop) Auxiliary370.bni
  calc charFun (testedMeasure L β t hi) k =
      ∫ x, Auxiliary370.pack (fun p => (ENNReal.ofReal (p (phase x))).toReal)
        ∂testedMeasure L β t hi := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => (Auxiliary370.pack_ofReal (phase x)).symm
    _ = _ := by
      unfold Auxiliary370.pack
      rw [integral_add (hr.sub hnr).ofReal ((him.sub hni).ofReal.const_mul _),
        integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
        integral_sub hr hnr, integral_sub him hni, er, enr, eim, eni,
        ← he Complex.re (by fun_prop) (by simp [Complex.mul_re]),
        ← he (fun z => -z.re) (by fun_prop) (by simp [Complex.mul_re]),
        ← he Complex.im (by fun_prop) (by simp [Complex.mul_im]),
        ← he (fun z => -z.im) (by fun_prop) (by simp [Complex.mul_im])]
abbrev Config := Bond → Bool
private abbrev Shape := Finset X
private theorem tsum_shape (B : Shape) (f : X → ℝ≥0∞) :
    (∑' x : (B : Set X), f x) = ∑ x ∈ B, f x := Finset.tsum_subtype B f
private def rootedWeight (B : Shape) : ℝ≥0∞ :=
  if (0 : X) ∈ B then (B.card : ℝ≥0∞)⁻¹ else 0
private def exteriorEvent (B : Shape) (ω : Config) : Prop :=
  cluster ω (0 : X) = (B : Set X)
def edgeWeight (L : ℕ) (x c : X) := ENNReal.ofReal (interaction L (c - x))
private def pairWeight (L : ℕ) (B F : Shape) (b c : X) (f : X → ℝ≥0∞) :=
  (∑ x ∈ B, edgeWeight L x b) *
    ((∑ x ∈ B, edgeWeight L x c) * ∑ v ∈ B, ∑ y ∈ F, f (y - v))
private theorem weight_expand (L : ℕ) (B : Shape) {d : ℕ} (A : Fin (d + 1) → Shape)
    (f : X → ℝ≥0∞) :
    cycleWeight L (fun j => ((Fin.cons (α := fun _ => Shape) B A j : Shape) : Set X)) *
        (∑ v ∈ B, ∑ y ∈ A (Fin.last d), f (y - v)) ≤
      pathWeight L A * ∑ b ∈ A 0, ∑ c ∈ A (Fin.last d),
        pairWeight L B (pathUnion A) b c f := by
  change cycleWeight L (Auxiliary574.shapes (Fin.cons B A)) * _ ≤ _
  rw [Auxiliary574.cycle_cons L A B, Fin.rev_zero, Auxiliary45.mergeRate_symm L (A 0) B,
    Auxiliary45.mergeRate_symm L (A (Fin.last d)) B, mul_assoc]
  have hmerge (D : Shape) : mergeRate L B D = ∑ c ∈ D, ∑ x ∈ B, edgeWeight L x c := by
    change (∑' x : (B : Set X), ∑' c : (D : Set X), edgeWeight L x c) = _
    rw [tsum_comm, tsum_shape D (fun c => ∑' x : (B : Set X), edgeWeight L x c)]
    exact Finset.sum_congr rfl fun c _ => tsum_shape B (fun x => edgeWeight L x c)
  apply mul_le_mul_right
  calc
    _ ≤ (mergeRate L B (A 0) * mergeRate L B (A (Fin.last d))) *
        ∑ v ∈ B, ∑ y ∈ pathUnion A, f (y - v) :=
      mul_le_mul_right (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Auxiliary556.included A (Fin.last d)) (fun _ _ _ => zero_le)) _
    _ = _ := by
      let J (c : X) := ∑ x ∈ B, edgeWeight L x c
      let S := ∑ v ∈ B, ∑ y ∈ pathUnion A, f (y - v)
      have he (b c : X) : pairWeight L B (pathUnion A) b c f = J b * (J c * S) := rfl
      simp_rw [he]
      rw [hmerge (A 0), hmerge (A (Fin.last d))]
      change (∑ b ∈ A 0, J b) * (∑ c ∈ A (Fin.last d), J c) * S = _
      rw [mul_assoc]
      symm
      calc
        _ = (∑ b ∈ A 0, J b * ((∑ c ∈ A (Fin.last d), J c) * S)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = _ := (Finset.sum_mul ..).symm
private theorem external_unchanged (B F : Shape) {ω : Config}
    (he : exteriorEvent B ω) (hd : Disjoint B F) :
    exteriorEvent B (closeAt F ω) := by
  unfold exteriorEvent at he ⊢
  rw [Auxiliary530.cluster_closeAt_eq_of_disjoint (fun x hx hxF => Finset.disjoint_left.mp hd
    (by simpa only [he, Finset.mem_coe] using hx) hxF), he]
private def exteriorTest (B : Shape) (ω : Config) : ℝ≥0∞ :=
  if exteriorEvent B ω then 1 else 0
private theorem exterior_meas (B : Shape) : Measurable (exteriorTest B) :=
  measurable_const.indicator (measurableSet_cluster_eq 0 B)
private theorem outside_of_cons {d : ℕ} (B : Shape) (A : Fin (d + 1) → Shape) (ω : Config)
    (h : ω ∈ Auxiliary556.valid (Fin.cons B A)) (h0 : (0 : X) ∈ B) :
    ω ∈ Auxiliary556.valid A ∧ exteriorEvent B ω ∧ Disjoint B (pathUnion A) := by
  change Function.Injective (Fin.cons B A) ∧
    (∀ j, ((Fin.cons (α := fun _ => Shape) B A j : Shape) : Set X) ∈ clusters ω) at h
  have hB : cluster ω (0 : X) = (B : Set X) := (Auxiliary556.component (h.2 0) h0).symm
  refine ⟨⟨fun a b hab => Fin.succ_injective _ (h.1 (show
    Fin.cons (α := fun _ => Shape) B A a.succ =
      Fin.cons (α := fun _ => Shape) B A b.succ from hab)), fun j => h.2 j.succ⟩, hB, ?_⟩
  refine Finset.disjoint_left.mpr fun x hx hxU => ?_
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hxU
  have he := ((cluster_eq_of_mem (show x ∈ cluster ω 0 by rw [hB]; exact hx)).trans hB).symm.trans
    (Auxiliary556.component (h.2 j.succ) hj).symm
  have hA : Fin.cons (α := fun _ => Shape) B A 0 = Fin.cons (α := fun _ => Shape) B A j.succ :=
    Finset.coe_injective (show (B : Set X) = (A j : Set X) from he)
  exact Fin.succ_ne_zero j (h.1 hA).symm
private theorem switched_bound {L : ℕ} {β : ℝ≥0} {d : ℕ}
    (hs : Auxiliary556.Switch L β) (hbij : Auxiliary556.Bijection) (B : Shape) (f : X → ℝ≥0∞) :
    (∑' A : Fin (d + 1) → Shape,
      (∫⁻ ω, if ω ∈ Auxiliary556.valid (Fin.cons B A) ∧ (0 : X) ∈ B then
        cycleWeight L (fun j => ((Fin.cons (α := fun _ => Shape) B A j : Shape) : Set X)) *
          (∑ v ∈ B, ∑ y ∈ A (Fin.last d), f (y - v)) else 0 ∂percolationMeasure L β)) ≤
      ENNReal.ofReal (switchingFactor L β ^ d) *
        ∫⁻ ω, ∑' F : Shape, if Disjoint B F ∧ exteriorEvent B ω then
          ∑ b ∈ F, ∑ c ∈ F, if cluster ω b = (F : Set X) then
            ((pivotalDist ω b c).choose d : ℝ≥0∞) * pairWeight L B F b c f else 0
          else 0 ∂percolationMeasure L β := by
  let g (F : Shape) (b c : X) (ω : Config) :=
    if Disjoint B F then exteriorTest B ω * pairWeight L B F b c f else 0
  have hg F b c : Measurable (g F b c) := by
    unfold g
    split
    · exact (exterior_meas B).mul_const _
    · exact measurable_const
  let a (A : Fin (d + 1) → Shape) (F : Shape) (b c : X) (ω : Config) :=
    (Auxiliary556.before F b c A).indicator (g F b c ∘ closeAt F) ω
  have ha A F b c : Measurable (a A F b c) :=
    ((hg F b c).comp (measurable_closeAt F)).indicator (Auxiliary556.before_meas F b c A)
  have hpoint (A : Fin (d + 1) → Shape) (ω : Config) :
      (if ω ∈ Auxiliary556.valid (Fin.cons B A) ∧ (0 : X) ∈ B then
        cycleWeight L (fun j => ((Fin.cons (α := fun _ => Shape) B A j : Shape) : Set X)) *
          (∑ v ∈ B, ∑ y ∈ A (Fin.last d), f (y - v)) else 0) ≤
      pathWeight L A * ∑' F : Shape, ∑ b ∈ F, ∑ c ∈ F, a A F b c ω := by
    split
    next hh =>
      obtain ⟨hv, he, hd⟩ := outside_of_cons B A ω hh.1 hh.2
      refine (weight_expand L B A f).trans (mul_le_mul_right (le_trans ?_
        (le_tsum (fun F : Shape => ∑ b ∈ F, ∑ c ∈ F, a A F b c ω) (pathUnion A))) _)
      refine (Finset.sum_le_sum fun b hb => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Auxiliary556.included A 0) (fun _ _ _ => zero_le))
      refine (Finset.sum_le_sum fun c hc => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Auxiliary556.included A (Fin.last d)) (fun _ _ _ => zero_le))
      simp [a, Auxiliary556.before, hv, hb, hc, g, hd, exteriorTest, external_unchanged B _ he hd]
    next _ => exact zero_le
  have hsw (F : Shape) (b c : X) (hc : c ∈ F) :=
    Auxiliary556.fixed hs hbij F b c hc d (g F b c) (hg F b c)
  let post (F : Shape) (b c : X) (ω : Config) :=
    if cluster ω b = (F : Set X) then
      ((pivotalDist ω b c).choose d : ℝ≥0∞) * g F b c (closeAt F ω) else 0
  have hpost F b c : Measurable (post F b c) :=
    Measurable.ite (measurableSet_cluster_eq b F)
      (((measurable_of_countable (fun n : ℕ => (n.choose d : ℝ≥0∞))).comp (Auxiliary107.pivotalDist_measurable b c)).mul
        ((hg F b c).comp (measurable_closeAt F))) measurable_const
  have hsum A F : Measurable (fun ω => ∑ b ∈ F, ∑ c ∈ F, a A F b c ω) :=
    Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun c _ => ha A F b c
  calc
    _ ≤ ∑' A : Fin (d + 1) → Shape, pathWeight L A *
        ∫⁻ ω, ∑' F : Shape, ∑ b ∈ F, ∑ c ∈ F, a A F b c ω ∂percolationMeasure L β :=
      tsum_le_tsum fun A => (lintegral_mono (hpoint A)).trans_eq
        (lintegral_const_mul _ (Measurable.tsum (hsum A)))
    _ = ENNReal.ofReal (switchingFactor L β ^ d) *
        ∫⁻ ω, ∑' F : Shape, ∑ b ∈ F, ∑ c ∈ F, post F b c ω ∂percolationMeasure L β := by
      have ht (A : Fin (d + 1) → Shape) :=
        lintegral_tsum (μ := percolationMeasure L β) (fun F => (hsum A F).aemeasurable)
      simp_rw [ht]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      rw [lintegral_tsum fun F => (Finset.measurable_fun_sum F fun b _ =>
        Finset.measurable_fun_sum F fun c _ => hpost F b c).aemeasurable,
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun F => ?_
      have hpre (A : Fin (d + 1) → Shape) :
          (∫⁻ ω, ∑ b ∈ F, ∑ c ∈ F, a A F b c ω ∂percolationMeasure L β) =
            ∑ b ∈ F, ∑ c ∈ F, ∫⁻ ω, a A F b c ω ∂percolationMeasure L β := by
        rw [lintegral_finsetSum _ (fun b _ => Finset.measurable_fun_sum F fun c _ => ha A F b c)]
        exact Finset.sum_congr rfl fun b _ => lintegral_finsetSum _ (fun c _ => ha A F b c)
      have hp' : (∫⁻ ω, ∑ b ∈ F, ∑ c ∈ F, post F b c ω ∂percolationMeasure L β) =
          ∑ b ∈ F, ∑ c ∈ F, ∫⁻ ω, post F b c ω ∂percolationMeasure L β := by
        rw [lintegral_finsetSum _ (fun b _ => Finset.measurable_fun_sum F fun c _ => hpost F b c)]
        exact Finset.sum_congr rfl fun b _ => lintegral_finsetSum _ (fun c _ => hpost F b c)
      simp_rw [hpre, hp']
      simp_rw [Finset.mul_sum]
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      exact Finset.sum_congr rfl fun c hc => hsw F b c hc
    _ ≤ _ := by
      apply mul_le_mul_right
      refine lintegral_mono fun ω => tsum_le_tsum fun F => ?_
      by_cases hF : Disjoint B F
      · by_cases hB : exteriorEvent B ω
        · simp [post, g, hF, hB, exteriorTest, external_unchanged B F hB hF]
        · simp only [hF, hB, and_false, ite_false]
          apply le_of_eq
          refine Finset.sum_eq_zero (fun b hb => Finset.sum_eq_zero fun c hc => ?_)
          by_cases he : cluster ω b = (F : Set X)
          · have hB' : ¬exteriorEvent B (closeAt F ω) := by
              intro H
              by_cases h0 : (0 : X) ∈ F
              · have := mem_cluster_self (closeAt F ω) (0 : X)
                rw [show cluster (closeAt F ω) 0 = (B : Set X) from H] at this
                exact Finset.disjoint_left.mp hF this h0
              have h1 : cluster ω 0 = cluster (closeAt F ω) 0 :=
                (Auxiliary530.cluster_closeAt_eq_of_disjoint (fun y hy hyF => h0 (by
                  have hy' : y ∈ cluster ω b := he.symm ▸ hyF
                  have hEq := (cluster_eq_of_mem hy).symm.trans (cluster_eq_of_mem hy')
                  exact (show (0 : X) ∈ (F : Set X) by rw [← he, ← hEq]; exact mem_cluster_self _ _)))).symm
              exact hB (h1.trans H)
            simp [post, g, hF, exteriorTest, hB', he]
          · simp [post, he]
      · simp [post, g, hF]
private theorem rotate_cast {p n : ℕ} (h : p = n) (j : Fin p) :
    finCongr h (finRotate p j) = finRotate n (finCongr h j) := by
  subst n
  rfl
private theorem density_cons (L : ℕ) {d : ℕ} (h : (d + 1) + 1 = 2 * m)
    (i : Fin (2 * m)) (hi : i.val = 2 * m - 1) (f : X → ℝ≥0∞) (ω : Config) :
    Auxiliary370.density L i f ω =
      ∑' B : Shape, ∑' A : Fin (d + 1) → Shape,
        if ω ∈ Auxiliary556.valid (Fin.cons B A) ∧ (0 : X) ∈ B then
          rootedWeight B * (cycleWeight L (fun j =>
            ((Fin.cons (α := fun _ => Shape) B A j : Shape) : Set X)) *
            ∑ v ∈ B, ∑ y ∈ A (Fin.last d), f (y - v)) else 0 := by
  let e : Fin ((d + 1) + 1) ≃ Fin (2 * m) := finCongr h
  let equiv : Shape × (Fin (d + 1) → Shape) ≃ Tuple m :=
    (Fin.consEquiv (fun _ : Fin ((d + 1) + 1) => Shape)).trans (Equiv.arrowCongr e (Equiv.refl _))
  have e0 : e 0 = 0 := Fin.ext rfl
  have ei : e ((Fin.last d).succ) = i := Fin.ext (by dsimp [e]; omega)
  unfold Auxiliary370.density
  rw [← equiv.tsum_eq, tsum_prod']
  refine tsum_congr fun B => tsum_congr fun A => ?_
  let U : Fin ((d + 1) + 1) → Shape := Fin.cons B A
  have hu (j : Fin ((d + 1) + 1)) : equiv (B, A) (e j) = U j := by
    simp [equiv, U]
  have hw : cycleWeight L (fun j => (equiv (B, A) j : Set X)) =
      cycleWeight L (fun j => (U j : Set X)) := by
    unfold cycleWeight
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    change mergeRate L _ (equiv (B, A) (finRotate (2 * m) (e j)) : Set X) = _
    have hr : finRotate (2 * m) (e j) = e (finRotate ((d + 1) + 1) j) :=
      (rotate_cast h j).symm
    dsimp only
    rw [hr, hu, hu]
  have he : ω ∈ occ (equiv (B, A)) ↔ ω ∈ Auxiliary556.valid U ∧ (0 : X) ∈ B := by
    have hfun : equiv (B, A) ∘ e = U := funext hu
    change ((∀ j, (equiv (B, A) j : Set X) ∈ clusters ω) ∧
      Function.Injective (equiv (B, A))) ∧ (0 : X) ∈ equiv (B, A) 0 ↔
        (Function.Injective U ∧ ∀ j, (U j : Set X) ∈ clusters ω) ∧ (0 : X) ∈ B
    have hinj : Function.Injective (equiv (B, A)) ↔ Function.Injective U := by
      rw [← hfun]
      refine ⟨fun H => H.comp e.injective, ?_⟩
      intro H j k hjk
      obtain ⟨j, rfl⟩ := e.surjective j
      obtain ⟨k, rfl⟩ := e.surjective k
      exact congrArg e (H hjk)
    have hf : (∀ (j : Fin (2 * m)), (equiv (B, A) j : Set X) ∈ clusters ω) ↔
        ∀ j, (U j : Set X) ∈ clusters ω := by
      simp_rw [← hu]
      exact ⟨fun H j => H _, fun H j => by obtain ⟨k, rfl⟩ := e.surjective j; exact H k⟩
    rw [hinj, hf, ← e0, hu, and_comm (a := Function.Injective U)]
    rfl
  rw [indicator_apply, he]
  split
  next hA =>
    unfold Auxiliary370.atom rootedWeight
    rw [hw, ← e0, hu, ← ei, hu, ite_eq_left hA.2, div_eq_mul_inv]
    simp only [U, Fin.cons_zero, Fin.cons_succ]
    ac_rfl
  next _ => rfl
end
end Auxiliary2991.StoppedTestedSpatialCycleCurvatureApproximation
end Z6
