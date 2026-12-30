module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
public import Z6.Defs.Sec7
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureFourierMarkTransportAux
public import Z6.Proofs.CycleGeneratorRootResidualBoundAux
import all Z6.Proofs.CycleGeneratorRootResidualBoundAux
import Z6.Proofs.TwoContactPolynomialReductionToOne
public import Z6.Proofs.CappedClosingCycleParityBoundAux
import all Z6.Proofs.CappedClosingCycleParityBoundAux
import Z6.Proofs.SequentialClusterExposureCoupling
import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Proofs.OddFirstCycleSmallRateBoundaryAux
import all Z6.Proofs.OddFirstCycleSmallRateBoundaryAux
import Z6.Proofs.IncreasingDistinctClusterComparison
import Z6.Proofs.PrescribedClustersProbabilityInVolume
import Z6.Foundations.ClusterConditioning
public import Z6.Proofs.GenuineParityIdentificationMass
import all Z6.Proofs.GenuineParityIdentificationMass
public import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux

/-! # Estimates for the four-mark reduction -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary1457

private theorem exposure_scale {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {root : Fin g.n}
    (law η) {a : Fin g.n → ℕ} (F : LabelledTest g a) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    exposureSum L β g root law η a (fun e A l v => c * F e A l v) =
      c * exposureSum L β g root law η a F := by
  unfold exposureSum
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_congr fun ω => ?_
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro A
  split_ifs
  · simp only [labelledWeight, div_eq_mul_inv, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro l
    apply tsum_congr
    intro v
    ac_rfl
  · simp

theorem exposure_cap {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {root : Fin g.n}
    (law η) {a : Fin g.n → ℕ} {F H : LabelledTest g a} {c : ℝ} (hc : 0 ≤ c)
    (hu : 0 ≤ exposureUnit L β g a)
    (hF : exposureSum L β g root law η a F < ⊤)
    (hH : ∀ e A l v, H e A l v ≤ ENNReal.ofReal c * F e A l v) :
    (exposureSum L β g root law η a H).toReal / exposureUnit L β g a ≤
      c * ((exposureSum L β g root law η a F).toReal / exposureUnit L β g a) := by
  have h := Auxiliary164.exposure_mono L β g root law η a H _ hH
  rw [exposure_scale law η F ENNReal.ofReal_ne_top] at h
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hu
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.ne) h

theorem cap_point {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {a : Fin g.n → ℕ}
    (F : LabelledTest g a) (j : Fin g.n) (c : ℝ) (e A l v) :
    (if normalizedVolume L β (A j) ≤ c then
      ENNReal.ofReal (normalizedVolume L β (A j)) * F e A l v else 0) ≤
        ENNReal.ofReal c * F e A l v := by
  split_ifs with h
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _
  · exact zero_le

theorem common_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {k : ℕ} (g : ContactGraph) (hg : g = ContactGraph.cycle k) (root : Fin g.n)
    (a : Fin g.n → ℕ) (R : (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (F : LabelledTest g a) (hF : ∀ e A l v, F e A l v ≤ 1) :
    exposureSum L β g root
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ R A)
      (fun ω _ _ => ω none) a F < ⊤ := by
  refine (Auxiliary164.exposure_mono L β g root _ _ a F _ hF).trans_lt ?_
  refine Auxiliary164.raw_finite hβ g root a (Auxiliary164.conn_of_hg g (.inl ⟨k, hg⟩)) _ _
    Finset.univ ?_
  intro _ _ h
  exact ⟨fun i _ => h.1 i, fun i hi => (hi (Finset.mem_univ i)).elim⟩

theorem cutoff_cap_point {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {a : Fin g.n → ℕ}
    (F : LabelledTest g a) (j : Fin g.n) (γ c : ℝ) (e A l v) :
    withCutoff L β g a γ (fun e A l v => if normalizedVolume L β (A j) ≤ c then
      ENNReal.ofReal (normalizedVolume L β (A j)) * F e A l v else 0) e A l v ≤
        ENNReal.ofReal c * withCutoff L β g a γ F e A l v := by
  unfold withCutoff
  rw [mul_left_comm (ENNReal.ofReal c)]
  exact mul_le_mul_right (cap_point F j c e A l v) _

abbrev Site := Fin 6 → ℤ
abbrev Shape := Set Site

private theorem collapse_volume {r : ℕ} [NeZero r] {i : Fin r} (hi : i ≠ 0)
    (a : Fin r → ℕ) (ha : ∑ j, a j = 3) (hmark : 0 < a i)
    (s : Fin r → ℝ≥0∞) (M : ℝ≥0∞) (hs : ∀ j, j ≠ 0 → s j ≤ M) :
    (∏ j, s j ^ a j) ≤ s 0 ^ a 0 * s i * M ^ (2 - a 0) := by
  let seed (j : Fin r) := (if j = 0 then a 0 else 0) + (if j = i then 1 else 0)
  have hseed (j : Fin r) : seed j ≤ a j := by
    by_cases h : j = 0
    · subst j
      simp [seed, hi.symm]
    · by_cases h' : j = i
      · subst j
        simpa [seed, hi] using (show 1 ≤ a i from hmark)
      · simp [seed, h, h']
  let b (j : Fin r) := a j - seed j
  have hab : ∀ j, a j = seed j + b j := fun j => (Nat.add_sub_of_le (hseed j)).symm
  have hseed_sum : ∑ j, seed j = a 0 + 1 := by simp [seed, Finset.sum_add_distrib]
  have hb_sum : ∑ j, b j = 2 - a 0 := by
    rw [show (∑ j, a j) = (∑ j, seed j) + ∑ j, b j by
      simpa only [Finset.sum_add_distrib] using Finset.sum_congr rfl (fun j _ => hab j),
      hseed_sum] at ha
    omega
  have hb0 : b 0 = 0 := by simp [b, seed, hi.symm]
  calc
    _ = ∏ j, s j ^ (seed j + b j) := Finset.prod_congr rfl fun j _ => by rw [← hab j]
    _ = (s 0 ^ a 0 * s i) * ∏ j, s j ^ b j := by
      simp only [pow_add, Finset.prod_mul_distrib, seed, pow_ite, pow_zero, pow_one,
        Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    _ ≤ (s 0 ^ a 0 * s i) * ∏ j, M ^ b j := by
      apply mul_le_mul_right
      apply Finset.prod_le_prod
      intro j _
      by_cases h : j = 0
      · simp [h, hb0]
      · exact pow_le_pow_left' (hs j h) _
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, hb_sum]

@[expose] noncomputable def largeVolume (L : ℕ) (β : ℝ≥0) (threshold : ℝ)
    (A : Shape) : ℝ≥0∞ :=
  if threshold < normalizedVolume L β A then ENNReal.ofReal (normalizedVolume L β A) else 0

theorem largeVolume_translate (L : ℕ) (β : ℝ≥0) (threshold : ℝ) (z : Site) (A : Shape) :
    largeVolume L β threshold ((· + z) '' A) = largeVolume L β threshold A := by
  have hV : normalizedVolume L β ((· + z) '' A) = normalizedVolume L β A := by
    simp only [normalizedVolume, (add_left_injective z).encard_image A]
  unfold largeVolume
  by_cases h : threshold < normalizedVolume L β A
  · rw [ite_eq_left (hV ▸ h), ite_eq_left h, hV]
  · rw [ite_eq_right (hV ▸ h), ite_eq_right h]

theorem cycle_rotated_mass {L : ℕ} {β : ℝ≥0} {k : ℕ} [NeZero (2*k)]
    (root j : Fin (2*k)) (a : Fin (2*k) → ℕ) (W : Shape → ℝ≥0∞)
    (hW : ∀ z A, W ((· + z) '' A) = W A) :
    exposureSum L β (ContactGraph.cycle k) root
      (fun ω A => (∀ i, (A i : Shape) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a (fun _ A _ _ => W (A j)) =
      Auxiliary1205.mass L β 0 (fun A =>
        Auxiliary1205.weight L id (finRotate (2*k)) (fun i => a (i+j)) A * W (A 0)) := by
  let r := 2*k
  let f (A : Fin r → Finset Site) := W (A j)
  have hshift (z A) : Auxiliary1205.weight L id (finRotate r) a (Auxiliary1102.translateTuple z A) *
      f (Auxiliary1102.translateTuple z A) = Auxiliary1205.weight L id (finRotate r) a A * f A := by
    simp only [f, Auxiliary1205.weight, Auxiliary1102.translateTuple_coe, Auxiliary45.mergeRate_shift,
      show ∀ i, (Auxiliary1102.translateTuple z A i).card = (A i).card from fun _ => Finset.card_map _]
    exact congrArg (_ * ·) (hW z (A j))
  refine (Auxiliary1205.exposure_eq L β id (finRotate r) a root f).trans
    ((Auxiliary1205.reroot L β root j _ hshift).trans ?_)
  let e := Equiv.addRight j
  unfold Auxiliary1205.mass
  conv_rhs => rw [← (e.symm.arrowCongr (Equiv.refl (Finset Site))).tsum_eq]
  refine tsum_congr fun A => ?_
  change _ = (percolationMeasure L β) (Auxiliary1205.occurs Finset.univ (A ∘ e)) *
    (Auxiliary1205.weight L id (finRotate r) (fun i => a (i+j)) (A ∘ e) * W (A (0+j))) *
      Auxiliary1205.share (A (0+j)) 0
  have hOcc : Auxiliary1205.occurs Finset.univ (A ∘ e) = Auxiliary1205.occurs Finset.univ A := by
    ext ω
    simp only [Auxiliary1205.occurs, Set.mem_ofPred_eq, Finset.mem_univ, forall_const, Finset.coe_univ, Set.injOn_univ]
    refine and_congr (e.surjective.forall (p := fun i => (A i : Shape) ∈ clusters ω)).symm ⟨fun h => ?_,
      fun h => h.comp e.injective⟩
    simpa [Function.comp_def] using h.comp e.symm.injective
  have hrot (i : Fin r) : e (finRotate r i) = finRotate r (e i) := by
    simp [e, finRotate_apply, add_right_comm]
  have hw : Auxiliary1205.weight L id (finRotate r) (fun i => a (i+j)) (A ∘ e) =
      Auxiliary1205.weight L id (finRotate r) a A := by
    unfold Auxiliary1205.weight
    simp only [id_eq, Function.comp_apply, hrot]
    exact congrArg₂ (· * ·) (Equiv.prod_comp e (fun i => mergeRate L (A i) (A (finRotate r i))))
      (Equiv.prod_comp e (fun i => ((A i).card : ℝ≥0∞) ^ a i))
  rw [hOcc, hw, zero_add]

theorem prod_weights {r : ℕ} {X : Fin r → Type} (w : (i : Fin r) → X i → ℝ≥0∞) :
    (∑' u : (i : Fin r) → X i, ∏ i, w i (u i)) = ∏ i, ∑' x, w i x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← (Fin.consEquiv X).tsum_eq, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih]
    exact ENNReal.tsum_mul_right

private theorem sum_edges {r : ℕ} (L : ℕ) (q : Fin r → Shape) :
    (∑' (u : (j : Fin r) → q j) (z : (j : Fin r) → q (finRotate r j)),
      ∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) = cycleWeight L q := by
  have h (u : (j : Fin r) → q j) := prod_weights
    (fun j (z : q (finRotate r j)) => ENNReal.ofReal (interaction L (z.val - (u j).val)))
  simp_rw [h]
  exact prod_weights (fun j (x : q j) =>
    ∑' z : q (finRotate r j), ENNReal.ofReal (interaction L (z.val - x.val)))

@[expose] noncomputable def collapsedVolume (L : ℕ) (β : ℝ≥0) (c : ℝ) (m : ℕ)
    (A H : Shape) : ℝ≥0∞ :=
  if c < normalizedVolume L β A then
    ENNReal.ofReal (normalizedVolume L β A ^ m * normalizedVolume L β H ^ (2 - m))
  else 0

@[expose] noncomputable def switchedCycleIntegral (L : ℕ) (β : ℝ≥0) {r : ℕ} [NeZero r]
    (i : Fin r) (c : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' q : {q : Fin r → Shape // (∀ j, q j ∈ clusters ω) ∧ Function.Injective q},
      let A := ⋃ j : {j : Fin r // j ≤ 0}, q.val j.val
      let H := ⋃ j : {j : Fin r // 0 < j}, q.val j.val
      if (0 : Site) ∈ A then
        (∑' (_ : q.val 0) (_ : q.val i) (u : (j : Fin r) → q.val j)
            (z : (j : Fin r) → q.val (finRotate r j)),
          (∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) *
            collapsedVolume L β c m A H) / (A.encard : ℝ≥0∞)
      else 0 ∂percolationMeasure L β

theorem raw_collapse {L r : ℕ} {β : ℝ≥0} [NeZero r]
    (a : Fin r → ℕ) (ha : ∑ j, a j = 3) (h0 : a 0 < 2)
    (i : Fin r) (hi : i ≠ 0) (hmark : 0 < a i)
    (hz : 0 < zetaReal L β) (c : ℝ) :
    Auxiliary1205.mass L β 0 (fun A => Auxiliary1205.weight L id (finRotate r) a A * largeVolume L β c (A 0)) /
      ENNReal.ofReal (zetaReal L β) ≤ switchedCycleIntegral L β i c (a 0) := by
  let S := ENNReal.ofReal (zetaReal L β)
  have hS : S ≠ 0 := (ENNReal.ofReal_pos.mpr hz).ne'
  let F (A : Fin r → Finset Site) := Auxiliary1205.weight L id (finRotate r) a A * largeVolume L β c (A 0) *
    Auxiliary1205.share (A 0) 0
  have hmass : Auxiliary1205.mass L β 0 (fun A =>
      Auxiliary1205.weight L id (finRotate r) a A * largeVolume L β c (A 0)) =
      ∫⁻ ω, ∑' A, (Auxiliary1205.occurs Finset.univ A).indicator (fun _ => F A) ω
        ∂percolationMeasure L β := by
    rw [lintegral_tsum fun A => (measurable_const.indicator (Auxiliary1205.meas_occurs _ A)).aemeasurable]
    exact tsum_congr fun A => by
      rw [lintegral_indicator_const (Auxiliary1205.meas_occurs _ A)]; dsimp only [F]; ac_rfl
  rw [hmass]
  apply (ENNReal.div_le_iff hS ENNReal.ofReal_ne_top).2
  unfold switchedCycleIntegral
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  simp only [← ENNReal.tsum_mul_right]
  let Q := {q : Fin r → Shape | (∀ j, q j ∈ clusters ω) ∧ Function.Injective q}
  let f (q : Fin r → Shape) :=
    let A := ⋃ j : {j : Fin r // j ≤ 0}, q j.val
    let H := ⋃ j : {j : Fin r // 0 < j}, q j.val
    (if (0 : Site) ∈ A then
      (∑' (_ : q 0) (_ : q i) (u : (j : Fin r) → q j)
          (z : (j : Fin r) → q (finRotate r j)),
        (∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) *
          collapsedVolume L β c (a 0) A H) / (A.encard : ℝ≥0∞)
    else 0) * S
  change _ ≤ ∑' q : Q, f q
  rw [tsum_subtype Q f]
  let ι (A : Fin r → Finset Site) (j : Fin r) : Shape := A j
  have hι : Function.Injective ι := fun A B h => funext fun j =>
    Finset.coe_injective (congrFun h j)
  refine CompleteLattice.summable.tsum_le_tsum_of_inj ι hι (fun _ _ => zero_le) ?_
    CompleteLattice.summable
  intro A
  by_cases hq : ω ∈ Auxiliary1205.occurs Finset.univ A
  · let q := ι A
    have hQ : q ∈ Q := by
      simpa only [Auxiliary1205.occurs, Set.mem_ofPred_eq, Finset.mem_univ, forall_const, Finset.coe_univ,
        Set.injOn_univ, Q, q, ι, Function.Injective, Finset.coe_inj] using hq
    rw [Set.indicator_of_mem hq]
    change F A ≤ Q.indicator f q
    have hA : (⋃ j : {j : Fin r // j ≤ 0}, q j.val) = q 0 := by
      ext v
      simp
    let H := ⋃ j : {j : Fin r // 0 < j}, q j.val
    have hH : H.Finite := Set.finite_iUnion fun j => (A j).finite_toSet
    have hsub (j : Fin r) (hj : j ≠ 0) : q j ⊆ H :=
      Set.subset_iUnion (fun i : {j : Fin r // 0 < j} => q i) ⟨j, Fin.pos_iff_ne_zero.mpr hj⟩
    rw [Set.indicator_of_mem (show q ∈ Q from hQ)]
    simp only [f, hA]
    by_cases hpos : (0 : Site) ∈ q 0
    · have hpos' : (0 : Site) ∈ A 0 := hpos
      simp only [F, Auxiliary1205.share, hpos, hpos', ite_true, ENNReal.tsum_mul_right, sum_edges,
        ENNReal.tsum_set_const, div_eq_mul_inv]
      change Auxiliary1205.weight L id (finRotate r) a A * largeVolume L β c (q 0) * ((A 0).card : ℝ≥0∞)⁻¹ ≤
        (q 0).encard * ((q i).encard : ℝ≥0∞) * cycleWeight L q *
          collapsedVolume L β c (a 0) (q 0) H * ((q 0).encard : ℝ≥0∞)⁻¹ * S
      have hcard (j) : ((q j).encard : ℝ≥0∞) = (A j).card := by
        simp [q, ι, Set.encard_coe_eq_coe_finsetCard]
      have hw : Auxiliary1205.weight L id (finRotate r) a A =
          cycleWeight L q * ∏ k, ((q k).encard : ℝ≥0∞) ^ a k := by
        simp only [Auxiliary1205.weight, hcard]
        rfl
      rw [hw, ← hcard 0]
      have he (Q : Shape) (hf : Q.Finite) :
          ENNReal.ofReal (normalizedVolume L β Q) * S = (Q.encard : ℝ≥0∞) := by
        rw [normalizedVolume, ENNReal.ofReal_div_of_pos hz,
          ENNReal.ofReal_toReal (by simp [hf.encard_eq_coe_toFinset_card]),
          ENNReal.div_mul_cancel hS ENNReal.ofReal_ne_top]
      have hZ (Q : Shape) : 0 ≤ normalizedVolume L β Q :=
        div_nonneg ENNReal.toReal_nonneg hz.le
      have hV := collapse_volume hi a ha hmark (fun j => ((q j).encard : ℝ≥0∞)) (H.encard : ℝ≥0∞)
        (fun j hj => ENat.toENNReal_le.mpr (Set.encard_le_encard (hsub j hj)))
      unfold largeVolume collapsedVolume
      split_ifs
      · calc
          _ ≤ (cycleWeight L q * (((q 0).encard : ℝ≥0∞) ^ a 0 * (q i).encard * (H.encard : ℝ≥0∞) ^ (2 - a 0))) *
              ENNReal.ofReal (normalizedVolume L β (q 0)) * ((q 0).encard : ℝ≥0∞)⁻¹ := by
            gcongr
          _ = _ := ?_
        rw [ENNReal.ofReal_mul (pow_nonneg (hZ _) _), ENNReal.ofReal_pow (hZ _),
          ENNReal.ofReal_pow (hZ _), ← he (q 0) (A 0).finite_toSet, ← he H hH]
        rcases (by omega : a 0 = 0 ∨ a 0 = 1) with hm | hm
        all_goals simp only [hm, Nat.sub_zero, Nat.reduceSub, pow_zero, pow_one, pow_two, one_mul]
        all_goals ac_rfl
      · simp
    · have hpos' : (0 : Site) ∉ A 0 := hpos
      simp [F, hpos, hpos', Auxiliary1205.share]
  · rw [Set.indicator_of_notMem hq]
    exact zero_le

@[expose] noncomputable def tailTest (L : ℕ) (β : ℝ≥0) (r : ℕ) (c : ℝ) (m : ℕ)
    (ω : Bond → Bool) (A H : Shape) (y y' v : Site) : ℝ≥0∞ :=
  if c < normalizedVolume L β A then
    ENNReal.ofReal ((1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) /
      clockScale L β) ^ (r - 2) * normalizedVolume L β A ^ m * normalizedVolume L β H ^ (2 - m))
  else 0

theorem switch_polynomial {L r : ℕ} {β : ℝ≥0} [NeZero r] (hr : 2 ≤ r)
    (i : Fin r) (hi : i ≠ 0) (hn : 0 < clockScale L β) (hz : 0 < zetaReal L β)
    (c : ℝ) (m : ℕ) (ω : Bond → Bool) (A H : Shape) (y y' v : Site) :
    ENNReal.ofReal (clockScale L β ^ (r - 2))⁻¹ *
      (((pivotalBonds ω y y' ∩ pivotalBonds ω y v).ncard).choose (i.val - 1) : ℝ≥0∞) *
      (((pivotalBonds ω y' y ∩ pivotalBonds ω y' v).ncard).choose (r - i.val - 1) : ℝ≥0∞) *
      collapsedVolume L β c m A H ≤ tailTest L β r c m ω A H y y' v := by
  unfold collapsedVolume tailTest
  split_ifs
  · have hZ (Q : Shape) : 0 ≤ normalizedVolume L β Q :=
      div_nonneg ENNReal.toReal_nonneg hz.le
    let q := (1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) /
      clockScale L β) ^ (r - 2)
    let u := normalizedVolume L β A ^ m
    let v' := normalizedVolume L β H ^ (2 - m)
    have hq : 0 ≤ q := by unfold q; positivity
    have hu : 0 ≤ u := pow_nonneg (hZ _) _
    have hv : 0 ≤ v' := pow_nonneg (hZ _) _
    change _ * ENNReal.ofReal (u * v') ≤ ENNReal.ofReal (q * u * v')
    rw [ENNReal.ofReal_mul hu, ENNReal.ofReal_mul (mul_nonneg hq hu), ENNReal.ofReal_mul hq,
      mul_assoc (ENNReal.ofReal q)]
    exact mul_le_mul_left (Auxiliary366.count_choose_bound hr i hi ω y y' v _ hn) _
  · simp

theorem normalized_comparison {x y : ℝ≥0∞} {U lam : ℝ} (hl : 0 < lam)
    (hy : y < ⊤) (h : x / ENNReal.ofReal U ≤ (ENNReal.ofReal lam)⁻¹ * y) :
    x.toReal / max U 0 ≤ lam⁻¹ * y.toReal := by
  have hfinite : (ENNReal.ofReal lam)⁻¹ * y ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hl).ne') hy.ne
  simpa only [ENNReal.toReal_div, ENNReal.toReal_ofReal', ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hl.le] using ENNReal.toReal_mono hfinite h

private theorem pair_polynomial {L : ℕ} {β : ℝ≥0} {r m : ℕ}
    (hr : 2 ≤ r) (hm : m ≤ 2) (hz : 0 < zetaReal L β) (hn : 0 ≤ clockScale L β)
    (ω : Bond → Bool) (A H : Shape) (y v : Site) :
    ENNReal.ofReal ((normalizedVolume L β A ^ m * normalizedVolume L β H ^ (2 - m)) *
      (1 + ((pivotalDist ω y v : ℝ) / clockScale L β)) ^ (r - 2)) ≤
    Auxiliary366.markSize (Auxiliary366.marks L β (clockScale L β) ω A H y v) ^ r := by
  let p := Auxiliary366.marks L β (clockScale L β) ω A H y v
  let D := Auxiliary366.markSize p
  have hvol (U : Shape) : ENNReal.ofReal (normalizedVolume L β U) ≤
      (U.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) := by
    rw [normalizedVolume, ENNReal.ofReal_div_of_pos hz]
    exact ENNReal.div_le_div_right ENNReal.ofReal_toReal_le _
  have hn' : 0 ≤ (pivotalDist ω y v : ℝ) / clockScale L β := div_nonneg (by positivity) hn
  have hD₁ : p.1 ≤ D := by unfold D Auxiliary366.markSize; exact le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hD₂ : p.2.1 ≤ D := by unfold D Auxiliary366.markSize; exact le_add_self.trans (le_self_add.trans le_self_add)
  have hD₃ : 1 + p.2.2.2 0 ≤ D := by
    unfold D Auxiliary366.markSize
    rw [Fin.sum_univ_one]
    gcongr
    exact le_self_add.trans (le_self_add.trans le_self_add)
  have hA : 0 ≤ normalizedVolume L β A := div_nonneg ENNReal.toReal_nonneg hz.le
  have hH : 0 ≤ normalizedVolume L β H := div_nonneg ENNReal.toReal_nonneg hz.le
  have he : m + (2 - m) + (r - 2) = r := by omega
  conv_rhs => rw [← he, pow_add, pow_add]
  rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hA _) (pow_nonneg hH _)),
    ENNReal.ofReal_mul (pow_nonneg hA _), ENNReal.ofReal_pow hA, ENNReal.ofReal_pow hH,
    ENNReal.ofReal_pow (by positivity : 0 ≤ 1 + (pivotalDist ω y v : ℝ) / clockScale L β),
    ENNReal.ofReal_add zero_le_one hn', ENNReal.ofReal_one]
  exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' ((hvol A).trans hD₁) _)
    (pow_le_pow_left' ((hvol H).trans hD₂) _)) (pow_le_pow_left' hD₃ _)

theorem tail_reduction {L r m : ℕ} {β : ℝ≥0} (hr : 2 ≤ r) (hm : m ≤ 2)
    (hζ : 0 < zetaReal L β) (hn : 0 ≤ clockScale L β)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (c : ℝ) (hc₀ : 0 ≤ c) {X : ℝ≥0∞}
    (hX : (∫⁻ p in {p | ENNReal.ofReal c < Auxiliary366.markSize p},
      Auxiliary366.markSize p ^ r * p.2.2.1 ∂Auxiliary366.marksLaw L β (clockScale L β)) ≤ X)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Auxiliary366.contactBracket L β (tailTest L β r c m) ≤ (2 : ℝ≥0∞) ^ (r - 2) * 2 * X := by
  let M := Auxiliary366.marks L β (clockScale L β)
  let K : ℝ≥0∞ := 2 ^ (r - 2)
  let f (ω : Bond → Bool) (A H : Shape) (y v : Site) :=
    if ENNReal.ofReal c < Auxiliary366.markSize (M ω A H y v) then Auxiliary366.markSize (M ω A H y v) ^ r else 0
  have hvol (U : Shape) : ENNReal.ofReal (normalizedVolume L β U) ≤
      (U.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) := by
    rw [normalizedVolume, ENNReal.ofReal_div_of_pos hζ]
    exact ENNReal.div_le_div_right ENNReal.ofReal_toReal_le _
  have hpt (ω A H y y' v) : tailTest L β r c m ω A H y y' v ≤
      K * (f ω A H y v + f ω A H y' v) := by
    unfold tailTest
    split_ifs with hc
    · let V := normalizedVolume L β A ^ m * normalizedVolume L β H ^ (2 - m)
      have hleft (u : Site) : ENNReal.ofReal c < Auxiliary366.markSize (M ω A H u v) := by
        have hh : (M ω A H u v).1 ≤ Auxiliary366.markSize (M ω A H u v) := by
          unfold Auxiliary366.markSize
          exact le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hc₀ hc)).mpr hc
          |>.trans_le ((hvol A).trans hh)
      have h := Auxiliary532.ofReal_poly_le (P := V) (D := ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ))
        (D₁ := (pivotalDist ω y v : ℝ)) (D₂ := (pivotalDist ω y' v : ℝ)) (r - 2) hn
        (by push_cast; exact le_rfl) (by positivity) (by positivity) (by positivity)
      have he : ENNReal.ofReal ((1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) /
          clockScale L β) ^ (r - 2) * normalizedVolume L β A ^ m *
          normalizedVolume L β H ^ (2 - m)) =
          ENNReal.ofReal (V * (1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) /
          clockScale L β) ^ (r - 2)) := by congr 1; unfold V; ring
      rw [he]
      refine h.trans (mul_le_mul_right (add_le_add ?_ ?_) K)
      · simpa only [f, ite_eq_left (hleft y), M] using pair_polynomial hr hm hζ hn ω A H y v
      · simpa only [f, ite_eq_left (hleft y'), M] using pair_polynomial hr hm hζ hn ω A H y' v
    · exact zero_le
  refine (Auxiliary366.contact_reduce hG hχ K (by unfold K; finiteness) _ f hpt).trans ?_
  apply mul_le_mul_right
  refine le_trans (le_of_eq ?_) (Auxiliary366.marks_tail hβ (clockScale L β) r (ENNReal.ofReal c) 1 X
    (by simpa only [mul_one] using hX))
  congr 1
  funext ω A H y v
  unfold f Auxiliary366.tailTest
  change (M ω A H y v).2.2.1 * _ = _
  split_ifs <;> simp [mul_comm, M]

theorem quotient_shape_raw {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {v : ℕ}
    (q : Fin g.n → Fin v) (hq : Function.Surjective q) (root : Fin g.n) (a : Fin g.n → ℕ)
    (f : (Fin g.n → Finset Site) → ℝ≥0∞) (f' : (Fin v → Finset Site) → ℝ≥0∞)
    (hff : ∀ A', f (A' ∘ q) = f' A') :
    exposureSum L β g root (fun ω A => (∀ i, (A i : Shape) ∈ clusters (ω none)) ∧
      ∀ i j, A i = A j ↔ q i = q j) (fun ω _ _ => ω none) a (fun _ A _ _ => f A) =
    exposureSum L β (Auxiliary167.quotGraph g q) (q root)
      (fun ω A => (∀ i, (A i : Shape) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) (Auxiliary167.marks g q a) (fun _ A _ _ => f' A) := by
  rw [Auxiliary167.exposure_formula L β g root a (fun A => ∀ i j, A i = A j ↔ q i = q j) f,
    Auxiliary167.exposure_formula L β (Auxiliary167.quotGraph g q) (q root) (Auxiliary167.marks g q a) Function.Injective f']
  let J := Auxiliary167.Tm L β g a root (fun A => ∀ i j, A i = A j ↔ q i = q j) f
  change (∑' A, J A) = _
  have hinj : Function.Injective (fun A' : Fin v → Finset Site => A' ∘ q) := by
    intro A B h
    funext b
    obtain ⟨i, rfl⟩ := hq b
    exact congrFun h i
  have hsupp : Function.support J ⊆ Set.range (fun A' : Fin v → Finset Site => A' ∘ q) := by
    intro A hA
    have hc : (∀ i j, A i = A j ↔ q i = q j) := by
      by_contra hn
      exact hA (by simp [J, Auxiliary167.Tm, hn])
    refine ⟨fun b => A (Classical.choose (hq b)), funext fun i => ?_⟩
    exact (hc _ _).2 (Classical.choose_spec (hq (q i)))
  refine ((Function.Injective.tsum_eq hinj (f := J) hsupp).symm).trans (tsum_congr fun A' => ?_)
  have hi : (∀ i j, (A' ∘ q) i = (A' ∘ q) j ↔ q i = q j) ↔ Function.Injective A' := by
    refine ⟨?_, fun h i j => ⟨fun e => h e, congrArg A'⟩⟩
    intro h x y he
    obtain ⟨i, rfl⟩ := hq x
    obtain ⟨j, rfl⟩ := hq y
    exact (h i j).1 he
  have hprod : (∏ i, (((A' ∘ q) i).card : ℝ≥0∞) ^ a i) =
      ∏ b, ((A' b).card : ℝ≥0∞) ^ Auxiliary167.marks g q a b := by
    rw [← Finset.prod_fiberwise Finset.univ q (fun i => (((A' ∘ q) i).card : ℝ≥0∞) ^ a i)]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Auxiliary167.marks, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i hi => by rw [Function.comp_apply, (Finset.mem_filter.1 hi).2]
  have hset : {ω : Bond → Bool | ∀ i, ((A' ∘ q) i : Shape) ∈ clusters ω} =
      {ω : Bond → Bool | ∀ i, (A' i : Shape) ∈ clusters ω} := by
    ext ω
    exact (hq.forall (p := fun b => (A' b : Shape) ∈ clusters ω)).symm
  simp only [J, Auxiliary167.Tm, hff, hi, hprod, hset]
  split_ifs <;> first | rfl | tauto

theorem quotient_cutoff {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {v : ℕ}
    (q : Fin g.n → Fin v) (hq : Function.Surjective q) (γ : ℝ) (A' : Fin v → Finset Site) :
    cutoffWeight L β g γ (A' ∘ q) = cutoffWeight L β (Auxiliary167.quotGraph g q) γ A' := by
  exact Auxiliary167.prod_cutoff q hq
    (fun b => if flowLambda L β ^ γ ≤ normalizedVolume L β (A' b) then 1 else 0)
    (fun _ => by split <;> simp)

-- Keep the exceptional shape fixed during the leaf sums.
theorem capped_genuine_row {L v s : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (u w : Fin s → Fin v) (root t : Fin v) (a : Fin v → ℕ)
    (hloop : ∀ e, u e ≠ w e)
    (hconn : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ e, (u e = a ∧ w e = b) ∨ (u e = b ∧ w e = a)) i j)
    {d R M : ℝ≥0∞} (hd : d ≠ 0) (hdf : d ≠ ⊤)
    (cap : Auxiliary1205.Tup v → Prop) (V : Finset Site → ℝ≥0∞)
    (hinv : ∀ z A, cap (Auxiliary1102.translateTuple z A) ↔ cap A)
    (hV : ∀ z A, V (A.image (· + z)) = V A)
    (hc : ∀ A, cap A →
      (∀ i, d ≤ (A i).card ∧ (A i).card * susceptibility L β ≤ R * d) ∧
      (∀ e, mergeRate L (A (u e)) (A (w e)) ≤ R) ∧
      (∏ i, ((A i).card : ℝ≥0∞) ^ a i) ≤ M) :
    Auxiliary1205.mass L β root (fun B => if cap B then Auxiliary1205.weight L u w a B * V (B t) else 0) ≤
      (M * R ^ s) * ∑' A : Finset Site, Auxiliary93.rootProb L β A * Auxiliary1205.share A 0 * V A := by
  let f (B : Auxiliary1205.Tup v) := if cap B then Auxiliary1205.weight L u w a B * V (B t) else 0
  have ht (z B) : f (Auxiliary1102.translateTuple z B) = f B := by
    unfold f Auxiliary1205.weight
    simp only [hinv, Auxiliary1102.translateTuple_coe, Auxiliary45.mergeRate_shift,
      show ∀ i, (Auxiliary1102.translateTuple z B i).card = (B i).card from fun _ => Finset.card_map _]
    change (if cap B then _ * V ((B t).map (Equiv.addRight z).toEmbedding) else 0) = _
    rw [Finset.map_eq_image]
    change (if cap B then _ * V ((B t).image (· + z)) else 0) = _
    rw [hV]
  change Auxiliary1205.mass L β root f ≤ _
  rw [Auxiliary1205.reroot L β root t f ht, ← ENNReal.tsum_mul_left]
  let G (B : Auxiliary1205.Tup v) := percolationMeasure L β (Auxiliary1205.occurs Finset.univ B) *
    f B * Auxiliary1205.share (B t) 0
  have hfiber : Auxiliary1205.mass L β t f =
      ∑' A : Finset Site, Auxiliary1205.fiber G {t} (fun _ => A) := by
    simpa [Auxiliary1205.fiber, Auxiliary1205.mass, G, eq_comm] using
      (Auxiliary1205.fiber_insert G (∅ : Finset (Fin v)) (fun _ => ∅) (j := t) (by simp))
  rw [hfiber]
  apply tsum_le_tsum
  intro A
  let K := M * Auxiliary1205.share A 0 * V A
  have H (B : Auxiliary1205.Tup v) : G B ≠ 0 → cap B := by
    intro h
    by_contra hc'
    exact h (by simp [G, f, hc'])
  let G' (B : Auxiliary1205.Tup v) := if B t = A then G B else 0
  have hfg : Auxiliary1205.fiber G {t} (fun _ => A) = Auxiliary1205.fiber G' {t} (fun _ => A) := by
    unfold Auxiliary1205.fiber G'
    simp only [Finset.mem_singleton, forall_eq]
    exact tsum_congr fun B => by split_ifs <;> rfl
  dsimp only
  rw [hfg]
  refine (Auxiliary1205.fiber_bound (β := β) (R := R) hL hconn hd hdf G' K (fun B hb => ?_)
    {t} (Finset.singleton_nonempty _) (fun _ => A)).trans ?_
  · have hB : B t = A ∧ G B ≠ 0 := by simpa [G'] using hb
    obtain ⟨hv, he, hm⟩ := hc B (H B hB.2)
    refine ⟨hv, he, ?_⟩
    simp only [G', hB.1, ite_true, G, f, H B hB.2, Auxiliary1205.weight]
    calc
      _ ≤ (percolationMeasure L β) (Auxiliary1205.occurs Finset.univ B) *
          (((∏ e, mergeRate L (B (u e)) (B (w e))) * M) * V A) * Auxiliary1205.share A 0 := by
        gcongr
      _ = _ := by unfold K; ac_rfl
  · have hprice (e : Fin s) : Auxiliary1205.price L u w R {t} (fun _ => A) e = R := by
      unfold Auxiliary1205.price
      apply ite_eq_right
      simpa only [Finset.mem_singleton] using fun h : u e = t ∧ w e = t => hloop e (h.1.trans h.2.symm)
    simp only [hprice, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hocc : percolationMeasure L β (Auxiliary1205.occurs {t} (fun _ => A)) = Auxiliary93.shapeProb L β ∅ A := by
      unfold Auxiliary93.shapeProb
      congr 1
      ext ω
      have hclose : closeAt ∅ ω = ω := by funext e; simp [closeAt]
      simp [Auxiliary1205.occurs, Set.injOn_singleton, clustersOff, hclose, clusters, eq_comm]
    rw [hocc, Auxiliary93.rootProb, Auxiliary93.rootProb_eq]
    by_cases h₀ : (0 : Site) ∈ A
    · simp only [h₀, ite_true, K]
      exact le_of_eq (by ac_rfl)
    · simp [K, Auxiliary1205.share, h₀]

theorem volume_share_tail {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hζ : 0 < zetaReal L β) (n : ℕ) {c : ℝ} (hc : 1 ≤ c) {B : ℝ≥0∞}
    (hB : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) ≤ B) :
    (∑' A : Finset Site, Auxiliary93.rootProb L β A * Auxiliary1205.share A 0 *
      (if c < normalizedVolume L β A then (1 : ℝ≥0∞) else 0)) ≤
      ENNReal.ofReal ((c ^ n * zetaReal L β ^ 2)⁻¹) * susceptibility L β * B := by
  let T := ENNReal.ofReal ((c ^ n * zetaReal L β ^ 2)⁻¹)
  let F (A : Shape) := ENNReal.ofReal (normalizedVolume L β A) ^ n
  have hpoint (A : Finset Site) :
      Auxiliary1205.share A 0 * (if c < normalizedVolume L β A then (1 : ℝ≥0∞) else 0) ≤
        T * (A.card : ℝ≥0∞) * F A := by
    unfold Auxiliary1205.share
    split_ifs with h0 hcA
    · rw [mul_one]
      have hcard : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
      have hc0 := zero_lt_one.trans_le hc
      have hV : zetaReal L β ≤ (A.card : ℝ) := by
        have hh := hc.trans hcA.le
        rwa [Auxiliary1205.normalized_finset, le_div_iff₀ hζ, one_mul] at hh
      have hm : c ^ n ≤ normalizedVolume L β A ^ n := pow_le_pow_left₀ hc0.le hcA.le _
      have hreal : (A.card : ℝ)⁻¹ ≤ ((c ^ n * zetaReal L β ^ 2)⁻¹) *
          (A.card : ℝ) * normalizedVolume L β A ^ n := by
        rw [inv_eq_one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_le_div_iff₀ hcard (by positivity)]
        rw [one_mul]
        exact (mul_le_mul hm (pow_le_pow_left₀ hζ.le hV _) (sq_nonneg _) (pow_nonneg (div_nonneg ENNReal.toReal_nonneg hζ.le) _)).trans_eq
          (by ring)
      have h := ENNReal.ofReal_le_ofReal hreal
      simpa only [ENNReal.ofReal_inv_of_pos hcard, ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (show 0 ≤ (c ^ n * zetaReal L β ^ 2)⁻¹ * (A.card : ℝ) by positivity),
        ENNReal.ofReal_mul (show 0 ≤ (c ^ n * zetaReal L β ^ 2)⁻¹ by positivity),
        ENNReal.ofReal_pow (show 0 ≤ normalizedVolume L β A from
          div_nonneg ENNReal.toReal_nonneg hζ.le), T, F] using h
    all_goals simp
  have hsum : ∑' A : Finset Site, Auxiliary93.rootProb L β A * (A.card : ℝ≥0∞) * F A ≤
      susceptibility L β * B := by
    change (∑' A : Finset Site, Auxiliary93.rootedMass L β A * F A) ≤ _
    rw [← Auxiliary93.root_mass_lintegral hβ F]
    have hn := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    exact (ENNReal.div_le_iff hn (susceptibility_lt_top hβ).ne).mp hB |>.trans_eq (mul_comm _ _)
  calc
    _ ≤ ∑' A : Finset Site, Auxiliary93.rootProb L β A * (T * A.card * F A) := by
      refine tsum_le_tsum fun A => ?_
      rw [mul_assoc]
      exact mul_le_mul_right (hpoint A) _
    _ = T * ∑' A : Finset Site, Auxiliary93.rootProb L β A * A.card * F A := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun A => by ac_rfl
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right hsum _

end Auxiliary1457
end Z6
