module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Foundations.CovarianceSign
import Z6.Foundations.Brackets
import Z6.Foundations.TwoPoint
import Z6.Foundations.FlowVariables
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.Generator
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.TripleContactPairMoments

/-!
# Shape tests for the odd-first path law

Expand the law over finite cluster tuples, transport the root, and compare the marks on the
truncated event.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary1027
noncomputable section

open Auxiliary164
abbrev X := Fin 6 → ℤ
abbrev Shapes (g : ContactGraph) := Fin g.n → Finset X
abbrev Test (g : ContactGraph) := Shapes g → ℝ≥0∞
variable {g : ContactGraph} {L : ℕ} {β : ℝ≥0} {γ : ℝ}

abbrev J (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph) (r : Fin g.n)
    (a : Fin g.n → ℕ) (f : Test g) : ℝ :=
  exposureJo L β g r a (withCutoff L β g a γ fun _ A _ _ => f A)

private def prob (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (A : Shapes g) : ℝ≥0∞ :=
  (Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β) {ω | joLaw g ω A}

private theorem measurable_law (g : ContactGraph) (A : Shapes g) :
    MeasurableSet {ω | joLaw g ω A} := by
  simp only [joLaw, Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter (MeasurableSet.const _) ?_)
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    change MeasurableSet {ω : Option (Fin g.n) → Bond → Bool | ∃ x, cluster (ω none) x = (A i : Set X)}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x =>
      (measurableSet_cluster_eq x (A i)).preimage (measurable_pi_apply none)
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    change MeasurableSet {ω : Option (Fin g.n) → Bond → Bool | ∃ x, x ∉ g.oddUnion A ∧
      (A i : Set X) = cluster (closeAt (g.oddUnion A) (ω (some i))) x}
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun x => ?_
    rw [Set.ofPred_and]
    refine MeasurableSet.inter (MeasurableSet.const _) ?_
    simp_rw [@eq_comm _ (A i : Set X)]
    exact (measurableSet_cluster_eq x (A i)).preimage
      ((measurable_closeAt _).comp (measurable_pi_apply _))

private def share (A : Finset X) (x : X) : ℝ≥0∞ :=
  if x ∈ A then (A.card : ℝ≥0∞)⁻¹ else 0

private def base (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph) (A : Shapes g) : ℝ≥0∞ :=
  prob L β g A * (∏ e, mergeRate L (A (g.ends e).1) (A (g.ends e).2)) * cutoffWeight L β g γ A

private def marks (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ) (A : Shapes g) : ℝ :=
  ∏ i, normalizedVolume L β (A i) ^ a i

private def row (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (f : Test g) (A : Shapes g) : ℝ≥0∞ :=
  base L β γ g A * ENNReal.ofReal (marks L β g a A) * f A

private def mass (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph) (r : Fin g.n)
    (a : Fin g.n → ℕ) (f : Test g) : ℝ≥0∞ :=
  ∑' A, row L β γ g a f A * share (A r) 0

theorem scales (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < flowG L β ∧ flowG L β ≤ 1 := by
  have h := attachment_normalization_of_inputs.{0}
    (fun _ _ _ J hJ f _ ht => merger_generator_deriv J hJ f ht)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL hb
  have hs := Auxiliary2967.flow_bounds hL hb h.2.2.2.1
  exact ⟨hs.1, hs.2.1⟩

private theorem zpos (hb : (β : ℝ≥0∞) < criticalIntensity L) : 0 < zetaReal L β :=
  zero_lt_one.trans_le (one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal]))

private theorem card_formula (hz : 0 < zetaReal L β) (a : Fin g.n → ℕ) (A : Shapes g) :
    (∏ i, ((A i).card : ℝ≥0∞) ^ a i) =
      ENNReal.ofReal (zetaReal L β ^ (∑ i, a i)) * ENNReal.ofReal (marks L β g a A) := by
  rw [← ENNReal.ofReal_mul (by positivity), marks, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  have he (i : Fin g.n) : zetaReal L β * normalizedVolume L β (A i) = (A i).card := by
    simp [normalizedVolume, mul_div_cancel₀ _ hz.ne']
  simp_rw [← mul_pow, he]
  rw [ENNReal.ofReal_prod_of_nonneg (by intros; positivity)]
  simp [ENNReal.ofReal_pow]

private theorem raw_eq (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (γ : ℝ) (r : Fin g.n) (a : Fin g.n → ℕ) (f : Test g) :
    exposureSum L β g r (joLaw g) (joEta g) a (withCutoff L β g a γ fun _ A _ _ => f A) =
      ENNReal.ofReal (zetaReal L β ^ (∑ i, a i)) * mass L β γ g r a f := by
  let k (A : Shapes g) := (∏ e, mergeRate L (A (g.ends e).1) (A (g.ends e).2)) *
    (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * (cutoffWeight L β g γ A * f A) * share (A r) 0
  have he (ω : Option (Fin g.n) → Bond → Bool) (A : Shapes g) :
      (if joLaw g ω A ∧ (0 : X) ∈ A r then
        labelledWeight L g a (withCutoff L β g a γ fun _ B _ _ => f B) (joEta g ω A) A /
          ((A r).card : ℝ≥0∞) else 0) = {ω | joLaw g ω A}.indicator (fun _ => k A) ω := by
    unfold withCutoff
    rw [label_identity L g a _ _ (fun B => cutoffWeight L β g γ B * f B)]
    by_cases h : joLaw g ω A <;> by_cases h' : (0 : X) ∈ A r <;>
      simp [h, h', Set.indicator, k, share, div_eq_mul_inv]
  unfold exposureSum mass
  trans ∫⁻ ω, ∑' A, {ω | joLaw g ω A}.indicator (fun _ => k A) ω
      ∂Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β
  · exact lintegral_congr fun ω => tsum_congr fun A => by convert he ω A
  rw [lintegral_tsum fun A => (measurable_const.indicator (measurable_law g A)).aemeasurable,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator_const (measurable_law g A)]
  unfold k row base prob
  rw [card_formula (g := g) (zpos hb)]
  ac_rfl

private theorem J_eq (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (γ : ℝ) (r : Fin g.n) (a : Fin g.n → ℕ) (f : Test g) (hg : g.cyclic = false) :
    J L β γ g r a f = (mass L β γ g r a f).toReal * (zetaReal L β ^ 2 / cycleUnitT L β g.m) := by
  change (exposureSum L β g r (joLaw g) (joEta g) a _).toReal / exposureUnit L β g a = _
  have hz := zpos hb
  rw [raw_eq hb, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    exposureUnit, hg, ite_eq_right (by decide : ¬false = true), zpow_sub₀ hz.ne', zpow_natCast,
    zpow_ofNat, div_mul_eq_div_div, div_right_comm, div_div_eq_mul_div]
  have hn := (pow_pos hz (∑ i, a i)).ne'
  rw [mul_assoc, mul_div_cancel_left₀ _ hn, mul_div_assoc]

private theorem cut_le (L : ℕ) (β : ℝ≥0) (γ : ℝ) (A : Shapes g) :
    cutoffWeight L β g γ A ≤ 1 := by
  unfold cutoffWeight
  exact Finset.prod_le_one fun _ _ => by split <;> simp

private theorem finite_mass (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (γ : ℝ) (r : Fin g.n) (a : Fin g.n → ℕ) (f : Test g)
    (hg : ∃ n c, g = ContactGraph.path n c) (hf : ∀ A, f A ≤ 1) :
    mass L β γ g r a f ≠ ⊤ := by
  have h := jo_finite hb g (.inr hg) r a (withCutoff L β g a γ fun _ A _ _ => f A)
    (fun _ A _ _ => mul_le_one' (cut_le (g := g) _ _ _ A) (hf A))
  have hz := zpos hb
  intro ht
  rw [raw_eq hb, ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at h
  exact lt_irrefl _ h

private theorem unit_nonneg (hG : 0 < flowG L β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ) : 0 ≤ zetaReal L β ^ 2 / cycleUnitT L β m := by
  have hχ : 0 < chiReal L β := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  unfold cycleUnitT
  positivity

/-! Re-rooting by summing the transport between two uniformly sampled vertices. -/

private def shift (g : ContactGraph) (z : X) : Shapes g ≃ Shapes g :=
  Equiv.piCongrRight fun _ => (Equiv.addRight z).finsetCongr

private theorem shift_apply (z : X) (A : Shapes g) (i : Fin g.n) :
    shift g z A i = (A i).image (· + z) := by
  change (A i).map (Equiv.addRight z).toEmbedding = _
  rw [Finset.map_eq_image]
  rfl

private theorem move_mem (z x : X) (B : Finset X) :
    x + z ∈ B.image (· + z) ↔ x ∈ B := by simp

private theorem move_cluster (z : X) (ω : Bond → Bool) (B : Finset X) :
    (↑(B.image (· + z)) : Set X) ∈ clusters (shiftConfig z ω) ↔ (B : Set X) ∈ clusters ω := by
  rw [Finset.coe_image]
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨y, rfl⟩ := (Equiv.addRight z).surjective x
    change cluster _ (y + z) = _ at h
    rw [cluster_shiftConfig] at h
    exact ⟨y, Set.image_injective.mpr (add_left_injective z) h⟩
  · rintro ⟨y, h⟩
    exact ⟨y + z, by rw [cluster_shiftConfig, h]⟩

private theorem move_off (z : X) (ω : Bond → Bool) (B S : Finset X) :
    (↑(B.image (· + z)) : Set X) ∈ clustersOff (S.image (· + z)) (shiftConfig z ω) ↔
    (B : Set X) ∈ clustersOff S ω := by
  rw [Finset.coe_image]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, rfl⟩ := (Equiv.addRight z).surjective x
    change _ = cluster _ (y + z) at h
    rw [Auxiliary276.closeAt_shiftConfig, cluster_shiftConfig] at h
    exact ⟨y, mt (move_mem z y S).mpr hx, Set.image_injective.mpr (add_left_injective z) h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x + z, mt (move_mem z x S).mp hx, by
      rw [Auxiliary276.closeAt_shiftConfig, cluster_shiftConfig, h]⟩

private theorem move_prob (z : X) (A : Shapes g) :
    prob L β g (shift g z A) = prob L β g A := by
  let μ := fun _ : Option (Fin g.n) => percolationMeasure L β
  have hp := measurePreserving_pi μ μ (f := fun _ => shiftConfig z)
    (fun _ => measurePreserving_shiftConfig L β z)
  unfold prob
  rw [← hp.measure_preimage (measurable_law g (shift g z A)).nullMeasurableSet]
  have he : g.oddUnion (shift g z A) = (g.oddUnion A).image (· + z) := by
    rw [ContactGraph.oddUnion, ContactGraph.oddUnion, Finset.biUnion_image]
    exact Finset.biUnion_congr rfl fun i _ => shift_apply z A i
  have hi (i j : Fin g.n) : shift g z A i = shift g z A j ↔ A i = A j :=
    (Equiv.addRight z).finsetCongr.injective.eq_iff
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, joLaw, he, hi]
  simp only [shift_apply, move_cluster, move_off]

private theorem vol_shift (z : X) (A : Finset X) :
    normalizedVolume L β (A.image (· + z)) = normalizedVolume L β A := by
  simp only [normalizedVolume, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_image_of_injective _ (add_left_injective z)]

private theorem row_shift (z : X) (A : Shapes g) (a : Fin g.n → ℕ) (f : Test g)
    (hf : f (shift g z A) = f A) :
    row L β γ g a f (shift g z A) = row L β γ g a f A := by
  unfold row base marks cutoffWeight
  rw [hf, move_prob]
  simp only [shift_apply, vol_shift]
  simp only [Finset.coe_image, Auxiliary45.mergeRate_shift]

private theorem share_sum (A : Finset X) (h : A.Nonempty) : ∑' x, share A x = 1 := by
  rw [tsum_eq_sum (s := A) (fun x hx => by simp [share, hx])]
  rw [Finset.sum_congr rfl (show ∀ x ∈ A, share A x = (A.card : ℝ≥0∞)⁻¹ from
    fun x hx => ite_eq_left hx), Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast h.card_pos.ne') (by simp)

private theorem cut_lower {A : Shapes g} (h : cutoffWeight L β g γ A ≠ 0) (i : Fin g.n) :
    flowLambda L β ^ γ ≤ normalizedVolume L β (A i) := by
  by_contra hn
  unfold cutoffWeight at h
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hn))

private theorem insert_share (hl : 0 < flowLambda L β) (γ : ℝ)
    (r t : Fin g.n) (a : Fin g.n → ℕ) (f : Test g) :
    mass L β γ g r a f =
    ∑' z : X, ∑' A, row L β γ g a f A * share (A r) 0 * share (A t) z := by
  rw [tsum_comm]
  refine tsum_congr fun A => ?_
  rw [ENNReal.tsum_mul_left]
  by_cases h : cutoffWeight L β g γ A = 0
  · simp [row, base, h]
  have hn : (A t).Nonempty := by
    by_contra he
    have ht := (Real.rpow_pos_of_pos hl γ).trans_le (cut_lower h t)
    simp [Finset.not_nonempty_iff_eq_empty.mp he, normalizedVolume] at ht
  rw [share_sum _ hn, mul_one]

private theorem mass_root (hl : 0 < flowLambda L β) (γ : ℝ)
    (r t : Fin g.n) (a : Fin g.n → ℕ) (f : Test g)
    (hf : ∀ z A, f (shift g z A) = f A) :
    mass L β γ g r a f = mass L β γ g t a f := by
  rw [insert_share hl γ r t, insert_share hl γ t r, ← (Equiv.neg X).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [← (shift g (-z)).tsum_eq]
  refine tsum_congr fun A => ?_
  have hs (B : Finset X) (x : X) : share (B.image (· + -z)) (x + -z) = share B x := by
    simp only [share, move_mem, Finset.card_image_of_injective _ (add_left_injective (-z))]
  have hs0 (B : Finset X) : share (B.image (· + -z)) 0 = share B z := by simpa using hs B z
  have hsn (B : Finset X) : share (B.image (· + -z)) (-z) = share B 0 := by simpa using hs B 0
  change row _ _ _ _ _ _ _ * share _ 0 * share _ (-z) = _
  rw [row_shift _ _ _ _ (hf _ _), shift_apply, shift_apply, hs0, hsn, mul_right_comm]

/-! The test for one odd position and a pair of distinct even positions. -/

abbrev damp (β : ℝ≥0) (x : ℝ) := ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * x)))

abbrev F (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (o e d : Fin g.n) : Test g :=
  fun A => damp β (mergeRate L (A o) (A e ∩ A d)).toReal

theorem damp_le (β : ℝ≥0) (x : ℝ) : damp β x ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (sub_le_self _ (Real.exp_pos _).le)

private theorem damp_mono (β : ℝ≥0) : Monotone (damp β) := by
  intro x y h
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h β.coe_nonneg))) _)

theorem F_mono (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (o e d : Fin g.n)
    (ho : g.odd o = true) (he : g.odd e = false) (hd : g.odd d = false)
    (A B : Shapes g) (h : ∀ i, g.odd i = true → A i = B i)
    (k : ∀ i, g.odd i = false → A i ⊆ B i) :
    F L β g o e d A ≤ F L β g o e d B := by
  unfold F
  rw [h o ho]
  apply damp_mono
  apply ENNReal.toReal_mono (Auxiliary57.mergeRate_lt_top L _ _).ne
  apply Auxiliary2966.mergeRate_mono
  exact Set.inter_subset_inter (Finset.coe_subset.mpr (k e he)) (Finset.coe_subset.mpr (k d hd))

theorem reroot (hb : (β : ℝ≥0∞) < criticalIntensity L) (hl : 0 < flowLambda L β)
    (γ : ℝ) (hg : g.cyclic = false) (r t o e d : Fin g.n) :
    J L β γ g r (markVector [o, d]) (F L β g o e d) =
      J L β γ g t (markVector [o, d]) (F L β g o e d) := by
  rw [J_eq hb _ _ _ _ hg, J_eq hb _ _ _ _ hg]
  suffices ∀ z A, F L β g o e d (shift g z A) = F L β g o e d A by
    rw [mass_root hl γ r t _ _ this]
  intro z A
  unfold F
  simp only [shift_apply, Finset.coe_image, ← Set.image_inter (add_left_injective z),
    Auxiliary45.mergeRate_shift]

theorem split_rate (hb : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    (hg : ∃ n c, g = ContactGraph.path n c) (r : Fin g.n) (a : Fin g.n → ℕ)
    (f : Test g) (hf : ∀ A, f A ≤ 1) (R : Shapes g → ℝ) (c : ℝ) :
    J L β γ g r a f =
      J L β γ g r a (fun A => if c < R A then f A else 0) +
      J L β γ g r a (fun A => if R A ≤ c then f A else 0) := by
  let p := fun A => if c < R A then f A else 0
  let q := fun A => if R A ≤ c then f A else 0
  have hp := finite_mass hb γ r a p hg (fun A => by unfold p; split; exact hf A; simp)
  have hq := finite_mass hb γ r a q hg (fun A => by unfold q; split; exact hf A; simp)
  have he : mass L β γ g r a f = mass L β γ g r a p + mass L β γ g r a q := by
    unfold mass
    rw [← tsum_add]
    refine tsum_congr fun A => ?_
    rcases lt_or_ge c (R A) with h | h
    · simp [row, p, q, h, not_le.mpr h]
    · simp [row, p, q, h, not_lt.mpr h]
  have hc : g.cyclic = false := by obtain ⟨_, _, rfl⟩ := hg; rfl
  rw [J_eq hb _ _ _ _ hc, J_eq hb _ _ _ _ hc, J_eq hb _ _ _ _ hc, he,
    ENNReal.toReal_add hp hq, add_mul]

abbrev Triple (g : ContactGraph) :=
  Σ _ : ↥(g.parityClass true), Σ i : ↥(g.parityClass false),
    ↥((g.parityClass false).filter fun j => i.val < j)

abbrev odd (t : Triple g) : Fin g.n := t.1.val
abbrev left (t : Triple g) : Fin g.n := t.2.1.val
abbrev right (t : Triple g) : Fin g.n := t.2.2.val
abbrev tip (t : Triple g) := if odd t < left t then right t else left t
abbrev other (t : Triple g) := if odd t < left t then left t else right t

theorem triple_spec (t : Triple g) :
    g.odd (odd t) = true ∧ g.odd (tip t) = false ∧ g.odd (other t) = false ∧
    tip t ≠ other t ∧
    ((tip t ≤ odd t ∧ tip t ≤ other t) ∨ (odd t ≤ tip t ∧ other t ≤ tip t)) := by
  have ho : g.odd (odd t) = true := (Finset.mem_filter.mp t.1.property).2
  have hi : g.odd (left t) = false := (Finset.mem_filter.mp t.2.1.property).2
  have hj : g.odd (right t) = false :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp t.2.2.property).1).2
  have h : left t < right t := (Finset.mem_filter.mp t.2.2.property).2
  unfold tip other
  split_ifs with hl
  · exact ⟨ho, hj, hi, h.ne', .inr ⟨(hl.trans h).le, h.le⟩⟩
  · exact ⟨ho, hi, hj, h.ne, .inl ⟨le_of_not_gt hl, h.le⟩⟩

private theorem damp_sum {ι : Type} (β : ℝ≥0) (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : damp β (∑ i ∈ s, f i) ≤ ∑ i ∈ s, damp β (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [damp]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have hn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ 1 - Real.exp (-((β : ℝ) * x)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg β.coe_nonneg hx)))
    unfold damp
    have h1 := hn _ (hf i)
    have h2 := hn _ (Finset.sum_nonneg (s := s) fun j _ => hf j)
    rw [← ENNReal.ofReal_add h1 h2, mul_add, neg_add, Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [mul_nonneg h1 h2])

private theorem damp_bound (β : ℝ≥0) (A : Shapes g)
    (h : sharedBoundary L g A ≤ ∑ j ∈ g.parityClass true, ∑ i ∈ g.parityClass false,
      ∑ i' ∈ (g.parityClass false).filter (fun i' => i < i'),
        (mergeRate L (A j) (A i ∩ A i')).toReal) :
    damp β (sharedBoundary L g A) ≤
      ∑ t : Triple g, F L β g (odd t) (tip t) (other t) A := by
  let w (t : Triple g) := (mergeRate L (A (odd t)) (A (left t) ∩ A (right t))).toReal
  have he : sharedBoundary L g A ≤ ∑ t, w t := by
    refine h.trans (le_of_eq ?_)
    rw [Fintype.sum_sigma]
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort]
  refine ((damp_mono β he).trans (damp_sum β _ w fun _ => ENNReal.toReal_nonneg)).trans ?_
  refine Finset.sum_le_sum fun t _ => ?_
  unfold F tip other w
  split_ifs <;> simp [Set.inter_comm]

abbrev placed (t : Triple g) := markVector [odd t, other t]

abbrev single (L : ℕ) (β : ℝ≥0) (t : Triple g) : Test g :=
  F L β g (odd t) (tip t) (other t)

private theorem marks_list (l : List (Fin g.n)) (A : Shapes g) :
    marks L β g (markVector l) A = (l.map fun i => normalizedVolume L β (A i)).prod := by
  rw [Finset.prod_list_map_count]
  refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
  rw [markVector, List.count_eq_zero.mpr (by simpa using hi), pow_zero]

private theorem marks_move (hl : 0 < flowLambda L β) (hl1 : flowLambda L β ≤ 1)
    (hγ : 0 < γ) (l : List (Fin g.n)) (hd : l.length ≤ 3)
    (t : Triple g) (A : Shapes g) (hcut : cutoffWeight L β g γ A ≠ 0)
    (hu : ∀ i, normalizedVolume L β (A i) ≤ flowLambda L β ^ (-γ)) :
    ENNReal.ofReal (marks L β g (markVector l) A) ≤
      ENNReal.ofReal (flowLambda L β ^ (-5 * γ)) * ENNReal.ofReal (marks L β g (placed t) A) := by
  let lam := flowLambda L β
  have hl' : 0 < lam := hl
  let Z := fun i => normalizedVolume L β (A i)
  have hp (i) : 0 < Z i := (Real.rpow_pos_of_pos hl γ).trans_le (cut_lower hcut i)
  have hb (s : List (Fin g.n)) : (s.map Z).prod ≤ (lam ^ (-γ)) ^ s.length := by
    induction s with
    | nil => simp
    | cons i s ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (hp i).le).trans
        (mul_le_mul_of_nonneg_right (hu i) (by positivity))
  rw [← ENNReal.ofReal_mul (by positivity), placed, marks_list, marks_list]
  simp only [List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one]
  apply ENNReal.ofReal_le_ofReal
  refine (hb l).trans ?_
  calc
    _ ≤ (lam ^ (-γ)) ^ (3 : ℕ) :=
      pow_le_pow_right₀ (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by linarith)) hd
    _ = lam ^ (-5 * γ) * (lam ^ γ * lam ^ γ) := by
      rw [pow_succ, pow_two, ← Real.rpow_add hl', ← Real.rpow_add hl',
        ← Real.rpow_add hl', ← Real.rpow_add hl']
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (cut_lower hcut _) (cut_lower hcut _) (by positivity) (hp _).le) (by positivity)

private theorem row_bound (hl : 0 < flowLambda L β) (hl1 : flowLambda L β ≤ 1)
    (hγ : 0 < γ) (l : List (Fin g.n)) (hd : l.length ≤ 3)
    (bad : Shapes g → Prop) (hu : ∀ A, ¬ bad A → ∀ i,
      normalizedVolume L β (A i) ≤ flowLambda L β ^ (-γ)) (A : Shapes g)
    (h : damp β (sharedBoundary L g A) ≤ ∑ t : Triple g, single L β t A) :
    row L β γ g (markVector l) (fun B => damp β (sharedBoundary L g B)) A ≤
    row L β γ g (markVector l) (fun B => if bad B then 1 else 0) A +
      ENNReal.ofReal (flowLambda L β ^ (-5 * γ)) *
        ∑ t : Triple g, row L β γ g (placed t) (single L β t) A := by
  by_cases ha : bad A
  · refine le_add_right ?_
    simp only [row, ha, ite_true]
    exact mul_le_mul_right (damp_le β _) _
  by_cases hc : cutoffWeight L β g γ A = 0
  · simp [row, base, hc]
  refine le_add_left ?_
  unfold row
  refine (mul_le_mul_right h _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have hv := marks_move hl hl1 hγ l hd t A hc (hu A ha)
  rw [← mul_assoc, mul_left_comm (ENNReal.ofReal (flowLambda L β ^ (-5 * γ)))]
  exact mul_le_mul_left (mul_le_mul_right hv _) _

private theorem mass_bound (hl : 0 < flowLambda L β) (hl1 : flowLambda L β ≤ 1)
    (hγ : 0 < γ) (r : Fin g.n) (l : List (Fin g.n)) (hd : l.length ≤ 3)
    (bad : Shapes g → Prop) (hu : ∀ A, ¬ bad A → ∀ i,
      normalizedVolume L β (A i) ≤ flowLambda L β ^ (-γ))
    (h : ∀ A, damp β (sharedBoundary L g A) ≤ ∑ t : Triple g, single L β t A) :
    mass L β γ g r (markVector l) (fun B => damp β (sharedBoundary L g B)) ≤
    mass L β γ g r (markVector l) (fun B => if bad B then 1 else 0) +
      ENNReal.ofReal (flowLambda L β ^ (-5 * γ)) *
        ∑ t : Triple g, mass L β γ g r (placed t) (single L β t) := by
  unfold mass
  rw [← tsum_fintype (L := .unconditional _), tsum_comm, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun A => ?_
  rw [tsum_fintype, ← Finset.sum_mul, ← mul_assoc, ← add_mul]
  exact mul_le_mul_left (row_bound hl hl1 hγ l hd bad hu A (h A)) _

theorem move (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hl : 0 < flowLambda L β) (hl1 : flowLambda L β ≤ 1) (hγ : 0 < γ)
    (hg : ∃ n c, g = ContactGraph.path n c) (r : Fin g.n)
    (l : List (Fin g.n)) (hd : l.length ≤ 3) (bad : Shapes g → Prop)
    (hu : ∀ A, ¬ bad A → ∀ i, normalizedVolume L β (A i) ≤ flowLambda L β ^ (-γ))
    (h : ∀ A : Shapes g, sharedBoundary L g A ≤
      ∑ j ∈ g.parityClass true, ∑ i ∈ g.parityClass false,
        ∑ i' ∈ (g.parityClass false).filter (fun i' => i < i'),
          (mergeRate L (A j) (A i ∩ A i')).toReal) :
    boundaryError L β g r (markVector l) γ ≤
    J L β γ g r (markVector l) (fun A => if bad A then 1 else 0) +
      flowLambda L β ^ (-5 * γ) *
        ∑ t : Triple g, J L β γ g r (placed t) (single L β t) := by
  have hc : g.cyclic = false := by obtain ⟨_, _, rfl⟩ := hg; rfl
  have hf := finite_mass hb γ r (markVector l) (fun A => if bad A then 1 else 0) hg
    (fun A => by split <;> simp)
  have hs (t : Triple g) := finite_mass hb γ r (placed t) (single L β t) hg
    (fun A => damp_le β _)
  have hsum := (ENNReal.sum_ne_top (s := Finset.univ)).mpr (fun t _ => hs t)
  have hm := mass_bound hl hl1 hγ r l hd bad hu (fun A => damp_bound β A (h A))
  have hm' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hf, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum⟩) hm
  rw [ENNReal.toReal_add hf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum (fun t _ => hs t)] at hm'
  change J L β γ g r (markVector l) (fun A => damp β (sharedBoundary L g A)) ≤ _
  simp only [J_eq hb γ r _ _ hc, ← Finset.sum_mul, ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right hm' (unit_nonneg hG hb _)

end
end Auxiliary1027
end Z6
