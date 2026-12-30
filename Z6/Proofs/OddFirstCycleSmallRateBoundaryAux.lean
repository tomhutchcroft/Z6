module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
public import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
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

import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Cutting a cycle in the odd-first law

Transport the root, relabel the vertices and remove one contact after discarding the tails.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary1033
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
  · exact lintegral_congr fun ω => tsum_congr fun A => by
      rw [← he ω A]
      congr 1
  rw [lintegral_tsum fun A => (measurable_const.indicator (measurable_law g A)).aemeasurable,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator_const (measurable_law g A)]
  unfold k row base prob
  rw [card_formula (g := g) (zpos hb)]
  ac_rfl

private theorem J_eq (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (γ : ℝ) (r : Fin g.n) (a : Fin g.n → ℕ) (f : Test g) :
    J L β γ g r a f = (mass L β γ g r a f).toReal * (zetaReal L β ^ 2 / (if g.cyclic then cycleUnitU L β g.m else cycleUnitT L β g.m)) := by
  change (exposureSum L β g r (joLaw g) (joEta g) a _).toReal / exposureUnit L β g a = _
  have hz := zpos hb
  rw [raw_eq hb, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    exposureUnit, zpow_sub₀ hz.ne', zpow_natCast,
    zpow_ofNat, div_mul_eq_div_div, div_right_comm, div_div_eq_mul_div]
  have hn := (pow_pos hz (∑ i, a i)).ne'
  rw [mul_assoc, mul_div_cancel_left₀ _ hn, mul_div_assoc]

private theorem cut_le (L : ℕ) (β : ℝ≥0) (γ : ℝ) (A : Shapes g) :
    cutoffWeight L β g γ A ≤ 1 := by
  unfold cutoffWeight
  exact Finset.prod_le_one fun _ _ => by split <;> simp

private theorem finite_mass (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (γ : ℝ) (r : Fin g.n) (a : Fin g.n → ℕ) (f : Test g)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ ∃ n c, g = ContactGraph.path n c) (hf : ∀ A, f A ≤ 1) :
    mass L β γ g r a f ≠ ⊤ := by
  have h := jo_finite hb g hg r a (withCutoff L β g a γ fun _ A _ _ => f A)
    (fun _ A _ _ => mul_le_one' (cut_le (g := g) _ _ _ A) (hf A))
  have hz := zpos hb
  intro ht
  rw [raw_eq hb, ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at h
  exact lt_irrefl _ h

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

private theorem prob_relabel {p : ContactGraph} (σ : Fin p.n ≃ Fin g.n)
    (hσ : ∀ i, g.odd (σ i) = p.odd i) (A : Shapes g) :
    prob L β g A = prob L β p (A ∘ σ) := by
  have hu : g.oddUnion A = p.oddUnion (A ∘ σ) := by
    ext x
    simp only [ContactGraph.oddUnion, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi, hx⟩ => ⟨σ.symm i, by rwa [← hσ, σ.apply_symm_apply],
      by rwa [σ.apply_symm_apply]⟩, fun ⟨i, hi, hx⟩ => ⟨σ i, (hσ i).trans hi, hx⟩⟩
  let ρ := σ.optionCongr
  have hp := measurePreserving_piCongrLeft (fun _ : Option (Fin g.n) => percolationMeasure L β) ρ
  unfold prob
  rw [← hp.measure_preimage (measurable_law g A).nullMeasurableSet]
  congr 1
  ext ω
  let ψ := MeasurableEquiv.piCongrLeft (fun _ => Bond → Bool) ρ ω
  have hn : ψ none = ω none := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bond → Bool) ρ ω none
  have hs (i) : ψ (some (σ i)) = ω (some i) :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bond → Bool) ρ ω (some i)
  change joLaw g ψ A ↔ joLaw p ω (A ∘ σ)
  unfold joLaw
  simp only [hn, hu, Function.comp_apply]
  constructor
  · rintro ⟨h, hi, he⟩
    refine ⟨fun i hi' => h (σ i) ((hσ i).trans hi'),
      fun i j a b c => σ.injective (hi _ _ ((hσ i).trans a) ((hσ j).trans b) c), ?_⟩
    intro i hi'
    rw [← hs]
    exact he _ ((hσ i).trans hi')
  · rintro ⟨h, hi, he⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := σ.surjective i
      rw [hσ]
      exact h j
    · intro i j
      obtain ⟨u,rfl⟩ := σ.surjective i
      obtain ⟨v,rfl⟩ := σ.surjective j
      rw [hσ, hσ]
      exact fun a b c => congrArg σ (hi _ _ a b c)
    · intro i
      obtain ⟨j,rfl⟩ := σ.surjective i
      rw [hσ, hs]
      exact he j

private theorem pair_le {ι : Type} [DecidableEq ι] (s : Finset ι) (A : ι → Finset X)
    {e d : ι} (he : e ∈ s) (hd : d ∈ s) (hne : e ≠ d)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ A e ∩ A d, w x) + (∑ x ∈ s.biUnion A, w x) ≤
      ∑ i ∈ s, ∑ x ∈ A i, w x := by
  have h (t : Finset ι) : ∑ x ∈ t.biUnion A, w x ≤ ∑ i ∈ t, ∑ x ∈ A i, w x := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      refine le_trans ?_ (add_le_add le_rfl ih)
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hw x)
  have hsub : A e ∩ A d ⊆ A e ∩ (s.erase e).biUnion A :=
    Finset.inter_subset_inter (Finset.Subset.refl _) (fun _ hx =>
      Finset.mem_biUnion.mpr ⟨d, Finset.mem_erase.mpr ⟨hne.symm, hd⟩, hx⟩)
  refine (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x))
    le_rfl).trans ?_
  rw [← Finset.add_sum_erase _ _ he, add_comm, show s.biUnion A = A e ∪ (s.erase e).biUnion A
    from by rw [← Finset.biUnion_insert, Finset.insert_erase he], Finset.sum_union_inter]
  exact add_le_add le_rfl (h _)

private theorem F_le (L : ℕ) (β : ℝ≥0) (o e d : Fin g.n)
    (ho : g.odd o = true) (he : g.odd e = false) (hd : g.odd d = false)
    (hne : e ≠ d) (A : Shapes g) :
    F L β g o e d A ≤ damp β (sharedBoundary L g A) := by
  have rate (S B : Finset X) :
      (mergeRate L S B).toReal = ∑ x ∈ B, attachWeight L S x := by
    rw [Auxiliary49.mergeRate_finite_left]
    change (∑' x : B, ENNReal.ofReal (attachWeight L S x)).toReal = _
    rw [Finset.tsum_subtype B (fun x => ENNReal.ofReal (attachWeight L S x)),
      ← ENNReal.ofReal_sum_of_nonneg (fun x _ => attachWeight_nonneg L S x),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ => attachWeight_nonneg L S x)]
  have hs : A o ⊆ g.oddUnion A :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, hx⟩
  let s := g.parityClass false
  have h := pair_le s A (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩) hne
    (attachWeight L (g.oddUnion A)) (attachWeight_nonneg _ _)
  apply damp_mono
  unfold sharedBoundary
  rw [le_sub_iff_add_le, ENNReal.toReal_sum (fun i _ => (Auxiliary57.mergeRate_lt_top L (A i) _).ne),
    Auxiliary45.mergeRate_symm L (g.evenUnion A)]
  simp_rw [fun i => Auxiliary45.mergeRate_symm L (A i) (g.oddUnion A)]
  rw [← Finset.coe_inter]
  simp_rw [rate]
  refine (add_le_add ?_ le_rfl).trans h
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => Bridge.interaction_nonneg L _)

theorem path_error (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : ∃ n b, g = ContactGraph.path n b)
    (r o e d : Fin g.n) (a : Fin g.n → ℕ) (γ : ℝ)
    (ho : g.odd o = true) (he : g.odd e = false) (hd : g.odd d = false) (hne : e ≠ d) :
    J L β γ g r a (F L β g o e d) ≤ boundaryError L β g r a γ := by
  let f : LabelledTest g a := withCutoff L β g a γ fun _ A _ _ => damp β (sharedBoundary L g A)
  let u : LabelledTest g a := withCutoff L β g a γ fun _ A _ _ => F L β g o e d A
  change (exposureSum L β g r (joLaw g) (joEta g) a u).toReal / _ ≤
    (exposureSum L β g r (joLaw g) (joEta g) a f).toReal / _
  refine div_le_div_of_nonneg_right (ENNReal.toReal_mono
    (jo_finite hb g (.inr hg) r a f (fun _ A _ _ =>
      mul_le_one' (cut_le (g := g) L β γ A) (damp_le β _))).ne ?_)
    (exposureUnit_nonneg hb g a)
  refine exposure_mono L β g r _ _ a u f fun _ A _ _ => ?_
  change cutoffWeight L β g γ A * F L β g o e d A ≤
    cutoffWeight L β g γ A * damp β (sharedBoundary L g A)
  exact mul_le_mul_right (F_le L β o e d ho he hd hne A) _

abbrev small (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (B H o e d : Fin g.n) (c : ℝ) : Test g :=
  fun A => if (mergeRate L (A B) (A H)).toReal ≤ c then F L β g o e d A else 0

theorem reroot_small (hb : (β : ℝ≥0∞) < criticalIntensity L) (hl : 0 < flowLambda L β)
    (γ : ℝ) (r B H o e d : Fin g.n) (a : Fin g.n → ℕ) (c : ℝ) :
    J L β γ g r a (small L β g B H o e d c) =
    J L β γ g H a (small L β g B H o e d c) := by
  rw [J_eq hb, J_eq hb]
  have hi : ∀ z A, small L β g B H o e d c (shift g z A) = small L β g B H o e d c A := by
    intro z A
    simp only [small, F, shift_apply, Finset.coe_image, ← Set.image_inter (add_left_injective z),
      Auxiliary45.mergeRate_shift]
  rw [mass_root hl γ r H _ _ hi]

private theorem move_marks {p : ContactGraph} (hl : 0 < flowLambda L β)
    (h1 : flowLambda L β ≤ 1) (hγ : 0 < γ) (σ : Fin p.n ≃ Fin g.n)
    {a : Fin g.n → ℕ} {b : Fin p.n → ℕ} (ha : (∑ i, a i) ≤ 3) (hb : (∑ i, b i) = 2)
    (A : Shapes g) (hc : cutoffWeight L β g γ A ≠ 0)
    (hu : ∀ i, normalizedVolume L β (A i) ≤ flowLambda L β ^ (-γ)) :
    ENNReal.ofReal (marks L β g a A) ≤ ENNReal.ofReal (flowLambda L β ^ (-6 * γ)) *
      ENNReal.ofReal (marks L β p b (A ∘ σ)) := by
  have hp (i) := (Real.rpow_pos_of_pos hl γ).trans_le (cut_lower hc i)
  have hbig := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl h1 (neg_nonpos.mpr hγ.le)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∏ i, (flowLambda L β ^ (-γ)) ^ a i :=
      Finset.prod_le_prod₀ (fun i _ => (pow_pos (hp i) _).le)
        (fun i _ => pow_le_pow_left₀ (hp i).le (hu i) _)
    _ ≤ (flowLambda L β ^ (-γ)) ^ (4 : ℕ) := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hbig (by omega)
    _ = flowLambda L β ^ (-6 * γ) * ∏ i, (flowLambda L β ^ γ) ^ b i := by
      rw [Finset.prod_pow_eq_pow_sum, hb, ← Real.rpow_mul_natCast hl.le,
        ← Real.rpow_mul_natCast hl.le, ← Real.rpow_add hl]
      congr 1
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (by intros; positivity)
      (fun i _ => pow_le_pow_left₀ (by positivity) (cut_lower hc (σ i)) _)) (by positivity)

abbrev badShape (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (γ : ℝ) (A : Shapes g) : Prop :=
  (∃ i, flowLambda L β ^ (-γ) < normalizedVolume L β (A i)) ∨
  (∃ i, flowLambda L β ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
  ∃ e, ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)) <
    mergeRate L (A (g.ends e).1) (A (g.ends e).2)

abbrev badTest (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (γ : ℝ) : Test g :=
  fun A => if badShape L β g γ A then 1 else 0

abbrev capped (L : ℕ) (β : ℝ≥0) {p : ContactGraph} (γ : ℝ)
    (neighbour o e d : Fin p.n) : Test p :=
  fun A => if normalizedVolume L β (A neighbour) ≤ flowLambda L β ^ (-γ) ∧
      attachRate L β 1 (A neighbour) ≤ flowLambda L β ^ (-3 * γ) then
    F L β p o e d A else 0

private theorem cutoff_relabel {p : ContactGraph} (σ : Fin p.n ≃ Fin g.n) (A : Shapes g) :
    cutoffWeight L β g γ A = cutoffWeight L β p γ (A ∘ σ) := by
  unfold cutoffWeight
  exact (σ.prod_comp _).symm

private theorem mass_cut {p : ContactGraph} (σ : Fin p.n ≃ Fin g.n)
    (hσ : ∀ i, g.odd (σ i) = p.odd i)
    (r : Fin p.n) (a : Fin g.n → ℕ) (b : Fin p.n → ℕ) (ha : (∑ i, a i) ≤ 3)
    (hb : (∑ i, b i) = 2)
    (hl : 0 < flowLambda L β) (hl1 : flowLambda L β ≤ 1) (hγ : 0 < γ)
    (B H o e d : Fin g.n) (c : ℝ) (neighbour : Fin p.n)
    (hprod : ∀ A : Shapes g,
      (∏ i, mergeRate L (A (g.ends i).1) (A (g.ends i).2)) =
        mergeRate L (A B) (A H) *
          ∏ i, mergeRate L (A (σ (p.ends i).1)) (A (σ (p.ends i).2))) :
    mass L β γ g (σ r) a (small L β g B H o e d c) ≤
      mass L β γ g (σ r) a (badTest L β g γ) +
        ENNReal.ofReal (flowLambda L β ^ (-6 * γ)) * ENNReal.ofReal c *
          mass L β γ p r b (capped L β γ neighbour (σ.symm o) (σ.symm e) (σ.symm d)) := by
  let f : Test p := capped L β γ neighbour (σ.symm o) (σ.symm e) (σ.symm d)
  change _ ≤ _ + _ * mass L β γ p r b f
  let ρ : Shapes p ≃ Shapes g := Equiv.piCongrLeft (fun _ => Finset X) σ
  have hr (A : Shapes g) : ρ.symm A = A ∘ σ := by ext i; rfl
  unfold mass
  conv_rhs => rw [← ρ.symm.tsum_eq]
  rw [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun A => ?_
  rw [hr]
  by_cases hbad : badShape L β g γ A
  · refine le_trans ?_ (le_add_right le_rfl)
    have hsle : small L β g B H o e d c A ≤ 1 := by
      unfold small
      split
      · exact damp_le _ _
      · exact zero_le
    simp only [badTest, ite_eq_left hbad, row, mul_one]
    simpa only [mul_one] using mul_le_mul_left
      (mul_le_mul_right hsle (base L β γ g A * ENNReal.ofReal (marks L β g a A))) (share (A (σ r)) 0)
  by_cases hcut : cutoffWeight L β g γ A = 0
  · simp [row, base, hcut]
  by_cases hs : (mergeRate L (A B) (A H)).toReal ≤ c
  · have hvol (i) : normalizedVolume L β (A i) ≤ flowLambda L β ^ (-γ) :=
      le_of_not_gt fun hi => hbad (Or.inl ⟨i, hi⟩)
    have hattach (i) : attachRate L β 1 (A i) ≤ flowLambda L β ^ (-3 * γ) :=
      (le_max_left _ _).trans (le_of_not_gt fun hi => hbad (Or.inr (Or.inl ⟨i, hi⟩)))
    have hm := move_marks hl hl1 hγ σ ha hb A hcut hvol
    have hw : mergeRate L (A B) (A H) ≤ ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_toReal (Auxiliary57.mergeRate_lt_top L _ _).ne]
      exact ENNReal.ofReal_le_ofReal hs
    have hf : f (A ∘ σ) = F L β g o e d A := by
      change (if _ then _ else _) = _
      rw [ite_eq_left ⟨hvol (σ neighbour), hattach (σ neighbour)⟩]
      simp only [F, Function.comp_apply, Equiv.apply_symm_apply]
    refine le_trans ?_ (le_add_left le_rfl)
    simp only [row, base, hprod A, prob_relabel σ hσ A, cutoff_relabel σ A, small,
      ite_eq_left hs, hf, Function.comp_apply]
    grw [hw, hm]
    exact le_of_eq (by ac_rfl)
  · simp [row, small, hs]

private theorem cut_units (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hl : 0 < flowLambda L β) (g p : ContactGraph)
    (hn : g.m = p.m + 1) :
    zetaReal L β ^ 2 / cycleUnitT L β p.m =
      (flowG L β * chiReal L β * flowLambda L β) *
        (zetaReal L β ^ 2 / cycleUnitU L β g.m) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hγ : flowG L β * chiReal L β ≠ 0 := by positivity
  rw [cycleUnitT, cycleUnitU, hn, pow_succ]
  field_simp [hγ, hχ.ne', hl.ne']
  rw [pow_succ]
  ring

abbrev first (n : ℕ) : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩

theorem cycle_bipartite (k : ℕ) (i : Fin (2 * k)) :
    (ContactGraph.cycle k).odd i ≠ (ContactGraph.cycle k).odd (finRotate (2 * k) i) := by
  have : NeZero (2 * k) := i.neZero
  have hi := i.isLt
  have hk : 1 < 2 * k := by omega
  change (i.val % 2 == 1) ≠ ((finRotate (2 * k) i).val % 2 == 1)
  rw [finRotate_apply, Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt hk]
  intro h
  have hp := Bool.eq_iff_iff.mp h
  simp only [beq_iff_eq] at hp
  split at hp <;> omega

theorem cycle_degree (k : ℕ) (i : Fin (2 * k)) :
    (Finset.univ.filter fun j : Fin (2 * k) => j = i ∨ finRotate _ j = i).card ≤ 2 := by
  calc
    _ ≤ ({i, (finRotate _).symm i} : Finset (Fin (2 * k))).card := by
      apply Finset.card_le_card
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with h | h
      · simp [h]
      · have := (finRotate (2 * k)).eq_symm_apply.mpr h
        simp [this]
    _ ≤ _ := Finset.card_insert_le _ _

private theorem odd_add (k : ℕ) (H i : Fin (2 * k)) (hh : H.val % 2 = 1) :
    (H + i).val % 2 = 1 ↔ i.val % 2 ≠ 1 := by
  have hH := H.isLt
  have hi := i.isLt
  rw [Fin.val_add_eq_ite]
  split <;> omega

private theorem odd_sub (k : ℕ) (H i : Fin (2 * k)) (hh : H.val % 2 = 1) :
    (H - i).val % 2 = 1 ↔ i.val % 2 ≠ 1 := by
  have h := Fin.intCast_val_sub_eq_sub_add_ite H i
  split at h <;> omega

/-- Place the endpoint of the cut first and the discarded even vertex last. -/
theorem layout (k n : ℕ) (hn : n + 1 = 2 * k) (B H : Fin (2 * k))
    (hB : (ContactGraph.cycle k).odd B = false)
    (hadj : finRotate _ B = H ∨ finRotate _ H = B) :
    ∃ (σ τ : Fin (n + 1) ≃ Fin (2 * k)),
      σ (first n) = H ∧ σ (Fin.last n) = B ∧
      (∀ i, (ContactGraph.cycle k).odd (σ i) = (ContactGraph.path n true).odd i) ∧
      ∀ i, let w := σ (finRotate _ i)
        (τ i = σ i ∧ finRotate _ (τ i) = w) ∨
        (τ i = w ∧ finRotate _ (τ i) = σ i) := by
  have : NeZero (2 * k) := B.neZero
  have hnH : (ContactGraph.cycle k).odd H ≠ false := by
    rcases hadj with h | h
    · have hh := cycle_bipartite k B
      rw [h, hB] at hh
      exact Ne.symm hh
    · have hh := cycle_bipartite k H
      rwa [h, hB] at hh
  have hH : (ContactGraph.cycle k).odd H = true := Bool.ne_false_iff.mp hnH
  have ho : H.val % 2 = 1 := by simpa [ContactGraph.cycle] using hH
  let c : Fin (n + 1) ≃ Fin (2 * k) := finCongr hn
  have hc (i : Fin (n + 1)) : c (finRotate _ i) = finRotate _ (c i) := by
    have key (a b : ℕ) (h : a = b) (j : Fin a) :
        finCongr h (finRotate a j) = finRotate b (finCongr h j) := by
      subst b
      rfl
    exact key _ _ hn i
  have h0 : c (first n) = 0 := Fin.ext (by simp [c])
  have hlast : c (Fin.last n) + 1 = 0 := by
    rw [← finRotate_apply, ← hc, finRotate_last]
    exact h0
  rcases hadj with ha | ha
  · let σ := c.trans (Equiv.addLeft H)
    refine ⟨σ, σ, ?_, ?_, ?_, ?_⟩
    · change H + c (first n) = H
      rw [h0, add_zero]
    · change H + c (Fin.last n) = B
      rw [finRotate_apply] at ha
      rw [← ha, add_assoc, add_comm (1 : Fin (2 * k)), hlast, add_zero]
    · intro i
      change ((H + c i).val % 2 == 1) = ((i.val % 2 == 1) != true)
      apply Bool.eq_iff_iff.mpr
      simpa [show (c i).val = i.val from rfl] using odd_add k H (c i) ho
    · intro i
      refine Or.inl ⟨rfl, ?_⟩
      change finRotate _ (H + c i) = H + c (finRotate _ i)
      rw [hc, finRotate_apply, finRotate_apply, add_assoc]
  · let σ := c.trans ((Equiv.neg _).trans (Equiv.addLeft H))
    refine ⟨σ, (finRotate (n + 1)).trans σ, ?_, ?_, ?_, ?_⟩
    · change H + -(c (first n)) = H
      rw [h0, neg_zero, add_zero]
    · change H + -(c (Fin.last n)) = B
      rw [finRotate_apply] at ha
      have h : -(c (Fin.last n)) = 1 := neg_eq_of_add_eq_zero_right hlast
      rw [h, ha]
    · intro i
      change ((H + -(c i)).val % 2 == 1) = ((i.val % 2 == 1) != true)
      rw [← sub_eq_add_neg]
      apply Bool.eq_iff_iff.mpr
      simpa [show (c i).val = i.val from rfl] using odd_sub k H (c i) ho
    · intro i
      refine Or.inr ⟨rfl, ?_⟩
      change finRotate _ (H + -(c (finRotate _ i))) = H + -(c i)
      rw [hc, finRotate_apply, finRotate_apply]
      abel

theorem cycle_prod {k n : ℕ} (B H : Fin (2 * k))
    (σ τ : Fin (n + 1) ≃ Fin (2 * k))
    (h₀ : σ (first n) = H) (h₁ : σ (Fin.last n) = B)
    (he : ∀ i, let w := σ (finRotate _ i)
      (τ i = σ i ∧ finRotate _ (τ i) = w) ∨
      (τ i = w ∧ finRotate _ (τ i) = σ i))
    (A : Fin (2 * k) → Finset X) :
    (∏ i : Fin (2 * k), mergeRate L (A i) (A (finRotate _ i))) =
      mergeRate L (A B) (A H) * ∏ i : Fin n, mergeRate L (A (σ i.castSucc)) (A (σ i.succ)) := by
  rw [← τ.prod_comp (fun i => mergeRate L (A i) (A (finRotate _ i)))]
  have ht (i : Fin (n + 1)) :
      mergeRate L (A (τ i)) (A (finRotate _ (τ i))) =
        mergeRate L (A (σ i)) (A (σ (finRotate _ i))) := by
    rcases he i with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · conv_lhs => rw [hj, hi]
    · conv_lhs => rw [hj, hi, Auxiliary45.mergeRate_symm]
  simp_rw [ht]
  rw [Fin.prod_univ_castSucc, finRotate_last, h₁, show (0 : Fin (n + 1)) = first n from rfl,
    h₀, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [finRotate_of_lt (by simp)]; rfl

theorem J_cut {p : ContactGraph} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hl : 0 < flowLambda L β) (hl1 : flowLambda L β ≤ 1) (hγ : 0 < γ)
    (hg : ∃ k, g = ContactGraph.cycle k) (hp : ∃ n, p = ContactGraph.path n true)
    (hn : g.m = p.m + 1) (σ : Fin p.n ≃ Fin g.n) (hσ : ∀ i, g.odd (σ i) = p.odd i)
    (r : Fin p.n) (a : Fin g.n → ℕ) (b : Fin p.n → ℕ) (ha : (∑ i, a i) ≤ 3)
    (hb : (∑ i, b i) = 2) (B H o e d : Fin g.n) (c : ℝ) (hc : 0 ≤ c) (neighbour : Fin p.n)
    (hprod : ∀ A : Shapes g,
      (∏ i, mergeRate L (A (g.ends i).1) (A (g.ends i).2)) =
        mergeRate L (A B) (A H) *
          ∏ i, mergeRate L (A (σ (p.ends i).1)) (A (σ (p.ends i).2))) :
    J L β γ g (σ r) a (small L β g B H o e d c) ≤
      J L β γ g (σ r) a (badTest L β g γ) +
        (c * flowLambda L β ^ (-6 * γ) / (flowG L β * chiReal L β * flowLambda L β)) *
          J L β γ p r b (capped L β γ neighbour (σ.symm o) (σ.symm e) (σ.symm d)) := by
  let f : Test p := capped L β γ neighbour (σ.symm o) (σ.symm e) (σ.symm d)
  have hgc : g.cyclic = true := by obtain ⟨_, rfl⟩ := hg; rfl
  have hpc : p.cyclic = false := by obtain ⟨_, rfl⟩ := hp; rfl
  have hfp := finite_mass hβ γ r b f (.inr (by obtain ⟨n, h⟩ := hp; exact ⟨n, true, h⟩))
    (fun A => by unfold f capped; split; exact damp_le _ _; exact zero_le)
  have hfg := finite_mass hβ γ (σ r) a (badTest L β g γ) (.inl hg)
    (fun A => by unfold badTest; split <;> simp)
  have hfac : ENNReal.ofReal (flowLambda L β ^ (-6 * γ)) * ENNReal.ofReal c ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfg, ENNReal.mul_ne_top hfac hfp⟩)
    (mass_cut σ hσ r a b ha hb hl hl1 hγ B H o e d c neighbour hprod)
  rw [ENNReal.toReal_add hfg (ENNReal.mul_ne_top hfac hfp), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hl.le _),
    ENNReal.toReal_ofReal hc] at hm
  have hχ : 0 < chiReal L β := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hu : 0 ≤ zetaReal L β ^ 2 / cycleUnitU L β g.m := by unfold cycleUnitU; positivity
  change _ ≤ _ + _ * J L β γ p r b f
  simp only [J_eq hβ, hgc, hpc, Bool.false_eq_true, ↓reduceIte]
  refine (mul_le_mul_of_nonneg_right hm hu).trans_eq ?_
  rw [cut_units hβ hG hl g p hn, add_mul]
  congr 1
  field_simp [hG.ne', hχ.ne', hl.ne']

abbrev flat (g : ContactGraph) : ContactGraph := {g with cyclic := false}

theorem cycle_tail (g : ContactGraph) (hg : g.cyclic = true) (r : Fin g.n) (a : Fin g.n → ℕ) :
    J L β γ g r a (badTest L β g γ) =
      J L β γ (flat g) r a (badTest L β (flat g) γ) / flowLambda L β := by
  have hu : exposureUnit L β g a = exposureUnit L β (flat g) a * flowLambda L β := by
    unfold exposureUnit
    rw [hg]
    simp only [flat, ite_true, Bool.false_eq_true, ite_false, cycleUnitT, cycleUnitU]
    ring
  unfold J exposureJo
  rw [hu, div_mul_eq_div_div]
  rfl

end
end Auxiliary1033
end Z6
