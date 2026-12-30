module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Bridge.Law
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.BackwardAveragingFourierAdjointAux
import Z6.Proofs.LabelledClockAttachmentDomainAndInternalSigns

/-!
# Positivity of the transported kernel difference at each translation

Splitting the present left cluster `A` into its earlier subclusters `D` and restoring the
complementary pieces `A \ D` in each middle connection (domain monotonicity of the two-point
function off a deleted set) shows that the backward average of the contact kernels of the
subclusters dominates the contact kernel of `A`: the attachment weight `J_A` is the sum of the
`J_D` over the partition, and the partition identity of the backward coefficients averages it out.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary2341

/-- The nonnegative contact mass `∑_(u,v) J_D(u) τ^U(u,v) J_E(v)`. -/
noncomputable def contactMassOff (L : ℕ) (β : ℝ≥0) (U D E : Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∑' u, ∑' v, ENNReal.ofReal (attachWeight L D u) * twoPointOff L β U u v *
    ENNReal.ofReal (attachWeight L E v)

theorem contactMassOff_ne_top (L : ℕ) (β : ℝ≥0) (U D E : Finset (Fin 6 → ℤ)) :
    contactMassOff L β U D E ≠ ⊤ := by
  have hD := Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L D) (Auxiliary257.summable_attachWeight L D)
  have hE := Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L E) (Auxiliary257.summable_attachWeight L E)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hD hE) ?_
  rw [contactMassOff, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun v => ?_
  have h1 : twoPointOff L β U u v ≤ 1 := prob_le_one
  calc ENNReal.ofReal (attachWeight L D u) * twoPointOff L β U u v *
        ENNReal.ofReal (attachWeight L E v)
      ≤ ENNReal.ofReal (attachWeight L D u) * 1 * ENNReal.ofReal (attachWeight L E v) := by
        gcongr
    _ = _ := by rw [mul_one]

theorem contactMassOff_anti (L : ℕ) (β : ℝ≥0) {U V : Finset (Fin 6 → ℤ)} (h : U ⊆ V)
    (D E : Finset (Fin 6 → ℤ)) : contactMassOff L β V D E ≤ contactMassOff L β U D E := by
  refine tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
  gcongr
  exact Auxiliary730.twoPointOff_anti L β h u v

/-- The contact mass is additive over the sites of the left set. -/
theorem contactMassOff_eq_sum (L : ℕ) (β : ℝ≥0) (U D E : Finset (Fin 6 → ℤ)) :
    contactMassOff L β U D E = ∑ x ∈ D, ∑' u, ∑' v,
      ENNReal.ofReal (interaction L (u - x)) * twoPointOff L β U u v *
        ENNReal.ofReal (attachWeight L E v) := by
  rw [contactMassOff, ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun u => ?_
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun v => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, attachWeight,
    ENNReal.ofReal_sum_of_nonneg fun x _ => Bridge.interaction_nonneg L _]

theorem contactMassOff_toReal_eq_sum (L : ℕ) (β : ℝ≥0) (U D E : Finset (Fin 6 → ℤ)) :
    (contactMassOff L β U D E).toReal = ∑ x ∈ D, (∑' u, ∑' v,
      ENNReal.ofReal (interaction L (u - x)) * twoPointOff L β U u v *
        ENNReal.ofReal (attachWeight L E v)).toReal := by
  have h := contactMassOff_eq_sum L β U D E
  rw [h, ENNReal.toReal_sum]
  intro x hx
  refine ne_top_of_le_ne_top (contactMassOff_ne_top L β U D E) ?_
  rw [h]
  exact Finset.single_le_sum (f := fun x => ∑' u, ∑' v,
      ENNReal.ofReal (interaction L (u - x)) * twoPointOff L β U u v *
        ENNReal.ofReal (attachWeight L E v)) (fun _ _ => zero_le) hx

theorem markedContactKernel_one_eq (L : ℕ) (β : ℝ≥0) (D E : Finset (Fin 6 → ℤ)) :
    markedContactKernel L β (fun _ _ _ _ => 1) D E =
      (((contactMassOff L β (D ∪ E) D E).toReal : ℝ) : ℂ) :=
  Auxiliary257.markedContactKernel_one L β D E

set_option linter.unusedVariables false in
/-- Positivity of the transported kernel difference at every translation: for a shape `A` of positive
probability, the backward average of the contact kernels of the earlier subclusters minus the
contact kernel of `A` is real and nonnegative. -/
theorem diff_term_pos {L : ℕ} {βs β : ℝ≥0} (hst : βs < β) :
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
    let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
    let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
    let coeff (s t : ℝ≥0) (A D : Shape) :=
      D.1.card / (A.1.card : ℝ) *
      ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
      ((percolationMeasure L t) {ω | occurs A ω}).toReal
    ∀ A C : Shape, 0 < (percolationMeasure L β) {ω | occurs A ω} →
      ∀ z : Site,
        let Δ := (∑' D, ((coeff βs β A D / D.1.card : ℝ) : ℂ) *
            markedContactKernel L β (fun _ _ _ _ => 1) D.1 (shift C z).1) -
          ((1 / A.1.card : ℝ) : ℂ) * markedContactKernel L β (fun _ _ _ _ => 1) A.1 (shift C z).1
        Δ.im = 0 ∧ 0 ≤ Δ.re := by
  intro Site Shape shift law present occurs coeff A C hA z Δ
  set E := (shift C z).1 with hE
  set U := A.1 ∪ E with hU
  -- the per-site masses off `A ∪ E`
  set y : Site → ℝ := fun x => (∑' u, ∑' v,
      ENNReal.ofReal (interaction L (u - x)) * twoPointOff L β U u v *
        ENNReal.ofReal (attachWeight L E v)).toReal with hy
  set p : ℝ := ((percolationMeasure L β) {ω | occurs A ω}).toReal with hp
  have hp0 : p ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hA.ne', measure_ne_top _ _⟩
  have hcA : (A.1.card : ℝ) ≠ 0 := by exact_mod_cast A.2.card_pos.ne'
  set jr : Shape → ℝ := fun D =>
    ((law βs β) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal with hjr
  have hz : ∀ D, D ∉ Auxiliary118.subs A → coeff βs β A D = 0 := by
    intro D hD
    have h0 := Auxiliary118.j_zero_of_not_subset L βs β A D (mt (Auxiliary118.mem_subs A D).mpr hD)
    simp only [coeff]
    change _ * (Auxiliary118.j L βs β A D).toReal / _ = 0
    rw [h0, ENNReal.toReal_zero, mul_zero, zero_div]
  have hcoeff : ∀ D : Shape, coeff βs β A D / D.1.card = jr D / (A.1.card * p) := by
    intro D
    have hcD : (D.1.card : ℝ) ≠ 0 := by exact_mod_cast D.2.card_pos.ne'
    simp only [coeff, hjr, hp]
    field_simp
  -- the real form of `Δ`
  set κ : Shape → ℝ := fun D => (contactMassOff L β (D.1 ∪ E) D.1 E).toReal with hκ
  have hΔ : Δ = ((∑ D ∈ Auxiliary118.subs A, jr D / (A.1.card * p) * κ D -
      1 / A.1.card * κ A : ℝ) : ℂ) := by
    simp only [Δ]
    rw [tsum_eq_sum (s := Auxiliary118.subs A) (fun D hD => by rw [hz D hD]; simp)]
    simp only [markedContactKernel_one_eq, hcoeff]
    push_cast
    rfl
  -- comparison with the masses off `A ∪ E`
  have hle : ∀ D ∈ Auxiliary118.subs A, ∑ x ∈ D.1, y x ≤ κ D := by
    intro D hD
    have hsub : D.1 ∪ E ⊆ U := Finset.union_subset_union ((Auxiliary118.mem_subs A D).mp hD) le_rfl
    rw [hy, ← contactMassOff_toReal_eq_sum]
    exact ENNReal.toReal_mono (contactMassOff_ne_top _ _ _ _ _)
      (contactMassOff_anti L β hsub D.1 E)
  have hAeq : κ A = ∑ x ∈ A.1, y x := by
    show (contactMassOff L β U A.1 E).toReal = _
    rw [contactMassOff_toReal_eq_sum]
  have hpart := Auxiliary118.partition_expectation (E := ℝ) L hst.le A y
  simp only [smul_eq_mul] at hpart
  have hjr : ∀ D, jr D = (Auxiliary118.j L βs β A D).toReal := fun D => rfl
  have hj0 : ∀ D, 0 ≤ jr D := fun D => ENNReal.toReal_nonneg
  have hp_pos : 0 < p := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
  have hden : 0 < (A.1.card : ℝ) * p := mul_pos (by exact_mod_cast A.2.card_pos) hp_pos
  refine ⟨by rw [hΔ, Complex.ofReal_im], ?_⟩
  rw [hΔ, Complex.ofReal_re, sub_nonneg]
  calc 1 / (A.1.card : ℝ) * κ A
      = (∑ D ∈ Auxiliary118.subs A, jr D * ∑ x ∈ D.1, y x) / (A.1.card * p) := by
        simp only [hjr]
        rw [hpart, hAeq, ← hp]
        field_simp
        rfl
    _ = ∑ D ∈ Auxiliary118.subs A, jr D / (A.1.card * p) * ∑ x ∈ D.1, y x := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun D _ => by ring
    _ ≤ ∑ D ∈ Auxiliary118.subs A, jr D / (A.1.card * p) * κ D :=
        Finset.sum_le_sum fun D hD =>
          mul_le_mul_of_nonneg_left (hle D hD) (div_nonneg (hj0 D) hden.le)

/-- A shape of positive volume-biased weight occurs with positive probability: the weight
charges only the translates of `A`, and every translate occurs with the probability of `A`. -/
theorem occurs_pos_of_weight_pos {L : ℕ} {β : ℝ≥0} :
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    ∀ anchor : Shape → Site,
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
    ∀ A : Shape, 0 < w β A → 0 < (percolationMeasure L β) {ω | occurs A ω} := by
  intro Site Shape shift anchor w occurs A hw
  by_contra hP
  have hP0 : (percolationMeasure L β) {ω | occurs A ω} = 0 := le_zero_iff.mp (not_lt.mp hP)
  have hz : ∀ z, (percolationMeasure L β) {ω | occurs (shift A z) ω} = 0 := fun z =>
    (Auxiliary118.p_shift L β A z).trans hP0
  have hnull := measure_iUnion_null hz
  have hae : (fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) * finLift (fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then (1 : ℝ≥0∞) else 0
      else 0) (cluster ω 0)) =ᵐ[percolationMeasure L β] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ω hω
    by_contra hne
    apply hω
    have hne' := right_ne_zero_of_mul hne
    simp only [finLift] at hne'
    split_ifs at hne' with hfin hC hsh
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨anchor ⟨hfin.toFinset, hC⟩, 0, ?_, ?_⟩
      · have hS : shift A (anchor ⟨hfin.toFinset, hC⟩) = ⟨hfin.toFinset, hC⟩ := by
          rw [← hsh]
          exact (Auxiliary118.shift_add _ _ _).trans (by rw [neg_add_cancel, Auxiliary118.shift_zero])
        rw [hS]
        simpa using mem_cluster_self ω 0
      · have hS : shift A (anchor ⟨hfin.toFinset, hC⟩) = ⟨hfin.toFinset, hC⟩ := by
          rw [← hsh]
          exact (Auxiliary118.shift_add _ _ _).trans (by rw [neg_add_cancel, Auxiliary118.shift_zero])
        rw [hS]
        simp
    all_goals exact absurd rfl hne'
  have hw0 : w β A = 0 := by
    simp only [w, volumeBiased]
    rw [lintegral_congr_ae hae]
    simp
  exact absurd hw0 hw.ne'

end Z6.Auxiliary2341
