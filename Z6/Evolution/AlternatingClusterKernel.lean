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
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import Z6.Bridge.Critical
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.FourierMarkNorm
import Z6.Defs.Sec5
import Z6.Evolution.MarkedAttachmentMeansAux
public import Z6.Evolution.AlternatingClusterKernelAux

/-! Contact sums and changes of anchor for the alternating kernel.
The full-space two-point function dominates the deleted one. Summing this majorant over
translations gives the uniform kernel bound. The anchored weights are obtained by summing the
volume-biased law over the fibers of the representative map. -/

public section

namespace Z6.Auxiliary77

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

abbrev Site := Fin 6 → ℤ
abbrev Shape := {A : Finset Site // A.Nonempty}

/-- All sites reachable from the shape by one displacement in the interaction box. -/
def attachCandidates (L : ℕ) (A : Finset (Fin 6 → ℤ)) : Finset (Fin 6 → ℤ) :=
  open scoped Pointwise in A + Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))

theorem attachWeight_zero_of_notMem (L : ℕ) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (hx : x ∉ attachCandidates L A) :
    attachWeight L A x = 0 := by
  unfold attachWeight
  apply Finset.sum_eq_zero
  intro a ha
  have hbox : x - a ∉
      Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ)) := by
    intro hmem
    apply hx
    unfold attachCandidates
    apply Finset.mem_add.mpr
    refine ⟨a, ha, x - a, hmem, ?_⟩
    simp
  exact Bridge.interaction_eq_zero_of_notMem L (x - a) hbox

theorem contact_rows (L : ℕ) (β : ℝ≥0) (A C : Shape) (x : Site) :
    Summable (fun y => attachWeight L A.1 x *
      (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y) := by
  apply summable_of_ne_finset_zero (s := attachCandidates L C.1)
  intro y hy
  simp [attachWeight_zero_of_notMem L C.1 y hy]

theorem contact_outer (L : ℕ) (β : ℝ≥0) (A C : Shape) :
    Summable (fun x => ∑' y, attachWeight L A.1 x *
      (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y) := by
  apply summable_of_ne_finset_zero (s := attachCandidates L A.1)
  intro x hx
  simp [attachWeight_zero_of_notMem L A.1 x hx]

def shift (A : Shape) (z : Site) : Shape :=
  ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩

def covariant (a : Shape → Site) := ∀ A z, a (shift A z) = a A + z

def rep (a : Shape → Site) (A : Shape) := shift A (-a A)

@[simp] theorem shift_zero (A : Shape) : shift A 0 = A := by
  apply Subtype.ext
  ext x
  simp only [shift, Finset.mem_map, Equiv.toEmbedding_apply]
  change (∃ y ∈ A.1, y + 0 = x) ↔ x ∈ A.1
  simp

theorem shift_shift (A : Shape) (s t : Site) : shift (shift A s) t = shift A (s + t) := by
  apply Subtype.ext
  ext x
  simp only [shift, Finset.mem_map, Equiv.toEmbedding_apply]
  change (∃ y, (∃ a ∈ A.1, a + s = y) ∧ y + t = x) ↔ ∃ a ∈ A.1, a + (s + t) = x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, (add_assoc ..).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a + s, ⟨a, ha, rfl⟩, add_assoc ..⟩

theorem rep_shift {a : Shape → Site} (ha : covariant a) (A : Shape) (s : Site) :
    rep a (shift A s) = rep a A := by
  rw [rep, ha, shift_shift, rep]
  congr 1
  abel

theorem anchor_eq_zero {a : Shape → Site} (ha : covariant a) {A : Shape}
    (hA : rep a A = A) : a A = 0 := by
  calc
    a A = a (rep a A) := congrArg a hA.symm
    _ = 0 := by rw [rep, ha, add_neg_cancel]

theorem phase_inverse (θ : UnitAddTorus (Fin 6)) (a b : Shape → Site)
    (ha : covariant a) (f : Shape → ℂ) (A : Shape) (hA : rep a A = A) :
    mFourier (b A) θ * (mFourier (a (rep b A)) θ * f (rep a (rep b A))) = f A := by
  simp only [show rep b A = shift A (-b A) from rfl]
  rw [rep_shift ha, hA, ha, anchor_eq_zero ha hA, zero_add, ← mul_assoc,
    ← mFourier_add, add_neg_cancel, mFourier_zero]
  simp

theorem attach_shift (L : ℕ) (C : Shape) (y z : Site) :
    attachWeight L (shift C z).1 (y + z) = attachWeight L C.1 y := by
  simp [attachWeight, shift, Finset.sum_map, add_sub_add_right_eq_sub]

theorem off_le (L : ℕ) (β : ℝ≥0) (U : Finset Site) (x y : Site) :
    (twoPointOff L β U x y).toReal ≤ (twoPoint L β (y - x)).toReal := by
  apply ENNReal.toReal_mono (twoPoint_ne_top L β (y - x))
  rw [← Auxiliary13.percolationMeasure_mem_cluster]
  exact measure_mono fun ω h => Auxiliary13.mem_cluster_of_closeAt h.2

noncomputable def contact (L : ℕ) (β : ℝ≥0) (A C : Shape) : ℝ :=
  ∑' x, ∑' y, attachWeight L A.1 x * (twoPointOff L β (A.1 ∪ C.1) x y).toReal *
    attachWeight L C.1 y

theorem contact_nonneg (L : ℕ) (β : ℝ≥0) (A C : Shape) : 0 ≤ contact L β A C :=
  tsum_nonneg fun _ => tsum_nonneg fun _ =>
    mul_nonneg (mul_nonneg (attachWeight_nonneg ..) ENNReal.toReal_nonneg) (attachWeight_nonneg ..)

noncomputable def majorant (L : ℕ) (β : ℝ≥0) (A C : Shape) (z : Site) : ℝ :=
  ∑ x ∈ attachCandidates L A.1, ∑ y ∈ attachCandidates L C.1,
    attachWeight L A.1 x * (twoPoint L β (y + z - x)).toReal * attachWeight L C.1 y

theorem contact_shift_le (L : ℕ) (β : ℝ≥0) (A C : Shape) (z : Site) :
    contact L β A (shift C z) ≤ majorant L β A C z := by
  unfold contact majorant
  rw [tsum_eq_sum (s := attachCandidates L A.1) (fun x hx => by
    simp [attachWeight_zero_of_notMem L A.1 x hx])]
  apply Finset.sum_le_sum
  intro x _
  rw [← (Equiv.addRight z).tsum_eq]
  change (∑' y, attachWeight L A.1 x * _ * attachWeight L (shift C z).1 (y + z)) ≤ _
  simp only [attach_shift]
  rw [tsum_eq_sum (s := attachCandidates L C.1) (fun y hy => by
    simp [attachWeight_zero_of_notMem L C.1 y hy])]
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (off_le ..) (attachWeight_nonneg ..)) (attachWeight_nonneg ..)

theorem sum_shift_tau {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (y x : Site) : HasSum (fun z => (twoPoint L β (y + z - x)).toReal) (chiReal L β) := by
  have h := (summable_twoPoint_toReal hβ).hasSum
  rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L β), tsum_twoPoint, ← chiReal_coe] at h
  have h' := (Equiv.addRight (y - x)).hasSum_iff.mpr h
  simpa only [Function.comp_def, Equiv.coe_addRight, ← add_sub_assoc, add_comm y] using h'

theorem majorant_summable {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Shape) : Summable (majorant L β A C) := by
  apply summable_sum
  intro x _
  apply summable_sum
  intro y _
  exact (((sum_shift_tau hβ y x).summable.mul_left _).mul_right _)

theorem contact_fourier_summable {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (A C : Shape) :
    Summable (fun z => mFourier z θ * (contact L β A (shift C z) : ℂ)) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (majorant_summable hβ A C)
  intro z
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (contact_nonneg ..)]
  exact (mul_le_of_le_one_left (contact_nonneg ..) (Auxiliary23.norm_mFourier_apply_le θ z)).trans
    (contact_shift_le ..)

noncomputable def rawWeight (L : ℕ) (β : ℝ≥0) (a : Shape → Site) (A : Shape) : ℝ≥0∞ :=
  open Classical in volumeBiased L β (finLift fun C =>
    if h : C.Nonempty then if rep a ⟨C, h⟩ = A then 1 else 0 else 0)

noncomputable def weight (L : ℕ) (β : ℝ≥0) (a : Shape → Site) (A : Shape) : ℝ :=
  (rawWeight L β a A).toReal

theorem rawWeight_test {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Shape → Site) (F : Shape → ℝ≥0∞) :
    (∑' A, rawWeight L β a A * F A) =
      volumeBiased L β (finLift fun C => if h : C.Nonempty then F (rep a ⟨C,h⟩) else 0) := by
  classical
  simp only [rawWeight, volumeBiased_eq_tsum hβ, finLift_coe, div_eq_mul_inv]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr
  intro C
  by_cases hC : C.Nonempty
  · simp only [dite_eq_left hC]
    rw [tsum_eq_single (rep a ⟨C,hC⟩)]
    · simp [mul_assoc, mul_comm, mul_left_comm]
    · intro A hA
      simp [Ne.symm hA]
  · simp [hC]

theorem rawWeight_total {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Shape → Site) : ∑' A, rawWeight L β a A = 1 := by
  classical
  have hh := rawWeight_test hβ a (fun _ => 1)
  simp only [mul_one] at hh
  rw [hh, volumeBiased]
  have hEq : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      finLift (fun C => if _ : C.Nonempty then (1 : ℝ≥0∞) else 0) (cluster ω 0)
      ∂percolationMeasure L β) = susceptibility L β := by
    apply lintegral_congr_ae
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have hf := Set.encard_ne_top_iff.1 (ENat.toENNReal_ne_top.1 hω)
    have hn : hf.toFinset.Nonempty := ⟨0, hf.mem_toFinset.mpr (mem_cluster_self ω 0)⟩
    simp [finLift, hf, hn]
  rw [hEq, ENNReal.div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_susceptibility L β)))
    (susceptibility_lt_top hβ).ne]

theorem rawWeight_ne_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Shape → Site) (A : Shape) : rawWeight L β a A ≠ ⊤ := by
  have h := le_tsum (rawWeight L β a) A
  rw [rawWeight_total hβ] at h
  exact ne_top_of_le_ne_top (by simp) h

theorem weight_hasSum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Shape → Site) : HasSum (weight L β a) 1 := by
  have h := ENNReal.summable_toReal (f := rawWeight L β a) (by rw [rawWeight_total hβ]; simp)
  have h' := h.hasSum
  rw [← ENNReal.tsum_toReal_eq (rawWeight_ne_top hβ a), rawWeight_total hβ, ENNReal.toReal_one] at h'
  exact h'

theorem rep_rep {a : Shape → Site} (ha : covariant a) (b : Shape → Site) (A : Shape) :
    rep a (rep b A) = rep a A := rep_shift ha ..

theorem weight_change (L : ℕ) (β : ℝ≥0) (a b : Shape → Site)
    (ha : covariant a) (hb : covariant b) (A : Shape) (hA : rep a A = A) :
    weight L β b (rep b A) = weight L β a A := by
  classical
  unfold weight rawWeight
  congr 3
  funext C
  split_ifs with hC h1 h2 h2 <;> try rfl
  · exact False.elim (h2 (by simpa only [rep_rep ha, hA] using congrArg (rep a) h1))
  · apply False.elim
    exact h1 (by simpa only [rep_rep hb] using congrArg (rep b) h2)

theorem mem_shift (U : Finset Site) (x z : Site) :
    x + z ∈ U.map (Equiv.addRight z).toEmbedding ↔ x ∈ U := by
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.coe_addRight, add_left_inj,
    exists_eq_right]

theorem close_shift (U : Finset Site) (z : Site) (ω : Bond → Bool) :
    closeAt (U.map (Equiv.addRight z).toEmbedding) (shiftConfig z ω) =
      shiftConfig z (closeAt U ω) := by
  classical
  funext e
  obtain ⟨e, rfl⟩ := (bondTranslate z).surjective e
  rw [shiftConfig_apply_bondTranslate]
  have he : (∃ a ∈ U.map (Equiv.addRight z).toEmbedding, a ∈ (bondTranslate z e).1) ↔
      ∃ a ∈ U, a ∈ e.1 := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [bondTranslate_mk, Sym2.mem_iff, and_or_left, exists_or,
        exists_eq_right, mem_shift]
  simp only [closeAt, he, shiftConfig_apply_bondTranslate]

theorem off_shift (L : ℕ) (β : ℝ≥0) (U : Finset Site) (x y z : Site) :
    twoPointOff L β (U.map (Equiv.addRight z).toEmbedding) (x+z) (y+z) = twoPointOff L β U x y := by
  unfold twoPointOff
  rw [← (measurePreserving_shiftConfig L β z).measure_preimage_emb
    (shiftConfig z).measurableEmbedding]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, clusterOff, mem_shift, close_shift,
    add_mem_cluster_shiftConfig_iff]

theorem off_reverse (U : Finset Site) (ω : Bond → Bool) (x y : Site)
    (hy : y ∈ clusterOff U ω x) : x ∈ clusterOff U ω y := by
  refine ⟨?_, (mem_cluster_comm ..).1 hy.2⟩
  have hpath := hy.2
  have hx := hy.1
  change Relation.ReflTransGen _ x y at hpath
  induction hpath with
  | refl => exact hx
  | @tail b c _ hedge _ =>
    obtain ⟨hne, h⟩ := hedge
    intro ht
    simp [closeAt] at h
    exact (h.1 c ht).2 rfl

theorem off_symm (L : ℕ) (β : ℝ≥0) (U : Finset Site) (x y : Site) :
    twoPointOff L β U x y = twoPointOff L β U y x := by
  unfold twoPointOff
  congr 1
  ext ω
  exact ⟨off_reverse U ω x y, off_reverse U ω y x⟩

theorem contact_translate (L : ℕ) (β : ℝ≥0) (A C : Shape) (z : Site) :
    contact L β (shift A z) (shift C z) = contact L β A C := by
  unfold contact
  rw [← (Equiv.addRight z).tsum_eq]
  apply tsum_congr
  intro x
  rw [← (Equiv.addRight z).tsum_eq]
  apply tsum_congr
  intro y
  change attachWeight L (shift A z).1 (x+z) * _ * attachWeight L (shift C z).1 (y+z) = _
  rw [attach_shift, attach_shift]
  change _ * (twoPointOff L β (A.1.map _ ∪ C.1.map _) (x+z) (y+z)).toReal * _ = _
  rw [← Finset.map_union, off_shift]

theorem contact_symm (L : ℕ) (β : ℝ≥0) (A C : Shape) :
    contact L β A C = contact L β C A := by
  classical
  have heq (D E : Shape) : contact L β D E =
      ∑ x ∈ attachCandidates L D.1, ∑ y ∈ attachCandidates L E.1,
        attachWeight L D.1 x * (twoPointOff L β (D.1 ∪ E.1) x y).toReal * attachWeight L E.1 y := by
    unfold contact
    rw [tsum_eq_sum (s := attachCandidates L D.1) (fun x hx => by
      simp [attachWeight_zero_of_notMem L D.1 x hx])]
    apply Finset.sum_congr rfl
    intro x _
    exact tsum_eq_sum fun y hy => by simp [attachWeight_zero_of_notMem L E.1 y hy]
  rw [heq, heq, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.union_comm, off_symm L β _ x y]
  ring

theorem attach_total {L : ℕ} (hL : 1 ≤ L) (A : Shape) :
    ∑ x ∈ attachCandidates L A.1, attachWeight L A.1 x = (A.1.card : ℝ) := by
  rw [← tsum_eq_sum (L := .unconditional _) (fun x hx => attachWeight_zero_of_notMem L A.1 x hx)]
  unfold attachWeight
  have hs (a : Site) : Summable (fun x => interaction L (x-a)) :=
    (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)
  rw [Summable.tsum_finsetSum (fun a _ => hs a)]
  have h (a : Site) : ∑' x, interaction L (x - a) = 1 := by
    change (∑' x, interaction L ((Equiv.subRight a) x)) = 1
    rw [(Equiv.subRight a).tsum_eq (interaction L), Bridge.interaction_eq_boxStep,
      PercLib.Analysis.tsum_boxStep (by decide) hL]
  simp [h]

theorem majorant_total {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Shape) : ∑' z, majorant L β A C z = chiReal L β * A.1.card * C.1.card := by
  have h (x y : Site) := ((sum_shift_tau hβ y x).mul_left
    (attachWeight L A.1 x)).mul_right (attachWeight L C.1 y)
  unfold majorant
  rw [Summable.tsum_finsetSum (fun x _ => summable_sum fun y _ => (h x y).summable)]
  simp_rw [Summable.tsum_finsetSum (fun y _ => (h _ y).summable), (h _ _).tsum_eq,
    ← Finset.mul_sum, attach_total hL]
  rw [← Finset.sum_mul, ← Finset.sum_mul, attach_total hL]
  ring

noncomputable def kernel (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (A C : Shape) : ℂ :=
  ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)⁻¹ *
    ∑' z : Site, mFourier z θ * (contact L β A (shift C z) : ℂ)

theorem kernel_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (A C : Shape) :
    ‖kernel L β θ A C‖ ≤ |(flowG L β ^ 2 * chiReal L β)⁻¹| * chiReal L β := by
  have hnorm (z : Site) : ‖mFourier z θ * (contact L β A (shift C z) : ℂ)‖ ≤ majorant L β A C z := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (contact_nonneg ..)]
    exact (mul_le_of_le_one_left (contact_nonneg ..) (Auxiliary23.norm_mFourier_apply_le θ z)).trans
      (contact_shift_le ..)
  have hh := (majorant_summable hβ A C).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  have hb := (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum hnorm (majorant_summable hβ A C))
  rw [majorant_total hL hβ] at hb
  rw [kernel, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (abs_nonneg _))).trans_eq
  have hA : (0 : ℝ) < A.1.card := Nat.cast_pos.mpr A.2.card_pos
  have hC : (0 : ℝ) < C.1.card := Nat.cast_pos.mpr C.2.card_pos
  rw [abs_mul, abs_mul, abs_of_pos hA, abs_of_pos hC, abs_inv, mul_inv_rev, mul_inv_rev]
  field_simp

theorem kernel_translate (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (A C : Shape) (s t : Site) :
    kernel L β θ (shift A s) (shift C t) = mFourier (s - t) θ * kernel L β θ A C := by
  unfold kernel
  simp only [shift, Finset.card_map]
  rw [mul_left_comm]
  congr 1
  rw [← tsum_mul_left]
  rw [← (Equiv.addRight (s - t)).tsum_eq]
  apply tsum_congr
  intro z
  change mFourier (z + (s-t)) θ * (contact L β (shift A s) (shift (shift C t) (z+(s-t))) : ℂ) = _
  rw [shift_shift, show t + (z + (s-t)) = z+s by abel, ← shift_shift, contact_translate,
    mFourier_add]
  ring_nf
  rfl

theorem kernel_hermitian (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (A C : Shape) :
    conj (kernel L β θ C A) = kernel L β θ A C := by
  unfold kernel
  rw [map_mul, map_inv₀, Complex.conj_ofReal, mul_right_comm (flowG L β ^ 2 * chiReal L β),
    Complex.conj_tsum]
  congr 1
  rw [← (Equiv.neg Site).tsum_eq]
  apply tsum_congr
  intro z
  change conj (mFourier (-z) θ * (contact L β C (shift A (-z)) : ℂ)) = _
  rw [map_mul, ← mFourier_neg, neg_neg, Complex.conj_ofReal, contact_symm,
    ← contact_translate L β (shift A (-z)) C z, shift_shift, neg_add_cancel, shift_zero]

theorem phase_norm (θ : UnitAddTorus (Fin 6)) (z : Site) : ‖mFourier z θ‖ = 1 := by
  have h : conj (mFourier z θ) * mFourier z θ = 1 := by
    rw [← mFourier_neg, ← mFourier_add, neg_add_cancel, mFourier_zero]
    rfl
  have hn := congrArg norm h
  rw [norm_mul, Complex.norm_conj, norm_one] at hn
  nlinarith [norm_nonneg (mFourier z θ)]

theorem mark_translate (θ : UnitAddTorus (Fin 6)) (A : Shape) (z : Site) :
    fourierMark θ ((shift A z).1 : Set Site) = mFourier z θ * fourierMark θ (A.1 : Set Site) := by
  simp only [fourierMark, Set.encard_coe_eq_coe_finsetCard, shift, Finset.card_map,
    Finset.tsum_subtype' _ (fun x => mFourier x θ), Finset.sum_map, Equiv.toEmbedding_apply,
    Equiv.coe_addRight, mFourier_add, ← Finset.sum_mul]
  ring

noncomputable def markUnit (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (A : Shape) : ℂ :=
  fourierMark θ (A.1 : Set Site) / (Real.sqrt (phi L β θ) : ℂ)

theorem unit_hasSum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (hp : 0 < phi L β θ)
    (hm : volumeBiasedReal L β (fun A => ‖fourierMark θ A‖ ^ 2) = phi L β θ)
    (a : Shape → Site) : HasSum (fun A => weight L β a A * ‖markUnit L β θ A‖^2) 1 := by
  classical
  let F := fun A : Shape => ENNReal.ofReal (‖fourierMark θ (A.1 : Set Site)‖ ^ 2)
  have hh := rawWeight_test hβ a F
  have heq : (∑' A, rawWeight L β a A * F A).toReal = phi L β θ := by
    rw [hh, ← hm, Auxiliary49.volumeBiasedReal_eq_toReal hβ _ (fun _ => sq_nonneg _)]
    congr 1
    rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ]
    congr 1
    apply tsum_congr
    intro C
    rw [finLift_coe]
    by_cases hC : C.Nonempty
    · simp only [dite_eq_left hC, F, rep, mark_translate, norm_mul, phase_norm, one_mul]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hC
      simp
  have hnt : (∑' A, rawWeight L β a A * F A) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at heq
    exact hp.ne heq
  have hs := (ENNReal.summable_toReal hnt).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun A => ENNReal.mul_ne_top (rawWeight_ne_top hβ a A)
    ENNReal.ofReal_ne_top), heq] at hs
  have hh' := hs.div_const (phi L β θ)
  rw [div_self hp.ne'] at hh'
  apply hh'.congr_fun
  intro A
  simp only [weight, markUnit, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hp.le, F, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), mul_div_assoc]

theorem weight_zero {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {a : Shape → Site} (ha : covariant a) (A : Shape) (hA : rep a A ≠ A) :
    weight L β a A = 0 := by
  classical
  have hne (C : Shape) : rep a C ≠ A := by
    rintro rfl
    exact hA (rep_rep ha a C)
  simp only [weight, rawWeight, volumeBiased_eq_tsum hβ, finLift_coe]
  have hx (C : Finset Site) : (if h : C.Nonempty then if rep a ⟨C,h⟩ = A then
      (1 : ℝ≥0∞) else 0 else 0) = 0 := by split <;> simp [hne]
  simp [hx]

def fixedEquiv {a b : Shape → Site} (ha : covariant a) (hb : covariant b) :
    {A // rep a A = A} ≃ {A // rep b A = A} where
  toFun A := ⟨rep b A.1, rep_rep hb b _⟩
  invFun A := ⟨rep a A.1, rep_rep ha a _⟩
  left_inv A := Subtype.ext ((rep_rep ha b _).trans A.2)
  right_inv A := Subtype.ext ((rep_rep hb a _).trans A.2)

theorem transport_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {a b : Shape → Site} (ha : covariant a) (hb : covariant b)
    {F G : Shape → E} {v : E} (hF : HasSum F v)
    (hzF : ∀ A, rep a A ≠ A → F A = 0) (hzG : ∀ A, rep b A ≠ A → G A = 0)
    (heq : ∀ A, rep a A = A → G (rep b A) = F A) : HasSum G v := by
  have h1 : Function.support F ⊆ {A | rep a A = A} := Function.support_subset_iff'.2 hzF
  have h2 : Function.support G ⊆ {A | rep b A = A} := Function.support_subset_iff'.2 hzG
  apply (hasSum_subtype_iff_of_support_subset h2).mp
  apply (fixedEquiv ha hb).hasSum_iff.mp
  apply ((hasSum_subtype_iff_of_support_subset h1).mpr hF).congr_fun
  intro A
  exact heq A A.2

noncomputable def relocate (θ : UnitAddTorus (Fin 6)) (a : Shape → Site)
    (f : Shape → ℂ) (A : Shape) := mFourier (a A) θ * f (rep a A)

theorem relocate_norm {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {a b : Shape → Site} (ha : covariant a) (hb : covariant b)
    {f : Shape → ℂ} (hf : sqIntegrable (weight L β a) f) :
    HasSum (fun A => weight L β b A * ‖relocate θ a f A‖^2)
      (∑' A, weight L β a A * ‖f A‖^2) := by
  apply transport_sum ha hb hf.hasSum
  · intro A hA
    simp [weight_zero hβ ha A hA]
  · intro A hA
    simp [weight_zero hβ hb A hA]
  · intro A hA
    rw [weight_change L β a b ha hb A hA, relocate, norm_mul, phase_norm, one_mul,
      rep_rep ha, hA]

theorem relocate_operate {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {a b : Shape → Site} (ha : covariant a) (hb : covariant b)
    {f : Shape → ℂ} (hf : sqIntegrable (weight L β a) f) (A : Shape) :
    operate (weight L β b) (kernel L β θ) (relocate θ a f) A =
      relocate θ a (operate (weight L β a) (kernel L β θ) f) A := by
  have hs := ((row_abs (w := weight L β a) (fun _ => ENNReal.toReal_nonneg) (weight_hasSum hβ a) (kernel_bound hL hβ θ)
    hf (rep a A)).of_norm.hasSum.mul_left (mFourier (a A) θ))
  apply HasSum.tsum_eq
  apply transport_sum ha hb hs
  · intro C hC
    simp [weight_zero hβ ha C hC]
  · intro C hC
    simp [weight_zero hβ hb C hC]
  · intro C hC
    rw [weight_change L β a b ha hb C hC, relocate, rep_rep ha, hC]
    have hphase : a (rep b C) = -b C := by rw [rep, ha, anchor_eq_zero ha hC, zero_add]
    have hker := kernel_translate L β θ (rep a A) C (a A) (-b C)
    have hr : shift (rep a A) (a A) = A := by rw [rep, shift_shift, neg_add_cancel, shift_zero]
    rw [hr] at hker
    change _ * kernel L β θ A (shift C (-b C)) * _ = _
    rw [hker, hphase]
    have hm : mFourier (a A - -b C) θ * mFourier (-b C) θ = mFourier (a A) θ := by
      rw [← mFourier_add, sub_add_cancel]
    linear_combination (weight L β a C : ℂ) * kernel L β θ (rep a A) C * f C * hm

end Z6.Auxiliary77

namespace Z6

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

/-- Conditional form of the alternating cluster kernel. -/
theorem alternating_cluster_kernel_of_inputs
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (_hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (h_fourier_mark_norm : ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)),
    volumeBiasedReal L β (fun A =>
        ‖(((A.encard : ℝ≥0∞).toReal : ℂ))⁻¹ * ∑' x : A, mFourier (x : Fin 6 → ℤ) θ‖ ^ 2) =
      phi L β θ)
    (h_phi_bounds : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)),
    0 ≤ phi L β θ ∧ phi L β θ ≤ 1 ∧ 0 < Real.exp (-(β : ℝ)) / chiReal L β ∧
      Real.exp (-(β : ℝ)) / chiReal L β ≤ phi L β θ)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift : Shape → Site → Shape := fun A z =>
      ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let covariant := fun a : Shape → Site => ∀ A z, a (shift A z) = a A + z
    let rep := fun (a : Shape → Site) A => shift A (-a A)
    let weight := fun (a : Shape → Site) (A : Shape) =>
      (volumeBiased L β (finLift fun C =>
        if h : C.Nonempty then if rep a ⟨C, h⟩ = A then 1 else 0 else 0)).toReal
    let contact := fun (A C : Shape) =>
      ∑' u : Site, ∑' v : Site, attachWeight L A.1 u *
        (twoPointOff L β (A.1 ∪ C.1) u v).toReal * attachWeight L C.1 v
    let kernel := fun (A C : Shape) =>
      ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)⁻¹ *
        ∑' z : Site, mFourier z θ * (contact A (shift C z) : ℂ)
    let l2 := fun a (f : Shape → ℂ) => Summable (fun A => weight a A * ‖f A‖ ^ 2)
    let inner := fun a (f g : Shape → ℂ) => ∑' A, (weight a A : ℂ) * conj (f A) * g A
    let B := fun a (f : Shape → ℂ) A => ∑' C, (weight a C : ℂ) * kernel A C * f C
    let X := fun A : Shape => fourierMark θ (A.1 : Set Site)
    let u := fun A => X A / (Real.sqrt (phi L β θ) : ℂ)
    let project := fun a f A => u A * inner a u f
    (∀ A C, (∀ x : Site, Summable (fun y => attachWeight L A.1 x *
        (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y)) ∧
      Summable (fun x : Site => ∑' y : Site, attachWeight L A.1 x *
        (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y) ∧
      Summable (fun z : Site => mFourier z θ * (contact A (shift C z) : ℂ))) ∧
    (∀ a, covariant a →
      Summable (weight a) ∧ (∑' A, weight a A) = 1 ∧ l2 a u ∧ inner a u u = 1 ∧
      (∀ f, l2 a f → l2 a (B a f) ∧
        ∀ A, Summable (fun C => (weight a C : ℂ) * kernel A C * f C)) ∧
      (∃ M > (0 : ℝ), ∀ f, l2 a f →
        (∑' A, weight a A * ‖B a f A‖ ^ 2) ≤ M * ∑' A, weight a A * ‖f A‖ ^ 2) ∧
      (∀ f g, l2 a f → l2 a g →
        Summable (fun A => (weight a A : ℂ) * conj (f A) * B a g A) ∧
        Summable (fun A => (weight a A : ℂ) * conj (B a f A) * g A) ∧
        inner a f (B a g) = inner a (B a f) g) ∧
      ∀ f, l2 a f →
        Summable (fun A => (weight a A : ℂ) * conj (u A) * f A) ∧
        l2 a (project a f) ∧ inner a u (f - project a f) = 0) ∧
    ∀ a b, covariant a → covariant b →
      let U := fun (f : Shape → ℂ) A => mFourier (a A) θ * f (rep a A)
      let V := fun (g : Shape → ℂ) A => mFourier (b A) θ * g (rep b A)
      (∀ A, rep a A = A → weight b (rep b A) = weight a A) ∧
      (∀ f A, rep a A = A → V (U f) A = f A) ∧
      (∀ g A, rep b A = A → U (V g) A = g A) ∧
      ∀ f, l2 a f → l2 b (U f) ∧ inner b (U f) (U f) = inner a f f ∧
        (∀ A, rep b A = A → B b (U f) A = U (B a f) A) := by
  classical
  have _hcond := h_cluster_conditioning_indep
  dsimp only
  have hbound := Auxiliary77.kernel_bound hL hβ θ
  have hw (a : Auxiliary77.Shape → Auxiliary77.Site) := Auxiliary77.weight_hasSum hβ a
  have hn (a : Auxiliary77.Shape → Auxiliary77.Site) (A : Auxiliary77.Shape) : 0 ≤ Auxiliary77.weight L β a A :=
    ENNReal.toReal_nonneg
  have hp := h_phi_bounds L hL β hβ θ
  have hu (a : Auxiliary77.Shape → Auxiliary77.Site) := Auxiliary77.unit_hasSum hβ θ (hp.2.2.1.trans_le hp.2.2.2)
    (h_fourier_mark_norm L β hβ θ) a
  refine ⟨fun A C => ⟨Auxiliary77.contact_rows L β A C, Auxiliary77.contact_outer L β A C,
    Auxiliary77.contact_fourier_summable hβ θ A C⟩, ?_, ?_⟩
  · intro a _
    have hunit : Auxiliary77.pairing (Auxiliary77.weight L β a) (Auxiliary77.markUnit L β θ) (Auxiliary77.markUnit L β θ) = 1 := by
      rw [Auxiliary77.pairing_self, (hu a).tsum_eq, Complex.ofReal_one]
    have ho := fun f (hf : Auxiliary77.sqIntegrable (Auxiliary77.weight L β a) f) =>
      Auxiliary77.output_l2_bound (hn a) (hw a) hbound hf
    refine ⟨(hw a).summable, (hw a).tsum_eq, (hu a).summable, hunit, ?_, ?_, ?_, ?_⟩
    · intro f hf
      exact ⟨(ho f hf).1, fun A => (Auxiliary77.row_abs (hn a) (hw a) hbound hf A).of_norm⟩
    · exact ⟨_, by positivity, fun f hf => (ho f hf).2⟩
    · intro f g hf hg
      exact ⟨Auxiliary77.pair_abs (hn a) hf (ho g hg).1, Auxiliary77.pair_abs (hn a) (ho f hf).1 hg,
        Auxiliary77.pair_operator (hn a) (hw a) hbound hf hg (Auxiliary77.kernel_hermitian L β θ)⟩
    · intro f hf
      exact ⟨Auxiliary77.pair_abs (hn a) (hu a).summable hf,
        Auxiliary77.project_orthogonal (hn a) (hu a).summable hunit hf⟩
  · intro a b ha hb
    refine ⟨Auxiliary77.weight_change L β a b ha hb, Auxiliary77.phase_inverse θ a b ha,
      Auxiliary77.phase_inverse θ b a hb, ?_⟩
    intro f hf
    have hnorm := Auxiliary77.relocate_norm hβ θ ha hb hf
    refine ⟨hnorm.summable, ?_, fun A _ => Auxiliary77.relocate_operate hL hβ θ ha hb hf A⟩
    change Auxiliary77.pairing _ (Auxiliary77.relocate θ a f) (Auxiliary77.relocate θ a f) = Auxiliary77.pairing _ f f
    rw [Auxiliary77.pairing_self, Auxiliary77.pairing_self]
    exact congrArg Complex.ofReal hnorm.tsum_eq

end Z6
