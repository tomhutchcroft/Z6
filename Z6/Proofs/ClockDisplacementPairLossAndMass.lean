module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.FlowVariables
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import PercLib.Probability.MassTransport

/-!
# The displacement pair loss and its stopped mass bound

The finiteness of the pair loss is the argument of `RankOnePathDeficitLossIdentities`.
-/

public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary638

section Copied
open Set Classical

private theorem tsum_interaction_le_one (L : ℕ) :
    ∑' b : Fin 6 → ℤ, ENNReal.ofReal (interaction L b) ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [interaction]
  · rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L) (Bridge.summable_interaction L),
      Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) hL]
    simp

private theorem tsum_interaction_sub_le_one (L : ℕ) (a : Fin 6 → ℤ) :
    ∑' b : Fin 6 → ℤ, ENNReal.ofReal (interaction L (b - a)) ≤ 1 :=
  ((Equiv.subRight a).tsum_eq (fun b : Fin 6 → ℤ => ENNReal.ofReal (interaction L b))).trans_le
    (tsum_interaction_le_one L)

private theorem mergeRate_le_encard (L : ℕ) (A B : Set (Fin 6 → ℤ)) :
    mergeRate L A B ≤ (A.encard : ℝ≥0∞) := by
  calc mergeRate L A B ≤ ∑' _a : A, (1 : ℝ≥0∞) := by
        refine tsum_le_tsum fun a => ?_
        refine le_trans ?_ (tsum_interaction_sub_le_one L a)
        exact tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun b : Fin 6 → ℤ => ENNReal.ofReal (interaction L (b - a)))
    _ = _ := by simp

private noncomputable def gAt (L : ℕ) (ω : Bond → Bool) (y : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' b, ENNReal.ofReal (interaction L (b - y)) * ((cluster ω b).encard : ℝ≥0∞)

private theorem tsum_mergeRate_cluster (L : ℕ) (ω : Bond → Bool) (A : Set (Fin 6 → ℤ)) :
    ∑' y, mergeRate L A (cluster ω y) = ∑' a : A, gAt L ω a := by
  unfold mergeRate gAt
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  have : ∀ y, ∑' b : cluster ω y, ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a)) =
      ∑' b, (cluster ω y).indicator (fun b => ENNReal.ofReal (interaction L (b - a))) b := fun y =>
    tsum_subtype (cluster ω y) (fun b : Fin 6 → ℤ => ENNReal.ofReal (interaction L (b - a)))
  simp_rw [this]
  rw [tsum_comm]
  refine tsum_congr fun b => ?_
  have h : ∀ y, (b ∈ cluster ω y) = (y ∈ cluster ω b) := fun y => propext (mem_cluster_comm ω y b)
  simp only [Set.indicator, h]
  have := tsum_subtype (cluster ω b) (fun _ => ENNReal.ofReal (interaction L (b - a)))
  simp only [Set.indicator] at this
  rw [← this, ENNReal.tsum_set_const, mul_comm]

private theorem measurable_encard_at (x : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => ((cluster ω x).encard : ℝ≥0∞) :=
  Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)

private theorem measurable_gAt (L : ℕ) (y : Fin 6 → ℤ) : Measurable fun ω => gAt L ω y :=
  Measurable.tsum fun b => measurable_const.mul (measurable_encard_at b)

private noncomputable def tAt (L p : ℕ) (ω : Bond → Bool) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
  ((cluster ω x).encard : ℝ≥0∞) ^ p * (if y ∈ cluster ω x then gAt L ω y else 0)

private theorem transport_gAt (L : ℕ) (β : ℝ≥0) (p : ℕ) :
    ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ p * ∑' a : cluster ω 0, gAt L ω a
        ∂percolationMeasure L β =
      ∫⁻ ω, gAt L ω 0 * ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 1) ∂percolationMeasure L β := by
  have hinv : ∀ ω z x y, tAt L p (shiftConfig z ω) (z + x) (z + y) = tAt L p ω x y := by
    intro ω z x y
    have hi := add_left_injective z
    have hg : gAt L (shiftConfig z ω) (y + z) = gAt L ω y := by
      unfold gAt
      rw [← (Equiv.addRight z).tsum_eq]
      refine tsum_congr fun b => ?_
      simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub, cluster_shiftConfig,
        hi.encard_image]
    simp only [tAt, add_comm z, cluster_shiftConfig, hi.encard_image, hi.mem_set_image, hg]
  have h := PercLib.Probability.lintegral_mass_transport_add (fun z ω => shiftConfig z ω)
    (fun z => measurePreserving_shiftConfig L β z) (tAt L p)
    (fun x y => (measurable_encard_at x).pow_const p |>.mul
      (Measurable.ite (Bridge.measurable_cluster x (measurableSet_mem _)) (measurable_gAt L y)
        measurable_const)) hinv
  have hout : ∀ ω, ∑' y, tAt L p ω 0 y =
      ((cluster ω 0).encard : ℝ≥0∞) ^ p * ∑' a : cluster ω 0, gAt L ω a := by
    intro ω
    simp only [tAt, ENNReal.tsum_mul_left]
    congr 1
    have := tsum_subtype (cluster ω 0) (gAt L ω)
    simp only [Set.indicator] at this
    exact this.symm
  have hin : ∀ ω, ∑' x, tAt L p ω x 0 = gAt L ω 0 * ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 1) := by
    intro ω
    have : ∀ x, tAt L p ω x 0 = (cluster ω 0).indicator
        (fun _ => ((cluster ω 0).encard : ℝ≥0∞) ^ p * gAt L ω 0) x := by
      intro x
      by_cases hx : x ∈ cluster ω 0
      · have hx' : 0 ∈ cluster ω x := (mem_cluster_comm ω 0 x).1 hx
        simp [tAt, hx, cluster_eq_of_mem hx, mem_cluster_self]
      · have hx' : 0 ∉ cluster ω x := fun h => hx ((mem_cluster_comm ω 0 x).2 h)
        simp [tAt, hx, hx']
    simp_rw [this]
    rw [← tsum_subtype (cluster ω 0) (fun _ => ((cluster ω 0).encard : ℝ≥0∞) ^ p * gAt L ω 0),
      ENNReal.tsum_set_const]
    ring
  simp only [hout, hin] at h
  exact h

private theorem young_enn (x y : ℝ≥0∞) (p : ℕ) : x * y ^ (p + 1) ≤ x ^ (p + 2) + y ^ (p + 2) := by
  rcases le_total x y with h | h
  · exact le_add_left (calc x * y ^ (p + 1) ≤ y * y ^ (p + 1) := by gcongr
      _ = y ^ (p + 2) := by ring)
  · exact le_add_right (calc x * y ^ (p + 1) ≤ x * x ^ (p + 1) := by gcongr
      _ = x ^ (p + 2) := by ring)

private theorem rowSum_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    ∫⁻ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      (B.1.encard : ℝ≥0∞) * (((cluster ω 0).encard : ℝ≥0∞) ^ p * mergeRate L (cluster ω 0) B.1)
        ∂percolationMeasure L β < ⊤ := by
  have hm : volumeMoment L β (p + 2) < ⊤ := volumeMoment_lt_top hβ _
  have hb : ∀ b, ∫⁻ ω, ((cluster ω b).encard : ℝ≥0∞) * ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 1)
      ∂percolationMeasure L β ≤ 2 * volumeMoment L β (p + 2) := by
    intro b
    calc _ ≤ ∫⁻ ω, (((cluster ω b).encard : ℝ≥0∞) ^ (p + 2) +
          ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 2)) ∂percolationMeasure L β :=
          lintegral_mono fun ω => young_enn _ _ p
      _ = _ := by
        rw [lintegral_add_left ((measurable_encard_at b).pow_const _)]
        have h := lintegral_cluster_add L β 0 b (fun C => (C.encard : ℝ≥0∞) ^ (p + 2))
        simp only [zero_add, (add_left_injective b).encard_image] at h
        rw [h, two_mul]
        rfl
  calc _ ≤ ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ p * ∑' a : cluster ω 0, gAt L ω a
        ∂percolationMeasure L β := by
        refine lintegral_mono fun ω => ?_
        rw [← tsum_mergeRate_cluster, ← ENNReal.tsum_mul_left]
        calc _ = ∑' y, if cluster ω y = cluster ω 0 then 0 else
              ((cluster ω 0).encard : ℝ≥0∞) ^ p * mergeRate L (cluster ω 0) (cluster ω y) :=
              (Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0) (fun B =>
                ((cluster ω 0).encard : ℝ≥0∞) ^ p * mergeRate L (cluster ω 0) B)).symm
          _ ≤ _ := by
            refine tsum_le_tsum fun y => ?_
            split_ifs <;> first | exact bot_le | exact le_rfl
    _ = ∫⁻ ω, ∑' b, ENNReal.ofReal (interaction L (b - 0)) *
          (((cluster ω b).encard : ℝ≥0∞) * ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 1))
        ∂percolationMeasure L β := by
        rw [transport_gAt]
        refine lintegral_congr fun ω => ?_
        simp only [gAt, ← ENNReal.tsum_mul_right, mul_assoc]
    _ = ∑' b, ENNReal.ofReal (interaction L (b - 0)) *
          ∫⁻ ω, ((cluster ω b).encard : ℝ≥0∞) * ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 1)
            ∂percolationMeasure L β := by
        have hmeas : ∀ b, AEMeasurable (fun ω : Bond → Bool =>
            ENNReal.ofReal (interaction L (b - 0)) * (((cluster ω b).encard : ℝ≥0∞) *
              ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 1))) (percolationMeasure L β) := fun b =>
          (measurable_const.mul ((measurable_encard_at b).mul
            ((measurable_encard_at 0).pow_const _))).aemeasurable
        rw [lintegral_tsum hmeas]
        exact tsum_congr fun b => lintegral_const_mul _
          ((measurable_encard_at b).mul ((measurable_encard_at 0).pow_const _))
    _ ≤ ∑' b, ENNReal.ofReal (interaction L (b - 0)) * (2 * volumeMoment L β (p + 2)) :=
        tsum_le_tsum fun b => by gcongr; exact hb b
    _ ≤ 1 * (2 * volumeMoment L β (p + 2)) := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left (tsum_interaction_sub_le_one L 0) _
    _ < ⊤ := by
        rw [one_mul]
        exact ENNReal.mul_lt_top (by simp) hm

private theorem lossP_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    lossP L β < ⊤ := by
  have h := Auxiliary45.lintegral_pair_row_eq_rootBracket hβ (fun A B => mergeRate L A B)
  have e : lossP L β = rootBracket L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        ((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1) * mergeRate L A B.1) := by
    unfold lossP
    congr 1
    funext ω A
    exact tsum_congr fun B => by simp only [pow_two, mul_assoc]
  rw [e, ← h]
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (rowSum_lt_top hβ 1)
  refine tsum_le_tsum fun B => ?_
  calc _ = (B.1.encard : ℝ≥0∞) * (mergeRate L (cluster ω 0) B.1 * mergeRate L (cluster ω 0) B.1) := by ring
    _ ≤ _ := by
      rw [pow_one]
      gcongr
      exact mergeRate_le_encard L _ _

/-- The site summand: zero when `y` and `y + z` share a cluster, else the squared merge rate. -/
private noncomputable def dispTerm (L : ℕ) (z : Fin 6 → ℤ) (ω : Bond → Bool) (y : Fin 6 → ℤ) :
    ℝ≥0∞ := by
  classical
  exact if cluster ω y = cluster ω (y + z) then 0
    else mergeRate L (cluster ω y) (cluster ω (y + z)) ^ 2

private theorem measurable_dispTerm (L : ℕ) (z y : Fin 6 → ℤ) :
    Measurable fun ω => dispTerm L z ω y := by
  classical
  have hmr : Measurable fun ω : Bond → Bool =>
      mergeRate L (cluster ω y) (cluster ω (y + z)) :=
    (Auxiliary282.measurable_mergeRate L).comp
      ((Bridge.measurable_cluster y).prodMk (Bridge.measurable_cluster (y + z)))
  have hevent : {ω : Bond → Bool | cluster ω y = cluster ω (y + z)} =
      {ω | (y + z) ∈ cluster ω y} := by
    ext ω
    constructor
    · intro h
      change cluster ω y = cluster ω (y + z) at h
      change (y + z) ∈ cluster ω y
      rw [h]
      exact mem_cluster_self ω _
    · intro h
      change (y + z) ∈ cluster ω y at h
      change cluster ω y = cluster ω (y + z)
      exact (cluster_eq_of_mem h).symm
  have hm : MeasurableSet {ω : Bond → Bool | cluster ω y = cluster ω (y + z)} := by
    rw [hevent]
    exact Bridge.measurable_cluster y (measurableSet_mem _)
  unfold dispTerm
  exact Measurable.ite hm measurable_const (hmr.pow_const 2)

/-- Pointwise: the root bracket integrand of `lossPDisp`, as a sum over the root cluster. -/
private theorem disp_inner_eq (L : ℕ) (z : Fin 6 → ℤ) (ω : Bond → Bool) :
    (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      mergeRate L (cluster ω 0) B ^ 2 *
        ∑' u : cluster ω 0, ∑' v : (B : Set (Fin 6 → ℤ)),
          if (v : Fin 6 → ℤ) - u = z then (1 : ℝ≥0∞) else 0) =
      ∑' u : cluster ω 0, dispTerm L z ω u := by
  classical
  have h1 : ∀ (B : Set (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
      (∑' v : B, if (v : Fin 6 → ℤ) - u = z then (1 : ℝ≥0∞) else 0) =
        if u + z ∈ B then 1 else 0 := by
    intro B u
    rw [tsum_subtype B (fun v : Fin 6 → ℤ => if v - u = z then (1 : ℝ≥0∞) else 0)]
    rw [tsum_eq_single (u + z)]
    · by_cases h : u + z ∈ B <;> simp [Set.indicator, h]
    · intro v hv
      have : v - u ≠ z := fun h => hv (by rw [← h]; abel)
      simp [Set.indicator, this]
  simp_rw [h1]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun u => ?_
  have hu : cluster ω u = cluster ω 0 := cluster_eq_of_mem (u.2)
  unfold dispTerm
  rw [hu]
  by_cases h : cluster ω (u + z) = cluster ω 0
  · simp only [h.symm, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun B => ?_
    have hB : (u + z : Fin 6 → ℤ) ∉ (B : Set (Fin 6 → ℤ)) := by
      intro hm
      obtain ⟨x, hx⟩ := B.2.1
      have := cluster_eq_of_mem (hx ▸ hm : u + z ∈ cluster ω x)
      exact B.2.2 (by rw [← hx, ← this, h])
    simp [hB]
  · simp only [show ¬ cluster ω 0 = cluster ω (u + z) from fun h' => h h'.symm, ↓reduceIte]
    rw [tsum_eq_single ⟨cluster ω (u + z), ⟨_, rfl⟩, h⟩]
    · simp [mem_cluster_self]
    · intro B hB
      have hB' : (u + z : Fin 6 → ℤ) ∉ (B : Set (Fin 6 → ℤ)) := by
        intro hm
        obtain ⟨x, hx⟩ := B.2.1
        have := cluster_eq_of_mem (hx ▸ hm : u + z ∈ cluster ω x)
        exact hB (Subtype.ext (by rw [← hx, ← this]))
      simp [hB']

private theorem dispTerm_shift (L : ℕ) (z a : Fin 6 → ℤ) (ω : Bond → Bool) (y : Fin 6 → ℤ) :
    dispTerm L z (shiftConfig a ω) (a + y) = dispTerm L z ω y := by
  classical
  have hi : Function.Injective (fun x : Fin 6 → ℤ => x + a) := add_left_injective a
  have e1 : cluster (shiftConfig a ω) (a + y) = (· + a) '' cluster ω y := by
    rw [add_comm a y, cluster_shiftConfig]
  have e2 : cluster (shiftConfig a ω) (a + y + z) = (· + a) '' cluster ω (y + z) := by
    rw [show a + y + z = y + z + a by abel, cluster_shiftConfig]
  unfold dispTerm
  rw [e1, e2, Auxiliary45.mergeRate_shift]
  simp only [hi.image_injective.eq_iff]

/-- Re-rooting of the displacement loss at the first marked site (mass transport). -/
private theorem lossPDisp_eq_lintegral {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Fin 6 → ℤ) :
    lossPDisp L β z = ∫⁻ ω, dispTerm L z ω 0 ∂percolationMeasure L β := by
  classical
  let t : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ := fun ω x y =>
    if y ∈ cluster ω x then dispTerm L z ω y / ((cluster ω x).encard : ℝ≥0∞) else 0
  have ht : ∀ x y, Measurable fun ω => t ω x y := by
    intro x y
    exact Measurable.ite (Bridge.measurable_cluster x (measurableSet_mem y))
      ((measurable_dispTerm L z y).div (Bridge.measurable_coe_encard.comp
        (Bridge.measurable_cluster x))) measurable_const
  have hinv : ∀ ω a x y, t (shiftConfig a ω) (a + x) (a + y) = t ω x y := by
    intro ω a x y
    have hi : Function.Injective (fun x : Fin 6 → ℤ => x + a) := add_left_injective a
    have e1 : cluster (shiftConfig a ω) (a + x) = (· + a) '' cluster ω x := by
      rw [add_comm a x, cluster_shiftConfig]
    have hmem : a + y ∈ (· + a) '' cluster ω x ↔ y ∈ cluster ω x := by
      rw [add_comm a y]
      exact hi.mem_set_image
    simp only [t, e1, hmem, dispTerm_shift, hi.encard_image]
  have h := PercLib.Probability.lintegral_mass_transport_add (fun a ω => shiftConfig a ω)
    (fun a => measurePreserving_shiftConfig L β a) t ht hinv
  have hout : ∀ ω, ∑' y, t ω 0 y = (∑' u : cluster ω 0, dispTerm L z ω u) /
      ((cluster ω 0).encard : ℝ≥0∞) := by
    intro ω
    simp only [t, div_eq_mul_inv]
    rw [← ENNReal.tsum_mul_right, tsum_subtype (cluster ω 0)
      (fun u => dispTerm L z ω u * ((cluster ω 0).encard : ℝ≥0∞)⁻¹)]
    simp only [Set.indicator_apply]
  have hin : ∀ᵐ ω ∂percolationMeasure L β, ∑' x, t ω x 0 = dispTerm L z ω 0 := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
    have : ∀ x, t ω x 0 = (cluster ω 0).indicator
        (fun _ => dispTerm L z ω 0 / ((cluster ω 0).encard : ℝ≥0∞)) x := by
      intro x
      by_cases hx : x ∈ cluster ω 0
      · have hx' : 0 ∈ cluster ω x := (mem_cluster_comm ω 0 x).1 hx
        simp only [t, hx, Set.indicator_of_mem, cluster_eq_of_mem hx, mem_cluster_self, ↓reduceIte]
      · have hx' : 0 ∉ cluster ω x := fun h => hx ((mem_cluster_comm ω 0 x).2 h)
        simp only [t, hx', hx, Set.indicator_of_notMem, ↓reduceIte, not_false_eq_true]
    simp_rw [this]
    rw [← tsum_subtype (cluster ω 0) (fun _ => dispTerm L z ω 0 / ((cluster ω 0).encard : ℝ≥0∞)),
      ENNReal.tsum_set_const]
    exact ENNReal.mul_div_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hfin
  have hroot : lossPDisp L β z = ∫⁻ ω, (∑' u : cluster ω 0, dispTerm L z ω u) /
      ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β := by
    unfold lossPDisp rootBracket
    exact lintegral_congr fun ω => by beta_reduce; rw [disp_inner_eq]
  rw [hroot]
  calc _ = ∫⁻ ω, ∑' y, t ω 0 y ∂percolationMeasure L β :=
        lintegral_congr fun ω => (hout ω).symm
    _ = ∫⁻ ω, ∑' x, t ω x 0 ∂percolationMeasure L β := h
    _ = _ := lintegral_congr_ae hin

end Copied

end Auxiliary638

set_option linter.unusedVariables false in
/-- The sum identity holds below the threshold, and the normalized bound uses the stop. -/
theorem clock_displacement_pair_loss_and_mass_of_inputs
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    :
    (∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      lossP L β < ⊤ ∧ (∑' x : Site, lossPDisp L β x) = lossP L β ∧
      ∀ x : Site, lossPDisp L β x =
        ∫⁻ ω, (if cluster ω 0 ≠ cluster ω x then
          mergeRate L (cluster ω 0) (cluster ω x) ^ 2 else 0) ∂percolationMeasure L β) ∧
    (∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          0 < flowG L β ^ 2 * chiReal L β ^ 3 ∧
          lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ≤
            ENNReal.ofReal (C * flowLambda L β)) := by
  classical
  refine ⟨fun L _ β hβ => ⟨Auxiliary638.lossP_lt_top hβ, Auxiliary47.lossPDisp_mass hβ, fun x => ?_⟩, ?_⟩
  · rw [Auxiliary638.lossPDisp_eq_lintegral hβ x]
    refine lintegral_congr fun ω => ?_
    unfold Auxiliary638.dispTerm
    simp only [zero_add, ne_eq]
    by_cases h : cluster ω 0 = cluster ω x <;> simp [h]
  · intro δ M_B c₀ K K' hc₀ hc₀1
    obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₀, hmain⟩ :=
      h_stopped_scale_window 0 1 le_rfl one_pos δ (max 2 M_B) c₀ K K' hc₀ hc₀1
    refine ⟨6, by norm_num, L₀, fun L hL T hist _ β hβ hs hT => ?_⟩
    have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
      simpa only [ENNReal.ofReal_coe_nnreal] using hβ
    have hs0 : 0 ≤ entryS0 L := by
      unfold entryS0
      positivity
    have h3 := (hmain L hL T hist).2.2 β hβ (by linarith only [hs, hs0]) hT
    obtain ⟨_, _, _, hG, _, hlet, _⟩ := h3
    obtain ⟨hPt, _, _, hp, _⟩ := hlet
    have hχ := chiReal_pos hβ'
    obtain ⟨_, hδ, _, hpb⟩ := hist.1
    obtain ⟨hgSlope, _⟩ := hpb β β.coe_nonneg hβ' (by linarith only [hs, hs0]) hT
    have hLambda : 0 < flowLambda L β := by
      have hLambda_nonneg : 0 ≤ flowLambda L β := by
        unfold flowLambda continuumC4 flowS xiSqReal
        positivity
      refine lt_of_le_of_ne hLambda_nonneg ?_
      intro hzero
      rw [← hzero] at hgSlope
      norm_num at hgSlope
      linarith only [hgSlope, hδ]
    have hGpos : 0 < flowG L β :=
      lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hLambda _)) hG
    have hden := mul_pos (pow_pos hGpos 2) (pow_pos hχ 3)
    refine ⟨hden, ?_⟩
    rw [← ENNReal.ofReal_toReal hPt.ne, ← ENNReal.ofReal_div_of_pos hden]
    exact ENNReal.ofReal_le_ofReal hp

end Z6

end
