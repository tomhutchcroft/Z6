module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import all Z6.Proofs.EntryFourierVarianceDampingOdeAux
import Z6.Proofs.EntrySecondAttachmentDeletionLoss
import Z6.Proofs.EntryPairEnergyTreeBound
import Z6.Assembly.EntryPositiveScaleDecomposition
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Foundations.TreeGraph
import Z6.Foundations.Rerooting
import Z6.Foundations.Brackets
import Z6.Proofs.EntryTwoRootDeficitBounds
import Z6.Proofs.LastVisitPairDeletionBound
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Foundations.CovarianceSign

/-! # Row norm of the second attachment loss row -/

public section

open MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace EntrySecondAttachmentSplit

section Helpers

open Auxiliary1048 (Site Kernel)

variable {L : ℕ} {β : ℝ≥0}

private theorem ssaa_ofReal_tsum_le (r : Site → ℝ) :
    ENNReal.ofReal (∑' v, r v) ≤ ∑' v, ENNReal.ofReal (r v) := by
  by_cases hr : Summable r
  · have hp : Summable fun v => max (r v) 0 :=
      Summable.of_nonneg_of_le (fun v => le_max_right _ _)
        (fun v => max_le (le_abs_self _) (abs_nonneg _)) hr.abs
    calc ENNReal.ofReal (∑' v, r v) ≤ ENNReal.ofReal (∑' v, max (r v) 0) :=
          ENNReal.ofReal_le_ofReal (hr.tsum_le_tsum (fun v => le_max_left _ _) hp)
      _ = ∑' v, ENNReal.ofReal (max (r v) 0) :=
          ENNReal.ofReal_tsum_of_nonneg (fun v => le_max_right _ _) hp
      _ = ∑' v, ENNReal.ofReal (r v) := tsum_congr fun v => by
          rcases le_total (r v) 0 with h | h
          · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
          · rw [max_eq_left h]
  · rw [tsum_eq_zero_of_not_summable hr, ENNReal.ofReal_zero]
    exact zero_le

private theorem ssaa_sub_le {a b c : ℝ≥0∞} (hb : b ≤ a) (h : a ≤ b + c) :
    ENNReal.ofReal (a.toReal - b.toReal) ≤ c := by
  by_cases ha : a = ⊤
  · rw [ha, ENNReal.toReal_top, zero_sub,
      ENNReal.ofReal_of_nonpos (neg_nonpos.2 ENNReal.toReal_nonneg)]
    exact zero_le
  · rw [← ENNReal.toReal_sub_of_le hb ha]
    exact ENNReal.ofReal_toReal_le.trans (tsub_le_iff_left.2 h)

private theorem ssaa_loss_le (m : ℕ) (A C : Finset Site) (f : Site → ℝ≥0∞)
    (hstep : ∀ v, offMoment L β A m v ≤ offMoment L β (A ∪ C) m v + f v) :
    ENNReal.ofReal (contactLossNum L β m A C) ≤ ∑' v, Auxiliary1048.W (Auxiliary1048.J L) A v * f v := by
  unfold contactLossNum
  refine (ssaa_ofReal_tsum_le _).trans (tsum_le_tsum fun v => ?_)
  rw [ENNReal.ofReal_mul (attachWeight_nonneg L A v), Auxiliary1048.weight]
  exact mul_le_mul_right
    (ssaa_sub_le (Auxiliary227.offMoment_anti Finset.subset_union_left m v) (hstep v)) _

private theorem ssaa_contract (A C : Finset Site) (g : Kernel) :
    ∑' v, Auxiliary1048.W (Auxiliary1048.J L) A v * ∑ w ∈ C, g (w - v) =
      ∑ w ∈ C, Auxiliary1048.W (Auxiliary1048.J L ⋆ᵣ₊ g) A w := by
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact Finset.sum_congr rfl fun w _ => Auxiliary1048.shift_sum _ _ A w

/-- The kernel `κ = m₂ τ + 2 χ h` of the one-step deletion estimate. -/
private noncomputable def ssaa_kap (L : ℕ) (β : ℝ≥0) : Kernel := fun z =>
  twoPoint L β z * volumeMoment L β 2 + 2 * (susceptibility L β * volumeMarkedTwoPoint L β z)

private theorem ssaa_kap_even (L : ℕ) (β : ℝ≥0) (z : Site) :
    ssaa_kap L β (-z) = ssaa_kap L β z := by
  have h := EntrySecondDeletion.marked_symm L β 0 z
  simp only [zero_sub, sub_zero] at h
  simp only [ssaa_kap, twoPoint_neg, h]

private theorem ssaa_k_even (L : ℕ) (β : ℝ≥0) (z : Site) :
    (Auxiliary1048.J L ⋆ᵣ₊ ssaa_kap L β) (-z) = (Auxiliary1048.J L ⋆ᵣ₊ ssaa_kap L β) z :=
  Auxiliary1048.even_conv (Auxiliary1048.even_J L) (ssaa_kap_even L β) z

private theorem ssaa_W_swap {f : Kernel} (hf : ∀ z, f (-z) = f z) (A C : Finset Site) :
    ∑ a ∈ A, Auxiliary1048.W f C a = ∑ c ∈ C, Auxiliary1048.W f A c := by
  unfold Auxiliary1048.W
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← hf (c - a), neg_sub]

private theorem ssaa_loss_two (A C : Finset Site) :
    ENNReal.ofReal (contactLossNum L β 2 A C) ≤
      ∑ c ∈ C, Auxiliary1048.W (Auxiliary1048.J L ⋆ᵣ₊ ssaa_kap L β) A c := by
  refine (ssaa_loss_le 2 A C (fun v => ∑ w ∈ C, ssaa_kap L β (w - v)) fun v => ?_).trans_eq
    (ssaa_contract A C _)
  refine (Auxiliary474.moment_two_step L β A C v).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [EntrySecondDeletion.marked_symm L β v w]
  rfl

private theorem ssaa_loss_two_swap (A C : Finset Site) :
    ENNReal.ofReal (contactLossNum L β 2 C A) ≤
      ∑ c ∈ C, Auxiliary1048.W (Auxiliary1048.J L ⋆ᵣ₊ ssaa_kap L β) A c :=
  (ssaa_loss_two C A).trans_eq (ssaa_W_swap (ssaa_k_even L β) A C)

private theorem ssaa_conv_mul_const (f g : Kernel) (c : ℝ≥0∞) :
    (f ⋆ᵣ₊ fun z => g z * c) = fun z => (f ⋆ᵣ₊ g) z * c := by
  funext z
  rw [Auxiliary523.conv_eq, Auxiliary523.conv_eq, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun y => (mul_assoc _ _ _).symm

private theorem ssaa_loss_one (A C : Finset Site) :
    ENNReal.ofReal (contactLossNum L β 1 C A) ≤
      susceptibility L β * ∑ c ∈ C, Auxiliary1048.W (Auxiliary1048.K L β) A c := by
  refine (ssaa_loss_le 1 C A (fun v => ∑ w ∈ A, (fun z => twoPoint L β z *
    susceptibility L β) (w - v)) fun v => Auxiliary474.moment_one_step L β C A v).trans_eq
    ((ssaa_contract C A (fun z => twoPoint L β z * susceptibility L β)).trans ?_)
  rw [ssaa_conv_mul_const]
  simp only [Auxiliary1048.W, ← Finset.sum_mul]
  rw [mul_comm]
  congr 1
  exact ssaa_W_swap (Auxiliary1048.even_K L β) A C

private theorem ssaa_T_le (A F : Finset Site) :
    ENNReal.ofReal (contactLossNum L β 2 A F) +
        2 * ENNReal.ofReal (contactLossNum L β 2 F A) +
        2 * (F.card : ℝ≥0∞) * ENNReal.ofReal (contactLossNum L β 1 F A) ≤
      ∑ c ∈ F, 3 * Auxiliary1048.W (Auxiliary1048.J L ⋆ᵣ₊ ssaa_kap L β) A c +
        (F.card : ℝ≥0∞) * ∑ c ∈ F, 2 * susceptibility L β * Auxiliary1048.W (Auxiliary1048.K L β) A c := by
  calc _ ≤ ∑ c ∈ F, Auxiliary1048.W (Auxiliary1048.J L ⋆ᵣ₊ ssaa_kap L β) A c +
        2 * ∑ c ∈ F, Auxiliary1048.W (Auxiliary1048.J L ⋆ᵣ₊ ssaa_kap L β) A c +
        2 * (F.card : ℝ≥0∞) * (susceptibility L β * ∑ c ∈ F, Auxiliary1048.W (Auxiliary1048.K L β) A c) := by
        gcongr
        · exact ssaa_loss_two A F
        · exact ssaa_loss_two_swap A F
        · exact ssaa_loss_one A F
    _ = _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring

private theorem ssaa_V1 (A : Finset Site) (x : Site) (φ : Kernel) :
    ∫⁻ ω, ∑' a : cluster (closeAt A ω) x, φ a ∂percolationMeasure L β ≤
      ∑' a, twoPoint L β (a - x) * φ a := by
  rw [Auxiliary227.lintegral_tsum_cluster_closeAt]
  refine tsum_le_tsum fun a => ?_
  gcongr
  rw [← Auxiliary13.percolationMeasure_mem_cluster L β x a]
  exact measure_mono fun ω hω => Auxiliary13.mem_cluster_of_closeAt hω

private theorem ssaa_V2 (A : Finset Site) (x : Site) (f g : Kernel) :
    ∫⁻ ω, (∑' a : cluster (closeAt A ω) x, f a) * (∑' a : cluster (closeAt A ω) x, g a)
        ∂percolationMeasure L β ≤
      ∑' w, twoPoint L β (w - x) * (∑' y, f y * twoPoint L β (w - y)) *
        (∑' z, g z * twoPoint L β (w - z)) := by
  let E := fun y z : Site => {ω | y ∈ cluster (closeAt A ω) x ∧ z ∈ cluster (closeAt A ω) x}
  have hm (y z : Site) : MeasurableSet (E y z) :=
    (((Bridge.measurable_cluster x).comp (measurable_closeAt A)) (measurableSet_mem y)).inter
      (((Bridge.measurable_cluster x).comp (measurable_closeAt A)) (measurableSet_mem z))
  have hs (ω : Bond → Bool) :
      (∑' a : cluster (closeAt A ω) x, f a) * (∑' a : cluster (closeAt A ω) x, g a) =
        ∑' y, ∑' z, (E y z).indicator (fun _ => f y * g z) ω := by
    rw [tsum_subtype _ f, tsum_subtype _ g, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    by_cases hy : y ∈ cluster (closeAt A ω) x <;> by_cases hz : z ∈ cluster (closeAt A ω) x <;>
      simp [E, hy, hz]
  simp_rw [hs]
  rw [lintegral_tsum (fun y => (Measurable.tsum fun z =>
    measurable_const.indicator (hm y z)).aemeasurable)]
  calc
    _ ≤ ∑' y, ∑' z, ∑' w, twoPoint L β (w - x) *
        (f y * twoPoint L β (w - y)) * (g z * twoPoint L β (w - z)) := by
      refine tsum_le_tsum fun y => ?_
      rw [lintegral_tsum fun z => (measurable_const.indicator (hm y z)).aemeasurable]
      refine tsum_le_tsum fun z => ?_
      rw [lintegral_indicator_const (hm y z)]
      refine (mul_le_mul_right (Auxiliary13.three_point L β A x y z) (f y * g z)).trans_eq ?_
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun w => by ring
    _ = ∑' y, ∑' w, ∑' z, twoPoint L β (w - x) *
        (f y * twoPoint L β (w - y)) * (g z * twoPoint L β (w - z)) :=
      tsum_congr fun y => tsum_comm
    _ = ∑' w, ∑' y, ∑' z, twoPoint L β (w - x) *
        (f y * twoPoint L β (w - y)) * (g z * twoPoint L β (w - z)) := tsum_comm
    _ = _ := by
      refine tsum_congr fun w => ?_
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private theorem ssaa_push (A : Finset Site) (φ : Kernel) :
    ∑' x, Auxiliary1048.W (Auxiliary1048.J L) A x * ∑' b, twoPoint L β (b - x) * φ b =
      ∑' b, Auxiliary1048.W (Auxiliary1048.K L β) A b * φ b := by
  simp_rw [← ENNReal.tsum_mul_left, ← mul_assoc]
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_right, Auxiliary1048.shift_sum, Auxiliary1048.K]

private theorem ssaa_pair {f g : Kernel} (hg : ∀ z, g (-z) = g z) (A : Finset Site) :
    ∑' z, Auxiliary1048.W f A z * Auxiliary1048.W g A z = pairEnergySum (f ⋆ᵣ₊ g) A := by
  unfold pairEnergySum Auxiliary1048.W
  simp only [Finset.sum_mul, Finset.mul_sum,
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  refine Eq.trans (tsum_congr fun z => ?_) (Auxiliary1048.shift f g a a')
  rw [← hg (z - a'), neg_sub]

/-- The combined pair-energy kernel of the row. -/
private noncomputable def ssaa_b (L : ℕ) (β : ℝ≥0) : Kernel := fun z =>
  3 * (Auxiliary1048.K L β ⋆ᵣ₊ (Auxiliary1048.J L ⋆ᵣ₊ ssaa_kap L β)) z +
    2 * susceptibility L β ^ 2 * (Auxiliary1048.K L β ⋆ᵣ₊ (Auxiliary1048.K L β ⋆ᵣ₊ twoPoint L β)) z

private theorem ssaa_b_even (L : ℕ) (β : ℝ≥0) (z : Site) : ssaa_b L β (-z) = ssaa_b L β z := by
  unfold ssaa_b
  rw [Auxiliary1048.even_conv (Auxiliary1048.even_K L β) (ssaa_k_even L β),
    Auxiliary1048.even_conv (Auxiliary1048.even_K L β)
      (Auxiliary1048.even_conv (Auxiliary1048.even_K L β) (twoPoint_neg L β))]

private theorem ssaa_G_bound (A : Finset Site) (B : Set Site) :
    finLift (fun C => ENNReal.ofReal (contactLossNum L β 2 A C) +
        2 * ENNReal.ofReal (contactLossNum L β 2 C A) +
        2 * (C.card : ℝ≥0∞) * ENNReal.ofReal (contactLossNum L β 1 C A)) B ≤
      ∑' b : B, 3 * Auxiliary1048.W (Auxiliary1048.J L ⋆ᵣ₊ ssaa_kap L β) A b +
        (∑' _y : B, (1 : ℝ≥0∞)) *
          ∑' b : B, 2 * susceptibility L β * Auxiliary1048.W (Auxiliary1048.K L β) A b := by
  by_cases hB : B.Finite
  · have h1 : (∑' _y : ((hB.toFinset : Finset Site) : Set Site), (1 : ℝ≥0∞)) =
        hB.toFinset.card :=
      (Finset.tsum_subtype' hB.toFinset (fun _ => (1 : ℝ≥0∞))).trans (by simp)
    have h2 : (∑' b : ((hB.toFinset : Finset Site) : Set Site),
        3 * Auxiliary1048.W (Auxiliary1048.J L ⋆ᵣ₊ ssaa_kap L β) A b) =
        ∑ b ∈ hB.toFinset, 3 * Auxiliary1048.W (Auxiliary1048.J L ⋆ᵣ₊ ssaa_kap L β) A b :=
      Finset.tsum_subtype' hB.toFinset (fun b => 3 * Auxiliary1048.W (Auxiliary1048.J L ⋆ᵣ₊ ssaa_kap L β) A b)
    have h3 : (∑' b : ((hB.toFinset : Finset Site) : Set Site),
        2 * susceptibility L β * Auxiliary1048.W (Auxiliary1048.K L β) A b) =
        ∑ b ∈ hB.toFinset, 2 * susceptibility L β * Auxiliary1048.W (Auxiliary1048.K L β) A b :=
      Finset.tsum_subtype' hB.toFinset (fun b => 2 * susceptibility L β * Auxiliary1048.W (Auxiliary1048.K L β) A b)
    rw [← hB.coe_toFinset, finLift_coe, h1, h2, h3]
    exact ssaa_T_le A hB.toFinset
  · simp [finLift, hB]

private theorem ssaa_row_int (A : Finset Site) :
    ∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B *
        finLift (fun C => ENNReal.ofReal (contactLossNum L β 2 A C) +
          2 * ENNReal.ofReal (contactLossNum L β 2 C A) +
          2 * (C.card : ℝ≥0∞) * ENNReal.ofReal (contactLossNum L β 1 C A)) B
        ∂percolationMeasure L β ≤ pairEnergySum (ssaa_b L β) A := by
  let χ := susceptibility L β
  let φ : Kernel := fun b => 3 * Auxiliary1048.W (Auxiliary1048.J L ⋆ᵣ₊ ssaa_kap L β) A b
  let ψ : Kernel := fun b => 2 * χ * Auxiliary1048.W (Auxiliary1048.K L β) A b
  let G : Set Site → ℝ≥0∞ := fun S =>
    ∑' b : S, φ b + (∑' _y : S, (1 : ℝ≥0∞)) * ∑' b : S, ψ b
  have hGm (x : Site) : Measurable fun ω : Bond → Bool => G (cluster (closeAt A ω) x) :=
    (Auxiliary227.measurable_tsum_cluster_closeAt A x φ).add
      ((Auxiliary227.measurable_tsum_cluster_closeAt A x (fun _ => (1 : ℝ≥0∞))).mul
        (Auxiliary227.measurable_tsum_cluster_closeAt A x ψ))
  have he (ω : Bond → Bool) :
      (∑' B : clustersOff A ω, mergeRate L A B * G B) =
        ∑' x : {x : Site // x ∉ A}, Auxiliary1048.W (Auxiliary1048.J L) A x * G (cluster (closeAt A ω) x) := by
    refine Eq.trans ?_ (Auxiliary49.tsum_clustersOff_vertices A ω (fun B x =>
      Auxiliary1048.W (Auxiliary1048.J L) A x * G B))
    exact tsum_congr fun B => by
      rw [Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_right]
      simp only [Auxiliary1048.weight]
  have hτ (a b : Site) : twoPoint L β (a - b) = twoPoint L β (b - a) := by
    rw [← twoPoint_neg, neg_sub]
  have hχ (w : Site) : ∑' y, (1 : ℝ≥0∞) * twoPoint L β (w - y) = χ := by
    simp only [one_mul, hτ w]
    exact Auxiliary474.tsum_twoPoint_sub L β w
  have h2 : ∑' w, Auxiliary1048.W (Auxiliary1048.K L β) A w * (χ * ∑' z, ψ z * twoPoint L β (z - w)) =
      ∑' z, χ * ψ z * Auxiliary1048.W (Auxiliary1048.K L β ⋆ᵣ₊ twoPoint L β) A z := by
    have hs (z : Site) : Auxiliary1048.W (Auxiliary1048.K L β ⋆ᵣ₊ twoPoint L β) A z =
        ∑' w, Auxiliary1048.W (Auxiliary1048.K L β) A w * twoPoint L β (z - w) :=
      (Auxiliary1048.shift_sum (Auxiliary1048.K L β) (twoPoint L β) A z).symm
    simp only [hs, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    exact tsum_congr fun w => tsum_congr fun z => by ring
  calc _ ≤ ∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B * G B ∂percolationMeasure L β :=
        lintegral_mono fun ω => tsum_le_tsum fun B => mul_le_mul_right (ssaa_G_bound A B) _
    _ = ∑' x : {x : Site // x ∉ A}, Auxiliary1048.W (Auxiliary1048.J L) A x *
          ∫⁻ ω, G (cluster (closeAt A ω) x) ∂percolationMeasure L β := by
        rw [lintegral_congr he, lintegral_tsum (f := fun (x : {x : Site // x ∉ A}) ω =>
          Auxiliary1048.W (Auxiliary1048.J L) A x * G (cluster (closeAt A ω) x))
          (fun x => ((hGm x).const_mul _).aemeasurable)]
        exact tsum_congr fun x => lintegral_const_mul _ (hGm x)
    _ ≤ ∑' x : {x : Site // x ∉ A}, Auxiliary1048.W (Auxiliary1048.J L) A x *
          (∑' b, twoPoint L β (b - x) * φ b +
            ∑' w, twoPoint L β (w - x) * (∑' y, (1 : ℝ≥0∞) * twoPoint L β (w - y)) *
              (∑' z, ψ z * twoPoint L β (w - z))) := by
        refine tsum_le_tsum fun x => mul_le_mul_right ?_ _
        rw [lintegral_add_left (Auxiliary227.measurable_tsum_cluster_closeAt A x φ)]
        exact add_le_add (ssaa_V1 A x φ) (ssaa_V2 A x (fun _ => (1 : ℝ≥0∞)) ψ)
    _ ≤ ∑' x, Auxiliary1048.W (Auxiliary1048.J L) A x *
          (∑' b, twoPoint L β (b - x) * φ b +
            ∑' w, twoPoint L β (w - x) * (∑' y, (1 : ℝ≥0∞) * twoPoint L β (w - y)) *
              (∑' z, ψ z * twoPoint L β (w - z))) :=
        tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun x => x ∉ A))
          (fun x => Auxiliary1048.W (Auxiliary1048.J L) A x *
            (∑' b, twoPoint L β (b - x) * φ b +
              ∑' w, twoPoint L β (w - x) * (∑' y, (1 : ℝ≥0∞) * twoPoint L β (w - y)) *
                (∑' z, ψ z * twoPoint L β (w - z))))
    _ = ∑' b, Auxiliary1048.W (Auxiliary1048.K L β) A b * φ b +
          ∑' w, Auxiliary1048.W (Auxiliary1048.K L β) A w * (χ * ∑' z, ψ z * twoPoint L β (z - w)) := by
        rw [← ssaa_push, ← ssaa_push, ← tsum_add]
        refine tsum_congr fun x => ?_
        rw [← mul_add]
        congr 2
        refine tsum_congr fun w => ?_
        rw [hχ w, mul_assoc]
        simp only [hτ w]
    _ = 3 * pairEnergySum (Auxiliary1048.K L β ⋆ᵣ₊ (Auxiliary1048.J L ⋆ᵣ₊ ssaa_kap L β)) A +
          2 * χ ^ 2 * pairEnergySum (Auxiliary1048.K L β ⋆ᵣ₊ (Auxiliary1048.K L β ⋆ᵣ₊ twoPoint L β)) A := by
        rw [h2, ← ssaa_pair (ssaa_k_even L β),
          ← ssaa_pair (Auxiliary1048.even_conv (Auxiliary1048.even_K L β) (twoPoint_neg L β)),
          ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        congr 1
        · exact tsum_congr fun b => by simp only [φ]; ring
        · exact tsum_congr fun b => by simp only [ψ]; ring
    _ = pairEnergySum (ssaa_b L β) A := by
        unfold pairEnergySum ssaa_b
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
        rfl

private theorem ssaa_conv_comm (f g : Kernel) : f ⋆ᵣ₊ g = g ⋆ᵣ₊ f := by
  funext z
  rw [Auxiliary523.conv_eq f g, Auxiliary523.conv_eq' g f]
  exact tsum_congr fun y => mul_comm _ _

private theorem ssaa_conv_left_comm (f g h : Kernel) :
    f ⋆ᵣ₊ (g ⋆ᵣ₊ h) = g ⋆ᵣ₊ (f ⋆ᵣ₊ h) := by
  rw [← Auxiliary523.conv_assoc, ssaa_conv_comm f g, Auxiliary523.conv_assoc]

private theorem ssaa_conv_le (f g : Kernel) (z : Site) :
    (f ⋆ᵣ₊ g) z ≤ (⨆ y, f y) * ∑' y, g y := by
  rw [Auxiliary523.conv_eq, ← (Equiv.subLeft z).tsum_eq g, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun y => mul_le_mul' (le_iSup f y) le_rfl

private theorem ssaa_conv_lin (c d : ℝ≥0∞) (f g h : Kernel) (z : Site) :
    ((fun y => c * f y + d * g y) ⋆ᵣ₊ h) z = c * (f ⋆ᵣ₊ h) z + d * (g ⋆ᵣ₊ h) z := by
  rw [Auxiliary523.conv_eq, Auxiliary523.conv_eq, Auxiliary523.conv_eq, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← tsum_add]
  exact tsum_congr fun y => by ring

private theorem ssaa_tsum_J (hL : 1 ≤ L) : ∑' y, Auxiliary1048.J L y = 1 := by
  have h := EntrySecondDeletion.hrow L hL 0
  simp only [sub_zero] at h
  exact h

private theorem ssaa_t_le (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    contractedPairKernel L β (ssaa_b L β) z ≤
      3 * volumeMoment L β 2 *
          (⨆ y, (Auxiliary1048.J L ⋆ᵣ₊ ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊
            (twoPoint L β ⋆ᵣ₊ twoPoint L β))) y) +
        8 * susceptibility L β ^ 3 *
          (⨆ y, (Auxiliary1048.J L ⋆ᵣ₊ ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊
            (twoPoint L β ⋆ᵣ₊ twoPoint L β))) y) := by
  set τ := twoPoint L β with hτdef
  set J := Auxiliary1048.J L with hJdef
  set χ := susceptibility L β with hχdef
  set S := ⨆ y, (J ⋆ᵣ₊ ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) y with hS
  set Y := J ⋆ᵣ₊ (Auxiliary1048.K L β ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) with hY
  have hJ1 : ∑' y, J y = 1 := ssaa_tsum_J hL
  have hτ1 : ∑' y, τ y = χ := tsum_twoPoint L β
  have hK1 : ∑' y, Auxiliary1048.K L β y = χ := by
    rw [Auxiliary1048.K, Auxiliary523.tsum_conv, hJ1, hτ1, one_mul]
  have ha (w : Site) : (τ ⋆ᵣ₊ Y) w ≤ S := by
    have he : τ ⋆ᵣ₊ Y = (J ⋆ᵣ₊ ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) ⋆ᵣ₊ J := by
      simp only [hY, Auxiliary1048.K, ← hτdef, ← hJdef, Auxiliary523.conv_assoc, ssaa_conv_comm, ssaa_conv_left_comm]
    rw [he]
    exact (ssaa_conv_le _ _ w).trans_eq (by rw [hJ1, mul_one])
  have hb (w : Site) : ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ Y) w ≤ S * χ := by
    have he : (τ ⋆ᵣ₊ τ) ⋆ᵣ₊ Y = (J ⋆ᵣ₊ ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) ⋆ᵣ₊ Auxiliary1048.K L β := by
      simp only [hY, Auxiliary1048.K, ← hτdef, ← hJdef, Auxiliary523.conv_assoc, ssaa_conv_comm, ssaa_conv_left_comm]
    rw [he]
    exact (ssaa_conv_le _ _ w).trans_eq (by rw [hK1])
  have hc (w : Site) :
      ((Auxiliary1048.K L β ⋆ᵣ₊ (Auxiliary1048.K L β ⋆ᵣ₊ τ)) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) w ≤ S * χ := by
    have he : (Auxiliary1048.K L β ⋆ᵣ₊ (Auxiliary1048.K L β ⋆ᵣ₊ τ)) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ) =
        (J ⋆ᵣ₊ ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) ⋆ᵣ₊ Auxiliary1048.K L β := by
      simp only [Auxiliary1048.K, ← hτdef, ← hJdef, Auxiliary523.conv_assoc, ssaa_conv_comm, ssaa_conv_left_comm]
    rw [he]
    exact (ssaa_conv_le _ _ w).trans_eq (by rw [hK1])
  have hkap : ssaa_kap L β = fun y => volumeMoment L β 2 * τ y +
      (2 * χ) * volumeMarkedTwoPoint L β y := by
    funext y
    simp only [ssaa_kap]
    ring
  have hh (w : Site) : (volumeMarkedTwoPoint L β ⋆ᵣ₊ Y) w ≤ χ * ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ Y) w := by
    rw [Auxiliary523.conv_eq, Auxiliary523.conv_eq, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y => ?_
    rw [← mul_assoc]
    exact mul_le_mul' ((entry_marked_two_point_tree_bounds hβ y).1) le_rfl
  have hk (w : Site) : ((Auxiliary1048.K L β ⋆ᵣ₊ (J ⋆ᵣ₊ ssaa_kap L β)) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) w ≤
      volumeMoment L β 2 * S + 2 * χ * (χ * (S * χ)) := by
    have he : (Auxiliary1048.K L β ⋆ᵣ₊ (J ⋆ᵣ₊ ssaa_kap L β)) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ) = ssaa_kap L β ⋆ᵣ₊ Y := by
      simp only [hY, Auxiliary1048.K, ← hτdef, ← hJdef, Auxiliary523.conv_assoc, ssaa_conv_comm, ssaa_conv_left_comm]
    rw [he, hkap, ssaa_conv_lin]
    gcongr
    · exact ha w
    · exact (hh w).trans (mul_le_mul' le_rfl (hb w))
  unfold contractedPairKernel ssaa_b
  rw [ssaa_conv_lin]
  calc _ ≤ 3 * (volumeMoment L β 2 * S + 2 * χ * (χ * (S * χ))) + 2 * χ ^ 2 * (S * χ) := by
        gcongr
        · exact hk z
        · exact hc z
    _ = _ := by ring

private theorem ssaa_arith {m c s : ℝ} (hm0 : 0 ≤ m) (hc : 0 ≤ c) (hs : 0 ≤ s)
    {m₂ χ S Z : ℝ≥0∞} (hm₂ : m₂ = ENNReal.ofReal m) (hχ : χ = ENNReal.ofReal c)
    (hS : S ≤ ENNReal.ofReal s) (hZ : Z ≤ 3 * m₂ * S + 8 * χ ^ 3 * S) :
    Z ≤ ENNReal.ofReal (3 * m * s + 8 * c ^ 3 * s) := by
  subst hm₂ hχ
  have e1 : ENNReal.ofReal (3 * m * s) = 3 * ENNReal.ofReal m * ENNReal.ofReal s := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  have e2 : ENNReal.ofReal (8 * c ^ 3 * s) = 8 * ENNReal.ofReal c ^ 3 * ENNReal.ofReal s := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow hc, ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), e1, e2]
  exact hZ.trans (by gcongr)

end Helpers

theorem row_bound :
    ∀ (c₀ C₀ : ℝ), 0 < c₀ → 0 < C₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K3 := fun β =>
          let τ := twoPoint L β
          J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
        let K4 := fun β =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        te ≤ T →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
          c₀ ≤ flowG L β ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
          (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
          |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
          (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let m₂ := volumeMoment L β 2
          let row := finLift fun A : Finset Site =>
            (∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B *
              finLift (fun C =>
                ENNReal.ofReal (contactLossNum L β 2 A C) +
                2 * ENNReal.ofReal (contactLossNum L β 2 C A) +
                2 * (C.card : ℝ≥0∞) * ENNReal.ofReal (contactLossNum L β 1 C A)) B
              ∂percolationMeasure L β) / A.card
          (volumeBiased L β (fun A => row A ^ 2)) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal (C * entryJ L * chiReal L β * m₂.toReal) := by
  intro c₀ C₀ _hc₀ hC₀
  refine ⟨24 * C₀, by positivity, 1, fun L hL T => ?_⟩
  intro βe te J K3 K4 _hT hist win β hβ hlo hhi Site m₂ row
  have hfin : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hchi : chiReal L β = (susceptibility L β).toReal := by simp [chiReal]
  have hχ1 : 1 ≤ chiReal L β := by
    rw [hchi]
    exact ENNReal.toReal_one ▸ ENNReal.toReal_mono hfin (one_le_susceptibility L β)
  have hχpos : 0 < chiReal L β := lt_of_lt_of_le one_pos hχ1
  have hχT : chiReal L β ≤ Real.exp T := (Real.log_le_iff_le_exp hχpos).1 hhi
  have hS : (⨆ y, (Auxiliary1048.J L ⋆ᵣ₊ ((twoPoint L β ⋆ᵣ₊ twoPoint L β) ⋆ᵣ₊
      (twoPoint L β ⋆ᵣ₊ twoPoint L β))) y) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β) :=
    (hist β hβ hχ1 hχT).2.2.2
  have hV : 99 / 100 ≤ flowV L β := (win β hβ hlo hhi).2.1
  have hm2fin : volumeMoment L β 2 ≠ ⊤ := (volumeMoment_lt_top hβ 2).ne
  have hm2r : (volumeMoment L β 2).toReal = flowV L β * chiReal L β ^ 3 := by
    rw [volumeMoment_two, volumeSecondMoment_toReal_eq hβ]
    unfold flowV
    field_simp
  have hj : 0 ≤ entryJ L := inv_nonneg.2 (Nat.cast_nonneg _)
  have hs0 : 0 ≤ C₀ * entryJ L * chiReal L β := by positivity
  have hm0 : 0 ≤ (volumeMoment L β 2).toReal := ENNReal.toReal_nonneg
  -- the row is bounded by a pair energy
  have hpt : ∀ K : Set (Fin 6 → ℤ),
      row K ^ 2 ≤ finLift (fun A => pairEnergy (ssaa_b L β) A ^ 2) K := by
    intro K
    by_cases hK : K.Finite
    · rw [← hK.coe_toFinset]
      simp only [row, finLift_coe]
      gcongr
      exact ENNReal.div_le_div_right (ssaa_row_int _) _
    · simp [row, finLift, hK]
  have hmono : volumeBiased L β (fun A => row A ^ 2) ≤
      volumeBiased L β (finLift fun A => pairEnergy (ssaa_b L β) A ^ 2) := by
    unfold volumeBiased
    exact ENNReal.div_le_div_right (lintegral_mono fun ω => mul_le_mul_right (hpt _) _) _
  have hE := entry_pair_energy_tree_bound hβ (ssaa_b L β) (ssaa_b_even L β)
  -- the height of the contracted kernel
  have hsup : (⨆ z, contractedPairKernel L β (ssaa_b L β) z) ≤
      ENNReal.ofReal (3 * (volumeMoment L β 2).toReal * (C₀ * entryJ L * chiReal L β) +
        8 * chiReal L β ^ 3 * (C₀ * entryJ L * chiReal L β)) :=
    iSup_le fun z => ssaa_arith hm0 hχpos.le hs0 (ENNReal.ofReal_toReal hm2fin).symm
      (by rw [hchi, ENNReal.ofReal_toReal hfin]) hS (ssaa_t_le hL hβ z)
  have hY2 : volumeBiased L β (fun A => row A ^ 2) ≤
      (2 * ENNReal.ofReal (3 * (volumeMoment L β 2).toReal * (C₀ * entryJ L * chiReal L β) +
        8 * chiReal L β ^ 3 * (C₀ * entryJ L * chiReal L β))) ^ 2 := by
    refine hmono.trans ((hE.1.trans hE.2).trans ?_)
    calc 3 * (⨆ z, contractedPairKernel L β (ssaa_b L β) z) ^ 2 ≤
          4 * ENNReal.ofReal (3 * (volumeMoment L β 2).toReal * (C₀ * entryJ L * chiReal L β) +
            8 * chiReal L β ^ 3 * (C₀ * entryJ L * chiReal L β)) ^ 2 := by
          gcongr
          norm_num
      _ = _ := by ring
  have h16 : 16 * chiReal L β ^ 3 ≤ 18 * (volumeMoment L β 2).toReal := by
    rw [hm2r]
    have := pow_pos hχpos 3
    nlinarith
  have hreal : 2 * (3 * (volumeMoment L β 2).toReal * (C₀ * entryJ L * chiReal L β) +
      8 * chiReal L β ^ 3 * (C₀ * entryJ L * chiReal L β)) ≤
      24 * C₀ * entryJ L * chiReal L β * (volumeMoment L β 2).toReal := by
    calc _ = (C₀ * entryJ L * chiReal L β) *
          (6 * (volumeMoment L β 2).toReal + 16 * chiReal L β ^ 3) := by ring
      _ ≤ (C₀ * entryJ L * chiReal L β) * (24 * (volumeMoment L β 2).toReal) :=
          mul_le_mul_of_nonneg_left (by linarith) hs0
      _ = _ := by ring
  calc (volumeBiased L β (fun A => row A ^ 2)) ^ (1 / 2 : ℝ) ≤
        ((2 * ENNReal.ofReal (3 * (volumeMoment L β 2).toReal * (C₀ * entryJ L * chiReal L β) +
          8 * chiReal L β ^ 3 * (C₀ * entryJ L * chiReal L β))) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hY2 (by norm_num)
    _ = 2 * ENNReal.ofReal (3 * (volumeMoment L β 2).toReal * (C₀ * entryJ L * chiReal L β) +
          8 * chiReal L β ^ 3 * (C₀ * entryJ L * chiReal L β)) := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
        norm_num
    _ = ENNReal.ofReal (2 * (3 * (volumeMoment L β 2).toReal * (C₀ * entryJ L * chiReal L β) +
          8 * chiReal L β ^ 3 * (C₀ * entryJ L * chiReal L β))) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end EntrySecondAttachmentSplit
end Z6
