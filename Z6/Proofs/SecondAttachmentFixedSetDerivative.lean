module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Common.AttachMomentDerivative
import Z6.Common.PairBracket
import Z6.Common.RootScore
import Z6.Common.RootScoreFlux
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux

/-!
# Derivative of the second attachment moment at a fixed set

Condition the exterior root flux on its first cluster and sum over the sites of the merging
cluster.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6
namespace Auxiliary916

open Auxiliary270 (Site Config ExteriorSet clusterEvent)

variable {L : ℕ} {β : ℝ≥0}

private noncomputable def rootFlux (L : ℕ) (A : Finset Site) (x : Site) (ω : Config) : ℝ :=
  let D := cluster (closeAt A ω) x
  ∑' B : {B : Set Site // B ∈ clustersOff A ω ∧ B ≠ D},
    (mergeRate L D B).toReal *
      ((((D ∪ B.val).encard : ℝ≥0∞).toReal) ^ 2 - ((D.encard : ℝ≥0∞).toReal) ^ 2)

private theorem attachment_derivative (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) :
    HasDerivWithinAt (fun t : ℝ => (attachMoment L t.toNNReal A 2).toReal)
      (∑' x : {x : Site // x ∉ A}, attachWeight L A x *
        ∫ ω, rootFlux L A x ω ∂percolationMeasure L β) (Set.Ici 0) (β : ℝ) := by
  obtain ⟨_, h⟩ := Common.ParametricScore.attachMoment_hasDerivWithinAt_of_inputs
    (fun _ hl p hp _ K hf U x hx _ hb =>
      Common.RootScore.rootScoreOff_hasDerivWithinAt hl p hp K hf U x hx hb)
    (fun _ hl p hp _ hb =>
      Common.RootScore.rootScoreOff_flux_bound_continuous_integral hl p hp hb)
    hL 2 (by decide) hβ
  simpa only [Real.toNNReal_coe, rootFlux] using (h A).1 β le_rfl

private theorem integrable_rootFlux (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (x : {x : Site // x ∉ A}) :
    Integrable (rootFlux L A x) (percolationMeasure L β) := by
  obtain ⟨_, h⟩ := Common.RootScore.rootScoreOff_flux_bound_continuous_integral hL 2
    (by decide) hβ
  have h' := (h 1 (fun D => ((D.encard : ℝ≥0∞).toReal) ^ 2)
    (fun _ _ _ => by rw [one_mul, Real.norm_of_nonneg (sq_nonneg _)]) A x x.2).2.1
    β ⟨β.coe_nonneg, le_rfl⟩
  simp only [Real.toNNReal_coe] at h'
  exact h'

-- Only finitely many sites can carry a positive weight from C, even when
-- the deleted set A differs from C.
private theorem weighted_sites (L : ℕ) (A C : Finset Site) (ω : Config)
    (H : Set Site → ℝ≥0∞) :
    (∑' B : clustersOff A ω, mergeRate L C B * H B) =
      ∑' y : {y : Site // y ∉ A}, ENNReal.ofReal (attachWeight L C y) *
        H (cluster (closeAt A ω) y) := by
  rw [← Auxiliary49.tsum_clustersOff_vertices A ω
    (fun B y => ENNReal.ofReal (attachWeight L C y) * H B)]
  exact tsum_congr fun B => by rw [Auxiliary49.mergeRate_finite_left, ENNReal.tsum_mul_right]

private theorem weighted_finite (L : ℕ) (A C : Finset Site) (ω : Config)
    (H : Set Site → ℝ≥0∞) (hf : ∀ B ∈ clustersOff A ω, H B ≠ ⊤) :
    (∑' B : clustersOff A ω, mergeRate L C B * H B) ≠ ⊤ := by
  classical
  rw [weighted_sites, tsum_eq_sum (s := (Auxiliary47.attachCandidates L C).subtype (· ∉ A))]
  · exact ENNReal.sum_ne_top.mpr fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hf _ ⟨y, y.property, rfl⟩)
  · intro y hy
    rw [Auxiliary47.attachWeight_zero_of_notMem L C y (fun h => hy (Finset.mem_subtype.mpr h)),
      ENNReal.ofReal_zero, zero_mul]

private theorem weighted_real (L : ℕ) (A C : Finset Site) (ω : Config)
    (H : Set Site → ℝ≥0∞) (hf : ∀ B ∈ clustersOff A ω, H B ≠ ⊤) :
    (∑' B : clustersOff A ω, (mergeRate L C B).toReal * (H B).toReal) =
      (∑' B : clustersOff A ω, mergeRate L C B * H B).toReal := by
  rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top (weighted_finite L A C ω H hf))]
  exact tsum_congr fun _ => ENNReal.toReal_mul.symm

private theorem weighted_summable (L : ℕ) (A : Finset Site) (ω : Config)
    (f : Finset Site → ℝ) :
    Summable (fun B : clustersOff A ω => (mergeRate L A B).toReal * finLift f B) := by
  have h := ENNReal.summable_toReal (weighted_finite L A A ω
    (fun B => ENNReal.ofReal ‖finLift f B‖) (fun _ _ => ENNReal.ofReal_ne_top))
  apply Summable.of_norm
  refine h.congr fun B => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), norm_mul,
    Real.norm_of_nonneg ENNReal.toReal_nonneg]

private noncomputable def gain (C : Finset Site) (n : ℝ≥0∞) : ℝ≥0∞ :=
  n ^ 2 + 2 * C.card * n ^ 1

private theorem gain_finite (C : Finset Site) {n : ℝ≥0∞} (hn : n ≠ ⊤) :
    gain C n ≠ ⊤ := by
  unfold gain
  finiteness

private theorem gain_eq (C : Finset Site) {B : Set Site} (hf : B.Finite)
    (hd : Disjoint (C : Set Site) B) :
    ((((C : Set Site) ∪ B).encard : ℝ≥0∞).toReal) ^ 2 -
        (((C : Set Site).encard : ℝ≥0∞).toReal) ^ 2 =
      (gain C B.encard).toReal := by
  have hb := ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr hf)
  rw [Set.encard_union_eq hd, ENat.toENNReal_add, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, ENNReal.toReal_add (by simp) hb, gain,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  ring

private theorem other_cluster (A C : Finset Site) (ω : Config) (x : Site)
    (hx : ω ∈ clusterEvent A x C) (B : Set Site) (hB : B ∈ clustersOff A ω)
    (hne : B ≠ (C : Set Site)) : Disjoint (C : Set Site) B := by
  obtain ⟨z, _, rfl⟩ := hB
  apply Set.disjoint_left.mpr
  intro y hy hy'
  change cluster (closeAt A ω) x = (C : Set Site) at hx
  rw [← hx] at hy
  exact hne ((cluster_eq_of_mem hy').symm.trans ((cluster_eq_of_mem hy).trans hx))

private noncomputable def siteGain (A C : Finset Site) (ω : Config) (y : Site) : ℝ≥0∞ :=
  if y ∈ C then 0 else gain C (clusterOff A ω y).encard

-- The root cluster may not merge with itself. After resolving each rate
-- into sites this is exactly the exclusion of the sites in C.
private theorem rootFlux_event (L : ℕ) (A C : Finset Site) (x : Site) (ω : Config)
    (hx : ω ∈ clusterEvent A x C)
    (hf : ∀ B : clustersOff A ω, (B : Set Site).Finite) :
    0 ≤ rootFlux L A x ω ∧ ENNReal.ofReal (rootFlux L A x ω) =
      ∑' y, ENNReal.ofReal (attachWeight L C y) * siteGain A C ω y := by
  classical
  let H := fun B : Set Site => if B = (C : Set Site) then (0 : ℝ≥0∞) else gain C B.encard
  have hH : ∀ B ∈ clustersOff A ω, H B ≠ ⊤ := by
    intro B hB
    dsimp only [H]
    split_ifs
    · exact ENNReal.zero_ne_top
    exact gain_finite C (ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr (hf ⟨B, hB⟩)))
  change cluster (closeAt A ω) x = (C : Set Site) at hx
  have hr : rootFlux L A x ω =
      (∑' B : clustersOff A ω, mergeRate L C B * H B).toReal := by
    rw [← weighted_real L A C ω H hH]
    dsimp only [rootFlux]
    rw [hx]
    refine (tsum_subtype {B : Set Site | B ∈ clustersOff A ω ∧ B ≠ (C : Set Site)}
      (fun B => (mergeRate L C B).toReal *
        (((((C : Set Site) ∪ B).encard : ℝ≥0∞).toReal) ^ 2 -
          (((C : Set Site).encard : ℝ≥0∞).toReal) ^ 2))).trans ?_
    rw [tsum_subtype (clustersOff A ω) (fun B => (mergeRate L C B).toReal * (H B).toReal)]
    refine tsum_congr fun B => ?_
    by_cases hB : B ∈ clustersOff A ω
    · by_cases he : B = (C : Set Site)
      · subst B
        simp [hB, H]
      · have hd := other_cluster A C ω x hx B hB he
        rw [Set.indicator_of_mem (show B ∈ {D : Set Site | D ∈ clustersOff A ω ∧
          D ≠ (C : Set Site)} from ⟨hB, he⟩), Set.indicator_of_mem hB,
          gain_eq C (hf ⟨B, hB⟩) hd]
        simp only [H, ite_eq_right he]
    · simp [Set.indicator, hB]
  rw [hr, ENNReal.ofReal_toReal (weighted_finite L A C ω H hH), weighted_sites]
  refine ⟨ENNReal.toReal_nonneg, (tsum_subtype {y : Site | y ∉ A}
    (fun y => ENNReal.ofReal (attachWeight L C y) * H (cluster (closeAt A ω) y))).trans ?_⟩
  refine tsum_congr fun y => ?_
  have he : cluster (closeAt A ω) y = (C : Set Site) ↔ y ∈ C := by
    constructor
    · intro h
      exact show y ∈ (C : Set Site) from h ▸ mem_cluster_self (closeAt A ω) y
    · intro h
      exact (cluster_eq_of_mem (hx.symm ▸ (show y ∈ (C : Set Site) from h))).trans hx
  by_cases hy : y ∈ A
  · simp [hy, siteGain, clusterOff_of_mem hy, gain]
  · simp [hy, siteGain, clusterOff_of_notMem hy, H, he]

private theorem measurable_siteGain (A C : Finset Site) (y : Site) :
    Measurable (fun ω => siteGain A C ω y) := by
  have hm := Auxiliary270.measurable_off_site A y
  by_cases h : y ∈ C
  · simp only [siteGain, ite_eq_left h]
    exact measurable_const
  · simp only [siteGain, ite_eq_right h, gain]
    exact (hm.pow_const 2).add (measurable_const.mul (hm.pow_const 1))

private theorem siteGain_integral (L : ℕ) (β : ℝ≥0) (A : Finset Site) (x : Site)
    (C : ExteriorSet A) (y : Site) :
    (∫⁻ ω in clusterEvent A x C.val, siteGain A C.val ω y ∂percolationMeasure L β) =
      percolationMeasure L β (clusterEvent A x C.val) *
        (offMoment L β (A ∪ C.val) 2 y + 2 * C.val.card * offMoment L β (A ∪ C.val) 1 y) := by
  by_cases hy : y ∈ C.val
  · have h := Finset.mem_union_right A hy
    simp [siteGain, hy, offMoment_of_mem L β h (by decide : 2 ≠ 0), offMoment_of_mem L β h one_ne_zero]
  have he (m : ℕ) (hm : m ≠ 0) := Auxiliary270.lintegral_exterior_restoration L β A x C m hm y
    (fun _ h => cluster_conditioning_indep L β C.val x h)
  have hm := Auxiliary270.measurable_off_site A y
  simp only [siteGain, ite_eq_right hy, gain]
  rw [lintegral_add_left (hm.pow_const 2), lintegral_const_mul _ (hm.pow_const 1),
    he 2 (by decide), he 1 one_ne_zero]
  simp only [Auxiliary270.restoredVolume, ite_eq_right hy, zero_add, mul_add]
  ac_rfl

private noncomputable def remaining (L : ℕ) (β : ℝ≥0) (A C : Finset Site) (m : ℕ) : ℝ≥0∞ :=
  ∑' y, ENNReal.ofReal (attachWeight L C y) * offMoment L β (A ∪ C) m y

private noncomputable def drift (L : ℕ) (β : ℝ≥0) (A C : Finset Site) : ℝ≥0∞ :=
  remaining L β A C 2 + 2 * C.card * remaining L β A C 1

private theorem event_integral (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    (x : Site) (C : ExteriorSet A) :
    (∫⁻ ω in clusterEvent A x C.val, ENNReal.ofReal (rootFlux L A x ω)
      ∂percolationMeasure L β) =
      percolationMeasure L β (clusterEvent A x C.val) * drift L β A C.val := by
  let μ := percolationMeasure L β
  let E := clusterEvent A x C.val
  let w (y : Site) := ENNReal.ofReal (attachWeight L C.val y)
  have he : ∀ᵐ ω ∂μ.restrict E, ENNReal.ofReal (rootFlux L A x ω) =
      ∑' y, w y * siteGain A C.val ω y := by
    filter_upwards [ae_restrict_mem (Auxiliary270.measurable_clusterEvent A x C.val),
      ae_restrict_of_ae (Auxiliary57.ae_exterior_clusters_finite hβ A)] with ω hx hf
    exact (rootFlux_event L A C.val x ω hx hf).2
  have hm (y : Site) : Measurable fun ω => w y * siteGain A C.val ω y :=
    measurable_const.mul (measurable_siteGain A C.val y)
  rw [lintegral_congr_ae he, lintegral_tsum (fun y => (hm y).aemeasurable)]
  dsimp only [μ, E]
  unfold drift remaining
  rw [← ENNReal.tsum_mul_left, ← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [lintegral_const_mul _ (measurable_siteGain A C.val y),
    siteGain_integral L β A x C y]
  dsimp only [w]
  ring

private theorem root_integral (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (x : {x : Site // x ∉ A}) :
    let r := ∫ ω, rootFlux L A x ω ∂percolationMeasure L β
    0 ≤ r ∧ ENNReal.ofReal r =
      ∑' C : ExteriorSet A, percolationMeasure L β (clusterEvent A x C.val) *
        drift L β A C.val := by
  have hn : 0 ≤ᵐ[percolationMeasure L β] rootFlux L A x := by
    filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with ω hf
    have h := hf ⟨_, ⟨x, x.property, rfl⟩⟩
    exact (rootFlux_event L A h.toFinset x ω h.coe_toFinset.symm hf).1
  refine ⟨integral_nonneg_of_ae hn, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_rootFlux hL hβ A x) hn,
    Auxiliary270.lintegral_exterior_partition hβ A x]
  exact tsum_congr fun C => event_integral hβ A x C

private theorem derivative_drift (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) :
    HasDerivWithinAt (fun t : ℝ => (attachMoment L t.toNNReal A 2).toReal)
      (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * finLift (drift L β A) C
        ∂percolationMeasure L β).toReal (Set.Ici 0) (β : ℝ) := by
  refine (attachment_derivative hL hβ A).congr_deriv ?_
  rw [Auxiliary270.lintegral_weighted_cluster_sum hβ A]
  let r := fun x : {x : Site // x ∉ A} => ∫ ω, rootFlux L A x ω ∂percolationMeasure L β
  have he (x : {x : Site // x ∉ A}) :
      (∑' C : ExteriorSet A, percolationMeasure L β (clusterEvent A x C.val) *
        drift L β A C.val) = ENNReal.ofReal (r x) := (root_integral hL hβ A x).2.symm
  simp_rw [he]
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top)]
  refine tsum_congr fun x => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg L A x),
    ENNReal.toReal_ofReal (show 0 ≤ r x from (root_integral hL hβ A x).1)]

-- For positive powers the terms at sites of C vanish. The full remaining
-- moment and the corresponding loss therefore add back to the attachment.
private theorem remaining_split (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset Site) (hd : Disjoint C A) (m : ℕ) (hm : 1 ≤ m) :
    remaining L β A C m ≠ ⊤ ∧
    (remaining L β A C m).toReal =
      (attachMoment L β C m).toReal -
        (∑' y, ENNReal.ofReal (attachWeight L C y) *
          (offMoment L β C m y - offMoment L β (C ∪ A) m y)).toReal := by
  let loss := ∑' y, ENNReal.ofReal (attachWeight L C y) *
    (offMoment L β C m y - offMoment L β (C ∪ A) m y)
  have hdels := exterior_deletion_loss_nonneg hL hβ C A hd m hm
  have he : remaining L β A C m + loss = attachMoment L β C m := by
    unfold remaining loss
    rw [← tsum_add, Finset.union_comm A C]
    refine Eq.trans ?_ (tsum_subtype {y : Site | y ∉ C}
      (fun y => ENNReal.ofReal (attachWeight L C y) * offMoment L β C m y)).symm
    refine tsum_congr fun y => ?_
    rw [← mul_add, add_tsub_cancel_of_le (hdels.1 y).1]
    by_cases hy : y ∈ C
    · simp [hy, offMoment_of_mem L β hy (by omega : m ≠ 0)]
    · simp [hy]
  have hf : remaining L β A C m ≠ ⊤ :=
    ne_top_of_le_ne_top (Auxiliary867.attachMoment_lt_top hβ C m).ne
      (he ▸ le_self_add : remaining L β A C m ≤ attachMoment L β C m)
  refine ⟨hf, eq_sub_iff_add_eq.mpr ?_⟩
  rw [← ENNReal.toReal_add hf hdels.2.1.ne, he]

private theorem drift_split (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset Site) (hd : Disjoint C A) :
    let ℓ := fun (m : ℕ) => (∑' y, ENNReal.ofReal (attachWeight L C y) *
      (offMoment L β C m y - offMoment L β (C ∪ A) m y)).toReal
    drift L β A C ≠ ⊤ ∧
    (drift L β A C).toReal = (attachMoment L β C 2).toReal +
      2 * (C.card * (attachMoment L β C 1).toReal) - (ℓ 2 + 2 * C.card * ℓ 1) := by
  obtain ⟨hf₁, he₁⟩ := remaining_split hL hβ A C hd 1 le_rfl
  obtain ⟨hf₂, he₂⟩ := remaining_split hL hβ A C hd 2 (by decide)
  dsimp only [drift]
  have hp : (2 : ℝ≥0∞) * C.card * remaining L β A C 1 ≠ ⊤ := by finiteness
  refine ⟨ENNReal.add_ne_top.mpr ⟨hf₂, hp⟩, ?_⟩
  rw [ENNReal.toReal_add hf₂ hp, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat, ENNReal.toReal_natCast, he₁, he₂]
  ring

-- Combine the three real rows before converting the integral. The pointwise
-- sums are absolutely convergent by finite range.
private theorem combine (L : ℕ) (β : ℝ≥0) (A : Finset Site) (F : Finset Site → ℝ≥0∞)
    (f g h : Finset Site → ℝ)
    (he : ∀ C, Disjoint C A → F C ≠ ⊤ ∧ (F C).toReal = f C + 2 * g C - h C) :
    let μ := percolationMeasure L β
    let T := fun (k : Finset Site → ℝ) (ω : Config) =>
      ∑' B : clustersOff A ω, (mergeRate L A B).toReal * finLift k B
    Integrable (T f) μ → Integrable (T g) μ → Integrable (T h) μ →
    (∫ ω, T f ω ∂μ) + 2 * (∫ ω, T g ω ∂μ) - (∫ ω, T h ω ∂μ) =
      (∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B * finLift F B ∂μ).toReal := by
  intro μ T hf hg hh
  have liftEq (ω : Config) (B : Set Site) (hB : B ∈ clustersOff A ω) :
      finLift F B ≠ ⊤ ∧ (finLift F B).toReal =
        finLift f B + 2 * finLift g B - finLift h B := by
    by_cases hb : B.Finite
    · obtain ⟨C, rfl⟩ := hb.exists_finset_coe
      simp only [finLift_coe]
      exact he C (Finset.disjoint_coe.mp (Auxiliary57.clustersOff_disjoint_seed A ω hB))
    · simp [finLift, hb]
  have hfin (ω : Config) := fun B hB => (liftEq ω B hB).1
  have hrow (ω : Config) : T f ω + 2 * T g ω - T h ω =
      (∑' B : clustersOff A ω, mergeRate L A B * finLift F B).toReal := by
    have hs := weighted_summable L A ω
    dsimp only [T]
    rw [← weighted_real L A A ω (finLift F) (hfin ω), ← tsum_mul_left,
      ← (hs f).tsum_add ((hs g).mul_left 2),
      ← ((hs f).add ((hs g).mul_left 2)).tsum_sub (hs h)]
    refine tsum_congr fun B => ?_
    rw [(liftEq ω B B.property).2]
    ring
  have hi : Integrable (fun ω => T f ω + 2 * T g ω) μ := hf.add (hg.const_mul 2)
  have hn : 0 ≤ᵐ[μ] (fun ω => T f ω + 2 * T g ω - T h ω) := by
    exact Eventually.of_forall fun ω => ENNReal.toReal_nonneg.trans (hrow ω).symm.le
  rw [← integral_const_mul, ← integral_add hf (hg.const_mul 2),
    ← integral_sub hi hh, integral_eq_lintegral_of_nonneg_ae hn (hi.sub hh).aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun ω => by
    rw [hrow, ENNReal.ofReal_toReal (weighted_finite L A A ω (finLift F) (hfin ω))]

end Auxiliary916

/-- Fixed-set derivative of the second attachment moment: `∂_β S₂(A) = T S₂(A) + 2 T(a S₁)(A) - 𝔼^A
∑_C W(A,C) [ℓ 2 C A + 2|C| ℓ 1 C A]`, with `T f(A) = 𝔼^A ∑_C W(A,C) f(C)`. The real analogue of
`fourier_attachment_fixed_set_derivative` for the mark `|·|²`. Proof: box layer by
`merger_generator_deriv` on the exterior configuration, then the lattice limit with `U = A`. -/
theorem second_attachment_fixed_set_hasDerivWithinAt {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let μ := percolationMeasure L β
    let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
    let ℓ := fun (m : ℕ) (A C : Finset Site) =>
      (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)).toReal
    let Tint := fun (A : Finset Site) (f : Finset Site → ℝ) (ω : Bond → Bool) =>
      ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C
    ∀ A : Finset Site,
      (attachMoment L β A 1 < ⊤ ∧ attachMoment L β A 2 < ⊤ ∧
        Integrable (Tint A (S β 2)) μ ∧
        Integrable (Tint A (fun C => (C.card : ℝ) * S β 1 C)) μ ∧
        Integrable (Tint A (fun C => ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A)) μ) →
      HasDerivWithinAt (fun b : ℝ => S b.toNNReal 2 A)
        ((∫ ω, Tint A (S β 2) ω ∂μ) +
          2 * (∫ ω, Tint A (fun C => (C.card : ℝ) * S β 1 C) ω ∂μ) -
          ∫ ω, Tint A (fun C => ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A) ω ∂μ)
        (Set.Ici 0) (β : ℝ) := by
  intro Site μ S ℓ Tint A hA
  obtain ⟨_, _, hf, hg, hh⟩ := hA
  refine (Auxiliary916.derivative_drift hL hβ A).congr_deriv ?_
  exact (Auxiliary916.combine L β A (Auxiliary916.drift L β A) (S β 2)
    (fun C => (C.card : ℝ) * S β 1 C)
    (fun C => ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A)
    (fun C hd => Auxiliary916.drift_split hL hβ A C hd) hf hg hh).symm

end Z6
