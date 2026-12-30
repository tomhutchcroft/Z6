module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.LastVisitPairDeletionBoundAux

/-!
# Second-deletion volume truncation: helper lemmas

Pointwise and per-vertex truncation of the second moment against the first, and the vertex form of
the attachment row.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1030

theorem pt_ineq (a b t' z : ℝ≥0∞) (hz0 : z ≠ 0) (hzt : z ≠ ⊤) (ht : t' ≠ ⊤) (hb : b ≤ a) :
    a ^ 2 + 2 * (t' * z) * b ≤
      b ^ 2 + 2 * (t' * z) * a + z * (a * (if t' < a / z then a / z else 0)) := by
  by_cases h : t' < a / z
  · simp only [h, ↓reduceIte]
    have e : z * (a * (a / z)) = a ^ 2 := by
      calc z * (a * (a / z)) = a * (a / z * z) := by ring
        _ = a * a := by rw [ENNReal.div_mul_cancel hz0 hzt]
        _ = a ^ 2 := (sq a).symm
    rw [e]
    calc a ^ 2 + 2 * (t' * z) * b ≤ a ^ 2 + (2 * (t' * z) * a) := by gcongr
      _ ≤ a ^ 2 + (b ^ 2 + 2 * (t' * z) * a) := by exact add_le_add_right (le_add_self (a := 2 * (t' * z) * a) (b := b ^ 2)) _
      _ = _ := by ring
  · simp only [h, ↓reduceIte, mul_zero, add_zero]
    have h1 : a / z ≤ t' := not_lt.1 h
    have h2 : a ≤ t' * z := (ENNReal.div_le_iff hz0 hzt).1 h1
    have hT : t' * z ≠ ⊤ := ENNReal.mul_ne_top ht hzt
    have ha : a ≠ ⊤ := ne_top_of_le_ne_top hT h2
    have hb' : b ≠ ⊤ := ne_top_of_le_ne_top ha hb
    generalize t' * z = T at *
    lift a to ℝ≥0 using ha
    lift b to ℝ≥0 using hb'
    lift T to ℝ≥0 using hT
    have hb2 : b ≤ a := by exact_mod_cast hb
    have ha2 : a ≤ T := by exact_mod_cast h2
    have h3 : a ^ 2 + 2 * T * b ≤ b ^ 2 + 2 * T * a := by
      rw [← NNReal.coe_le_coe]
      push_cast
      have hb3 : (b : ℝ) ≤ a := by exact_mod_cast hb2
      have ha3 : (a : ℝ) ≤ T := by exact_mod_cast ha2
      have hb0 : (0 : ℝ) ≤ b := b.2
      nlinarith [mul_nonneg (sub_nonneg.2 hb3) (sub_nonneg.2 (le_trans hb3 ha3)),
        mul_nonneg (sub_nonneg.2 hb3) (sub_nonneg.2 ha3)]
    exact_mod_cast h3

theorem off_trunc {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A B : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (t' z : ℝ≥0∞) (hz0 : z ≠ 0) (hzt : z ≠ ⊤)
    (ht : t' ≠ ⊤) :
    offMoment L β A 2 x - offMoment L β (A ∪ B) 2 x ≤
      2 * (t' * z) * (offMoment L β A 1 x - offMoment L β (A ∪ B) 1 x) +
        z * ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) *
          (if t' < ((clusterOff A ω x).encard : ℝ≥0∞) / z then
            ((clusterOff A ω x).encard : ℝ≥0∞) / z else 0) ∂percolationMeasure L β := by
  have ha : Measurable fun ω : Bond → Bool => ((clusterOff A ω x).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' A x)
  have hb : Measurable fun ω : Bond → Bool => ((clusterOff (A ∪ B) ω x).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' (A ∪ B) x)
  have hψ : Measurable fun ω : Bond → Bool => ((clusterOff A ω x).encard : ℝ≥0∞) *
      (if t' < ((clusterOff A ω x).encard : ℝ≥0∞) / z then
        ((clusterOff A ω x).encard : ℝ≥0∞) / z else 0) :=
    ha.mul (Measurable.ite (measurableSet_lt measurable_const (ha.div_const z))
      (ha.div_const z) measurable_const)
  have hle : ∀ ω : Bond → Bool, ((clusterOff (A ∪ B) ω x).encard : ℝ≥0∞) ≤
      ((clusterOff A ω x).encard : ℝ≥0∞) := fun ω => by
    exact_mod_cast Set.encard_le_encard (Auxiliary227.clusterOff_mono Finset.subset_union_left ω x)
  have key : (∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β) +
      2 * (t' * z) * ∫⁻ ω, ((clusterOff (A ∪ B) ω x).encard : ℝ≥0∞) ∂percolationMeasure L β ≤
      (∫⁻ ω, ((clusterOff (A ∪ B) ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β) +
      2 * (t' * z) * (∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) ∂percolationMeasure L β) +
      z * ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) *
          (if t' < ((clusterOff A ω x).encard : ℝ≥0∞) / z then
            ((clusterOff A ω x).encard : ℝ≥0∞) / z else 0) ∂percolationMeasure L β := by
    calc _ = ∫⁻ ω, (((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 +
          2 * (t' * z) * ((clusterOff (A ∪ B) ω x).encard : ℝ≥0∞)) ∂percolationMeasure L β := by
          rw [lintegral_add_left (ha.pow_const 2), lintegral_const_mul _ hb]
      _ ≤ ∫⁻ ω, (((clusterOff (A ∪ B) ω x).encard : ℝ≥0∞) ^ 2 +
          2 * (t' * z) * ((clusterOff A ω x).encard : ℝ≥0∞) +
          z * (((clusterOff A ω x).encard : ℝ≥0∞) *
          (if t' < ((clusterOff A ω x).encard : ℝ≥0∞) / z then
            ((clusterOff A ω x).encard : ℝ≥0∞) / z else 0))) ∂percolationMeasure L β :=
          lintegral_mono fun ω => pt_ineq _ _ t' z hz0 hzt ht (hle ω)
      _ = _ := by
          have hm1 : Measurable fun ω : Bond → Bool =>
              ((clusterOff (A ∪ B) ω x).encard : ℝ≥0∞) ^ 2 +
                2 * (t' * z) * ((clusterOff A ω x).encard : ℝ≥0∞) :=
            (hb.pow_const 2).add (ha.const_mul _)
          have hm2 : Measurable fun ω : Bond → Bool =>
              ((clusterOff (A ∪ B) ω x).encard : ℝ≥0∞) ^ 2 := hb.pow_const 2
          rw [lintegral_add_left hm1, lintegral_add_left hm2, lintegral_const_mul _ ha,
            lintegral_const_mul _ hψ]
  have h1B : offMoment L β (A ∪ B) 1 x ≠ ⊤ := (Auxiliary47.offMoment_lt_top hβ _ 1 x).ne
  have hmono : offMoment L β (A ∪ B) 1 x ≤ offMoment L β A 1 x :=
    Auxiliary227.offMoment_anti Finset.subset_union_left 1 x
  have e1 : offMoment L β A 1 x = (offMoment L β A 1 x - offMoment L β (A ∪ B) 1 x) +
      offMoment L β (A ∪ B) 1 x := (tsub_add_cancel_of_le hmono).symm
  simp only [offMoment, pow_one] at key e1 h1B hmono ⊢
  rw [tsub_le_iff_right]
  have hfin : 2 * (t' * z) * ∫⁻ ω, ((clusterOff (A ∪ B) ω x).encard : ℝ≥0∞)
      ∂percolationMeasure L β ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top ht hzt)) h1B
  rw [← ENNReal.add_le_add_iff_right hfin]
  refine key.trans (le_of_eq ?_)
  conv_lhs => rw [e1]
  rw [mul_add]
  ring

theorem num_vertex (L : ℕ) (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) (φ : ℝ≥0∞ → ℝ≥0∞) :
    (∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L (A : Set _) C *
        φ ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) =
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (((clusterOff A ω x).encard : ℝ≥0∞) * φ ((clusterOff A ω x).encard : ℝ≥0∞)) := by
  have h1 : (∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (A : Set _) C * φ ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) =
      ∑' C : clustersOff A ω, ∑' x : (C : Set (Fin 6 → ℤ)),
        ENNReal.ofReal (attachWeight L A x) *
          (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * φ ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) := by
    refine tsum_congr fun C => ?_
    rw [Auxiliary49.mergeRate_finite_left]
    calc _ = (∑' x : (C : Set (Fin 6 → ℤ)), ENNReal.ofReal (attachWeight L A x)) *
          (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * φ ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) := by
          ring
      _ = _ := ENNReal.tsum_mul_right.symm
  rw [h1, Auxiliary49.tsum_clustersOff_vertices A ω (fun B x =>
    ENNReal.ofReal (attachWeight L A x) * ((B.encard : ℝ≥0∞) * φ (B.encard : ℝ≥0∞)))]
  have h2 : (∑' x : {x : Fin 6 → ℤ // x ∉ A},
      ENNReal.ofReal (attachWeight L A x) *
        (((cluster (closeAt A ω) x).encard : ℝ≥0∞) *
          φ ((cluster (closeAt A ω) x).encard : ℝ≥0∞))) =
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (((clusterOff A ω x).encard : ℝ≥0∞) * φ ((clusterOff A ω x).encard : ℝ≥0∞)) := by
    have h3 : ∀ x : {x : Fin 6 → ℤ // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
        (((cluster (closeAt A ω) x).encard : ℝ≥0∞) *
          φ ((cluster (closeAt A ω) x).encard : ℝ≥0∞)) =
        ENNReal.ofReal (attachWeight L A x) *
        (((clusterOff A ω x).encard : ℝ≥0∞) * φ ((clusterOff A ω x).encard : ℝ≥0∞)) := fun x => by
      rw [clusterOff_of_notMem x.2]
    refine (tsum_congr h3).trans ?_
    refine tsum_subtype_eq_of_support_subset
      (f := fun x : Fin 6 → ℤ => ENNReal.ofReal (attachWeight L A x) *
        (((clusterOff A ω x).encard : ℝ≥0∞) * φ ((clusterOff A ω x).encard : ℝ≥0∞)))
      (s := {x : Fin 6 → ℤ | x ∉ A}) ?_
    intro v hv
    by_contra hvA
    rw [Set.mem_ofPred_eq, not_not] at hvA
    apply hv
    simp [clusterOff_of_mem hvA]
  exact h2

theorem lintegral_num_vertex {L : ℕ} {β : ℝ≥0} (A : Finset (Fin 6 → ℤ)) (φ : ℝ≥0∞ → ℝ≥0∞)
    (hφ : Measurable φ) :
    (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (A : Set _) C * φ ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)
        ∂percolationMeasure L β) =
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * φ ((clusterOff A ω x).encard : ℝ≥0∞)
          ∂percolationMeasure L β := by
  simp_rw [num_vertex]
  have hm : ∀ x : Fin 6 → ℤ, Measurable fun ω : Bond → Bool =>
      ((clusterOff A ω x).encard : ℝ≥0∞) * φ ((clusterOff A ω x).encard : ℝ≥0∞) := fun x =>
    (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' A x)).mul
      (hφ.comp (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' A x)))
  rw [lintegral_tsum fun x => ((hm x).const_mul _).aemeasurable]
  exact tsum_congr fun x => lintegral_const_mul _ (hm x)

theorem cs_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ s, g s ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ s, g s ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hg.aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have h2 := pow_le_pow_left' h 2
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h2
  simp only [Nat.cast_ofNat] at h2
  have e : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [e, ENNReal.rpow_one, ENNReal.rpow_one] at h2
  simpa [ENNReal.rpow_two, mul_comm] using h2

theorem cs_vertex (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (g : ℝ≥0∞ → ℝ≥0∞)
    (hg : Measurable g) :
    (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * g ((clusterOff A ω x).encard : ℝ≥0∞)
          ∂percolationMeasure L β) ^ 2 ≤
      (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * 1 ∂percolationMeasure L β) *
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * g ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2
          ∂percolationMeasure L β := by
  have hm : ∀ x : Fin 6 → ℤ, Measurable fun ω : Bond → Bool =>
      ((clusterOff A ω x).encard : ℝ≥0∞) := fun x =>
    Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' A x)
  let ν : Measure ℝ≥0∞ := Measure.sum fun x : Fin 6 → ℤ =>
    ENNReal.ofReal (attachWeight L A x) • (percolationMeasure L β).map
      (fun ω : Bond → Bool => ((clusterOff A ω x).encard : ℝ≥0∞))
  have hν : ∀ h : ℝ≥0∞ → ℝ≥0∞, Measurable h → ∫⁻ s, h s ∂ν =
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, h ((clusterOff A ω x).encard : ℝ≥0∞) ∂percolationMeasure L β := by
    intro h hh
    simp only [ν]
    rw [lintegral_sum_measure]
    refine tsum_congr fun x => ?_
    rw [lintegral_smul_measure, lintegral_map hh (hm x)]
    rfl
  have e : ∀ φ : ℝ≥0∞ → ℝ≥0∞, Measurable φ →
      (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * φ ((clusterOff A ω x).encard : ℝ≥0∞)
          ∂percolationMeasure L β) = ∫⁻ s, s * φ s ∂ν := fun φ hφ =>
    (hν (fun s => s * φ s) (measurable_id.mul hφ)).symm
  have h1 : (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * 1 ∂percolationMeasure L β) =
      (ν.withDensity id) Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have := e (fun _ => 1) measurable_const
    simpa using this
  rw [e g hg, h1, e (fun s => g s ^ 2) (hg.pow_const 2)]
  have := cs_lintegral (ν.withDensity id) g hg
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_id hg,
    lintegral_withDensity_eq_lintegral_mul _ measurable_id (hg.pow_const 2)] at this
  simpa using this

/-- The pair bracket `E` of the statement, with an arbitrary normalisation `d`. -/
noncomputable def pairE (L : ℕ) (β : ℝ≥0) (d : ℝ≥0∞)
    (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * f A C) / d

theorem pairE_eq (L : ℕ) (β : ℝ≥0) (d : ℝ≥0∞)
    (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairE L β d f = rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * f A C) / d := by
  unfold pairE
  rfl

/-- The shape measure of the pair bracket: for every measurable `f` of the three marks
`(Z_A, Z_C, Y)`, `∫ f dν` is the pair bracket of `f`. -/
theorem exists_shape_measure {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ζ gc : ℝ) (d : ℝ≥0∞) :
    ∃ ν : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞), ∀ f : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞, Measurable f →
      ∫⁻ s, f s ∂ν = pairE L β d (fun A C => f ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ,
        (C.encard : ℝ≥0∞) / ENNReal.ofReal ζ, mergeRate L A C / ENNReal.ofReal gc)) := by
  classical
  let sb : (Fin 6 → ℤ) → (Bond → Bool) → ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ := fun b ω =>
    (((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
      ((cluster ω b).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
      mergeRate L (cluster ω 0) (cluster ω b) / ENNReal.ofReal gc)
  let wb : (Fin 6 → ℤ) → (Bond → Bool) → ℝ≥0∞ := fun b ω =>
    if b ∈ cluster ω 0 then 0 else mergeRate L (cluster ω 0) (cluster ω b)
  have hmr : ∀ b, Measurable fun ω : Bond → Bool => mergeRate L (cluster ω 0) (cluster ω b) :=
    fun b => (Auxiliary282.measurable_mergeRate L).comp
      ((Bridge.measurable_cluster 0).prodMk (Bridge.measurable_cluster b))
  have hsb : ∀ b, Measurable (sb b) := fun b =>
    (((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).div_const _).prodMk
      (((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster b)).div_const _).prodMk
        ((hmr b).div_const _)))
  have hwb : ∀ b, Measurable (wb b) := fun b =>
    Measurable.ite (measurableSet_mem_cluster b) measurable_const (hmr b)
  refine ⟨d⁻¹ • Measure.sum fun b => (percolationMeasure L β).withDensity (wb b) |>.map (sb b),
    ?_⟩
  intro f hf
  rw [lintegral_smul_measure, lintegral_sum_measure]
  have h1 : ∀ b, ∫⁻ s, f s ∂((percolationMeasure L β).withDensity (wb b)).map (sb b) =
      ∫⁻ ω, wb b ω * f (sb b ω) ∂percolationMeasure L β := by
    intro b
    rw [lintegral_map hf (hsb b)]
    exact lintegral_withDensity_eq_lintegral_mul _ (hwb b) (hf.comp (hsb b))
  simp_rw [h1]
  unfold pairE rootBracket
  rw [ENNReal.div_eq_inv_mul, smul_eq_mul]
  congr 1
  rw [← lintegral_tsum (f := fun b ω => wb b ω * f (sb b ω))
    fun b => ((hwb b).mul (hf.comp (hsb b))).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  have hne0 : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 := by
    have h0 : (cluster ω 0).Nonempty := ⟨0, mem_cluster_self ω 0⟩
    have : (cluster ω 0).encard ≠ 0 := Set.encard_ne_zero.mpr h0
    exact_mod_cast this
  have hnetop : ((cluster ω 0).encard : ℝ≥0∞) ≠ ⊤ := by
    have : (cluster ω 0).encard ≠ ⊤ := Set.encard_ne_top_iff.mpr (hω 0)
    exact_mod_cast this
  have hiff : ∀ b, cluster ω b = cluster ω 0 ↔ b ∈ cluster ω 0 := fun b =>
    ⟨fun h => h ▸ mem_cluster_self ω b, fun h => cluster_eq_of_mem h⟩
  have hconst : ∀ (C : Set (Fin 6 → ℤ)) (X : ℝ≥0∞),
      ∑' _b : C, X = (C.encard : ℝ≥0∞) * X := by
    intro C X
    simp [mul_comm]
  have key : (∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
      ((cluster ω 0).encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (cluster ω 0) C *
        f (((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
          ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
          mergeRate L (cluster ω 0) C / ENNReal.ofReal gc)) =
      ((cluster ω 0).encard : ℝ≥0∞) * ∑' b, wb b ω * f (sb b ω) := by
    calc _ = ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
          ((cluster ω 0).encard : ℝ≥0∞) * ∑' _b : (C : Set (Fin 6 → ℤ)),
            (mergeRate L (cluster ω 0) C *
              f (((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
                ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
                mergeRate L (cluster ω 0) C / ENNReal.ofReal gc)) := by
          refine tsum_congr fun C => ?_
          rw [hconst]
          ring
      _ = ((cluster ω 0).encard : ℝ≥0∞) * ∑' C : {C : Set (Fin 6 → ℤ) //
            C ∈ clusters ω ∧ C ≠ cluster ω 0}, ∑' _b : (C : Set (Fin 6 → ℤ)),
            (mergeRate L (cluster ω 0) C *
              f (((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
                ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
                mergeRate L (cluster ω 0) C / ENNReal.ofReal gc)) := by
          rw [ENNReal.tsum_mul_left]
      _ = _ := by
          rw [Auxiliary59.weighted_cluster_partition ω (cluster ω 0) (fun _ C =>
            mergeRate L (cluster ω 0) C *
              f (((cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal ζ,
                (C.encard : ℝ≥0∞) / ENNReal.ofReal ζ,
                mergeRate L (cluster ω 0) C / ENNReal.ofReal gc))]
          congr 1
          refine tsum_congr fun b => ?_
          by_cases hb : b ∈ cluster ω 0
          · simp [wb, hb, (hiff b).mpr hb]
          · simp [wb, hb, mt (hiff b).mp hb]
            rfl
  rw [key, ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]

theorem pairE_mono_on {L : ℕ} {β : ℝ≥0} {d : ℝ≥0∞}
    {f g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    (hfg : ∀ (ω : Bond → Bool) (C : Set (Fin 6 → ℤ)), C ∈ clusters ω → C ≠ cluster ω 0 →
      f (cluster ω 0) C ≤ g (cluster ω 0) C) : pairE L β d f ≤ pairE L β d g := by
  unfold pairE rootBracket
  refine ENNReal.div_le_div_right (lintegral_mono fun ω => ENNReal.div_le_div_right
    (tsum_le_tsum fun C => ?_) _) _
  exact mul_le_mul_right (hfg ω C.1 C.2.1 C.2.2) _

theorem pairE_const_mul {L : ℕ} {β : ℝ≥0} {d : ℝ≥0∞} (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairE L β d (fun A C => c * f A C) = c * pairE L β d f := by
  unfold pairE rootBracket
  rw [← mul_div_assoc, ← lintegral_const_mul' c _ hc]
  congr 2
  funext ω
  have h1 : ∀ C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
      ((cluster ω 0).encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (cluster ω 0) C * (c * f (cluster ω 0) C) =
      c * (((cluster ω 0).encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (cluster ω 0) C * f (cluster ω 0) C) := fun C => by ring
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left, mul_div_assoc]

theorem loss_trunc {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (A B : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) (t : ℝ) :
    (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A 2 x - offMoment L β (A ∪ B) 2 x)) /
        ENNReal.ofReal (flowG L β * (volumeMoment L β 2).toReal * A.card) ≤
      ENNReal.ofReal (2 * t) * ((∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A 1 x - offMoment L β (A ∪ B) 1 x)) /
          ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A.card)) +
      (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
          mergeRate L (A : Set _) C *
          (if ENNReal.ofReal t < ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) /
              ENNReal.ofReal (zetaReal L β) then
            ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) else 0)
          ∂percolationMeasure L β) / ENNReal.ofReal (flowG L β * chiReal L β * A.card) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hv1 := Auxiliary282.volumeMoment_toReal_eq hβ 1 (Or.inl rfl)
  have hv2 := Auxiliary282.volumeMoment_toReal_eq hβ 2 (Or.inr rfl)
  simp only [Nat.sub_self, pow_zero, mul_one, show 2 - 1 = 1 from rfl, pow_one] at hv1 hv2
  rw [hv1, hv2]
  have hD2 : ENNReal.ofReal (flowG L β * (chiReal L β * zetaReal L β) * A.card) =
      ENNReal.ofReal (flowG L β * chiReal L β * A.card) * ENNReal.ofReal (zetaReal L β) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hD0 : ENNReal.ofReal (flowG L β * chiReal L β * A.card) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hDt : ENNReal.ofReal (flowG L β * chiReal L β * A.card) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2t : ENNReal.ofReal (2 * t) = 2 * ENNReal.ofReal t := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hz0 : ENNReal.ofReal (zetaReal L β) ≠ 0 := (ENNReal.ofReal_pos.2 hζ).ne'
  have hzt : ENNReal.ofReal (zetaReal L β) ≠ ⊤ := ENNReal.ofReal_ne_top
  have ht : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
  generalize ENNReal.ofReal (zetaReal L β) = z at *
  generalize ENNReal.ofReal t = t' at *
  have hψ : Measurable (fun s : ℝ≥0∞ => if t' < s / z then s / z else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_id.div_const z))
      (measurable_id.div_const z) measurable_const
  rw [lintegral_num_vertex A (fun s => if t' < s / z then s / z else 0) hψ, hD2, h2t]
  generalize ENNReal.ofReal (flowG L β * chiReal L β * A.card) = D at *
  have hell : (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A 2 x - offMoment L β (A ∪ B) 2 x)) ≤
      2 * (t' * z) * (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A 1 x - offMoment L β (A ∪ B) 1 x)) +
      z * ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) *
          (if t' < ((clusterOff A ω x).encard : ℝ≥0∞) / z then
            ((clusterOff A ω x).encard : ℝ≥0∞) / z else 0) ∂percolationMeasure L β := by
    calc _ ≤ ∑' x : Fin 6 → ℤ, (2 * (t' * z) * (ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A 1 x - offMoment L β (A ∪ B) 1 x)) +
          z * (ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) *
          (if t' < ((clusterOff A ω x).encard : ℝ≥0∞) / z then
            ((clusterOff A ω x).encard : ℝ≥0∞) / z else 0) ∂percolationMeasure L β)) := by
          refine tsum_le_tsum fun x => ?_
          calc _ ≤ ENNReal.ofReal (attachWeight L A x) * (2 * (t' * z) *
              (offMoment L β A 1 x - offMoment L β (A ∪ B) 1 x) +
              z * ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) *
                (if t' < ((clusterOff A ω x).encard : ℝ≥0∞) / z then
                  ((clusterOff A ω x).encard : ℝ≥0∞) / z else 0) ∂percolationMeasure L β) :=
                mul_le_mul_right (off_trunc hβ A B x t' z hz0 hzt ht) _
            _ = _ := by ring
      _ = _ := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  calc _ ≤ (2 * (t' * z) * (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A 1 x - offMoment L β (A ∪ B) 1 x)) +
      z * ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) *
          (if t' < ((clusterOff A ω x).encard : ℝ≥0∞) / z then
            ((clusterOff A ω x).encard : ℝ≥0∞) / z else 0) ∂percolationMeasure L β) / (D * z) :=
        ENNReal.div_le_div_right hell _
    _ = _ := by
        generalize (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A 1 x - offMoment L β (A ∪ B) 1 x)) = e1
        generalize (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
          ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) *
            (if t' < ((clusterOff A ω x).encard : ℝ≥0∞) / z then
              ((clusterOff A ω x).encard : ℝ≥0∞) / z else 0) ∂percolationMeasure L β) = e2
        have e : 2 * (t' * z) * e1 + z * e2 = z * (2 * t' * e1 + e2) := by ring
        rw [e, mul_comm D z, ENNReal.mul_div_mul_left _ _ hz0 hzt, ENNReal.add_div]
        simp only [div_eq_mul_inv]
        ring

theorem tail_sq_le (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (g : ℝ≥0∞ → ℝ≥0∞)
    (hg : Measurable g)
    (hD : attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A))
    (hD2 : attachRate L β 1 A ≤ (flowG L β)⁻¹) :
    ((∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L (A : Set _) C * g ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)
        ∂percolationMeasure L β) /
        ENNReal.ofReal (flowG L β * chiReal L β * A.card)) ^ 2 ≤
      ENNReal.ofReal (flowG L β)⁻¹ * attachmentRow L β
        (fun _ C => g (C.encard : ℝ≥0∞) ^ 2) A := by
  rw [attachmentRow_coe] at hD
  rw [attachmentRow_coe]
  rw [lintegral_num_vertex A g hg]
  rw [lintegral_num_vertex A (fun _ => 1) measurable_const] at hD
  rw [lintegral_num_vertex A (fun s => g s ^ 2) (hg.pow_const 2)]
  have hcs := cs_vertex L β A g hg
  have h1 : (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * 1 ∂percolationMeasure L β) /
        ENNReal.ofReal (flowG L β * chiReal L β * A.card) ≤ ENNReal.ofReal (flowG L β)⁻¹ := by
    refine hD.trans_le (ENNReal.ofReal_le_ofReal hD2)
  generalize ENNReal.ofReal (flowG L β * chiReal L β * A.card) = D at *
  generalize (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * 1 ∂percolationMeasure L β) = n1 at *
  generalize (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * g ((clusterOff A ω x).encard : ℝ≥0∞)
          ∂percolationMeasure L β) = ng at *
  generalize (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * g ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2
          ∂percolationMeasure L β) = ngg at *
  calc (ng / D) ^ 2 = ng ^ 2 * (D⁻¹) ^ 2 := by rw [div_eq_mul_inv, mul_pow]
    _ ≤ (n1 * ngg) * (D⁻¹) ^ 2 := by gcongr
    _ = (n1 / D) * (ngg / D) := by
        simp only [div_eq_mul_inv]
        ring
    _ ≤ ENNReal.ofReal (flowG L β)⁻¹ * (ngg / D) := by gcongr

end Auxiliary1030
end Z6

end
