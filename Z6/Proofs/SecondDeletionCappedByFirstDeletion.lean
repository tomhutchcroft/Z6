module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.ConditionalContactRowSecondMoment
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.FutureFourierMarkTransportAux

/-!
# Second deletion loss capped by the first deletion loss

cyc:weighted-contact
sec:contacts cyc:pair-tails
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

set_option linter.unusedVariables false

namespace Z6
namespace Auxiliary381

noncomputable abbrev pairE (L : ℕ) (β : ℝ≥0) (d : ℝ≥0∞)
    (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * f A C) / d

theorem pairE_mono {L : ℕ} {β : ℝ≥0} {d : ℝ≥0∞}
    {f g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    (hfg : ∀ A C, f A C ≤ g A C) : pairE L β d f ≤ pairE L β d g := by
  unfold pairE rootBracket
  refine ENNReal.div_le_div_right (lintegral_mono fun ω => ENNReal.div_le_div_right
    (tsum_le_tsum fun C => ?_) _) _
  exact mul_le_mul_right (hfg _ _) _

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

/-- Pointwise coupling inequality `c² ≤ c'² + 2t(c-c') + c² 1[c>t]` for `c' ≤ c`. -/
theorem pt_ineq (c c' : ℝ≥0∞) (hcc : c' ≤ c) (t : ℝ) :
    c ^ 2 ≤ c' ^ 2 + ENNReal.ofReal (2 * t) * (c - c') +
      (if ENNReal.ofReal t < c then c ^ 2 else 0) := by
  split_ifs with hc
  · exact le_add_self
  · rw [add_zero]
    have hc := not_lt.mp hc
    have hc2 : c = c' + (c - c') := (add_tsub_cancel_of_le hcc).symm
    set d := c - c'
    have h1 : c ^ 2 = c' ^ 2 + d * (c + c') := by
      have : (c' + d) ^ 2 = c' ^ 2 + d * ((c' + d) + c') := by ring
      rw [← hc2] at this
      exact this
    have h2 : c + c' ≤ ENNReal.ofReal (2 * t) := by
      have : c + c' ≤ c + c := add_le_add_right hcc c
      refine this.trans ?_
      have h3 : c + c = 2 * c := (two_mul c).symm
      rw [h3, ENNReal.ofReal_mul (by norm_num)]
      simp only [ENNReal.ofReal_ofNat]
      gcongr
    rw [h1, mul_comm (ENNReal.ofReal (2 * t)) d]
    gcongr

/-- The per-site deletion comparison. -/
theorem key_site {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (t : ℝ) :
    offMoment L β A 2 x - offMoment L β (A ∪ C) 2 x ≤
      ENNReal.ofReal (2 * t) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x) +
        ∫⁻ ω, (if ENNReal.ofReal t < ((clusterOff A ω x).encard : ℝ≥0∞) then
          ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 else 0) ∂percolationMeasure L β := by
  rw [tsub_le_iff_right]
  have hc : Measurable fun ω : Bond → Bool => ((clusterOff A ω x).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' A x)
  have hc' : Measurable fun ω : Bond → Bool => ((clusterOff (A ∪ C) ω x).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' (A ∪ C) x)
  have hle : ∀ ω : Bond → Bool, ((clusterOff (A ∪ C) ω x).encard : ℝ≥0∞) ≤
      ((clusterOff A ω x).encard : ℝ≥0∞) := fun ω =>
    ENat.toENNReal_le.2 (Set.encard_le_encard
      (Auxiliary227.clusterOff_mono Finset.subset_union_left ω x))
  have hfin : ∫⁻ ω, ((clusterOff (A ∪ C) ω x).encard : ℝ≥0∞) ∂percolationMeasure L β ≠ ⊤ := by
    have := Auxiliary47.offMoment_lt_top hβ (A ∪ C) 1 x
    unfold offMoment at this
    simpa using this.ne
  have hsub : ∫⁻ ω, (((clusterOff A ω x).encard : ℝ≥0∞) -
      ((clusterOff (A ∪ C) ω x).encard : ℝ≥0∞)) ∂percolationMeasure L β =
      offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x := by
    rw [lintegral_sub hc' hfin (Filter.Eventually.of_forall hle)]
    simp [offMoment]
  have hm1 : Measurable fun ω : Bond → Bool => ((clusterOff (A ∪ C) ω x).encard : ℝ≥0∞) ^ 2 :=
    hc'.pow_const 2
  have hm2 : Measurable fun ω : Bond → Bool => ENNReal.ofReal (2 * t) *
      (((clusterOff A ω x).encard : ℝ≥0∞) - ((clusterOff (A ∪ C) ω x).encard : ℝ≥0∞)) :=
    (hc.sub hc').const_mul _
  calc offMoment L β A 2 x
      = ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β := rfl
    _ ≤ ∫⁻ ω, (((clusterOff (A ∪ C) ω x).encard : ℝ≥0∞) ^ 2 +
          ENNReal.ofReal (2 * t) * (((clusterOff A ω x).encard : ℝ≥0∞) -
            ((clusterOff (A ∪ C) ω x).encard : ℝ≥0∞)) +
          (if ENNReal.ofReal t < ((clusterOff A ω x).encard : ℝ≥0∞) then
            ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 else 0)) ∂percolationMeasure L β :=
        lintegral_mono fun ω => pt_ineq _ _ (hle ω) t
    _ = offMoment L β (A ∪ C) 2 x +
          ENNReal.ofReal (2 * t) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x) +
          ∫⁻ ω, (if ENNReal.ofReal t < ((clusterOff A ω x).encard : ℝ≥0∞) then
            ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 else 0) ∂percolationMeasure L β := by
        rw [lintegral_add_left (f := fun ω => ((clusterOff (A ∪ C) ω x).encard : ℝ≥0∞) ^ 2 +
          ENNReal.ofReal (2 * t) * (((clusterOff A ω x).encard : ℝ≥0∞) -
            ((clusterOff (A ∪ C) ω x).encard : ℝ≥0∞))) (hm1.add hm2),
          lintegral_add_left (f := fun ω => ((clusterOff (A ∪ C) ω x).encard : ℝ≥0∞) ^ 2) hm1,
          lintegral_const_mul (ENNReal.ofReal (2 * t))
            (f := fun ω => ((clusterOff A ω x).encard : ℝ≥0∞) -
              ((clusterOff (A ∪ C) ω x).encard : ℝ≥0∞)) (hc.sub hc'), hsub]
        rfl
    _ = _ := by ring

/-- The row sum over exterior clusters is a weighted sum over exterior sites. -/
theorem row_sum_sites (L : ℕ) (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool)
    (φ : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    (∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * φ C) =
      ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        (((cluster (closeAt A ω) x).encard : ℝ≥0∞) * φ (cluster (closeAt A ω) x)) *
          ENNReal.ofReal (attachWeight L A x) := by
  calc _ = ∑' B : clustersOff A ω, ∑' x : B.1,
        (((B.1.encard : ℝ≥0∞)) * φ B.1) * ENNReal.ofReal (attachWeight L A x) := by
        refine tsum_congr fun B => ?_
        rw [Auxiliary49.mergeRate_finite_left, ENNReal.tsum_mul_left]
        ring
    _ = _ := Auxiliary49.tsum_clustersOff_vertices A ω
        (fun B x => ((B.encard : ℝ≥0∞) * φ B) * ENNReal.ofReal (attachWeight L A x))

theorem sum_tail_eq (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (t : ℝ) :
    (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, (if ENNReal.ofReal t < ((clusterOff A ω x).encard : ℝ≥0∞) then
          ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 else 0) ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
        (if ENNReal.ofReal t < ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) then
          ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) else 0) ∂percolationMeasure L β := by
  have hm : ∀ x : Fin 6 → ℤ, Measurable fun ω : Bond → Bool =>
      (if ENNReal.ofReal t < ((clusterOff A ω x).encard : ℝ≥0∞) then
        ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 else 0) := fun x => by
    have hc : Measurable fun ω : Bond → Bool => ((clusterOff A ω x).encard : ℝ≥0∞) :=
      Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' A x)
    exact Measurable.ite (measurableSet_lt measurable_const hc) (hc.pow_const 2) measurable_const
  have h1 : (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, (if ENNReal.ofReal t < ((clusterOff A ω x).encard : ℝ≥0∞) then
          ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 else 0) ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (if ENNReal.ofReal t < ((clusterOff A ω x).encard : ℝ≥0∞) then
          ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 else 0) ∂percolationMeasure L β := by
    rw [lintegral_tsum fun x => ((hm x).const_mul _).aemeasurable]
    refine tsum_congr fun x => ?_
    rw [lintegral_const_mul _ (hm x)]
  rw [h1]
  refine lintegral_congr fun ω => ?_
  rw [← tsum_subtype_eq_of_support_subset
    (f := fun x : Fin 6 → ℤ => ENNReal.ofReal (attachWeight L A x) *
        (if ENNReal.ofReal t < ((clusterOff A ω x).encard : ℝ≥0∞) then
          ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 else 0))
    (s := {x : Fin 6 → ℤ | x ∉ A}) ?_]
  · refine Eq.trans ?_ (row_sum_sites L A ω (fun C => if ENNReal.ofReal t <
      ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) then ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)
        else 0)).symm
    refine tsum_congr fun x => ?_
    rw [clusterOff_of_notMem x.2]
    by_cases hc : ENNReal.ofReal t < ((cluster (closeAt A ω) x).encard : ℝ≥0∞)
    · simp only [hc, ite_true]
      ring
    · simp [hc]
  · intro x hx
    by_contra hxA
    rw [Set.mem_ofPred_eq, not_not] at hxA
    apply hx
    simp [clusterOff_of_mem hxA]

theorem alg_step (E1 E2 T D : ℝ≥0∞) (ζ h : ℝ) (hζ : 0 < ζ) (hh : 0 ≤ h)
    (hE : E2 ≤ ENNReal.ofReal (2 * (h * ζ)) * E1 + T) :
    E2 / (ENNReal.ofReal ζ * D) ≤
      ENNReal.ofReal (2 * h) * (E1 / D) + (ENNReal.ofReal ζ)⁻¹ * (T / D) := by
  have hz0 : ENNReal.ofReal ζ ≠ 0 := by simpa using hζ
  have hzt : ENNReal.ofReal ζ ≠ ⊤ := ENNReal.ofReal_ne_top
  have e : ENNReal.ofReal (2 * (h * ζ)) = ENNReal.ofReal (2 * h) * ENNReal.ofReal ζ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  have hinv : (ENNReal.ofReal ζ)⁻¹ * ENNReal.ofReal ζ = 1 := ENNReal.inv_mul_cancel hz0 hzt
  calc E2 / (ENNReal.ofReal ζ * D) = (ENNReal.ofReal ζ)⁻¹ * (E2 / D) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hz0) (Or.inl hzt)]
        ring
    _ ≤ (ENNReal.ofReal ζ)⁻¹ *
          ((ENNReal.ofReal (2 * h) * ENNReal.ofReal ζ * E1 + T) / D) := by
        rw [e] at hE
        gcongr
    _ = ENNReal.ofReal (2 * h) * (E1 / D) + (ENNReal.ofReal ζ)⁻¹ * (T / D) := by
        rw [ENNReal.add_div, mul_add]
        congr 1
        calc (ENNReal.ofReal ζ)⁻¹ * (ENNReal.ofReal (2 * h) * ENNReal.ofReal ζ * E1 / D)
            = ((ENNReal.ofReal ζ)⁻¹ * ENNReal.ofReal ζ) *
                (ENNReal.ofReal (2 * h) * (E1 / D)) := by
              simp only [div_eq_mul_inv]
              ring
          _ = _ := by rw [hinv, one_mul]

theorem loss_comparison {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (h : ℝ) (hh : 1 ≤ h) (A C : Finset (Fin 6 → ℤ)) :
    (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A 2 x - offMoment L β (A ∪ C) 2 x)) /
      ENNReal.ofReal (flowG L β * (volumeMoment L β 2).toReal * A.card) ≤
    ENNReal.ofReal (2 * h) *
      ((∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)) /
        ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A.card)) +
    (∫⁻ ω, ∑' C' : clustersOff A ω, ((C' : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L A C' *
        (if ENNReal.ofReal h <
            ((C' : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) then
          ((C' : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) else 0)
        ∂percolationMeasure L β) /
      ENNReal.ofReal (flowG L β * chiReal L β * A.card) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  set ζ := zetaReal L β with hζdef
  have ht : 0 ≤ h * ζ := by positivity
  have hv1 := Auxiliary282.volumeMoment_toReal_eq hβ 1 (Or.inl rfl)
  have hv2 := Auxiliary282.volumeMoment_toReal_eq hβ 2 (Or.inr rfl)
  have hD2 : ENNReal.ofReal (flowG L β * (volumeMoment L β 2).toReal * A.card) =
      ENNReal.ofReal ζ * ENNReal.ofReal (flowG L β * chiReal L β * A.card) := by
    rw [← ENNReal.ofReal_mul hζ.le, hv2]
    congr 1
    simp only [hζdef]
    norm_num
    ring
  have hD1 : ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A.card) =
      ENNReal.ofReal (flowG L β * chiReal L β * A.card) := by
    rw [hv1]
    simp
  have hsum : (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A 2 x - offMoment L β (A ∪ C) 2 x)) ≤
      ENNReal.ofReal (2 * (h * ζ)) * (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)) +
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, (if ENNReal.ofReal (h * ζ) < ((clusterOff A ω x).encard : ℝ≥0∞) then
          ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 else 0) ∂percolationMeasure L β := by
    calc _ ≤ ∑' x : Fin 6 → ℤ, (ENNReal.ofReal (2 * (h * ζ)) *
          (ENNReal.ofReal (attachWeight L A x) *
            (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)) +
          ENNReal.ofReal (attachWeight L A x) *
            ∫⁻ ω, (if ENNReal.ofReal (h * ζ) < ((clusterOff A ω x).encard : ℝ≥0∞) then
              ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 else 0) ∂percolationMeasure L β) := by
          refine tsum_le_tsum fun x => ?_
          calc _ ≤ ENNReal.ofReal (attachWeight L A x) *
                (ENNReal.ofReal (2 * (h * ζ)) *
                  (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x) +
                ∫⁻ ω, (if ENNReal.ofReal (h * ζ) < ((clusterOff A ω x).encard : ℝ≥0∞) then
                  ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 else 0) ∂percolationMeasure L β) := by
                gcongr
                exact key_site hβ A C x (h * ζ)
            _ = _ := by ring
      _ = _ := by rw [tsum_add, ENNReal.tsum_mul_left]
  rw [sum_tail_eq L β A (h * ζ)] at hsum
  have hg : ∀ C' : Set (Fin 6 → ℤ),
      (if ENNReal.ofReal h < (C'.encard : ℝ≥0∞) / ENNReal.ofReal ζ then
        (C'.encard : ℝ≥0∞) / ENNReal.ofReal ζ else 0) =
      (if ENNReal.ofReal (h * ζ) < (C'.encard : ℝ≥0∞) then (C'.encard : ℝ≥0∞) else 0) *
        (ENNReal.ofReal ζ)⁻¹ := by
    intro C'
    have hz0 : ENNReal.ofReal ζ ≠ 0 := by simpa using hζ
    have hiff : ENNReal.ofReal h < (C'.encard : ℝ≥0∞) / ENNReal.ofReal ζ ↔
        ENNReal.ofReal (h * ζ) < (C'.encard : ℝ≥0∞) := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hz0) (Or.inl ENNReal.ofReal_ne_top),
        ENNReal.ofReal_mul (by linarith)]
    by_cases hc : ENNReal.ofReal (h * ζ) < (C'.encard : ℝ≥0∞)
    · simp only [hiff, hc, ↓reduceIte]
      rw [div_eq_mul_inv]
    · simp only [hiff, hc, ↓reduceIte, zero_mul]
  have hnum := Auxiliary301.num_mul_const L β A
    (fun C' => if ENNReal.ofReal (h * ζ) < ((C' : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) then
      ((C' : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) else 0) (ENNReal.ofReal ζ)⁻¹
    (ENNReal.ofReal (flowG L β * chiReal L β * A.card))
    (ENNReal.inv_ne_top.mpr (by simpa using hζ))
  rw [hD1, hD2]
  simp only [hg]
  rw [hnum]
  exact alg_step _ _ _ _ ζ h hζ (by linarith) hsum

/-- Conditional Cauchy-Schwarz for the attachment row, for a measurable row function. -/
theorem sq_row (L : ℕ) (β : ℝ≥0) (g : Set (Fin 6 → ℤ) → ℝ≥0∞) (hg : Measurable g)
    (den : ℝ≥0∞) (A : Finset (Fin 6 → ℤ)) :
    ((∫⁻ ω, ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * g C
      ∂percolationMeasure L β) / den) ^ 2 ≤
    ((∫⁻ ω, ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * 1
      ∂percolationMeasure L β) / den) *
    ((∫⁻ ω, ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * (g C) ^ 2
      ∂percolationMeasure L β) / den) := by
  have e1 := Auxiliary301.num_eq_sites L β A g
  have e2 := Auxiliary301.num_eq_sites L β A (fun _ => (1 : ℝ≥0∞))
  have e3 := Auxiliary301.num_eq_sites L β A (fun C => (g C) ^ 2)
  beta_reduce at e1 e2 e3
  simp only [mul_one] at e2 ⊢
  rw [e1, e2, e3]
  have hw : ∀ x : {x : Fin 6 → ℤ // x ∉ A},
      Measurable fun ω => mergeRate L A (cluster (closeAt A ω) x) := fun x =>
    (Auxiliary2966.mergeRate_measurable L A).comp (measurable_clusterOff A x)
  have hh : ∀ x : {x : Fin 6 → ℤ // x ∉ A},
      Measurable fun ω => g (cluster (closeAt A ω) x) := fun x =>
    hg.comp (measurable_clusterOff A x)
  have hcs := Auxiliary301.cs_tsum (percolationMeasure L β)
    (fun (x : {x : Fin 6 → ℤ // x ∉ A}) ω => mergeRate L A (cluster (closeAt A ω) x))
    (fun (x : {x : Fin 6 → ℤ // x ∉ A}) ω => g (cluster (closeAt A ω) x)) hw hh
  exact Auxiliary301.div_sq_le_mul_div hcs

theorem tail_sq_le {L : ℕ} {β : ℝ≥0}
    (hrow1 : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
      attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A))
    (hrate : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L β 1 A ≤ (flowG L β)⁻¹)
    (g : Set (Fin 6 → ℤ) → ℝ≥0∞) (hg : Measurable g) (A : Finset (Fin 6 → ℤ))
    (hA : A.Nonempty) :
    ((∫⁻ ω, ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * g C
      ∂percolationMeasure L β) / ENNReal.ofReal (flowG L β * chiReal L β * A.card)) ^ 2 ≤
    ENNReal.ofReal (flowG L β)⁻¹ *
      attachmentRow L β (fun _ C => (g C) ^ 2) A := by
  rw [attachmentRow_coe]
  refine (sq_row L β g hg _ A).trans ?_
  gcongr
  have h1 := hrow1 A hA
  rw [attachmentRow_coe] at h1
  rw [h1]
  exact ENNReal.ofReal_le_ofReal (hrate A hA)

theorem vb_tail_sq_le {L : ℕ} {β : ℝ≥0}
    (hrow1 : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
      attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A))
    (hrate : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L β 1 A ≤ (flowG L β)⁻¹)
    (g : Set (Fin 6 → ℤ) → ℝ≥0∞) (hg : Measurable g) :
    volumeBiased L β (finLift fun A : Finset (Fin 6 → ℤ) =>
      ((∫⁻ ω, ∑' C : clustersOff A ω,
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * g C
      ∂percolationMeasure L β) / ENNReal.ofReal (flowG L β * chiReal L β * A.card)) ^ 2) ≤
    ENNReal.ofReal (flowG L β)⁻¹ *
      volumeBiased L β (attachmentRow L β (fun _ C => (g C) ^ 2)) := by
  have hpt : ∀ K : Set (Fin 6 → ℤ), K.Nonempty →
      finLift (fun A : Finset (Fin 6 → ℤ) =>
        ((∫⁻ ω, ∑' C : clustersOff A ω,
          ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * g C
        ∂percolationMeasure L β) / ENNReal.ofReal (flowG L β * chiReal L β * A.card)) ^ 2) K ≤
      ENNReal.ofReal (flowG L β)⁻¹ * attachmentRow L β (fun _ C => (g C) ^ 2) K := by
    intro K hK
    by_cases hKf : K.Finite
    · obtain ⟨A, rfl⟩ : ∃ A : Finset (Fin 6 → ℤ), K = (A : Set (Fin 6 → ℤ)) :=
        ⟨hKf.toFinset, hKf.coe_toFinset.symm⟩
      rw [finLift_coe]
      exact tail_sq_le hrow1 hrate g hg A (by simpa using hK)
    · simp [finLift, hKf]
  unfold volumeBiased
  rw [← mul_div_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.div_le_div_right (lintegral_mono fun ω => ?_) _
  have hK : (cluster ω 0).Nonempty := ⟨0, mem_cluster_self ω 0⟩
  calc _ ≤ ((cluster ω 0).encard : ℝ≥0∞) *
        (ENNReal.ofReal (flowG L β)⁻¹ * attachmentRow L β (fun _ C => (g C) ^ 2) (cluster ω 0)) :=
        mul_le_mul_right (hpt _ hK) _
    _ = _ := by ring

theorem g_sq_le (j : ℕ) (h : ℝ) (hh : 1 ≤ h) (z : ℝ≥0∞) :
    (if ENNReal.ofReal h < z then z else 0) ^ 2 ≤
      ENNReal.ofReal (h ^ (-(j : ℝ))) * z ^ (((j + 2 : ℕ) : ℝ)) := by
  by_cases hz : ENNReal.ofReal h < z
  · simp only [hz, ↓reduceIte]
    rw [ENNReal.rpow_natCast, pow_add]
    have h1 : 1 ≤ ENNReal.ofReal (h ^ (-(j : ℝ))) * z ^ j := by
      have h2 : ENNReal.ofReal h ^ j ≤ z ^ j := pow_le_pow_left' hz.le j
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (h ^ (-(j : ℝ))) * ENNReal.ofReal h ^ j := by
            rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity),
              Real.rpow_neg (by linarith), Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
            simp
        _ ≤ _ := by gcongr
    calc z ^ 2 = 1 * z ^ 2 := (one_mul _).symm
      _ ≤ (ENNReal.ofReal (h ^ (-(j : ℝ))) * z ^ j) * z ^ 2 := by gcongr
      _ = _ := by ring
  · simp [hz]

end Auxiliary381

theorem second_deletion_capped_by_first_deletion_of_inputs
    (h_attachment_row_marginal_and_loss_bounds :
      ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let χ := chiReal L β
          let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                  mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
          (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
            attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
          (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
            volumeBiased L β (attachmentRow L β f) = pair f) ∧
          ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
            attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧
              contactLoss L β m A B ≤ C / G)
    (h_joining_pair_moments_and_power_tails : ∀ (q : ℝ) (hq : 0 ≤ q) (δ M c₀ : ℝ)
      (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let χ := chiReal L β
          let d := flowLambda L β
          let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                  mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
          let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / a
          let single (F : ℝ≥0∞ → ℝ≥0∞) :=
            rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) *
                  ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                    ENNReal.ofReal (interaction L (x.1 - u.1)) *
                      ∑' v : (B : Set (Fin 6 → ℤ)),
                        F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
                ENNReal.ofReal (G * χ ^ 2)
          pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
          pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
          single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
          (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
            (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
              Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
              (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
            (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
              (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
            let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
              1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
            (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
              Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤
                ENNReal.ofReal (C * d ^ P)))
    (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          ∀ h : ℝ, 1 ≤ h →
            let tail (A : Finset Site) := R A (fun C =>
              if ENNReal.ofReal h < Z C then Z C else 0)
            (∀ A C : Finset Site, A.Nonempty → Disjoint A C →
              loss 2 A C ≤ ENNReal.ofReal (2 * h) * loss 1 A C + tail A) ∧
            volumeBiased L β (finLift (fun A => tail A ^ 2)) ≤
              ENNReal.ofReal (C * G⁻¹ * h ^ (-(j : ℝ))) := by
  obtain ⟨Cr, hCr, hrow⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨L₀₁, hL₁⟩ := hrow δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cq, hCq, hjoin⟩ := h_joining_pair_moments_and_power_tails ((j + 2 : ℕ) : ℝ)
    (Nat.cast_nonneg _) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C₂, hC₂, L₀₂, hL₂⟩ := hjoin 1 1 0 0 one_pos one_pos le_rfl le_rfl 0
  refine ⟨Cq, hCq, max (max L₀₁ L₀₂) 1, ?_⟩
  intro L hL T hH β hβ hs hT
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hLa : L₀₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLb : L₀₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hG := Auxiliary282.flowG_pos_stopped hL1 hH hβ hs hT
  obtain ⟨hr1, hr2, hr3⟩ := hL₁ L hLa T hH β hβ hs hT
  obtain ⟨hp, -⟩ := hL₂ L hLb T hH β hβ hs hT
  intro Site G χ ζ Z R ell loss h hh tail
  refine ⟨?_, ?_⟩
  · intro A C hA hdis
    have e : ∀ m : ℕ, loss m (A : Set (Fin 6 → ℤ)) (C : Set (Fin 6 → ℤ)) =
        (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A m x - offMoment L β (A ∪ C) m x)) /
        ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A.card) := fun m => by
      show finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun C' : Finset (Fin 6 → ℤ) =>
        ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card))
          (C : Set (Fin 6 → ℤ))) (A : Set (Fin 6 → ℤ)) = _
      rw [finLift_coe, finLift_coe]
    rw [e 2, e 1]
    exact Auxiliary381.loss_comparison hβ h hh A C
  · have hg : Measurable (fun C : Set (Fin 6 → ℤ) =>
        if ENNReal.ofReal h < (C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) then
          (C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) else 0) := by
      have hZ : Measurable fun C : Set (Fin 6 → ℤ) =>
          (C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) :=
        Bridge.measurable_coe_encard.div_const _
      exact Measurable.ite (measurableSet_lt measurable_const hZ) hZ measurable_const
    have hrate : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L β 1 A ≤ (flowG L β)⁻¹ :=
      fun A hA => (hr3 A ∅ 1 hA (Finset.disjoint_empty_right A) (Or.inl rfl)).1
    have b1 := Auxiliary381.vb_tail_sq_le hr1 hrate _ hg
    have b2 : volumeBiased L β (finLift fun A => tail A ^ 2) ≤
        ENNReal.ofReal (flowG L β)⁻¹ * volumeBiased L β (attachmentRow L β (fun _ C =>
          (if ENNReal.ofReal h < (C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) then
          (C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) else 0) ^ 2)) := b1
    refine b2.trans ?_
    rw [hr2]
    have hp' : Auxiliary381.pairE L β (ENNReal.ofReal (flowG L β * chiReal L β ^ 2))
        (fun A B => Z A ^ ((j + 2 : ℕ) : ℝ) + Z B ^ ((j + 2 : ℕ) : ℝ)) ≤
        ENNReal.ofReal Cq := hp
    have c1 : Auxiliary381.pairE L β (ENNReal.ofReal (flowG L β * chiReal L β ^ 2))
        (fun _ C => (if ENNReal.ofReal h < (C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) then
          (C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) else 0) ^ 2) ≤
        ENNReal.ofReal (h ^ (-(j : ℝ))) * ENNReal.ofReal Cq := by
      calc _ ≤ Auxiliary381.pairE L β (ENNReal.ofReal (flowG L β * chiReal L β ^ 2))
            (fun _ C => ENNReal.ofReal (h ^ (-(j : ℝ))) * Z C ^ ((j + 2 : ℕ) : ℝ)) :=
            Auxiliary381.pairE_mono fun A C => Auxiliary381.g_sq_le j h hh _
        _ = ENNReal.ofReal (h ^ (-(j : ℝ))) *
            Auxiliary381.pairE L β (ENNReal.ofReal (flowG L β * chiReal L β ^ 2))
              (fun _ C => Z C ^ ((j + 2 : ℕ) : ℝ)) :=
            Auxiliary381.pairE_const_mul _ ENNReal.ofReal_ne_top _
        _ ≤ ENNReal.ofReal (h ^ (-(j : ℝ))) *
            Auxiliary381.pairE L β (ENNReal.ofReal (flowG L β * chiReal L β ^ 2))
              (fun A B => Z A ^ ((j + 2 : ℕ) : ℝ) + Z B ^ ((j + 2 : ℕ) : ℝ)) := by
            gcongr
            exact Auxiliary381.pairE_mono fun A C => le_add_self
        _ ≤ _ := by gcongr
    have hpair : volumeBiased L β (attachmentRow L β (fun _ C =>
          (if ENNReal.ofReal h < (C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) then
          (C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) else 0) ^ 2)) ≤
        ENNReal.ofReal (h ^ (-(j : ℝ))) * ENNReal.ofReal Cq := by
      rw [hr2]
      exact c1
    calc _ ≤ ENNReal.ofReal (flowG L β)⁻¹ * (ENNReal.ofReal (h ^ (-(j : ℝ))) *
          ENNReal.ofReal Cq) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end Z6
end
