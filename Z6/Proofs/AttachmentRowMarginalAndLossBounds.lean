module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Foundations.TreeGraphBounds

/-!
# Attachment row: marginal identity and pointwise row and loss bounds

The row identity `R_A 1 = D_1(A)` is a rearrangement of the exterior clusters into vertices; the
marginal identity `Ê R_A f = E_p f` uses the conditioning identity on the root cluster; `D_m ≤
G⁻¹` and `0 ≤ L_m ≤ G⁻¹` (so `C = 1`) follow from the deletion-loss positivity.
-/

public section

open Classical
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1004

/-- The row sum over the exterior clusters. -/
private noncomputable def rowSum (L : ℕ) (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * f A C

/-- The summand, truncated to zero on infinite clusters. -/
private noncomputable def gTrunc (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (A : Finset (Fin 6 → ℤ)) (K : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  if K.Finite then (K.encard : ℝ≥0∞) * f (A : Set (Fin 6 → ℤ)) K else 0

/-- The row sum, written over vertices, with the truncated summand. -/
private noncomputable def psi (L : ℕ) (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' x : {x : Fin 6 → ℤ // x ∉ A},
    ENNReal.ofReal (attachWeight L A x) * gTrunc f A (cluster (closeAt A ω) x)

private theorem rowSum_eq (L : ℕ) (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) :
    rowSum L f A ω = ∑' x : {x : Fin 6 → ℤ // x ∉ A},
      ((cluster (closeAt A ω) x).encard : ℝ≥0∞) * ENNReal.ofReal (attachWeight L A x) *
        f A (cluster (closeAt A ω) x) := by
  unfold rowSum
  calc
    _ = ∑' B : clustersOff A ω, ∑' x : B.1,
        (B.1.encard : ℝ≥0∞) * ENNReal.ofReal (attachWeight L A x) * f A B.1 := by
      apply tsum_congr
      intro B
      rw [Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    _ = _ := Auxiliary49.tsum_clustersOff_vertices A ω
      (fun B x => (B.encard : ℝ≥0∞) * ENNReal.ofReal (attachWeight L A x) * f A B)

private theorem cluster_closeAt_finite {A : Finset (Fin 6 → ℤ)} {ω : Bond → Bool}
    (hω : ∀ x : Fin 6 → ℤ, (cluster ω x).Finite) (x : Fin 6 → ℤ) :
    (cluster (closeAt A ω) x).Finite :=
  (hω x).subset fun z hz => isUpperSet_connection x z (Auxiliary13.closeAt_le A ω) hz

private theorem rowSum_eq_psi (L : ℕ) (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (A : Finset (Fin 6 → ℤ)) {ω : Bond → Bool} (hω : ∀ x : Fin 6 → ℤ, (cluster ω x).Finite) :
    rowSum L f A ω = psi L f A ω := by
  rw [rowSum_eq, psi]
  refine tsum_congr fun x => ?_
  simp only [gTrunc, cluster_closeAt_finite hω (x : Fin 6 → ℤ), ↓reduceIte]
  ring

private theorem measurable_gTrunc_cluster (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => gTrunc f A (cluster ω x) := by
  have h : (fun ω : Bond → Bool => gTrunc f A (cluster ω x)) = fun ω =>
      ∑' B : Finset (Fin 6 → ℤ), {ω' : Bond → Bool | cluster ω' x = (B : Set (Fin 6 → ℤ))}.indicator
        (fun _ => (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * f A (B : Set (Fin 6 → ℤ)))) ω := by
    funext ω
    by_cases hfin : (cluster ω x).Finite
    · rw [tsum_eq_single hfin.toFinset]
      · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, Set.Finite.coe_toFinset])]
        simp only [gTrunc, hfin, ↓reduceIte, Set.Finite.coe_toFinset]
      · intro B hB
        refine Set.indicator_of_notMem (fun h => hB ?_) _
        simp only [Set.mem_ofPred_eq] at h
        rw [← Finset.coe_inj, Set.Finite.coe_toFinset, h]
    · have h0 : ∀ B : Finset (Fin 6 → ℤ), {ω' : Bond → Bool | cluster ω' x = (B : Set (Fin 6 → ℤ))}.indicator
          (fun _ => (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * f A (B : Set (Fin 6 → ℤ)))) ω = 0 := by
        intro B
        refine Set.indicator_of_notMem (fun h => hfin ?_) _
        simp only [Set.mem_ofPred_eq] at h
        rw [h]
        exact B.finite_toSet
      simp only [h0, tsum_zero, gTrunc, hfin, ↓reduceIte]
  rw [h]
  exact Measurable.tsum fun B => measurable_const.indicator (measurableSet_cluster_eq x _)

private theorem measurable_psi (L : ℕ) (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (A : Finset (Fin 6 → ℤ)) : Measurable (psi L f A) :=
  Measurable.tsum fun x => measurable_const.mul
    ((measurable_gTrunc_cluster f A x).comp (measurable_closeAt A))

private theorem psi_closeAt (L : ℕ) (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) :
    psi L f A (closeAt A ω) = psi L f A ω := by
  simp only [psi, Auxiliary49.closeAt_idem]

private theorem lintegral_rowSum_eq_psi {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) (A : Finset (Fin 6 → ℤ)) :
    ∫⁻ ω, rowSum L f A ω ∂percolationMeasure L β = ∫⁻ ω, psi L f A ω ∂percolationMeasure L β := by
  refine lintegral_congr_ae ?_
  filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
  exact rowSum_eq_psi L f A hω

private theorem lintegral_rowSum_one (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) :
    ∫⁻ ω, rowSum L (fun _ _ => 1) A ω ∂percolationMeasure L β = attachMoment L β A 1 := by
  simp only [attachMoment]
  have hrow : ∀ ω, rowSum L (fun _ _ => 1) A ω = ∑' x : {x : Fin 6 → ℤ // x ∉ A},
      ENNReal.ofReal (attachWeight L A x) * ((clusterOff A ω x).encard : ℝ≥0∞) ^ 1 := by
    intro ω
    rw [rowSum_eq]
    refine tsum_congr fun x => ?_
    rw [clusterOff_of_notMem x.2, pow_one, mul_one, mul_comm]
  simp_rw [hrow]
  have htsum : (∫⁻ ω, ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ENNReal.ofReal (attachWeight L A x) * ((clusterOff A ω x).encard : ℝ≥0∞) ^ 1
          ∂percolationMeasure L β) =
      ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ∫⁻ ω, ENNReal.ofReal (attachWeight L A x) * ((clusterOff A ω x).encard : ℝ≥0∞) ^ 1
          ∂percolationMeasure L β := by
    apply lintegral_tsum
    intro x
    exact (measurable_const.mul ((Auxiliary49.measurable_off_cluster_card A x).pow_const 1)).aemeasurable
  rw [htsum]
  refine tsum_congr fun x => ?_
  rw [lintegral_const_mul _ ((Auxiliary49.measurable_off_cluster_card A x).pow_const 1)]
  rfl

private theorem measure_root_empty (L : ℕ) (β : ℝ≥0) :
    percolationMeasure L β {ω | cluster ω 0 = ((∅ : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ))} = 0 := by
  have h : {ω : Bond → Bool | cluster ω 0 = ((∅ : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ))} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro heq
    have hself := mem_cluster_self ω 0
    rw [heq] at hself
    simp at hself
  rw [h, measure_empty]

/-- The marginal identity `Ê R_A f = E_p f`. -/
private theorem volumeBiased_attachmentRow {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 ≤ flowG L β)
    (hcond : ∀ (A : Finset (Fin 6 → ℤ)) (E : Set (Bond → Bool)), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (attachmentRow L β f) =
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            mergeRate L A C * f A C) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
  set P := percolationMeasure L β with hP
  let N : Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun A => ∫⁻ ω, rowSum L f A ω ∂P
  let PA : Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun A => P {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}
  have hR : rootBracket L β (fun ω A =>
        ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            mergeRate L A C * f A C) = ∑' A, N A * PA A := by
    unfold rootBracket
    have h1 : ∀ᵐ ω ∂P, (∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
          ((cluster ω 0).encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            mergeRate L (cluster ω 0) C * f (cluster ω 0) C) / ((cluster ω 0).encard : ℝ≥0∞) =
        ∑' A : Finset (Fin 6 → ℤ), {ω' : Bond → Bool |
          cluster ω' 0 = (A : Set (Fin 6 → ℤ))}.indicator (fun ω'' => psi L f A ω'') ω := by
      filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
      have hfin := hω 0
      rw [tsum_eq_single hfin.toFinset]
      · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, Set.Finite.coe_toFinset])]
        have hA : cluster ω 0 = (hfin.toFinset : Set (Fin 6 → ℤ)) :=
          (Set.Finite.coe_toFinset hfin).symm
        generalize hfin.toFinset = A at hA ⊢
        rw [hA]
        have hs := tsum_congr_set_coe
          (fun C : Set (Fin 6 → ℤ) => ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            (C.encard : ℝ≥0∞) * mergeRate L A C * f A C)
          (Auxiliary49.clustersOff_eq_of_root_cluster_eq ω A hA)
        have hne : ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ≠ 0 := by
          have h0 : (0 : Fin 6 → ℤ) ∈ (A : Set (Fin 6 → ℤ)) := hA ▸ mem_cluster_self ω 0
          exact_mod_cast (Set.encard_ne_zero.2 ⟨0, h0⟩)
        have hnt : ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ≠ ⊤ := by
          rw [Set.encard_coe_eq_coe_finsetCard]; simp
        have hs' : (∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ (A : Set (Fin 6 → ℤ))},
            ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
              mergeRate L A C * f A C) = ∑' C : clustersOff A ω,
            ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
              mergeRate L A C * f A C := hs.symm
        rw [hs']
        have hsum : (∑' C : clustersOff A ω, ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * f A C) =
            ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * rowSum L f A ω := by
          rw [rowSum, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun C => ?_
          ring
        rw [hsum, mul_comm ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞), ENNReal.mul_div_cancel_right hne hnt]
        exact rowSum_eq_psi L f A hω
      · intro B hB
        refine Set.indicator_of_notMem (fun h => hB ?_) _
        simp only [Set.mem_ofPred_eq] at h
        rw [← Finset.coe_inj, Set.Finite.coe_toFinset, h]
    rw [lintegral_congr_ae h1, lintegral_tsum fun A =>
      ((measurable_psi L f A).indicator (measurableSet_cluster_eq 0 A)).aemeasurable]
    refine tsum_congr fun A => ?_
    have hS := measurableSet_cluster_eq 0 (A : Set (Fin 6 → ℤ))
    rw [lintegral_indicator hS]
    have h2 : ∫⁻ ω in {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}, psi L f A ω ∂P =
        ∫⁻ ω, psi L f A (closeAt A ω) *
          {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun ω => ?_
      by_cases h : ω ∈ {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} <;> simp [h, psi_closeAt]
    rw [h2, Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β A 0 (fun E hE => by
      have := hcond A E hE
      simpa using this) (psi L f A) (measurable_psi L f A)]
    simp only [psi_closeAt]
    show _ = N A * PA A
    rw [← lintegral_rowSum_eq_psi hβ f A]
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have hy : ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      ENNReal.ofReal (flowG L β * chiReal L β) * susceptibility L β := by
    rw [show flowG L β * chiReal L β ^ 2 = (flowG L β * chiReal L β) * chiReal L β by ring,
      ENNReal.ofReal_mul (mul_nonneg hG hχ.le), chiReal_coe,
      ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hterm : ∀ A : Finset (Fin 6 → ℤ),
      PA A * (((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * attachmentRow L β f (A : Set (Fin 6 → ℤ))) =
        N A * PA A * (ENNReal.ofReal (flowG L β * chiReal L β))⁻¹ := by
    intro A
    rw [attachmentRow_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    by_cases hA : A = ∅
    · subst hA
      have h0 : PA ∅ = 0 := measure_root_empty L β
      rw [h0]; simp
    · have hc : (A.card : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hA)
      have hct : (A.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [ENNReal.ofReal_mul (mul_nonneg hG hχ.le), ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inr hct) (Or.inl ENNReal.ofReal_ne_top)]
      have key : ∀ p n y c : ℝ≥0∞, c ≠ 0 → c ≠ ⊤ → p * (c * (y⁻¹ * c⁻¹ * n)) = n * p * y⁻¹ := by
        intro p n y c h0 ht
        calc p * (c * (y⁻¹ * c⁻¹ * n)) = n * p * y⁻¹ * (c * c⁻¹) := by ring
          _ = _ := by rw [ENNReal.mul_inv_cancel h0 ht, mul_one]
      exact key _ _ _ _ hc hct
  unfold volumeBiased
  rw [show (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * attachmentRow L β f (cluster ω 0) ∂P) = _ from
    lintegral_comp_cluster_eq_tsum hβ (fun K => (K.encard : ℝ≥0∞) * attachmentRow L β f K), hR]
  have hsum : (∑' A : Finset (Fin 6 → ℤ), P {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
      (((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * attachmentRow L β f (A : Set (Fin 6 → ℤ)))) =
      ∑' A, N A * PA A * (ENNReal.ofReal (flowG L β * chiReal L β))⁻¹ := tsum_congr hterm
  rw [hsum]
  rw [ENNReal.tsum_mul_right, hy, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inr (susceptibility_lt_top hβ).ne) (Or.inl ENNReal.ofReal_ne_top)]
  ring

/-- The row identity `R_A 1 = D_1(A)`. -/
private theorem attachmentRow_one {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) :
    attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A) := by
  have hN := lintegral_rowSum_one L β A
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have hS : attachMoment L β A 1 ≠ ⊤ :=
    ((Auxiliary49.attachMoment_le hL β A 1).trans_lt
      (ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hβ 1))).ne
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  rw [attachmentRow_coe]
  change (∫⁻ ω, rowSum L (fun _ _ => 1) A ω ∂percolationMeasure L β) /
    ENNReal.ofReal (flowG L β * chiReal L β * A.card) = _
  rw [hN, attachRate, volumeMoment_one, ← chiReal_coe,
    ENNReal.ofReal_div_of_pos (mul_pos (mul_pos hG hcard) hχ), ENNReal.ofReal_toReal hS,
    mul_right_comm]

private theorem attachRate_le_inv {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (k : ℕ) (A : Finset (Fin 6 → ℤ)) :
    attachRate L β k A ≤ (flowG L β)⁻¹ := by
  have htop : (A.card : ℝ≥0∞) * volumeMoment L β k < ⊤ :=
    ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hβ k)
  have hnum : (attachMoment L β A k).toReal ≤
      (A.card : ℝ) * (volumeMoment L β k).toReal := by
    have h := ENNReal.toReal_mono htop.ne (Auxiliary49.attachMoment_le hL β A k)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h
  by_cases hcardzero : A.card = 0
  · have hrate : attachRate L β k A = 0 := by simp [attachRate, hcardzero]
    simp [hrate, le_of_lt (inv_pos.mpr hG)]
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcardzero
  by_cases hmzero : (volumeMoment L β k).toReal = 0
  · have hrate : attachRate L β k A = 0 := by simp [attachRate, hmzero]
    simp [hrate, le_of_lt (inv_pos.mpr hG)]
  have hmpos : 0 < (volumeMoment L β k).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hmzero)
  have hden : 0 < flowG L β * (A.card : ℝ) * (volumeMoment L β k).toReal :=
    mul_pos (mul_pos hG hcard) hmpos
  rw [attachRate]
  apply (div_le_iff₀ hden).mpr
  calc
    (attachMoment L β A k).toReal ≤ (A.card : ℝ) * (volumeMoment L β k).toReal := hnum
    _ = (flowG L β)⁻¹ * (flowG L β * (A.card : ℝ) * (volumeMoment L β k).toReal) := by
      field_simp

private theorem denominator_eq {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ) (hm : m = 1 ∨ m = 2)
    (A : Finset (Fin 6 → ℤ)) :
    flowG L β * chiReal L β * zetaReal L β ^ (m - 1) * A.card =
      flowG L β * A.card * (volumeMoment L β m).toReal := by
  rcases hm with rfl | rfl
  · simp only [Nat.sub_self, pow_zero, mul_one, volumeMoment_one, ← chiReal_coe]
    ring
  · rw [volumeMoment_two, volumeSecondMoment_toReal_eq hβ]
    simp only [Nat.add_one_sub_one, pow_one]
    ring

private theorem num_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A B : Finset (Fin 6 → ℤ)) (m : ℕ) (hm : 1 ≤ m)
    (hnum : (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ B) m x)).toReal =
      contactLossNum L β m A B) :
    contactLossNum L β m A B ≤ (attachMoment L β A m).toReal := by
  have hle : (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ B) m x)) ≤ attachMoment L β A m := by
    calc _ ≤ ∑' x, ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x :=
          tsum_le_tsum fun x => mul_le_mul_right tsub_le_self _
      _ = attachMoment L β A m := by
          unfold attachMoment
          symm
          refine tsum_subtype_eq_of_support_subset (s := {x | x ∉ A})
            (f := fun x => ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x) ?_
          intro x hx
          by_contra hxA
          have hxA : x ∈ A := by simpa using hxA
          exact hx (by simp [offMoment_of_mem L β hxA (Nat.one_le_iff_ne_zero.mp hm)])
  have htop : (A.card : ℝ≥0∞) * volumeMoment L β m < ⊤ :=
    ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hβ m)
  have hne : attachMoment L β A m ≠ ⊤ :=
    ((Auxiliary49.attachMoment_le hL β A m).trans_lt htop).ne
  rw [← hnum]
  exact ENNReal.toReal_mono hne hle

end Auxiliary1004

set_option linter.unusedVariables false in
theorem attachment_row_marginal_and_loss_bounds_of_inputs
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      (∀ k : ℕ, 1 ≤ k →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
          ((rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
          (Set.Ici 0) β) ∧
      volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f A) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f B) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      vRate L β = 3 * vbCov L β (attachRate L β 1)
        (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (A C : Finset (Fin 6 → ℤ)) (hAC : Disjoint A C) (m : ℕ) (hm : 1 ≤ m),
      let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)
      let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
      let Lm := ℓ.toReal / normalizer
      let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
      (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
      ℓ < ⊤ ∧
      Summable (fun x => attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
      ℓ.toReal = ∑' x, attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
      0 ≤ ℓ.toReal ∧
      mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
      (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    :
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
          attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G := by
  refine ⟨1, one_pos, fun δ M c₀ K K' hδ hc₀ hc₀1 => ⟨1, fun L hL T _ β hβ _ _ => ?_⟩⟩
  intro G χ pair
  have hmean := (h_moment_generator L hL β hβ).2.1
  have hG : 0 < flowG L β := Auxiliary49.flowG_pos_of_mean_one hβ hmean
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hζ : 0 ≤ zetaReal L β := (zero_lt_one.trans_le (one_le_zetaReal hβ')).le
  refine ⟨fun A hA => Auxiliary1004.attachmentRow_one hL hβ hG A hA, fun f => ?_, ?_⟩
  · exact Auxiliary1004.volumeBiased_attachmentRow hβ hG.le
      (fun A E hE => h_cluster_conditioning_indep L β A 0 E hE) f
  · intro A B m hA hAB hm
    have hm1 : 1 ≤ m := by rcases hm with rfl | rfl <;> norm_num
    have h := h_exterior_deletion_loss_nonneg L hL β hβ A B hAB m hm1
    dsimp only at h
    obtain ⟨_, _, _, hℓeq, hℓnn, -⟩ := h
    have hnum : (∑' x, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A m x - offMoment L β (A ∪ B) m x)).toReal =
        contactLossNum L β m A B := hℓeq
    have hnn : 0 ≤ contactLossNum L β m A B := hnum ▸ hℓnn
    have hD := Auxiliary1004.denominator_eq hβ m hm A
    have hDnn : 0 ≤ flowG L β * chiReal L β * zetaReal L β ^ (m - 1) * A.card := by positivity
    have hle := Auxiliary1004.num_le hL hβ A B m hm1 hnum
    have hrate := Auxiliary1004.attachRate_le_inv hL hβ hG m A
    refine ⟨hrate, div_nonneg hnn hDnn, ?_⟩
    have h1 : contactLoss L β m A B ≤ attachRate L β m A := by
      rw [attachRate, contactLoss, hD]
      rw [hD] at hDnn
      exact div_le_div_of_nonneg_right hle hDnn
    calc contactLoss L β m A B ≤ attachRate L β m A := h1
      _ ≤ G⁻¹ := hrate
      _ = 1 / G := one_div G |>.symm

end Z6

end
