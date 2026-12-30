module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.TreeGraphBounds

/-!
# Bounds on the first and second attachment rates

base:moments
-/

public section

open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem offMoment_le_volumeMoment (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (k : ℕ) (x : Fin 6 → ℤ) (hx : x ∉ A) :
    offMoment L β A k x ≤ volumeMoment L β k := by
  simp only [offMoment, clusterOff_of_notMem hx, volumeMoment]
  calc
    _ ≤ ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      change ((cluster (closeAt A ω) x).encard : ℝ≥0∞) ^ k ≤
        ((cluster ω x).encard : ℝ≥0∞) ^ k
      gcongr
      intro y hy
      exact isUpperSet_connection x y (Auxiliary13.closeAt_le A ω) hy
    _ = _ := by
      have h := lintegral_cluster_add L β 0 x
        (fun s => ((s.encard : ℝ≥0∞) ^ k))
      simpa only [zero_add, (add_left_injective x).encard_image, volumeMoment] using h

private theorem attachMoment_le_card_mul_volumeMoment {L : ℕ} (hL : 1 ≤ L)
    (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (k : ℕ) :
    attachMoment L β A k ≤ A.card * volumeMoment L β k := by
  have hrow (a : Fin 6 → ℤ) :
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L (x - a)) = 1 := by
    calc
      _ = ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L x) :=
        (Equiv.subRight a).tsum_eq _
      _ = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
        simp
  calc
    _ ≤ ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ENNReal.ofReal (attachWeight L A x) * volumeMoment L β k :=
      tsum_le_tsum fun x => mul_le_mul_right
        (offMoment_le_volumeMoment L β A k x x.property) _
    _ ≤ ∑' x : Fin 6 → ℤ,
        ENNReal.ofReal (attachWeight L A x) * volumeMoment L β k :=
      tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun x : Fin 6 → ℤ => x ∉ A))
        (fun x => ENNReal.ofReal (attachWeight L A x) * volumeMoment L β k)
    _ = _ := by
      rw [ENNReal.tsum_mul_right]
      congr 1
      simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Bridge.interaction_nonneg L _),
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
        hrow, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem attachRate_le_inv_flowG {L : ℕ} (hL : 1 ≤ L)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (A : Finset (Fin 6 → ℤ)) :
    0 ≤ attachRate L β k A ∧ attachRate L β k A ≤ (flowG L β)⁻¹ := by
  have hG : 0 ≤ flowG L β :=
    flowG_nonneg (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  by_cases hGzero : flowG L β = 0
  · simp [attachRate, hGzero]
  have hGpos : 0 < flowG L β := lt_of_le_of_ne hG (Ne.symm hGzero)
  have htop : (A.card : ℝ≥0∞) * volumeMoment L β k < ⊤ :=
    ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hβ k)
  have hnum : (attachMoment L β A k).toReal ≤
      (A.card : ℝ) * (volumeMoment L β k).toReal := by
    have h := ENNReal.toReal_mono htop.ne (attachMoment_le_card_mul_volumeMoment hL β A k)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h
  by_cases hcardzero : A.card = 0
  · have hrate : attachRate L β k A = 0 := by simp [attachRate, hcardzero]
    simp [hrate, le_of_lt (inv_pos.mpr hGpos)]
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcardzero
  have hmnonneg : 0 ≤ (volumeMoment L β k).toReal := ENNReal.toReal_nonneg
  by_cases hmzero : (volumeMoment L β k).toReal = 0
  · have hrate : attachRate L β k A = 0 := by simp [attachRate, hmzero]
    simp [hrate, le_of_lt (inv_pos.mpr hGpos)]
  have hmpos : 0 < (volumeMoment L β k).toReal :=
    lt_of_le_of_ne hmnonneg (Ne.symm hmzero)
  have hden : 0 < flowG L β * (A.card : ℝ) * (volumeMoment L β k).toReal :=
    mul_pos (mul_pos hGpos hcard) hmpos
  refine ⟨?_, ?_⟩
  · unfold attachRate
    exact div_nonneg ENNReal.toReal_nonneg hden.le
  · rw [attachRate]
    apply (div_le_iff₀ hden).mpr
    calc
      (attachMoment L β A k).toReal ≤
          (A.card : ℝ) * (volumeMoment L β k).toReal := hnum
      _ = (flowG L β)⁻¹ *
          (flowG L β * (A.card : ℝ) * (volumeMoment L β k).toReal) := by
        field_simp

/-- base:moments -/
theorem first_second_attach_rate_bounds_of_inputs
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
  ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
    attachRate L β 1 A ≤ (flowG L β)⁻¹ ∧
    0 ≤ attachRate L β 2 A ∧ attachRate L β 2 A ≤ (flowG L β)⁻¹ := by
  intro A hA
  have _ := h_cluster_conditioning_indep L β A 0 Set.univ MeasurableSet.univ
  exact ⟨(attachRate_le_inv_flowG hL hβ 1 A).2,
    (attachRate_le_inv_flowG hL hβ 2 A).1,
    (attachRate_le_inv_flowG hL hβ 2 A).2⟩

end Z6
