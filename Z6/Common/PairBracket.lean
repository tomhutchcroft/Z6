module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Foundations.Brackets
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.Rerooting

/-!
# First-cluster observables in the pair bracket

We keep `|B|^k` directly in the sum, so the proof also covers `k = 0`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary867

/-- The interaction has finite range, so all attachment moments are finite below criticality. -/
theorem attachMoment_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (k : ℕ) : attachMoment L β A k < ⊤ := by
  classical
  let box := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))
  let S := A.biUnion fun a => box.image (fun d => d + a)
  unfold attachMoment
  rw [tsum_eq_sum (s := S.subtype (fun x => x ∉ A))]
  · exact ENNReal.sum_lt_top.mpr fun x _ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Auxiliary47.offMoment_lt_top hβ A k x)
  intro x hx
  have hz : attachWeight L A x = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    apply Bridge.interaction_eq_zero_of_notMem
    intro hd
    exact hx (Finset.mem_subtype.mpr (Finset.mem_biUnion.mpr
      ⟨a, ha, Finset.mem_image.mpr ⟨x.val - a, hd, sub_add_cancel _ _⟩⟩))
  rw [hz, ENNReal.ofReal_zero, zero_mul]

private abbrev Site := Fin 6 → ℤ

private theorem mergeRate_eq_sum (L : ℕ) (A : Finset Site) (B : Set Site) :
    mergeRate L A B = ∑' b : B, ENNReal.ofReal (attachWeight L A b) := by
  classical
  unfold mergeRate
  rw [tsum_comm]
  refine tsum_congr fun b => ?_
  rw [tsum_fintype, attachWeight,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]
  exact Finset.sum_coe_sort A (fun a : Site => ENNReal.ofReal (interaction L (b - a)))

-- In the sum over clusters containing b, the only possible term is its own cluster.
private theorem sum_partners (ω : Bond → Bool) (A : Finset Site)
    (hA : cluster ω 0 = (A : Set Site)) (k : ℕ) (g : Site → ℝ≥0∞) :
    (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ (A : Set Site)},
      (B.val.encard : ℝ≥0∞) ^ k * ∑' b : B.val, g b) =
    ∑' b : {b : Site // b ∉ A}, g b * ((cluster ω b).encard : ℝ≥0∞) ^ k := by
  classical
  simp_rw [tsum_subtype _ g, ← ENNReal.tsum_mul_left]
  change _ = ∑' b : ↥((A : Set Site)ᶜ), g b * ((cluster ω b).encard : ℝ≥0∞) ^ k
  rw [tsum_comm, tsum_subtype (A : Set Site)ᶜ
    (fun b => g b * ((cluster ω b).encard : ℝ≥0∞) ^ k)]
  refine tsum_congr fun b => ?_
  have uniq (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ (A : Set Site)})
      (hb : b ∈ B.val) : cluster ω b = B.val := by
    obtain ⟨x, hx⟩ := B.property.1
    exact (cluster_eq_of_mem (hx.symm ▸ hb)).trans hx
  by_cases hb : b ∈ (A : Set Site)
  · rw [Set.indicator_of_notMem (show b ∉ (A : Set Site)ᶜ from fun h => h hb)]
    refine tsum_eq_zero_iff.mpr fun B => ?_
    have h : b ∉ B.val := fun h => B.property.2
      ((uniq B h).symm.trans ((cluster_eq_of_mem (hA.symm ▸ hb)).trans hA))
    rw [Set.indicator_of_notMem h, mul_zero]
  · let B₀ : {B : Set Site // B ∈ clusters ω ∧ B ≠ (A : Set Site)} :=
      ⟨cluster ω b, ⟨b, rfl⟩, fun h => hb (h ▸ mem_cluster_self ω b)⟩
    rw [Set.indicator_of_mem (show b ∈ (A : Set Site)ᶜ from hb), tsum_eq_single B₀]
    · rw [Set.indicator_of_mem (show b ∈ B₀.val from mem_cluster_self ω b)]
      exact mul_comm _ _
    · intro B hB
      have h : b ∉ B.val := fun h => hB (Subtype.ext (uniq B h).symm)
      rw [Set.indicator_of_notMem h, mul_zero]

-- Along any path from an exterior site, both endpoints of each edge avoid A.
private theorem off_eq (ω : Bond → Bool) (A : Finset Site)
    (hA : cluster ω 0 = (A : Set Site)) {b : Site} (hb : b ∉ A) :
    clusterOff A ω b = cluster ω b := by
  classical
  refine Set.Subset.antisymm (Auxiliary47.clusterOff_subset_cluster A ω b) ?_
  have hout {c : Site} (hc : c ∈ cluster ω b) : c ∉ A := by
    intro hcA
    have h0 : c ∈ cluster ω 0 := hA.symm ▸ hcA
    have heq := (cluster_eq_of_mem hc).symm.trans (cluster_eq_of_mem h0)
    exact hb (show b ∈ (A : Set Site) from heq.trans hA ▸ mem_cluster_self ω b)
  intro c hc
  refine ⟨hb, ?_⟩
  change Relation.ReflTransGen _ b c at hc ⊢
  induction hc with
  | refl => exact .refl
  | @tail u v hbu huv ih =>
    obtain ⟨hne, hopen⟩ := huv
    refine ih.tail ⟨hne, ?_⟩
    unfold closeAt
    rw [ite_eq_right]
    · exact hopen
    · rintro ⟨w, hw, hw'⟩
      rcases Sym2.mem_iff.mp hw' with rfl | rfl
      · exact hout hbu hw
      · exact hout (hbu.tail ⟨hne, hopen⟩) hw

private theorem map_closeAt_restrict (L : ℕ) (β : ℝ≥0) (A : Finset Site) :
    let μ := percolationMeasure L β
    let C := {ω : Bond → Bool | cluster ω 0 = (A : Set Site)}
    (μ.restrict C).map (closeAt A) = μ C • μ.map (closeAt A) := by
  intro μ C
  ext E hE
  rw [Measure.map_apply (measurable_closeAt A) hE,
    Measure.restrict_apply (hE.preimage (measurable_closeAt A)), Set.inter_comm,
    smul_apply, Measure.map_apply (measurable_closeAt A) hE]
  exact cluster_conditioning_indep L β A 0 hE

private noncomputable def exteriorPower (L k : ℕ) (A : Finset Site) (ω : Bond → Bool) :
    ℝ≥0∞ :=
  ∑' b : {b : Site // b ∉ A},
    ENNReal.ofReal (attachWeight L A b) * ((cluster ω b).encard : ℝ≥0∞) ^ k

private theorem measurable_exteriorPower (L k : ℕ) (A : Finset Site) :
    Measurable (exteriorPower L k A) :=
  Measurable.tsum fun b => measurable_const.mul
    ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster b)).pow_const k)

private theorem lintegral_exteriorPower (L k : ℕ) (β : ℝ≥0) (A : Finset Site) :
    (∫⁻ ω, exteriorPower L k A (closeAt A ω) ∂percolationMeasure L β) =
      attachMoment L β A k := by
  have hm (b : Site) : Measurable fun ω =>
      ((cluster (closeAt A ω) b).encard : ℝ≥0∞) ^ k :=
    (Bridge.measurable_coe_encard.comp (measurable_clusterOff A b)).pow_const k
  unfold exteriorPower attachMoment
  rw [lintegral_tsum fun b : {b : Site // b ∉ A} =>
    ((hm b).const_mul (ENNReal.ofReal (attachWeight L A b))).aemeasurable]
  refine tsum_congr fun b => ?_
  rw [lintegral_const_mul _ (hm b)]
  simp only [offMoment, clusterOff_of_notMem b.property]

private theorem sum_on_cluster (L k : ℕ) (f : Set Site → ℝ≥0∞)
    (ω : Bond → Bool) (A : Finset Site) (hA : cluster ω 0 = (A : Set Site))
    (hfin : ((cluster ω 0).encard : ℝ≥0∞) ≠ ⊤) :
    (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ (A : Set Site)},
      ((A : Set Site).encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) ^ k *
        mergeRate L A B * f A) / ((A : Set Site).encard : ℝ≥0∞) =
    exteriorPower L k A (closeAt A ω) * f A := by
  have hpos := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  rw [hA] at hfin hpos
  simp_rw [mul_assoc ((A : Set Site).encard : ℝ≥0∞)]
  rw [ENNReal.tsum_mul_left, div_eq_mul_inv, mul_comm ((A : Set Site).encard : ℝ≥0∞),
    mul_assoc, ENNReal.mul_inv_cancel hpos hfin, mul_one, ENNReal.tsum_mul_right]
  congr 1
  simp_rw [mergeRate_eq_sum]
  rw [sum_partners ω A hA k (fun b => ENNReal.ofReal (attachWeight L A b))]
  refine tsum_congr fun b => ?_
  rw [← off_eq ω A hA b.property, clusterOff_of_notMem b.property]

end Auxiliary867

namespace Common.PairBracket

open Auxiliary867

/-- G6. `⟨∑_(B ≠ A) |A| |B|^k W(A,B) f(A)⟩ = 𝔼[S_k(K₀) f(K₀)]`. -/
theorem pairBracket_pow_first {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (f : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    rootBracket L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ k * mergeRate L A B * f A) =
      ∫⁻ ω, finLift (fun A => attachMoment L β A k) (cluster ω 0) * f (cluster ω 0)
        ∂percolationMeasure L β := by
  classical
  let F (ω : Bond → Bool) (K : Set Site) :=
    finLift (fun A => exteriorPower L k A (closeAt A ω)) K * f K
  unfold rootBracket
  trans ∫⁻ ω, F ω (cluster ω 0) ∂percolationMeasure L β
  · refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
    have hfin : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro ht
      exact hω (by rw [ht]; rfl)
    let A := hfin.toFinset
    have hA : cluster ω 0 = (A : Set Site) := hfin.coe_toFinset.symm
    simp only [F]
    rw [hA, finLift_coe]
    exact sum_on_cluster L k f ω A hA hω
  have hm (A : Finset Site) : Measurable fun ω => F ω (A : Set Site) := by
    simp only [F, finLift_coe]
    exact ((measurable_exteriorPower L k A).comp (measurable_closeAt A)).mul_const _
  rw [lintegral_comp_cluster_eq_tsum hβ (fun K => finLift (fun A => attachMoment L β A k) K * f K),
    lintegral_congr_ae (ae_eq_tsum_indicator_cluster hβ F),
    lintegral_tsum fun A => ((hm A).indicator (measurableSet_cluster_eq 0 A)).aemeasurable]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator (measurableSet_cluster_eq 0 A)]
  simp only [F, finLift_coe]
  have hrow := measurable_exteriorPower L k A
  have hclose := measurable_closeAt A
  have hcomp : Measurable fun ω => exteriorPower L k A (closeAt A ω) := hrow.comp hclose
  rw [lintegral_mul_const _ hcomp, ← lintegral_map hrow hclose,
    map_closeAt_restrict, lintegral_smul_measure, smul_eq_mul, lintegral_map hrow hclose,
    lintegral_exteriorPower, mul_assoc]

end Common.PairBracket

namespace Auxiliary867

end Auxiliary867

end Z6

end
