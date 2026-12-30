module

public import Mathlib
public import Z6.Defs.Sec2
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! Almost-sure finiteness of all clusters, a.e. measurability of functionals of two clusters, and the
mass transport for ordered pairs of distinct clusters with a configuration-dependent weight. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace Z6.Auxiliary538

theorem ae_all_cluster_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, ∀ x : Fin 6 → ℤ, (cluster ω x).Finite := by
  rw [ae_all_iff]
  intro x
  have h0 : ∀ᵐ ω ∂percolationMeasure L β, (cluster ω 0).Finite :=
    (ae_encard_cluster_ne_top hβ).mono fun ω h => by
      rw [← Set.encard_ne_top_iff]
      intro h'
      exact h (by rw [h']; rfl)
  have h1 := (measurePreserving_shiftConfig L β (-x)).quasiMeasurePreserving.ae
    (h0.mono fun ω h => h)
  filter_upwards [h1] with ω hω
  have hc := cluster_shiftConfig (-x) ω x
  rw [add_neg_cancel] at hc
  have hω' : ((fun a : Fin 6 → ℤ => a + -x) '' cluster ω x).Finite := hc ▸ hω
  exact (Set.finite_image_iff (add_left_injective (-x)).injOn).1 hω'

theorem aemeasurable_comp_cluster_two {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x y : Fin 6 → ℤ)
    (G : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hG : ∀ A B : Finset (Fin 6 → ℤ), Measurable fun ω => G ω (A : Set (Fin 6 → ℤ)) B) :
    AEMeasurable (fun ω => G ω (cluster ω x) (cluster ω y)) (percolationMeasure L β) := by
  classical
  have hm : Measurable fun ω : Bond → Bool =>
      ∑' p : Finset (Fin 6 → ℤ) × Finset (Fin 6 → ℤ),
        {ω' : Bond → Bool | cluster ω' x = (p.1 : Set (Fin 6 → ℤ)) ∧
          cluster ω' y = (p.2 : Set (Fin 6 → ℤ))}.indicator
          (fun ω' => G ω' (p.1 : Set (Fin 6 → ℤ)) p.2) ω :=
    Measurable.tsum fun p => (hG p.1 p.2).indicator
      ((measurableSet_cluster_eq x _).inter (measurableSet_cluster_eq y _))
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_all_cluster_finite hβ] with ω hω
  symm
  rw [tsum_eq_single ((hω x).toFinset, (hω y).toFinset)]
  · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, Set.Finite.coe_toFinset,
      and_self])]
    simp only [Set.Finite.coe_toFinset]
  · intro p hp
    refine Set.indicator_of_notMem (fun h => hp ?_) _
    simp only [Set.mem_ofPred_eq] at h
    ext1
    · rw [← Finset.coe_inj, Set.Finite.coe_toFinset, h.1]
    · rw [← Finset.coe_inj, Set.Finite.coe_toFinset, h.2]

/-- Sum over the clusters other than `A`, as a sum over sites. -/
theorem tsum_sites_ne (ω : Bond → Bool) (hfin : ∀ x : Fin 6 → ℤ, (cluster ω x).Finite)
    (A : Set (Fin 6 → ℤ)) (g : Set (Fin 6 → ℤ) → ℝ≥0∞) (k : ℝ≥0∞) :
    (∑' y : Fin 6 → ℤ, if cluster ω y = A then 0 else
        g (cluster ω y) / (k * ((cluster ω y).encard : ℝ≥0∞))) =
      (∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A}, g C.1) / k := by
  classical
  rw [Auxiliary45.tsum_cluster_partition_except ω A (fun C => g C / (k * (C.encard : ℝ≥0∞))),
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun C => ?_
  obtain ⟨x, hx⟩ := C.2.1
  have hne : (C.1.encard : ℝ≥0∞) ≠ 0 := by
    have : x ∈ C.1 := hx ▸ mem_cluster_self ω x
    exact_mod_cast (Set.encard_pos.2 ⟨x, this⟩).ne'
  have htop : (C.1.encard : ℝ≥0∞) ≠ ⊤ := by
    rw [← hx]
    exact_mod_cast (hfin x).encard_lt_top.ne
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inr htop) (Or.inr hne)]
  calc (C.1.encard : ℝ≥0∞) * (g C.1 * (k⁻¹ * (C.1.encard : ℝ≥0∞)⁻¹))
      = g C.1 * k⁻¹ * ((C.1.encard : ℝ≥0∞) * (C.1.encard : ℝ≥0∞)⁻¹) := by ring
    _ = g C.1 * k⁻¹ := by rw [ENNReal.mul_inv_cancel hne htop, mul_one]

/-- **Mass transport for ordered pairs of distinct clusters** with a configuration-dependent
covariant weight: `⟨∑_(F ≠ K_0) G(K_0, F)⟩ = ⟨∑_(A ≠ K_0) G(A, K_0)⟩`, both divided by `|K_0|`. -/
theorem pair_mt {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hcov : ∀ z ω A B, G (shiftConfig z ω) ((· + z) '' A) ((· + z) '' B) = G ω A B)
    (hG : ∀ A B : Finset (Fin 6 → ℤ), Measurable fun ω => G ω (A : Set (Fin 6 → ℤ)) B) :
    ∫⁻ ω, (∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ cluster ω 0},
        G ω (cluster ω 0) F.1) / ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β =
      ∫⁻ ω, (∑' A : {A : Set (Fin 6 → ℤ) // A ∈ clusters ω ∧ A ≠ cluster ω 0},
        G ω A.1 (cluster ω 0)) / ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β := by
  classical
  let t : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ := fun ω x y =>
    if cluster ω x = cluster ω y then 0 else
      G ω (cluster ω x) (cluster ω y) /
        (((cluster ω x).encard : ℝ≥0∞) * ((cluster ω y).encard : ℝ≥0∞))
  have htm : ∀ x y, AEMeasurable (fun ω => t ω x y) (percolationMeasure L β) := by
    intro x y
    refine aemeasurable_comp_cluster_two hβ x y
      (fun ω A B => if A = B then 0 else G ω A B / ((A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞)))
      fun A B => ?_
    by_cases h : (A : Set (Fin 6 → ℤ)) = B
    · simp only [h, ite_true]
      exact measurable_const
    · simp only [h, ite_false]
      exact (hG A B).div_const _
  have hinv : ∀ ω z x y, t (shiftConfig z ω) (z + x) (z + y) = t ω x y := by
    intro ω z x y
    have hi : Function.Injective (fun a : Fin 6 → ℤ => a + z) := fun _ _ h =>
      add_right_cancel h
    have heq : (cluster (shiftConfig z ω) (z + x) = cluster (shiftConfig z ω) (z + y)) ↔
        cluster ω x = cluster ω y := by
      simp only [add_comm z, cluster_shiftConfig]
      exact hi.image_injective.eq_iff
    simp only [t, heq]
    by_cases hxy : cluster ω x = cluster ω y
    · simp only [hxy, ite_true]
    · simp only [hxy, ite_false]
      rw [show z + x = x + z by abel, show z + y = y + z by abel,
        cluster_shiftConfig, cluster_shiftConfig, hcov, hi.injOn.encard_image,
        hi.injOn.encard_image]
  have h : (∫⁻ ω, ∑' y, t ω 0 y ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' x, t ω x 0 ∂percolationMeasure L β := by
    rw [lintegral_tsum fun y => htm 0 y, lintegral_tsum fun x => htm x 0]
    rw [← (Equiv.neg (Fin 6 → ℤ)).tsum_eq (fun x => ∫⁻ ω, t ω x 0 ∂percolationMeasure L β)]
    refine tsum_congr fun y => ?_
    change _ = ∫⁻ ω, t ω (-y) 0 ∂percolationMeasure L β
    refine Eq.trans (lintegral_congr fun ω => ?_)
      ((measurePreserving_shiftConfig L β (-y)).lintegral_comp_emb
        (shiftConfig (-y)).measurableEmbedding (fun ω => t ω (-y) 0))
    simpa using (hinv ω (-y) 0 y).symm
  have hae := ae_all_cluster_finite hβ
  have hout : ∀ᵐ ω ∂percolationMeasure L β, (∑' y, t ω 0 y) =
      (∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ cluster ω 0},
        G ω (cluster ω 0) F.1) / ((cluster ω 0).encard : ℝ≥0∞) := by
    filter_upwards [hae] with ω hω
    rw [← tsum_sites_ne ω hω (cluster ω 0) (G ω (cluster ω 0)) _]
    refine tsum_congr fun y => ?_
    simp only [t]
    by_cases hy : cluster ω y = cluster ω 0
    · simp only [hy, ite_true]
    · have hy' : cluster ω 0 ≠ cluster ω y := fun h => hy h.symm
      simp only [hy, hy', ite_false]
  have hin : ∀ᵐ ω ∂percolationMeasure L β, (∑' x, t ω x 0) =
      (∑' A : {A : Set (Fin 6 → ℤ) // A ∈ clusters ω ∧ A ≠ cluster ω 0},
        G ω A.1 (cluster ω 0)) / ((cluster ω 0).encard : ℝ≥0∞) := by
    filter_upwards [hae] with ω hω
    rw [← tsum_sites_ne ω hω (cluster ω 0) (fun A => G ω A (cluster ω 0)) _]
    refine tsum_congr fun y => ?_
    simp only [t]
    by_cases hy : cluster ω y = cluster ω 0
    · simp only [hy, ite_true]
    · simp only [hy, ite_false]
      rw [mul_comm]
  rw [lintegral_congr_ae (hout.mono fun ω h => h.symm), h,
    lintegral_congr_ae hin]

/-- Sum over the clusters satisfying a predicate, as a sum over sites. -/
theorem tsum_sites_pred (η : Bond → Bool) (hfin : ∀ x : Fin 6 → ℤ, (cluster η x).Finite)
    (P : Set (Fin 6 → ℤ) → Prop) (w : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    (∑' y : Fin 6 → ℤ, open Classical in if P (cluster η y) then
        w (cluster η y) / ((cluster η y).encard : ℝ≥0∞) else 0) =
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters η ∧ P C}, w C.1 := by
  classical
  rw [Auxiliary45.tsum_cluster_partition η (fun C => if P C then w C / (C.encard : ℝ≥0∞) else 0)]
  have h1 : ∀ C : {C : Set (Fin 6 → ℤ) // C ∈ clusters η},
      (C.1.encard : ℝ≥0∞) * (if P C.1 then w C.1 / (C.1.encard : ℝ≥0∞) else 0) =
        if P C.1 then w C.1 else 0 := by
    intro C
    obtain ⟨x, hx⟩ := C.2
    have hne : (C.1.encard : ℝ≥0∞) ≠ 0 := by
      have : x ∈ C.1 := hx ▸ mem_cluster_self η x
      exact_mod_cast (Set.encard_pos.2 ⟨x, this⟩).ne'
    have htop : (C.1.encard : ℝ≥0∞) ≠ ⊤ := by
      rw [← hx]
      exact_mod_cast (hfin x).encard_lt_top.ne
    by_cases hP : P C.1
    · simp only [hP, ite_true]
      exact ENNReal.mul_div_cancel hne htop
    · simp only [hP, ite_false, mul_zero]
  rw [tsum_congr h1, tsum_subtype (clusters η) (fun C => if P C then w C else 0)]
  have h2 := tsum_subtype {C : Set (Fin 6 → ℤ) | C ∈ clusters η ∧ P C} w
  refine Eq.trans ?_ h2.symm
  refine tsum_congr fun C => ?_
  by_cases hC : C ∈ clusters η <;> by_cases hP : P C <;>
    simp [hC, hP]

end Z6.Auxiliary538

end
