module

public import Z6.Foundations.Brackets
public import Z6.Foundations.TwoPoint.Translation

/-!
# The rooted law and its rerooting identity

"The rooted law `P̃` samples a shape under `P̂` and then a uniform vertex `w` of that shape. For a
translation-invariant function, `Ẽ F(C,w) = χ⁻¹ 𝔼[|K_0| F(K_0,0)]`."

`rootedLaw L β` is a measure on pairs `(C, w)` of a set of sites and a site. The shape is
represented by the root cluster `K_0` under the volume-biased law `P̂` (density `|K_0|/χ`), and `w`
is uniform on it; so `P̃(C = A, w = v) = |A| P(K_0 = A)/χ · |A|⁻¹ = P(K_0 = A, v ∈ K_0)/χ` for
finite `A`. This is the definition (a countable sum of point masses, so every function of `(C, w)`
is integrable against it without measurability conditions), and
`lintegral_rootedLaw_eq_volumeBiased` proves the paper's description `Ẽ F = Ê[|C|⁻¹ ∑_(w ∈ C) F(C,
w)]` below `β_c`, where `|K_0| < ∞` almost surely. For a translation-invariant `F` the choice of the
representative `K_0` of the shape is immaterial; the rerooting identity `Ẽ F = χ⁻¹ 𝔼[|K_0| F(K_0,
0)]` is `lintegral_rootedLaw_of_invariant` (mass transport over the uniform vertex, via the
translation invariance of the percolation measure).

Off the carrier (`β ≥ β_c`): `χ = ∞`, and `rootedLaw L β = 0` (the paper does not define `P̃`
there); infinite clusters carry no mass of `P̃`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

/-- **The rooted law** `P̃`: the shape `C` (represented by the root cluster) under the volume-biased
law, then a uniform vertex `w` of it; `P̃⟨(A, v)⟩ = P(K_0 = A, v ∈ K_0)/χ` for finite `A`. -/
noncomputable def rootedLaw (L : ℕ) (β : ℝ≥0) : Measure (Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
  Measure.sum fun p : Finset (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
    (percolationMeasure L β {ω | cluster ω 0 = (p.1 : Set (Fin 6 → ℤ)) ∧ p.2 ∈ cluster ω 0} /
      susceptibility L β) • Measure.dirac ((p.1 : Set (Fin 6 → ℤ)), p.2)

theorem measure_cluster_eq_and_mem (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (w : Fin 6 → ℤ) :
    percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ)) ∧ w ∈ cluster ω 0} =
      (A : Set (Fin 6 → ℤ)).indicator
        (fun _ => percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}) w := by
  by_cases hw : w ∈ (A : Set (Fin 6 → ℤ))
  · rw [Set.indicator_of_mem hw]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro h
    rw [h]
    exact hw
  · rw [Set.indicator_of_notMem hw]
    refine measure_mono_null (fun ω hω => ?_) measure_empty
    obtain ⟨h, hw'⟩ := hω
    exact hw (h ▸ hw')

/-- `Ẽ F = χ⁻¹ ∑_A P(K_0 = A) ∑_(w ∈ A) F(A, w)`, the sum over finite `A`. -/
theorem lintegral_rootedLaw (L : ℕ) (β : ℝ≥0) (F : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ p, F p ∂rootedLaw L β =
      (∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          ∑' w : (A : Set (Fin 6 → ℤ)), F ((A : Set (Fin 6 → ℤ)), w)) / susceptibility L β := by
  rw [rootedLaw, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [tsum_prod (f := fun (A : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) =>
      percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ)) ∧ w ∈ cluster ω 0} /
        susceptibility L β * F ((A : Set (Fin 6 → ℤ)), w)),
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  simp_rw [measure_cluster_eq_and_mem]
  rw [tsum_subtype (A : Set (Fin 6 → ℤ)) fun w => F ((A : Set (Fin 6 → ℤ)), w),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun w => ?_
  by_cases hw : w ∈ (A : Set (Fin 6 → ℤ))
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, div_eq_mul_inv]
    ring
  · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw]
    simp

/-- **Shape under `P̂`, then a uniform vertex**: below `β_c`, `Ẽ F = Ê[|C|⁻¹ ∑_(w ∈ C) F(C, w)]`. -/
theorem lintegral_rootedLaw_eq_volumeBiased {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ p, F p ∂rootedLaw L β =
      volumeBiased L β fun A => (A.encard : ℝ≥0∞)⁻¹ * ∑' w : A, F (A, w) := by
  rw [lintegral_rootedLaw, volumeBiased]
  congr 1
  rw [← lintegral_comp_cluster_eq_tsum hβ fun A => ∑' w : A, F (A, w)]
  refine (lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_))
  simp only
  rw [← mul_assoc, ENNReal.mul_inv_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' h,
    one_mul]

/-- `∫ ∑_(w ∈ K_0) F(K_0, w) = 𝔼[|K_0| F(K_0, 0)]` for translation-invariant `F`, below `β_c`
(mass transport over the uniform vertex). -/
theorem lintegral_tsum_cluster_of_invariant {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞)
    (hF : ∀ A w x, F ((· + x) '' A, w + x) = F (A, w)) :
    ∫⁻ ω, ∑' w : cluster ω 0, F (cluster ω 0, w) ∂percolationMeasure L β =
      ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0, 0) ∂percolationMeasure L β := by
  classical
  -- the summand at a fixed root `w`, as a functional of the cluster
  set Φ : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun B => if (0 : Fin 6 → ℤ) ∈ B then F (B, 0) else 0
    with hΦ
  have hstep : ∀ w : Fin 6 → ℤ,
      ∫⁻ ω, (if w ∈ cluster ω 0 then F (cluster ω 0, w) else 0) ∂percolationMeasure L β =
        ∫⁻ ω, (if -w ∈ cluster ω 0 then F (cluster ω 0, 0) else 0) ∂percolationMeasure L β := by
    intro w
    have h := lintegral_cluster_add L β 0 (-w) Φ
    rw [zero_add] at h
    calc ∫⁻ ω, (if w ∈ cluster ω 0 then F (cluster ω 0, w) else 0) ∂percolationMeasure L β
        = ∫⁻ ω, Φ ((· + -w) '' cluster ω 0) ∂percolationMeasure L β := by
          refine lintegral_congr fun ω => ?_
          have hmem : (0 : Fin 6 → ℤ) ∈ (· + -w) '' cluster ω 0 ↔ w ∈ cluster ω 0 := by
            simp only [Set.image_add_right, neg_neg, Set.mem_preimage, zero_add]
          simp only [hΦ, hmem]
          split_ifs
          · rw [← hF (cluster ω 0) w (-w), add_neg_cancel]
          · rfl
      _ = ∫⁻ ω, Φ (cluster ω (-w)) ∂percolationMeasure L β := h.symm
      _ = _ := by
          refine lintegral_congr fun ω => ?_
          simp only [hΦ]
          by_cases h0 : (0 : Fin 6 → ℤ) ∈ cluster ω (-w)
          · have hw : -w ∈ cluster ω 0 := (mem_cluster_comm ω (-w) 0).1 h0
            simp only [h0, hw, ↓reduceIte]
            rw [cluster_eq_of_mem h0]
          · have hw : -w ∉ cluster ω 0 := fun hw => h0 ((mem_cluster_comm ω (-w) 0).2 hw)
            simp only [h0, hw, ↓reduceIte]
  have hsub : ∀ ω : Bond → Bool, ∑' w : cluster ω 0, F (cluster ω 0, w) =
      ∑' w, (if w ∈ cluster ω 0 then F (cluster ω 0, w) else 0) := by
    intro ω
    rw [tsum_subtype (cluster ω 0) fun w => F (cluster ω 0, w)]
    simp only [Set.indicator_apply]
  have hcard : ∀ ω : Bond → Bool, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0, 0) =
      ∑' w, (if -w ∈ cluster ω 0 then F (cluster ω 0, 0) else 0) := by
    intro ω
    rw [← ENNReal.tsum_set_one, ← ENNReal.tsum_mul_right,
      tsum_subtype (cluster ω 0) fun _ => (1 : ℝ≥0∞) * F (cluster ω 0, 0),
      ← (Equiv.neg (Fin 6 → ℤ)).tsum_eq]
    refine tsum_congr fun w => ?_
    simp only [Set.indicator_apply, Equiv.neg_apply, one_mul]
  simp_rw [hsub, hcard]
  rw [lintegral_tsum fun w => aemeasurable_comp_cluster' hβ
      fun B => if w ∈ B then F (B, w) else 0,
    lintegral_tsum fun w => aemeasurable_comp_cluster' hβ
      fun B => if -w ∈ B then F (B, 0) else 0]
  exact tsum_congr hstep

/-- **Rerooting identity for the rooted law**: below `β_c`, for every translation-invariant `F`, `Ẽ
F(C, w) = χ⁻¹ 𝔼[|K_0| F(K_0, 0)]`. -/
theorem lintegral_rootedLaw_of_invariant {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞)
    (hF : ∀ A w x, F ((· + x) '' A, w + x) = F (A, w)) :
    ∫⁻ p, F p ∂rootedLaw L β =
      (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0, 0) ∂percolationMeasure L β) /
        susceptibility L β := by
  rw [lintegral_rootedLaw, ← lintegral_tsum_cluster_of_invariant hβ F hF,
    lintegral_comp_cluster_eq_tsum hβ fun A => ∑' w : A, F (A, w)]

/-- Below `β_c` the rooted law is a probability measure. -/
theorem isProbabilityMeasure_rootedLaw {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : IsProbabilityMeasure (rootedLaw L β) := by
  constructor
  have h := lintegral_rootedLaw_of_invariant hβ (fun _ => 1) fun _ _ _ => rfl
  simp only [lintegral_one, mul_one] at h
  rw [h, ← susceptibility, ENNReal.div_self
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne' (susceptibility_lt_top hβ).ne]

end Z6

end
