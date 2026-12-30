module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Proofs.MiddleClusterTestedPathComparisonOfInputsAux2
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.DeficitPositivity
import Z6.Proofs.TripleContactPairMoments

/-!
# The tested two-contact comparison, conditional on its input

cyc:tested-block
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6

/-- Conditional on the common-boundary mass bound. -/
theorem middle_cluster_tested_path_comparison_of_inputs
    (h_common_boundary_mass_bound : ∀
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        boundaryMass L β ≤ ENNReal.ofReal (C₁ * flowLambda L β ^ (3 / 5 : ℝ)))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := ContactGraph.path 2 false
        let a : Fin 3 → ℕ := ![1, 0, 1]
        ∀ (θ : UnitAddTorus (Fin 6))
          (f : Set (Fin 6 → ℤ) → Set Bond → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0),
          Measurable (fun s : Set (Fin 6 → ℤ) × Set Bond × (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
            f s.1 s.2.1 s.2.2.1 s.2.2.2) → (∀ E b x y, f E b x y ≤ 1) →
          let test := fun (η : Bond → Bool) (E : Set (Fin 6 → ℤ)) x y =>
            f E {e : Bond | η e = true ∧ ∀ v ∈ e.1, v ∈ E} x y
          let X := fourierMark θ
          let B := markedBlock L β (fun η E x y => (test η E x y : ℂ))
          let component := fun (part : ℂ → ℝ) =>
            exposureG L β graph (0 : Fin 3) a (fun η A ℓ v =>
              (test (η (1 : Fin 3)) (A (1 : Fin 3)) (ℓ (0 : Fin 2)).2 (ℓ (1 : Fin 2)).1 : ℝ≥0∞) *
                ENNReal.ofReal (part (mFourier (v (2 : Fin 3) ⟨0, by decide⟩ - v (0 : Fin 3) ⟨0, by decide⟩) θ)))
          let genuine := ((component Complex.re - component (fun z => -z.re) : ℝ) : ℂ) +
            Complex.I * ((component Complex.im - component (fun z => -z.im) : ℝ) : ℂ)
          let err := lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) + (boundaryMass L β).toReal
          Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
            conj (X (cluster ω 0)) * B X (cluster ω 0)) (percolationMeasure L β) ∧
          ‖clusterInner L β X (B X) - genuine‖ ≤ err ∧ err ≤ C₀ * flowLambda L β ^ (3 / 5 : ℝ)
  := by
  obtain ⟨C₁, L₁, hC⟩ := h_common_boundary_mass_bound δ M c₀ K K' hδ hc₀ hc₁
  obtain ⟨_, _, _, _, _, _, _, _, N, hN⟩ :=
    stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₁
  refine ⟨3 + max 0 C₁, by positivity, max (max N L₁) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T H β hβ hs hT
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
  have hLN : N ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
  have hLb : L₁ ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
  have hb := hC L hLb T H β hβ hs hT
  have hq : ∀ E x y, 0 ≤ offDeficit L β E 1 1 x y := fun E x y =>
    ((deficit_positivity hL1 hβ).1 E 1 1 le_rfl le_rfl x y)
  intro graph a θ f hf h1
  have hpc := Auxiliary2129.MiddleClusterTestedPathComparison.pointwise_comparison hL1 hβ hq θ f hf h1
  have hs0 : 0 ≤ entryS0 L := sq_nonneg (entryR L)
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith
  obtain ⟨_, _, _, _, _, hP, _⟩ := (hN L hLN T H).2.2 β hβ hhalf hT
  obtain ⟨hd, hd₁⟩ := Auxiliary242.lambda_le_one hL1 hLc H hβ hs hT
  have hr : flowLambda L β ≤ flowLambda L β ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_one (flowLambda L β)]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num : (3 / 5 : ℝ) ≤ 1)
  have hb' := ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (le_max_left 0 C₁) (Real.rpow_nonneg hd.le _))
    (hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right 0 C₁)
      (Real.rpow_nonneg hd.le _))))
  refine ⟨hpc.1, hpc.2, ?_⟩
  show lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) + (boundaryMass L β).toReal ≤ _
  rw [add_mul]
  exact add_le_add (hP.2.2.2.2.trans (mul_le_mul_of_nonneg_left hr (by norm_num))) hb'

end Z6
