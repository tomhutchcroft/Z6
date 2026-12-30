module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Defs.Sec5
import Z6.Foundations.RootedLaw
import Z6.Foundations.Brackets
import Z6.Foundations.TwoPoint
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LastVisitPairDeletionBoundAux
public import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Proofs.FourierMarkRefinedBoundaryForm

/-! # Refined boundary form for the Fourier mark -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- Conditional form of the refined boundary form for the Fourier mark. -/
theorem fourier_mark_refined_boundary_form_of_inputs_v2
    (h_common_boundary_weight_form : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
      (f : Set (Fin 6 → ℤ) → ℂ)
      (_hf : IsCovariant θ f)
      (_hb : ∃ c : ℝ, ∀ A, ‖f A‖ ≤ c) (m : ℝ) (_hm : 1 ≤ m),
        let κ := boundaryOverlapWeight L β
        let 𝓑 := markedBlock L β (fun _ _ _ _ => 1) f
        let diff (A : Set (Fin 6 → ℤ)) := conj (f A) *
          (contactOperator L β (contactOperator L β f) A - 𝓑 A)
        let middle := volumeBiased L β (fun A => κ A * (‖f A‖₊ : ℝ≥0∞) ^ 2)
        let supNorm := eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1) ⊤ (rootedLaw L β)
        Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * diff (cluster ω 0))
          (percolationMeasure L β) ∧ middle < ⊤ ∧
        (clusterInner L β f (fun A => contactOperator L β (contactOperator L β f) A - 𝓑 A)).re ≤
          middle.toReal ∧
        middle ≤ volumeBiased L β (fun A => κ A ^ m) ^ (1/m) * supNorm ^ (2/m) *
          volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) ^ (1-1/m))
    (h_common_boundary_hundredth_moment : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
      (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ := boundaryOverlapWeight L β
        volumeBiased L β (fun A => κ A ^ (100 : ℕ)) ^ (1/100 : ℝ) ≤
          ENNReal.ofReal (C * d ^ (1/20 : ℝ)))
    (h_contactOperator_self_adjoint : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
      (f g : Set (Fin 6 → ℤ) → ℂ)
      (_hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + x) '' A) = mFourier x θ * f A)
      (_hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), g ((· + x) '' A) = mFourier x θ * g A)
      (_hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
      (_hg2 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤),
      volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
        volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) * g K) ∧
      volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
        ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
          rootBracketComplex L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (((A.encard : ℝ≥0∞).toReal : ℂ) *
                  ((((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ)) *
                  ((mergeRate L A B).toReal : ℂ)) *
                (conj (f A) * g B)))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        ∀ θ : UnitAddTorus (Fin 6),
        let f := fourierMark θ
        let 𝓑 := markedBlock L β (fun _ _ _ _ => 1) f
        let product (ω : Bond → Bool) :=
          let A := cluster ω 0
          (((A.encard : ℝ≥0∞).toReal : ℂ) * (conj (f A) * 𝓑 A))
        let energy := volumeBiased L β (fun A => (‖contactOperator L β f A‖₊ : ℝ≥0∞) ^ 2)
        Integrable product (percolationMeasure L β) ∧ energy < ⊤ ∧
        energy.toReal ≤ (clusterInner L β f 𝓑).re +
          C * d ^ (1/20 : ℝ) * (phi L β θ) ^ (99/100 : ℝ) := by
  obtain ⟨C, hC, L₀, H⟩ := h_common_boundary_hundredth_moment δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨C, hC, max L₀ 1, fun L hL T hist β hβ hs hT => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hV := H L ((le_max_left _ _).trans hL) T hist β hβ hs hT
  intro d θ
  have hd : 0 ≤ d := Auxiliary274.flowLambda_nonneg L β
    (chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal]))
  have hpos : 0 ≤ C * d ^ (1/20 : ℝ) := mul_nonneg hC.le (Real.rpow_nonneg hd _)
  have hfin := Auxiliary417.refined_form_fixed hL1 hβ
    (fun θ f hf hb m hm => h_common_boundary_weight_form L hL1 β hβ θ f hf hb m hm)
    (fun θ f g hf hg hf2 hg2 =>
      (h_contactOperator_self_adjoint L hL1 β hβ θ f g hf hg hf2 hg2).1)
    (lt_of_le_of_lt hV ENNReal.ofReal_lt_top) θ
  intro f 𝓑 product energy
  obtain ⟨h1, h2, h3⟩ := hfin
  refine ⟨h1, h2, h3.trans ?_⟩
  have hm : (volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^
      (1/100 : ℝ)).toReal ≤ C * d ^ (1/20 : ℝ) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hV
    rwa [ENNReal.toReal_ofReal hpos] at this
  have hphi : 0 ≤ phi L β θ ^ (99 / 100 : ℝ) := by
    exact Real.rpow_nonneg (Auxiliary265.nsq_fourierMark hβ θ).2 _
  nlinarith [hm, hphi]

end Z6

end
