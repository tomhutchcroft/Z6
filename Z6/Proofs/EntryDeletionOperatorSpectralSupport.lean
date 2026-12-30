module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import all Z6.Proofs.EntryDeletionOperatorSpectralSupportAux
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Spectral support of the deletion operator

entry:deletion-spectrum
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary504

/-- Use the same volume-biased coordinates as the increment bound. Squared unnormalized norms are χ
times the squared norms in these coordinates. The volume-square test is at zero frequency. The
power bound applies to all increment-dominated vectors before the two spectral tests are
specialized. -/
theorem entry_deletion_operator_spectral_support_of_inputs
    (h_entry_deletion_increment_kernel : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let Site := Fin 6 → ℤ
    let χ := chiReal L β
    let J := fun z => ENNReal.ofReal (interaction L z)
    let Jhat := ∑' z, (interaction L z : ℂ) * mFourier z θ
    let τ := twoPoint L β
    let X := fourierMark θ
    let inner := clusterInner L β
    let H := clusterHilbert L β θ
    let size := fun f : Set Site → ℂ => (volumeBiased L β fun A => ‖f A‖ₑ ^ 2) ^ (1 / 2 : ℝ)
    let T := fun (f : Set Site → ℂ) A =>
      (flowG L β * χ : ℝ) * contactOperator L β f A
    let D := fun (f : Set Site → ℂ) A =>
      (χ : ℂ) * Jhat * X A * inner X f - T f A
    let lift := fun (f : Set Site → ℂ) A => ((A.encard : ℝ≥0∞).toReal : ℂ) * f A
    let increment := fun (b : Site → ℝ≥0∞) (B C : Finset Site) =>
      ∑ p ∈ (C ×ˢ C) \ (B ×ˢ B), b (p.2 - p.1)
    (∀ f ∈ H, T f ∈ H ∧ size (T f) ≤ ENNReal.ofReal χ * size f) ∧
    (∀ f ∈ H, ∀ g ∈ H,
      Integrable (fun p => conj (f p.1) * T g p.1) (rootedLaw L β) ∧
      Integrable (fun p => conj (T f p.1) * g p.1) (rootedLaw L β) ∧
      inner f (T g) = inner (T f) g) ∧
    ∀ f ∈ H, ∀ b : Site → ℝ≥0∞, (∀ z, b (-z) = b z) →
      (∀ B C : Finset Site, B ⊆ C →
        ‖lift f C - lift f B‖ₑ ≤ increment b B C) →
      let t := contractedPairKernel L β b
      let b' := J ⋆ᵣ₊ (fun z => susceptibility L β * t 0 * τ z +
        2 * (τ ⋆ᵣ₊ (fun w => τ w * t w)) z)
      (∀ A : Finset Site,
        let diff := fun (y : Site) ω => lift f (cluster ω y) - lift f (clusterOff A ω y)
        Summable (fun y => (attachWeight L A y : ℂ) *
          ∫ ω, diff y ω ∂percolationMeasure L β) ∧
        (∀ y, Integrable (diff y) (percolationMeasure L β)) ∧
        lift (D f) A = ∑' y, (attachWeight L A y : ℂ) *
          ∫ ω, diff y ω ∂percolationMeasure L β) ∧
      (∀ B C : Finset Site, B ⊆ C →
        ‖lift (D f) C - lift (D f) B‖ₑ ≤ increment b' B C))
    (h_entry_pair_energy_tree_bound : ∀ (L : ℕ) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (b : (Fin 6 → ℤ) → ℝ≥0∞) (_hb : ∀ z, b (-z) = b z),
    let t := contractedPairKernel L β b
    let upper := t 0 ^ 2 + 2 / susceptibility L β * ∑' z, twoPoint L β z * t z ^ 2
    volumeBiased L β (finLift fun A => pairEnergy b A ^ 2) ≤ upper ∧
      upper ≤ 3 * (⨆ z, t z) ^ 2)
    (h_spectral_measure_support : ∀ (𝕜 E : Type*) (_ : RCLike 𝕜) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace 𝕜 E) (_ : CompleteSpace E) (D : E →L[𝕜] E) (_hD : IsSelfAdjoint D) (F : E),
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      (∀ m : ℕ, inner 𝕜 F ((D ^ m) F) = ∫ x, ((x ^ m : ℝ) : 𝕜) ∂μ) ∧
      ∀ c r : ℝ, 0 ≤ r → (∀ m : ℕ, ‖(D ^ m) F‖ ≤ c * r ^ m) →
        μ (Set.Icc (-r) r)ᶜ = 0)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let χ := chiReal L β
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let τ2 := τ ⋆ᵣ₊ τ
    let K := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
    let H := ⨆ z, K z
    let U := (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / susceptibility L β
    let ρ := χ * (H + 2 * U).toReal
    let T := fun (f : Set Site → ℂ) A =>
      (flowG L β * χ : ℝ) * contactOperator L β f A
    let D := fun θ (f : Set Site → ℂ) A =>
      let X := fourierMark θ
      let Jhat := ∑' z, (interaction L z : ℂ) * mFourier z θ
      (χ : ℂ) * Jhat * X A * clusterInner L β X f - T f A
    let norm := fun f : Set Site → ℂ =>
      (ENNReal.ofReal χ * volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let lift := fun (f : Set Site → ℂ) A => ((A.encard : ℝ≥0∞).toReal : ℂ) * f A
    let increment := fun (b : Site → ℝ≥0∞) (B C : Finset Site) =>
      ∑ p ∈ (C ×ˢ C) \ (B ×ˢ B), b (p.2 - p.1)
    let atom : Site → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let volSquare : Set Site → ℂ := fun A => ((A.encard : ℝ≥0∞).toReal : ℂ)
    H + 2 * U < ⊤ ∧
    (∀ b : Site → ℝ≥0∞,
      let t := contractedPairKernel L β b
      let b' := J ⋆ᵣ₊ (fun z => susceptibility L β * t 0 * τ z +
        2 * (τ ⋆ᵣ₊ (fun w => τ w * t w)) z)
      let μ := fun z => τ z / susceptibility L β
      (∀ z, contractedPairKernel L β b' z / susceptibility L β =
        K z * t 0 + 2 * (K ⋆ᵣ₊ (fun w => μ w * t w)) z) ∧
      (⨆ z, contractedPairKernel L β b' z) ≤
        susceptibility L β * (H + 2 * U) * (⨆ z, t z)) ∧
    (∀ θ, ∀ f ∈ clusterHilbert L β θ, ∀ b : Site → ℝ≥0∞, (∀ z, b (-z) = b z) →
      (∀ B C : Finset Site, B ⊆ C → ‖lift f C - lift f B‖ₑ ≤ increment b B C) →
      ∀ m : ℕ, norm ((D θ)^[m] f) ≤ ENNReal.ofReal (Real.sqrt (3 * χ)) *
        (⨆ z, contractedPairKernel L β b z) * ENNReal.ofReal ρ ^ m) ∧
    (∀ θ, ∀ f : Set Site → ℂ, ∀ b : Site → ℝ≥0∞,
      (f = fourierMark θ ∧ b = atom ∨ θ = 0 ∧ f = volSquare ∧ b = fun _ => 1) →
      (∀ m : ℕ,
        norm ((D θ)^[m] f) ≤ ENNReal.ofReal (Real.sqrt (3 * χ)) *
          (⨆ z, contractedPairKernel L β b z) * ENNReal.ofReal ρ ^ m) ∧
      ∃ spectral : Measure ℝ, IsFiniteMeasure spectral ∧ spectral (Set.Icc (-ρ) ρ)ᶜ = 0 ∧
        ∀ m : ℕ, Integrable (fun x : ℝ => ((x ^ m : ℝ) : ℂ)) spectral ∧
          (χ : ℂ) * clusterInner L β f ((D θ)^[m] f) =
            ∫ x, ((x ^ m : ℝ) : ℂ) ∂spectral) ∧
    (∀ θ, ∀ f ∈ clusterHilbert L β θ,
      clusterInner L β (fourierMark θ) f = 0 → T f = -(D θ f)) := by
  intro Site χ J τ τ2 K H U ρ T D norm lift increment atom volSquare
  have hχ : 0 ≤ χ := by unfold χ; rw [chiReal_coe]; positivity
  have hρ : 0 ≤ ρ := mul_nonneg hχ ENNReal.toReal_nonneg
  have hs := Auxiliary265.susceptibility_ne_zero' L β
  have hs' := (susceptibility_lt_top hβ).ne
  have hτ : ∑' z, τ z < ⊤ := by rw [tsum_twoPoint]; exact susceptibility_lt_top hβ
  have hJ : ∑' z, J z < ⊤ := by
    unfold J
    rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L)]
    exact ENNReal.ofReal_lt_top
  have hr : H + 2 * U < ⊤ := finite_radius hJ hτ hs
  have he : ENNReal.ofReal ρ = susceptibility L β * (H + 2 * U) := by
    unfold ρ
    rw [ENNReal.ofReal_mul hχ, ENNReal.ofReal_toReal hr.ne]
    unfold χ
    rw [chiReal_coe, ENNReal.ofReal_toReal hs']
  let M := fun b : Ker => ⨆ z, contractedPairKernel L β b z
  let S := fun b : Ker => stepKernel J τ (contractedPairKernel L β b) (susceptibility L β)
  have hstep := fun b => step_bound J τ (contractedPairKernel L β b) hs hs'
  refine ⟨hr, hstep, ?_⟩
  have hm (b : Ker) : M (S b) ≤ ENNReal.ofReal ρ * M b := by
    rw [he]
    exact (hstep b).2
  have hsymm (b : Ker) (hb : ∀ z, b (-z) = b z) : ∀ z, S b (-z) = S b z :=
    step_even (J := J) _ (fun z => by unfold J; rw [Bridge.interaction_neg])
      (twoPoint_neg L β) hb
  have henergy (f : Fn) (b : Ker) (hb : ∀ z, b (-z) = b z) (hi : Dominated f b) :
      Auxiliary265.nsq L β f ≤ 3 * M b ^ 2 := by
    obtain ⟨h₁, h₂⟩ := h_entry_pair_energy_tree_bound L β hβ b hb
    exact (energy_le hβ hi).trans (h₁.trans h₂)
  have hinc := h_entry_deletion_increment_kernel L hL β hβ
  have hop := fun θ => operator_support h_spectral_measure_support hβ θ T
    (hinc θ).1 (fun f hf g hg => ((hinc θ).2.1 f hf g hg).2.2)
  have hg (θ) (f : Fn) (hf : f ∈ clusterHilbert L β θ) (b : Ker)
      (hb : ∀ z, b (-z) = b z) (hi : Dominated f b) (m : ℕ) :
      norm ((D θ)^[m] f) ≤ ENNReal.ofReal (Real.sqrt (3 * χ)) * M b * ENNReal.ofReal ρ ^ m :=
    iterate_estimate (H := clusterHilbert L β θ) (D := D θ) (N := norm) (S := S) (M := M)
      (hop θ).1 hsymm (fun g hg k hk hj => ((hinc θ).2.2 g hg k hk hj).2)
      hm (fun g k hk hj => sqrt_bound hχ (henergy g k hk hj)) f hf b hb hi m
  refine ⟨hg, ?_, ?_⟩
  · intro θ f b htest
    have hdata : IsCovariant θ f ∧ (∀ z, b (-z) = b z) ∧ Dominated f b ∧ (∀ z, b z ≤ 1) := by
      rcases htest with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨(mark_mem hβ θ).1, fun z => by simp [atom], mark_inc θ,
          fun z => by unfold atom; split <;> simp⟩
      · exact ⟨volume_cov, fun _ => rfl, volume_dominated, fun _ => le_rfl⟩
    obtain ⟨hcov, hb, hi, hb1⟩ := hdata
    have hM : M b < ⊤ := test_finite hτ hb1
    have hf : f ∈ clusterHilbert L β θ :=
      ⟨hcov, (henergy f b hb hi).trans_lt
        (ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top hM))⟩
    have h := hg θ f hf b hb hi
    exact ⟨h, (hop θ).2 f hf _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM.ne) ρ hρ h⟩
  · intro θ f _ hf
    funext A
    simp [D, hf]

end Z6
