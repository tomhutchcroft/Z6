module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.FlowVariables
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Differential inequality for the Fourier mark variance

We normalize the intensity derivative on the subcritical interval and pass the two loss estimates
to real numbers using the three finiteness bounds.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6

/-- Cancel the common scale of the derivative after bounding both loss terms. -/
private theorem Auxiliary918.combine {G χ g A d V T H B : ℝ} {α r : ℂ} {Y far near sq : ℝ≥0∞}
    (hG : 0 < G) (hχ : 0 < χ)
    (ht : d + (3 + 2 * g) * A =
      (2 * α.re * V + 3 * T - 2 * H + Y.toReal / 2) / (G ^ 3 * χ ^ 4))
    (hα : α = ((G * χ : ℝ) : ℂ) * r)
    (hV : V = G ^ 2 * χ ^ 3 * A)
    (hT : T = G ^ 3 * χ ^ 4 * B)
    (hH : ENNReal.ofReal (-2 * H) ≤ ENNReal.ofReal (G ^ 3 * χ ^ 4) * (4 * far + 2 * near))
    (hY : Y ≤ ENNReal.ofReal (G ^ 3 * χ ^ 4) * (4 * sq))
    (hf : far < ⊤) (hn : near < ⊤) (hs : sq < ⊤) :
    d + (3 + 2 * g - 2 * r.re) * A ≤
      3 * B + 4 * far.toReal + 2 * near.toReal + 2 * sq.toReal := by
  have hscale : 0 < G ^ 3 * χ ^ 4 := by positivity
  have hf' : 4 * far ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf.ne
  have hn' : 2 * near ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hn.ne
  have hs' : 4 * sq ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hs.ne
  have hHr := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hf', hn'⟩))).mp hH
  have hYr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs') hY
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hscale.le, ENNReal.toReal_add hf' hn',
    ENNReal.toReal_ofNat] at hHr hYr
  rw [sub_mul, ← add_sub_assoc, ht, hα, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hV, hT, sub_le_iff_le_add, div_le_iff₀ hscale]
  linarith only [hHr, hYr]

set_option linter.unusedVariables false in
/-- Conditional assembly of the seventh conclusion of the mark variance evolution. -/
theorem mark_variance_evolution_c7_of_inputs
    (h_mark_variance_contact_identity :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        let Site := Fin 6 → ℤ
        let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
          ∑' x : Site, (attachWeight L A x : ℂ) *
            ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
        let s := fun b A => attach b A A
        let G := flowG L β
        let χ := chiReal L β
        ∀ A : Finset Site,
          s β A = ((G * χ * A.card : ℝ) : ℂ) * contactOperator L β (fourierMark θ) (A : Set Site))
    (h_mark_variance_normalization_of_contact_identity :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        let Site := Fin 6 → ℤ
        let F := fun (A : Finset Site) => ∑ x ∈ A, mFourier x θ
        let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
          ∑' x : Site, (attachWeight L A x : ℂ) *
            ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
        let s := fun b A => attach b A A
        let α := fun (b : ℝ≥0) =>
          rootBracketComplex L b (fun _ A => conj (finLift F A) * finLift (s b) A) /
            (clusterAverageReal L b (finLift fun A => ‖F A‖ ^ 2) : ℂ)
        let n := fun b A => s b A - α b * F A
        let Tterm := fun A ω (C : clustersOff A ω) =>
          ((mergeRate L A C).toReal : ℂ) * finLift (n β) C
        let Tn := fun A => ∫ ω, ∑' C : clustersOff A ω, Tterm A ω C ∂percolationMeasure L β
        let V := fun b => clusterAverageReal L b (finLift fun A => ‖n b A‖ ^ 2)
        let N := markResidual L β θ
        let G := flowG L β
        let χ := chiReal L β
        (∀ A : Finset Site,
          s β A = ((G * χ * A.card : ℝ) : ℂ) * contactOperator L β (fourierMark θ) (A : Set Site)) →
        α β = ((G * χ : ℝ) : ℂ) * markRayleigh L β θ ∧
        (∀ A : Finset Site, n β A = ((G * χ * A.card : ℝ) : ℂ) * N (A : Set Site)) ∧
        V β = G ^ 2 * χ ^ 3 * (markVariance L β θ).toReal ∧
        (rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift Tn A)).re =
          G ^ 3 * χ ^ 4 *
            (volumeBiasedComplex L β (fun _ A => conj (N A) * contactOperator L β N A)).re)
    (h_mark_variance_time_derivative_of_unnormalized :
      ∀ (L : ℕ) (β : ℝ≥0)
        (θ : UnitAddTorus (Fin 6)) (V : ℝ → ℝ) (V' : ℝ)
        (hV : HasDerivWithinAt V V' (Set.Ici 0) (β : ℝ))
        (hVeq : ∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ),
          V b = flowG L b ^ 2 * chiReal L b ^ 3 * (markVariance L b.toNNReal θ).toReal)
        (hG : DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) (β : ℝ))
        (hχ : DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) (β : ℝ))
        (hG0 : 0 < flowG L β) (hχ0 : 0 < chiReal L β),
        let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
        timeDeriv L Avar β + (3 + 2 * gRate L β) * Avar β =
          V' / (flowG L β ^ 3 * chiReal L β ^ 4))
    (h_mark_variance_H_term_bound :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        let Site := Fin 6 → ℤ
        let F := fun (A : Finset Site) => ∑ x ∈ A, mFourier x θ
        let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
          ∑' x : Site, (attachWeight L A x : ℂ) *
            ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
        let s := fun b A => attach b A A
        let α := fun (b : ℝ≥0) =>
          rootBracketComplex L b (fun _ A => conj (finLift F A) * finLift (s b) A) /
            (clusterAverageReal L b (finLift fun A => ‖F A‖ ^ 2) : ℂ)
        let n := fun b A => s b A - α b * F A
        let ℓ := fun A C => s β A - attach β A (A ∪ C)
        let Hterm := fun A ω (C : clustersOff A ω) =>
          ((mergeRate L A C).toReal : ℂ) * finLift (fun C => ℓ A C + 2 * ℓ C A) C
        let H := fun A => ∫ ω, ∑' C : clustersOff A ω, Hterm A ω C ∂percolationMeasure L β
        let N := markResidual L β θ
        let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
        let ℓ₁ := fun (A C : Finset Site) =>
          ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)
        let loss := fun A C => finLift (fun A' => finLift (fun C' =>
          ℓ₁ A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A
        let far := E (fun A C => ‖N C‖ₑ * loss A C)
        let near := E (fun A C => ‖N A‖ₑ * (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
        ENNReal.ofReal
            (-2 * (rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift H A)).re) ≤
          ENNReal.ofReal (flowG L β ^ 3 * chiReal L β ^ 4) * (4 * far + 2 * near))
    (h_mark_variance_Y_term_bound :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        let Site := Fin 6 → ℤ
        let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
          ∑' x : Site, (attachWeight L A x : ℂ) *
            ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
        let s := fun b A => attach b A A
        let ℓ := fun A C => s β A - attach β A (A ∪ C)
        let Y := rootBracket L β (fun ω A =>
          ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
            finLift (fun A' => finLift (fun C' => (‖ℓ A' C' + ℓ C' A'‖₊ : ℝ≥0∞) ^ 2) C) A)
        let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
        let ℓ₁ := fun (A C : Finset Site) =>
          ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)
        let loss := fun A C => finLift (fun A' => finLift (fun C' =>
          ℓ₁ A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A
        let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss A C ^ 2)
        Y ≤ ENNReal.ofReal (flowG L β ^ 3 * chiReal L β ^ 4) * (4 * sq))
    (h_fourier_residual_unnormalized_derivative_c9 :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        let Site := Fin 6 → ℤ
        let F := fun (A : Finset Site) => ∑ x ∈ A, mFourier x θ
        let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
          ∑' x : Site, (attachWeight L A x : ℂ) *
            ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
        let s := fun b A => attach b A A
        let α := fun (b : ℝ≥0) =>
          rootBracketComplex L b (fun _ A => conj (finLift F A) * finLift (s b) A) /
            (clusterAverageReal L b (finLift fun A => ‖F A‖ ^ 2) : ℂ)
        let n := fun b A => s b A - α b * F A
        let ℓ := fun A C => s β A - attach β A (A ∪ C)
        let Hterm := fun A ω (C : clustersOff A ω) =>
          ((mergeRate L A C).toReal : ℂ) * finLift (fun C => ℓ A C + 2 * ℓ C A) C
        let H := fun A => ∫ ω, ∑' C : clustersOff A ω, Hterm A ω C ∂percolationMeasure L β
        let Tterm := fun A ω (C : clustersOff A ω) =>
          ((mergeRate L A C).toReal : ℂ) * finLift (n β) C
        let Tn := fun A => ∫ ω, ∑' C : clustersOff A ω, Tterm A ω C ∂percolationMeasure L β
        let μ := percolationMeasure L β
        let a := fun A : Set Site => (A.encard : ℝ≥0∞).toReal
        let Y := rootBracket L β (fun ω A =>
          ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
            finLift (fun A' => finLift (fun C' => (‖ℓ A' C' + ℓ C' A'‖₊ : ℝ≥0∞) ^ 2) C) A)
        let V := fun b => clusterAverageReal L b (finLift fun A => ‖n b A‖ ^ 2)
        HasDerivWithinAt (fun b : ℝ => V b.toNNReal)
          (2 * (α β).re * V β +
            3 * (rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift Tn A)).re -
            2 * (rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift H A)).re +
            Y.toReal / 2) (Set.Ici 0) (β : ℝ))
    (h_g_forcing_identity :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
        DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
        lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        gRate L β = 2 * (eta1 L β).toReal -
          ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3))
    (h_mark_variance_evolution_c3 :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        let Site := Fin 6 → ℤ
        let N := markResidual L β θ
        let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
        let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
        let ℓ := fun (A C : Finset Site) =>
          ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)
        let loss := fun A C => finLift (fun A' => finLift (fun C' =>
          ℓ A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A
        let far := E (fun A C => ‖N C‖ₑ * loss A C)
        let near := E (fun A C => ‖N A‖ₑ * (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
        let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss A C ^ 2)
        far < ⊤)
    (h_mark_variance_evolution_c4 :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        let Site := Fin 6 → ℤ
        let N := markResidual L β θ
        let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
        let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
        let ℓ := fun (A C : Finset Site) =>
          ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)
        let loss := fun A C => finLift (fun A' => finLift (fun C' =>
          ℓ A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A
        let far := E (fun A C => ‖N C‖ₑ * loss A C)
        let near := E (fun A C => ‖N A‖ₑ * (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
        let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss A C ^ 2)
        near < ⊤)
    (h_mark_variance_evolution_c5 :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        let Site := Fin 6 → ℤ
        let N := markResidual L β θ
        let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
        let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
        let ℓ := fun (A C : Finset Site) =>
          ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)
        let loss := fun A C => finLift (fun A' => finLift (fun C' =>
          ℓ A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A
        let far := E (fun A C => ‖N C‖ₑ * loss A C)
        let near := E (fun A C => ‖N A‖ₑ * (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
        let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss A C ^ 2)
        sq < ⊤)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let Site := Fin 6 → ℤ
    let N := markResidual L β θ
    let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)
    let loss := fun A C => finLift (fun A' => finLift (fun C' =>
      ℓ A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A
    let far := E (fun A C => ‖N C‖ₑ * loss A C)
    let near := E (fun A C => ‖N A‖ₑ * (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss A C ^ 2)
    timeDeriv L Avar β + (3 + 2 * gRate L β - 2 * (markRayleigh L β θ).re) * Avar β ≤
      3 * (volumeBiasedComplex L β (fun _ A => conj (N A) * contactOperator L β N A)).re +
        4 * far.toReal + 2 * near.toReal + 2 * sq.toReal := by
  intro Site N Avar E ℓ loss far near sq
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG := Auxiliary243.flowG_pos hL hβ
  have hχ := chiReal_pos hb
  -- Positivity of G rules out a zero within-derivative, even at β = 0.
  have hχd : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) (β : ℝ) := by
    apply differentiableWithinAt_of_derivWithin_ne_zero
    intro hz
    exact hG.ne' (by rw [flowG, hz, zero_div])
  have normAt := fun (b : ℝ≥0) (h : (b : ℝ≥0∞) < criticalIntensity L) =>
    h_mark_variance_normalization_of_contact_identity L hL b h θ
      (h_mark_variance_contact_identity L hL b h θ)
  -- The chain rule needs the variance identity throughout a relative neighbourhood.
  have ht := h_mark_variance_time_derivative_of_unnormalized L β θ _ _
    (h_fourier_residual_unnormalized_derivative_c9 L hL β hβ θ) (by
      have hsub := (ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hb)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hsub] with b hb0 hbc
      have heq := (normAt b.toNNReal hbc).2.2.1
      rw [Real.coe_toNNReal _ (show 0 ≤ b from hb0)] at heq
      exact heq)
    (h_g_forcing_identity L hL β hβ).1 hχd hG hχ
  obtain ⟨hα, _, hV, hT⟩ := normAt β hβ
  refine Auxiliary918.combine hG hχ ht hα ?_ hT
    (h_mark_variance_H_term_bound L hL β hβ θ)
    (h_mark_variance_Y_term_bound L hL β hβ θ)
    (h_mark_variance_evolution_c3 L hL β hβ θ)
    (h_mark_variance_evolution_c4 L hL β hβ θ)
    (h_mark_variance_evolution_c5 L hL β hβ θ)
  simpa only [Avar, Real.toNNReal_coe] using hV

end Z6
