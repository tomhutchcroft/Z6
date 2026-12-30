module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux2
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint

/-!
# One-contact polynomial moments

loss:polynomial-weights
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

set_option linter.unusedVariables false

namespace Z6

theorem resolved_one_contact_polynomial_moments_of_inputs
    (h_deleted_pivotal_scaled_shell_moments : ∀ (j j' : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        ∀ (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
          (∫⁻ ω, ∑' y : clusterOff S ω u,
            let Z := normalizedVolume L β (clusterOff S ω u)
            let ratio := scaledPivotalRatio L β (closeAt S ω) u ⟨y.val, y.property.2⟩
            ENNReal.ofReal ((1 + Z) ^ j' * (1 + ratio) ^ j)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (C * chiReal L β * (1 + flowTime L β) * flowB L β ^ j))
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
    (h_uniform_spatial_moments : ∀ (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
            C * corrLength L βt ^ (2 * n) ∧
          volumeBiased L βt (finLift fun A => ENNReal.ofReal
              ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
          ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
          ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
    (h_resolved_two_contact_mass_and_marginal : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let contacts := fun
                (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                    (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                      f ω A C v w (fun j => x j) (fun j => y j)) /
                ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        let pair := fun (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C * f A C) /
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
        let mass := contacts (fun _ _ _ _ _ _ _ => 1)
        mass = lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ∧
          mass ≤ ENNReal.ofReal (6 * flowLambda L β) ∧
          ∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
            contacts (fun _ A C _ _ _ _ => f A C) = pair (fun A C =>
              mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) * f A C))
    (h_joining_pair_moments_and_power_tails : ∀ (q : ℝ) (hq : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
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
                    ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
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
            Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (s j₁ j₂ j₃ j₄ : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ C' > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
                ENNReal.ofReal (interaction L ((c : Site) - b)) *
                  ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let g (ω : Bond → Bool) (A F : Set Site) (c y : Site) :=
          let q := (pivotalDist ω c y : ℝ) /
            (clockScale L β * Real.sqrt (normalizedVolume L β F))
          ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
            (1 + finLift (shapeSpread L β) A) ^ j₂ *
            (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)
        one (fun _ _ _ _ _ => 1) = 1 ∧
        (∀ f : Set Site → Set Site → ℝ≥0∞, one (fun _ A F _ _ => f A F) = pair f) ∧
        one (fun ω A F c y => g ω A F c y ^ s) ≤
          ENNReal.ofReal (C * (1 + flowTime L β) * G⁻¹ * flowB L β ^ (s * j₄)) ∧
        ENNReal.ofReal (C * (1 + flowTime L β) * G⁻¹ * flowB L β ^ (s * j₄)) ≤
          ENNReal.ofReal (C' * lam ^ (-(2 : ℝ))) ∧
        one (fun _ A F _ _ => Y A F) ≤ ENNReal.ofReal (6 * lam) ∧
        one (fun _ A F _ _ => Y A F ^ 2) ≤ ENNReal.ofReal C := by
  obtain ⟨Cs, hCs, Ls, hsh⟩ := h_deleted_pivotal_scaled_shell_moments (s * j₄) (s * j₃)
    δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C₁, hC₁, Lv, hv⟩ := h_stopped_normalized_volume_moments (s * j₁ + s * j₂ + 1 + 1)
    δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨C₂, Lsp, hsp⟩ := h_uniform_spatial_moments (s * j₁ + s * j₂ + 1) (by omega)
    δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨cw, hcw, Ct, hCt, Cw, hCw, Ca, hCa, Lw, hwin⟩ := h_stopped_scale_window 0 1 le_rfl
    one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Lt, ht⟩ := h_resolved_two_contact_mass_and_marginal δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Cq, hCq, hpt⟩ := h_joining_pair_moments_and_power_tails 2 (by norm_num)
    δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cp, hCp, Lp, hp⟩ := hpt 1 1 0 0 one_pos one_pos le_rfl le_rfl 0
  obtain ⟨Cm, hCmdef⟩ : ∃ Cm : ℝ, Cm = (2 : ℝ) ^ (s * j₁ + s * j₂ + 2) * (2 * C₁ + max C₂ 0) :=
    ⟨_, rfl⟩
  have hCm : 0 < Cm := by rw [hCmdef]; positivity
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = Cs * Cm + Cq := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hCdef]; positivity
  obtain ⟨C', hC'def⟩ : ∃ C' : ℝ, C' = C * (c₀⁻¹ + Ct) * cw⁻¹ * (max M 1) ^ (s * j₄) *
      (c₀⁻¹) ^ (1 - 0.287 : ℝ) := ⟨_, rfl⟩
  have hC'0 : 0 < C' := by
    rw [hC'def]
    have : 0 < max M 1 := lt_max_of_lt_right one_pos
    positivity
  refine ⟨C, hC0, C', hC'0, max 1 (max Ls (max Lv (max Lsp (max Lw (max Lt Lp))))), ?_⟩
  intro L hL T H β hβ hs hT
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLs : Ls ≤ L := le_trans (by simp) hL
  have hLv : Lv ≤ L := le_trans (by simp) hL
  have hLsp : Lsp ≤ L := le_trans (by simp) hL
  have hLw : Lw ≤ L := le_trans (by simp) hL
  have hLt : Lt ≤ L := le_trans (by simp) hL
  have hLp : Lp ≤ L := le_trans (by simp) hL
  obtain ⟨hG, hχ, hlam, hlamle, hζ, hκ, hBM, hB0, ht0⟩ :=
    Auxiliary530.stopped_facts hL1 H hc₀ hβ hs hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hsusc : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hGχ : (0 : ℝ) < flowG L β * chiReal L β ^ 2 := by positivity
  have hden0 : ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hGχ).ne'
  obtain ⟨-, hvb1, hmarg, -, -, -⟩ := h_moment_generator L hL1 β hβ
  have hpair1 : rootBracket L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
          (1 : ℝ≥0∞)) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) = 1 := by
    have h := hmarg (fun _ => (1 : ℝ≥0∞))
    rw [h, mul_comm, ENNReal.mul_div_cancel_right hden0 ENNReal.ofReal_ne_top]
    have hF := Auxiliary49.volumeBiasedReal_eq_toReal hβ (finLift (attachRate L β 1))
      (fun K => (Auxiliary49.finLift_attachRate_one_bounds hL1 hβ hG K).1)
    rw [hvb1] at hF
    simpa only [mul_one] using (ENNReal.toReal_eq_one_iff _).1 hF.symm
  intro Site G χ lam pair one Y g
  have c2 : ∀ f : Set Site → Set Site → ℝ≥0∞, one (fun _ A F _ _ => f A F) = pair f := fun f =>
    congrArg (· / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)) (Auxiliary530.one_const_eq_pair L β f)
  refine ⟨?_, c2, ?_, ?_, ?_, ?_⟩
  · exact (c2 (fun _ _ => 1)).trans hpair1
  · -- the weighted bound
    have hv' := hv L hLv T H β hβ hs hT
    dsimp only at hv'
    obtain ⟨-, hz1, hvb1'⟩ := hv' 1 le_rfl (by omega)
    obtain ⟨-, hzN, hvbN⟩ := hv' (s * j₁ + s * j₂ + 1 + 1) (by omega) le_rfl
    simp only [Nat.sub_self, pow_zero] at hvb1'
    simp only [Nat.add_sub_cancel] at hvbN
    have h0 : volumeBiased L β (fun _ => 1) ≤ ENNReal.ofReal C₁ :=
      hvb1' ▸ ENNReal.ofReal_le_ofReal hz1
    have hmN : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^
        (s * j₁ + s * j₂ + 1)) ≤ ENNReal.ofReal C₁ :=
      hvbN ▸ ENNReal.ofReal_le_ofReal hzN
    have hsp' := (hsp L hLsp T H β hβ hs hT).2.1
    have hmom := Auxiliary530.moment_poly hβ hζ s j₁ j₂ C₁ C₂ hC₁.le h0 hmN hsp'
    rw [← hCmdef] at hmom
    have hpw := Auxiliary530.pw_nonneg hζ j₁ j₂
    have hν : ∀ F : Set (Fin 6 → ℤ), 0 ≤ 1 + normalizedVolume L β F := fun F => by
      have : 0 ≤ normalizedVolume L β F := div_nonneg ENNReal.toReal_nonneg hζ
      linarith
    have hnum := Auxiliary530.one_numerator_le hL1 hβ
      (fun A E hE => h_cluster_conditioning_indep L β A 0 E hE) j₁ j₂ j₃ j₄ s
      (Cs * chiReal L β * (1 + flowTime L β) * flowB L β ^ (s * j₄)) hpw hν hκ
      (fun S u => hsh L hLs T H β hβ hs hT S u)
    have hvb := volumeBiased_eq_tsum hβ (fun A => ENNReal.ofReal (Auxiliary530.pw L β j₁ j₂ A ^ s))
    have hX : (∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          (((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            ENNReal.ofReal (Auxiliary530.pw L β j₁ j₂ (A : Set (Fin 6 → ℤ)) ^ s))) =
        susceptibility L β * volumeBiased L β (fun A => ENNReal.ofReal (Auxiliary530.pw L β j₁ j₂ A ^ s)) := by
      rw [hvb, mul_comm, ENNReal.div_mul_cancel
        (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
        (susceptibility_lt_top hβ).ne]
    rw [hX] at hnum
    have hbound := hnum.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hmom))
    exact Auxiliary530.final_calc hχ hG ht0 (pow_nonneg hB0 _) hCs.le hsusc hbound (by rw [hCdef]; linarith)
  · -- comparison with the scale
    have hw3 := (hwin L hLw T H).2.2 β hβ (by linarith [Auxiliary269.one_le_entryS0 hL1]) hT
    obtain ⟨-, -, hwt, hwG, -⟩ := hw3
    exact ENNReal.ofReal_le_ofReal (by
      rw [hC'def]
      exact Auxiliary530.alg_scale (s * j₄) hlam hlamle ht0 hwt hcw hwG hB0 (hBM.trans (le_max_left M 1))
        hC0.le)
  · -- QY
    have h2 := ht L hLt T H β hβ hs hT
    dsimp only at h2
    obtain ⟨-, hmass, hmarg2⟩ := h2
    have h := hmarg2 (fun _ _ => (1 : ℝ≥0∞))
    simp only [mul_one] at h hmass
    exact ((c2 Y).trans h.symm).le.trans hmass
  · -- QY²
    have h3 := hp L hLp T H β hβ hs hT
    dsimp only at h3
    obtain ⟨-, hY2, -, -⟩ := h3
    have h4 : pair (fun A F => Y A F ^ 2) ≤ ENNReal.ofReal Cq := by
      simpa only [ENNReal.rpow_two] using hY2
    exact ((c2 (fun A F => Y A F ^ 2)).le.trans h4).trans
      (ENNReal.ofReal_le_ofReal (by rw [hCdef]; nlinarith [mul_pos hCs hCm]))

end Z6

end
