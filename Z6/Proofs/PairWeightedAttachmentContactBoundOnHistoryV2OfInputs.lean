module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Proofs.NormalizedAttachmentPairRowTailAux

/-!
# Pair-weighted attachment contacts on a history (conditional)

The uniform lower bound `c₀ ≤ G` of the history block caps both attachment rates by `c₀⁻¹`, so
each weighted moment is at most a constant times the second contact moment `P (Y ^ 2) ≤ C₀ j ^ (1
+ 1/250)` of the same block, and `j ^ (1 + 1/250) ≤ j ^ (1 + κ)` for `j < 1`.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2680

private theorem row_bounds {L : ℕ} {β : ℝ≥0} {c : ℝ}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hc : 0 < c) (hG : c ≤ flowG L β) (A : Set (Fin 6 → ℤ)) :
    1 + finLift (attachRate L β 1) A + finLift (attachRate L β 2) A ∈
      Set.Icc (0 : ℝ) (1 + c⁻¹ + c⁻¹) := by
  have hpos := hc.trans_le hG
  constructor
  · have hn (m : ℕ) : 0 ≤ finLift (attachRate L β m) A := by
      unfold finLift
      split
      · unfold attachRate
        positivity
      · exact le_rfl
    exact add_nonneg (add_nonneg zero_le_one (hn 1)) (hn 2)
  · by_cases hA : A.Finite
    · simp only [finLift, hA, ↓reduceDIte]
      by_cases hne : hA.toFinset.Nonempty
      · obtain ⟨h₁, _, h₂⟩ := first_second_attach_rate_bounds hL hβ _ hne
        have hinv := inv_anti₀ hc hG
        exact add_le_add (add_le_add le_rfl (h₁.trans hinv)) (h₂.trans hinv)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp only [hne, attachRate, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, div_zero]
        gcongr <;> positivity
    · simp only [finLift, hA, ↓reduceDIte]
      gcongr <;> positivity

private theorem weighted {L : ℕ} {β : ℝ≥0}
    {F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    {W : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ}
    {B R : ℝ} (hF : Auxiliary1014.pairE L β F ≤ ENNReal.ofReal R)
    (hW : ∀ A C, W A C ≤ B ^ 2) :
    Auxiliary1014.pairE L β (fun A C => F A C * ENNReal.ofReal (W A C)) ≤
      ENNReal.ofReal (B ^ 2 * R) := by
  calc
    _ ≤ Auxiliary1014.pairE L β (fun A C => ENNReal.ofReal (B ^ 2) * F A C) := by
      apply Auxiliary1014.pairE_mono
      intro A C
      rw [mul_comm]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hW A C)) _
    _ ≤ _ := by
      rw [Auxiliary1014.pairE_const_mul _ _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (sq_nonneg B)]
      exact mul_le_mul_right hF _

end Auxiliary2680

-- already carries the two clauses the estimate uses (c₀ ≤ G and the second contact moment).
set_option linter.unusedVariables false in
/-- Conditional form of `Z6.pair_weighted_attachment_contact_bound_on_history_v2`. -/
theorem pair_weighted_attachment_contact_bound_on_history_v2_of_inputs
    (h_joining_pair_moments_and_power_tails_on_history_v2 : ∀ (q : ℝ) (hq : 0 ≤ q)
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) (M : ℝ),
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
      let Site := Fin 6 → ℤ
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        let ξ := corrLength L β
        let lam := flowLambda L β
        let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
        let Ω := j ^ (-(1 / 1000000 : ℝ))
        let Ωplus := j ^ (-(1 / 128 : ℝ))
        let ψ := F22.psiAtFrequency L β
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
          volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        let H (A D : Set Site) : ℝ≥0∞ :=
          (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
            if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
          (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
              (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let loss (m : ℕ) (A D : Set Site) :=
          finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
        c₀ ≤ G ∧ flowB L β ≤ M ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
        c₀ * j ≤ lam ∧
        lam ≤ C₀ * j ∧
        G ≤ C₀ ∧
        c₀ ≤ flowV L β ∧
        flowV L β ≤ C₀ ∧
        |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
        lossP L β < ⊤ ∧
        ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
        (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
        (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
        (∀ θ, w θ ≤ 2 * Ω →
          let Φ := volumeBiased L β (fun A =>
            ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
          let u := normalizedMark L β θ
          let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
          let err := F22.operatorProfileError L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
          |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
            |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
            |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
        (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
          (∀ i, w (k i) ≤ 2 * Ω) →
          let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
          Integrable (fun q => f q.1) (rootedLaw L β) ∧
          ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
        (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
        (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
        volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
          ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
        P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
          (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
          volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
            ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧
        (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          let E (ω : Bond → Bool) (v : Site) :=
            let σ := closeAt U ω
            ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
                p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                m ≤ ({e ∈ pivotalBonds σ u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                    p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                  ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                    ℝ≥0∞) ≤ ENNReal.ofReal R
          (∫⁻ ω, ∑' v : clusterOff U ω u,
              (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
            ENNReal.ofReal (128 * Real.exp 1 * Real.exp
              (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
              (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
        (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        let G := flowG L β
        let χ := chiReal L β
        let d := j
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
    (h_attachment_shell_and_pair_row_tails_on_history_v2 : ∀
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) (M : ℝ),
    (∀ ε P : ℝ, 0 < ε → ε ≤ 1 / 10 → 0 < P →
      ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
          1 + b ≤ j ^ (-K₀) →
          let Site := Fin 6 → ℤ
          let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
          (∀ β : ℝ≥0, S β →
            let G := flowG L β
            let χ := chiReal L β
            let ζ := zetaReal L β
            let lam := flowLambda L β
            let ξ := corrLength L β
            let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
            let Ω := j ^ (-(1 / 1000000 : ℝ))
            let Ωplus := j ^ (-(1 / 128 : ℝ))
            let ψ := F22.psiAtFrequency L β
            let B := markedBlock L β (fun _ _ _ _ => 1)
            let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
              volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
                markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
                ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
            let H (A D : Set Site) : ℝ≥0∞ :=
              (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
                if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
              (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
            let P (f : Set Site → Set Site → ℝ≥0∞) :=
              rootBracket L β (fun ω A =>
                ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
                  (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
                ENNReal.ofReal (G * χ ^ 2)
            let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
            let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
            let loss (m : ℕ) (A D : Set Site) :=
              finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
            c₀ ≤ G ∧ G ≤ C₀ ∧ flowB L β ≤ M ∧
            |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
            eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
            1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ J →
              volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k) ∧
            c₀ * j ≤ lam ∧
            lam ≤ C₀ * j ∧
            c₀ ≤ flowV L β ∧
            flowV L β ≤ C₀ ∧
            lossP L β < ⊤ ∧
            ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
            (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
            (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ J →
              volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
              twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
            (∀ θ, w θ ≤ 2 * Ω →
              let Φ := volumeBiased L β (fun A =>
                ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
              let u := normalizedMark L β θ
              let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
              let err := F22.operatorProfileError L β θ
              Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
              |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
                |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
                |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
              ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
              markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
            (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
              (∀ i, w (k i) ≤ 2 * Ω) →
              let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
              Integrable (fun q => f q.1) (rootedLaw L β) ∧
              ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
            (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
              (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
              F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
            (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
            volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
              ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
            boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
            P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
            (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
              (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
              (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
              volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
              let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
              P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
                ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧
            (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
              (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
                  (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
                ∂percolationMeasure L β) ≤
              ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
                (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
            (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
              let E (ω : Bond → Bool) (v : Site) :=
                let σ := closeAt U ω
                ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
                  ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
                    p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                    m ≤ ({e ∈ pivotalBonds σ u v |
                      p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                        p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                    ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                      ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                        ℝ≥0∞) ≤ ENNReal.ofReal R
              (∫⁻ ω, ∑' v : clusterOff U ω u,
                  (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
                ENNReal.ofReal (128 * Real.exp 1 * Real.exp
                  (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
                  (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
            (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
              (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
                ∑' v : clusterOff U ω u,
                  ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                    pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
                ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
          (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
            ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
            ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
            volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
              ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
                volumeBiased L βy f ^ (1 - 1 / q)) →
          ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
          ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let ζ := zetaReal L β
            let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
            let D (m : ℕ) := finLift (attachRate L β m)
            ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, j ^ 2 ≤ z → z ≤ j⁻¹ →
              volumeBiased L β (fun A => if ENNReal.ofReal z < Z A ∧
                  Z A ≤ ENNReal.ofReal (2 * z) ∧
                  1 + j ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) < D m A then 1 else 0) ≤
                ENNReal.ofReal (C * j ^ P)) ∧
    (∀ γ P : ℝ, 0 < γ → 0 < P →
      ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
          1 + b ≤ j ^ (-K₀) →
          let Site := Fin 6 → ℤ
          let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
          (∀ β : ℝ≥0, S β →
            let G := flowG L β
            let χ := chiReal L β
            let ζ := zetaReal L β
            let lam := flowLambda L β
            let ξ := corrLength L β
            let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
            let Ω := j ^ (-(1 / 1000000 : ℝ))
            let Ωplus := j ^ (-(1 / 128 : ℝ))
            let ψ := F22.psiAtFrequency L β
            let B := markedBlock L β (fun _ _ _ _ => 1)
            let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
              volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
                markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
                ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
            let H (A D : Set Site) : ℝ≥0∞ :=
              (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
                if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
              (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
            let P (f : Set Site → Set Site → ℝ≥0∞) :=
              rootBracket L β (fun ω A =>
                ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
                  (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
                ENNReal.ofReal (G * χ ^ 2)
            let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
            let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
            let loss (m : ℕ) (A D : Set Site) :=
              finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
            c₀ ≤ G ∧ G ≤ C₀ ∧ flowB L β ≤ M ∧
            |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
            eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
            1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ J →
              volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k) ∧
            c₀ * j ≤ lam ∧
            lam ≤ C₀ * j ∧
            c₀ ≤ flowV L β ∧
            flowV L β ≤ C₀ ∧
            lossP L β < ⊤ ∧
            ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
            (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
            (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ J →
              volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
              twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
            (∀ θ, w θ ≤ 2 * Ω →
              let Φ := volumeBiased L β (fun A =>
                ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
              let u := normalizedMark L β θ
              let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
              let err := F22.operatorProfileError L β θ
              Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
              |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
                |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
                |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
              ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
              markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
            (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
              (∀ i, w (k i) ≤ 2 * Ω) →
              let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
              Integrable (fun q => f q.1) (rootedLaw L β) ∧
              ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
            (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
              (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
              F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
            (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
            volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
              ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
            boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
            P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
            (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
              (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
              (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
              volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
              let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
              P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
                ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧
            (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
              (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
                  (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
                ∂percolationMeasure L β) ≤
              ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
                (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
            (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
              let E (ω : Bond → Bool) (v : Site) :=
                let σ := closeAt U ω
                ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
                  ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
                    p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                    m ≤ ({e ∈ pivotalBonds σ u v |
                      p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                        p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                    ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                      ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                        ℝ≥0∞) ≤ ENNReal.ofReal R
              (∫⁻ ω, ∑' v : clusterOff U ω u,
                  (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
                ENNReal.ofReal (128 * Real.exp 1 * Real.exp
                  (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
                  (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
            (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
              (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
                ∑' v : clusterOff U ω u,
                  ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                    pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
                ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
          (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
            ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
            ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
            volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
              ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
                volumeBiased L βy f ^ (1 - 1 / q)) →
          ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
          ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let ζ := zetaReal L β
            let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                ENNReal.ofReal (G * χ ^ 2)
            let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
            let D (m : ℕ) := finLift (attachRate L β m)
            let Dstar := fun A => 1 + D 1 A + D 2 A
            E (fun A C => if ENNReal.ofReal (j ^ (-γ)) < Y A C * ENNReal.ofReal (Dstar A)
                then 1 else 0) ≤ ENNReal.ofReal (C * j ^ P)))
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) (M : ℝ) :
      ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
        1 + b ≤ j ^ (-K₀) →
        let Site := Fin 6 → ℤ
        let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
        (∀ β : ℝ≥0, S β →
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let P (f : Set Site → Set Site → ℝ≥0∞) :=
            rootBracket L β (fun ω A =>
              ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
                (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
          let ξ := corrLength L β
          let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
          let Ω := j ^ (-(1 / 1000000 : ℝ))
          let Ωplus := j ^ (-(1 / 128 : ℝ))
          let ψ := F22.psiAtFrequency L β
          let B := markedBlock L β (fun _ _ _ _ => 1)
          let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
            volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
              markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
              ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
          let H (A D : Set Site) : ℝ≥0∞ :=
            (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
              if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
            (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let loss (m : ℕ) (A D : Set Site) :=
            finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
          c₀ ≤ G ∧ G ≤ C₀ ∧ flowB L β ≤ M ∧
          |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ J →
            volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k) ∧
          P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
          c₀ * j ≤ lam ∧
          lam ≤ C₀ * j ∧
          c₀ ≤ flowV L β ∧
          flowV L β ≤ C₀ ∧
          lossP L β < ⊤ ∧
          ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
          (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
          (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ J →
            volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
          (∀ θ, w θ ≤ 2 * Ω →
            let Φ := volumeBiased L β (fun A =>
              ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
            let u := normalizedMark L β θ
            let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
            let err := F22.operatorProfileError L β θ
            Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
            |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
              |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
              |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
            ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
            markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
          (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
            (∀ i, w (k i) ≤ 2 * Ω) →
            let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
            Integrable (fun q => f q.1) (rootedLaw L β) ∧
            ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
          (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
            (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
            F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
          (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
          volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
            ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
          boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
          (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
            (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
            (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
            volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
            let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
            P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
              ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧
          (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
            (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
                (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
              ∂percolationMeasure L β) ≤
            ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
              (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
          (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
            let E (ω : Bond → Bool) (v : Site) :=
              let σ := closeAt U ω
              ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
                ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
                  p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                  m ≤ ({e ∈ pivotalBonds σ u v |
                    p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                      p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                  ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                    ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                      ℝ≥0∞) ≤ ENNReal.ofReal R
            (∫⁻ ω, ∑' v : clusterOff U ω u,
                (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
              ENNReal.ofReal (128 * Real.exp 1 * Real.exp
                (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
                (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
          (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
            (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
              ∑' v : clusterOff U ω u,
                ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                  pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
              ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
        (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
          ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
          ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
          volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
            ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
              volumeBiased L βy f ^ (1 - 1 / q)) →
        ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
        ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let D (m : ℕ) := finLift (attachRate L β m)
          let Dstar := fun A => 1 + D 1 A + D 2 A
          let κ : ℝ := (1 / 250 : ℝ) / 8
          E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
              E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
            ENNReal.ofReal (C * j ^ (1 + κ)) := by
  let B := 1 + c₀⁻¹ + c₀⁻¹
  have hB : 0 < B := by unfold B; positivity
  refine ⟨1, le_rfl, 1, one_pos, 2 * B ^ 2 * C₀, by positivity,
    1 / 2, by constructor <;> norm_num, ?_⟩
  intro L hL a b j _ hj hj₀ _ Site S hwin _ _ _ _ β hβ _
  obtain ⟨hG, _, _, _, _, _, _, _, hsecond, _⟩ := hwin β hβ
  let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)
  let Dstar (A : Set Site) := 1 + finLift (attachRate L β 1) A + finLift (attachRate L β 2) A
  have hD (A : Set Site) : Dstar A ∈ Set.Icc (0 : ℝ) B :=
    Auxiliary2680.row_bounds hL hβ.1 hc₀ hG A
  let e : ℝ := 1 + (1 / 250 : ℝ) / 8
  have hmoment : Auxiliary1014.pairE L β (fun A C => Y A C ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ e) := by
    refine le_trans hsecond (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC₀.le))
    exact Real.rpow_le_rpow_of_exponent_ge hj (by linarith) (by norm_num [e])
  have hsquare (A C : Set Site) : Dstar A ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (hD A).1 (hD A).2 2
  have hcross (A C : Set Site) : Dstar A * Dstar C ≤ B ^ 2 := by
    rw [sq]
    exact mul_le_mul (hD A).2 (hD C).2 (hD C).1 hB.le
  refine (add_le_add (Auxiliary2680.weighted hmoment hsquare) (Auxiliary2680.weighted hmoment hcross)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold e
  ring

end Z6
