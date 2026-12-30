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
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.SmallClusterSeededCycleAndPathAux
import all Z6.Proofs.SmallClusterSeededCycleAndPath
import Z6.Proofs.SmallClusterSeededCycleAndPathOnHistoryOfInputsAux
import Z6.Proofs.SmallClusterSeededCycleAndPathOnHistoryOfInputsAux2
import Z6.Proofs.SmallClusterSeededCycleAndPathOnHistoryOfInputsAux3
import Z6.Proofs.SmallClusterSeededCycleAndPathOnHistoryOfInputsAux4
import Z6.Proofs.PivotalShortStretchBoundAlt

/-! # Small pieces in seeded cycles and endpoint-marked paths on a history window -/

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

@[expose] public section

namespace Z6

namespace Auxiliary2709

private theorem cycle_case' {L r : ℕ} [NeZero r] {β : ℝ≥0} {γ x A B C b : ℝ} {m : ℕ}
    (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hr : 3 ≤ r)
    (hγ : 0 < γ) (hx : 0 < x) (hx₁ : x ≤ 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 2*(A+B) ≤ C)
    (hs₀ : Auxiliary1028.mass L β (r-2) b (· < m) 0 ≤ ENNReal.ofReal (A * x ^ (γ / 16)))
    (hs₁ : Auxiliary1028.mass L β (r-2) b (· < m) 1 ≤ ENNReal.ofReal (A * x ^ (γ / 32)))
    (hl : ∀ k : ℕ, k ≤ 1 → Auxiliary1028.mass L β (r-2) b (m ≤ ·) k ≤
      ENNReal.ofReal (B * x ^ (γ / 16)))
    (a : Fin r → ℕ) (ha : ∑ j, a j = 2 ∨ ∑ j, a j = 3)
    (hij : ∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) :
    Auxiliary1028.smallSum L β b a /
      ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2)) ≤
      ENNReal.ofReal (C * x ^ (γ / (if ∑ j, a j = 2 then 16 else 32))) := by
  obtain ⟨i,j,hij,hi,hj⟩ := hij
  obtain ⟨l,k,hk,rfl⟩ := Auxiliary1028.classify a i j hij hi hj ha
  rw [Auxiliary1028.sum_seeds,show ((↑(2+k : ℕ) : ℤ) - 2) = k by omega,zpow_natCast]
  let e := γ / (if 2+k = 2 then 16 else 32)
  let z := x ^ e
  have hz : 0 < z := Real.rpow_pos_of_pos hx _
  have hcut : Auxiliary1028.mass L β (r-2) b (· < m) k +
      Auxiliary1028.mass L β (r-2) b (m ≤ ·) k ≤ ENNReal.ofReal ((A+B) * z) := by
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · exact (add_le_add hs₀ (hl 0 (by decide))).trans
        (Auxiliary1028.add_rates hx hx₁ hA hB (by dsimp [e]; linarith) (by dsimp [e]; linarith))
    · exact (add_le_add hs₁ (hl 1 le_rfl)).trans
        (Auxiliary1028.add_rates hx hx₁ hA hB (by norm_num [e]) (by norm_num [e]; linarith))
  refine (Auxiliary1028.cycle_bound hL hp hb (by omega) i j l hij k m _ hcut).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← two_mul,← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hz.le)

end Auxiliary2709

set_option linter.unusedVariables false in
theorem small_cluster_seeded_cycle_and_path_on_history_of_inputs
    (h_scale_window_comparisons_on_history :
  ∀
        (W : ℝ) (hW : 0 ≤ W)
        (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
        (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ),
      ∀ M : ℝ,
      ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
        1 + b ≤ j ^ (-K₀) →
        let Site := Fin 6 → ℤ
        let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
        (∀ β : ℝ≥0, S β →
          let G := flowG L β
          let χ := chiReal L β
          let ξ := corrLength L β
          let ζ := zetaReal L β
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
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let loss (m : ℕ) (A D : Set Site) :=
            finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
          c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
          c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
          |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
          lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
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
          (∀ βs : ℝ≥0, βs ≤ β →
            flowTime L β - flowTime L βs ≤ W * Real.log (1 / j) →
            let ε := C * j * Real.log (1 / j)
            let h := flowTime L β - flowTime L βs
            S βs ∧
            flowLambda L βs ≤ 2 * flowLambda L β ∧
            |flowG L βs / flowG L β - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L β * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L β * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (lossP L β).toReal / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C * j ∧
          lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C * j)
    (h_joining_pair_moments_and_power_tails_on_history_v2 :
  ∀
    (q : ℝ) (hq : 0 ≤ q)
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
    (r n : ℕ) [NeZero r] (hr : 3 ≤ r) (hn : 1 ≤ n) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) :
    ∀ M : ℝ,
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
      let Site := Fin 6 → ℤ
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let ζ := zetaReal L β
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
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        let loss (m : ℕ) (A D : Set Site) :=
          finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
        c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
        c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
        |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
        lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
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
        let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              rootBracket L β (fun ω K =>
                ∑' q : cycleTuples r ω K, cycleWeight L q.val *
                  (∏ jp, ((q.val jp).encard : ℝ≥0∞) ^ a jp) * test q.val) /
                ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ jp, a jp : ℕ) : ℤ) - 2))
        let path := fun (n : ℕ) (a : Fin (n + 1) → ℕ)
                (test : (Fin (n + 1) → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              ENNReal.ofReal (exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) a
                (fun _ A _ _ => test (fun jp => A jp)))
        let rawPath := fun (a : Fin (n + 1) → ℕ) =>
          exposureSum L β (ContactGraph.path n false) (0 : Fin (n + 1))
            (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        let small {m : ℕ} (q : Fin m → Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
          if ∃ i, normalizedVolume L β (q i) < j ^ γ then 1 else 0
        let bound (d : ℕ) := ENNReal.ofReal (C * j ^ (γ / (if d = 2 then 16 else 32)))
        (∀ a : Fin r → ℕ, let d := ∑ jp, a jp
          (d = 2 ∨ d = 3) → (∃ jp k, jp ≠ k ∧ 0 < a jp ∧ 0 < a k) →
            cycle a small ≤ bound d) ∧
        (∀ a : Fin (n + 1) → ℕ, let d := ∑ jp, a jp
          (d = 2 ∨ d = 3) → 0 < a 0 → 0 < a (Fin.last n) →
          rawPath a < ⊤ ∧ path n a small ≤ bound d) := by
  intro M
  set M₂ := max M 2 with hM₂
  have hM₂2 : 2 ≤ M₂ := le_max_right _ _
  have hM₂0 : 0 < M₂ := by linarith only [hM₂2]
  obtain ⟨Jw, hJw, Kw, hKw, Cw, hCw, jw, hjw, Hw⟩ :=
    h_scale_window_comparisons_on_history 0 le_rfl K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv M
  have hq0 : (0 : ℝ) < ((2 * (r - 3) + 0 + 1 : ℕ) : ℝ) := by positivity
  have hq1 : (0 : ℝ) < ((2 * (r - 3) + 1 + 1 : ℕ) : ℝ) := by positivity
  have hν0 : 0 < (((0 : ℕ) : ℝ) + 1) * γ / 32 / ((2 * (r - 3) + 0 + 1 : ℕ) : ℝ) := by
    positivity
  have hν1 : 0 < (((1 : ℕ) : ℝ) + 1) * γ / 32 / ((2 * (r - 3) + 1 + 1 : ℕ) : ℝ) := by
    positivity
  obtain ⟨Cq0, -, H0⟩ := h_joining_pair_moments_and_power_tails_on_history_v2 _ hq0.le
    K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv M
  obtain ⟨J0, -, K0, hK0, Ct0, hCt0, j0, hj0, T0⟩ :=
    H0 1 ((((0 : ℕ) : ℝ) + 1) * γ / 32 / ((2 * (r - 3) + 0 + 1 : ℕ) : ℝ) / 2) 1 0 one_pos
      (by positivity) zero_le_one le_rfl 1
  obtain ⟨Cq1, -, H1⟩ := h_joining_pair_moments_and_power_tails_on_history_v2 _ hq1.le
    K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv M
  obtain ⟨J1, -, K1, hK1, Ct1, hCt1, j1, hj1, T1⟩ :=
    H1 1 ((((1 : ℕ) : ℝ) + 1) * γ / 32 / ((2 * (r - 3) + 1 + 1 : ℕ) : ℝ) / 2) 1 0 one_pos
      (by positivity) zero_le_one le_rfl 1
  obtain ⟨CqL, hCqL, HL⟩ := h_joining_pair_moments_and_power_tails_on_history_v2
    (((6 * (r - 2) + 6 : ℕ) : ℝ)) (by positivity) K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv M
  obtain ⟨JL, -, KL, hKL, _, _, jL, hjL, TL⟩ := HL 1 1 0 0 one_pos one_pos le_rfl le_rfl 0
  obtain ⟨Cz, -, HZ⟩ := h_joining_pair_moments_and_power_tails_on_history_v2 0 le_rfl
    K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv M
  obtain ⟨JZ, -, KZ, hKZ, _, _, jZ, hjZ, TZ⟩ := HZ 1 1 0 0 one_pos one_pos le_rfl le_rfl 0
  obtain ⟨CL, hCL, HLm⟩ := Auxiliary2709.long_mass r (Cz := Cz) hγ hγ₁ hM₂0 hc₀ hCqL
  obtain ⟨KP, F, hF, HP⟩ := Auxiliary2709.path_mass n hn hγ hγ₁ hM₂2 hc₀ Cmom
  set κ : ℝ := max 1 (Cw / 6) with hκdef
  have hκ : 1 ≤ κ := le_max_left _ _
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ
  have hκw : Cw ≤ 6 * κ := by have h := le_max_right 1 (Cw / 6); linarith only [h]
  set S0 : ℝ := 8 * ((r : ℝ) - 1) * (1 + 1) ^ (r - 2) * (6 + 2 * Ct0) with hS0
  set S1 : ℝ := 8 * ((r : ℝ) - 1) * (1 + 1) ^ (r - 2) * (6 + 2 * Ct1) with hS1
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have h : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith only [h]
  have hS0p : 0 < S0 := by positivity
  have hS1p : 0 < S1 := by positivity
  set A : ℝ := κ / c₀ * κ * (S0 + S1) with hAdef
  set B : ℝ := κ / c₀ * κ * CL with hBdef
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  refine ⟨max (max (max Jw J0) (max J1 JL)) (max JZ KP),
    le_trans hJw (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    max (max Kw K0) (max (max K1 KL) KZ),
    lt_of_lt_of_le hKw (le_trans (le_max_left _ _) (le_max_left _ _)),
    2 * (A + B) + F * κ, by positivity,
    min (min (min jw j0) (min j1 jL)) (min jZ (1 / (16 * κ ^ 2))), ⟨?_, ?_⟩, ?_⟩
  · refine lt_min (lt_min (lt_min hjw.1 hj0.1) (lt_min hj1.1 hjL.1)) (lt_min hjZ.1 ?_)
    positivity
  · exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _)
      (lt_of_le_of_lt (min_le_left _ _) hjw.2))
  intro L hL a b j hab hj hjj hbj Site S hblock hsmall βa hSa hta β hSβ hK
  -- the parameters of the inputs
  have hjw' : j < jw := lt_of_lt_of_le hjj
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hj0' : j < j0 := lt_of_lt_of_le hjj
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hj1' : j < j1 := lt_of_lt_of_le hjj
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hjL' : j < jL := lt_of_lt_of_le hjj
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hjZ' : j < jZ := lt_of_lt_of_le hjj ((min_le_right _ _).trans (min_le_left _ _))
  have hjκ : j ≤ 1 / (16 * κ ^ 2) := hjj.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hj1 : j < 1 := lt_trans hjw' hjw.2
  have hlog : 0 ≤ Real.log (1 / j) := Real.log_nonneg (by rw [le_div_iff₀ hj]; linarith only [hj1])
  have hKx : ∀ K' : ℝ, K' ≤ max (max Kw K0) (max (max K1 KL) KZ) →
      a + K' * Real.log (1 / j) ≤ flowTime L β := fun K' hK' =>
    le_trans (by gcongr) hK
  have hJw' : Jw ≤ max (max (max Jw J0) (max J1 JL)) (max JZ KP) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hJ0' : J0 ≤ max (max (max Jw J0) (max J1 JL)) (max JZ KP) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hJ1' : J1 ≤ max (max (max Jw J0) (max J1 JL)) (max JZ KP) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hJL' : JL ≤ max (max (max Jw J0) (max J1 JL)) (max JZ KP) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hJZ' : JZ ≤ max (max (max Jw J0) (max J1 JL)) (max JZ KP) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hKP' : KP ≤ max (max (max Jw J0) (max J1 JL)) (max JZ KP) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  -- the window comparisons supply the loss bound
  have hW := Hw L hL a b j hab hj hjw' hbj (by
      intro β' hS'
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
        h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := hblock β' hS'
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
        fun k hk1 hk2 => h16 k hk1 (hk2.trans hJw'), h17, h18, h19, h20, h21, h22, h23, h24,
        fun q hq1 hq2 => h25 q hq1 (hq2.trans hJw'), h26, h27⟩)
    hsmall βa hSa hta β hSβ (hKx Kw (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hloss := hW.2.2.1
  -- the pair tails, with the block passed in their order
  have T0' := T0 L hL a b j hab hj hj0' hbj (by
      intro β' hS'
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
        h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := hblock β' hS'
      exact ⟨h3, h7, h9, h12, h13, fun k hk1 hk2 => ⟨(h16 k hk1 (hk2.trans hJ0')).1,
          (h16 k hk1 (hk2.trans hJ0')).2.1⟩, fun q hq1 hq2 => h25 q hq1 (hq2.trans hJ0'),
        h1, h2, h4, h5, h6, h8, h10, h11, h14, h15, fun k hk1 hk2 => h16 k hk1 (hk2.trans hJ0'),
        h17, h18, h19, h20, h21, h22, h23, h24, h26, h27⟩)
    hsmall β hSβ (hKx K0 (le_trans (le_max_right _ _) (le_max_left _ _)))
  have T1' := T1 L hL a b j hab hj hj1' hbj (by
      intro β' hS'
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
        h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := hblock β' hS'
      exact ⟨h3, h7, h9, h12, h13, fun k hk1 hk2 => ⟨(h16 k hk1 (hk2.trans hJ1')).1,
          (h16 k hk1 (hk2.trans hJ1')).2.1⟩, fun q hq1 hq2 => h25 q hq1 (hq2.trans hJ1'),
        h1, h2, h4, h5, h6, h8, h10, h11, h14, h15, fun k hk1 hk2 => h16 k hk1 (hk2.trans hJ1'),
        h17, h18, h19, h20, h21, h22, h23, h24, h26, h27⟩)
    hsmall β hSβ (hKx K1 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_right _ _)))
  have TL' := TL L hL a b j hab hj hjL' hbj (by
      intro β' hS'
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
        h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := hblock β' hS'
      exact ⟨h3, h7, h9, h12, h13, fun k hk1 hk2 => ⟨(h16 k hk1 (hk2.trans hJL')).1,
          (h16 k hk1 (hk2.trans hJL')).2.1⟩, fun q hq1 hq2 => h25 q hq1 (hq2.trans hJL'),
        h1, h2, h4, h5, h6, h8, h10, h11, h14, h15, fun k hk1 hk2 => h16 k hk1 (hk2.trans hJL'),
        h17, h18, h19, h20, h21, h22, h23, h24, h26, h27⟩)
    hsmall β hSβ (hKx KL (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_right _ _)))
  have TZ' := TZ L hL a b j hab hj hjZ' hbj (by
      intro β' hS'
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
        h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := hblock β' hS'
      exact ⟨h3, h7, h9, h12, h13, fun k hk1 hk2 => ⟨(h16 k hk1 (hk2.trans hJZ')).1,
          (h16 k hk1 (hk2.trans hJZ')).2.1⟩, fun q hq1 hq2 => h25 q hq1 (hq2.trans hJZ'),
        h1, h2, h4, h5, h6, h8, h10, h11, h14, h15, fun k hk1 hk2 => h16 k hk1 (hk2.trans hJZ'),
        h17, h18, h19, h20, h21, h22, h23, h24, h26, h27⟩)
    hsmall β hSβ (hKx KZ (le_trans (le_max_right _ _) (le_max_right _ _)))
  -- the block at β
  obtain ⟨hl1, -, hGc, -, -, -, hBM, -, -, hP, -, hβh, -, -, h15, h16, -⟩ := hblock β hSβ
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := hSβ.1
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβpos : (0 : ℝ) < β := by linarith only [hβh]
  have hb' : 0 < β := NNReal.coe_pos.mp hβpos
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hG : 0 < flowG L β := lt_of_lt_of_le hc₀ hGc
  have hfl : 0 < flowLambda L β := lt_of_lt_of_le (mul_pos hc₀ hj) hl1
  have hBM₂ : flowB L β ≤ M₂ := hBM.trans (le_max_left _ _)
  have hJpos : 0 < entryJ L := entryJ_pos hL
  have ha : 0 < entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1) := by
    have h1 : 0 < (β : ℝ) * entryJ L := mul_pos hβpos hJpos
    have h2 := Real.add_one_lt_exp h1.ne'
    exact div_pos hJpos (by linarith only [h1, h2])
  have hN : 0 < Auxiliary1028.nChi L β := div_pos (mul_pos hG hχ) ha
  -- the scale κ j
  have hκj : 0 < κ * j := mul_pos hκ0 hj
  have hκ2 : κ ^ 2 * j ≤ 1 / 16 := by
    have h := mul_le_mul_of_nonneg_left hjκ (by positivity : (0 : ℝ) ≤ κ ^ 2)
    rwa [show κ ^ 2 * (1 / (16 * κ ^ 2)) = 1 / 16 by field_simp] at h
  have hκjs : κ * j ≤ (16 * 1)⁻¹ := by
    have : κ * j ≤ κ ^ 2 * j := by
      have h : κ ≤ κ ^ 2 := le_self_pow₀ hκ (by norm_num)
      exact mul_le_mul_of_nonneg_right h hj.le
    norm_num
    linarith only [this, hκ2]
  have hκj1 : κ * j ≤ 1 := by
    have h : (16 * 1 : ℝ)⁻¹ ≤ 1 := by norm_num
    linarith only [h, hκjs]
  have hjκj : j ≤ κ * j := le_mul_of_one_le_left hj.le hκ
  have hjc : (clockScale L β)⁻¹ ≤ j ^ (20 : ℕ) := by
    have h0 : 0 ≤ ((entryJ L)⁻¹ * flowG L β * chiReal L β)⁻¹ := by positivity
    linarith only [h0, h15]
  have hj20 : j ^ (20 : ℕ) ≤ j ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj1.le (by norm_num)
  have hinvS : (flowG L β * chiReal L β /
      (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)))⁻¹ ≤ (κ * j) ^ (γ / 8) := by
    refine hjc.trans ?_
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_ge (z := γ / 8) hj hj1.le
      (by push_cast; linarith only [hγ₁])).trans ?_
    exact Real.rpow_le_rpow hj.le hjκj (by positivity)
  have hinv2 : (flowG L β * chiReal L β /
      (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)))⁻¹ ≤ 1 * (κ * j) ^ (2 : ℝ) := by
    rw [one_mul]
    exact hjc.trans (hj20.trans (Real.rpow_le_rpow hj.le hjκj (by norm_num)))
  have hloss6 : (lossP L β).toReal / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ 6 * (κ * j) := by
    refine hloss.trans ?_
    have h := mul_le_mul_of_nonneg_right hκw hj.le
    linarith only [h]
  have hjγ : 0 < j ^ γ := Real.rpow_pos_of_pos hj _
  have hjγl : j ^ γ ≤ (κ * j) ^ γ := Real.rpow_le_rpow hj.le hjκj hγ.le
  have hthr : ∀ ν : ℝ, 0 < ν → j ^ (-(ν / 2)) ≤ (κ * j) ^ (-ν) := by
    intro ν hν
    have h2 : (κ * j) ^ (-ν) = ((κ * j) ^ (2 : ℝ)) ^ (-(ν / 2)) := by
      rw [← Real.rpow_mul hκj.le]
      congr 1
      ring
    rw [h2]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith only [hν])
    rw [Real.rpow_two]
    calc (κ * j) ^ 2 = (κ ^ 2 * j) * j := by ring
      _ ≤ 1 * j := by gcongr; linarith only [hκ2]
      _ = j := one_mul j
  -- short pieces
  have hs0 := Auxiliary2709.short_mass (b := j ^ γ) hL hβc hβh hr hγ hκj hκj1 hCt0 hG hinvS hP hloss6 0
    (fun μ hμ => by
      refine le_trans (lintegral_mono_set ?_) ((T0'.2.2.2 hq0 μ hμ.1 hμ.2).trans ?_)
      · intro p hp
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hthr _ hν0)) hp
      · refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_one, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left hjκj hCt0.le)
  have hs1 := Auxiliary2709.short_mass (b := j ^ γ) hL hβc hβh hr hγ hκj hκj1 hCt1 hG hinvS hP hloss6 1
    (fun μ hμ => by
      refine le_trans (lintegral_mono_set ?_) ((T1'.2.2.2 hq1 μ hμ.1 hμ.2).trans ?_)
      · intro p hp
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hthr _ hν1)) hp
      · refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_one, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left hjκj hCt1.le)
  let m := 4 * ⌊Auxiliary1028.nChi L β * (κ * j) ^ (γ / 8)⌋₊ + 8
  have hA0 : Auxiliary1028.mass L β (r - 2) (j ^ γ) (· < m) 0 ≤ ENNReal.ofReal (A * j ^ (γ / 16)) := by
    unfold Auxiliary1028.mass
    refine (Auxiliary2709.rescale hfl hκj (pow_pos hN _) hs0).trans
      ((Auxiliary2709.scale_bound hκ hj hj1.le hc₀ hl1 hS0p.le (e' := γ / 16) ?_ ?_).trans ?_)
    · push_cast; linarith only [hγ]
    · push_cast; linarith only [hγ, hγ₁]
    · refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ j ^ (γ / 16) := (Real.rpow_pos_of_pos hj _).le
      rw [hAdef]
      gcongr
      linarith only [hS0p, hS1p]
  have hA1 : Auxiliary1028.mass L β (r - 2) (j ^ γ) (· < m) 1 ≤ ENNReal.ofReal (A * j ^ (γ / 32)) := by
    unfold Auxiliary1028.mass
    refine (Auxiliary2709.rescale hfl hκj (pow_pos hN _) hs1).trans
      ((Auxiliary2709.scale_bound hκ hj hj1.le hc₀ hl1 hS1p.le (e' := γ / 32) ?_ ?_).trans ?_)
    · push_cast; linarith only [hγ]
    · push_cast; linarith only [hγ, hγ₁]
    · refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ j ^ (γ / 32) := (Real.rpow_pos_of_pos hj _).le
      rw [hAdef]
      gcongr
      linarith only [hS0p, hS1p]
  -- long stretches
  have hlong : ∀ k : ℕ, k ≤ 1 →
      Auxiliary1028.mass L β (r - 2) (j ^ γ) (m ≤ ·) k ≤ ENNReal.ofReal (B * j ^ (1 : ℝ)) := by
    intro k hk
    have h := HLm L β (κ * j) (j ^ γ) hL hβc hβh hκj hκj1 hκjs hjγ hjγl hGc hBM₂ hinv2
      (fun U u m' R hm hR => pivotal_short_stretch_bound L hL β hb' U u m' R hm hR)
      TL'.1 TL'.2.1 TL'.2.2.1 TZ'.2.1 k hk
    unfold Auxiliary1028.mass
    exact (Auxiliary2709.rescale hfl hκj (pow_pos hN _) h).trans
      (Auxiliary2709.scale_bound hκ hj hj1.le hc₀ hl1 hCL.le le_rfl le_rfl)
  -- endpoint-marked paths
  obtain ⟨hf, hf', he, he'⟩ := HP L β (κ * j) (j ^ γ) hL hβc hβh hκj hκj1 hκjs hjγ hjγl hGc
    hBM₂ hinv2 (fun i hi1 hi2 => (h16 i hi1 (hi2.trans hKP')).2.1)
  have hpow : ∀ e : ℝ, 0 ≤ e → e ≤ 1 →
      ENNReal.ofReal (F * (κ * j) ^ e) ≤ ENNReal.ofReal (F * κ * j ^ e) := by
    intro e he0 he1
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow hκ0.le hj.le, mul_assoc]
    have hk : κ ^ e ≤ κ := by simpa using Real.rpow_le_rpow_of_exponent_le hκ he1
    gcongr
  intro cycle path rawPath small bound
  constructor
  · exact Auxiliary2709.cycle_case' (m := m) hL hb' hβc hr hγ hj hj1.le hA hB
      (by linarith only [mul_pos hF hκ0]) hA0 hA1
      (fun k hk => (hlong k hk).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hj hj1.le (by linarith only [hγ₁])) hB.le)))
  · exact Auxiliary1028.path_case (γ := γ) hn hj (show F * κ ≤ 2 * (A + B) + F * κ by linarith only [hA, hB])
      rawPath (fun a => path n a small) hf hf'
      (he.trans (hpow _ (by positivity) (by linarith only [hγ₁])))
      (fun i => (he' i).trans (hpow _ (by positivity) (by linarith only [hγ₁])))

end Z6
