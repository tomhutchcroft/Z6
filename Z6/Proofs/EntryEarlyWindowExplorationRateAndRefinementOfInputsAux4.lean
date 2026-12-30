module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryEarlyWindowExplorationRateAndRefinementOfInputsAux
public import Z6.Proofs.EntryEarlyWindowExplorationRateAndRefinementOfInputsAux2
import Z6.Proofs.EarlierExplorationRateAndRefinementAux
import Z6.Proofs.EarlierExplorationRateAndRefinementAux2
import Z6.Proofs.EarlierExplorationRateAndRefinementAux3

/-!
# Early-window exploration: the plain rate from its pieces

The truncation at the height `h = j^(-B) N ξ^(-6)`: the part above `h` is the high part, the part
below is split into three cases (crude bound with relative discard, absolute discard, general test
bound with the verified hypotheses), and the pieces are recombined.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2622
open Auxiliary1930

theorem conj1e
    (W m q₀ η P A Klook Cb : ℝ)
    (hm : 1 ≤ m) (hη : 0 < η)
    (h_add : ∀ (L : ℕ) (βy β : ℝ≥0) (g₁ g₂ : (Fin 6 → ℤ) → ℝ≥0∞)
        (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ),
        explorationRateNorm L βy β (fun x => g₁ x + g₂ x) C w =
          explorationRateNorm L βy β g₁ C w + explorationRateNorm L βy β g₂ C w)
    (c : ℝ) (hc : 0 < c) (Lf : ℕ)
    (hfacts : ∀ L : ℕ, Lf ≤ L → ∀ β : ℝ≥0, Win Klook L β →
        0 < entryJ L ∧ entryJ L ≤ 1 ∧ 0 < corrLength L β ∧
          c * entryJ L ^ (0.287 : ℝ) ≤ flowG L β)
    (D₀ D₁ B P' A'' : ℝ)
    (hB1 : 0.287 + W ≤ B * (q₀ / 2) / 3 - D₁) (hB2 : 0.287 + W ≤ B - D₀)
    (hA'' : A ≤ A'') (hA2 : 2 * B ≤ A'') (hP' : P' = P + D₀)
    (Cc : ℝ) (hCc : 0 < Cc) (Lc : ℕ)
    (hcr : ∀ L : ℕ, Lc ≤ L → ∀ β : ℝ≥0, Win Klook L β →
        ∀ βy : ℝ≥0, βy ≤ β → ∀ g : (Fin 6 → ℤ) → ℝ≥0∞, (∑' x, g x) < ⊤ →
          eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
              explorationRateNorm L βy β g p.1 p.2) (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (Cc * entryJ L ^ (-D₀)) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal))
    (Ch : ℝ) (hCh : 0 < Ch) (Lh : ℕ)
    (hhi : ∀ L : ℕ, Lh ≤ L → ∀ β : ℝ≥0, Win Klook L β →
        ∀ βy : ℝ≥0, βy ≤ β → ∀ g : (Fin 6 → ℤ) → ℝ≥0∞, (∑' x, g x) < ⊤ →
          eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => explorationRateNorm L βy β
              (fun x => if ENNReal.ofReal (entryJ L ^ (-B) *
                  (scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal)).toReal *
                  corrLength L β ^ (-(6 : ℝ))) < g x then g x else 0) p.1 p.2)
              (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (Ch * entryJ L ^ (B * (q₀ / 2) / 3 - D₁)) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal))
    (ρ : ℝ) (hρ : 0 < ρ) (hρη : 3 * ρ ≤ η)
    (Cg Cρ : ℝ) (hCg : Cg > 0) (hCρ : Cρ > 0) (Lg : ℕ) (n : ℕ)
    (hGT : ∀ L : ℕ, Lg ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β →
          flowTime L β ≤ entryS0 L →
        ∀ βy : ℝ≥0, βy ≤ β → Cb * entryR L ≤ flowTime L βy →
          entryJ L ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
        ∀ (Mg Λ : ℝ), 0 < Mg → 1 ≤ Λ →
          let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
          let U := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
            explorationRate L βy g p.1 p.2
          ((eLpNorm Hg (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ ENNReal.ofReal Mg) ∧
          (∫⁻ p, finLift (fun C =>
              ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
                ∫⁻ ω, testedSum g (clusterOff C ω i) p.2 ^ n
                  ∂percolationMeasure L βy) p.1 ∂rootedLaw L β) ≤
                ENNReal.ofReal (Λ * chiReal L β * Mg ^ n) ∧
          eLpNorm U (ENNReal.ofReal (2 * m)) (rootedLaw L β) ≤
            ENNReal.ofReal (Λ * chiReal L β * Mg) ∧
          ENNReal.ofReal (zetaReal L β) *
            (∑' v : (Fin 6 → ℤ), twoPoint L β v * g v) ≤
            ENNReal.ofReal (Λ * chiReal L β * Mg)) →
          eLpNorm U (ENNReal.ofReal m) (rootedLaw L β) ≤ ENNReal.ofReal
            (Cg * flowG L β * chiReal L βy * Mg * entryJ L ^ (-2 * ρ) +
              Cρ * Λ ^ 2 * chiReal L β * Mg *
                entryJ L ^ (((n : ℝ) - 1) * ρ / (2 * m))))
    (D : ℝ)
    (he : 2 * D + 0.287 + W + ρ ≤ ((n : ℝ) - 1) * ρ / (2 * m))
    (C₅ : ℝ) (hC₅ : 0 < C₅) (L₅ : ℕ)
    (h52 : ∀ L : ℕ, L₅ ≤ L → ∀ β : ℝ≥0, Win Klook L β →
        ∀ βy : ℝ≥0, βy ≤ β →
        ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
              (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
            ENNReal.ofReal (entryJ L ^ (-A'')) →
          ENNReal.ofReal (corrLength L β ^ 6) *
            (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
            ENNReal.ofReal (entryJ L ^ (-A'')) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
          ENNReal.ofReal (entryJ L ^ P') <
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
          let Mg := C₅ * (Real.log (1 / entryJ L)) ^ C₅ * chiReal L β ^ 2 /
            corrLength L β ^ 6 *
            (scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal)).toReal
          let Λ := entryJ L ^ (-D)
          let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
          let U := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
            explorationRate L βy g p.1 p.2
          0 < Mg ∧ 1 ≤ Λ ∧ ((eLpNorm Hg (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤
            ENNReal.ofReal Mg) ∧
          (∫⁻ p, finLift (fun C =>
              ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
                ∫⁻ ω, testedSum g (clusterOff C ω i) p.2 ^ n
                  ∂percolationMeasure L βy) p.1 ∂rootedLaw L β) ≤
                ENNReal.ofReal (Λ * chiReal L β * Mg ^ n) ∧
          eLpNorm U (ENNReal.ofReal (2 * m)) (rootedLaw L β) ≤
            ENNReal.ofReal (Λ * chiReal L β * Mg) ∧
          ENNReal.ofReal (zetaReal L β) *
            (∑' v : (Fin 6 → ℤ), twoPoint L β v * g v) ≤
            ENNReal.ofReal (Λ * chiReal L β * Mg))) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β →
        flowTime L β ≤ entryS0 L →
        ∀ βy : ℝ≥0, βy ≤ β → Cb * entryR L ≤ flowTime L βy →
          entryJ L ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
              (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
            ENNReal.ofReal (entryJ L ^ (-A)) →
          eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
              explorationRateNorm L βy β g p.1 p.2) (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (C * entryJ L ^ (-η) * flowG L β * (chiReal L βy / chiReal L β)) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) +
            ENNReal.ofReal (C * entryJ L ^ P) := by
  obtain ⟨C', hC', hcore⟩ := core_real C₅ ρ η D W (((n : ℝ) - 1) * ρ / (2 * m)) 0.287 c Cg Cρ
    hC₅ hρ hρη hc hCg.le hCρ.le he
  refine ⟨Cc + Cc / c + Ch / c + C', by positivity,
    max (max Lf Lc) (max Lh (max Lg L₅)), ?_⟩
  intro L hL β hβ ht hT βy hy hy2 hχ1 hχ2 g hg
  have hLf : Lf ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLc : Lc ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLh : Lh ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLg : Lg ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hL5 : L₅ ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  obtain ⟨ha0, ha1, hξ, hcG⟩ := hfacts L hLf β ⟨hβ, ht, hT⟩
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  set a := entryJ L with ha
  set ξ := corrLength L β with hξdef
  set χ := chiReal L β with hχdef
  set G := flowG L β with hGdef
  set χy := chiReal L βy with hχydef
  set N := scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) with hN
  have hχy : 0 < χy := lt_of_lt_of_le (by positivity) hχ1
  have hGpos : 0 < G := lt_of_lt_of_le (by positivity) hcG
  have hY : c * a ^ (0.287 + W) ≤ G * (χy / χ) := by
    have hr : a ^ W ≤ χy / χ := by rw [le_div_iff₀ hχ]; exact hχ1
    rw [Real.rpow_add ha0, ← mul_assoc]
    exact mul_le_mul hcG hr (by positivity) hGpos.le
  have hYpos : 0 < G * (χy / χ) := by positivity
  have hnn : 0 ≤ a ^ (-η) * (G * (χy / χ)) := by positivity
  let X : ℝ → ℝ≥0∞ := fun c1 => ENNReal.ofReal (c1 * a ^ (-η) * (G * (χy / χ))) * N
  have hXmono : ∀ c1 c2 : ℝ, c1 ≤ c2 → X c1 ≤ X c2 := fun c1 c2 h =>
    mul_le_mul' (ENNReal.ofReal_le_ofReal (by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right h hnn)) le_rfl
  have hXadd : ∀ c1 c2 : ℝ, 0 ≤ c1 → 0 ≤ c2 → X c1 + X c2 = X (c1 + c2) := fun c1 c2 h1 h2 => by
    show ENNReal.ofReal _ * N + ENNReal.ofReal _ * N = ENNReal.ofReal _ * N
    rw [ofReal_mul_add_mul _ _ (by positivity) (by positivity)]
    congr 2; ring
  by_cases hNtop : N = ⊤
  · have hpos : 0 < (Cc + Cc / c + Ch / c + C') * a ^ (-η) * G * (χy / χ) := by positivity
    rw [hNtop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne', top_add]
    exact le_top
  set h : ℝ := a ^ (-B) * N.toReal * ξ ^ (-(6 : ℝ)) with hh
  let glo : (Fin 6 → ℤ) → ℝ≥0∞ := fun x => if ENNReal.ofReal h < g x then 0 else g x
  let ghi : (Fin 6 → ℤ) → ℝ≥0∞ := fun x => if ENNReal.ofReal h < g x then g x else 0
  have hsum : ∀ x, glo x + ghi x = g x := fun x => by
    by_cases hx : ENNReal.ofReal h < g x <;> simp [glo, ghi, hx]
  have hglo_le : ∀ x, glo x ≤ g x := fun x => by
    by_cases hx : ENNReal.ofReal h < g x <;> simp [glo, hx]
  have hglo_h : ∀ x, glo x ≤ ENNReal.ofReal h := fun x => by
    by_cases hx : ENNReal.ofReal h < g x
    · simp [glo, hx]
    · have hg0 : glo x = g x := ite_eq_right_iff.2 (fun h' => absurd h' hx)
      rw [hg0]; exact not_lt.1 hx
  have hsplit := split_le h_add L β βy m hm g glo ghi hsum
  -- high part
  have hRhi : eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
      explorationRateNorm L βy β ghi p.1 p.2) (ENNReal.ofReal m) (rootedLaw L β) ≤
      ENNReal.ofReal (Ch * a ^ (B * (q₀ / 2) / 3 - D₁)) * N :=
    hhi L hLh β ⟨hβ, ht, hT⟩ βy hy g (tsum_lt_top_of_class hg)
  have hRhi' : eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
      explorationRateNorm L βy β ghi p.1 p.2) (ENNReal.ofReal m) (rootedLaw L β) ≤
      X (Ch / c) := by
    refine hRhi.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have := pow_le_Y a c 0.287 W _ η _ ha0 ha1 hc hη.le hB1 hY
    calc Ch * a ^ (B * (q₀ / 2) / 3 - D₁) ≤ Ch * ((1 / c) * a ^ (-η) * (G * (χy / χ))) :=
          mul_le_mul_of_nonneg_left this hCh.le
      _ = Ch / c * a ^ (-η) * (G * (χy / χ)) := by ring
  -- low part
  have hNlo_le : scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (glo x).toReal) ≤ N := by
    rw [hN]
    unfold scaledNorm
    gcongr
    refine eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable fun x => ?_
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    by_cases hx : ENNReal.ofReal h < g x <;> simp [glo, hx]
  set Nlo := scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (glo x).toReal) with hNlo
  have hglo_class := class_mono hglo_le hg
  have hRc := hcr L hLc β ⟨hβ, ht, hT⟩ βy hy glo (tsum_lt_top_of_class hglo_class)
  have hlo : eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
      explorationRateNorm L βy β glo p.1 p.2) (ENNReal.ofReal m) (rootedLaw L β) ≤
      X (Cc / c + C') + ENNReal.ofReal (Cc * a ^ P) := by
    by_cases h2 : ENNReal.ofReal (a ^ P') < Nlo
    · by_cases h1 : ENNReal.ofReal (a ^ B) * N < Nlo
      · -- general test bound
        have hglo_class' : eLpNorm glo 1 Measure.count + eLpNorm glo 2 Measure.count +
            (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * glo v) ≤
            ENNReal.ofReal (a ^ (-A'')) :=
          hglo_class.trans (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by linarith)))
        have hpair : ENNReal.ofReal (ξ ^ 6) *
            (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * glo v) ≤
            ENNReal.ofReal (a ^ (-A'')) * Nlo := by
          have h1' := pairing_le hβ glo h hglo_h
          have h2' : ENNReal.ofReal (ξ ^ 6) * ENNReal.ofReal h = ENNReal.ofReal (a ^ (-B)) * N := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            have : ξ ^ 6 * h = a ^ (-B) * N.toReal := by
              rw [hh]
              have h6 : ξ ^ 6 * ξ ^ (-(6 : ℝ)) = 1 := by
                rw [Real.rpow_neg hξ.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast]
                field_simp
              calc ξ ^ 6 * (a ^ (-B) * N.toReal * ξ ^ (-(6 : ℝ)))
                  = a ^ (-B) * N.toReal * (ξ ^ 6 * ξ ^ (-(6 : ℝ))) := by ring
                _ = a ^ (-B) * N.toReal := by rw [h6, mul_one]
            rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hNtop]
          calc ENNReal.ofReal (ξ ^ 6) *
                (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * glo v)
              ≤ ENNReal.ofReal (ξ ^ 6) * ENNReal.ofReal h := mul_le_mul' le_rfl h1'
            _ = ENNReal.ofReal (a ^ (-B)) * N := h2'
            _ ≤ ENNReal.ofReal (a ^ (B - A'')) * N :=
                mul_le_mul' (ENNReal.ofReal_le_ofReal
                  (Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by linarith))) le_rfl
            _ = ENNReal.ofReal (a ^ (-A'')) * (ENNReal.ofReal (a ^ B) * N) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ha0]
                congr 3; ring
            _ ≤ ENNReal.ofReal (a ^ (-A'')) * Nlo := mul_le_mul' le_rfl h1.le
        have h52' := h52 L hL5 β ⟨hβ, ht, hT⟩ βy hy glo hglo_class' hpair h2
        dsimp only at h52'
        obtain ⟨hMg0, hΛ, hconds⟩ := h52'
        have hU := hGT L hLg β hβ ht hT βy hy hy2 hχ1 hχ2 glo _ _
          hMg0 hΛ hconds
        have hR := eLpNorm_rateNorm_le hβ βy glo _ _ hU
        rw [← ENNReal.ofReal_mul (by positivity)] at hR
        refine hR.trans ?_
        have hS0 : Nlo.toReal ≤ N.toReal := ENNReal.toReal_mono hNtop hNlo_le
        have hreal := hcore a ξ χ χy G 1 N.toReal Nlo.toReal
          (C₅ * (Real.log (1 / a)) ^ C₅ * χ ^ 2 / ξ ^ 6 * Nlo.toReal) ha0 ha1 hξ hχ hcG hχ1 zero_le_one
          ENNReal.toReal_nonneg hS0 (by ring)
        calc ENNReal.ofReal _ ≤ ENNReal.ofReal (C' * a ^ (-η) * G * (χy / χ) * 1 * N.toReal) :=
              ENNReal.ofReal_le_ofReal hreal
          _ = X C' := by
              show _ = ENNReal.ofReal (C' * a ^ (-η) * (G * (χy / χ))) * N
              conv_rhs => rw [← ENNReal.ofReal_toReal hNtop]
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
          _ ≤ X (Cc / c + C') := hXmono _ _ (le_add_of_nonneg_left (by positivity))
          _ ≤ _ := le_self_add
      · -- relative discard
        replace h1 := not_lt.1 h1
        refine le_trans ?_ le_self_add
        calc _ ≤ ENNReal.ofReal (Cc * a ^ (-D₀)) * Nlo := hRc
          _ ≤ ENNReal.ofReal (Cc * a ^ (-D₀)) * (ENNReal.ofReal (a ^ B) * N) :=
              mul_le_mul' le_rfl h1
          _ = ENNReal.ofReal (Cc * a ^ (B - D₀)) * N := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
                ← Real.rpow_add ha0]
              congr 3; ring
          _ ≤ X (Cc / c) := by
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
              have := pow_le_Y a c 0.287 W _ η _ ha0 ha1 hc hη.le hB2 hY
              calc Cc * a ^ (B - D₀) ≤ Cc * ((1 / c) * a ^ (-η) * (G * (χy / χ))) :=
                    mul_le_mul_of_nonneg_left this hCc.le
                _ = Cc / c * a ^ (-η) * (G * (χy / χ)) := by ring
          _ ≤ X (Cc / c + C') := hXmono _ _ (by linarith)
    · -- absolute discard
      replace h2 := not_lt.1 h2
      refine le_trans ?_ le_add_self
      calc _ ≤ ENNReal.ofReal (Cc * a ^ (-D₀)) * Nlo := hRc
        _ ≤ ENNReal.ofReal (Cc * a ^ (-D₀)) * ENNReal.ofReal (a ^ P') := mul_le_mul' le_rfl h2
        _ = ENNReal.ofReal (Cc * a ^ P) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add ha0]
            congr 3; rw [hP']; ring
  have hfin : X (Cc / c + C') + ENNReal.ofReal (Cc * a ^ P) + X (Ch / c) ≤
      X (Cc + Cc / c + Ch / c + C') + ENNReal.ofReal ((Cc + Cc / c + Ch / c + C') * a ^ P) := by
    have e1 : X (Cc / c + C') + ENNReal.ofReal (Cc * a ^ P) + X (Ch / c) =
        X (Cc / c + C') + X (Ch / c) + ENNReal.ofReal (Cc * a ^ P) := by ring
    rw [e1, hXadd _ _ (by positivity) (by positivity)]
    refine add_le_add (hXmono _ _ (by linarith)) (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ Cc / c + Ch / c + C' by positivity])
      (Real.rpow_nonneg ha0.le _)
  have hXeq : X (Cc + Cc / c + Ch / c + C') =
      ENNReal.ofReal ((Cc + Cc / c + Ch / c + C') * a ^ (-η) * G * (χy / χ)) * N := by
    show ENNReal.ofReal _ * N = _
    congr 2; ring
  rw [← hXeq]
  exact hsplit.trans ((add_le_add hlo hRhi').trans hfin)

end Auxiliary2622
end Z6
