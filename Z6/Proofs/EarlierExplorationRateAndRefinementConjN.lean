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
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.Proofs.EarlierExplorationRateAndRefinementAux
public import Z6.Proofs.EarlierExplorationRateAndRefinementAux3
public import Z6.Proofs.EarlierExplorationRateAndRefinementAux2

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2454
open Auxiliary1930

theorem conj1_n
    (W m q₀ η P A δ M c₀ : ℝ) (K K' : ℕ → ℝ) (Std : ℕ → ℝ → Prop)
    (hm : 1 ≤ m) (hη : 0 < η)
    (hStd : ∀ L T, Std L T → EntryHistory L δ M c₀ K K' T)
    (h_add : ∀ (L : ℕ) (βy β : ℝ≥0) (g₁ g₂ : (Fin 6 → ℤ) → ℝ≥0∞)
        (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ),
        explorationRateNorm L βy β (fun x => g₁ x + g₂ x) C w =
          explorationRateNorm L βy β g₁ C w + explorationRateNorm L βy β g₂ C w)
    (c : ℝ) (hc : 0 < c) (Lf : ℕ)
    (hfacts : ∀ L : ℕ, Lf ≤ L → ∀ T : ℝ, Std L T → ∀ β : ℝ≥0,
        (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        0 < flowLambda L β ∧ flowLambda L β ≤ 1 ∧ 0 < corrLength L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β)
    (D₀ D₁ B P' A'' : ℝ)
    (hB1 : 0.287 + W ≤ B * (q₀ / 2) / 3 - D₁) (hB2 : 0.287 + W ≤ B - D₀)
    (hA'' : A ≤ A'') (hA2 : 2 * B ≤ A'') (hP' : P' = P + D₀)
    (Cc : ℝ) (hCc : 0 < Cc) (Lc : ℕ)
    (hcr : ∀ L : ℕ, Lc ≤ L → ∀ T : ℝ, Std L T → ∀ β : ℝ≥0,
        (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
              (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
            ENNReal.ofReal (flowLambda L β ^ (-A)) →
          eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
              explorationRateNorm L βy β g p.1 p.2) (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (Cc * flowLambda L β ^ (-D₀)) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal))
    (Ch : ℝ) (hCh : 0 < Ch) (Lh : ℕ)
    (hhi : ∀ L : ℕ, Lh ≤ L → ∀ T : ℝ, Std L T → ∀ β : ℝ≥0,
        (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
              (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
            ENNReal.ofReal (flowLambda L β ^ (-A)) →
          eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => explorationRateNorm L βy β
              (fun x => if ENNReal.ofReal (flowLambda L β ^ (-B) *
                  (scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal)).toReal *
                  corrLength L β ^ (-(6 : ℝ))) < g x then g x else 0) p.1 p.2)
              (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (Ch * flowLambda L β ^ (B * (q₀ / 2) / 3 - D₁)) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal))
    (ρ : ℝ) (hρ : 0 < ρ) (hρη : 3 * ρ ≤ η)
    (n : ℕ) (hn : m ≤ (n : ℝ))
    (Cg Cρ : ℝ) (hCg : Cg > 0) (hCρ : Cρ > 0) (Lg : ℕ)
    (hGT : ∀ L : ℕ, Lg ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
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
            (Cg * flowG L β * chiReal L βy * Mg * flowLambda L β ^ (-2 * ρ) +
              Cρ * Λ ^ 2 * chiReal L β * Mg *
                flowLambda L β ^ (((n : ℝ) - 1) * ρ / (2 * m))))
    (D : ℝ)
    (he : 2 * D + 0.287 + W + ρ ≤ ((n : ℝ) - 1) * ρ / (2 * m))
    (C₅ : ℝ) (hC₅ : 0 < C₅) (L₅ : ℕ)
    (h52 : ∀ L : ℕ, L₅ ≤ L → ∀ T : ℝ, Std L T → ∀ β : ℝ≥0,
        (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
              (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
            ENNReal.ofReal (flowLambda L β ^ (-A'')) →
          ENNReal.ofReal (corrLength L β ^ 6) *
            (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
            ENNReal.ofReal (flowLambda L β ^ (-A'')) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
          ENNReal.ofReal (flowLambda L β ^ P') <
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
          let Mg := C₅ * (Real.log (1 / flowLambda L β)) ^ C₅ * chiReal L β ^ 2 /
            corrLength L β ^ 6 *
            (scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal)).toReal
          let Λ := flowLambda L β ^ (-D)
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
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, Std L T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
              (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
            ENNReal.ofReal (flowLambda L β ^ (-A)) →
          eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
              explorationRateNorm L βy β g p.1 p.2) (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (C * flowLambda L β ^ (-η) * flowG L β * (chiReal L βy / chiReal L β)) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) +
            ENNReal.ofReal (C * flowLambda L β ^ P) := by
  have _hn := hn
  obtain ⟨C', hC', hcore⟩ := core_real C₅ ρ η D W (((n : ℝ) - 1) * ρ / (2 * m)) 0.287 c Cg Cρ
    hC₅ hρ hρη hc hCg.le hCρ.le he
  refine ⟨Cc + Cc / c + Ch / c + C', by positivity,
    max (max Lf Lc) (max Lh (max Lg L₅)), ?_⟩
  intro L hL T hstd β hβ ht hT βy hy hy2 hχ1 hχ2 g hg
  have hLf : Lf ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLc : Lc ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLh : Lh ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLg : Lg ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hL5 : L₅ ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  obtain ⟨ha0, ha1, hξ, hcG⟩ := hfacts L hLf T hstd β hβ ht hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  set a := flowLambda L β with ha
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
    hhi L hLh T hstd β hβ ht hT βy hy hy2 hχ1 hχ2 g hg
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
  have hRc := hcr L hLc T hstd β hβ ht hT βy hy hy2 hχ1 hχ2 glo hglo_class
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
        have h52' := h52 L hL5 T hstd β hβ ht hT βy hy hy2 hχ1 hχ2 glo hglo_class' hpair h2
        dsimp only at h52'
        obtain ⟨hMg0, hΛ, hconds⟩ := h52'
        have hU := hGT L hLg T (hStd _ _ hstd) β hβ ht hT βy hy hy2 hχ1 hχ2 glo _ _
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

theorem conj2_n
    (W m q₀ η P A δ M c₀ : ℝ) (K K' : ℕ → ℝ) (Std : ℕ → ℝ → Prop) (ε Cₑ : ℝ)
    (hq₀ : 3 < q₀)
    (hStd : ∀ L T, Std L T → EntryHistory L δ M c₀ K K' T)
    (c : ℝ) (hc : 0 < c) (CN : ℝ) (hCN : 0 < CN) (κ : ℝ) (hκ1 : κ ≤ 1)
    (hκ : CN * (2 / c) ^ (6 / (q₀ / 2)) ≤ κ⁻¹) (Lf : ℕ)
    (hfacts : ∀ L : ℕ, Lf ≤ L → ∀ T : ℝ, Std L T → ∀ β : ℝ≥0,
        (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        0 < flowLambda L β ∧ flowLambda L β ≤ κ ∧ 0 < corrLength L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          c ^ 2 / 4 * (flowLambda L β ^ (0.287 : ℝ)) ^ 2 ≤ flowV L β)
    (hnik : ∀ ξ R : ℝ, 0 < ξ → 1 ≤ R → ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
        eLpNorm g 1 Measure.count < ⊤ →
        (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * ξ →
          (∑' x : Fin 6 → ℤ, ((g x).toReal : ℂ) • mFourier x θ) = 0) →
        ENNReal.ofReal (ξ ^ 6) * eLpNorm g ⊤ Measure.count ≤
          ENNReal.ofReal (CN * R ^ (6 / (q₀ / 2))) *
            (ENNReal.ofReal (ξ ^ (6 * (1 - (q₀ / 2)⁻¹))) *
              eLpNorm g (ENNReal.ofReal (q₀ / 2)) Measure.count))
    (D₀ P' Aref : ℝ) (hAref : A ≤ Aref) (hAref1 : 1 + 0.287 * (6 / (q₀ / 2)) ≤ Aref)
    (hP' : P' = P + D₀)
    (Cc : ℝ) (hCc : 0 < Cc) (Lc : ℕ)
    (hcr : ∀ L : ℕ, Lc ≤ L → ∀ T : ℝ, Std L T → ∀ β : ℝ≥0,
        (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
              (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
            ENNReal.ofReal (flowLambda L β ^ (-A)) →
          eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
              explorationRateNorm L βy β g p.1 p.2) (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (Cc * flowLambda L β ^ (-D₀)) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal))
    (ρ : ℝ) (hρ : 0 < ρ) (hρη : 3 * ρ ≤ η)
    (n : ℕ) (hn : m ≤ (n : ℝ))
    (Cg Cρ : ℝ) (hCg : Cg > 0) (hCρ : Cρ > 0) (Lg : ℕ)
    (hGT : ∀ L : ℕ, Lg ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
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
            (Cg * flowG L β * chiReal L βy * Mg * flowLambda L β ^ (-2 * ρ) +
              Cρ * Λ ^ 2 * chiReal L β * Mg *
                flowLambda L β ^ (((n : ℝ) - 1) * ρ / (2 * m))))
    (D : ℝ)
    (he : 2 * D + 0.287 + W + ρ ≤ ((n : ℝ) - 1) * ρ / (2 * m))
    (C₅ : ℝ) (hC₅ : 0 < C₅) (L₅ : ℕ)
    (h59 : ∀ L : ℕ, L₅ ≤ L → ∀ T : ℝ, Std L T → ∀ β : ℝ≥0,
        (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ R : ℝ, 1 ≤ R →
        (∀ b : ℝ≥0, βy ≤ b → b ≤ β → flowV L b * R ^ 2 ≤ 1 ∧
          (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L b ≤ (n : ℝ) * R →
            phi L b θ ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-2 + ε) ∧
            (markedKernelHat L b θ).re ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-4 + 2 * ε))) →
        ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
              (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
            ENNReal.ofReal (flowLambda L β ^ (-Aref)) →
          (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * corrLength L β →
            (∑' x : Fin 6 → ℤ, ((g x).toReal : ℂ) • mFourier x θ) = 0) →
          ENNReal.ofReal (corrLength L β ^ 6) *
            (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
            ENNReal.ofReal (flowLambda L β ^ (-Aref)) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
          ENNReal.ofReal (flowLambda L β ^ P') <
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
          let Mg := C₅ * (Real.log (1 / flowLambda L β)) ^ C₅ *
            Real.sqrt (flowV L β * R ^ 2) * chiReal L β ^ 2 / corrLength L β ^ 6 *
            (scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal)).toReal
          let Λ := flowLambda L β ^ (-D)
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
    ∃ Cr > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, Std L T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ R : ℝ, 1 ≤ R →
        (∀ b : ℝ≥0, βy ≤ b → b ≤ β → flowV L b * R ^ 2 ≤ 1 ∧
          (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L b ≤ (n : ℝ) * R →
            phi L b θ ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-2 + ε) ∧
            (markedKernelHat L b θ).re ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-4 + 2 * ε))) →
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
              (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
            ENNReal.ofReal (flowLambda L β ^ (-A)) →
          (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * corrLength L β →
            (∑' x : Fin 6 → ℤ, ((g x).toReal : ℂ) • mFourier x θ) = 0) →
          let rate := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
            explorationRateNorm L βy β g p.1 p.2
          eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (Cr * flowLambda L β ^ (-η) * flowG L β * (chiReal L βy / chiReal L β) *
              Real.sqrt (flowV L β * R ^ 2)) *
                scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) +
            ENNReal.ofReal (Cr * flowLambda L β ^ P) := by
  have _hn := hn
  obtain ⟨C', hC', hcore⟩ := core_real C₅ ρ η D W (((n : ℝ) - 1) * ρ / (2 * m)) 0.287 c Cg Cρ
    hC₅ hρ hρη hc hCg.le hCρ.le he
  refine ⟨Cc + C', by positivity, max (max Lf Lc) (max Lg L₅), ?_⟩
  intro L hL T hstd β hβ ht hT βy hy hy2 hχ1 hχ2 R hR hwin g hg hfour rate
  have hLf : Lf ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLc : Lc ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLg : Lg ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL5 : L₅ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨ha0, haκ, hξ, hcG, hVlow⟩ := hfacts L hLf T hstd β hβ ht hT
  have ha1 : flowLambda L β ≤ 1 := haκ.trans hκ1
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hVR : flowV L β * R ^ 2 ≤ 1 := (hwin β hy le_rfl).1
  set a := flowLambda L β with ha
  set ξ := corrLength L β with hξdef
  set χ := chiReal L β with hχdef
  set G := flowG L β with hGdef
  set χy := chiReal L βy with hχydef
  set N := scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) with hN
  have hχy : 0 < χy := lt_of_lt_of_le (by positivity) hχ1
  have hGpos : 0 < G := lt_of_lt_of_le (by positivity) hcG
  have hnn : 0 ≤ Real.sqrt (flowV L β * R ^ 2) := Real.sqrt_nonneg _
  have hVpos : 0 < flowV L β :=
    lt_of_lt_of_le (by positivity) hVlow
  have hsq : 0 < Real.sqrt (flowV L β * R ^ 2) :=
    Real.sqrt_pos.2 (mul_pos hVpos (by positivity))
  by_cases hNtop : N = ⊤
  · have hpos : 0 < (Cc + C') * a ^ (-η) * G * (χy / χ) * Real.sqrt (flowV L β * R ^ 2) := by
      positivity
    refine le_trans ?_ le_self_add
    rw [hNtop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
    exact le_top
  -- the radius is at most (2/c) λ^(-0.287)
  have hRle : R ≤ (2 / c) * a ^ (-(0.287 : ℝ)) := by
    have hu : 0 < c / 2 * a ^ (0.287 : ℝ) := by positivity
    have h1 : (c / 2 * a ^ (0.287 : ℝ)) ^ 2 * R ^ 2 ≤ 1 := by
      calc (c / 2 * a ^ (0.287 : ℝ)) ^ 2 * R ^ 2
          = (c ^ 2 / 4 * (a ^ (0.287 : ℝ)) ^ 2) * R ^ 2 := by ring
        _ ≤ flowV L β * R ^ 2 := mul_le_mul_of_nonneg_right hVlow (sq_nonneg R)
        _ ≤ 1 := hVR
    have h2 : (c / 2 * a ^ (0.287 : ℝ)) * R ≤ 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_pos hu (by linarith : (0 : ℝ) < R)]
    have h3 : R ≤ 1 / (c / 2 * a ^ (0.287 : ℝ)) := by
      rw [le_div_iff₀ hu]; linarith
    refine h3.trans (le_of_eq ?_)
    rw [Real.rpow_neg ha0.le]
    field_simp
  set expo : ℝ := 6 / (q₀ / 2) with hexpo
  have hexpo0 : 0 < expo := by rw [hexpo]; apply div_pos <;> linarith
  have hCNR : CN * R ^ expo ≤ a ^ (-Aref) := by
    have h1 : R ^ expo ≤ (2 / c) ^ expo * a ^ (-(0.287 * expo)) := by
      calc R ^ expo ≤ ((2 / c) * a ^ (-(0.287 : ℝ))) ^ expo :=
            Real.rpow_le_rpow (by linarith) hRle hexpo0.le
        _ = (2 / c) ^ expo * (a ^ (-(0.287 : ℝ))) ^ expo :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg ha0.le _)
        _ = (2 / c) ^ expo * a ^ (-(0.287 * expo)) := by
            rw [← Real.rpow_mul ha0.le]; congr 2; ring
    have h2 : κ⁻¹ ≤ a ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]; exact inv_anti₀ ha0 haκ
    calc CN * R ^ expo ≤ CN * ((2 / c) ^ expo * a ^ (-(0.287 * expo))) :=
          mul_le_mul_of_nonneg_left h1 hCN.le
      _ = (CN * (2 / c) ^ expo) * a ^ (-(0.287 * expo)) := by ring
      _ ≤ κ⁻¹ * a ^ (-(0.287 * expo)) :=
          mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg ha0.le _)
      _ ≤ a ^ (-(1 : ℝ)) * a ^ (-(0.287 * expo)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ha0.le _)
      _ = a ^ (-(1 : ℝ) + -(0.287 * expo)) := (Real.rpow_add ha0 _ _).symm
      _ ≤ a ^ (-Aref) := Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by linarith)
  have hRc := hcr L hLc T hstd β hβ ht hT βy hy hy2 hχ1 hχ2 g hg
  let X : ℝ → ℝ≥0∞ := fun c1 => ENNReal.ofReal (c1 * a ^ (-η) * G * (χy / χ) *
    Real.sqrt (flowV L β * R ^ 2)) * N
  by_cases hthr : ENNReal.ofReal (a ^ P') < N
  · -- main case
    have hg1 : eLpNorm g 1 Measure.count < ⊤ :=
      lt_of_le_of_lt (le_self_add.trans le_self_add) (hg.trans_lt ENNReal.ofReal_lt_top)
    have hgfin : ∀ x, g x < ⊤ := lt_top_of_eLpNorm_one g hg1
    have hnikg := hnik ξ R hξ hR g hg1 hfour
    have hNeq : N = ENNReal.ofReal (ξ ^ (6 * (1 - (q₀ / 2)⁻¹))) *
        eLpNorm g (ENNReal.ofReal (q₀ / 2)) Measure.count := by
      rw [hN]; unfold scaledNorm
      rw [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ q₀ / 2), eLpNorm_toReal_eq g hgfin]
    have hpair : ENNReal.ofReal (ξ ^ 6) *
        (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
        ENNReal.ofReal (a ^ (-Aref)) * N := by
      calc ENNReal.ofReal (ξ ^ 6) *
            (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v)
          ≤ ENNReal.ofReal (ξ ^ 6) * eLpNorm g ⊤ Measure.count :=
            mul_le_mul' le_rfl (pairing_le' hβ g _ (le_eLpNorm_top_count g))
        _ ≤ ENNReal.ofReal (CN * R ^ (6 / (q₀ / 2))) * N := by rw [hNeq]; exact hnikg
        _ ≤ ENNReal.ofReal (a ^ (-Aref)) * N :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hCNR) le_rfl
    have hgref : eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
        (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
        ENNReal.ofReal (a ^ (-Aref)) :=
      hg.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by linarith)))
    have h59' := h59 L hL5 T hstd β hβ ht hT βy hy hy2 hχ1 hχ2 R hR hwin g hgref hfour hpair hthr
    dsimp only at h59'
    obtain ⟨hMg0, hΛ, hconds⟩ := h59'
    have hU := hGT L hLg T (hStd _ _ hstd) β hβ ht hT βy hy hy2 hχ1 hχ2 g _ _
      hMg0 hΛ hconds
    have hRr := eLpNorm_rateNorm_le hβ βy g _ _ hU
    rw [← ENNReal.ofReal_mul (by positivity)] at hRr
    have hreal := hcore a ξ χ χy G (Real.sqrt (flowV L β * R ^ 2)) N.toReal N.toReal
      (C₅ * Real.log (1 / a) ^ C₅ * Real.sqrt (flowV L β * R ^ 2) * χ ^ 2 / ξ ^ 6 * N.toReal)
      ha0 ha1 hξ hχ hcG hχ1 hnn ENNReal.toReal_nonneg le_rfl rfl
    refine le_trans (hRr.trans ?_) le_self_add
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal (C' * a ^ (-η) * G * (χy / χ) *
          Real.sqrt (flowV L β * R ^ 2) * N.toReal) := ENNReal.ofReal_le_ofReal hreal
      _ = X C' := by
          show _ = ENNReal.ofReal (C' * a ^ (-η) * G * (χy / χ) *
            Real.sqrt (flowV L β * R ^ 2)) * N
          conv_rhs => rw [← ENNReal.ofReal_toReal hNtop]
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ X (Cc + C') := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have ht0 : 0 ≤ a ^ (-η) * G * (χy / χ) * Real.sqrt (flowV L β * R ^ 2) := by positivity
          calc C' * a ^ (-η) * G * (χy / χ) * Real.sqrt (flowV L β * R ^ 2)
              = C' * (a ^ (-η) * G * (χy / χ) * Real.sqrt (flowV L β * R ^ 2)) := by ring
            _ ≤ (Cc + C') * (a ^ (-η) * G * (χy / χ) * Real.sqrt (flowV L β * R ^ 2)) :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCc.le) ht0
            _ = (Cc + C') * a ^ (-η) * G * (χy / χ) * Real.sqrt (flowV L β * R ^ 2) := by ring
  · -- absolute discard
    replace hthr := not_lt.1 hthr
    refine le_trans ?_ le_add_self
    calc _ ≤ ENNReal.ofReal (Cc * a ^ (-D₀)) * N := hRc
      _ ≤ ENNReal.ofReal (Cc * a ^ (-D₀)) * ENNReal.ofReal (a ^ P') := mul_le_mul' le_rfl hthr
      _ = ENNReal.ofReal (Cc * a ^ P) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add ha0]
          congr 3; rw [hP']; ring
      _ ≤ ENNReal.ofReal ((Cc + C') * a ^ P) := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ha0.le _))

end Auxiliary2454
end Z6
