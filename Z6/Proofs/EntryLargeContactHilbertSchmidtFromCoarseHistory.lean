module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.EntryLargeContactHilbertSchmidtFromCoarseHistoryAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedRowCrudeSquareBound

/-!
# Large contacts on the coarse history

The argument of the independent large-contact estimate is applied on `[s₀/32, s₀]` with `j` in the
cutoff. The generic bound of the auxiliary file gives `Ê Ê H² ≤ ζ² / (t G²) ∫ q̂²` for the threshold
`t = ℓ G χ`. Since `λ = C₄ ζ² / (χ ξ⁶)`, this is `λ / (C₄ G³ √G j^(1/40)) ∫ q̂² dν`. The frequency
integral is split at `|k| ξ = j^(-1/8)`: the inner ball has `ν`-mass at most `j^(-3/4)` and `q̂² ≤
1`; beyond it the square tail of the hypothesis is used. With `λ ≤ C j` and `G ≥ c` from the coarse
inputs the total is `O(j^(1 - 1/40 - 3/4)) = O(j^(9/40))`. The volume moment and the envelope
hypotheses are not needed, and of the six inputs only
`entry_coarse_inputs_for_early_analytic_estimates` is used (for `λ ≤ C j`, `G ≥ c`, `ξ > 0`).
-/

public section

open Classical
open Classical MeasureTheory UnitAddTorus
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary589

theorem lambda_eq {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β) (hχ : 0 < chiReal L β) :
    flowLambda L β = continuumC4 * zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6) := by
  have hx : 0 < xiSqReal L β := Real.sqrt_pos.mp hξ
  have h6 : corrLength L β ^ 6 = xiSqReal L β ^ 3 := by
    rw [corrLength, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hx.le]
  rw [h6, flowLambda, flowV, flowS]
  field_simp

theorem real_bound {lam ζ χ ξ G j c C C4 Ct : ℝ} (hξ : 0 < ξ) (hχ : 0 < χ) (hc : 0 < c)
    (hC : 0 < C) (hC4 : 0 < C4) (hcG : c ≤ G) (hj : 0 < j) (hj1 : j ≤ 1) (hlamC : lam ≤ C * j)
    (hlam : lam = C4 * ζ ^ 2 / (χ * ξ ^ 6)) :
    ζ ^ 2 / (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ * G ^ 2) *
        ((ξ ^ 6)⁻¹ * ((j ^ (-(1 / 8) : ℝ) / Real.pi) ^ 6 + |Ct| * j ^ (14 / 100 : ℝ))) ≤
      C / (C4 * c ^ 3 * Real.sqrt c) * (1 + |Ct|) * j ^ (1 / 10 : ℝ) := by
  set a := j ^ (1 / 40 : ℝ) with ha
  set b := j ^ (-(1 / 8) : ℝ) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos hj _
  have hG : 0 < G := hc.trans_le hcG
  have hsG := Real.sqrt_pos.2 hG
  have hsc := Real.sqrt_pos.2 hc
  set S := (b / Real.pi) ^ 6 + |Ct| * j ^ (14 / 100 : ℝ) with hSdef
  have hb6 : b ^ 6 = j ^ (-(3 / 4) : ℝ) := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hj.le]
    norm_num
  have hS : S ≤ (1 + |Ct|) * j ^ (-(3 / 4) : ℝ) := by
    have h1 : (b / Real.pi) ^ 6 ≤ j ^ (-(3 / 4) : ℝ) := by
      rw [div_pow, ← hb6]
      exact div_le_self (by positivity) (one_le_pow₀ (by linarith [Real.pi_gt_three]))
    have h2 : j ^ (14 / 100 : ℝ) ≤ j ^ (-(3 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg Ct)
    nlinarith
  have hS0 : 0 ≤ S := by positivity
  have e1 : ζ ^ 2 / (Real.sqrt G * a * G * χ * G ^ 2) * ((ξ ^ 6)⁻¹ * S) =
      ζ ^ 2 / (χ * ξ ^ 6) * (1 / (Real.sqrt G * a * G ^ 3)) * S := by
    field_simp
  have hq : ζ ^ 2 / (χ * ξ ^ 6) ≤ C * j / C4 := by
    rw [le_div_iff₀ hC4]
    have : ζ ^ 2 / (χ * ξ ^ 6) * C4 = lam := by rw [hlam]; ring
    linarith
  have hg : 1 / (Real.sqrt G * a * G ^ 3) ≤ 1 / (Real.sqrt c * a * c ^ 3) := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hpow : j * j ^ (-(3 / 4) : ℝ) / a = j ^ (9 / 40 : ℝ) := by
    rw [ha, show (9 / 40 : ℝ) = 1 + (-(3 / 4)) - 1 / 40 by norm_num, Real.rpow_sub hj,
      Real.rpow_add hj, Real.rpow_one]
  calc ζ ^ 2 / (Real.sqrt G * a * G * χ * G ^ 2) * ((ξ ^ 6)⁻¹ * S)
      = ζ ^ 2 / (χ * ξ ^ 6) * (1 / (Real.sqrt G * a * G ^ 3)) * S := e1
    _ ≤ C * j / C4 * (1 / (Real.sqrt c * a * c ^ 3)) * ((1 + |Ct|) * j ^ (-(3 / 4) : ℝ)) := by
        gcongr
    _ = C / (C4 * c ^ 3 * Real.sqrt c) * (1 + |Ct|) * (j * j ^ (-(3 / 4) : ℝ) / a) := by
        field_simp
    _ = C / (C4 * c ^ 3 * Real.sqrt c) * (1 + |Ct|) * j ^ (9 / 40 : ℝ) := by rw [hpow]
    _ ≤ C / (C4 * c ^ 3 * Real.sqrt c) * (1 + |Ct|) * j ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num))
          (by positivity)

theorem body_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {c C Ctail : ℝ} (hc : 0 < c) (hC : 0 < C) (hG : c ≤ flowG L β)
    (hlam : flowLambda L β ≤ C * entryJ L) (hξ : 0 < corrLength L β)
    (htail : (∫⁻ θ in {θ | entryJ L ^ (-(1 / 8) : ℝ) < torusFreqNorm θ * corrLength L β},
          ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β) ≤
          ENNReal.ofReal (Ctail * entryJ L ^ (14 / 100 : ℝ))) :
    let G := flowG L β
    let ℓ := Real.sqrt G * entryJ L ^ (1 / 40 : ℝ)
    let H (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
      (∑' x : Fin 6 → ℤ,
        let W := mergeRate L A ((· + x) '' B)
        if ENNReal.ofReal (ℓ * G * chiReal L β) < W then W else 0) /
        (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞))
    volumeBiased L β (fun A => volumeBiased L β (fun B => H A B ^ 2)) ≤
      ENNReal.ofReal (C / (continuumC4 * c ^ 3 * Real.sqrt c) * (1 + |Ctail|) *
        entryJ L ^ (1 / 10 : ℝ)) := by
  intro G ℓ H
  have hj := entryJ_pos hL
  have hj1 : entryJ L ≤ 1 := by
    refine (Auxiliary269.entryJ_le hL).trans ?_
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    rw [div_le_one (by positivity)]
    linarith
  have hGpos : 0 < G := hc.trans_le hG
  have hχ := Auxiliary214.chiReal_pos' hβ
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have ht : 0 < ℓ * G * chiReal L β := by
    have := Real.sqrt_pos.2 hGpos
    have := Real.rpow_pos_of_pos hj (1 / 40 : ℝ)
    positivity
  have hmain := hs_le hL hβ ht hGpos
  have hb0 : 0 ≤ entryJ L ^ (-(1 / 8) : ℝ) := (Real.rpow_pos_of_pos hj _).le
  set K := zetaReal L β ^ 2 / (ℓ * G * chiReal L β * G ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  refine le_trans (b := ENNReal.ofReal K *
    ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2) hmain ?_
  calc ENNReal.ofReal K * ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2
      ≤ ENNReal.ofReal K * ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) :=
        mul_le_mul' le_rfl (lintegral_mono fun θ => ofReal_sq_le _)
    _ = ENNReal.ofReal K * (ENNReal.ofReal ((corrLength L β ^ 6)⁻¹) *
          ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β) := by
        rw [lintegral_volume_eq_nu hξ]
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal ((corrLength L β ^ 6)⁻¹) *
          (ENNReal.ofReal ((entryJ L ^ (-(1 / 8) : ℝ) / Real.pi) ^ 6) +
            ENNReal.ofReal (|Ctail| * entryJ L ^ (14 / 100 : ℝ)))) := by
        gcongr
        refine (nu_split hβ hξ hb0).trans (add_le_add le_rfl (htail.trans
          (ENNReal.ofReal_le_ofReal ?_)))
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_pos_of_pos hj _).le
    _ = ENNReal.ofReal (K * ((corrLength L β ^ 6)⁻¹ *
          ((entryJ L ^ (-(1 / 8) : ℝ) / Real.pi) ^ 6 +
            |Ctail| * entryJ L ^ (14 / 100 : ℝ)))) := by
        have h1 : 0 ≤ |Ctail| * entryJ L ^ (14 / 100 : ℝ) :=
          mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hj _).le
        rw [← ENNReal.ofReal_add (by positivity) h1, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hK0]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        exact real_bound hξ hχ hc hC hC4 hG hj hj1 hlam (lambda_eq hξ hχ)

end Auxiliary589

set_option linter.unusedVariables false in
/-- The preliminary marked envelope and high-frequency square tail are the outputs of the row
argument at entry. -/
theorem entry_large_contact_hilbert_schmidt_from_coarse_history_of_inputs
    (h_independent_large_contact_hilbert_schmidt : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let d := flowLambda L β
            let ℓ := Real.sqrt G * d ^ (1/40 : ℝ)
            let H (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
              (∑' x : Fin 6 → ℤ,
                let W := mergeRate L A ((· + x) '' B)
                if ENNReal.ofReal (ℓ * G * χ) < W then W else 0) /
                (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞))
            volumeBiased L β (fun A => volumeBiased L β (fun B => H A B ^ 2)) ≤
              ENNReal.ofReal (C * d ^ (1/10 : ℝ)))
    (h_entry_early_rows_boundary_and_mixed_return : ∀ (W cSrc ς τ wide C₀ : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς) (hτ : 0 < τ) (hwide : 0 < wide) (hC₀ : 0 < C₀),
        ∃ Cb C radius a : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < radius ∧ 0 < a ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let j := entryJ L
          let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
          let row (θ : UnitAddTorus (Fin 6)) :=
            volumeBiased L β (fun A => ENNReal.ofReal
              (((A.encard : ℝ≥0∞).toReal / zetaReal L β) * ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
          let tail (cut : ℝ) := ∫⁻ θ in {θ | cut < w θ},
            ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
          let ball := {θ | w θ ≤ j ^ (-(1 / 8) : ℝ)}
          let low (z : Fin 6 → ℤ) := min (markedKernel L β z)
            ‖∫ θ in ball, markedKernelHat L β θ * star (mFourier z θ)‖
          (∫⁻ θ, row θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C * j ^ (-(1 / 1000) : ℝ) *
            flowG L β ^ (-(3 / 2) : ℝ)) ∧
          tail (2 * j ^ (-(3 / 20) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
          tail (j ^ (-(1 / 8) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
          (∀ z, IntegrableOn (fun θ => markedKernelHat L β θ * star (mFourier z θ)) ball ∧
            0 ≤ low z ∧ low z ≤ markedKernel L β z) ∧
          scaledNorm L β 3 low ≤ ENNReal.ofReal (C * j ^ (-ς / 8)) ∧
          scaledNorm L β 2 (fun z => markedKernel L β z - low z) ≤
            ENNReal.ofReal (C * j ^ (7 / 100 : ℝ)) ∧
          volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
            ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)) ∧
          (entryS0 L / 2 ≤ flowTime L β →
            ∀ θ : UnitAddTorus (Fin 6),
              (∀ b : ℝ≥0, b ≤ β → flowTime L β - Real.log (1 / j) / 2 ≤ flowTime L b →
                radius ≤ torusFreqNorm θ * corrLength L b → a * j ^ 2 ≤ phi L b θ →
                ‖markRayleigh L b θ‖ ≤ τ) ∧
              (markedKernelHat L β θ).re ≤ C * ((1 + w θ) ^ (-4 + ς) + j ^ (1 - ς)) ∧
              phi L β θ ≤ C * ((1 + min (w θ) (j ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) + j ^ 2) ∧
              (w θ ≤ wide * j ^ (-(9 / 40) : ℝ) →
                (markedKernelHat L β θ).re ≤ C * (1 + w θ) ^ (-4 + ς) ∧
                phi L β θ ≤ C * (1 + w θ) ^ (-2 + ς))) ∧
          (
          let χ := chiReal L β
          let d := entryJ L
          let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
            let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
              d ^ (-(1/8) : ℝ)}
            let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
            if i = 0 then low else markedKernel L b x - low
          let x₀ := d ^ W * χ
          ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧
            Cb * entryR L ≤ flowTime L (atχ s)) →
          let H := Real.log (1 / d)
          let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            (twoPointOff L (atχ s) A x y).toReal
          let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
              (s * sigmaOff L (atχ s) A x y / τ s A x y)
          let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
          let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            Real.exp (∫ r in s..χ, coeff r A x y / r)
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, IntervalIntegrable (fun r => coeff r A x y / r) volume s χ) ∧
          (∀ s ∈ Set.Icc x₀ χ, ∀ x : Fin 6 → ℤ,
            IntegrableOn (fun θ => markedKernelHat L (atχ s) θ * conj (mFourier x θ))
              {θ | torusFreqNorm θ * corrLength L (atχ s) ≤ d ^ (-(1/8) : ℝ)}) ∧
          let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H ^ 4 * qPart i (atχ s) x
          ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
            (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
            (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
              source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
            ∀ z ∈ Set.Icc x₀ χ,
            let u := z/χ
            let block := Set.Icc (max x₀ (z/2)) z
            let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
              factor s A x y * source s A x y / χ
            let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
              ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
                good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
            let major (i : Fin 2) (x : Fin 6 → ℤ) :=
              ∫⁻ s in block, ENNReal.ofReal (2 * good i s x / χ)
            let errRow (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
              ∫⁻ s in block, ENNReal.ofReal (mass A x y s * err s A x y /
                (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
            (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y =
              ∫⁻ s in block, ENNReal.ofReal (mass A x y s)) ∧
            (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y ≤
              ENNReal.ofReal (2 * τ z A x y / χ)) ∧
            (∀ i A x y, ρ i A x y ≤ major i (y-x)) ∧
            (∀ i, (∑' x, major i x) ≤ ENNReal.ofReal (C * Real.log (1/d) ^ 4 * u)) ∧
            scaledNorm L β 3 (fun x => (major 0 x).toReal) ≤
              ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (-ς/8) / u) ∧
            scaledNorm L β 2 (fun x => (major 1 x).toReal) ≤
              ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u)) ∧
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let j₀ := entryJ L
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
                (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
              ENNReal.ofReal (G * χ ^ 2)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let ell (m : ℕ) (A D : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ D) m x)
          let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' =>
            ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A
          (∀ i l : ℕ, i + l ≤ 4 → ∀ m : ℕ, m = 1 ∨ m = 2 →
            ∀ f : Set Site → ℝ≥0∞,
              (∀ (x : Site) A, f ((· + x) '' A) = f A) →
              (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
              volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ →
              E (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤
                ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))))
    (h_entry_coarse_inputs_for_early_analytic_estimates :
        ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
        ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A →
        ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
          EntrySigmaFourthMoment Cσ L ∧
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            let H := Real.log (1 / entryJ L)
            ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
              Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
              |flowTime L β - flowTime L γ| ≤ Klook * H →
              let r := chiReal L γ / chiReal L β
              0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
              c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
              |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
              |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let j := entryJ L
          let H := Real.log (1 / j)
          let G := flowG L β
          let χ := chiReal L β
          let ξ := corrLength L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          Cb * entryR L ≤ flowTime L β - Klook * H ∧
          c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
          |gRate L β| + |vRate L β| + |uRate L β| +
            |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
          lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ order →
            volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
            volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
              ENNReal.ofReal (Cmom k)) ∧
          j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
          (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
          ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
            let r := chiReal L γ / χ
            let scale := (1 - r) / (G * r * χ)
            0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
            |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (h_entry_coarse_early_regime :
        ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧
        (∀ L : ℕ, L₀ ≤ L →
          EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            let J := fun z => ENNReal.ofReal (interaction L z)
            let τ := twoPoint L β
            let τ2 := τ ⋆ᵣ₊ τ
            let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
            let d := fun θ => 1 - (Jhat θ).re
            0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
            DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
            c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
            |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
            eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
            eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
            (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
            (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
        (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
        (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
            twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)))
    (h_marked_and_two_point_fourier_envelopes : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        (∀ ε > (0 : ℝ), ∃ τ₀ > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∀ (κ R a : ℝ),
        0 < κ → 0 < R → 0 < a → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
        (∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6), ∀ s : ℝ≥0, s ≤ β →
          entryS0 L / 2 ≤ flowTime L s →
          flowTime L β - 2 * Real.log
            (max 1 (min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ)) / R)) ≤ flowTime L s →
          R ≤ torusFreqNorm θ * corrLength L s → a * flowLambda L s ^ κ ≤ phi L s θ →
              ‖markRayleigh L s θ‖ ≤ τ) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
          ((markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min κ 1 - ε))) ∧
          phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
              (-2 + ε) + flowLambda L β ^ κ)) ∧
        (∀ ε > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
          ((markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min (3 / 5 : ℝ) 1 - ε))) ∧
          phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
              (-2 + ε) + flowLambda L β ^ (3 / 5 : ℝ))))
    (h_entry_early_alternating_operator :
        ∃ Cb Cabs : ℝ, 0 < Cb ∧ 0 < Cabs ∧
        (∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
          let d := fun θ => 1 - (Jhat θ).re
          let G := flowG L β
          let B := markedBlock L β (fun _ _ _ _ => 1)
          let raw (θ : UnitAddTorus (Fin 6)) :=
            F22.clusterOperatorNorm L β θ (fun f => B f -
              (Jhat θ ^ 2 * ((phi L β θ ^ 2 / G ^ 2 : ℝ) : ℂ)) • markProjection L β θ f)
          0 < G ∧ 0 ≤ 1 - G + entryJ L ^ 2 ∧
          boundaryMass L β ≤ ENNReal.ofReal (Cabs * entryJ L ^ 2) ∧
          ∀ θ, raw θ ≤ ENNReal.ofReal (Cabs * Real.sqrt (1 - G + entryJ L ^ 2))) ∧
        ∀ Klook ≥ (0 : ℝ), ∃ C > (Cb : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          C * entryR L ≤ entryS0 L / 32 ∧ EntryOperatorProfiles Cb Cabs Klook C L ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            C * entryR L ≤ flowTime L β → flowTime L β < entryS0 L / 32 →
            let j := entryJ L
            let Ω := j ^ (-(1 / 128 : ℝ))
            let ξ := corrLength L β
            let B := markedBlock L β (fun _ _ _ _ => 1)
            let hsB θ := volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
              ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
                markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
                ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
            Cb * entryR L ≤ flowTime L β - Klook * Real.log (1 / j) ∧
            boundaryMass L β ≤ ENNReal.ofReal (Cabs * j ^ 2) ∧
            (∀ θ, let R := max 1 (torusFreqNorm θ * ξ)
              R ≤ 4 * Ω →
              let ψ := F22.psiAtFrequency L β θ
              Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
              ψ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ ∧
              |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * ξ) ^ 2 / 12| ≤ C * R ^ 4 * Real.sqrt j ∧
              |F22.scalarAttachmentRatio L β θ - 1| ≤ C * R ^ 4 * j * Real.log (1 / j)) ∧
            (∀ θ, torusFreqNorm θ * ξ ≤ 2 * Ω →
              F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
            (∀ θ, Ω < torusFreqNorm θ * ξ →
              F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
            (∀ θ, F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
            (∫⁻ θ, hsB θ ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs ∧
            (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs)
    (Cb Cenv Ctail : ℝ) (Kvol : ℕ → ℝ) (ς : ℝ) (hς : 0 < ς) (hς₁ : ς ≤ 1 / 100) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ Chs > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryEarlyG Cb L →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let j := entryJ L
        let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * corrLength L β
        volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ m) ≤
          ENNReal.ofReal (Kvol m) ∧
        (∀ θ, w θ ≤ j ^ (-(1 / 8) : ℝ) →
          (markedKernelHat L β θ).re ≤ Cenv * (1 + w θ) ^ (-4 + ς)) ∧
        (∫⁻ θ in {θ | j ^ (-(1 / 8) : ℝ) < w θ},
          ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β) ≤
          ENNReal.ofReal (Ctail * j ^ (14 / 100 : ℝ))) →
      EntryLargeContact Chs L := by
  obtain ⟨Cb', c, Cabs, _, hc, _, hco⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨_, C, _, hC, _, L₁, _, hL₁⟩ := hco 0 1 0 le_rfl one_pos
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  refine ⟨1, le_rfl, C / (continuumC4 * c ^ 3 * Real.sqrt c) * (1 + |Ctail|), by positivity,
    max L₁ 1, ?_⟩
  intro L hL _ h
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hLL : L₁ ≤ L := le_trans (le_max_left _ _) hL
  obtain ⟨_, _, _, _, hfirst, hsecond⟩ := hL₁ L hLL
  unfold EntryLargeContact
  intro β hβ hs hT
  obtain ⟨hR, hcG, _, _, hξ, _⟩ := hsecond β hβ hs hT
  have hR' : Cb' * entryR L ≤ flowTime L β := by simpa using hR
  obtain ⟨_, _, _, _, _, hlam, _⟩ := hfirst β hβ hR' hT β hβ hR' hT (by simp)
  obtain ⟨_, _, htail⟩ := h β hβ hs hT
  exact Auxiliary589.body_le hL1 hβ hc hC hcG hlam hξ htail

end Z6
