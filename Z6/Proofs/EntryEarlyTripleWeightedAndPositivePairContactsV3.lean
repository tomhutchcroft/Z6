module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
import Z6.Proofs.EntryEarlyTripleWeightedAndPositivePairContactsAux
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Proofs.HigherTripleContactPairMoment
import Z6.Proofs.UnmarkedFirstPairContactLossBound
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Proofs.PairSmallClusterContactMomentAux
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Foundations.UniformIntegrability

/-! # Early triple and positive pair contact estimates -/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Classical
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary596
private theorem weaken {x : N} {d a b K C : ℝ} (hd : 0 < d) (h₁ : d ≤ 1)
    (hK : 0 ≤ K) (hKC : K ≤ C) (hab : b ≤ a) (hx : x ≤ ENNReal.ofReal (K * d ^ a)) :
    x ≤ ENNReal.ofReal (C * d ^ b) :=
  hx.trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd h₁ hab) hK).trans
      (mul_le_mul_of_nonneg_right hKC (Real.rpow_nonneg hd.le _))))
private theorem young {L : ℕ} {β : ℝ≥0} (hβ : (β : N) < criticalIntensity L)
    {d a b U V : ℝ} (hd : 0 < d) (hU : 0 ≤ U) (hV : 0 ≤ V) (f g : S → S → N)
    (hf : E L β (fun A B => f A B ^ 2) ≤ ENNReal.ofReal (U * d ^ a))
    (hg : E L β (fun A B => g A B ^ 2) ≤ ENNReal.ofReal (V * d ^ b)) :
    E L β (fun A B => f A B * g A B) ≤ ENNReal.ofReal ((U + V) * d ^ ((a + b) / 2)) := by
  let t := d ^ ((b - a) / 2)
  have ht : 0 < t := Real.rpow_pos_of_pos hd _
  have ht' := (ENNReal.ofReal_pos.mpr ht).ne'
  calc
    _ ≤ E L β (fun A B => ENNReal.ofReal t * f A B ^ 2 +
        (ENNReal.ofReal t)⁻¹ * g A B ^ 2) :=
      mono fun A B => (le_mul_of_one_le_left' (by norm_num : (1 : N) ≤ 2)).trans
        (Auxiliary276.ennreal_amgm (f A B) (g A B) _ ht' ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal t * ENNReal.ofReal (U * d ^ a) +
        (ENNReal.ofReal t)⁻¹ * ENNReal.ofReal (V * d ^ b) := by
      rw [add hβ, scale ENNReal.ofReal_ne_top, scale (ENNReal.inv_ne_top.mpr ht')]
      exact add_le_add (mul_le_mul_right hf _) (mul_le_mul_right hg _)
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul ht.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [t]
      rw [← Real.rpow_neg hd.le]
      rw [mul_left_comm _ U _, mul_left_comm _ V _, ← Real.rpow_add hd, ← Real.rpow_add hd]
      rw [show (b-a)/2 + a = (a+b)/2 by ring, show -((b-a)/2) + b = (a+b)/2 by ring, add_mul]
private theorem rate_cap {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : N) < criticalIntensity L) (hG : 0 < flowG L β)
    (k : ℕ) (hk : k = 1 ∨ k = 2) (A : S) :
    finLift (attachRate L β k) A ≤ (flowG L β)⁻¹ := by
  unfold finLift
  split_ifs with h
  · rcases h.toFinset.eq_empty_or_nonempty with he | hn
    · rw [he]; simp [attachRate]; positivity
    · rcases hk with rfl | rfl
      · exact (first_second_attach_rate_bounds hL hβ _ hn).1
      · exact (first_second_attach_rate_bounds hL hβ _ hn).2.2
  · positivity
private theorem variance_eq {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : N) < criticalIntensity L) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    let μ := if k = 1 then 1 else 1 + vRate L β / 3
    volumeBiased L β (fun A => ENNReal.ofReal |finLift (attachRate L β k) A - μ| ^ 2) =
      if k = 1 then eta1 L β else eta2 L β := by
  obtain ⟨-, h₂, h₁⟩ := marked_attachment_means hL hβ
  rcases hk with rfl | rfl <;> simp [eta1, eta2, centredD2, h₁, h₂] <;> unfold volumeBiased <;> congr 1 <;>
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_) <;>
    have hf := Set.encard_ne_top_iff.mp (by simpa using hω : (cluster ω 0).encard ≠ ⊤) <;>
    simp [finLift, hf, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

end Auxiliary596
open Auxiliary596 in

set_option linter.unusedVariables false in
/-- The fixed pair-moment order follows the absolute triple-contact exponent and its second-moment
constant. The weighted upgrade and the positive loss tests use the same ordered pair law; the
early variances are supplied by the coarse bound. -/
theorem entry_early_triple_weighted_and_positive_pair_contacts_of_inputs_v3
    (h_entry_early_alternating_operator :     ∃ Cb Cabs : ℝ, 0 < Cb ∧ 0 < Cabs ∧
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
    (h_entry_early_rows_boundary_and_mixed_return : ∀ (W cSrc ς τ wide C₀ : ℝ)
    (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς) (hτ : 0 < τ)
    (hwide : 0 < wide) (hC₀ : 0 < C₀),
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
    (h_entry_early_pivotal_cut_and_positive_source : ∀ (W P : ℝ) (hW : 0 < W) (hP : 0 < P),
    ∃ c C₁ C₂ cut Ccut Csrc : ℝ,
    0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < cut ∧ 0 < Ccut ∧ 0 < Csrc ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let pv (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (ω : Bond → Bool) :=
        (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
          Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
      F20b.EarlyPositiveSource W P Csrc L β ∧
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (susceptibility L β)⁻¹ *
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp (c * pv U u v ω))
            ∂percolationMeasure L β) ≤ ENNReal.ofReal (C₁ * (1 + Real.log (zetaReal L β))) ∧
        C₁ * (1 + Real.log (zetaReal L β)) ≤ C₂ / j ∧
        (∑' v : Fin 6 → ℤ, ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
          ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * H < pv U u v ω},
            ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
              zetaReal L β) * pv U u v ω) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Ccut * j ^ P))
    (h_entry_coarse_inputs_for_early_analytic_estimates :     ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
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
    (h_entry_coarse_early_regime :     ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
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
    :
    ∃ Cabs > (0 : ℝ), ∀ (order : ℕ) (C₀ : ℝ), 0 ≤ C₀ →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let v := eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ)
      v ≤ ENNReal.ofReal (Cabs * entryJ L ^ 2 * entryR L ^ 2) ∧
      (∀ θ, markVariance L β θ ≤ ENNReal.ofReal (Cabs * entryJ L ^ 2)) ∧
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
      let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
      let D (m : ℕ) := finLift (attachRate L β m)
      let Dstar := fun A => 1 + D 1 A + D 2 A
      let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
        (∫⁻ ω, ∑' D : clustersOff A ω, ((D : Set Site).encard : ℝ≥0∞) *
            mergeRate L A D * f D ∂percolationMeasure L β) /
          ENNReal.ofReal (G * χ * A.card)
      let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
      let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l
      let κ : ℝ := (1 / 250 : ℝ) / 8
      let ca := κ / 4
      E (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (Cabs * j₀ ^ (1 + 1 / 250 : ℝ)) ∧
      (∀ q : ℕ, 2 ≤ q → q ≤ order → E (fun A D => Y A D ^ q) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + 1 / 500 : ℝ))) ∧
      (E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
          E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
      (volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
      (E (fun A C => Y A C * (ENNReal.ofReal |D 1 A - 1| + loss 1 A C)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + κ / 2))) ∧
      (E (fun A C => Y A C * (ENNReal.ofReal |D 2 A - 1 - vRate L β / 3| + loss 2 A C)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + 3 * κ / 8))) ∧
      (∀ f : Finset Site → ℝ≥0∞,
        (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
        (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C₀ / G)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j₀ →
        ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
          (E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
          (E (fun A C => mark i j A C * finLift f C * loss m A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + (1 / 200 : ℝ)))) ∧
          (E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
          (E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
          (E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca)))) ∧
      (∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) →
        E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + ca)) ∧
        E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + ca))) := by
  obtain ⟨Cb, Co, _, _, hCo, _, Lc, _, hc, hclose, -⟩ := h_entry_coarse_early_regime
  obtain ⟨Lo, -, hlo⟩ := hclose (1 / 2) (by norm_num)
  obtain ⟨Cb', Bo, _, hBo, _, hop⟩ := h_entry_early_alternating_operator
  obtain ⟨Cop, _, Lp, _, hp⟩ := hop 0 le_rfl
  obtain ⟨_, c, Cc, _, hcpos, hCc, hdata⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨mom, _, _, _, _, Ld, _, hd⟩ := hdata 0 1 25 le_rfl one_pos
  let Bq := Co / continuumC4 * Bo / c ^ 2
  have hBq : 0 < Bq := by unfold Bq continuumC4; positivity
  choose a ha ha' using fun k : ℕ => moment k hBq
  have ha₂ := ha 2
  let Cabs := 2 * Co + a 2 + 1
  refine ⟨Cabs, by dsimp [Cabs]; linarith only [ha₂, hCo], ?_⟩
  intro order C₀ hC₀
  obtain ⟨_, Cr, _, _, _, hCr, _, _, Lr, _, hr⟩ :=
    h_entry_early_rows_boundary_and_mixed_return 1 1 1 1 1 (C₀ + 2)
      one_pos one_pos one_pos one_pos one_pos (by linarith)
  obtain ⟨Lf, hf⟩ : ∃ Lf : ℕ, ∀ L : ℕ, Lf ≤ L → 32 * Cb ≤ entryR L := by
    apply eventually_atTop.mp
    filter_upwards [tendsto_log_rangeCount.eventually_ge_atTop (32 * Cb)] with L h
    rw [entryR_eq]; linarith
  let K := max order 4
  let B := 1 + ∑ k ∈ Finset.range (K + 1), a k
  let M := 1 + ∑ k ∈ Finset.range 26, |mom k|
  have Bpos : 0 < B := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => (ha k).le)
  have Mpos : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => abs_nonneg _)
  have hBa (k : ℕ) (hk : k ≤ K) : a k ≤ B := by
    have h := Finset.single_le_sum (f := a) (fun k _ => (ha k).le)
      (Finset.mem_range.mpr (show k < K+1 by omega))
    dsimp [B]; linarith
  have hM (k : ℕ) (hk : k ≤ 25) : mom k ≤ M := by
    have h := Finset.single_le_sum (f := fun k => |mom k|) (fun k _ => abs_nonneg _)
      (Finset.mem_range.mpr (show k < 26 by omega))
    dsimp [M]; linarith [le_abs_self (mom k)]
  let H := B + 4 * M + 2 + 4 * Cr + 2 * Cc
  let C := 1 + 50 * a 2 + B + Cr + 2 * H
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨C, by dsimp [C]; positivity, 1 + Lc + Lo + Lp + Ld + Lr + Lf, by omega, ?_⟩
  intro L hL β hβ ht ht'
  have hL₁ : 1 ≤ L := by omega
  let d := entryJ L
  have hdp : 0 < d := entryJ_pos hL₁
  have hd₁ : d ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast rangeCount_pos hL₁)
  have hR := one_le_entryR hL₁
  have hfit : Cb * entryR L ≤ flowTime L β := by
    have h := mul_le_mul_of_nonneg_right (hf L (by omega)) (by positivity : 0 ≤ entryR L)
    have h' : Cb * entryR L ≤ entryS0 L / 32 := by rw [entryS0]; nlinarith only [h]
    exact h'.trans ht
  obtain ⟨-, -, -, -, -, -, -, -, hlam, -, hη₁, hη₂, -⟩ :=
    (hc L (by omega)).2.2.2 β hβ hfit ht'
  obtain ⟨-, -, hv, -, -, -, -, hβlo, -, -, -, -, -, -, -, hvar, -, -, hvol, -⟩ :=
    (hd L (by omega)).2.2.2.2.2 β hβ ht ht'
  have hGclose := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _))
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (hlo L (by omega) β hβ hfit ht')))
  have hG : 1 / 2 ≤ flowG L β := by linarith [hGclose.1]
  have hG₂ : flowG L β ≤ 2 := by linarith [hGclose.2]
  have hGp : 0 < flowG L β := by linarith
  have hfourier := ((hp L (by omega)).2.1 β hβ ht ht').2.2.2.2.2.2.2
  have hQ := Q_le hL₁ hβ (by exact_mod_cast (show (0 : ℝ) < (β : ℝ) by linarith))
    hcpos hCo hBo hv hlam hfourier
  have hmom (k : ℕ) (hk : k ≤ K) :
      E L β (fun A D => Y L β A D ^ k) ≤ ENNReal.ofReal (B * d ^ (k : ℝ)) := by
    rw [Real.rpow_natCast]
    exact (ha' k L hL₁ β hβ hG hQ).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact hBa k hk))
  have htwo := ha' 2 L hL₁ β hβ hG hQ
  obtain ⟨-, -, -, -, -, -, -, -, -, hmix⟩ := hr L (by omega) β hβ ht ht'
  have hinv : (flowG L β)⁻¹ ≤ 2 :=
    (inv_le_comm₀ hGp (by norm_num)).mpr (by simpa using hG)
  have marg (f : S → N) :
      E L β (fun A _ => f A) ≤ 2 * volumeBiased L β f ∧
      ((∀ z A, f ((· + z) '' A) = f A) → E L β (fun _ A => f A) ≤ 2 * volumeBiased L β f) := by
    have hD A := ENNReal.ofReal_le_ofReal (rate_cap hL₁ hβ hGp 1 (.inl rfl) A)
    have hi : ENNReal.ofReal (flowG L β)⁻¹ ≤ 2 := by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hinv
    exact ⟨(Auxiliary415.pair_left_le hL₁ hβ hD f).trans (mul_le_mul_left hi _),
      fun hf => (Auxiliary415.pair_right_le hL₁ hβ hD f hf).trans (mul_le_mul_left hi _)⟩
  have const_vb (u : N) : volumeBiased L β (fun _ => u) = u := by
    simpa only [mul_one, Auxiliary2967.vb_one hβ] using volumeBiased_const_mul hβ u (fun _ => 1)
  have z_vb (k : ℕ) (hk : k ≤ 24) :
      volumeBiased L β (fun A => Z L β A ^ k) ≤ ENNReal.ofReal M := by
    rw [Auxiliary253.volumeBiased_Z_eq hβ, Auxiliary2967.volumeBiased_normalizedVolume_pow hβ]
    exact ENNReal.ofReal_le_ofReal ((hvol (k+1) (by omega) (by omega)).2.1.trans (hM _ (by omega)))
  have z_pair (k : ℕ) (hk : k ≤ 24) :
      E L β (fun A _ => Z L β A ^ k) ≤ ENNReal.ofReal (2*M) ∧
      E L β (fun _ A => Z L β A ^ k) ≤ ENNReal.ofReal (2*M) := by
    have h := marg (fun A => Z L β A ^ k)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact ⟨h.1.trans (mul_le_mul_right (z_vb k hk) _),
      (h.2 (Auxiliary415.Z_shift_inv _ k)).trans (mul_le_mul_right (z_vb k hk) _)⟩
  have mark₄ (i j : ℕ) (hij : i + j ≤ 3) :
      E L β (fun A D => mk L β i j A D ^ 4) ≤ ENNReal.ofReal (4*M * d ^ (0 : ℝ)) := by
    have h := young hβ (a := 0) (b := 0) hdp (by positivity : 0 ≤ 2*M)
      (by positivity : 0 ≤ 2*M) (fun A _ => Z L β A ^ (i*4)) (fun _ D => Z L β D ^ (j*4))
      (by simpa only [← pow_mul, Real.rpow_zero, mul_one] using (z_pair (i*4*2) (by omega)).1)
      (by simpa only [← pow_mul, Real.rpow_zero, mul_one] using (z_pair (j*4*2) (by omega)).2)
    convert h using 1
    · simp [Auxiliary596.mk, mul_pow, ← pow_mul]
    · ring_nf
  have loss₂ (m : ℕ) (hm : m = 1 ∨ m = 2) :
      E L β (fun A D => loss L β m A D ^ 2) ≤ ENNReal.ofReal (4 * Cr * d ^ (1/2 : ℝ)) := by
    let u := ENNReal.ofReal (d ^ (1/2 : ℝ))
    have hu : u ≤ ENNReal.ofReal ((C₀ + 2) / flowG L β) := by
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ hGp]
      calc _ ≤ 1 * flowG L β := mul_le_mul_of_nonneg_right
            (Real.rpow_le_one hdp.le hd₁ (by norm_num)) hGp.le
           _ ≤ _ := by linarith
    have hs : u ^ 2 = ENNReal.ofReal d := by
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hdp.le _), ← Real.rpow_natCast, ← Real.rpow_mul hdp.le]
      norm_num
    have h := hmix 0 0 (by omega) m hm (fun _ => u) (fun _ _ => rfl) (fun _ => hu)
      ((const_vb (u ^ 2)).le.trans hs.le)
    change E L β (fun A D => Z L β A ^ 0 * Z L β D ^ 0 * u * loss L β m A D) ≤ _ at h
    simp only [pow_zero, mul_one, one_mul] at h
    rw [scale (c := u) ENNReal.ofReal_ne_top (loss L β m)] at h
    have hu' : u ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hdp _)).ne'
    have hl : E L β (loss L β m) ≤ ENNReal.ofReal (2 * Cr * d ^ (1/2 : ℝ)) := by
      rw [← ENNReal.mul_le_mul_iff_right hu' ENNReal.ofReal_ne_top]
      unfold u
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hdp.le _)]
      apply h.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ Cr * d ^ (1 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hdp hd₁ (by norm_num)) hCr.le
        _ ≤ _ := by
          rw [mul_left_comm _ (2 * Cr), ← Real.rpow_add hdp, show (1/2+1/2 : ℝ) = 1 by norm_num]
          exact mul_le_mul_of_nonneg_right (by linarith only [hCr]) (Real.rpow_nonneg hdp.le _)
    calc
      _ ≤ E L β (fun A D => 2 * loss L β m A D) :=
        mono fun A D => by rw [sq]; exact mul_le_mul_left (loss_le hL₁ hβ hG (by omega) A D) _
      _ ≤ _ := by
        rw [scale ENNReal.ofNat_ne_top, ← ENNReal.ofReal_ofNat 2]
        refine (mul_le_mul_right hl _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
  have contact (i j : ℕ) (hij : i + j ≤ 3) (f : S → S → N)
      (hf : E L β (fun A D => f A D ^ 2) ≤ ENNReal.ofReal ((2 + 4*Cr + 2*Cc) * d ^ (1/2 : ℝ))) :
      E L β (fun A D => mk L β i j A D * Y L β A D * f A D) ≤ ENNReal.ofReal (H * d ^ (5/4 : ℝ)) := by
    have h := young hβ hdp (by positivity : 0 ≤ 4*M) Bpos.le
      (fun A D => mk L β i j A D ^ 2) (fun A D => Y L β A D ^ 2)
      (by simpa only [← pow_mul] using mark₄ i j hij)
      (by simpa only [← pow_mul] using hmom 4 (le_max_right _ _))
    have h' := young hβ hdp (by positivity : 0 ≤ 4*M+B) (by positivity : 0 ≤ 2+4*Cr+2*Cc)
      (fun A D => mk L β i j A D * Y L β A D) f (by simpa only [mul_pow] using h) hf
    convert h' using 1
    dsimp [H]
    ring_nf
  have hLoss (i j : ℕ) (hij : i + j ≤ 3) (m : ℕ) (hm : m = 1 ∨ m = 2) :=
    contact i j hij (loss L β m) (weaken hdp hd₁ (by positivity) (by linarith) le_rfl (loss₂ m hm))
  have grow {x : N} {e : ℝ} (he : e ≤ 5/4) (hx : x ≤ ENNReal.ofReal (H * d ^ (5/4 : ℝ))) :
      x ≤ ENNReal.ofReal (C * d ^ e) :=
    weaken hdp hd₁ hH.le (by dsimp [C]; linarith only [ha₂, Bpos, hCr, hH]) he hx
  have hsq (i j : ℕ) (hij : i + j ≤ 2) (m : ℕ) (hm : m = 1 ∨ m = 2) :=
    (sq_loss hL₁ hβ hG i j m hm).trans (hLoss i (j+m-1) (by omega) m hm)
  have combo (i j : ℕ) (hij : i+j ≤ 2) (m : ℕ) (hm : m = 1 ∨ m = 2)
      (f : S → S → N)
      (hf : E L β (fun A D => f A D ^ 2) ≤ ENNReal.ofReal ((2 + 4*Cr + 2*Cc) * d ^ (1/2 : ℝ)))
      {e : ℝ} (he : e ≤ 5/4) :
      E L β (fun A D => mk L β i j A D * Y L β A D * (f A D + loss L β m A D)) ≤
        ENNReal.ofReal (C * d ^ e) := by
    simp only [mul_add, add hβ]
    apply weaken hdp hd₁ (show 0 ≤ 2*H by positivity) (by dsimp [C]; linarith only [ha₂, Bpos, hCr, hH]) he
    rw [two_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (contact i j (by omega) f hf) (hLoss i j (by omega) m hm)
  have centred (m : ℕ) (hm : m = 1 ∨ m = 2) :
      let μ := if m = 1 then 1 else 1 + vRate L β / 3
      E L β (fun A _ => ENNReal.ofReal |finLift (attachRate L β m) A - μ| ^ 2) ≤
        ENNReal.ofReal ((2 + 4*Cr + 2*Cc) * d ^ (1/2 : ℝ)) := by
    intro μ
    refine (marg _).1.trans ?_
    rw [variance_eq hL₁ hβ m hm]
    have hη : (if m = 1 then eta1 L β else eta2 L β) ≤ ENNReal.ofReal (Cc * d) := by
      split
      · exact ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)).trans hvar
      · exact ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)).trans hvar
    refine (mul_le_mul_right hη _).trans ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
    exact weaken hdp hd₁ (a := 1) (K := 2*Cc) (by positivity)
      (by linarith only [hCr]) (by norm_num) (by rw [Real.rpow_one])
  let star (A : S) := 1 + finLift (attachRate L β 1) A + finLift (attachRate L β 2) A
  have dstar (A : S) : star A ∈ Icc (0 : ℝ) 5 :=
    ⟨by dsimp [star]; linarith only [Auxiliary280.finLift_attach_nonneg hGp.le 1 A, Auxiliary280.finLift_attach_nonneg hGp.le 2 A],
      by dsimp [star]; linarith only [(rate_cap hL₁ hβ hGp 1 (.inl rfl) A).trans hinv,
        (rate_cap hL₁ hβ hGp 2 (.inr rfl) A).trans hinv]⟩
  have weighted (f : S → S → ℝ) (hf : ∀ A D, f A D ≤ 25) :
      E L β (fun A D => Y L β A D ^ 2 * ENNReal.ofReal (f A D)) ≤
        ENNReal.ofReal (25 * a 2 * d ^ 2) := by
    refine (mono (g := fun A D => ENNReal.ofReal 25 * Y L β A D ^ 2) fun A D =>
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hf A D)) _).trans_eq (mul_comm _ _)).trans ?_
    rw [scale ENNReal.ofReal_ne_top]
    exact (mul_le_mul_right htwo _).trans_eq (by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 25), mul_assoc])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) =
        (eta1 L β + (⨆ θ, markVariance L β θ)) + eta2 L β by ac_rfl]
    refine (add_le_add hη₁ hη₂).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Co * entryJ L ^ 2 * entryR L ^ 2 + Co * entryJ L ^ 2 * entryR L ^ 2 := by
        exact add_le_add (le_mul_of_one_le_right (by positivity) (by nlinarith only [hR])) le_rfl
      _ ≤ _ := by
        rw [← add_mul, ← add_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (by dsimp [Cabs]; linarith only [ha₂]) (sq_nonneg _)
  · intro θ
    refine ((le_iSup (markVariance L β) θ).trans (le_add_of_nonneg_left zero_le)).trans
      (hη₁.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (by dsimp [Cabs]; linarith only [hCo, ha₂]) (sq_nonneg _)
  · exact weaken hdp hd₁ (a := 2) ha₂.le (by dsimp [Cabs]; linarith only [ha₂, hCo]) (by norm_num)
      (by rw [Real.rpow_two]; exact htwo)
  · intro k hk hk'
    exact weaken hdp hd₁ Bpos.le (by dsimp [C]; linarith only [ha₂, Bpos, hCr, hH]) (by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith) (hmom k (hk'.trans (le_max_left _ _)))
  · have hs := weighted (fun A _ => star A ^ 2) fun A _ =>
      (pow_le_pow_left₀ (dstar A).1 (dstar A).2 2).trans_eq (by norm_num)
    have hcross := weighted (fun A D => star A * star D) fun A D =>
      (mul_le_mul (dstar A).2 (dstar D).2 (dstar D).1 (by norm_num)).trans_eq (by norm_num)
    refine (add_le_add hs hcross).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, ← Real.rpow_two]
    exact weaken hdp hd₁ (by positivity) (by dsimp [C]; linarith only [ha₂, Bpos, hCr, hH]) (by norm_num) le_rfl
  · refine (row_moment hL₁ hβ hG).trans ((mul_le_mul_right htwo _).trans ?_)
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, ← Real.rpow_two]
    exact weaken hdp hd₁ (by positivity) (by dsimp [C]; linarith only [ha₂, Bpos, hCr, hH]) (by norm_num) le_rfl
  · have h := combo 0 0 (by omega) 1 (.inl rfl) _ (centred 1 (.inl rfl))
      (by norm_num : (1 + ((1/250)/8) / 2 : ℝ) ≤ 5/4)
    simp only [Auxiliary596.mk, pow_zero, one_mul, ite_true] at h
    exact h
  · have h := combo 0 0 (by omega) 2 (.inr rfl) _ (centred 2 (.inr rfl))
      (by norm_num : (1 + 3 * ((1/250)/8) / 8 : ℝ) ≤ 5/4)
    simp only [Auxiliary596.mk, pow_zero, one_mul, show (2 : ℕ) ≠ 1 by decide, ite_false, ← sub_sub] at h
    exact h
  · intro f hshift hcap hf i j hij m hm n hn
    have htest : E L β (fun A _ => finLift f A ^ 2) ≤
        ENNReal.ofReal ((2 + 4*Cr + 2*Cc) * d ^ (1/2 : ℝ)) := by
      refine (marg (fun A => finLift f A ^ 2)).1.trans ((mul_le_mul_right hf (2 : N)).trans ?_)
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact weaken hdp hd₁ (a := 1) (K := 2) (by norm_num) (by linarith only [hCr, hCc])
        (by norm_num) (by rw [Real.rpow_one])
    have hmix' := hmix i j (by omega) m hm (Auxiliary274.shape f) (Auxiliary274.shape_inv f hshift)
      (fun A => (Auxiliary274.shape_le f _ hcap A).trans (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (by linarith) hGp.le))) (by rwa [Auxiliary274.volumeBiased_shape])
    have hprod := products hβ i j m n (hsq i j hij m hm) (hsq j i (by omega) m hm) (hsq i j hij n hn)
    refine ⟨combo i j hij m hm _ htest (by norm_num), ?_, grow (by norm_num) (hsq i j hij m hm),
      grow (by norm_num) hprod.1, grow (by norm_num) hprod.2⟩
    refine le_trans ?_ (weaken hdp hd₁ hCr.le (by dsimp [C]; linarith only [ha₂, Bpos, hCr, hH]) le_rfl hmix')
    apply ENNReal.div_le_div_right
    refine Auxiliary83.contactIntegral_mono hβ (F := fun A D => Auxiliary596.mk L β i j A D * finLift f D * loss L β m A D)
      (H := fun A D => Auxiliary596.mk L β i j A D * Auxiliary274.shape f D * loss L β m A D)
      ?_
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω D
    obtain ⟨x, hx⟩ := D.property.1
    obtain ⟨h0, ht⟩ := Auxiliary276.encard_ne_of_finite_nonempty (hx ▸ hω x) ⟨x, hx ▸ mem_cluster_self ω x⟩
    have he := (ENNReal.mul_le_mul_iff_right h0 ht).mp (Auxiliary274.encard_mul_shape f D.val).symm.le
    exact mul_le_mul_left (mul_le_mul_right he _) _
  · intro i j hij s p hs hp
    exact ⟨grow (by norm_num) (hLoss i (j+s-1) (by omega) p hp),
      grow (by norm_num) (hLoss i (j+p-1) (by omega) s hs)⟩

end Z6
