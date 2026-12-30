module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Model.CriticalFinite
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.DyadicAttachmentRowMassOfInputsAux
import Z6.Proofs.DyadicTwoSourceMajorantsAux
import Z6.Proofs.DyadicTwoSourceMajorantsAux3
import Z6.Proofs.EntryEarlyWindowRowsAndHeightOfInputsV2Aux
import Z6.Proofs.EntryEarlyWindowRowsAndHeightOfInputsV2Aux2
public import Z6.Proofs.RootedTestRefinedTreeNormAux

/-! # Early-window rows and height: the two-source clause -/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2619

set_option linter.unusedVariables false in
/-- The two-source clause at one intensity of the lookback window. -/
theorem two_source {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {W cSrc ς Cb C A0 A1 Csrc P : ℝ} (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hCC : 256 * cSrc * (1 + A0 * (1 : ℝ) ^ (-ς / 4) + A1) ≤ C)
    (hj : 0 < entryJ L) (hj1 : entryJ L ≤ 1) (hj4 : entryJ L ≤ 1 / 4)
    (hjW6 : entryJ L ≤ Real.exp (-(6 * W)))
    (hblock :
        let x := chiReal L β
        let v₀ := entryJ L ^ W
        let x₀ := v₀ * x
        ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
          (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y) ∧
          let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
            (twoPointOff L (B y) U u v).toReal
          let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
          let H := Real.log (1 / entryJ L)
          let a := fun U u v y => if τ U u v y = 0 then 0
            else min ((H ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
          let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
          let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
          ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
          let major := fun u v y => Csrc * H ^ 4 * markedKernel L (B y) (v - u)
          (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
            (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
              ENNReal.ofReal (Csrc * entryJ L ^ P)) ∧
          (∀ (U : Finset (Fin 6 → ℤ)) u v,
            AEMeasurable (fun y => err U u y v) (volume.restrict (Icc x₀ x))) ∧
          (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
            0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
            b U u v y ≤ major u v y + err U u y v ∧
            σ U u v y ≤ τ U u v y / (y * H ^ 2) + major u v y + err U u y v) ∧
          (∀ z ∈ Set.Icc x₀ x,
            ∃ k : (Fin 6 → ℤ) → ℝ, (∀ v, 0 ≤ k v) ∧
              eLpNorm k 1 Measure.count + scaledNorm L (B z) 2 k ≤
                ENNReal.ofReal (Csrc * H ^ 4 * z) ∧
              ∀ l ∈ Set.Icc (max x₀ (z / 2)) z, ∀ (U : Finset (Fin 6 → ℤ)) u v,
              let good := fun y => b U u v y * (major u v y / (major u v y + err U u y v))
              let block := ∫ y in l..z, E U u v y * b U u v y
              IntervalIntegrable (fun y => E U u v y * b U u v y) volume l z ∧
              IntervalIntegrable (fun y => E U u v y * good y) volume l z ∧
              0 ≤ block ∧ block ≤ 2 * (τ U u v z - τ U u v l) ∧
              2 * (τ U u v z - τ U u v l) ≤ 2 * τ U u v z ∧
              (∫ y in l..z, E U u v y * good y) ≤ k (v - u)))
    (hkey : ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L → γ ≤ β →
      Cb * entryR L ≤ flowTime L γ →
      entryJ L ^ W * chiReal L β ≤ chiReal L γ → chiReal L γ ≤ chiReal L β →
      0 < corrLength L γ ∧
      corrLength L β ^ 2 ≤ 2 * (chiReal L β / chiReal L γ) * corrLength L γ ^ 2 ∧
      scaledNorm L γ 3 (fun x => min (markedKernel L γ x) ‖∫ θ in {θ : UnitAddTorus (Fin 6) |
          torusFreqNorm θ * corrLength L γ ≤ entryJ L ^ (-(1/8) : ℝ)},
          markedKernelHat L γ θ * conj (mFourier x θ)‖) ≤
        ENNReal.ofReal (A0 * entryJ L ^ (-ς / 8)) ∧
      scaledNorm L γ 2 (fun x => markedKernel L γ x - min (markedKernel L γ x)
          ‖∫ θ in {θ : UnitAddTorus (Fin 6) |
          torusFreqNorm θ * corrLength L γ ≤ entryJ L ^ (-(1/8) : ℝ)},
          markedKernelHat L γ θ * conj (mFourier x θ)‖) ≤
        ENNReal.ofReal (A1 * entryJ L ^ (7 / 100 : ℝ))) :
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
        ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u) := by
  intro χ d qPart x₀ atχ hatχ H τ coeff source factor
  have hH0 : 0 ≤ Real.log (1 / entryJ L) := Real.log_nonneg (by rw [le_div_iff₀ hj]; linarith)
  have hβc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ0 : 0 < χ := chiReal_pos hβc
  have hjW : entryJ L ^ W ≤ 1 := Real.rpow_le_one hj.le hj1 hW.le
  have hx0 : 0 < x₀ := mul_pos (Real.rpow_pos_of_pos hj _) hχ0
  have hx0χ : x₀ ≤ χ := mul_le_of_le_one_left hχ0.le hjW
  obtain ⟨Bc, -, hBcont, hBfacts, hrest⟩ := hblock
  have hcrit : (β : ℝ) < (criticalIntensity L).toReal :=
    ENNReal.toReal_strict_mono (criticalIntensity_lt_top L hL1).ne hβ
  have hchart : ∀ s ∈ Set.Icc x₀ χ, atχ s = Bc s := by
    intro s hs'
    obtain ⟨h1, h2, -⟩ := hatχ s hs'
    obtain ⟨h3, h4⟩ := hBfacts s hs'
    have hinj := (Auxiliary745.chi_strictMonoOn hL1).1.injOn
    exact NNReal.coe_injective (hinj ⟨(atχ s).coe_nonneg,
      (NNReal.coe_le_coe.mpr h1).trans_lt hcrit⟩
      ⟨(Bc s).coe_nonneg, (NNReal.coe_le_coe.mpr h3).trans_lt hcrit⟩ (h2.trans h4.symm))
  -- the history times
  have htime : ∀ s ∈ Set.Icc x₀ χ,
      (atχ s : ℝ≥0∞) < criticalIntensity L ∧ 0 < s ∧
      Real.log χ - Real.log s ≤ W * Real.log (1 / entryJ L) := by
    intro s hs'
    obtain ⟨hab, -, -⟩ := hatχ s hs'
    exact ⟨lt_of_le_of_lt (by exact_mod_cast hab) hβ, hx0.trans_le hs'.1,
      Auxiliary2527.gap_le hχ0 hj hs'.1⟩
  -- the scale comparison and the split at the history times
  have key : ∀ s ∈ Set.Icc x₀ χ,
      0 < corrLength L (atχ s) ∧
      corrLength L β ^ 2 ≤ 2 * (χ / s) * corrLength L (atχ s) ^ 2 ∧
      scaledNorm L (atχ s) 3 (qPart 0 (atχ s)) ≤ ENNReal.ofReal (A0 * d ^ (-ς / 8)) ∧
      scaledNorm L (atχ s) 2 (qPart 1 (atχ s)) ≤ ENNReal.ofReal (A1 * d ^ (7 / 100 : ℝ)) := by
    intro s hs'
    obtain ⟨hab, hchi, hRs⟩ := hatχ s hs'
    have h := hkey (atχ s) (htime s hs').1 hab hRs (by rw [hchi]; exact hs'.1)
      (by rw [hchi]; exact hs'.2)
    rw [hchi] at h
    exact h
  -- measurability along the history
  have hφ : AEMeasurable atχ (volume.restrict (Set.Icc x₀ χ)) :=
    (hBcont.aemeasurable measurableSet_Icc).congr
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs' => (hchart s hs').symm)
  have hmeasQ : ∀ i x, AEMeasurable (fun s => qPart i (atχ s) x)
      (volume.restrict (Set.Icc x₀ χ)) := fun i x =>
    (Auxiliary2619.meas_qPart L (d ^ (-(1/8) : ℝ)) i x).comp_aemeasurable hφ
  have hmeasC : ∀ A x y, AEMeasurable (fun r => coeff r A x y)
      (volume.restrict (Set.Icc x₀ χ)) := fun A x y => Auxiliary2619.aemeas_coeff hφ H A x y
  have hmeasSrc : ∀ A x y, AEMeasurable (fun r => source r A x y)
      (volume.restrict (Set.Icc x₀ χ)) := fun A x y => Auxiliary2619.aemeas_source hφ H A x y
  have hσ : ∀ r ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ sigmaOff L (atχ r) A x y := by
    intro r hr A x y
    have hmono : MonotoneOn (fun b : ℝ => (twoPointOff L b.toNNReal A x y).toReal)
        (Set.Ici 0) := fun a _ b _ hab =>
      ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)
        (Auxiliary2098.twoPointOff_mono L (Real.toNNReal_le_toNNReal hab) A x y)
    have hc : ENNReal.ofReal ((atχ r : ℝ)) < criticalIntensity L := by
      simpa using (htime r hr).1
    exact div_nonneg hmono.derivWithin_nonneg (mul_nonneg (flowG_nonneg hc) (sq_nonneg _))
  have hcoeff : ∀ r ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ coeff r A x y ∧ coeff r A x y ≤ (H ^ 2)⁻¹ := by
    intro r hr A x y
    have hr0 : 0 < r := hx0.trans_le hr.1
    have hτ0 : 0 ≤ τ r A x y := ENNReal.toReal_nonneg
    by_cases h0 : τ r A x y = 0
    · simp only [coeff, h0, ite_true]
      exact ⟨le_rfl, by positivity⟩
    · simp only [coeff, h0, ite_false]
      exact ⟨le_min (inv_nonneg.mpr (sq_nonneg _)) (div_nonneg (mul_nonneg hr0.le
        (hσ r hr A x y)) hτ0), min_le_left _ _⟩
  have hconjA : ∀ s ∈ Set.Icc x₀ χ, ∀ A x y,
      IntervalIntegrable (fun r => coeff r A x y / r) volume s χ := by
    intro s hs' A x y
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs'.2]
    have hsub : Set.Icc s χ ⊆ Set.Icc x₀ χ := Set.Icc_subset_Icc_left hs'.1
    have : IsFiniteMeasure (volume.restrict (Set.Icc s χ)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    refine Integrable.of_bound ?_ ((H ^ 2)⁻¹ / x₀) ?_
    · exact (((hmeasC A x y).div aemeasurable_id).mono_measure
        (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hr' := hsub hr
      have hr0 : 0 < r := hx0.trans_le hr'.1
      obtain ⟨h1, h2⟩ := hcoeff r hr' A x y
      rw [Real.norm_of_nonneg (div_nonneg h1 hr0.le)]
      calc coeff r A x y / r ≤ (H ^ 2)⁻¹ / r := div_le_div_of_nonneg_right h2 hr0.le
        _ ≤ (H ^ 2)⁻¹ / x₀ := div_le_div_of_nonneg_left (by positivity) hx0 hr'.1
  have hconjB : ∀ s ∈ Set.Icc x₀ χ, ∀ x : Fin 6 → ℤ,
      IntegrableOn (fun θ => markedKernelHat L (atχ s) θ * conj (mFourier x θ))
        {θ | torusFreqNorm θ * corrLength L (atχ s) ≤ d ^ (-(1/8) : ℝ)} := by
    intro s hs' x
    have hcont : Continuous (fun θ => markedKernelHat L (atχ s) θ * conj (mFourier x θ)) :=
      (Auxiliary2527.continuous_hat (htime s hs').1).mul
        (Complex.continuous_conj.comp (mFourier x).continuous)
    exact (hcont.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn
  have hmF : ∀ A x y, AEMeasurable (fun s => factor s A x y)
      (volume.restrict (Set.Icc x₀ χ)) := by
    intro A x y
    have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hx0χ).mp
      (hconjA x₀ ⟨le_rfl, hx0χ⟩ A x y)
    rw [← Set.uIcc_of_le hx0χ] at hI
    have hcont := intervalIntegral.continuousOn_primitive_interval_left hI
    rw [Set.uIcc_of_le hx0χ] at hcont
    exact (Real.continuous_exp.comp_continuousOn hcont).aemeasurable measurableSet_Icc
  -- the integrating factor is at most two
  have hlog2 : 0 < Real.log (1 / (2 * entryJ L)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  have hKle : (H ^ 2)⁻¹ ≤ (Real.log (1 / (2 * entryJ L)) ^ 2)⁻¹ := by
    apply inv_anti₀ (pow_pos hlog2 2)
    apply pow_le_pow_left₀ hlog2.le
    exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le hj (by linarith))
  have hfactor : ∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 < factor s A x y ∧ factor s A x y ≤ 2 := by
    intro s hs' A x y
    have hs0 : 0 < s := hx0.trans_le hs'.1
    refine ⟨Real.exp_pos _, ?_⟩
    refine Auxiliary2527.factor_le_two (f := fun r => coeff r A x y / r) hs0 hs'.2 hW hj hj4 hjW6
      (hconjA s hs' A x y) (fun r hr => ?_) (Auxiliary2527.gap_le hχ0 hj hs'.1)
    have hr' : r ∈ Set.Icc x₀ χ := ⟨hs'.1.trans hr.1, hr.2⟩
    exact div_le_div_of_nonneg_right ((hcoeff r hr' A x y).2.trans hKle)
      (hx0.trans_le hr'.1).le
  -- the block input of the source-block bounds, through the chart
  obtain ⟨errB, -, -, hbnds, hzs⟩ := hrest
  let cf (φ : ℝ → ℝ≥0) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (r : ℝ) : ℝ :=
    if (twoPointOff L (φ r) A x y).toReal = 0 then 0 else
      min ((Real.log (1 / entryJ L) ^ 2)⁻¹)
        (r * sigmaOff L (φ r) A x y / (twoPointOff L (φ r) A x y).toReal)
  have hcf : ∀ r ∈ Set.Icc x₀ χ, ∀ A x y, cf atχ A x y r = cf Bc A x y r := by
    intro r hr A x y
    simp only [cf]
    rw [hchart r hr]
  have hS0 : ∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ source s A x y := by
    intro s hs' A x y
    have h := (hbnds A x y s hs').1
    show 0 ≤ sigmaOff L (atχ s) A x y - cf atχ A x y s * (twoPointOff L (atχ s) A x y).toReal / s
    rw [hcf s hs' A x y, hchart s hs']
    exact h
  have hFS : ∀ s ∈ Set.Icc x₀ χ, ∀ A x y, factor s A x y * source s A x y =
      Real.exp (∫ w in s..χ, cf Bc A x y w / w) *
        (sigmaOff L (Bc s) A x y - cf Bc A x y s * (twoPointOff L (Bc s) A x y).toReal / s) := by
    intro s hs' A x y
    have hint : (∫ w in s..χ, cf atχ A x y w / w) = ∫ w in s..χ, cf Bc A x y w / w := by
      refine intervalIntegral.integral_congr (fun w hw => ?_)
      rw [Set.uIcc_of_le hs'.2] at hw
      rw [hcf w ⟨hs'.1.trans hw.1, hw.2⟩ A x y]
    have h1 : factor s A x y = Real.exp (∫ w in s..χ, cf atχ A x y w / w) := rfl
    have h2 : source s A x y = sigmaOff L (atχ s) A x y -
        cf atχ A x y s * (twoPointOff L (atχ s) A x y).toReal / s := rfl
    rw [h1, h2, hint, hcf s hs' A x y, hchart s hs']
  have hblk : ∀ z ∈ Set.Icc x₀ χ, ∀ A x y,
      IntervalIntegrable (fun s => factor s A x y * source s A x y) volume
        (max x₀ (z / 2)) z ∧
      (∫ s in (max x₀ (z / 2))..z, factor s A x y * source s A x y) ≤ 2 * τ z A x y := by
    intro z hz A x y
    have hlz : max x₀ (z / 2) ≤ z := max_le hz.1 (by linarith [hx0.trans_le hz.1])
    obtain ⟨kk, -, -, hl⟩ := hzs z hz
    obtain ⟨hI, -, -, hle, hle2, -⟩ := hl (max x₀ (z / 2)) ⟨le_rfl, hlz⟩ A x y
    have hsub : ∀ s ∈ Set.uIcc (max x₀ (z / 2)) z, s ∈ Set.Icc x₀ χ := by
      intro s hs'
      rw [Set.uIcc_of_le hlz] at hs'
      exact ⟨(le_max_left _ _).trans hs'.1, hs'.2.trans hz.2⟩
    have hEq : Set.EqOn (fun s => Real.exp (∫ w in s..χ, cf Bc A x y w / w) *
        (sigmaOff L (Bc s) A x y - cf Bc A x y s * (twoPointOff L (Bc s) A x y).toReal / s))
        (fun s => factor s A x y * source s A x y) (Set.uIcc (max x₀ (z / 2)) z) :=
      fun s hs' => (hFS s (hsub s hs') A x y).symm
    have hτz : τ z A x y = (twoPointOff L (Bc z) A x y).toReal := by
      simp only [τ]
      rw [hchart z hz]
    refine ⟨(intervalIntegrable_congr (hEq.mono Set.uIoc_subset_uIcc)).mp hI, ?_⟩
    rw [← intervalIntegral.integral_congr hEq, hτz]
    exact hle.trans hle2
  have hq : ∀ i s x, s ∈ Set.Icc x₀ χ →
      0 ≤ qPart i (atχ s) x ∧ qPart i (atχ s) x ≤ markedKernel L (atχ s) x := by
    intro i s x hs'
    have hk0 : 0 ≤ markedKernel L (atχ s) x := Auxiliary2527.kernel_nonneg L (atχ s) x
    have hl : 0 ≤ min (markedKernel L (atχ s) x) ‖∫ θ in {θ : UnitAddTorus (Fin 6) |
        torusFreqNorm θ * corrLength L (atχ s) ≤ d ^ (-(1/8) : ℝ)},
        markedKernelHat L (atχ s) θ * conj (mFourier x θ)‖ := le_min hk0 (norm_nonneg _)
    simp only [qPart]
    split_ifs
    · exact ⟨hl, min_le_left _ _⟩
    · exact ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_self _ hl⟩
  refine ⟨hconjA, hconjB, ?_⟩
  exact Auxiliary2619.core_j (L := L) (β := β) (atχ := atχ) (qPart := qPart) (H := fun _ => H)
    (τ := τ) (source := source) (factor := factor)
    hcSrc hς hA0 hA1 hCC hχ0 hx0 hj (fun s hs' => (htime s hs').1)
    (fun s _ => ⟨hH0, by show Real.log (1 / entryJ L) ≤ 2 * Real.log (1 / entryJ L); linarith⟩)
    hq (fun s hs' => ⟨(key s hs').1, (key s hs').2.1⟩)
    (fun s hs' => (key s hs').2.2.1) (fun s hs' => (key s hs').2.2.2)
    hmeasQ aemeasurable_const hmeasSrc hmF hfactor hS0 hblk

set_option linter.unusedVariables false in
/-- The scale comparison and the split at a history time `γ` of the lookback window: the history
clause of the coarse inputs (at lookback `K' = Klook + W`), the early envelope and the early tail
at lookback `K'`. -/
theorem key_at {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {W Klook K' Cb c C2 dd ς Cenv Crow D₁ : ℝ} (hW : 0 < W) (hKlook : 0 ≤ Klook)
    (hK' : K' = Klook + W) (hdd0 : 0 < dd) (hdd1 : dd ≤ 1 / 10) (hdde : 2 * dd ≤ ς)
    (hCenv : 0 < Cenv) (hCrow : 0 < Crow)
    (hj : 0 < entryJ L) (hj1 : entryJ L ≤ 1)
    (hsmall : C2 * entryJ L * Real.log (1 / entryJ L) ≤ 1 / 2)
    (hR : Cb * entryR L ≤ flowTime L β) (hlo : entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤
      flowTime L β) (hhi : flowTime L β ≤ entryS0 L)
    (hhist : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let H := Real.log (1 / entryJ L)
        ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
          |flowTime L β - flowTime L γ| ≤ K' * H →
          let r := chiReal L γ / chiReal L β
          0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
          c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C2 * entryJ L ∧
          |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C2 * entryJ L * H ∧
          |flowG L γ / flowG L β - 1| ≤ C2 * entryJ L * H)
    (henv : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - K' * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
      ∀ θ : UnitAddTorus (Fin 6),
        (markedKernelHat L β θ).re ≤ Cenv * ((1 + w θ) ^ (-4 + dd) + j ^ (1 - dd)))
    (htail : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - K' * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
      let tail (cut : ℝ) := ∫⁻ θ in {θ | cut < w θ},
        ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
      tail (2 * j ^ (-(3 / 20) : ℝ)) ≤ ENNReal.ofReal (Crow * j ^ (14 / 100 : ℝ)) ∧
      tail (j ^ (-(1 / 8) : ℝ)) ≤ ENNReal.ofReal (Crow * j ^ (14 / 100 : ℝ)))
    (hprof : ∀ (L : ℕ) (β : ℝ≥0), 0 < corrLength L β →
      eLpNorm (Auxiliary344.profile (corrLength L β) (-2 - dd)) (ENNReal.ofReal (3 / 2))
        (nuMeasure L β) ≤ ENNReal.ofReal D₁) :
    ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L → γ ≤ β →
      Cb * entryR L ≤ flowTime L γ →
      entryJ L ^ W * chiReal L β ≤ chiReal L γ → chiReal L γ ≤ chiReal L β →
      0 < corrLength L γ ∧
      corrLength L β ^ 2 ≤ 2 * (chiReal L β / chiReal L γ) * corrLength L γ ^ 2 ∧
      scaledNorm L γ 3 (fun x => min (markedKernel L γ x) ‖∫ θ in {θ : UnitAddTorus (Fin 6) |
          torusFreqNorm θ * corrLength L γ ≤ entryJ L ^ (-(1/8) : ℝ)},
          markedKernelHat L γ θ * conj (mFourier x θ)‖) ≤
        ENNReal.ofReal (Cenv * (17 * 2 ^ (2 * dd)) * D₁ * entryJ L ^ (-ς / 8)) ∧
      scaledNorm L γ 2 (fun x => markedKernel L γ x - min (markedKernel L γ x)
          ‖∫ θ in {θ : UnitAddTorus (Fin 6) |
          torusFreqNorm θ * corrLength L γ ≤ entryJ L ^ (-(1/8) : ℝ)},
          markedKernelHat L γ θ * conj (mFourier x θ)‖) ≤
        ENNReal.ofReal (Real.sqrt Crow * entryJ L ^ (7 / 100 : ℝ)) := by
  intro γ hb hγβ hRs hs1 hs2
  have hH0 : 0 ≤ Real.log (1 / entryJ L) := Real.log_nonneg (by rw [le_div_iff₀ hj]; linarith)
  have hK'0 : 0 ≤ K' := by rw [hK']; linarith
  have hdiag := hhist β hβ hR hhi β hβ hR hhi (by
    rw [sub_self, abs_zero]; exact mul_nonneg hK'0 hH0)
  have hχ0 : 0 < chiReal L β := hdiag.2.1
  have hs0 : 0 < chiReal L γ := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hj _) hχ0) hs1
  have hgap : Real.log (chiReal L β) - Real.log (chiReal L γ) ≤
      W * Real.log (1 / entryJ L) := Auxiliary2527.gap_le hχ0 hj hs1
  have hle : Real.log (chiReal L γ) ≤ Real.log (chiReal L β) := Real.log_le_log hs0 hs2
  have hft : flowTime L γ = Real.log (chiReal L γ) := rfl
  have hfl : flowTime L β = Real.log (chiReal L β) := rfl
  have hKW : K' * Real.log (1 / entryJ L) =
      Klook * Real.log (1 / entryJ L) + W * Real.log (1 / entryJ L) := by rw [hK']; ring
  have hftlo : entryS0 L / 32 - K' * Real.log (1 / entryJ L) ≤ flowTime L γ := by
    rw [hft]
    linarith
  have hfthi : flowTime L γ ≤ entryS0 L := by
    rw [hft]
    linarith
  have hγγ := hhist γ hb hRs hfthi γ hb hRs hfthi (by
    rw [sub_self, abs_zero]; exact mul_nonneg hK'0 hH0)
  have hξγ : 0 < corrLength L γ := Real.sqrt_pos.mpr hγγ.2.2.2.1
  have hβγ := hhist β hβ hR hhi γ hb hRs hfthi (by
    rw [hft, hfl, abs_of_nonneg (sub_nonneg.mpr hle)]
    nlinarith [mul_nonneg hKlook hH0])
  obtain ⟨-, -, -, hXβ, -, -, hxi, -⟩ := hβγ
  rw [div_div] at hxi
  have hX := Auxiliary2527.xi_compare hXβ.le hs0 hχ0 hsmall hxi
  have hξ : corrLength L β ^ 2 ≤ 2 * (chiReal L β / chiReal L γ) * corrLength L γ ^ 2 := by
    rw [corrLength, corrLength, Real.sq_sqrt hXβ.le, Real.sq_sqrt hγγ.2.2.2.1.le]
    exact hX
  have hsp := Auxiliary2619.split_j hL1 hb hdd0 hdd1 hdde hCenv hCrow hj hj1
    (henv γ hb hftlo hfthi) (htail γ hb hftlo hfthi).2 (hprof L γ hξγ)
  exact ⟨hξγ, hξ, hsp.1, hsp.2⟩

end Auxiliary2619
end Z6
