module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedMixedEndPairForcingBound

/-!
# The bad event for the conditional second moment

The interpolation bound controls its volume-biased probability. The first pair
marginal and the provisional variance bound transfer this estimate to the pair law.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem chebyshev_pointwise (v : ℝ≥0∞) :
    (if 2 < v then 1 else 0 : ℝ≥0∞) ≤ ENNReal.ofReal ((v.toReal - 1) ^ 2) := by
  split_ifs with hv
  · by_cases htop : v = ⊤
    · norm_num [htop]
    · have h : (2 : ℝ) < v.toReal := by
        simpa using (ENNReal.toReal_lt_toReal (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) htop).mpr hv
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (v.toReal - 2)])
  · exact zero_le

private theorem rooted_first_marginal {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    (∫⁻ p, f p.1 ∂rootedLaw L β) = volumeBiased L β f := by
  rw [lintegral_rootedLaw_eq_volumeBiased hβ]
  unfold volumeBiased
  congr 1
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
  simp only [ENNReal.tsum_set_const, ← mul_assoc, ENNReal.mul_inv_cancel
    (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' h, one_mul]

/-- Transfer an indicator through the first marginal density, using its centered square bound. -/
private theorem biased_indicator_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    {v : ℝ} (hv : 0 ≤ v) (heta : eta1 L β ≤ ENNReal.ofReal v)
    (E : Finset (Fin 6 → ℤ) → Prop) [DecidablePred E] :
    let f := finLift fun A => if E A then (1 : ℝ≥0∞) else 0
    let p := volumeBiased L β f
    volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A) * f A) ≤
      p + ENNReal.ofReal (Real.sqrt (v * p.toReal)) := by
  intro f p
  let μ := rootedLaw L β
  let := isProbabilityMeasure_rootedLaw hβ
  let g := finLift fun A => ENNReal.ofReal (attachRate L β 1 A - 1)
  let r := finLift (attachRate L β 1)
  have hf : Measurable (fun q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f q.1) :=
    (Auxiliary52.meas_finLift _).comp measurable_fst
  have hg : Measurable (fun q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => g q.1) :=
    (Auxiliary52.meas_finLift _).comp measurable_fst
  have hf_sq (A : Set (Fin 6 → ℤ)) : f A ^ 2 = f A := by
    classical
    by_cases hA : A.Finite
    · simp only [f, finLift, dite_eq_left hA]
      split_ifs <;> simp
    · simp [f, finLift, hA]
  have hp : p ≤ 1 := by
    rw [show p = ∫⁻ q, f q.1 ∂μ from (rooted_first_marginal hβ f).symm,
      ← show (∫⁻ _ : Set (Fin 6 → ℤ) × (Fin 6 → ℤ), 1 ∂μ) = 1 by
        simp [μ, measure_univ]]
    apply lintegral_mono
    intro q
    classical
    simp only [f, finLift]
    split_ifs <;> simp
  have hg_sq : (∫⁻ q, g q.1 ^ 2 ∂μ) ≤ ENNReal.ofReal v := by
    rw [rooted_first_marginal hβ (fun A => g A ^ (2 : ℕ))]
    refine le_trans ?_ heta
    rw [eta1, hmean, volumeBiased, volumeBiased]
    apply ENNReal.div_le_div_right
    apply lintegral_mono
    intro ω
    refine mul_le_mul_right ?_ _
    classical
    by_cases hA : (cluster ω 0).Finite
    · simp only [g, finLift, dite_eq_left hA]
      let x := attachRate L β 1 hA.toFinset - 1
      change ENNReal.ofReal x ^ 2 ≤ ENNReal.ofReal (x ^ 2)
      by_cases hx : 0 ≤ x
      · rw [ENNReal.ofReal_pow hx]
      · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx)]
    · simp [g, finLift, hA]
  have hpoint (A : Set (Fin 6 → ℤ)) :
      ENNReal.ofReal (r A) * f A ≤ f A + g A * f A := by
    have hfactor : (1 + g A) * f A = f A + g A * f A := by
      rw [add_mul, one_mul]
    rw [← hfactor]
    refine mul_le_mul_left ?_ _
    classical
    by_cases hA : A.Finite
    · simp only [r, g, finLift, dite_eq_left hA]
      let x := attachRate L β 1 hA.toFinset
      change ENNReal.ofReal x ≤ 1 + ENNReal.ofReal (x - 1)
      by_cases hx : 1 ≤ x
      · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hx)]
        rw [show 1 + (x - 1) = x by ring]
      · exact (ENNReal.ofReal_le_ofReal (le_of_not_ge hx)).trans (by simp)
    · simp [r, finLift, hA]
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
    hg.aemeasurable hf.aemeasurable
  simp only [← ENNReal.rpow_natCast, Nat.cast_ofNat] at hf_sq
  simp only [Pi.mul_apply, hf_sq] at hCS
  have hcorr : (∫⁻ q, g q.1 * f q.1 ∂μ) ≤ ENNReal.ofReal (Real.sqrt (v * p.toReal)) := by
    have hV := mul_le_mul'
      (ENNReal.rpow_le_rpow (by simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat] using hg_sq)
        (by norm_num : 0 ≤ (1 / 2 : ℝ)))
      (le_of_eq (congrArg (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) (rooted_first_marginal hβ f)))
    refine hCS.trans (hV.trans_eq ?_)
    have hcast : ENNReal.ofReal v * p = ENNReal.ofReal (v * p.toReal) := by
      rw [ENNReal.ofReal_mul hv,
        ENNReal.ofReal_toReal (hp.trans_lt (by norm_num : (1 : ℝ≥0∞) < ⊤)).ne]
    change ENNReal.ofReal v ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) = _
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)), hcast,
      Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hv ENNReal.toReal_nonneg)
        (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  rw [← rooted_first_marginal hβ (fun A => ENNReal.ofReal (r A) * f A)]
  refine (lintegral_mono (μ := μ) fun q => hpoint q.1).trans ?_
  rw [lintegral_add_left hf, rooted_first_marginal hβ f]
  exact add_le_add_right hcorr p

private theorem bad_event_scale {d C H : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    {p : ℝ≥0∞} (hp : p ≤ ENNReal.ofReal ((C * H * d ^ (3 / 10 : ℝ)) ^ 2)) :
    p + ENNReal.ofReal (Real.sqrt (2 * d * p.toReal)) ≤
      ENNReal.ofReal (((C * H) ^ 2 + Real.sqrt (2 * (C * H) ^ 2)) * d ^ (3 / 5 : ℝ)) := by
  have hpow : (d ^ (3 / 10 : ℝ)) ^ (2 : ℕ) = d ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    norm_num
  rw [mul_pow, hpow] at hp
  let a := (C * H) ^ 2
  let q := d ^ (3 / 5 : ℝ)
  have ha : 0 ≤ a := sq_nonneg _
  have hq : 0 ≤ q := Real.rpow_nonneg hd.le _
  have hdq : d ≤ q := by
    simpa [q] using Real.rpow_le_rpow_of_exponent_ge hd hd1 (show (3 / 5 : ℝ) ≤ 1 by norm_num)
  have hpr : p.toReal ≤ a * q := by
    change p ≤ ENNReal.ofReal (a * q) at hp
    rw [← ENNReal.toReal_ofReal (mul_nonneg ha hq)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  have hrad : 2 * d * p.toReal ≤ (2 * a) * q ^ 2 := calc
    _ ≤ (2 * q) * (a * q) :=
      mul_le_mul (by linarith) hpr ENNReal.toReal_nonneg (by positivity)
    _ = _ := by ring
  have hs := Real.sqrt_le_sqrt hrad
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * a), Real.sqrt_sq hq] at hs
  exact (add_le_add hp (ENNReal.ofReal_le_ofReal hs)).trans_eq (by
    rw [← ENNReal.ofReal_add (mul_nonneg ha hq) (mul_nonneg (Real.sqrt_nonneg _) hq)]
    congr 1
    ring)

set_option linter.unusedVariables false in
/-- Chebyshev bound on the event that the conditional second moment exceeds two. -/
theorem conditional_second_bad_event_of_inputs
    (h_conditional_second_interpolation :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt 24 ≤ H * corrLength L βt ^ 24 →
        (∀ i : Fin 6,
          volumeBiased L βs (finLift fun A =>
              ‖iteratedDeriv 2 (fun r' : ℝ => (∫ P, Complex.exp (((inner ℝ (r' • EuclideanSpace.single i (1 : ℝ)) P : ℝ) : ℂ) * Complex.I)
              ∂(seedMeasure L βs βt A)) -
              ((phi L βt (fun l => (((r' • EuclideanSpace.single i (1 : ℝ)) l / (2 * Real.pi * corrLength L βt) : ℝ) :
              UnitAddCircle)) : ℝ) : ℂ)) 0‖ₑ ^ 2) ≤
            ENNReal.ofReal ((C * H * flowLambda L βt ^ (3 / 10 : ℝ)) ^ 2)) ∧
        volumeBiased L βs (finLift fun A =>
            ENNReal.ofReal (((seedRadialMoment L βs βt 2 A).toReal - 1) ^ 2)) ≤
          ENNReal.ofReal ((C * H * flowLambda L βt ^ (3 / 10 : ℝ)) ^ 2))
    (h_moment_generator :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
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
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∀ H : ℝ, 1 ≤ H → ∃ CH : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt 24 ≤ H * corrLength L βt ^ 24 →
        (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                  (if (2 : ℝ≥0∞) < seedRadialMoment L βs βt 2 A' then 1 else 0)) (B : Set (Fin 6 → ℤ))) A) /
          ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          volumeBiased L βs (finLift fun A =>
            if (2 : ℝ≥0∞) < seedRadialMoment L βs βt 2 A then 1 else 0) +
            ENNReal.ofReal (Real.sqrt (2 * flowLambda L βt * (volumeBiased L βs (finLift fun A =>
            if (2 : ℝ≥0∞) < seedRadialMoment L βs βt 2 A then 1 else 0)).toReal)) ∧
        volumeBiased L βs (finLift fun A =>
            if (2 : ℝ≥0∞) < seedRadialMoment L βs βt 2 A then 1 else 0) +
            ENNReal.ofReal (Real.sqrt (2 * flowLambda L βt * (volumeBiased L βs (finLift fun A =>
            if (2 : ℝ≥0∞) < seedRadialMoment L βs βt 2 A then 1 else 0)).toReal)) ≤
          ENNReal.ofReal (CH * flowLambda L βt ^ (3 / 5 : ℝ)) := by
  classical
  obtain ⟨C, hinterp⟩ := h_conditional_second_interpolation δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c, hc, Ct, hCt, Cw, _, Ca, _, Lw, hwindow⟩ :=
    h_stopped_scale_window 2 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_log_rangeCount Ct)
  intro H hH
  obtain ⟨Li, hi⟩ := hinterp H hH
  refine ⟨(C * H) ^ 2 + Real.sqrt (2 * (C * H) ^ 2), max (max 1 N) (max Lw Li), ?_⟩
  intro L hL T hhist βt ht hentry hstop βs htime hmoment
  have hL1 : 1 ≤ L := by omega
  obtain ⟨_, hwin, hdata⟩ := hwindow L (by omega) T hhist
  obtain ⟨_, _, _, hlocal, βs', _, hhalf', htime'⟩ := hwin βt ht hentry hstop
  have hentry_large : Ct < entryS0 L := by
    have hlog := hN L (by omega)
    rw [entryS0_eq]
    nlinarith [sq_nonneg (Real.log (rangeCount L))]
  have hentry_pos : 0 < entryS0 L := hCt.trans hentry_large
  have htHalf : entryS0 L / 2 ≤ flowTime L βt := by linarith
  have htData := hdata βt ht htHalf hstop
  have htReal : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by simpa using ht
  let d := flowLambda L βt
  have hd : 0 < d := flowLambda_pos hL1 (by linarith only [htData.1]) htReal
  have hd1 : d < 1 := by
    by_contra! hd'
    have hle : flowTime L βt * d ≤ Ct := (le_div_iff₀ hd).mp htData.2.2.1
    have htpos := hentry_pos.trans_le hentry
    nlinarith [mul_nonneg htpos.le (sub_nonneg.mpr hd')]
  have hlag : 0 < 2 * Real.log (1 / d) := by
    exact mul_pos (by norm_num) (Real.log_pos ((lt_div_iff₀ hd).mpr (by simpa using hd1)))
  have hsHalf : entryS0 L / 2 ≤ flowTime L βs := by rw [htime, ← htime']; exact hhalf'
  have hstTime : flowTime L βs < flowTime L βt := by
    rw [htime]
    exact sub_lt_self _ hlag
  have hsχ : susceptibility L βs ≠ ⊤ := by
    intro htop
    rw [flowTime_coe, htop, ENNReal.toReal_top, Real.log_zero] at hsHalf
    linarith
  have hst : βs ≤ βt := by
    by_contra! hlt
    exact hstTime.not_ge (Auxiliary269.time_mono hlt.le hsχ)
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hsReal : ENNReal.ofReal (βs : ℝ) < criticalIntensity L := by simpa using hs
  have hsStop := hstTime.le.trans hstop
  have hsData := hdata βs hs hsHalf hsStop
  have hsLambda := flowLambda_pos hL1 (by linarith only [hsData.1]) hsReal
  have hG : 0 < flowG L βs :=
    (mul_pos hc (Real.rpow_pos_of_pos hsLambda _)).trans_le hsData.2.2.2.1
  have hwindowLambda : flowLambda L βs ≤ 2 * d :=
    (hlocal βs hst (by rw [htime]; linarith)).1
  have hpb := (hhist.1.2.2.2 βs βs.coe_nonneg hsReal hsHalf hsStop).2.2.2.1
  have heta : eta1 L βs ≤ ENNReal.ofReal (2 * d) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hwindowLambda)
    rw [Real.toNNReal_coe] at hpb
    exact le_trans (le_add_right (le_add_right le_rfl)) hpb
  let E (A : Finset (Fin 6 → ℤ)) := (2 : ℝ≥0∞) < seedRadialMoment L βs βt 2 A
  let f := finLift fun A => if E A then (1 : ℝ≥0∞) else 0
  let q := ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)
  obtain ⟨_, hmean, hmarg, _⟩ := h_moment_generator L hL1 βs hs
  constructor
  · -- The inner lift restricts the same indicator to finite second endpoints.
    calc
      _ ≤ (rootBracket L βs (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f A)) / q := by
          apply ENNReal.div_le_div_right
          apply Auxiliary274.rootBracket_mono
          intro ω A
          apply tsum_le_tsum
          intro B
          refine mul_le_mul_right ?_ _
          by_cases hA : A.Finite <;> by_cases hB : (B : Set (Fin 6 → ℤ)).Finite <;>
            simp [f, E, finLift, hA, hB]
      _ = volumeBiased L βs (fun A => ENNReal.ofReal (finLift (attachRate L βs 1) A) * f A) := by
          rw [hmarg f]
          have hq : q ≠ 0 := (ENNReal.ofReal_pos.mpr
            (mul_pos hG (pow_pos (chiReal_pos hsReal) _))).ne'
          change (q * _) / q = _
          rw [mul_comm q, ENNReal.mul_div_cancel_right hq ENNReal.ofReal_ne_top]
      _ ≤ _ := biased_indicator_bound hs hmean (by positivity : 0 ≤ 2 * d) heta E
  · apply bad_event_scale hd hd1.le
    refine le_trans ?_ (hi L (by omega) T hhist βt ht hentry hstop βs htime hmoment).2
    rw [volumeBiased, volumeBiased]
    apply ENNReal.div_le_div_right
    apply lintegral_mono
    intro ω
    refine mul_le_mul_right ?_ _
    by_cases hA : (cluster ω 0).Finite
    · simpa only [finLift, dite_eq_left hA] using
        chebyshev_pointwise (seedRadialMoment L βs βt 2 hA.toFinset)
    · simp [finLift, hA]

end Z6

end
