module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Defs.Sec5
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Foundations.FlowVariables
import Z6.Proofs.CommonBoundaryShellContactRateComparisonAux

/-!
# Future-volume moments on the common-boundary cutoff

The exterior formula extends the comparison to all smaller seeds in the cutoff.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary101.CommonBoundaryShellContact

private theorem shell_integral_compare {a b B e : ℝ} {t speed J : ℝ → ℝ}
    (hab : a ≤ b) (hJ : IntervalIntegrable J volume a b)
    (ht : ∀ u ∈ Icc a b, HasDerivAt t (speed u) u)
    (hs : ∀ u ∈ Icc a b, 0 ≤ speed u ∧ speed u ≤ B)
    (hpoint : ∀ u ∈ Icc a b, 0 ≤ J u ∧ J u ≤ e * speed u) :
    0 ≤ ∫ u in a..b, J u ∧ (∫ u in a..b, J u) ≤ e * (t b - t a) := by
  have hderiv : IntervalIntegrable (deriv t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    apply Measure.integrableOn_of_bounded (M := B) measure_Icc_lt_top.ne
      (measurable_deriv t).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [(ht u hu).deriv, Real.norm_eq_abs, abs_of_nonneg (hs u hu).1]
    exact (hs u hu).2
  have hint : IntervalIntegrable speed volume a b := hderiv.congr (by
    rw [uIoc_of_le hab]
    exact fun u hu => (ht u (Ioc_subset_Icc_self hu)).deriv)
  have hclock := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by simpa only [uIcc_of_le hab] using ht) hint
  refine ⟨intervalIntegral.integral_nonneg hab fun u hu => (hpoint u hu).1, ?_⟩
  calc
    (∫ u in a..b, J u) ≤ ∫ u in a..b, e * speed u :=
      intervalIntegral.integral_mono_on hab hJ (hint.const_mul e) fun u hu => (hpoint u hu).2
    _ = _ := by rw [intervalIntegral.integral_const_mul, hclock]

private theorem shell_log_error {d : ℝ} (hd : 0 < d) :
    d * Real.log (1 / d) ≤ 2 * Real.sqrt d := by
  have hs := Real.sqrt_pos.2 hd
  have hsq := Real.sq_sqrt hd.le
  have hlog : Real.log (1 / d) = 2 * Real.log ((Real.sqrt d)⁻¹) := by
    rw [← hsq, one_div, ← inv_pow, Real.log_pow]
    norm_num
  calc
    d * Real.log (1 / d) ≤ d * (2 * (Real.sqrt d)⁻¹) := by
      rw [hlog]
      exact mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hs)]) hd.le
    _ = 2 * d / Real.sqrt d := by ring
    _ = _ := (div_eq_iff hs.ne').2 (by nlinarith only [hsq])

private theorem shell_score {t k s d E : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 4)
    (hk : 1 / 4 ≤ k) (hk' : k ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (hd : 0 < d) (hE : 0 ≤ E) (herr : |1 - t - k| ≤ E * (d * Real.log (1 / d))) :
    let z := Real.sqrt (t + k * s) - 1
    z ^ 2 ≤ 1 ∧ (s - 1) ^ 2 ≤ (288 + 128 * E ^ 2) * (z ^ 2 + d) := by
  intro z
  have hk₀ : 0 ≤ k := by linarith
  have hB : 0 ≤ t + k * s := by positivity
  have hB' : t + k * s ≤ 4 := by
    have := mul_le_mul hk' hs' hs zero_le_one
    linarith
  have hz₀ := Real.sqrt_nonneg (t + k * s)
  have hz₂ : Real.sqrt (t + k * s) ≤ 2 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hB']⟩
  have hzsq := Real.sq_sqrt hB
  have hkz : k * (s - 1) = z * (Real.sqrt (t + k * s) + 1) + (1 - t - k) := by
    dsimp [z]
    nlinarith only [hzsq]
  have herr' := herr.trans (mul_le_mul_of_nonneg_left (shell_log_error hd) hE)
  have he2 : (1 - t - k) ^ 2 ≤ 4 * E ^ 2 * d := by
    have h := pow_le_pow_left₀ (abs_nonneg _) herr' 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hd.le] at h
    nlinarith only [h]
  have hzbound : (z * (Real.sqrt (t + k * s) + 1)) ^ 2 ≤ 9 * z ^ 2 := by
    rw [mul_pow]
    have h : (Real.sqrt (t + k * s) + 1) ^ 2 ≤ (3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg z)]
  have hksq : (k * (s - 1)) ^ 2 ≤ 2 * (9 * z ^ 2 + 4 * E ^ 2 * d) := by
    rw [hkz]
    nlinarith only [he2, hzbound, sq_nonneg (z * (Real.sqrt (t + k * s) + 1) - (1 - t - k))]
  have hkbound : (s - 1) ^ 2 / 16 ≤ (k * (s - 1)) ^ 2 := by
    rw [mul_pow]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hk 2
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (s - 1))]
  constructor
  · dsimp [z]
    nlinarith only [mul_nonneg hz₀ (sub_nonneg.mpr hz₂)]
  · nlinarith only [hkbound, hksq, mul_nonneg (sq_nonneg E) (sq_nonneg z), hd.le]

private theorem shell_average_mono {L : ℕ} {b : ℝ≥0} {F H : Set Site → ℝ≥0∞}
    (h : ∀ A, A.Nonempty → F A ≤ H A) :
    volumeBiased L b F ≤ volumeBiased L b H := by
  unfold volumeBiased
  exact ENNReal.div_le_div_right (lintegral_mono fun ω => by
    gcongr
    exact h _ ⟨0, mem_cluster_self ω 0⟩) _

private theorem shell_average_add {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (F H : Set Site → ℝ≥0∞) :
    volumeBiased L b (fun A => F A + H A) = volumeBiased L b F + volumeBiased L b H := by
  simp only [volumeBiased_eq_tsum hb, ← ENNReal.add_div, ← tsum_add, mul_add]

private theorem shell_average_const {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (c : ℝ≥0∞) :
    volumeBiased L b (fun _ => c) = c := by
  rw [show (fun _ : Set Site => c) = (fun _ => c * (1 : ℝ≥0∞)) by simp,
    volumeBiased_const_mul hb]
  suffices volumeBiased L b (fun _ => 1) = 1 by rw [this, mul_one]
  unfold volumeBiased
  simp only [mul_one]
  exact ENNReal.div_self ((zero_lt_one.trans_le (one_le_susceptibility L b)).ne')
    (susceptibility_lt_top hb).ne

set_option linter.unusedVariables false in
/-- The quotient `c₀` is continued by its value one at rate zero. The dyadic fraction and its double
determine the two earlier intensities. -/
theorem common_boundary_shell_future_volume_moment_of_inputs
    (h_small_seed_intensity_and_likelihood : ∀ (C₀ : ℝ),
      (∀ q₀ : ℝ, 1 < q₀ → ∃ C : ℝ,
        ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
        1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        (βx : ℝ≥0∞) < criticalIntensity L →
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A =>
            if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal C * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q₀)) ∧
      ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ,
        ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
        1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U →
        ∀ next : List (Bond × Bool) → Option Bond,
        let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
          (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
        let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
          insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
        let cap := ⌊R⌋₊ + 1
        let N := rangeCount L * cap
        (∀ ω m e, next (run ω m) = some e →
          e ∉ (run ω m).map Prod.fst ∧ 0 < bondRate L e ∧
            (∀ x ∈ e.1, x ∉ U) ∧
            ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω m) ∧ w ∉ disc (run ω m)) →
        (∀ ω m, cap ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
        (∀ ω, next (run ω N) = none) →
        (∀ ω : Bond → Bool, (∀ e, ω e = true → 0 < bondRate L e) →
          (disc (run ω N)).ncard < cap → disc (run ω N) = clusterOff U ω u) →
        let p := fun b : ℝ≥0 => 1 - Real.exp (-((b : ℝ) * entryJ L))
        let ratio := fun T : List (Bond × Bool) =>
          (T.map fun ans => if ans.2 = true then p βx / p βy else (1 - p βx) / (1 - p βy)).prod
        (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ((clusterOff U ω u).encard : ℝ≥0∞) *
            ENNReal.ofReal (ratio (run ω N) ^ r) ∂percolationMeasure L βy) ≤
          ENNReal.ofReal C * offMoment L βy U 1 u)
    (h_future_volume_square_root_transport : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
          let integrand (b : ℝ) :=
            Real.sqrt (eta1 L b.toNNReal).toReal * (flowG L b * chiReal L b)
          let D := seedSpatialMoment L βs βt 0
          (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → D A < ⊤) ∧
          IntervalIntegrable integrand volume (βs : ℝ) (βt : ℝ) ∧
          (volumeBiased L βs (finLift fun A => ENNReal.ofReal ((Real.sqrt (D A).toReal - 1) ^ 2))) ^
              (1 / 2 : ℝ) ≤
            ENNReal.ofReal ((1 / 2) * ∫ b in (βs : ℝ)..(βt : ℝ), integrand b))
    (h_beta_difference_on_common_boundary_window : ∀ (A : ℝ) (hA : 0 < A)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let x := chiReal L β
          let d := flowLambda L β
          ∀ (r : ℝ), d ^ A ≤ r → 0 < r → r < 1 →
          ∀ βr : ℝ≥0, (βr : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 2 ≤ flowTime L βr → chiReal L βr = r * x →
            (1 - r) / (2 * G * r * x) ≤ (β : ℝ) - (βr : ℝ) ∧
              (β : ℝ) - (βr : ℝ) ≤ 1 / (G * r * x))
    (h_common_boundary_shell_contact_rate_comparison : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let x := chiReal L β
          let d := flowLambda L β
          let D := attachRate L β 1
          let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
            mergeRate L C A / ENNReal.ofReal (G * x)
          let H (I : Set ℝ≥0∞) (C : Finset (Fin 6 → ℤ)) :=
            (∫⁻ ω, ∑' A : clustersOff C ω,
              if Y C A ∈ I then ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A else 0
              ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
          let R (r : ℝ) := (G * x * r) ^ 2
          let rstar := d ^ (3 / 5 : ℝ)
          let r (j : ℕ) := (2 : ℝ)⁻¹ ^ j / 8
          let c₀fun (u : ℝ) := if u = 0 then 1 else (1 - Real.exp (-u)) / u
          let S (b : ℝ≥0) (C : Finset (Fin 6 → ℤ)) :=
            (∫⁻ ω, ∑' A : clustersOff C ω,
              ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A *
                ENNReal.ofReal (c₀fun (((β : ℝ) - (b : ℝ)) * (mergeRate L C A).toReal))
              ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
          ∀ j : ℕ, rstar ≤ r j →
          let ρ := r j
          ∀ β₁ β₂ : ℝ≥0,
            (β₁ : ℝ≥0∞) < criticalIntensity L → (β₂ : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 2 ≤ flowTime L β₁ → entryS0 L / 2 ≤ flowTime L β₂ →
            chiReal L β₁ = ρ * x → chiReal L β₂ = 2 * ρ * x →
            ∀ (C : Finset (Fin 6 → ℤ)), C.Nonempty → R ρ / 4 < (C.card : ℝ) → (C.card : ℝ) ≤ R ρ →
            let v₁ := (β : ℝ) - (β₁ : ℝ)
            let v₂ := (β : ℝ) - (β₂ : ℝ)
            let k₁ := v₁ * G * ρ * x
            let k₂ := v₂ * G * (2 * ρ) * x
            let S₁ := (S β₁ C).toReal
            let S₂ := (S β₂ C).toReal
            S β₁ C < ⊤ ∧ S β₂ C < ⊤ ∧
            seedSpatialMoment L β₁ β 0 C = ENNReal.ofReal (ρ + k₁ * S₁) ∧
            seedSpatialMoment L β₂ β 0 C = ENNReal.ofReal (2 * ρ + k₂ * S₂) ∧
            0 ≤ S₁ ∧ S₁ ≤ S₂ ∧ S₂ ≤ D C ∧
            1 / 2 ≤ k₁ ∧ 1 / 2 ≤ k₂ ∧
            |1 - ρ - k₁| ≤ C₁ * d * Real.log (1 / ρ) ∧
            |1 - 2 * ρ - k₂| ≤ C₁ * d * Real.log (1 / ρ) ∧
            (∀ y : ℝ, ρ < y → 1 / 5 ≤ 1 - c₀fun (v₁ * G * x * y)) ∧
            ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ρ →
              (∀ y : ℝ, ℓ < y → y ≤ ρ →
                ℓ / (4 * ρ) ≤ v₁ * G * x * y - v₂ * G * x * y ∧
                v₁ * G * x * y ≤ 1 ∧ v₂ * G * x * y ≤ 1 ∧
                ℓ / (8 * Real.exp 1 * ρ) ≤ c₀fun (v₂ * G * x * y) - c₀fun (v₁ * G * x * y)) ∧
              H (Set.Ioi (ENNReal.ofReal ℓ)) C ≤
                ENNReal.ofReal (8 * Real.exp 1 * (ρ / ℓ) * (S₂ - S₁) + 5 * (D C - S₁)) ∧
              H (Set.Ioi (ENNReal.ofReal ℓ)) C ^ 2 ≤
                ENNReal.ofReal (C₁ * (ρ / ℓ) ^ 2 * ((S₁ - 1) ^ 2 + (S₂ - 1) ^ 2) +
                  C₁ * (D C - 1) ^ 2))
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let d := flowLambda L β
        let D := attachRate L β 1
        let R (r : ℝ) := (G * x * r) ^ 2
        let rstar := d ^ (3 / 5 : ℝ)
        let r (j : ℕ) := (2 : ℝ)⁻¹ ^ j / 8
        let c₀fun (u : ℝ) := if u = 0 then 1 else (1 - Real.exp (-u)) / u
        let S (b : ℝ≥0) (C : Finset (Fin 6 → ℤ)) :=
          (∫⁻ ω, ∑' A : clustersOff C ω,
            ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A *
              ENNReal.ofReal (c₀fun (((β : ℝ) - (b : ℝ)) * (mergeRate L C A).toReal))
            ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
        ∀ j : ℕ, rstar ≤ r j →
        let ρ := r j
        ∀ β₁ β₂ : ℝ≥0,
          (β₁ : ℝ≥0∞) < criticalIntensity L → (β₂ : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β₁ → entryS0 L / 2 ≤ flowTime L β₂ →
          chiReal L β₁ = ρ * x → chiReal L β₂ = 2 * ρ * x →
          ∀ b : ℝ≥0, b = β₁ ∨ b = β₂ →
            (∀ C : Finset (Fin 6 → ℤ), C.Nonempty → S b C < ⊤) ∧
            volumeBiased L β (finLift fun C =>
              if (C.card : ℝ) ≤ R ρ ∧ D C ≤ 2 then ENNReal.ofReal (((S b C).toReal - 1) ^ 2)
              else 0) ≤ ENNReal.ofReal
                (C₁ * ρ * (d * Real.log (2 / ρ) ^ 2) ^ (399 / 400 : ℝ)) := by
  obtain ⟨C, hsmall⟩ := (h_small_seed_intensity_and_likelihood 1).1 400 (by norm_num)
  obtain ⟨Nroot, hroot⟩ := h_future_volume_square_root_transport δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Nbeta, hbeta⟩ :=
    h_beta_difference_on_common_boundary_window (3 / 5) (by norm_num) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Ccmp, Ncmp, hcmp⟩ :=
    h_common_boundary_shell_contact_rate_comparison δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨c, hc, _, _, Cw, hCw, _, _, Nw, hwindow⟩ :=
    h_stopped_scale_window 1 1 zero_le_one zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  let E := Cw + |Ccmp|
  let B := 288 + 128 * E ^ 2
  have hE : 0 ≤ E := add_nonneg hCw.le (abs_nonneg _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨4 * B * max C 0, max 1 (max Nroot (max Nbeta (max Ncmp Nw))), ?_⟩
  intro L hL T hist β hβ hβs hβT G x d D R rstar r c₀fun S j hj ρ
  simp only [max_le_iff] at hL
  obtain ⟨hL, hNroot, hNbeta, hNcmp, hNw⟩ := hL
  obtain ⟨_, htrack, hscale⟩ := hwindow L hNw T hist
  have hβhalf : entryS0 L / 2 ≤ flowTime L β := by
    have he : 0 ≤ entryS0 L := by rw [entryS0_eq]; positivity
    linarith only [he, hβs]
  obtain ⟨hβlo, hβhi, _, hGlo, _⟩ := hscale β hβ hβhalf hβT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hx : 0 < x := chiReal_pos hβ'
  have hd : 0 < d := flowLambda_pos hL (by linarith only [hβlo]) hβ'
  have hG : 0 < G := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hGlo
  have hρ : 0 < ρ := by dsimp [ρ, r]; positivity
  have hρ₈ : ρ ≤ 1 / 8 := by
    dsimp [ρ, r]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
  have hd₁ : d < 1 := by
    by_contra! hh
    have h := Real.one_le_rpow hh (by norm_num : (0 : ℝ) ≤ 3 / 5)
    change d ^ (3 / 5 : ℝ) ≤ ρ at hj
    linarith only [h.trans hj, hρ₈]
  have hdρ : d ≤ ρ := by
    refine le_trans ?_ hj
    change d ≤ d ^ (3 / 5 : ℝ)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hd hd₁.le (by norm_num : (3 / 5 : ℝ) ≤ 1)
  have hlogd : 0 ≤ Real.log (1 / d) :=
    Real.log_nonneg ((le_div_iff₀ hd).2 (by simpa using hd₁.le))
  intro β₁ β₂ hb₁ hb₂ hbs₁ hbs₂ hχ₁ hχ₂ b hb
  let rate (t : ℝ) := ((β : ℝ) - (b : ℝ)) * G * t * x
  have hshell := hcmp L hNcmp T hist β hβ hβs hβT j hj β₁ β₂ hb₁ hb₂ hbs₁ hbs₂ hχ₁ hχ₂
  obtain ⟨t, hρt, ht, hbcrit, hbst, hχb, hgiven⟩ :
      ∃ t : ℝ, ρ ≤ t ∧ t ≤ 1 / 4 ∧ (b : ℝ≥0∞) < criticalIntensity L ∧
        entryS0 L / 2 ≤ flowTime L b ∧ chiReal L b = t * x ∧
        ∀ A : Finset Site, A.Nonempty → R ρ / 4 < (A.card : ℝ) → (A.card : ℝ) ≤ R ρ →
          seedSpatialMoment L b β 0 A = ENNReal.ofReal (t + rate t * (S b A).toReal) ∧
          (S b A).toReal ≤ D A ∧
          |1 - t - rate t| ≤ Ccmp * d * Real.log (1 / ρ) := by
    rcases hb with rfl | rfl
    · refine ⟨ρ, le_rfl, by linarith only [hρ₈], hb₁, hbs₁, hχ₁, ?_⟩
      intro A hA hlo hhi
      obtain ⟨_, _, hv, _, _, h₁₂, h₂D, _, _, he, _⟩ := hshell A hA hlo hhi
      exact ⟨hv, h₁₂.trans h₂D, he⟩
    · refine ⟨2 * ρ, by linarith only [hρ], by linarith only [hρ₈], hb₂, hbs₂, hχ₂, ?_⟩
      intro A hA hlo hhi
      obtain ⟨_, _, _, hv, _, _, h₂D, _, _, _, he, _⟩ := hshell A hA hlo hhi
      exact ⟨hv, h₂D, he⟩
  have htp : 0 < t := hρ.trans_le hρt
  have ht₁ : t < 1 := by linarith only [ht]
  have htρ : t ≤ 2 * ρ := by
    rcases hb with rfl | rfl
    · have := mul_right_cancel₀ hx.ne' (hχb.symm.trans hχ₁)
      linarith only [this, hρ]
    · exact (mul_right_cancel₀ hx.ne' (hχb.symm.trans hχ₂)).le
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hbcrit
  have hab : (b : ℝ) < β := by
    by_contra! h
    have hm := shell_chi_mono h hb'
    rw [hχb] at hm
    exact (mul_lt_of_lt_one_left hx ht₁).not_ge hm
  have habNN : b < β := NNReal.coe_lt_coe.mp hab
  have hbT : flowTime L b ≤ T := (shell_time_mono hab.le hβ').trans hβT
  have hb₀ := (hscale b hbcrit hbst hbT).1
  have hbp : (0 : ℝ) < b := by linarith only [hb₀]
  have hdiff := hbeta L hNbeta T hist β hβ hβhalf hβT t (hj.trans hρt) htp ht₁ b hbcrit hbst hχb
  have hGtx : 0 < G * t * x := by positivity
  have hk₁ : rate t ≤ 1 := by
    simpa only [rate, mul_assoc] using (le_div_iff₀ hGtx).mp hdiff.2
  have hk₀ : 1 / 4 ≤ rate t := by
    have hl := (div_le_iff₀ (show 0 < 2 * G * t * x by positivity)).mp hdiff.1
    have he : (2 * G * t * x) * ((β : ℝ) - (b : ℝ)) = 2 * rate t := by
      dsimp only [rate]
      ring
    rw [mul_comm ((β : ℝ) - (b : ℝ)), he] at hl
    linarith only [hl, ht]
  have hv : 0 ≤ (β : ℝ) - (b : ℝ) := sub_nonneg.mpr hab.le
  have hrange : ((β : ℝ) - (b : ℝ)) * Real.sqrt (R ρ) ≤ 1 := by
    have he : Real.sqrt (R ρ) = G * ρ * x := by
      dsimp only [R]
      rw [Real.sqrt_sq (by positivity : 0 ≤ G * x * ρ)]
      ring
    rw [he]
    calc
      _ ≤ ((β : ℝ) - (b : ℝ)) * (G * t * x) := by gcongr
      _ = rate t := by dsimp only [rate]; ring
      _ ≤ 1 := hk₁
  have hwidth : flowTime L β - flowTime L b = Real.log (1 / t) := by
    rw [flowTime, flowTime, hχb, Real.log_mul htp.ne' hx.ne', one_div, Real.log_inv]
    change Real.log x - (Real.log t + Real.log x) = _
    ring
  have hwidth' : flowTime L β - flowTime L b ≤ Real.log (1 / d) := by
    rw [hwidth]
    exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le hd (hdρ.trans hρt))
  have hsub (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) : ENNReal.ofReal u < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hu.2).trans_lt hβ'
  have hstart (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) : entryS0 L / 2 ≤ flowTime L u :=
    hbst.trans (shell_time_mono hu.1 (hsub u hu))
  have hend (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) : flowTime L u ≤ T :=
    (shell_time_mono hu.2 hβ').trans hβT
  let ε := Cw * (d * Real.log (1 / d))
  have hcompare (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) :
      flowLambda L u ≤ 2 * d ∧ |flowG L u / G - 1| ≤ ε := by
    have huNN := Real.coe_toNNReal u (hbp.le.trans hu.1)
    have hh := (htrack β hβ hβs hβT).2.2.2.1 u.toNNReal
      (NNReal.coe_le_coe.mp (by rw [huNN]; exact hu.2)) (by
        rw [huNN, one_mul]
        exact (sub_le_sub_left (shell_time_mono hu.1 (hsub u hu)) _).trans hwidth')
    exact ⟨by simpa only [huNN] using hh.1, by simpa only [ε, huNN, mul_assoc] using hh.2.1⟩
  have hGu (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) : 0 < flowG L u := by
    have huNN := Real.coe_toNNReal u (hbp.le.trans hu.1)
    have hlow := (hscale u.toNNReal (hsub u hu) (by rw [huNN]; exact hstart u hu)
      (by rw [huNN]; exact hend u hu)).2.2.2.1
    rw [huNN] at hlow
    exact (mul_pos hc (Real.rpow_pos_of_pos (flowLambda_pos hL (hbp.trans_le hu.1) (hsub u hu)) _)).trans_le hlow
  have herr : |1 - t - rate t| ≤ E * (d * Real.log (1 / d)) := by
    obtain ⟨u, hu, he⟩ := shell_intensity_rate hab hbp hβ' htp hχb hGu
    change 1 - t = rate t * (flowG L u / G) at he
    rw [he, ← mul_sub_one, abs_mul, abs_of_nonneg (show 0 ≤ rate t by linarith only [hk₀])]
    have hh := (hcompare u (Ioo_subset_Icc_self hu)).2
    calc
      _ ≤ 1 * ε := mul_le_mul hk₁ hh (abs_nonneg _) zero_le_one
      _ ≤ _ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
          (mul_nonneg hd.le hlogd)
  have hrow (A : Finset Site) (hA : A.Nonempty) : S b A < ⊤ ∧ (S b A).toReal ≤ D A := by
    let n := ENNReal.ofReal (G * x * A.card)
    obtain ⟨hfin, hattach⟩ := shellRow_one hL hβ A hG hA
    have hmono : S b A ≤ shellRow L β A n (fun _ => 1) :=
      shellRow_mono fun w _ => shellWeight_le_one hv w
    exact ⟨hmono.trans_lt hfin, (ENNReal.toReal_mono hfin.ne hmono).trans_eq hattach⟩
  refine ⟨fun A hA => (hrow A hA).1, ?_⟩
  -- The comparison input covers the annulus. The scalar exterior identity
  -- supplies the same formula for seeds below its lower radius.
  have hmoment (A : Finset Site) (hA : A.Nonempty) (hhi : (A.card : ℝ) ≤ R ρ) :
      seedSpatialMoment L b β 0 A = ENNReal.ofReal (t + rate t * (S b A).toReal) ∧
      (S b A).toReal ≤ D A ∧ |1 - t - rate t| ≤ E * (d * Real.log (1 / d)) := by
    by_cases hlo : R ρ / 4 < (A.card : ℝ)
    · obtain ⟨heq, hD, he⟩ := hgiven A hA hlo hhi
      have hlogρ : 0 ≤ Real.log (1 / ρ) :=
        Real.log_nonneg ((le_div_iff₀ hρ).2 (by linarith only [hρ₈]))
      have hlog : Real.log (1 / ρ) ≤ Real.log (1 / d) :=
        Real.log_le_log (by positivity) (one_div_le_one_div_of_le hd hdρ)
      have hCcmp : Ccmp ≤ E := (le_abs_self _).trans (le_add_of_nonneg_left hCw.le)
      refine ⟨heq, hD, he.trans ?_⟩
      calc
        Ccmp * d * Real.log (1 / ρ) ≤ E * d * Real.log (1 / ρ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCcmp hd.le) hlogρ
        _ ≤ E * d * Real.log (1 / d) := mul_le_mul_of_nonneg_left hlog (mul_nonneg hE hd.le)
        _ = _ := by ring
    · obtain ⟨_, hfin, hformula⟩ := Auxiliary57.scalar_exterior_formula hL habNN.le hβ A hA
      exact ⟨shell_future_volume hx hχb hA hG habNN.le hfin hformula, (hrow A hA).2, herr⟩
  let J (u : ℝ) := Real.sqrt (eta1 L u.toNNReal).toReal * (flowG L u * chiReal L u)
  let square : Set Site → ℝ≥0∞ := finLift fun A =>
    ENNReal.ofReal ((Real.sqrt (seedSpatialMoment L b β 0 A).toReal - 1) ^ 2)
  obtain ⟨_, hJ, htransport⟩ := hroot L hNroot T hist b β habNN.le hβ hbst hβT
  change IntervalIntegrable J volume (b : ℝ) (β : ℝ) at hJ
  change volumeBiased L b square ^ (1 / 2 : ℝ) ≤
    ENNReal.ofReal ((1 / 2) * ∫ u in (b : ℝ)..(β : ℝ), J u) at htransport
  let speed (u : ℝ) := flowG L u * chiReal L u
  have hspeed (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) : 0 < speed u ∧ speed u ≤ (1 + ε) * G * x := by
    have hpos := hGu u hu
    have hGbound : flowG L u ≤ (1 + ε) * G := by
      apply (div_le_iff₀ hG).mp
      linarith only [(abs_le.mp (hcompare u hu).2).2]
    exact ⟨mul_pos hpos (chiReal_pos (hsub u hu)),
      mul_le_mul hGbound (shell_chi_mono hu.2 hβ') (chiReal_pos (hsub u hu)).le
        (hpos.le.trans hGbound)⟩
  have hclock (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) : HasDerivAt (flowTime L) (speed u) u := by
    have hup := hbp.trans_le hu.1
    have hd := derivWithin_flowTime hup.le (hsub u hu)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hup)] at hd
    change deriv (flowTime L) u = speed u at hd
    rw [← hd]
    exact (differentiableAt_of_deriv_ne_zero (hd.trans_ne (hspeed u hu).1.ne')).hasDerivAt
  have hJpoint (u : ℝ) (hu : u ∈ Icc (b : ℝ) β) :
      0 ≤ J u ∧ J u ≤ Real.sqrt (2 * d) * speed u := by
    have hη := (hist.1.2.2.2 u (hbp.le.trans hu.1) (hsub u hu) (hstart u hu) (hend u hu)).2.2.2.1
    have hη' : eta1 L u.toNNReal ≤ ENNReal.ofReal (2 * d) :=
      (le_trans (le_add_right (le_add_right le_rfl)) hη).trans
        (ENNReal.ofReal_le_ofReal (hcompare u hu).1)
    have hηreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hη'
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * d)] at hηreal
    exact ⟨mul_nonneg (Real.sqrt_nonneg _) (hspeed u hu).1.le,
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hηreal) (hspeed u hu).1.le⟩
  obtain ⟨hI₀, hI⟩ := shell_integral_compare hab.le hJ hclock
    (fun u hu => ⟨(hspeed u hu).1.le, (hspeed u hu).2⟩) hJpoint
  let ℓ := Real.log (2 / ρ)
  let a := d * ℓ ^ 2
  have hℓ : 1 ≤ ℓ := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    apply Real.exp_one_lt_three.le.trans
    exact (le_div_iff₀ hρ).2 (by linarith only [hρ₈])
  have hda : d ≤ a := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hℓ 2
    simpa only [one_pow, mul_one] using mul_le_mul_of_nonneg_left h hd.le
  have ha : 0 < a := hd.trans_le hda
  have hlogt : Real.log (1 / t) ≤ ℓ := by
    apply Real.log_le_log (by positivity)
    apply (div_le_div_iff₀ htp hρ).2
    linarith only [hρt, hρ]
  have hI' := hI.trans (mul_le_mul_of_nonneg_left (hwidth.trans_le hlogt) (Real.sqrt_nonneg _))
  have hIsq : ((1 / 2) * ∫ u in (b : ℝ)..(β : ℝ), J u) ^ 2 ≤ a := by
    have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) hI₀)
      (mul_le_mul_of_nonneg_left hI' (by norm_num : (0 : ℝ) ≤ 1 / 2)) 2
    have he : ((1 / 2 : ℝ) * (Real.sqrt (2 * d) * ℓ)) ^ 2 = a / 2 := by
      rw [mul_pow, mul_pow (Real.sqrt (2 * d)), Real.sq_sqrt (by positivity : 0 ≤ 2 * d)]
      dsimp only [a]
      ring
    rw [he] at h
    linarith only [h, ha]
  have hmean : volumeBiased L b square ≤ ENNReal.ofReal a := by
    calc
      _ = (volumeBiased L b square ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      _ ≤ (ENNReal.ofReal ((1 / 2) * ∫ u in (b : ℝ)..(β : ℝ), J u)) ^ (2 : ℕ) :=
        pow_le_pow_left' htransport 2
      _ ≤ ENNReal.ofReal a := by
        rw [← ENNReal.ofReal_pow (mul_nonneg (by norm_num) hI₀)]
        exact ENNReal.ofReal_le_ofReal hIsq
  -- Average the clipped square-root error with d to absorb the squared rate error.
  let f (A : Set Site) := (1 / 2 : ℝ≥0∞) * (min 1 (square A) + ENNReal.ofReal d)
  have htwo : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    simpa only [one_div, div_eq_mul_inv, one_mul] using
      (ENNReal.div_self (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  have hf (A : Set Site) : f A ≤ 1 := by
    calc
      f A ≤ (1 / 2 : ℝ≥0∞) * (1 + 1) := by
        dsimp only [f]
        gcongr
        · exact min_le_left _ _
        · simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hd₁.le
      _ = 1 := by rw [← two_mul (1 : ℝ≥0∞), mul_one, mul_comm, htwo]
  have hfmean : volumeBiased L b f ≤ ENNReal.ofReal a := by
    have hclip : volumeBiased L b (fun A => min 1 (square A)) ≤ ENNReal.ofReal a :=
      (shell_average_mono fun A _ => min_le_right 1 (square A)).trans hmean
    dsimp only [f]
    rw [volumeBiased_const_mul hbcrit, shell_average_add hbcrit, shell_average_const hbcrit]
    calc
      _ ≤ (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal a + ENNReal.ofReal a) := by gcongr
      _ = _ := by rw [← two_mul, ← mul_assoc, mul_comm (1 / 2 : ℝ≥0∞) 2, htwo, one_mul]
  let test (A : Set Site) := if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal (R ρ) then f A else 0
  have htest :
      volumeBiased L β (finLift fun A =>
        if (A.card : ℝ) ≤ R ρ ∧ D A ≤ 2 then ENNReal.ofReal (((S b A).toReal - 1) ^ 2) else 0) ≤
        ENNReal.ofReal (2 * B) * volumeBiased L β test := by
    rw [← volumeBiased_const_mul hβ]
    refine shell_average_mono fun A hA => ?_
    by_cases hfin : A.Finite
    · let U := hfin.toFinset
      have hu : (U : Set Site) = A := hfin.coe_toFinset
      have hU : U.Nonempty := by
        obtain ⟨z, hz⟩ := hA
        exact ⟨z, Finset.mem_coe.mp (hu.symm ▸ hz)⟩
      rw [← hu, finLift_coe]
      by_cases he : (U.card : ℝ) ≤ R ρ ∧ D U ≤ 2
      · have hcap : ((U : Set Site).encard : ℝ≥0∞) ≤ ENNReal.ofReal (R ρ) := by
          simpa only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.ofReal_natCast]
            using ENNReal.ofReal_le_ofReal he.1
        dsimp only [test]
        simp only [he, hcap, ite_true]
        obtain ⟨hvol, hD, herrU⟩ := hmoment U hU he.1
        let s := (S b U).toReal
        have hs : 0 ≤ s := ENNReal.toReal_nonneg
        have hh := shell_score htp.le ht hk₀ hk₁ hs (hD.trans he.2) hd hE herrU
        let z := Real.sqrt (t + rate t * s) - 1
        change z ^ 2 ≤ 1 ∧ (s - 1) ^ 2 ≤ B * (z ^ 2 + d) at hh
        have hseed : square U = ENNReal.ofReal (z ^ 2) := by
          dsimp only [square, z, s]
          rw [finLift_coe, hvol, ENNReal.toReal_ofReal
            (add_nonneg htp.le (mul_nonneg (by linarith only [hk₀]) hs))]
        have hclip : min 1 (square U) = square U := by
          rw [min_eq_right (by rw [hseed, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hh.1)]
        calc
          _ ≤ ENNReal.ofReal (B * (z ^ 2 + d)) := ENNReal.ofReal_le_ofReal hh.2
          _ = ENNReal.ofReal (2 * B) * f U := by
            dsimp only [f]
            rw [hclip, hseed, ← ENNReal.ofReal_add (sq_nonneg z) hd.le, ENNReal.ofReal_mul hB]
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
            rw [mul_assoc (2 : ℝ≥0∞), mul_left_comm (2 : ℝ≥0∞) (ENNReal.ofReal B),
              ← mul_assoc (2 : ℝ≥0∞), htwo, one_mul]
      · simp only [he, ite_false, zero_le]
    · simp [finLift, hfin]
  have hr : susceptibility L b / susceptibility L β = ENNReal.ofReal t := by
    have hfin : susceptibility L b / susceptibility L β < ⊤ :=
      ENNReal.div_lt_top (susceptibility_lt_top hbcrit).ne
        (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    rw [← ENNReal.ofReal_toReal hfin.ne, ENNReal.toReal_div, ← chiReal_coe, ← chiReal_coe, hχb]
    exact congrArg ENNReal.ofReal (mul_div_cancel_right₀ t hx.ne')
  have htransfer := hsmall L hL b β (R ρ) hb₀ habNN hβhi (sq_nonneg _) hrange hβ f hf
  rw [hr, show (1 - 1 / 400 : ℝ) = 399 / 400 by norm_num] at htransfer
  have hpow : volumeBiased L b f ^ (399 / 400 : ℝ) ≤ ENNReal.ofReal (a ^ (399 / 400 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_pos ha]
    exact ENNReal.rpow_le_rpow hfmean (by norm_num)
  have hC : 0 ≤ max C 0 := le_max_right _ _
  calc
    _ ≤ ENNReal.ofReal (2 * B) * volumeBiased L β test := htest
    _ ≤ ENNReal.ofReal (2 * B) * (ENNReal.ofReal (max C 0) * ENNReal.ofReal (2 * ρ) *
          ENNReal.ofReal (a ^ (399 / 400 : ℝ))) := by
      gcongr
      apply htransfer.trans
      gcongr
      exact le_max_left _ _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC (by positivity)),
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hB)]
      congr 1
      dsimp only [a, ℓ]
      ring

end Z6

end
