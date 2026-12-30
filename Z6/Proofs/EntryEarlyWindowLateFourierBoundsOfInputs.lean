module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Model.CriticalFinite
import Z6.Proofs.TwoPointFourierEnergyFeedbackAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.ThreePositiveLogTimeAmplitudes

/-!
# Late Fourier bounds on the early window

The conditional theorem `entry_early_window_late_fourier_bounds_of_inputs` takes the coarse
proposition `entry:coarse` and the coarse inputs of the early analytic estimates as hypotheses. No
energy barrier argument is needed: the weak `3/2` norm is bounded by the coarse proposition, and the
`φ^p` bound follows from the first-edge bound, weak-norm interpolation and Hausdorff-Young.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

namespace Auxiliary2613

/-- An intensity of time at most `s₀` lies below any intensity bound valid at time exactly `s₀`. -/
private theorem beta_le_of_time_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (B : ℝ)
    (hB : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → flowTime L b = entryS0 L → (b : ℝ) ≤ B)
    (h : flowTime L β ≤ entryS0 L) : (β : ℝ) ≤ B := by
  have hfin := criticalIntensity_lt_top L hL
  obtain ⟨βc, hβc⟩ : ∃ βc : ℝ≥0, criticalIntensity L = βc := ⟨_, (ENNReal.coe_toNNReal hfin.ne).symm⟩
  have hβlt : β < βc := by
    rw [hβc] at hβ
    exact_mod_cast hβ
  have : (𝓝[<] βc).NeBot := nhdsLT_neBot_of_exists_lt ⟨β, hβlt⟩
  have hev := (Auxiliary742.tendsto_flowTime hL hβc).eventually_ge_atTop (entryS0 L)
  obtain ⟨b, hb1, hb2⟩ := (hev.and self_mem_nhdsWithin).exists
  have hb : (b : ℝ≥0∞) < criticalIntensity L := by
    rw [hβc]
    exact_mod_cast hb2
  obtain ⟨b0, hb0h, hb0b, hb0t⟩ := Auxiliary269.exists_entry_time hL hb hb1
  have hb0 : 0 ≤ b0 := by linarith [hb0h]
  have hb0' : (b0.toNNReal : ℝ≥0∞) < criticalIntensity L := by
    refine lt_of_le_of_lt ?_ hb
    exact_mod_cast Real.toNNReal_le_iff_le_coe.2 hb0b
  have hco : ((b0.toNNReal : ℝ≥0) : ℝ) = b0 := Real.coe_toNNReal b0 hb0
  have hB' := hB b0.toNNReal hb0' (by rw [hco]; exact hb0t)
  rw [hco] at hB'
  have hβR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have := Auxiliary774.le_of_flowTime_le hL hβR hb0 (h.trans hb0t.ge)
  linarith

private theorem atom_le_one {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {p t Q : ℝ}
    (hp : 3 < p) (ht : t ≤ flowTime L β) (hS : flowS L β ≤ Q)
    (hbig : Q ^ 3 ≤ Real.exp ((p - 3) * t)) :
    corrLength L β ^ 6 / chiReal L β ^ p ≤ 1 := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  have hxi : corrLength L β ^ 6 = flowS L β ^ 3 * chiReal L β ^ 3 := by
    have h2 : corrLength L β ^ 2 = flowS L β * chiReal L β := by
      rw [corrLength_sq]
      unfold flowS
      field_simp
    calc corrLength L β ^ 6 = (corrLength L β ^ 2) ^ 3 := by ring
      _ = _ := by rw [h2]; ring
  have hchi : chiReal L β ^ p = chiReal L β ^ 3 * chiReal L β ^ (p - 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hχ]
    congr 1
    push_cast
    ring
  have hexp : Real.exp t ≤ chiReal L β := by
    rw [← exp_flowTime hβ']
    exact Real.exp_le_exp.2 ht
  have hexp2 : Real.exp ((p - 3) * t) ≤ chiReal L β ^ (p - 3) := by
    rw [mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le hexp (by linarith)
  have hq : 0 < chiReal L β ^ (p - 3) := Real.rpow_pos_of_pos hχ _
  have heq : corrLength L β ^ 6 / chiReal L β ^ p = flowS L β ^ 3 / chiReal L β ^ (p - 3) := by
    rw [hxi, hchi]
    field_simp
  rw [heq, div_le_one hq]
  calc flowS L β ^ 3 ≤ Q ^ 3 := pow_le_pow_left₀ (flowS_nonneg L β) hS 3
    _ ≤ _ := hbig.trans hexp2

/-- The logarithmic inequalities needed eventually in the range. -/
private theorem log_ineq {K Cb q p : ℝ} (hp : 3 < p) (hK : 0 ≤ K) (hCb : 0 < Cb) :
    ∃ ℓ₀ : ℝ, 1 ≤ ℓ₀ ∧ ∀ ℓ : ℝ, ℓ₀ ≤ ℓ →
      Cb * (1 + ℓ) ≤ (1 + ℓ) ^ 2 / 32 - K * ℓ ∧
      q + 6 * ℓ ≤ (p - 3) * ((1 + ℓ) ^ 2 / 32 - K * ℓ) := by
  have hp3 : 0 < p - 3 := by linarith
  refine ⟨max 1 (max (32 * (K + Cb)) (32 * (|q| + 6 + (p - 3) * K) / (p - 3) + 1)),
    le_max_left _ _, fun ℓ hℓ => ?_⟩
  have h1 : 1 ≤ ℓ := (le_max_left _ _).trans hℓ
  have h2 : 32 * (K + Cb) ≤ ℓ := ((le_max_left _ _).trans (le_max_right _ _)).trans hℓ
  have h3 : 32 * (|q| + 6 + (p - 3) * K) / (p - 3) + 1 ≤ ℓ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hℓ
  constructor
  · nlinarith
  · have h4 : 32 * (|q| + 6 + (p - 3) * K) ≤ (ℓ - 1) * (p - 3) := by
      have := (div_le_iff₀ hp3).1 (by linarith : 32 * (|q| + 6 + (p - 3) * K) / (p - 3) ≤ ℓ - 1)
      exact this
    have h5 := neg_abs_le q
    have h6 := le_abs_self q
    nlinarith [mul_nonneg hp3.le hK, abs_nonneg q, mul_nonneg hp3.le (sq_nonneg ℓ)]

end Auxiliary2613

set_option linter.unusedVariables false in
theorem entry_early_window_late_fourier_bounds_of_inputs
    (h_entry_coarse_early_regime_v2 :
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
              twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)) ∧
          (∃ Kvol Kmom : ℕ → ℝ, ∃ L₁ : ℕ, L₀ ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
              (∀ k : ℕ, 1 ≤ k → volumeMoment L β k < ⊤ ∧
                (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Kvol k) ∧
              (∀ q : ℕ, Summable (fun z => ‖latticeEuclid z‖ ^ (2 * q) * normalizedTwoPoint L β z) ∧
                twoPointMoment L β (2 * q) ≤ Kmom q * corrLength L β ^ (2 * q))))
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
    (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / entryJ L)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / entryJ L)) ^ 4) := by

  obtain ⟨Cb, C, c, hCb, hC, hc, L₀, hL₀, hmain, hε, -, -, -⟩ := h_entry_coarse_early_regime_v2
  obtain ⟨Cb', c', Cabs, hCb', hc', hCabs, hall⟩ :=
    h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨Cmom, C', Cσ, hC', hCσ, L₀', hL₀', hmain'⟩ := hall 0 1 0 le_rfl one_pos
  obtain ⟨Lε, hLε0, hLε⟩ := hε 1 one_pos
  obtain ⟨-, cJ, CJ, hcJ, hCJ, hqJ⟩ := entry_parameters
  refine ⟨C ^ 3, by positivity, fun p hp => ?_⟩
  have hp3 : 0 < p - 3 := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hIC := Auxiliary336.interpConst_nonneg hp
  have hA0 : 0 ≤ 2 ^ p * Auxiliary336.interpConst p ^ (p - 1) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hIC _)
  obtain ⟨ℓ₀, hℓ₀1, hℓ⟩ := Auxiliary2613.log_ineq (q := Real.log ((2 * CJ) ^ 3)) hp hKlook hCb
  have hev : ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧ ℓ₀ ≤ Real.log (rangeCount L) :=
    (eventually_ge_atTop 1).and (tendsto_log_rangeCount.eventually_ge_atTop _)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hev
  refine ⟨2 ^ (p - 1) * (1 + 2 ^ p * Auxiliary336.interpConst p ^ (p - 1) * C ^ 3), by positivity,
    max (max L₀ L₀') (max Lε L₁), hL₀.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro L hL β hβ hlo hhi
  have hLa : L₀ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLb : L₀' ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLc : Lε ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLd : L₁ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨hL1, hℓL⟩ := hL₁ L hLd
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  set ℓ := Real.log (rangeCount L) with hℓdef
  have hD : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL1
  have hH : Real.log (1 / entryJ L) = ℓ := by
    rw [one_div, entryJ, inv_inv]
  have hs0 : entryS0 L = (1 + ℓ) ^ 2 := entryS0_eq L
  have hR : entryR L = 1 + ℓ := entryR_eq L
  obtain ⟨hA1, hA2⟩ := hℓ ℓ hℓL
  rw [hH] at hlo ⊢
  have hA1' : Cb * (1 + ℓ) ≤ entryS0 L / 32 - Klook * ℓ := by rw [hs0]; exact hA1
  have hCbR : Cb * entryR L ≤ flowTime L β := by rw [hR]; linarith
  have hhi' : flowTime L β ≤ entryS0 L := hhi
  -- weak norm
  obtain ⟨-, -, hW, -⟩ := hmain L hLa
  have hW3 : latticeWeakNorm L β (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)) ^ 3 ≤
      ENNReal.ofReal (C ^ 3) := by
    rw [ENNReal.ofReal_pow hC.le]
    exact pow_le_pow_left' (hW β hβ hCbR hhi') 3
  have hH4 : 1 ≤ 1 + ℓ ^ 4 := by
    have : 0 ≤ ℓ ^ 4 := by positivity
    linarith
  refine ⟨hW3.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity) hH4)), ?_⟩
  -- the intensity bound
  have hβ32 : (β : ℝ) ≤ 3 / 2 := by
    refine Auxiliary2613.beta_le_of_time_le hL1 hβ (3 / 2) (fun b hb ht => ?_) hhi'
    obtain ⟨-, -, -, -, -, hB⟩ := hmain' L hLb
    obtain ⟨-, -, -, -, -, -, -, -, hb32, -⟩ :=
      hB b hb (by rw [ht, hs0]; nlinarith [sq_nonneg (1 + ℓ)]) ht.le
    exact hb32
  have hβ2 : (β : ℝ) ≤ 2 := by linarith
  -- the scale bound
  have hSq : flowS L β ≤ 2 * CJ * (L : ℝ) ^ 2 := by
    have h1 := hLε L hLc β hβ hCbR hhi'
    obtain ⟨hq1, hq2, -, -⟩ := hqJ L hL1
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    have hqpos : 0 < entryQJ L := lt_of_lt_of_le (by positivity) hq1
    have h2 : |flowS L β / entryQJ L - 1| ≤ 1 := by
      linarith [abs_nonneg (flowG L β - 1), abs_nonneg (flowV L β - 1)]
    have h3 : flowS L β / entryQJ L ≤ 2 := by linarith [(abs_le.1 h2).2]
    rw [div_le_iff₀ hqpos] at h3
    nlinarith
  have hbig : (2 * CJ * (L : ℝ) ^ 2) ^ 3 ≤ Real.exp ((p - 3) * (entryS0 L / 32 - Klook * ℓ)) := by
    have hLD : (L : ℝ) ≤ rangeCount L := by
      exact_mod_cast (Nat.le_mul_of_pos_left L (by norm_num)).trans (two_mul_le_rangeCount L)
    have hLpos : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have h6 : Real.exp (6 * ℓ) = (rangeCount L : ℝ) ^ 6 := by
      rw [show 6 * ℓ = ((6 : ℕ) : ℝ) * ℓ by norm_num, Real.exp_nat_mul, hℓdef,
        Real.exp_log hD]
    have h7 : Real.exp (Real.log ((2 * CJ) ^ 3) + 6 * ℓ) = (2 * CJ) ^ 3 * (rangeCount L : ℝ) ^ 6 := by
      rw [Real.exp_add, Real.exp_log (by positivity), h6]
    calc (2 * CJ * (L : ℝ) ^ 2) ^ 3 = (2 * CJ) ^ 3 * (L : ℝ) ^ 6 := by ring
      _ ≤ (2 * CJ) ^ 3 * (rangeCount L : ℝ) ^ 6 := by gcongr
      _ = Real.exp (Real.log ((2 * CJ) ^ 3) + 6 * ℓ) := h7.symm
      _ ≤ _ := by
        apply Real.exp_le_exp.2
        rw [hs0]
        exact hA2
  have hatom : corrLength L β ^ 6 / chiReal L β ^ p ≤ 1 :=
    Auxiliary2613.atom_le_one hβ hp (t := entryS0 L / 32 - Klook * ℓ) hlo hSq hbig
  -- the p-th moment
  have hCp0 : 0 ≤ 2 ^ (p - 1) * (1 + 2 ^ p * Auxiliary336.interpConst p ^ (p - 1) * C ^ 3) := by positivity
  have hmom : Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤
        2 ^ (p - 1) * (1 + 2 ^ p * Auxiliary336.interpConst p ^ (p - 1) * C ^ 3) := by
    rcases (corrLength_nonneg L β).eq_or_lt with h0 | hξ
    · have hν : nuMeasure L β = 0 := by rw [nuMeasure, ← h0]; simp
      refine ⟨by rw [hν]; exact integrable_zero_measure, ?_⟩
      rw [hν]
      simpa using hCp0
    obtain ⟨hint, hle⟩ := Auxiliary336.phi_rpow_integral_le hβ (p := p) (by linarith)
    refine ⟨hint, ?_⟩
    have hnorm := Auxiliary336.phi_norm_pow_le hβ hξ hp hβ2 (Kat := 1) hatom
    have h2 : ((2 : ℝ≥0∞)) ^ (p - 1) = ENNReal.ofReal (2 ^ (p - 1)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp1]
      simp
    have e : ENNReal.ofReal (2 ^ (p - 1) * (1 + 2 ^ p * Auxiliary336.interpConst p ^ (p - 1) * C ^ 3)) =
        ENNReal.ofReal (2 ^ (p - 1)) * (ENNReal.ofReal 1 +
          ENNReal.ofReal (2 ^ p * Auxiliary336.interpConst p ^ (p - 1)) * ENNReal.ofReal (C ^ 3)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one
        (mul_nonneg hA0 (by positivity)), ENNReal.ofReal_mul hA0]
    have hfin : ENNReal.ofReal (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤
        ENNReal.ofReal (2 ^ (p - 1) * (1 + 2 ^ p * Auxiliary336.interpConst p ^ (p - 1) * C ^ 3)) := by
      refine hle.trans (hnorm.trans ?_)
      rw [e, h2]
      gcongr
    exact (ENNReal.ofReal_le_ofReal_iff hCp0).1 hfin
  refine ⟨hmom.1, hmom.2.trans ?_⟩
  exact le_mul_of_one_le_right hCp0 hH4

end Z6
