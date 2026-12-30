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
import Z6.Foundations.RootedLaw
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.FourierVarianceThresholds

/-!
# Early-window interpolated rooted tree norm

Route: as `rooted_test_interpolated_tree_norm_of_inputs`, with the early-window tree norm in place
of the basic one and the order-uniform volume moments of entry:coarse in place of the stopped
moments. The window `s0/32 - Klook log(1/j) <= t <= s0` lies in the coarse interval `[Cb R, s0]`
for large `L`.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

namespace Auxiliary2617

private theorem normalize_moment {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (h : volumeMoment L β (k + 1) ≤ ENNReal.ofReal
      (D * chiReal L β * zetaReal L β ^ k)) :
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤ ENNReal.ofReal D := by
  have hζ := Auxiliary214.zetaReal_pos' hβ
  have hχ := Auxiliary214.chiReal_pos' hβ
  let Z := ENNReal.ofReal (zetaReal L β) ^ k
  have hZ : Z ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hζ).ne'
  have hint : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) ^ k ∂percolationMeasure L β) =
      volumeMoment L β (k + 1) / Z := by
    unfold volumeMoment
    rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ)]
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
    simp only [normalizedVolume]
    rw [← ENNReal.ofReal_pow (div_nonneg ENNReal.toReal_nonneg hζ.le), div_pow,
      ENNReal.ofReal_div_of_pos (pow_pos hζ k), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hω, ENNReal.ofReal_pow hζ.le, div_eq_mul_inv, ← mul_assoc, pow_succ']
  have h' : volumeMoment L β (k + 1) ≤ ENNReal.ofReal D * susceptibility L β * Z := by
    convert h using 1
    dsimp only [Z]
    rw [← Auxiliary214.ofReal_chiReal hβ, ← ENNReal.ofReal_pow hζ.le,
      ← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul (mul_nonneg hD hχ.le)]
  rw [volumeBiased, hint]
  refine (ENNReal.div_le_div_right (ENNReal.div_le_div_right h' Z) _).trans_eq ?_
  rw [ENNReal.mul_div_cancel_right hZ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    ENNReal.mul_div_cancel_right (Auxiliary265.susceptibility_ne_zero' _ _) (susceptibility_lt_top hβ).ne]

private theorem corrLength_pos_of_time {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ht : 0 < flowTime L β) :
    0 < corrLength L β := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have h0 : 0 < (β : ℝ) := by
    by_contra! h
    have hz : (β : ℝ) = 0 := le_antisymm h β.coe_nonneg
    have hz' : β = 0 := by exact_mod_cast hz
    have ht0 : flowTime L ((0 : ℝ≥0) : ℝ) = 0 := by
      simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
        PercLib.Percolation.Bond.chi_intensity_zero]
    rw [hz', ht0] at ht
    exact lt_irrefl _ ht
  have hS := flowS_pos hL h0 hβ'
  have hχ := chiReal_pos hβ'
  have : 0 < xiSqReal L β := by
    unfold flowS at hS
    exact (div_pos_iff_of_pos_right hχ).1 hS
  exact Real.sqrt_pos.2 this

private theorem window_in_coarse {Cb Klook : ℝ} (hCb : 0 < Cb) (hK : 0 ≤ Klook) :
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      Cb * entryR L ≤ entryS0 L / 32 - Klook * Real.log (1 / entryJ L) := by
  have h := tendsto_log_rangeCount.eventually_ge_atTop (32 * (Cb + Klook))
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 h
  refine ⟨L₁, fun L hL => ?_⟩
  have hl := hL₁ L hL
  have e : Real.log (1 / entryJ L) = Real.log (rangeCount L) := by
    rw [one_div, entryJ, inv_inv]
  rw [e, entryR_eq, entryS0_eq]
  have h0 : 0 ≤ Real.log (rangeCount L) := by nlinarith
  nlinarith

end Auxiliary2617

set_option linter.unusedVariables false in
theorem entry_early_window_rooted_test_interpolated_tree_norm_of_inputs
    (h_entry_early_window_rooted_test_tree_norm : ∀ (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 2 < q₀)
    (hq₄ : q₀ ≤ 4) (Klook : ℝ) (hKlook : 0 ≤ Klook),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤ ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6) *
        (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 * scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal))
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
          twoPointMoment L β (2 * q) ≤ Kmom q * corrLength L β ^ (2 * q)))
    )
    (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ)
    (hq₀ : 2 < q₀) (hq₄ : q₀ ≤ 4) (r : ℝ≥0∞) (hr : ENNReal.ofReal (q₀ / 2) ≤ r)
    (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤
        ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / (2 * r.toReal))) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ (q₀ / r.toReal) * scaledNorm L β r (fun x => (g x).toReal) := by
  obtain ⟨Cb₀, _, _, hCb₀, _, _, L₀c, hL₀c, _, _, _, _, Kvol, Kmom, L₁c, hL₁c, hmom⟩ :=
    h_entry_coarse_early_regime_v2
  set k : ℕ := ⌈m⌉₊ with hkdef
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
  have hmk : m ≤ (k : ℝ) := Nat.le_ceil m
  obtain ⟨Cb, hCb, Lb, hLb1, hb⟩ := h_entry_early_window_rooted_test_tree_norm (k : ℝ)
    (by exact_mod_cast hk) q₀ hq₀ hq₄ Klook hKlook
  obtain ⟨Lw, hLw⟩ := Auxiliary2617.window_in_coarse hCb₀ hKlook
  set Cm : ℝ := max (Kvol (k + 1)) 0 with hCmdef
  have hCm : 0 ≤ Cm := le_max_right _ _
  have hCm' : 0 ≤ Cm ^ ((k : ℝ)⁻¹) := Real.rpow_nonneg hCm _
  refine ⟨Cm ^ ((k : ℝ)⁻¹) + Cb, by positivity, max (max (max Lb L₁c) Lw) 1, le_max_right _ _, ?_⟩
  intro L hL β hβ hs hT' g hg Hg
  have hLb : Lb ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hLm : L₁c ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hLw' : Lw ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hcoarse : Cb₀ * entryR L ≤ flowTime L β := (hLw L hLw').trans hs
  have hRpos : 0 < entryR L := lt_of_lt_of_le zero_lt_one (one_le_entryR hL1)
  have hξ := Auxiliary2617.corrLength_pos_of_time hL1 hβ (lt_of_lt_of_le (by positivity) hcoarse)
  have h4 := (hmom L hLm β hβ hcoarse hT').1 (k + 1) (by omega)
  have hvb : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤
      ENNReal.ofReal Cm := by
    have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
    have hχ := chiReal_pos hβ'
    have hζ := Auxiliary214.zetaReal_pos' hβ
    refine Auxiliary2617.normalize_moment hβ k Cm hCm ?_
    have hden : 0 < chiReal L β * zetaReal L β ^ (k + 1 - 1) := by positivity
    have h5 := (div_le_iff₀ hden).1 (h4.2.trans (le_max_left (Kvol (k + 1)) 0))
    rw [← ENNReal.ofReal_toReal h4.1.ne]
    apply ENNReal.ofReal_le_ofReal
    have h6 : (volumeMoment L β (k + 1)).toReal ≤ Cm * (chiReal L β * zetaReal L β ^ (k + 1 - 1)) := by
      exact h5
    simpa only [Nat.add_sub_cancel, mul_assoc] using h6
  have htree : ∀ g' : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, g' x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2)
          (ENNReal.ofReal (k : ℝ)) (rootedLaw L β) ≤
        ENNReal.ofReal (Cb * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g' x).toReal) :=
    fun g' hg' => hb L hLb β hβ hs hT' g' hg'
  have : IsProbabilityMeasure (rootedLaw L β) := isProbabilityMeasure_rootedLaw hβ
  have hmono : eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
        (ENNReal.ofReal m) (rootedLaw L β) ≤
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
        (ENNReal.ofReal (k : ℝ)) (rootedLaw L β) :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hmk)
  show eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
      (ENNReal.ofReal m) (rootedLaw L β) ≤ _
  refine hmono.trans ?_
  by_cases hrtop : r = ⊤
  · subst hrtop
    exact Auxiliary343.core_top hβ hξ k hk Cm Cb hCm hCb hvb q₀ _ g hg
  · have hρ : q₀ / 2 ≤ r.toReal := by
      have := ENNReal.toReal_mono hrtop hr
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    have hrρ : r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hrtop).symm
    generalize r.toReal = ρ at hρ hrρ ⊢
    subst hrρ
    exact Auxiliary343.core_finite hβ hξ k hk Cm Cb hCm hCb hvb q₀ ρ hq₀ hρ htree g hg

end Z6
