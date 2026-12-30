module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import Z6.Foundations.EntryParameters
import Z6.Assembly.AttachmentNormalization
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.EntryInitialMarginsAndPaths
import Z6.Proofs.EntryInitialThreeMarkCycles
import Z6.Proofs.EntryAnalyticInitialPolynomialBoundsAndTimeMarginsAux2

/-! # Initial data and logarithmic lookbacks at entry -/

public section

open Classical
open Filter MeasureTheory Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1055

theorem realization {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    ∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = t := by
  have hi := (Auxiliary2967.chi_bijection_from_mean hL
    (fun _ hb => (attachment_normalization hL hb).2.2.2.1)).2.2
  obtain ⟨b, hb, he⟩ := hi.symm ▸ (show t ∈ Ici 0 from ht)
  exact ⟨b.toNNReal, hb.2, by rwa [Real.coe_toNNReal b hb.1]⟩

theorem margins {B K x y : ℝ} (hB : 0 < B) (hK : 0 ≤ K) (hxy : x < y) :
    ∀ᶠ L : ℕ in atTop,
      let H := Real.log (1 / entryJ L)
      let gap := entryS0 L / 32 - B * entryR L
      entryS0 L / 64 ≤ gap ∧ gap ≤ entryS0 L / 32 ∧
      K * H ≤ gap ∧ K * H ≤ y * entryS0 L - x * entryS0 L := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_log_rangeCount.eventually_ge_atTop (64 * B),
    tendsto_log_rangeCount.eventually_ge_atTop (64 * K),
    tendsto_log_rangeCount.eventually_ge_atTop (K / (y - x))] with L hL hb hk hd
  have hr : 0 < entryR L := lt_of_lt_of_le zero_lt_one (one_le_entryR hL)
  have he : Real.log (1 / entryJ L) = entryR L - 1 := by
    simp [entryR, one_div]
  have hb' : 64 * B ≤ entryR L := by rw [entryR_eq]; linarith
  have hk' : 64 * K ≤ entryR L := by rw [entryR_eq]; linarith
  have hd' : K ≤ entryR L * (y - x) := by
    apply (div_le_iff₀ (sub_pos.mpr hxy)).mp
    rw [entryR_eq]; linarith
  simp only [he, entryS0]
  have g : entryR L ^ 2 / 64 ≤ entryR L ^ 2 / 32 - B * entryR L := by
    linarith only [mul_le_mul_of_nonneg_right hb' hr.le]
  exact ⟨g, sub_le_self _ (mul_pos hB hr).le,
    le_trans (by linarith only [hK, mul_le_mul_of_nonneg_right hk' hr.le]) g,
    by linarith only [hK, mul_le_mul_of_nonneg_right hd' hr.le]⟩

theorem marginThreshold {B K x y : ℝ} (hB : 0 < B) (hK : 0 ≤ K) (hxy : x < y) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let H := Real.log (1 / entryJ L)
      let gap := entryS0 L / 32 - B * entryR L
      entryS0 L / 64 ≤ gap ∧ gap ≤ entryS0 L / 32 ∧
      K * H ≤ gap ∧ K * H ≤ y * entryS0 L - x * entryS0 L := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (margins hB hK hxy)
  exact ⟨max 1 N, le_max_left _ _, fun L hL => hN L ((le_max_right _ _).trans hL)⟩

end Auxiliary1055

-- The hypothesis h_tree_graph_bounds is a premise of the statement and is not needed here.
set_option linter.unusedVariables false in
theorem entry_analytic_initial_polynomial_bounds_and_time_margins_of_inputs
    (h_tree_graph_bounds :
    ∀ (L : ℕ) (β : ℝ≥0) (U : Finset (Fin 6 → ℤ)),
    (∀ {k : ℕ}, 1 ≤ k → ∀ (r : Fin 6 → ℤ) (y : Fin k → Fin 6 → ℤ),
      percolationMeasure L β {ω | ∀ i, y i ∈ cluster (closeAt U ω) r} ≤
        ∑' H : ↥(binaryHierarchies k),
          ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ // ∀ i, zH ⟨{i}, TreeGraph.sing_mem H i⟩ = y i},
            ∏ A : ↥H.1, twoPoint L β (zH.1 A - (TreeGraph.parOf H.1 A).elim r zH.1)) ∧
    (∀ x y z : Fin 6 → ℤ,
      percolationMeasure L β {ω | y ∈ cluster (closeAt U ω) x ∧ z ∈ cluster (closeAt U ω) x} ≤
        ∑' w, twoPoint L β (w - x) * twoPoint L β (w - y) * twoPoint L β (w - z)) ∧
    (∀ x y₁ y₂ y₃ : Fin 6 → ℤ,
      percolationMeasure L β {ω | y₁ ∈ cluster (closeAt U ω) x ∧ y₂ ∈ cluster (closeAt U ω) x ∧
          y₃ ∈ cluster (closeAt U ω) x} ≤
        ∑' (a : Fin 6 → ℤ) (b : Fin 6 → ℤ),
          (twoPoint L β (a - x) * twoPoint L β (a - y₃) * twoPoint L β (b - a) *
              twoPoint L β (b - y₁) * twoPoint L β (b - y₂) +
            twoPoint L β (a - x) * twoPoint L β (a - y₂) * twoPoint L β (b - a) *
              twoPoint L β (b - y₁) * twoPoint L β (b - y₃) +
            twoPoint L β (a - x) * twoPoint L β (a - y₁) * twoPoint L β (b - a) *
              twoPoint L β (b - y₂) * twoPoint L β (b - y₃))))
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
 :
    ∃ Cb c : ℝ, 0 < Cb ∧ 0 < c ∧
    ∀ (rankMax : ℕ) (Klook f₁ f₂ : ℝ), 0 ≤ Klook → 0 ≤ f₁ → f₁ < f₂ → f₂ ≤ 1 →
    ∃ A > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let H := Real.log (1 / entryJ L)
      let gap := entryS0 L / 32 - Cb * entryR L
      let fractionGap := f₂ * entryS0 L - f₁ * entryS0 L
      entryS0 L / 64 ≤ gap ∧ gap ≤ entryS0 L / 32 ∧
      Klook * H ≤ gap ∧ Klook * H ≤ fractionGap ∧
      (∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = entryS0 L / 32) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L / 32 →
      let bound := entryJ L ^ (-A)
      c ≤ flowG L β ∧ c ≤ flowV L β ∧
      (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ rankMax →
        (∀ i : Fin q, cycleSum L β q (markVector [0, i]) < ⊤ ∧
          ContDiffAt ℝ 2 (phasedCycleSum L β q i) 0 ∧
          |normalizedCycleSum L β q (markVector [0, i])| + |spatialCycleCoeff L β q i| ≤ bound) ∧
        ∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card →
          cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
          |normalizedCycleSum L β q (markVector (List.ofFn m))| ≤ bound) ∧
      (∀ (n : ℕ) [NeZero n], n ≤ rankMax → ∀ i : Fin n,
        ContDiffAt ℝ 2 (phasedPathDeficit L β n) 0 ∧
        |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
          |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤ bound) := by
  obtain ⟨_, c₁, _, hc₁, H₁⟩ :=
    entry_analytic_initial_polynomial_bounds_and_time_margins_c6_1_of_inputs
      h_entry_coarse_early_regime
  obtain ⟨_, c₂, _, hc₂, H₂⟩ :=
    entry_analytic_initial_polynomial_bounds_and_time_margins_c6_2_of_inputs
      h_entry_coarse_early_regime
  obtain ⟨_, _, _, _, H₃⟩ := Auxiliary1055.c6_3_1_of_inputs h_entry_coarse_early_regime
  obtain ⟨_, _, _, _, H₄⟩ :=
    entry_analytic_initial_polynomial_bounds_and_time_margins_c6_3_2_of_inputs
      h_entry_coarse_early_regime
  obtain ⟨_, _, _, _, H₅⟩ :=
    entry_analytic_initial_polynomial_bounds_and_time_margins_c6_4_of_inputs
      h_entry_coarse_early_regime
  refine ⟨1, min c₁ c₂, one_pos, lt_min hc₁ hc₂, ?_⟩
  intro rankMax Klook f₁ f₂ hK hf₁ h₁₂ hf₂
  obtain ⟨A₁, hA₁, N₁, hN₁, h₁⟩ := H₁ rankMax Klook f₁ f₂ hK hf₁ h₁₂ hf₂
  obtain ⟨A₂, hA₂, N₂, hN₂, h₂⟩ := H₂ rankMax Klook f₁ f₂ hK hf₁ h₁₂ hf₂
  obtain ⟨A₃, hA₃, N₃, hN₃, h₃⟩ := H₃ rankMax Klook f₁ f₂ hK hf₁ h₁₂ hf₂
  obtain ⟨A₄, hA₄, N₄, hN₄, h₄⟩ := H₄ rankMax Klook f₁ f₂ hK hf₁ h₁₂ hf₂
  obtain ⟨A₅, hA₅, N₅, hN₅, h₅⟩ := H₅ rankMax Klook f₁ f₂ hK hf₁ h₁₂ hf₂
  obtain ⟨N₀, hN₀, hm⟩ := Auxiliary1055.marginThreshold (B := 1) one_pos hK h₁₂
  refine ⟨max (max A₃ A₄) A₅, lt_of_lt_of_le hA₃ ((le_max_left _ _).trans (le_max_left _ _)),
    max (max (max N₀ N₁) (max N₂ N₃)) (max N₄ N₅), ?_, ?_⟩
  · exact hN₀.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  intro L hL H gap fractionGap
  have hL0 : N₀ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hL))
  have hL1 : N₁ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hL))
  have hL2 : N₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hL))
  have hL3 : N₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hL))
  have hL4 : N₄ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL5 : N₅ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL' : 1 ≤ L := (hN₀.trans hL0)
  have hj0 : 0 < entryJ L := entryJ_pos hL'
  have hj1 : entryJ L ≤ 1 := by
    unfold entryJ
    refine inv_le_one_of_one_le₀ ?_
    have h2 := two_mul_le_rangeCount L
    exact_mod_cast hL'.trans (by omega)
  obtain ⟨m1, m2, m3, m4⟩ := hm L hL0
  refine ⟨m1, m2, m3, m4, Auxiliary1055.realization hL' (div_nonneg (sq_nonneg _) (by norm_num)), ?_⟩
  intro β hb ht bound
  have mono : ∀ a : ℝ, a ≤ max (max A₃ A₄) A₅ → entryJ L ^ (-a) ≤ bound := fun a ha =>
    Real.rpow_le_rpow_of_exponent_ge hj0 hj1 (neg_le_neg ha)
  have e3 := h₃ L hL3 β hb ht
  have e4 := h₄ L hL4 β hb ht
  have e5 := h₅ L hL5 β hb ht
  refine ⟨le_trans (min_le_left _ _) (h₁ L hL1 β hb ht),
    le_trans (min_le_right _ _) (h₂ L hL2 β hb ht), ?_, ?_⟩
  · intro q _ hq hqr
    refine ⟨fun i => ?_, fun m hm' => ?_⟩
    · obtain ⟨a, b, c⟩ := e3 q hq hqr i
      exact ⟨a, b, c.trans (mono _ ((le_max_left _ _).trans (le_max_left _ _)))⟩
    · obtain ⟨a, b⟩ := e4 q hq hqr m hm'
      exact ⟨a, b.trans (mono _ ((le_max_right _ _).trans (le_max_left _ _)))⟩
  · intro n _ hn i
    obtain ⟨a, b⟩ := e5 n hn i
    exact ⟨a, b.trans (mono _ (le_max_right _ _))⟩

end Z6
