module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec7
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.SquareDiagram
public import Z6.Combinatorics.PivotalOrder
import Z6.Common.FlowRatesContinuous
import Z6.Model.CriticalFinite
import Z6.Proofs.ContinuationClosedIntervalAtPossibleFirstExitAux
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Closed interval at a possible first exit

Take left limits at the possible first exit, then apply the finite catalogue on the closed
interval. At the entry endpoint the entry-start bounds already apply.
-/

public section

open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace ComplexConjugate
open Classical

namespace Z6

private theorem closeFirstExit {L : ℕ} {δ M : ℝ} (hL : 1 ≤ L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1e-5) (hM : 2 ≤ M)
    {β₀ βT : ℝ≥0} (hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L)
    (hβT : (βT : ℝ≥0∞) < criticalIntensity L)
    (h₀ : flowTime L β₀ = entryS0 L) (hT : entryS0 L ≤ flowTime L βT)
    (hentry : ProvisionalBounds L δ M (entryS0 L) (entryS0 L))
    (hbudget : LowerSemicontinuousOn
      (fun b : ℝ => eta1 L b.toNNReal + eta2 L b.toNNReal +
        ⨆ θ : UnitAddTorus (Fin 6), markVariance L b.toNNReal θ)
      {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L})
    (hstrict : ∀ β : ℝ≥0, β < βT → entryS0 L ≤ flowTime L β →
      |gRate L β / flowLambda L β + 3| < δ ∧
      |vRate L β / flowLambda L β + 6| < δ ∧
      |timeDeriv L (flowLambda L) β / flowLambda L β ^ 2 + 21 / 2| < δ ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal (flowLambda L β) ∧
      flowB L β < M) :
    ClockStoppedBounds L δ M (entryS0 L) (flowTime L βT) := by
  let W := {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L}
  let B := fun b : ℝ => eta1 L b.toNNReal + eta2 L b.toNNReal +
    ⨆ θ : UnitAddTorus (Fin 6), markVariance L b.toNNReal θ
  have hTcrit : ENNReal.ofReal (βT : ℝ) < criticalIntensity L := by simpa using hβT
  have hmono := (Auxiliary745.flowTime_strictMonoOn hL).1
  have hTmem := Auxiliary745.coe_mem hL hβT
  have hTpos : 0 < (βT : ℝ) := by
    by_contra! hz
    have heq := le_antisymm hz βT.coe_nonneg
    rw [heq, Auxiliary745.flowTime_zero] at hT
    linarith [Auxiliary269.one_le_entryS0 hL]
  have hw : (βT : ℝ) ∈ W := ⟨hTpos, hTcrit⟩
  have hweak : ∀ b : ℝ, 0 ≤ b → ENNReal.ofReal b < criticalIntensity L →
      entryS0 L ≤ flowTime L b → flowTime L b ≤ flowTime L βT →
      |gRate L b / flowLambda L b + 3| ≤ δ ∧
      |vRate L b / flowLambda L b + 6| ≤ δ ∧
      |timeDeriv L (flowLambda L) b / flowLambda L b ^ 2 + 21 / 2| ≤ δ ∧
      B b ≤ ENNReal.ofReal (flowLambda L b) ∧ flowB L b ≤ M := by
    intro b hb0 hb hs ht
    have hbmem := (Auxiliary745.mem_iff (criticalIntensity_lt_top L hL).ne).2 ⟨hb0, hb⟩
    have hb_le : b ≤ (βT : ℝ) := le_of_not_gt
      (fun h => (hmono hTmem hbmem h).not_ge ht)
    rcases hb_le.lt_or_eq with hlt | rfl
    · have h := hstrict b.toNNReal
        (by simpa only [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hb0] using hlt)
        (by rwa [Real.coe_toNNReal _ hb0])
      rw [Real.coe_toNNReal _ hb0] at h
      exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.le⟩
    rcases hT.eq_or_lt with he | he
    · exact hentry.2.2.2 βT βT.coe_nonneg hTcrit hT he.ge
    have h₀mem := Auxiliary745.coe_mem hL hβ₀
    have h₀T : (β₀ : ℝ) < βT := lt_of_not_ge fun h =>
      he.not_ge (h₀ ▸ hmono.monotoneOn hTmem h₀mem h)
    let I := Ioo (β₀ : ℝ) (βT : ℝ)
    have : NeBot (𝓝[I] (βT : ℝ)) := right_nhdsWithin_Ioo_neBot h₀T
    have hImem {x : ℝ} (hx : x ∈ I) : 0 < x ∧ ENNReal.ofReal x < criticalIntensity L :=
      ⟨β₀.coe_nonneg.trans_lt hx.1, (ENNReal.ofReal_le_ofReal hx.2.le).trans_lt hTcrit⟩
    have hIW : I ⊆ W := fun _ hx => hImem hx
    have hlocal : ∀ᶠ x in 𝓝[I] (βT : ℝ),
        |gRate L x / flowLambda L x + 3| ≤ δ ∧
        |vRate L x / flowLambda L x + 6| ≤ δ ∧
        |timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 + 21 / 2| ≤ δ ∧
        B x ≤ ENNReal.ofReal (flowLambda L x) ∧ flowB L x ≤ M := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      obtain ⟨hx0, hxc⟩ := hImem hx
      have hxmem := (Auxiliary745.mem_iff (criticalIntensity_lt_top L hL).ne).2 ⟨hx0.le, hxc⟩
      have hsx := hmono h₀mem hxmem hx.1
      rw [h₀] at hsx
      have h := hstrict x.toNNReal
        (by simpa only [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hx0.le] using hx.2)
        (by rw [Real.coe_toNNReal _ hx0.le]; exact hsx.le)
      rw [Real.coe_toNNReal _ hx0.le] at h
      exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.le⟩
    obtain ⟨hg, hv, hd, hB⟩ := Common.ParametricScore.flowRates_continuousOn hL
    have hl := ((Common.ParametricScore.flowLambda_continuousOn hL) βT hw).mono hIW
    have hlne := (flowLambda_pos hL hTpos hTcrit).ne'
    have hgl := ((((hg βT hw).mono hIW).div hl hlne).add
      (continuousWithinAt_const (b := (3 : ℝ)))).abs
    have hvl := ((((hv βT hw).mono hIW).div hl hlne).add
      (continuousWithinAt_const (b := (6 : ℝ)))).abs
    have hdl := ((((hd βT hw).mono hIW).div (hl.pow 2) (pow_ne_zero _ hlne)).add
      (continuousWithinAt_const (b := (21 / 2 : ℝ)))).abs
    have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl.tendsto
    have hlow : LowerSemicontinuousWithinAt B I (βT : ℝ) :=
      (hbudget βT ⟨hTpos.le, hTcrit⟩).mono
      (show I ⊆ {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L}
        from fun _ hx => ⟨(hImem hx).1.le, (hImem hx).2⟩)
    refine ⟨le_of_tendsto hgl.tendsto (hlocal.mono fun _ hx => hx.1),
      le_of_tendsto hvl.tendsto (hlocal.mono fun _ hx => hx.2.1),
      le_of_tendsto hdl.tendsto (hlocal.mono fun _ hx => hx.2.2.1), ?_,
      le_of_tendsto ((hB βT hw).mono hIW).tendsto (hlocal.mono fun _ hx => hx.2.2.2.2)⟩
    exact hlow.le_liminf.trans ((liminf_le_liminf (hlocal.mono fun _ hx => hx.2.2.2.1)).trans_eq
      hlim.liminf_eq)
  rw [ClockStoppedBounds, max_eq_right hM]
  exact ⟨⟨hδ, hδmax, hM, hweak⟩, fun β hβ ht =>
    (hweak β β.coe_nonneg (by simpa using hβ) ht.1 ht.2).2.2.2.2⟩

set_option linter.unusedVariables false in
theorem continuation_closed_interval_at_possible_first_exit_of_inputs_v2
    (h_continuation_entry_history_and_strict_start : ∀
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20),
    let M := 4 * Bbar
    Tendsto (fun L : ℕ => entryS0 L / Real.log (rangeCount L : ℝ)) atTop atTop ∧
    (∀ A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀,
      Real.exp (-(entryS0 L) / 4) ≤ entryJ L ^ A) ∧
    (∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∀ rankFloor : ℕ,
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
    ∀ (momentOrder h r N profileOrder : ℕ),
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cfixed > (0 : ℝ),
    ∃ Ccoarse Cmom : ℝ, 0 < Ccoarse ∧ 0 < Cmom ∧
    ∀ η > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L (entryS0 L) ∧
      ProvisionalBounds L δ M (entryS0 L) (entryS0 L) ∧
      (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (flowTime L ((1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal)) (entryS0 L) →
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (Cb * entryR L) (entryS0 L) →
        let j := entryJ L
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ₂ := twoPoint L β ⋆ᵣ₊ twoPoint L β
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < entryQJ L ∧
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ η ∧
        c₀ * j ≤ flowLambda L β ∧ flowLambda L β ≤ c₀⁻¹ * j ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ Ccoarse * j ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Ccoarse * j ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (Ccoarse * j ^ 2 * entryR L ^ 2) ∧
        (∀ θ, 0 < 1 + chiReal L β * d θ ∧ phi L β θ ≤ Ccoarse / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ₂ ⋆ᵣ₊ τ₂)) z) ≤ ENNReal.ofReal (Ccoarse * j * chiReal L β) ∧
        (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
          twoPointMoment L β (2 * k) ≤ Cmom * corrLength L β ^ (2 * k)) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (entryS0 L / 4) (entryS0 L) →
        let lam := flowLambda L β
        0 < lam ∧
        0 < entryQJ L ∧ |flowB L β - 1| ≤ η ∧
        |lam / (continuumC4 / entryQJ L ^ 3) - 1| ≤ η ∧
        DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        |gRate L β / lam + 3| + |vRate L β / lam + 6| + |uRate L β / lam + 1 / 2| +
          |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| ≤ δe / 4) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L →
        let lam := flowLambda L β
        c₀ * entryJ L ≤ lam ∧ lam ≤ c₀⁻¹ * entryJ L ∧ 0 < lam ∧
        |gRate L β / lam + 3| < δ ∧ |vRate L β / lam + 6| < δ ∧
        |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧
        |vRate L β + 6 * lam| + |uRate L β + lam / 2| ≤ (δe / 4) * lam ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧
        flowB L β ≤ Bbar))
    (h_continuation_finite_catalogue_choice_order : ∀
    (a : ℝ) (ha : 2 / 3 < a) (ha₁ : a < 1)
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20),
    let M := 4 * Bbar
    let ell₀ := Real.log 2 / 10
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ c₀ Ce Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧
    ∃ K K' : ℕ → ℝ,
    ∃ C_M > (0 : ℝ), ∃ Cboundary > (0 : ℝ),
    ∀ εloss ∈ Set.Ioo (0 : ℝ) (δ / 20), ∀ n₀ : ℕ, 1 ≤ n₀ →
    ∃ Nloss : ℕ, max 2701 (n₀ + 1) ≤ Nloss ∧ Odd Nloss ∧ C_M / εloss ≤ (Nloss : ℝ) ∧
    ∀ q : ℕ, IsClockCutOrder q →
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ spatialRanks decoratedHalfRanks : Finset ℕ,
      (∀ k ∈ decoratedHalfRanks, 2700 ≤ 2 * k) →
    let rankFloor := max (max (Nloss + 3) (clockMaxRank q))
      (max (spatialRanks.sup id) (decoratedHalfRanks.sup fun k => 2 * k))
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) γstar, ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ ce > (0 : ℝ), ∃ Cfixed > (0 : ℝ),
    ∃ c > (0 : ℝ), ∃ c_e > (0 : ℝ), ∃ κ > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    let aCap := c_e / 4
    ∀ (J momentOrder pivotalOrder : ℕ), 3 / aCap < (J : ℝ) →
    ∀ (h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cvol Csp CpivMoment : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < CpivMoment ∧
    ∃ terms : List ClockErrorTerm,
      terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
    ∃ Cclock > (0 : ℝ), ∃ C_a > (0 : ℝ), ∃ Ccyc > (0 : ℝ), ∃ Ccap > (0 : ℝ),
    ∃ mBase : ℕ, m₀ ≤ mBase ∧
    let m (j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
    (⨆ j, Cclock / (m j : ℝ)) ≤ 1 / 6 ∧
    Summable (fun j => (m j : ℝ) ^ (-3 / 2 : ℝ)) ∧
    Cclock * (∑' j, (m j : ℝ) ^ (-3 / 2 : ℝ)) ≤ C_a * (mBase : ℝ) ^ (-3 / 2 : ℝ) ∧
    6 * C_a * ell₀ * (mBase : ℝ) ^ (-3 / 2 : ℝ) ≤ Real.log (3 / 2) / 2 ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      1 + entryS0 L ≤ (entryJ L)⁻¹ ∧
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed
        L (entryS0 L) ∧
      ∀ T ≥ entryS0 L, ClockStoppedBounds L δ M (entryS0 L) T →
        EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          flowTime L β ∈ Set.Icc (entryS0 L / 2) T →
          let ξ := corrLength L β
          0 < flowLambda L β ∧ 0 < ξ ∧
          (∀ k : ℕ, k ≤ 5 → volumeBiased L β (fun A =>
            ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤ ENNReal.ofReal C_M) ∧
          volumeBiased L β (finLift fun A => ENNReal.ofReal ((shapeSpread L β A) ^ 2)) ≤
            ENNReal.ofReal C_M ∧
          volumeBiased L β (finLift fun A => ENNReal.ofReal
            ((normalizedVolume L β A : ℝ) ^ 2 * shapeSpread L β A)) ≤ ENNReal.ofReal C_M ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ max momentOrder (J + 2) →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ max momentOrder (J + 1) →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Csp * corrLength L β ^ (2 * k)) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ pivotalOrder → ∀ U : Finset (Fin 6 → ℤ), ∀ u : Fin 6 → ℤ,
            let A := (β : ℝ) * switchingFactor L β
            let z := volumeBiased L β (fun D =>
              ((D.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
            (∫⁻ ω, ∑' v : clusterOff U ω u,
                ENNReal.ofReal ((A * pivotalDist (closeAt U ω) u v) ^ j)
                ∂percolationMeasure L β) ≤
              ENNReal.ofReal (CpivMoment * zetaReal L β ^ ((j : ℝ) / 2)) *
                susceptibility L β * (1 + z) ^ (1 / 2 : ℝ)) ∧
          (entryS0 L ≤ flowTime L β →
            -Cclock * flowLambda L β ^ κ ≤ clockDiscrepancyH L β ∧
            (∀ (k : ℕ) [NeZero k], 2 ≤ k → k ∈ spatialRanks → ∀ i : Fin k, i ≠ 0 →
              |spatialCycleCoeff L β k i - spatialCycleConst k i.val| ≤ Ccyc * flowLambda L β ^ c) ∧
            0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧ 1 ≤ clockScale L β ∧
            ∀ mFilter ≥ m₀,
              let Wm (N : ℕ) := clockFilter mFilter (fun z : ℝ => clockTest (clockScale L β) z N)
              let displacement (z : Fin 6 → ℤ) := ‖latticeEuclid z‖ ^ 2 / xiSqReal L β
              Integrable Wm (clockK L β) ∧
              Integrable (fun p : (Finset (Fin 6 → ℤ) × Finset Bond) × ℕ ×
                  (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
                displacement (p.2.2.2 - p.2.2.1) * Wm p.2.1) (clockLabelledMeasure L β) ∧
              (∫ N, Wm N ∂clockK L β) +
                  clockLabelledH L β displacement Wm / cycleUnitU L β 2 ≤
                Ccap * clockFilterKernel mFilter 1 * (mFilter : ℝ) ^ (-3 : ℝ) +
                Ccap * (8 : ℝ) ^ mFilter * flowLambda L β ^ aCap + Ccap * flowLambda L β)) ∧
        ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
          let s := flowTime L βs
          let t := flowTime L βt
          let ell := F18.weightedTimeIntegral L s t (fun _ => 1)
          IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
            volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyH L b.toNNReal *
            (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyD L b.toNNReal *
            (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
          (ell ≤ ell₀ → ∀ mFilter ≥ m₀,
            |clockIntegralD L s t| ≤ Cclock / (mFilter : ℝ) * |clockIntegralH L s t| +
              Cclock * ell * (mFilter : ℝ) ^ (-3 / 2 : ℝ) +
              clockAdmissibleError terms mFilter (flowLambda L βs)))
    (h_box_truncation : ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)))
    (h_subcritical_uniform_integrability :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0)
        (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
      susceptibility L β ≤ ENNReal.ofReal C ∧
      (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
      (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
          ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
          ∂percolationMeasure L β) atTop (𝓝 0)))

    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar) :
    let M := 4 * Bbar
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∀ rankFloor : ℕ,
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
    ∀ (momentOrder pivotalOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cfixed > (0 : ℝ),
    ∃ Cvol Csp CpivMoment : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < CpivMoment ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ βT : ℝ≥0,
      (βT : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βT →
        let strict (β : ℝ≥0) : Prop :=
          let lam := flowLambda L β
          |gRate L β / lam + 3| < δ ∧ |vRate L β / lam + 6| < δ ∧
          |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧
          flowB L β < M
        (∀ β : ℝ≥0, β < βT → entryS0 L ≤ flowTime L β → strict β) →
        let T := flowTime L βT
        ClockStoppedBounds L δ M (entryS0 L) T ∧
        EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          flowTime L β ∈ Set.Icc (entryS0 L / 2) T →
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Csp * corrLength L β ^ (2 * k)) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ pivotalOrder → ∀ U : Finset (Fin 6 → ℤ), ∀ u : Fin 6 → ℤ,
            let A := (β : ℝ) * switchingFactor L β
            let z := volumeBiased L β (fun D =>
              ((D.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
            (∫⁻ ω, ∑' v : clusterOff U ω u,
                ENNReal.ofReal ((A * pivotalDist (closeAt U ω) u v) ^ j)
                ∂percolationMeasure L β) ≤
              ENNReal.ofReal (CpivMoment * zetaReal L β ^ ((j : ℝ) / 2)) *
                susceptibility L β * (1 + z) ^ (1 / 2 : ℝ)) := by
  let δe := δ / 20
  have hδe : 0 < δe := by dsimp [δe]; positivity
  have hmargin : 2 * (δe / 4) < δ / 20 := by dsimp [δe]; linarith
  have hM : 2 ≤ 4 * Bbar := by linarith
  obtain ⟨_, _, c₀e, Cee, Cbe, Cbₑ, Copₑ, _, _, _, _, Ke, K'e, he⟩ :=
    h_continuation_entry_history_and_strict_start δ Bbar hδ hδ₁ hBbar δe hδe hmargin
  obtain ⟨_, _, _, _, γe, ceₑ, _, _, he⟩ :=
    he 1 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos one_pos 0
  obtain ⟨r₁e, a₁e, r₂e, a₂e, _, _, _, _, he⟩ := he 0 0 0 0 0 0 le_rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he⟩ :=
    he r₁e a₁e r₂e a₂e le_rfl le_rfl le_rfl le_rfl
  obtain ⟨Le, hLe, he⟩ := he 1 one_pos
  obtain ⟨c₀, Ce, Cb, CopAbs, hc₀, hc₀₁, hCe, K, K', C_M, hCM, Cboundary, hCbdy, hc⟩ :=
    h_continuation_finite_catalogue_choice_order (5 / 6) (by norm_num) (by norm_num)
      δ Bbar hδ hδ₁ hBbar δe hδe hmargin
  refine ⟨c₀, Ce, Cboundary, Cb, CopAbs, hc₀, hc₀₁, hCe, hCbdy, K, K', ?_⟩
  intro ε ς τ W P wide hε hς hτ hW hP hwide rankFloor
  obtain ⟨_, _, _, _, hc⟩ := hc (δ / 40) ⟨by positivity, by linarith⟩ 1 le_rfl
  -- The singleton spatial catalogue enforces the requested rank floor.
  obtain ⟨_, _, hc⟩ := hc 2702 ⟨by decide, by decide, by decide⟩
  obtain ⟨rankMax, hFloor, hRank, hEven, γ, hγ, hc⟩ :=
    hc {rankFloor} ∅ (by simp)
  have hRankFloor : rankFloor ≤ rankMax := by
    apply le_trans _ hFloor
    simp [le_max_iff]
  obtain ⟨ce, hce, Cfixed, hCfixed, _, _, c_e, hc_e, _, _, _, hc⟩ :=
    hc γ ⟨hγ.1, le_rfl⟩ ε ς τ W P wide hε hς hτ hW hP hwide
  refine ⟨rankMax, hRankFloor, hRank, hEven, γ, ce, hγ.1, hce, ?_⟩
  intro momentOrder pivotalOrder h r N profileOrder hpo Klook hKlook
  obtain ⟨J, hJ⟩ := exists_nat_gt (3 / (c_e / 4))
  obtain ⟨r₁Min, a₁Min, r₂Min, a₂Min, hr₁, ha₁, hr₂, ha₂, hc⟩ :=
    hc J momentOrder pivotalOrder hJ h r N profileOrder hpo Klook hKlook
  refine ⟨r₁Min, a₁Min, r₂Min, a₂Min, hr₁, ha₁, hr₂, ha₂, ?_⟩
  intro r₁ a₁ r₂ a₂ hr₁ ha₁ hr₂ ha₂
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail,
    Cpiv, Csrc, Crow, Csplit, Cenv, Chs, Cvol, Csp, CpivMoment, hCvol, hCsp, hCpivMoment,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, Lc, hLc, hc⟩ :=
      hc r₁ a₁ r₂ a₂ hr₁ ha₁ hr₂ ha₂
  refine ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv,
    Csrc, Crow, Csplit, Cenv, Chs, Cfixed, hCfixed, Cvol, Csp, CpivMoment,
    hCvol, hCsp, hCpivMoment, max Le Lc, hLe.trans (le_max_left _ _), ?_⟩
  intro L hL βT hβT hT strict hstrict
  have hLe' := (le_max_left Le Lc).trans hL
  have hLc' := (le_max_right Le Lc).trans hL
  have hL₁ := hLe.trans hLe'
  obtain ⟨_, hp, ⟨β₀, hβ₀, h₀⟩, _⟩ := he L hLe'
  have hbudget := Auxiliary850.varianceBudget_boxToLattice
    (fun L R ω hin => by
      have h := ((h_box_truncation L).1 (R + L) R 0 ω (by
        intro i
        simp)).2 (by simpa using hin)
      have hcfg : Auxiliary818.window (Auxiliary818.boxSites (R + L)) ω = fun e : Bond =>
          if ∀ a ∈ e.1, ∀ i, |a i| ≤ (↑(R + L) : ℤ) then ω e else false := by
        funext e
        simp only [Auxiliary818.window, Auxiliary818.mem_boxSites]
      rwa [hcfg])
    (fun L b hb p => (h_box_truncation L).2.2 b hb p)
    (fun L hL b hb p => (h_subcritical_uniform_integrability L hL b hb).2.1 p)
    hL₁
  have hstop := closeFirstExit hL₁ hδ (hδ₁.trans (by norm_num)) hM hβ₀ hβT h₀ hT hp
    hbudget hstrict
  obtain ⟨hhistory, hmom, _⟩ := (hc L hLc').2.2 _ hT hstop
  refine ⟨hstop, hhistory, fun β hβ ht => ?_⟩
  obtain ⟨_, _, _, _, _, hv, hs, hp, _⟩ := hmom β hβ ht
  exact ⟨fun k hk hk' => hv k hk (hk'.trans (le_max_left _ _)),
    fun k hk hk' => hs k hk (hk'.trans (le_max_left _ _)), hp⟩

end Z6
