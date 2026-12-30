module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Assembly.AttachmentNormalization
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Proofs.ContinuationSuppliesSpatialTransportWindowsAltAux

/-! # Stopped spatial transport windows -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace Auxiliary2988.ContinuationSuppliesSpatialTransportWindows

open Set

-- Used with the discrepancy integrals on the extended window ending at T + 1.
private theorem integrated_remainder {L : ℕ} (hL : 1 ≤ L) {δ M T c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hstop : ClockStoppedBounds L δ M (entryS0 L) T)
    (hforce : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      flowTime L β ∈ Icc (entryS0 L) T →
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let F_V := derivWithin (derivWithin m₂ (Ici 0)) (Ici 0) β /
        (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
        12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
      |F_V - 5 * gRate L β + 2 * flowLambda L β * clockDiscrepancyH L β +
        6 * flowLambda L β * clockDiscrepancyD L β| ≤ C * flowLambda L β ^ (1 + c))
    {βs βt : ℝ≥0} (hst : βs ≤ βt) (hcrit : (βt : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L βs) (ht : flowTime L βt ≤ T)
    (hH : IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyH L b.toNNReal *
      (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ))
    (hD : IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyD L b.toNNReal *
      (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ)) :
    let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
    let rB (β : ℝ≥0) := timeDeriv L Q β -
      (-2 * flowLambda L β * clockDiscrepancyH L β - 6 * flowLambda L β * clockDiscrepancyD L β)
    let rho (b : ℝ) := |rB b.toNNReal| * (flowG L b * chiReal L b)
    IntervalIntegrable rho volume (βs : ℝ) (βt : ℝ) ∧
      (∫ b in (βs : ℝ)..(βt : ℝ), rho b) ≤
        (C / (10 * c) + 5) * (flowLambda L βs ^ c + flowLambda L βs) := by
  intro Q rB rho
  have hst' : (βs : ℝ) ≤ βt := hst
  have htC : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by simpa using hcrit
  have hδ := hstop.1.2.1
  have hpt (b : ℝ) (hb : b ∈ Icc (βs : ℝ) βt) :
      0 < b ∧ ENNReal.ofReal b < criticalIntensity L ∧
      flowTime L b ∈ Icc (entryS0 L) T := by
    have hbc := (ENNReal.ofReal_le_ofReal hb.2).trans_lt htC
    have hbs := hs.trans (Auxiliary755.flowTime_mono βs.coe_nonneg hb.1 hbc)
    have hbt := (Auxiliary755.flowTime_mono (βs.coe_nonneg.trans hb.1) hb.2 htC).trans ht
    exact ⟨positive_intensity hL (βs.coe_nonneg.trans hb.1) hbs, hbc, hbs, hbt⟩
  let f (p b : ℝ) := flowLambda L b ^ (1 + p) * (flowG L b * chiReal L b)
  have hpow (p : ℝ) (hp : 0 < p) :=
    power_integral hL hδ hp βs.coe_nonneg hst' htC hs ht hstop
  obtain ⟨hic, hbc⟩ := hpow c hc
  obtain ⟨hi₁, hb₁⟩ := hpow 1 one_pos
  let u (b : ℝ) := C * f c b + 50 * f 1 b
  have hu : IntervalIntegrable u volume (βs : ℝ) (βt : ℝ) :=
    (hic.const_mul C).add (hi₁.const_mul 50)
  have hbounds (b : ℝ) (hb : b ∈ Icc (βs : ℝ) βt) : 0 ≤ rho b ∧ rho b ≤ u b := by
    obtain ⟨hb0, hbc, htime⟩ := hpt b hb
    have he := Real.coe_toNNReal b hb0.le
    obtain ⟨hg, hv, _⟩ := hstop.1.2.2.2 b hb0.le hbc htime.1 htime.2
    have hl := flowLambda_pos hL hb0 hbc
    have ht' : flowTime L b.toNNReal ∈ Icc (entryS0 L) T := he.symm ▸ htime
    obtain ⟨_, _, hG, hχ, _, _, _, _, _, hQ⟩ := corrected_derivative hL hbc ht'.1
    have hF := hforce b.toNNReal hbc ht'
    set lam := flowLambda L b
    have hrate (x a : ℝ) (ha : 0 ≤ a) (hh : |x / lam + a| ≤ δ) : |x| ≤ (a + 1) * lam := by
      calc
        |x| = |x / lam| * lam := by rw [abs_div, abs_of_pos hl, div_mul_cancel₀ _ hl.ne']
        _ ≤ (a + 1) * lam := by
          refine mul_le_mul_of_nonneg_right (?_ : |x / lam| ≤ a + 1) hl.le
          have h := abs_sub (x / lam + a) a
          rw [add_sub_cancel_right, abs_of_nonneg ha] at h
          have hd : δ ≤ 1 := hδ.trans (by norm_num)
          linarith only [hh, h, hd]
    have hgb := hrate _ 3 (by norm_num) hg
    have hvb := hrate _ 6 (by norm_num) hv
    rw [he] at hG hχ hQ hF
    let m₂ : ℝ → ℝ := fun y => (volumeSecondMoment L y.toNNReal).toReal
    let F_V := derivWithin (derivWithin m₂ (Ici 0)) (Ici 0) b /
      (flowG L b ^ 2 * chiReal L b ^ 2 * m₂ b) - 12 - 6 * vRate L b - (2 / 3) * vRate L b ^ 2
    let R := F_V - 5 * gRate L b + 2 * lam * clockDiscrepancyH L b.toNNReal +
      6 * lam * clockDiscrepancyD L b.toNNReal
    have hR : |R| ≤ C * lam ^ (1 + c) := hF
    have hEq : rB b.toNNReal = R - (gRate L b * vRate L b + vRate L b ^ 2 / 3) := by
      dsimp only [rB]
      rw [he]
      change timeDeriv L Q b = _ at hQ
      rw [hQ]
      dsimp only [R, F_V, lam]
      ring
    have hgv : |gRate L b * vRate L b| ≤ (3 + 1) * lam * ((6 + 1) * lam) := by
      rw [abs_mul]
      exact mul_le_mul hgb hvb (abs_nonneg _) (by positivity)
    have hv2 := pow_le_pow_left₀ (abs_nonneg _) hvb 2
    rw [sq_abs] at hv2
    have hquad : |gRate L b * vRate L b + vRate L b ^ 2 / 3| ≤ 50 * lam ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (show 0 ≤ vRate L b ^ 2 / 3 by positivity)]
      nlinarith only [hgv, hv2, sq_nonneg lam]
    have hRho : |rB b.toNNReal| ≤ C * lam ^ (1 + c) + 50 * lam ^ 2 := by
      rw [hEq]
      exact (abs_sub _ _).trans (add_le_add hR hquad)
    have hpow₂ : lam ^ (1 + (1 : ℝ)) = lam ^ (2 : ℕ) := by
      norm_num [Real.rpow_natCast]
    refine ⟨mul_nonneg (abs_nonneg _) (mul_nonneg hG.le hχ.le), ?_⟩
    dsimp only [rho, u, f]
    rw [hpow₂]
    convert mul_le_mul_of_nonneg_right hRho (mul_nonneg hG.le hχ.le) using 1
    ring
  let H (b : ℝ) := flowLambda L b * clockDiscrepancyH L b.toNNReal * (flowG L b * chiReal L b)
  let D (b : ℝ) := flowLambda L b * clockDiscrepancyD L b.toNNReal * (flowG L b * chiReal L b)
  let S (b : ℝ) := |deriv Q b + 2 * H b + 6 * D b|
  have hS : AEStronglyMeasurable S (volume.restrict (uIoc (βs : ℝ) (βt : ℝ))) := by
    simpa only [S, H, D, Real.norm_eq_abs, Pi.add_apply] using
      ((measurable_deriv Q).aestronglyMeasurable.add
        (hH.aestronglyMeasurable_restrict_uIoc.const_mul 2) |>.add
        (hD.aestronglyMeasurable_restrict_uIoc.const_mul 6)).norm
  have hmeas : AEStronglyMeasurable rho (volume.restrict (uIoc (βs : ℝ) (βt : ℝ))) := by
    refine hS.congr ?_
    rw [uIoc_of_le hst']
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
    obtain ⟨hb0, hbc, _⟩ := hpt b (Ioc_subset_Icc_self hb)
    have he := Real.coe_toNNReal b hb0.le
    have hG := Auxiliary49.flowG_pos_of_mean_one hbc (attachment_normalization hL hbc).2.2.2.1
    rw [he] at hG
    have hJ := mul_pos hG (chiReal_pos hbc)
    dsimp only [S, H, D, rho, rB]
    rw [he]
    have heq : deriv Q b + 2 * (flowLambda L b * clockDiscrepancyH L b.toNNReal *
        (flowG L b * chiReal L b)) + 6 * (flowLambda L b * clockDiscrepancyD L b.toNNReal *
        (flowG L b * chiReal L b)) =
        (timeDeriv L Q b - (-2 * flowLambda L b * clockDiscrepancyH L b.toNNReal -
          6 * flowLambda L b * clockDiscrepancyD L b.toNNReal)) * (flowG L b * chiReal L b) := by
      rw [timeDeriv_eq _ hb0.le hbc, derivWithin_of_mem_nhds (Ici_mem_nhds hb0),
        sub_mul, div_mul_cancel₀ _ hJ.ne']
      ring
    rw [heq, abs_mul, abs_of_pos hJ]
  have hrho : IntervalIntegrable rho volume (βs : ℝ) (βt : ℝ) := by
    refine hu.mono_fun' hmeas ?_
    rw [uIoc_of_le hst']
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
    obtain ⟨hn, hle⟩ := hbounds b (Ioc_subset_Icc_self hb)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hle
  refine ⟨hrho, (intervalIntegral.integral_mono_on hst' hrho hu (fun b hb => (hbounds b hb).2)).trans ?_⟩
  dsimp only [u]
  rw [intervalIntegral.integral_add (hic.const_mul C) (hi₁.const_mul 50),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hl : 0 < flowLambda L βs := by
    obtain ⟨hp, hsub, _⟩ := hpt βs (left_mem_Icc.mpr hst')
    exact flowLambda_pos hL hp hsub
  rw [Real.rpow_one, mul_one] at hb₁
  refine (add_le_add (mul_le_mul_of_nonneg_left hbc hC)
    (mul_le_mul_of_nonneg_left hb₁ (by norm_num))).trans ?_
  have hh : 0 ≤ C / (10 * c) * flowLambda L βs + 5 * flowLambda L βs ^ c := by positivity
  exact (le_add_of_nonneg_right hh).trans_eq (by ring)

-- A tighter entry tolerance also supplies the given entry tolerance.
private theorem relax_tolerance {δ M c₀ Ce Cboundary Cb CopAbs ν ε ς τ' τ W P wide : ℝ}
    {R h : ℕ} {γ ce : ℝ} {r N order : ℕ} {K K' : ℕ → ℝ}
    {Klook : ℝ} {profileOrder : ℕ} {Cσ Cop Cprofile Cmark : ℝ} {Cform : ℕ → ℝ}
    {CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed : ℝ}
    {L : ℕ} {T : ℝ} (ht : τ' ≤ τ)
    (he : EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs ν ε ς τ' W P wide
        R h γ ce r N order K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T) :
    EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs ν ε ς τ W P wide
        R h γ ce r N order K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T := by
  obtain ⟨hist, g, en, weak, sig, op, ⟨ht', hr, ha, hth⟩, rows, rest⟩ := he
  refine ⟨hist, g, en, weak, sig, op, ⟨ht'.trans_le ht, hr, ha, ?_⟩, ?_, rest⟩
  · exact fun b hb hs ht₀ θ hθ hu => (hth b hb hs ht₀ θ hθ hu).trans ht
  intro b hb hs ht₀
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, env, y₇⟩ := rows b hb hs ht₀
  exact ⟨y₁, y₂, y₃, y₄, y₅, y₆, fun θ =>
    ⟨fun ha hb => ((env θ).1 ha hb).trans ht, (env θ).2⟩, y₇⟩

end Auxiliary2988.ContinuationSuppliesSpatialTransportWindows

set_option linter.unusedVariables false in
/-- The spatial windows use continuation_finite_catalogue_choice_order and
clock_scalar_forcing_expansions for the requested entry data. -/
theorem continuation_supplies_spatial_transport_windows_alt_of_inputs
    (h_augmented_provisional_bounds_at_all_subcritical_times :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
      (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
      let M := 4 * Bbar
      ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
      ∃ K K' : ℕ → ℝ,
      ∀ (ε ς τ W P wide : ℝ),
        0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
      ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
      ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
      ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
      ∀ Klook : ℝ, 0 ≤ Klook →
      ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
        0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
      ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
        radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
      ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
      ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
      ∃ Cfixed > (0 : ℝ),
      ∃ Cmom > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
        (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
        ∀ T ≥ entryS0 L,
          EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
          ClockStoppedBounds L δ M (entryS0 L) T ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            flowTime L β ∈ Set.Icc (entryS0 L) T →
            flowB L β ≤ M / 2 ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
              volumeMoment L β k < ⊤ ∧
              (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom)
    (h_continuation_finite_catalogue_choice_order :
      ∀ (a : ℝ) (ha : 2 / 3 < a) (ha₁ : a < 1)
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
    (h_clock_scalar_forcing_expansions :
      ∀ (R : ℕ) (hR : 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ) (Cboundary δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
      (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∀ M_B : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (γ : ℝ) (ce : ℝ) (Ce : ℝ), 0 < γ → 0 < ce → 0 < Ce →
      ∃ c > (0 : ℝ),
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        EntryStrictVariance Cvar L → EntryFixedRank Cboundary R (1 / 2) γ ce 1 Ce L →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∃ rg rv : ℝ≥0 → ℝ,
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
            let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
              12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
            let lam := flowLambda L β
            let h := clockDiscrepancyH L β
            let d := clockDiscrepancyD L β
            volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
            0 < lam ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
            (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
            DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
            gRate L β + 3 * lam = -2 * lam * h + rg β ∧
            F_V - 5 * gRate L β = -2 * lam * h - 6 * lam * d + rv β ∧
            F_V + 15 * lam + 12 * lam * h + 6 * lam * d = 5 * rg β + rv β ∧
            |rg β| + |rv β| ≤ C * lam ^ (1 + c)))
    (h_finite_decorated_cycle_catalogue_bounds :
      ∀ (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
      (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
      let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
      ∃ γ₀ > (0 : ℝ), γ₀ ≤ γstar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∃ c > (0 : ℝ), ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          ∀ (k : ℕ) (hk : k ∈ ranks),
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
          ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
          let one : LabelledTest g a := fun _ _ _ _ => 1
          let small : LabelledTest g a :=
            fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
          exposureG L β g root a small ≤ C * lam ^ c ∧
          exposureIe L β g root a small ≤ C * lam ^ c ∧
          identificationError L β g root a γ ≤ C * lam ^ c ∧
          boundaryError L β g root a γ ≤ C * lam ^ c ∧
          deletionError L β g root a γ ≤ C * lam ^ c ∧
          exposureIe L β g root a one - C * lam ^ c ≤ exposureG L β g root a one ∧
          ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
            (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
            (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
          ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
          ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
              ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞,
            (∀ ℓ v, b ℓ v ≤ 1) →
          let test : LabelledTest g a := fun η _ ℓ v =>
            b ℓ v * F (fun j => pivotalDist (η (testPos j))
              (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
          exposureG L β g root a test ≤ exposureIe L β g root a test + C * lam ^ c)
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (q : ℕ) (hq : IsClockCutOrder q) (spatialRanks decoratedHalfRanks : Finset ℕ)
    (hranks : ∀ r ∈ spatialRanks, 2 ≤ r) (hdecorated : ∀ k ∈ decoratedHalfRanks, 2700 ≤ 2 * k) :
    let M := 4 * Bbar
    let rankFloor := max (clockMaxRank q)
      (max (spatialRanks.sup id) (decoratedHalfRanks.sup fun k => 2 * k))
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ∈ Set.Ioc (0 : ℝ) γstar, ∃ ce > (0 : ℝ),
    ∃ Cfixed > (0 : ℝ),
    ∃ c cScalar : ℝ, 0 < c ∧ 0 < cScalar ∧
    ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cvol Csp Ccyc Cscalar : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < Ccyc ∧ 0 < Cscalar ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T ≥ entryS0 L,
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
      ClockStoppedBounds L δ M (entryS0 L) T ∧
      ∃ rB : ℝ≥0 → ℝ,
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (entryS0 L) T →
        let lam := flowLambda L β
        0 < lam ∧ flowB L β ≤ M / 2 ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Csp * corrLength L β ^ (2 * k)) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeBiased L β (finLift fun A => ENNReal.ofReal ((shapeSpread L β A) ^ k)) ≤
            ENNReal.ofReal Csp ∧
          ContDiff ℝ ((2 * k : ℕ) : WithTop ℕ∞) (markProfileF L β) ∧
          ∀ j : ℕ, j ≤ 2 * k → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L β) w| ≤ Csp / flowG L β) ∧
        (∀ (p : ℕ) [NeZero p], p ∈ spatialRanks → ∀ i : Fin p, i ≠ 0 →
          |spatialCycleCoeff L β p i - spatialCycleConst p i.val| ≤ Ccyc * lam ^ c) ∧
        (∀ (k : ℕ) (hk : k ∈ decoratedHalfRanks),
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by
            exact Nat.mul_pos two_pos (by have := hdecorated k hk; omega)⟩
          ∀ marks : Fin g.n → ℕ, (∀ i, marks i ≤ 2) →
              2 ≤ ∑ i, marks i → (∑ i, marks i) ≤ 4 →
          let one : LabelledTest g marks := fun _ _ _ _ => 1
          let small : LabelledTest g marks :=
            fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
          exposureG L β g root marks small ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks small ≤ Ccyc * lam ^ c ∧
          identificationError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          boundaryError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          deletionError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks one - Ccyc * lam ^ c ≤ exposureG L β g root marks one) ∧
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
          12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
        let h := clockDiscrepancyH L β
        let d := clockDiscrepancyD L β
        let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
        volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β + 3 * lam + 2 * lam * h| +
          |F_V - 5 * gRate L β + 2 * lam * h + 6 * lam * d| ≤ Cscalar * lam ^ (1 + cScalar) ∧
        0 < flowB L β ∧ DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L Q β = -2 * lam * h - 6 * lam * d + rB β) ∧
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        let rho : ℝ → ℝ := fun b => |rB b.toNNReal| * (flowG L b * chiReal L b)
        IntervalIntegrable rho volume (βs : ℝ) (βt : ℝ) ∧
        (∫ b in (βs : ℝ)..(βt : ℝ), rho b) ≤
          Cscalar * (flowLambda L βs ^ cScalar + flowLambda L βs) := by
  classical
  intro M rankFloor cPath γstar
  let δe := δ / 20
  have hδe : 0 < δe := by dsimp [δe]; positivity
  have hmargin : 2 * (δe / 4) < δ / 20 := by dsimp [δe]; linarith
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hboot⟩ :=
    h_augmented_provisional_bounds_at_all_subcritical_times δ Bbar hδ hδ₁ hBbar
      δe hδe hmargin 0
  obtain ⟨_, _, _, _, _, _, _, _, hradiiBoot⟩ :=
    hboot 1 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos one_pos
  obtain ⟨c₀, Ce, Cb, CopAbs, hc₀, hc₀₁, hCe, K, K', _, _, Cboundary, hCboundary, hcat⟩ :=
    h_continuation_finite_catalogue_choice_order (3 / 4) (by norm_num) (by norm_num)
      δ Bbar hδ hδ₁ hBbar δe hδe hmargin
  have hεloss : δ / 40 ∈ Set.Ioo (0 : ℝ) (δ / 20) := ⟨by positivity, by linarith⟩
  obtain ⟨Nloss, _, _, _, hcat⟩ := hcat (δ / 40) hεloss 1 le_rfl
  obtain ⟨m₀, _, hcat⟩ := hcat q hq
  obtain ⟨R, hRfloor, hR, hReven, γ₀, hγ₀, hcat⟩ :=
    hcat spatialRanks decoratedHalfRanks hdecorated
  have hRtarget : rankFloor ≤ R := by
    exact (max_le_max (le_max_right (Nloss + 3) _) le_rfl).trans hRfloor
  refine ⟨c₀, Ce, Cboundary, Cb, CopAbs, hc₀, hc₀₁, hCe, hCboundary, K, K', ?_⟩
  intro ε ς τ W P wide hε hς hτ hW hP hwide
  -- Choose the common cutoff and tolerance before the late catalogue data.
  obtain ⟨τScalar, hτScalar, hscalar⟩ :=
    h_clock_scalar_forcing_expansions R hR hReven Cb CopAbs Cboundary δ c₀ Ce K K'
      hδ₁ hc₀ hc₀₁ ε ς W P wide M
  obtain ⟨γD, hγD, _, hdecor⟩ :=
    h_finite_decorated_cycle_catalogue_bounds decoratedHalfRanks hdecorated Cb CopAbs δ c₀ K K'
      hδ₁ hc₀ hc₀₁ ε ς W P wide
  let γ := min γ₀ γD
  have hγ : 0 < γ := lt_min hγ₀.1 hγD
  have hγstar : γ ∈ Set.Ioc (0 : ℝ) γstar :=
    ⟨hγ, (min_le_left _ _).trans hγ₀.2⟩
  obtain ⟨cD, hcD, hdecor⟩ := hdecor γ hγ (min_le_right _ _)
  obtain ⟨τD, hτD, hdecor⟩ := hdecor M
  let τ' := min τ (min τScalar τD)
  have hτ' : 0 < τ' := lt_min hτ (lt_min hτScalar hτD)
  obtain ⟨ce, hce, Cfixed, hCfixed, c, hc, c_e, hc_e, κ, hκ, powers, hcat⟩ :=
    hcat γ ⟨hγ, min_le_left _ _⟩ ε ς τ' W P wide hε hς hτ' hW hP hwide
  obtain ⟨cScalar, hcScalar, hscalar⟩ :=
    hscalar τ' hτ' ((min_le_right _ _).trans (min_le_left _ _)) γ ce Cfixed hγ hce hCfixed
  obtain ⟨J, hJ⟩ := exists_nat_gt (3 / (c_e / 4))
  refine ⟨R, hRtarget, hR, hReven, γ, hγstar, ce, hce, Cfixed, hCfixed,
    min c cD, cScalar, lt_min hc hcD, hcScalar, ?_⟩
  intro momentOrder h r N profileOrder hprofileOrder Klook hKlook
  obtain ⟨rb₁, ab₁, rb₂, ab₂, _, _, _, _, hdataBoot⟩ := hradiiBoot momentOrder h r N profileOrder hprofileOrder Klook hKlook
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, LB, hLB, hglobal⟩ :=
    hdataBoot rb₁ ab₁ rb₂ ab₂ le_rfl le_rfl le_rfl le_rfl
  obtain ⟨radius₁Min, a₁Min, radius₂Min, a₂Min, hrad₁, ha₁, hrad₂, ha₂, hcat⟩ :=
    hcat J momentOrder 0 hJ h r N profileOrder hprofileOrder Klook hKlook
  refine ⟨radius₁Min, a₁Min, radius₂Min, a₂Min, hrad₁, ha₁, hrad₂, ha₂, ?_⟩
  intro radius₁ a₁ radius₂ a₂ hradius₁ ha₁' hradius₂ ha₂'
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail,
    Cpiv, Csrc, Crow, Csplit, Cenv, Chs, Cvol, Csp, _, hCvol, hCsp, _, _, _, _,
    _, _, _, _, Ccyc, hCcyc, _, _, _, _, _, _, _, _, LC, hLC, hcat⟩ :=
    hcat radius₁ a₁ radius₂ a₂ hradius₁ ha₁' hradius₂ ha₂'
  obtain ⟨CF, hCF, LF, _, hscalar⟩ :=
    hscalar Klook profileOrder h r N radius₁ a₁ radius₂ a₂ cut CI Cweak Cop Cprofile Cmark Cform
      Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv hprofileOrder
  obtain ⟨CD, hCD, LD, hdecor⟩ :=
    hdecor τ' hτ' ((min_le_right _ _).trans (min_le_right _ _))
      Klook profileOrder h r N radius₁ a₁ radius₂ a₂ cut CI Cweak Cop Cprofile Cmark Cform
      Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv hprofileOrder
  have hM : 2 ≤ M := by dsimp [M]; linarith
  rw [max_eq_right hM] at hscalar
  let Cscalar := max CF (CF / (10 * cScalar) + 5)
  let CprofileBound := (2 : ℝ) ^ (2 * momentOrder) *
    ((2 : ℝ) ^ (2 * momentOrder) * (1 + max Csp 0)^2 + (1 + max Csp 0)^2)
  let CspBound := max Csp CprofileBound
  refine ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv,
    Csrc, Crow, Csplit, Cenv, Chs, Cvol, CspBound, max Ccyc CD, Cscalar, hCvol,
    hCsp.trans_le (le_max_left _ _), hCcyc.trans_le (le_max_left _ _),
    hCF.trans_le (le_max_left _ _), max LB (max LC (max LF (max LD ⌈c₀⁻¹⌉₊))),
    hLB.trans (le_max_left _ _), ?_⟩
  intro L hL T hT
  have hthresholds : LB ≤ L ∧ LC ≤ L ∧ LF ≤ L ∧ LD ≤ L ∧ ⌈c₀⁻¹⌉₊ ≤ L := by
    simpa only [max_le_iff] using hL
  obtain ⟨hLB', hLC', hLF', hLD', hLc⟩ := hthresholds
  have hL₁ := hLB.trans hLB'
  obtain ⟨_, hstop, hB⟩ := (hglobal L hLB').2 T hT
  obtain ⟨_, _, hwindow⟩ := hcat L hLC'
  obtain ⟨hfull, hpoint, _⟩ := hwindow T hT hstop
  have hstand : EntryStanding L δ M c₀ K K' T
      Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τ' radius₁ a₁
      ε ς W P wide h r N radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv :=
    ⟨hfull.1, hfull.2.1, hfull.2.2.1, hfull.2.2.2.1,
      hfull.2.2.2.2.2.1, hfull.2.2.2.2.2.2.1, hfull.2.2.2.2.2.2.2.1,
      hfull.2.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨rg, rv, hforce⟩ := hscalar L hLF'
    T hstand hfull.2.2.2.2.2.2.2.2.2.1 hfull.2.2.2.2.2.2.2.2.2.2.2.2 hstop
  let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
  let rB (β : ℝ≥0) := timeDeriv L Q β -
    (-2 * flowLambda L β * clockDiscrepancyH L β - 6 * flowLambda L β * clockDiscrepancyD L β)
  refine ⟨Auxiliary2988.ContinuationSuppliesSpatialTransportWindows.relax_tolerance (min_le_left _ _) hfull, hstop, rB, ?_, ?_⟩
  · intro β hβ ht lam
    have hentry : 0 ≤ entryS0 L := by unfold entryS0; positivity
    have hhalf : entryS0 L / 2 ≤ flowTime L β := (by linarith : entryS0 L / 2 ≤ entryS0 L).trans ht.1
    obtain ⟨hlam, hξ, _, _, _, hvol, hsp, _, hcycles⟩ := hpoint β hβ ⟨hhalf, ht.2⟩
    refine ⟨hlam, (hB β hβ ht).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun k hk hk' => hvol k hk (hk'.trans (le_max_left _ _))
    · intro k hk hk'
      obtain ⟨hμ, hσ, hmoment⟩ := hsp k hk (hk'.trans (le_max_left _ _))
      exact ⟨hμ, hσ, hmoment.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg hξ.le _))⟩
    · intro k hk hk'
      have hmean := (attachment_normalization hL₁ hβ).2.2.2.1
      have hG := Auxiliary49.flowG_pos_of_mean_one hβ hmean
      have hσnn : 0 ≤ sigmaMoment L β (2 * k) :=
        tsum_nonneg fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _)
          (Auxiliary103.sigma_nonneg hL₁ hβ hG hmean z)
      obtain ⟨hμ, _, hkMoment⟩ := hsp k hk (hk'.trans (le_max_left _ _))
      have hshape := Auxiliary2988.ContinuationSuppliesSpatialTransportWindows.shape_moment hβ hk hξ hμ
        ((le_add_of_nonneg_right hσnn).trans hkMoment)
      have hn : 1 ≤ momentOrder := hk.trans hk'
      have hmoment := (hsp momentOrder hn (le_max_left _ _)).2.2
      obtain ⟨hprof, hderiv⟩ := Auxiliary2988.ContinuationSuppliesSpatialTransportWindows.profile_moment hL₁ hβ hξ hmoment
      have horders : 2 * k ≤ 2 * momentOrder := Nat.mul_le_mul_left _ hk'
      refine ⟨hshape.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
        hprof.of_le (by exact_mod_cast horders), ?_⟩
      intro j hj w
      exact (hderiv j (hj.trans horders) w).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) hG.le)
    · intro p _ hp i hi
      have hle := (Auxiliary242.lambda_le_one hL₁ hLc hfull.1 hβ ht.1 ht.2).2
      refine ((hcycles ht.1).2.1 p (hranks p hp) hp i hi).trans ?_
      exact mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_ge hlam hle (min_le_left _ _))
        (Real.rpow_nonneg hlam.le _) (hCcyc.trans_le (le_max_left _ _)).le
    · intro k hk g root marks hmarks hlo hhi one small
      have hle := (Auxiliary242.lambda_le_one hL₁ hLc hfull.1 hβ ht.1 ht.2).2
      have hw : CD * lam ^ cD ≤ max Ccyc CD * lam ^ min c cD :=
        mul_le_mul (le_max_right _ _)
          (Real.rpow_le_rpow_of_exponent_ge hlam hle (min_le_right _ _))
          (Real.rpow_nonneg hlam.le _) (hCD.trans_le (le_max_right _ _)).le
      obtain ⟨hsmallG, hsmallIe, hident, hbound, hdel, htotal, _⟩ :=
        hdecor L hLD' T hstand β hβ ht.1 ht.2 k hk marks hmarks hlo hhi
      exact ⟨hsmallG.trans hw, hsmallIe.trans hw, hident.trans hw, hbound.trans hw,
        hdel.trans hw, (sub_le_sub_left hw _).trans htotal⟩
    · intro m₂ F_V hD d Q'
      obtain ⟨hm, hmp, hG, hχ, hmD, hmDD, hBp, hQD, htd, _⟩ :=
        Auxiliary2988.ContinuationSuppliesSpatialTransportWindows.corrected_derivative hL₁ hβ ht.1
      obtain ⟨_, _, _, _, _, _, _, _, hg, hv, _, herr⟩ := hforce β hβ ht.1 ht.2
      have hg' : gRate L β + 3 * lam + 2 * lam * hD = rg β := by
        change gRate L β + 3 * lam = -2 * lam * hD + rg β at hg
        linarith only [hg]
      have hv' : F_V - 5 * gRate L β + 2 * lam * hD + 6 * lam * d = rv β := by
        change F_V - 5 * gRate L β = -2 * lam * hD - 6 * lam * d + rv β at hv
        linarith only [hv]
      refine ⟨hm, hmp, hG, hχ, hmD, hmDD, ?_, hBp, hQD, htd, ?_⟩
      · rw [hg', hv']
        exact herr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlam.le _))
      · exact (add_sub_cancel _ _).symm
  · intro βs βt hst hcrit hs ht
    -- The catalogue stops the discrepancy integrals one unit before its end time.
    have hT₁ : entryS0 L ≤ T + 1 := by linarith
    have hstop' := ((hglobal L hLB').2 (T + 1) hT₁).2.1
    have hweights := (hwindow (T + 1) hT₁ hstop').2.2 βs βt hst hcrit hs (by linarith)
    obtain ⟨hint, hbound⟩ := Auxiliary2988.ContinuationSuppliesSpatialTransportWindows.integrated_remainder hL₁ hcScalar hCF.le hstop
      (fun β hb ht' => by
        intro m₂ F_V
        obtain ⟨_, _, _, _, _, _, _, _, _, hv, _, herr⟩ := hforce β hb ht'.1 ht'.2
        have hv' : F_V - 5 * gRate L β + 2 * flowLambda L β * clockDiscrepancyH L β +
            6 * flowLambda L β * clockDiscrepancyD L β = rv β := by
          change F_V - 5 * gRate L β = _ at hv
          linarith only [hv]
        rw [hv']
        exact (le_add_of_nonneg_left (abs_nonneg (rg β))).trans herr)
      hst hcrit hs ht hweights.2.1 hweights.2.2.1
    have hsC : (βs : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst).trans_lt hcrit
    have hlams := flowLambda_pos hL₁ (Auxiliary2988.ContinuationSuppliesSpatialTransportWindows.positive_intensity hL₁ βs.coe_nonneg hs)
      (by simpa using hsC)
    refine ⟨hint, hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)⟩
    exact add_nonneg (Real.rpow_nonneg hlams.le _) hlams.le

end Z6
