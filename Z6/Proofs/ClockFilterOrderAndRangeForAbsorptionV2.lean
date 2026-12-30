module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.EntryWalkInitialScalarLimits

/-! # Choosing the filter order and range for absorption -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace Auxiliary2934

/-- Once the base contribution is small, the full bound holds near zero on the right. -/
private lemma small_scale {c κ C d η : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hd : d < η)
    {E : ℝ → ℝ} (hE : Tendsto E (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, C * x ^ κ + d + 6 * E x + C * (x ^ c + x) ≤ η := by
  have hp (p : ℝ) (hp : 0 < p) : Tendsto (fun x : ℝ => x ^ p) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using
      ((Real.continuous_rpow_const hp.le).tendsto 0).mono_left nhdsWithin_le_nhds
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := ((((hp κ hκ).const_mul C).add_const d).add (hE.const_mul 6)).add
    (((hp c hc).add hx).const_mul C)
  simp only [mul_zero, add_zero, zero_add] at hlim
  exact hlim.eventually (ge_mem_nhds hd)

/-- The entry comparison transfers a right-neighborhood estimate uniformly to large ranges. -/
private lemma large_range (c₀ : ℝ) {P : ℝ → Prop} (hp : ∀ᶠ x in 𝓝[>] 0, P x) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ x : ℝ, 0 < x → x ≤ c₀⁻¹ * entryJ L → P x := by
  obtain ⟨r, hr, hpr⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hp
  have hlim : Tendsto (fun L => c₀⁻¹ * entryJ L) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Auxiliary521.tendsto_entryJ.mono_right nhdsWithin_le_nhds).const_mul c₀⁻¹
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hr))
  refine ⟨max 1 N, le_max_left _ _, fun L hL x hx hxl => ?_⟩
  exact hpr ⟨hx, hxl.trans_lt (hN L (le_trans (le_max_right _ _) hL))⟩

end Auxiliary2934

/-- The two separated passages choose the base order and then the range. The coefficients and positive
exponents are fixed data for this parameter-choice step. The entry coupling is measured at the
attained s₀. -/
theorem clock_filter_order_and_range_for_absorption_of_inputs_v2
    (h_clock_halving_block_discrepancy_bound :
      ∀ (δ c₀ Ce Cboundary Cb CopAbs : ℝ) (rankMax : ℕ) (K K' : ℕ → ℝ)
      (q : ℕ) (_hq : IsClockCutOrder q) (_hrank : clockMaxRank q ≤ rankMax)
      (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
      ∀ (M_B ε ς W P wide : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
      ∀ (γ ce Cfixed : ℝ), 0 < Cfixed →
      ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
      ∀ (h r N : ℕ)
        (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∃ terms : List ClockErrorTerm, terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
        (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ (a : ℝ), 2 / 3 < a → a < 1 → ∀ mBase ≥ m₀, ∀ j : ℕ,
        ∀ β₀ βs βt : ℝ≥0, β₀ ≤ βs → βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L → flowTime L βt ≤ T - 1 →
          let level := (2 : ℝ) ^ (- (j : ℝ)) * flowLambda L β₀
          flowLambda L βs = level → level / 2 ≤ flowLambda L βt →
          let m : ℕ := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
          let s := flowTime L βs
          let t := flowTime L βt
          IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyH L b.toNNReal *
            (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyD L b.toNNReal *
            (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
          |clockIntegralD L s t| ≤ C / (m : ℝ) * |clockIntegralH L s t| +
            (C * (Real.log 2 / 10) * (m : ℝ) ^ (-3 / 2 : ℝ) +
              clockAdmissibleError terms m level))
    (h_clock_sublinear_filter_order_summability :
      ∀ (a : ℝ) (_ha : 2 / 3 < a) (_ha₁ : a < 1),
      ∃ C_a > (0 : ℝ), ∀ mBase : ℕ, 1 ≤ mBase →
        let m (j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
        (⨆ j, (m j : ℝ)⁻¹) ≤ (mBase : ℝ)⁻¹ ∧
        Summable (fun j => (m j : ℝ) ^ (-3 / 2 : ℝ)) ∧
        (∑' j, (m j : ℝ) ^ (-3 / 2 : ℝ)) ≤ C_a * (mBase : ℝ) ^ (-3 / 2 : ℝ) ∧
        Summable (fun j => (m j : ℝ) ^ (-2 : ℝ)) ∧
        (∑' j, (m j : ℝ) ^ (-2 : ℝ)) ≤ C_a * (mBase : ℝ) ^ (-2 : ℝ) ∧
        ∀ terms : List ClockErrorTerm,
          (∀ x > (0 : ℝ), Summable (fun j : ℕ =>
            clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * x))) ∧
          Tendsto (fun x : ℝ => ∑' j : ℕ,
            clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * x)) (𝓝[>] 0) (𝓝 0))
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (a c κ C C_a : ℝ) (ha : 2 / 3 < a) (ha₁ : a < 1)
    (hc : 0 < c) (hκ : 0 < κ) (hC : 0 < C) (_hCa : 0 < C_a)
    (m₀ : ℕ) (terms : List ClockErrorTerm) :
    ∀ η > (0 : ℝ), ∃ m₁ : ℕ, max 1 m₀ ≤ m₁ ∧ ∀ mBase ≥ m₁,
      let m (j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
      (⨆ j, C / (m j : ℝ)) ≤ 1 / 6 ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
          let lamStar := flowLambda L β₀
          let error (j : ℕ) := clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * lamStar)
          Summable error ∧
          C * lamStar ^ κ + 6 * C_a * (Real.log 2 / 10) * (mBase : ℝ) ^ (-3 / 2 : ℝ) +
            6 * (∑' j, error j) + C * (lamStar ^ c + lamStar) ≤ η := by
  have _ := h_clock_halving_block_discrepancy_bound
  intro η hη
  -- First choose a common threshold for the coefficient and the base contribution.
  have hi : Tendsto (fun n : ℕ => C * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  have hd : Tendsto (fun n : ℕ => 6 * C_a * (Real.log 2 / 10) * (n : ℝ) ^ (-3 / 2 : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul (6 * C_a * (Real.log 2 / 10))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hi.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))).and
      (hd.eventually (gt_mem_nhds hη)))
  refine ⟨max (max 1 m₀) N, le_max_left _ _, ?_⟩
  intro mBase hmBase m
  have hm : 1 ≤ mBase := (le_max_left 1 m₀).trans ((le_max_left _ _).trans hmBase)
  obtain ⟨hiB, hdB⟩ := hN mBase ((le_max_right _ _).trans hmBase)
  obtain ⟨_, _, hsub⟩ := h_clock_sublinear_filter_order_summability a ha ha₁
  obtain ⟨hsup, _, _, _, _, herr⟩ := hsub mBase hm
  constructor
  · simp only [div_eq_mul_inv, ← Real.mul_iSup_of_nonneg hC.le]
    exact (mul_le_mul_of_nonneg_left hsup hC.le).trans hiB
  -- With this order fixed, take the range large enough for every attained entry scale.
  obtain ⟨hsum, hlim⟩ := herr terms
  obtain ⟨L₀, hL₀, hlarge⟩ := Auxiliary2934.large_range c₀
    (Auxiliary2934.small_scale (C := C) hc hκ hdB hlim)
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL T hentry _ β₀ hβ ht lamStar error
  have hs : 0 ≤ entryS0 L := sq_nonneg _
  have hbounds := hentry.2 β₀ hβ ((half_le_self hs).trans ht.ge) ht.le
  have hpos : 0 < lamStar := (mul_pos hc₀ (entryJ_pos (hL₀.trans hL))).trans_le hbounds.2.1
  exact ⟨hsum lamStar hpos, hlarge L hL lamStar hpos hbounds.2.2.1⟩

end Z6
