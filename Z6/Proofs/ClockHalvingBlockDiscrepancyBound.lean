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
import Z6.Proofs.ClockStoppedScaleConsequencesAlt
import Z6.Proofs.ClockHalvingBlockDiscrepancyBoundAux

/-!
# Halving-block discrepancy bound

Conditional on `clock_coupled_integrated_discrepancy_bound`. The coupling length of one halving
block is at most log 2 / 10, so the coupled estimate applies with that length; the entry history
restricts to the standing bundle and the fixed-rank clause to the clock rank by monotonicity in
the rank.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace ClockHalvingBlockDiscrepancyBound

theorem fixedRank_mono {Cboundary : ℝ} {r r' : ℕ} (hr : r ≤ r') {ν γ c : ℝ} {order : ℕ} {C : ℝ}
    {L : ℕ} (h : EntryFixedRank Cboundary r' ν γ c order C L) :
    EntryFixedRank Cboundary r ν γ c order C L := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun β hβ hs ht => ?_⟩
  obtain ⟨a, b, d⟩ := h5 β hβ hs ht
  refine ⟨?_, ?_, ?_⟩
  · unfold F20b.EarlyTopRank at a ⊢
    dsimp only at a ⊢
    intro k _ hk1 hk2
    exact a k hk1 (hk2.trans hr)
  · unfold F20b.EarlyCycleSystem at b ⊢
    dsimp only at b ⊢
    obtain ⟨b1, b2⟩ := b
    exact ⟨b1, fun n _ hn1 hn2 => b2 n hn1 (hn2.trans hr)⟩
  · unfold F20b.EarlyLossSystem at d ⊢
    dsimp only at d ⊢
    intro n _ hn
    exact d n (hn.trans hr)

end ClockHalvingBlockDiscrepancyBound

set_option linter.unusedVariables false in
/-- The halving blocks apply clock_coupled_integrated_discrepancy_bound on each eligible subinterval. -/
theorem clock_halving_block_discrepancy_bound_d63_of_inputs
    (h_clock_coupled_integrated_discrepancy_bound :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (Cboundary ℓ₀ : ℝ)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let ℓ := F18.weightedTimeIntegral L s t (fun _ => 1)
        ℓ ≤ ℓ₀ →
        IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
        IntervalIntegrable (fun b => weight b * clockDiscrepancyH L b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
        IntervalIntegrable (fun b => weight b * clockDiscrepancyD L b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
        ∀ m ≥ 3 * q + 10,
          |clockIntegralD L s t| ≤ C / (m : ℝ) * |clockIntegralH L s t| +
            C * ℓ / (m : ℝ) ^ (3 / 2 : ℝ) + clockAdmissibleError E m (flowLambda L βs))
    (δ c₀ Ce Cboundary Cb CopAbs : ℝ) (rankMax : ℕ) (K K' : ℕ → ℝ)
    (q : ℕ) (hq : IsClockCutOrder q) (hrank : clockMaxRank q ≤ rankMax)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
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
            clockAdmissibleError terms m level) := by
  intro M_B ε ς W P wide
  obtain ⟨τe₀, hτe₀, hcoup⟩ := h_clock_coupled_integrated_discrepancy_bound Cb CopAbs δ M_B c₀ K K'
    hδ hc₀ hc₀₁ q hq Ce Cboundary (Real.log 2 / 10) ε ς W P wide
  obtain ⟨Cs, cs, hCs, hcs, hscale⟩ := clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨C_A, hCA, Ls, hLs⟩ := hscale 0
  refine ⟨τe₀, hτe₀, fun τ hτ hττ γ ce Cfixed hCf => ?_⟩
  obtain ⟨c, hc, powers, hpow⟩ := hcoup τ hτ hττ γ ce Cfixed
  refine ⟨powers, fun h r N Klook profileOrder Cσ Cop Cprofile Cmark Cform CI Cweak radius₁ a₁
    radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs hpo => ?_⟩
  obtain ⟨C, hC, E, hEp, hEnn, hEc, L₀, hL₀⟩ := hpow Klook h r N radius₁ a₁ radius₂ a₂ cut CI Cweak
    Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv profileOrder hpo
  refine ⟨C, hC, max 1 (3 * q + 10), le_max_left _ _, E, hEp, hEnn,
    max (max L₀ Ls) 1, le_max_right _ _, fun L hL T => ?_⟩
  have hLL₀ : L ≥ L₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLLs : L ≥ Ls := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  intro hHist hStop a ha1 ha2 mBase hmBase j β₀ βs βt h01 h12 hcrit hflow0 hflowT level hlev hhalf
    m s t
  obtain ⟨hEH, hG, hEn, hW, hSig, hOp, hTF, hRows, hLC, hSV, hPL, hCP, hFR⟩ := hHist
  have hSt : EntryStanding L δ (max 2 M_B) c₀ K K' T Cb CopAbs Klook profileOrder Cop Cprofile
      Cmark Cform CI Cweak τ radius₁ a₁ ε ς W P wide h r N radius₂ a₂ cut Ccut Cpair Ctail Cpiv
      Csrc Crow Csplit Cenv :=
    ⟨hEH, hG, hEn, hW, hOp, hTF, hRows, hCP⟩
  have hFR' := ClockHalvingBlockDiscrepancyBound.fixedRank_mono hrank hFR
  have hcritR : ∀ x : ℝ≥0, x ≤ βt → ENNReal.ofReal (x : ℝ) < criticalIntensity L := fun x hx => by
    rw [ENNReal.ofReal_coe_nnreal]
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 hx) hcrit
  have hs0 : entryS0 L ≤ flowTime L βs := by
    rw [← hflow0]
    exact ClockHalvingBlockDiscrepancyBound.time_mono (by exact_mod_cast h01)
      (hcritR βs h12)
  have hP : ClockHalvingBlockDiscrepancyBound.PtFacts L T := by
    intro x hx0 hxc hs' hT'
    have hbx : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx0
    have hs'' : entryS0 L ≤ flowTime L ((x.toNNReal : ℝ≥0) : ℝ) := by rw [hbx]; exact hs'
    have hT'' : flowTime L ((x.toNNReal : ℝ≥0) : ℝ) ≤ T := by rw [hbx]; exact hT'
    have h := hLs L hLLs T hEH hStop x.toNNReal hxc hs'' hT''
    dsimp only at h
    rw [hbx] at h
    obtain ⟨hdG, -, -, hdl, hlam, -, hr, -, hd, -, -, -⟩ := h
    have hχ := chiReal_pos hxc
    have hGχ : 0 < flowG L x * chiReal L x := by
      by_contra hcon
      have hle' : flowG L x * chiReal L x ≤ 0 := not_lt.1 hcon
      have : (rangeCount L : ℝ) * flowG L x * chiReal L x ≤ 0 := by
        rw [mul_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle'
      linarith
    have hG : 0 < flowG L x := (mul_pos_iff_of_pos_right hχ).1 hGχ
    exact ⟨hdG, hdl, hlam, hG, hd⟩
  have hell : F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt) (fun _ => 1) ≤
      Real.log 2 / 10 := by
    rcases eq_or_lt_of_le h12 with heq | hlt
    · rw [heq]
      unfold F18.weightedTimeIntegral
      simp only [sub_self]
      exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    · have hlt' : (βs : ℝ) < βt := by exact_mod_cast hlt
      have hT1 : flowTime L βt ≤ T := by linarith
      have hb := ClockHalvingBlockDiscrepancyBound.block hP βs.coe_nonneg hlt'
        (hcritR βt le_rfl) hs0 hT1
      refine hb.2.trans ?_
      have hls := (hP (βs : ℝ) βs.coe_nonneg (hcritR βs h12) hs0
        ((ClockHalvingBlockDiscrepancyBound.time_mono hlt'.le (hcritR βt le_rfl)).trans
          hT1)).2.2.1
      have hlt0 := (hP (βt : ℝ) βt.coe_nonneg (hcritR βt le_rfl)
        (hs0.trans (ClockHalvingBlockDiscrepancyBound.time_mono hlt'.le (hcritR βt le_rfl)))
        hT1).2.2.1
      have h2 : flowLambda L βs ≤ 2 * flowLambda L βt := by rw [hlev]; linarith
      have h3 := Real.log_le_log hls h2
      rw [Real.log_mul (by norm_num) hlt0.ne'] at h3
      linarith
  have key := hL₀ L hLL₀ T hSt hStop hSV hPL hFR' βs βt h12 hcrit hs0 (by linarith)
  dsimp only at key
  obtain ⟨i1, i2, i3, i4⟩ := key hell
  have hmge : 3 * q + 10 ≤ m := by
    have h1 : (mBase : ℝ) ≤ (mBase : ℝ) * ((j : ℝ) + 1) ^ a := by
      have h0 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ a :=
        Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by linarith)
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) h0
    have h2 : (mBase : ℝ) ≤ (m : ℝ) := h1.trans (Nat.le_ceil _)
    exact le_trans (le_max_right _ _) (hmBase.trans (Nat.cast_le.1 h2))
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨?_, ?_, ?_⟩
  · convert i2 using 1
    funext b
    ring
  · convert i3 using 1
    funext b
    ring
  · have h4 := i4 m hmge
    rw [hlev] at h4
    refine h4.trans ?_
    have hexp : (m : ℝ) ^ (-3 / 2 : ℝ) = ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hmpos.le]
      norm_num
    have hpos' : 0 < (m : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hmpos _
    have h5 : C * F18.weightedTimeIntegral L s t (fun _ => 1) / (m : ℝ) ^ (3 / 2 : ℝ) ≤
        C * (Real.log 2 / 10) * (m : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [hexp, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hell hC.le) hpos'.le
    linarith

end Z6

end
