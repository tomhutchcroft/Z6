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
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Constant B bulk improvement

The absorption and range estimates bound the increase in the corrected logarithm. The stopped rate
estimate then bounds the correction at the two endpoints.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

private theorem v2_error_nonneg {terms : List ClockErrorTerm} (hnn : ∀ e ∈ terms, 0 ≤ e.coefficient)
    (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ clockAdmissibleError terms m x := by
  unfold clockAdmissibleError
  apply List.sum_nonneg
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨e, he, rfl⟩ := hy
  have hb : (1 : ℝ) ≤ e.base := e.base.2
  exact mul_nonneg (mul_nonneg (mul_nonneg (hnn e he) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (pow_nonneg (by linarith) _)) (Real.rpow_nonneg hx _)

set_option linter.unusedVariables false in
theorem clock_constant_B_bulk_improvement_of_inputs_v2
    (h_clock_corrected_B_absorption_bound :
      ∀ (δ c₀ Ce Cboundary Cb CopAbs : ℝ) (rankMax : ℕ) (K K' : ℕ → ℝ)
        (q : ℕ) (hq : IsClockCutOrder q) (hrank : clockMaxRank q ≤ rankMax)
        (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∀ (M_B ε ς W P wide : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
      ∀ (γ ce Cfixed : ℝ), 0 < γ → 0 < ce → 0 < Cfixed →
      ∃ c > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
      ∀ (h r N : ℕ)
        (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
      1 ≤ profileOrder →
      ∀ a : ℝ, 2 / 3 < a → a < 1 →
      ∃ C > (0 : ℝ), ∃ C_a > (0 : ℝ), ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∃ terms : List ClockErrorTerm, terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
        (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ mBase ≥ m₀,
        let m (j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
        let epsStar := ⨆ j, C / (m j : ℝ)
        epsStar ≤ 1 / 6 →
        ∃ rB : ℝ≥0 → ℝ, ∀ β₀ βt : ℝ≥0, β₀ ≤ βt →
          (βt : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L → flowTime L βt ≤ T - 1 →
          let lamStar := flowLambda L β₀
          let error (j : ℕ) := clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * lamStar)
          let δj (j : ℕ) := C * (Real.log 2 / 10) * (m j : ℝ) ^ (-3 / 2 : ℝ) + error j
          let t := flowTime L βt
          let hPos := fun b => max (clockDiscrepancyH L b) 0
          let hNeg := fun b => max (-clockDiscrepancyH L b) 0
          let A := F18.weightedTimeIntegral L (entryS0 L) t hPos
          let Nneg := F18.weightedTimeIntegral L (entryS0 L) t hNeg
          let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
          let rho : ℝ → ℝ := fun b => |rB b.toNNReal| * (flowG L b * chiReal L b)
          let bnd := C * lamStar ^ κ + 6 * C_a * (Real.log 2 / 10) * (mBase : ℝ) ^ (-3 / 2 : ℝ) +
            6 * (∑' j, error j) + C * (lamStar ^ c + lamStar)
          0 < flowB L β₀ ∧ 0 < flowB L βt ∧ Summable error ∧
          (∀ f ∈ [hPos, hNeg], IntervalIntegrable (fun b : ℝ => flowLambda L b *
            f b.toNNReal * (flowG L b * chiReal L b)) volume (β₀ : ℝ) (βt : ℝ)) ∧
          IntervalIntegrable rho volume (β₀ : ℝ) (βt : ℝ) ∧
          (∀ b : ℝ≥0, β₀ ≤ b → b ≤ βt →
            DifferentiableWithinAt ℝ Q (Set.Ici 0) b ∧
            timeDeriv L Q b = -2 * flowLambda L b * clockDiscrepancyH L b -
              6 * flowLambda L b * clockDiscrepancyD L b + rB b) ∧
          ∃ n : ℕ, ∃ b : Fin (n + 1) → ℝ≥0,
            b 0 = β₀ ∧ b (Fin.last n) = βt ∧ StrictMono b ∧
            (∀ i : Fin n,
              let level := (2 : ℝ) ^ (- (i.val : ℝ)) * lamStar
              flowLambda L (b i.castSucc) = level ∧ level / 2 ≤ flowLambda L (b i.succ) ∧
              (i.val + 1 < n → flowLambda L (b i.succ) = level / 2)) ∧
            let rhs := -(2 - 6 * epsStar) * A + (2 + 6 * epsStar) * Nneg +
              6 * (∑ j : Fin n, δj j.val) + ∫ x in (β₀ : ℝ)..(βt : ℝ), rho x
            Q βt - Q β₀ ≤ rhs ∧ rhs ≤ bnd)
    (h_clock_filter_order_and_range_for_absorption :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
        (a c κ C C_a : ℝ) (ha : 2 / 3 < a) (ha₁ : a < 1)
        (hc : 0 < c) (hκ : 0 < κ) (hC : 0 < C) (hCa : 0 < C_a)
        (m₀ : ℕ) (terms : List ClockErrorTerm),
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
              6 * (∑' j, error j) + C * (lamStar ^ c + lamStar) ≤ η)
    (h_clock_stopped_scale_consequences :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
        ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryHistory L δ (max 2 M_B) c₀ K K' T →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let lam := flowLambda L β
            let dlam := timeDeriv L (flowLambda L) β
            DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
            DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
            DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
            DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
            0 < lam ∧ 0 < clockScale L β ∧
            0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
            |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
            10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
            cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
            (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
              C_A * lam ^ A)
    (δ c₀ Ce Cboundary Cb CopAbs ε ς W P wide : ℝ)
    (rankMax : ℕ) (K K' : ℕ → ℝ)
    (q : ℕ) (hq : IsClockCutOrder q) (hrank : clockMaxRank q ≤ rankMax)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Bbar : ℝ) (hBbar : 0 < Bbar) :
    ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
    ∀ (γ ce Cfixed : ℝ), 0 < γ → 0 < ce → 0 < Cfixed →
    ∀ (h r N : ℕ)
    (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
    (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
    1 ≤ profileOrder →

    ∀ a : ℝ, 2 / 3 < a → a < 1 → ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ mBase ≥ m₀, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      let M_B := 4 * Bbar
      EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
        flowB L β₀ ≤ Bbar) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
        flowB L β ≤ (3 / 2) * Bbar := by
  obtain ⟨τe₀, hτe₀, habs0⟩ := h_clock_corrected_B_absorption_bound δ c₀ Ce Cboundary
    Cb CopAbs rankMax K K' q hq hrank hδ hc₀ hc₀₁ (4 * Bbar) ε ς W P wide
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τ hτ0 hττ γ ce Cfixed hγ hce hCfixed h r N Klook profileOrder Cσ Cop Cprofile Cmark Cform
    CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs
    hprofileOrder
  obtain ⟨c, hc, κ, hκ, powers, habs⟩ := habs0 τ hτ0 hττ γ ce Cfixed hγ hce hCfixed
  obtain ⟨Cs, cₑ, hCs, hcₑ, hstop⟩ :=
    h_clock_stopped_scale_consequences δ (4 * Bbar) c₀ K K' hc₀ hc₀₁
  obtain ⟨_, _, L₂, hL₂⟩ := hstop 0
  obtain ⟨L₃, hL₃⟩ := stopped_reciprocal_coupling δ (max 2 (4 * Bbar)) c₀ K K' hc₀ hc₀₁
  intro a ha ha1
  obtain ⟨C, hC, C_a, hCa, m₀, hm₀, terms, hterms, hnn, L₁, hL₁1, hL₁⟩ := habs h r N Klook profileOrder Cσ Cop Cprofile Cmark Cform CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut
    Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs hprofileOrder a ha ha1
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hden : 0 < 1 + 2 * Cs / C := by positivity
  obtain ⟨m₁, hm₁, hfil⟩ := h_clock_filter_order_and_range_for_absorption δ (4 * Bbar) c₀ K K'
    hc₀ hc₀₁ a c κ C C_a ha ha1 hc hκ hC hCa m₀ terms (2 * Real.log (3 / 2) / (1 + 2 * Cs / C))
    (by positivity)
  refine ⟨m₁, le_trans (le_max_left _ _) hm₁, ?_⟩
  intro mBase hmB
  obtain ⟨hε, L₄, hL₄1, hL₄⟩ := hfil mBase hmB
  refine ⟨max (max (max L₁ L₄) (max L₂ L₃)) 1, le_max_right _ _, ?_⟩
  intro L hL T M_B hEH hCSB hB β hβ hs hT
  have hL1 : 1 ≤ L := by omega
  obtain ⟨b0r, hhalf, hb0β, hb0t⟩ := Auxiliary269.exists_entry_time hL1 hβ hs
  let β₀ : ℝ≥0 := ⟨b0r, by linarith⟩
  have hβ₀le : β₀ ≤ β := by exact_mod_cast hb0β
  have hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast hβ₀le) hβ
  have hflow0 : flowTime L β₀ = entryS0 L := hb0t
  have hBb := hB β₀ hβ₀ hflow0
  have hEH1 := hEH.1
  obtain ⟨hsum, hbnd⟩ := hL₄ L (by omega) T hEH1 hCSB β₀ hβ₀ hflow0
  obtain ⟨rB, hrB⟩ :=
    hL₁ L (by omega) T hEH hCSB mBase (le_trans (by omega) hmB) hε
  obtain ⟨hB0pos, hBtpos, -, -, -, -, n, b, -, -, -, -, hQ⟩ :=
    hrB β₀ β hβ₀le hβ hflow0 hT
  obtain ⟨hQ1, hQ2⟩ := hQ
  have hT0 : flowTime L β₀ ≤ T := by linarith
  obtain ⟨-, -, -, -, hlam0, -, -, hrate0, -⟩ :=
    hL₂ L (by omega) T hEH1 hCSB β₀ hβ₀ hflow0.ge hT0
  obtain ⟨-, -, -, -, hlamt, -, -, hratet, -⟩ :=
    hL₂ L (by omega) T hEH1 hCSB β hβ hs (by linarith)
  have hrec := hL₃ L (by omega) T hEH1 β₀ hβ₀ hflow0 β hβ hs (by linarith)
  obtain ⟨hrec1, -⟩ := hrec
  have hΔ : 0 ≤ flowTime L β - entryS0 L := by linarith
  have hcoef : 0 ≤ (21 / 2 - δ) * (flowTime L β - entryS0 L) :=
    mul_nonneg (by norm_num at hδ ⊢; linarith) hΔ
  have hinv : (flowLambda L β₀)⁻¹ ≤ (flowLambda L β)⁻¹ := by linarith
  have hlamle : flowLambda L β ≤ flowLambda L β₀ := (inv_le_inv₀ hlam0 hlamt).1 hinv
  -- nonnegativity of the pieces of the bound
  have hlpow : 0 ≤ flowLambda L β₀ ^ κ := Real.rpow_nonneg hlam0.le _
  have hlpowc : 0 ≤ flowLambda L β₀ ^ c := Real.rpow_nonneg hlam0.le _
  have hmpow : 0 ≤ (mBase : ℝ) ^ (-3 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have herr : 0 ≤ ∑' j : ℕ, clockAdmissibleError terms
      (⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊) ((2 : ℝ) ^ (-(j : ℝ)) * flowLambda L β₀) :=
    tsum_nonneg fun j => v2_error_nonneg hnn _
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hlam0.le)
  have hbnd' := hbnd
  have hlam_le : flowLambda L β₀ ≤ (2 * Real.log (3 / 2) / (1 + 2 * Cs / C)) / C := by
    rw [le_div_iff₀ hC]
    have h1 : 0 ≤ C * flowLambda L β₀ ^ κ := mul_nonneg hC.le hlpow
    have h2 : 0 ≤ 6 * C_a * (Real.log 2 / 10) * (mBase : ℝ) ^ (-3 / 2 : ℝ) :=
      mul_nonneg (by have := Real.log_pos (one_lt_two); positivity) hmpow
    have h3 : 0 ≤ C * flowLambda L β₀ ^ c := mul_nonneg hC.le hlpowc
    nlinarith only [hbnd', h1, h2, h3, herr]
  set η := 2 * Real.log (3 / 2) / (1 + 2 * Cs / C) with hη
  have hηeq : η * (1 + 2 * Cs / C) = 2 * Real.log (3 / 2) := div_mul_cancel₀ _ hden.ne'
  have hQle : (2 * Real.log (flowB L β) + vRate L β) -
      (2 * Real.log (flowB L β₀) + vRate L β₀) ≤ η := by
    exact le_trans hQ1 (le_trans hQ2 hbnd)
  have hv0 : |vRate L β₀| ≤ Cs * flowLambda L β₀ := by
    have := abs_nonneg (gRate L β₀); have := abs_nonneg (uRate L β₀)
    linarith only [hrate0, this, ‹0 ≤ |gRate L β₀|›]
  have hvt : |vRate L β| ≤ Cs * flowLambda L β := by
    have := abs_nonneg (gRate L β); have := abs_nonneg (uRate L β)
    linarith only [hratet, this, ‹0 ≤ |gRate L β|›]
  have hCsl : Cs * flowLambda L β₀ ≤ Cs * (η / C) := mul_le_mul_of_nonneg_left hlam_le hCs.le
  have hCsl2 : Cs * flowLambda L β ≤ Cs * flowLambda L β₀ := mul_le_mul_of_nonneg_left hlamle hCs.le
  have hexp : η + 2 * (Cs * (η / C)) = 2 * Real.log (3 / 2) := by
    rw [← hηeq]; ring
  have hl0 : Real.log (flowB L β₀) ≤ Real.log Bbar := Real.log_le_log hB0pos hBb
  have h2log : 2 * Real.log (flowB L β) ≤ 2 * Real.log Bbar + 2 * Real.log (3 / 2) := by
    have := (abs_le.mp hv0).2
    have := (abs_le.mp hv0).1
    have := (abs_le.mp hvt).2
    have := (abs_le.mp hvt).1
    linarith
  have hlogle : Real.log (flowB L β) ≤ Real.log ((3 / 2) * Bbar) := by
    rw [Real.log_mul (by norm_num) hBbar.ne']
    linarith
  exact (Real.log_le_log_iff hBtpos (by positivity)).1 hlogle

end Z6
