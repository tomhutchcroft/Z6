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
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.BetaLeFlowB
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Proofs.EntryEarlyWindowHundredthMomentOfInputsAux

/-! # Early-window hundredth moment of the common boundary weight -/

public section

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

namespace Auxiliary2542

/-- Each of the eight power products of the scale sum is at most `2` when `G, V ≤ 1`, `j ≤ 1`. -/
private theorem term_le {d G V : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hG : 0 ≤ G) (hG₁ : G ≤ 1)
    (hV : 0 ≤ V) (hV₁ : V ≤ 1) (i j : Fin 2) :
    let a := twoSourceExponent
    let h (i : Fin 2) : ℝ := ![1, d ^ (7 / 100 : ℝ)] i
    0 ≤ h j * (h i ^ (1 / (1 + a i)) * G ^ (a i / (1 + a i)) * V ^ (a j / 2) +
        h i * V ^ ((a i + a j) / 2)) ∧
      h j * (h i ^ (1 / (1 + a i)) * G ^ (a i / (1 + a i)) * V ^ (a j / 2) +
        h i * V ^ ((a i + a j) / 2)) ≤ 2 := by
  intro a h
  have hh (r : Fin 2) : 0 ≤ h r ∧ h r ≤ 1 := by
    fin_cases r
    · simp [h]
    · exact ⟨by simp only [h]; simp; positivity,
        by simp only [h]; simpa using Real.rpow_le_one hd.le hd₁ (by norm_num)⟩
  have ha (r : Fin 2) : 0 ≤ a r := by fin_cases r <;> norm_num [a, twoSourceExponent]
  obtain ⟨hi₀, hi₁⟩ := hh i
  obtain ⟨hj₀, hj₁⟩ := hh j
  have e1 : 0 ≤ 1 / (1 + a i) := by have := ha i; positivity
  have e2 : 0 ≤ a i / (1 + a i) := by have := ha i; positivity
  have e3 : 0 ≤ a j / 2 := by have := ha j; positivity
  have e4 : 0 ≤ (a i + a j) / 2 := by have := ha i; have := ha j; positivity
  have x₀ : 0 ≤ h i ^ (1 / (1 + a i)) * G ^ (a i / (1 + a i)) * V ^ (a j / 2) := by positivity
  have x₁ : h i ^ (1 / (1 + a i)) * G ^ (a i / (1 + a i)) * V ^ (a j / 2) ≤ 1 := by
    have p1 := Real.rpow_le_one hi₀ hi₁ e1
    have p2 := Real.rpow_le_one hG hG₁ e2
    have p3 := Real.rpow_le_one hV hV₁ e3
    calc
      _ ≤ (1 : ℝ) * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have y₀ : 0 ≤ h i * V ^ ((a i + a j) / 2) := by positivity
  have y₁ : h i * V ^ ((a i + a j) / 2) ≤ 1 := by
    have p := Real.rpow_le_one hV hV₁ e4
    calc
      _ ≤ (1 : ℝ) * 1 := by gcongr
      _ = 1 := by norm_num
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (1 : ℝ) * (1 + 1) := by gcongr
    _ = 2 := by norm_num

/-- The double sum of the scale-sum display is at most `8`. -/
private theorem sum_le {d G V : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hG : 0 ≤ G) (hG₁ : G ≤ 1)
    (hV : 0 ≤ V) (hV₁ : V ≤ 1) :
    let a := twoSourceExponent
    let h (i : Fin 2) : ℝ := ![1, d ^ (7 / 100 : ℝ)] i
    0 ≤ (∑ i : Fin 2, ∑ j : Fin 2, h j * (h i ^ (1 / (1 + a i)) *
          G ^ (a i / (1 + a i)) * V ^ (a j / 2) + h i * V ^ ((a i + a j) / 2))) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, h j * (h i ^ (1 / (1 + a i)) *
          G ^ (a i / (1 + a i)) * V ^ (a j / 2) + h i * V ^ ((a i + a j) / 2))) ≤ 8 := by
  intro a h
  have ht := term_le hd hd₁ hG hG₁ hV hV₁
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (ht i j).1, ?_⟩
  calc _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (ht i j).2
    _ = 8 := by simp only [Fin.sum_univ_two]; norm_num

/-- The exponent count with bounded `G⁻¹`, `V⁻¹` and `λ ≤ C j`. -/
private theorem real_bound {K B j S f : ℝ} (hj : 0 < j) (hj₁ : j ≤ 1) (hK : 0 ≤ K)
    (hB : 0 < B) (hf : f ≤ K * j ^ 2) (hS₀ : 0 ≤ S) (hS : S ≤ 8) :
    f * (B * j ^ (-(1 : ℝ)) * S + B * j ^ 3) ≤ 9 * K * B * j ^ (1 / 20 : ℝ) := by
  have hj1 : j ≤ j ^ (1 / 20 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num : (1 / 20 : ℝ) ≤ 1)
  have hj5 : j ^ 5 ≤ j := by
    calc j ^ 5 ≤ j ^ 1 := pow_le_pow_of_le_one hj.le hj₁ (by norm_num)
      _ = j := pow_one j
  have hinv : j ^ (-(1 : ℝ)) = j⁻¹ := by rw [Real.rpow_neg_one]
  rw [hinv]
  have hx : 0 ≤ B * j⁻¹ * S + B * j ^ 3 := by positivity
  calc _ ≤ K * j ^ 2 * (B * j⁻¹ * S + B * j ^ 3) := mul_le_mul_of_nonneg_right hf hx
    _ = K * B * (j * S + j ^ 5) := by field_simp
    _ ≤ K * B * (j * 8 + j) := by gcongr
    _ = 9 * K * B * j := by ring
    _ ≤ _ := by gcongr

/-- The target's conclusion from the early-window scale sum (entry:analytic#early-kappa-arm-norms) and
the early-window scale facts `0 < β ≤ N`, `c ≤ G`, `c ≤ V`, `0 < λ ≤ C j`. -/
theorem hundredth_moment_of_scale_bounds
    (h_entry_early_window_scale_sum : ∀ (ε : ℝ) (_ : 0 < ε) (Klook : ℝ) (_ : 0 ≤ Klook),
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let G := flowG L β
      let V := flowV L β
      let d := entryJ L
      let rowNorm (g : (Fin 6 → ℤ) → ℝ≥0∞) (m : ℝ) :=
        (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m)
      let Jμ (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) *
        ENNReal.ofReal (normalizedTwoPoint L β (x - z))
      let Φ (x : Fin 6 → ℤ) := ENNReal.ofReal (corrLength L β ^ 6) * Jμ x *
        ∑' z, Jμ z * ENNReal.ofReal (markedKernel L β (x - z))
      let a := twoSourceExponent
      let h (i : Fin 2) : ℝ := ![1, d ^ (7 / 100 : ℝ)] i
      rowNorm Φ 100 ≤ ENNReal.ofReal (C * d ^ (-ε) *
        (∑ i : Fin 2, ∑ j : Fin 2, h j * (h i ^ (1 / (1 + a i)) *
          G ^ (a i / (1 + a i)) * V ^ (a j / 2) + h i * V ^ ((a i + a j) / 2))) + C * d ^ 3))
    (Klook : ℝ) (hKlook : 0 ≤ Klook)
    (hscale : ∃ c Cl N : ℝ, 0 < c ∧ 0 < Cl ∧ ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      0 < (β : ℝ) ∧ (β : ℝ) ≤ N ∧ c ≤ flowG L β ∧ c ≤ flowV L β ∧
        0 < flowLambda L β ∧ flowLambda L β ≤ Cl * entryJ L) :
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
        ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)) := by
  obtain ⟨B, hB, LB, hLB₁, hsum⟩ := h_entry_early_window_scale_sum 1 one_pos Klook hKlook
  obtain ⟨c, Cl, N, hc, hCl, L₁, hs⟩ := hscale
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  let N₁ := max N 1
  let K := (N₁ / continuumC4 ^ 2) * Cl ^ 2 / c ^ 5
  have hK : 0 ≤ K := by unfold K N₁; positivity
  refine ⟨9 * K * B + 1, by positivity, max LB L₁, le_max_of_le_left hLB₁, ?_⟩
  intro L hL β hβ hlo hhi
  have hL₁ : 1 ≤ L := hLB₁.trans (le_of_max_le_left hL)
  obtain ⟨hb, hbN, hcG, hcV, hlam, hlamj⟩ := hs L (le_of_max_le_right hL) β hβ hlo hhi
  obtain ⟨hG₀, hG₁, hV₀, hV₁⟩ := flowG_flowV_bounds hL₁ hβ
  have hj := entryJ_pos hL₁
  have hj₁ : entryJ L ≤ 1 := by
    unfold entryJ
    have : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL₁
    exact inv_le_one_of_one_le₀ this
  have hξ := corrLength_pos' hL₁ hb hβ
  have h1 := hsum L (le_of_max_le_left hL) β hβ hlo hhi
  dsimp only at h1
  have hred := early_rooted_row_reduction hL₁ hβ hG₀ hξ (le_max_of_le_left hbN : (β : ℝ) ≤ N₁)
  refine hred.trans ((mul_le_mul_right h1 _).trans ?_)
  set G := flowG L β
  set V := flowV L β
  set j := entryJ L
  set lam := flowLambda L β
  obtain ⟨hS₀, hS⟩ := sum_le (d := j) hj hj₁ hG₀.le hG₁ hV₀.le hV₁
  have hN₁ : 0 < N₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hf₀ : 0 ≤ (N₁ / continuumC4 ^ 2) * lam ^ 2 / (G ^ 2 * V ^ 3) := by positivity
  have hf : (N₁ / continuumC4 ^ 2) * lam ^ 2 / (G ^ 2 * V ^ 3) ≤ K * j ^ 2 := by
    have hden : c ^ 5 ≤ G ^ 2 * V ^ 3 := by
      calc c ^ 5 = c ^ 2 * c ^ 3 := by ring
        _ ≤ G ^ 2 * V ^ 3 := by gcongr
    have hl2 : lam ^ 2 ≤ (Cl * j) ^ 2 := by gcongr
    unfold K
    rw [div_le_iff₀ (by positivity)]
    calc N₁ / continuumC4 ^ 2 * lam ^ 2 ≤ N₁ / continuumC4 ^ 2 * (Cl * j) ^ 2 := by gcongr
      _ = N₁ / continuumC4 ^ 2 * Cl ^ 2 / c ^ 5 * j ^ 2 * c ^ 5 := by
        field_simp
      _ ≤ _ := by gcongr
  rw [← ENNReal.ofReal_mul hf₀]
  apply ENNReal.ofReal_le_ofReal
  refine (real_bound hj hj₁ hK hB hf hS₀ hS).trans ?_
  have : 0 ≤ j ^ (1 / 20 : ℝ) := by positivity
  nlinarith

/-- The early-window scale facts on the whole window `[s₀/32 - Klook·log(1/j), s₀]`, derived from the
coarse inputs: the window lies in the coarse interval `[C_b R, s₀]` for large `L` (`s₀ = R²`,
`log(1/j) = R - 1`); there `G ≥ 1/2` (EntryEarlyG) and `c j ≤ λ ≤ C j` (history comparison at
lookback `0`); `β > 1/2` because `χ ≤ 1/(1-β)` below the entry intensity (`t = log χ`); and `β ≤ B
= √V/G` gives `β ≤ 2` and `V ≥ β² G² ≥ 1/16`. -/
theorem scale_facts_of_coarse_inputs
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
    ∃ c Cl N : ℝ, 0 < c ∧ 0 < Cl ∧ ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      0 < (β : ℝ) ∧ (β : ℝ) ≤ N ∧ c ≤ flowG L β ∧ c ≤ flowV L β ∧
        0 < flowLambda L β ∧ flowLambda L β ≤ Cl * entryJ L := by
  obtain ⟨Cb, c, _Cabs, hCb, hc, _hCabs, hrest⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨_Cmom, C, _Cσ, hC, _hCσ, L₀, hL₀, hmain⟩ := hrest 0 1 0 le_rfl one_pos
  obtain ⟨Cw, -, hwalk⟩ := entry_walk_initial_bounds
  let M := 32 * (Klook + Cb + 1)
  refine ⟨1 / 16, C, 2, by norm_num, hC, max L₀ (max ⌈Real.exp M⌉₊ (2 ^ 100)), ?_⟩
  intro L hL β hβ hlo hhi
  have hL0 : L₀ ≤ L := le_of_max_le_left hL
  have hLe : ⌈Real.exp M⌉₊ ≤ L := (le_max_left _ _).trans (le_of_max_le_right hL)
  have hL2 : 2 ^ 100 ≤ L := (le_max_right _ _).trans (le_of_max_le_right hL)
  have hL1 : 1 ≤ L := hL₀.trans hL0
  have hrcN : L ≤ rangeCount L := by have := two_mul_le_rangeCount L; omega
  have hrc : (L : ℝ) ≤ rangeCount L := by exact_mod_cast hrcN
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hX : M ≤ Real.log (rangeCount L : ℝ) := by
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos M)
          ((Nat.le_ceil _).trans (by exact_mod_cast hLe))
      _ ≤ _ := Real.log_le_log hLpos hrc
  have hH : Real.log (1 / entryJ L) = Real.log (rangeCount L : ℝ) := by
    rw [one_div, entryJ, inv_inv]
  have key : Cb * entryR L ≤ flowTime L β ∧ 1 ≤ flowTime L β := by
    rw [hH, entryS0_eq] at hlo
    rw [entryR_eq]
    set X := Real.log (rangeCount L : ℝ)
    have hM : M = 32 * (Klook + Cb + 1) := rfl
    have h32 : 32 ≤ X := by linarith
    have hp : (1 + X) * (32 * (Klook + Cb + 1)) ≤ (1 + X) * X :=
      mul_le_mul_of_nonneg_left (hM ▸ hX) (by linarith)
    constructor <;> nlinarith
  obtain ⟨hEG, -, -, -, hblk, -⟩ := hmain L hL0
  have hG : 1 / 2 ≤ flowG L β := hEG β hβ key.1 hhi
  have hb := hblk β hβ key.1 hhi β hβ key.1 hhi (by simp)
  dsimp only at hb
  obtain ⟨-, -, -, -, hl1, hl2, -, -⟩ := hb
  have hj := entryJ_pos hL1
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hb2 : 1 / 2 < (β : ℝ) := by
    by_contra hcon
    push Not at hcon
    have hjle : entryJ L ≤ (1 / 2 : ℝ) ^ (100 : ℕ) := by
      unfold entryJ
      rw [one_div, inv_pow]
      apply inv_anti₀ (by positivity)
      have : ((2 ^ 100 : ℕ) : ℝ) ≤ rangeCount L := by exact_mod_cast hL2.trans hrcN
      simpa only [one_div, inv_inv, Nat.cast_pow, Nat.cast_ofNat] using this
    have hjs : entryJ L ^ (1 / 100 : ℝ) ≤ 1 / 2 := by
      calc entryJ L ^ (1 / 100 : ℝ) ≤ ((1 / 2 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) :=
            Real.rpow_le_rpow hj.le hjle (by norm_num)
        _ = 1 / 2 := by
          rw [show (1 / 100 : ℝ) = ((100 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have hβe : β ≤ (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      linarith
    have hw := hwalk L hL1 β hβe
    dsimp only at hw
    obtain ⟨-, -, -, h1, -⟩ := hw
    have hχ := chiReal_pos hβ'
    have hinv : (1 / 2 : ℝ) ≤ (chiReal L β)⁻¹ := by linarith
    have hχ2 : chiReal L β ≤ 2 := by
      calc chiReal L β = ((chiReal L β)⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) hinv
        _ = 2 := by norm_num
    have ht : flowTime L β ≤ Real.log 2 := by
      unfold flowTime
      exact Real.log_le_log hχ hχ2
    have := Real.log_two_lt_d9
    linarith [key.2]
  have hB := beta_le_flowB hL1 hβ
  obtain ⟨hG0, -, hV0, hV1⟩ := flowG_flowV_bounds hL1 hβ
  unfold flowB at hB
  rw [le_div_iff₀ hG0] at hB
  have hs1 : Real.sqrt (flowV L β) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hV1
  have hsq := Real.sq_sqrt hV0.le
  have hbg : (1 / 2 : ℝ) * (1 / 2) ≤ (β : ℝ) * flowG L β :=
    mul_le_mul hb2.le hG (by norm_num) (by linarith)
  have hb1 : (β : ℝ) * (1 / 2) ≤ (β : ℝ) * flowG L β :=
    mul_le_mul_of_nonneg_left hG (by linarith)
  have h14 : 1 / 4 ≤ Real.sqrt (flowV L β) := by linarith
  have hV16 : (1 / 4 : ℝ) ^ 2 ≤ Real.sqrt (flowV L β) ^ 2 := pow_le_pow_left₀ (by norm_num) h14 2
  refine ⟨by linarith, by linarith, by linarith, by nlinarith,
    lt_of_lt_of_le (mul_pos hc hj) hl1, hl2⟩

end Auxiliary2542

set_option linter.unusedVariables false in
/-- The hypotheses are, in order, the early-window scale sum, the early-window rows and height (not
needed here), and the coarse inputs. -/
theorem entry_early_window_common_boundary_hundredth_moment_of_inputs
    (h_entry_early_window_scale_sum : ∀ (ε : ℝ) (hε : 0 < ε) (Klook : ℝ) (hKlook : 0 ≤ Klook),
      ∃ C : ℝ, 0 < C ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let G := flowG L β
        let V := flowV L β
        let d := entryJ L
        let rowNorm (g : (Fin 6 → ℤ) → ℝ≥0∞) (m : ℝ) :=
          (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m)
        let Jμ (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) *
          ENNReal.ofReal (normalizedTwoPoint L β (x - z))
        let Φ (x : Fin 6 → ℤ) := ENNReal.ofReal (corrLength L β ^ 6) * Jμ x *
          ∑' z, Jμ z * ENNReal.ofReal (markedKernel L β (x - z))
        let a := twoSourceExponent
        let h (i : Fin 2) : ℝ := ![1, d ^ (7 / 100 : ℝ)] i
        rowNorm Φ 100 ≤ ENNReal.ofReal (C * d ^ (-ε) *
          (∑ i : Fin 2, ∑ j : Fin 2, h j * (h i ^ (1 / (1 + a i)) *
            G ^ (a i / (1 + a i)) * V ^ (a j / 2) + h i * V ^ ((a i + a j) / 2))) + C * d ^ 3))
    (h_entry_early_window_rows_and_height : ∀ (W cSrc ς Klook : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς) (hKlook : 0 ≤ Klook),
      ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let j := entryJ L
        let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
        let row (θ : UnitAddTorus (Fin 6)) :=
          volumeBiased L β (fun A => ENNReal.ofReal
            (((A.encard : ℝ≥0∞).toReal / zetaReal L β) * ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
        let tail (cut : ℝ) := ∫⁻ θ in {θ | cut < w θ},
          ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
        let ball := {θ | w θ ≤ j ^ (-(1 / 8) : ℝ)}
        let low (z : Fin 6 → ℤ) := min (markedKernel L β z)
          ‖∫ θ in ball, markedKernelHat L β θ * star (mFourier z θ)‖
        (∫⁻ θ, row θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C * j ^ (-(1 / 1000) : ℝ) *
          flowG L β ^ (-(3 / 2) : ℝ)) ∧
        tail (2 * j ^ (-(3 / 20) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
        tail (j ^ (-(1 / 8) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
        (∀ z, IntegrableOn (fun θ => markedKernelHat L β θ * star (mFourier z θ)) ball ∧
          0 ≤ low z ∧ low z ≤ markedKernel L β z) ∧
        scaledNorm L β 3 low ≤ ENNReal.ofReal (C * j ^ (-ς / 8)) ∧
        scaledNorm L β 2 (fun z => markedKernel L β z - low z) ≤
          ENNReal.ofReal (C * j ^ (7 / 100 : ℝ)) ∧
        (
        let χ := chiReal L β
        let d := entryJ L
        let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
          let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
            d ^ (-(1/8) : ℝ)}
          let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
          if i = 0 then low else markedKernel L b x - low
        let x₀ := d ^ W * χ
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧
          Cb * entryR L ≤ flowTime L (atχ s)) →
        let H := Real.log (1 / d)
        let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          (twoPointOff L (atχ s) A x y).toReal
        let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
            (s * sigmaOff L (atχ s) A x y / τ s A x y)
        let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
        let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          Real.exp (∫ r in s..χ, coeff r A x y / r)
        (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, IntervalIntegrable (fun r => coeff r A x y / r) volume s χ) ∧
        (∀ s ∈ Set.Icc x₀ χ, ∀ x : Fin 6 → ℤ,
          IntegrableOn (fun θ => markedKernelHat L (atχ s) θ * conj (mFourier x θ))
            {θ | torusFreqNorm θ * corrLength L (atχ s) ≤ d ^ (-(1/8) : ℝ)}) ∧
        let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H ^ 4 * qPart i (atχ s) x
        ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
          (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
            source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
          ∀ z ∈ Set.Icc x₀ χ,
          let u := z/χ
          let block := Set.Icc (max x₀ (z/2)) z
          let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
            factor s A x y * source s A x y / χ
          let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
              good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          let major (i : Fin 2) (x : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (2 * good i s x / χ)
          let errRow (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s * err s A x y /
              (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y =
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s)) ∧
          (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y ≤
            ENNReal.ofReal (2 * τ z A x y / χ)) ∧
          (∀ i A x y, ρ i A x y ≤ major i (y-x)) ∧
          (∀ i, (∑' x, major i x) ≤ ENNReal.ofReal (C * Real.log (1/d) ^ 4 * u)) ∧
          scaledNorm L β 3 (fun x => (major 0 x).toReal) ≤
            ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (-ς/8) / u) ∧
          scaledNorm L β 2 (fun x => (major 1 x).toReal) ≤
            ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u)))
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
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
        ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)) := by
  exact Auxiliary2542.hundredth_moment_of_scale_bounds h_entry_early_window_scale_sum Klook hKlook
    (Auxiliary2542.scale_facts_of_coarse_inputs h_entry_coarse_inputs_for_early_analytic_estimates
      Klook hKlook)

end Z6

end
