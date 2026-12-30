module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
import Z6.Proofs.EntryEarlyWindowExplorationGeneralTestBoundOfInputsAux
import Z6.Proofs.EarlierExplorationGeneralTestBoundRateOfInputs
import Z6.Proofs.EarlierExplorationGeneralTestBoundTail
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.EntryCalibratedScalarSlopesAux
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Foundations.RootedLaw
import Z6.Foundations.FlowVariables

/-!
# The general exploration estimate on the early window

The only stopped input of that proof, `(p D_L)⁻¹ ≤ 8 G y` from `ana:beta-window`, is replaced by
the coarse intensity comparison: at a reference intensity `β' ≥ β` with `s₀/32 ≤ t(β') ≤ s₀` and
`t(β') - Klook log(1/j) ≤ t(β)` (`β' = β` when `t(β) ≥ s₀/32`, otherwise `t(β') = s₀/32`), the
relative comparison at `γ = β` and `γ = β_y` (lookback `Klook + W`, since `y ≥ j^W χ`) and `G(β')
≤ 2 G(β)` give `(p D_L)⁻¹ ≤ 16 G y`; the constant is `C = 96`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

/-- (pD_L)⁻¹ ≤ 4Gy comes from the coarse intensity comparison (1-r)/(2G_x r x) ≤ β_x - β_rx inside
entry:analytic#coarse-inputs. The history y ≥ j^W χ lies in the coarse interval (Cb).
C before n, Cρ and L₀ after n. Cb first: the coarse-interval constant is fixed before L. -/
theorem entry_early_window_exploration_general_test_bound_of_inputs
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
    (W : ℝ) (hW : 0 < W) (m : ℝ)
    (hm : 1 ≤ m) (ρ : ℝ) (hρ : 0 < ρ) (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    ∃ Cb : ℝ, 0 < Cb ∧
    ∃ C > (0 : ℝ), ∀ n : ℕ, m ≤ (n : ℝ) →
    ∃ Cρ > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    ∀ βy : ℝ≥0, βy ≤ β → Cb * entryR L ≤ flowTime L βy →
        entryJ L ^ W * chiReal L β ≤ chiReal L βy →
        chiReal L βy ≤ chiReal L β / 2 →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
    ∀ (Mg Λ : ℝ), 0 < Mg → 1 ≤ Λ →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      let U := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        explorationRate L βy g p.1 p.2
      ((eLpNorm Hg (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ ENNReal.ofReal Mg) ∧
      (∫⁻ p, finLift (fun C =>
          ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
            ∫⁻ ω, testedSum g (clusterOff C ω i) p.2 ^ n
              ∂percolationMeasure L βy) p.1 ∂rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg ^ n) ∧
      eLpNorm U (ENNReal.ofReal (2 * m)) (rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg) ∧
      ENNReal.ofReal (zetaReal L β) *
        (∑' v : (Fin 6 → ℤ), twoPoint L β v * g v) ≤
        ENNReal.ofReal (Λ * chiReal L β * Mg)) →
      eLpNorm U (ENNReal.ofReal m) (rootedLaw L β) ≤ ENNReal.ofReal
        (C * flowG L β * chiReal L βy * Mg * entryJ L ^ (-2 * ρ) +
          Cρ * Λ ^ 2 * chiReal L β * Mg *
            entryJ L ^ (((n : ℝ) - 1) * ρ / (2 * m))) := by
  obtain ⟨Cb, c₀, Cabs, hCb, hc₀, hCabs, hco⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨Cmom, Cc, Cσ, hCc, hCσ, L₁, hL₁1, hL₁⟩ := hco (Klook + W) 1 1 (by linarith) one_pos
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1
    ((Auxiliary616.tendsto_mul_entryJ_entryR_pow_four Cc).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  have hm0 : 0 < m := by linarith
  refine ⟨Cb, hCb, 96, by norm_num, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  set k : ℝ := ((n : ℝ) - 1) / (2 * m) with hk
  have hk0 : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  set Ck : ℝ := (k / (Real.exp 1 * (1 / (4 * m)))) ^ k + 1 with hCk
  have hCk0 : 0 ≤ Ck := by
    have : 0 ≤ (k / (Real.exp 1 * (1 / (4 * m)))) ^ k :=
      Real.rpow_nonneg (div_nonneg hk0 (mul_nonneg (Real.exp_pos 1).le
        (one_div_nonneg.2 (by linarith)))) _
    linarith
  refine ⟨3 * Ck + 2, by linarith, max (max L₁ L₂) 1, le_max_right _ _, ?_⟩
  intro L hL β hβ hlow hup βy hβy hCbRy hjW hhalf g Mg Λ hMg hΛ Hg U hyp
  obtain ⟨h1, h2, h3, h4⟩ := hyp
  have hLL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLL2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  -- the parameters `j` and `Real.log (1 / entryJ L) = log (1/j)`
  have hJ0 : 0 < entryJ L := entryJ_pos hL1
  have hJ1 : entryJ L < 1 := Auxiliary521.entryJ_lt_one hL1
  have hJhalf : entryJ L ≤ 1 / 2 := by
    have h := two_mul_le_rangeCount L
    have h2 : (2 : ℝ) ≤ (rangeCount L : ℕ) := by exact_mod_cast (by omega : 2 ≤ rangeCount L)
    unfold entryJ
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hH0 : 0 ≤ Real.log (1 / entryJ L) := Real.log_nonneg (by rw [le_div_iff₀ hJ0]; linarith)
  have hR1 : 1 ≤ entryR L := one_le_entryR hL1
  have hHR : Real.log (1 / entryJ L) ≤ entryR L := by
    rw [entryR, one_div]
    linarith
  have hR4 : entryR L ≤ entryR L ^ 4 := le_self_pow₀ hR1 (by norm_num)
  have hε : Cc * entryJ L * Real.log (1 / entryJ L) ≤ 1 / 8 := by
    have h := hL₂ L hLL2
    have : Cc * entryJ L * Real.log (1 / entryJ L) ≤ Cc * (entryJ L * entryR L ^ 4) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hHR.trans hR4) (mul_pos hCc hJ0).le
    linarith
  have hε0 : 0 ≤ Cc * entryJ L * Real.log (1 / entryJ L) := by positivity
  have hs0 : 0 ≤ entryS0 L := by unfold entryS0; positivity
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβy' : (βy : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast hβy) hβ
  have hβy'' : ENNReal.ofReal (βy : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hy : 0 < chiReal L βy := chiReal_pos hβy''
  have hKH : 0 ≤ Klook * Real.log (1 / entryJ L) := mul_nonneg hKlook hH0
  have hWH : 0 ≤ W * Real.log (1 / entryJ L) := mul_nonneg hW.le hH0
  -- the reference intensity `β'`: `s₀/32 ≤ t(β') ≤ s₀`, `t(β') - Klook H ≤ t(β)`
  have hex : ∃ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L ∧ β ≤ b ∧
      entryS0 L / 32 ≤ flowTime L b ∧ flowTime L b ≤ entryS0 L ∧
      flowTime L b - Klook * Real.log (1 / entryJ L) ≤ flowTime L β ∧ flowTime L β ≤ flowTime L b := by
    by_cases hcase : entryS0 L / 32 ≤ flowTime L β
    · exact ⟨β, hβ, le_rfl, hcase, hup, by linarith, le_rfl⟩
    · replace hcase := lt_of_not_ge hcase
      obtain ⟨b, hbc, hbt⟩ := Auxiliary415.exists_start hL1 (s := entryS0 L / 32) (by linarith)
      have hbc' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
        rwa [ENNReal.ofReal_coe_nnreal]
      have hβb : β ≤ b := by
        by_contra hcon
        replace hcon := lt_of_not_ge hcon
        have := Auxiliary603.flowTime_mono (L := L) (le_of_lt (show (b : ℝ) < β from hcon)) hβ'
        linarith
      refine ⟨b, hbc, hβb, hbt.ge, by linarith, by linarith, by linarith⟩
  obtain ⟨b, hbc, hβb, hb32, hbs0, hbK, hβbt⟩ := hex
  obtain ⟨-, -, -, -, hB1, hB2⟩ := hL₁ L hLL1
  obtain ⟨hCbR, hcG', -, -, -, -, -, -, hb32', -, -, -, -, -, -, -, -, -, -, -, -, -, hdiff⟩ :=
    hB2 b hbc hb32 hbs0
  have hKW : (Klook + W) * Real.log (1 / entryJ L) =
      Klook * Real.log (1 / entryJ L) + W * Real.log (1 / entryJ L) := by ring
  have hCbRb : Cb * entryR L ≤ flowTime L b := by
    have : Cb * entryR L ≤ flowTime L b - (Klook + W) * Real.log (1 / entryJ L) := hCbR
    linarith
  have hCbRβ : Cb * entryR L ≤ flowTime L β := by
    have : Cb * entryR L ≤ flowTime L b - (Klook + W) * Real.log (1 / entryJ L) := hCbR
    linarith
  have habs : |flowTime L β - flowTime L b| ≤ (Klook + W) * Real.log (1 / entryJ L) := by
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨hG0, -, -, -, -, -, -, hGrel⟩ := hB1 β hβ hCbRβ hup b hbc hCbRb hbs0 habs
  have hGrel' : |flowG L b / flowG L β - 1| ≤ Cc * entryJ L * Real.log (1 / entryJ L) := hGrel
  have hG' : 0 < flowG L b := lt_of_lt_of_le hc₀ hcG'
  have hbχ : 0 < chiReal L b := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  -- `t(β_y) ≥ t(β) - W H`
  have htβy : flowTime L β - W * Real.log (1 / entryJ L) ≤ flowTime L βy := by
    have hl := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hJ0 W) hχ) hjW
    rw [Real.log_mul (Real.rpow_pos_of_pos hJ0 W).ne' hχ.ne', Real.log_rpow hJ0] at hl
    have hHj : Real.log (1 / entryJ L) = -Real.log (entryJ L) := by rw [one_div, Real.log_inv]
    unfold flowTime
    rw [hHj]
    linarith
  have hd1 := hdiff β hβb (by linarith)
  have hd2 := hdiff βy (hβy.trans hβb) (by linarith)
  have hwin := Auxiliary2626.window_of_reference hG0 hG' hχ hbχ hy hhalf hε0 hε hGrel' hd1.2.2.2 hd2.2.2.2
  have hβb' : (β : ℝ) ≤ b := by exact_mod_cast hβb
  have hpD := Auxiliary2626.pD_inv_le βy.2 (by exact_mod_cast hβy) (by linarith)
    hJ0 hJhalf (by linarith : 0 < 2 * flowG L β) hχ hy hhalf hwin
  have hlt : βy < β := by
    refine lt_of_le_of_ne hβy fun h => ?_
    rw [h] at hhalf
    linarith
  have hΛ0 : 0 < Λ := by linarith
  have hd : 0 < ((β : ℝ) - (βy : ℝ)) * entryJ L :=
    mul_pos (sub_pos.2 (by exact_mod_cast hlt)) hJ0
  set p : ℝ := 1 - Real.exp (-(((β : ℝ) - (βy : ℝ)) * entryJ L)) with hp
  have hp0 : 0 < p := by
    rw [hp]
    linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hd)]
  set c : ℝ := p / entryJ L / 2 with hc
  have hc0 : 0 < c := div_pos (div_pos hp0 hJ0) two_pos
  set ci : ℝ := c⁻¹ with hci
  have hci0 : 0 < ci := inv_pos.2 hc0
  have hciG : ci ≤ 32 * flowG L β * chiReal L βy := by
    have : ci = 2 * (p / entryJ L)⁻¹ := by rw [hci, hc, inv_div, div_eq_mul_inv]
    have hpD' : (p / entryJ L)⁻¹ ≤ 8 * (2 * flowG L β) * chiReal L βy := hpD
    rw [this]
    linarith [hpD']
  set w : ℝ := entryJ L ^ ρ with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hJ0 ρ
  have hw1 : w ≤ 1 := Real.rpow_le_one hJ0.le hJ1.le hρ.le
  set t : ℝ := w⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hw0
  have ht1 : 1 ≤ t := (one_le_inv₀ hw0).2 hw1
  have htlam : entryJ L ^ (-ρ) = t := by rw [Real.rpow_neg hJ0.le]
  have ht2 : entryJ L ^ (-2 * ρ) = t * t := by
    rw [show -2 * ρ = -ρ + -ρ by ring, Real.rpow_add hJ0, htlam]
  set e : ℝ := ((n : ℝ) - 1) * ρ / (2 * m) with he
  set V : ℝ := entryJ L ^ e with hV
  have hV0 : 0 ≤ V := Real.rpow_nonneg hJ0.le _
  have htk : t ^ (-k) = V := by
    rw [← htlam, ← Real.rpow_mul hJ0.le, hV, he, hk]
    congr 1
    ring
  have hwV : (w ^ (n - 1)) ^ (1 / (2 * m)) = V := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le, ← Real.rpow_mul hJ0.le, hV, he]
    congr 1
    rw [Nat.cast_sub hn1]
    push_cast
    ring
  have hW0 : 0 < w ^ (n - 1) := pow_pos hw0 _
  have hW1 : w ^ (n - 1) ≤ 1 := pow_le_one₀ hw0.le hw1
  set a : ℝ := t * Mg with ha
  have ha0 : 0 < a := mul_pos ht0 hMg
  obtain ⟨E, hEpt, hEint⟩ := earlier_exploration_general_test_bound_rate_of_inputs
    earlier_exploration_general_test_bound_tail L hL1 β hβ βy hβy g a ha0 t ht1
  have : IsProbabilityMeasure (rootedLaw L β) := isProbabilityMeasure_rootedLaw hβ
  have hAE := Auxiliary2626.aemeasurable_rootedLaw L β
  set E' := (hAE E).mk E with hE'
  have hE'm : Measurable E' := (hAE E).measurable_mk
  have hEE' : E =ᵐ[rootedLaw L β] E' := (hAE E).ae_eq_mk
  set S : Set (Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) := {q | 1 < E' q} with hSdef
  have hS : MeasurableSet S := measurableSet_lt measurable_const hE'm
  set Ua : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞ :=
    fun q => Auxiliary2626.truncRate L βy g (ENNReal.ofReal a) q.1 q.2 with hUa
  have hUaU : ∀ q, Ua q ≤ U q := fun q => Auxiliary2626.truncRate_le L βy g _ q.1 q.2
  have hgood : ∀ᵐ q ∂rootedLaw L β, q ∉ S →
      Ua q ≤ ENNReal.ofReal ci * Hg q + ENNReal.ofReal (ci * (a * (t + 1))) := by
    filter_upwards [hEE'] with q hq hqS
    have hEq : E q ≤ 1 := by rw [hq]; exact not_lt.1 hqS
    have hpt : ENNReal.ofReal c * Ua q ≤
        Hg q + ENNReal.ofReal a * (ENNReal.ofReal t + E q) := hEpt q
    calc Ua q = ENNReal.ofReal ci * (ENNReal.ofReal c * Ua q) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hci0.le, hci, inv_mul_cancel₀ hc0.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ci * (Hg q + ENNReal.ofReal a * (ENNReal.ofReal t + 1)) := by
          gcongr
          exact hpt.trans (by gcongr)
      _ = _ := by
          rw [mul_add, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add ht0.le zero_le_one,
            ← ENNReal.ofReal_mul ha0.le, ← ENNReal.ofReal_mul hci0.le]
  have hsplit := Auxiliary2626.eLpNorm_le_of_split (μ := rootedLaw L β) hm (hAE U) (hAE Ua) hS
    (H := fun q => ENNReal.ofReal ci * Hg q) (B := ENNReal.ofReal (ci * (a * (t + 1))))
    (s := ENNReal.ofReal (Λ * chiReal L β * Mg)) ENNReal.ofReal_ne_top (ae_of_all _ hUaU) hgood
  -- the bounded part
  have hT1 : eLpNorm (fun q => ENNReal.ofReal ci * Hg q) (ENNReal.ofReal m) (rootedLaw L β) ≤
      ENNReal.ofReal (ci * Mg) := by
    rw [Auxiliary2626.eLpNorm_const_mul_eq (hAE Hg) ENNReal.ofReal_ne_top hm0,
      ENNReal.ofReal_mul hci0.le]
    gcongr
    exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hn)).trans h1
  -- the event `E_u > 1`
  have hX : ENNReal.ofReal (zetaReal L β) * (∑' v : (Fin 6 → ℤ), twoPoint L β v * g v) /
      ENNReal.ofReal (chiReal L β * a) ≤ ENNReal.ofReal Λ := by
    have hχa : 0 < chiReal L β * a := mul_pos hχ ha0
    calc _ ≤ ENNReal.ofReal (Λ * chiReal L β * Mg) / ENNReal.ofReal (chiReal L β * a) := by
          gcongr
      _ = ENNReal.ofReal (Λ * chiReal L β * Mg / (chiReal L β * a)) :=
          (ENNReal.ofReal_div_of_pos hχa).symm
      _ ≤ ENNReal.ofReal Λ := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ hχa]
          have h0 : 0 ≤ Λ * chiReal L β * Mg := (mul_pos (mul_pos hΛ0 hχ) hMg).le
          have := mul_le_mul_of_nonneg_left ht1 h0
          have hr : Λ * (chiReal L β * a) = Λ * chiReal L β * Mg * t := by rw [ha]; ring
          rw [hr]
          linarith
  have hint : ∫⁻ q, E q ∂rootedLaw L β ≤ ENNReal.ofReal (3 * Real.exp (-t / 2) * Λ) := by
    refine hEint.trans ?_
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * Real.exp (-t / 2))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ (ENNReal.ofReal Λ) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hX (by norm_num)
      _ ≤ (ENNReal.ofReal Λ) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hΛ) (by norm_num)
      _ = ENNReal.ofReal Λ := ENNReal.rpow_one _
  have hμS : (rootedLaw L β) S ≤ ENNReal.ofReal (3 * Real.exp (-t / 2) * Λ) := by
    calc (rootedLaw L β) S ≤ (rootedLaw L β) {q | 1 ≤ E' q} :=
          measure_mono fun q hq => show 1 ≤ E' q from le_of_lt hq
      _ ≤ (∫⁻ q, E' q ∂rootedLaw L β) / 1 :=
          meas_ge_le_lintegral_div hE'm.aemeasurable one_ne_zero ENNReal.one_ne_top
      _ = ∫⁻ q, E q ∂rootedLaw L β := by
          rw [div_one]
          exact lintegral_congr_ae hEE'.symm
      _ ≤ _ := hint
  have hr2m : 0 ≤ 1 / (2 * m) := one_div_nonneg.2 (by linarith)
  have hT2 : (rootedLaw L β) S ^ (1 / (2 * m)) ≤ ENNReal.ofReal (3 * Λ * (Ck * V)) := by
    calc _ ≤ ENNReal.ofReal (3 * Real.exp (-t / 2) * Λ) ^ (1 / (2 * m)) :=
          ENNReal.rpow_le_rpow hμS hr2m
      _ = ENNReal.ofReal ((3 * Real.exp (-t / 2) * Λ) ^ (1 / (2 * m))) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hr2m
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          refine (Auxiliary2626.rpow_tail_le hΛ hm).trans ?_
          have h := Auxiliary2626.exp_neg_le_const_rpow hk0 (one_div_pos.2 (by linarith : 0 < 4 * m)) ht0
          rw [htk] at h
          exact mul_le_mul_of_nonneg_left h (by linarith)
  -- the omitted part
  have hn1' : n - 1 + 1 = n := Nat.sub_add_cancel hn1
  have hR : ∫⁻ q, (U q - Ua q) ∂rootedLaw L β ≤
      ENNReal.ofReal (Λ * chiReal L β * Mg * w ^ (n - 1)) := by
    have hpt : ∀ q, U q - Ua q ≤ Auxiliary2626.omitRate L βy g (ENNReal.ofReal a) q.1 q.2 := fun q =>
      tsub_le_iff_left.2 (Auxiliary2626.explorationRate_le_trunc_add_omit L βy g _ q.1 q.2)
    have hom := Auxiliary2626.lintegral_omitRate_le (rootedLaw L β) (fun q => q) L βy g
      (a := ENNReal.ofReal a) (by simpa using ha0) ENNReal.ofReal_ne_top (n - 1)
    rw [hn1'] at hom
    have hMgn : Mg ^ n = Mg ^ (n - 1) * Mg := by rw [← pow_succ, hn1']
    calc _ ≤ ∫⁻ q, Auxiliary2626.omitRate L βy g (ENNReal.ofReal a) q.1 q.2 ∂rootedLaw L β :=
          lintegral_mono hpt
      _ ≤ _ := hom
      _ ≤ ENNReal.ofReal (Λ * chiReal L β * Mg ^ n) / ENNReal.ofReal a ^ (n - 1) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_pow ha0.le, ← ENNReal.ofReal_div_of_pos (pow_pos ha0 _)]
          congr 1
          rw [ha, ht, mul_pow, inv_pow, hMgn]
          field_simp
  set s : ℝ := Λ * chiReal L β * Mg with hs
  have hs0' : 0 < s := mul_pos (mul_pos hΛ0 hχ) hMg
  have hT4 : ENNReal.ofReal s ^ (1 - 1 / m) * (∫⁻ q, (U q - Ua q) ∂rootedLaw L β) ^ (1 / m) ≤
      ENNReal.ofReal (s * V) := by
    have h1m : 0 ≤ 1 - 1 / m := by
      rw [sub_nonneg, div_le_one hm0]
      exact hm
    have hrm : 0 ≤ 1 / m := one_div_nonneg.2 hm0.le
    calc _ ≤ ENNReal.ofReal s ^ (1 - 1 / m) * ENNReal.ofReal (s * w ^ (n - 1)) ^ (1 / m) :=
          by gcongr
      _ = ENNReal.ofReal (s ^ (1 - 1 / m) * (s * w ^ (n - 1)) ^ (1 / m)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hs0'.le h1m,
            ENNReal.ofReal_rpow_of_nonneg (mul_pos hs0' hW0).le hrm,
            ENNReal.ofReal_mul (Real.rpow_nonneg hs0'.le _)]
      _ ≤ ENNReal.ofReal (s * V) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.mul_rpow hs0'.le hW0.le, ← mul_assoc, ← Real.rpow_add hs0',
            show 1 - 1 / m + 1 / m = (1 : ℝ) by ring, Real.rpow_one, ← hwV]
          refine mul_le_mul_of_nonneg_left ?_ hs0'.le
          exact Real.rpow_le_rpow_of_exponent_ge hW0 hW1
            (one_div_le_one_div_of_le hm0 (by linarith))
  have hT5 : (rootedLaw L β) {q | ENNReal.ofReal s < U q - Ua q} ^ (1 / (2 * m)) ≤
      ENNReal.ofReal V := by
    have hmu : (rootedLaw L β) {q | ENNReal.ofReal s < U q - Ua q} ≤
        ENNReal.ofReal (w ^ (n - 1)) := by
      calc _ ≤ (rootedLaw L β) {q | ENNReal.ofReal s ≤ U q - Ua q} :=
            measure_mono fun q hq => show ENNReal.ofReal s ≤ U q - Ua q from le_of_lt hq
        _ ≤ (∫⁻ q, (U q - Ua q) ∂rootedLaw L β) / ENNReal.ofReal s :=
            meas_ge_le_lintegral_div (hAE _) (by simpa using hs0') ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (s * w ^ (n - 1)) / ENNReal.ofReal s := by gcongr
        _ = ENNReal.ofReal (w ^ (n - 1)) := by
            rw [← ENNReal.ofReal_div_of_pos hs0']
            congr 1
            field_simp
    calc _ ≤ ENNReal.ofReal (w ^ (n - 1)) ^ (1 / (2 * m)) := ENNReal.rpow_le_rpow hmu hr2m
      _ = ENNReal.ofReal V := by rw [ENNReal.ofReal_rpow_of_nonneg hW0.le hr2m, hwV]
  -- assembly
  have hP1 : ci * Mg + ci * (a * (t + 1)) ≤ 96 * flowG L β * chiReal L βy * Mg * (t * t) := by
    have key : 96 * flowG L β * chiReal L βy * Mg * (t * t) - (ci * Mg + ci * (a * (t + 1))) =
        3 * Mg * (t * t) * (32 * flowG L β * chiReal L βy - ci) +
          ci * Mg * ((2 * t + 1) * (t - 1)) := by rw [ha]; ring
    have hA : 0 ≤ 3 * Mg * (t * t) * (32 * flowG L β * chiReal L βy - ci) :=
      mul_nonneg (by positivity) (by linarith)
    have hB : 0 ≤ ci * Mg * ((2 * t + 1) * (t - 1)) :=
      mul_nonneg (mul_pos hci0 hMg).le (mul_nonneg (by linarith) (by linarith))
    linarith
  have hP2 : s * (3 * Λ * (Ck * V)) + (s * V + s * V) ≤
      (3 * Ck + 2) * Λ ^ 2 * chiReal L β * Mg * V := by
    have key : (3 * Ck + 2) * Λ ^ 2 * chiReal L β * Mg * V -
        (s * (3 * Λ * (Ck * V)) + (s * V + s * V)) =
          2 * (Λ * (chiReal L β * Mg * V) * (Λ - 1)) := by rw [hs]; ring
    have hZ : 0 ≤ 2 * (Λ * (chiReal L β * Mg * V) * (Λ - 1)) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hΛ0.le
        (mul_nonneg (mul_pos hχ hMg).le hV0)) (by linarith))
    linarith
  calc eLpNorm U (ENNReal.ofReal m) (rootedLaw L β) ≤ _ := hsplit
    _ ≤ (ENNReal.ofReal (ci * Mg) + ENNReal.ofReal (ci * (a * (t + 1))) +
          ENNReal.ofReal s * ENNReal.ofReal (3 * Λ * (Ck * V))) +
        (ENNReal.ofReal (s * V) + ENNReal.ofReal s * ENNReal.ofReal V) :=
        add_le_add (add_le_add (add_le_add hT1 le_rfl) (mul_le_mul' h3 hT2))
          (add_le_add hT4 (mul_le_mul' h3 hT5))
    _ = ENNReal.ofReal ((ci * Mg + ci * (a * (t + 1)) + s * (3 * Λ * (Ck * V))) +
          (s * V + s * V)) := by
        have h0 : 0 ≤ 3 * Λ * (Ck * V) := by positivity
        rw [← ENNReal.ofReal_mul hs0'.le, ← ENNReal.ofReal_mul hs0'.le,
          ← ENNReal.ofReal_add (mul_pos hci0 hMg).le (mul_pos hci0 (mul_pos ha0 (by linarith))).le,
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hs0'.le h0),
          ← ENNReal.ofReal_add (mul_nonneg hs0'.le hV0) (mul_nonneg hs0'.le hV0),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [ht2]
        linarith

end Z6
