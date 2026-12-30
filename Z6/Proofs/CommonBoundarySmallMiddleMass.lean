module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.FlowVariables
import Z6.Proofs.FourierVarianceThresholds

/-! # Small middle-cluster mass -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The cutoff is the real radius `(G χ r)²` compared with the site count. No rounding of the
susceptibility fraction or size threshold is needed. -/
theorem common_boundary_small_middle_mass_of_inputs
    (h_small_seed_intensity_and_likelihood : ∀ (C₀ : ℝ),
        (∀ q₀ : ℝ, 1 < q₀ → ∃ C : ℝ,
          ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
          1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
          ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
          (βx : ℝ≥0∞) < criticalIntensity L →
          ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ A, f A ≤ 1) →
          volumeBiased L βx (fun A =>
              if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
            ENNReal.ofReal C * (susceptibility L βy / susceptibility L βx) *
              volumeBiased L βy f ^ (1 - 1 / q₀)) ∧
        ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ,
          ∀ (L : ℕ), 1 ≤ L → ∀ (βy βx : ℝ≥0) (R : ℝ),
          1 / 2 ≤ (βy : ℝ) → βy < βx → (βx : ℝ) ≤ 2 → 0 ≤ R →
          ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
          ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U →
          ∀ next : List (Bond × Bool) → Option Bond,
          let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
            (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
          let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
            insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
          let cap := ⌊R⌋₊ + 1
          let N := rangeCount L * cap
          (∀ ω m e, next (run ω m) = some e →
            e ∉ (run ω m).map Prod.fst ∧ 0 < bondRate L e ∧
              (∀ x ∈ e.1, x ∉ U) ∧
              ∃ v w, e.1 = s(v, w) ∧ v ∈ disc (run ω m) ∧ w ∉ disc (run ω m)) →
          (∀ ω m, cap ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
          (∀ ω, next (run ω N) = none) →
          (∀ ω : Bond → Bool, (∀ e, ω e = true → 0 < bondRate L e) →
            (disc (run ω N)).ncard < cap → disc (run ω N) = clusterOff U ω u) →
          let p := fun b : ℝ≥0 => 1 - Real.exp (-((b : ℝ) * entryJ L))
          let ratio := fun T : List (Bond × Bool) =>
            (T.map fun ans => if ans.2 = true then p βx / p βy else (1 - p βx) / (1 - p βy)).prod
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ((clusterOff U ω u).encard : ℝ≥0∞) *
              ENNReal.ofReal (ratio (run ω N) ^ r) ∂percolationMeasure L βy) ≤
            ENNReal.ofReal C * offMoment L βy U 1 u)
    (h_beta_difference_on_common_boundary_window : ∀ (A : ℝ) (hA : 0 < A)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let x := chiReal L β
            let d := flowLambda L β
            ∀ (r : ℝ), d ^ A ≤ r → 0 < r → r < 1 →
            ∀ βr : ℝ≥0, (βr : ℝ≥0∞) < criticalIntensity L →
              entryS0 L / 2 ≤ flowTime L βr → chiReal L βr = r * x →
              (1 - r) / (2 * G * r * x) ≤ (β : ℝ) - (βr : ℝ) ∧
                (β : ℝ) - (βr : ℝ) ≤ 1 / (G * r * x))
    (h_stopped_scale_window
 : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let d := flowLambda L β
        let R (r : ℝ) := (G * x * r) ^ 2
        let rstar := d ^ (3 / 5 : ℝ)
        volumeBiased L β (fun C =>
            if (C.encard : ℝ≥0∞) ≤ ENNReal.ofReal (R rstar) then 1 else 0) ≤
          ENNReal.ofReal (C₁ * rstar) := by
  obtain ⟨C, hseed⟩ := (h_small_seed_intensity_and_likelihood 1).1 2 (by norm_num)
  obtain ⟨Lβ, hwindow⟩ :=
    h_beta_difference_on_common_boundary_window (3 / 5) (by norm_num) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨c, hc, _, _, _, _, _, _, Lw, hstopped⟩ :=
    h_stopped_scale_window (3 / 5) 1 (by norm_num) zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  refine ⟨max 1 C, max 1 (max Lβ Lw), ?_⟩
  intro L hL T history β hβ hentry hT G x d R rstar
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hLβ : Lβ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLw : Lw ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨_, hlookback, hbounds⟩ := hstopped L hLw T history
  have hs₀ : 0 ≤ entryS0 L := sq_nonneg _
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith
  have hβreal : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hβlo, hβhi, _, hGlo, _⟩ := hbounds β hβ hhalf hT
  have hd : 0 < d := flowLambda_pos hL₁ (by linarith) hβreal
  have hx : 0 < x := chiReal_pos hβreal
  have hG : 0 < G := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hGlo
  have hr : 0 < rstar := Real.rpow_pos_of_pos hd _
  by_cases hrlt : rstar < 1
  · obtain ⟨βs, hβs_le, hβs_half, hβs_time⟩ := (hlookback β hβ hentry hT).2.2.2.2
    have hβs : (βs : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.coe_le_coe.mpr hβs_le).trans_lt hβ
    have hβsreal : ENNReal.ofReal (βs : ℝ) < criticalIntensity L := by simpa using hβs
    have hlog : (3 / 5 : ℝ) * Real.log (1 / d) = -Real.log rstar := by
      change (3 / 5 : ℝ) * Real.log (1 / d) = -Real.log (d ^ (3 / 5 : ℝ))
      rw [one_div, Real.log_inv, Real.log_rpow hd]
      ring
    have hβs_time' : flowTime L βs = flowTime L β + Real.log rstar := by
      change flowTime L βs = flowTime L β - (3 / 5) * Real.log (1 / d) at hβs_time
      rw [hβs_time, hlog, sub_neg_eq_add]
    have hβs_T : flowTime L βs ≤ T := by
      rw [hβs_time']
      linarith only [Real.log_nonpos hr.le hrlt.le, hT]
    have hβs_lo := (hbounds βs hβs hβs_half hβs_T).1
    have hχs : chiReal L βs = rstar * x := by
      rw [← exp_flowTime hβsreal, hβs_time', Real.exp_add, exp_flowTime hβreal,
        Real.exp_log hr, mul_comm]
    obtain ⟨hgaplo, hgaphi⟩ :=
      hwindow L hLβ T history β hβ hhalf hT rstar le_rfl hr hrlt βs hβs hβs_half hχs
    have hβs_lt : βs < β := NNReal.coe_lt_coe.mp (sub_pos.mp
      ((div_pos (sub_pos.mpr hrlt) (by positivity)).trans_le hgaplo))
    have hcutoff : ((β : ℝ) - (βs : ℝ)) * Real.sqrt (R rstar) ≤ 1 := by
      change ((β : ℝ) - (βs : ℝ)) * Real.sqrt ((G * x * rstar) ^ 2) ≤ 1
      rw [Real.sqrt_sq (by positivity)]
      apply (le_div_iff₀ (mul_pos (mul_pos hG hx) hr)).mp
      simpa only [mul_right_comm] using hgaphi
    have hratio : susceptibility L βs / susceptibility L β = ENNReal.ofReal rstar := by
      have hratioReal : chiReal L βs / chiReal L β = rstar := by
        rw [hχs, mul_div_cancel_right₀ _ hx.ne']
      rw [← hratioReal, ENNReal.ofReal_div_of_pos hx, chiReal_coe, show x = _ from chiReal_coe L β,
        ENNReal.ofReal_toReal (susceptibility_lt_top hβs).ne,
        ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
    have hmass := hseed L hL₁ βs β (R rstar) hβs_lo hβs_lt hβhi
      (show 0 ≤ R rstar from sq_nonneg _) hcutoff hβ (fun _ => 1) (fun _ => le_rfl)
    rw [Auxiliary265.volumeBiased_one hβs, ENNReal.one_rpow, mul_one, hratio] at hmass
    calc
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal rstar := hmass
      _ ≤ ENNReal.ofReal (max 1 C) * ENNReal.ofReal rstar :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le
      _ = ENNReal.ofReal (max 1 C * rstar) :=
        (ENNReal.ofReal_mul (zero_le_one.trans (le_max_left _ _))).symm
  · have hrge : 1 ≤ rstar := le_of_not_gt hrlt
    calc
      _ ≤ volumeBiased L β (fun _ => 1) := Auxiliary265.volumeBiased_mono' fun A => by split_ifs <;> simp
      _ = 1 := Auxiliary265.volumeBiased_one hβ
      _ ≤ ENNReal.ofReal (max 1 C * rstar) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hrge)

end Z6
