module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.FlowVariables

/-!
# Mixed return: the small-scale gain

Conditional proof of `mixed_return_small_scale_gain`. The proof uses the window estimates (beta at
least 1/2 and beta squared G squared at most V) and the scale lower bound `G ≥ c λ^θ`, together
with `B ≤ M` from the entry history.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary1022

lemma rpow_identity (h a V G u v : ℝ) (hh : 0 < h) (hV : 0 < V) (hG : 0 < G) (hu : 0 < u)
    (hv : 0 < v) (ha : 0 < a) :
    (h * V ^ (a / 2) * u ^ (-a) * v) ^ (1 / (1 + a)) * (G * u) ^ (a / (1 + a)) =
      (h ^ (1 / (1 + a)) * G ^ (a / (1 + a)) * Real.sqrt V) *
        (v / Real.sqrt V) ^ (1 / (1 + a)) := by
  have hs : 0 < Real.sqrt V := Real.sqrt_pos.2 hV
  have h1 : 0 < (h * V ^ (a / 2) * u ^ (-a) * v) ^ (1 / (1 + a)) := by positivity
  have h2 : 0 < (G * u) ^ (a / (1 + a)) := by positivity
  have h3 : 0 < (h ^ (1 / (1 + a)) * G ^ (a / (1 + a)) * Real.sqrt V) *
        (v / Real.sqrt V) ^ (1 / (1 + a)) := by positivity
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (mul_pos h1 h2)) (Set.mem_Ioi.2 h3)
  have h1a : (0 : ℝ) < 1 + a := by linarith
  have L1 : Real.log ((h * V ^ (a / 2) * u ^ (-a) * v) ^ (1 / (1 + a))) =
      1 / (1 + a) * (Real.log h + a / 2 * Real.log V + -a * Real.log u + Real.log v) := by
    rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) hv.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_mul hh.ne' (by positivity),
      Real.log_rpow hV, Real.log_rpow hu]
  have L2 : Real.log ((G * u) ^ (a / (1 + a))) = a / (1 + a) * (Real.log G + Real.log u) := by
    rw [Real.log_rpow (by positivity), Real.log_mul hG.ne' hu.ne']
  have L3 : Real.log ((h ^ (1 / (1 + a)) * G ^ (a / (1 + a)) * Real.sqrt V) *
        (v / Real.sqrt V) ^ (1 / (1 + a))) =
      1 / (1 + a) * Real.log h + a / (1 + a) * Real.log G + Real.log V / 2 +
        1 / (1 + a) * (Real.log v - Real.log V / 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_mul (by positivity) hs.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hh, Real.log_rpow hG, Real.log_sqrt hV.le, Real.log_div hv.ne' hs.ne',
      Real.log_sqrt hV.le]
  rw [Real.log_mul h1.ne' h2.ne', L1, L2, L3]
  field_simp
  ring

end Auxiliary1022

theorem mixed_return_small_scale_gain_of_inputs
    (h_mixed_return_three_row_bounds : ∀ (cSrc ε : ℝ) (_ : 0 < cSrc) (_ : 0 < ε) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1),
∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let V := flowV L β
        let d := flowLambda L β
        let k : ℝ := 48
        let m : ℕ := 100000
        let a := twoSourceExponent
        let h := twoSourceHeight L β
        let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
          let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
            flowLambda L b ^ (-(1/8) : ℝ)}
          let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
          if i = 0 then low else markedKernel L b x - low
        let x₀ := d ^ k * χ
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
        let H (s : ℝ) := Real.log (1 / flowLambda L (atχ s))
        let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          (twoPointOff L (atχ s) A x y).toReal
        let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          if τ s A x y = 0 then 0 else min ((H s ^ 2)⁻¹)
            (s * sigmaOff L (atχ s) A x y / τ s A x y)
        let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
        let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          Real.exp (∫ r in s..χ, coeff r A x y / r)
        let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H s ^ 4 * qPart i (atχ s) x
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
          let normRow (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ) :=
            (∫⁻ p, (sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ m
              ∂rootedLaw L β) ^ (1 / (m : ℝ))
          ∀ v ∈ Set.Icc (d ^ k) 1,
            let bv := atχ (v*χ)
            let pv (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L bv (x-z)
            ∀ j : Fin 2, let loss := C * d ^ (-ε)
              normRow j pv ≤ ENNReal.ofReal (loss * h j * V ^ ((1+a j)/2) * u ^ (-a j)) ∧
              normRow j pv ≤ ENNReal.ofReal (loss * h j * V ^ (a j/2) * u ^ (-a j) * v) ∧
              (u ≤ 1/2 → normRow j pv ≤ ENNReal.ofReal (loss * G * u)))
    (h_stopped_scale_window : ∀ (W a : ℝ) (_ : 0 ≤ W) (_ : 0 < a) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1),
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
    (h_scale_exponent_lower_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1) (_ : δ ≤ 1e-8),
∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let V := flowV L β
        let d := flowLambda L β
        let a := twoSourceExponent
        let h := twoSourceHeight L β
        let θ := 2/7 + 8*δ
        G < d ^ (11/40 : ℝ) → ∀ v : ℝ, 0 < v → v < d ^ (8/25 : ℝ) →
          V ≤ M ^ 2 * d ^ (11/20 : ℝ) ∧
          v / Real.sqrt V ≤ 2*v/G ∧
          (∀ (j : Fin 2) (u : ℝ), 0 < u →
            (h j * V ^ (a j/2) * u ^ (-a j) * v) ^ (1/(1+a j)) * (G*u) ^ (a j/(1+a j)) =
              (h j ^ (1/(1+a j)) * G ^ (a j/(1+a j)) * Real.sqrt V) *
                (v / Real.sqrt V) ^ (1/(1+a j))) ∧
          (∀ j : Fin 2, (v / Real.sqrt V) ^ (1/(1+a j)) ≤
            C * d ^ ((8/25 - θ)/(1+a j))) ∧
          (8/25 - 2/7) / (1 + a 0) = 3/175 ∧ (8/25 - 2/7) / (1 + a 1) = 4/175 := by
  have _ := h_mixed_return_three_row_bounds
  obtain ⟨c, hc, L₁, hL₁⟩ := h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨_, _, Ct, _, Cw, _, Ca, _, L₂, hL₂⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  refine ⟨max 1 (2 / c), lt_of_lt_of_le one_pos (le_max_left _ _), max (max L₁ L₂) 1, ?_⟩
  intro L hL T hE β hβ hs0 hsT
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hLa : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLb : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  intro G V d a h θ hGd v hv hvd
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rw [ENNReal.ofReal_coe_nnreal]; exact hβ
  have hS0 : 0 ≤ entryS0 L := by unfold entryS0; positivity
  have hent : entryS0 L / 2 ≤ flowTime L β := by
    have := flowTime_nonneg hβ'; linarith
  obtain ⟨hb1, -, -, -, hβV, -⟩ := (hL₂ L hLb T hE).2.2 β hβ hent hsT
  have hd : 0 < d := flowLambda_pos hL1 (by linarith) hβ'
  have hGlow : c * d ^ (2 / 7 + 8 * δ) ≤ G := hL₁ L hLa T hE β hβ hs0 hsT
  have hGpos : 0 < G := lt_of_lt_of_le (by positivity) hGlow
  have hVpos : 0 < V := flowV_pos hβ'
  have hBM : flowB L (β : ℝ) ≤ M := (hE.1.2.2.2 (β : ℝ) β.2 hβ' hent hsT).2.2.2.2
  have hB0 : 0 ≤ flowB L (β : ℝ) := div_nonneg (Real.sqrt_nonneg _) hGpos.le
  have hVeq : V = (flowB L (β : ℝ) * G) ^ 2 := by
    have : flowB L (β : ℝ) * G = Real.sqrt V := by
      exact div_mul_cancel₀ _ hGpos.ne'
    rw [this, Real.sq_sqrt hVpos.le]
  have hG2 : G ^ 2 ≤ d ^ (11 / 20 : ℝ) := by
    have h1 : G ^ 2 ≤ (d ^ (11 / 40 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hGpos.le hGd.le 2
    have h2 : (d ^ (11 / 40 : ℝ)) ^ 2 = d ^ (11 / 20 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num
    linarith
  have hM0 : 0 ≤ M := le_trans hB0 hBM
  have hVle : V ≤ M ^ 2 * d ^ (11 / 20 : ℝ) := by
    rw [hVeq, mul_pow]
    calc flowB L (β : ℝ) ^ 2 * G ^ 2 ≤ M ^ 2 * G ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB0 hBM 2) (sq_nonneg _)
      _ ≤ M ^ 2 * d ^ (11 / 20 : ℝ) := mul_le_mul_of_nonneg_left hG2 (sq_nonneg _)
  have hsV : β * G ≤ Real.sqrt V := by
    have := Real.abs_le_sqrt (x := (β : ℝ) * G) (y := V) (by
      rw [mul_pow]; nlinarith [hβV])
    exact le_trans (le_abs_self _) this
  have hsVpos : 0 < Real.sqrt V := Real.sqrt_pos.2 hVpos
  have hX : v / Real.sqrt V ≤ 2 * v / G := by
    rw [div_le_div_iff₀ hsVpos hGpos]
    nlinarith [mul_pos hv hGpos, mul_le_mul_of_nonneg_left (show G / 2 ≤ Real.sqrt V by nlinarith) hv.le]
  have ha : ∀ j : Fin 2, 0 < a j := by
    intro j; fin_cases j <;> simp [a, twoSourceExponent]
  have hh : ∀ j : Fin 2, 0 < h j := by
    intro j; fin_cases j
    · simp [h, twoSourceHeight]
    · simp only [h, twoSourceHeight]; exact Real.rpow_pos_of_pos hd _
  refine ⟨hVle, hX, ?_, ?_, ?_, ?_⟩
  · intro j u hu
    exact Auxiliary1022.rpow_identity (h j) (a j) V G u v (hh j) hVpos hGpos hu hv (ha j)
  · intro j
    have hX0 : 0 < v / Real.sqrt V := div_pos hv hsVpos
    have hdθ : 0 < d ^ θ := Real.rpow_pos_of_pos hd _
    have hdc : 0 < c * d ^ (2 / 7 + 8 * δ) := by positivity
    have h1 : v / Real.sqrt V ≤ (2 / c) * d ^ (8 / 25 - θ) := by
      refine le_trans hX ?_
      have hv' : v < d ^ (8 / 25 : ℝ) := hvd
      have e : d ^ (8 / 25 - θ) = d ^ (8 / 25 : ℝ) / d ^ θ := Real.rpow_sub hd _ _
      rw [e, div_le_iff₀ hGpos]
      have : (2 / c) * (d ^ (8 / 25 : ℝ) / d ^ θ) * G ≥ (2 / c) * (d ^ (8 / 25 : ℝ) / d ^ θ) * (c * d ^ θ) :=
        mul_le_mul_of_nonneg_left hGlow (by positivity)
      have e2 : (2 / c) * (d ^ (8 / 25 : ℝ) / d ^ θ) * (c * d ^ θ) = 2 * d ^ (8 / 25 : ℝ) := by
        field_simp
      nlinarith
    have hp0 : 0 < 1 / (1 + a j) := by have := ha j; positivity
    have hp1 : 1 / (1 + a j) ≤ 1 := by
      rw [div_le_one (by linarith [ha j])]; linarith [ha j]
    calc (v / Real.sqrt V) ^ (1 / (1 + a j))
        ≤ ((2 / c) * d ^ (8 / 25 - θ)) ^ (1 / (1 + a j)) :=
          Real.rpow_le_rpow hX0.le h1 hp0.le
      _ = (2 / c) ^ (1 / (1 + a j)) * (d ^ (8 / 25 - θ)) ^ (1 / (1 + a j)) :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hd.le _)
      _ ≤ max 1 (2 / c) * d ^ ((8 / 25 - θ) / (1 + a j)) := by
          rw [← Real.rpow_mul hd.le, mul_one_div]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd.le _)
          by_cases hc2 : 2 / c ≤ 1
          · exact le_trans (Real.rpow_le_one (by positivity) hc2 hp0.le) (le_max_left _ _)
          · replace hc2 := not_le.1 hc2
            calc (2 / c) ^ (1 / (1 + a j)) ≤ (2 / c) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hc2.le hp1
              _ = 2 / c := Real.rpow_one _
              _ ≤ _ := le_max_right _ _
  · show (8 / 25 - 2 / 7) / (1 + twoSourceExponent 0) = 3 / 175
    simp [twoSourceExponent]; norm_num
  · show (8 / 25 - 2 / 7) / (1 + twoSourceExponent 1) = 4 / 175
    simp [twoSourceExponent]; norm_num

end Z6
