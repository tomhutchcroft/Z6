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
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Small-seed transfer in the attachment shell -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary1011

/-- At a time `s₀` below the terminal time, some intensity below the terminal one has exactly
the entry time. -/
theorem exists_time_entry {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hhalf : 1 / 2 ≤ (β : ℝ))
    (hs : entryS0 L ≤ flowTime L β) :
    ∃ β₀ : ℝ≥0, β₀ ≤ β ∧ flowTime L β₀ = entryS0 L := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hcrit : ∀ b ∈ Set.Icc (1 / 2 : ℝ) β, ENNReal.ofReal b < criticalIntensity L :=
    fun b hb => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hb.2) hβ'
  have hcont : ContinuousOn (flowTime L) (Set.Icc (1 / 2 : ℝ) β) := by
    unfold flowTime
    refine ContinuousOn.log ?_ (fun b hb => (chiReal_pos (hcrit b hb)).ne')
    intro b hb
    exact ((Auxiliary269.analyticOnNhd_chiReal L b
      ⟨by linarith [hb.1], hcrit b hb⟩).continuousAt).continuousWithinAt
  obtain ⟨b, hb, hbeq⟩ := intermediate_value_Icc hhalf hcont
    ⟨((Auxiliary269.flowTime_half_lt hL).le.trans (Auxiliary269.one_le_entryS0 hL)), hs⟩
  have hb0 : 0 ≤ b := by linarith [hb.1]
  refine ⟨b.toNNReal, ?_, ?_⟩
  · rw [Real.toNNReal_le_iff_le_coe]; exact hb.2
  · rw [Real.coe_toNNReal _ hb0]; exact hbeq

private theorem aux_h_bounds {lam z ε : ℝ} (hlam : 0 < lam) (hlam2 : lam ≤ 1 / 2) (hε : 0 < ε)
    (hz : lam ^ 2 ≤ z) :
    lam ^ ε ≤ 1 ∧ 1 + lam ^ ε / Real.sqrt z < (lam ^ 2)⁻¹ ∧ 0 < z ∧ 0 < Real.sqrt z := by
  have hzpos : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.2 hzpos
  have hlamε : lam ^ ε ≤ 1 := Real.rpow_le_one hlam.le (by linarith) hε.le
  have hsqrt_ge : lam ≤ Real.sqrt z := Real.le_sqrt_of_sq_le hz
  have hh1 : lam ^ ε / Real.sqrt z ≤ lam⁻¹ := by
    rw [div_le_iff₀ hsz]
    calc lam ^ ε ≤ 1 := hlamε
      _ ≤ lam⁻¹ * Real.sqrt z := by
          rw [← div_eq_inv_mul, le_div_iff₀ hlam]; simpa using hsqrt_ge
  have hu : 2 ≤ lam⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hlam]; simpa using hlam2
  refine ⟨hlamε, ?_, hzpos, hsz⟩
  rw [← inv_pow]
  nlinarith

private theorem aux_first {Δ h G χ ζ z lam M ε : ℝ} (hlam : 0 ≤ lam) (hG : 0 < G) (hχ : 0 < χ) (hζ : 0 < ζ)
    (hz : 0 < z) (hΔ : Δ ≤ 2 * h / (G * χ))
    (hh : h = lam ^ ε / Real.sqrt z) (hB : Real.sqrt ζ / (G * χ) ≤ M) :
    Δ * Real.sqrt (2 * z * ζ) ≤ 2 * Real.sqrt 2 * M * lam ^ ε := by
  calc Δ * Real.sqrt (2 * z * ζ) ≤ (2 * h / (G * χ)) * Real.sqrt (2 * z * ζ) :=
        mul_le_mul_of_nonneg_right hΔ (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt 2 * lam ^ ε * (Real.sqrt ζ / (G * χ)) := by
        have hs2 : Real.sqrt (2 * z * ζ) = Real.sqrt 2 * Real.sqrt z * Real.sqrt ζ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
        rw [hs2, hh]
        field_simp
    _ ≤ 2 * Real.sqrt 2 * lam ^ ε * M := by
        have : 0 ≤ 2 * Real.sqrt 2 * lam ^ ε := by positivity
        gcongr
    _ = 2 * Real.sqrt 2 * M * lam ^ ε := by ring

private theorem aux_back {L : ℕ} {β βs βy : ℝ≥0} {lam h : ℝ}
    (hχ : 0 < chiReal L β) (hh : 0 < h)
    (hβs_crit : (βs : ℝ≥0∞) < criticalIntensity L)
    (hβst : flowTime L βs = flowTime L β - 2 * Real.log (1 / lam))
    (hchi : chiReal L βy = chiReal L β / (1 + h)) (h1h : 1 + h < (lam ^ 2)⁻¹) :
    βs ≤ βy := by
  by_contra hcon
  push Not at hcon
  have h1 : flowTime L βy ≤ flowTime L βs :=
    Auxiliary269.time_mono hcon.le (susceptibility_lt_top (by simpa using hβs_crit)).ne
  have h2 : flowTime L βy = Real.log (chiReal L β / (1 + h)) := by
    unfold flowTime; rw [hchi]
  have h3 : Real.log (chiReal L β / (1 + h)) = Real.log (chiReal L β) - Real.log (1 + h) :=
    Real.log_div hχ.ne' (by positivity)
  have h4 : Real.log (1 + h) < Real.log ((lam ^ 2)⁻¹) :=
    Real.log_lt_log (by positivity) h1h
  have h5 : Real.log ((lam ^ 2)⁻¹) = -(2 * Real.log lam) := by
    rw [Real.log_inv, Real.log_pow]; push_cast; ring
  have h6 : Real.log (1 / lam) = -Real.log lam := by
    rw [one_div, Real.log_inv]
  have h7 : flowTime L β = Real.log (chiReal L β) := rfl
  rw [h6] at hβst
  linarith only [h1, h2, h3, h4, h5, h7, hβst]

private theorem aux_final {cur old ratio : ℝ≥0∞} {Cs Ce lam e : ℝ} (hCe : 0 < Ce)
    (hlam : 0 < lam) (hcur : cur ≤ ENNReal.ofReal Cs * ratio * old ^ (1 / 2 : ℝ))
    (hratio : ratio ≤ 1) (he : old ≤ ENNReal.ofReal (Ce * lam ^ e)) :
    cur ≤ ENNReal.ofReal (max Cs 1 * max 1 (Real.sqrt Ce)) * old ^ (1 / 2 : ℝ) ∧
    cur ≤ ENNReal.ofReal (max Cs 1 * max 1 (Real.sqrt Ce) * lam ^ (e / 2)) := by
  have hCs' : 0 < max Cs 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcur1 : cur ≤ ENNReal.ofReal (max Cs 1) * old ^ (1 / 2 : ℝ) := by
    refine hcur.trans ?_
    calc ENNReal.ofReal Cs * ratio * old ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (max Cs 1) * 1 * old ^ (1 / 2 : ℝ) := by
          gcongr
          exact le_max_left _ _
      _ = _ := by rw [mul_one]
  refine ⟨hcur1.trans ?_, ?_⟩
  · gcongr
    exact le_mul_of_one_le_right hCs'.le (le_max_left _ _)
  · refine hcur1.trans ?_
    have hold : old ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt Ce * lam ^ (e / 2)) := by
      calc old ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal (Ce * lam ^ e)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow he (by norm_num)
        _ = ENNReal.ofReal ((Ce * lam ^ e) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
        _ = _ := by
            rw [Real.mul_rpow hCe.le (Real.rpow_nonneg hlam.le _), ← Real.rpow_mul hlam.le,
              Real.sqrt_eq_rpow]
            congr 3
            ring
    calc ENNReal.ofReal (max Cs 1) * old ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (max Cs 1) * ENNReal.ofReal (Real.sqrt Ce * lam ^ (e / 2)) := by
          gcongr
      _ = ENNReal.ofReal (max Cs 1 * (Real.sqrt Ce * lam ^ (e / 2))) :=
          (ENNReal.ofReal_mul hCs'.le).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hp : 0 ≤ lam ^ (e / 2) := Real.rpow_nonneg hlam.le _
          calc max Cs 1 * (Real.sqrt Ce * lam ^ (e / 2))
              = max Cs 1 * Real.sqrt Ce * lam ^ (e / 2) := by ring
            _ ≤ max Cs 1 * max 1 (Real.sqrt Ce) * lam ^ (e / 2) := by
                gcongr
                exact le_max_right _ _

end Auxiliary1011

set_option linter.unusedVariables false in
/-- The cap is on the terminal shape test. -/
theorem shell_attachment_small_seed_transfer_of_inputs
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
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (h_earlier_cluster_attachment_exception : ∀ (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            let ystar := lam ^ (-(ε / 2)) * Real.sqrt z
            let h := lam ^ ε / Real.sqrt z
            let y := χ / (1 + h)
            ∀ βy : ℝ≥0, (βy : ℝ≥0∞) < criticalIntensity L → chiReal L βy = y →
              let Δ := (β : ℝ) - βy
              let low (A : Finset Site) := R A (fun C =>
                if Y A C ≤ ENNReal.ofReal ystar then Z C ^ (m - 1) else 0)
              let seedLaw := (percolationMeasure L β).prod (percolationMeasure L (β - βy))
              let later (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) :=
                ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
              let F (A : Finset Site) := ∫⁻ q,
                (((later A q).encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ m ∂seedLaw
              let exceptional := fun A : Set Site => ENNReal.ofReal z < Z A ∧
                ENNReal.ofReal (lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ))) < finLift low A
              volumeBiased L βy (fun A => finLift F A ^ j) ≤ ENNReal.ofReal (C * (1 + h)) ∧
              volumeBiased L βy (fun A => if exceptional A then 1 else 0) ≤
                ENNReal.ofReal (C * lam ^ ((j : ℝ) * ε - 1)))
    (h_shell_seed_growth_lower_bound : ∀ (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            let ystar := lam ^ (-(ε / 2)) * Real.sqrt z
            let h := lam ^ ε / Real.sqrt z
            let y := χ / (1 + h)
            ∀ βy : ℝ≥0, (βy : ℝ≥0∞) < criticalIntensity L → chiReal L βy = y →
              let Δ := (β : ℝ) - βy
              let low (A : Finset Site) := R A (fun C =>
                if Y A C ≤ ENNReal.ofReal ystar then Z C ^ (m - 1) else 0)
              let seedLaw := (percolationMeasure L β).prod (percolationMeasure L (β - βy))
              let later (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) :=
                ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
              let F (A : Finset Site) := ∫⁻ q,
                (((later A q).encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ m ∂seedLaw
              h / (2 * G * χ) ≤ Δ ∧ Δ ≤ 2 * h / (G * χ) ∧
              Δ * G * χ * ystar ≤ 2 * lam ^ (ε / 2) ∧
              ∀ A : Finset Site, A.Nonempty →
                F A < ⊤ ∧ ENNReal.ofReal (h / 4) * Z (A : Set Site) * low A ≤ F A)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            let ystar := lam ^ (-(ε / 2)) * Real.sqrt z
            let h := lam ^ ε / Real.sqrt z
            let y := χ / (1 + h)
            ∀ βy : ℝ≥0, (βy : ℝ≥0∞) < criticalIntensity L → chiReal L βy = y →
              let Δ := (β : ℝ) - βy
              let low (A : Finset Site) := R A (fun C =>
                if Y A C ≤ ENNReal.ofReal ystar then Z C ^ (m - 1) else 0)
              let exceptional := fun A : Set Site => ENNReal.ofReal z < Z A ∧
                ENNReal.ofReal (lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ))) < finLift low A
              let old := volumeBiased L βy (fun A => if exceptional A then 1 else 0)
              let current := volumeBiased L β (fun A =>
                if Z A ≤ ENNReal.ofReal (2 * z) ∧ exceptional A then 1 else 0)
              Δ * Real.sqrt (2 * z * ζ) ≤ 2 * Real.sqrt 2 * M * lam ^ ε ∧
              current ≤ ENNReal.ofReal C * old ^ (1 / 2 : ℝ) ∧
              current ≤ ENNReal.ofReal (C * lam ^ (((j : ℝ) * ε - 1) / 2)) := by
  obtain ⟨cw, hcw, Ct, hCt, Cw, hCw, Ca, hCa, L₀w, hwin⟩ :=
    h_stopped_scale_window 2 1 (by norm_num) one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨L₀g, hgrow⟩ := h_shell_seed_growth_lower_bound ε hε hε₁ δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨Ce, hCe, L₀e, hearl⟩ := h_earlier_cluster_attachment_exception ε hε hε₁ j hj
    δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨hSS, -⟩ := h_small_seed_intensity_and_likelihood (2 * Real.sqrt 2 * M)
  obtain ⟨Cs, hSmall⟩ := hSS 2 (by norm_num)
  clear h_small_seed_intensity_and_likelihood h_stopped_scale_window
    h_earlier_cluster_attachment_exception h_shell_seed_growth_lower_bound hSS
  have hCs' : 0 < max Cs 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCe' : 0 < max 1 (Real.sqrt Ce) := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨max Cs 1 * max 1 (Real.sqrt Ce), mul_pos hCs' hCe',
    max (max (max L₀w L₀g) L₀e) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T hist β hβ hs0 hT
  simp only [max_le_iff] at hL
  obtain ⟨⟨⟨hLw, hLg⟩, hLe⟩, hL1, hLc⟩ := hL
  have hcL : c₀⁻¹ ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hLc)
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hs1 : 1 ≤ entryS0 L := Auxiliary269.one_le_entryS0 hL1
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith
  have hw := hwin L hLw T hist
  obtain ⟨hβ12, hβ2, -, hGlow, -, -, -⟩ := hw.2.2 β hβ hhalf hT
  have hlam : 0 < flowLambda L β := flowLambda_pos hL1 (by linarith) hβ'
  have hG : 0 < flowG L β :=
    lt_of_lt_of_le (mul_pos hcw (Real.rpow_pos_of_pos hlam _)) hGlow
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := lt_of_lt_of_le one_pos (one_le_zetaReal hβ')
  -- the coupling is small at the terminal time
  obtain ⟨β₀, hβ₀le, hβ₀t⟩ := Auxiliary1011.exists_time_entry hL1 hβ hβ12 hs0
  have hβ₀crit : (β₀ : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast hβ₀le) hβ
  obtain ⟨-, hlam0lo, hlam0hi, -⟩ := hist.2 β₀ hβ₀crit (by rw [hβ₀t]; linarith) hβ₀t.le
  have hlam0 : 0 < flowLambda L β₀ := lt_of_lt_of_le (mul_pos hc₀ (entryJ_pos hL1)) hlam0lo
  have hc1 : (flowLambda L β₀)⁻¹ + (21 / 2 - δ) * (flowTime L β - entryS0 L) ≤
      (flowLambda L β)⁻¹ := (hw.1 β₀ hβ₀crit hβ₀t β hβ hs0 hT).1.1
  have hinv : (flowLambda L β₀)⁻¹ ≤ (flowLambda L β)⁻¹ := by
    have : 0 ≤ (21 / 2 - δ) * (flowTime L β - entryS0 L) :=
      mul_nonneg (by linarith [hδ]) (by linarith)
    linarith
  have hlam_le0 : flowLambda L β ≤ flowLambda L β₀ := (inv_le_inv₀ hlam0 hlam).1 hinv
  have hJ : c₀⁻¹ * entryJ L ≤ 1 / 2 := by
    have hD : (2 * (L : ℝ)) ≤ (rangeCount L : ℝ) := by exact_mod_cast two_mul_le_rangeCount L
    have hDpos : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL1
    rw [entryJ, ← div_eq_mul_inv, div_le_iff₀ hDpos]
    linarith
  have hlamhalf : flowLambda L β ≤ 1 / 2 := hlam_le0.trans (hlam0hi.trans hJ)
  -- the intensity `βs` one window back
  obtain ⟨-, -, -, -, βs, hβsle, hβshalf, hβst⟩ := hw.2.1 β hβ hs0 hT
  have hβs_crit : (βs : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast hβsle) hβ
  have hlog : 0 ≤ Real.log (1 / flowLambda L β) :=
    Real.log_nonneg (by rw [le_div_iff₀ hlam]; linarith)
  have hβsT : flowTime L βs ≤ T := by linarith
  obtain ⟨hβs12, -⟩ := hw.2.2 βs hβs_crit hβshalf hβsT
  -- the moment of the stopping variable
  have hB : flowB L β ≤ M := by
    have := (hist.1.2.2.2 β (by positivity) (by simpa using hβ') (by simpa using hhalf)
      (by simpa using hT))
    exact this.2.2.2.2
  have hB' : Real.sqrt (zetaReal L β) / (flowG L β * chiReal L β) ≤ M := by
    refine le_of_eq_of_le ?_ hB
    unfold flowB flowV
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hχ.le]
    field_simp
  intro Site G χ' ζ' lam Y Z R m hm z hz1 hz2 ystar h y βy hβy hchi Δ low exceptional old current
  obtain ⟨hg1, hg2, -, -⟩ := hgrow L hLg T hist β hβ hs0 hT m hm z hz1 hz2 βy hβy hchi
  obtain ⟨-, he2⟩ := hearl L hLe T hist β hβ hs0 hT m hm z hz1 hz2 βy hβy hchi
  have hg1' : h / (2 * G * χ') ≤ Δ := hg1
  have hg2' : Δ ≤ 2 * h / (G * χ') := hg2
  have he2' : old ≤ ENNReal.ofReal (Ce * lam ^ ((j : ℝ) * ε - 1)) := he2
  have hlam' : 0 < lam := hlam
  have hG' : 0 < G := hG
  have hχ'' : 0 < χ' := hχ
  have hζ'' : 0 < ζ' := hζ
  have hh_def : h = lam ^ ε / Real.sqrt z := rfl
  obtain ⟨hlamε, h1h, hzpos, hsz⟩ := Auxiliary1011.aux_h_bounds hlam' hlamhalf hε hz1
  have hhpos : 0 < h := div_pos (Real.rpow_pos_of_pos hlam' _) hsz
  have hGχ : 0 < G * χ' := mul_pos hG' hχ''
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hg1'
  have hβyβ : βy < β := by
    have : (βy : ℝ) < β := by
      have h0 : Δ = (β : ℝ) - βy := rfl
      linarith only [h0, hΔpos]
    exact_mod_cast this
  have hmain1 : Δ * Real.sqrt (2 * z * ζ') ≤ 2 * Real.sqrt 2 * M * lam ^ ε :=
    Auxiliary1011.aux_first hlam'.le hG' hχ'' hζ'' hzpos hg2' hh_def hB'
  refine ⟨hmain1, ?_⟩
  have hβy12 : 1 / 2 ≤ (βy : ℝ) := by
    have hle : βs ≤ βy := Auxiliary1011.aux_back hχ'' hhpos hβs_crit hβst
      (by rw [hchi]) h1h
    have : (βs : ℝ) ≤ βy := by exact_mod_cast hle
    linarith only [this, hβs12]
  have hC0 : ((β : ℝ) - βy) * Real.sqrt (2 * z * ζ') ≤ 2 * Real.sqrt 2 * M := by
    have hM : 0 ≤ 2 * Real.sqrt 2 * M := by
      have : 2 ≤ M := hist.1.2.2.1
      positivity
    calc ((β : ℝ) - βy) * Real.sqrt (2 * z * ζ') = Δ * Real.sqrt (2 * z * ζ') := rfl
      _ ≤ 2 * Real.sqrt 2 * M * lam ^ ε := hmain1
      _ ≤ 2 * Real.sqrt 2 * M * 1 := by gcongr
      _ = _ := mul_one _
  have happ := hSmall L hL1 βy β (2 * z * ζ') hβy12 hβyβ hβ2 (by positivity) hC0 hβ
    (fun A => if exceptional A then 1 else 0) (fun A => by split_ifs <;> simp)
  have hcur : current = volumeBiased L β (fun A =>
      if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal (2 * z * ζ') then
        (fun A => if exceptional A then 1 else 0) A else 0) := by
    show volumeBiased L β _ = volumeBiased L β _
    congr 1
    funext A
    have hZ : Z A ≤ ENNReal.ofReal (2 * z) ↔
        (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal (2 * z * ζ') := by
      show (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ' ≤ _ ↔ _
      rw [ENNReal.div_le_iff (by simpa using hζ'') ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * z by positivity)]
    by_cases hA : exceptional A
    · simp only [hA, and_true, ite_true, hZ]
    · simp [hA]
  have hratio : susceptibility L βy / susceptibility L β ≤ 1 :=
    ENNReal.div_le_of_le_mul (by rw [one_mul]; exact susceptibility_mono L hβyβ.le)
  have hexp : (1 - 1 / (2 : ℝ)) = 1 / 2 := by norm_num
  rw [hexp, ← hcur] at happ
  exact Auxiliary1011.aux_final hCe hlam' happ hratio he2'

end Z6
