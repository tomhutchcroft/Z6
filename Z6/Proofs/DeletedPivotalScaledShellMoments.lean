module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.DeletedPivotalScaledShellMomentsAux8

/-! # Deleted pivotal scaled shell moments (conditional form) -/

public section

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem deleted_pivotal_scaled_shell_moments_of_inputs
    (h_uniform_pivotal_tail_bounds :
    (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v /
              (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) ∧
    (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let z := volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
            ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
          (1 + z) ^ (1 / 2 : ℝ)) ∧
    (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let E : (Bond → Bool) → (Fin 6 → ℤ) → Prop := fun ω v =>
        let σ := closeAt U ω
        ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
          ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
            p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
            m ≤ ({e ∈ pivotalBonds σ u v |
              p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
            ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
              ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                ℝ≥0∞) ≤ ENNReal.ofReal R
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
        ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) *
          (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2))
    (h_stopped_normalized_volume_moments :
    ∀ (n : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        let z := fun (b : ℝ≥0) k =>
          (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
        ∀ k : ℕ, 1 ≤ k → k ≤ n →
          volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
          volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
            ENNReal.ofReal (z βt k))
    (h_stopped_scale_window :
    ∀ (W a : ℝ), 0 ≤ W → 0 < a →
    ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 →
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
    (h_flowG_flowV_bounds :
    ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
      (β : ℝ≥0∞) < criticalIntensity L →
      0 < flowG L β ∧ flowG L β ≤ 1 ∧ 0 < flowV L β ∧ flowV L β ≤ 1)
    (j j' : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        ∀ (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
          (∫⁻ ω, ∑' y : clusterOff S ω u,
            let Z := normalizedVolume L β (clusterOff S ω u)
            let ratio := scaledPivotalRatio L β (closeAt S ω) u ⟨y.val, y.property.2⟩
            ENNReal.ofReal ((1 + Z) ^ j' * (1 + ratio) ^ j)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (C * chiReal L β * (1 + flowTime L β) * flowB L β ^ j) := by
  have _ := hδ
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain ⟨Cv, hCv, L₁, hmom⟩ :=
      h_stopped_normalized_volume_moments (j' + 1) δ M c₀ K K' hc₀ hc₀₁
    obtain ⟨C0, hC0⟩ := Z6.Auxiliary529.perL_zero j' Cv hCv
    refine ⟨|C0| + 1, by positivity, L₁, ?_⟩
    intro L hL T hist β hβ hs hT S u
    have hβc' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
      rw [ENNReal.ofReal_coe_nnreal]; exact hβ
    have ht0 : 0 ≤ flowTime L β :=
      (show 0 ≤ entryS0 L from sq_nonneg _).trans hs
    have hm := hmom L hL T hist β hβ hs hT
    have hχ : 0 < chiReal L β := chiReal_pos hβc'
    have hB0 : 0 ≤ flowB L β ^ 0 := by positivity
    refine (hC0 L β hβ ht0 (fun k hk1 hkn => ⟨(hm k hk1 hkn).1, (hm k hk1 hkn).2.1⟩) S u).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (0 : ℝ) ≤ chiReal L β * (1 + flowTime L β) := by positivity
    have h2 : C0 ≤ |C0| + 1 := (le_abs_self C0).trans (by linarith)
    calc C0 * chiReal L β * (1 + flowTime L β) * flowB L β ^ 0
        = C0 * (chiReal L β * (1 + flowTime L β) * flowB L β ^ 0) := by ring
      _ ≤ (|C0| + 1) * (chiReal L β * (1 + flowTime L β) * flowB L β ^ 0) := by
          gcongr
      _ = _ := by ring
  · obtain ⟨hP1all, hP2all, -⟩ := h_uniform_pivotal_tail_bounds
    obtain ⟨Cv, hCv, L₁, hmom⟩ :=
      h_stopped_normalized_volume_moments (2 * j + 2 * j' + 2) δ M c₀ K K' hc₀ hc₀₁
    obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₂, hwin⟩ :=
      h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
    obtain ⟨Cp, hCp⟩ := hP2all (2 * j) (by omega)
    obtain ⟨C0, hC0⟩ := Z6.Auxiliary529.perL_pos j j' hj Cv Cp hCv
    refine ⟨|C0| + 1, by positivity, max (max L₁ L₂) 1, ?_⟩
    intro L hL T hist β hβ hs hT S u
    have hL1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
    have hL2 : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
    have hL3 : 1 ≤ L := (le_max_right _ _).trans hL
    have hβc' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
      rw [ENNReal.ofReal_coe_nnreal]; exact hβ
    have hs0 : 0 ≤ entryS0 L := sq_nonneg _
    have ht0 : 0 ≤ flowTime L β := hs0.trans hs
    have hm := hmom L hL1 T hist β hβ hs hT
    have hχ : 0 < chiReal L β := chiReal_pos hβc'
    obtain ⟨hGpos, -, -, hV1⟩ := h_flowG_flowV_bounds L hL3 β hβ
    have hw := (hwin L hL2 T hist).2.2 β hβ (by linarith) hT
    obtain ⟨hβ1, -, -, -, hVG, -⟩ := hw
    have hB : 1 / 2 ≤ flowB L β := by
      have h1 : (β : ℝ) * flowG L β ≤ Real.sqrt (flowV L β) := Real.le_sqrt_of_sq_le (by nlinarith)
      have h2 : (β : ℝ) ≤ flowB L β := by
        unfold flowB
        rw [le_div_iff₀ hGpos]
        exact h1
      linarith
    have hβpos : 0 < β := by
      have : (0 : ℝ) < (β : ℝ) := by linarith
      exact_mod_cast this
    have hmom' : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * j + 2 * j' + 2 → volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cv :=
      fun k hk1 hkn => ⟨(hm k hk1 hkn).1, (hm k hk1 hkn).2.1⟩
    have hmain := hC0 L β hL3 hβ hβ1 hB ht0 hGpos hV1 hmom'
      (fun U u R hR => hP1all L hL3 β hβpos U u R hR)
      (fun U u => hCp L hL3 β hβpos U u hβ) S u
    refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (0 : ℝ) ≤ chiReal L β * (1 + flowTime L β) * flowB L β ^ j := by
      have : 0 ≤ flowB L β := by linarith
      positivity
    have h2 : C0 ≤ |C0| + 1 := (le_abs_self C0).trans (by linarith)
    calc C0 * chiReal L β * (1 + flowTime L β) * flowB L β ^ j
        = C0 * (chiReal L β * (1 + flowTime L β) * flowB L β ^ j) := by ring
      _ ≤ (|C0| + 1) * (chiReal L β * (1 + flowTime L β) * flowB L β ^ j) := by
          gcongr
      _ = _ := by ring

end Z6

end
