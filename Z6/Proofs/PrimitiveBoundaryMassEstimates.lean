module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram

/-!
# Primitive common-boundary mass estimates

Conditional proof: the scalar bound comes from the common-boundary mass bound on the stopped
interval and from the entry operator profiles on the entry part, and the second bound from the
lower bound on `G` in the stopped scale window.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary382

private lemma rpow_split {d D : ℝ} (hd : 0 < d) (hD : 1 ≤ D) (hdD : d ≤ D) :
    d ^ (3 / 5 : ℝ) ≤ D * (d ^ (0.287 : ℝ) * d ^ (1 / 8 : ℝ)) := by
  have h1 : d ^ (3 / 5 : ℝ) = d ^ ((0.287 : ℝ) + 1 / 8) * d ^ ((3 / 5 : ℝ) - ((0.287 : ℝ) + 1 / 8)) := by
    rw [← Real.rpow_add hd]; congr 1; ring
  rw [h1, Real.rpow_add hd]
  have h2 : d ^ ((3 / 5 : ℝ) - ((0.287 : ℝ) + 1 / 8)) ≤ D := by
    calc d ^ ((3 / 5 : ℝ) - ((0.287 : ℝ) + 1 / 8)) ≤ D ^ ((3 / 5 : ℝ) - ((0.287 : ℝ) + 1 / 8)) :=
          Real.rpow_le_rpow hd.le hdD (by norm_num)
      _ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
      _ = D := Real.rpow_one D
  have h3 : 0 ≤ d ^ (0.287 : ℝ) * d ^ (1 / 8 : ℝ) := by positivity
  calc d ^ (0.287 : ℝ) * d ^ (1 / 8 : ℝ) * d ^ ((3 / 5 : ℝ) - ((0.287 : ℝ) + 1 / 8))
      ≤ d ^ (0.287 : ℝ) * d ^ (1 / 8 : ℝ) * D := by gcongr
    _ = D * (d ^ (0.287 : ℝ) * d ^ (1 / 8 : ℝ)) := by ring

private lemma profile_branch {j d c₀ A : ℝ} (hj : 0 < j) (hj1 : j ≤ 1) (hc₀ : 0 < c₀)
    (hjd : c₀ * j ≤ d) (hA : 0 ≤ A) :
    A * j ^ 2 ≤ A * c₀ ^ (-(3 / 5 : ℝ)) * d ^ (3 / 5 : ℝ) := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hjd
  have h1 : j ^ 2 ≤ j ^ (3 / 5 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hj hj1 (show (3 / 5 : ℝ) ≤ 2 by norm_num)
    simpa using this
  have h2 : j ≤ d / c₀ := by rw [le_div_iff₀ hc₀]; linarith
  have h3 : j ^ (3 / 5 : ℝ) ≤ (d / c₀) ^ (3 / 5 : ℝ) := Real.rpow_le_rpow hj.le h2 (by norm_num)
  have h4 : (d / c₀) ^ (3 / 5 : ℝ) = c₀ ^ (-(3 / 5 : ℝ)) * d ^ (3 / 5 : ℝ) := by
    rw [Real.div_rpow hd.le hc₀.le, Real.rpow_neg hc₀.le]; ring
  calc A * j ^ 2 ≤ A * (c₀ ^ (-(3 / 5 : ℝ)) * d ^ (3 / 5 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hA
        rw [← h4]; exact h1.trans h3
    _ = _ := by ring

end Auxiliary382

set_option linter.unusedVariables false in
theorem primitive_boundary_mass_estimates_of_inputs
    (h_common_boundary_mass_bound :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            boundaryMass L β ≤ ENNReal.ofReal (C₁ * flowLambda L β ^ (3 / 5 : ℝ)))
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    boundaryMass L β ≤ ENNReal.ofReal (C * d ^ (3 / 5 : ℝ)) ∧
    boundaryMass L β ≤ ENNReal.ofReal (C * flowG L β * d ^ (1 / 8 : ℝ)) := by
  obtain ⟨C₁, L₁, h1⟩ := h_common_boundary_mass_bound δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₂, h2⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  set C₀ : ℝ := max C₁ 0 + max CopAbs 0 * c₀ ^ (-(3 / 5 : ℝ)) + 1 with hC₀
  have hC₀pos : 1 ≤ C₀ := by
    have : 0 ≤ max CopAbs 0 * c₀ ^ (-(3 / 5 : ℝ)) := by positivity
    have := le_max_right C₁ 0
    rw [hC₀]; linarith
  set Dm : ℝ := max 1 (2 * Ct) with hDm
  have hDm1 : 1 ≤ Dm := le_max_left _ _
  refine ⟨C₀ * Dm * (1 + c⁻¹), by positivity, max (max L₁ L₂) 1, ?_⟩
  intro L hL T hist hprof β hβ h0 hT
  have hL₁ : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL₂ : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨_, _, hft, hG, _⟩ := (h2 L hL₂ T hist).2.2 β hβ h0 hT
  intro d
  have hS0 : 1 ≤ entryS0 L := by
    have := one_le_entryR hL1
    unfold entryS0; nlinarith
  have hdpos : 0 < d := by
    by_contra hd
    have hd' : d ≤ 0 := not_lt.mp hd
    have : Ct / flowLambda L β ≤ 0 := div_nonpos_of_nonneg_of_nonpos hCt.le hd'
    linarith
  have hdle : d ≤ Dm := by
    have h' : flowTime L β * d ≤ Ct := by
      have := (le_div_iff₀ hdpos).mp hft
      exact this
    have : d / 2 ≤ Ct := by nlinarith
    exact (by linarith : d ≤ 2 * Ct).trans (le_max_right _ _)
  have hbm : boundaryMass L β ≤ ENNReal.ofReal (C₀ * d ^ (3 / 5 : ℝ)) := by
    have hdp : 0 ≤ d ^ (3 / 5 : ℝ) := by positivity
    rcases lt_or_ge (flowTime L β) (entryS0 L) with hlt | hge
    · have hj := entryJ_pos hL1
      have hj1 : entryJ L ≤ 1 := by
        unfold entryJ
        apply inv_le_one_of_one_le₀
        exact_mod_cast rangeCount_pos hL1
      have hp := (hprof β hβ (by linarith) hlt.le)
      obtain ⟨_, hbmp, _⟩ := hp
      have hhist := hist.2 β hβ h0 hlt.le
      have hjd : c₀ * entryJ L ≤ d := hhist.2.1
      refine hbmp.trans (ENNReal.ofReal_le_ofReal ?_)
      refine (le_max_left CopAbs 0 |> fun h => (mul_le_mul_of_nonneg_right h (by positivity)
        : CopAbs * entryJ L ^ 2 ≤ max CopAbs 0 * entryJ L ^ 2)).trans ?_
      refine (Auxiliary382.profile_branch hj hj1 hc₀ hjd (le_max_right _ _)).trans ?_
      have : 0 ≤ max C₁ 0 := le_max_right _ _
      have h5 : 0 ≤ max CopAbs 0 * c₀ ^ (-(3 / 5 : ℝ)) * d ^ (3 / 5 : ℝ) := by positivity
      rw [hC₀]; nlinarith
    · refine (h1 L hL₁ T hist β hβ hge hT).trans (ENNReal.ofReal_le_ofReal ?_)
      have := le_max_left C₁ 0
      have h5 : 0 ≤ max CopAbs 0 * c₀ ^ (-(3 / 5 : ℝ)) := by positivity
      have : C₁ ≤ C₀ := by rw [hC₀]; linarith [le_max_left C₁ 0]
      exact mul_le_mul_of_nonneg_right this hdp
  have hCge : C₀ ≤ C₀ * Dm * (1 + c⁻¹) := by
    have h9 : 1 ≤ Dm * (1 + c⁻¹) := by
      have : 0 ≤ c⁻¹ := by positivity
      nlinarith
    nlinarith
  refine ⟨hbm.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hCge (by positivity))), hbm.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hsplit := Auxiliary382.rpow_split hdpos hDm1 hdle
  have hGpos : 0 < flowG L β := lt_of_lt_of_le (by positivity) hG
  have hd8 : 0 ≤ d ^ (1 / 8 : ℝ) := by positivity
  have hd287 : d ^ (0.287 : ℝ) ≤ c⁻¹ * flowG L β := by
    rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith
  have h6 : d ^ (3 / 5 : ℝ) ≤ Dm * (c⁻¹ * flowG L β * d ^ (1 / 8 : ℝ)) := by
    refine hsplit.trans ?_
    gcongr
  have h7 : c⁻¹ * flowG L β ≤ (1 + c⁻¹) * flowG L β := by
    gcongr; linarith
  have h8 : c⁻¹ * flowG L β * d ^ (1 / 8 : ℝ) ≤ (1 + c⁻¹) * flowG L β * d ^ (1 / 8 : ℝ) := by
    gcongr
  calc C₀ * d ^ (3 / 5 : ℝ) ≤ C₀ * (Dm * ((1 + c⁻¹) * flowG L β * d ^ (1 / 8 : ℝ))) := by
        gcongr
        exact h6.trans (by gcongr)
    _ = C₀ * Dm * (1 + c⁻¹) * flowG L β * d ^ (1 / 8 : ℝ) := by ring

end Z6
