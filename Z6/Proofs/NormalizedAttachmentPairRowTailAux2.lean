module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Proofs.NormalizedAttachmentPairRowTailAux

/-!
# Aux2 for the normalized attachment pair row tail

Facts read off the stopped window, and interface lemmas for the conditional inputs.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

set_option linter.unusedVariables false

namespace Z6

namespace Auxiliary1014

/-- Numerical facts at a time of the stopped window. -/
@[expose] def Good (L : ℕ) (β : ℝ≥0) (M c Ct : ℝ) : Prop :=
  2 ≤ M ∧ 0 < flowLambda L β ∧ entryS0 L * flowLambda L β ≤ Ct ∧ 0 < flowG L β ∧
    c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧ 0 < chiReal L β ∧ 0 < zetaReal L β ∧
    zetaReal L β ≤ M ^ 2 * (flowG L β * chiReal L β) ^ 2 ∧
    eta1 L β ≤ ENNReal.ofReal (flowLambda L β)

theorem window_facts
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T → Good L β M c Ct := by
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₀, hL₀⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  refine ⟨c, hc, Ct, hCt, max L₀ 1, le_max_right _ _, fun L hL T hEH β hβ h1 h2 => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨-, -, hC⟩ := hL₀ L ((le_max_left _ _).trans hL) T hEH
  have hs0 : 0 < entryS0 L := by
    have := one_le_entryR hL1
    unfold entryS0; positivity
  obtain ⟨hb1, hb2, ht, hcG, hV, -, -⟩ := hC β hβ (by linarith) h2
  have hlam0 : 0 ≤ flowLambda L β := by
    unfold flowLambda flowV flowS xiSqReal zetaReal chiReal continuumC4
    positivity
  have hchi0 : 0 ≤ chiReal L β := by unfold chiReal; positivity
  have htime : flowTime L β = Real.log (chiReal L β) := rfl
  have hlam : 0 < flowLambda L β := by
    rcases hlam0.lt_or_eq with h | h
    · exact h
    · rw [← h] at ht
      simp at ht
      linarith
  have hchi : 0 < chiReal L β := by
    rcases hchi0.lt_or_eq with h | h
    · exact h
    · rw [← h] at htime
      simp at htime
      linarith
  have hG : 0 < flowG L β := lt_of_lt_of_le (by positivity) hcG
  have hVpos : 0 < flowV L β := by
    have : (1 / 2 : ℝ) ^ 2 * flowG L β ^ 2 ≤ (β : ℝ) ^ 2 * flowG L β ^ 2 := by gcongr
    nlinarith [sq_pos_of_pos hG]
  have hzeta_eq : zetaReal L β = flowV L β * chiReal L β ^ 2 := by
    unfold flowV; field_simp
  obtain ⟨-, -, hM, hPB⟩ := hEH.1
  obtain ⟨-, -, -, h4, h5⟩ := hPB (β : ℝ) β.2 (by rw [ENNReal.ofReal_coe_nnreal]; exact hβ)
    (by linarith) h2
  refine ⟨hM, hlam, ?_, hG, hcG, hchi, ?_, ?_, ?_⟩
  · have := (le_div_iff₀ hlam).1 (h1.trans ht)
    linarith
  · rw [hzeta_eq]; positivity
  · rw [hzeta_eq]
    have hB : Real.sqrt (flowV L β) ≤ M * flowG L β := by
      have := h5
      unfold flowB at this
      rwa [div_le_iff₀ hG] at this
    have : flowV L β ≤ (M * flowG L β) ^ 2 := by
      calc flowV L β = Real.sqrt (flowV L β) ^ 2 := (Real.sq_sqrt hVpos.le).symm
        _ ≤ _ := by gcongr
    calc flowV L β * chiReal L β ^ 2 ≤ (M * flowG L β) ^ 2 * chiReal L β ^ 2 := by gcongr
      _ = _ := by ring
  · rw [Real.toNNReal_coe] at h4
    exact le_self_add.trans (le_self_add.trans h4)

theorem tail_Xi
    (h_pivotal_pair_all_power_tail : ∀ (n : ℕ) (q P ν aY aG : ℝ) (hq : 0 < q) (hP : 0 < P) (hν : 0 < ν)
    (haY : 0 ≤ aY) (haG : 0 ≤ aG) (hInsert : aY = 0 ∨ aG = 0)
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
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / a
          let marked (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
            rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
              (A'.card : ℝ≥0∞) * ∫⁻ ω,
                ∑' C : clustersOff A' ω, ∑' x : (C : Set Site),
                  ENNReal.ofReal (attachWeight L A' x) *
                    ∑' v : (C : Set Site), f (closeAt A' ω) A C x v
                ∂percolationMeasure L β) A) / ENNReal.ofReal (G * χ ^ 2)
          let ShapeMarks := ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞
          ∀ μ : Measure (ShapeMarks × (Fin n → ℝ≥0∞)),
            (∀ f : ShapeMarks → ℝ≥0∞, Measurable f →
              (∫⁻ p, f p.1 ∂μ) = E (fun A C => f (Z A, Z C, Y A C))) →
            (∀ k : Fin n, ∀ f : ℝ≥0∞ → ℝ≥0∞, Measurable f →
              (∫⁻ p, f (p.2 k) ∂μ) =
                marked (fun ω _ _ x v => f (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ)))) →
            (∫⁻ p, let Xi := 1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ k, p.2 k
                    if ENNReal.ofReal (lam ^ (-ν)) < Xi then
                      Xi ^ q * p.1.2.2 ^ aY * ENNReal.ofReal (G⁻¹ ^ aG)
                    else 0 ∂μ) ≤ ENNReal.ofReal (C * lam ^ P))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) (ν P : ℝ) (hν : 0 < ν) (hP : 0 < P) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          pairMeasure L β {m : Mk | ENNReal.ofReal (flowLambda L β ^ (-ν)) <
            1 + m.1 + m.2.1 + m.2.2.1} ≤ ENNReal.ofReal (C * flowLambda L β ^ P) := by
  obtain ⟨C, hC, L₀, H⟩ := h_pivotal_pair_all_power_tail 0 1 P ν 0 0 one_pos hP hν le_rfl le_rfl
    (Or.inl rfl) δ M c₀ K K' hc₀ hc₀₁ hδ
  refine ⟨C, hC, L₀, fun L hL T hEH β hβ h1 h2 => ?_⟩
  have H' := H L hL T hEH β hβ h1 h2
  have hmeas : Measurable fun m : Mk => ((m.1, m.2.1, m.2.2.1), (fun _ : Fin 0 => (0 : ℝ≥0∞))) := by
    fun_prop
  have hmeas3 : Measurable fun m : Mk => (m.1, m.2.1, m.2.2.1) := by fun_prop
  have key := H' ((pairMeasure L β).map fun m : Mk =>
    ((m.1, m.2.1, m.2.2.1), (fun _ : Fin 0 => (0 : ℝ≥0∞))))
    (fun f hf => by
      rw [lintegral_map (f := fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin 0 → ℝ≥0∞) => f p.1)
        (hf.comp measurable_fst) hmeas]
      exact lintegral_pairMeasure L β (fun m => f (m.1, m.2.1, m.2.2.1)) (hf.comp hmeas3))
    (fun k => Fin.elim0 k)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ENNReal.rpow_one, Real.rpow_zero,
    ENNReal.rpow_zero, mul_one, ENNReal.ofReal_one] at key
  have hS : MeasurableSet {m : Mk | ENNReal.ofReal (flowLambda L β ^ (-ν)) <
      1 + m.1 + m.2.1 + m.2.2.1} := by
    refine measurableSet_lt measurable_const ?_
    fun_prop
  have hg : Measurable fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin 0 → ℝ≥0∞) =>
      if ENNReal.ofReal (flowLambda L β ^ (-ν)) < 1 + p.1.1 + p.1.2.1 + p.1.2.2 then
        1 + p.1.1 + p.1.2.1 + p.1.2.2 else 0 := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_const (by fun_prop)
    · fun_prop
  calc pairMeasure L β {m : Mk | ENNReal.ofReal (flowLambda L β ^ (-ν)) <
        1 + m.1 + m.2.1 + m.2.2.1}
      = ∫⁻ m, Set.indicator {m : Mk | ENNReal.ofReal (flowLambda L β ^ (-ν)) <
          1 + m.1 + m.2.1 + m.2.2.1} 1 m ∂pairMeasure L β := (lintegral_indicator_one hS).symm
    _ ≤ ∫⁻ m, (fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin 0 → ℝ≥0∞) =>
        if ENNReal.ofReal (flowLambda L β ^ (-ν)) < 1 + p.1.1 + p.1.2.1 + p.1.2.2 then
          1 + p.1.1 + p.1.2.1 + p.1.2.2 else 0)
          ((m.1, m.2.1, m.2.2.1), (fun _ : Fin 0 => (0 : ℝ≥0∞))) ∂pairMeasure L β := by
        refine lintegral_mono fun m => ?_
        by_cases hm : ENNReal.ofReal (flowLambda L β ^ (-ν)) < 1 + m.1 + m.2.1 + m.2.2.1
        · beta_reduce
          rw [Set.indicator_of_mem (show m ∈ _ from hm)]
          simp only [hm, ↓reduceIte]
          exact le_self_add.trans (le_self_add.trans le_self_add)
        · rw [Set.indicator_of_notMem (show m ∉ _ from hm)]
          show (0 : ℝ≥0∞) ≤ _
          exact bot_le
    _ = ∫⁻ p, _ ∂Measure.map (fun m : Mk =>
          ((m.1, m.2.1, m.2.2.1), (fun _ : Fin 0 => (0 : ℝ≥0∞)))) (pairMeasure L β) :=
        (lintegral_map hg hmeas).symm
    _ ≤ _ := key

theorem small_pointwise (L : ℕ) (β : ℝ≥0) (j : ℕ) (s y : ℝ) (hs : 0 < s) (hy : 0 < y)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β)
    (A C : Set (Fin 6 → ℤ)) :
    ({m : Mk | m.1 ≤ ENNReal.ofReal s ∧ ENNReal.ofReal y < m.2.2.1}).indicator 1 (phi L β A C) ≤
      (ENNReal.ofReal (y * (flowG L β * chiReal L β)))⁻¹ ^ j *
        (if (min A.encard C.encard : ℝ≥0∞) ≤ ENNReal.ofReal (s * zetaReal L β) then
          mergeRate L A C ^ j else 0) := by
  by_cases hm : phi L β A C ∈ {m : Mk | m.1 ≤ ENNReal.ofReal s ∧ ENNReal.ofReal y < m.2.2.1}
  · rw [Set.indicator_of_mem hm]
    obtain ⟨hz, hy'⟩ := hm
    simp only [phi] at hz hy'
    have ha : 0 < flowG L β * chiReal L β := mul_pos hG hχ
    rw [ENNReal.div_le_iff (by simpa using hζ) (by simp)] at hz
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by simpa using ha)) (Or.inl (by simp))] at hy'
    have hmin : (min A.encard C.encard : ℝ≥0∞) ≤ ENNReal.ofReal (s * zetaReal L β) := by
      refine le_trans (min_le_left _ _) ?_
      rw [ENNReal.ofReal_mul hs.le]
      exact hz
    simp only [hmin, ↓reduceIte]
    rw [← ENNReal.ofReal_mul hy.le] at hy'
    have hu0 : ENNReal.ofReal (y * (flowG L β * chiReal L β)) ≠ 0 := by
      simpa using mul_pos hy ha
    have h1 : 1 ≤ (ENNReal.ofReal (y * (flowG L β * chiReal L β)))⁻¹ * mergeRate L A C := by
      calc (1 : ℝ≥0∞) = (ENNReal.ofReal (y * (flowG L β * chiReal L β)))⁻¹ *
            ENNReal.ofReal (y * (flowG L β * chiReal L β)) :=
            (ENNReal.inv_mul_cancel hu0 ENNReal.ofReal_ne_top).symm
        _ ≤ _ := by gcongr
    calc (1 : Mk → ℝ≥0∞) (phi L β A C) = 1 := rfl
      _ ≤ ((ENNReal.ofReal (y * (flowG L β * chiReal L β)))⁻¹ * mergeRate L A C) ^ j :=
          one_le_pow₀ h1
      _ = _ := mul_pow _ _ _
  · rw [Set.indicator_of_notMem hm]
    exact bot_le

theorem small_marks (L : ℕ) (β : ℝ≥0) (j : ℕ) (C₁ M : ℝ) (hC₁ : 0 ≤ C₁)
    (hpair : ∀ R : ℝ, 0 ≤ R →
      pairE L β (fun A C => if (min A.encard C.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then
            mergeRate L A C ^ j else 0) ≤
        ENNReal.ofReal (C₁ * R ^ ((j : ℝ) / 2)) * (1 + eta1 L β) ^ (1 / 2 : ℝ))
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β)
    (hB : zetaReal L β ≤ M ^ 2 * (flowG L β * chiReal L β) ^ 2)
    (hη : (1 + eta1 L β) ^ (1 / 2 : ℝ) ≤ 2)
    (s y q : ℝ) (hs : 0 < s) (hy : 0 < y) (hq : s * M ^ 2 ≤ q * y ^ 2) :
    pairMeasure L β {m : Mk | m.1 ≤ ENNReal.ofReal s ∧ ENNReal.ofReal y < m.2.2.1} ≤
      ENNReal.ofReal (2 * C₁ * q ^ ((j : ℝ) / 2)) := by
  have ha : 0 < flowG L β * chiReal L β := mul_pos hG hχ
  have hya : 0 < y * (flowG L β * chiReal L β) := mul_pos hy ha
  set a := flowG L β * chiReal L β with ha_def
  have hS : MeasurableSet {m : Mk | m.1 ≤ ENNReal.ofReal s ∧ ENNReal.ofReal y < m.2.2.1} := by
    have h1 : MeasurableSet {m : Mk | m.1 ≤ ENNReal.ofReal s} :=
      measurableSet_le measurable_fst measurable_const
    have h2 : MeasurableSet {m : Mk | ENNReal.ofReal y < m.2.2.1} :=
      measurableSet_lt measurable_const (by fun_prop)
    exact h1.inter h2
  rw [pairMeasure_apply L β _ hS]
  have hq0 : 0 ≤ q := by
    by_contra hneg
    have hneg := lt_of_not_ge hneg
    have : q * y ^ 2 < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    nlinarith [sq_nonneg M, mul_pos hs hs, mul_nonneg hs.le (sq_nonneg M)]
  have hu : (ENNReal.ofReal (y * a))⁻¹ ^ j ≠ ⊤ := by
    refine ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 ?_)
    simpa using hya
  calc pairE L β (fun A C => ({m : Mk | m.1 ≤ ENNReal.ofReal s ∧ ENNReal.ofReal y < m.2.2.1}).indicator 1 (phi L β A C))
      ≤ pairE L β (fun A C => (ENNReal.ofReal (y * a))⁻¹ ^ j *
        (if (min A.encard C.encard : ℝ≥0∞) ≤ ENNReal.ofReal (s * zetaReal L β) then
          mergeRate L A C ^ j else 0)) :=
        pairE_mono L β fun A C => small_pointwise L β j s y hs hy hG hχ hζ A C
    _ = (ENNReal.ofReal (y * a))⁻¹ ^ j * pairE L β (fun A C =>
        (if (min A.encard C.encard : ℝ≥0∞) ≤ ENNReal.ofReal (s * zetaReal L β) then
          mergeRate L A C ^ j else 0)) := pairE_const_mul L β _ hu _
    _ ≤ (ENNReal.ofReal (y * a))⁻¹ ^ j * (ENNReal.ofReal (C₁ * (s * zetaReal L β) ^ ((j : ℝ) / 2))
          * 2) := by
        gcongr
        exact (hpair _ (by positivity)).trans (by gcongr)
    _ = ENNReal.ofReal (2 * C₁ * ((s * zetaReal L β) ^ ((j : ℝ) / 2) / (y * a) ^ j)) := by
        have e1 : (ENNReal.ofReal (y * a))⁻¹ ^ j = ENNReal.ofReal (((y * a) ^ j)⁻¹) := by
          rw [← ENNReal.ofReal_inv_of_pos hya, ← ENNReal.ofReal_pow (inv_nonneg.2 hya.le),
            inv_pow]
        have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        have hR : 0 ≤ (s * zetaReal L β) ^ ((j : ℝ) / 2) := by positivity
        rw [e1, e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (2 * C₁ * q ^ ((j : ℝ) / 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        have hle : s * zetaReal L β ≤ q * (y * a) ^ 2 := by
          calc s * zetaReal L β ≤ s * (M ^ 2 * a ^ 2) := by gcongr
            _ = (s * M ^ 2) * a ^ 2 := by ring
            _ ≤ (q * y ^ 2) * a ^ 2 := by gcongr
            _ = q * (y * a) ^ 2 := by ring
        rw [div_le_iff₀ (pow_pos hya j)]
        have hj2 : (0 : ℝ) ≤ (j : ℝ) / 2 := by positivity
        calc (s * zetaReal L β) ^ ((j : ℝ) / 2) ≤ (q * (y * a) ^ 2) ^ ((j : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hle hj2
          _ = q ^ ((j : ℝ) / 2) * ((y * a) ^ 2) ^ ((j : ℝ) / 2) :=
              Real.mul_rpow hq0 (sq_nonneg _)
          _ = q ^ ((j : ℝ) / 2) * (y * a) ^ j := by
              congr 1
              rw [← Real.rpow_natCast (y * a) 2, ← Real.rpow_mul hya.le]
              have : ((2 : ℕ) : ℝ) * ((j : ℝ) / 2) = (j : ℝ) := by push_cast; ring
              rw [this, Real.rpow_natCast]

theorem attachmentRow_mul (L : ℕ) (β : ℝ≥0) (h : Set (Fin 6 → ℤ) → ℝ≥0∞) (hh : ∀ A, h A ≠ ⊤)
    (A : Finset (Fin 6 → ℤ)) :
    attachmentRow L β (fun A' _ => h A') A =
      attachmentRow L β (fun _ _ => 1) A * h A := by
  rw [attachmentRow_coe, attachmentRow_coe]
  have e : ∀ ω, ∑' C : clustersOff A ω,
      ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * h A =
      (∑' C : clustersOff A ω, ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * 1) *
        h A := by
    intro ω
    rw [← ENNReal.tsum_mul_right]
    simp only [mul_one]
  simp only [e]
  rw [lintegral_mul_const' _ _ (hh _), div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

theorem row_le (L : ℕ) (β : ℝ≥0) (hrow : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
      attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A))
    (hD : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L β 1 A ≤ (flowG L β)⁻¹)
    (h : Set (Fin 6 → ℤ) → ℝ≥0∞) (hh : ∀ A, h A ≠ ⊤) :
    volumeBiased L β (attachmentRow L β (fun A _ => h A)) ≤
      ENNReal.ofReal ((flowG L β)⁻¹) * volumeBiased L β h := by
  unfold volumeBiased
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [mul_left_comm]
  gcongr
  by_cases hK : (cluster ω 0).Finite
  · have hne : hK.toFinset.Nonempty := ⟨0, by simpa using mem_cluster_self ω 0⟩
    have hcl : cluster ω 0 = ((hK.toFinset : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) := by
      simp
    rw [hcl, attachmentRow_mul L β h hh, hrow _ hne]
    gcongr
    exact hD _ hne
  · have : attachmentRow L β (fun A _ => h A) (cluster ω 0) = 0 := by
      unfold attachmentRow finLift
      simp [hK]
    rw [this]
    exact bot_le

theorem finLift_attachRate_le (L : ℕ) (β : ℝ≥0) (m : ℕ) (hG : 0 < flowG L β)
    (hD : ∀ A B : Finset (Fin 6 → ℤ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
      attachRate L β m A ≤ (flowG L β)⁻¹) (hm : m = 1 ∨ m = 2) (A : Set (Fin 6 → ℤ)) :
    finLift (attachRate L β m) A ≤ (flowG L β)⁻¹ := by
  unfold finLift
  by_cases hK : A.Finite
  · simp only [hK, ↓reduceDIte]
    by_cases hne : hK.toFinset.Nonempty
    · exact hD _ ∅ hne (Finset.disjoint_empty_right _) hm
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      unfold attachRate
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, div_zero]
      positivity
  · simp only [hK, ↓reduceDIte]
    positivity

theorem shell_marks
    (h_attachment_rate_volume_shell_tail : ∀ (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (P : ℝ) (hP : 0 < P)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let D (m : ℕ) := finLift (attachRate L β m)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            volumeBiased L β (fun A => if ENNReal.ofReal z < Z A ∧
                Z A ≤ ENNReal.ofReal (2 * z) ∧
                1 + lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) < D m A then 1 else 0) ≤
              ENNReal.ofReal (C * lam ^ P))
    (h_attachment_row_marginal_and_loss_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
        (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
          volumeBiased L β (attachmentRow L β f) = pair f) ∧
        ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
          attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10)
    (P : ℝ) (hP : 0 < P) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, flowLambda L β ^ 2 ≤ z → z ≤ (flowLambda L β)⁻¹ →
            pairMeasure L β {mk : Mk | ENNReal.ofReal z < mk.1 ∧ mk.1 ≤ ENNReal.ofReal (2 * z) ∧
              1 + flowLambda L β ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) <
                (if m = 1 then mk.2.2.2.1 else mk.2.2.2.2)} ≤
              ENNReal.ofReal (C * flowLambda L β ^ P) * ENNReal.ofReal ((flowG L β)⁻¹) := by
  obtain ⟨C, hC, L₁, H1⟩ := h_attachment_rate_volume_shell_tail ε hε hε₁ P hP δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨Cr, hCr, H2⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨L₂, H2'⟩ := H2 δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨C, hC, max L₁ L₂, fun L hL T hEH β hβ h1 h2 m hm z hz1 hz2 => ?_⟩
  have H1' := H1 L ((le_max_left _ _).trans hL) T hEH β hβ h1 h2 m hm z hz1 hz2
  obtain ⟨hrow1, hvb, hbd⟩ := H2' L ((le_max_right _ _).trans hL) T hEH β hβ h1 h2
  set hA : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun A =>
    if ENNReal.ofReal z < (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) ∧
      (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) ≤ ENNReal.ofReal (2 * z) ∧
      1 + flowLambda L β ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) < finLift (attachRate L β m) A
    then 1 else 0 with hA_def
  have hhA : ∀ A, hA A ≠ ⊤ := by
    intro A; simp only [hA_def]; split_ifs <;> simp
  have hS : MeasurableSet {mk : Mk | ENNReal.ofReal z < mk.1 ∧ mk.1 ≤ ENNReal.ofReal (2 * z) ∧
      1 + flowLambda L β ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) <
        (if m = 1 then mk.2.2.2.1 else mk.2.2.2.2)} := by
    have a1 : MeasurableSet {mk : Mk | ENNReal.ofReal z < mk.1} :=
      measurableSet_lt measurable_const measurable_fst
    have a2 : MeasurableSet {mk : Mk | mk.1 ≤ ENNReal.ofReal (2 * z)} :=
      measurableSet_le measurable_fst measurable_const
    have a3 : MeasurableSet {mk : Mk | 1 + flowLambda L β ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) <
        (if m = 1 then mk.2.2.2.1 else mk.2.2.2.2)} := by
      refine measurableSet_lt measurable_const ?_
      split_ifs <;> fun_prop
    exact a1.inter (a2.inter a3)
  rw [pairMeasure_apply L β _ hS]
  have e : (fun A C => ({mk : Mk | ENNReal.ofReal z < mk.1 ∧ mk.1 ≤ ENNReal.ofReal (2 * z) ∧
      1 + flowLambda L β ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) <
        (if m = 1 then mk.2.2.2.1 else mk.2.2.2.2)}).indicator 1 (phi L β A C)) =
      fun A C => hA A := by
    funext A C
    simp only [hA_def, Set.indicator_apply, Set.mem_ofPred_eq, phi, Pi.one_apply]
    rcases hm with rfl | rfl <;> simp
  rw [e]
  have hrow : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
      attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A) := hrow1
  have hD1 : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L β 1 A ≤ (flowG L β)⁻¹ :=
    fun A hA' => (hbd A ∅ 1 hA' (Finset.disjoint_empty_right _) (Or.inl rfl)).1
  calc pairE L β (fun A C => hA A)
      = volumeBiased L β (attachmentRow L β (fun A _ => hA A)) := (hvb (fun A _ => hA A)).symm
    _ ≤ ENNReal.ofReal ((flowG L β)⁻¹) * volumeBiased L β hA := row_le L β hrow hD1 hA hhA
    _ ≤ ENNReal.ofReal ((flowG L β)⁻¹) * ENNReal.ofReal (C * flowLambda L β ^ P) := by
        gcongr
    _ = _ := mul_comm _ _

theorem marks_D_null
    (h_attachment_row_marginal_and_loss_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
        (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
          volumeBiased L β (attachmentRow L β f) = pair f) ∧
        ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
          attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T → 0 < flowG L β →
          pairMeasure L β {mk : Mk | (flowG L β)⁻¹ < mk.2.2.2.1 ∨ (flowG L β)⁻¹ < mk.2.2.2.2} =
            0 := by
  obtain ⟨Cr, hCr, H2⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨L₂, H2'⟩ := H2 δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨L₂, fun L hL T hEH β hβ h1 h2 hG => ?_⟩
  obtain ⟨-, -, hbd⟩ := H2' L hL T hEH β hβ h1 h2
  have hS : MeasurableSet {mk : Mk | (flowG L β)⁻¹ < mk.2.2.2.1 ∨ (flowG L β)⁻¹ < mk.2.2.2.2} :=
    (measurableSet_lt (measurable_const (a := (flowG L β)⁻¹)) (by fun_prop :
      Measurable fun mk : Mk => mk.2.2.2.1)).union
      (measurableSet_lt (measurable_const (a := (flowG L β)⁻¹)) (by fun_prop :
      Measurable fun mk : Mk => mk.2.2.2.2))
  refine pairMeasure_eq_zero L β _ hS fun A C hm => ?_
  have hd : ∀ m : ℕ, (m = 1 ∨ m = 2) → finLift (attachRate L β m) A ≤ (flowG L β)⁻¹ :=
    fun m hm => finLift_attachRate_le L β m hG
      (fun A B hA hAB hm' => (hbd A B m hA hAB hm').1) hm A
  rcases hm with hm | hm
  · exact absurd (hd 1 (Or.inl rfl)) (not_le.2 hm)
  · exact absurd (hd 2 (Or.inr rfl)) (not_le.2 hm)

end Auxiliary1014

end Z6
