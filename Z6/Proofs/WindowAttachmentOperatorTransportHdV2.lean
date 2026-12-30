module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry

/-!
# Window attachment operator transport

Combine the projected and full operator estimates using a common constant and range threshold.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem window_attachment_operator_transport_of_inputs_hd_v2
    (h_projected_attachment_operator_transport :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let h := flowTime L β - flowTime L βs
        let d := flowLambda L β
        h ≤ Real.log (1 / d) / 2 →
        open Classical in
        let Mark := Set (Fin 6 → ℤ) → ℂ
        let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
        let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
          ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
        let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
        let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
        let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
        let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
        let J (b : ℝ) := Real.exp (-(flowTime L β - flowTime L b) / 2) *
          (boundaryMass L b.toNNReal).toReal * flowG L b * chiReal L b
        let G := flowG L β
        let err₀ := C * Real.exp (-h / 2) +
          C * Real.exp (4 * h) * (Real.sqrt (d / G ^ 3) + (boundaryMass L β).toReal / G)
        let integral := ∫ b in (βs : ℝ)..(β : ℝ), J b
        IntervalIntegrable J volume (βs : ℝ) (β : ℝ) ∧
        (∀ b ∈ Set.Icc βs β, boundaryMass L b < ⊤) ∧
        ∀ k (c : ℝ), 0 < c →
          (∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16) →
          op β k (left β k) ^ 2 ≤ ENNReal.ofReal (err₀ + C / (c * G) * integral))
    (h_full_attachment_operator_transport :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let h := flowTime L β - flowTime L βs
        let d := flowLambda L β
        h ≤ Real.log (1 / d) / 2 →
        open Classical in
        let Mark := Set (Fin 6 → ℤ) → ℂ
        let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
        let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
          ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
        let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
        let J (b : ℝ) := Real.exp (-(flowTime L β - flowTime L b) / 2) *
          (boundaryMass L b.toNNReal).toReal * flowG L b * chiReal L b
        let G := flowG L β
        let err₀ := C * Real.exp (-h / 2) +
          C * Real.exp (4 * h) * (Real.sqrt (d / G ^ 3) + (boundaryMass L β).toReal / G)
        let integral := ∫ b in (βs : ℝ)..(β : ℝ), J b
        IntervalIntegrable J volume (βs : ℝ) (β : ℝ) ∧
        (∀ b ∈ Set.Icc βs β, boundaryMass L b < ⊤) ∧
        ∀ k, (∀ b ∈ Set.Icc βs β, op b k (B b) ≤ 1 / 16) →
          op β k (B β) ^ 2 ≤ ENNReal.ofReal (err₀ + C / G * integral))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let J (b : ℝ) := Real.exp (-(flowTime L β - flowTime L b) / 2) *
      (boundaryMass L b.toNNReal).toReal * flowG L b * chiReal L b
    let G := flowG L β
    let err₀ := C * Real.exp (-h / 2) +
      C * Real.exp (4 * h) * (Real.sqrt (d / G ^ 3) + (boundaryMass L β).toReal / G)
    let integral := ∫ b in (βs : ℝ)..(β : ℝ), J b
    IntervalIntegrable J volume (βs : ℝ) (β : ℝ) ∧
    (∀ b ∈ Set.Icc βs β, boundaryMass L b < ⊤) ∧
    (∀ k (c : ℝ), 0 < c →
      (∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16) →
      op β k (left β k) ^ 2 ≤ ENNReal.ofReal (err₀ + C / (c * G) * integral)) ∧
    ∀ k, (∀ b ∈ Set.Icc βs β, op b k (B b) ≤ 1 / 16) →
      op β k (B β) ^ 2 ≤ ENNReal.ofReal (err₀ + C / G * integral) := by
  obtain ⟨Cp, hCp, Lp, hp⟩ := h_projected_attachment_operator_transport δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cf, _, Lf, hf⟩ := h_full_attachment_operator_transport δ M c₀ K K' hδ hc₀ hc₀₁
  let C := max Cp Cf
  have hCpC : Cp ≤ C := le_max_left _ _
  have hCfC : Cf ≤ C := le_max_right _ _
  refine ⟨C, hCp.trans_le hCpC, max Lp Lf, ?_⟩
  intro L hL T hHistory βs β hlt hcrit ht₀ ht h d hwindow Mark size op B perp left both J G err₀
    integral
  obtain ⟨hJ, hboundary, hprojected⟩ :=
    hp L ((le_max_left Lp Lf).trans hL) T hHistory βs β hlt hcrit ht₀ ht hwindow
  obtain ⟨_, _, hfull⟩ :=
    hf L ((le_max_right Lp Lf).trans hL) T hHistory βs β hlt hcrit ht₀ ht hwindow
  have hcritReal : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hcrit
  have hG : 0 ≤ G := flowG_nonneg hcritReal
  have hintegral : 0 ≤ integral := by
    apply intervalIntegral.integral_nonneg (show (βs : ℝ) ≤ (β : ℝ) from hlt.le)
    intro b hb
    have hbcrit := (ENNReal.ofReal_le_ofReal hb.2).trans_lt hcritReal
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
      (flowG_nonneg hbcrit)) (chiReal_pos hbcrit).le
  have herr (C' : ℝ) (hC' : C' ≤ C) :
      C' * Real.exp (-h / 2) +
        C' * Real.exp (4 * h) * (Real.sqrt (d / G ^ 3) + (boundaryMass L β).toReal / G) ≤ err₀ :=
    add_le_add
      (mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le)
        (add_nonneg (Real.sqrt_nonneg _) (div_nonneg ENNReal.toReal_nonneg hG)))
  refine ⟨hJ, hboundary, ?_, ?_⟩
  · intro k c hc hk
    exact (hprojected k c hc hk).trans (ENNReal.ofReal_le_ofReal
      (add_le_add (herr Cp hCpC) (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hCpC (mul_nonneg hc.le hG)) hintegral)))
  · intro k hk
    exact (hfull k hk).trans (ENNReal.ofReal_le_ofReal
      (add_le_add (herr Cf hCfC) (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hCfC hG) hintegral)))

end Z6
