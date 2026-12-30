module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Proofs.WindowAttachmentOperatorTransportHdV2
public import Z6.Assembly.ProjectedAttachmentOperatorTransport
public import Z6.Assembly.FullAttachmentOperatorTransport

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

theorem window_attachment_operator_transport (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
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
  exact window_attachment_operator_transport_of_inputs_hd_v2
    projected_attachment_operator_transport full_attachment_operator_transport
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
