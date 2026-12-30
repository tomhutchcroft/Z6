module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.AdmissibleKernelSchurBounds
import Z6.Assembly.MixedContactPathSeriesDomination
import Z6.Assembly.PeelingActualContactPaths
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.MixedContactTranslationKernelBound

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

/-- A connection is counted by an existence event in the earlier exterior partition with independent
sprinkling. Multiple witnessing paths contribute only once. -/
theorem admissible_kernel_schur_bounds (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let ϑ := Real.exp (-h)
    let Gs := flowG L βs
    let G := flowG L β
    let D (A : Shape) := attachRate L βs 1 A.1
    let U (A : Shape) := ((seedSpatialMoment L βs β 0 A.1).toReal - ϑ) / (1 - ϑ)
    let q := 1 + ϑ / 4
    let law := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
    let good (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
      let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B ≤ q
      let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
        p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
      ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ U E ≤ 2 ∧ Relation.ReflTransGen edge B E
    let plusContact (A C : Shape) :=
      if D A ≤ 2 ∧ D C ≤ 2 ∧ attachRate L β 1 C.1 ≤ 2 then
        ∑' u : Site, ∑' v : Site, attachWeight L A.1 u * (law {p | good A C u v p}).toReal * attachWeight L C.1 v
      else 0
    let plus (k : UnitAddTorus (Fin 6)) (A C : Shape) :=
      (∑' z : Site, mFourier z k * (plusContact A (shift C z) : ℂ)) /
        ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)
    let r := ((β : ℝ) - βs) * Gs * chiReal L βs
    let Gbar := (1 - ϑ) / (((β : ℝ) - βs) * chiReal L βs)
    let nrm (b : ℝ≥0) (f : Shape →₀ ℂ) := Real.sqrt (f.sum fun A z => w b A * ‖z‖ ^ 2)
    let op (s t : ℝ≥0) (J : Shape → Shape → ℂ) : ℝ≥0∞ := ⨆ f : Shape →₀ ℂ, ⨆ g : Shape →₀ ℂ,
      ‖f.sum (fun A z => g.sum fun B y => (w s A * w t B : ℝ) • (conj z * J A B * y))‖ₑ /
        ENNReal.ofReal (nrm s f * nrm t g)
    (∀ A, 0 < w βs A → (∑' C, ENNReal.ofReal (w β C * (plus 0 A C).re)) ≤
      ENNReal.ofReal (2 * Gs * Gbar * ϑ * D A / (1 - r * q))) ∧
    (∀ C, 0 < w β C → (∑' A, ENNReal.ofReal (w βs A * (plus 0 A C).re)) ≤
      ENNReal.ofReal (ϑ * Gs * q * (Gs * D C) / (1 - r * q))) ∧
    ∀ k, (∀ A B, ‖plus k A B‖ ≤ 2 * G) ∧
      op βs β (plus k) ≤ ENNReal.ofReal (C * G ^ 2) ∧
      ∀ A, 0 < w βs A → (∑' B, ENNReal.ofReal (w β B) * ‖plus k A B‖ₑ ^ 2) ≤
        ENNReal.ofReal ((C * G ^ (3 / 2 : ℝ)) ^ 2) := by
  exact admissible_kernel_schur_bounds_of_inputs
    (fun δ M c₀ K K' hc₀ hc₀₁ =>
      mixed_contact_path_series_domination δ M c₀ K K' hc₀ hc₀₁)
    (fun δ M c₀ K K' hc₀ hc₀₁ =>
      peeling_actual_contact_paths δ M c₀ K K' hc₀ hc₀₁)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀₁ =>
      stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀₁)
    (fun L hL βs β hst hβ =>
      mixed_contact_translation_kernel_bound hL hst hβ)
    δ M c₀ K K' hc₀ hc₀₁

end Z6
