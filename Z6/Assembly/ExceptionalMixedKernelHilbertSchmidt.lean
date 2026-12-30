module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidt
public import Z6.Assembly.MixedWindowEarlierRateException
public import Z6.Assembly.MixedContactTranslationKernelBound
public import Z6.Assembly.MixedContactPathSeriesDomination
public import Z6.Assembly.MixedWindowFutureVolumeEstimates
public import Z6.Assembly.FutureVolumeTransport
public import Z6.Assembly.PeelingActualContactPaths
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the exceptional mixed kernel Hilbert-Schmidt bound -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem exceptional_mixed_kernel_hilbert_schmidt
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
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
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let ϑ := Real.exp (-h)
    let G := flowG L β
    let D (A : Shape) := attachRate L βs 1 A.1
    let U (A : Shape) := ((seedSpatialMoment L βs β 0 A.1).toReal - ϑ) / (1 - ϑ)
    let q := 1 + ϑ / 4
    let law := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
    let good (test : Bool) (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
      let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B ≤ q
      let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
        p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
      ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ (test = false ∨ U E ≤ 2) ∧ Relation.ReflTransGen edge B E
    let plusContact (A C : Shape) :=
      if D A ≤ 2 ∧ D C ≤ 2 ∧ attachRate L β 1 C.1 ≤ 2 then
        ∑' u : Site, ∑' v : Site, attachWeight L A.1 u * (law {p | good true A C u v p}).toReal * attachWeight L C.1 v
      else 0
    let plus (k : UnitAddTorus (Fin 6)) (A C : Shape) :=
      (∑' z : Site, mFourier z k * (plusContact A (shift C z) : ℂ)) /
        ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)
    let hsSq (s t : ℝ≥0) (J : Shape → Shape → ℂ) := ∑' A, ∑' B,
      ENNReal.ofReal (w s A * w t B) * ‖J A B‖ₑ ^ 2
    let bad (A C : Shape) := 2 < D A ∨ 2 < D C ∨ 2 < attachRate L β 1 C.1
    let lost (failedPrefix : Bool) (A C : Shape) (u v : Site) :=
      let adm := law {p | good false A C u v p}
      if failedPrefix then twoPointOff L β (A.1 ∪ C.1) u v - adm else adm - law {p | good true A C u v p}
    let cost (failedPrefix : Bool) := ∑' A : Shape, ∑' C : Shape, ENNReal.ofReal (w βs A * w β C) *
      (∑' z : Site, ∑' u : Site, ∑' v : Site, ENNReal.ofReal (attachWeight L A.1 u) *
        lost failedPrefix A (shift C z) u v * ENNReal.ofReal (attachWeight L (shift C z).1 v)) /
      ENNReal.ofReal (chiReal L β * A.1.card * C.1.card)
    cost true ≤ ENNReal.ofReal (C * (G * d / ϑ ^ 3 + h * Real.sqrt G * d / ϑ ^ 2)) ∧
    cost false ≤ ENNReal.ofReal (C * (1 + h) ^ 2 / ϑ * G * d) ∧
    (∑' A, ENNReal.ofReal (w βs A * (U A - 1) ^ 2)) ≤ ENNReal.ofReal (C * (1 + h) ^ 2 * d / G) ∧
    (∑' A, ENNReal.ofReal (w βs A) * (if 2 < D A then 1 else 0)) ≤ ENNReal.ofReal (C * d) ∧
    (∑' A, ENNReal.ofReal (w β A) * (if 2 < attachRate L β 1 A.1 then 1 else 0)) ≤ ENNReal.ofReal (C * d) ∧
    ∀ k, hsSq βs β (fun A B => if bad A B then mixed β k A B else 0) ≤
      ENNReal.ofReal (C * (1 + h) ^ 2 * G * d) ∧
      hsSq βs β (fun A B => mixed β k A B - plus k A B) ≤ ENNReal.ofReal (C * Real.exp (4*h) * G * d) := by
  exact exceptional_mixed_kernel_hilbert_schmidt_of_inputs
    mixed_window_earlier_rate_exception
    (fun L hL βs β hst hβ => mixed_contact_translation_kernel_bound hL hst hβ)
    mixed_contact_path_series_domination
    mixed_window_future_volume_estimates
    future_volume_transport
    peeling_actual_contact_paths
    stopped_scale_window
    δ M c₀ K K' hc₀ hc₀₁

end Z6
