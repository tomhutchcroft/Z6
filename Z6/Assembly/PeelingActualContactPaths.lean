module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.PeelingActualContactPaths
import Z6.Assembly.MomentGenerator
import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of peeling bounds for actual contact paths -/

public section

open scoped NNReal ENNReal

namespace Z6

/-- Eₙ₋₁ in the peeling inequality tests A₁ through Aₙ₋₁, leaving the last shape available for the
test. The two endpoint volume sums are their cardinalities. -/
theorem peeling_actual_contact_paths (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Site := Fin 6 → ℤ
    let D (A : Set Site) := finLift (attachRate L βs 1) A
    let mass (n : ℕ) (test : (Fin (n + 1) → Set Site) → ℝ≥0∞) :=
      rootBracket L βs (fun ω A =>
        ∑' p : cycleTuples (n+1) ω A,
          (A.encard : ℝ≥0∞) * ((p.1 (Fin.last n)).encard : ℝ≥0∞) *
            (∏ i : Fin n, mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * test p.1) /
        ENNReal.ofReal (cycleUnitT L βs n)
    let prefixOK {n : ℕ} (p : Fin (n + 1) → Set Site) (j : ℕ) :=
      ∀ i, 0 < i.val → i.val ≤ j → D (p i) ≤ 1 + Real.exp (-h) / 4
    ∀ n : ℕ, 1 ≤ n → ∀ f : Set Site → ℝ≥0∞,
      (∀ (x : Site) A, f ((· + x) '' A) = f A) →
      mass n (fun p => if prefixOK p (n - 1) then f (p (Fin.last n)) else 0) ≤
        ENNReal.ofReal ((1 + Real.exp (-h) / 4) ^ (n - 1)) *
          volumeBiased L βs (fun A => ENNReal.ofReal (D A) * f A) ∧
      mass n (fun p => if prefixOK p n then 1 else 0) ≤ ENNReal.ofReal
        (1 + C * Real.sqrt d * ∑ j ∈ Finset.range (n - 1), (1 + Real.exp (-h) / 4) ^ j) := by
  exact peeling_actual_contact_paths_of_inputs
    (fun L hL β hβ => @moment_generator L hL β hβ)
    stopped_scale_window
    δ M c₀ K K' hc₀ hc₀₁

end Z6
