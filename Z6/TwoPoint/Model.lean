module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Model.Limits
public import Z6.TwoPoint.Model.Pairs
public import Z6.TwoPoint.Model.Exterior
public import Z6.TwoPoint.Model.Cold

/-!
# Model: general facts on the percolation model

Monotonicity and regularity in the intensity, rerooting of pairs of clusters, separation of disjoint
groups, the product formula for an exposed set, and small intensities.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint

-- The second component uses continuity from the left.
/-- Source: `tp:limits`. -/
theorem modelLimits (L : ℕ) (hL : 1 ≤ L) :
    (∀ x : Pt, Monotone (fun β : ℝ≥0 => tau L β x)) ∧
    (∀ x : Pt, ∀ β : ℝ≥0, 0 < β →
      Tendsto (fun b => tau L b x) (𝓝[<] β) (𝓝 (tau L β x))) ∧
    (∀ b : ℝ≥0, Subcritical L b → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ β ≤ b, ∀ x, tau L β x ≤ C * Real.exp (-c * rad x)) ∧
    (∀ b : ℝ, 0 < b → Subcritical L b.toNNReal →
      ContDiffAt ℝ 2 (chiReal L) b ∧ ContDiffAt ℝ 1 (flowS L) b ∧
      ContDiffAt ℝ 1 (flowV L) b ∧
      ∀ x : Pt, ContDiffAt ℝ 1 (fun q : ℝ => tau L q.toNNReal x) b) :=
  ⟨fun x => Model.tau_mono L x, fun x β _ => Model.tau_left L x β,
    fun _ hb => Model.tau_decay hL hb, fun _ hb hs =>
      ⟨(Model.flow_analyticAt L hb hs).1.contDiffAt, (Model.flow_analyticAt L hb hs).2.1.contDiffAt,
        (Model.flow_analyticAt L hb hs).2.2.contDiffAt,
        fun x => (Model.tau_analyticAt L x hb hs).contDiffAt⟩⟩

/-- Source: `tp:root`. -/
theorem pairCount (L : ℕ) (β : ℝ≥0) (hb : Subcritical L β) (x : Pt)
    (f : Shape → Shape → ℝ≥0∞)
    (hinv : ∀ A B : Shape, ∀ v : Pt, f ((· + v) '' A) ((· + v) '' B) = f A B) :
    (∫⁻ ω, (if cluster ω 0 = cluster ω x then 0 else f (cluster ω 0) (cluster ω x))
       ∂percolationMeasure L β) =
    rootBracket L β (fun ω A =>
      ∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ A}, shiftCount A B x * f A B) :=
  Model.pairCount_aux hb x f hinv

/-- Source: `tp:root`. -/
theorem pairFlip (L : ℕ) (β : ℝ≥0) (hb : Subcritical L β)
    (f : Shape → Shape → ℝ≥0∞)
    (hinv : ∀ A B : Shape, ∀ v : Pt, f ((· + v) '' A) ((· + v) '' B) = f A B) :
    pairMass L β f = pairMass L β (fun B A => f A B) :=
  Model.pairFlip_aux hb f hinv

/-- Source: `tp:root`. -/
theorem separateGroups (L : ℕ) (β : ℝ≥0)
    {n : ℕ} (u : Fin n → Pt) (targets : Fin n → Finset Pt) :
    percolationMeasure L β {ω |
      Function.Injective (fun i => cluster ω (u i)) ∧
      ∀ i, (targets i : Shape) ⊆ cluster ω (u i)} ≤
      ∏ i, percolationMeasure L β {ω | (targets i : Shape) ⊆ cluster ω (u i)} :=
  Model.separateGroups_aux L β u targets

/-- Source: `tp:outside`. -/
theorem exteriorProduct (L : ℕ) (β γ : ℝ≥0) (hle : β ≤ γ) (B : Finset Pt)
    (P Q : Set Config) (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (hp : Incident B P) (hq : Incident B Q) (F : Config → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q : Config × Config,
        (if q.1 ∈ P ∧ q.2 ∈ Q then F (closeAt B (fun e => q.1 e || q.2 e)) else 0)
          ∂((percolationMeasure L β).prod (percolationMeasure L (γ - β)))) =
      percolationMeasure L β P * percolationMeasure L (γ - β) Q *
        ∫⁻ ω, F (closeAt B ω) ∂percolationMeasure L γ :=
  Model.exteriorProduct_aux L β γ hle B P Q hP hQ hp hq F hF

/-- Source: `tp:cold`. -/
theorem smallBeta (L : ℕ) (hL : 1 ≤ L) (β₁ : ℝ≥0) (hp : 0 < β₁) (hs : Subcritical L β₁) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : Pt, 2 ≤ rad x →
      ∀ β ≤ β₁, tau L β x ≤ C * gaugeU (rad x) * decayFactor L β c (rad x)) ∧
    (2 ≤ L → ∀ c C : ℝ, 0 < c → 0 < C → ∃ x : Pt, 2 = rad x ∧
      ∃ β ∈ Ioc (0 : ℝ≥0) β₁,
        C * gaugeU (rad x) * Real.exp (-c * rad x / corrLength L β) < tau L β x) :=
  ⟨Model.smallBeta_upper hL hs, fun hL2 _ _ hc hC => Model.smallBeta_sharp hL2 hp hs hc hC⟩

end Z6.TwoPoint
end
