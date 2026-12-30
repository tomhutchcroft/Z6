module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Proofs.MixedContactPathSeriesDomination
public import Z6.Assembly.FutureVolumeExteriorFormula
public import Z6.Assembly.FutureVolumeTransport

/-! # Assembly of the mixed contact path series domination -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The fixed-incidence version keeps both outer shapes and both incident sites before summation. In
the complete-path term J_C(v)/W(B,C) distributes the terminal contact over its incident sites. For
a first failed cluster the free future at v bounds the remaining connection. The two contracted
series use the actual ordered path measure. -/
theorem mixed_contact_path_series_domination (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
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
    let D (A : Set Site) := finLift (attachRate L βs 1) A
    let mass (n : ℕ) (test : (Fin (n + 1) → Set Site) → ℝ≥0∞) :=
      rootBracket L βs (fun ω A =>
        ∑' p : cycleTuples (n+1) ω A,
          (A.encard : ℝ≥0∞) * ((p.1 (Fin.last n)).encard : ℝ≥0∞) *
            (∏ i : Fin n, mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * test p.1) /
        ENNReal.ofReal (cycleUnitT L βs n)
    let prefixOK {n : ℕ} (p : Fin (n + 1) → Set Site) (j : ℕ) :=
      ∀ i, 0 < i.val → i.val ≤ j → D (p i) ≤ 1 + Real.exp (-h) / 4
    let sprinklingLaw := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
    let occurs (B : Shape) (ω : Bond → Bool) := ∃ x ∈ B.1, cluster ω x = (B.1 : Set Site)
    let hit (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
      let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B.1 ≤ 1 + Real.exp (-h) / 4
      let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
        p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
      ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ Relation.ReflTransGen edge B E
    let part (allGood : Bool) (A C : Shape) (u v : Site) :=
      let good := sprinklingLaw {p | hit A C u v p}
      if allGood then good else twoPointOff L β (A.1 ∪ C.1) u v - good
    let J (A : Shape) (u : Site) := ENNReal.ofReal (attachWeight L A.1 u)
    let db := (β : ℝ≥0∞) - (βs : ℝ≥0∞)
    let upper (allGood : Bool) (A C : Shape) (u v : Site) := ∑' n : ℕ, ∑' B : Fin (n + 1) → Shape,
      let last := B (Fin.last n)
      let H := Finset.univ.biUnion (fun i => (B i).1)
      let admissible (i : Fin (n + 1)) := D (B i).1 ≤ 1 + Real.exp (-h) / 4
      let pathWeight := db ^ n * ∏ i : Fin n, mergeRate L (B i.castSucc).1 (B i.succ).1
      let joint := percolationMeasure L βs {ω | occurs A ω ∧ ∀ i, occurs (B i) ω}
      let endpoint := percolationMeasure L β {ω | ∃ x ∈ C.1, clusterOff H ω x = (C.1 : Set Site)}
      let W := mergeRate L last.1 C.1
      if Function.Injective B ∧ Disjoint H (A.1 ∪ C.1) ∧ u ∈ (B 0).1 ∧
          (∀ i : Fin n, admissible i.castSucc) then
        J A u * pathWeight * joint * endpoint * J C v *
        (if allGood then
          if admissible (Fin.last n) ∧ v ∈ last.1 then
            ENNReal.ofReal (1 - Real.exp (-(db * W).toReal)) / (db * W) else 0
         else if ¬admissible (Fin.last n) then futureJoinProb L βs β last.1 v else 0)
      else 0
    let total (allGood : Bool) := ∑' A : Shape, ∑' C : Shape, ENNReal.ofReal (w βs A * w β C) *
      (∑' z : Site, ∑' u : Site, ∑' v : Site, J A u * J (shift C z) v * part allGood A (shift C z) u v) /
      ENNReal.ofReal (chiReal L β * A.1.card * C.1.card)
    let ϑ := Real.exp (-h)
    let Gs := flowG L βs
    let y := chiReal L βs
    let Gbar := (1 - ϑ) / (db.toReal * y)
    let r := ENNReal.ofReal (db.toReal * Gs * y)
    let F := finLift fun A => (seedSpatialMoment L βs β 0 A).toReal
    let U (A : Set Site) := (F A - ϑ) / (1 - ϑ)
    (∀ (ok : Bool) (A C : Shape) (u v : Site),
      percolationMeasure L βs {ω | occurs A ω} * percolationMeasure L β {ω | occurs C ω} *
        J A u * J C v * part ok A C u v ≤ upper ok A C u v) ∧
    total true ≤ ENNReal.ofReal (Gs * Gbar * ϑ) * ∑' m : ℕ, r ^ m *
      mass (m+1) (fun p => if prefixOK p (m+1) then ENNReal.ofReal (U (p (Fin.last (m+1)))) else 0) ∧
    total false ≤ ENNReal.ofReal Gs * ∑' m : ℕ, r ^ m * mass (m+1) (fun p =>
      let last := p (Fin.last (m+1))
      if prefixOK p m ∧ 1 + ϑ / 4 < D last then ENNReal.ofReal (F last) else 0) := by
  exact mixed_contact_path_series_domination_of_inputs
    (fun L hL _ _ hst hβt A hA => future_volume_exterior_formula hL hst hβt A hA)
    (fun κ hκ => future_volume_transport κ hκ) δ M c₀ K K' hc₀ hc₀₁

end Z6
