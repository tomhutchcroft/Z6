module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.ClockTerminalCoefficientCycleTransferAux
import Z6.Proofs.ClockFilteredExteriorVolumeAndDisplacement
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ClockStoppedScaleConsequencesAlt

/-! Apply the decorated law on the real diagonal and the analytic transfer on the common disk, then
sum with the given polynomial prefactors. -/

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Pointwise
open Z6.TreeWitnesses (Site)

namespace Z6

private theorem v3_replace_mass {x y y' c : ℝ≥0∞}
    (h : x < ⊤ ∧ y < ⊤ ∧ x = c * y) (e : y = y') :
    x < ⊤ ∧ y' < ⊤ ∧ x = c * y' := e ▸ h

private theorem v3_compare_if {P Q : Prop} {f g : ℝ≥0∞} {d : Decidable P} {e : Decidable Q}
    (h : P = Q) (he : P → f = g) : @ite _ P d f 0 = @ite _ Q e g 0 := by
  subst Q
  by_cases hp : P <;> simp [hp, he]

set_option linter.unusedVariables false in
theorem clock_terminal_coefficient_cycle_transfer_of_inputs_v3
    (h_clock_segment_cut_even_rank_decomposition : ∀ (q : ℕ) (hq : IsClockCutOrder q),
    ∃ Cq : ℕ, ∀ (n : ℝ), 1 ≤ n → ∀ (i j d k : ℕ), i + j ≤ 2 → d ≤ j →
      1 ≤ k → k ≤ i + d + 1 →
      ∃ terms : Finset ((Fin k → Fin (q + 2)) × Finset (Fin k)), terms.card ≤ Cq ∧
        (∀ a ∈ terms,
          let order := fun l => (a.1 l).val
          let rank := 2 + d + ∑ l, order l
          (∀ l ∉ a.2, order l ≤ q) ∧
          (a.2.Nonempty →
            (∀ l ∈ a.2, order l = q ∨ order l = q + 1) ∧
            (a.2.filter fun l => order l = q + 1).card ≤ 1 ∧
            Even rank ∧ q + 2 ≤ rank ∧ rank ≤ 3 * q + 6 ∧ rank + 2 ≤ clockMaxRank q) ∧
          (a.2 = ∅ → d + ∑ l, order l ≤ 3 * q + 5)) ∧
        ∀ (N gap gap' : Fin k → ℕ), (∀ l, gap l ≤ q) → (∀ l, gap' l ≤ q + 1) →
        (let coeff (l : Fin k) (o : ℕ) := (n ^ o)⁻¹ * (N l).choose o
         let remainder (l : Fin k) (o h : ℕ) (z : ℝ) :=
           (n ^ o)⁻¹ * ∑ E ∈ (Finset.range (N l)).powersetCard o,
             clockTest n z (((Finset.range (N l)).filter fun e =>
               e ∉ E ∧ (E.filter fun e' => e' < e).card = h).card)
         let poly (a : (Fin k → Fin (q + 2)) × Finset (Fin k)) (z : ℝ) :=
           (1 - z / n) ^ d * ∏ l, (-z) ^ (a.1 l).val
         (∀ z : ℝ,
           (1 - z / n) ^ d * ∏ l, clockTest n z (N l) =
             ∑ a ∈ terms, poly a z * ∏ l,
               if l ∈ a.2 then
                 remainder l (a.1 l).val (if (a.1 l).val = q then gap l else gap' l) z
               else coeff l (a.1 l).val) ∧
         ∀ a ∈ terms, a.2 = ∅ → ∀ m ≥ 3 * q + 10, clockFilter m (poly a) = 0))
    (h_decorated_cycle_clock_law : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        EntryStrictVariance Ce L →
        EntryPositiveLosses L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
          ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
            (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
            (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
            let n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let alternating := exposureIe L β g root a
            let density (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let clockProduct (z : Fin d → ℝ) (v : Fin d → ℕ) :=
              ∏ i, clockTest n (z i) (v i)
            let claim (insert : LabelledTest g a → LabelledTest g a)
                (m : Measure (EuclideanSpace ℝ (Fin 6)))
                (density' : EuclideanSpace ℝ (Fin 6) → ℝ) :=
              ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
                let h (v : Fin d → ℕ) := ENNReal.ofReal (clockProduct z v)
                let model (w : EuclideanSpace ℝ (Fin 6)) :=
                  density' w * ∏ i, clockRadialKernel (z i) (profilePsi w)
                Integrable model m ∧
                |genuine (insert (readTest (fun _ _ => 1) h)) - (∫ w, model w ∂m)| ≤
                  C * flowLambda L β ^ c ∧
                ∀ b : (Fin g.m → Site × Site) →
                    ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
                  (∀ ℓ v, b ℓ v ≤ 1) →
                  let F := insert (readTest b h)
                  |genuine F - alternating F| ≤ C * flowLambda L β ^ c
            let one : LabelledTest g a := fun _ _ _ _ => 1
            let massG := exposureSum L β g root
              (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
              (fun ω _ _ => ω none) a one
            let massA := exposureSum L β g root
              (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
                ∀ i, g.odd i = true →
                  (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
              (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
                else ω (some i)) a one
            massG < ⊤ ∧ massA < ⊤ ∧
            claim id omegaMeasure density ∧
            (∀ (l : Fin g.n), g.odd l = false → 0 < a l →
              ∀ cap : Finset Site → (Fin (a l) → Site) → ℝ≥0,
                (∀ A v, cap A v ≤ 1) →
                (∀ A v t, cap (t +ᵥ A) (fun j => t + v j) = cap A v) →
                (∀ A B v, A ⊆ B → (∀ j, v j ∈ A) → cap A v ≤ cap B v) →
              let insertCap (F : LabelledTest g a) : LabelledTest g a := fun η A ℓ v =>
                (cap (A l) (v l) : ℝ≥0∞) * F η A ℓ v
              let diagonal (w : EuclideanSpace ℝ (Fin 6)) :=
                let θ : UnitAddTorus (Fin 6) :=
                  fun i => ((w i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
                let u := normalizedMark L β θ
                let f := finLift fun A : Finset Site =>
                  (∑ v : Fin (a l) → A, (cap A (fun j => (v j).val) : ℝ)) /
                    zetaReal L β ^ (a l)
                (clusterInner L β u (fun A => (f A : ℂ) * u A)).re
              let domDensity (w : EuclideanSpace ℝ (Fin 6)) :=
                profilePsi w ^ (2 * k) * diagonal w *
                  ∏ i ∈ Finset.univ.erase l, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
              let Ω := flowLambda L β ^ (-(1 / 1000000 : ℝ))
              claim insertCap (omegaMeasure.restrict {w | ‖w‖ ≤ Ω}) domDensity))
    (h_clock_switching_and_geometric_cuts :
    (∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (allowed : Set Bond) (hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
    (x y : Site),
    open Classical in
    let R := Finset.univ.map r
    let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
    let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
      Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
      x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
      ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
    let orderedCut (ω : Bond → Bool) :=
      y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
        StrictMono (fun i => p.edges.idxOf (r i).val)
    let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
    (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
      chain ω A →
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
    (∀ ω : Bond → Bool, orderedCut ω →
      (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
    (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (entryJ L ^ j) *
        (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
          then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ j) *
        (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β))) ∧
    (∀ (n z : ℝ), 0 < n → z ∈ Set.Icc 0 n → ∀ (N q h : ℕ), 1 ≤ q → h ≤ q →
      let R (q h : ℕ) :=
        (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
          clockTest n z (((Finset.range N).filter fun i =>
            i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
      clockTest n z N =
        (∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
          (-z) ^ q * R q h ∧
      (∀ g ≤ q, R q h = R q g) ∧
      ∀ h' ≤ q + 1, R q h = (n ^ q)⁻¹ * (N.choose q : ℝ) - z * R (q + 1) h'))
    (h_clock_analytic_error_transfer :
    let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
    (∀ (E : ℂ → ℂ) (M ε : ℝ), AnalyticOnNhd ℂ E D →
      (∀ z ∈ D, ‖E z‖ ≤ M) →
      (∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖E (x : ℂ)‖ ≤ ε) →
      ∀ (m : ℕ), 1 ≤ m →
      ‖clockFilter m E‖ ≤ 8 ^ m * Real.sqrt (M * ε) ∧
      ‖clockFilter m (deriv E)‖ ≤ 32 * ((m : ℝ) + 1) * 8 ^ m * Real.sqrt (M * ε)) ∧
    (∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ q : ℕ, IsClockCutOrder q → ∀ Ce : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop : ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (Klook Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) (ℓ₀ : ℝ), 0 ≤ ℓ₀ →
      ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        1 ≤ clockScale L β →
      ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
        ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
        ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
          (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
          (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
          let n := clockScale L β
          let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
            pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
          let asComplex := fun (law : LabelledTest g a → ℝ) (insert : LabelledTest g a → LabelledTest g a)
            (F : (Fin g.n → Bond → Bool) → (Fin g.m → Site × Site) →
              ((i : Fin g.n) → Fin (a i) → Site) → ℂ) =>
              let part (p : ℂ → ℝ) := law (insert (fun η _ ℓ v => ENNReal.ofReal (p (F η ℓ v))))
              ((part Complex.re - part (fun u => -u.re) : ℝ) : ℂ) +
                Complex.I * ((part Complex.im - part (fun u => -u.im) : ℝ) : ℂ)
          let genuine := exposureG L β g root a
          let alternating := exposureIe L β g root a
          let density (w : EuclideanSpace ℝ (Fin 6)) :=
            profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
          let bounded (E : ℂ → ℂ) :=
            AnalyticOnNhd ℂ E D ∧ ∀ z ∈ D, ‖E z‖ ≤ C
          let claim (insert : LabelledTest g a → LabelledTest g a)
              (m : Measure (EuclideanSpace ℝ (Fin 6)))
              (density' : EuclideanSpace ℝ (Fin 6) → ℝ) :=
            ∀ (vary : Fin d → Bool) (fixed : Fin d → ℝ),
              (∀ i, fixed i ∈ Set.Icc 0 (1 / 2)) →
              let atZ (z : ℂ) (i : Fin d) : ℂ := if vary i then z else (fixed i : ℂ)
              let F (z : ℂ) (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) :=
                ∏ i, clockTest n (atZ z i) (N η ℓ i)
              let model (z : ℂ) (w : EuclideanSpace ℝ (Fin 6)) :=
                (density' w : ℂ) * ∏ i, clockRadialKernel (atZ z i) (profilePsi w)
              (∀ z ∈ D, Integrable (model z) m) ∧
              bounded (fun z => asComplex genuine insert (fun η ℓ _ => F z η ℓ) -
                (∫ w, model z w ∂m)) ∧
              ∀ b : (Fin g.m → Site × Site) →
                  ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0,
                (∀ ℓ v, b ℓ v ≤ 1) →
                let Fb (z : ℂ) := fun η ℓ v => (b ℓ v : ℂ) * F z η ℓ
                bounded (fun z => asComplex genuine insert (Fb z) -
                  asComplex alternating insert (Fb z))
          let one : LabelledTest g a := fun _ _ _ _ => 1
          let massG := exposureSum L β g root
            (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none) a one
          let massA := exposureSum L β g root
            (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
              ∀ i, g.odd i = true →
                (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
            (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) a one
          massG < ⊤ ∧ massA < ⊤ ∧
          claim id omegaMeasure density ∧
          (∀ (l : Fin g.n), g.odd l = false → 0 < a l →
            ∀ cap : Finset Site → (Fin (a l) → Site) → ℝ≥0,
              (∀ A v, cap A v ≤ 1) →
              (∀ A v t, cap (t +ᵥ A) (fun j => t + v j) = cap A v) →
              (∀ A B v, A ⊆ B → (∀ j, v j ∈ A) → cap A v ≤ cap B v) →
            let insertCap (F : LabelledTest g a) : LabelledTest g a := fun η A ℓ v =>
              (cap (A l) (v l) : ℝ≥0∞) * F η A ℓ v
            let diagonal (w : EuclideanSpace ℝ (Fin 6)) :=
              let θ : UnitAddTorus (Fin 6) :=
                fun i => ((w i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
              let u := normalizedMark L β θ
              let f := finLift fun A : Finset Site =>
                (∑ v : Fin (a l) → A, (cap A (fun j => (v j).val) : ℝ)) /
                  zetaReal L β ^ (a l)
              (clusterInner L β u (fun A => (f A : ℂ) * u A)).re
            let domDensity (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * diagonal w *
                ∏ i ∈ Finset.univ.erase l, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let Ω := flowLambda L β ^ (-(1 / 1000000 : ℝ))
            claim insertCap (omegaMeasure.restrict {w | ‖w‖ ≤ Ω}) domDensity)) ∧
      (∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let h (z : ℂ) (b : ℝ) := (weight b : ℂ) * (clockHTransform L b.toNNReal z - clockHProfile z)
        let m (z : ℂ) (b : ℝ) := (weight b : ℂ) * (clockMCirc L b.toNNReal z - clockMCircProfile z)
        let JH (z : ℂ) := ∫ b in (βs : ℝ)..(βt : ℝ), h z b
        let JM (z : ℂ) := ∫ b in (βs : ℝ)..(βt : ℝ), m z b
        let K₁ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, ((1 - r : ℝ) : ℂ) * clockRadialKernel z r
        let K₂ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (r : ℂ) * clockRadialKernel z r
        let EH (z : ℂ) := JH z - K₁ z * JH 0
        let EM (z : ℂ) := JM z - K₂ z * JM 0
        IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) →
        (∫ b in (βs : ℝ)..(βt : ℝ), weight b) ≤ ℓ₀ →
        (∀ z ∈ insert (0 : ℂ) D, IntervalIntegrable (h z) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (m z) volume (βs : ℝ) (βt : ℝ)) ∧
        AnalyticOnNhd ℂ EH D ∧ AnalyticOnNhd ℂ EM D ∧
        ∀ z ∈ D, ‖EH z‖ ≤ C * ℓ₀ ∧ ‖EM z‖ ≤ C * ℓ₀)))
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (B : ℝ) (hB : 0 ≤ B)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    (∀ (first cuts : ℕ), q ≤ cuts → cuts ≤ q + 1 →
      ∃ p : ℕ, (p = first + 3 ∨ p = first + 4) ∧ Odd p ∧
        first + 3 ≤ p ∧ p + 3 ≤ first + cuts) ∧
    (∀ (p p' last first' : ℕ), p + 3 ≤ last → last ≤ first' → first' + 3 ≤ p' →
      p + 6 ≤ p') ∧
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ t : ℕ, t ≤ 8 * (q + 2) ^ 3 →
        ∀ k : Fin t → ℕ, (∀ j, q + 2 ≤ 2 * k j ∧ 2 * k j ≤ 3 * q + 6) →
        let g (j : Fin t) := ContactGraph.cycle (k j)
        ∀ (root : (j : Fin t) → Fin (g j).n), (∀ j, (root j).val = 0) →
        ∀ (a : (j : Fin t) → Fin (g j).n → ℕ) (ha : ∀ j l, a j l ≤ 2),
          (∀ j, a j (root j) = 2) → (∀ j, (∑ l, a j l) ≤ 4) →
        ∀ (d : Fin t → ℕ) (pos : (j : Fin t) → Fin (d j) ↪ Fin (g j).n),
          (∀ j, 1 ≤ d j ∧ d j ≤ 3) →
          (∀ j i, (g j).odd (pos j i) = true ∧ a j (pos j i) = 0) →
          (∀ j i e l, (g j).ends e = (pos j i, l) ∨ (g j).ends e = (l, pos j i) → a j l = 0) →
          (∀ j i l, i ≠ l → pos j l ≠ finRotate (2 * k j) (finRotate (2 * k j) (pos j i))) →
        let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
        ∀ P : Fin t → Polynomial ℂ, (∀ j z, z ∈ D → ‖(P j).eval z‖ ≤ B) →
        let n := clockScale L β
        let N (j : Fin t) (η : Fin (g j).n → Bond → Bool)
            (ℓ : Fin (g j).m → Site × Site) (i : Fin (d j)) :=
          pivotalDist (η (pos j i)) (ℓ ((finRotate (2 * k j)).symm (pos j i))).2 (ℓ (pos j i)).1
        let F (j : Fin t) (z : ℂ) (η : Fin (g j).n → Bond → Bool)
            (ℓ : Fin (g j).m → Site × Site) :=
          ∏ i, clockTest n z (N j η ℓ i)
        let closedMass (j : Fin t) (test : LabelledTest (g j) (a j)) :=
          exposureSum L β (g j) (root j)
            (fun cfg A => (∀ l, (A l : Set Site) ∈ clusters (cfg none)) ∧ Function.Injective A)
            (fun cfg _ _ => cfg none) (a j) test
        let openMass (j : Fin t) (test : LabelledTest (g j) (a j)) :=
          open Classical in
          let interior := {e : Fin (g j).m // 0 < e.val ∧ e.val + 1 < (g j).m}
          ∫⁻ cfg, ∑' A : Fin (g j).n → Finset Site,
            if (0 : Site) ∈ A (root j) ∧ Function.Injective A then
              ∑' ℓ : Fin (g j).m → Site × Site,
                ∑' v : (i : Fin (g j).n) → Fin (a j i) → Site,
                  ∑' R : interior ↪ Bond,
                    let closed (e : Bond) := if e ∈ Set.range R then false else cfg e
                    if (∀ l, (A l : Set Site) ∈ clusters closed) ∧
                        (∀ e : interior, cfg (R e) = true ∧ bondRate L (R e) = entryJ L ∧
                          (R e).val = s((ℓ e.val).1, (ℓ e.val).2)) ∧
                        (∀ e, (ℓ e).1 ∈ A ((g j).ends e).1 ∧ (ℓ e).2 ∈ A ((g j).ends e).2) ∧
                        (∀ l s, v l s ∈ A l) then
                      (∏ e : Fin (g j).m, if 0 < e.val ∧ e.val + 1 < (g j).m then 1 else
                        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
                        test (fun _ => closed) A ℓ v / ((A (root j)).card : ℝ≥0∞)
                    else 0
            else 0 ∂percolationMeasure L β
        let genuine (j : Fin t) (z : ℂ) :=
          let part (p : ℂ → ℝ) :=
            exposureG L β (g j) (root j) (a j) (fun η _ ℓ _ => ENNReal.ofReal (p (F j z η ℓ)))
          Complex.mk (part Complex.re - part (fun u => -u.re))
            (part Complex.im - part (fun u => -u.im))
        let density (j : Fin t) (z : ℂ) (w : EuclideanSpace ℝ (Fin 6)) :=
          let r := profilePsi w
          let W := ∏ l, clockMarkWeight ⟨a j l, Nat.lt_succ_of_le (ha j l)⟩ r
          ((r ^ (2 * k j) * W : ℝ) : ℂ) * clockRadialKernel z r ^ d j
        let E (j : Fin t) (z : ℂ) := genuine j z - ∫ w, density j z w ∂omegaMeasure
        let error (z : ℂ) := ∑ j, (P j).eval z * E j z
        1 ≤ n ∧
        (∀ j, closedMass j (fun _ _ _ _ => 1) < ⊤) ∧
        (∀ j (z : ℝ), z ∈ Set.Icc 0 (1 / 2) →
          let test : LabelledTest (g j) (a j) := fun η _ ℓ _ =>
            ENNReal.ofReal (F j (z : ℂ) η ℓ).re
          closedMass j test < ⊤ ∧ openMass j test < ⊤ ∧
          closedMass j test =
            ENNReal.ofReal (switchingFactor L β ^ (2 * k j - 2)) * openMass j test) ∧
        (∀ j z, z ∈ D → Integrable (density j z) omegaMeasure) ∧
        (∀ j, AnalyticOnNhd ℂ (E j) D ∧ (∀ z ∈ D, ‖E j z‖ ≤ C) ∧
          ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
            Integrable (density j (z : ℂ)) omegaMeasure ∧
            ‖E j (z : ℂ)‖ ≤ C * flowLambda L β ^ c) ∧
        AnalyticOnNhd ℂ error D ∧ (∀ z ∈ D, ‖error z‖ ≤ C) ∧
        (∀ z ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖error (z : ℂ)‖ ≤ C * flowLambda L β ^ c) ∧
        ∀ m ≥ 3 * q + 10,
          ‖clockFilter m error‖ ≤ C * 8 ^ m * flowLambda L β ^ (c / 2) := by
  -- The catalogue already gives the rank and separation hypotheses of the cycle law.
  
  clear h_clock_segment_cut_even_rank_decomposition h_clock_switching_and_geometric_cuts
  obtain ⟨c, hc, τ₁, hτ₁, law⟩ := h_decorated_cycle_clock_law Cb CopAbs δ M_B c₀ K K'
    hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₂, hτ₂, hana⟩ := h_clock_analytic_error_transfer.2 δ M_B c₀ K K' hδ hc₀ hc₀₁
    Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth q hq Ce
  refine ⟨c, hc, min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro τe hτ hτm Klook contact moment tail Re ae radius threshold cut CI Cweak Cop Cprofile
    Cmark Cform Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv
  have hτ' : τe ≤ τ₁ := hτm.trans (min_le_left _ _)
  have hτ'₂ : τe ≤ τ₂ := hτm.trans (min_le_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro first cuts hcuts _
    have := hq.2.2
    by_cases h : Odd (first + 3)
    · exact ⟨first + 3, Or.inl rfl, h, le_rfl, by omega⟩
    · rw [Nat.odd_iff] at h
      exact ⟨first + 4, Or.inr rfl, Nat.odd_iff.mpr (by omega), by omega, by omega⟩
  · intros; omega
  intro order horder
  obtain ⟨C₁,h₁,L₁,H₁⟩ := law τe hτ hτ' Klook contact moment tail Re ae radius threshold
    cut CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv order horder
  obtain ⟨C₂,h₂,L₂,H₂⟩ := hana τe hτ hτ'₂ contact moment tail Re ae radius threshold
    cut CI Cweak Cop Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv Klook Cprofile Cmark Cform 0 le_rfl order horder
  obtain ⟨_,_,_,_,scale⟩ := clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨A,hA,L₃,H₃⟩ := scale 1
  let C := C₁ + C₂
  have hC : 0 < C := add_pos h₁ h₂
  let U := C + ((8 * (q+2)^3 : ℕ) : ℝ) * B * C
  have hCU : C ≤ U := le_add_of_nonneg_right (by positivity)
  have hU := hC.trans_le hCU
  refine ⟨U, hU, max (max L₁ L₂) (max L₃ (max 1 ⌈c₀⁻¹ * (A+1)⌉₊)), ?_⟩
  intro L hL T he hs hv hp β hb ht ht'
  have hL' : 1 ≤ L := by omega
  have hb' : 0 < β := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (Auxiliary269.lambda_le_of_stopped hL' he.1 hb ht ht').1)
  obtain ⟨_,_,_,_,hl,hn₀,hr,_,_,_,_,hi⟩ := H₃ L (by omega) T he.1 hs β hb ht ht'
  have hn := (Auxiliary698.scales hL' hA (by omega) he.1 hb ht ht' hl hn₀ hr hi).2
  have realLaw := H₁ L (by omega) T he hs hv hp β hb ht ht'
  have diskLaw := (H₂ L (by omega) T he hs hv hp).1 β hb ht ht' hn
  intro t hcount k hk g root hroot
  have hmin (j) : 2700 ≤ 2 * k j := by have := (hk j).1; have := hq.2.1; omega
  let nz (j : Fin t) : NeZero (k j) := ⟨by have := hmin j; omega⟩
  let r (j : Fin t) : Fin (g j).n := ⟨0, Nat.mul_pos two_pos (NeZero.pos (k j))⟩
  have hrr : root = r := funext fun j => Fin.ext (hroot j)
  subst root
  intro a ha har ha' d pos hd hodd hneigh hsep D P hP n N F closedMass openMass genuine
    density E error
  have hmarks (j : Fin t) : 2 ≤ ∑ i, a j i :=
    (har j).symm.le.trans (Finset.single_le_sum (f := a j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _))
  have hreal (j : Fin t) := realLaw (k j) (hmin j) (hk j).2 (a j) (ha j) (hmarks j)
    (ha' j) (d j) (pos j) (hd j).2 (hodd j) (hneigh j) (hsep j)
  have hmass (j : Fin t) : closedMass j (fun _ _ _ _ => 1) < ⊤ := (hreal j).1
  refine ⟨hn, hmass, ?_, ?_⟩
  · intro j z hz test
    have hm : ∀ A ℓ v, Measurable fun ω => test (fun _ => ω) A ℓ v := by
      intro _ ℓ _
      exact Auxiliary722.clock_meas
        (fun i => (ℓ ((finRotate (2 * k j)).symm (pos j i))).2)
        (fun i => (ℓ (pos j i)).1) n (z : ℂ)
    have hle : ∀ η A ℓ v, test η A ℓ v ≤ 1 := by
      intro η _ ℓ _
      change ENNReal.ofReal (∏ i, clockTest n (z : ℂ) (N j η ℓ i)).re ≤ 1
      rw [Auxiliary722.clock_cast, Complex.ofReal_re]
      exact ENNReal.ofReal_le_one.mpr (Auxiliary722.clock_range hn hz _).2
    have sw := Auxiliary722.switch (k := k j) hL' hb' (r j) (a j) test hm hle (hmass j)
    refine v3_replace_mass sw ?_
    refine lintegral_congr fun ω => tsum_congr fun A => ?_
    refine v3_compare_if rfl fun _ => ?_
    refine tsum_congr fun ℓ => tsum_congr fun v => tsum_congr fun R => ?_
    refine v3_compare_if rfl fun _ => rfl
  let ρ (j : Fin t) (w : EuclideanSpace ℝ (Fin 6)) :=
    profilePsi w ^ (2 * k j) *
      ∏ i, clockMarkWeight ⟨a j i, Nat.lt_succ_of_le (ha j i)⟩ (profilePsi w)
  have realEstimate (j : Fin t) (z : ℝ) (hz : z ∈ Set.Icc 0 (1/2)) :
      Integrable (density j (z : ℂ)) omegaMeasure ∧
      ‖E j (z : ℂ)‖ ≤ C₁ * flowLambda L β ^ c := by
    have h := (hreal j).2.2.1 (fun _ => z) (fun _ => hz)
    exact Auxiliary722.diagonal_real (L := L) (β := β) (g := g j) (r j) (a j) hn hz
      (N j) (ρ j) _ h.1 h.2.1
  have diskEstimate (j : Fin t) :
      (∀ z ∈ D, Integrable (density j z) omegaMeasure) ∧
      AnalyticOnNhd ℂ (E j) D ∧ ∀ z ∈ D, ‖E j z‖ ≤ C₂ := by
    have h := (diskLaw (k j) (hmin j) (hk j).2 (a j) (ha j) (hmarks j)
      (ha' j) (d j) (pos j) (hd j).2 (hodd j) (hneigh j) (hsep j)).2.2.1
      (fun _ => true) (fun _ => 0) (fun _ => ⟨le_rfl, by norm_num⟩)
    let part (p : ℂ → ℝ) (z : ℂ) :=
      exposureG L β (g j) (r j) (a j) (fun η _ ℓ _ => ENNReal.ofReal (p (F j z η ℓ)))
    exact Auxiliary722.diagonal_disk (d := d j) (C := C₂) (D := D) (ρ j)
      (fun z => part Complex.re z - part (fun u => -u.re) z)
      (fun z => part Complex.im z - part (fun u => -u.im) z) h.1 h.2.1
  have diskBound (j z) (hz : z ∈ D) : ‖E j z‖ ≤ C :=
    ((diskEstimate j).2.2 z hz).trans (le_add_of_nonneg_left h₁.le)
  have realBound (j z) (hz : z ∈ Set.Icc (0:ℝ) (1/2)) :
      ‖E j (z : ℂ)‖ ≤ C * flowLambda L β ^ c :=
    (realEstimate j z hz).2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂.le) (by positivity))
  refine ⟨fun j => (diskEstimate j).1, fun j => ⟨(diskEstimate j).2.1,
    fun z hz => (diskBound j z hz).trans hCU, fun z hz => ⟨(realEstimate j z hz).1,
      (realBound j z hz).trans (mul_le_mul_of_nonneg_right hCU (by positivity))⟩⟩, ?_⟩
  exact Auxiliary722.weighted (c := c) hB hC hU hl hcount (le_add_of_nonneg_left hC.le) P E hP
    (fun j => (diskEstimate j).2.1) diskBound realBound
    (fun h b s m hm => (h_clock_analytic_error_transfer.1 error U _ h b s m hm).1)

end Z6
