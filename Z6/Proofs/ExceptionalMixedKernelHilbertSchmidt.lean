module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Evolution.FutureSeedPairMassErrorAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MixedContactMassIncrementAux
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux

/-! # Hilbert–Schmidt bound for the exceptional mixed kernel -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Set
open Auxiliary77 (Site Shape shift)
open Auxiliary154

set_option linter.unusedVariables false in
theorem exceptional_mixed_kernel_hilbert_schmidt_of_inputs
    (h_mixed_window_earlier_rate_exception :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let h := flowTime L β - flowTime L βs
          let d := flowLambda L β
          h ≤ Real.log (1 / d) / 2 →
          let Gs := flowG L βs
          let D := attachRate L βs 1
          let f A := max (D A - 3 / 2) 0
          let Y (b : ℝ) := volumeBiasedReal L b.toNNReal (finLift f)
          Y βs ≤ C * (eta1 L βs).toReal ∧
          (∀ b ∈ Set.Icc βs β,
            let v := finLift (fun A => (attachRate L b 1 A - 1) * f A)
            Integrable (fun q => v q.1) (rootedLaw L b) ∧
            DifferentiableWithinAt ℝ Y (Set.Ici 0) b ∧
            timeDeriv L Y b ≤ volumeBiasedReal L b v ∧
            volumeBiasedReal L b v ≤ Real.sqrt ((eta1 L b).toReal * Y b / Gs)) ∧
          volumeBiased L β (finLift fun A => if 2 < D A then 1 else 0) ≤
            ENNReal.ofReal (C * (1 + h) ^ 2 * d / flowG L β))
    (h_mixed_contact_translation_kernel_bound :
      ∀ (L : ℕ) (hL : 1 ≤ L) (βs β : ℝ≥0)
          (hst : βs < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
          open Classical in
          let Site := Fin 6 → ℤ
          let Shape := {A : Finset Site // A.Nonempty}
          let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
          let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
            mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
          let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
            ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
          let rate (b : ℝ≥0) (A : Shape) := (attachMoment L b A.1 1).toReal / (chiReal L b * A.1.card)
          ∀ k : UnitAddTorus (Fin 6), (∀ A C : Shape, Summable (term β k A C) ∧
            ‖mixed β k A C‖ ≤ (mixed β 0 A C).re ∧
            (mixed β 0 A C).re ≤ min (rate β A) (rate β C)) ∧
          ∀ f ∈ clusterHilbert L β k, ∀ A : Shape,
            let row (C : Finset Site) := if h : C.Nonempty then mixed β k A ⟨C,h⟩ * f C else 0
            Integrable (fun q => finLift row q.1) (rootedLaw L β) ∧
            volumeBiasedComplex L β (fun _ C => finLift row C) =
              (flowG L β ^ 2 : ℂ) * markedBlock L β (fun _ _ _ _ => 1) f (A.1 : Set Site))
    (h_mixed_contact_path_series_domination :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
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
            if prefixOK p m ∧ 1 + ϑ / 4 < D last then ENNReal.ofReal (F last) else 0))
    (h_mixed_window_future_volume_estimates :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let h := flowTime L β - flowTime L βs
          let d := flowLambda L β
          h ≤ Real.log (1 / d) / 2 →
          let ϑ := Real.exp (-h)
          let q := 1 + ϑ / 4
          let G := flowG L β
          let D := attachRate L βs 1
          let F A := (seedSpatialMoment L βs β 0 A).toReal
          let U A := (F A - ϑ) / (1 - ϑ)
          let E (f : Finset (Fin 6 → ℤ) → ℝ) := volumeBiased L βs (finLift fun A => ENNReal.ofReal (f A))
          E (fun A => D A * |U A - 1|) ≤ ENNReal.ofReal (C * (1 + h) * Real.sqrt d) ∧
          E (fun A => if q < D A then D A * F A else 0) ≤
            ENNReal.ofReal (C * (d / ϑ ^ 2 + h * d / (ϑ * Real.sqrt G))) ∧
          E (fun A => if q < D A then D A + D A ^ 2 else 0) ≤ ENNReal.ofReal (C * d / ϑ ^ 2))
    (h_future_volume_transport :
      ∀ (κ : ℝ) (hκ : κ < 1),
        ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
          let Site := Fin 6 → ℤ
          let seedLaw := fun (b c : ℝ≥0) =>
            (percolationMeasure L c).prod (percolationMeasure L (c - b))
          let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
            ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
          let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
          let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
            susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
              ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
          let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
            (chiReal L b / (chiReal L c * A.card)) •
              ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
          let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
            (chiReal L b / (chiReal L c * A.card)) •
              ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
          let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
          (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
          (∀ f : Set Site → ℝ≥0∞, Measurable f →
            (∀ A : Finset Site, A.Nonempty →
              Ppos βs βt 0 A = 0 ∧
              (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
              ∀ g : Set Site → ℝ≥0∞, Measurable g →
                Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
            (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
              Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
            volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
          (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
            Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
            (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
              ∫ q, f q.1 ∂rootedLaw L βt) ∧
          (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
            MemLp (fun q => f q.1) p (rootedLaw L βt) →
            (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
              Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
                (seedLaw βs βt)) ∧
            eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
              Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)) ∧
          (∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
            let X := fourierMark θ
            let J := fun b : ℝ =>
              (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
                Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
            Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
            (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
              Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
                (seedLaw βs b)) ∧
            IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
            Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
              ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
          ((∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
            Dinf ≤ ENNReal.ofReal (C / flowG L βs) ∧
            (let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
            ∀ A : Finset Site, A.Nonempty →
              Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
                (seedLaw βs βt) ∧
              HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
                (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
              let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
              IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
              D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
            (let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
            let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
            IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
            eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
            eLpNorm e 2 (rootedLaw L βs) ≤
              ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))))
    (h_peeling_actual_contact_paths :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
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
              (1 + C * Real.sqrt d * ∑ j ∈ Finset.range (n - 1), (1 + Real.exp (-h) / 4) ^ j))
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
  classical
  obtain ⟨Ce, hCe, Le, hearlier⟩ := h_mixed_window_earlier_rate_exception δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Lp, hpaths⟩ := h_mixed_contact_path_series_domination δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Cf, hCf, Lf, hfuture⟩ := h_mixed_window_future_volume_estimates δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨N, hN, htransport⟩ := h_future_volume_transport (1 / 2) (by norm_num)
  obtain ⟨Cp, hCp, Ll, hpeel⟩ := h_peeling_actual_contact_paths δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨c, hc, _, _, Cw, hCw, _, _, Lw, hwindow⟩ :=
    h_stopped_scale_window (1 / 2) 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨ε₀, hε₀, hsmall⟩ := Auxiliary149.small_window_error Cw hCw
  clear h_mixed_window_earlier_rate_exception h_mixed_contact_path_series_domination
    h_mixed_window_future_volume_estimates h_future_volume_transport h_peeling_actual_contact_paths
    h_stopped_scale_window
  let ε := min (1 / 40 : ℝ) ε₀
  have hε : 0 < ε := lt_min (by norm_num) hε₀
  let C := 2000 * (1 + Ce + Cf + N ^ 2)
  refine ⟨C, by positivity, max (max Le Lp) (max (max Lf Ll) (max Lw (max 1 ⌈c₀⁻¹ / ε⌉₊))), ?_⟩
  intro L hL T H s t hst ht hentry hT h d hlength Site Shape shift term mixed anchor hanchor
    w ϑ G D U q law good plusContact plus hsSq bad lost cost
  simp only [max_le_iff] at hL
  obtain ⟨⟨hLe, hLp⟩, ⟨⟨hLf, hLl⟩, hLw, hL₁, hLε⟩⟩ := hL
  have hsub (b : ℝ≥0) (hbt : b ≤ t) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
  have hs := hsub s hst.le
  have hhalf : entryS0 L / 2 ≤ entryS0 L := by linarith only [Auxiliary269.one_le_entryS0 hL₁]
  obtain ⟨hd, hdε⟩ := small_coupling hL₁ H hε hLε ht hentry hT
  have hd40 : d ≤ 1 / 40 := hdε.trans (min_le_left _ _)
  have hh : 0 < h := sub_pos.mpr (clock_lt hL₁ hst ht (by linarith only [Auxiliary269.one_le_entryS0 hL₁, hentry]))
  have hϑ : 0 < ϑ := Real.exp_pos _
  have hϑ₁ : ϑ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hlength' : h ≤ 1 / 2 * Real.log (1 / d) := by linarith only [hlength]
  obtain ⟨_, hover, hhisto⟩ := hwindow L hLw T H
  obtain ⟨_, _, _, hcompare, s₀, hs₀t, hs₀half, hs₀time⟩ := hover t ht hentry hT
  have hshalf : entryS0 L / 2 ≤ flowTime L s := by
    have htime : flowTime L s₀ ≤ flowTime L s := by
      linarith only [hs₀time, hlength']
    exact hs₀half.trans htime
  have htime (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) :
      entryS0 L / 2 ≤ flowTime L b ∧ flowTime L b ≤ T :=
    ⟨hshalf.trans (clock_mono hsb (hsub b hbt)), (clock_mono hbt ht).trans hT⟩
  have hspos : 0 < (s : ℝ) := by
    linarith only [(hhisto s hs hshalf (htime s le_rfl hst.le).2).1]
  have hcompare' (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) :
      flowLambda L b ≤ 2 * d ∧ |flowG L b / G - 1| ≤ Cw * d * Real.log (1 / d) := by
    have hb : flowTime L t - flowTime L b ≤ (1 / 2) * Real.log (1 / d) :=
      (sub_le_sub_left (clock_mono hsb (hsub b hbt)) _).trans hlength'
    obtain ⟨hLambda, hG, _, _⟩ := hcompare b hbt hb
    exact ⟨hLambda, hG⟩
  have hη (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) :
      eta1 L b ≤ ENNReal.ofReal (2 * d) :=
    (eta_le H (hsub b hbt) (htime b hsb hbt).1 (htime b hsb hbt).2).trans
      (ENNReal.ofReal_le_ofReal (hcompare' b hsb hbt).1)
  have hηt : eta1 L t ≤ ENNReal.ofReal d := eta_le H ht (hhalf.trans hentry) hT
  have hκ (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) : |gRate L b| ≤ 1 / 2 := by
    have hcrit : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hsub b hbt
    have hdv := flowLambda_pos hL₁ (hspos.trans_le (NNReal.coe_le_coe.mpr hsb)) hcrit
    have hδ := H.1.2.1
    have hg := (H.1.2.2.2 b b.coe_nonneg hcrit (htime b hsb hbt).1 (htime b hsb hbt).2).1
    have hg' : |gRate L b / flowLambda L b| ≤ 4 := by
      rcases abs_le.mp hg with ⟨hl, hu⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_div, abs_of_pos hdv] at hg'
    have hgv := (div_le_iff₀ hdv).mp hg'
    linarith only [hgv, (hcompare' b hsb hbt).1, hd40]
  have hG : 0 < G := Auxiliary49.flowG_pos_of_mean_one ht (attach_mean hL₁ ht)
  have hG₁ : G ≤ 1 := Auxiliary103.flowG_le_one hL₁ ht hG (attach_mean hL₁ ht)
  let Gs := flowG L s
  have hGs : 0 < Gs := Auxiliary49.flowG_pos_of_mean_one hs (attach_mean hL₁ hs)
  have hsqrt : Real.sqrt d ≤ ϑ := by
    apply Real.le_exp_of_log_le
    rw [Real.log_sqrt hd.le, one_div, Real.log_inv] at *
    linarith only [hlength]
  obtain ⟨he, herr, _⟩ := hsmall d ϑ hd (hdε.trans (min_le_right _ _)) hsqrt
  have hGsRel := (hcompare' s le_rfl hst.le).2
  have hGlo : G / 2 ≤ Gs := by
    have hh' := (abs_le.mp hGsRel).1
    have hs' := (le_div_iff₀ hG).mp (show 1 / 2 ≤ Gs / G by linarith only [hh', herr, hϑ₁])
    simpa only [div_eq_mul_inv, one_mul, mul_comm G] using hs'
  let Δ : ℝ := (t : ℝ) - s
  let r : ℝ := Δ * Gs * chiReal L s
  have hΔ : 0 < Δ := sub_pos.mpr (show (s : ℝ) < t from hst)
  have hy : 0 < chiReal L s := chiReal_pos (by simpa using hs)
  have hx : 0 < chiReal L t := chiReal_pos (by simpa using ht)
  obtain ⟨b, hb, hΔG⟩ := Auxiliary149.clock_mean_value hL₁ hst (show 0 < s from hspos) ht
  have hGm := Auxiliary49.flowG_pos_of_mean_one (hsub b hb.2) (attach_mean hL₁ (hsub b hb.2))
  have hGmRel := (hcompare' b hb.1 hb.2).2
  have hr : r = (1 - ϑ) * (Gs / flowG L b) := by
    change _ = (1 - Real.exp (-(flowTime L t - flowTime L s))) * _
    rw [hΔG]
    dsimp only [r, Δ]
    field_simp [hGm.ne']
  obtain ⟨hr₀, _, hgap, hGprod, _⟩ :=
    Auxiliary149.window_prefactor hG hGs hGm hϑ hϑ₁ he herr hGsRel hGmRel hr
  have hGhi : Gs ≤ 2 * G := by
    have hb' := (abs_le.mp hGsRel).2
    have hg' := (div_le_iff₀ hG).mp (show Gs / G ≤ 2 by linarith only [hb', herr, hϑ₁])
    exact hg'
  clear hwindow
  let F (A : Finset Site) := (seedSpatialMoment L s t 0 A).toReal
  let Uf (A : Finset Site) := (F A - ϑ) / (1 - ϑ)
  have hUshift (A : Auxiliary77.Shape) (z : Auxiliary77.Site) : Uf (Auxiliary77.shift A z).1 = Uf A.1 := by
    dsimp only [Uf, F, Auxiliary77.shift]
    rw [Auxiliary60.moment_shift]
  have hw (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Shape) :
      ENNReal.ofReal (w b A) = Auxiliary77.rawWeight L b anchor A :=
    ENNReal.ofReal_toReal (Auxiliary77.rawWeight_ne_top hb anchor A)
  have hwprod (A B : Shape) : ENNReal.ofReal (w s A * w t B) =
      Auxiliary77.rawWeight L s anchor A * Auxiliary77.rawWeight L t anchor B := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, hw s hs, hw t ht]
  obtain ⟨_, _, hJ, _, hnorm⟩ := (htransport L hL₁ s t hst.le ht).2.2.2.2.2 hκ
  have hJbound := integral_variance hst.le hspos ht hd hη hJ
  have hUsq := transport_second_moment hs F hN.le hh hd hG hGs hGlo
    (hnorm.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJbound hN.le) (Real.sqrt_nonneg _))))
  have hUaverage : (∑' A : Shape, ENNReal.ofReal (w s A * (U A - 1) ^ 2)) ≤
      ENNReal.ofReal (8 * N ^ 2 * (1 + h) ^ 2 * d / G) := by
    have h (A : Shape) : ENNReal.ofReal (w s A * (U A - 1) ^ 2) =
        Auxiliary77.rawWeight L s anchor A * ENNReal.ofReal ((Uf A.1 - 1) ^ 2) := by
      rw [ENNReal.ofReal_mul (show 0 ≤ w s A from ENNReal.toReal_nonneg), hw s hs]
    simp_rw [h]
    rw [shape_average hs anchor (fun A => ENNReal.ofReal ((Uf A - 1) ^ 2))
      (fun A z => by rw [hUshift])]
    exact hUsq
  have hrateLeft : (∑' A : Shape, ENNReal.ofReal (w s A) * (if 2 < D A then 1 else 0)) ≤
      ENNReal.ofReal (2 * d) := by
    simp_rw [hw s hs]
    rw [shape_average hs anchor (fun A => if 2 < attachRate L s 1 A then 1 else 0)
      (fun A z => by rw [attachRate_shift])]
    exact (rate_exception hL₁ hs).trans (hη s le_rfl hst.le)
  have hrateRight : (∑' A : Shape, ENNReal.ofReal (w t A) *
      (if 2 < attachRate L t 1 A.1 then 1 else 0)) ≤ ENNReal.ofReal d := by
    simp_rw [hw t ht]
    rw [shape_average ht anchor (fun A => if 2 < attachRate L t 1 A then 1 else 0)
      (fun A z => by rw [attachRate_shift])]
    exact (rate_exception hL₁ ht).trans hηt
  have hrateEarlier : (∑' A : Shape, ENNReal.ofReal (w t A) * (if 2 < D A then 1 else 0)) ≤
      ENNReal.ofReal (Ce * (1 + h) ^ 2 * d / G) := by
    simp_rw [hw t ht]
    rw [shape_average ht anchor (fun A => if 2 < attachRate L s 1 A then 1 else 0)
      (fun A z => by rw [attachRate_shift])]
    exact (hearlier L hLe T H s t hst ht hentry hT hlength).2.2
  have hvarRight : (∑' A : Shape, ENNReal.ofReal (w t A) *
      ENNReal.ofReal ((attachRate L t 1 A.1 - 1) ^ 2)) ≤ ENNReal.ofReal d := by
    simp_rw [hw t ht]
    rw [shape_average ht anchor (fun A => ENNReal.ofReal ((attachRate L t 1 A - 1) ^ 2))
      (fun A z => by rw [attachRate_shift]), rate_variance hL₁ ht]
    exact hηt
  let Ds := finLift (attachRate L s 1)
  let mass (n : ℕ) (test : (Fin (n + 1) → Set Site) → ℝ≥0∞) :=
      rootBracket L s (fun ω A =>
        ∑' p : cycleTuples (n+1) ω A,
          (A.encard : ℝ≥0∞) * ((p.1 (Fin.last n)).encard : ℝ≥0∞) *
            (∏ i : Fin n, mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * test p.1) /
        ENNReal.ofReal (cycleUnitT L s n)
  let prefixOK {n : ℕ} (p : Fin (n + 1) → Set Site) (j : ℕ) :=
    ∀ i, 0 < i.val → i.val ≤ j → Ds (p i) ≤ q
  let tail (A : Set Site) : ℝ≥0∞ := if q < Ds A then ENNReal.ofReal (finLift F A) else 0
  have hDsShift (A : Set Site) (z : Site) : Ds ((· + z) '' A) = Ds A :=
    Auxiliary149.finLift_translate _ (Auxiliary149.attach_one_shift L s) z A
  have hFShift (A : Set Site) (z : Site) : finLift F ((· + z) '' A) = finLift F A :=
    Auxiliary149.finLift_translate F (fun A z => congrArg ENNReal.toReal (Auxiliary149.seed_zero_shift L s t A z)) z A
  have htail_shift (A : Set Site) (z : Site) : tail ((· + z) '' A) = tail A :=
    congrArg₂ (fun d' f' : ℝ => if q < d' then ENNReal.ofReal f' else 0) (hDsShift A z) (hFShift A z)
  let Epre := Cf * (d / ϑ ^ 2 + h * d / (ϑ * Real.sqrt G))
  have hEpre : 0 ≤ Epre := by positivity
  have htail_moment : volumeBiased L s (fun A => ENNReal.ofReal (Ds A) * tail A) ≤
      ENNReal.ofReal Epre := by
    have hfun : (fun A => ENNReal.ofReal (Ds A) * tail A) =
        finLift (fun A => ENNReal.ofReal (if q < attachRate L s 1 A then
          attachRate L s 1 A * F A else 0)) := by
      funext A
      by_cases hf : A.Finite
      · rw [← hf.coe_toFinset]
        simp only [Ds, tail, finLift_coe]
        split_ifs
        · exact (ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg
            (mul_nonneg (mul_nonneg hGs.le (Nat.cast_nonneg _)) ENNReal.toReal_nonneg))).symm
        · simp
      · simp [Ds, tail, finLift, hf]
    rw [hfun]
    exact (hfuture L hLf T H s t hst ht hentry hT hlength).2.1
  have hpre_peel (m : ℕ) :
      mass (m+1) (fun p => if prefixOK p m then tail (p (Fin.last (m+1))) else 0) ≤
        ENNReal.ofReal (q ^ m * Epre) := by
    have he := (hpeel L hLl T H s t hst ht hentry hT hlength
      (m+1) (by omega) tail (fun z A => htail_shift A z)).1
    rw [ENNReal.ofReal_mul (pow_nonneg hq _)]
    exact (by simpa only [Nat.add_sub_cancel] using he : _ ≤ _ *
      volumeBiased L s (fun A => ENNReal.ofReal (Ds A) * tail A)).trans
        (mul_le_mul_right htail_moment _)
  have hdb : ((t : ℝ≥0∞) - (s : ℝ≥0∞)).toReal = Δ := by
    rw [ENNReal.toReal_sub_of_le (ENNReal.coe_le_coe.mpr hst.le) ENNReal.coe_ne_top,
      ENNReal.coe_toReal, ENNReal.coe_toReal]
  have hcostPre : cost true ≤ ENNReal.ofReal Gs * ENNReal.ofReal (2 * Epre / ϑ) := by
    have hp := (hpaths L hLp T H s t hst ht hentry hT hlength anchor hanchor).2.2
    dsimp only at hp
    rw [hdb] at hp
    have he : cost true ≤ ENNReal.ofReal Gs * ∑' (m : ℕ), ENNReal.ofReal r ^ m *
        mass (m+1) (fun p => if prefixOK p m then tail (p (Fin.last (m+1))) else 0) := by
      have he₁ : cost true = ∑' A : Shape, ∑' B : Shape, ENNReal.ofReal (w s A * w t B) *
          (∑' z : Site, ∑' u : Site, ∑' v : Site,
            ENNReal.ofReal (attachWeight L A.1 u) * ENNReal.ofReal (attachWeight L (shift B z).1 v) *
              lost true A (shift B z) u v) / ENNReal.ofReal (chiReal L t * A.1.card * B.1.card) := by
        refine tsum_congr fun A => tsum_congr fun B => ?_
        apply congrArg (fun x => ENNReal.ofReal (w s A * w t B) * x /
          ENNReal.ofReal (chiReal L t * A.1.card * B.1.card))
        exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
      rw [he₁]
      simpa only [lost, ite_true, good, true_or, true_and, finLift_coe, Bool.false_eq_true,
        ite_false, ite_and, mass, tail] using hp
    exact he.trans (mul_le_mul_right (series_le hr₀ hq hEpre hϑ hgap _ hpre_peel) _)
  have hcostPre' : cost true ≤ ENNReal.ofReal
      (4 * Cf * (G * d / ϑ ^ 3 + h * Real.sqrt G * d / ϑ ^ 2)) := by
    rw [← ENNReal.ofReal_mul hGs.le] at hcostPre
    refine hcostPre.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (2 * G) * (2 * Epre / ϑ) := by gcongr
      _ = _ := by
        have hroot : G / Real.sqrt G = Real.sqrt G := by
          rw [div_eq_iff (Real.sqrt_pos.mpr hG).ne', ← sq, Real.sq_sqrt hG.le]
        dsimp only [Epre]
        rw [show 2 * G * (2 * (Cf * (d / ϑ ^ 2 + h * d / (ϑ * Real.sqrt G))) / ϑ) =
            4 * Cf * (G * d / ϑ ^ 3 + h * (G / Real.sqrt G) * d / ϑ ^ 2) by ring, hroot]
  let Uset (A : Set Site) := (finLift F A - ϑ) / (1 - ϑ)
  let tmark := terminalTest Ds Uset q
  let Eterm := 24 * N ^ 2 * (1 + h) ^ 2 * d / G
  have hEm : 0 ≤ Eterm := by positivity
  have hUsShift (A : Set Site) (z : Site) : Uset ((· + z) '' A) = Uset A :=
    congrArg (fun y : ℝ => (y - ϑ) / (1 - ϑ)) (hFShift A z)
  have htShift (A : Set Site) (z : Site) : tmark ((· + z) '' A) = tmark A :=
    congrArg₂ (fun x y : ℝ => if x ≤ q ∧ 2 < y then ENNReal.ofReal y else 0)
      (hDsShift A z) (hUsShift A z)
  have heMoment : volumeBiased L s (fun A => ENNReal.ofReal (Ds A) * tmark A) ≤ ENNReal.ofReal Eterm := by
    have hu : volumeBiased L s (fun A => ENNReal.ofReal ((Uset A - 1) ^ 2)) =
        volumeBiased L s (finLift fun A => ENNReal.ofReal ((Uf A - 1) ^ 2)) := by
      simp only [volumeBiased_eq_tsum hs, finLift_coe, Uset, Uf]
    refine (terminal_moment_le hs Ds Uset q (by dsimp only [q]; linarith only [hϑ₁])).trans ?_
    rw [hu, show ENNReal.ofReal Eterm = 3 * ENNReal.ofReal (8 * N ^ 2 * (1 + h) ^ 2 * d / G) by
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ))]
      congr 1
      dsimp only [Eterm]
      ring]
    exact mul_le_mul_right hUsq 3
  have htail_peel (m : ℕ) :
      mass (m+1) (fun p => if prefixOK p m then tmark (p (Fin.last (m+1))) else 0) ≤
        ENNReal.ofReal (q ^ m * Eterm) := by
    rw [ENNReal.ofReal_mul (pow_nonneg hq _)]
    exact ((hpeel L hLl T H s t hst ht hentry hT hlength (m+1) (by omega) tmark
      (fun z A => htShift A z)).1).trans (mul_le_mul_right heMoment _)
  have hcostTag : cost false ≤ ENNReal.ofReal (Gs * flowG L b * ϑ) *
      ∑' m, ENNReal.ofReal r ^ m *
        mass (m+1) (fun p => if prefixOK p m then tmark (p (Fin.last (m+1))) else 0) := by
    have hθratio : ϑ = chiReal L s / chiReal L t := by
      change Real.exp (-(Real.log (chiReal L t) - Real.log (chiReal L s))) = _
      rw [neg_sub, Real.exp_sub, Real.exp_log hy, Real.exp_log hx]
    refine tagged_cost_bound hL₁ hst ht hθratio hGm hΔG anchor
      (fun A => Ds A ≤ q) (fun A => 2 < Uset A) ?_ ?_ (lost false) ?_
    · intro A z
      simp only [Ds, finLift_coe, attachRate_shift]
    · intro A z
      change 2 < Uset (↑(A.1.map (Equiv.addRight z).toEmbedding) : Set Auxiliary77.Site) ↔ 2 < Uset A.1
      rw [Finset.coe_map]
      exact iff_of_eq (congrArg (fun x : ℝ => 2 < x) (hUsShift A.1 z))
    · intro A C u v
      simpa only [terminalEvent, Ds, finLift_coe, Uset, U, good, lost, not_lt,
        Bool.false_eq_true, Bool.true_eq_false, ite_false, false_or, true_or, true_and, and_true] using
        terminal_loss_le L s t (fun A => Ds A ≤ q) (fun A => 2 < Uset A) (A.1 ∪ C.1) u v
  have hcostTail : cost false ≤ ENNReal.ofReal (192 * N ^ 2 * (1 + h) ^ 2 / ϑ * G * d) := by
    refine (bound_tagged_cost hr₀ hq hEm hϑ hGs.le hGm.le hGprod hgap htail_peel hcostTag).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [show 4 * G ^ 2 * Eterm = 96 * N ^ 2 * (1 + h) ^ 2 * G * d by
      dsimp only [Eterm]; field_simp [hG.ne']; ring]
    rw [mul_div_right_comm]
    have hh' : 96 * N ^ 2 ≤ 192 * N ^ 2 / ϑ :=
      (by nlinarith only [sq_nonneg N] : 96 * N ^ 2 ≤ 192 * N ^ 2).trans
        ((le_div_iff₀ hϑ).mpr (mul_le_of_le_one_right (by positivity) hϑ₁.le))
    gcongr (?_ * (1 + h) ^ 2) * G * d
  have hright (A : Shape) : (attachMoment L t A.1 1).toReal / (chiReal L t * A.1.card) =
      G * attachRate L t 1 A.1 := by
    rw [attachRate, volumeMoment_one, ← chiReal_coe, show flowG L t * A.1.card * chiReal L t =
      G * (chiReal L t * A.1.card) by dsimp only [G]; ac_rfl, ← mul_div_assoc,
      mul_div_mul_left _ _ hG.ne']
  have hkbound (k : UnitAddTorus (Fin 6)) (A B : Shape) :
      ‖mixed t k A B‖ ≤ (mixed t 0 A B).re ∧ (mixed t 0 A B).re ≤ G * attachRate L t 1 B.1 := by
    have hk := (h_mixed_contact_translation_kernel_bound L hL₁ s t hst ht k).1 A B
    exact ⟨hk.2.1, (hk.2.2.trans (min_le_right _ _)).trans_eq (hright B)⟩
  have hbadHS (k : UnitAddTorus (Fin 6)) : hsSq s t (fun A B => if bad A B then mixed t k A B else 0)
      ≤ ENNReal.ofReal (4 * (3 + Ce) * (1 + h) ^ 2 * G * d) := by
    simp only [hsSq, hwprod]
    have hsq := exceptional_square (Auxiliary77.rawWeight L s anchor) (Auxiliary77.rawWeight L t anchor)
      (fun A => 2 < D A) (fun B => 2 < D B) (mixed t k) (fun B => attachRate L t 1 B.1)
      hG.le (Auxiliary77.rawWeight_total hs anchor) (Auxiliary77.rawWeight_total ht anchor)
      (fun A B => (hkbound k A B).1.trans (hkbound k A B).2)
    simp_rw [hw s hs] at hrateLeft
    simp_rw [hw t ht] at hrateEarlier hvarRight
    refine hsq.trans ((mul_le_mul_right (add_le_add (add_le_add hrateLeft hrateEarlier) hvarRight) _).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) hd.le,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * G ^ 2)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = 12 * G ^ 2 * d + 4 * Ce * (1 + h) ^ 2 * G * d := by field_simp [hG.ne']; ring
      _ ≤ _ := by
        have hm : G ≤ (1 + h) ^ 2 := by nlinarith only [hh, sq_nonneg h, hG₁]
        have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hG.le) hd.le
        nlinarith only [he]
  let p (A B : Shape) (u v : Site) := law {p' | good true A B u v p'}
  let adm (A B : Shape) (u v : Site) := law {p' | good false A B u v p'}
  clear htransport hearlier hpaths hfuture
  have hpAdm (A B : Shape) (u v : Site) : p A B u v ≤ adm A B u v :=
    measure_mono (by
      rintro p' ⟨C, E, hu, hv, hC, hE, _, hpath⟩
      exact ⟨C, E, hu, hv, hC, hE, Or.inl rfl, hpath⟩)
  have hAdm (A B : Shape) (u v : Site) : adm A B u v + lost true A B u v =
      twoPointOff L t (A.1 ∪ B.1) u v := by
    simpa only [adm, good, Or.inl rfl, true_or, and_true, true_and, lost, ite_true] using
      Auxiliary149.good_add_bad hst.le (A.1 ∪ B.1) u v
        (fun p B' => (B'.1 : Set Site) ∈ clustersOff (A.1 ∪ B.1) p.1 ∧ D B' ≤ q)
        (fun _ _ hB => hB.1)
  let Loss (v : Bool) (A B : Shape) := (∑' z, weightedContact L A (shift B z) (lost v A (shift B z))) /
    ENNReal.ofReal (chiReal L t * A.1.card * B.1.card)
  have hcost (v : Bool) : (∑' A, ∑' B, Auxiliary77.rawWeight L s anchor A * Auxiliary77.rawWeight L t anchor B *
      Loss v A B) = cost v := by
    simp only [cost, hwprod, Loss, mul_div_assoc, weightedContact]
    rfl
  have hrest (k : UnitAddTorus (Fin 6)) (A B : Shape) (hAB : ¬ bad A B) :
      ‖mixed t k A B - plus k A B‖ₑ ≤ ENNReal.ofReal (2 * G) ∧
      ‖mixed t k A B - plus k A B‖ₑ ≤ Loss true A B + Loss false A B := by
    have he (z u v : Site) :
        p A (shift B z) u v + (lost true A (shift B z) u v + lost false A (shift B z) u v) =
          twoPointOff L t (A.1 ∪ (shift B z).1) u v := by
      change p A (shift B z) u v + (lost true A (shift B z) u v +
        (adm A (shift B z) u v - p A (shift B z) u v)) = _
      rw [add_left_comm, add_tsub_cancel_of_le (hpAdm ..), add_comm, hAdm]
    have hz (z : Site) : plusContact A (shift B z) =
        (weightedContact L A (shift B z) (p A (shift B z))).toReal := by
      have hn := not_or.mp hAB
      have hn' := not_or.mp hn.2
      have ha : D (shift B z) = D B := attachRate_shift L s B z
      have hb := attachRate_shift L t B z
      have hf : D A ≤ 2 ∧ D (shift B z) ≤ 2 ∧ attachRate L t 1 (shift B z).1 ≤ 2 :=
        ⟨not_lt.mp hn.1, ha.symm ▸ not_lt.mp hn'.1, hb.symm ▸ not_lt.mp hn'.2⟩
      exact (ite_eq_left hf).trans (weightedContact_toReal L A (shift B z)
        (p := p A (shift B z)) (fun _ _ => measure_ne_top _ _)).symm
    have hf := fourier_loss ht k A B (fun z => p A (shift B z))
      (fun z u v => lost true A (shift B z) u v + lost false A (shift B z) u v) he
    dsimp only at hf
    have hEq : mixed t k A B - plus k A B =
        (∑' z : Auxiliary77.Site, mFourier z k * (Auxiliary77.contact L t A (Auxiliary77.shift B z) : ℂ)) /
            ((chiReal L t * A.1.card * B.1.card : ℝ) : ℂ) -
          (∑' z : Auxiliary77.Site, mFourier z k *
            ((weightedContact L A (Auxiliary77.shift B z) (p A (shift B z))).toReal : ℂ)) /
            ((chiReal L t * A.1.card * B.1.card : ℝ) : ℂ) := by
      simp only [mixed, term, marked_eq_contact, plus, hz]
      rfl
    rw [← hEq] at hf
    constructor
    · rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      have hz0 : (∑' z, Auxiliary77.contact L t A (Auxiliary77.shift B z)) /
          (chiReal L t * A.1.card * B.1.card) = (mixed t 0 A B).re := by
        simp only [mixed, term, marked_eq_contact, show ∀ z : Site, mFourier z 0 = 1 by
          intro z; simp [mFourier], one_mul, ← Complex.ofReal_tsum, ← Complex.ofReal_div, Complex.ofReal_re]
        rfl
      rw [hz0] at hf
      exact hf.2.trans ((hkbound k A B).2.trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (not_lt.mp (not_or.mp (not_or.mp hAB).2).2) hG.le))
    · have hsplit (z : Site) : weightedContact L A (Auxiliary77.shift B z)
          (fun u v => lost true A (shift B z) u v + lost false A (shift B z) u v) =
        weightedContact L A (shift B z) (lost true A (shift B z)) +
          weightedContact L A (shift B z) (lost false A (shift B z)) :=
        weightedContact_add L A (shift B z) (lost true A (shift B z)) (lost false A (shift B z))
      simpa only [Loss, hsplit, tsum_add, ENNReal.add_div] using hf.1

  have hfinal (k : UnitAddTorus (Fin 6)) :
      hsSq s t (fun A B => mixed t k A B - plus k A B) ≤
        ENNReal.ofReal (C * Real.exp (4 * h) * G * d) := by
    simp only [hsSq, hwprod]
    let hdec : DecidableRel bad := fun A B =>
      inferInstanceAs (Decidable (2 < D A ∨ 2 < D B ∨ 2 < attachRate L t 1 B.1))
    have hsplit := @square_split _ (Auxiliary77.rawWeight L s anchor) (Auxiliary77.rawWeight L t anchor)
      bad (mixed t k) (plus k) (fun A B => Loss true A B + Loss false A B) (ENNReal.ofReal (2 * G)) hdec
      (fun A B hB => by
        dsimp only [plus]
        have he (z : Site) : bad A (shift B z) := by
          change (2 < D A ∨ 2 < D (shift B z) ∨ 2 < attachRate L t 1 (shift B z).1)
          have hDshift : D (shift B z) = D B := attachRate_shift L s B z
          have hrateShift : attachRate L t 1 (shift B z).1 = attachRate L t 1 B.1 :=
            attachRate_shift L t B z
          rw [hDshift, hrateShift]
          exact hB
        have hz (z : Site) : plusContact A (shift B z) = 0 := by
          unfold plusContact
          apply ite_eq_right
          exact fun hC => (he z).elim (not_lt.mpr hC.1)
            (fun hC' => hC'.elim (not_lt.mpr hC.2.1) (not_lt.mpr hC.2.2))
        simp [hz]) (hrest k)
    simp_rw [mul_add, tsum_add, hcost] at hsplit
    have hbadk := hbadHS k
    simp only [hsSq, hwprod] at hbadk
    refine hsplit.trans (add_le_add hbadk (mul_le_mul_right (add_le_add hcostPre' hcostTail) _)) |>.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * G), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (final_bound hh.le hG.le hG₁ hd.le (show 0 ≤ 4 * (3 + Ce) by positivity)
      (show 0 ≤ 4 * Cf by positivity) (show 0 ≤ 192 * N ^ 2 by positivity)).trans ?_
    dsimp only [C]
    gcongr
    nlinarith only [hCe, hCf, sq_nonneg N]
  have hCpre : 4 * Cf ≤ C := by dsimp only [C]; nlinarith only [hCe, hCf, sq_nonneg N]
  have hCtail : 192 * N ^ 2 ≤ C := by dsimp only [C]; nlinarith only [hCe, hCf, sq_nonneg N]
  have hCvol : 8 * N ^ 2 ≤ C := by dsimp only [C]; nlinarith only [hCe, hCf, sq_nonneg N]
  have hCbad : 4 * (3 + Ce) ≤ C := by dsimp only [C]; nlinarith only [hCe, hCf, sq_nonneg N]
  have hC2 : 2 ≤ C := by dsimp only [C]; nlinarith only [hCe, hCf, sq_nonneg N]
  refine ⟨hcostPre'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCpre (by positivity))),
    hcostTail.trans (ENNReal.ofReal_le_ofReal (by gcongr ?_ * _ / _ * _ * _)),
    hUaverage.trans (ENNReal.ofReal_le_ofReal (by gcongr ?_ * _ * _ / _)),
    hrateLeft.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC2 hd.le)),
    hrateRight.trans (ENNReal.ofReal_le_ofReal (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ((by norm_num : (1 : ℝ) ≤ 2).trans hC2) hd.le)),
    fun k => ⟨(hbadHS k).trans (ENNReal.ofReal_le_ofReal (by gcongr ?_ * _ * _ * _)), hfinal k⟩⟩

end Z6
