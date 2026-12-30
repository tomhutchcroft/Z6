module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Foundations.FlowVariables

/-! # Spatial bounds for the phased path remainder -/

public section

open Classical Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology

namespace Z6

private theorem tsum_tsum_mul_left {ι κ : Type*} (a : ℂ) (f : ι → κ → ℂ) :
    (∑' u, ∑' v, a * f u v) = a * ∑' u, ∑' v, f u v := by
  simp only [tsum_mul_left]

set_option linter.unusedVariables false in
/-- The weight is one outside rank one; at rank one the seed and its retained contact ends may carry a
measurable frequency-independent weight in [0,1].
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in the
continuation. The exponent is chosen before `M`, `τe₀` and the later constants, so it does not
depend on them. -/
theorem phased_path_remainder_spatial_bounds_of_inputs
    (h_phased_path_remainder_term_derivative_bounds : ∀ (n : ℕ) (_inst : NeZero n) (j : ℕ) (hj : 1 ≤ j)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let lam := flowLambda L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (w η A.val b c u.val v.val : ℂ) *
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
        let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
          X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
            Ch w (phased k) - DD w (phased k)
        let line := fun (k : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) (z : ℝ) =>
          k + z • EuclideanSpace.single e (1 : ℝ)

        let B := flowB L β
        let unit := G * χ * cycleUnitU L β (n + 1)
        ∀ w : LabelWeight, (∀ η A b c u v, w η A b c u v ≤ 1) →
          (∀ A b c u v, Measurable (fun η => w η A b c u v)) → (n ≠ 1 → w = one) →
          let terms : Fin 5 → EuclideanSpace ℝ (Fin 6) → ℂ := ![
            (fun k => X w (phased k)), (fun k => Y w (phased k)),
            (fun k => (2 * G * χ : ℝ) * r k * H w (phased k)),
            (fun k => Ch w (phased k)), (fun k => DD w (phased k))]
          ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ContDiffAt ℝ (2 * j : ℕ) r k ∧
            (∀ i, ContDiffAt ℝ (2 * j : ℕ) (terms i) k) ∧ ContDiffAt ℝ (2 * j : ℕ) (E w) k ∧
            ∀ e : Fin 6,
              (∀ l : ℕ, l ≤ 2 * j →
                ‖iteratedDeriv l (fun z => r (line k e z)) 0‖ ≤ C * ξ ^ l) ∧
              (∀ i, ‖iteratedDeriv (2 * j) (fun z => terms i (line k e z)) 0‖ ≤
                C * ξ ^ (2 * j) * χ ^ (n + 3) * G ^ (n - 1) * B ^ n) ∧
              ‖iteratedDeriv (2 * j) (fun z => E w (line k e z)) 0‖ ≤
                C * unit * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)))
    (h_phased_path_remainder_curvature_bound : ∀ (n : ℕ) (_inst : NeZero n) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let lam := flowLambda L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
        let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
          X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
            Ch w (phased k) - DD w (phased k)
        ∀ w : LabelWeight, (∀ η A b c, w η A b c ≤ 1) →
          (∀ A b c, Measurable (fun η => w η A b c)) → (n ≠ 1 → w = one) →
          ContDiffAt ℝ 2 (E w) 0 ∧
          ‖Laplacian.laplacian (E w) 0‖ / (G * χ * cycleUnitU L β (n + 1) * ξ ^ 2) ≤ C * lam ^ c)
    (n : ℕ) [NeZero n] (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ j : ℕ, 1 ≤ j → ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let lam := flowLambda L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
        let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
          X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
            Ch w (phased k) - DD w (phased k)
        let line := fun (k : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) (z : ℝ) =>
          k + z • EuclideanSpace.single e (1 : ℝ)
        ∀ w : LabelWeight, (∀ η A b c, w η A b c ≤ 1) →
          (∀ A b c, Measurable (fun η => w η A b c)) → (n ≠ 1 → w = one) →
          ContDiffAt ℝ 2 (E w) 0 ∧
          ‖Laplacian.laplacian (E w) 0‖ / (G * χ * cycleUnitU L β (n + 1) * ξ ^ 2) ≤ C * lam ^ c ∧
          ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ContDiffAt ℝ (2 * j : ℕ) (E w) k ∧
            ∀ e : Fin 6, ‖iteratedDeriv (2 * j) (fun z => E w (line k e z)) 0‖ ≤
              C * G * χ * cycleUnitU L β (n + 1) * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)) := by
  obtain ⟨c, hc, hCurvature⟩ :=
    h_phased_path_remainder_curvature_bound n inferInstance Cb CopAbs δ c₀ K K'
      hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨c, hc, ?_⟩
  intro M
  obtain ⟨τe₀, hτe₀, hCurvature⟩ := hCurvature M
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst j hj
  obtain ⟨Ccurv, hCcurv, Lcurv, hCurvature⟩ :=
    hCurvature τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  obtain ⟨Cderiv, _hCderiv, Lderiv, hDerivative⟩ :=
    h_phased_path_remainder_term_derivative_bounds n inferInstance j hj δ c₀ K K'
      hδ hc₀ hc₀₁ M
  refine ⟨max Ccurv Cderiv, hCcurv.trans_le (le_max_left _ _),
    max Lcurv Lderiv, ?_⟩
  intro L hL T hStanding β hβ hstart hstop
    Site Shape Tuple Test LabelWeight one G χ ξ lam U path phased r D H X Y Ch DD E line
    w hw hwm hwr
  have hHistory : EntryHistory L δ M c₀ K K' T := hStanding.1
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hLam : 0 ≤ lam := by
    change 0 ≤ flowLambda L β
    unfold flowLambda continuumC4
    have hS := flowS_nonneg L (β : ℝ)
    have hπ := Real.pi_pos
    positivity
  obtain ⟨hsmooth, hbound⟩ :=
    hCurvature L ((le_max_left _ _).trans hL) T hStanding β hβ hstart hstop w hw hwm hwr
  refine ⟨hsmooth, hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg hLam _)), ?_⟩
  let wExt (η : Bond → Bool) (A : Tuple) (b c _u _v : Site) := w η A b c
  have hwExt : ∀ η A b c u v, wExt η A b c u v ≤ 1 := fun η A b c _ _ => hw η A b c
  have hwmExt : ∀ A b c u v, Measurable (fun η => wExt η A b c u v) :=
    fun A b c _ _ => hwm A b c
  have hwrExt : n ≠ 1 → wExt = fun _ _ _ _ _ _ => 1 := by
    intro hn
    dsimp only [wExt]
    rw [hwr hn]
  intro k hk
  have hHigh := hDerivative L ((le_max_right _ _).trans hL) T hHistory β hβ hstart hstop
    wExt hwExt hwmExt hwrExt k hk
  refine ⟨?_, ?_⟩
  · simpa only [E, X, Y, H, Ch, DD, path, wExt, mul_assoc, tsum_tsum_mul_left] using hHigh.2.2.1
  intro e
  have hderiv : ‖iteratedDeriv (2 * j) (fun z => E w (line k e z)) 0‖ ≤
      Cderiv * G * χ * cycleUnitU L β (n + 1) * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)) := by
    simpa only [E, X, Y, H, Ch, DD, path, wExt, line, mul_assoc, tsum_tsum_mul_left]
      using (hHigh.2.2.2 e).2.2
  have hG : 0 ≤ G := flowG_nonneg hβ'
  have hχ : 0 ≤ χ := (chiReal_pos hβ').le
  have hUnit : 0 ≤ cycleUnitU L β (n + 1) :=
    mul_nonneg (mul_nonneg hχ (pow_nonneg (mul_nonneg hG hχ) _)) hLam
  have hξpow : 0 ≤ ξ ^ (2 * j) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg ξ) _
  have hscale : 0 ≤ G * χ * cycleUnitU L β (n + 1) * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hG hχ) hUnit) hξpow) (zpow_nonneg hLam _)
  apply hderiv.trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right Ccurv Cderiv) hscale

end Z6
