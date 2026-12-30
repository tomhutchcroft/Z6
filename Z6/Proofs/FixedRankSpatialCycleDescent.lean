module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Proofs.ScalarThreeMarkCycleDescentAux
import Z6.Proofs.ScalarTwoMarkCycleDescentAux
import all Z6.Proofs.FixedRankSpatialCycleDescentAux

/-!
# Spatial cycle descent at fixed rank

H5 gives initial power bounds at entry. We take a common exponent over the finitely many scalar
laws, the curvature estimate and the generator error before choosing M. The comparison in the
auxiliary module propagates this exponent down the ranks. The stopped window separately controls
the damping of data from half-entry.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

open Auxiliary1051 Auxiliary411

theorem fixed_rank_spatial_cycle_descent_of_inputs
    (h_finite_positive_rank_hierarchy :
      ∀ (n₀ N : ℕ) (d : ℕ → ℕ) (a b : ℝ)
    (p : (l : ℕ) → Fin (d l) → Fin (d (l + 1)) → ℝ)
    (f S : (l : ℕ) → Fin (d l) → ℝ → ℝ)
    (s t : ℝ) (_hst : s ≤ t)
    (_hpos : ∀ l ∈ Finset.Icc n₀ N, 0 < (l : ℝ) + a ∧ 0 < (l : ℝ) + b)
    (_hp : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l),
      (∀ j, 0 ≤ p l i j) ∧ ∑ j, p l i j = 1)
    (_hf : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l), ContinuousOn (f l i) (Icc s t))
    (_htop : ∀ i : Fin (d N), IntegrableOn (f N i) (Icc s t))
    (_hS : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l), IntervalIntegrable (S l i) volume s t)
    (_hode : ∀ l ∈ Finset.Ico n₀ N, ∀ (i : Fin (d l)) (u : ℝ), u ∈ Ioo s t →
      HasDerivAt (f l i)
        (((l : ℝ) + b) * (∑ j, p l i j * f (l + 1) j u) +
          S l i u - ((l : ℝ) + a) * f l i u) u)
    (n : ℕ) (hn : n ∈ Finset.Icc n₀ N) (i : Fin (d n)),
    let Q := fun l r : ℕ =>
      ∏ v ∈ Finset.Ico l r, ((v : ℝ) + b) / ((v : ℝ) + a)
    let w := fun l : ℕ => (Q n₀ l)⁻¹
    let x := fun (l : ℕ) (j : Fin (d l)) (u : ℝ) => f l j u / w l
    let μ := Measure.pi (fun l : ↥(Finset.Ico n N) => ProbabilityTheory.expMeasure ((l : ℝ) + a))
    let τ := fun (z : ↥(Finset.Ico n N) → ℝ) (r : ℕ) =>
      ∑ l : ↥(Finset.Ico n N), if l.val < r then z l else 0
    let h := t - s
    let weight := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r)) =>
      if j ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hn).2⟩⟩ = i then
        ∏ l : ↥(Finset.Ico n N),
          p l (j ⟨l, Finset.mem_Icc.mpr
            ⟨(Finset.mem_Ico.mp l.property).1, (Finset.mem_Ico.mp l.property).2.le⟩⟩)
            (j ⟨l + 1, Finset.mem_Icc.mpr
              ⟨(Finset.mem_Ico.mp l.property).1.trans (Nat.le_succ l), (Finset.mem_Ico.mp l.property).2⟩⟩)
      else 0
    let boundary := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r))
        (z : ↥(Finset.Ico n N) → ℝ) =>
      if τ z N ≤ h then
        x N (j ⟨N, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).2, le_rfl⟩⟩) (t - τ z N)
      else 0
    let initial := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r))
        (z : ↥(Finset.Ico n N) → ℝ) =>
      ∑ l : ↥(Finset.Icc n N),
        if l.val < N ∧ τ z l ≤ h ∧ h < τ z (l + 1) then x l (j l) s else 0
    let source := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r))
        (z : ↥(Finset.Ico n N) → ℝ) =>
      ∑ l : ↥(Finset.Icc n N),
        if l.val < N ∧ τ z l ≤ h then
          ∫ u in τ z l..min (τ z (l + 1)) h, S l (j l) (t - u) / w l
        else 0
    w n₀ = 1 ∧
    (∀ l ∈ Finset.Icc n₀ N, 0 < w l) ∧
    (∀ l ∈ Finset.Ico n₀ N, w (l + 1) = w l * ((l : ℝ) + a) / ((l : ℝ) + b)) ∧
    (∀ r ∈ Finset.Icc n N, w n / w r = Q n r) ∧
    (∀ j, Integrable (boundary j) μ ∧ Integrable (initial j) μ ∧ Integrable (source j) μ) ∧
    x n i t =
      (∑ j, weight j * ∫ z, boundary j z ∂μ) +
      (∑ j, weight j * ∫ z, initial j z ∂μ) +
      (∑ j, weight j * ∫ z, source j z ∂μ) ∧
    (∀ (B I : ℝ) (D : ℕ → ℝ), 0 ≤ B → 0 ≤ I →
      (∀ l ∈ Finset.Ico n N, 0 ≤ D l) →
      (∀ j u, u ∈ Icc s t → |f N j u| ≤ B) →
      (∀ l ∈ Finset.Ico n N, ∀ j, |f l j s| ≤ I * w l) →
      (∀ l ∈ Finset.Ico n N, ∀ j, ∀ᵐ u ∂(volume.restrict (Icc s t)), |S l j u| ≤ D l) →
      |f n i t| ≤ Q n N * B + w n * I +
        ∑ l ∈ Finset.Ico n N, Q n l * D l / ((l : ℝ) + a)) ∧
    ∀ q : ℝ, 0 < q → q < (n : ℝ) + a →
      Integrable (fun z => Real.exp (q * τ z N)) μ ∧
      (∫ z, Real.exp (q * τ z N) ∂μ) =
        ∏ l ∈ Finset.Ico n N, ((l : ℝ) + a) / ((l : ℝ) + a - q))
    (h_phased_cycle_generator_remainder :
      ∀ (R : ℕ),
    ∃ c > (0 : ℝ), ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ),
    0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ j : ℕ,
    ∃ C Cj : ℝ, 0 < C ∧ 0 < Cj ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let s₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          spatialCycleCoeff L b.toNNReal r i
        let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r)
            (w : EuclideanSpace ℝ (Fin 6)) => phasedCycleSum L b.toNNReal r i w
        let rs := fun (w : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          (2 * G * χ : ℝ) * rs w * phase β r i w +
            ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
            ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
        let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
        let spatialErr := fun (r : ℕ) [NeZero r] (i : Fin r) =>
          timeDeriv L (fun b => s₂ b r i) β + ((r : ℝ) + θ r + uRate L β) * s₂ β r i -
            (((i.val : ℝ) + 1) * s₂ β (r + 1) i.succ +
              ((r : ℝ) - i.val + 1) * s₂ β (r + 1) i.castSucc +
              2 * (1 + uRate L β) * c₂ β r i)
        let derivative := fun (g : EuclideanSpace ℝ (Fin 6) → ℂ)
            (e : Fin 6) (w : EuclideanSpace ℝ (Fin 6)) =>
          iteratedDeriv (2 * j) (fun u : ℝ => g (w + u • EuclideanSpace.single e (1 : ℝ))) 0
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        DifferentiableAt ℝ (fun b => s₂ b r i) (β : ℝ) ∧
        |spatialErr r i| ≤ C * lam ^ c ∧
        ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ * ξ ≤ 1 →
          HasDerivWithinAt (fun b : ℝ => phase b r i w)
            (main r i w + err r i w) (Ici 0) (β : ℝ) ∧
          ‖err r i w‖ ≤ C * G * χ * cycleUnitU L β r * lam ^ (2 * c) ∧
          ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (err r i) w ∧
          ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (phase β r i) w ∧
          ∀ e : Fin 6,
            ‖derivative (err r i) e w‖ / (G * χ) + ‖derivative (phase β r i) e w‖ ≤
              Cj * ξ ^ (2 * j) * cycleUnitU L β r * lam ^ (-2 : ℝ))
    (h_fixed_rank_scalar_cycle_laws :
      ∀ (r : ℕ) (_ : NeZero r) (_hr : 2 ≤ r) (R : ℕ) (_hR : max r 2700 ≤ R) (_hReven : Even R) (Cb CopAbs : ℝ)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
        let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
          if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
        (∀ (i : Fin r), i ≠ 0 → ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          |c₂ β r i - cycleConst r| + |c₃ β r m - target r m| ≤ C * lam ^ (c ce)) ∧
        (2700 ≤ r → Even r →
          |c₂ β r 0 - (cycleConst (r - 1) + 2 * cycleConst r)| ≤ C * lam ^ (c ce)))
    (h_genuine_cycle_top_rank_profile_curvature :
      ∀ (R : ℕ) (_ : NeZero R) (_hR : 2700 ≤ R) (_hReven : Even R) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let profile := fun (r : ℕ) (i : ℕ) (w : EuclideanSpace ℝ (Fin 6)) =>
          profilePsi w ^ 2 *
            ∫ p, profilePsi p ^ (r - i + 1) * profilePsi (p + w) ^ (i + 1) ∂omegaMeasure
        (∀ p : EuclideanSpace ℝ (Fin 6),
          ‖fderiv ℝ profilePsi p‖ ^ 2 = profilePsi p ^ 3 * (1 - profilePsi p) / 3) ∧
        Integrable (fun p => profilePsi p ^ R * ‖fderiv ℝ profilePsi p‖ ^ 2) omegaMeasure ∧
        (∫ p, profilePsi p ^ R * ‖fderiv ℝ profilePsi p‖ ^ 2 ∂omegaMeasure) = spatialConst (R + 2) ∧
        ∀ i : Fin R, i ≠ 0 →
          -(Laplacian.laplacian (profile R i.val) 0) =
            2 * cycleConst R + ((i.val : ℝ) + 1) * ((R : ℝ) - i.val + 1) *
              (∫ p, profilePsi p ^ R * ‖fderiv ℝ profilePsi p‖ ^ 2 ∂omegaMeasure) ∧
          -(Laplacian.laplacian (profile R i.val) 0) = spatialCycleConst R i.val ∧
          |spatialCycleCoeff L β R i - spatialCycleConst R i.val| ≤ C * lam ^ c)
    (h_fixed_rank_spatial_cycle_crude_bound :
      ∀ (r : ℕ) (_ : NeZero r) (_hr : 2 ≤ r) (ν : ℝ) (_hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        ∀ i : Fin r, i ≠ 0 →
          let s := spatialCycleCoeff L β r i
          s ≤ C * lam ^ (-ν) ∧
          |θ r * s| + |uRate L β * s| ≤ C * lam ^ (1 / 2 : ℝ))
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
    (h_spatial_cycle_hierarchy_on_entry_history :
      ∀ (R : ℕ) (_ : NeZero R) (_hR : 2700 ≤ R) (_hReven : Even R) (W ν : ℝ) (_hW : 0 < W) (_hν : 0 < ν)
    (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R ν ce 1 Ce L βe) → entryS0 L ≤ T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L β → flowTime L β < entryS0 L →
        let lam := flowLambda L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let s₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          spatialCycleCoeff L b.toNNReal r i
        let spatialErr := fun (r : ℕ) [NeZero r] (i : Fin r) =>
          timeDeriv L (fun b => s₂ b r i) β + ((r : ℝ) + θ r + uRate L β) * s₂ β r i -
            (((i.val : ℝ) + 1) * s₂ β (r + 1) i.succ +
              ((r : ℝ) - i.val + 1) * s₂ β (r + 1) i.castSucc +
              2 * (1 + uRate L β) * c₂ β r i)
        (∀ i : Fin R, i ≠ 0 → |s₂ β R i - spatialCycleConst R i.val| ≤ C * lam ^ (c ce)) ∧
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        let source := 2 * (1 + uRate L β) * c₂ β r i - 2 * cycleConst r
        DifferentiableAt ℝ (fun b => s₂ b r i) (β : ℝ) ∧
        |spatialErr r i| ≤ C * lam ^ (c ce) ∧
        s₂ β r i ≤ C * lam ^ (-ν) ∧ |source| ≤ C * lam ^ (-ν) ∧
        ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
          entryS0 L - W * Real.log (1 / flowLambda L β₀) ≤ flowTime L β →
          |source| ≤ C * lam ^ (c ce))
    (R : ℕ) [NeZero R] (hR : 2700 ≤ R) (hReven : Even R) (r : ℕ) [NeZero r] (hr : 2 ≤ r) (hrR : r ≤ R)
    (ν P : ℝ) (hν : 0 < ν) (hP : 0 < P) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R ν ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        (r : ℝ) * spatialConst (r + 2) = ((r : ℝ) + 4) * spatialConst (r + 3) ∧
        (∀ βs : ℝ≥0, (βs : ℝ≥0∞) < criticalIntensity L → flowTime L βs = entryS0 L / 2 →
          Real.exp (-(flowTime L β - entryS0 L / 2) / 2) * flowLambda L βs ^ (-ν) ≤ C * lam ^ P) ∧
        ∀ i : Fin r, i ≠ 0 →
          (r : ℝ) * spatialCycleConst r i.val =
            ((i.val : ℝ) + 1) * spatialCycleConst (r + 1) (i.val + 1) +
            ((r : ℝ) - i.val + 1) * spatialCycleConst (r + 1) i.val + 2 * cycleConst r ∧
          |spatialCycleCoeff L β r i - spatialCycleConst r i.val| ≤ C * lam ^ (c ce) := by
  -- The pointwise comparison from entry replaces the path resolvent and
  -- the extension below entry. H5 supplies the initial errors for every rank.
  have _ := h_finite_positive_rank_hierarchy
  have _ := h_spatial_cycle_hierarchy_on_entry_history
  let I := ↥(Finset.Icc 2 R)
  have range (k : I) : 2 ≤ k.val ∧ k.val ≤ R := Finset.mem_Icc.mp k.property
  have : Nonempty I := ⟨⟨r, Finset.mem_Icc.mpr ⟨hr,hrR⟩⟩⟩
  have nz (k : I) : NeZero k.val := ⟨by have := (range k).1; omega⟩
  obtain ⟨g,hg,gen⟩ := h_phased_cycle_generator_remainder R
  obtain ⟨t,ht,top⟩ := h_genuine_cycle_top_rank_profile_curvature R inferInstance hR hReven
    Cb CopAbs δ c₀ K K' hc₀ hc₀1 hδ rowLoss rowDecay rowWindow rowPower rowWidth
  choose e he two using fun k : I => h_fixed_rank_scalar_cycle_laws k.val (nz k) (range k).1 R
    (max_le (range k).2 hR) hReven Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1
    rowLoss rowDecay rowWindow rowPower rowWidth
  let q := fun ce => Finset.univ.inf' Finset.univ_nonempty (fun k => e k ce)
  let c := fun ce => min (1/11) (min ce (min t (min g (q ce))))
  have hc (ce : ℝ) (hce : 0 < ce) : 0 < c ce := by
    have hq : 0 < q ce := (Finset.lt_inf'_iff _).mpr fun k _ => he k ce hce
    unfold c
    positivity
  refine ⟨c,hc,?_⟩
  intro M
  obtain ⟨v,hv,top⟩ := top M
  choose w hw two using fun k => two k M
  obtain ⟨u,hu,hwle⟩ := Auxiliary410.minPos hw
  obtain ⟨vg,hvg,gen⟩ := gen δ M c₀ K K' hc₀ hc₀1 hδ Cb CopAbs
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min (min v u) vg, by positivity, ?_⟩
  intro τ hτ hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo ce Ce hce hCe
  obtain ⟨hτvu,hτg⟩ := le_min_iff.mp hτle
  obtain ⟨hτv,hτu⟩ := le_min_iff.mp hτvu
  obtain ⟨Ct,hCt,Nt,top⟩ := top τ hτ hτv
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo
  choose Ck hCk Nk two using fun k => two k τ hτ (hτu.trans (hwle k))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo ce Ce hce hCe
  choose Bk hBk Nb crude using fun k : I => h_fixed_rank_spatial_cycle_crude_bound
    k.val (nz k) (range k).1 ν hν δ M c₀ K K' hc₀ hc₀1
  obtain ⟨C₂,hC₂⟩ := Finite.exists_le Ck
  obtain ⟨B,hB⟩ := Finite.exists_le Bk
  obtain ⟨N,hN⟩ := Finite.exists_le (fun k => max (Nk k) (Nb k))
  obtain ⟨A,_,hA,_,Ng,rem⟩ := gen τ hτ hτg Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst 0
  obtain ⟨_,_,_,_,_,_,_,_,Nw,win⟩ := h_stopped_scale_window (Auxiliary410.window P ν) 1
    (by unfold Auxiliary410.window; positivity) zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Ne,half⟩ := earlyHalf (ν := ν) R hce hCe
  let D := max Ct (max (Ce * (c₀⁻¹) ^ ce) (A + B + 22*C₂ + 120))
  have hDt : Ct ≤ D := le_max_left _ _
  have hDi : Ce * (c₀⁻¹) ^ ce ≤ D := le_max_of_le_right (le_max_left _ _)
  have hDg : A + B + 22*C₂ + 120 ≤ D := le_max_of_le_right (le_max_right _ _)
  have hD := hCt.trans_le hDt
  have hgain := mul_pos (zero_lt_one.trans_le (gain_ge R r)) hD
  refine ⟨max (gain R r * D) (Auxiliary410.loss c₀ ν), hgain.trans_le (le_max_left _ _),
    max 1 (max ⌈c₀⁻¹⌉₊ (max Ng (max Nt (max Nw (max Ne N))))), ?_⟩
  intro L hL T H E β hβ hs hT
  simp only [max_le_iff] at hL
  obtain ⟨hL,hLc,hLg,hLt,hLw,hLe,hLN⟩ := hL
  have hp : c ce ≤ 1/11 ∧ c ce ≤ ce ∧ c ce ≤ t ∧ c ce ≤ g ∧ c ce ≤ q ce := by
    simpa only [c,le_min_iff] using (show c ce ≤ c ce from le_rfl)
  have reg (b) (hb : Post L T b) := regular hL hLc H.1 hb.1 hb.2.1 hb.2.2
  have hw (b) (hb : Post L T b) := (win L hLw T H.1).2.1 b hb.1 hb.2.1 hb.2.2
  have data : Auxiliary1051.Control L R T (c ce) D := by
    refine ⟨hL,hD,hc ce hce,hp.1,reg,?_,?_,?_⟩
    · intro b hb i hi
      unfold spatial
      rw [Real.toNNReal_coe]
      exact ((top L hLt T H b hb.1 hb.2.1 hb.2.2).2.2.2 i hi).2.2.trans
        ((reg b hb).weaken hD.le hDt hp.2.2.1)
    · intro b hb hbe
      have he := E b hb.1 (by rw [hbe]; linarith [Auxiliary269.one_le_entryS0 hL]) hbe.le
      exact start hL H.1 hc₀ hce hCe hp.2.1 hDi hb (reg b hb) hbe he
    intro b hb l _ hl hlR i hi
    let k : I := ⟨l,Finset.mem_Icc.mpr ⟨hl,hlR⟩⟩
    obtain ⟨hNk,hNb⟩ := max_le_iff.mp ((hN k).trans hLN)
    have h := reg b hb
    have hgen := rem L hLg T H b hb.1 hb.2.1 hb.2.2 l hl hlR i hi
    refine ⟨hgen.1, le_trans ?_ (h.weaken hD.le hDg le_rfl)⟩
    have hur := (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans
      (hw b hb).2.1
    have hp' : c ce ≤ 1/2 := hp.1.trans (by norm_num)
    have hg' := hgen.2.1.trans (h.weaken hA.le le_rfl hp.2.2.2.1)
    have cr := (crude k L hNb T H.1 b hb.1 hb.2.1 hb.2.2 i hi).2.trans
      (h.weaken ((hBk k).le.trans (hB k)) (hB k) hp')
    obtain ⟨m,hm⟩ := Auxiliary410.marks i hi
    have H₂ := (two k L hNk T H (fun x hx h₁ h₂ => half L hLe x (E x hx h₁ h₂))
      b hb.1 hb.2.1 hb.2.2).1 i hi m hm
    have hq : q ce ≤ e k ce := Finset.inf'_le _ (Finset.mem_univ k)
    have sc := ((le_add_of_nonneg_right (abs_nonneg _)).trans H₂).trans
      (h.weaken ((hCk k).le.trans (hC₂ k)) (hC₂ k) (hp.2.2.2.2.trans hq))
    have cr' : |(l * gRate L b + timeDeriv L (flowLambda L) b / flowLambda L b) *
        spatial L i b| + |uRate L b * spatial L i b| ≤ B * flowLambda L b ^ (c ce) := by
      unfold spatial
      rw [Real.toNNReal_coe]
      exact cr
    exact forcing hl h.lam h.small (hp'.trans (by norm_num)) hur hg' cr' sc
  have hb : Post L T β := ⟨hβ,hs,hT⟩
  have hlam := (reg β hb).lam
  refine ⟨ell hr, ?_, fun i hi => ⟨Auxiliary1051.sigma hr i.val, ?_⟩⟩
  · intro s hsub he
    exact (damping hL H.1 hc₀ hν hb (reg β hb) (hw β hb).2.2.2.2 hsub he).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlam.le _))
  have hv := data.bound hr hrR i hi β hb
  unfold spatial at hv
  rw [Real.toNNReal_coe] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlam.le _))

end Z6
