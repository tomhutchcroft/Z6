module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Combinatorics.PivotalOrder
import Z6.Assembly.PhiBounds
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ClockTestedTwoContactBlockProfileAux

/-! # A clock test on the middle cluster of a two-contact block -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
open Auxiliary738

/-- Conditional on the genuine path identity, derivative and thinning profiles, tested path comparison
and stopped cycle attachment profiles. -/
theorem clock_tested_two_contact_block_profile_of_inputs
    (h_clock_genuine_two_contact_path_identity :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ₀ : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (θ : UnitAddTorus (Fin 6)) (z : ℝ) (hz : 0 < z) (hzn : z ≤ clockScale L β),
      let χ := chiReal L β
      let G := flowG L β
      let n := clockScale L β
      let graph := ContactGraph.path 2 false
      let a : Fin 3 → ℕ := ![1, 0, 1]
      let phase := fun (v : (i : Fin 3) → Fin (a i) → Site) =>
        mFourier (v (2 : Fin 3) ⟨0, by decide⟩ - v (0 : Fin 3) ⟨0, by decide⟩) θ
      let component (part : ℂ → ℝ) :=
        exposureG L β graph (0 : Fin 3) a (fun η _ ℓ v =>
          ENNReal.ofReal (clockTest n z (pivotalDist (η (1 : Fin 3))
            (ℓ (0 : Fin 2)).2 (ℓ (1 : Fin 2)).1)) * ENNReal.ofReal (part (phase v)))
      let genuine := ((component Complex.re - component (fun w => -w.re) : ℝ) : ℂ) +
        Complex.I * ((component Complex.im - component (fun w => -w.im) : ℝ) : ℂ)
      let test (x : Site) (ω : Bond → Bool) := clockTest n z (pivotalDist ω 0 x)
      let terms (x : Site) :=
        ((∫ ω in {ω | x ∈ cluster ω 0}, test x ω ∂percolationMeasure L β : ℝ) : ℂ) *
          mFourier x θ
      let τhat (b : ℝ) := chiReal L b * phi L b.toNNReal θ
      let pathMass := exposureSum L β graph (0 : Fin 3)
        (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
        (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
      pathMass < ⊤ ∧
      (∀ x, IntegrableOn (test x) {ω | x ∈ cluster ω 0} (percolationMeasure L β)) ∧
      Summable terms ∧ DifferentiableAt ℝ τhat (β : ℝ) ∧
      (z : ℂ) ^ 2 * genuine =
        ((z * deriv τhat (β : ℝ) / (G * χ ^ 2) - phi L β θ : ℝ) : ℂ) +
          (∑' x, terms x) / (χ : ℂ))
    (h_clock_two_point_intensity_derivative_profile :
      ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c > (0 : ℝ), ∀ M_B : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ θ : UnitAddTorus (Fin 6),
          torusFreqNorm θ * corrLength L β ≤ flowLambda L β ^ (-(1 / 1000000 : ℝ)) →
          let τhat (b : ℝ) := chiReal L b * phi L b.toNNReal θ
          DifferentiableAt ℝ τhat (β : ℝ) ∧
          |deriv τhat (β : ℝ) / (flowG L β * chiReal L β ^ 2) -
            F22.psiAtFrequency L β θ ^ 2| ≤ C * flowLambda L β ^ c)
    (h_clock_thinned_two_point_profile :
      ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ e₀ > (4 / 1000000 : ℝ), ∀ M_B : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryStanding L δ (max 2 M_B) c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            ∀ (z : ℝ) (k : EuclideanSpace ℝ (Fin 6)), 0 ≤ z →
              z ≤ flowLambda L β ^ (-(1 / 10 : ℝ)) →
              ‖k‖ * corrLength L β ≤ flowLambda L β ^ (-(1 / 1000000 : ℝ)) →
              open Classical in
              let f (x : Site) (ω : Bond → Bool) : ℝ :=
                if x ∈ cluster ω 0 then clockTest (clockScale L β) z (pivotalDist ω 0 x) else 0
              let term (x : Site) :=
                F16.latticePhase k x * ((∫ ω, f x ω ∂percolationMeasure L β) : ℂ)
              let fₖ := (∑' x, term x) / (chiReal L β : ℂ)
              0 < chiReal L β ∧ 0 < flowLambda L β ∧ z < clockScale L β ∧
              (∀ x, Integrable (f x) (percolationMeasure L β)) ∧ Summable term ∧
              ‖fₖ - (1 / (1 + z + (‖k‖ * corrLength L β) ^ 2 / 12) : ℝ)‖ ≤
                C * flowLambda L β ^ e₀ * (1 + z) ^ 2)
    (h_middle_cluster_tested_path_comparison :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
      ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let graph := ContactGraph.path 2 false
          let a : Fin 3 → ℕ := ![1, 0, 1]
          ∀ (θ : UnitAddTorus (Fin 6))
            (f : Set (Fin 6 → ℤ) → Set Bond → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0),
            Measurable (fun s : Set (Fin 6 → ℤ) × Set Bond × (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
              f s.1 s.2.1 s.2.2.1 s.2.2.2) → (∀ E b x y, f E b x y ≤ 1) →
            let test := fun (η : Bond → Bool) (E : Set (Fin 6 → ℤ)) x y =>
              f E {e : Bond | η e = true ∧ ∀ v ∈ e.1, v ∈ E} x y
            let X := fourierMark θ
            let B := markedBlock L β (fun η E x y => (test η E x y : ℂ))
            let component := fun (part : ℂ → ℝ) =>
              exposureG L β graph (0 : Fin 3) a (fun η A ℓ v =>
                (test (η (1 : Fin 3)) (A (1 : Fin 3)) (ℓ (0 : Fin 2)).2 (ℓ (1 : Fin 2)).1 : ℝ≥0∞) *
                  ENNReal.ofReal (part (mFourier (v (2 : Fin 3) ⟨0, by decide⟩ - v (0 : Fin 3) ⟨0, by decide⟩) θ)))
            let genuine := ((component Complex.re - component (fun z => -z.re) : ℝ) : ℂ) +
              Complex.I * ((component Complex.im - component (fun z => -z.im) : ℝ) : ℂ)
            let err := lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) + (boundaryMass L β).toReal
            Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
              conj (X (cluster ω 0)) * B X (cluster ω 0)) (percolationMeasure L β) ∧
            ‖clusterInner L β X (B X) - genuine‖ ≤ err ∧ err ≤ C₀ * flowLambda L β ^ (3 / 5 : ℝ))
    (h_stopped_cycle_attachment_profiles :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      open Classical in
      let Mark := Set (Fin 6 → ℤ) → ℂ
      let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
      let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
        ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
      let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
      let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
        (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
      let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
      let d := flowLambda L β
      let Ω := d ^ (-(1 / 1000000 : ℝ))
      (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
      let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
      let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
      let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
        ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
      let u := normalizedMark L β θ
      let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
      (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
        (rootedLaw L β)) ∧
      Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      err β θ < ⊤ ∧ Φ β < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| +
         |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
         |(Φ β).toReal / phi L β θ ^ 2 - 1 - 2 * ψ β θ| + (err β θ).toReal ≤ C * d ^ (2 / 100000 : ℝ) ∧
      ‖p 1 - (ψ β θ : ℂ)‖ + ‖p 2 - (ψ β θ * (1 + 2 * ψ β θ) : ℝ)‖ ≤ C * d ^ (2 / 100000 : ℝ) ∧
      markVariance L β θ ≤ ENNReal.ofReal (C * d ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
      (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
      (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
      let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
        (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
      Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
        (rootedLaw L β) ∧
      ‖Q β - (∏ i, ψ β (k i) : ℝ)‖ ≤ C * d ^ (2 / 100000 : ℝ)) ∧
      let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
        twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
      let Δ (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b
      square β < ⊤ ∧ |Δ β / flowLambda L β - 1| ≤ C * d ^ (1 / 4000000 : ℝ))
    (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ e > (0 : ℝ), ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ θ : UnitAddTorus (Fin 6),
        let lam := flowLambda L β
        torusFreqNorm θ * corrLength L β ≤ lam ^ (-(1 / 1000000 : ℝ)) →
        let ψ := F22.psiAtFrequency L β θ
        let u := normalizedMark L β θ
        ∀ z : ℝ, z ∈ Set.Ioc 0 (1 / 2) ∨ z ∈ Set.Icc 1 (lam ^ (-(1 / 10 : ℝ))) →
          let B := markedBlock L β (fun η _ x y => clockTest (clockScale L β) (z : ℂ)
            (pivotalDist η x y))
          let target : ℂ := (ψ ^ 2 * clockRadialKernel z ψ : ℝ)
          Integrable (fun ω =>
            let A := cluster ω 0
            ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (u A) * B u A) (percolationMeasure L β) ∧
          (z ∈ Set.Ioc 0 (1 / 2) → ‖clusterInner L β u (B u) - target‖ ≤
            C * lam ^ e / z ^ 2) ∧
          (z ∈ Set.Icc 1 (lam ^ (-(1 / 10 : ℝ))) →
            ‖clusterInner L β u (B u) - target‖ ≤ C * lam ^ e) := by
  obtain ⟨_, _, derivative⟩ := h_clock_two_point_intensity_derivative_profile
    Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨e, he, thin⟩ := h_clock_thinned_two_point_profile
    Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨2 / 1000000, by norm_num, ?_⟩
  intro M
  obtain ⟨td, htd, hd⟩ := derivative M
  obtain ⟨tb, htb, hb⟩ := thin M
  obtain ⟨ta, hta, ha⟩ := h_stopped_cycle_attachment_profiles
    Cb CopAbs δ (max 2 M) c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min td (min tb ta), lt_min htd (lt_min htb hta), ?_⟩
  intro τ hτ hτ' klook h r N Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform
    Ccut Cpair Ctail Cpiv Csrc Ctr Csplit Cenv order ho
  obtain ⟨htd', ht'⟩ := le_min_iff.mp hτ'
  obtain ⟨htb', hta'⟩ := le_min_iff.mp ht'
  obtain ⟨_, _, Ld, hder⟩ := hd τ hτ htd' klook order h r N Re ae radius threshold cut
    CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Ctr Csplit Cenv ho
  obtain ⟨B, hB, Lb, hthin⟩ := hb τ hτ htb' klook h r N Re ae radius threshold cut
    CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Ctr Csplit Cenv order ho
  obtain ⟨A, hA, La, hatt⟩ := ha τ hτ hta' klook order h r N Re ae radius threshold cut
    CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Ctr Csplit Cenv ho
  obtain ⟨C, hC, Lc, hcomp⟩ :=
    h_middle_cluster_tested_path_comparison δ (max 2 M) c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Lj, hj⟩ := Auxiliary269.exists_entryJ_small hc₀ zero_lt_one
  refine ⟨10 * (A + B + C) * (A + 2), by positivity, 1 + Ld + Lb + La + Lc + Lj, ?_⟩
  intro L hL T H S β hβ hs ht θ lam hθ ψ u z hzr block target
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨hhalf, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL₁ H.1 hβ hs ht
  have hpos : 0 < (β : ℝ) := lt_of_lt_of_le (by norm_num) hhalf
  have hl : 0 < flowLambda L β := flowLambda_pos hL₁ hpos (by simpa using hβ)
  have hl' : flowLambda L β ≤ 1 := hlam.trans (hj L (by omega) hL₁)
  have hw : 0 ≤ torusFreqNorm θ * corrLength L β :=
    mul_nonneg (by unfold torusFreqNorm; positivity) (corrLength_nonneg _ _)
  have hz : 0 < z := hzr.elim (fun h => h.1) (fun h => zero_lt_one.trans_le h.1)
  have hz' : z ≤ flowLambda L β ^ (-(1 / 10 : ℝ)) := by
    rcases hzr with h | h
    · exact h.2.trans ((show (1 : ℝ) / 2 ≤ 1 by norm_num).trans
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl' (by norm_num)))
    · exact h.2
  obtain ⟨_, hp', hx, hy⟩ := phi_bounds hL₁ hβ θ
  have hp := hx.trans_le hy
  -- Use the attachment ratio to quantify the derivative on the entire ball.
  have hdiff := (hder L (by omega) T H S β hβ hs ht θ hθ).1
  obtain ⟨-, hσ, -, -, hprof, -⟩ := (hatt L (by omega) T H β hβ hs ht).1 θ
    (hθ.trans (le_mul_of_one_le_left (hw.trans hθ) (by norm_num)))
  have hratio := (le_add_of_nonneg_right (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hprof))
  simp only [Real.toNNReal_coe] at hratio
  rw [← deriv_eq hL₁ hβ hpos θ hdiff hσ] at hratio
  -- Lift to Euclidean frequency and use the same phase and integral convention.
  obtain ⟨k, hkn, hk⟩ := frequency θ
  obtain ⟨-, -, hn, -, -, hf⟩ := hthin L (by omega) T H S β hβ hs ht z k hz.le hz'
    (by rw [hkn]; exact hθ)
  simp only [integral_complex_ofReal] at hf
  rw [term_eq hk, hkn] at hf
  have hid := (h_clock_genuine_two_contact_path_identity L hL₁ β (NNReal.coe_pos.mp hpos)
    hβ θ z hz hn.le).2.2.2.2
  dsimp only at hid
  rw [mul_div_assoc z] at hid
  -- Restrict the test to internal bonds both in the block and in the exposure.
  obtain ⟨hint, hpath, herr⟩ := hcomp L (by omega) T H.1 β hβ hs ht θ
    (contactTest (clockScale L β) z) (measurable_contactTest _ _) (test_le hz hn.le)
  have hblock := block_eq L β hz hn.le
  have hexp := exposure_eq L β hz hn.le θ
  unfold internalTest at hblock hexp
  simp only [hblock] at hint hpath
  simp only [hexp, hexp (fun w => -w.re), hexp (fun w => -w.im)] at hpath
  obtain ⟨hi, heq⟩ := Auxiliary738.normalize _ hp hint
  refine ⟨hi, ?_⟩
  unfold target ψ block u
  rw [heq, psi_eq]
  exact estimates hl hl' hw hθ hz hp hp' hA hB hC he hratio hf (hpath.trans herr) hid

end Z6
