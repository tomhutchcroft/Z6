module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec2
public import Z6.Spatial.CrudeSpatialWindowTransport
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.FutureVolumeTransport

/-!
# Assembly of the crude spatial window and transport bounds

Apply the conditional window and transport theorem to its three proved inputs.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem stoppedScaleWindowInput :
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
        nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a) := by
  intro W a hW ha δ M c₀ K K' hc₀ hc₀1
  exact Z6.stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1

private theorem momentGeneratorInput :
    ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      (∀ k : ℕ, 1 ≤ k →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
          ((rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
          (Set.Ici 0) β) ∧
      volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f A) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f B) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      vRate L β = 3 * vbCov L β (attachRate L β 1)
        (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))) := by
  intro L hL β hβ
  exact @Z6.moment_generator L hL β hβ

private theorem futureVolumeTransportInput :
    ∀ (κ : ℝ) (_hκ : κ < 1),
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
          ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))) := by
  intro κ hκ
  exact Z6.future_volume_transport κ hκ

set_option linter.unusedVariables false in
/-- **Window and transport bounds.** Under SH, for a window factor `κ ∈ {1, 2}`, at a time `t` of
the stopped history, with `d = λ(t)`, `s = t - κ log(1/d)`, `h = t - s` and `G = G(s)`: `s` lies in
the history (`s ≥ s₀/2`, `βs ≤ βt`); the first pair marginal at `s` is `(1 + e) dP̂_s` with `e =
D₁(s) - 1`, `‖e‖₂ ≤ √(2d)` and `D₁ ≤ G⁻¹`; and `X = H_0 - 1` has `‖X‖₂ ≤ C h √(d/G)` and `‖X‖_∞ ≤
C/G`. Both windows are used later. -/
theorem crude_spatial_window_transport (κ : ℕ) (hκ : κ = 1 ∨ κ = 2)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - κ * Real.log (1 / flowLambda L βt) →
        entryS0 L / 2 ≤ flowTime L βs ∧ βs ≤ βt ∧
        (∀ F : Finset (Fin 6 → ℤ) → ℝ≥0∞,
          (rootBracket L βs (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                    F A') (B : Set (Fin 6 → ℤ))) A) /
            ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) =
            volumeBiased L βs (finLift fun A =>
              ENNReal.ofReal (attachRate L βs 1 A) * F A)) ∧
        volumeBiased L βs (finLift fun A => ENNReal.ofReal ((attachRate L βs 1 A - 1) ^ 2)) ≤
          ENNReal.ofReal (2 * flowLambda L βt) ∧
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L βs 1 A ≤ (flowG L βs)⁻¹) ∧
        volumeBiased L βs (finLift fun A =>
            ENNReal.ofReal (((seedSpatialMoment L βs βt 0 A).toReal - 1) ^ 2)) ≤
          ENNReal.ofReal ((C * (κ * Real.log (1 / flowLambda L βt)) * Real.sqrt (flowLambda L βt / flowG L βs)) ^ 2) ∧
        ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          seedSpatialMoment L βs βt 0 A ≤ ENNReal.ofReal (1 + C / flowG L βs) ∧
            ENNReal.ofReal (1 - C / flowG L βs) ≤ seedSpatialMoment L βs βt 0 A := by
  exact crude_spatial_window_transport_of_inputs stoppedScaleWindowInput momentGeneratorInput
    futureVolumeTransportInput κ hκ δ M c₀ K K' hc₀ hc₀1

end Z6
