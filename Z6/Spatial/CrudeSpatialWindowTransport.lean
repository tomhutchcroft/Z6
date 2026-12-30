module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumePairMomentUpperAux
import Z6.Evolution.FutureVolumeSprinklingAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Foundations.FlowVariables
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Crude spatial window and transport -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The integral of the Jacobian for the change to flow time. -/
private theorem integral_flow_speed {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (hs : 0 < s) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    IntervalIntegrable (fun b => flowG L b * chiReal L b) volume (s : ℝ) t ∧
      (∫ b in (s : ℝ)..(t : ℝ), flowG L b * chiReal L b) = flowTime L t - flowTime L s := by
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hdomain (b : ℝ) (hb : b ∈ Icc (s : ℝ) (t : ℝ)) :
      0 < b ∧ ENNReal.ofReal b < criticalIntensity L :=
    ⟨(NNReal.coe_pos.mpr hs).trans_le hb.1, (ENNReal.ofReal_le_ofReal hb.2).trans_lt ht'⟩
  have hderiv (b : ℝ) (hb : b ∈ Icc (s : ℝ) (t : ℝ)) :
      HasDerivAt (flowTime L) (flowG L b * chiReal L b) b := by
    obtain ⟨hb₀, hbcrit⟩ := hdomain b hb
    have hd := ((Auxiliary269.analyticOnNhd_chiReal L b ⟨hb₀, hbcrit⟩).differentiableAt.hasDerivAt).log
      (chiReal_pos hbcrit).ne'
    change HasDerivAt (flowTime L) _ b at hd
    have heq : deriv (flowTime L) b = flowG L b * chiReal L b := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hb₀), derivWithin_flowTime hb₀.le hbcrit]
    rw [← heq, hd.deriv]
    exact hd
  have hcont : ContinuousOn (fun b => flowG L b * chiReal L b) (Icc (s : ℝ) (t : ℝ)) := by
    have hc : ContinuousOn (chiReal L) (Icc (s : ℝ) (t : ℝ)) :=
      fun b hb => (Auxiliary269.analyticOnNhd_chiReal L b (hdomain b hb)).continuousAt.continuousWithinAt
    have hd : ContinuousOn (deriv (chiReal L)) (Icc (s : ℝ) (t : ℝ)) :=
      fun b hb => ((Auxiliary269.analyticOnNhd_chiReal L).deriv b
        (hdomain b hb)).continuousAt.continuousWithinAt
    refine (hd.div hc fun b hb => (chiReal_pos (hdomain b hb).2).ne').congr ?_
    intro b hb
    have hχ := chiReal_pos (hdomain b hb).2
    change flowG L b * chiReal L b = deriv (chiReal L) b / chiReal L b
    rw [flowG_eq_deriv L (hdomain b hb).1]
    field_simp
  have hint : IntervalIntegrable (fun b => flowG L b * chiReal L b) volume (s : ℝ) t :=
    hcont.intervalIntegrable_of_Icc hst'
  rw [← uIcc_of_le hst'] at hderiv
  exact ⟨hint, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint⟩

/-- Convert the rooted-law seminorm into the volume-biased second moment. -/
private theorem volumeBiased_square_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (e : Finset (Fin 6 → ℤ) → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (h : eLpNorm (fun p => finLift e p.1) 2 (rootedLaw L β) ≤ ENNReal.ofReal B) :
    volumeBiased L β (finLift fun A => ENNReal.ofReal (e A ^ 2)) ≤
      ENNReal.ofReal (B ^ 2) := by
  let f : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ := fun p => finLift e p.1
  have hf := (Auxiliary257.aemeasurable_rootedLaw L β f).aestronglyMeasurable
  have hnorm := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hf
  have hnorm' : eLpNorm f 2 (rootedLaw L β) ^ (2 : ℕ) =
      ∫⁻ p, ‖f p‖ₑ ^ (2 : ℕ) ∂rootedLaw L β := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using hnorm
  rw [← Auxiliary257.lintegral_fst_rootedLaw hβ, ENNReal.ofReal_pow hB]
  refine (le_of_eq (lintegral_congr_ae ?_)).trans (hnorm'.symm.trans_le (pow_le_pow_left' h 2))
  filter_upwards [Auxiliary257.ae_rootedLaw_finite L β] with p hp
  dsimp only [f]
  rw [← hp.coe_toFinset]
  simp only [finLift_coe, ← ofReal_norm, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

set_option linter.unusedVariables false in
/-- **Window and transport bounds.** Under SH, for a window factor `κ = 1` or `κ = 2`, at a time `t`
of the stopped history, with `d = λ(t)`, `s = t - κ log(1/d)`, `h = t - s` and `G = G(s)`: `s` lies
in the history (`s ≥ s₀/2`, `βs ≤ βt`); the first pair marginal at `s` is `(1 + e) dP̂_s` with `e =
D₁(s) - 1`, `‖e‖₂ ≤ √(2d)` and `D₁ ≤ G⁻¹`; and `X = H_0 - 1` has `‖X‖₂ ≤ C h √(d/G)` and `‖X‖_∞ ≤
C/G`. Both windows are used later. -/
theorem crude_spatial_window_transport_of_inputs
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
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
          (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_future_volume_transport : ∀ (κ : ℝ) (hκ : κ < 1),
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
    (κ : ℕ) (hκ : κ = 1 ∨ κ = 2)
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
  classical
  have hκ₀ : 0 ≤ (κ : ℝ) := by
    rcases hκ with rfl | rfl <;> norm_num
  obtain ⟨c, _, Ct, _, Cw, _, Ca, _, N, hwindow⟩ :=
    h_stopped_scale_window κ 1 hκ₀ one_pos δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Cvol, hCvol, hvol⟩ := h_future_volume_transport (1 / 2) (by norm_num)
  let C := max 3 (Cvol * Real.sqrt 2)
  refine ⟨C, max N (max 1 ⌈40 * c₀⁻¹⌉₊), ?_⟩
  intro L hL T hhistory βt hβt ht₀ htT βs hs
  have hN : N ≤ L := (le_max_left _ _).trans hL
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLc : ⌈40 * c₀⁻¹⌉₊ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hmean (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
      volumeBiasedReal L b (finLift (attachRate L b 1)) = 1 :=
    (h_moment_generator L hL₁ b hb).2.1
  obtain ⟨_, hwindow, hhistory_bounds⟩ := hwindow L hN T hhistory
  obtain ⟨_, _, _, hcompare, b, hbt, hb₀, hbtime⟩ := hwindow βt hβt ht₀ htT
  have hb : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hbt).trans_lt hβt
  have hbtime_pos : 0 < flowTime L b := by
    linarith only [hb₀, Auxiliary269.one_le_entryS0 hL₁]
  have hs_eq : βs = b :=
    Auxiliary64.eq_of_flowTime_eq hL₁ hmean hb (hbtime_pos.trans_eq (hbtime.trans hs.symm))
      (hs.trans hbtime.symm)
  subst b
  let d := flowLambda L βt
  let h := (κ : ℝ) * Real.log (1 / d)
  have hgap : flowTime L βt - flowTime L βs = h := by
    change flowTime L βs = flowTime L βt - h at hs
    linarith only [hs]
  have hsub (b : ℝ≥0) (hbt' : b ≤ βt) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hbt').trans_lt hβt
  have htime₀ (b : ℝ≥0) (hsb : βs ≤ b) (hbt' : b ≤ βt) :
      entryS0 L / 2 ≤ flowTime L b :=
    hb₀.trans (Auxiliary269.time_mono hsb (susceptibility_lt_top (hsub b hbt')).ne)
  have htimeT (b : ℝ≥0) (hbt' : b ≤ βt) : flowTime L b ≤ T :=
    (Auxiliary269.time_mono hbt' (susceptibility_lt_top hβt).ne).trans htT
  have hhalf (b : ℝ≥0) (hsb : βs ≤ b) (hbt' : b ≤ βt) : (1 / 2 : ℝ) ≤ b :=
    (hhistory_bounds b (hsub b hbt') (htime₀ b hsb hbt') (htimeT b hbt')).1
  have hspos : 0 < βs := NNReal.coe_pos.mp (by linarith only [hhalf βs le_rfl hbt])
  have hG (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
      0 < flowG L b ∧ flowG L b ≤ 1 :=
    let hbds := Auxiliary2967.flow_bounds hL₁ hb (hmean b hb)
    ⟨hbds.1, hbds.2.1⟩
  have hGs := (hG βs hb).1
  have hχs := chiReal_pos (show ENNReal.ofReal (βs : ℝ) < criticalIntensity L by simpa using hb)
  have hlambda (b : ℝ≥0) (hsb : βs ≤ b) (hbt' : b ≤ βt) :
      flowLambda L b ≤ 2 * d := by
    apply (hcompare b hbt' ?_).1
    change flowTime L βt - flowTime L b ≤ h
    rw [← hgap]
    have hmono := Auxiliary269.time_mono hsb (susceptibility_lt_top (hsub b hbt')).ne
    linarith only [hmono]
  have hη (b : ℝ≥0) (hsb : βs ≤ b) (hbt' : b ≤ βt) :
      eta1 L b ≤ ENNReal.ofReal (2 * d) := by
    have hpb := (hhistory.1.2.2.2 b b.coe_nonneg (by simpa using hsub b hbt')
      (htime₀ b hsb hbt') (htimeT b hbt')).2.2.2.1
    rw [Real.toNNReal_coe] at hpb
    exact (le_self_add.trans le_self_add).trans
      (hpb.trans (ENNReal.ofReal_le_ofReal (hlambda b hsb hbt')))
  have hnonneg : 0 ≤ h := by
    rw [← hgap]
    exact sub_nonneg.mpr (Auxiliary269.time_mono hbt (susceptibility_lt_top hβt).ne)
  obtain ⟨hβt_half, hdupper⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hhistory hβt ht₀ htT
  have hd : 0 < d :=
    flowLambda_pos hL₁ (by linarith only [hβt_half]) (by simpa using hβt)
  have h20d : 20 * d ≤ 1 / 2 := by
    have hcount : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL₁
    have hLcount : L ≤ rangeCount L := by
      have := two_mul_le_rangeCount L
      omega
    have hlarge : 40 * c₀⁻¹ ≤ (rangeCount L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hLc.trans hLcount)
    change d ≤ _ at hdupper
    rw [entryJ, ← div_eq_mul_inv] at hdupper
    have hsmall : d ≤ 1 / 40 := hdupper.trans (by
      apply (div_le_iff₀ hcount).mpr
      linarith only [hlarge])
    linarith only [hsmall]
  -- The provisional slope bound applies to the entire window, including its entry portion.
  have hrate (b : ℝ≥0) (hsb : βs ≤ b) (hbt' : b ≤ βt) : |gRate L b| ≤ 1 / 2 := by
    have hpb := (hhistory.1.2.2.2 b b.coe_nonneg (by simpa using hsub b hbt')
      (htime₀ b hsb hbt') (htimeT b hbt')).1
    have hLambdaPos : 0 < flowLambda L b :=
      flowLambda_pos hL₁ (by linarith only [hhalf b hsb hbt']) (by simpa using hsub b hbt')
    have hδ : δ ≤ 1e-5 := hhistory.1.2.1
    have hratio : |gRate L b / flowLambda L b| ≤ 10 := by
      obtain ⟨hl, hu⟩ := abs_le.mp hpb
      exact abs_le.mpr ⟨by linarith only [hl, hδ], by linarith only [hu, hδ]⟩
    rw [abs_div, abs_of_pos hLambdaPos, div_le_iff₀ hLambdaPos] at hratio
    exact hratio.trans ((by linarith only [hlambda b hsb hbt'] :
      10 * flowLambda L b ≤ 20 * d).trans h20d)
  refine ⟨hb₀, hbt, ?_, ?_, ?_, ?_, ?_⟩
  · intro F
    have hpair := (h_moment_generator L hL₁ βs hb).2.2.1 (finLift F)
    have hden : 0 < flowG L βs * chiReal L βs ^ 2 := mul_pos hGs (sq_pos_of_pos hχs)
    have heq :
        rootBracket L βs (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                F A') (B : Set (Fin 6 → ℤ))) A) =
        rootBracket L βs (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              finLift F A) := by
      unfold rootBracket
      apply lintegral_congr_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
      congr 1
      refine tsum_congr fun B => ?_
      obtain ⟨x, hx⟩ := B.property.1
      have hB : (B : Set (Fin 6 → ℤ)).Finite := hx ▸ hω x
      simp only [finLift, dite_eq_left (hω 0), dite_eq_left hB]
    rw [heq, hpair, mul_comm (ENNReal.ofReal _),
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hden).ne' ENNReal.ofReal_ne_top]
    refine Auxiliary257.volumeBiased_congr hb fun A hA _ => ?_
    rw [← hA.coe_toFinset]
    simp only [finLift_coe]
  · simpa only [eta1, hmean βs hb] using hη βs le_rfl hbt
  · exact fun A _ => Auxiliary49.attachRate_one_le_inv_flowG hL₁ hb hGs A
  · let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
    let speed := fun b : ℝ => flowG L b * chiReal L b
    obtain ⟨hJi, _, hnorm⟩ := ((hvol L hL₁ βs βt hbt hβt).2.2.2.2.2 hrate).2.2
    change IntervalIntegrable J volume (βs : ℝ) βt at hJi
    change eLpNorm (fun p => finLift (fun A => (seedSpatialMoment L βs βt 0 A).toReal - 1) p.1)
      2 (rootedLaw L βs) ≤ ENNReal.ofReal
        (Cvol * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)) at hnorm
    obtain ⟨hspeedi, hspeedint⟩ := integral_flow_speed hbt hspos hβt
    have hJbound : (∫ b in (βs : ℝ)..(βt : ℝ), J b) ≤ Real.sqrt (2 * d) * h := by
      calc
        _ ≤ ∫ b in (βs : ℝ)..(βt : ℝ), Real.sqrt (2 * d) * speed b := by
          apply intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hbt)
            hJi (hspeedi.const_mul _)
          intro b hb'
          let x := b.toNNReal
          have hx : (x : ℝ) = b := Real.coe_toNNReal _ (βs.coe_nonneg.trans hb'.1)
          have hsx : βs ≤ x := NNReal.coe_le_coe.mp (hx.symm ▸ hb'.1)
          have hxt : x ≤ βt := NNReal.coe_le_coe.mp (hx.symm ▸ hb'.2)
          have hη' : (eta1 L x).toReal ≤ 2 * d := by
            have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hη x hsx hxt)
            rwa [ENNReal.toReal_ofReal (by positivity)] at hle
          have hspeed : 0 ≤ speed b := by
            change 0 ≤ flowG L b * chiReal L b
            rw [← hx]
            exact mul_nonneg (hG x (hsub x hxt)).1.le
              (chiReal_pos (by simpa using hsub x hxt)).le
          dsimp only [J]
          rw [mul_comm (Real.sqrt (2 * d))]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hη') hspeed
        _ = _ := by rw [intervalIntegral.integral_const_mul, hspeedint, hgap]
    apply volumeBiased_square_le hb _ (by
      change 0 ≤ C * h * Real.sqrt (d / flowG L βs)
      have : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
      positivity)
    refine hnorm.trans (ENNReal.ofReal_le_ofReal ?_)
    change _ ≤ C * h * Real.sqrt (d / flowG L βs)
    calc
      _ ≤ Cvol * (Real.sqrt (2 * d) * h) / Real.sqrt (flowG L βs) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJbound hCvol.le)
          (Real.sqrt_nonneg _)
      _ = (Cvol * Real.sqrt 2) * h * Real.sqrt (d / flowG L βs) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div hd.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg) (Real.sqrt_nonneg _)
  · intro A hA
    -- The sprinkling estimate controls each fixed seed.
    have hscalar :
        chiReal L βs / chiReal L βt + chiReal L βs * ((βt : ℝ) - βs) ≤
          3 / flowG L βs := by
      have hbound := Auxiliary53.scalar_bound_pos (show (1 / 2 : ℝ) < 1 by norm_num)
        hspos hbt hβt (fun b _ hbt' => (hG b (hsub b hbt')).1) (hG βs hb).2 hrate
      norm_num at hbound ⊢
      exact hbound
    have hfin := (Auxiliary64.seed_zero_lt_top hL₁ hbt hβt hA).ne
    have hbound := (Auxiliary64.seed_zero_real_le hL₁ hbt hβt hA).trans hscalar
    have hC : (3 : ℝ) ≤ C := le_max_left _ _
    have hCdiv : (3 : ℝ) / flowG L βs ≤ C / flowG L βs :=
      div_le_div_of_nonneg_right hC hGs.le
    have hone : 1 ≤ C / flowG L βs := (le_div_iff₀ hGs).mpr (by
      linarith only [(hG βs hb).2, hC])
    constructor
    · rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal (hbound.trans (hCdiv.trans (by linarith)))
    · rw [ENNReal.ofReal_eq_zero.mpr (by linarith only [hone])]
      exact zero_le

end Z6

end
