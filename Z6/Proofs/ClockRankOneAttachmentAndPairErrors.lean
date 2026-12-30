module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Foundations.FlowVariables
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Rank-one clock attachment and pair errors

The scalar estimate comes from the path-error input and the pair estimate from the two-end deficit
input.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6

/-- The entry coupling bound persists because the stopped derivative of λ is nonpositive. -/
private theorem rankOne_stopped_lambda_bounds {L : ℕ} {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (hL : 1 ≤ L) (hsmall : c₀⁻¹ * entryJ L ≤ 1) (history : EntryHistory L δ M c₀ K K' T)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (hT : flowTime L β ≤ T) :
    0 < flowLambda L β ∧ flowLambda L β ≤ 1 := by
  obtain ⟨b₀, hb₀, hb₀β, htime₀⟩ := Auxiliary269.exists_entry_time hL hβ hs
  have hb₀pos : 0 < b₀ := by linarith only [hb₀]
  have hβcrit : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hxcrit (x : ℝ) (hx : x ∈ Icc b₀ (β : ℝ)) :
      ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβcrit
  have hxpos (x : ℝ) (hx : x ∈ Icc b₀ (β : ℝ)) : 0 < x := hb₀pos.trans_le hx.1
  have hdiff (x : ℝ) (hx : x ∈ Icc b₀ (β : ℝ)) :
      DifferentiableAt ℝ (flowLambda L) x := by
    have hspos := flowS_pos hL (hxpos x hx) (hxcrit x hx)
    unfold flowLambda
    exact (((Auxiliary645.differentiableAt_flowV (hxpos x hx) (hxcrit x hx)).pow 2).div
      ((Auxiliary645.differentiableAt_flowS (hxpos x hx) (hxcrit x hx)).pow 3)
      (pow_ne_zero _ hspos.ne')).const_mul continuumC4
  have hanti : AntitoneOn (flowLambda L) (Icc b₀ (β : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hdiff x (interior_subset hx)).differentiableWithinAt
    · intro x hx
      have hxI := interior_subset hx
      have hp := hxpos x hxI
      have hc := hxcrit x hxI
      have hsx : entryS0 L / 2 ≤ flowTime L x := by
        have hle := Auxiliary269.flowTime_mono_real hb₀pos.le hxI.1 hc
        linarith only [hle, htime₀, Auxiliary269.one_le_entryS0 hL]
      have hxT := (Auxiliary269.flowTime_mono_real hp.le hxI.2 hβcrit).trans hT
      have hr := (abs_le.mp (history.1.2.2.2 x hp.le hc hsx hxT).2.2.1).2
      have hrate : timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 ≤ 0 := by
        linarith only [hr, history.1.2.1]
      have hLambda := flowLambda_pos hL hp hc
      have hdx := (div_le_iff₀ (sq_pos_of_pos hLambda)).mp hrate
      rw [zero_mul, Auxiliary755.timeDeriv_eq_deriv (flowLambda L) hp hc] at hdx
      have hsub : (x.toNNReal : ℝ≥0∞) < criticalIntensity L := by
        simpa only [ENNReal.ofReal] using hc
      have hG := Auxiliary243.flowG_pos hL hsub
      rw [Real.coe_toNNReal _ hp.le] at hG
      simpa only [div_le_iff₀ (mul_pos hG (chiReal_pos hc)), zero_mul] using hdx
  have hb₀mem : b₀ ∈ Icc b₀ (β : ℝ) := ⟨le_rfl, hb₀β⟩
  have hb₀coe : (b₀.toNNReal : ℝ) = b₀ := Real.coe_toNNReal _ hb₀pos.le
  have hb₀crit : (b₀.toNNReal : ℝ≥0∞) < criticalIntensity L := by
    simpa only [ENNReal.ofReal] using hxcrit b₀ hb₀mem
  have hentry := history.2 b₀.toNNReal hb₀crit
  rw [hb₀coe, htime₀] at hentry
  have hh : entryS0 L / 2 ≤ entryS0 L := by
    linarith only [Auxiliary269.one_le_entryS0 hL]
  have hstart := (hentry hh le_rfl).2.2.1
  exact ⟨flowLambda_pos hL (hb₀pos.trans_le hb₀β) hβcrit,
    (hanti hb₀mem ⟨hb₀β, le_rfl⟩ hb₀β).trans (hstart.trans hsmall)⟩

set_option linter.unusedVariables false in
/-- The rank-one clock error estimates, conditional on the uniform path-error and two-end deficit
bounds. -/
theorem clock_rank_one_attachment_and_pair_errors_of_inputs
    (h_uniform_deficit_path_error_reduction :
      ∀ (rankMax : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Space := EuclideanSpace ℝ (Fin 6)
        let G := flowG L β
        let χ := chiReal L β
        let gx := G * χ
        let ζ := zetaReal L β
        let μ := percolationMeasure L β
        let lam := flowLambda L β
        let θ (k : Space) : UnitAddTorus (Fin 6) := fun e =>
          ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
        let d (k : Space) (U : Finset Site) (u v : Site) :=
          ∑' z : Site, ∑' y : Site, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let q (m : ℕ+) (U : Finset Site) (u v : Site) := (offDeficit L β U 1 m u v : ℂ)
        let rH (k : Space) (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B =>
            let del := (∑' x : Site, (attachWeight L B x : ℂ) *
              phasedDeletionIncrement L β B U x (-k)) / (gx * B.card : ℝ)
            (B.card : ℂ) * (markResidual L β (θ (-k)) B - del) *
              phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
        let r (p m : ℕ+) (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B => (((B.card : ℝ) ^ (p : ℕ) * contactResidual L β 1 B U *
            momentDeletionIncrement L β U B m v : ℝ) : ℂ)) (clusterOff U ω u)
        let r₂ (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B => ((ζ * B.card * contactResidual L β 2 B U *
            momentDeletionIncrement L β U B 1 v : ℝ) : ℂ)) (clusterOff U ω u)
        let change (take : ℂ → ℂ) (U : Finset Site) (f : Finset Site → ℂ)
            (rate : Set Site → ℝ) :=
          ∫ ω, ∑' Y : clustersOff U ω, (rate Y.val : ℂ) *
            finLift (fun B => take (f (U ∪ B) - f U)) Y ∂μ
        let normTerm : ℂ → ℂ := fun z => (‖z‖ : ℂ)
        let bound := C * lam ^ c
        0 < gx ∧ 0 < ζ ∧
        clockRhoH L β / (gx * cycleUnitU L β 2) +
          clockRhoM L β / (gx * cycleUnitU L β 2 * ζ) ≤ bound ∧
        ∀ (n : ℕ) [NeZero n], n ≤ rankMax →
          let internal (U : Finset Site) (ω : Bond → Bool) := fun e : Bond =>
            if ∀ x ∈ e.val, x ∈ U then ω e else false
          let kernel (i : Fin n) (k : Space) (take : ℂ → ℂ) (chord : Bool)
              (w : (Bond → Bool) → Finset Site → Site → Site → Site → Site → ℝ≥0)
              (ω : Bond → Bool) (A : Fin n → Finset Site) : ℂ × ℂ × ℂ :=
            let U := pathUnion A
            let a := (A i).card
            let W (Y : Set Site) := (mergeRate L U Y).toReal
            let Wmk (Y : Set Site) := (mergeRate L (A i) Y).toReal * (Y.encard : ℝ≥0∞).toReal
            let cut := if chord then
                ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
              else 0
            let rule (u v : Site) : ℂ × ℂ × ℂ :=
              let first := (gx : ℂ) * (∫ η, take (rH k U u v η) + take (rH (-k) U v u η) ∂μ) +
                change take U (fun D => d k D u v) W - (cut : ℂ) * d k U u v
              let marked := (a : ℂ) * ((gx : ℂ) *
                (∫ η, take (r 1 1 U u v η) + take (r 1 1 U v u η) ∂μ) +
                change take U (fun D => q 1 D u v) W - (cut : ℂ) * q 1 U u v) +
                (gx * a : ℝ) * take ((contactResidual L β 1 (A i) (otherClustersUnion A i) : ℂ) * q 1 U u v) +
                change take U (fun D => q 1 D u v) Wmk
              let second := (gx : ℂ) * (∫ η, take (r 1 2 U u v η) + 2 * take (r 2 1 U v u η) +
                take (r₂ U v u η) ∂μ) + change take U (fun D => q 2 D u v) W -
                (cut : ℂ) * q 2 U u v
              (first, marked, second)
            ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0),
            ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
              (interaction L (u.val - b) * interaction L (v.val - c) * (w (internal U ω) U b c u v : ℝ)) •
                rule u v
          let terms (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) (ω : Bond → Bool) :=
            fun A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω (cluster ω 0)} =>
              (pathWeight L A.val).toReal • kern ω A.val
          let integrand (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) :=
            fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal)⁻¹ • ∑' A, terms kern ω A
          let normalized (e : ℂ × ℂ × ℂ) :=
            let unit := gx * cycleUnitU L β (n + 1)
            ‖e.1‖ / unit + ‖e.2.1‖ / (unit * ζ) + ‖e.2.2‖ / (unit * ζ)
          let estimate (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) :=
            (∀ᵐ ω ∂μ, Summable (terms kern ω)) ∧ Integrable (integrand kern) μ ∧
              normalized (∫ ω, integrand kern ω ∂μ) ≤ bound
          0 < cycleUnitU L β (n + 1) ∧
          ∀ (k : Space) (i : Fin n), ‖k‖ * corrLength L β ≤ 1 →
            estimate (kernel i k id true (fun _ _ _ _ _ _ => 1)) ∧
            estimate (kernel i k normTerm false (fun _ _ _ _ _ _ => 1)) ∧
            (n = 1 →
              ∀ w : (Bond → Bool) → Finset Site → Site → Site → Site → Site → ℝ≥0,
                (∀ F b c u v, Measurable fun ω => w ω F b c u v) →
                (∀ ω F b c u v, w ω F b c u v ≤ 1) →
                estimate (kernel i k id false w) ∧ estimate (kernel i k normTerm false w)))
    (h_two_end_deficit_and_path_chord_bounds :
      ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (n : ℕ) [NeZero n],
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let ζ := zetaReal L β
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let Md (m : ℕ+) (A F : Set Site) :=
          ENNReal.ofReal (finLift (fun A' => finLift (clockPairDeficit L β m A') F) A)
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let chord (m : ℕ+) (mark : (Fin n → Finset Site) → ℝ≥0∞) :=
          rootBracket L β fun ω K =>
            ∑' A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
              pathWeight L A.val * mark A.val *
                ENNReal.ofReal (pathEndDeficit L β (A.val 0) (A.val (Fin.rev 0))
                  (pathUnion A.val) 1 m) *
                ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), mergeRate L (A.val j) (A.val l)
        let unit := C * G * χ * cycleUnitU L β (n + 1) * lam ^ c
        pair (fun A F => Y A F * (Md 1 A F + Md 2 A F + (Z A + Z F) * Md 1 A F)) ≤
          ENNReal.ofReal (C * lam ^ (1 + c)) ∧
        chord 1 (fun _ => 1) ≤ ENNReal.ofReal unit ∧
        chord 2 (fun _ => 1) ≤ ENNReal.ofReal (unit * ζ) ∧
        ∀ i : Fin n, chord 1 (fun A => (A i).card) ≤ ENNReal.ofReal (unit * ζ))
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let Md (m : ℕ+) (A F : Set Site) :=
          ENNReal.ofReal (finLift (fun A' => finLift (clockPairDeficit L β m A') F) A)
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let U₂ := cycleUnitU L β 2
        let ζ := zetaReal L β
        0 < G * χ ∧ 0 < U₂ ∧ 0 < ζ ∧
        clockRhoH L β / (G * χ * U₂) + clockRhoM L β / (G * χ * U₂ * ζ) ≤ C * lam ^ c ∧
        pair (fun A F => Y A F * (Md 1 A F + Md 2 A F + (Z A + Z F) * Md 1 A F)) ≤
          ENNReal.ofReal (C * lam ^ (1 + c)) := by
  obtain ⟨cScalar, hcScalar, hScalar⟩ :=
    h_uniform_deficit_path_error_reduction 1 Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨cPair, hcPair, hPair⟩ :=
    h_two_end_deficit_and_path_chord_bounds Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τScalar, hτScalar, hScalar⟩ := hScalar (max 2 M_B)
  obtain ⟨τPair, hτPair, hPair⟩ := hPair (max 2 M_B)
  refine ⟨min cScalar cPair, lt_min hcScalar hcPair, min τScalar τPair, lt_min hτScalar hτPair, ?_⟩
  intro τe hτe hτeLe Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨CScalar, hCScalar, LScalar, hScalar⟩ :=
    hScalar τe hτe (hτeLe.trans (min_le_left _ _))
      Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  obtain ⟨CPair, hCPair, LPair, hPair⟩ :=
    hPair τe hτe (hτeLe.trans (min_le_right _ _))
      Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst 1
  obtain ⟨LSmall, hLSmall⟩ := Auxiliary269.exists_entryJ_small hc₀ one_pos
  refine ⟨max CScalar CPair, hCScalar.trans_le (le_max_left _ _),
    max (max LScalar LPair) (max LSmall 1), ?_⟩
  intro L hL T hEntry _hStopped β hβ hs hT
  have hLinputs : max LScalar LPair ≤ L := (le_max_left _ _).trans hL
  have hLscale : max LSmall 1 ≤ L := (le_max_right _ _).trans hL
  have hL₁ : 1 ≤ L := (le_max_right _ _).trans hLscale
  obtain ⟨hgx, hζ, hRho, hRank⟩ :=
    hScalar L ((le_max_left _ _).trans hLinputs) T hEntry β hβ hs hT
  have hPairBound := (hPair L ((le_max_right _ _).trans hLinputs) T hEntry β hβ hs hT).1
  have hU₂ : 0 < cycleUnitU L β 2 := (hRank 1 le_rfl).1
  obtain ⟨hLambda, hLambdaLe⟩ := rankOne_stopped_lambda_bounds hL₁
    (hLSmall L ((le_max_left _ _).trans hLscale) hL₁) hEntry.1 hβ hs hT
  refine ⟨hgx, hU₂, hζ, hRho.trans ?_, hPairBound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_ge hLambda hLambdaLe (min_le_left _ _))
      (Real.rpow_nonneg hLambda.le _) (hCScalar.le.trans (le_max_left _ _))
  · exact mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_ge hLambda hLambdaLe
        (add_le_add le_rfl (min_le_right _ _)))
      (Real.rpow_nonneg hLambda.le _) (hCPair.le.trans (le_max_right _ _))

end Z6

end
