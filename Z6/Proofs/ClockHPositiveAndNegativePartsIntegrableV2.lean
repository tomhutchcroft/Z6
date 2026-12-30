module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec7
import Z6.Model.CriticalFinite
import Z6.Proofs.ClockConstantBBulkImprovement
import Z6.Proofs.ClockSublinearFilterOrderSummability
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.StoppedOneLoopCoefficientsAndForcings

/-!
# Integrability of the scalar bridge discrepancy

The stopped absorption estimates at two filter orders share the same corrected-coordinate
remainder. Comparing the estimates gives a uniform bound on the positive part. The stopped bridge
controls the negative part.
-/

public section

open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped BigOperators ComplexConjugate

namespace Z6

private theorem aux36_clockH_filter_sup {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    {mBase : ℕ} (hmBase : 1 ≤ mBase) :
    (⨆ j : ℕ, C / (⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊ : ℝ)) = C / (mBase : ℝ) := by
  have hpos : (0 : ℝ) < mBase := by exact_mod_cast (show 0 < mBase by omega)
  have hle (j : ℕ) : C / (⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊ : ℝ) ≤ C / (mBase : ℝ) := by
    apply div_le_div_of_nonneg_left hC hpos
    calc
      (mBase : ℝ) = (mBase : ℝ) * 1 := (mul_one _).symm
      _ ≤ (mBase : ℝ) * ((j : ℝ) + 1) ^ a := by
        exact mul_le_mul_of_nonneg_left (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg j)) ha) hpos.le
      _ ≤ _ := Nat.le_ceil _
  refine le_antisymm (ciSup_le hle) ?_
  have hzero := le_ciSup (f := fun j : ℕ => C / (⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊ : ℝ))
    ⟨_, Set.forall_mem_range.mpr hle⟩ 0
  simpa using hzero

private theorem aux36_clockH_weighted_eq_interval {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hst : s ≤ t) (f : ℝ≥0 → ℝ) :
    F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) f =
      ∫ x in (s : ℝ)..(t : ℝ), flowLambda L x * (flowG L x * chiReal L x) * f x.toNNReal := by
  have hfin := (criticalIntensity_lt_top L hL).ne
  have hmono := (Auxiliary745.flowTime_strictMonoOn hL).1
  have hs' := Auxiliary745.coe_mem hL hs
  have ht' := Auxiliary745.coe_mem hL ht
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have htime := hmono.monotoneOn hs' ht' hst'
  have hset : {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L ∧
      flowTime L x ∈ Set.Ioc (flowTime L s) (flowTime L t)} = Set.Ioc (s : ℝ) (t : ℝ) := by
    ext x
    constructor
    · rintro ⟨hx0, hxc, hx⟩
      have hx' := (Auxiliary745.mem_iff hfin).2 ⟨hx0, hxc⟩
      exact ⟨(hmono.lt_iff_lt hs' hx').1 hx.1, (hmono.le_iff_le hx' ht').1 hx.2⟩
    · intro hx
      have hx' : x ∈ Set.Ico 0 (criticalIntensity L).toReal :=
        ⟨hs'.1.trans hx.1.le, hx.2.trans_lt ht'.2⟩
      have hsub := (Auxiliary745.mem_iff hfin).1 hx'
      exact ⟨hsub.1, hsub.2, hmono hs' hx' hx.1, hmono.monotoneOn hx' ht' hx.2⟩
  have hempty : {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L ∧
      flowTime L x ∈ Set.Ioc (flowTime L t) (flowTime L s)} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    exact fun x hx => hx.2.2.1.not_ge (hx.2.2.2.trans htime)
  unfold F18.weightedTimeIntegral
  dsimp only
  rw [hset, hempty, setIntegral_empty, sub_zero, intervalIntegral.integral_of_le hst']
  simp only [mul_right_comm]

private theorem aux36_clockH_integrableOn_tail {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hnonneg : ∀ x ∈ Set.Ico a b, 0 ≤ f x)
    (h : ∀ t ∈ Set.Ico a b, IntervalIntegrable f volume a t ∧ (∫ x in a..t, f x) ≤ M) :
    IntegrableOn f (Set.Ico a b) := by
  let t (n : ℕ) := max a (b - 1 / ((n : ℝ) + 1))
  have ht (n : ℕ) : t n ∈ Set.Ico a b :=
    ⟨le_max_left _ _, max_lt hab (sub_lt_self _ (by positivity))⟩
  have htlim : Tendsto t atTop (𝓝 b) := by
    simpa only [t, sub_zero, max_eq_right hab.le] using
      (tendsto_const_nhds (x := a)).max
        ((tendsto_const_nhds (x := b)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
  have hrestrict (n : ℕ) :
      (volume.restrict (Set.Ico a b)).restrict (Set.Ioc a (t n)) =
        volume.restrict (Set.Ioc a (t n)) :=
    Measure.restrict_restrict_of_subset fun _ hx => ⟨hx.1.le, hx.2.trans_lt (ht n).2⟩
  refine (aecover_Ico_of_Ioc (μ := volume) (tendsto_const_nhds (x := a)) htlim)
    |>.integrable_of_integral_norm_bounded M ?_ ?_
  · intro n
    unfold IntegrableOn
    rw [hrestrict]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (ht n).1).1 (h _ (ht n)).1
  · apply Eventually.of_forall
    intro n
    rw [hrestrict, ← intervalIntegral.integral_of_le (ht n).1]
    refine le_trans (le_of_eq (intervalIntegral.integral_congr fun x hx => ?_)) (h _ (ht n)).2
    rw [Set.uIcc_of_le (ht n).1] at hx
    exact Real.norm_of_nonneg (hnonneg x ⟨hx.1, hx.2.trans_lt (ht n).2⟩)

set_option linter.unusedVariables false in
/-- The negative part uses clock_stopped_bridge_discrepancy_lower_bound at the supplied order. -/
theorem clock_h_positive_and_negative_parts_integrable_of_inputs_v2
    (h_clock_stopped_bridge_discrepancy_lower_bound :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
        (hq : IsClockCutOrder q) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
        ∃ κ > (0 : ℝ),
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
          EntryPositiveLosses L →
          EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
            -C * flowLambda L β ^ κ ≤ clockDiscrepancyH L β ∧
            (∀ β₀ : ℝ≥0, β₀ ≤ β → flowTime L β₀ = entryS0 L →
              let neg (b : ℝ≥0) := max 0 (-clockDiscrepancyH L b)
              let f (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b) * neg b.toNNReal
              IntervalIntegrable f volume (β₀ : ℝ) (β : ℝ) ∧
              F18.weightedTimeIntegral L (entryS0 L) (flowTime L β) neg ≤
                C * flowLambda L β₀ ^ κ / (10 * κ)))
    (h_clock_corrected_B_absorption_bound :
      ∀ (δ c₀ Ce Cboundary Cb CopAbs : ℝ) (rankMax : ℕ) (K K' : ℕ → ℝ)
    (q : ℕ) (hq : IsClockCutOrder q) (hrank : clockMaxRank q ≤ rankMax)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∀ (M_B ε ς W P wide : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
    ∀ (γ ce Cfixed : ℝ), 0 < γ → 0 < ce → 0 < Cfixed →
    ∃ c > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∀ (h r N : ℕ)
      (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
    1 ≤ profileOrder →
    ∀ a : ℝ, 2 / 3 < a → a < 1 →
    ∃ C > (0 : ℝ), ∃ C_a > (0 : ℝ), ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∃ terms : List ClockErrorTerm, terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ mBase ≥ m₀,
      let m (j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
      let epsStar := ⨆ j, C / (m j : ℝ)
      epsStar ≤ 1 / 6 →
      ∃ rB : ℝ≥0 → ℝ, ∀ β₀ βt : ℝ≥0, β₀ ≤ βt →
        (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L → flowTime L βt ≤ T - 1 →
        let lamStar := flowLambda L β₀
        let error (j : ℕ) := clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * lamStar)
        let δj (j : ℕ) := C * (Real.log 2 / 10) * (m j : ℝ) ^ (-3 / 2 : ℝ) + error j
        let t := flowTime L βt
        let hPos := fun b => max (clockDiscrepancyH L b) 0
        let hNeg := fun b => max (-clockDiscrepancyH L b) 0
        let A := F18.weightedTimeIntegral L (entryS0 L) t hPos
        let Nneg := F18.weightedTimeIntegral L (entryS0 L) t hNeg
        let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
        let rho : ℝ → ℝ := fun b => |rB b.toNNReal| * (flowG L b * chiReal L b)
        let bnd := C * lamStar ^ κ + 6 * C_a * (Real.log 2 / 10) * (mBase : ℝ) ^ (-3 / 2 : ℝ) +
          6 * (∑' j, error j) + C * (lamStar ^ c + lamStar)
        0 < flowB L β₀ ∧ 0 < flowB L βt ∧ Summable error ∧
        (∀ f ∈ [hPos, hNeg], IntervalIntegrable (fun b : ℝ => flowLambda L b *
          f b.toNNReal * (flowG L b * chiReal L b)) volume (β₀ : ℝ) (βt : ℝ)) ∧
        IntervalIntegrable rho volume (β₀ : ℝ) (βt : ℝ) ∧
        (∀ b : ℝ≥0, β₀ ≤ b → b ≤ βt →
          DifferentiableWithinAt ℝ Q (Set.Ici 0) b ∧
          timeDeriv L Q b = -2 * flowLambda L b * clockDiscrepancyH L b -
            6 * flowLambda L b * clockDiscrepancyD L b + rB b) ∧
        ∃ n : ℕ, ∃ b : Fin (n + 1) → ℝ≥0,
          b 0 = β₀ ∧ b (Fin.last n) = βt ∧ StrictMono b ∧
          (∀ i : Fin n,
            let level := (2 : ℝ) ^ (- (i.val : ℝ)) * lamStar
            flowLambda L (b i.castSucc) = level ∧ level / 2 ≤ flowLambda L (b i.succ) ∧
            (i.val + 1 < n → flowLambda L (b i.succ) = level / 2)) ∧
          let rhs := -(2 - 6 * epsStar) * A + (2 + 6 * epsStar) * Nneg +
            6 * (∑ j : Fin n, δj j.val) + ∫ x in (β₀ : ℝ)..(βt : ℝ), rho x
          Q βt - Q β₀ ≤ rhs ∧ rhs ≤ bnd)
    (h_clock_coupling_halving_partition :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
          EntryHistory L δ (max 2 M_B) c₀ K K' T →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          ∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
            flowTime L β₀ = entryS0 L → flowTime L βt ≤ T →
            let lamStar := flowLambda L β₀
            0 < lamStar ∧
            ∃ n : ℕ, ∃ b : Fin (n + 1) → ℝ≥0,
              b 0 = β₀ ∧ b (Fin.last n) = βt ∧ StrictMono b ∧
              ∀ i : Fin n,
                let s := b i.castSucc
                let t := b i.succ
                let level := (2 : ℝ) ^ (- (i.val : ℝ)) * lamStar
                flowLambda L s = level ∧ level / 2 ≤ flowLambda L t ∧
                (i.val + 1 < n → flowLambda L t = level / 2) ∧
                IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
                  volume (s : ℝ) (t : ℝ) ∧
                F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun _ => 1) ≤
                  Real.log 2 / 10)
    (h_exploration_score :
      ∀ (L : ℕ) (hL : 1 ≤ L),
        (∀ (r : Fin 6 → ℤ) (next : List (Bond × Bool) → Option Bond) (N : ℕ)
            (Y : List (Bond × Bool) → ℝ),
          let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
            (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, ω e)])^[m] []
          let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
            insert r {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
          let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
            (T.map fun p => if p.2 = true then
                bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
                  (1 - Real.exp (-(b * bondRate L p.1)))
              else -bondRate L p.1).sum
          (∀ ω, next (run ω N) = none) →
          (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
          (∀ ω m e, next (run ω m) = some e →
            ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
          (∃ C, ∀ T, |Y T| ≤ C) →
          ∀ β : ℝ, 0 < β →
            HasDerivAt (fun b : ℝ => ∫ ω, Y (run ω N) ∂percolationMeasure L b.toNNReal)
              (∫ ω, Y (run ω N) * score β (run ω N) ∂percolationMeasure L β.toNNReal) β ∧
            ∫ ω, score β (run ω N) ∂percolationMeasure L β.toNNReal = 0 ∧
            ∫ ω, score β (run ω N) ^ 2 ∂percolationMeasure L β.toNNReal ≤
              β⁻¹ ^ 2 *
                ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1) ∂percolationMeasure L β.toNNReal) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → (β : ℝ) ≤ flowB L β)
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
    (h_clock_stopped_scale_consequences :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
          ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
            EntryHistory L δ (max 2 M_B) c₀ K K' T →
            ClockStoppedBounds L δ M_B (entryS0 L) T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let lam := flowLambda L β
              let dlam := timeDeriv L (flowLambda L) β
              DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
              DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
              DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
              DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
              0 < lam ∧ 0 < clockScale L β ∧
              0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
              |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
              10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
              cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
              (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
                C_A * lam ^ A)
    (h_augmented_provisional_bounds_at_all_subcritical_times :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
        (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
        let M := 4 * Bbar
        ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
        ∃ K K' : ℕ → ℝ,
        ∀ (ε ς τ W P wide : ℝ),
          0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
        ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
        ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
        ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
        ∀ Klook : ℝ, 0 ≤ Klook →
        ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
          0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
        ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
          radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
        ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
        ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
        ∃ Cfixed > (0 : ℝ),
        ∃ Cmom > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
          (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
          ∀ T ≥ entryS0 L,
            EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
            rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
            CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
            ClockStoppedBounds L δ M (entryS0 L) T ∧
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              flowTime L β ∈ Set.Icc (entryS0 L) T →
              flowB L β ≤ M / 2 ∧
              ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
                volumeMoment L β k < ⊤ ∧
                (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom)
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (rankFloor momentOrder profileOrder : ℕ) (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    1 ≤ profileOrder →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      let I₀ : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L ∧ entryS0 L ≤ flowTime L b}
      let density : ℝ → ℝ := fun b => flowLambda L b * (flowG L b * chiReal L b)
      IntegrableOn (fun b => density b * max (clockDiscrepancyH L b.toNNReal) 0) I₀ ∧
      IntegrableOn (fun b => density b * max (-clockDiscrepancyH L b.toNNReal) 0) I₀ ∧
      IntegrableOn (fun b => density b * |clockDiscrepancyH L b.toNNReal|) I₀ := by
  classical
  intro hprofileOrder
  let M := 4 * Bbar
  have hmax : max 2 M = M := max_eq_right (by dsimp [M]; linarith)
  let q : ℕ := 2702
  have hq : IsClockCutOrder q := ⟨by decide, by decide, by decide⟩
  obtain ⟨c₀, Ce, Cboundary, Cb, CopAbs, hc₀, hc₀₁, -, -, K, K', hcont⟩ :=
    h_augmented_provisional_bounds_at_all_subcritical_times δ Bbar hδ hδ₁ hBbar
      (δ / 20) (by positivity) (by linarith) (max rankFloor (clockMaxRank q))
  obtain ⟨τb, hτb, hbridge⟩ := h_clock_stopped_bridge_discrepancy_lower_bound Cb CopAbs
    δ M c₀ K K' hδ₁ hc₀ hc₀₁ q hq Cboundary 1 1 1 1 1
  obtain ⟨τa, hτa, habs0⟩ := h_clock_corrected_B_absorption_bound δ c₀ Ce
    Cboundary Cb CopAbs (clockMaxRank q) K K' q hq le_rfl hδ₁ hc₀ hc₀₁ M 1 1 1 1 1
  let τ₀ : ℝ := min τb τa
  have hτ₀ : 0 < τ₀ := lt_min hτb hτa
  obtain ⟨rankMax, hrank, -, -, γ, ce, hγ, hce, hcatalogue⟩ :=
    hcont 1 1 τ₀ 1 1 1 one_pos one_pos hτ₀ one_pos one_pos one_pos
  have hrank' := (le_max_right rankFloor (clockMaxRank q)).trans hrank
  obtain ⟨radius₁, a₁, radius₂, a₂, -, -, -, -, hentryData⟩ :=
    hcatalogue momentOrder 1 1 1 profileOrder hprofileOrder Klook hKlook
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow,
    Csplit, Cenv, Chs, Cfixed, hCfixed, Cmom, -, Lcont, hLcont, hfull⟩ :=
    hentryData radius₁ a₁ radius₂ a₂ le_rfl le_rfl le_rfl le_rfl
  obtain ⟨κBridge, -, hbridge⟩ := hbridge τ₀ hτ₀ (min_le_left _ _) γ ce Cfixed
  obtain ⟨Cbridge, -, Lbridge, hbridge⟩ :=
    hbridge Klook 1 1 1 radius₁ a₁ radius₂ a₂ cut CI Cweak Cop Cprofile Cmark Cform
      Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv profileOrder hprofileOrder
  obtain ⟨c, -, κ, -, powers, habs⟩ := habs0 τ₀ hτ₀ (min_le_right _ _) γ ce Cfixed hγ hce hCfixed
  let a : ℝ := 5 / 6
  have ha : 2 / 3 < a := by norm_num [a]
  have ha₁ : a < 1 := by norm_num [a]
  have ha₀ : 0 ≤ a := by norm_num [a]
  obtain ⟨C, hC, C_a, -, m₀, hm₀, terms, -, hterms, Labs, -, habs⟩ :=
    habs 1 1 1 Klook profileOrder Cσ Cop Cprofile Cmark Cform
      CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs hprofileOrder a ha ha₁
  obtain ⟨Lpart, -, hpart⟩ := h_clock_coupling_halving_partition δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Cs, cₑ, hCs, -, hscale⟩ := h_clock_stopped_scale_consequences δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨_, _, Lscale, hscale⟩ := hscale 0
  obtain ⟨_, _, _, _, _, _, _, _, Lwindow, hwindow⟩ :=
    h_stopped_scale_window 1 1 zero_le_one one_pos δ (max 2 M) c₀ K K' hc₀ hc₀₁
  let mSmall := max m₀ ⌈6 * C⌉₊
  let mLarge := mSmall + 1
  have hmSmall : m₀ ≤ mSmall := le_max_left _ _
  have hmLarge : m₀ ≤ mLarge := hmSmall.trans (Nat.le_succ _)
  let eSmall := C / (mSmall : ℝ)
  let eLarge := C / (mLarge : ℝ)
  have hmSmall_pos : (0 : ℝ) < mSmall := by exact_mod_cast (show 0 < mSmall by omega)
  have heSmall : eSmall ≤ 1 / 6 := by
    have hm : 6 * C ≤ (mSmall : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    dsimp [eSmall]
    rw [div_le_iff₀ hmSmall_pos]
    linarith
  have he_strict : eLarge < eSmall := by
    have hm : (mSmall : ℝ) < mLarge := Nat.cast_lt.mpr (Nat.lt_succ_self _)
    exact div_lt_div_of_pos_left hC hmSmall_pos hm
  have hgap : 0 < 6 * (eSmall - eLarge) := by linarith
  have heqSmall := aux36_clockH_filter_sup hC.le ha₀ (hm₀.trans hmSmall)
  have heqLarge := aux36_clockH_filter_sup hC.le ha₀ (hm₀.trans hmLarge)
  have heSmall' := heqSmall.trans_le heSmall
  have heLarge' := heqLarge.trans_le (he_strict.le.trans heSmall)
  let L₀ := max (max (max Lcont Lbridge) (max Labs Lpart)) (max Lscale Lwindow)
  refine ⟨L₀, ?_, ?_⟩
  · dsimp [L₀]
    omega
  intro L hL
  dsimp [L₀] at hL
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨⟨β₀, hβ₀, htime₀⟩, hfull⟩ := hfull L (by omega)
  have hfull' (T : ℝ) (hT : entryS0 L ≤ T) :
      EntryHistoryFull δ (max 2 M) c₀ Ce Cboundary Cb CopAbs (1 / 2)
        1 1 τ₀ 1 1 1 rankMax 1 γ ce 1 1 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark
        Cform CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv
        Chs Cfixed L T ∧ ClockStoppedBounds L δ M (entryS0 L) T := by
    obtain ⟨hfull, hstop, -⟩ := hfull T hT
    exact ⟨by rw [hmax]; exact hfull, hstop⟩
  have hlam₀ := (hpart L (by omega) (entryS0 L) (hfull' _ le_rfl).1.1 (hfull' _ le_rfl).2
    β₀ β₀ le_rfl hβ₀ htime₀ htime₀.le).1
  let Hpos (b : ℝ≥0) := max (clockDiscrepancyH L b) 0
  let Hneg (b : ℝ≥0) := max (-clockDiscrepancyH L b) 0
  let Q (b : ℝ) := 2 * Real.log (flowB L b) + vRate L b
  let density (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
  let cutOrder (mBase j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
  let err (mBase j : ℕ) := clockAdmissibleError terms (cutOrder mBase j)
    ((2 : ℝ) ^ (-(j : ℝ)) * flowLambda L β₀)
  let blockErr (mBase j : ℕ) :=
    C * (Real.log 2 / 10) * (cutOrder mBase j : ℝ) ^ (-3 / 2 : ℝ) + err mBase j
  let boundSmall := C * flowLambda L β₀ ^ κ + 6 * C_a * (Real.log 2 / 10) *
    (mSmall : ℝ) ^ (-3 / 2 : ℝ) + 6 * (∑' j, err mSmall j) +
    C * (flowLambda L β₀ ^ c + flowLambda L β₀)
  let lowerQ := 2 * Real.log (1 / 2) - Cs * flowLambda L β₀
  let boundPos :=
    (boundSmall - lowerQ + Q β₀ + 6 * (∑' j, blockErr mLarge j)) / (6 * (eSmall - eLarge))
  let boundNeg := Cbridge * flowLambda L β₀ ^ κBridge / (10 * κBridge)
  have herr_nonneg (mBase j : ℕ) : 0 ≤ blockErr mBase j := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have he : 0 ≤ err mBase j :=
      Auxiliary754.error_nonneg hterms _ (mul_nonneg (by positivity) hlam₀.le)
    exact add_nonneg (by positivity) he
  obtain ⟨_, _, hsublinear⟩ := clock_sublinear_filter_order_summability a ha ha₁
  obtain ⟨-, hpowSum, -, -, -, herrSum⟩ := hsublinear mLarge (hm₀.trans hmLarge)
  have hlargeSum : Summable (blockErr mLarge) :=
    (hpowSum.mul_left (C * (Real.log 2 / 10))).add ((herrSum terms).1 _ hlam₀)
  have hscalePos (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (hs : entryS0 L ≤ flowTime L β) : 0 < flowLambda L β := by
    obtain ⟨-, -, -, -, hpos, -⟩ :=
      hscale L (by omega) (flowTime L β) (hfull' _ hs).1.1 (hfull' _ hs).2 β hβ hs le_rfl
    exact hpos
  have hfin := (criticalIntensity_lt_top L hL₁).ne
  have htimeMono := (Auxiliary745.flowTime_strictMonoOn hL₁).1
  have hβ₀mem := Auxiliary745.coe_mem hL₁ hβ₀
  have htail : {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L ∧
      entryS0 L ≤ flowTime L b} = Set.Ico (β₀ : ℝ) (criticalIntensity L).toReal := by
    ext b
    constructor
    · rintro ⟨hb0, hbc, hbt⟩
      have hb := (Auxiliary745.mem_iff hfin).2 ⟨hb0, hbc⟩
      exact ⟨(htimeMono.le_iff_le hβ₀mem hb).1 (htime₀ ▸ hbt), hb.2⟩
    · intro hb
      have hb' : b ∈ Set.Ico 0 (criticalIntensity L).toReal := ⟨hβ₀mem.1.trans hb.1, hb.2⟩
      have hsub := (Auxiliary745.mem_iff hfin).1 hb'
      exact ⟨hsub.1, hsub.2, htime₀ ▸ htimeMono.monotoneOn hβ₀mem hb' hb.1⟩
  have hdensity (b : ℝ) (hb : b ∈ Set.Ico (β₀ : ℝ) (criticalIntensity L).toReal) :
      0 ≤ density b := by
    obtain ⟨hb0, hbc, hbt⟩ := htail.symm ▸ hb
    have hb' : (b.toNNReal : ℝ) = b := Real.coe_toNNReal _ hb0
    have hlam := hscalePos b.toNNReal hbc (by simpa only [hb'] using hbt)
    rw [hb'] at hlam
    exact mul_nonneg hlam.le (mul_nonneg (Auxiliary745.chi_deriv hL₁ hb0 hbc).1.le (chiReal_pos hbc).le)
  have hlocal (β : ℝ≥0) (hβle : β₀ ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (hs : entryS0 L ≤ flowTime L β) :
      (IntervalIntegrable (fun b => density b * Hpos b.toNNReal) volume β₀ β ∧
        (∫ b in (β₀ : ℝ)..(β : ℝ), density b * Hpos b.toNNReal) ≤ boundPos) ∧
      (IntervalIntegrable (fun b => density b * Hneg b.toNNReal) volume β₀ β ∧
        (∫ b in (β₀ : ℝ)..(β : ℝ), density b * Hneg b.toNNReal) ≤ boundNeg) := by
    let T := flowTime L β + 1
    have hT : entryS0 L ≤ T := by dsimp [T]; linarith
    have ht : flowTime L β ≤ T - 1 := by dsimp [T]; linarith
    have ht' : flowTime L β ≤ T := by dsimp [T]; linarith
    obtain ⟨hfullT, hstop⟩ := hfull' T hT
    obtain ⟨hentry, hg, henergy, hweak, hsigma, hop, hthreshold, hrows, hlarge, hvar, hloss,
      hcycles, hfixed⟩ := hfullT
    have habsT := habs L (by omega) T
      ⟨hentry, hg, henergy, hweak, hsigma, hop, hthreshold, hrows, hlarge, hvar, hloss, hcycles,
        Auxiliary572.entryFixedRank_antitone hrank' hfixed⟩ hstop
    have hstanding : EntryStanding L δ (max 2 M) c₀ K K' T Cb CopAbs Klook profileOrder
        Cop Cprofile Cmark Cform CI Cweak τ₀ radius₁ a₁ 1 1 1 1 1 1 1 1 radius₂ a₂ cut
        Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv :=
      ⟨hentry, hg, henergy, hweak, hop, hthreshold, hrows, hcycles⟩
    have hbridgeT := hbridge L (by omega) T hstanding hstop hloss
      (Auxiliary572.entryFixedRank_antitone hrank' hfixed) β hβ hs ht'
    obtain ⟨hnegInt, hnegBound⟩ := hbridgeT.2.2 β₀ hβle htime₀
    change IntervalIntegrable (fun b => density b * max 0 (-clockDiscrepancyH L b.toNNReal))
      volume β₀ β at hnegInt
    have hnegInt' : IntervalIntegrable (fun b => density b * Hneg b.toNNReal) volume β₀ β := by
      simpa only [Hneg, max_comm] using hnegInt
    let N := F18.weightedTimeIntegral L (entryS0 L) (flowTime L β) Hneg
    let A := F18.weightedTimeIntegral L (entryS0 L) (flowTime L β) Hpos
    have hweighted (f : ℝ≥0 → ℝ) : F18.weightedTimeIntegral L (entryS0 L) (flowTime L β) f =
        ∫ b in (β₀ : ℝ)..(β : ℝ), density b * f b.toNNReal := by
      rw [← htime₀]
      exact aux36_clockH_weighted_eq_interval hL₁ hβ₀ hβ hβle f
    have hN : N ≤ boundNeg := by
      simpa only [N, Hneg, boundNeg, max_comm] using hnegBound
    have hN₀ : 0 ≤ N := by
      change 0 ≤ F18.weightedTimeIntegral L (entryS0 L) (flowTime L β) Hneg
      rw [hweighted]
      apply intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hβle)
      intro b hb
      exact mul_nonneg (hdensity b ⟨hb.1, hb.2.trans_lt (Auxiliary745.coe_mem hL₁ hβ).2⟩)
        (le_max_right _ _)
    obtain ⟨rSmall, hSmall⟩ := habsT mSmall hmSmall heSmall'
    obtain ⟨rLarge, hLarge⟩ := habsT mLarge hmLarge heLarge'
    obtain ⟨-, -, -, -, -, hdSmall, nSmall, _, -, -, -, -, _, huSmall⟩ :=
      hSmall β₀ β hβle hβ htime₀ ht
    obtain ⟨-, -, -, hiLarge, -, hdLarge, nLarge, _, -, -, -, -, hlLarge, _⟩ :=
      hLarge β₀ β hβle hβ htime₀ ht
    have hposInt : IntervalIntegrable (fun b => density b * Hpos b.toNNReal) volume β₀ β := by
      simpa only [density, Hpos, mul_right_comm] using hiLarge Hpos (by simp [Hpos])
    have hrEq :
        (∫ x in (β₀ : ℝ)..(β : ℝ), |rSmall x.toNNReal| * (flowG L x * chiReal L x)) =
        ∫ x in (β₀ : ℝ)..(β : ℝ), |rLarge x.toNNReal| * (flowG L x * chiReal L x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 hβle)] at hx
      have hx0 := β₀.coe_nonneg.trans hx.1
      have hx' : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ hx0
      have hx1 : β₀ ≤ x.toNNReal := NNReal.coe_le_coe.1 (by simpa only [hx'] using hx.1)
      have hx2 : x.toNNReal ≤ β := NNReal.coe_le_coe.1 (by simpa only [hx'] using hx.2)
      have hr : rSmall x.toNNReal = rLarge x.toNNReal :=
        add_left_cancel ((hdSmall _ hx1 hx2).2.symm.trans (hdLarge _ hx1 hx2).2)
      dsimp only
      rw [hr]
    have hSmallBound : -(2 - 6 * eSmall) * A + (2 + 6 * eSmall) * N +
        6 * (∑ j : Fin nSmall, blockErr mSmall j.val) +
        (∫ x in (β₀ : ℝ)..(β : ℝ), |rSmall x.toNNReal| * (flowG L x * chiReal L x)) ≤ boundSmall := by
      simpa only [heqSmall] using huSmall
    have hLargeBound : Q β - Q β₀ ≤ -(2 - 6 * eLarge) * A + (2 + 6 * eLarge) * N +
        6 * (∑ j : Fin nLarge, blockErr mLarge j.val) +
        (∫ x in (β₀ : ℝ)..(β : ℝ), |rLarge x.toNNReal| * (flowG L x * chiReal L x)) := by
      simpa only [heqLarge] using hlLarge
    have hnonnegSmall : 0 ≤ ∑ j : Fin nSmall, blockErr mSmall j.val :=
      Finset.sum_nonneg fun j _ => herr_nonneg mSmall j.val
    have heLargeSum : (∑ j : Fin nLarge, blockErr mLarge j.val) ≤ ∑' j, blockErr mLarge j := by
      rw [Fin.sum_univ_eq_sum_range]
      exact hlargeSum.sum_le_tsum _ (fun j _ => herr_nonneg mLarge j)
    have hwindowT := hwindow L (by omega) T hentry
    have hhalf : 1 / 2 ≤ (β : ℝ) :=
      (hwindowT.2.2 β hβ ((half_le_self (sq_nonneg (entryR L))).trans hs) ht').1
    have hlamle := ((hwindowT.2.1 β hβ hs ht').2.2.1 β₀ hβle htime₀.ge).2.2.2
    have hB := (h_exploration_score L hL₁).2 β hβ
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (hhalf.trans hB)
    obtain ⟨-, -, -, -, -, -, -, hrates, -⟩ :=
      hscale L (by omega) T hentry hstop β hβ hs ht'
    have hvlower : -(Cs * flowLambda L β₀) ≤ vRate L β := by
      have hlamCs := mul_le_mul_of_nonneg_left hlamle hCs.le
      linarith only [hlamCs, hrates, abs_nonneg (gRate L β), abs_nonneg (uRate L β),
        neg_abs_le (vRate L β)]
    have hQlower : lowerQ ≤ Q β := by
      dsimp [lowerQ, Q]
      linarith only [hlog, hvlower]
    have hNgap : 0 ≤ 6 * (eSmall - eLarge) * N := mul_nonneg hgap.le hN₀
    -- The larger order gives the lower bound on the right-hand side, and the
    -- smaller order gives the upper bound. The common remainder cancels.
    have hA : A ≤ boundPos := by
      dsimp only [boundPos]
      apply (le_div_iff₀ hgap).2
      rw [hrEq] at hSmallBound
      linarith only [hSmallBound, hLargeBound, hnonnegSmall, heLargeSum, hQlower, hNgap]
    exact ⟨⟨hposInt, (hweighted Hpos).symm.le.trans hA⟩,
      hnegInt', (hweighted Hneg).symm.le.trans hN⟩
  have hparts :
      IntegrableOn (fun b => density b * Hpos b.toNNReal) (Set.Ico (β₀ : ℝ) (criticalIntensity L).toReal) ∧
      IntegrableOn (fun b => density b * Hneg b.toNNReal) (Set.Ico (β₀ : ℝ) (criticalIntensity L).toReal) := by
    have hlocal' (b : ℝ) (hb : b ∈ Set.Ico (β₀ : ℝ) (criticalIntensity L).toReal) := by
      have htailMem := (show b ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L ∧
        entryS0 L ≤ flowTime L x} by rwa [htail])
      have hb' : (b.toNNReal : ℝ) = b := Real.coe_toNNReal _ htailMem.1
      have hbβ : β₀ ≤ b.toNNReal := NNReal.coe_le_coe.1 (by simpa only [hb'] using hb.1)
      simpa only [hb'] using hlocal b.toNNReal hbβ htailMem.2.1
        (by simpa only [hb'] using htailMem.2.2)
    exact ⟨aux36_clockH_integrableOn_tail hβ₀mem.2
        (fun b hb => mul_nonneg (hdensity b hb) (le_max_right _ _))
        (fun b hb => (hlocal' b hb).1),
      aux36_clockH_integrableOn_tail hβ₀mem.2
        (fun b hb => mul_nonneg (hdensity b hb) (le_max_right _ _))
        (fun b hb => (hlocal' b hb).2)⟩
  dsimp only
  rw [htail]
  refine ⟨hparts.1, hparts.2, ?_⟩
  have hsum := hparts.1.add hparts.2
  convert hsum using 1
  ext b
  simp only [Pi.add_apply, ← mul_add, Hpos, Hneg]
  congr 1
  rcases le_total 0 (clockDiscrepancyH L b.toNNReal) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]

end Z6
