module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.EntryStanding
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Normalization of the two-mark cycle generator -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary197

private theorem unit_deriv {L : ℕ} {b : ℝ≥0} (r : ℕ)
    (hb : 0 < (b : ℝ)) (hs : ENNReal.ofReal b < criticalIntensity L)
    (hg : 0 < flowG L b) (hl : 0 < flowLambda L b)
    (hd : timeDeriv L (flowLambda L) b ≠ 0) :
    let H := flowG L b * chiReal L b
    let θ := r * gRate L b + timeDeriv L (flowLambda L) b / flowLambda L b
    HasDerivAt (fun x : ℝ => cycleUnitU L x.toNNReal r)
      (H * cycleUnitU L b r * (1 + r + θ)) (b : ℝ) := by
  intro H θ
  have hc := chiReal_pos hs
  have hp : 0 < H := mul_pos hg hc
  have hχ := (Auxiliary269.analyticOnNhd_chiReal L b ⟨hb, hs⟩).differentiableAt
  have hG : DifferentiableAt ℝ (flowG L) (b : ℝ) := by
    have hχ' := ((Auxiliary269.analyticOnNhd_chiReal L).deriv b ⟨hb, hs⟩).differentiableAt
    refine (hχ'.div (hχ.pow 2) (pow_ne_zero 2 hc.ne')).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hb] with x hx
    exact flowG_eq_deriv L hx
  have dχ : HasDerivAt (chiReal L) (chiReal L b * H) (b : ℝ) := by
    convert hχ.hasDerivAt using 1
    rw [show deriv (chiReal L) b = flowG L b * chiReal L b ^ 2 from
      ((eq_div_iff (pow_ne_zero 2 hc.ne')).mp (flowG_eq_deriv L hb)).symm]
    unfold H
    ring
  have dG : HasDerivAt (flowG L) (flowG L b * H * gRate L b) (b : ℝ) := by
    convert hG.hasDerivAt using 1
    rw [gRate, timeDeriv_eq _ hb.le hs, derivWithin_of_mem_nhds (Ici_mem_nhds hb),
      (hG.hasDerivAt.log hg.ne').deriv]
    unfold H
    field_simp
  have dl : HasDerivAt (flowLambda L) (H * timeDeriv L (flowLambda L) b) (b : ℝ) := by
    rw [timeDeriv_eq _ hb.le hs, derivWithin_of_mem_nhds (Ici_mem_nhds hb)] at hd ⊢
    have hn : deriv (flowLambda L) b ≠ 0 := fun h => hd (by rw [h, zero_div])
    rw [mul_div_cancel₀ _ hp.ne']
    exact (differentiableAt_of_deriv_ne_zero hn).hasDerivAt
  have dH : HasDerivAt (fun x => flowG L x * chiReal L x)
      (H * (H * (1 + gRate L b))) (b : ℝ) := by
    convert dG.mul dχ using 1
    unfold H
    ring
  have dP : HasDerivAt (fun x => (flowG L x * chiReal L x) ^ r)
      (H ^ r * r * (H * (1 + gRate L b))) (b : ℝ) := by
    convert dH.pow r using 1
    change _ = (r : ℝ) * H ^ (r - 1) * _
    cases r with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f := fun x =>
    chiReal L x * (flowG L x * chiReal L x) ^ r * flowLambda L x) ?_
  · convert (dχ.mul dP).mul dl using 1
    unfold cycleUnitU θ H
    simp only [Pi.mul_apply]
    field_simp
    ring
  · filter_upwards [lt_mem_nhds hb] with x hx
    simp only [cycleUnitU, Real.coe_toNNReal _ hx.le]

private theorem two_eq (L : ℕ) (b : ℝ≥0) {r : ℕ} [NeZero r] (i : Fin r) :
    normalizedCycleSum L b r (markVector [0, i]) =
      (cycleSum L b r (markVector [0, i])).toReal / cycleUnitU L b r := by
  norm_num [normalizedCycleSum, sum_markVector]

private theorem quotient_identity {H U : ℝ} (hH : 0 < H) (hU : 0 < U)
    (X Y Z E r i θ : ℝ) :
    (((2 * H * X + (i + 1) * Y + (r - i + 1) * Z + E) * U -
      X * (H * U * (1 + r + θ))) / U ^ 2) / H + (r - 1) * (X / U) -
      ((i + 1) * (Y / (H * U)) + (r - i + 1) * (Z / (H * U))) =
      E / (H * U) - θ * (X / U) := by
  field_simp
  ring

private theorem normalized_eq {L : ℕ} {b : ℝ≥0} {r : ℕ} [NeZero r] (i : Fin r)
    (hb : 0 < (b : ℝ)) (hs : ENNReal.ofReal b < criticalIntensity L)
    (hg : 0 < flowG L b) (hl : 0 < flowLambda L b)
    (hd : timeDeriv L (flowLambda L) b ≠ 0) (E : ℝ)
    (h : HasDerivWithinAt (fun x : ℝ => (cycleSum L x.toNNReal r (markVector [0, i])).toReal)
          (2 * flowG L b * chiReal L b * (cycleSum L b r (markVector [0, i])).toReal +
            ((i.val : ℝ) + 1) * (cycleSum L b (r + 1) (markVector [0, i.succ])).toReal +
            ((r : ℝ) - i.val + 1) * (cycleSum L b (r + 1) (markVector [0, i.castSucc])).toReal +
            E) (Ici 0) (b : ℝ)) :
    let c := fun (x : ℝ) (n : ℕ) [NeZero n] (j : Fin n) =>
      normalizedCycleSum L x.toNNReal n (markVector [0, j])
    DifferentiableAt ℝ (fun x => c x r i) (b : ℝ) ∧
    timeDeriv L (fun x => c x r i) b + ((r : ℝ) - 1) * c b r i -
      (((i.val : ℝ) + 1) * c b (r + 1) i.succ +
        ((r : ℝ) - i.val + 1) * c b (r + 1) i.castSucc) =
      E / (flowG L b * chiReal L b * cycleUnitU L b r) -
        (r * gRate L b + timeDeriv L (flowLambda L) b / flowLambda L b) * c b r i := by
  have hc := chiReal_pos hs
  have hu : 0 < cycleUnitU L b r := by unfold cycleUnitU; positivity
  have hn : cycleUnitU L (b : ℝ).toNNReal r ≠ 0 := by
    simpa only [Real.toNNReal_coe] using hu.ne'
  have dq := (h.hasDerivAt (Ici_mem_nhds hb)).div (unit_deriv r hb hs hg hl hd) hn
  have hnext : cycleUnitU L b (r + 1) = flowG L b * chiReal L b * cycleUnitU L b r := by
    unfold cycleUnitU
    rw [pow_succ]
    ring
  simp only [two_eq, Real.toNNReal_coe]
  refine ⟨dq.differentiableAt, ?_⟩
  rw [timeDeriv_eq _ hb.le hs, derivWithin_of_mem_nhds (Ici_mem_nhds hb)]
  simp only [Real.toNNReal_coe] at dq
  erw [dq.deriv]
  rw [hnext, mul_assoc 2 (flowG L b)]
  exact quotient_identity (mul_pos hg hc) hu _ _ _ _ _ _ _

private theorem theta_bound {g l d δ : ℝ} (r : ℕ) (hl : 0 < l) (hδ : δ ≤ 1e-5)
    (hg : |g / l + 3| ≤ δ) (hd : |d / l ^ 2 + 21 / 2| ≤ δ) :
    d ≠ 0 ∧ |r * g + d / l| ≤ (4 * r + 11) * l := by
  have ha := abs_le.mp hg
  have hb := abs_le.mp hd
  constructor
  · intro h
    rw [h, zero_div] at hb
    linarith
  have h₁ : |g| ≤ 4 * l := by
    rw [← div_le_iff₀ hl, ← abs_of_pos hl, ← abs_div]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |d / l| ≤ 11 * l := by
    rw [← div_le_iff₀ hl, ← abs_of_pos hl, ← abs_div, abs_of_pos hl,
      show d / l / l = d / l ^ 2 by field_simp]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply (abs_add_le _ _).trans
  rw [abs_mul, Nat.abs_cast, add_mul, mul_assoc, mul_left_comm (4 : ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg r)) h₂

private theorem combine_errors {l A B D x θ e c : ℝ} (hl : 0 < l) (hs : l ≤ 1)
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (he : |e| ≤ A * l ^ (2 * c)) (hx : |x| ≤ B * l ^ (-(1 / 2 : ℝ)))
    (ht : |θ| ≤ D * l) :
    |e - θ * x| ≤ (A + D * B + D) * l ^ min (2 * c) (1 / 2 : ℝ) := by
  have hm := Real.rpow_le_rpow_of_exponent_ge hl hs (min_le_left (2 * c) (1 / 2 : ℝ))
  have hn := Real.rpow_le_rpow_of_exponent_ge hl hs (min_le_right (2 * c) (1 / 2 : ℝ))
  have he' := he.trans (mul_le_mul_of_nonneg_left hm hA.le)
  have hx' : |θ * x| ≤ D * B * l ^ min (2 * c) (1 / 2 : ℝ) := by
    rw [abs_mul]
    apply (mul_le_mul ht hx (abs_nonneg _) (by positivity)).trans
    calc
      _ = D * B * l ^ (1 / 2 : ℝ) := by
        rw [mul_mul_mul_comm]
        congr 1
        calc
          _ = l ^ (1 : ℝ) * l ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hl]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
  rw [add_mul, add_mul]
  exact (abs_sub _ _).trans ((add_le_add he' hx').trans (le_add_of_nonneg_right (by positivity)))

private theorem recurrence (r : ℕ) (hr : 2 ≤ r) :
    ((r : ℝ) - 1) * cycleConst r = ((r : ℝ) + 2) * cycleConst (r + 1) := by
  have h : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hn : 0 < (r : ℝ) - 1 := sub_pos.mpr h
  unfold cycleConst
  push_cast
  rw [add_sub_cancel_right, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
  field_simp

end Auxiliary197

open Auxiliary197

set_option linter.unusedVariables false in
/-- The generator supplies the intensity derivative and remainder, the window controls the scales, and
the crude bound controls the normalization term. -/
theorem scalar_two_mark_cycle_normalized_hierarchy_of_inputs
    (h_marked_cycle_generator_with_remainder : ∀ (R : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c : ℝ, 0 < c ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    let C := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      (cycleSum L β r a).toReal
    let remainderWeight := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ)
        (ω : Bond → Bool) (K : Set (Fin 6 → ℤ)) =>
      ∑' A : {A : Fin r → Finset (Fin 6 → ℤ) //
        (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples r ω K},
        (cycleWeight L (fun j => (A.val j : Set (Fin 6 → ℤ)))).toReal *
          (∏ j, ((A.val j).card : ℝ) ^ a j) *
          (flowG L β * chiReal L β *
            (∑ j,
              ((a j : ℝ) * contactResidual L β 1 (A.val j) (otherClustersUnion A.val j) +
              if a j = 2 then
                zetaReal L β / (A.val j).card *
                  contactResidual L β 2 (A.val j) (otherClustersUnion A.val j)
              else 0)) -
            ∑ j : Fin r, ∑ l : Fin r, if j < l then (mergeRate L (A.val j) (A.val l)).toReal else 0)
    let E := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      rootBracketReal L β (remainderWeight L β r a)
    let splitSum := fun (L : ℕ) (β : ℝ≥0) (r d : ℕ) (m : Fin d → Fin r) =>
      ∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
        C L β (r + 1) (markVector (List.ofFn fun v =>
          if m v < j then (m v).castSucc
          else if j < m v then (m v).succ
          else if v ∈ S then j.succ else j.castSucc))
    let squaredVolume := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      if ∃ j, a j = 2 then
        flowG L β * chiReal L β * zetaReal L β * (1 + vRate L β / 3) *
          C L β r (fun j => if 0 < a j then 1 else 0)
      else 0
    let integrable := fun (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (a : Fin r → ℕ) =>
      Integrable (fun ω =>
        remainderWeight L β r a ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β)
    (      ∀ (L : ℕ), 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R →
      (∀ i : Fin r, i ≠ 0 →
        let a := markVector [0, i]
        (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
        HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
          (2 * flowG L β * chiReal L β * C L β r a +
            ((i.val : ℝ) + 1) * C L β (r + 1) (markVector [0, i.succ]) +
            ((r : ℝ) - i.val + 1) * C L β (r + 1) (markVector [0, i.castSucc]) +
            E L β r a) (Ici 0) (β : ℝ)) ∧
      (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
        let a := markVector (List.ofFn m)
        (cycleSum L β r a) < ⊤ ∧ integrable L β r a ∧
        HasDerivWithinAt (fun b : ℝ => C L b.toNNReal r a)
          (3 * flowG L β * chiReal L β * C L β r a +
            splitSum L β r 3 m + squaredVolume L β r a + E L β r a) (Ici 0) (β : ℝ))) ∧
    ∃ Cerror : ℝ, 0 < Cerror ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R →
        ∀ i : Fin r, i ≠ 0 →
        ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          |E L β r (markVector [0, i])| / (flowG L β * chiReal L β * cycleUnitU L β r) +
            |E L β r (markVector (List.ofFn m))| /
              (flowG L β * chiReal L β * cycleUnitU L β r * zetaReal L β) ≤
            Cerror * flowLambda L β ^ (2 * c))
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
    (h_fixed_rank_crude_cycle_bound : ∀ (r : ℕ) (_ : NeZero r) (hr : 2 ≤ r) (ν : ℝ) (hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        ∀ (i : Fin r) (a : Fin r → ℕ), i ≠ 0 → (∑ j, a j) = 3 →
          (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
          cycleSum L β r (markVector [0, i]) < ⊤ ∧ cycleSum L β r a < ⊤ ∧
          normalizedCycleSum L β r (markVector [0, i]) + normalizedCycleSum L β r a ≤
            C * flowLambda L β ^ (-ν))
    (r : ℕ) [NeZero r] (hr : 2 ≤ r) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let e₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          timeDeriv L (fun b' => c₂ b' r i) b + ((r : ℝ) - 1) * c₂ b r i -
            (((i.val : ℝ) + 1) * c₂ b (r + 1) i.succ +
              ((r : ℝ) - i.val + 1) * c₂ b (r + 1) i.castSucc)
        |θ r| ≤ C * lam ∧
        (∀ i : Fin r, i ≠ 0 →
          DifferentiableAt ℝ (fun b => c₂ b r i) (β : ℝ) ∧ |e₂ β r i| ≤ C * lam ^ c) ∧
        ((r : ℝ) - 1) * cycleConst r = ((r : ℝ) + 2) * cycleConst (r + 1) := by
  obtain ⟨c, hc, generator⟩ :=
    h_marked_cycle_generator_with_remainder r Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min (2 * c) (1 / 2), by positivity, ?_⟩
  intro M
  obtain ⟨τe₀, hτe₀, generator⟩ := generator M
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨gen, A, hA, N₁, rem⟩ :=
    generator τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  obtain ⟨w, hw, _, _, _, _, _, _, N₂, win⟩ :=
    h_stopped_scale_window 1 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨B, hB, N₃, crude⟩ :=
    h_fixed_rank_crude_cycle_bound r inferInstance hr (1 / 2) (by norm_num) δ M c₀ K K' hc₀ hc₀1
  let D : ℝ := 4 * r + 11
  have hD : 0 < D := by unfold D; positivity
  refine ⟨A + D * B + D, by positivity, max (max N₁ N₂) (max N₃ 1), ?_⟩
  intro L hL T standing b hb h₀ ht
  have hist : EntryHistory L δ M c₀ K K' T := standing.1
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hL
  obtain ⟨h₃, hL'⟩ := max_le_iff.mp h₂
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp h₁
  have hs : ENNReal.ofReal b < criticalIntensity L := by simpa using hb
  have hh : entryS0 L / 2 ≤ flowTime L b :=
    (half_le_self (by unfold entryS0; positivity : 0 ≤ entryS0 L)).trans h₀
  obtain ⟨_, post, full⟩ := win L h₂ T hist
  obtain ⟨hbhalf, _, _, hgl, _⟩ := full b hb hh ht
  have hp : 0 < (b : ℝ) := lt_of_lt_of_le (by norm_num) hbhalf
  have hl := flowLambda_pos hL' hp hs
  have hg : 0 < flowG L b := lt_of_lt_of_le (by positivity) hgl
  have hsmall : flowLambda L b ≤ 1 := by
    obtain ⟨s, hsb, _, heq⟩ := (post b hb h₀ ht).2.2.2.2
    have hm := Auxiliary269.flowTime_mono_real s.coe_nonneg (NNReal.coe_le_coe.mpr hsb) hs
    rw [heq, one_mul, one_div, Real.log_inv] at hm
    exact le_of_not_gt fun h => (not_le_of_gt (Real.log_pos h)) (by linarith)
  obtain ⟨hgr, _, hld, _⟩ := hist.1.2.2.2 b hp.le hs hh ht
  obtain ⟨hd, hθ⟩ := theta_bound r hl hist.1.2.1 hgr hld
  refine ⟨hθ.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hl.le),
    ?_, recurrence r hr⟩
  intro i hi
  have deriv := ((gen L hL' b hb r hr le_rfl).1 i hi).2.2
  obtain ⟨diff, eq⟩ := normalized_eq i hp hs hg hl hd _ deriv
  refine ⟨diff, ?_⟩
  let m : Fin 3 → Fin r := fun j => if j = 0 then 0 else i
  have hm : 2 ≤ (Finset.univ.image m).card := by
    apply Finset.one_lt_card.mpr
    exact ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [m]⟩,
      i, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp [m]⟩, hi.symm⟩
  have he := rem L h₁ T standing b hb h₀ ht r hr le_rfl i hi m hm
  have hc' := chiReal_pos hs
  have hu : 0 < cycleUnitU L b r := by unfold cycleUnitU; positivity
  have hz : 0 < zetaReal L b := zero_lt_one.trans_le (one_le_zetaReal hs)
  have he' := (le_add_of_nonneg_right
    (div_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hg.le hc'.le) hu.le)
      hz.le))).trans he
  have hx := (crude L h₃ T hist b hb h₀ ht i (markVector [0, i, i]) hi
    (by rw [sum_markVector]; rfl) ⟨0, i, hi.symm, List.count_pos_iff.mpr (by simp),
      List.count_pos_iff.mpr (by simp)⟩).2.2
  have nn (a : Fin r → ℕ) : 0 ≤ normalizedCycleSum L b r a := by
    unfold normalizedCycleSum
    positivity
  have hx' := (le_add_of_nonneg_right (nn _)).trans hx
  rw [← abs_of_nonneg (nn (markVector [0, i]))] at hx'
  simp only [Real.toNNReal_coe] at eq ⊢
  rw [eq]
  apply combine_errors hl hsmall hA hB hD _ hx' hθ
  rw [abs_div, abs_of_pos (mul_pos (mul_pos hg hc') hu)]
  exact he'

end Z6
