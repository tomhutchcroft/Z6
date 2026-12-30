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
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Filtered scalar mass and volume–clock variance

Combine the scalar and variance estimates with a single list of errors. The minimum decay exponent
and the concatenated list of powers are chosen before the entry data.
-/

public section

open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Pointwise

namespace Z6

private theorem recutR_lower_clock_error_exponent (E : List ClockErrorTerm)
    (c : Set.Ioi (0 : ℝ)) (hE : ∀ e ∈ E, 0 ≤ e.coefficient)
    (hc : ∀ e ∈ E, (c : ℝ) ≤ e.exponent) (m : ℕ) {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    0 ≤ clockAdmissibleError E m x ∧
    clockAdmissibleError E m x ≤
      clockAdmissibleError (E.map fun e => { e with exponent := c }) m x := by
  induction E with
  | nil => simp [clockAdmissibleError]
  | cons e E ih =>
    obtain ⟨ht, hle⟩ := ih (fun a ha => hE a (List.mem_cons_of_mem _ ha))
      (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    have hb : (0 : ℝ) ≤ e.base := zero_le_one.trans e.base.property
    have hw : 0 ≤ e.coefficient * (m : ℝ) ^ (e.power : ℝ) * (e.base : ℝ) ^ m :=
      mul_nonneg (mul_nonneg (hE e List.mem_cons_self)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hb _)
    simp only [clockAdmissibleError, List.map_cons, List.sum_cons]
    exact ⟨add_nonneg (mul_nonneg hw (Real.rpow_nonneg hx.le _)) ht,
      add_le_add (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx₁ (hc e List.mem_cons_self)) hw) hle⟩

/-- The scalar premise supplies integrability and the H bound. The variance premise supplies
integrability and the closure bound for the weighted square. -/
theorem clock_filtered_scalar_mass_and_volume_clock_variance_of_inputs_v2
    (h_clock_filtered_H_mass_via_closure : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (_hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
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
        ∀ m ≥ 3 * q + 10,
          let lam := flowLambda L β
          let n := clockScale L β
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
          let H := ∫ N, W N ∂clockH L β
          let model (r : ℝ) := r⁻¹ * (1 + 2 * r) * clockFilterKernel m r
          Integrable W (clockH L β) ∧
          Integrable (fun p : Finset Site × ℕ => W p.2) (clockClosureMeasure L β) ∧
          Integrable model clockRadialMeasure ∧
          |clockClosure L β (fun _ N => W N) - (∫ r, model r ∂clockRadialMeasure)| ≤
            C * 8 ^ m * lam ^ c ∧
          H ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3 + clockAdmissibleError E m lam)
    (h_clock_filtered_closure_volume_variance : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (_hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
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
        ∀ m ≥ 3 * q + 10,
          let lam := flowLambda L β
          let n := clockScale L β
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
          let V (Z : ℝ) (N : ℕ) := (Z - scaledClock n N) ^ 2 * W N
          let square (r : ℝ) := clockFilter m (fun z : ℝ => clockRadialKernel z r ^ 2)
          let model (r : ℝ) := (1 + 2 * r) * square r
          let correction (r z : ℝ) :=
            let gz := clockRadialKernel z r
            (1 + 2 * r) * (gz ^ 2 * ((1 - z / n) / n) + 2 * r * (z / n) ^ 2 * gz ^ 3)
          let filteredCorrection (r : ℝ) := clockFilter m (correction r)
          1 ≤ n ∧
          Integrable (fun p : Finset Site × ℕ =>
            V (normalizedVolume L β p.1) p.2) (clockClosureMeasure L β) ∧
          Integrable model clockRadialMeasure ∧
          Integrable filteredCorrection clockRadialMeasure ∧
          |∫ r, filteredCorrection r ∂clockRadialMeasure| ≤ C * 8 ^ m / n ∧
          (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ square r ∧
            square r ≤ ((m : ℝ) + 1) * clockFilterKernel m r) ∧
          |clockClosure L β V - (∫ r, model r ∂clockRadialMeasure)| ≤ clockAdmissibleError E m lam ∧
          clockClosure L β V ≤
            C * clockFilterKernel m 1 / (m : ℝ) ^ 2 + clockAdmissibleError E m lam)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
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
        ∀ m ≥ 3 * q + 10,
          let lam := flowLambda L β
          let n := clockScale L β
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
          let H := ∫ N, W N ∂clockH L β
          let V (Z : ℝ) (N : ℕ) := (Z - scaledClock n N) ^ 2 * W N
          Integrable W (clockH L β) ∧
          Integrable (fun p : Finset Site × ℕ =>
            V (normalizedVolume L β p.1) p.2) (clockClosureMeasure L β) ∧
          H ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3 + clockAdmissibleError E m lam ∧
          clockClosure L β V ≤
            C * clockFilterKernel m 1 / (m : ℝ) ^ 2 + clockAdmissibleError E m lam := by
  obtain ⟨cH, hcH, pH, τH, hτH, mass⟩ :=
    h_clock_filtered_H_mass_via_closure Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨cV, hcV, pV, τV, hτV, variance⟩ :=
    h_clock_filtered_closure_volume_variance Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce
      rowLoss rowDecay rowWindow rowPower rowWidth
  let c : Set.Ioi (0 : ℝ) := ⟨min cH cV, lt_min hcH hcV⟩
  refine ⟨c.val, c.property, (pH ++ pV).map (fun p => (p.1, p.2.1, c)),
    min τH τV, lt_min hτH hτV, ?_⟩
  intro τ hτ hτle Klook r s t Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform
    Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv profileOrder hOrder
  obtain ⟨CH, hCH, EH, hpH, hnH, heH, LH, hH⟩ :=
    mass τ hτ (hτle.trans (min_le_left _ _)) Klook r s t Re ae radius threshold cut
      CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv profileOrder hOrder
  obtain ⟨CV, -, EV, hpV, hnV, heV, LV, hV⟩ :=
    variance τ hτ (hτle.trans (min_le_right _ _)) Klook r s t Re ae radius threshold cut
      CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv profileOrder hOrder
  let lower := fun e : ClockErrorTerm => { e with exponent := c }
  obtain ⟨N, hN⟩ := Auxiliary269.exists_entryJ_small hc₀ one_pos
  refine ⟨max CH CV, hCH.trans_le (le_max_left _ _), (EH ++ EV).map lower,
    ?_, ?_, ?_, max (max LH LV) (max N 1), ?_⟩
  · rw [← hpH, ← hpV, ← List.map_append, List.map_map, List.map_map]
    rfl
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact (List.mem_append.mp ha).elim (hnH a) (hnV a)
  · intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    rfl
  intro L hL T hEntry hStop hVar hLoss β hβ hs ht m hm
  obtain ⟨⟨hlH, hlV⟩, hlN, hl1⟩ := (max_le_iff.mp hL).imp max_le_iff.mp max_le_iff.mp
  obtain ⟨hb, hl⟩ := Auxiliary269.lambda_le_of_stopped hl1 hEntry.1 hβ hs ht
  have hx : 0 < flowLambda L β :=
    flowLambda_pos hl1 (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hb)
      (by rwa [ENNReal.ofReal_coe_nnreal])
  have hx₁ := hl.trans (hN L hlN hl1)
  obtain ⟨hiH, -, -, -, hmass⟩ := hH L hlH T hEntry hStop hVar hLoss β hβ hs ht m hm
  obtain ⟨-, hiV, -, -, -, -, -, hvariance⟩ :=
    hV L hlV T hEntry hStop hVar hLoss β hβ hs ht m hm
  obtain ⟨hzH, hleH⟩ := recutR_lower_clock_error_exponent EH c hnH
    (fun e he => (min_le_left cH cV).trans_eq (heH e he).symm) m hx hx₁
  obtain ⟨hzV, hleV⟩ := recutR_lower_clock_error_exponent EV c hnV
    (fun e he => (min_le_right cH cV).trans_eq (heV e he).symm) m hx hx₁
  have herr : clockAdmissibleError EH m (flowLambda L β) +
      clockAdmissibleError EV m (flowLambda L β) ≤
      clockAdmissibleError ((EH ++ EV).map lower) m (flowLambda L β) := by
    rw [List.map_append, clockAdmissibleError, clockAdmissibleError, clockAdmissibleError,
      List.map_append, List.sum_append]
    exact add_le_add hleH hleV
  have hk : 0 ≤ clockFilterKernel m 1 := by rw [clockFilterKernel_one]; positivity
  refine ⟨hiH, hiV, hmass.trans (add_le_add ?_ ((le_add_of_nonneg_right hzV).trans herr)),
    hvariance.trans (add_le_add ?_ ((le_add_of_nonneg_left hzH).trans herr))⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hk)
      (by positivity)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hk)
      (by positivity)

end Z6
