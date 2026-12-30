module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Defs.EntryStanding
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# High part of the truncation of the exploration rate

Layer-cake estimate for the part of `g` above the height `h`, followed by the crude bound at `q =
2r`, `1/r = 1/p + 1/3`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2992

theorem aux39_pointwise (r p h : ℝ) (hr : 0 < r) (hrp : r < p) (hh : 0 < h)
    (g : (Fin 6 → ℤ) → ℝ≥0∞) (x : Fin 6 → ℤ) :
    ((if ENNReal.ofReal h < g x then g x else 0).toReal) ^ r ≤
      h ^ (r - p) * (g x).toReal ^ p := by
  by_cases hx : ENNReal.ofReal h < g x
  · simp only [hx, ↓reduceIte]
    by_cases ht : g x = ⊤
    · rw [ht, ENNReal.toReal_top, Real.zero_rpow hr.ne', Real.zero_rpow (by linarith : p ≠ 0),
        mul_zero]
    · have hG : h < (g x).toReal := (ENNReal.ofReal_lt_iff_lt_toReal hh.le ht).1 hx
      have hGpos : 0 < (g x).toReal := hh.trans hG
      calc (g x).toReal ^ r = (g x).toReal ^ (r - p) * (g x).toReal ^ p := by
            rw [← Real.rpow_add hGpos]; ring_nf
        _ ≤ h ^ (r - p) * (g x).toReal ^ p :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hh hG.le (by linarith)) (by positivity)
  · simp only [hx, ↓reduceIte, ENNReal.toReal_zero, Real.zero_rpow hr.ne']
    positivity

theorem aux39_real (ξ lam p r B x α : ℝ) (hξ : 0 < ξ) (hlam : 0 < lam) (hr : 0 < r)
    (hrp : r < p) (hrel : 3 * (p - r) = p * r) (hx : 0 ≤ x) (hα : 0 < α)
    (hmain : x ^ r ≤ (lam ^ (-B) * (ξ ^ (6 * (1 - p⁻¹)) * α) * ξ ^ (-(6 : ℝ))) ^ (r - p) *
      α ^ p) :
    ξ ^ (6 * (1 - r⁻¹)) * x ≤ lam ^ (B * p / 3) * (ξ ^ (6 * (1 - p⁻¹)) * α) := by
  have hp : 0 < p := hr.trans hrp
  have hn : 0 < ξ ^ (6 * (1 - p⁻¹)) * α := by positivity
  have hv : 0 ≤ lam ^ (B * p / 3) * (ξ ^ (6 * (1 - p⁻¹)) * α) := by positivity
  rw [← Real.rpow_le_rpow_iff (by positivity) hv hr, Real.mul_rpow (by positivity) hx,
    ← Real.rpow_mul hξ.le]
  have key : ξ ^ (6 * (1 - r⁻¹) * r) * ((lam ^ (-B) * (ξ ^ (6 * (1 - p⁻¹)) * α) *
      ξ ^ (-(6 : ℝ))) ^ (r - p) * α ^ p) =
      (lam ^ (B * p / 3) * (ξ ^ (6 * (1 - p⁻¹)) * α)) ^ r := by
    have hpos1 : 0 < ξ ^ (6 * (1 - r⁻¹) * r) * ((lam ^ (-B) * (ξ ^ (6 * (1 - p⁻¹)) * α) *
      ξ ^ (-(6 : ℝ))) ^ (r - p) * α ^ p) := by positivity
    have hpos2 : 0 < (lam ^ (B * p / 3) * (ξ ^ (6 * (1 - p⁻¹)) * α)) ^ r := by positivity
    apply Real.log_injOn_pos hpos1 hpos2
    have hr' : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
    have hp' : p⁻¹ * p = 1 := inv_mul_cancel₀ hp.ne'
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
    linear_combination (B * Real.log lam / 3) * hrel - (6 * Real.log ξ) * hr' + (6 * Real.log ξ) * hp'
  calc ξ ^ (6 * (1 - r⁻¹) * r) * x ^ r
      ≤ ξ ^ (6 * (1 - r⁻¹) * r) * ((lam ^ (-B) * (ξ ^ (6 * (1 - p⁻¹)) * α) *
        ξ ^ (-(6 : ℝ))) ^ (r - p) * α ^ p) := by gcongr
    _ = _ := key

theorem aux39_lintegral (r p h : ℝ) (hr : 0 < r) (hrp : r < p) (hh : 0 < h)
    (g : (Fin 6 → ℤ) → ℝ≥0∞) :
    eLpNorm (fun x => (if ENNReal.ofReal h < g x then g x else 0).toReal) (ENNReal.ofReal r)
        Measure.count ^ r ≤
      ENNReal.ofReal (h ^ (r - p)) *
        eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal p) Measure.count ^ p := by
  have hp : 0 < p := hr.trans hrp
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  rw [eLpNorm_eq_eLpNorm' hr0 ENNReal.ofReal_ne_top (measurable_of_countable _).aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top (measurable_of_countable _).aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hp.le, lintegral_count, lintegral_count,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', one_div_mul_cancel hp.ne',
    ENNReal.rpow_one, ENNReal.rpow_one, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  rw [Real.eNorm_eq_ofReal (ENNReal.toReal_nonneg), Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr.le,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _)]
  exact ENNReal.ofReal_le_ofReal (aux39_pointwise r p h hr hrp hh g x)

theorem aux39_scaled (ξ lam p r B : ℝ) (hξ : 0 < ξ) (hlam : 0 < lam) (hr : 0 < r)
    (hrp : r < p) (hrel : 3 * (p - r) = p * r) (g : (Fin 6 → ℤ) → ℝ≥0∞) :
    ENNReal.ofReal (ξ ^ (6 * (1 - r⁻¹))) *
      eLpNorm (fun x => (if ENNReal.ofReal (lam ^ (-B) *
        (ENNReal.ofReal (ξ ^ (6 * (1 - p⁻¹))) *
          eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal p) Measure.count).toReal *
          ξ ^ (-(6 : ℝ))) < g x then g x else 0).toReal) (ENNReal.ofReal r) Measure.count ≤
      ENNReal.ofReal (lam ^ (B * p / 3)) *
        (ENNReal.ofReal (ξ ^ (6 * (1 - p⁻¹))) *
          eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal p) Measure.count) := by
  have hp : 0 < p := hr.trans hrp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hcp0 : ENNReal.ofReal (ξ ^ (6 * (1 - p⁻¹))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hlam0 : ENNReal.ofReal (lam ^ (B * p / 3)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  generalize hf : (fun x => (g x).toReal) = G
  generalize ha : eLpNorm G (ENNReal.ofReal p) Measure.count = a
  by_cases hat : a = ⊤
  · rw [hat, ENNReal.mul_top hcp0, ENNReal.mul_top hlam0]
    exact le_top
  by_cases hn0 : (ENNReal.ofReal (ξ ^ (6 * (1 - p⁻¹))) * a).toReal = 0
  · have ha0 : a = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 hn0 with h | h
      · exact (mul_eq_zero.1 h).resolve_left hcp0
      · exact absurd h (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hat)
    have hG : ∀ x, G x = 0 := by
      have := (eLpNorm_eq_zero_iff hp0).1 (ha.trans ha0)
      exact fun x => Measure.ae_count_iff.1 this x
    have hz : (fun x => (if ENNReal.ofReal (lam ^ (-B) *
        (ENNReal.ofReal (ξ ^ (6 * (1 - p⁻¹))) * a).toReal * ξ ^ (-(6 : ℝ))) < g x then g x
          else 0).toReal) = 0 := by
      funext x
      have hgx : (g x).toReal = 0 := by rw [← hf] at hG; exact hG x
      by_cases hx : ENNReal.ofReal (lam ^ (-B) *
        (ENNReal.ofReal (ξ ^ (6 * (1 - p⁻¹))) * a).toReal * ξ ^ (-(6 : ℝ))) < g x
      · simp only [hx, ↓reduceIte, hgx, Pi.zero_apply]
      · simp only [hx, ↓reduceIte, ENNReal.toReal_zero, Pi.zero_apply]
    rw [hz, eLpNorm_zero, mul_zero]
    exact zero_le
  · have hnpos : 0 < (ENNReal.ofReal (ξ ^ (6 * (1 - p⁻¹))) * a).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn0)
    set h : ℝ := lam ^ (-B) * (ENNReal.ofReal (ξ ^ (6 * (1 - p⁻¹))) * a).toReal *
      ξ ^ (-(6 : ℝ)) with hh
    have hhpos : 0 < h := by positivity
    have hmain := aux39_lintegral r p h hr hrp hhpos g
    rw [hf, ha] at hmain
    generalize hX : eLpNorm (fun x => (if ENNReal.ofReal h < g x then g x else 0).toReal)
      (ENNReal.ofReal r) Measure.count = X at hmain ⊢
    have hRHS : ENNReal.ofReal (h ^ (r - p)) * a ^ p ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le hat)
    have hXt : X ≠ ⊤ := by
      intro hX'
      rw [hX', ENNReal.top_rpow_of_pos hr] at hmain
      exact hRHS (top_le_iff.1 hmain)
    obtain ⟨x, hx0, hxX⟩ : ∃ x : ℝ, 0 ≤ x ∧ X = ENNReal.ofReal x :=
      ⟨X.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hXt).symm⟩
    obtain ⟨α, hα0, haα⟩ : ∃ α : ℝ, 0 ≤ α ∧ a = ENNReal.ofReal α :=
      ⟨a.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hat).symm⟩
    subst hxX haα
    have hαpos : 0 < α := by
      rcases hα0.lt_or_eq with h' | h'
      · exact h'
      · exfalso; apply hn0; rw [← h']; simp
    have hnα : (ENNReal.ofReal (ξ ^ (6 * (1 - p⁻¹))) * ENNReal.ofReal α).toReal =
        ξ ^ (6 * (1 - p⁻¹)) * α := by
      rw [← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
    rw [ENNReal.ofReal_rpow_of_nonneg hx0 hr.le,
      ENNReal.ofReal_rpow_of_nonneg hα0 hp.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hhpos.le _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
    rw [hnα] at hh
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (aux39_real ξ lam p r B x α hξ hlam hr hrp hrel hx0 hαpos
      (hh ▸ hmain))

end Auxiliary2992

/-- High part of the truncation at height h = λ^(-B) N ξ^(-6), N = scaledNorm_p g, p = q₀/2: the
rate of g_hi := g times the indicator of (g > h) is λ^(B p/3 - D₁) N with D₁ independent of B (D₁ is
quantified before B). The constant D₀ of the crude bound is quantified before τe₀. -/
theorem aux37_exploration_rate_high_part_of_inputs
    (h_exploration_rate_crude_bound : ∀ (W : ℝ) (_hW : 0 < W) (m : ℝ) (_hm : 1 ≤ m) (q : ℝ) (_hq2 : 2 < q) (_hq4 : q ≤ 4) (A : ℝ) (_hA : 0 < A)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
    (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ D₀ > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
    ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
    ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (flowLambda L β ^ (-A)) →
      let rate := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        explorationRateNorm L βy β g p.1 p.2
      eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤
        ENNReal.ofReal (C * flowLambda L β ^ (-D₀)) *
          scaledNorm L β (ENNReal.ofReal (q / 2)) (fun x => (g x).toReal))
    (h_lattice_nikolskii : ∀ (p : ℝ) (_hp1 : 1 ≤ p),
    ∃ C > (0 : ℝ), ∀ ξ R : ℝ, 0 < ξ → 1 ≤ R →
      ∀ g : (Fin 6 → ℤ) → ℝ≥0∞, eLpNorm g 1 Measure.count < ⊤ →
        (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * ξ →
          (∑' x : Fin 6 → ℤ, ((g x).toReal : ℂ) • mFourier x θ) = 0) →
        ENNReal.ofReal (ξ ^ 6) * eLpNorm g ⊤ Measure.count ≤
          ENNReal.ofReal (C * R ^ (6 / p)) *
            (ENNReal.ofReal (ξ ^ (6 * (1 - p⁻¹))) * eLpNorm g (ENNReal.ofReal p) Measure.count))
    (W : ℝ) (hW : 0 < W) (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 3 < q₀) (hq₄ : q₀ ≤ 4) (A : ℝ) (hA : 0 < A)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ D₁ > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ B : ℝ, 0 < B → ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
    ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
    ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (flowLambda L β ^ (-A)) →
      let N := scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal)
      let h : ℝ := flowLambda L β ^ (-B) * N.toReal * corrLength L β ^ (-(6 : ℝ))
      let ghi := fun x => if ENNReal.ofReal h < g x then g x else 0
      let rate := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        explorationRateNorm L βy β ghi p.1 p.2
      eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤
        ENNReal.ofReal (C * flowLambda L β ^ (B * (q₀ / 2) / 3 - D₁)) * N := by
  have _ := h_lattice_nikolskii
  have _hp1 : 3 / 2 < q₀ / 2 := by linarith
  have hp2 : q₀ / 2 ≤ 2 := by linarith
  set p := q₀ / 2 with hpdef
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = 3 * p / (p + 3) := ⟨_, rfl⟩
  have hp0 : 0 < p := by linarith
  have hr1 : 1 < r := by
    rw [hrdef, lt_div_iff₀ (by linarith)]; linarith
  have hr0 : 0 < r := by linarith
  have hr6 : r ≤ 6 / 5 := by
    rw [hrdef, div_le_iff₀ (by linarith)]; linarith
  have hrp : r < p := by
    rw [hrdef, div_lt_iff₀ (by linarith)]; nlinarith
  have hrel : 3 * (p - r) = p * r := by
    rw [hrdef]; field_simp; ring
  obtain ⟨D₀, hD₀, τe₀, hτ₀, hcrude⟩ := h_exploration_rate_crude_bound W hW m hm (2 * r)
    (by linarith) (by linarith) A hA Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay
    rowWindow rowPower rowWidth
  refine ⟨D₀, hD₀, τe₀, hτ₀, ?_⟩
  intro τe hτ hτ' Klook po co mo tail Re ae radius threshold cut CI Cweak Cop Cprofile Cmark
    Cform cc pc tc pvc sc trc spc ec
  obtain ⟨C, hC, L₀, hL₀⟩ := hcrude τe hτ hτ' Klook po co mo tail Re ae radius
    threshold cut CI Cweak Cop Cprofile Cmark Cform cc pc tc pvc sc trc spc ec
  intro B _hB
  refine ⟨C, hC, max 1 L₀, ?_⟩
  intro L hL T hstand β hβ ht hT βy hy hy2 hχ1 hχ2 β' hβ' ht' hT' βy' hy' hy2' hχ1' hχ2' g hg N h ghi rate
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hL₀' : L₀ ≤ L := (le_max_right _ _).trans hL
  obtain ⟨hhalf, _⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hstand.1 hβ' ht' hT'
  obtain ⟨_, hd, hξ, _⟩ := Auxiliary269.stopped_facts hL₁ hβ' hhalf
  have hle : ∀ x, ghi x ≤ g x := fun x => by
    by_cases hx : ENNReal.ofReal h < g x
    · simp only [ghi, hx, ↓reduceIte, le_refl]
    · simp only [ghi, hx, ↓reduceIte, zero_le]
  have hg' : eLpNorm ghi 1 Measure.count + eLpNorm ghi 2 Measure.count +
      (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β' v) * ghi v) ≤
      ENNReal.ofReal (flowLambda L β' ^ (-A)) := by
    refine le_trans ?_ hg
    gcongr with v
    · exact eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable
        fun x => by simpa using hle x
    · exact eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable
        fun x => by simpa using hle x
    · exact hle v
  have hcr : eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β') ≤
      ENNReal.ofReal (C * flowLambda L β' ^ (-D₀)) *
        scaledNorm L β' (ENNReal.ofReal (2 * r / 2)) (fun x => (ghi x).toReal) :=
    hL₀ L hL₀' T hstand β hβ ht hT βy hy hy2 hχ1 hχ2 β' hβ' ht' hT' βy' hy' hy2' hχ1' hχ2'
      ghi hg'
  have hscaled : scaledNorm L β' (ENNReal.ofReal (2 * r / 2)) (fun x => (ghi x).toReal) ≤
      ENNReal.ofReal (flowLambda L β' ^ (B * p / 3)) * N := by
    have key := Auxiliary2992.aux39_scaled (corrLength L β') (flowLambda L β') p r B hξ hd hr0 hrp hrel g
    have h2 : 2 * r / 2 = r := by ring
    rw [h2]
    simpa only [scaledNorm, ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal hp0.le, ghi, h,
      N] using key
  refine hcr.trans ?_
  calc ENNReal.ofReal (C * flowLambda L β' ^ (-D₀)) *
        scaledNorm L β' (ENNReal.ofReal (2 * r / 2)) (fun x => (ghi x).toReal)
      ≤ ENNReal.ofReal (C * flowLambda L β' ^ (-D₀)) *
        (ENNReal.ofReal (flowLambda L β' ^ (B * p / 3)) * N) := by gcongr
    _ = ENNReal.ofReal (C * flowLambda L β' ^ (B * p / 3 - D₀)) * N := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub hd, Real.rpow_neg hd.le,
          div_eq_mul_inv]
        congr 2
        ring

end Z6
