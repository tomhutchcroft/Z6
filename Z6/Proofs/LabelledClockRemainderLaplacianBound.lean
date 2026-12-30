module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.EntryStanding
import Z6.Analysis.Interpolation
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import all Z6.Proofs.GenuineCycleTopRankProfileCurvature
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Coordinate interpolation for the labelled clock remainder

The uniform bound fixes the exponent for each stop parameter.
-/

public section

open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace Z6
namespace Auxiliary1057

private theorem chooseOrder {c : ℝ} (hc : 0 < c) :
    ∃ j : ℕ, 2 ≤ j ∧ c / 2 ≤ c * (1 - 1 / (j : ℝ)) - 2 / (j : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (2 + c) / c)
  let j := max 2 n
  have hj : 2 ≤ j := le_max_left _ _
  have hj' : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have h : 2 * (2 + c) / c < (j : ℝ) := hn.trans_le (by exact_mod_cast le_max_right 2 n)
  rw [div_lt_iff₀ hc] at h
  refine ⟨j, hj, ?_⟩
  field_simp
  linarith

open Set

private theorem curvature {j : ℕ} (hj : 2 ≤ j) :
    ∃ C > (0 : ℝ), ∀ (F : EuclideanSpace ℝ (Fin 6) → ℂ) (ξ U ε K : ℝ), 0 ≤ ξ → 0 < U → 0 ≤ ε → 0 ≤ K →
    (∀ k, ‖k‖ * ξ ≤ 1 → ‖F k‖ / U ≤ ε) →
    (∀ k, ‖k‖ * ξ ≤ 1 → ContDiffAt ℝ (2 * j : ℕ) F k ∧
      ∀ e : Fin 6, ‖iteratedDeriv (2 * j) (fun u : ℝ =>
        F (k + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤ K * ξ ^ (2 * j) * U) →
    ContDiffAt ℝ 2 F 0 ∧ ‖Laplacian.laplacian F 0‖ / (U * ξ ^ 2) ≤
      C * (ε + ε ^ (1 - 1 / (j : ℝ)) * K ^ (1 / (j : ℝ))) := by
  obtain ⟨C, hC⟩ := interpolation_bound.{0} hj
  refine ⟨6 * (|C| + 1), by positivity, ?_⟩
  intro F ξ U ε K hξ hU hε hK hs hd
  have hF := (hd 0 (by simp)).1
  have hF2 : ContDiffAt ℝ 2 F 0 := hF.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * j))
  refine ⟨hF2, ?_⟩
  rcases hξ.eq_or_lt with h|hξ
  · subst ξ
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,div_zero]
    positivity
  let B := ε + ε ^ (1 - 1 / (j : ℝ)) * K ^ (1 / (j : ℝ))
  have hB : 0 ≤ B := by unfold B; positivity
  have hline (e : Fin 6) :
      ‖iteratedDeriv 2 (fun u : ℝ => F (0 + u • EuclideanSpace.single e (1 : ℝ))) 0‖ /
        (U * ξ ^ 2) ≤ (|C| + 1) * B := by
    let v := EuclideanSpace.single e (1 : ℝ)
    let f := fun t : ℝ => F (ξ⁻¹ • (t • v)) / (U : ℂ)
    have hk (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ‖ξ⁻¹ • (t • v)‖ * ξ ≤ 1 := by
      have ht' := abs_le.mpr ht
      simp only [norm_smul, show ‖v‖ = 1 by simp [v], mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hξ)]
      field_simp
      exact ht'
    have hf (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ (2 * j : ℕ) f t := by
      have hlin : ContDiffAt ℝ (2 * j : ℕ) (fun t : ℝ => ξ⁻¹ • (t • v)) t := by fun_prop
      exact ((hd _ (hk t ht)).1.comp t hlin).div_const _
    have hsmall (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ‖f t‖ ≤ ε := by
      unfold f
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hU.le]
      exact hs _ (hk t ht)
    have hhigh (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
        ‖iteratedDerivWithin (2 * j) f (Icc (-1 : ℝ) 1) t‖ ≤ K := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) (hf t ht) ht]
      have hshift : iteratedDeriv (2 * j) f t = iteratedDeriv (2 * j) (fun s => f (t + s)) 0 := by
        simpa using (congrFun (iteratedDeriv_comp_const_add (2 * j) f t) 0).symm
      have he : (fun s => f (t + s)) = fun s : ℝ => F (ξ⁻¹ • (t • v + s • v)) / (U : ℂ) := by
        funext s; simp only [f, add_smul]
      have h := hd _ (hk t ht)
      rw [hshift, he, Auxiliary861.line_scale F ξ U (t • v) e h.1, norm_smul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hU.le, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h.2 e) hU.le)
        (by positivity : 0 ≤ ξ⁻¹ ^ (2 * j))).trans_eq ?_
      rw [inv_pow]
      field_simp
    have hi := hC ℂ f ε K (fun t ht => (hf t ht).contDiffWithinAt) hsmall hhigh
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h2 : ContDiffAt ℝ (2 : ℕ) f 0 :=
      (hf 0 h0).of_le (by exact_mod_cast (by omega : 2 ≤ 2 * j))
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) h2 h0] at hi
    have he := Auxiliary861.line_scale (n := 2) F ξ U 0 e (by simpa using hF2)
    simp only [smul_zero, zero_add] at he
    simp only [f, v, he, norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hU.le,
      inv_pow, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ξ))] at hi
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) hB)
    refine le_trans (le_of_eq ?_) hi
    simp only [zero_add]
    field_simp
  rw [Auxiliary861.laplacian_eq_sum_lines F 0 hF2]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum (fun e _ => hline e)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B]
  push_cast
  ring

private theorem curvature_power {j : ℕ} (hj : 2 ≤ j) {a A D : ℝ} (ha : 0 < a)
    (hA : 0 < A) (hD : 0 < D) :
    ∃ C > (0 : ℝ), ∀ (F : EuclideanSpace ℝ (Fin 6) → ℂ) (ξ U lam : ℝ),
    0 ≤ ξ → 0 < U → 0 < lam → lam ≤ 1 →
    (∀ k, ‖k‖ * ξ ≤ 1 → ‖F k‖ / U ≤ A * lam ^ a) →
    (∀ k, ‖k‖ * ξ ≤ 1 → ContDiffAt ℝ (2 * j : ℕ) F k ∧
      ∀ e : Fin 6, ‖iteratedDeriv (2 * j) (fun u : ℝ =>
        F (k + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤ D * U * ξ ^ (2 * j) * lam ^ (-(2 : ℤ))) →
    ContDiffAt ℝ 2 F 0 ∧ ‖Laplacian.laplacian F 0‖ / (U * ξ ^ 2) ≤
      C * lam ^ (a * (1 - 1 / (j : ℝ)) - 2 / (j : ℝ)) := by
  obtain ⟨I,hI,hi⟩ := curvature hj
  refine ⟨I * (A + A ^ (1 - 1 / (j : ℝ)) * D ^ (1 / (j : ℝ))), by positivity, ?_⟩
  intro F ξ U lam hξ hU hl hl1 hs hd
  have h := hi F ξ U (A * lam ^ a) (D * lam ^ (-2 : ℝ)) hξ hU (by positivity) (by positivity) hs
    (fun k hk => ⟨(hd k hk).1, fun e => ((hd k hk).2 e).trans_eq (by
      rw [← Real.rpow_intCast]; push_cast; ring)⟩)
  have hp := Auxiliary861.power_bound hj ha hA.le hD.le (le_refl 0) hl hl1 rfl
  simp only [add_zero] at hp
  rw [mul_assoc I]
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left hp hI.le)⟩

end Auxiliary1057

set_option linter.unusedVariables false in
/-- Interpolate in physical frequency at the order chosen from the uniform power. -/
theorem labelled_clock_remainder_laplacian_bound_of_inputs
    (h_labelled_clock_remainder_uniform_bound :
      ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let θ (k : EuclideanSpace ℝ (Fin 6)) := F19.rescaledTorusFrequency 1 k
        let phase (k : EuclideanSpace ℝ (Fin 6)) (d : Site) : ℂ := mFourier d (θ k)
        let logTau (k : EuclideanSpace ℝ (Fin 6)) (b : ℝ) :=
          Real.log (chiReal L b * phi L b.toNNReal (θ k))
        let Λ (k : EuclideanSpace ℝ (Fin 6)) := derivWithin (logTau k) (Set.Ici 0) β
        let R (φ : ℕ → ℂ) (k : EuclideanSpace ℝ (Fin 6)) :=
          labelledAttachmentX L β (phase k) φ + labelledAttachmentY L β (phase k) φ -
            (2 * Λ k : ℝ) * clockLabelledH L β (phase k) φ -
            labelledDomainLoss L β (phase k) φ + labelledInternalOpening L β (phase k) φ
        let ξ := corrLength L β
        let unit := flowG L β * chiReal L β * cycleUnitU L β 2
        let lam := flowLambda L β
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          let f := R test
          0 < ξ ∧ 0 < unit ∧ 0 < lam ∧ 1 ≤ clockScale L β ∧
          (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            0 < chiReal L β * phi L β (θ k) ∧
            DifferentiableWithinAt ℝ (logTau k) (Set.Ici 0) β ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              phase k (p.2.2.2 - p.2.2.1) * test p.2.1) (clockLabelledMeasure L β)) ∧
          (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ‖f k‖ ≤ C * lam ^ c * unit))
    (h_labelled_clock_remainder_even_partial_bound :
      ∀ (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∀ j : ℕ, 1 ≤ j → ∀ M_B : ℝ, ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let θ (k : EuclideanSpace ℝ (Fin 6)) := F19.rescaledTorusFrequency 1 k
        let phase (k : EuclideanSpace ℝ (Fin 6)) (d : Site) : ℂ := mFourier d (θ k)
        let logTau (k : EuclideanSpace ℝ (Fin 6)) (b : ℝ) :=
          Real.log (chiReal L b * phi L b.toNNReal (θ k))
        let Λ (k : EuclideanSpace ℝ (Fin 6)) := derivWithin (logTau k) (Set.Ici 0) β
        let R (φ : ℕ → ℂ) (k : EuclideanSpace ℝ (Fin 6)) :=
          labelledAttachmentX L β (phase k) φ + labelledAttachmentY L β (phase k) φ -
            (2 * Λ k : ℝ) * clockLabelledH L β (phase k) φ -
            labelledDomainLoss L β (phase k) φ + labelledInternalOpening L β (phase k) φ
        let ξ := corrLength L β
        let unit := flowG L β * chiReal L β * cycleUnitU L β 2
        let lam := flowLambda L β
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          let f := R test
          0 < ξ ∧ 0 < unit ∧ 0 < lam ∧ 1 ≤ clockScale L β ∧
          (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            0 < chiReal L β * phi L β (θ k) ∧
            DifferentiableWithinAt ℝ (logTau k) (Set.Ici 0) β ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              phase k (p.2.2.2 - p.2.2.1) * test p.2.1) (clockLabelledMeasure L β)) ∧
          ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ContDiffAt ℝ (2 * j : ℕ) f k ∧
            ∀ i : Fin 6, ‖iteratedDeriv (2 * j)
              (fun a : ℝ => f (k + a • EuclideanSpace.single i (1 : ℝ))) 0‖ ≤
              C * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)) * unit)
    (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M_B : ℝ,
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let θ (k : EuclideanSpace ℝ (Fin 6)) := F19.rescaledTorusFrequency 1 k
        let phase (k : EuclideanSpace ℝ (Fin 6)) (d : Site) : ℂ := mFourier d (θ k)
        let logTau (k : EuclideanSpace ℝ (Fin 6)) (b : ℝ) :=
          Real.log (chiReal L b * phi L b.toNNReal (θ k))
        let Λ (k : EuclideanSpace ℝ (Fin 6)) := derivWithin (logTau k) (Set.Ici 0) β
        let R (φ : ℕ → ℂ) (k : EuclideanSpace ℝ (Fin 6)) :=
          labelledAttachmentX L β (phase k) φ + labelledAttachmentY L β (phase k) φ -
            (2 * Λ k : ℝ) * clockLabelledH L β (phase k) φ -
            labelledDomainLoss L β (phase k) φ + labelledInternalOpening L β (phase k) φ
        let ξ := corrLength L β
        let unit := flowG L β * chiReal L β * cycleUnitU L β 2
        let lam := flowLambda L β
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          let f := R test
          0 < ξ ∧ 0 < unit ∧ 0 < lam ∧ 1 ≤ clockScale L β ∧
          (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            0 < chiReal L β * phi L β (θ k) ∧
            DifferentiableWithinAt ℝ (logTau k) (Set.Ici 0) β ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              phase k (p.2.2.2 - p.2.2.1) * test p.2.1) (clockLabelledMeasure L β)) ∧
          ContDiffAt ℝ 2 f 0 ∧
          ‖Laplacian.laplacian f 0‖ ≤ C * lam ^ (c / 2) * unit * ξ ^ 2 := by
  intro M_B
  obtain ⟨c, hc, τ, hτ, hs⟩ := h_labelled_clock_remainder_uniform_bound
    Cb CopAbs δ c₀ Ce K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨j, hj, hjc⟩ := Auxiliary1057.chooseOrder hc
  obtain ⟨D, hD, Ld, _, hd⟩ := h_labelled_clock_remainder_even_partial_bound
    δ c₀ K K' hδ hc₀ hc₀₁ j (by omega) M_B
  refine ⟨c, hc, τ, hτ, ?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨A, hA, Ls, hLs, hs⟩ := hs τe hτe hτe' Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, hi⟩ := Auxiliary1057.curvature_power hj hc hA hD
  obtain ⟨Lx, hx⟩ := Auxiliary269.exists_entryJ_small hc₀ one_pos
  refine ⟨C, hC, max Ls (max Ld Lx), hLs.trans (le_max_left _ _), ?_⟩
  intro L hL T hE hStop hVar β hβ h₀ hT θ phase logTau Λ R ξ unit lam z hz test f
  simp only [max_le_iff] at hL
  have hL1 := hLs.trans hL.1
  have hlam : lam ≤ 1 :=
    (Auxiliary269.lambda_le_of_stopped hL1 hE.1 hβ h₀ hT).2.trans (hx L hL.2.2 hL1)
  obtain ⟨hξ, hu, hl, hscale, hk, hsmall⟩ := hs L hL.1 T hE hStop hVar β hβ h₀ hT z hz
  have hh := (hd L hL.2.1 T hE.1 hStop β hβ h₀ hT z hz).2.2.2.2.2
  refine ⟨hξ, hu, hl, hscale, hk, ?_⟩
  have hb := hi f ξ unit lam hξ.le hu hl hlam
    (fun k h => (div_le_iff₀ hu).mpr (hsmall k h))
    (fun k h => ⟨(hh k h).1, fun i => ((hh k h).2 i).trans_eq (by ring)⟩)
  refine ⟨hb.1, ?_⟩
  rw [mul_assoc (C * lam ^ (c / 2))]
  apply (div_le_iff₀ (mul_pos hu (sq_pos_of_pos hξ))).mp
  exact hb.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hl hlam hjc) hC.le)

end Z6
