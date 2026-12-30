module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.EntryStanding
import Z6.Proofs.MarkedAttachmentRowTraceBoundAux
import all Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Assembly.FlowGFlowVBounds
import Z6.Foundations.TwoPoint

/-!
# Boundary-row trace bound

The positive-source input is used twice. A short lookback controls the square diagram needed for
the initial piece, and the full lookback splits the row. The two dyadic trace inputs control the
small and large blocks respectively.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary352
open Set
open ENNReal (ofReal)
noncomputable section

open Auxiliary214

private theorem off_symm (A : Finset X) (ω : Bond → Bool) (v i : X) :
    i ∈ clusterOff A ω v → v ∈ clusterOff A ω i := by
  by_cases hv : v ∈ A
  · simp [clusterOff_of_mem hv]
  rw [clusterOff_of_notMem hv]
  intro h
  rw [clusterOff_of_notMem (Auxiliary257.notMem_of_mem_cluster_closeAt hv h)]
  exact (mem_cluster_comm _ _ _).mp h

private theorem row_eq (L : ℕ) (β : ℝ≥0) (A : Finset X) (v : X) :
    cE L β A v = ∑' i : {i : X // i ∉ A}, ofReal (attachWeight L A i) *
      twoPointOff L β A i v := by
  classical
  let f := fun i : X => ofReal (attachWeight L A i) * twoPointOff L β A i v
  have hs : Function.support f ⊆ {i | i ∉ A} := by
    intro i hi h
    apply hi
    simp [f, twoPointOff, clusterOff_of_mem (show i ∈ A from h)]
  refine Eq.trans ?_ (tsum_subtype_eq_of_support_subset hs).symm
  have eq (ω : Bond → Bool) : mergeRate L A (clusterOff A ω v) =
      ∑' i, {ω | v ∈ clusterOff A ω i}.indicator
        (fun _ => ofReal (attachWeight L A i)) ω := by
    rw [Auxiliary2966.mergeRate_as_sum, sum_tsum]
    refine tsum_congr fun i => ?_
    simp only [indicator_apply, mem_ofPred_eq,
      show i ∈ clusterOff A ω v ↔ v ∈ clusterOff A ω i from
        ⟨off_symm A ω v i, off_symm A ω i v⟩]
    split
    · exact (ENNReal.ofReal_sum_of_nonneg fun a _ => Bridge.interaction_nonneg L (i-a)).symm
    · simp
  unfold cE
  simp_rw [eq]
  rw [lintegral_tsum (fun i => (measurable_const.indicator
    (Auxiliary257.measurableSet_mem_clusterOff A i v)).aemeasurable)]
  refine tsum_congr fun i => ?_
  rw [lintegral_indicator_const (Auxiliary257.measurableSet_mem_clusterOff A i v)]
  rfl

private theorem parseval_site {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset X) :
    ∫⁻ θ : UnitAddTorus (Fin 6), ofReal (‖contactOperator L β (fourierMark θ) A‖ ^ 2) ≤
      ofReal ((flowG L β * chiReal L β * A.card)⁻¹ ^ 2) * mass2 (cE L β A) := by
  let Y := fun θ => ∑' y, (coef L β A y : ℂ) • mFourier y θ
  let c := (flowG L β * chiReal L β * A.card)⁻¹
  have eq (θ : UnitAddTorus (Fin 6)) :
      ofReal (‖contactOperator L β (fourierMark θ) A‖ ^ 2) = ofReal (c^2) * ‖Y θ‖ₑ ^ 2 := by
    rw [contactOperator_fourierMark_eq hL hb, ofReal_norm_sq, eNorm_mul, mul_pow,
      ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      sq_abs]
  simp_rw [eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_right
  refine (hy_forward _ (summable_norm_ofReal (summable_coef hL hb A)
    (coef_nonneg L β A))).trans_eq ?_
  refine tsum_congr fun i => ?_
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (coef_nonneg L β A i),
    coef_eq, ENNReal.ofReal_toReal (cE_ne_top hL hb A i)]

private theorem factor {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset X) :
    ofReal (corrLength L β^6) * ofReal (A.card / zetaReal L β) *
      ofReal ((flowG L β * chiReal L β * A.card)⁻¹ ^ 2) ≤
      ofReal (coeff L β) * (A.card : ℝ≥0∞)⁻¹ := by
  by_cases ha : A.card = 0
  · simp [ha]
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hz := zetaReal_pos' hb
  have he : ofReal ((A.card : ℝ)⁻¹) = (A.card : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_natCast]
  have h0 : 0 ≤ corrLength L β ^ 6 := by positivity
  rw [← he, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ coeff L β by unfold coeff; positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by unfold coeff; rw [mul_inv, mul_pow, inv_pow, ← div_eq_mul_inv]
                     field_simp)

private theorem parseval {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ θ, volumeBiased L β (fun A => ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
      ‖contactOperator L β (fourierMark θ) A‖ ^ 2)) ∂nuMeasure L β) ≤
      tr L β (cE L β) := by
  let w (A : Finset X) := wt L β A * ofReal (A.card / zetaReal L β)
  let g (A : Finset X) (θ : UnitAddTorus (Fin 6)) :=
    ofReal (‖contactOperator L β (fourierMark θ) A‖ ^ 2)
  have hm (A : Finset X) : Measurable (g A) :=
    ((continuous_T hL hb A).norm.pow 2).measurable.ennreal_ofReal
  have hz := zetaReal_pos' hb
  have eq (θ : UnitAddTorus (Fin 6)) :
      volumeBiased L β (fun A => ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
        ‖contactOperator L β (fourierMark θ) A‖ ^ 2)) = ∑' A, w A * g A θ := by
    rw [Auxiliary214.volumeBiased_eq_tsum hb]
    refine tsum_congr fun A => ?_
    rw [encard_toReal_coe, ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  simp_rw [eq]
  rw [nuMeasure, lintegral_smul_measure, smul_eq_mul,
    lintegral_tsum (fun A => ((hm A).const_mul (w A)).aemeasurable), ← ENNReal.tsum_mul_left,
    tr, traceRaw, Auxiliary214.volumeBiased_eq_tsum hb, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [lintegral_const_mul _ (hm A), finLift_coe]
  refine (mul_le_mul_right (mul_le_mul_right (parseval_site hL hb A) _) _).trans ?_
  unfold w
  convert mul_le_mul_left (factor hb A) (wt L β A * mass2 (cE L β A)) using 1 <;> ring

private theorem restore (L : ℕ) (b : ℝ≥0) (A : Finset X) (v : X) :
    (∑' i : {i : X // i ∉ A}, ofReal (attachWeight L A i) * twoPointOff L b A i v) ≤
      spread (cv (jump L) (twoPoint L b)) A v := by
  let t := twoPoint L b
  have ht (i : X) : twoPointOff L b A i v ≤ t (v-i) := by
    rw [show t (v-i) = _ from (measure_mem_cluster L b i v).symm]
    exact measure_mono fun ω h => clusterOff_subset A ω i h
  refine (tsum_le_tsum (fun i : {i : X // i ∉ A} =>
    mul_le_mul_right (ht i) (ofReal (attachWeight L A i)))).trans ?_
  refine (tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun i => ofReal (attachWeight L A i) * t (v-i))).trans_eq ?_
  have eq (a : X) : cv (jump L) t (v-a) = ∑' i, jump L (i-a) * t (v-i) := by
    rw [cv, ← (Equiv.subRight a).tsum_eq (fun i => jump L i * t (v-a-i))]
    exact tsum_congr fun i => by simp [show v-a-(i-a) = v-i by abel]
  change _ = spread (cv _ t) _ _
  simp_rw [spread, eq, sum_tsum]
  refine tsum_congr fun i => ?_
  rw [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun a _ => Bridge.interaction_nonneg L _),
    Finset.sum_mul]
  rfl

private abbrev Source := Finset X → X → X → ℝ → ℝ
private def block (L : ℕ) (F : Source) (l z : ℝ) (A : Finset X) (v : X) :=
  ∑' i : {i : X // i ∉ A}, ofReal (attachWeight L A i) *
    ofReal (∫ y in l..z, F A i v y)

private theorem row_split {L : ℕ} {β b : ℝ≥0} (F : Source) {N : ℕ} {a : ℕ → ℝ}
    (hi : ∀ A i v j, IntervalIntegrable (F A i v) volume (a j) (a (j+1)))
    (hf : ∀ A i v, (twoPointOff L β A i v).toReal ≤
      2 * (twoPointOff L b A i v).toReal + ∫ y in a 0..a N, F A i v y)
    (A : Finset X) (v : X) :
    cE L β A v ≤ 2 * spread (cv (jump L) (twoPoint L b)) A v +
      ∑ j ∈ Finset.range N, block L F (a j) (a (j+1)) A v := by
  rw [row_eq]
  refine le_trans ?_ (add_le_add (mul_le_mul_right (restore L b A v) 2) le_rfl)
  unfold block
  rw [sum_tsum, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun i => ?_
  have hn (t : ℝ≥0) : twoPointOff L t A i v ≠ ⊤ :=
    (measure_lt_top (percolationMeasure L t) _).ne
  have h := hf A i v
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a := a)
    (fun j _ => hi A i v j)] at h
  have hsum (f : ℕ → ℝ) : ofReal (∑ j ∈ Finset.range N, f j) ≤
      ∑ j ∈ Finset.range N, ofReal (f j) := by
    refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ =>
      le_max_left (f j) 0)).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)]
    simp
  have h' := (ENNReal.ofReal_le_ofReal h).trans
    (ENNReal.ofReal_add_le.trans (add_le_add le_rfl (hsum _)))
  rw [ENNReal.ofReal_toReal (hn β), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal (hn b)] at h'
  refine (mul_le_mul_right h' _).trans_eq ?_
  rw [mul_add, Finset.mul_sum, mul_left_comm]

private theorem single {C K δ d G u : ℝ} {t : ℝ≥0∞}
    (hc : 0 < C) (hk : 0 < K) (hδ : δ ≤ 1e-8) (hd : 0 < d) (hd1 : d ≤ 1)
    (hg : 0 < G) (hh : 1 ≤ Real.log (1/d))
    (h : t ≤ ofReal (C * Real.log (1/d)^2 * G⁻¹ ^ 2 * Real.sqrt u))
    (h' : G ≤ u → t ≤ ofReal (K * G ^ (-3/2:ℝ) *
      (d ^ (-(1/2000):ℝ) + d ^ (3/5 - 3 * (2/7+8*δ)/2 - 1/2000 : ℝ)))) :
    t ≤ ofReal ((C+2*K) * Real.log (1/d)^2 * d ^ (-(1/2000):ℝ) * G ^ (-3/2:ℝ)) := by
  have h1 : 1 ≤ d ^ (-(1/2000):ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num)
  have h2 : 1 ≤ Real.log (1/d)^2 := one_le_pow₀ hh
  rcases le_total u G with hu|hu
  · refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have he : G⁻¹ ^ 2 * Real.sqrt G = G ^ (-3/2:ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul_natCast hg.le,
        ← Real.rpow_add hg]
      norm_num
    rw [mul_assoc, ← he]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right (by linarith : C ≤ C+2*K)
      (sq_nonneg _)).trans (le_mul_of_one_le_right (by positivity) h1))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (by positivity))
      (by positivity) (by positivity)
  · refine (h' hu).trans (ENNReal.ofReal_le_ofReal ?_)
    have he : d ^ (3/5 - 3 * (2/7+8*δ)/2 - 1/2000 : ℝ) ≤ d ^ (-(1/2000):ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
    calc
      _ ≤ K * G ^ (-3/2:ℝ) * (d ^ (-(1/2000):ℝ) + d ^ (-(1/2000):ℝ)) := by gcongr
      _ = 2*K * 1 * d ^ (-(1/2000):ℝ) * G ^ (-3/2:ℝ) := by ring
      _ ≤ _ := by gcongr; linarith

private theorem collect {D d G K : ℝ} (hK : 0 < K) (hd : 0 < d) (hd1 : d ≤ 1)
    (hg : 0 < G) (hg1 : G ≤ 1) (he : D = 1/d) (hh : 1 ≤ Real.log D)
    (hl : Real.log D ^ 4 ≤ D ^ (1/2000:ℝ)) {N : ℕ} (hn : (N : ℝ) ≤ 1+96*Real.log D)
    {F : ℕ → ℝ≥0∞} (hf : ∀ i, F i ≤ ofReal
      (K * Real.log D ^ 2 * d ^ (-(1/2000):ℝ) * G ^ (-3/2:ℝ))) :
    2 * ((2:ℝ≥0∞)^2 * 1 + (N:ℝ≥0∞) * ∑ i ∈ Finset.range N, F i) ≤
      ofReal ((8+20000*K) * d ^ (-1/1000:ℝ) * G ^ (-3/2:ℝ)) := by
  have hlog : 0 < Real.log D := by linarith
  have hN : (N:ℝ) ≤ 100 * Real.log D := by linarith
  have hprod : Real.log D ^ 4 * d ^ (-(1/2000):ℝ) ≤ d ^ (-1/1000:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
    rw [he, one_div, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le, ← Real.rpow_add hd]
    norm_num
  have h1 : 1 ≤ d ^ (-1/1000:ℝ) * G ^ (-3/2:ℝ) :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num))
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num))
  let U := K * Real.log D ^ 2 * d ^ (-(1/2000):ℝ) * G ^ (-3/2:ℝ)
  have hU : 0 < U := by unfold U; positivity
  have hnum : 2 * ((2:ℝ)^2 * 1 + (N:ℝ) * (N * U)) ≤
      (8+20000*K) * d ^ (-1/1000:ℝ) * G ^ (-3/2:ℝ) := by
    calc
      _ ≤ 2 * ((2:ℝ)^2 * 1 + (100*Real.log D) * (100*Real.log D*U)) := by gcongr
      _ = 8*1 + 20000*K * (Real.log D^4 * d ^ (-(1/2000):ℝ)) * G ^ (-3/2:ℝ) := by
        unfold U; ring
      _ ≤ 8*(d ^ (-1/1000:ℝ) * G ^ (-3/2:ℝ)) +
          20000*K * d ^ (-1/1000:ℝ) * G ^ (-3/2:ℝ) := by gcongr
      _ = _ := by ring
  have hs : ∑ i ∈ Finset.range N, F i ≤ N * ofReal U := by
    refine (Finset.sum_le_sum fun i _ => hf i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right hs _)) _).trans ?_
  simpa (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add, ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, ENNReal.ofReal_pow] using
    ENNReal.ofReal_le_ofReal hnum

private theorem assemble {L : ℕ} {β b : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {C K δ d x : ℝ} (hc : 0 < C) (hk : 0 < K) (hδ : δ ≤ 1e-8)
    (hx : 0 < x) (hd : 0 < d) (hd1 : d ≤ 1)
    (hh : 1 ≤ Real.log (1/d)) (hl : Real.log (1/d)^4 ≤ (1/d) ^ (1/2000:ℝ))
    (h0 : tr L β (spread (cv (jump L) (twoPoint L b))) ≤ 1) (F : Source)
    (hrow : ∀ A i v, (twoPointOff L β A i v).toReal ≤ 2 * (twoPointOff L b A i v).toReal +
      ∫ y in d^(48:ℝ)*x..x, F A i v y)
    (hblk : ∀ z ∈ Icc (d^(48:ℝ)*x) x, ∀ l ∈ Icc (max (d^(48:ℝ)*x) (z/2)) z,
      (∀ A i v, IntervalIntegrable (F A i v) volume l z) ∧
      tr L β (block L F l z) ≤ ofReal (C * Real.log (1/d)^2 * (flowG L β)⁻¹^2 *
        Real.sqrt (z/x)) ∧
      (flowG L β ≤ z/x → tr L β (block L F l z) ≤ ofReal (K * flowG L β ^ (-3/2:ℝ) *
        (d ^ (-(1/2000):ℝ) + d ^ (3/5 - 3 * (2/7+8*δ)/2 - 1/2000 : ℝ))))) :
    tr L β (cE L β) ≤ ofReal ((8+20000*(C+2*K)) * d ^ (-1/1000:ℝ) *
      flowG L β ^ (-3/2:ℝ)) := by
  have h48 := Real.rpow_pos_of_pos hd (48:ℝ)
  obtain ⟨N,a,ha,ha',hn,hi⟩ := dyadic hx h48 (Real.rpow_le_one hd.le hd1 (by norm_num))
  have hN : (N : ℝ) ≤ 1 + 96 * Real.log (1/d) := by
    rw [one_div, Real.log_inv, Real.log_rpow hd] at hn
    rw [one_div, Real.log_inv]; linarith
  let rows (j : ℕ) := block L F (a j) (a (j+1))
  have step (j : ℕ) := hblk _ (hi j).1 _ (hi j).2
  have hle := row_split (β := β) (b := b) (N := N) (a := a) F
    (fun A i v j => (step j).1 A i v) (by rw [ha, ha']; exact hrow)
  obtain ⟨hg,hg1,_⟩ := flowG_flowV_bounds hL hb
  refine (tr_sum hb _ _ rows (Finset.range N) hle).trans ?_
  rw [Finset.card_range]
  exact (mul_le_mul_right (add_le_add (mul_le_mul_right h0 _) le_rfl) _).trans
    (collect (by positivity) hd hd1 hg hg1 rfl hh hl hN (fun i =>
      single hc hk hδ hd hd1 hg hh (step i).2.1 (step i).2.2))

end
end Auxiliary352

open Auxiliary352
set_option linter.unusedVariables false in
/-- H1 supplies early energy and the smoothed weak norm. The preliminary envelope uses H2 below entry.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem marked_attachment_row_trace_bound_of_inputs
    (h_deleted_two_point_positive_source_decomposition : ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let x := chiReal L β
      let v₀ := flowLambda L β ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
          entryS0 L / 2 ≤ flowTime L (B y)) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
        let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
        (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
          (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
            ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
          0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
          b U u v y ≤ major u v y + err U u y v ∧
          σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v) ∧
        ((∀ (U : Finset (Fin 6 → ℤ)) u v,
          IntervalIntegrable (fun y => a U u v y / y) volume x₀ x ∧
          IntervalIntegrable (fun y => E U u v y * b U u v y) volume x₀ x ∧
          τ U u v x = E U u v x₀ * τ U u v x₀ + ∫ y in x₀..x, E U u v y * b U u v y) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x → 1 ≤ E U u v y ∧ E U u v y ≤ 2)) ∧
        (∀ z ∈ Set.Icc x₀ x,
          ∃ k : (Fin 6 → ℤ) → ℝ, (∀ v, 0 ≤ k v) ∧
            eLpNorm k 1 Measure.count + scaledNorm L (B z) 2 k ≤
              ENNReal.ofReal (C * (H x) ^ 4 * z) ∧
            ∀ l ∈ Set.Icc (max x₀ (z / 2)) z, ∀ (U : Finset (Fin 6 → ℤ)) u v,
            let good := fun y => b U u v y * (major u v y / (major u v y + err U u y v))
            let block := ∫ y in l..z, E U u v y * b U u v y
            IntervalIntegrable (fun y => E U u v y * b U u v y) volume l z ∧
            IntervalIntegrable (fun y => E U u v y * good y) volume l z ∧
            0 ≤ block ∧ block ≤ 2 * (τ U u v z - τ U u v l) ∧
            2 * (τ U u v z - τ U u v l) ≤ 2 * τ U u v z ∧
            (∫ y in l..z, E U u v y * good y) ≤ k (v - u)) ∧
        let errTot := fun (U : Finset (Fin 6 → ℤ)) u v =>
          x⁻¹ * ∫ y in x₀..x, E U u v y * err U u y v
        (∀ (U : Finset (Fin 6 → ℤ)) u,
          (∀ v, IntervalIntegrable (fun y => E U u v y * err U u y v) volume x₀ x) ∧
          scaledNorm L β 2 (errTot U u) ≤ ENNReal.ofReal (C * flowLambda L β ^ (P - W / 2))) ∧
        ∃ ϖ : Measure ℝ, ϖ (Set.Icc v₀ 1)ᶜ = 0 ∧
          ϖ (Set.Icc v₀ 1) ≤ ENNReal.ofReal (C * H x ^ 5) ∧
          ∀ z : (Fin 6 → ℤ), Integrable (fun v => v * markedKernel L (B (v * x)) z) ϖ ∧
            normalizedTwoPoint L β z ≤ 2 * v₀ * normalizedTwoPoint L (B x₀) z +
              (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z)
    (h_marked_energy_equation_and_tests : ∀ (p : ℝ) (hp : 3 < p) (hp4 : p ≤ 4)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    (∀ θ : UnitAddTorus (Fin 6),
      let Q := fun b : ℝ => (markedKernelHat L b.toNNReal θ).re
      let b := fun θ : UnitAddTorus (Fin 6) =>
      (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
      let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
      DifferentiableAt ℝ Q β ∧
      timeDeriv L Q β + (2 + vRate L β - 2 * (markRayleigh L β θ).re) * Q β =
        2 * (volumeBiasedComplex L β (fun _ A =>
          ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * markResidual L β θ A)).re + c θ ∧
      timeDeriv L Q β = -(2 + vRate L β) * Q β + c θ + 2 * b θ) ∧
    (∀ E : ℝ × ℝ → ℝ, ContDiff ℝ 1 E →
      let q := fun b : ℝ => fun θ : UnitAddTorus (Fin 6) => (markedKernelHat L b.toNNReal θ).re
      let e := fun b : ℝ => fun θ : UnitAddTorus (Fin 6) =>
        E (torusFreqNorm θ * corrLength L b.toNNReal, b)
      let I := fun b : ℝ => ∫ θ, e b θ * q b θ ^ 2 ∂nuMeasure L b.toNNReal
      let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
      let b := fun θ : UnitAddTorus (Fin 6) =>
      (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
      DifferentiableAt ℝ I β ∧
      Integrable (fun θ => e β θ * q β θ ^ 2) (nuMeasure L β) ∧
      Integrable (fun θ => timeDeriv L (fun a => e a θ) β * q β θ ^ 2) (nuMeasure L β) ∧
      Integrable (fun θ => e β θ * q β θ * c θ) (nuMeasure L β) ∧
      Integrable (fun θ => e β θ * q β θ * b θ) (nuMeasure L β) ∧
      timeDeriv L I β + (1 + 2 * vRate L β - 3 * uRate L β) * I β =
        (∫ θ, timeDeriv L (fun a => e a θ) β * q β θ ^ 2 ∂nuMeasure L β) +
        2 * (∫ θ, e β θ * q β θ * c θ ∂nuMeasure L β) +
        4 * (∫ θ, e β θ * q β θ * b θ ∂nuMeasure L β)) ∧
    (let b := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)
      let n := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
        ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
      (∀ θ, n θ < ⊤ ∧ ENNReal.ofReal (‖b θ‖ ^ 2) ≤ ENNReal.ofReal ((markedKernelHat L β θ).re) * n θ) ∧
      (∫⁻ θ, n θ ∂nuMeasure L β) ≤
        ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) *
          ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re * phi L β θ ^ 2) ∂nuMeasure L β) ∧
    (∀ g : (Fin 6 → ℤ) → ℝ, (∀ x, g (-x) = g x) → Summable (fun x => g x ^ 2) →
      volumeBiased L β (fun A => ENNReal.ofReal
        ((corrLength L β ^ 6 *
          (((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, g ((x : (Fin 6 → ℤ)) - y))) /
          zetaReal L β) ^ 2) ≤
        (ENNReal.ofReal (C * flowV L β ^ (-p / 4)) *
          (eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β)) ^ (p / 2) * scaledNorm L β 2 g) ^ 2))
    (h_dyadic_attachment_row_crude_trace : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let x := chiReal L β
      let x₀ := flowLambda L β ^ (48 : ℝ) * x
      ∀ B : ℝ → ℝ≥0, B x = β → ContinuousOn B (Set.Icc x₀ x) →
      (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
        entryS0 L / 2 ≤ flowTime L (B y)) →
      let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
      ∀ z ∈ Set.Icc x₀ x, ∀ l ∈ Set.Icc (max x₀ (z / 2)) z,
      let u := z / x
      let s := fun (A : Finset (Fin 6 → ℤ)) (v : (Fin 6 → ℤ)) =>
        ∑' i : {i : (Fin 6 → ℤ) // i ∉ A}, ENNReal.ofReal (attachWeight L A i) *
          ENNReal.ofReal (∫ y in l..z, E A i v y * b A i v y)
      let t := ENNReal.ofReal (corrLength L β ^ 6 / (flowG L β ^ 2 * x ^ 2 * zetaReal L β)) *
        volumeBiased L β (finLift fun A =>
          (A.card : ℝ≥0∞)⁻¹ * ∑' v, s A v ^ 2)
      t ≤ ENNReal.ofReal (C * H x ^ 2 * (flowG L β)⁻¹ ^ 2 * Real.sqrt u))
    (h_dyadic_attachment_row_large_scale_trace : ∀ (ε : ℝ) (hε : 0 < ε) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let x := chiReal L β
      let x₀ := flowLambda L β ^ (48 : ℝ) * x
      ∀ B : ℝ → ℝ≥0, B x = β → ContinuousOn B (Set.Icc x₀ x) →
      (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
        entryS0 L / 2 ≤ flowTime L (B y)) →
      let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
      ∀ z ∈ Set.Icc x₀ x, ∀ l ∈ Set.Icc (max x₀ (z / 2)) z,
      let u := z / x
      let s := fun (A : Finset (Fin 6 → ℤ)) (v : (Fin 6 → ℤ)) =>
        ∑' i : {i : (Fin 6 → ℤ) // i ∉ A}, ENNReal.ofReal (attachWeight L A i) *
          ENNReal.ofReal (∫ y in l..z, E A i v y * b A i v y)
      flowG L β ≤ u →
      let t := ENNReal.ofReal (corrLength L β ^ 6 / (flowG L β ^ 2 * x ^ 2 * zetaReal L β)) *
        volumeBiased L β (finLift fun A =>
          (A.card : ℝ≥0∞)⁻¹ * ∑' v, s A v ^ 2)
      let height := max 1 (u / Real.sqrt (flowG L β))
      t ≤ ENNReal.ofReal (C * flowLambda L β ^ (-ε) *
        (flowG L β ^ (-3 / 2 : ℝ) + (flowG L β)⁻¹ ^ 2 *
          (u * height ^ (-4 / 3 : ℝ) + flowLambda L β ^ (3 / 5 : ℝ) * u⁻¹))) ∧
      t ≤ ENNReal.ofReal (C * flowG L β ^ (-3 / 2 : ℝ) *
        (flowLambda L β ^ (-ε) + flowLambda L β ^ (3 / 5 - 3 * (2 / 7 + 8 * δ) / 2 - ε))))
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let n := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
        ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
      (∫⁻ θ, n θ ∂nuMeasure L β) ≤
        ENNReal.ofReal (C * flowLambda L β ^ (-1 / 1000 : ℝ) * flowG L β ^ (-3 / 2 : ℝ)) := by
  clear h_marked_energy_equation_and_tests
  obtain ⟨t₁,ht₁,H₁⟩ := h_deleted_two_point_positive_source_decomposition 1 one_pos 1 one_pos
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨t₂,ht₂,H₂⟩ := h_deleted_two_point_positive_source_decomposition 48 (by norm_num)
    100 (by norm_num) Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨t₃,ht₃,H₃⟩ := h_dyadic_attachment_row_crude_trace
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨t₄,ht₄,H₄⟩ := h_dyadic_attachment_row_large_scale_trace (1/2000) (by norm_num)
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min (min t₁ t₂) (min t₃ t₄), by positivity, ?_⟩
  intro τ hτ hτ' Kl p h r N Re ae radius threshold cut CI Cweak Cop Cprof Cmark Cform
    ccut cpair ctail cpiv csrc crow csplit cenv
  obtain ⟨⟨a₁,a₂⟩,a₃,a₄⟩ := And.intro (le_min_iff.mp (le_min_iff.mp hτ').1)
    (le_min_iff.mp (le_min_iff.mp hτ').2)
  obtain ⟨C₁,hc₁,n₁,H₁'⟩ := H₁ τ hτ a₁ Kl p h r N Re ae radius threshold cut CI Cweak Cop
    Cprof Cmark Cform ccut cpair ctail cpiv csrc crow csplit cenv
  obtain ⟨C₂,hc₂,n₂,H₂'⟩ := H₂ τ hτ a₂ Kl p h r N Re ae radius threshold cut CI Cweak Cop
    Cprof Cmark Cform ccut cpair ctail cpiv csrc crow csplit cenv
  obtain ⟨C₃,hc₃,n₃,H₃'⟩ := H₃ τ hτ a₃ Kl p h r N Re ae radius threshold cut CI Cweak Cop
    Cprof Cmark Cform ccut cpair ctail cpiv csrc crow csplit cenv
  obtain ⟨C₄,hc₄,n₄,H₄'⟩ := H₄ τ hτ a₄ Kl p h r N Re ae radius threshold cut CI Cweak Cop
    Cprof Cmark Cform ccut cpair ctail cpiv csrc crow csplit cenv
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
    (log_loss 1 one_pos (by norm_num : (0:ℝ) < 1/2000)))
  obtain ⟨n₀,hscale⟩ := scales (δ := δ) (M := M) (K := K) (K' := K') (R := R)
    (A := CopAbs) hc₀ hc₀1 hc₁
  refine ⟨8+20000*(C₃+2*C₄), by positivity, n₀+n₁+n₂+n₃+n₄, ?_⟩
  intro L hL T H β hb hs ht
  obtain ⟨h1,hlarge,S⟩ := hscale L (by omega) T H.1 β hb hs ht
  have hshort := H₁' L (by omega) T H
  have hlong := H₂' L (by omega) T H β hb hs ht
  have hcrude := H₃' L (by omega) T H β hb hs ht
  have htail := H₄' L (by omega) T H β hb hs ht
  let D := 1 / flowLambda L β
  obtain ⟨hh,hl⟩ := hR D hlarge
  rw [one_mul] at hl
  have half : entryS0 L / 2 ≤ entryS0 L := by linarith [show 0 ≤ entryS0 L from sq_nonneg _]
  -- First use W = 1 at each stopped endpoint, for the polynomial square bound.
  have hq : ∀ t : ℝ≥0, t ≤ β → entryS0 L / 2 ≤ flowTime L t →
      diag (twoPoint L t) ≤ ENNReal.ofReal (D^13 * chiReal L t) := by
    refine Auxiliary352.iterate hb S H.2.2.2.2.1 ?_
    intro t htβ he
    have htc := (ENNReal.coe_le_coe.mpr htβ).trans_lt hb
    have Ht := hshort t htc he ((Auxiliary269.time_mono htβ (susceptibility_lt_top hb).ne).trans ht)
    rw [Real.rpow_one] at Ht
    obtain ⟨B,hBx,_,hB,err,he₀,he₁,⟨hvar,hE⟩,hk,herr,_⟩ := Ht
    let d := flowLambda L t
    let x := chiReal L t
    obtain ⟨hd,hd',hdD,hnD,hc⟩ := S.late t htβ he
    have hd1 : d ≤ 1 := hd'.trans (by norm_num)
    have hx := Auxiliary214.chiReal_pos' htc
    have hdx : d*x ≤ x := mul_le_of_le_one_left hx.le hd1
    obtain ⟨hs',hy,he'⟩ := hB _ (Set.left_mem_Icc.mpr hdx)
    refine ⟨B (d*x),hs'.trans htβ,he',hy.le.trans ?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right hd' hx.le).trans_eq (by ring)
    let T₀ := fun v y => (twoPointOff L (B y) ∅ 0 v).toReal
    let σ := fun v y => sigmaOff L (B y) ∅ 0 v
    let J := fun y => Real.log (1 / flowLambda L (B y))
    let a := fun v y => if T₀ v y = 0 then 0 else min ((J y ^ 2)⁻¹) (y * σ v y / T₀ v y)
    let b := fun v y => σ v y - a v y * T₀ v y / y
    let E := fun v y => Real.exp (∫ z in y..x, a v z / z)
    let m := fun v y => C₁ * J y ^ 4 * markedKernel L (B y) (v - 0)
    have hxB : Real.log (1/flowLambda L (B x)) = Real.log (1/d) := by rw [hBx]
    refine source_short (β := t) (B := B) S.big hx hd hd1 hdD hnD hc ?_
      (S.lower t htβ (half.trans he)) E b (fun v y => err ∅ 0 y v) m
      (hE ∅ 0) (fun v y h => (he₀ ∅ 0 y h).1 v) ?_
      (fun v y h => (he₁ ∅ 0 v y h).2.2.1) ?_ ?_ (herr ∅ 0).1 ?_
    · intro z hz
      obtain ⟨hz',hχ,ht'⟩ := hB z hz
      simpa only [hχ] using S.lower (B z) (hz'.trans htβ) ht'
    · intro v y
      exact mul_nonneg (mul_nonneg hc₁.le (by positivity))
        (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    · intro v
      have eq := (hvar ∅ 0 v).2.2
      change T₀ v x = E v (d*x) * T₀ v (d*x) + ∫ y in d*x..x, E v y * b v y at eq
      unfold T₀ at eq
      rw [hBx, Auxiliary352.empty, Auxiliary352.empty] at eq
      exact eq
    · intro z hz
      obtain ⟨k,_,hkn,hki⟩ := hk z hz
      refine ⟨k,?_,fun l hll v => ?_⟩
      · rw [← hxB]
        exact le_trans le_add_self hkn
      · obtain ⟨bi,gi,_,_,_,gk⟩ := hki l hll ∅ 0 v
        rw [sub_zero v] at gk
        exact ⟨bi,gi,gk⟩
    · exact (herr ∅ 0).2.trans (ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right hc₁.le
        (Real.rpow_le_one hd.le hd1 (by norm_num))).trans S.cap'))
  -- Now W = 48. The two trace estimates use exactly this same inverse and clipping.
  obtain ⟨B,hBx,hcont,hB,err,_,_,⟨hvar,hE⟩,hk,_⟩ := hlong
  let d := flowLambda L β
  let x := chiReal L β
  let y₀ := d ^ (48:ℝ) * x
  obtain ⟨hd,hd',_⟩ := S.late β le_rfl hs
  have hd1 : d ≤ 1 := hd'.trans (by norm_num)
  have hx := Auxiliary214.chiReal_pos' hb
  have hyx : y₀ ≤ x := mul_le_of_le_one_left hx.le (Real.rpow_le_one hd.le hd1 (by norm_num))
  obtain ⟨hby,hχ,he⟩ := hB _ (Set.left_mem_Icc.mpr hyx)
  have hentry := early_bound h1 hb S hχ (by
    intro t ht'
    rcases ht' with rfl|ht'
    · exact hq _ le_rfl (half.trans hs)
    · rw [Set.mem_singleton_iff] at ht'
      subst t
      exact hq _ hby he)
  let T₀ := fun (A : Finset X) (i v : X) y => (twoPointOff L (B y) A i v).toReal
  let σ := fun A i v y => sigmaOff L (B y) A i v
  let J := fun y => Real.log (1 / flowLambda L (B y))
  let a := fun A i v y => if T₀ A i v y = 0 then 0
    else min ((J y ^ 2)⁻¹) (y * σ A i v y / T₀ A i v y)
  let b := fun A i v y => σ A i v y - a A i v y * T₀ A i v y / y
  let E := fun A i v y => Real.exp (∫ z in y..x, a A i v z / z)
  let F := fun A i v y => E A i v y * b A i v y
  refine (Auxiliary352.parseval h1 hb).trans (assemble h1 hb hc₃ hc₄ hδ hx hd hd1 hh hl hentry F ?_ ?_)
  · intro A i v
    have eq := (hvar A i v).2.2
    change T₀ A i v x = E A i v y₀ * T₀ A i v y₀ + ∫ y in y₀..x, F A i v y at eq
    unfold T₀ at eq
    rw [hBx] at eq
    exact eq.le.trans (add_le_add (mul_le_mul_of_nonneg_right
      (hE A i v _ (Set.left_mem_Icc.mpr hyx)).2 ENNReal.toReal_nonneg) le_rfl)
  · intro z hz l hll
    obtain ⟨k,_,_,hi⟩ := hk z hz
    refine ⟨fun A i v => (hi l hll A i v).1, ?_,
      fun hu => (htail B hBx hcont hB z hz l hll hu).2⟩
    have hc := hcrude B hBx hcont hB z hz l hll
    change tr L β (block L F l z) ≤ ENNReal.ofReal
      (C₃ * Real.log (1/flowLambda L (B x))^2 * (flowG L β)⁻¹^2 * Real.sqrt (z/x)) at hc
    rw [hBx] at hc
    exact hc

end Z6
