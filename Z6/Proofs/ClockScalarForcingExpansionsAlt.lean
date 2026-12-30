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
public import Z6.Defs.Sec2
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.Brackets
import Z6.Foundations.FlowVariables
import Z6.Proofs.ClockStoppedHMassBoundAux
import Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.TripleContactPairMoments

/-!
# Scalar forcing in clock coordinates

The seed integral at zero frequency gives the two losses in the exact forcings. Rank one
identifies the two remaining losses with rank-two cycles. Concentration and the fixed-rank laws
then control the errors with a common exponent.
-/

public section

open Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Classical
open MeasureTheory UnitAddTorus Filter Set
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Classical Filter MeasureTheory UnitAddTorus Set

namespace Z6

open TreeWitnesses (Site)

open Auxiliary635 in
private theorem aux36_boundaryDeficit12_eq_sum (L : ℕ) (β : ℝ≥0) (F : Finset Site) :
    boundaryDeficit L β F 1 2 = ∑ b ∈ F, ∑ c ∈ F, clockDeficit L β F 1 2 b c := by
  classical
  unfold boundaryDeficit clockDeficit F18.contactSum
  let od : Site → Site → ℝ := fun x y => offDeficit L β F 1 2 x y
  change ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
      attachWeight L F x.val * attachWeight L F y.val * od x.val y.val =
    ∑ b ∈ F, ∑ c ∈ F, ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
      interaction L (x.val - b) * interaction L (y.val - c) * od x.val y.val
  let t : Site → Site → Site → Site → ℝ := fun b c x y =>
    interaction L (x - b) * interaction L (y - c) * od x y
  have hpt : ∀ x y : {x : Site // x ∉ F},
      attachWeight L F x.val * attachWeight L F y.val * od x.val y.val =
        ∑ b ∈ F, ∑ c ∈ F, t b c x.val y.val := by
    intro x y
    simp only [attachWeight, t]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  have hy : ∀ (b c : Site) (x : {x : Site // x ∉ F}),
      Summable fun y : {y : Site // y ∉ F} => t b c x.val y.val := by
    intro b c x
    refine summable_of_finite_site (interaction_support_finite L c) _ fun y hy => ?_
    by_contra h
    apply hy
    simp [t, show interaction L (y.val - c) = 0 by simpa using h]
  have hx : ∀ (b c : Site),
      Summable fun x : {x : Site // x ∉ F} => ∑' y : {y : Site // y ∉ F}, t b c x.val y.val := by
    intro b c
    refine summable_of_finite_site (interaction_support_finite L b) _ fun x hx => ?_
    by_contra h
    apply hx
    simp [t, show interaction L (x.val - b) = 0 by simpa using h]
  have hinner : ∀ x : {x : Site // x ∉ F},
      ∑' y : {y : Site // y ∉ F}, attachWeight L F x.val * attachWeight L F y.val *
          od x.val y.val =
        ∑ b ∈ F, ∑ c ∈ F, ∑' y : {y : Site // y ∉ F}, t b c x.val y.val := by
    intro x
    simp_rw [hpt]
    rw [Summable.tsum_finsetSum fun b _ => summable_sum fun c _ => hy b c x]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Summable.tsum_finsetSum fun c _ => hy b c x]
  simp_rw [hinner]
  rw [Summable.tsum_finsetSum fun b _ => summable_sum fun c _ => hx b c]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Summable.tsum_finsetSum fun c _ => hx b c]

private theorem aux36_bd_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ (A : Finset Site) (k l : ℕ), 1 ≤ k → 1 ≤ l → 0 ≤ boundaryDeficit L β A k l :=
  Auxiliary47.boundaryDeficit_nonneg_of_off L β (Auxiliary47.offDeficit_nonneg hβ)

private theorem aux36_ofReal_bd12 {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) :
    ∑ b ∈ F, ∑ c ∈ F, ENNReal.ofReal (clockDeficit L β F 1 2 b c) =
      ENNReal.ofReal (boundaryDeficit L β F 1 2) := by
  have hn (b c : Site) : 0 ≤ clockDeficit L β F 1 2 b c :=
    tsum_nonneg fun x => tsum_nonneg fun y => mul_nonneg
      (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))
      (Auxiliary47.offDeficit_nonneg hβ F _ _ (by simp) (by simp) _ _)
  rw [aux36_boundaryDeficit12_eq_sum, ENNReal.ofReal_sum_of_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => hn b c]
  exact Finset.sum_congr rfl fun b _ => (ENNReal.ofReal_sum_of_nonneg fun c _ => hn b c).symm

private theorem aux36_muZH_mass {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    clockMuZH L β univ = ∫⁻ ω, finLift (fun A : Finset Site =>
      ENNReal.ofReal ((A.card : ℝ) * boundaryDeficit L β A 1 1) / (A.card : ℝ≥0∞))
        (cluster ω 0) ∂percolationMeasure L β := by
  unfold clockMuZH
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have he := Auxiliary671.seed_lintegral hβ (fun F N => (F, N))
    (fun F a c => ENNReal.ofReal (clockDeficit L β F 1 1 a c))
    (fun p : Finset Site × ℕ => (p.1.card : ℝ≥0∞)) (by simp)
  unfold clockSeedH
  rw [he]
  refine lintegral_congr fun ω => ?_
  congr 1
  funext F
  simp only [Auxiliary671.seedValue, ← Finset.sum_mul, Auxiliary635.ofReal_boundaryDeficit hβ,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [mul_comm]

private theorem aux36_muK_mass {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    clockMuK L β univ = ∫⁻ ω, finLift (fun A : Finset Site =>
      ENNReal.ofReal (boundaryDeficit L β A 1 2) / (A.card : ℝ≥0∞))
        (cluster ω 0) ∂percolationMeasure L β := by
  have he := Auxiliary671.seed_lintegral hβ (fun _ N => N)
    (fun F a c => ENNReal.ofReal (clockDeficit L β F 1 2 a c))
    (fun _ => 1) (by simp)
  simpa only [clockMuK, lintegral_one, Auxiliary671.seedValue, mul_one, aux36_ofReal_bd12 hβ] using he

/-- Sum the seed and exterior contributions before taking the real integral. -/
private theorem aux36_mass_M {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hint : Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β))
    (hU : 0 < cycleUnitU L β 2 * zetaReal L β) :
    clockMTransform L β (0 : ℝ) =
      clusterAverageReal L β (finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2) / (cycleUnitU L β 2 * zetaReal L β) := by
  let f := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
    boundaryDeficit L β A 1 2
  have hn (ω : Bond → Bool) : 0 ≤ f (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal := by
    refine div_nonneg ?_ ENNReal.toReal_nonneg
    unfold f finLift
    split_ifs
    · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Auxiliary635.boundaryDeficit_nonneg hβ _))
        (aux36_bd_nonneg hβ _ 1 2 le_rfl (by decide))
    · exact le_rfl
  have he : clockMuZH L β univ + clockMuK L β univ =
      ENNReal.ofReal (clusterAverageReal L β f) := by
    rw [clusterAverageReal, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hn),
      aux36_muZH_mass hβ, aux36_muK_mass hβ, ← lintegral_add_left' (aemeasurable_comp_cluster' hβ _)]
    refine lintegral_congr fun ω => ?_
    have h0 := mem_cluster_self ω 0
    generalize cluster ω 0 = K at *
    by_cases hK : K.Finite
    · obtain ⟨A, rfl⟩ := hK.exists_finset_coe
      have hc : 0 < A.card := Finset.card_pos.mpr ⟨0, by simpa using h0⟩
      simp only [finLift_coe, Set.encard_coe_eq_coe_finsetCard]
      rw [ENNReal.ofReal_div_of_pos (by simpa using hc),
        ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (Auxiliary635.boundaryDeficit_nonneg hβ _))
          (aux36_bd_nonneg hβ _ 1 2 le_rfl (by decide)), ENNReal.add_div]
      simp
    · simp [finLift, hK]
  have ht : clockMTransform L β (0 : ℝ) = (clockM L β univ).toReal := by
    simp [clockMTransform, clockTest, Measure.real]
  rw [ht, clockM, clockK, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_add, he, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_pos.mpr hU).le,
    ENNReal.toReal_ofReal (show 0 ≤ clusterAverageReal L β f from integral_nonneg hn),
    div_eq_inv_mul]

private theorem aux36_mass_H {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hint : Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β))
    (hU : 0 < cycleUnitU L β 2) :
    clockHTransform L β (0 : ℝ) = lossQ L β / cycleUnitU L β 2 := by
  have ht : clockHTransform L β (0 : ℝ) = (clockH L β univ).toReal := by
    simp [clockHTransform, clockTest, Measure.real]
  rw [ht, clockH, smul_apply, smul_eq_mul, Auxiliary635.clockMuH_univ_eq_ofReal_lossQ hβ hint,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr hU).le,
    ENNReal.toReal_ofReal (Auxiliary47.lossQ_nonneg_of_boundary L β (aux36_bd_nonneg hβ)), div_eq_inv_mul]

private theorem aux36_var_nonneg {L : ℕ} {β : ℝ≥0} (f : Finset Site → ℝ) :
    0 ≤ secondBiasedVar L β f := by
  unfold secondBiasedVar secondBiasedMean clusterAverageReal
  refine div_nonneg (integral_nonneg fun ω =>
    div_nonneg (mul_nonneg (pow_nonneg ENNReal.toReal_nonneg _) ?_) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg
  unfold finLift
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- The two cycle errors use distinct single marks and one doubled mark, respectively. -/
private theorem aux36_rank_two {L : ℕ} {β : ℝ≥0} {B : ℝ}
    (hp : lossP L β = cycleSum L β 2 (markVector [0, 1]))
    (hp₂ : lossP2 L β = cycleSum L β 2 (markVector [0, 0, 1]))
    (law : ∀ (i : Fin 2), i ≠ 0 → ∀ m : Fin 3 → Fin 2, 2 ≤ (Finset.univ.image m).card →
      |normalizedCycleSum L (β : ℝ).toNNReal 2 (markVector [0, i]) - cycleConst 2| +
      |normalizedCycleSum L (β : ℝ).toNNReal 2 (markVector (List.ofFn m)) -
        (if Function.Injective m then threeMarkConstDistinct 2 else threeMarkConstDoubled 2)| ≤ B) :
    |(lossP L β).toReal / cycleUnitU L β 2 - 1| +
      |(lossP2 L β).toReal / (cycleUnitU L β 2 * zetaReal L β) - 3 / 2| ≤ B := by
  let m : Fin 3 → Fin 2 := ![0, 0, 1]
  have hn : ¬Function.Injective m := fun hi => (by decide : (0 : Fin 3) ≠ 1) (hi rfl)
  have hm : List.ofFn m = [0, 0, 1] := by decide
  have he := law 1 (by decide) m (by decide)
  rw [Real.toNNReal_coe, normalizedCycleSum_two_marks, hm, ite_eq_right hn, normalizedCycleSum,
    sum_markVector, ← hp, ← hp₂] at he
  norm_num [threeMarkConstDoubled, cycleConst] at he
  exact he

/-- Algebraic substitution at fixed intensity. The volume residual includes minus five
times the susceptibility residual. -/
private theorem aux36_scalar_identities {g F η V W P Q P₂ D a z U lam H M : ℝ}
    (hl : 0 < lam) (hu : U = a * lam) (hH : H = Q / U) (hM : M = D / (U * z))
    (hg : g = 2 * η - (P + 2 * Q) / a)
    (hv : F = 6 * V + 6 * W - (3 * P₂ + 6 * D) / (a * z)) :
    let h := H - 1
    let d := M - H - 3 / 4 - h
    let rg := 2 * η - lam * (P / U - 1)
    let rv := 6 * V + 6 * W - 3 * lam * (P₂ / (U * z) - 3 / 2) - 5 * rg
    g + 3 * lam = -2 * lam * h + rg ∧
    F - 5 * g = -2 * lam * h - 6 * lam * d + rv ∧
    F + 15 * lam + 12 * lam * h + 6 * lam * d = 5 * rg + rv := by
  have hc (x y : ℝ) : lam * (x / (y * lam)) = x / y := by
    rw [← div_div, mul_div_cancel₀ _ hl.ne']
  have h₁ : (P + 2 * Q) / a = lam * ((P + 2 * Q) / U) := by rw [hu, hc]
  have h₂ : (3 * P₂ + 6 * D) / (a * z) = lam * ((3 * P₂ + 6 * D) / (U * z)) := by
    rw [hu, mul_right_comm a lam, hc]
  rw [h₁] at hg
  rw [h₂] at hv
  simp only [hg, hv, hH, hM]
  constructor
  · ring
  constructor <;> ring

private theorem aux36_residual_bound {η V W X Y lam A B u v : ℝ}
    (hl : 0 < lam) (hl₁ : lam ≤ 1) (hA : 0 < A) (hB : 0 < B)
    (hn : 0 ≤ η) (hV : 0 ≤ V) (hη : η ≤ A * lam ^ (1 + u))
    (hvw : V + |W| ≤ A * lam ^ (1 + u)) (hxy : |X| + |Y| ≤ B * lam ^ v) :
    let rg := 2 * η - lam * X
    let rv := 6 * V + 6 * W - 3 * lam * Y - 5 * rg
    |rg| + |rv| ≤ (18 * A + 6 * B) * lam ^ (1 + min u v) := by
  intro rg rv
  have ha := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hl hl₁
    (add_le_add_right (min_le_left u v) (1 : ℝ))) hA.le
  have hb : lam * (|X| + |Y|) ≤ B * lam ^ (1 + min u v) := by
    rw [Real.rpow_add hl, Real.rpow_one, mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hxy.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hl hl₁ (min_le_right u v)) hB.le)) hl.le
  have hr : |rg| ≤ 2 * η + lam * |X| := by
    unfold rg
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity : 0 ≤ 2 * η),
      abs_mul, abs_of_pos hl])
  have hf : |6 * V + 6 * W| ≤ 6 * V + 6 * |W| := by
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity : 0 ≤ 6 * V),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)])
  have hv : |rv| ≤ 6 * V + 6 * |W| + 3 * lam * |Y| + 5 * |rg| := by
    unfold rv
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hf ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * lam)]
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  linarith only [hr, hv, hη.trans ha, hvw.trans ha, hb, mul_nonneg hl.le (abs_nonneg Y)]

theorem clock_scalar_forcing_expansions_of_inputs
    (h_stopped_attachment_and_fourier_concentration :
    ∀ (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ),
      0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), c = ((1 / 250 : ℝ) / 8) / 32 ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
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
        EntryStrictVariance Ce L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let D₁ := attachRate L β 1
          let D₂ := attachRate L β 2
          let mean₁ := secondBiasedMean L β D₁
          let n₁ := fun A => D₁ A - volumeBiasedReal L β (finLift D₁)
          let n₂ := fun A => D₂ A - volumeBiasedReal L β (finLift D₂)
          let root (ω : Bond → Bool) := cluster ω (0 : Fin 6 → ℤ)
          let b (f : Finset (Fin 6 → ℤ) → ℝ) := fun ω =>
            ((root ω).encard : ℝ≥0∞).toReal ^ 2 * finLift f (root ω)
          let p (f : Finset (Fin 6 → ℤ) → ℝ) := fun ω =>
            ((root ω).encard : ℝ≥0∞).toReal * finLift f (root ω)
          (eta1 L β + eta2 L β + (⨆ θ : UnitAddTorus (Fin 6), markVariance L β θ) ≤
            ENNReal.ofReal (C * lam ^ (1 + c))) ∧
          Integrable (b D₁) (percolationMeasure L β) ∧
          Integrable (b (fun A => (D₁ A - mean₁) ^ 2)) (percolationMeasure L β) ∧
          Integrable (p D₁) (percolationMeasure L β) ∧ Integrable (p D₂) (percolationMeasure L β) ∧
          Integrable (p (fun A => n₁ A * n₂ A)) (percolationMeasure L β) ∧
          secondBiasedVar L β D₁ + |vbCov L β D₁ D₂| ≤ C * lam ^ (1 + c))
    (h_fixed_rank_scalar_cycle_laws :
    ∀ (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (R : ℕ)
      (_hR : max r 2700 ≤ R) (_hReven : Even R) (Cb CopAbs : ℝ)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
        let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
          if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
        (∀ (i : Fin r), i ≠ 0 → ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          |c₂ β r i - cycleConst r| + |c₃ β r m - target r m| ≤ C * lam ^ (c ce)) ∧
        (2700 ≤ r → Even r →
          |c₂ β r 0 - (cycleConst (r - 1) + 2 * cycleConst r)| ≤ C * lam ^ (c ce)))
    (h_exact_forcing_identities :
    ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
    (DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
      lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      gRate L β = 2 * (eta1 L β).toReal -
        ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3)) ∧
    ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      lossP2 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
          boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
          2 / 3 * vRate L β ^ 2 =
        6 * secondBiasedVar L β (attachRate L β 1) +
          6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
          (3 * (lossP2 L β).toReal +
              6 * clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
                boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) /
            (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β)) ∧
    ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      Integrable (fun ω => finLift (fun A =>
          ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
              ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
            ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) ∧
      derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β =
        (4 * clusterAverageReal L β (finLift fun A =>
              ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                  ((attachSecondMoment L β A).toReal -
                    flowG L β * chiReal L β * clusterInertia A) -
                ‖attachFirstMoment L β A‖ ^ 2) -
            ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
          (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β)))
    (h_rank_one_path_deficit_loss_identities :
    ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)),
    let f := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2
    let transform := fun z => (lossRDisp L β z : ℂ) * F16.latticePhase k z
    lossP L β = cycleSum L β 2 (markVector [0, 1]) ∧ lossP L β < ⊤ ∧
    lossQ L β = pathDeficit L β 1 ∧
    lossP2 L β = cycleSum L β 2 (markVector [0, 0, 1]) ∧ lossP2 L β < ⊤ ∧
    Integrable (fun ω => f (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) ∧
    clusterAverageReal L β f = markedPathDeficit L β 1 0 + secondMomentPathDeficit L β 1 ∧
    Summable transform ∧
    (∑' z, transform z) = phasedCycleSum L β 2 1 k + 2 * phasedPathDeficit L β 1 k)
    (R : ℕ) (hR : 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ) (Cboundary δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (γ : ℝ) (ce : ℝ) (Ce : ℝ), 0 < γ → 0 < ce → 0 < Ce →
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryStrictVariance Cvar L → EntryFixedRank Cboundary R (1 / 2) γ ce 1 Ce L →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∃ rg rv : ℝ≥0 → ℝ,
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
          let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
            12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
          let lam := flowLambda L β
          let h := clockDiscrepancyH L β
          let d := clockDiscrepancyD L β
          volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
          0 < lam ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
          (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
          DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          gRate L β + 3 * lam = -2 * lam * h + rg β ∧
          F_V - 5 * gRate L β = -2 * lam * h - 6 * lam * d + rv β ∧
          F_V + 15 * lam + 12 * lam * h + 6 * lam * d = 5 * rg β + rv β ∧
          |rg β| + |rv β| ≤ C * lam ^ (1 + c)) := by
  intro M_B
  obtain ⟨u, hu, -, conc⟩ := h_stopped_attachment_and_fourier_concentration
    δ c₀ Cvar K K' hc₀ hc₀₁ hδ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨v, hv, cyc⟩ := h_fixed_rank_scalar_cycle_laws 2 inferInstance le_rfl R
    (by omega) hReven Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₁, hτ₁, hconc⟩ := conc (max 2 M_B)
  obtain ⟨τ₂, hτ₂, hcyc⟩ := cyc (max 2 M_B)
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro τe hτ hτle γ ce Ce _hγ hce hCe
  refine ⟨min u (v ce), lt_min hu (hv ce hce), ?_⟩
  intro Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
    hprofileOrder
  obtain ⟨A, hA, L₁, hconcA⟩ := hconc τe hτ (le_min_iff.mp hτle).1
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨B, hB, L₂, hcycB⟩ := hcyc τe hτ (le_min_iff.mp hτle).2
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
    hprofileOrder ce Ce hce hCe
  refine ⟨18 * A + 6 * B, by positivity, max 1 (max ⌈c₀⁻¹⌉₊ (max L₁ L₂)), le_max_left _ _, ?_⟩
  intro L hL T hEntry hVar hFixed _hStopped
  obtain ⟨hL₁, hL'⟩ := max_le_iff.mp hL
  obtain ⟨hLc, hL''⟩ := max_le_iff.mp hL'
  have hc := hconcA L (max_le_iff.mp hL'').1 T hEntry hVar
  have hy := hcycB L (max_le_iff.mp hL'').2 T hEntry
    (fun b hb hs ht => (hFixed.2.2.2.2 b hb hs ht).2.1)
  let rg (β : ℝ≥0) := 2 * (eta1 L β).toReal -
    flowLambda L β * ((lossP L β).toReal / cycleUnitU L β 2 - 1)
  let rv (β : ℝ≥0) := 6 * secondBiasedVar L β (attachRate L β 1) +
    6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
    3 * flowLambda L β * ((lossP2 L β).toReal / (cycleUnitU L β 2 * zetaReal L β) - 3 / 2) -
    5 * rg β
  refine ⟨rg, rv, ?_⟩
  intro β hβ hs ht
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hβ₀ : 0 < β := by
    have hh := (Auxiliary269.lambda_le_of_stopped hL₁ hEntry.1 hβ hs ht).1
    exact_mod_cast (show 0 < (β : ℝ) from lt_of_lt_of_le (by norm_num) hh)
  obtain ⟨hl, hl₁⟩ := Auxiliary242.lambda_le_one hL₁ hLc hEntry.1 hβ hs ht
  have hG := Auxiliary243.flowG_pos hL₁ hβ
  have hχ := chiReal_pos hβ'
  have hz := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hm : 0 < (volumeSecondMoment L (β : ℝ).toNNReal).toReal :=
    hχ.trans_le (ENNReal.toReal_mono (volumeSecondMoment_lt_top hβ').ne
      (susceptibility_le_volumeSecondMoment L _))
  obtain ⟨⟨hGd, -, -, hQi, hg⟩, ⟨hd, hdd, -, hMi, hF⟩, -⟩ :=
    h_exact_forcing_identities L hL₁ β hβ₀ hβ
  refine ⟨volumeSecondMoment_lt_top hβ, hm, hG, hχ, hl, hGd.log hG.ne', hd, hdd, ?_⟩
  have huEq : cycleUnitU L β 2 = flowG L β ^ 2 * chiReal L β ^ 3 * flowLambda L β := by
    unfold cycleUnitU
    ring
  have hU : 0 < cycleUnitU L β 2 := by rw [huEq]; positivity
  obtain ⟨he₁, he₂, he₃⟩ := aux36_scalar_identities hl huEq (aux36_mass_H hβ hQi hU)
    (aux36_mass_M hβ hMi (mul_pos hU hz)) hg hF
  refine ⟨he₁, he₂, he₃, ?_⟩
  obtain ⟨hp, -, -, hp₂, -⟩ := h_rank_one_path_deficit_loss_identities L β hβ 0
  have hcycles := aux36_rank_two hp hp₂ (hy β hβ hs ht).1
  obtain ⟨he, -, -, -, -, -, hvw⟩ := hc β hβ hs ht
  have hη : (eta1 L β).toReal ≤ A * flowLambda L β ^ (1 + u) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (le_self_add.trans (le_self_add.trans he))
  exact aux36_residual_bound hl hl₁ hA hB ENNReal.toReal_nonneg (aux36_var_nonneg _) hη hvw hcycles

end Z6
