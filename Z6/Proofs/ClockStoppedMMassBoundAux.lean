module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.Brackets
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.ClockStoppedHMassBoundAux
import Z6.Proofs.EntryCalibratedScalarSlopesAux2

/-! # Volume clock mass identity and early standing supply -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1401

open Auxiliary635 in
private theorem boundaryDeficit12_eq_sum (L : ℕ) (β : ℝ≥0) (F : Finset Site) :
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

private theorem bd_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ (A : Finset Site) (k l : ℕ), 1 ≤ k → 1 ≤ l → 0 ≤ boundaryDeficit L β A k l :=
  Auxiliary47.boundaryDeficit_nonneg_of_off L β (Auxiliary47.offDeficit_nonneg hβ)

private theorem ofReal_bd12 {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) :
    ∑ b ∈ F, ∑ c ∈ F, ENNReal.ofReal (clockDeficit L β F 1 2 b c) =
      ENNReal.ofReal (boundaryDeficit L β F 1 2) := by
  have hn (b c : Site) : 0 ≤ clockDeficit L β F 1 2 b c :=
    tsum_nonneg fun x => tsum_nonneg fun y => mul_nonneg
      (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))
      (Auxiliary47.offDeficit_nonneg hβ F _ _ (by simp) (by simp) _ _)
  rw [boundaryDeficit12_eq_sum, ENNReal.ofReal_sum_of_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => hn b c]
  exact Finset.sum_congr rfl fun b _ => (ENNReal.ofReal_sum_of_nonneg fun c _ => hn b c).symm

private theorem muZH_mass {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    clockMuZH L β univ = ∫⁻ ω, finLift (fun A : Finset Site =>
      ENNReal.ofReal ((A.card : ℝ) * boundaryDeficit L β A 1 1) / (A.card : ℝ≥0∞))
        (cluster ω 0) ∂percolationMeasure L β := by
  unfold clockMuZH
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  -- Sum out the clock and internal configuration, as in ClockStoppedHMassBoundAux.
  unfold clockSeedH F18.seedClockSum
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul, lintegral_comp_cluster_eq_tsum hβ]
  refine tsum_congr fun F => ?_
  simp_rw [ENNReal.tsum_mul_right]
  rw [finLift_coe, div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ← Auxiliary635.ofReal_boundaryDeficit hβ]
  conv_rhs =>
    rw [show ∀ x : ℝ≥0∞, percolationMeasure L β {ω | cluster ω 0 = (F : Set Site)} *
        (↑F.card * x * (↑F.card)⁻¹) =
        (percolationMeasure L β {ω | cluster ω 0 = (F : Set Site)} * (↑F.card)⁻¹) *
          (x * ↑F.card) from fun x => by ring,
      ← Auxiliary635.rootBracket_seedInd hβ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_mul, Auxiliary635.sum_seedClockMass hβ]

private theorem muK_mass {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    clockMuK L β univ = ∫⁻ ω, finLift (fun A : Finset Site =>
      ENNReal.ofReal (boundaryDeficit L β A 1 2) / (A.card : ℝ≥0∞))
        (cluster ω 0) ∂percolationMeasure L β := by
  unfold clockMuK F18.seedClockSum
  simp only [Measure.sum_apply _ MeasurableSet.univ, _root_.sum_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one, lintegral_comp_cluster_eq_tsum hβ]
  refine tsum_congr fun F => ?_
  simp_rw [ENNReal.tsum_mul_right]
  rw [finLift_coe, div_eq_mul_inv, mul_comm (ENNReal.ofReal _), ← mul_assoc,
    ← Auxiliary635.rootBracket_seedInd hβ, ← ofReal_bd12 hβ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_mul, Auxiliary635.sum_seedClockMass hβ]

noncomputable def raw (L : ℕ) (x : ℝ) : ℝ :=
  ∫ _ : ℕ, (1 : ℝ) ∂(clockMuZH L x.toNNReal + clockMuK L x.toNNReal)

/-- Sum the seed and exterior contributions before taking the real integral. -/
theorem mass_M {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hint : Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β))
    (hU : 0 < cycleUnitU L β 2 * zetaReal L β) :
    clockM L β univ < ⊤ ∧
    clockMTransform L β (0 : ℝ) = raw L β / (cycleUnitU L β 2 * zetaReal L β) ∧
    raw L β = clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
      boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2) := by
  let f := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
    boundaryDeficit L β A 1 2
  have hn (ω : Bond → Bool) : 0 ≤ f (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal := by
    refine div_nonneg ?_ ENNReal.toReal_nonneg
    unfold f finLift
    split_ifs
    · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Auxiliary635.boundaryDeficit_nonneg hβ _))
        (bd_nonneg hβ _ 1 2 le_rfl (by decide))
    · exact le_rfl
  have he : clockMuZH L β univ + clockMuK L β univ =
      ENNReal.ofReal (clusterAverageReal L β f) := by
    rw [clusterAverageReal, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hn),
      muZH_mass hβ, muK_mass hβ, ← lintegral_add_left' (aemeasurable_comp_cluster' hβ _)]
    refine lintegral_congr fun ω => ?_
    have h0 := mem_cluster_self ω 0
    generalize cluster ω 0 = K at *
    by_cases hK : K.Finite
    · obtain ⟨A, rfl⟩ := hK.exists_finset_coe
      have hc : 0 < A.card := Finset.card_pos.mpr ⟨0, by simpa using h0⟩
      simp only [finLift_coe, Set.encard_coe_eq_coe_finsetCard]
      rw [ENNReal.ofReal_div_of_pos (by simpa using hc),
        ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (Auxiliary635.boundaryDeficit_nonneg hβ _))
          (bd_nonneg hβ _ 1 2 le_rfl (by decide)), ENNReal.add_div]
      simp
    · simp [finLift, hK]
  have ht : clockMTransform L β (0 : ℝ) = (clockM L β univ).toReal := by
    simp [clockMTransform, clockTest, Measure.real]
  have hr : raw L β = clusterAverageReal L β f := by
    simp only [raw, Real.toNNReal_coe, integral_const, Measure.real, add_apply, he,
      ENNReal.toReal_ofReal (show 0 ≤ clusterAverageReal L β f from integral_nonneg hn),
      smul_eq_mul, mul_one]
  refine ⟨?_, ?_, hr⟩
  · rw [clockM, clockK, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_add, he]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [ht, clockM, clockK, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_add, he, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_pos.mpr hU).le, hr,
    ENNReal.toReal_ofReal (show 0 ≤ clusterAverageReal L β f from integral_nonneg hn),
    div_eq_inv_mul]

/-- A uniform supply of standing data from the early estimates.
At small j the early row cutoff a j² is below a λ^(3/5), by the coarse lower bound on λ. The row
parameters are fixed before the contraction tolerance is requested. -/
theorem supply
    (hcoarse : ∃ B D c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryEarlyG B L ∧ EntryBoundedEnergy B D L ∧ EntryWeakThreeHalves B D L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → B * entryR L ≤ flowTime L β →
        flowTime L β ≤ entryS0 L → c * entryJ L ≤ flowLambda L β)
    (hrows : ∀ τ > (0 : ℝ), ∃ R a cut D : ℝ, 0 < R ∧ 0 < a ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, EntryEarlyRows 1 1 τ 1 1 1 1 1 0 R a cut D D D D D D D D L)
    (hprofiles : ∃ B Abs P Q : ℝ, ∃ F : ℕ → ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryOperatorProfiles B Abs 0 P L ∧ EntryCycleProfiles 0 0 P Q F L) :
    ∃ Cb CopAbs : ℝ, ∀ τ > (0 : ℝ),
    ∃ radius a cut CI Cweak Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ, ∃ Crow : ℝ,
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (T : ℝ),
      EntryHistory L δ M c₀ K K' T →
      EntryStanding L δ M c₀ K K' T Cb CopAbs 0 0 Cop Cprofile Cmark Cform
        CI Cweak τ radius a 1 1 1 1 1 1 1 0 radius a cut
        Crow Crow Crow Crow Crow Crow Crow Crow := by
  obtain ⟨B, D, c, hc, L₁, hcoarse⟩ := hcoarse
  obtain ⟨_, Abs, P, Q, F, L₂, hprof⟩ := hprofiles
  refine ⟨B, Abs, ?_⟩
  intro τ ht
  obtain ⟨R, a, cut, C, hR, ha, L₃, hrows⟩ := hrows τ ht
  obtain ⟨L₄, hL₄⟩ := eventually_atTop.mp (Auxiliary603.tendsto_entryR.eventually_ge_atTop (32 * B))
  obtain ⟨L₅, hL₅⟩ := eventually_atTop.mp
    (Auxiliary603.tendsto_entryJ.eventually (gt_mem_nhds (lt_min hc one_pos)))
  refine ⟨R, a, cut, D, D, P, P, Q, F, C, L₁ + L₂ + L₃ + L₄ + L₅ + 1, ?_⟩
  intro L hL δ M c₀ K K' T H
  obtain ⟨hg, hi, hw, hbase⟩ := hcoarse L (by omega)
  obtain ⟨hop, hcycle⟩ := hprof L (by omega)
  have hr := hrows L (by omega)
  have hfit : B * entryR L ≤ entryS0 L / 32 := by
    have hm := hL₄ L (by omega)
    rw [entryS0]
    nlinarith only [mul_le_mul_of_nonneg_right hm
      (zero_le_one.trans (one_le_entryR (show 1 ≤ L by omega)))]
  refine ⟨H, hg, hi, hw, ?_, ⟨ht, hR, ha, ?_⟩, hr, hcycle⟩
  · intro b hb h₀ h₁
    exact ⟨by simpa using hfit.trans h₀, (hop b hb h₀ h₁).2⟩
  intro b hb h₀ h₁ θ hθ hφ
  have hj := entryJ_pos (show 1 ≤ L by omega)
  have hj' := lt_min_iff.mp (hL₅ L (by omega))
  have hlam := hbase b hb (hfit.trans h₀) h₁
  have hsq : entryJ L ^ 2 ≤ flowLambda L b := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right hj'.1.le hj.le).trans hlam
  have hpow : entryJ L ^ 2 ≤ flowLambda L b ^ (3 / 5 : ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num : (0 : ℝ) ≤ 3 / 5))
    simpa using Real.rpow_le_rpow_of_exponent_ge (sq_pos_of_pos hj)
      (pow_le_one₀ hj.le hj'.2.le (n := 2)) (by norm_num : (3 / 5 : ℝ) ≤ 1)
  exact ((hr b hb h₀ h₁).2.2.2.2.2.2.1 θ).1 hθ
    ((mul_le_mul_of_nonneg_left hpow ha.le).trans hφ)

/-- Transfer a stopped estimate after selecting its tolerance. The supplied early clauses are
independent of the time endpoint and of the data in the history. -/
theorem transfer {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {Q : ℝ → ℕ → ℝ → Prop}
    (he : ∃ Cb CopAbs : ℝ, ∀ τ > (0 : ℝ),
    ∃ radius a cut CI Cweak Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ, ∃ Crow : ℝ,
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (T : ℝ),
      EntryHistory L δ M c₀ K K' T →
      EntryStanding L δ M c₀ K K' T Cb CopAbs 0 0 Cop Cprofile Cmark Cform
        CI Cweak τ radius a 1 1 1 1 1 1 1 0 radius a cut
        Crow Crow Crow Crow Crow Crow Crow Crow)
    (hb :
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
      Q C L T) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      Q C L T := by
  obtain ⟨B, Abs, he⟩ := he
  obtain ⟨τ, ht, hb⟩ := hb B Abs 1 1 1 1 1
  obtain ⟨R, a, cut, I, W, P, S, m, F, D, L₁, he⟩ := he τ ht
  obtain ⟨C, hc, L₂, hb⟩ :=
    hb τ ht le_rfl 0 0 1 1 0 R a R a cut I W P S m F D D D D D D D D
  refine ⟨C, hc, max L₁ L₂, ?_⟩
  intro L hL T H
  exact hb L (max_le_iff.mp hL).2 T (he L (max_le_iff.mp hL).1 δ M c₀ K K' T H)

end Auxiliary1401
end Z6
