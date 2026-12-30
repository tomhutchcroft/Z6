module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
import Z6.Proofs.ClockHMassDominatesPairBridgeClosureAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.FlowVariables
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux

/-!
# The bridge closure is dominated by the H mass

The bridge count satisfies `0 ≤ 1 - e_z(N) ≤ 1(N ≥ 1)`, the bridge event has probability at most
the vertex-resolved deficit, and the deficits sum over labels and contacts to the boundary
deficit, whose root bracket is the total H mass (helpers in the Aux module).
-/

public section

open MeasureTheory
open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary710

theorem clockTest_bound {n z : ℝ} (hn : 0 < n) (hz : z ∈ Set.Icc 0 n) (N : ℕ) :
    ENNReal.ofReal (1 - clockTest n z N) ≤ if N = 0 then 0 else 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [clockTest]
  · have h1 : 0 ≤ 1 - z / n := by
      rw [sub_nonneg, div_le_one hn]; exact hz.2
    have h0 : 0 ≤ clockTest n z N := by
      unfold clockTest
      simp only [RCLike.ofReal_real_eq_id, id]
      exact pow_nonneg h1 _
    have hne : N ≠ 0 := Nat.pos_iff_ne_zero.1 hN
    simp only [hne, ↓reduceIte]
    exact ENNReal.ofReal_le_one.2 (by linarith)

theorem lintegral_tsum_le {μ : Measure (Bond → Bool)}
    (B : Site → Site → Set (Bond → Bool)) (g : Site → Site → (Bond → Bool) → ℝ≥0∞)
    (hg : ∀ x' y' w, g x' y' w ≤ (B x' y').indicator (fun _ => (1 : ℝ≥0∞)) w) :
    ∫⁻ w, ∑' x', ∑' y', g x' y' w ∂μ ≤ ∑' x', ∑' y', μ (B x' y') := by
  have hT : ∀ x' y', MeasurableSet (toMeasurable μ (B x' y')) := fun _ _ =>
    measurableSet_toMeasurable _ _
  have hmeas : ∀ x' y', Measurable ((toMeasurable μ (B x' y')).indicator
      (fun _ => (1 : ℝ≥0∞))) := fun x' y' => measurable_const.indicator (hT x' y')
  calc ∫⁻ w, ∑' x', ∑' y', g x' y' w ∂μ
      ≤ ∫⁻ w, ∑' x', ∑' y', (toMeasurable μ (B x' y')).indicator (fun _ => (1 : ℝ≥0∞)) w ∂μ := by
        refine lintegral_mono fun w => tsum_le_tsum fun x' => tsum_le_tsum
          fun y' => (hg x' y' w).trans ?_
        exact Set.indicator_le_indicator_of_subset (subset_toMeasurable _ _) (fun _ => bot_le) w
    _ = ∑' x', ∑' y', μ (B x' y') := by
        rw [lintegral_tsum fun x' => (Measurable.tsum fun y' => hmeas x' y').aemeasurable]
        refine tsum_congr fun x' => ?_
        rw [lintegral_tsum fun y' => (hmeas x' y').aemeasurable]
        refine tsum_congr fun y' => ?_
        rw [lintegral_indicator_const (hT x' y'), one_mul, measure_toMeasurable]

theorem ofReal_tsum_le_tsum_ofReal {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∑' i, f i) ≤ ∑' i, ENNReal.ofReal (f i) := by
  by_cases h : Summable f
  · exact (ENNReal.ofReal_tsum_of_nonneg hf h).le
  · rw [tsum_eq_zero_of_not_summable h, ENNReal.ofReal_zero]
    exact bot_le

theorem clockScale_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : 0 < clockScale L β := by
  have hDge : (1 : ℝ) ≤ (rangeCount L : ℝ) := by
    have h1 : 1 ≤ rangeCount L := by
      unfold rangeCount
      have : 3 ^ 6 ≤ (2 * L + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      omega
    exact_mod_cast h1
  have hjpos : 0 < entryJ L := by
    have : entryJ L = ((rangeCount L : ℕ) : ℝ)⁻¹ := rfl
    rw [this]; positivity
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hβj : 0 < (β : ℝ) * entryJ L := mul_pos (NNReal.coe_pos.2 hβ0) hjpos
  have hE1 : 1 < Real.exp ((β : ℝ) * entryJ L) := Real.one_lt_exp_iff.2 hβj
  have hsw : 0 < switchingFactor L β := by
    unfold switchingFactor
    exact div_pos hjpos (by linarith)
  unfold clockScale
  exact div_pos (mul_pos hG hχ) hsw

theorem cycleUnit_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : 0 < cycleUnitU L β 2 := by
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hlam : 0 < flowLambda L β :=
    flowLambda_pos hL (NNReal.coe_pos.2 hβ0) (by rwa [ENNReal.ofReal_coe_nnreal])
  unfold cycleUnitU
  positivity

theorem ofReal_clockDeficit_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) (b c : Site) :
    ENNReal.ofReal (clockDeficit L β F 1 1 b c) =
      ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ENNReal.ofReal (offDeficit L β F ((1 : ℕ+) : ℕ) ((1 : ℕ+) : ℕ) x.val y.val) := by
  unfold clockDeficit F18.contactSum
  have hJ : ∀ x y : Site, 0 ≤ interaction L (x - b) * interaction L (y - c) := fun x y =>
    mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)
  let t : {x : Site // x ∉ F} → {y : Site // y ∉ F} → ℝ := fun x y =>
    interaction L (x.val - b) * interaction L (y.val - c) *
      offDeficit L β F ((1 : ℕ+) : ℕ) ((1 : ℕ+) : ℕ) x.val y.val
  have hnn : ∀ x y, 0 ≤ t x y := fun x y =>
    mul_nonneg (hJ _ _) (Auxiliary47.offDeficit_nonneg hβ F _ _ (1 : ℕ+).pos (1 : ℕ+).pos _ _)
  have hy : ∀ x, Summable fun y => t x y := by
    intro x
    refine summable_of_finite_site (interaction_support_finite L c) _ fun y hy => ?_
    by_contra h
    apply hy
    simp [t, show interaction L (y.val - c) = 0 by simpa using h]
  have hx : Summable fun x => ∑' y, t x y := by
    refine summable_of_finite_site (interaction_support_finite L b) _ fun x hx => ?_
    by_contra h
    apply hx
    simp [t, show interaction L (x.val - b) = 0 by simpa using h]
  change ENNReal.ofReal (∑' x, ∑' y, t x y) = _
  rw [ENNReal.ofReal_tsum_of_nonneg (fun x => tsum_nonneg fun y => hnn x y) hx]
  refine tsum_congr fun x => ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun y => hnn x y) (hy x)]
  refine tsum_congr fun y => ?_
  exact ENNReal.ofReal_mul (hJ _ _)

theorem clockH_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hU : 0 < cycleUnitU L β 2)
    (G : Finset Site → ℝ≥0∞)
    (hG : ∀ F, G F ≤ ENNReal.ofReal (boundaryDeficit L β F 1 1)) :
    clusterAverage L β (finLift G) / ENNReal.ofReal (cycleUnitU L β 2) ≤
      clockH L β Set.univ := by
  have _ := hL
  unfold clusterAverage clockH
  rw [smul_apply, clockMuH_univ_eq hβ, smul_eq_mul, div_eq_mul_inv,
    ← ENNReal.ofReal_inv_of_pos hU, mul_comm]
  refine mul_le_mul_right ?_ _
  refine lintegral_mono fun w => ?_
  by_cases hK : (cluster w 0).Finite
  · have hKF : cluster w 0 = ((hK.toFinset : Finset Site) : Set Site) := hK.coe_toFinset.symm
    rw [hKF, finLift_coe, finLift_coe, Set.encard_coe_eq_coe_finsetCard]
    exact ENNReal.div_le_div_right (hG _) _
  · simp [finLift, hK]

theorem clockH_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    clockH L β Set.univ < ⊤ := by
  unfold clockH
  rw [smul_apply, smul_eq_mul]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [clockMuH_univ_eq hβ]
  set c : ℝ := (susceptibility L β).toReal
  have hle : ∫⁻ w, finLift (fun A : Finset Site =>
      ENNReal.ofReal (boundaryDeficit L β A 1 1) / (A.card : ℝ≥0∞)) (cluster w 0)
        ∂percolationMeasure L β ≤
      ∫⁻ w, ((cluster w 0).encard : ℝ≥0∞) * ENNReal.ofReal (c ^ 2)
        ∂percolationMeasure L β := by
    refine lintegral_mono fun w => ?_
    by_cases hK : (cluster w 0).Finite
    · have hKF : cluster w 0 = ((hK.toFinset : Finset Site) : Set Site) :=
        hK.coe_toFinset.symm
      have h0 : (0 : Site) ∈ hK.toFinset := by
        rw [Set.Finite.mem_toFinset]; exact mem_cluster_self w 0
      rw [hKF, finLift_coe, Set.encard_coe_eq_coe_finsetCard]
      set F := hK.toFinset
      have hn0 : (F.card : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.2 ⟨0, h0⟩).ne'
      have hnt : (F.card : ℝ≥0∞) ≠ ⊤ := by simp
      have hbd := Auxiliary47.boundaryDeficit_one_le_card_sq hL hβ F
      have h1 : ENNReal.ofReal (boundaryDeficit L β F 1 1) ≤
          (F.card : ℝ≥0∞) ^ 2 * ENNReal.ofReal (c ^ 2) := by
        refine (ENNReal.ofReal_le_ofReal hbd).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      have hinv : (F.card : ℝ≥0∞) * (F.card : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel hn0 hnt
      calc ENNReal.ofReal (boundaryDeficit L β F 1 1) / (F.card : ℝ≥0∞)
          ≤ (F.card : ℝ≥0∞) ^ 2 * ENNReal.ofReal (c ^ 2) / (F.card : ℝ≥0∞) :=
            ENNReal.div_le_div_right h1 _
        _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (c ^ 2) * ((F.card : ℝ≥0∞) *
              (F.card : ℝ≥0∞)⁻¹) := by rw [div_eq_mul_inv]; ring
        _ = _ := by rw [hinv, mul_one]; simp
    · simp [finLift, hK]
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top (susceptibility_lt_top hβ) ENNReal.ofReal_lt_top

end Auxiliary710

/-- Count only x–y pivotal bonds preserving both pairs. Labels outside the common exterior cluster
have zero bridge count and contribute zero to this test. Keep the closure as a per-site
nonnegative integral. -/
theorem clock_H_mass_dominates_pair_bridge_closure_of_inputs
    (h_clock_vertex_deficit_dominates_pair_separating_bridges :
      ∀ (L : ℕ) (β : ℝ≥0) (U : Finset Site) (x x' y y' : Site) (_hx : x ∉ U) (_hy : y ∉ U),
        vertexDeficit L β U x x' y y' ≥ (percolationMeasure L β
          {cfg | ∃ e ∈ pivotalBonds (closeAt U cfg) x y,
            x' ∈ clusterOff U (Function.update cfg e false) x ∧
            y' ∈ clusterOff U (Function.update cfg e false) y}).toReal)
    (h_clock_exterior_deficits_nonnegative :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
        (∀ (U : Finset Site) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y : Site,
          0 ≤ offDeficit L β U k l x y) ∧
        (∀ (U : Finset Site) (x x' y y' : Site), 0 ≤ vertexDeficit L β U x x' y y') ∧
        ∀ (U : Finset Site) (x y : Site),
          Summable (fun p : Site × Site => vertexDeficit L β U x p.1 y p.2) ∧
          offDeficit L β U 1 1 x y = ∑' p : Site × Site, vertexDeficit L β U x p.1 y p.2)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (z : ℝ) (hz : z ∈ Set.Icc 0 (clockScale L β)) :
    let bridges (U : Finset Site) (cfg : Bond → Bool) (x x' y y' : Site) :=
      {e ∈ pivotalBonds (closeAt U cfg) x y |
        x' ∈ clusterOff U (Function.update cfg e false) x ∧
        y' ∈ clusterOff U (Function.update cfg e false) y}
    let O (f : ℕ → ℝ≥0∞) :=
      clusterAverage L β (finLift fun U : Finset Site =>
        ∑ b ∈ U, ∑ c ∈ U,
          ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ cfg, ∑' x' : Site, ∑' y' : Site, f (bridges U cfg x x' y y').ncard
                ∂percolationMeasure L β)) / ENNReal.ofReal (cycleUnitU L β 2)
    0 < clockScale L β ∧ 0 < cycleUnitU L β 2 ∧ clockH L β Set.univ < ⊤ ∧
    O (fun N => ENNReal.ofReal (1 - clockTest (clockScale L β) z N)) ≤ clockH L β Set.univ := by
  intro bridges O
  have hn := Auxiliary710.clockScale_pos hL hβ₀ hβ
  have hU := Auxiliary710.cycleUnit_pos hL hβ₀ hβ
  refine ⟨hn, hU, Auxiliary710.clockH_lt_top hL hβ, ?_⟩
  obtain ⟨-, hvnn, hsum⟩ := h_clock_exterior_deficits_nonnegative L hL β hβ
  refine Auxiliary710.clockH_le hL hβ hU _ fun F => ?_
  rw [← Auxiliary710.ofReal_boundaryDeficit hβ F]
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
  rw [Auxiliary710.ofReal_clockDeficit_eq hβ F b c]
  refine tsum_le_tsum fun x => ?_
  refine tsum_le_tsum fun y => ?_
  refine mul_le_mul_right ?_ _
  have hod : offDeficit L β F ((1 : ℕ+) : ℕ) ((1 : ℕ+) : ℕ) x.val y.val =
      ∑' p : Site × Site, vertexDeficit L β F x.val p.1 y.val p.2 := (hsum F x.val y.val).2
  rw [hod]
  have hg : ∀ x' y' : Site, ∀ w : Bond → Bool,
      ENNReal.ofReal (1 - clockTest (clockScale L β) z (bridges F w x.val x' y.val y').ncard) ≤
        {cfg : Bond → Bool | ∃ e ∈ pivotalBonds (closeAt F cfg) x.val y.val,
          x' ∈ clusterOff F (Function.update cfg e false) x.val ∧
          y' ∈ clusterOff F (Function.update cfg e false) y.val}.indicator
            (fun _ => (1 : ℝ≥0∞)) w := by
    intro x' y' w
    have hb := Auxiliary710.clockTest_bound hn hz (bridges F w x.val x' y.val y').ncard
    by_cases hN : (bridges F w x.val x' y.val y').ncard = 0
    · have e : (if (bridges F w x.val x' y.val y').ncard = 0 then (0 : ℝ≥0∞) else 1) = 0 := by
        simp [hN]
      rw [e] at hb
      exact hb.trans bot_le
    · simp only [hN, ↓reduceIte] at hb
      obtain ⟨e, he, h1, h2⟩ := Set.nonempty_of_ncard_ne_zero hN
      have hw : w ∈ {cfg : Bond → Bool | ∃ e ∈ pivotalBonds (closeAt F cfg) x.val y.val,
          x' ∈ clusterOff F (Function.update cfg e false) x.val ∧
          y' ∈ clusterOff F (Function.update cfg e false) y.val} := ⟨e, he, h1, h2⟩
      rw [Set.indicator_of_mem hw]
      exact hb
  calc ∫⁻ w, ∑' x' : Site, ∑' y' : Site,
        ENNReal.ofReal (1 - clockTest (clockScale L β) z (bridges F w x.val x' y.val y').ncard)
          ∂percolationMeasure L β
      ≤ ∑' x' : Site, ∑' y' : Site, percolationMeasure L β
          {cfg : Bond → Bool | ∃ e ∈ pivotalBonds (closeAt F cfg) x.val y.val,
            x' ∈ clusterOff F (Function.update cfg e false) x.val ∧
            y' ∈ clusterOff F (Function.update cfg e false) y.val} :=
        Auxiliary710.lintegral_tsum_le _ _ hg
    _ ≤ ∑' x' : Site, ∑' y' : Site, ENNReal.ofReal (vertexDeficit L β F x.val x' y.val y') := by
        refine tsum_le_tsum fun x' => tsum_le_tsum fun y' => ?_
        have h := h_clock_vertex_deficit_dominates_pair_separating_bridges L β F x.val x' y.val y'
          x.2 y.2
        exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
          (ENNReal.ofReal_le_ofReal h)
    _ = ∑' p : Site × Site, ENNReal.ofReal (vertexDeficit L β F x.val p.1 y.val p.2) :=
        (tsum_prod' (f := fun p : Site × Site => ENNReal.ofReal (vertexDeficit L β F x.val p.1 y.val p.2))).symm
    _ = ENNReal.ofReal (∑' p : Site × Site, vertexDeficit L β F x.val p.1 y.val p.2) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun p => hvnn F _ _ _ _) (hsum F x.val y.val).1).symm

end Z6
