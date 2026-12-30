module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.CovarianceSign
import Z6.External.Harris
import Z6.Bridge.Sharpness
import Z6.Foundations.FlowVariables
import Z6.Foundations.EntryParameters

/-!
# Capped displacement mark and its tail

The capped fixed-label weight `b_Λ(y' - x')` is a constant in `[0, 1]`, so its closing-cluster
mark is a shape mark with `0 ≤ f_Λ ≤ Z²` and `Λ f_Λ ≤ Z² L(A)`. The vertex-resolved Harris
inequality (Harris for the two connection events, then the same-cluster decomposition) bounds the
labelled deficit by the same-cluster term, which gives the capped closure. Splitting `y² ≤ min(y²,
Λ) + Λ^(-J) (1 + y)^(2 (J + 1))` and integrating against the unnormalized labelled `H` measure
gives the displayed tail bound.

The only input that is not proved here is the finiteness of the labelled polynomial moment, which
enters as the premise `h_labelled` of `clock_exterior_displacement_cap_and_tail_of_inputs` (used
once, for the finiteness of the tail integral).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Pointwise
open Z6.TreeWitnesses (Site)

namespace Z6

namespace Auxiliary703

theorem vertexDeficit_le_pair (L : ℕ) (β : ℝ≥0) (U : Finset Site) (x x' y y' : Site) :
    vertexDeficit L β U x x' y y' ≤ (percolationMeasure L β
      {cfg | x' ∈ clusterOff U cfg x ∧ y' ∈ clusterOff U cfg y ∧
        y ∈ clusterOff U cfg x}).toReal := by
  have : IsProbabilityMeasure (percolationMeasure L β) := by
    unfold percolationMeasure; infer_instance
  set μ := percolationMeasure L β with hμ
  set A : Set (Bond → Bool) := {ω | x' ∈ clusterOff U ω x} with hA
  set B : Set (Bond → Bool) := {ω | y' ∈ clusterOff U ω y} with hB
  have hAm : MeasurableSet A := (Auxiliary47.measurable_clusterOff' U x) (measurableSet_mem x')
  have hBm : MeasurableSet B := (Auxiliary47.measurable_clusterOff' U y) (measurableSet_mem y')
  have hH := percolationMeasure_harris_events L β (Auxiliary47.off_connection_upper U x x')
    (Auxiliary47.off_connection_upper U y y') hAm hBm
  set D : Set (Bond → Bool) := {cfg | x' ∈ clusterOff U cfg x ∧ y' ∈ clusterOff U cfg y ∧
    y ∉ clusterOff U cfg x} with hD
  set E : Set (Bond → Bool) := {cfg | x' ∈ clusterOff U cfg x ∧ y' ∈ clusterOff U cfg y ∧
    y ∈ clusterOff U cfg x} with hE
  have hSm : MeasurableSet {ω : Bond → Bool | y ∈ clusterOff U ω x} :=
    (Auxiliary47.measurable_clusterOff' U x) (measurableSet_mem y)
  have hEm : MeasurableSet E := (hAm.inter hBm).inter hSm |>.congr (by
    ext ω; simp [hA, hB, hE, and_assoc])
  have hDm : MeasurableSet D := (hAm.inter hBm).inter hSm.compl |>.congr (by
    ext ω; simp [hA, hB, hD, and_assoc])
  have hAB : A ∩ B = D ∪ E := by
    ext ω
    simp only [hA, hB, hD, hE, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
    tauto
  have hdisj : Disjoint D E := by
    rw [Set.disjoint_left]
    rintro ω ⟨_, _, h1⟩ ⟨_, _, h2⟩
    exact h1 h2
  have hreal : μ.real (A ∩ B) = μ.real D + μ.real E := by
    rw [hAB]
    exact measureReal_union hdisj hEm
  unfold vertexDeficit
  have h1 : (twoPointOff L β U x x' * twoPointOff L β U y y').toReal = μ.real A * μ.real B := by
    rw [ENNReal.toReal_mul]
    rfl
  rw [h1]
  have : (percolationMeasure L β E).toReal = μ.real E := rfl
  have h2 : (percolationMeasure L β D).toReal = μ.real D := rfl
  rw [h2, this]
  linarith

private theorem ofReal_tsum_le_tsum_ofReal {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∑' i, f i) ≤ ∑' i, ENNReal.ofReal (f i) := by
  by_cases h : Summable f
  · exact (ENNReal.ofReal_tsum_of_nonneg hf h).le
  · rw [tsum_eq_zero_of_not_summable h, ENNReal.ofReal_zero]
    exact bot_le

/-- The same-cluster closure for one pair of roots and the pair-sum of tests. -/
theorem pair_tsum_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Site → ℝ≥0∞) (U : Finset Site) (x y : Site) (hx : x ∉ U) (hy : y ∉ U) :
    ∑' p : Site × Site, ENNReal.ofReal (vertexDeficit L β U x p.1 y p.2) * a (p.2 - p.1) ≤
      ∫⁻ ω in {ω | y ∈ clusterOff U ω x},
        finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, a (v - u)) (clusterOff U ω x)
        ∂percolationMeasure L β := by
  classical
  have : IsProbabilityMeasure (percolationMeasure L β) := by
    unfold percolationMeasure; infer_instance
  set μ := percolationMeasure L β with hμ
  set S : Set (Bond → Bool) := {ω | y ∈ clusterOff U ω x} with hS
  have hSm : MeasurableSet S := (Auxiliary47.measurable_clusterOff' U x) (measurableSet_mem y)
  let Sp : Site × Site → Set (Bond → Bool) := fun p =>
    {ω | p.1 ∈ clusterOff U ω x ∧ p.2 ∈ clusterOff U ω y ∧ y ∈ clusterOff U ω x}
  have hSpm : ∀ p, MeasurableSet (Sp p) := fun p =>
    (((Auxiliary47.measurable_clusterOff' U x) (measurableSet_mem p.1)).inter
      ((Auxiliary47.measurable_clusterOff' U y) (measurableSet_mem p.2))).inter hSm |>.congr (by
        ext ω; simp [Sp, hS, and_assoc])
  have hstep : ∀ p : Site × Site,
      ENNReal.ofReal (vertexDeficit L β U x p.1 y p.2) * a (p.2 - p.1) ≤
        ∫⁻ ω, (Sp p).indicator (fun _ => a (p.2 - p.1)) ω ∂μ := by
    intro p
    rw [lintegral_indicator_const (hSpm p), mul_comm]
    gcongr
    refine ENNReal.ofReal_le_of_le_toReal ?_
    exact vertexDeficit_le_pair L β U x p.1 y p.2
  refine (tsum_le_tsum hstep).trans ?_
  rw [← lintegral_tsum fun p => (measurable_const.indicator (hSpm p)).aemeasurable]
  -- finiteness of the cluster
  have hMx : ∫⁻ ω, ((clusterOff U ω x).encard : ℝ≥0∞) ∂μ ≠ ⊤ := by
    have := Auxiliary47.offMoment_lt_top hβ U 1 x
    unfold offMoment at this
    simpa using this.ne
  have hEx : Measurable fun ω => ((clusterOff U ω x).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U x)
  have hfx : ∀ᵐ ω ∂μ, ((clusterOff U ω x).encard : ℝ≥0∞) < ⊤ := ae_lt_top hEx hMx
  rw [← lintegral_indicator hSm]
  refine lintegral_mono_ae (hfx.mono fun ω hω => ?_)
  have hfin : (clusterOff U ω x).Finite := by
    rw [← Set.encard_lt_top_iff]
    exact_mod_cast hω
  by_cases hωS : ω ∈ S
  · rw [Set.indicator_of_mem hωS]
    have hcx : clusterOff U ω x = cluster (closeAt U ω) x := clusterOff_of_notMem hx ω
    have hcy : clusterOff U ω y = clusterOff U ω x := by
      rw [clusterOff_of_notMem hy ω, hcx]
      have hyx : y ∈ cluster (closeAt U ω) x := by rw [← hcx]; exact hωS
      exact cluster_eq_of_mem hyx
    have hK : clusterOff U ω x = ↑hfin.toFinset := (hfin.coe_toFinset).symm
    rw [hK, finLift_coe]
    have hterm : ∀ p : Site × Site, (Sp p).indicator (fun _ => a (p.2 - p.1)) ω =
        if p ∈ hfin.toFinset ×ˢ hfin.toFinset then a (p.2 - p.1) else 0 := by
      intro p
      by_cases hp : p ∈ hfin.toFinset ×ˢ hfin.toFinset
      · simp only [hp, ↓reduceIte]
        refine Set.indicator_of_mem ?_ _
        rw [Finset.mem_product] at hp
        refine ⟨?_, ?_, hωS⟩
        · rw [hK]; exact_mod_cast hp.1
        · rw [hcy, hK]; exact_mod_cast hp.2
      · simp only [hp, ↓reduceIte]
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨h1, h2, -⟩
        apply hp
        rw [Finset.mem_product]
        rw [hcy] at h2
        rw [hK] at h1 h2
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    simp_rw [hterm]
    rw [tsum_eq_sum (s := hfin.toFinset ×ˢ hfin.toFinset)
      (fun p hp => by simp only [hp, ↓reduceIte]), Finset.sum_ite_mem, Finset.inter_self, Finset.sum_product]
  · rw [Set.indicator_of_notMem hωS]
    have : ∀ p, (Sp p).indicator (fun _ => a (p.2 - p.1)) ω = 0 := fun p =>
      Set.indicator_of_notMem (fun h : ω ∈ Sp p => hωS h.2.2) _
    simp [this]

/-- The label measure at fixed seed contacts is dominated by the capped closure weight. -/
theorem labels_tsum_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Site → ℝ≥0∞) (F : Finset Site) (b c : Site) :
    ∑' p : Site × Site, ENNReal.ofReal (F18.contactSum L F b c fun x y =>
        vertexDeficit L β F x p.1 y p.2) * a (p.2 - p.1) ≤
      ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x},
            finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, a (v - u)) (clusterOff F ω x)
            ∂percolationMeasure L β := by
  have hJ : ∀ (x y : {x : Site // x ∉ F}), 0 ≤ interaction L (x.val - b) *
      interaction L (y.val - c) :=
    fun x y => mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)
  have hnn : ∀ (p : Site × Site) (x y : {x : Site // x ∉ F}),
      0 ≤ interaction L (x.val - b) * interaction L (y.val - c) *
        vertexDeficit L β F x.val p.1 y.val p.2 := fun p x y =>
    mul_nonneg (hJ x y) (Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _)
  have hcs : ∀ p : Site × Site, ENNReal.ofReal (F18.contactSum L F b c fun x y =>
        vertexDeficit L β F x p.1 y p.2) ≤
      ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ENNReal.ofReal (vertexDeficit L β F x.val p.1 y.val p.2) := by
    intro p
    unfold F18.contactSum
    refine (ofReal_tsum_le_tsum_ofReal _ fun x => tsum_nonneg fun y => hnn p x y).trans ?_
    refine tsum_le_tsum fun x => ?_
    refine (ofReal_tsum_le_tsum_ofReal _ fun y => hnn p x y).trans ?_
    refine tsum_le_tsum fun y => ?_
    rw [ENNReal.ofReal_mul (hJ x y)]
  calc ∑' p : Site × Site, ENNReal.ofReal (F18.contactSum L F b c fun x y =>
        vertexDeficit L β F x p.1 y p.2) * a (p.2 - p.1)
      ≤ ∑' p : Site × Site, (∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ENNReal.ofReal (vertexDeficit L β F x.val p.1 y.val p.2)) * a (p.2 - p.1) :=
        tsum_le_tsum fun p => by gcongr; exact hcs p
    _ = ∑' p : Site × Site, ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          (ENNReal.ofReal (vertexDeficit L β F x.val p.1 y.val p.2) * a (p.2 - p.1)) := by
        refine tsum_congr fun p => ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun x => ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun y => ?_
        rw [mul_assoc]
    _ = ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F}, ∑' p : Site × Site,
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          (ENNReal.ofReal (vertexDeficit L β F x.val p.1 y.val p.2) * a (p.2 - p.1)) := by
        rw [tsum_comm]
        refine tsum_congr fun x => ?_
        rw [tsum_comm]
    _ ≤ _ := by
        refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact pair_tsum_le hβ a F x.val y.val x.2 y.2

theorem atom_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : Site → ℝ≥0∞) (φ : ℕ → ℝ≥0∞) (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
    ∫⁻ q : (Finset Site × Finset Bond) × ℕ × Site × Site, a (q.2.2.2 - q.2.2.1) * φ q.2.1
        ∂((F18.exteriorLabels L β F b c).map fun p => ((F, E), N, p)) ≤
      (∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x},
            finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, a (v - u)) (clusterOff F ω x)
            ∂percolationMeasure L β) * φ N := by
  refine (lintegral_map_le _ (by fun_prop)).trans ?_
  unfold F18.exteriorLabels
  simp only [lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_left (labels_tsum_le hβ a F b c) (φ N))
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  ring

theorem lintegral_labelled_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hU : 0 < cycleUnitU L β 2) (a : Site → ℝ≥0∞) (φ : ℕ → ℝ≥0∞) :
    ∫⁻ q, a (q.2.2.2 - q.2.2.1) * φ q.2.1 ∂clockLabelledMeasure L β ≤
      ENNReal.ofReal (cycleUnitU L β 2) *
        ∫⁻ N, φ N ∂(F18.seedClockSum L β fun U _ b c N =>
          let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
                finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, a (v - u))
                  (clusterOff U ω x) ∂percolationMeasure L β)
          (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N) := by
  unfold clockLabelledMeasure F18.seedClockSum
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun F => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun E _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun N => ?_
  have hcancel : ENNReal.ofReal (cycleUnitU L β 2) * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul hU.le, mul_inv_cancel₀ hU.ne', ENNReal.ofReal_one]
  calc F18.seedClockMass L β F E b c N * ∫⁻ q, a (q.2.2.2 - q.2.2.1) * φ q.2.1
        ∂((F18.exteriorLabels L β F b c).map fun p => ((F, E), N, p))
      ≤ F18.seedClockMass L β F E b c N *
        ((∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x},
            finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, a (v - u)) (clusterOff F ω x)
            ∂percolationMeasure L β) * φ N) := by
        gcongr
        exact atom_le hβ a φ F E b c N
    _ = ENNReal.ofReal (cycleUnitU L β 2) * (F18.seedClockMass L β F E b c N *
        (((∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x},
            finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, a (v - u)) (clusterOff F ω x)
            ∂percolationMeasure L β)) * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) * φ N)) := by
        calc _ = (ENNReal.ofReal (cycleUnitU L β 2) * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) *
              (F18.seedClockMass L β F E b c N *
              ((∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x},
            finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, a (v - u)) (clusterOff F ω x)
            ∂percolationMeasure L β) * φ N)) := by rw [hcancel, one_mul]
          _ = _ := by ring
    _ = _ := rfl

theorem real_ptw (r Λ : ℝ) (J : ℕ) (hr : 0 ≤ r) (hΛ : 1 ≤ Λ) :
    r ^ 2 ≤ min (r ^ 2) Λ + (Λ ^ J)⁻¹ * (1 + r) ^ (2 * (J + 1)) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hpow : 0 < Λ ^ J := pow_pos hΛ0 J
  have hw : 0 ≤ (Λ ^ J)⁻¹ * (1 + r) ^ (2 * (J + 1)) := by positivity
  by_cases h : r ^ 2 ≤ Λ
  · rw [min_eq_left h]
    linarith
  · rw [not_le] at h
    rw [min_eq_right h.le]
    have h1 : (r ^ 2) ^ (J + 1) ≤ (1 + r) ^ (2 * (J + 1)) := by
      rw [pow_mul]
      refine pow_le_pow_left₀ (sq_nonneg r) ?_ _
      nlinarith
    have h2 : Λ ^ J ≤ (r ^ 2) ^ J := pow_le_pow_left₀ hΛ0.le h.le J
    have h3 : r ^ 2 ≤ (Λ ^ J)⁻¹ * (r ^ 2) ^ (J + 1) := by
      have e : (r ^ 2) ^ (J + 1) = (r ^ 2) ^ J * r ^ 2 := pow_succ _ _
      have h5 : 1 ≤ (Λ ^ J)⁻¹ * (r ^ 2) ^ J := by
        rw [← one_div, one_div_mul_eq_div, le_div_iff₀' hpow]
        simpa using h2
      calc r ^ 2 = 1 * r ^ 2 := (one_mul _).symm
        _ ≤ ((Λ ^ J)⁻¹ * (r ^ 2) ^ J) * r ^ 2 := by gcongr
        _ = (Λ ^ J)⁻¹ * (r ^ 2) ^ (J + 1) := by rw [e]; ring
    have h4 : (Λ ^ J)⁻¹ * (r ^ 2) ^ (J + 1) ≤ (Λ ^ J)⁻¹ * (1 + r) ^ (2 * (J + 1)) := by
      gcongr
    linarith

theorem ptw_ennreal (r Λ : ℝ) (J : ℕ) (hr : 0 ≤ r) (hΛ : 1 ≤ Λ) (φ : ℝ≥0∞) (hφ : φ ≤ 1) :
    ENNReal.ofReal (r ^ 2) * φ ≤
      ENNReal.ofReal Λ * (((Real.toNNReal (min (r ^ 2) Λ / Λ) : ℝ≥0) : ℝ≥0∞) * φ) +
        ENNReal.ofReal ((Λ ^ J)⁻¹) * ENNReal.ofReal ((1 + r) ^ (2 * (J + 1))) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hmin : 0 ≤ min (r ^ 2) Λ := le_min (sq_nonneg r) hΛ0.le
  have hcap : ENNReal.ofReal Λ * ((Real.toNNReal (min (r ^ 2) Λ / Λ) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (min (r ^ 2) Λ) := by
    change ENNReal.ofReal Λ * ENNReal.ofReal (min (r ^ 2) Λ / Λ) = _
    rw [← ENNReal.ofReal_mul hΛ0.le, mul_div_cancel₀ _ hΛ0.ne']
  have hsum : ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal Λ *
      ((Real.toNNReal (min (r ^ 2) Λ / Λ) : ℝ≥0) : ℝ≥0∞) +
      ENNReal.ofReal ((Λ ^ J)⁻¹) * ENNReal.ofReal ((1 + r) ^ (2 * (J + 1))) := by
    rw [hcap, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hmin (by positivity)]
    exact ENNReal.ofReal_le_ofReal (real_ptw r Λ J hr hΛ)
  calc ENNReal.ofReal (r ^ 2) * φ
      ≤ (ENNReal.ofReal Λ * ((Real.toNNReal (min (r ^ 2) Λ / Λ) : ℝ≥0) : ℝ≥0∞) +
        ENNReal.ofReal ((Λ ^ J)⁻¹) * ENNReal.ofReal ((1 + r) ^ (2 * (J + 1)))) * φ := by gcongr
    _ = ENNReal.ofReal Λ * (((Real.toNNReal (min (r ^ 2) Λ / Λ) : ℝ≥0) : ℝ≥0∞) * φ) +
        ENNReal.ofReal ((Λ ^ J)⁻¹) * ENNReal.ofReal ((1 + r) ^ (2 * (J + 1))) * φ := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right bot_le hφ)

theorem displacement_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hU : 0 < cycleUnitU L β 2) (ξ Λ : ℝ) (hξ : 0 < ξ) (hΛ : 1 ≤ Λ) (J : ℕ)
    (φ : ℕ → ℝ≥0∞) (hφ : ∀ N, φ N ≤ 1) :
    (∫⁻ p, ENNReal.ofReal (‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2 / ξ ^ 2) * φ p.2.1
        ∂clockLabelledMeasure L β) / ENNReal.ofReal (cycleUnitU L β 2) ≤
      ENNReal.ofReal Λ * (∫⁻ N, φ N ∂F18.seedClockSum L β fun U _ b c N =>
          let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
                finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A,
                  (((Real.toNNReal (min (‖latticeEuclid (v - u)‖ ^ 2 / ξ ^ 2) Λ / Λ) : ℝ≥0) :
                    ℝ≥0∞)))
                  (clusterOff U ω x) ∂percolationMeasure L β)
          (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N) +
        ENNReal.ofReal ((Λ ^ J)⁻¹) * (∫⁻ p, ENNReal.ofReal
            ((1 + ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ / ξ) ^ (2 * (J + 1)))
            ∂clockLabelledMeasure L β) / ENNReal.ofReal (cycleUnitU L β 2) := by
  set μ := clockLabelledMeasure L β with hμ
  set capv : Site → ℝ≥0∞ := fun v =>
    ((Real.toNNReal (min (‖latticeEuclid v‖ ^ 2 / ξ ^ 2) Λ / Λ) : ℝ≥0) : ℝ≥0∞) with hcapv
  set tail : Site → ℝ≥0∞ := fun v =>
    ENNReal.ofReal ((1 + ‖latticeEuclid v‖ / ξ) ^ (2 * (J + 1))) with htail
  have hΔ : Measurable fun q : (Finset Site × Finset Bond) × ℕ × Site × Site =>
      q.2.2.2 - q.2.2.1 := by fun_prop
  have hφm : Measurable fun q : (Finset Site × Finset Bond) × ℕ × Site × Site => φ q.2.1 :=
    (measurable_from_nat (f := φ)).comp (by fun_prop)
  have hcm : Measurable fun q : (Finset Site × Finset Bond) × ℕ × Site × Site =>
      capv (q.2.2.2 - q.2.2.1) * φ q.2.1 :=
    ((measurable_of_countable capv).comp hΔ).mul hφm
  have htm : Measurable fun q : (Finset Site × Finset Bond) × ℕ × Site × Site =>
      tail (q.2.2.2 - q.2.2.1) := (measurable_of_countable tail).comp hΔ
  have hpt : ∀ q : (Finset Site × Finset Bond) × ℕ × Site × Site,
      ENNReal.ofReal (‖latticeEuclid (q.2.2.2 - q.2.2.1)‖ ^ 2 / ξ ^ 2) * φ q.2.1 ≤
        ENNReal.ofReal Λ * (capv (q.2.2.2 - q.2.2.1) * φ q.2.1) +
          ENNReal.ofReal ((Λ ^ J)⁻¹) * tail (q.2.2.2 - q.2.2.1) := by
    intro q
    have h := ptw_ennreal (‖latticeEuclid (q.2.2.2 - q.2.2.1)‖ / ξ) Λ J
      (by positivity) hΛ (φ q.2.1) (hφ _)
    rw [div_pow] at h
    exact h
  have hint : ∫⁻ q, ENNReal.ofReal (‖latticeEuclid (q.2.2.2 - q.2.2.1)‖ ^ 2 / ξ ^ 2) * φ q.2.1 ∂μ ≤
      ENNReal.ofReal Λ * ∫⁻ q, capv (q.2.2.2 - q.2.2.1) * φ q.2.1 ∂μ +
        ENNReal.ofReal ((Λ ^ J)⁻¹) * ∫⁻ q, tail (q.2.2.2 - q.2.2.1) ∂μ := by
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_add_left (hcm.const_mul _), lintegral_const_mul _ hcm,
      lintegral_const_mul _ htm]
  have hcap := lintegral_labelled_le hβ hU capv φ
  set Cc : ℝ≥0∞ := ∫⁻ N, φ N ∂F18.seedClockSum L β fun U _ b c N =>
          let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
                finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, capv (v - u))
                  (clusterOff U ω x) ∂percolationMeasure L β)
          (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N with hCc
  set X := ∫⁻ q, capv (q.2.2.2 - q.2.2.1) * φ q.2.1 ∂μ with hX
  set T := ∫⁻ q, tail (q.2.2.2 - q.2.2.1) ∂μ with hT
  set u := ENNReal.ofReal (cycleUnitU L β 2) with hu
  have hY := hint
  calc _ ≤ (ENNReal.ofReal Λ * X + ENNReal.ofReal ((Λ ^ J)⁻¹) * T) / u :=
        ENNReal.div_le_div_right hY u
    _ = ENNReal.ofReal Λ * X / u + ENNReal.ofReal ((Λ ^ J)⁻¹) * T / u := ENNReal.add_div
    _ ≤ _ := by
      gcongr
      refine ENNReal.div_le_of_le_mul ?_
      calc ENNReal.ofReal Λ * X ≤ ENNReal.ofReal Λ * (u * Cc) := by gcongr
        _ = ENNReal.ofReal Λ * Cc * u := by ring

private theorem intensity_pos_of_entry {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb : 0 ≤ b) (hs : entryS0 L ≤ flowTime L b) : 0 < b := by
  by_contra! h
  have hz : b = 0 := le_antisymm h hb
  have ht : flowTime L 0 = 0 := by
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero]
  have hspos : 0 < entryS0 L := by
    rw [entryS0]
    exact pow_pos (zero_lt_one.trans_le (one_le_entryR hL)) _
  exact hspos.not_ge (by simpa only [hz, ht] using hs)

/-- Positivity of the scale quantities on the stopped interval. -/
theorem stopped_pos {L : ℕ} (hL : 1 ≤ L) {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {T : ℝ}
    (hH : EntryHistory L δ M c₀ K K' T) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (hT : flowTime L β ≤ T) :
    0 < corrLength L β ∧ 0 < zetaReal L β ∧ 0 < cycleUnitU L β 2 := by
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβ0 : 0 < (β : ℝ) := intensity_pos_of_entry hL β.coe_nonneg hs
  have hlam := flowLambda_pos hL hβ0 hβr
  have hχ := chiReal_pos hβr
  obtain ⟨_, hδ, _, hPB⟩ := hH.1
  have hhalf : entryS0 L / 2 ≤ entryS0 L := by
    linarith only [show 0 ≤ entryS0 L from sq_nonneg _]
  obtain ⟨hg, -⟩ := hPB (β : ℝ) β.coe_nonneg hβr (hhalf.trans hs) hT
  have hgn : gRate L β < 0 := by
    obtain ⟨_, hg2⟩ := abs_le.mp hg
    simpa only [zero_mul] using (div_lt_iff₀ hlam).mp (by linarith only [hg2, hδ] :
      gRate L β / flowLambda L β < 0)
  have hG : 0 < flowG L β := by
    refine lt_of_le_of_ne (flowG_nonneg hβr) ?_
    intro hz
    rw [gRate, timeDeriv_eq _ hβ0.le hβr, ← hz, zero_mul, div_zero] at hgn
    exact (lt_irrefl 0) hgn
  refine ⟨?_, ?_, ?_⟩
  · have hS := flowS_pos hL hβ0 hβr
    rw [flowS] at hS
    unfold corrLength
    apply Real.sqrt_pos_of_pos
    by_contra! hx
    exact hS.not_ge (div_nonpos_of_nonpos_of_nonneg hx hχ.le)
  · exact zero_lt_one.trans_le (one_le_zetaReal hβr)
  · unfold cycleUnitU
    positivity

theorem normalizedVolume_coe (L : ℕ) (β : ℝ≥0) (A : Finset Site) :
    normalizedVolume L β (A : Set Site) = (A.card : ℝ) / zetaReal L β := by
  simp [normalizedVolume, Set.encard_coe_eq_coe_finsetCard]

theorem cap_le_one (ξ Λ : ℝ) (hΛ : 1 ≤ Λ) (v : Site) :
    Real.toNNReal (min (‖latticeEuclid v‖ ^ 2 / ξ ^ 2) Λ / Λ) ≤ 1 := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  rw [Real.toNNReal_le_one]
  exact (div_le_one hΛ0).2 (min_le_right _ _)

theorem mark_facts (ξ Λ ζ : ℝ) (hΛ : 1 ≤ Λ) (hζ : 0 < ζ) (A : Finset Site) (hA : A.Nonempty) :
    0 ≤ (∑ u ∈ A, ∑ v ∈ A, ((Real.toNNReal (min (‖latticeEuclid (v - u)‖ ^ 2 / ξ ^ 2) Λ / Λ) :
        ℝ≥0) : ℝ)) / ζ ^ 2 ∧
    (∑ u ∈ A, ∑ v ∈ A, ((Real.toNNReal (min (‖latticeEuclid (v - u)‖ ^ 2 / ξ ^ 2) Λ / Λ) :
        ℝ≥0) : ℝ)) / ζ ^ 2 ≤ ((A.card : ℝ) / ζ) ^ 2 ∧
    Λ * ((∑ u ∈ A, ∑ v ∈ A, ((Real.toNNReal (min (‖latticeEuclid (v - u)‖ ^ 2 / ξ ^ 2) Λ / Λ) :
        ℝ≥0) : ℝ)) / ζ ^ 2) ≤ ((A.card : ℝ) / ζ) ^ 2 *
      ((∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (v - u)‖ ^ 2 / ξ ^ 2) / (A.card : ℝ) ^ 2) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hy : ∀ v : Site, 0 ≤ ‖latticeEuclid v‖ ^ 2 / ξ ^ 2 := fun v => by positivity
  have hm : ∀ v : Site, 0 ≤ min (‖latticeEuclid v‖ ^ 2 / ξ ^ 2) Λ / Λ := fun v =>
    div_nonneg (le_min (hy v) hΛ0.le) hΛ0.le
  have hc : ∀ v : Site, ((Real.toNNReal (min (‖latticeEuclid v‖ ^ 2 / ξ ^ 2) Λ / Λ) : ℝ≥0) : ℝ) =
      min (‖latticeEuclid v‖ ^ 2 / ξ ^ 2) Λ / Λ := fun v => Real.coe_toNNReal _ (hm v)
  simp only [hc]
  refine ⟨?_, ?_, ?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hm _) (by positivity)
  · rw [div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ∑ u ∈ A, ∑ v ∈ A, min (‖latticeEuclid (v - u)‖ ^ 2 / ξ ^ 2) Λ / Λ
        ≤ ∑ u ∈ A, ∑ v ∈ A, (1 : ℝ) := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          exact (div_le_one hΛ0).2 (min_le_right _ _)
      _ = (A.card : ℝ) ^ 2 := by simp [sq]
  · have hS : Λ * ∑ u ∈ A, ∑ v ∈ A, min (‖latticeEuclid (v - u)‖ ^ 2 / ξ ^ 2) Λ / Λ ≤
        ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (v - u)‖ ^ 2 / ξ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [mul_div_cancel₀ _ hΛ0.ne']
      exact min_le_left _ _
    have e : ((A.card : ℝ) / ζ) ^ 2 *
        ((∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (v - u)‖ ^ 2 / ξ ^ 2) / (A.card : ℝ) ^ 2) =
        (∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (v - u)‖ ^ 2 / ξ ^ 2) / ζ ^ 2 := by
      field_simp
    rw [e, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hS (by positivity)

end Auxiliary703

set_option linter.unusedVariables false in
/-- The capped mark sums an increasing fixed-label weight on the closing cluster. Its tail uses the
unnormalized labelled H measure with the constant clock test. -/
theorem clock_exterior_displacement_cap_and_tail_of_inputs
    (h_labelled : ∀ (j : ℕ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let ξ := corrLength L β
            let χ := chiReal L β
            let w (v : Site) : ℝ := (1 + ‖latticeEuclid v‖ / ξ) ^ (2 * j)
            let seed := finLift fun A : Finset Site => ∑ b ∈ A, ∑ c ∈ A, w (c - b)
            let spatial (x : Site) := w x * (twoPoint L β x).toReal
            0 < ξ ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              w (p.2.2.2 - p.2.2.1)) (clockLabelledMeasure L β) ∧
            Integrable (fun ω => seed (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
              (percolationMeasure L β) ∧
            Summable spatial ∧
            clockLabelledH L β w (fun _ => 1) ≤ C * χ ^ 2 * clusterAverageReal L β seed ∧
            C * χ ^ 2 * clusterAverageReal L β seed = C * χ ^ 2 * (∑' x, spatial x) ∧
            C * χ ^ 2 * (∑' x, spatial x) ≤ C' * χ ^ 3)
    (J : ℕ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (Λ : ℝ) (φ : ℕ → ℝ≥0∞), 1 ≤ Λ → (∀ N, φ N ≤ 1) →
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let ySq (v : Site) := ‖latticeEuclid v‖ ^ 2 / ξ ^ 2
        let cap (_ : Finset Site) (u v : Site) := Real.toNNReal (min (ySq (v - u)) Λ / Λ)
        let mark (A : Finset Site) := (∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ)) / ζ ^ 2
        let shape (A : Finset Site) :=
          (∑ u ∈ A, ∑ v ∈ A, ySq (v - u)) / (A.card : ℝ) ^ 2
        let tail (v : Site) := ENNReal.ofReal ((1 + ‖latticeEuclid v‖ / ξ) ^ (2 * (J + 1)))
        let capClosure := F18.seedClockSum L β fun U _ b c N =>
          let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
                finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞))
                  (clusterOff U ω x) ∂percolationMeasure L β)
          (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N
        let μ := clockLabelledMeasure L β
        0 < ξ ∧ 0 < ζ ∧ 0 < cycleUnitU L β 2 ∧
        (∀ A u v, cap A u v ≤ 1) ∧
        (∀ (A B : Finset Site) (u v : Site), A ⊆ B → u ∈ A → v ∈ A → cap A u v ≤ cap B u v) ∧
        (∀ A : Finset Site, A.Nonempty → let Z := normalizedVolume L β A
          0 ≤ mark A ∧ mark A ≤ Z ^ 2 ∧ Λ * mark A ≤ Z ^ 2 * shape A) ∧
        (∀ (U : Finset Site) (x x' y y' : Site), x ∉ U → y ∉ U →
          vertexDeficit L β U x x' y y' ≤ (percolationMeasure L β
            {cfg | x' ∈ clusterOff U cfg x ∧ y' ∈ clusterOff U cfg y ∧
              y ∈ clusterOff U cfg x}).toReal) ∧
        (∫⁻ p, tail (p.2.2.2 - p.2.2.1) ∂μ) < ⊤ ∧
        (∫⁻ p, ENNReal.ofReal (ySq (p.2.2.2 - p.2.2.1)) * φ p.2.1 ∂μ) /
            ENNReal.ofReal (cycleUnitU L β 2) ≤
          ENNReal.ofReal Λ * (∫⁻ N, φ N ∂capClosure) +
            ENNReal.ofReal ((Λ ^ J)⁻¹) * (∫⁻ p, tail (p.2.2.2 - p.2.2.1) ∂μ) /
              ENNReal.ofReal (cycleUnitU L β 2) := by
  obtain ⟨C, C', hC, hC', L₁, hL₁⟩ := h_labelled (J + 1) δ M_B c₀ K K' hc₀ hc₀₁
  refine ⟨max L₁ 1, fun L hL T hE hS β hβ hs hT Λ φ hΛ hφ => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hLL : L ≥ L₁ := le_trans (le_max_left _ _) hL
  obtain ⟨hξ, hζ, hU⟩ := Auxiliary703.stopped_pos hL1 hE hβ hs hT
  have hmom := hL₁ L hLL T hE hS β hβ hs hT
  have hint := hmom.2.1
  have hfin : (∫⁻ p : (Finset Site × Finset Bond) × ℕ × Site × Site,
      ENNReal.ofReal ((1 + ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ / corrLength L β) ^ (2 * (J + 1)))
        ∂clockLabelledMeasure L β) < ⊤ := hint.lintegral_lt_top
  intro ξ ζ ySq cap mark shape tail capClosure μ
  refine ⟨hξ, hζ, hU, ?_, ?_, ?_, ?_, hfin, ?_⟩
  · intro A u v
    exact Auxiliary703.cap_le_one ξ Λ hΛ (v - u)
  · intro A B u v _ _ _
    exact le_rfl
  · intro A hA
    rw [Auxiliary703.normalizedVolume_coe]
    exact Auxiliary703.mark_facts ξ Λ ζ hΛ hζ A hA
  · intro U x x' y y' _ _
    exact Auxiliary703.vertexDeficit_le_pair L β U x x' y y'
  · exact Auxiliary703.displacement_bound hβ hU ξ Λ hξ hΛ J φ hφ

end Z6
