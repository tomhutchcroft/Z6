module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Proofs.ClockJointVolumeAndClockDerivativeAux
import Z6.Proofs.ClockHMassDominatesPairBridgeClosure
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Foundations.FlowVariables
import Z6.Foundations.Brackets
import Z6.Foundations.Rerooting

/-!
# Joint volume and clock derivative

Transfer the exponential bound to the three clock measures, differentiate under the integral and
identify the volume insertion by change of density.
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal BigOperators ContDiff Topology
open Z6.TreeWitnesses (Site)

namespace Z6
namespace Auxiliary704

noncomputable section
open Classical

variable {L : ℕ} {β : ℝ≥0}

private lemma measurable_record (D E : Finset Bond) (b c : Site) (N : ℕ) :
    MeasurableSet {σ : Bond → Bool | D.filter (fun e => σ e = true) = E ∧
      pivotalDist σ b c = N} := by
  have h : Measurable (fun σ : Bond → Bool => D.filter (fun e => σ e = true)) := by
    let g := fun w : D → Bool => D.filter fun e => ∃ h : e ∈ D, w ⟨e,h⟩ = true
    have he : (fun σ : Bond → Bool => D.filter (fun e => σ e = true)) = g ∘ D.restrict := by
      funext σ
      ext e
      by_cases he : e ∈ D <;> simp [g, Finset.restrict, he]
    rw [he]
    exact (measurable_of_countable g).comp (Finset.measurable_restrict _)
  exact (measurableSet_eq_fun h measurable_const).inter
    (measurableSet_eq_fun (Auxiliary107.pivotalDist_measurable b c) measurable_const)

private lemma seed_test (F : Finset Site) (b c : Site) (w : ℕ → ℝ≥0∞)
    (hw : ∀ n, w n ≠ ⊤) :
    (∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset,
      ∑' N : ℕ, F18.seedClockMass L β F E b c N * w N) =
    ∫⁻ σ, if cluster σ 0 = (F : Set Site) then
      w (pivotalDist σ b c) / (F.card : ℝ≥0∞) else 0 ∂percolationMeasure L β := by
  let D := TreeWitnesses.toBonds F.sym2
  let A (E : Finset Bond) (N : ℕ) :=
    {σ : Bond → Bool | cluster σ 0 = (F : Set Site) ∧
      D.filter (fun e => σ e = true) = E ∧ pivotalDist σ b c = N}
  have ha (E N) : MeasurableSet (A E N) :=
    (measurableSet_cluster_eq 0 _).inter (measurable_record D E b c N)
  let g := fun E N => (A E N).indicator (fun _ => w N / F.card)
  have hg (E N) : Measurable (g E N) := measurable_const.indicator (ha E N)
  have he (E N) : F18.seedClockMass L β F E b c N * w N =
      ∫⁻ σ, g E N σ ∂percolationMeasure L β := by
    unfold F18.seedClockMass rootBracket
    rw [← lintegral_mul_const' _ _ (hw N)]
    refine lintegral_congr fun σ => ?_
    by_cases hf : (cluster σ 0).Finite
    · obtain ⟨K,hK⟩ := hf.exists_finset_coe
      dsimp only
      rw [← hK, finLift_coe, Set.encard_coe_eq_coe_finsetCard]
      by_cases h : K = F
      · subst K
        simp only [g, A, Set.indicator_apply, Set.mem_ofPred_eq, ← hK, true_and, D]
        split <;> simp [div_eq_mul_inv, mul_comm]
      · simp [g, A, ← hK, h]
    · have hn : cluster σ 0 ≠ (F : Set Site) := fun h => hf (h.symm ▸ F.finite_toSet)
      simp [finLift, hf, g, A, hn]
  simp_rw [he, ← lintegral_tsum (fun n => (hg _ n).aemeasurable)]
  rw [← lintegral_finsetSum _ (fun E _ => Measurable.tsum (hg E))]
  refine lintegral_congr fun σ => ?_
  by_cases h : cluster σ 0 = (F : Set Site)
  · let E₀ := D.filter fun e => σ e = true
    have hmem : E₀ ∈ D.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    rw [Finset.sum_eq_single_of_mem E₀ hmem, tsum_eq_single (pivotalDist σ b c)]
    · simp [g, A, E₀, h]
    · intro n hn; simp [g, A, h, Ne.symm hn]
    · intro E _ hn; simp [g, A, h, show D.filter (fun e => σ e = true) ≠ E from Ne.symm hn]
  · simp [g, A, h]

private lemma total_test (w : Finset Site → ℕ → ℝ≥0∞) (hw : ∀ F n, w F n ≠ ⊤) :
    (∑' F : Finset Site, ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset,
      ∑ b ∈ F, ∑ c ∈ F, ∑' N, F18.seedClockMass L β F E b c N * w F N) =
      rootBracket L β (fun σ => finLift fun F => ∑ b ∈ F, ∑ c ∈ F, w F (pivotalDist σ b c)) := by
  let g := fun (F : Finset Site) b c (σ : Bond → Bool) =>
    if cluster σ 0 = (F : Set Site) then w F (pivotalDist σ b c) / F.card else 0
  have hg (F b c) : Measurable (g F b c) :=
    Measurable.ite (measurableSet_cluster_eq 0 _)
      (((measurable_of_countable (w F)).comp (Auxiliary107.pivotalDist_measurable b c)).div_const _)
      measurable_const
  have he (F : Finset Site) :
      (∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
        ∑' N, F18.seedClockMass L β F E b c N * w F N) =
      ∫⁻ σ, ∑ b ∈ F, ∑ c ∈ F, g F b c σ ∂percolationMeasure L β := by
    rw [Finset.sum_comm, lintegral_finsetSum _ (fun b _ => Finset.measurable_fun_sum _ (fun c _ => hg F b c))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm, lintegral_finsetSum _ (fun c _ => hg F b c)]
    exact Finset.sum_congr rfl fun c _ => seed_test F b c (w F) (hw F)
  simp_rw [he]
  rw [← lintegral_tsum (fun F => (Finset.measurable_fun_sum F (fun b _ =>
    Finset.measurable_fun_sum F (fun c _ => hg F b c))).aemeasurable)]
  refine lintegral_congr fun σ => ?_
  by_cases hf : (cluster σ 0).Finite
  · obtain ⟨K,hK⟩ := hf.exists_finset_coe
    dsimp only
    rw [tsum_eq_single K, ← hK, finLift_coe, Set.encard_coe_eq_coe_finsetCard]
    · simp [g, ← hK, div_eq_mul_inv, Finset.sum_mul]
    · intro F hF; simp [g, ← hK, Ne.symm hF]
  · have hn (F : Finset Site) : cluster σ 0 ≠ (F : Set Site) := fun h => hf (h.symm ▸ F.finite_toSet)
    simp [g, finLift, hf, hn]

private lemma clock_moment {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) {r s : ℝ}
    (hr : 0 < r) (hc : r * (chiReal L β * (chiReal L β-1)) < 1)
    (hs : 1 < s) (hsr : s < 1+r) (k : ℕ+) (p : Finset Site → ℕ → α) (g : α → ℝ≥0∞)
    (hg : ∀ F N, g (p F N) ≤ (1 + (F.card : ℝ≥0∞)) * ENNReal.ofReal s ^ N) :
    (∫⁻ a, g a ∂F18.seedClockSum L β fun F _ b c N =>
      ENNReal.ofReal (clockDeficit L β F 1 k b c) • Measure.dirac (p F N)) < ⊤ := by
  let C := volumeMoment L β 1 * volumeMoment L β k
  let w := fun (F : Finset Site) (N : ℕ) => (1 + (F.card : ℝ≥0∞)) * ENNReal.ofReal s ^ N
  have hC : C < ⊤ := ENNReal.mul_lt_top (volumeMoment_lt_top hβ _) (volumeMoment_lt_top hβ _)
  have hbase := ENNReal.mul_lt_top hC (bracket_finite hβ hr hc hs hsr)
  unfold F18.seedClockSum
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]
  refine lt_of_le_of_lt ?_ hbase
  rw [← total_test w (by intros; unfold w; finiteness)]
  simp only [← ENNReal.tsum_mul_left, Finset.mul_sum]
  refine tsum_le_tsum fun F => Finset.sum_le_sum fun E _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => tsum_le_tsum fun N => ?_
  rw [mul_left_comm C]
  exact mul_le_mul_right (mul_le_mul' (deficit_bound hL hβ F b c k) (hg F N)) _

private lemma integrable_powers (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {r s : ℝ} (hr : 0 < r) (hc : r * (chiReal L β * (chiReal L β-1)) < 1)
    (hs : 1 < s) (hsr : s < 1+r) :
    Integrable (fun N => s ^ N) (clockH L β) ∧
    Integrable (fun N => s ^ N) (clockMuZH L β) ∧
    Integrable (fun N => s ^ N) (clockK L β) := by
  have hs0 := zero_lt_one.trans hs
  have h0 (N : ℕ) : ENNReal.ofReal ‖s^N‖ = ENNReal.ofReal s ^ N := by
    rw [Real.norm_of_nonneg (pow_nonneg hs0.le _), ENNReal.ofReal_pow hs0.le]
  have hH : Integrable (fun p : Finset Site × ℕ => s ^ p.2) (clockSeedH L β) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simp only [h0]
    exact clock_moment hL hβ hr hc hs hsr 1 Prod.mk (fun p => ENNReal.ofReal s ^ p.2)
      fun F N => le_mul_of_one_le_left' le_self_add
  have hZ : Integrable (fun p : Finset Site × ℕ => s ^ p.2)
      ((clockSeedH L β).withDensity (fun p => p.1.card)) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simp only [h0]
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _) (measurable_of_countable _)]
    exact clock_moment hL hβ hr hc hs hsr 1 Prod.mk
      (fun p => (p.1.card : ℝ≥0∞) * ENNReal.ofReal s ^ p.2) fun F N => mul_le_mul_left le_add_self _
  refine ⟨((integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    measurable_snd.aemeasurable).mpr hH).smul_measure ENNReal.ofReal_ne_top,
    (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      measurable_snd.aemeasurable).mpr hZ, ?_⟩
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  simp only [h0]
  exact clock_moment hL hβ hr hc hs hsr 2 (fun _ N => N) (fun N => ENNReal.ofReal s ^ N)
    fun F N => le_mul_of_one_le_left' le_self_add

variable {𝕜 : Type} [RCLike 𝕜] {z : 𝕜} {s n : ℝ}

private lemma int_test {ν : Measure ℕ} (hg : Integrable (fun N => s ^ N) ν)
    (hz : ‖1 - z / (n : 𝕜)‖ < s) : Integrable (clockTest n z) ν := by
  refine hg.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun N => ?_)
  rw [clockTest, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hz.le _

private lemma deriv_bound {t : ℝ} (ht : 1 < t) (hs : t < s) (q : 𝕜)
    (hq : ‖q‖ < t) (N : ℕ) :
    ‖(N : 𝕜) * q ^ (N-1) * (-(1 / (n : 𝕜)))‖ ≤
      ((s/t-1)⁻¹ * ‖(1 / (n : 𝕜))‖) * s ^ N := by
  have ht0 := zero_lt_one.trans ht
  have hdiv : 1 < s/t := (one_lt_div ht0).mpr hs
  have hsub := sub_pos.mpr hdiv
  have hh : ‖q‖ ^ (N-1) ≤ t^N := (pow_le_pow_left₀ (norm_nonneg _) hq.le _).trans
    (pow_le_pow_right₀ ht.le (Nat.sub_le N 1))
  rw [norm_mul, norm_mul, norm_pow, RCLike.norm_natCast, norm_neg]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le_pow_div_sub
    hdiv N) hh (by positivity) (by positivity)) (norm_nonneg _)).trans_eq ?_
  rw [div_mul_eq_mul_div, ← mul_pow, div_mul_cancel₀ _ ht0.ne']
  ring

private lemma test_deriv {ν : Measure ℕ} (hs : 1 < s) (hg : Integrable (fun N => s ^ N) ν)
    (hz : ‖1 - z / (n : 𝕜)‖ < s) :
    let H : 𝕜 → 𝕜 := fun w => ∫ N, clockTest n w N ∂ν
    let g := fun N => -((scaledClock n N : ℝ) : 𝕜) * clockTest n z N
    DifferentiableAt 𝕜 H z ∧ Integrable g ν ∧
      (∫ N, g N ∂ν) = (1 - z / (n : 𝕜)) * deriv H z := by
  intro H g
  obtain ⟨t,ht,hts⟩ := exists_between (max_lt hs hz)
  let U := {w : 𝕜 | ‖1 - w / (n : 𝕜)‖ < t}
  have hu : U ∈ 𝓝 z := (isOpen_lt (by fun_prop : Continuous fun w : 𝕜 =>
    ‖1 - w / (n : 𝕜)‖) continuous_const).mem_nhds ((max_lt_iff.mp ht).2)
  let D := fun (w : 𝕜) (N : ℕ) => (N : 𝕜) * (1-w/(n : 𝕜)) ^ (N-1) * (-(1/(n : 𝕜)))
  have hd (N : ℕ) (w : 𝕜) : HasDerivAt (fun y => clockTest n y N) (D w N) w :=
    (((hasDerivAt_id' w).div_const (n : 𝕜)).const_sub 1).pow N
  obtain ⟨hD, hH⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := clockTest n) (F' := D) hu
    (Eventually.of_forall fun w => (measurable_of_countable _).aestronglyMeasurable)
    (int_test hg hz) (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun N w hw => deriv_bound (n := n) (max_lt_iff.mp ht).1 hts
      (1 - w / (n : 𝕜)) hw N)
    (hg.const_mul ((s/t-1)⁻¹ * ‖(1 / (n : 𝕜))‖)) (ae_of_all _ fun N w _ => hd N w)
  have he : g = fun N => (1 - z/(n : 𝕜)) * D z N := by
    funext N
    cases N with
    | zero => simp [g, D, scaledClock]
    | succ N =>
      simp only [g, D, scaledClock, clockTest, Nat.succ_sub_one, RCLike.ofReal_div,
        RCLike.ofReal_natCast, pow_succ]
      ring
  refine ⟨hH.differentiableAt, he.symm ▸ hD.const_mul _, ?_⟩
  rw [he, integral_const_mul]
  exact congrArg ((1-z/(n : 𝕜)) * ·) hH.deriv.symm

private lemma volume_term (hU : 0 < cycleUnitU L β 2) (hζ : 0 < zetaReal L β)
    (e : ℕ → 𝕜) (he : Integrable e (clockMuZH L β)) :
    let V := fun p : Finset Site × ℕ => (normalizedVolume L β p.1 : 𝕜) * e p.2
    let μ := ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockSeedH L β
    Integrable V μ ∧ (∫ p, V p ∂μ) =
      ∫ N, e N ∂(ENNReal.ofReal ((cycleUnitU L β 2 * zetaReal L β)⁻¹) • clockMuZH L β) := by
  intro V μ
  let d := fun p : Finset Site × ℕ => (p.1.card : ℝ≥0∞)
  have hd : Measurable d := measurable_of_countable _
  have htop : ∀ᵐ p ∂clockSeedH L β, d p < ⊤ := ae_of_all _ (by simp [d])
  have hi := (integrable_withDensity_iff_integrable_smul' hd htop).mp
    (he.comp_measurable measurable_snd)
  have hv : V = fun p => (zetaReal L β)⁻¹ • ((d p).toReal • e p.2) := by
    funext p
    simp only [V, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, d,
      ENat.toENNReal_coe, ENNReal.toReal_natCast, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_div, RCLike.ofReal_inv]
    ring
  rw [hv]
  refine ⟨(hi.smul (zetaReal L β)⁻¹).smul_measure ENNReal.ofReal_ne_top, ?_⟩
  unfold μ clockMuZH
  rw [integral_smul_measure, integral_smul_measure, integral_map measurable_snd.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd htop, integral_smul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hU.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_pos hU hζ).le), smul_smul, mul_inv]

end
end Auxiliary704

/-- The mixed test uses the jointly recorded seed and distance of clockSeedH. State the identity on
the real clock window and the filter disk, including the real endpoints. -/
theorem clock_joint_volume_and_clock_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ (𝕜 : Type) [RCLike 𝕜] (z : 𝕜),
      let n := clockScale L β
      ((∃ x ∈ Set.Icc (0 : ℝ) n, z = (x : 𝕜)) ∨ ‖z - 1 / 4‖ ≤ 1 / 8) →
      let f (p : Finset Site × ℕ) :=
        ((normalizedVolume L β p.1 - scaledClock n p.2 : ℝ) : 𝕜) * clockTest n z p.2
      let μ := ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockSeedH L β
      let H : 𝕜 → 𝕜 := clockHTransform L β
      let ez := clockTest n z
      0 < n ∧ 0 < cycleUnitU L β 2 ∧
      DifferentiableAt 𝕜 H z ∧
      Integrable f μ ∧ Integrable ez (clockH L β) ∧
      Integrable ez (clockK L β) ∧ Integrable ez (clockM L β) ∧
      (∫ p, f p ∂μ) =
        clockMTransform L β z - (∫ N, ez N ∂clockK L β) +
          (1 - z / (n : 𝕜)) * deriv H z := by
  intro 𝕜 _ z n hz f μ H ez
  have hn := Auxiliary710.clockScale_pos hL hβ₀ hβ
  have hU := Auxiliary710.cycleUnit_pos hL hβ₀ hβ
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  obtain ⟨r, hr, hzr, hc⟩ := Auxiliary704.room hL hβ₀ hβ hz
  obtain ⟨s, hs, hsr⟩ := exists_between (max_lt (by linarith : 1 < 1+r) hzr)
  obtain ⟨hs1, hzs⟩ := max_lt_iff.mp hs
  obtain ⟨hiH, hiZ, hiK⟩ := Auxiliary704.integrable_powers hL hβ hr hc hs1 hsr
  have hH : Integrable ez (clockH L β) := Auxiliary704.int_test hiH hzs
  have hZ : Integrable ez (clockMuZH L β) := Auxiliary704.int_test hiZ hzs
  have hK : Integrable ez (clockK L β) := Auxiliary704.int_test hiK hzs
  have hZn := hZ.smul_measure
    (c := ENNReal.ofReal ((cycleUnitU L β 2 * zetaReal L β)⁻¹)) ENNReal.ofReal_ne_top
  obtain ⟨hd, hi, he⟩ := Auxiliary704.test_deriv hs1 hiH hzs
  obtain ⟨hv, heV⟩ := Auxiliary704.volume_term hU hζ ez hZ
  let V := fun p : Finset Site × ℕ => (normalizedVolume L β p.1 : 𝕜) * ez p.2
  let g := fun N => -((scaledClock n N : ℝ) : 𝕜) * ez N
  have hm : μ.map Prod.snd = clockH L β :=
    Measure.map_smul _ measurable_snd.aemeasurable
  have hgm : Integrable g (μ.map Prod.snd) := hm.symm ▸ (show Integrable g (clockH L β) from hi)
  have hgc := hgm.comp_measurable measurable_snd
  have hge : (∫ p, g p.2 ∂μ) = (1 - z / (n : 𝕜)) * deriv H z := by
    rw [← integral_map measurable_snd.aemeasurable hgm.aestronglyMeasurable, hm]
    exact he
  have hf : f = fun p => V p + g p.2 := by
    funext p
    simp only [f, V, g, ez, RCLike.ofReal_sub]
    ring
  refine ⟨hn, hU, hd, hf.symm ▸ hv.add hgc, hH, hK, hZn.add_measure hK, ?_⟩
  rw [hf]
  let ν := ENNReal.ofReal ((cycleUnitU L β 2 * zetaReal L β)⁻¹) • clockMuZH L β
  calc
    _ = (∫ p, V p ∂μ) + ∫ p, g p.2 ∂μ := integral_add hv hgc
    _ = (∫ N, ez N ∂ν) + (1 - z / (n : 𝕜)) * deriv H z := congrArg₂ (· + ·) heV hge
    _ = _ := by
      have heM : clockMTransform L β z = (∫ N, ez N ∂ν) + ∫ N, ez N ∂clockK L β :=
        integral_add_measure hZn hK
      rw [heM, add_sub_cancel_right]

end Z6
