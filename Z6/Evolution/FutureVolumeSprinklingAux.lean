module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.TreeGraphBounds
import PercLib.Percolation.Bond.SubcriticalAnalyticity

/-! # Future volume sprinkling auxiliary estimates -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary53

private abbrev Site := Fin 6 → ℤ

private theorem chiReal_eq_cluster_integral {L : ℕ} {b : ℝ}
    (hb : ENNReal.ofReal b < criticalIntensity L) :
    chiReal L b = ∫ ω,
      ((PercLib.Percolation.Bond.cluster ω (0 : Site)).ncard : ℝ)
        ∂PercLib.Percolation.Bond.law
          (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) := by
  rw [chiReal, Bridge.susceptibility_eq_chi]
  exact (PercLib.Percolation.Bond.integral_ncard_cluster_eq_toReal_chi _ _
    (by simpa only [← Bridge.susceptibility_eq_chi] using (susceptibility_lt_top hb).ne)).symm

private theorem analyticOnNhd_chiReal (L : ℕ) :
    AnalyticOnNhd ℝ (chiReal L)
      {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  let U : Set ℝ := {b | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L}
  have hU : IsOpen U := isOpen_Ioi.inter
    (isOpen_lt ENNReal.continuous_ofReal continuous_const)
  have hAnalytic : AnalyticOnNhd ℝ
      (fun b : ℝ => ∫ ω,
        ((PercLib.Percolation.Bond.cluster ω (0 : Site)).ncard : ℝ)
          ∂PercLib.Percolation.Bond.law
            (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal)) U := by
    have heq : U = {b : ℝ | 0 < b ∧
        (b.toNNReal : ℝ≥0∞) < PercLib.Percolation.Bond.rootCriticalIntensity
          (Bridge.boxKernel L) 0} := by
      ext b
      simp only [U, Set.mem_ofPred_eq, ← Bridge.criticalIntensity_eq_rootCriticalIntensity]
      rfl
    rw [heq]
    simpa only [pow_one] using
      (PercLib.Percolation.Bond.analyticOnNhd_integral_clusterCard_pow_of_transitive
        (Bridge.boxKernel L) (Bridge.boxKernel_transitive L)
        (Bridge.boxKernel_summable L) (0 : Site) 1)
  exact hAnalytic.congr hU (fun b hb => (chiReal_eq_cluster_integral hb.2).symm)

private theorem differentiableAt_flowG {L : ℕ} {b : ℝ}
    (hb0 : 0 < b) (hb : ENNReal.ofReal b < criticalIntensity L) :
    DifferentiableAt ℝ (flowG L) b := by
  let U : Set ℝ := {z | 0 < z ∧ ENNReal.ofReal z < criticalIntensity L}
  have hU : U ∈ 𝓝 b :=
    (isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)).mem_nhds
      ⟨hb0, hb⟩
  have hχ := (analyticOnNhd_chiReal L b ⟨hb0, hb⟩).differentiableAt
  have hχ' := ((analyticOnNhd_chiReal L).deriv b ⟨hb0, hb⟩).differentiableAt
  have hfun : (fun z => flowG L z) =ᶠ[𝓝 b]
      (fun z => deriv (chiReal L) z / chiReal L z ^ 2) := by
    filter_upwards [hU] with z hz
    exact flowG_eq_deriv L hz.1
  exact ((hχ'.div (hχ.pow 2) (pow_ne_zero 2 (chiReal_pos hb).ne'))).congr_of_eventuallyEq
    hfun

private theorem deriv_inv_Gchi {L : ℕ} {b : ℝ}
    (hb0 : 0 < b) (hb : ENNReal.ofReal b < criticalIntensity L)
    (hG : 0 < flowG L b) :
    deriv (fun z => (flowG L z * chiReal L z)⁻¹) b = -gRate L b - 1 := by
  have hχ : 0 < chiReal L b := chiReal_pos hb
  have hχdiff := (analyticOnNhd_chiReal L b ⟨hb0, hb⟩).differentiableAt
  have hGdiff := differentiableAt_flowG hb0 hb
  have hχderiv : deriv (chiReal L) b = flowG L b * chiReal L b ^ 2 := by
    exact ((eq_div_iff (pow_ne_zero 2 hχ.ne')).mp (flowG_eq_deriv L hb0)).symm
  have hlog : deriv (fun z => Real.log (flowG L z)) b =
      deriv (flowG L) b / flowG L b :=
    (hGdiff.hasDerivAt.log hG.ne').deriv
  have hg : gRate L b = deriv (fun z => Real.log (flowG L z)) b /
      (flowG L b * chiReal L b) := by
    rw [gRate, timeDeriv_eq _ hb0.le hb,
      derivWithin_of_mem_nhds (Ici_mem_nhds hb0)]
  rw [hlog] at hg
  have hGderiv : deriv (flowG L) b =
      gRate L b * flowG L b ^ 2 * chiReal L b := by
    have hG0 : flowG L b ≠ 0 := hG.ne'
    have hχ0 : chiReal L b ≠ 0 := hχ.ne'
    field_simp [hG0, hχ0] at hg ⊢
    nlinarith [hg]
  have hprod : HasDerivAt (fun z => flowG L z * chiReal L z)
      (deriv (flowG L) b * chiReal L b + flowG L b * deriv (chiReal L) b) b :=
    hGdiff.hasDerivAt.mul hχdiff.hasDerivAt
  have hF := (hprod.inv (mul_ne_zero hG.ne' hχ.ne')).deriv
  rw [hGderiv, hχderiv] at hF
  convert hF using 1
  field_simp [hG.ne', hχ.ne']
  ring

private theorem increment_bound_pos {L : ℕ} {κ : ℝ} (_hκ : κ < 1)
    {βs βt : ℝ≥0} (hs0 : 0 < βs) (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    (hGpos : ∀ b : ℝ≥0, βs ≤ b → b ≤ βt → 0 < flowG L b)
    (hrate : ∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) :
    (((βt : ℝ) - βs) * (1 - κ)) ≤
      (flowG L βs * chiReal L βs)⁻¹ := by
  let F : ℝ → ℝ := fun b => (flowG L b * chiReal L b)⁻¹
  let H : ℝ → ℝ := fun b => F b + (1 - κ) * b
  have hpoint (b : ℝ) (hb : b ∈ Set.Icc (βs : ℝ) βt) :
      0 < b ∧ ENNReal.ofReal b < criticalIntensity L ∧
      0 < flowG L b ∧ |gRate L b| ≤ κ := by
    have hb0 : 0 < b := lt_of_lt_of_le (NNReal.coe_pos.mpr hs0) hb.1
    have hbc : ENNReal.ofReal b < criticalIntensity L :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hb.2) (by simpa using hβt)
    have hbs : βs ≤ b.toNNReal := by
      apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal b hb0.le] using hb.1
    have hbt : b.toNNReal ≤ βt := by
      apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal b hb0.le] using hb.2
    simpa only [Real.coe_toNNReal b hb0.le] using
      (show 0 < b ∧ ENNReal.ofReal b < criticalIntensity L ∧
        0 < flowG L b.toNNReal ∧ |gRate L b.toNNReal| ≤ κ from
        ⟨hb0, hbc, hGpos _ hbs hbt, hrate _ hbs hbt⟩)
  have hHdiff (b : ℝ) (hb : b ∈ Set.Icc (βs : ℝ) βt) :
      DifferentiableAt ℝ H b := by
    obtain ⟨hb0, hbc, hG, -⟩ := hpoint b hb
    have hχ : 0 < chiReal L b := chiReal_pos hbc
    have hf : DifferentiableAt ℝ F b :=
      ((differentiableAt_flowG hb0 hbc).mul
        ((analyticOnNhd_chiReal L b ⟨hb0, hbc⟩).differentiableAt)).inv
          (mul_ne_zero hG.ne' hχ.ne')
    exact hf.add (differentiableAt_id.const_mul _)
  have hHderiv (b : ℝ) (hb : b ∈ Set.Icc (βs : ℝ) βt) : deriv H b ≤ 0 := by
    obtain ⟨hb0, hbc, hG, hgr⟩ := hpoint b hb
    have hχ : 0 < chiReal L b := chiReal_pos hbc
    have hf : DifferentiableAt ℝ F b :=
      ((differentiableAt_flowG hb0 hbc).mul
        ((analyticOnNhd_chiReal L b ⟨hb0, hbc⟩).differentiableAt)).inv
          (mul_ne_zero hG.ne' hχ.ne')
    have hderiv : deriv H b = -gRate L b - κ := by
      have h := (hf.hasDerivAt.add ((hasDerivAt_id b).const_mul (1 - κ))).deriv
      change deriv H b = _ at h
      rw [deriv_inv_Gchi hb0 hbc hG] at h
      linarith
    rw [hderiv]
    exact sub_nonpos.mpr (neg_le.mp (abs_le.mp hgr).1)
  have hanti : AntitoneOn H (Set.Icc (βs : ℝ) βt) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun b hb => (hHdiff b hb).continuousAt.continuousWithinAt)
      (fun b hb => (hHdiff b (interior_subset hb)).differentiableWithinAt)
      (fun b hb => hHderiv b (interior_subset hb))
  have hstReal : (βs : ℝ) ≤ βt := NNReal.coe_le_coe.mpr hst
  have hH := hanti (Set.left_mem_Icc.mpr hstReal)
    (Set.right_mem_Icc.mpr hstReal) hstReal
  have hFt : 0 ≤ F βt := by
    have hG := hGpos βt hst le_rfl
    have hχ := chiReal_pos (by simpa using hβt : ENNReal.ofReal (βt : ℝ) < criticalIntensity L)
    exact inv_nonneg.mpr (mul_pos hG hχ).le
  dsimp [H, F] at hH hFt ⊢
  nlinarith

theorem scalar_bound_pos {L : ℕ} {κ : ℝ} (hκ : κ < 1)
    {βs βt : ℝ≥0} (hs0 : 0 < βs) (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    (hGpos : ∀ b : ℝ≥0, βs ≤ b → b ≤ βt → 0 < flowG L b)
    (hGs1 : flowG L βs ≤ 1)
    (hrate : ∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) :
    chiReal L βs / chiReal L βt +
        chiReal L βs * ((βt : ℝ) - βs) ≤
      (1 + 1 / (1 - κ)) / flowG L βs := by
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) hβt
  have hχs : 0 < chiReal L βs := chiReal_pos (by simpa using hβs)
  have hχt : 0 < chiReal L βt := chiReal_pos (by simpa using hβt)
  have hGs : 0 < flowG L βs := hGpos βs le_rfl hst
  have hκpos : 0 < 1 - κ := sub_pos.mpr hκ
  have hχmono : chiReal L βs ≤ chiReal L βt := by
    rw [chiReal_coe, chiReal_coe]
    exact ENNReal.toReal_mono (susceptibility_lt_top hβt).ne
      (susceptibility_mono L hst)
  have hratio : chiReal L βs / chiReal L βt ≤ 1 / flowG L βs := by
    calc
      _ ≤ 1 := (div_le_one hχt).2 hχmono
      _ ≤ 1 / flowG L βs := (le_div_iff₀ hGs).2 (by simpa using hGs1)
  have hinc := increment_bound_pos hκ hs0 hst hβt hGpos hrate
  have hinc' : ((βt : ℝ) - βs) * (1 - κ) *
      (flowG L βs * chiReal L βs) ≤ 1 :=
    (le_div_iff₀ (mul_pos hGs hχs)).mp (by simpa only [one_div] using hinc)
  have hdelta : chiReal L βs * ((βt : ℝ) - βs) ≤
      (1 / (1 - κ)) / flowG L βs := by
    apply (le_div_iff₀ hGs).2
    apply (le_div_iff₀ hκpos).2
    nlinarith [hinc']
  calc
    _ ≤ 1 / flowG L βs + (1 / (1 - κ)) / flowG L βs :=
      add_le_add hratio hdelta
    _ = _ := by ring

private theorem increment_bound_zero {L : ℕ} {κ : ℝ} (hκ : κ < 1)
    {βt : ℝ≥0} (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    (hGpos : ∀ b : ℝ≥0, b ≤ βt → 0 < flowG L b)
    (hrate : ∀ b : ℝ≥0, b ≤ βt → |gRate L b| ≤ κ) :
    (βt : ℝ) * (1 - κ) ≤ (flowG L (0 : ℝ) * chiReal L (0 : ℝ))⁻¹ := by
  by_cases ht0 : βt = 0
  · subst βt
    simp only [NNReal.coe_zero, zero_mul]
    exact inv_nonneg.mpr (mul_nonneg (hGpos 0 le_rfl).le
      (chiReal_pos (by simpa using hβt)).le)
  have htpos : 0 < βt := lt_of_le_of_ne bot_le (Ne.symm ht0)
  have hχ0 : 0 < chiReal L 0 := chiReal_pos (by
    have : (0 : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt bot_le hβt
    simpa using this)
  have hG0 : 0 < flowG L (0 : ℝ) := hGpos 0 bot_le
  let d : ℝ := derivWithin (chiReal L) (Ici 0) 0
  have hd : d = flowG L (0 : ℝ) * chiReal L 0 ^ 2 := by
    rw [flowG] at hG0
    dsimp [d, flowG]
    field_simp [hχ0.ne']
  have hdpos : 0 < d := by rw [hd]; positivity
  have hχdiff0 : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) 0 :=
    differentiableWithinAt_of_derivWithin_ne_zero hdpos.ne'
  have hχhas0 : HasDerivWithinAt (chiReal L) d (Ici 0) 0 :=
    hχdiff0.hasDerivWithinAt
  have hχcont : ContinuousOn (chiReal L) (Icc (0 : ℝ) βt) := by
    intro b hb
    by_cases hbzero : b = 0
    · subst b
      exact hχdiff0.continuousWithinAt.mono (fun x hx => hx.1)
    · have hbpos : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hbzero)
      have hbcrit : ENNReal.ofReal b < criticalIntensity L :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hb.2) (by simpa using hβt)
      exact ((analyticOnNhd_chiReal L b ⟨hbpos, hbcrit⟩).continuousAt).continuousWithinAt
  have hχdiff (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) βt) :
      DifferentiableAt ℝ (chiReal L) b := by
    have hbcrit : ENNReal.ofReal b < criticalIntensity L :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hb.2.le) (by simpa using hβt)
    exact (analyticOnNhd_chiReal L b ⟨hb.1, hbcrit⟩).differentiableAt
  let ε : ℕ → ℝ := fun n => (βt : ℝ) / ((n : ℝ) + 1)
  have hεpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεle (n : ℕ) : ε n ≤ βt := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (0 : ℝ) ≤ βt := NNReal.coe_nonneg βt
    nlinarith
  have hεtend : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (βt : ℝ)
  have hex (n : ℕ) : ∃ c ∈ Ioo (0 : ℝ) (ε n),
      deriv (chiReal L) c = (chiReal L (ε n) - chiReal L 0) / (ε n - 0) := by
    apply exists_deriv_eq_slope (f := chiReal L) (hεpos n)
    · exact hχcont.mono (Icc_subset_Icc_right (hεle n))
    · intro b hb
      exact (hχdiff b ⟨hb.1, hb.2.trans_le (hεle n)⟩).differentiableWithinAt
  choose c hc hcderiv using hex
  have hctend : Tendsto c atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεtend
      (fun n => (hc n).1.le) (fun n => (hc n).2.le)
  have hcpos (n : ℕ) : 0 < c n := (hc n).1
  have hcle (n : ℕ) : c n ≤ βt := (hc n).2.le.trans (hεle n)
  have hctendWithin : Tendsto c atTop (𝓝[≥] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hctend, Filter.Eventually.of_forall fun n => (hcpos n).le⟩
  have hεtendWithin : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hεtend, Filter.Eventually.of_forall hεpos⟩
  have hχctend : Tendsto (fun n => chiReal L (c n)) atTop (𝓝 (chiReal L 0)) :=
    hχdiff0.continuousWithinAt.tendsto.comp hctendWithin
  have hset : (Ici (0 : ℝ) \ {0}) = Ioi 0 := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩
  have hslope : Tendsto (fun n => (chiReal L (ε n) - chiReal L 0) / ε n)
      atTop (𝓝 d) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.mp hχhas0)
    rw [hset] at h
    convert h.comp hεtendWithin using 1
    funext n
    simp [slope_def_field, div_eq_mul_inv, mul_comm]
  have hderivtend : Tendsto (fun n => deriv (chiReal L) (c n)) atTop (𝓝 d) := by
    convert hslope using 1
    funext n
    rw [hcderiv n, sub_zero]
  have hFtend : Tendsto (fun n => (flowG L (c n) * chiReal L (c n))⁻¹)
      atTop (𝓝 ((flowG L (0 : ℝ) * chiReal L (0 : ℝ))⁻¹)) := by
    have hratio := hχctend.div hderivtend hdpos.ne'
    have hEq (n : ℕ) : (flowG L (c n) * chiReal L (c n))⁻¹ =
        chiReal L (c n) / deriv (chiReal L) (c n) := by
      have hbc : ENNReal.ofReal (c n) < criticalIntensity L :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hcle n)) (by simpa using hβt)
      have hχc := chiReal_pos hbc
      have hgc : 0 < flowG L (c n) := by
        have : c n = ((c n).toNNReal : ℝ) := (Real.coe_toNNReal _ (hcpos n).le).symm
        rw [this]
        exact hGpos _ (by
          apply NNReal.coe_le_coe.mp
          simpa only [Real.coe_toNNReal _ (hcpos n).le] using hcle n)
      have hderiv : deriv (chiReal L) (c n) = flowG L (c n) * chiReal L (c n) ^ 2 := by
        exact ((eq_div_iff (pow_ne_zero 2 hχc.ne')).mp
          (flowG_eq_deriv L (hcpos n))).symm
      rw [hderiv]
      field_simp [hgc.ne', hχc.ne']
    have hEq0 : chiReal L 0 / d = (flowG L (0 : ℝ) * chiReal L 0)⁻¹ := by
      rw [hd]
      field_simp [hG0.ne', hχ0.ne']
    rw [hEq0] at hratio
    exact hratio.congr' (Filter.Eventually.of_forall fun n => (hEq n).symm)
  have hleft : Tendsto (fun n => ((βt : ℝ) - c n) * (1 - κ)) atTop
      (𝓝 ((βt : ℝ) * (1 - κ))) := by
    convert (tendsto_const_nhds.sub hctend).mul_const (1 - κ) using 1
    ring
  have hle (n : ℕ) : ((βt : ℝ) - c n) * (1 - κ) ≤
      (flowG L (c n) * chiReal L (c n))⁻¹ := by
    have hcn : 0 < (c n).toNNReal := Real.toNNReal_pos.mpr (hcpos n)
    have hct : (c n).toNNReal ≤ βt := by
      apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal _ (hcpos n).le] using hcle n
    have h := increment_bound_pos hκ hcn hct hβt
      (fun b _ hbt => hGpos b hbt)
      (fun b _ hbt => hrate b hbt)
    simpa only [Real.coe_toNNReal _ (hcpos n).le] using h
  exact le_of_tendsto_of_tendsto hleft hFtend (Filter.Eventually.of_forall hle)

theorem scalar_bound_zero {L : ℕ} {κ : ℝ} (hκ : κ < 1)
    {βt : ℝ≥0} (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    (hGpos : ∀ b : ℝ≥0, b ≤ βt → 0 < flowG L b)
    (hG1 : flowG L (0 : ℝ) ≤ 1)
    (hrate : ∀ b : ℝ≥0, b ≤ βt → |gRate L b| ≤ κ) :
    chiReal L (0 : ℝ) / chiReal L βt +
        chiReal L (0 : ℝ) * (βt : ℝ) ≤
      (1 + 1 / (1 - κ)) / flowG L (0 : ℝ) := by
  have hχ0 : 0 < chiReal L (0 : ℝ) := chiReal_pos (by
    have : (0 : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt bot_le hβt
    simpa using this)
  have hχt : 0 < chiReal L βt := chiReal_pos (by simpa using hβt)
  have hG0 : 0 < flowG L (0 : ℝ) := hGpos 0 bot_le
  have hκpos : 0 < 1 - κ := sub_pos.mpr hκ
  have hχmono : chiReal L (0 : ℝ) ≤ chiReal L βt := by
    rw [← NNReal.coe_zero, chiReal_coe, chiReal_coe]
    exact ENNReal.toReal_mono (susceptibility_lt_top hβt).ne
      (susceptibility_mono L bot_le)
  have hratio : chiReal L (0 : ℝ) / chiReal L βt ≤
      1 / flowG L (0 : ℝ) := by
    calc
      _ ≤ 1 := (div_le_one hχt).2 hχmono
      _ ≤ 1 / flowG L (0 : ℝ) := (le_div_iff₀ hG0).2 (by simpa using hG1)
  have hinc := increment_bound_zero hκ hβt hGpos hrate
  have hinc' : (βt : ℝ) * (1 - κ) *
      (flowG L (0 : ℝ) * chiReal L (0 : ℝ)) ≤ 1 :=
    (le_div_iff₀ (mul_pos hG0 hχ0)).mp (by simpa only [one_div] using hinc)
  have hdelta : chiReal L (0 : ℝ) * (βt : ℝ) ≤
      (1 / (1 - κ)) / flowG L (0 : ℝ) := by
    apply (le_div_iff₀ hG0).2
    apply (le_div_iff₀ hκpos).2
    nlinarith [hinc']
  calc
    _ ≤ 1 / flowG L (0 : ℝ) + (1 / (1 - κ)) / flowG L (0 : ℝ) :=
      add_le_add hratio hdelta
    _ = _ := by ring

end Auxiliary53
end Z6

end
