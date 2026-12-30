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
import Z6.Common.FlowRatesContinuous
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.ThreePositiveLogTimeAmplitudes

/-!
# Convergence of the scalar D clock integral

amp:scalar-integrals
The absolute H mass of each coupling-halving block gives a summable contribution to the D bound,
uniformly over the terminal time within the block. The halving blocks use the stated order and the
entry time bound.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

private theorem clockDBlockAlternateV2_time_le {L : ℕ} (hL : 1 ≤ L) {x y : ℝ≥0}
    (hxy : x ≤ y) (hy : (y : ℝ≥0∞) < criticalIntensity L) :
    flowTime L x ≤ flowTime L y :=
  Auxiliary774.flowTime_le_of_le hL x.2 (NNReal.coe_le_coe.2 hxy)
    (by rwa [ENNReal.ofReal_coe_nnreal])

private theorem clockDBlockAlternateV2_intensity_le {L : ℕ} (hL : 1 ≤ L) {x y : ℝ≥0}
    (hx : (x : ℝ≥0∞) < criticalIntensity L) (hxy : flowTime L x ≤ flowTime L y) :
    x ≤ y :=
  NNReal.coe_le_coe.1 (Auxiliary774.le_of_flowTime_le hL
    (by rwa [ENNReal.ofReal_coe_nnreal]) y.2 hxy)

private theorem clockDBlockAlternateV2_cofinal {L : ℕ} (hL : 1 ≤ L) {β₀ : ℝ≥0}
    (hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L) (t : ℝ) :
    ∃ x : ℝ≥0, β₀ ≤ x ∧ (x : ℝ≥0∞) < criticalIntensity L ∧ t ≤ flowTime L x := by
  let βc := (criticalIntensity L).toNNReal
  have hc : criticalIntensity L = (βc : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal (criticalIntensity_lt_top L hL).ne).symm
  have hlt : β₀ < βc := ENNReal.coe_lt_coe.1 (hc ▸ hβ₀)
  let : (𝓝[<] βc).NeBot := nhdsLT_neBot_of_exists_lt ⟨β₀, hlt⟩
  have ht := (Auxiliary742.tendsto_flowTime hL hc).eventually_ge_atTop t
  have hmem : ∀ᶠ y : ℝ≥0 in 𝓝[<] βc, y ∈ Iio βc := self_mem_nhdsWithin
  obtain ⟨y, hy, hyt⟩ := (hmem.and ht).exists
  have hsub : ((max β₀ y : ℝ≥0) : ℝ≥0∞) < criticalIntensity L :=
    hc.symm ▸ ENNReal.coe_lt_coe.2 (max_lt hlt hy)
  exact ⟨max β₀ y, le_max_left _ _, hsub,
    hyt.trans (clockDBlockAlternateV2_time_le hL (le_max_right _ _) hsub)⟩

private theorem clockDBlockAlternateV2_halving {L : ℕ} (hL : 1 ≤ L) {β₀ : ℝ≥0}
    (hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L) (hβpos : 0 < (β₀ : ℝ))
    (hwindow : ∀ x : ℝ, (β₀ : ℝ) ≤ x → ENNReal.ofReal x < criticalIntensity L →
      0 < flowLambda L x ∧ 10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x) :
    let I : Set ℝ≥0 := {x | β₀ ≤ x ∧ (x : ℝ≥0∞) < criticalIntensity L}
    StrictAntiOn (fun x : ℝ≥0 => flowLambda L x) I ∧
    ∃ b : ℕ → ℝ≥0, b 0 = β₀ ∧ StrictMono b ∧ (∀ j, b j ∈ I) ∧
      (∀ j, flowLambda L (b j) = (2 : ℝ) ^ (- (j : ℝ)) * flowLambda L β₀) ∧
      Tendsto (fun j => flowTime L (b j)) atTop atTop := by
  let I : Set ℝ≥0 := {x | β₀ ≤ x ∧ (x : ℝ≥0∞) < criticalIntensity L}
  have window {x : ℝ≥0} (hx : x ∈ I) :
      StrictAntiOn (flowLambda L) (Icc (β₀ : ℝ) (x : ℝ)) ∧
      ∀ y ∈ Icc (β₀ : ℝ) (x : ℝ),
        1 / flowLambda L β₀ + 10 * (flowTime L y - flowTime L β₀) ≤ 1 / flowLambda L y := by
    have hxc : ENNReal.ofReal (x : ℝ) < criticalIntensity L := by
      rw [ENNReal.ofReal_coe_nnreal]
      exact hx.2
    have hp (y : ℝ) (hy : y ∈ Icc (β₀ : ℝ) (x : ℝ)) :=
      hwindow y hy.1 ((ENNReal.ofReal_le_ofReal hy.2).trans_lt hxc)
    exact Auxiliary774.lam_window hL β₀.2 (NNReal.coe_le_coe.2 hx.1) hxc
      (fun y hy => (hp y hy).1) (fun y hy => (hp y hy).2)
  have hanti : StrictAntiOn (fun x : ℝ≥0 => flowLambda L x) I := by
    intro x hx y hy hxy
    exact (window hy).1 ⟨NNReal.coe_le_coe.2 hx.1, NNReal.coe_le_coe.2 hxy.le⟩
      ⟨NNReal.coe_le_coe.2 hy.1, le_rfl⟩ (NNReal.coe_lt_coe.2 hxy)
  let lam₀ := flowLambda L β₀
  have hlam₀ : 0 < lam₀ := flowLambda_pos hL hβpos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hreach (v : ℝ) (hv : 0 < v) (hv₀ : v ≤ lam₀) :
      ∃ x ∈ I, flowLambda L x = v := by
    obtain ⟨y, hy₀, hyc, hyt⟩ := clockDBlockAlternateV2_cofinal hL hβ₀ (flowTime L β₀ + 1 / v)
    have hy : y ∈ I := ⟨hy₀, hyc⟩
    have hyc' : ENNReal.ofReal (y : ℝ) < criticalIntensity L := by
      rwa [ENNReal.ofReal_coe_nnreal]
    have hypos := (hwindow y (NNReal.coe_le_coe.2 hy₀) hyc').1
    have hrec := (window hy).2 y ⟨NNReal.coe_le_coe.2 hy₀, le_rfl⟩
    have hinv : 1 / v ≤ 1 / flowLambda L y := by
      have hv' : 0 < 1 / v := by positivity
      have h₀' : 0 < 1 / flowLambda L β₀ := by positivity
      linarith
    have hyv : flowLambda L y ≤ v := (one_div_le_one_div hv hypos).1 hinv
    have hcont : ContinuousOn (flowLambda L) (Icc (β₀ : ℝ) (y : ℝ)) :=
      (Common.ParametricScore.flowLambda_continuousOn hL).mono (fun z hz =>
        ⟨hβpos.trans_le hz.1, (ENNReal.ofReal_le_ofReal hz.2).trans_lt hyc'⟩)
    obtain ⟨z, hz, hzv⟩ := intermediate_value_Icc' (NNReal.coe_le_coe.2 hy₀) hcont ⟨hyv, hv₀⟩
    have hz0 : 0 ≤ z := β₀.2.trans hz.1
    refine ⟨z.toNNReal, ⟨(Real.le_toNNReal_iff_coe_le hz0).2 hz.1, ?_⟩, ?_⟩
    · exact ((ENNReal.ofReal_le_ofReal hz.2).trans_lt hyc')
    · rwa [Real.coe_toNNReal _ hz0]
  let level (j : ℕ) := (2 : ℝ) ^ (- (j : ℝ)) * lam₀
  have hlevel : StrictAnti level := by
    intro i j hij
    apply mul_lt_mul_of_pos_right _ hlam₀
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    exact neg_lt_neg (Nat.cast_lt.2 hij)
  have hzero : level 0 = lam₀ := by simp [level]
  have hex (j : ℕ) : ∃ x ∈ I, flowLambda L x = level j :=
    hreach _ (by dsimp [level]; positivity) (hzero ▸ hlevel.antitone (Nat.zero_le j))
  choose b hb hLam using hex
  have hb₀ : b 0 = β₀ :=
    hanti.injOn (hb 0) (show β₀ ∈ I from ⟨le_rfl, hβ₀⟩) ((hLam 0).trans hzero)
  have hbmono : StrictMono b := by
    intro i j hij
    by_contra! hji
    exact (not_le_of_gt (hlevel hij))
      (by simpa only [hLam] using hanti.antitoneOn (hb j) (hb i) hji)
  have hLamlim : Tendsto level atTop (𝓝 0) := by
    have hgeom := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const lam₀
    simpa only [level, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      inv_pow, zero_mul] using hgeom
  refine ⟨hanti, b, hb₀, hbmono, hb, hLam, ?_⟩
  refine tendsto_atTop.2 fun t => ?_
  obtain ⟨y, hy₀, hyc, hyt⟩ := clockDBlockAlternateV2_cofinal hL hβ₀ t
  have hypos := (hwindow y (NNReal.coe_le_coe.2 hy₀)
    (by rwa [ENNReal.ofReal_coe_nnreal])).1
  filter_upwards [hLamlim.eventually_lt_const hypos] with j hj
  have hyj : y ≤ b j := by
    by_contra! h
    exact (not_lt_of_ge (hanti.antitoneOn (hb j) (show y ∈ I from ⟨hy₀, hyc⟩) h.le))
      ((hLam j).trans_lt hj)
  exact hyt.trans (clockDBlockAlternateV2_time_le hL hyj (hb j).2)

private theorem clockDBlockAlternateV2_integral_eq {L : ℕ} (hL : 1 ≤ L) (f : ℝ≥0 → ℝ) {x y : ℝ≥0}
    (hxy : x ≤ y) (hy : (y : ℝ≥0∞) < criticalIntensity L) :
    F18.weightedTimeIntegral L (flowTime L x) (flowTime L y) f =
      ∫ v in (x : ℝ)..(y : ℝ), flowLambda L v * (flowG L v * chiReal L v) * f v.toNNReal := by
  refine (Auxiliary774.wti_eq_integral hL f (a := (x : ℝ)) (b := (y : ℝ)) x.2 (NNReal.coe_le_coe.2 hxy)
    (by rwa [ENNReal.ofReal_coe_nnreal])).trans ?_
  exact intervalIntegral.integral_congr fun v _ => mul_right_comm _ _ _

private theorem clockDBlockAlternateV2_sum_abs_mass {f : ℝ → ℝ} {I : Set ℝ} {b : ℕ → ℝ}
    (hb : StrictMono b) (hf : IntegrableOn f I)
    (hsub : ∀ j, Ioc (b j) (b (j + 1)) ⊆ I) :
    Summable (fun j => ∫ x in b j..b (j + 1), f x) := by
  have hd : Pairwise (fun i j => Disjoint (Ioc (b i) (b (i + 1))) (Ioc (b j) (b (j + 1)))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.Ioc_disjoint_Ioc_of_le (hb.monotone (Nat.succ_le_of_lt h))
    · exact (Set.Ioc_disjoint_Ioc_of_le (hb.monotone (Nat.succ_le_of_lt h))).symm
  have hs := (hasSum_integral_iUnion (fun j : ℕ => measurableSet_Ioc) hd
    (hf.mono_set (iUnion_subset hsub))).summable
  convert hs using 1
  funext j
  exact intervalIntegral.integral_of_le (hb.monotone (Nat.le_succ j))

private theorem clockDBlockAlternateV2_finish {s : ℕ → ℝ} (hs : Monotone s) (hsTop : Tendsto s atTop atTop)
    (D : ℝ → ℝ → ℝ) (u : ℕ → ℝ) (hu : Summable u)
    (hadd : ∀ j t, t ∈ Icc (s j) (s (j + 1)) →
      D (s 0) t = D (s 0) (s j) + D (s j) t)
    (hbound : ∀ j t, t ∈ Icc (s j) (s (j + 1)) → |D (s j) t| ≤ u j) :
    Summable (fun j => |D (s j) (s (j + 1))|) ∧
    (∀ j, BddAbove ((fun t => |D (s j) t|) '' Icc (s j) (s (j + 1)))) ∧
    Tendsto (fun j => sSup ((fun t => |D (s j) t|) '' Icc (s j) (s (j + 1)))) atTop (𝓝 0) ∧
    ∃ J : ℝ, Tendsto (D (s 0)) atTop (𝓝 J) := by
  let d (j : ℕ) := D (s j) (s (j + 1))
  have hsum : Summable (fun j => |d j|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j =>
      hbound j _ ⟨hs (Nat.le_succ j), le_rfl⟩) hu
  let S j := (fun t => |D (s j) t|) '' Icc (s j) (s (j + 1))
  have hbdd (j : ℕ) : BddAbove (S j) := ⟨u j, by rintro _ ⟨t, ht, rfl⟩; exact hbound j t ht⟩
  have hmem (j : ℕ) : |d j| ∈ S j := ⟨_, ⟨hs (Nat.le_succ j), le_rfl⟩, rfl⟩
  have hz : Tendsto u atTop (𝓝 0) := hu.tendsto_atTop_zero
  refine ⟨hsum, hbdd, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun j => (abs_nonneg _).trans (le_csSup (hbdd j) (hmem j)))
      (fun j => csSup_le ⟨_, hmem j⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hbound j t ht))
  · have hds : Summable d := summable_norm_iff.1 (by simpa only [Real.norm_eq_abs] using hsum)
    let J := D (s 0) (s 0) + ∑' j, d j
    have hseq (n : ℕ) : D (s 0) (s n) = D (s 0) (s 0) + ∑ j ∈ Finset.range n, d j := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [hadd n _ ⟨hs (Nat.le_succ n), le_rfl⟩, ih, Finset.sum_range_succ, ← add_assoc]
    have he : Tendsto (fun n => D (s 0) (s n)) atTop (𝓝 J) := by
      rw [show (fun n => D (s 0) (s n)) = _ from funext hseq]
      exact tendsto_const_nhds.add hds.hasSum.tendsto_sum_nat
    refine ⟨J, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    have heε := (Metric.tendsto_atTop.1 he) (ε / 2) (by positivity)
    have hzε := Filter.eventually_atTop.1 (hz.eventually_lt_const (show 0 < ε / 2 by positivity))
    obtain ⟨N, hN⟩ := heε
    obtain ⟨M, hM⟩ := hzε
    refine ⟨s (max N M), fun t ht => ?_⟩
    obtain ⟨j, hj, hjt, htj⟩ := hsTop.exists_le_lt_succ ht
    specialize hN j ((le_max_left N M).trans hj)
    specialize hM j ((le_max_right N M).trans hj)
    rw [Real.dist_eq] at hN ⊢
    rw [hadd j t ⟨hjt, htj.le⟩, add_sub_right_comm]
    exact (abs_add_le _ _).trans_lt (add_lt_add hN ((hbound j t ⟨hjt, htj.le⟩).trans_lt hM)
      |>.trans_eq (add_halves ε))
private theorem clockDBlockAlternateV2_fixedRank_mono {Cboundary : ℝ} {R R' : ℕ} (hle : R ≤ R')
    {ν γ c : ℝ} {order : ℕ} {C : ℝ} {L : ℕ}
    (h : EntryFixedRank Cboundary R' ν γ c order C L) :
    EntryFixedRank Cboundary R ν γ c order C L := by
  unfold EntryFixedRank at h ⊢
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨h0, h1, h2, h3, fun β hc h5 h6 => ?_⟩
  obtain ⟨t, cy, lo⟩ := h4 β hc h5 h6
  refine ⟨?_, ?_, ?_⟩
  · unfold F20b.EarlyTopRank at t ⊢
    dsimp only at t ⊢
    intro k hk h1 h2
    exact @t k hk h1 (h2.trans hle)
  · unfold F20b.EarlyCycleSystem at cy ⊢
    dsimp only at cy ⊢
    refine ⟨cy.1, fun r hr h1 h2 => ?_⟩
    exact @cy.2 r hr h1 (h2.trans hle)
  · unfold F20b.EarlyLossSystem at lo ⊢
    dsimp only at lo ⊢
    intro n hn h1
    exact @lo n hn (h1.trans hle)

set_option linter.unusedVariables false in
/-- amp:scalar-integrals
The endpoint argument uses clock_halving_block_discrepancy_bound and
clock_h_positive_and_negative_parts_integrable at the supplied order. -/
theorem clock_d_block_and_arbitrary_endpoint_convergence_of_inputs_v2
    (h_clock_halving_block_discrepancy_bound :
      ∀ (δ c₀ Ce Cboundary Cb CopAbs : ℝ) (rankMax : ℕ) (K K' : ℕ → ℝ)
        (q : ℕ) (hq : IsClockCutOrder q) (hrank : clockMaxRank q ≤ rankMax)
        (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∀ (M_B ε ς W P wide : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
      ∀ (γ ce Cfixed : ℝ), 0 < Cfixed →
      ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
      ∀ (h r N : ℕ)
        (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∃ terms : List ClockErrorTerm, terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
        (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ (a : ℝ), 2 / 3 < a → a < 1 → ∀ mBase ≥ m₀, ∀ j : ℕ,
        ∀ β₀ βs βt : ℝ≥0, β₀ ≤ βs → βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L → flowTime L βt ≤ T - 1 →
          let level := (2 : ℝ) ^ (- (j : ℝ)) * flowLambda L β₀
          flowLambda L βs = level → level / 2 ≤ flowLambda L βt →
          let m : ℕ := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
          let s := flowTime L βs
          let t := flowTime L βt
          IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyH L b.toNNReal *
            (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyD L b.toNNReal *
            (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
          |clockIntegralD L s t| ≤ C / (m : ℝ) * |clockIntegralH L s t| +
            (C * (Real.log 2 / 10) * (m : ℝ) ^ (-3 / 2 : ℝ) +
              clockAdmissibleError terms m level))
    (h_clock_h_positive_and_negative_parts_integrable :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
        (rankFloor momentOrder profileOrder : ℕ) (Klook : ℝ) (hKlook : 0 ≤ Klook),
      1 ≤ profileOrder →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
        let I₀ : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L ∧ entryS0 L ≤ flowTime L b}
        let density : ℝ → ℝ := fun b => flowLambda L b * (flowG L b * chiReal L b)
        IntegrableOn (fun b => density b * max (clockDiscrepancyH L b.toNNReal) 0) I₀ ∧
        IntegrableOn (fun b => density b * max (-clockDiscrepancyH L b.toNNReal) 0) I₀ ∧
        IntegrableOn (fun b => density b * |clockDiscrepancyH L b.toNNReal|) I₀)
    (h_clock_sublinear_filter_order_summability :
      ∀ (a : ℝ) (ha : 2 / 3 < a) (ha₁ : a < 1),
      ∃ C_a > (0 : ℝ), ∀ mBase : ℕ, 1 ≤ mBase →
        let m (j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
        (⨆ j, (m j : ℝ)⁻¹) ≤ (mBase : ℝ)⁻¹ ∧
        Summable (fun j => (m j : ℝ) ^ (-3 / 2 : ℝ)) ∧
        (∑' j, (m j : ℝ) ^ (-3 / 2 : ℝ)) ≤ C_a * (mBase : ℝ) ^ (-3 / 2 : ℝ) ∧
        Summable (fun j => (m j : ℝ) ^ (-2 : ℝ)) ∧
        (∑' j, (m j : ℝ) ^ (-2 : ℝ)) ≤ C_a * (mBase : ℝ) ^ (-2 : ℝ) ∧
        ∀ terms : List ClockErrorTerm,
          (∀ x > (0 : ℝ), Summable (fun j : ℕ =>
            clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * x))) ∧
          Tendsto (fun x : ℝ => ∑' j : ℕ,
            clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * x)) (𝓝[>] 0) (𝓝 0))
    (h_augmented_provisional_bounds_at_all_subcritical_times :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
        (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
      let M := 4 * Bbar
      ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
      ∃ K K' : ℕ → ℝ,
      ∀ (ε ς τ W P wide : ℝ),
        0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
      ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
      ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
      ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
      ∀ Klook : ℝ, 0 ≤ Klook →
      ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
        0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
      ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
        radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
      ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
      ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
      ∃ Cfixed > (0 : ℝ),
      ∃ Cmom > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
        (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
        ∀ T ≥ entryS0 L,
          EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
          ClockStoppedBounds L δ M (entryS0 L) T ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            flowTime L β ∈ Set.Icc (entryS0 L) T →
            flowB L β ≤ M / 2 ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
              volumeMoment L β k < ⊤ ∧
              (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom)
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (rankFloor momentOrder profileOrder : ℕ) (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    1 ≤ profileOrder →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      let I₀ : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L ∧ entryS0 L ≤ flowTime L b}
      let density : ℝ → ℝ := fun b => flowLambda L b * (flowG L b * chiReal L b)
      (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b => density b * clockDiscrepancyD L b.toNNReal)
          volume (β₀ : ℝ) (βt : ℝ)) ∧
      (∃ b : ℕ → ℝ≥0, StrictMono b ∧ (∀ j, (b j : ℝ≥0∞) < criticalIntensity L) ∧
        flowTime L (b 0) = entryS0 L ∧ 0 < flowLambda L (b 0) ∧
        (∀ j, flowLambda L (b j) = (2 : ℝ) ^ (- (j : ℝ)) * flowLambda L (b 0)) ∧
        Tendsto (fun j => flowTime L (b j)) atTop atTop ∧
        (∀ j, IntervalIntegrable (fun x => density x * clockDiscrepancyD L x.toNNReal)
          volume (b j : ℝ) (b (j + 1) : ℝ)) ∧
        Summable (fun j => |clockIntegralD L (flowTime L (b j)) (flowTime L (b (j + 1)))|) ∧
        (∀ j, BddAbove ((fun t => |clockIntegralD L (flowTime L (b j)) t|) ''
          Set.Icc (flowTime L (b j)) (flowTime L (b (j + 1))))) ∧
        Tendsto (fun j => sSup ((fun t => |clockIntegralD L (flowTime L (b j)) t|) ''
          Set.Icc (flowTime L (b j)) (flowTime L (b (j + 1))))) atTop (𝓝 0)) ∧
      ∃ Jd : ℝ, Tendsto (clockIntegralD L (entryS0 L)) atTop (𝓝 Jd) := by
  classical
  intro hprof
  have hq : IsClockCutOrder 2702 := ⟨by decide, by norm_num, by norm_num⟩
  let M := 4 * Bbar
  have hM : max 2 M = M := max_eq_right (by dsimp [M]; linarith)
  let R : ℕ := max rankFloor (clockMaxRank 2702)
  obtain ⟨c₀, Ce, Cboundary, Cb, CopAbs, hc₀, hc₀₁, -, -, K, K', hcont⟩ :=
    h_augmented_provisional_bounds_at_all_subcritical_times δ Bbar hδ hδ₁ hBbar
      (δ / 20) (by positivity) (by linarith) R
  obtain ⟨τe, hτe, hτ⟩ := h_clock_halving_block_discrepancy_bound δ c₀ Ce Cboundary Cb CopAbs
    R K K' 2702 hq (le_max_right _ _) hδ₁ hc₀ hc₀₁ M 1 1 1 1 1
  obtain ⟨rankMax, hrank, -, -, γ, ce, hγ, hce, hcont⟩ :=
    hcont 1 1 τe 1 1 1 one_pos one_pos hτe one_pos one_pos one_pos
  obtain ⟨radius₁, a₁, radius₂, a₂, -, -, -, -, hcont⟩ :=
    hcont momentOrder 0 0 0 profileOrder hprof Klook hKlook
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow,
    Csplit, Cenv, Chs, Cfixed, hCfixed, Cmom, -, Lc, hLc, hcont⟩ :=
    hcont radius₁ a₁ radius₂ a₂ le_rfl le_rfl le_rfl le_rfl
  obtain ⟨_, hpowers⟩ := hτ τe hτe le_rfl γ ce Cfixed hCfixed
  obtain ⟨C, hC, m₀, hm₀, terms, -, -, Ld, _, hblock⟩ := hpowers
    0 0 0 Klook profileOrder Cσ Cop Cprofile Cmark Cform CI Cweak
    radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs hprof
  obtain ⟨Lh, _, hH⟩ := h_clock_h_positive_and_negative_parts_integrable δ Bbar hδ hδ₁ hBbar
    rankFloor momentOrder profileOrder Klook hKlook hprof
  let a : ℝ := 5 / 6
  have ha : 2 / 3 < a := by norm_num [a]
  have ha₁ : a < 1 := by norm_num [a]
  let m (j : ℕ) := ⌈(m₀ : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
  have hm (j : ℕ) : (1 : ℝ) ≤ (m j : ℝ) := by
    have hmBase : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
    have hj : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ a :=
      Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by norm_num [a])
    exact hmBase.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hj).trans (Nat.le_ceil _))
  obtain ⟨_, _, hsum⟩ := h_clock_sublinear_filter_order_summability a ha ha₁
  obtain ⟨-, hsumPow, -, -, -, hsumErr⟩ := hsum m₀ hm₀
  refine ⟨max Lc (max Ld Lh), hLc.trans (le_max_left _ _), fun L hL => ?_⟩
  have hL₁ := hLc.trans ((le_max_left Lc _).trans hL)
  have hLd := (le_max_left Ld Lh).trans ((le_max_right Lc _).trans hL)
  have hLh := (le_max_right Ld Lh).trans ((le_max_right Lc _).trans hL)
  obtain ⟨⟨β₀, hβ₀, hentry⟩, hT⟩ := hcont L ((le_max_left Lc _).trans hL)
  have hEntry := (hT (entryS0 L) le_rfl).1.1
  have hβhalf : (1 / 2 : ℝ) ≤ β₀ := by
    have hs₀ : 0 ≤ entryS0 L := by rw [entryS0_eq]; positivity
    exact (hEntry.2 β₀ hβ₀ (by rw [hentry]; linarith) hentry.le).2.2.2.1
  have hβpos : 0 < (β₀ : ℝ) := by linarith
  have hpos := flowLambda_pos hL₁ hβpos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hwindow (x : ℝ) (hx : (β₀ : ℝ) ≤ x) (hxc : ENNReal.ofReal x < criticalIntensity L) :
      0 < flowLambda L x ∧ 10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x := by
    have hx0 := hβpos.trans_le hx
    have hs : entryS0 L ≤ flowTime L x :=
      hentry ▸ Auxiliary774.flowTime_le_of_le hL₁ β₀.2 hx hxc
    have hLam := flowLambda_pos hL₁ hx0 hxc
    have h := ((hT _ hs).2.1.1.2.2.2 x hx0.le hxc hs le_rfl).2.2.1
    have hratio : timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 ≤ -10 := by
      linarith [(abs_le.1 h).2]
    rw [div_le_iff₀ (sq_pos_of_pos hLam)] at hratio
    exact ⟨hLam, by linarith⟩
  obtain ⟨hanti, b, hb₀, hbmono, hb, hlevel, hsTop⟩ :=
    clockDBlockAlternateV2_halving hL₁ hβ₀ hβpos hwindow
  let s (j : ℕ) := flowTime L (b j)
  have hs₀ : s 0 = entryS0 L := by simpa [s, hb₀] using hentry
  have hs : Monotone s := fun i j hij => clockDBlockAlternateV2_time_le hL₁ (hbmono.monotone hij) (hb j).2
  change Tendsto s atTop atTop at hsTop
  let I₀ : Set ℝ := {x | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L ∧ entryS0 L ≤ flowTime L x}
  let density (x : ℝ) := flowLambda L x * (flowG L x * chiReal L x)
  let D (x : ℝ) := density x * clockDiscrepancyD L x.toNNReal
  let H (x : ℝ) := density x * |clockDiscrepancyH L x.toNNReal|
  let Hmass (j : ℕ) := ∫ x in (b j : ℝ)..(b (j + 1) : ℝ), H x
  have hHint : IntegrableOn H I₀ := (hH L hLh).2.2
  have hsub (j : ℕ) : Icc (b j : ℝ) (b (j + 1) : ℝ) ⊆ I₀ := by
    intro x hx
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by
        rw [ENNReal.ofReal_coe_nnreal]
        exact (hb (j + 1)).2)
    have hx₀ : (β₀ : ℝ) ≤ x := (NNReal.coe_le_coe.2 (hb j).1).trans hx.1
    exact ⟨β₀.2.trans hx₀, hxc, hentry ▸ Auxiliary774.flowTime_le_of_le hL₁ β₀.2 hx₀ hxc⟩
  have hsumH : Summable Hmass := clockDBlockAlternateV2_sum_abs_mass
    (fun i j hij => NNReal.coe_lt_coe.2 (hbmono hij)) hHint (fun j => Ioc_subset_Icc_self.trans (hsub j))
  have hdensity (j : ℕ) (x : ℝ) (hx : x ∈ Icc (b j : ℝ) (b (j + 1) : ℝ)) : 0 ≤ density x := by
    obtain ⟨hx0, hxc, -⟩ := hsub j hx
    have hxpos := hβpos.trans_le ((NNReal.coe_le_coe.2 (hb j).1).trans hx.1)
    exact mul_nonneg (flowLambda_pos hL₁ hxpos hxc).le
      (mul_nonneg (Auxiliary774.flowG_pos' hL₁ hx0 hxc).le (chiReal_pos hxc).le)
  have hmassNN (j : ℕ) : 0 ≤ Hmass j :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 (hbmono.monotone (Nat.le_succ j)))
      (fun x hx => mul_nonneg (hdensity j x hx) (abs_nonneg _))
  have hhalf (j : ℕ) : flowLambda L (b j) / 2 = flowLambda L (b (j + 1)) := by
    rw [hlevel j, hlevel (j + 1), Nat.cast_add, Nat.cast_one, neg_add,
      Real.rpow_add (by norm_num), Real.rpow_neg_one]
    ring
  let err (j : ℕ) := clockAdmissibleError terms (m j) ((2 : ℝ) ^ (-(j : ℝ)) * flowLambda L β₀)
  let u (j : ℕ) := C * Hmass j + (C * (Real.log 2 / 10) * (m j : ℝ) ^ (-3 / 2 : ℝ) + |err j|)
  have hu : Summable u :=
    (hsumH.mul_left C).add
      ((hsumPow.mul_left (C * (Real.log 2 / 10))).add (by
        simpa only [Real.norm_eq_abs] using ((hsumErr terms).1 _ hpos).norm))
  have hpartial (j : ℕ) (x : ℝ≥0) (hx : x ∈ Icc (b j) (b (j + 1))) :
      IntervalIntegrable D volume (b j : ℝ) (x : ℝ) ∧
        |clockIntegralD L (s j) (flowTime L x)| ≤ u j := by
    have hxc : (x : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.coe_le_coe.2 hx.2).trans_lt (hb (j + 1)).2
    have hx₀ := (hb j).1.trans hx.1
    have hTx : entryS0 L ≤ flowTime L x + 1 := by
      have := clockDBlockAlternateV2_time_le hL₁ hx₀ hxc
      linarith
    obtain ⟨hfull, hstop, -⟩ := hT (flowTime L x + 1) hTx
    have hlow : ((2 : ℝ) ^ (-(j : ℝ)) * flowLambda L β₀) / 2 ≤ flowLambda L x := by
      rw [← hlevel j, hhalf j]
      exact hanti.antitoneOn ⟨hx₀, hxc⟩ (hb (j + 1)) hx.2
    obtain ⟨-, hint, hbound⟩ := hblock L hLd (flowTime L x + 1)
      (by
        rw [hM]
        unfold EntryHistoryFull at hfull ⊢
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hfull
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
          clockDBlockAlternateV2_fixedRank_mono hrank a13⟩) hstop a ha ha₁ m₀ le_rfl j β₀ (b j) x
      (hb j).1 hx.1 hxc hentry (by linarith) (hlevel j) hlow
    refine ⟨by simpa only [D, density, mul_right_comm] using hint, hbound.trans ?_⟩
    have hbx : (b j : ℝ) ≤ x := NNReal.coe_le_coe.2 hx.1
    have hxb := NNReal.coe_le_coe.2 hx.2
    have hbnext := NNReal.coe_le_coe.2 (hbmono.monotone (Nat.le_succ j))
    have hHbd : |clockIntegralH L (s j) (flowTime L x)| ≤ Hmass j := by
      rw [clockIntegralH, clockDBlockAlternateV2_integral_eq hL₁ _ hx.1 hxc]
      refine (intervalIntegral.abs_integral_le_integral_abs hbx).trans ?_
      have heq : (∫ y in (b j : ℝ)..(x : ℝ), |density y * clockDiscrepancyH L y.toNNReal|) =
          ∫ y in (b j : ℝ)..(x : ℝ), H y := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hbx]
        intro y hy
        change |density y * clockDiscrepancyH L y.toNNReal| =
          density y * |clockDiscrepancyH L y.toNNReal|
        rw [abs_mul, abs_of_nonneg (hdensity j y ⟨hy.1, hy.2.trans hxb⟩)]
      change (∫ y in (b j : ℝ)..(x : ℝ), |density y * clockDiscrepancyH L y.toNNReal|) ≤ Hmass j
      rw [heq]
      exact intervalIntegral.integral_mono_interval le_rfl hbx hxb
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy =>
          mul_nonneg (hdensity j y (Ioc_subset_Icc_self hy)) (abs_nonneg _)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbnext).2
          (hHint.mono_set ((Ioc_subset_Icc_self).trans (hsub j))))
    have hmpos : 0 < (m j : ℝ) := zero_lt_one.trans_le (hm j)
    have hcoef : C / (m j : ℝ) ≤ C := (div_le_iff₀ hmpos).2
      (le_mul_of_one_le_right hC.le (hm j))
    exact add_le_add
      ((mul_le_mul_of_nonneg_left hHbd (div_nonneg hC.le hmpos.le)).trans
        (mul_le_mul_of_nonneg_right hcoef (hmassNN j)))
      (add_le_add_right (le_abs_self (err j)) _)
  have hintBlock (j : ℕ) : IntervalIntegrable D volume (b j : ℝ) (b (j + 1) : ℝ) :=
    (hpartial j _ ⟨hbmono.monotone (Nat.le_succ j), le_rfl⟩).1
  have hintTo (j : ℕ) : IntervalIntegrable D volume (b 0 : ℝ) (b j : ℝ) := by
    induction j with
    | zero => exact IntervalIntegrable.refl
    | succ j ih => exact ih.trans (hintBlock j)
  have hterm (j : ℕ) (t : ℝ) (ht : t ∈ Icc (s j) (s (j + 1))) :
      ∃ x ∈ Icc (b j) (b (j + 1)), flowTime L x = t ∧ (x : ℝ≥0∞) < criticalIntensity L := by
    obtain ⟨x, hx, hxt⟩ := Auxiliary774.exists_time hL₁ (b j).2
      (NNReal.coe_le_coe.2 (hbmono.monotone (Nat.le_succ j)))
      (by rw [ENNReal.ofReal_coe_nnreal]; exact (hb (j + 1)).2) ht.1 ht.2
    have hx0 : 0 ≤ x := (b j).2.trans hx.1
    refine ⟨x.toNNReal, ⟨(Real.le_toNNReal_iff_coe_le hx0).2 hx.1, Real.toNNReal_le_iff_le_coe.2 hx.2⟩,
      by rwa [Real.coe_toNNReal _ hx0], ?_⟩
    exact (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by rw [ENNReal.ofReal_coe_nnreal]; exact (hb _).2)
  have hadd (j : ℕ) (t : ℝ) (ht : t ∈ Icc (s j) (s (j + 1))) :
      clockIntegralD L (s 0) t = clockIntegralD L (s 0) (s j) + clockIntegralD L (s j) t := by
    obtain ⟨x, hx, hxt, hxc⟩ := hterm j t ht
    have h0j := hbmono.monotone (Nat.zero_le j)
    change clockIntegralD L (flowTime L (b 0)) t =
      clockIntegralD L (flowTime L (b 0)) (flowTime L (b j)) + clockIntegralD L (flowTime L (b j)) t
    simp only [clockIntegralD]
    rw [← hxt, clockDBlockAlternateV2_integral_eq hL₁ _ (h0j.trans hx.1) hxc,
      clockDBlockAlternateV2_integral_eq hL₁ _ h0j (hb j).2, clockDBlockAlternateV2_integral_eq hL₁ _ hx.1 hxc]
    exact (intervalIntegral.integral_add_adjacent_intervals (hintTo j) (hpartial j x hx).1).symm
  have hbound (j : ℕ) (t : ℝ) (ht : t ∈ Icc (s j) (s (j + 1))) :
      |clockIntegralD L (s j) t| ≤ u j := by
    obtain ⟨x, hx, rfl, -⟩ := hterm j t ht
    exact (hpartial j x hx).2
  obtain ⟨hfullsum, hsupBd, hsupLim, Jd, hJd⟩ := clockDBlockAlternateV2_finish hs hsTop _ u hu hadd hbound
  refine ⟨?_, ⟨b, hbmono, fun j => (hb j).2, hs₀, by rwa [hb₀],
    by simpa only [hb₀] using hlevel, hsTop, hintBlock, hfullsum, hsupBd, hsupLim⟩,
    Jd, by rwa [hs₀] at hJd⟩
  intro βstart βt hst htc hstart
  have hsc := (ENNReal.coe_le_coe.2 hst).trans_lt htc
  have htimeEq : flowTime L (b 0) = flowTime L βstart := hs₀.trans hstart.symm
  have hStartEq : b 0 = βstart := le_antisymm
    (clockDBlockAlternateV2_intensity_le hL₁ (hb 0).2 htimeEq.le)
    (clockDBlockAlternateV2_intensity_le hL₁ hsc htimeEq.ge)
  have htstart : s 0 ≤ flowTime L βt := htimeEq.le.trans (clockDBlockAlternateV2_time_le hL₁ hst htc)
  obtain ⟨j, -, hj, htj⟩ := hsTop.exists_le_lt_succ htstart
  have hbracket : βt ∈ Icc (b j) (b (j + 1)) :=
    ⟨clockDBlockAlternateV2_intensity_le hL₁ (hb j).2 hj, clockDBlockAlternateV2_intensity_le hL₁ htc htj.le⟩
  simpa only [hStartEq] using (hintTo j).trans (hpartial j βt hbracket).1

end Z6
