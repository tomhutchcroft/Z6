module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.EntryStanding
import Z6.Assembly.ChiBijection
import Z6.Assembly.StoppedScaleWindow

/-!
# Earlier-intensity rates for the two positive source rows

The deleted-block bound dominates each split row by an earlier deleted two-point row.
Apply the exploration estimate to that row, with the variance comparison on the
logarithmic history for its refined estimate.
-/

public section

open Classical MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ

/-- The split takes at most the entire nonnegative integrable source on the block. -/
private theorem split_block_le {l z χ bound : ℝ} (hlz : l ≤ z) (hχ : 0 < χ)
    {f a b : ℝ → ℝ} (hf : IntervalIntegrable f volume l z)
    (hf₀ : ∀ s ∈ Set.Icc l z, 0 ≤ f s)
    (ha : ∀ s ∈ Set.Icc l z, 0 ≤ a s)
    (hab : ∀ s ∈ Set.Icc l z, a s ≤ b s)
    (hbound : (∫ s in l..z, f s) ≤ bound) :
    (∫⁻ s in Set.Icc l z, ENNReal.ofReal (f s / χ * a s / b s)) ≤
      ENNReal.ofReal (bound / χ) := by
  have hi : IntegrableOn f (Set.Icc l z) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlz).mp hf
  have hi' : Integrable (fun s => f s / χ) (volume.restrict (Set.Icc l z)) :=
    hi.div_const χ
  have hn : ∀ᵐ s ∂volume.restrict (Set.Icc l z), 0 ≤ f s / χ :=
    (ae_restrict_mem measurableSet_Icc).mono fun s hs => div_nonneg (hf₀ s hs) hχ.le
  calc
    _ ≤ ∫⁻ s in Set.Icc l z, ENNReal.ofReal (f s / χ) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Icc l z) measurableSet_Icc]
        with s hs
      apply ENNReal.ofReal_le_ofReal
      have hm : 0 ≤ f s / χ := div_nonneg (hf₀ s hs) hχ.le
      rcases ((ha s hs).trans (hab s hs)).eq_or_lt with hb | hb
      · simp [← hb, hm]
      · exact (div_le_iff₀ hb).2 (mul_le_mul_of_nonneg_left (hab s hs) hm)
    _ = ENNReal.ofReal ((∫ s in l..z, f s) / χ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi' hn, integral_div,
        integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hlz]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hbound hχ.le)

/-- With the susceptibility normalizations canceled, the row is at most twice
the exploration rate. -/
private theorem row_le_exploration {L : ℕ} {β βy : ℝ≥0}
    {ρ : Finset Site → Site → Site → ℝ≥0∞}
    (hρ : ∀ A a x, ρ A a x ≤ 2 * twoPointOff L βy A a x / susceptibility L β)
    (g : Site → ℝ≥0∞) (A : Set Site) (w : Site) :
    sourceRowRate L β ρ g A w ≤ 2 * explorationRateNorm L βy β g A w := by
  by_cases hA : A.Finite
  · rw [← hA.coe_toFinset]
    simp only [sourceRowRate, explorationRateNorm, explorationRate, finLift_coe]
    let U := hA.toFinset
    let χ := susceptibility L β
    let F := fun a : Site =>
      ENNReal.ofReal (attachWeight L U a) * ∑' x, twoPointOff L βy U a x * g (x - w)
    have hsum : (∑' a : {a : Site // a ∉ U}, F a) = ∑' a, F a := by
      let S : Set Site := {a | a ∉ U}
      change (∑' a : S, F a) = _
      rw [tsum_subtype S F]
      apply tsum_congr
      intro a
      by_cases ha : a ∈ U
      · have hzero (x : Site) : twoPointOff L βy U a x = 0 := by
          simp [twoPointOff, clusterOff, ha]
        simp [F, hzero]
      · simp [S, ha]
    change ENNReal.ofReal (corrLength L β ^ 6) / χ ^ 2 *
        (∑' a, ∑' x, ENNReal.ofReal (attachWeight L U a) * ρ U a x * g (x - w)) ≤
      2 * (ENNReal.ofReal (corrLength L β ^ 6) / χ ^ 3 * ∑' a : {a : Site // a ∉ U}, F a)
    rw [hsum]
    have hχ : χ ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    calc
      _ ≤ ENNReal.ofReal (corrLength L β ^ 6) / χ ^ 2 *
          (∑' a, ∑' x, ENNReal.ofReal (attachWeight L U a) *
            (2 * twoPointOff L βy U a x / χ) * g (x - w)) := by
        gcongr with a x
        exact hρ U a x
      _ = _ := by
        have hsum' (a : Site) : (∑' x, ENNReal.ofReal (attachWeight L U a) *
            (2 * twoPointOff L βy U a x / χ) * g (x - w)) = (2 / χ) * F a := by
          unfold F
          rw [← mul_assoc, ← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro x
          simp only [div_eq_mul_inv]
          ac_rfl
        rw [show (∑' a, ∑' x, ENNReal.ofReal (attachWeight L U a) *
          (2 * twoPointOff L βy U a x / χ) * g (x - w)) =
          ∑' a, (2 / χ) * F a from tsum_congr hsum', ENNReal.tsum_mul_left]
        simp only [div_eq_mul_inv, pow_succ χ 2,
          ENNReal.mul_inv (Or.inl (pow_ne_zero 2 hχ)) (Or.inr hχ)]
        ac_rfl
  · simp [sourceRowRate, finLift, hA]

private theorem norm_row_le {L : ℕ} {β βy : ℝ≥0} {m : ℕ} (hm : 1 ≤ m)
    {ρ : Finset Site → Site → Site → ℝ≥0∞}
    (hρ : ∀ A a x, ρ A a x ≤ 2 * twoPointOff L βy A a x / susceptibility L β)
    (g : Site → ℝ≥0∞) :
    (∫⁻ p, sourceRowRate L β ρ g p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
      2 * eLpNorm (fun p => explorationRateNorm L βy β g p.1 p.2)
        (ENNReal.ofReal (m : ℝ)) (rootedLaw L β) := by
  let rate := fun p : Set Site × Site => explorationRateNorm L βy β g p.1 p.2
  let μ := rootedLaw L β
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  change _ ≤ 2 * eLpNorm rate (ENNReal.ofReal (m : ℝ)) μ
  by_cases hf : AEStronglyMeasurable rate μ
  · rw [← eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hp),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
        ENNReal.ofReal_ne_top ((hf.aemeasurable.const_mul (2 : ℝ≥0∞)).aestronglyMeasurable)]
    simp only [eNorm_eq_self, ENNReal.toReal_ofReal hp.le, ENNReal.rpow_natCast]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    exact lintegral_mono fun p => pow_le_pow_left' (row_le_exploration hρ g p.1 p.2) m
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top (by norm_num)]
    exact le_top

private theorem test_norms {L : ℕ} {β : ℝ≥0} {g : Site → ℝ} (hg : ∀ x, 0 ≤ g x) :
    let ge := fun x => ENNReal.ofReal (g x)
    eLpNorm ge 1 Measure.count + eLpNorm ge 2 Measure.count +
        (∑' v, ENNReal.ofReal (normalizedTwoPoint L β v) * ge v) =
      (∑' x, ENNReal.ofReal (g x)) + eLpNorm g 2 Measure.count +
        (∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * g x)) := by
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count]
  have h₂ : eLpNorm (fun x => ENNReal.ofReal (g x)) 2 Measure.count =
      eLpNorm g 2 Measure.count := by
    apply eLpNorm_congr_eNorm_ae .of_discrete .of_discrete
    exact Eventually.of_forall fun x => by rw [eNorm_eq_self, Real.eNorm_of_nonneg (hg x)]
  simp only [h₂, eNorm_eq_self]
  congr 1
  exact tsum_congr fun x => (ENNReal.ofReal_mul (normalizedTwoPoint_nonneg L β x)).symm

private theorem log_window {d x y W : ℝ} (hd : 0 < d) (hx : 0 < x)
    (hy : d ^ W * x ≤ y) :
    Real.log x - Real.log y ≤ W * Real.log (1 / d) := by
  have h := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hd W) hx) hy
  rw [Real.log_mul (Real.rpow_pos_of_pos hd W).ne' hx.ne', Real.log_rpow hd] at h
  rw [one_div, Real.log_inv]
  linarith

/-- The exponential time normalization in the zeta comparison is
exactly the squared susceptibility ratio. -/
private theorem variance_le {L : ℕ} {b β : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {Cw : ℝ} (hCw : 0 < Cw) (hd : 0 < flowLambda L β)
    (hζ : |zetaReal L b / (zetaReal L β *
      Real.exp (-2 * (flowTime L β - flowTime L b))) - 1| ≤
      Cw * flowLambda L β * Real.log (1 / flowLambda L β)) :
    flowV L b ≤ (1 + Cw) * flowV L β := by
  let d := flowLambda L β
  have hx := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hβ)
  have hy := chiReal_pos (L := L) (β := (b : ℝ)) (by simpa using hb)
  have hv := flowV_pos (L := L) (β := (β : ℝ)) (by simpa using hβ)
  have hlog : d * Real.log (1 / d) ≤ 1 := by
    calc
      _ ≤ d * (1 / d - 1) := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos one_pos hd)) hd.le
      _ = 1 - d := by rw [mul_sub, mul_one, mul_one_div_cancel hd.ne']
      _ ≤ 1 := sub_le_self _ hd.le
  have he : Real.exp (-2 * (flowTime L β - flowTime L b)) =
      (chiReal L b / chiReal L β) ^ 2 := by
    rw [show -2 * (flowTime L β - flowTime L b) =
      (2 : ℕ) * (Real.log (chiReal L b) - Real.log (chiReal L β)) by
        unfold flowTime; norm_num; ring]
    rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log hy, Real.exp_log hx]
  have he' : zetaReal L b / (zetaReal L β * (chiReal L b / chiReal L β) ^ 2) =
      flowV L b / flowV L β := by
    simp only [flowV, div_pow]
    have hz : zetaReal L β ≠ 0 := (zero_lt_one.trans_le
      (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hβ))).ne'
    field_simp
  rw [he, he'] at hζ
  have hu := (le_abs_self _).trans hζ
  have hm : Cw * d * Real.log (1 / d) ≤ Cw := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right hCw.le hlog
  exact (div_le_iff₀ hv).mp (by linarith [hu.trans hm])

private theorem scale_rate_bound {N Q : ℝ≥0∞} {c C F E h H : ℝ}
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hmain : 2 * c * h ≤ C * H) (herr : 2 * c ≤ C)
    (hbound : N ≤ 2 * (ENNReal.ofReal (c * F * h) * Q + ENNReal.ofReal (c * E))) :
    N ≤ ENNReal.ofReal (C * F) * Q * ENNReal.ofReal H + ENNReal.ofReal (C * E) := by
  have hm : 2 * ENNReal.ofReal (c * F * h) ≤ ENNReal.ofReal (C * F) * ENNReal.ofReal H := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_mul (mul_nonneg hC hF)]
    apply ENNReal.ofReal_le_ofReal
    calc
      2 * (c * F * h) = (2 * c * h) * F := by ring
      _ ≤ (C * H) * F := mul_le_mul_of_nonneg_right hmain hF
      _ = C * F * H := by ring
  have he : 2 * ENNReal.ofReal (c * E) ≤ ENNReal.ofReal (C * E) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right herr hE)
  calc
    N ≤ _ := hbound
    _ = (2 * ENNReal.ofReal (c * F * h)) * Q + 2 * ENNReal.ofReal (c * E) := by
      rw [mul_add, ← mul_assoc (2 : ℝ≥0∞)]
    _ ≤ (ENNReal.ofReal (C * F) * ENNReal.ofReal H) * Q + ENNReal.ofReal (C * E) :=
      add_le_add (mul_le_mul_left hm Q) he
    _ = _ := by rw [mul_right_comm (ENNReal.ofReal (C * F))]

set_option linter.unusedVariables false in
/-- The refined estimate uses the enlarged ball on the history and gains the square-root factor only
on the main term.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in the
continuation. `η` is the closeness of q₀ to 3, not an error power. The exponent is chosen before
`M`, `τe₀` and the later constants, so it does not depend on them. `Cenv` is quantified after the
entry constants and before `n`, because the envelopes on the lookback have a constant chosen after
the entry constants. -/
theorem dyadic_earlier_row_rate_of_inputs
    (h_dyadic_deleted_source_block_bounds :
      ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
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
            (∫ y in l..z, E U u v y * good y) ≤ k (v - u)))
    (h_earlier_exploration_rate_and_refinement :
      ∀ (W : ℝ) (hW : 0 < W) (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 3 < q₀) (hq₄ : q₀ ≤ 4) (η P A : ℝ)
    (hη : 0 < η) (hP : 0 < P) (hA : 0 < A) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      (∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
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
            ENNReal.ofReal (C * flowLambda L β ^ (-η) * flowG L β * (chiReal L βy / chiReal L β)) *
              scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) +
            ENNReal.ofReal (C * flowLambda L β ^ P)) ∧
      (∀ ε Cₑ : ℝ, 0 < ε → 0 < Cₑ → 6 < q₀ * (2 - ε) →
        ∃ n : ℕ, m ≤ (n : ℝ) ∧
        ∃ Cr > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
        ∀ R : ℝ, 1 ≤ R →
        (∀ b : ℝ≥0, βy ≤ b → b ≤ β → flowV L b * R ^ 2 ≤ 1 ∧
          (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L b ≤ (n : ℝ) * R →
            phi L b θ ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-2 + ε) ∧
            (markedKernelHat L b θ).re ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-4 + 2 * ε))) →
        ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (flowLambda L β ^ (-A)) →
          (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * corrLength L β → (∑' x : Fin 6 → ℤ, ((g x).toReal : ℂ) • mFourier x θ) = 0) →
          let rate := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
            explorationRateNorm L βy β g p.1 p.2
          eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤
            ENNReal.ofReal (Cr * flowLambda L β ^ (-η) * flowG L β * (chiReal L βy / chiReal L β) *
              Real.sqrt (flowV L β * R ^ 2)) * scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) +
            ENNReal.ofReal (Cr * flowLambda L β ^ P)))
    (h_exploration_kernel_polynomial_bounds :
      ∀ (W : ℝ) (hW : 0 < W) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let F := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y))
    scaledNorm L β (ENNReal.ofReal (3 / 2)) F ^ 3 ≤ ENNReal.ofReal
      (C * (Real.log (1 / flowLambda L β)) ^ 4 * (1 + Real.log (corrLength L β ^ 6 * entryJ L)) ^ 2) ∧
    scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ^ 3 ≤
      ENNReal.ofReal (C * flowLambda L β ^ (-3 : ℝ)) ∧
    Integrable (fun θ => phi L β θ ^ 3) (nuMeasure L β) ∧
    (∫ θ, phi L β θ ^ 3 ∂nuMeasure L β) ≤ C * flowLambda L β ^ (-3 : ℝ) ∧
    ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
      flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
      let f₀ := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * markedKernel L βy (x - y))
      let f₁ := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, F y * markedKernel L β (x - y))
      ∀ g : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ g x) →
        ((∀ x, g x ≤ f₀ x) ∨ (∀ x, g x ≤ f₁ x) ∨ (∀ x, g x ≤ f₀ x * f₁ x)) →
        eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v * g v)) ≤ ENNReal.ofReal (C * flowLambda L β ^ (-A)))
    (k cSrc : ℝ) (hk : 0 < k) (hc : 0 < cSrc) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (P kg : ℝ) (hP : 0 < P) (hkg : 0 < kg) (Cb CopAbs : ℝ)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ η : ℝ, 0 < η ∧
    ∀ M : ℝ,
    ∀ q₀ : ℝ, 3 < q₀ → q₀ < 3+η →
    ∀ ς : ℝ, 0 < ς →
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ Cenv : ℝ, 0 < Cenv →
    ∃ n : ℕ, m ≤ n ∧ ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let V := flowV L β
        let d := flowLambda L β
        let ξ := corrLength L β
        let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
          let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
            flowLambda L b ^ (-(1/8) : ℝ)}
          let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
          if i = 0 then low else markedKernel L b x - low
        let x₀ := d ^ k * χ
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
        let H (s : ℝ) := Real.log (1 / flowLambda L (atχ s))
        let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          (twoPointOff L (atχ s) A x y).toReal
        let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          if τ s A x y = 0 then 0 else min ((H s ^ 2)⁻¹)
            (s * sigmaOff L (atχ s) A x y / τ s A x y)
        let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
        let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          Real.exp (∫ r in s..χ, coeff r A x y / r)
        let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H s ^ 4 * qPart i (atχ s) x
        ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
          (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
            source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
          ∀ z ∈ Set.Icc x₀ χ,
          let u := z/χ
          let block := Set.Icc (max x₀ (z/2)) z
          let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
            factor s A x y * source s A x y / χ
          let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
              good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          let normRow (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ) :=
            (∫⁻ p, (sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ m
              ∂rootedLaw L β) ^ (1 / (m : ℝ))
          u ≤ 1/2 → ∀ (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ), (∀ x, 0 ≤ g x) →
          ((∑' x, ENNReal.ofReal (g x)) + eLpNorm g 2 Measure.count +
            (∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * g x))) ≤ ENNReal.ofReal (d ^ (-kg)) →
          let main := ENNReal.ofReal (C * d ^ (-ε) * G * u) *
            scaledNorm L β (ENNReal.ofReal (q₀/2)) g
          normRow i g ≤ main + ENNReal.ofReal (C * d ^ P) ∧
          ∀ R : ℝ, 1 ≤ R → q₀*(2-ς) > 6 →
            V * R ^ 2 ≤ 1 →
            (∀ θ, R < torusFreqNorm θ * ξ → ∑' x, (g x : ℂ) • mFourier x θ = 0) →
            (∀ s ∈ Set.Icc x₀ χ, ∀ θ, let w := torusFreqNorm θ * corrLength L (atχ s)
              w ≤ n * R →
                phi L (atχ s) θ ≤ Cenv * (1+w) ^ (-2+ς) ∧
                (markedKernelHat L (atχ s) θ).re ≤ Cenv * (1+w) ^ (-4+2*ς)) →
            normRow i g ≤ main * ENNReal.ofReal (Real.sqrt (V * R ^ 2)) + ENNReal.ofReal (C * d ^ P) := by
  -- The target's own test premise supplies the polynomial bound with A = kg.
  clear h_exploration_kernel_polynomial_bounds
  refine ⟨1, zero_lt_one, ?_⟩
  intro M q₀ hq₀ hq₄ ς hς
  have hq₄' : q₀ ≤ 4 := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨τd, hτd, hdeleted⟩ :=
    h_dyadic_deleted_source_block_bounds k hk P hP Cb CopAbs δ M c₀ K K'
      hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τr, hτr, hexplore⟩ :=
    h_earlier_exploration_rate_and_refinement k hk m hm' q₀ hq₀ hq₄' ε P kg
      hε hP hkg Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨c, hc', _, _, Cw, hCw, _, _, Lw, hwindow⟩ :=
    stopped_scale_window k 1 hk.le zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  refine ⟨min τd τr, lt_min hτd hτr, ?_⟩
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst Cenv hCenv
  obtain ⟨_, _, Ld, hdeleted⟩ :=
    hdeleted τe hτe (hτe₀.trans (min_le_left _ _)) Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
      Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
      rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cc, hCc, Lc, hcrude, hrefined⟩ :=
    hexplore τe hτe (hτe₀.trans (min_le_right _ _)) Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
      Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
      rowTraceConst rowSplitConst rowEnvelopeConst
  let σe := if 6 < q₀ * (2 - ς) then ς else (2 - 6 / q₀) / 2
  have hσe : 0 < σe ∧ 6 < q₀ * (2 - σe) := by
    dsimp only [σe]
    split_ifs with h
    · exact ⟨hς, h⟩
    · have hq : 0 < q₀ := by linarith
      have hdq : 6 / q₀ < 2 := (div_lt_iff₀ hq).2 (by linarith)
      constructor
      · linarith
      · have he : q₀ * (6 / q₀) = 6 := mul_div_cancel₀ _ hq.ne'
        linarith only [hq₀, he, show q₀ * (2 - (2 - 6 / q₀) / 2) =
          q₀ + q₀ * (6 / q₀) / 2 by ring]
  obtain ⟨n, hn, Cr, hCr, Lr, hfine⟩ := hrefined σe Cenv hσe.1 hCenv hσe.2
  let D := 1 + Cw
  let C := 2 * (Cc + Cr) * (1 + Real.sqrt D)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCcC : 2 * Cc ≤ C := by
    dsimp only [C]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hCr.le) (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg D)))
  have hCrC : 2 * Cr ≤ C := by
    dsimp only [C]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hCc.le) (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg D)))
  have hCcD : 2 * Cc * Real.sqrt D ≤ C := by
    dsimp only [C]
    gcongr
    · exact le_add_of_nonneg_right hCr.le
    · exact le_add_of_nonneg_left zero_le_one
  let L₀ := max (max 1 Lw) (max Ld (max Lc Lr))
  refine ⟨n, by exact_mod_cast hn, C, hC, L₀, ?_⟩
  intro L hL T hstanding β hβ hs hT G χ V d ξ qPart x₀ atχ hatχ
    H τ coeff source factor good err _herrMeas herr z hz u block mass ρ normRow
    hu i g hg hgPoly main
  have hL1 : 1 ≤ L := by dsimp only [L₀] at hL; omega
  have hLw : Lw ≤ L := by dsimp only [L₀] at hL; omega
  have hLd : Ld ≤ L := by dsimp only [L₀] at hL; omega
  have hLc : Lc ≤ L := by dsimp only [L₀] at hL; omega
  have hLr : Lr ≤ L := by dsimp only [L₀] at hL; omega
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < χ := chiReal_pos hβr
  have hwin := hwindow L hLw T hstanding.1
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by
    exact (show entryS0 L / 2 ≤ entryS0 L by unfold entryS0; nlinarith [sq_nonneg (entryR L)]).trans hs
  have hscales := hwin.2.2 β hβ hhalf hT
  have hβpos : 0 < (β : ℝ) := by linarith [hscales.1]
  have hd : 0 < d := flowLambda_pos hL1 hβpos hβr
  have hG : 0 < G := (mul_pos hc' (Real.rpow_pos_of_pos hd _)).trans_le hscales.2.2.2.1
  have hsub {b : ℝ≥0} (hb : b ≤ β) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hb).trans_lt hβ
  have hsubr {b : ℝ≥0} (hb : b ≤ β) : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
    simpa using hsub hb
  have hχmono := (chi_bijection hL1).1
  obtain ⟨B, -, -, hB, _, -, hsourceB, hblocks⟩ := hdeleted L hLd T hstanding β hβ hs hT
  have hsame (s : ℝ) (hs : s ∈ Set.Icc x₀ χ) : atχ s = B s := by
    apply NNReal.eq
    exact hχmono.injOn ⟨(atχ s).coe_nonneg, hsubr (hatχ s hs).1⟩
      ⟨(B s).coe_nonneg, hsubr (hB s hs).1⟩ ((hatχ s hs).2.trans (hB s hs).2.1.symm)
  let l := max x₀ (z / 2)
  have hz₀ : 0 < z := (mul_pos (Real.rpow_pos_of_pos hd k) hχ).trans_le hz.1
  have hlz : l ≤ z := max_le hz.1 (by linarith)
  have hblock (s : ℝ) (hs : s ∈ block) : s ∈ Set.Icc x₀ χ :=
    ⟨(le_max_left x₀ (z / 2)).trans hs.1, hs.2.trans hz.2⟩
  have hgood (j : Fin 2) (s : ℝ) (x : Site) : 0 ≤ good j s x := by
    apply mul_nonneg (mul_nonneg hc.le (by positivity))
    dsimp only [qPart]
    have hq : 0 ≤ markedKernel L (atχ s) x :=
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    split_ifs
    · exact le_min hq (norm_nonneg _)
    · exact sub_nonneg.mpr (min_le_left _ _)
  obtain ⟨_, -, -, hbound⟩ := hblocks z hz
  have hρ (A : Finset Site) (x y : Site) :
      ρ i A x y ≤ 2 * twoPointOff L (atχ z) A x y / susceptibility L β := by
    let τB := fun r : ℝ => (twoPointOff L (B r) A x y).toReal
    let σB := fun r : ℝ => sigmaOff L (B r) A x y
    let aB := fun r : ℝ => if τB r = 0 then 0 else
      min ((Real.log (1 / flowLambda L (B r)) ^ 2)⁻¹) (r * σB r / τB r)
    let bB := fun r : ℝ => σB r - aB r * τB r / r
    let EB := fun s : ℝ => Real.exp (∫ r in s..χ, aB r / r)
    let fB := fun s : ℝ => EB s * bB s
    let f := fun s : ℝ => factor s A x y * source s A x y
    have hf : Set.EqOn f fB block := by
      intro s hs
      have hs' := hblock s hs
      have hsource : source s A x y = bB s := by
        simp only [source, bB, coeff, aB, σB, τ, τB, H, hsame s hs']
      have hfactor : factor s A x y = EB s := by
        dsimp only [factor, EB]
        congr 1
        apply intervalIntegral.integral_congr
        intro r hr
        rw [Set.uIcc_of_le hs'.2] at hr
        have hr' : r ∈ Set.Icc x₀ χ := ⟨hs'.1.trans hr.1, hr.2⟩
        simp only [coeff, aB, H, τ, σB, τB, hsame r hr']
      exact congrArg₂ (· * ·) hfactor hsource
    have hf' : Set.EqOn f fB (Set.uIcc l z) := by
      rwa [Set.uIcc_of_le hlz]
    have hb := hbound l ⟨le_rfl, hlz⟩ A x y
    have hin : IntervalIntegrable fB volume l z := hb.1
    have hint : IntervalIntegrable f volume l z :=
      hin.congr (hf'.symm.mono Set.uIoc_subset_uIcc)
    have hfn (s : ℝ) (hs : s ∈ Set.Icc l z) : 0 ≤ f s := by
      rw [hf hs]
      exact mul_nonneg (Real.exp_pos _).le (hsourceB A x y s (hblock s hs)).1
    have hbnd : (∫ s in l..z, f s) ≤ 2 * τB z := by
      rw [intervalIntegral.integral_congr hf']
      exact hb.2.2.2.1.trans hb.2.2.2.2.1
    have hsplit (s : ℝ) (hs : s ∈ Set.Icc l z) :
        good i s (y - x) ≤ good 0 s (y - x) + good 1 s (y - x) + err s A x y := by
      have herr₀ := (herr s (hblock s hs) A x y).1
      have hcases : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hcases with hi | hi
      · simpa only [hi] using
          (le_add_of_nonneg_right (hgood 1 s (y - x))).trans (le_add_of_nonneg_right herr₀)
      · simpa only [hi] using
          (le_add_of_nonneg_left (hgood 0 s (y - x))).trans (le_add_of_nonneg_right herr₀)
    calc
      _ ≤ ENNReal.ofReal (2 * τB z / χ) :=
        split_block_le hlz hχ hint hfn (fun s _ => hgood i s (y - x)) hsplit hbnd
      _ = _ := by
        have hfin : twoPointOff L (B z) A x y ≠ ⊤ := measure_ne_top _ _
        rw [ENNReal.ofReal_div_of_pos hχ, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
          show (ENNReal.ofReal (2 : ℝ)) = 2 by norm_num,
          show χ = (susceptibility L β).toReal from chiReal_coe L β,
          ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
        dsimp only [τB]
        rw [ENNReal.ofReal_toReal hfin, hsame z hz]
  let ge := fun x : Site => ENNReal.ofReal (g x)
  have htest : eLpNorm ge 1 Measure.count + eLpNorm ge 2 Measure.count +
      (∑' v, ENNReal.ofReal (normalizedTwoPoint L β v) * ge v) ≤ ENNReal.ofReal (d ^ (-kg)) :=
    (test_norms (L := L) (β := β) hg).le.trans hgPoly
  have hge : (fun x => (ge x).toReal) = g :=
    funext fun x => ENNReal.toReal_ofReal (hg x)
  have hzχ := (hatχ z hz).2
  have hzhalf : chiReal L (atχ z) ≤ χ / 2 := by
    rw [hzχ]
    linarith [(div_le_iff₀ hχ).1 hu]
  have hzlow : x₀ ≤ chiReal L (atχ z) := by rw [hzχ]; exact hz.1
  have hztime : entryS0 L / 2 ≤ flowTime L (atχ z) := by
    rw [hsame z hz]
    exact (hB z hz).2.2
  let F := d ^ (-ε) * G * u
  let Q := scaledNorm L β (ENNReal.ofReal (q₀ / 2)) g
  let N := normRow i g
  have hF : 0 ≤ F := by
    dsimp only [F, u]
    positivity
  have hE : 0 ≤ d ^ P := Real.rpow_nonneg hd.le _
  have hdom := norm_row_le hm hρ ge
  have hcr := hcrude L hLc T hstanding β hβ hs hT (atχ z) (hatχ z hz).1
    hztime hzlow hzhalf ge htest
  rw [hge, hzχ] at hcr
  have hcrudeN : N ≤ 2 * (ENNReal.ofReal (Cc * F * 1) * Q + ENNReal.ofReal (Cc * d ^ P)) :=
    hdom.trans (mul_le_mul_right (by simpa only [F, Q, u, mul_one, mul_assoc] using hcr) 2)
  have hmain : main = ENNReal.ofReal (C * F) * Q := by
    simp only [main, F, Q, mul_assoc]
  constructor
  · rw [hmain]
    simpa only [ENNReal.ofReal_one, mul_one] using
      scale_rate_bound hC.le hF hE
        (show 2 * Cc * 1 ≤ C * 1 by simpa only [mul_one] using hCcC) hCcC hcrudeN
  intro R hR hςq _hVR hgFourier hEnv
  rw [hmain]
  by_cases hsmall : D * (V * R ^ 2) ≤ 1
  · have hσeq : σe = ς := ite_eq_left hςq
    have hwindowR (b : ℝ≥0) (hbz : atχ z ≤ b) (hbβ : b ≤ β) :
        flowV L b * R ^ 2 ≤ 1 ∧
        (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L b ≤ (n : ℝ) * R →
          phi L b θ ≤ Cenv * (1 + torusFreqNorm θ * corrLength L b) ^ (-2 + σe) ∧
          (markedKernelHat L b θ).re ≤ Cenv *
            (1 + torusFreqNorm θ * corrLength L b) ^ (-4 + 2 * σe)) := by
      let y := chiReal L b
      have hy : y ∈ Set.Icc x₀ χ := by
        refine ⟨hz.1.trans ?_, ?_⟩
        · rw [← hzχ]
          exact hχmono.monotoneOn ⟨(atχ z).coe_nonneg, hsubr (hatχ z hz).1⟩
            ⟨b.coe_nonneg, hsubr hbβ⟩ hbz
        · exact hχmono.monotoneOn ⟨b.coe_nonneg, hsubr hbβ⟩ ⟨β.coe_nonneg, hβr⟩ hbβ
      have haty : atχ y = b := by
        apply NNReal.eq
        exact hχmono.injOn ⟨(atχ y).coe_nonneg, hsubr (hatχ y hy).1⟩
          ⟨b.coe_nonneg, hsubr hbβ⟩ (hatχ y hy).2
      have htime : flowTime L β - flowTime L b ≤ k * Real.log (1 / d) :=
        log_window hd hχ hy.1
      have hζ := ((hwin.2.1 β hβ hs hT).2.2.2.1 b hbβ htime).2.2.2
      have hVb : flowV L b ≤ D * V := variance_le (hsub hbβ) hβ hCw hd hζ
      refine ⟨(mul_le_mul_of_nonneg_right hVb (sq_nonneg R)).trans ?_, ?_⟩
      · simpa only [mul_assoc] using hsmall
      · simpa only [hσeq, haty] using hEnv y hy
    have hrf := hfine L hLr T hstanding β hβ hs hT (atχ z) (hatχ z hz).1
      hztime hzlow hzhalf R hR hwindowR ge htest (by simpa only [ge, ENNReal.toReal_ofReal (hg _)] using hgFourier)
    rw [hge, hzχ] at hrf
    exact scale_rate_bound hC.le hF hE
      (mul_le_mul_of_nonneg_right hCrC (Real.sqrt_nonneg _)) hCrC
      (hdom.trans (mul_le_mul_right (by simpa only [F, Q, u, mul_assoc] using hrf) 2))
  · have hgain : 1 ≤ Real.sqrt D * Real.sqrt (V * R ^ 2) := by
      rw [← Real.sqrt_mul hD.le]
      exact Real.one_le_sqrt.mpr (le_of_not_ge hsmall)
    apply scale_rate_bound hC.le hF hE _ hCcC hcrudeN
    calc
      2 * Cc * 1 ≤ 2 * Cc * (Real.sqrt D * Real.sqrt (V * R ^ 2)) :=
        mul_le_mul_of_nonneg_left hgain (by positivity)
      _ = (2 * Cc * Real.sqrt D) * Real.sqrt (V * R ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCcD (Real.sqrt_nonneg _)

end Z6
