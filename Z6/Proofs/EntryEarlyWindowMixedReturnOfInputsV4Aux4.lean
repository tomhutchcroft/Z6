module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint
import all Z6.Proofs.DyadicDeletedSourceBlockBoundsAux
import all Z6.Proofs.UnmarkedMixedReturnGoodPair
import Z6.Defs.Sec2
import Z6.Bridge.Moments
import Z6.Model.Monotonicity
import Z6.Foundations.FlowVariables
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux

/-!
# Early-window mixed return: the good-good arm pair with `j`

The good arm of the early incoming decomposition is at most `∫ (2 cSrc H⁴ / s) p_(s/χ) ds`; the
exterior good arm is covered by the dyadic blocks `[max(x₀, z/2), z]` and split into the two good
rows; the integrated test leaves the `L^m(P̃)` norm by Jensen's inequality for the weight `2 cSrc
H⁴/s ds`.
-/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2620

/-- The Fourier cut part `min(q_b(w), ‖∫_(cut) q̂_b ē_w‖)` is measurable in the intensity for a
constant cut level. -/
theorem low_meas (L : ℕ) (c : ℝ) (w : Fin 6 → ℤ) :
    Measurable (fun b : ℝ≥0 => min (markedKernel L b w)
      ‖∫ θ in {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤ c},
        markedKernelHat L b θ * conj (mFourier w θ)‖) := by
  have hn : Measurable torusFreqNorm := by
    unfold torusFreqNorm
    fun_prop
  let S : Set (ℝ≥0 × UnitAddTorus (Fin 6)) :=
    {p | torusFreqNorm p.2 * corrLength L p.1 ≤ c}
  have hS : MeasurableSet S :=
    measurableSet_le ((hn.comp measurable_snd).mul
      ((Aux4Split.gpr_corrLength_meas L).comp measurable_fst)) measurable_const
  let F : ℝ≥0 × UnitAddTorus (Fin 6) → ℂ :=
    S.indicator (fun p => markedKernelHat L p.1 p.2 * conj (mFourier w p.2))
  have hF : Measurable F :=
    ((Aux4Split.gpr_hat_meas L).mul
      ((Complex.continuous_conj.comp (mFourier w).continuous).measurable.comp
        measurable_snd)).indicator hS
  have hI : Measurable (fun b : ℝ≥0 => ∫ θ, F (b, θ)) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have he : ∀ b : ℝ≥0, (∫ θ in {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤ c},
      markedKernelHat L b θ * conj (mFourier w θ)) = ∫ θ, F (b, θ) := by
    intro b
    have hcut : MeasurableSet {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤ c} :=
      measurableSet_le (hn.mul measurable_const) measurable_const
    rw [← integral_indicator hcut]
    rfl
  simp_rw [he]
  exact (Auxiliary349.marked_measurable L w).min hI.norm

set_option linter.unusedVariables false in
/-- The good-good arm pair of the early-window mixed return: when every block row of every scaled test
`p_v` is at most `Φ`, the pair norm is at most `8 cSrc H⁴ (log(χ/x₀) + 1)² Φ`. -/
theorem good_pair_j :
    ∀ (L : ℕ) (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
    ∀ (d Hc cSrc Φ : ℝ), 0 ≤ Hc → 0 < cSrc → 0 ≤ Φ →
    let χ := chiReal L β
    let k : ℝ := 48
    let m : ℕ := 100000
    let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
      let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
        d ^ (-(1/8) : ℝ)}
      let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
      if i = 0 then low else markedKernel L b x - low
    let x₀ := d ^ k * χ
    0 < x₀ → x₀ ≤ χ →
    ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
    ContinuousOn atχ (Set.Icc x₀ χ) →
    let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      (twoPointOff L (atχ s) A x y).toReal
    let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      if τ s A x y = 0 then 0 else min ((Hc ^ 2)⁻¹)
        (s * sigmaOff L (atχ s) A x y / τ s A x y)
    let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
    let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      Real.exp (∫ r in s..χ, coeff r A x y / r)
    let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * Hc ^ 4 * qPart i (atχ s) x
    (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, factor s A x y ≤ 2) →
    ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
      (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
      (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
        source s A x y ≤ cSrc * Hc ^ 4 * markedKernel L (atχ s) (y-x) + err s A x y) →
      let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
        if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
        else ∫⁻ s in Set.Icc x₀ χ,
          let g := cSrc * Hc ^ 4 * markedKernel L (atχ s) (y-x)
          let e := err s A x y
          ENNReal.ofReal (factor s A x y * source s A x y *
            (if i = 1 then g else e) / ((g+e) * χ))
      (∀ z ∈ Set.Icc x₀ χ,
        let block := Set.Icc (max x₀ (z/2)) z
        let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
          factor s A x y * source s A x y / χ
        let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
            good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
        let normRow (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ) :=
          (∫⁻ p, (sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ m
            ∂rootedLaw L β) ^ (1 / (m : ℝ))
        ∀ v ∈ Set.Icc (d ^ k) 1,
          let bv := atχ (v*χ)
          let pv (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L bv (x-z)
          ∀ j : Fin 2, normRow j pv ≤ ENNReal.ofReal Φ) →
      (∫⁻ p, (sourceRowRate L β (arm 1)
          (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm 1 ∅ 0 (z-x)) p.1 p.2) ^ m
        ∂rootedLaw L β) ^ (1/(m : ℝ)) ≤
        ENNReal.ofReal (8 * cSrc * Hc ^ 4 * (Real.log (χ / x₀) + 1) ^ 2 * Φ) := by
  intro L β hβ d Hc cSrc Φ hHc hc hΦ χ k m qPart x₀ hx₀ hx₀χ atχ hatχ hcont τ coeff source
    factor good hfac err hmeas herr arm hrow
  have hχ : 0 < χ := hx₀.trans_le hx₀χ
  -- the two parts of the marked kernel
  have hq : ∀ i b w, 0 ≤ qPart i b w := by
    intro i b w
    simp only [qPart]
    split_ifs
    · exact le_min (Auxiliary349.marked_nonneg L b w) (norm_nonneg _)
    · exact sub_nonneg.2 (min_le_left _ _)
  have hqsum : ∀ b w, qPart 0 b w + qPart 1 b w = markedKernel L b w := by
    intro b w
    simp only [qPart]
    simp
  have hqm : ∀ i w, Measurable (fun b => qPart i b w) := by
    intro i w
    have hl := low_meas L (d ^ (-(1/8) : ℝ)) w
    fin_cases i
    · simpa [qPart] using hl
    · have h2 := (Auxiliary349.marked_measurable L w).sub hl
      simpa [qPart, Pi.sub_def] using h2
  have hatm : AEMeasurable atχ (volume.restrict (Icc x₀ χ)) :=
    hcont.aemeasurable measurableSet_Icc
  have hgood : ∀ i s w, 0 ≤ good i s w := fun i s w => by
    show 0 ≤ cSrc * Hc ^ 4 * qPart i (atχ s) w
    exact mul_nonneg (mul_nonneg hc.le (by positivity)) (hq _ _ _)
  have hgsum : ∀ s w, good 0 s w + good 1 s w = cSrc * Hc ^ 4 * markedKernel L (atχ s) w := by
    intro s w
    show cSrc * Hc ^ 4 * qPart 0 (atχ s) w + cSrc * Hc ^ 4 * qPart 1 (atχ s) w = _
    rw [← mul_add, hqsum]
  have harm' : ∀ A x y, arm 1 A x y = ∫⁻ s in Icc x₀ χ, ENNReal.ofReal (factor s A x y *
      source s A x y * (cSrc * Hc ^ 4 * markedKernel L (atχ s) (y - x)) /
        ((cSrc * Hc ^ 4 * markedKernel L (atχ s) (y - x) + err s A x y) * χ)) :=
    fun A x y => rfl
  have harm : ∀ A x y, arm 1 A x y = ∫⁻ s in Icc x₀ χ, ENNReal.ofReal (factor s A x y *
      source s A x y * (good 0 s (y - x) + good 1 s (y - x)) /
        ((good 0 s (y - x) + good 1 s (y - x) + err s A x y) * χ)) := by
    intro A x y
    rw [harm' A x y]
    refine lintegral_congr fun s => ?_
    rw [hgsum]
  -- the interaction
  let box : Finset (Fin 6 → ℤ) := Finset.Icc (fun _ => -(L : ℤ)) (fun _ => (L : ℤ))
  have hJ0 : ∀ z ∉ box, interaction L z = 0 := by
    intro z hz
    unfold interaction
    split_ifs with h
    · exact absurd (Finset.mem_Icc.2 ⟨fun i => (abs_le.1 (h.2 i)).1,
        fun i => (abs_le.1 (h.2 i)).2⟩) hz
    · rfl
  have hJ : ∀ z, 0 ≤ interaction L z := by
    intro z
    unfold interaction
    split_ifs <;> positivity
  -- the weight and the test family
  let c : ℝ := 2 * cSrc * Hc ^ 4
  have hc0 : 0 ≤ c := by positivity
  let w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (c / s)
  have hw : Measurable w := (measurable_const.div measurable_id).ennreal_ofReal
  let μ : Measure ℝ := (volume.restrict (Icc x₀ χ)).withDensity w
  let G : ℝ → (Fin 6 → ℤ) → ℝ≥0∞ := fun s u =>
    ENNReal.ofReal (s / χ * ∑' z, interaction L z * markedKernel L (atχ (s / χ * χ)) (u - z))
  have hGm : ∀ u, AEMeasurable (fun s => G s u) μ := by
    intro u
    refine AEMeasurable.mono_ac ?_ (withDensity_absolutelyContinuous _ _)
    have e : (fun s => G s u) = fun s => ENNReal.ofReal (s / χ *
        ∑ z ∈ box, interaction L z * markedKernel L (atχ s) (u - z)) := by
      funext s
      simp only [G, div_mul_cancel₀ s hχ.ne']
      rw [tsum_eq_sum (fun z hz => by rw [hJ0 z hz, zero_mul])]
    rw [e]
    refine ((measurable_id.div_const χ).aemeasurable.mul ?_).ennreal_ofReal
    exact Finset.aemeasurable_fun_sum _ fun z _ =>
      aemeasurable_const.mul ((Auxiliary349.marked_measurable L (u - z)).comp_aemeasurable hatm)
  have hT : ∀ u, (∑' x, ENNReal.ofReal (interaction L x) * arm 1 ∅ 0 (u - x)) ≤
      ∫⁻ s, G s u ∂μ := by
    intro u
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    calc (∑' x, ENNReal.ofReal (interaction L x) * arm 1 ∅ 0 (u - x))
        ≤ ∑' x, ENNReal.ofReal (interaction L x) *
          ∫⁻ s in Icc x₀ χ, ENNReal.ofReal (c * markedKernel L (atχ s) (u - x) / χ) := by
          refine tsum_le_tsum fun x => mul_le_mul_right ?_ _
          rw [harm]
          refine setLIntegral_mono' measurableSet_Icc fun s hs => ENNReal.ofReal_le_ofReal ?_
          have hfs := hfac s hs ∅ 0 (u - x)
          have hes := herr s hs ∅ 0 (u - x)
          simp only [sub_zero] at hes ⊢
          have hg0 := hgood 0 s (u - x)
          have hg1 := hgood 1 s (u - x)
          have hgM : good 0 s (u - x) + good 1 s (u - x) ≤
              cSrc * Hc ^ 4 * markedKernel L (atχ s) (u - x) := (hgsum s (u - x)).le
          have := Aux4Split.gpr_arm_pt (F := factor s ∅ 0 (u - x)) (S := source s ∅ 0 (u - x))
            (g := good 0 s (u - x) + good 1 s (u - x)) (e := err s ∅ 0 (u - x))
            (Real.exp_pos _).le hfs
            (add_nonneg hg0 hg1) hes.1 (by linarith [hes.2, hgsum s (u - x)]) hχ hgM
          calc _ ≤ 2 * (cSrc * Hc ^ 4 * markedKernel L (atχ s) (u - x)) / χ := this
            _ = c * markedKernel L (atχ s) (u - x) / χ := by ring
      _ ≤ ∑' x, ∫⁻ s in Icc x₀ χ, ENNReal.ofReal (interaction L x) *
          ENNReal.ofReal (c * markedKernel L (atχ s) (u - x) / χ) :=
          tsum_le_tsum fun x => lintegral_const_mul_le _ _
      _ ≤ ∫⁻ s in Icc x₀ χ, ∑' x, ENNReal.ofReal (interaction L x) *
          ENNReal.ofReal (c * markedKernel L (atχ s) (u - x) / χ) :=
          Aux4Split.gpr_tsum_lintegral_le _ _
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
          have hs0 : 0 < s := hx₀.trans_le hs.1
          have hs0' := hs0.ne'
          have hsum : Summable fun z =>
              interaction L z * markedKernel L (atχ s) (u - z) * (c / χ) :=
            summable_of_ne_finset_zero (s := box) fun z hz => by rw [hJ0 z hz]; ring
          simp only [Pi.mul_apply, w, G, div_mul_cancel₀ s hχ.ne']
          rw [← ENNReal.ofReal_mul (div_nonneg hc0 hs0.le),
            show c / s * (s / χ * ∑' z, interaction L z * markedKernel L (atχ s) (u - z)) =
              ∑' z, interaction L z * markedKernel L (atχ s) (u - z) * (c / χ) by
                rw [tsum_mul_right]; field_simp,
            ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (mul_nonneg (hJ z)
              (Auxiliary349.marked_nonneg _ _ _)) (div_nonneg hc0 hχ.le)) hsum]
          refine le_of_eq (tsum_congr fun z => ?_)
          rw [← ENNReal.ofReal_mul (hJ z)]
          congr 1
          ring
  -- the dyadic blocks
  obtain ⟨K, hK1, hK2⟩ := exists_nat_pow_near ((one_le_div hx₀).2 hx₀χ) (one_lt_two : (1:ℝ) < 2)
  let rows : ℕ × Fin 2 → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ :=
    fun j A x y => ∫⁻ s in Icc (max x₀ (χ / 2 ^ j.1 / 2)) (χ / 2 ^ j.1),
      ENNReal.ofReal (factor s A x y * source s A x y / χ * good j.2 s (y - x) /
        (good 0 s (y - x) + good 1 s (y - x) + err s A x y))
  have hz : ∀ k ∈ Finset.range (K + 1), χ / 2 ^ k ∈ Icc x₀ χ := by
    intro k hk
    have hk' : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    constructor
    · have h2 : (2:ℝ) ^ k ≤ χ / x₀ := (pow_le_pow_right₀ one_le_two hk').trans hK1
      rw [le_div_iff₀ hx₀] at h2
      rw [le_div_iff₀ (by positivity)]
      linarith
    · exact div_le_self hχ.le (one_le_pow₀ one_le_two)
  have harm_le : ∀ A a x, arm 1 A a x ≤
      ∑ j ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 2)), rows j A a x := by
    intro A a x
    rw [harm, Finset.sum_product]
    refine (Aux4Split.gpr_cover hx₀ hK2 _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [Fin.sum_univ_two]
    have hsub : Icc (max x₀ (χ / 2 ^ k / 2)) (χ / 2 ^ k) ⊆ Icc x₀ χ :=
      Icc_subset_Icc (le_max_left _ _) (hz k hk).2
    have hm' : ∀ i : Fin 2, AEMeasurable (fun s => qPart i (atχ s) (x - a))
        (volume.restrict (Icc (max x₀ (χ / 2 ^ k / 2)) (χ / 2 ^ k))) := fun i =>
      ((hqm i (x - a)).comp_aemeasurable hatm).mono_measure (Measure.restrict_mono hsub le_rfl)
    let P : ℝ → ℝ := fun s => factor s A a x * source s A a x / χ * (cSrc * Hc ^ 4) /
      (good 0 s (x - a) + good 1 s (x - a) + err s A a x)
    calc _ = ∫⁻ s in Icc (max x₀ (χ / 2 ^ k / 2)) (χ / 2 ^ k),
          ENNReal.ofReal (P s * (qPart 0 (atχ s) (x - a) + qPart 1 (atχ s) (x - a))) := by
          refine lintegral_congr fun s => ?_
          congr 1
          simp only [P, good]
          exact Aux4Split.gpr_ring
      _ ≤ _ := Aux4Split.gpr_split _ P _ _ (fun s => hq _ _ _) (fun s => hq _ _ _) (hm' 0) (hm' 1)
      _ = _ := by
          congr 1 <;> refine lintegral_congr fun s => ?_ <;> congr 1 <;> simp only [P, good] <;>
            exact Aux4Split.gpr_ring'.symm
  -- the measure
  have hl : 0 ≤ Real.log (χ / x₀) := Real.log_nonneg ((one_le_div hx₀).2 hx₀χ)
  have hμ : μ univ = ENNReal.ofReal (c * Real.log (χ / x₀)) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : IntegrableOn (fun s : ℝ => c / s) (Icc x₀ χ) :=
      (continuousOn_const.div continuousOn_id fun s (hs : s ∈ Icc x₀ χ) =>
        (hx₀.trans_le hs.1).ne').integrableOn_Icc
    show ∫⁻ s in Icc x₀ χ, ENNReal.ofReal (c / s) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun s hs => div_nonneg hc0 (hx₀.trans_le hs.1).le)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx₀χ]
    simp_rw [div_eq_mul_inv c]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx₀ hχ]
  have : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.ofReal_lt_top⟩
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by norm_num [m]
  have hrowbd : ∀ j ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
      (∫⁻ p, (sourceRowRate L β (rows j) (fun z => ∑' x, ENNReal.ofReal (interaction L x) *
        arm 1 ∅ 0 (z - x)) p.1 p.2) ^ (m:ℝ) ∂rootedLaw L β) ^ (1 / (m:ℝ)) ≤
        μ univ * ENNReal.ofReal Φ := by
    intro j hj
    have hk := (Finset.mem_product.1 hj).1
    refine Aux4Split.gpr_norm_le (rows j) μ G _ _ hm1 hT hGm ?_
    refine (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun s hs => ?_))
    have hv : s / χ ∈ Icc (d ^ k) 1 :=
      ⟨by rw [le_div_iff₀ hχ]; exact hs.1, (div_le_one hχ).2 hs.2⟩
    have := hrow (χ / 2 ^ j.1) (hz j.1 hk) (s / χ) hv j.2
    simp only [← ENNReal.rpow_natCast] at this
    exact this
  have hKl : (K:ℝ) ≤ 2 * Real.log (χ / x₀) := by
    have := Real.log_le_log (by positivity) hK1
    rw [Real.log_pow] at this
    have := Real.log_two_gt_d9
    have : (0:ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith
  simp_rw [← ENNReal.rpow_natCast]
  calc _ ≤ ∑ j ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
        ∑ _u ∈ ({()} : Finset Unit),
        (∫⁻ p, (sourceRowRate L β (rows j) (fun z => ∑' x, ENNReal.ofReal (interaction L x) *
          arm 1 ∅ 0 (z - x)) p.1 p.2) ^ (m:ℝ) ∂rootedLaw L β) ^ (1 / (m:ℝ)) :=
        Auxiliary2110.sourceRowNorm_le_sum hm1 _ ({()} : Finset Unit) rows
          (fun _ => fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm 1 ∅ 0 (z - x))
          harm_le (fun u => by simp)
    _ ≤ ∑ j ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
        ∑ _u ∈ ({()} : Finset Unit),
        μ univ * ENNReal.ofReal Φ :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun _ _ => hrowbd j hj
    _ = (((K + 1) * 2 : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal (c * Real.log (χ / x₀)) * ENNReal.ofReal Φ) := by
        rw [hμ]
        simp [Finset.sum_const, Finset.card_product]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hc0 hl), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hD : 0 ≤ cSrc * Hc ^ 4 * Φ := by positivity
        have h1 : ((K:ℝ) + 1) * Real.log (χ / x₀) ≤ 2 * (Real.log (χ / x₀) + 1) ^ 2 := by nlinarith
        push_cast
        calc ((K:ℝ) + 1) * 2 * (c * Real.log (χ / x₀) * Φ)
            = 4 * (((K:ℝ) + 1) * Real.log (χ / x₀)) * (cSrc * Hc ^ 4 * Φ) := by
              simp only [c]; ring
          _ ≤ 4 * (2 * (Real.log (χ / x₀) + 1) ^ 2) * (cSrc * Hc ^ 4 * Φ) := by gcongr
          _ = _ := by ring

end Auxiliary2620
end Z6
