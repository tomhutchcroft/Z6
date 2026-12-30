module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec2
public import Z6.Proofs.EntryEarlyWindowExplorationRateAndRefinementOfInputsAux
import Z6.Assembly.PhiBounds
import Z6.External.YoungConvolution
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.TwoPointDerivPivotalAux
import Z6.Proofs.ExplorationRateHighPart

/-!
# Early-window exploration: crude rate bound

Restore the deleted cluster at the terminal intensity, use Young's inequality with the normalized
two-point function, then the early tree norm.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary2622

private abbrev Site := Fin 6 → ℤ

/-- Scaled counting norm for a nonnegative extended-valued test, with `X = ξ⁶`. -/
private noncomputable def aux38_scaled (X : ℝ≥0∞) (p : ℝ) (f : Site → ℝ≥0∞) : ℝ≥0∞ :=
  X ^ (1 - p⁻¹) * eLpNorm f (ENNReal.ofReal p) Measure.count

private theorem aux38_scaled_real {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    {p : ℝ} (hp : 0 < p) {f : Site → ℝ≥0∞} (hf : ∀ x, f x < ⊤) :
    aux38_scaled (ENNReal.ofReal (corrLength L β ^ 6)) p f =
      scaledNorm L β (ENNReal.ofReal p) (fun x => (f x).toReal) := by
  have he : eLpNorm (fun x => (f x).toReal) (ENNReal.ofReal p) Measure.count =
      eLpNorm f (ENNReal.ofReal p) Measure.count := by
    refine eLpNorm_congr_eNorm_ae .of_discrete .of_discrete (Eventually.of_forall fun x => ?_)
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hf x).ne, eNorm_eq_self]
  unfold aux38_scaled scaledNorm
  rw [he, ENNReal.toReal_ofReal hp.le, ENNReal.ofReal_rpow_of_pos (pow_pos hξ 6),
    ← Real.rpow_natCast, ← Real.rpow_mul hξ.le]
  norm_num

private theorem aux38_scaled_one (X : ℝ≥0∞) (f : Site → ℝ≥0∞) :
    aux38_scaled X 1 f = ∑' x, f x := by
  simp [aux38_scaled, eLpNorm_one_eq_lintegral_eNorm, AEStronglyMeasurable.of_discrete,
    lintegral_count]

private theorem aux38_scaled_young (X : ℝ≥0∞) (hX₀ : X ≠ 0) (hXtop : X ≠ ⊤)
    {s p r : ℝ} (hs : 1 ≤ s) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (he : s⁻¹ + p⁻¹ = 1 + r⁻¹) (f g : Site → ℝ≥0∞) :
    aux38_scaled X r (f ⋆ᵣ₊ g) ≤ aux38_scaled X s f * aux38_scaled X p g := by
  unfold aux38_scaled
  simp only [Auxiliary343.eLpNorm_enn_eq _ .of_discrete (lt_of_lt_of_le zero_lt_one hs),
    Auxiliary343.eLpNorm_enn_eq _ .of_discrete (lt_of_lt_of_le zero_lt_one hp),
    Auxiliary343.eLpNorm_enn_eq _ .of_discrete (lt_of_lt_of_le zero_lt_one hr),
    lintegral_count, Auxiliary523.conv_eq]
  refine (mul_le_mul_right (young_tsum_le hs hp hr (by simpa only [one_div] using he) f g) _).trans_eq ?_
  rw [show 1 - r⁻¹ = (1 - s⁻¹) + (1 - p⁻¹) by linarith,
    ENNReal.rpow_add _ _ hX₀ hXtop]
  ac_rfl

-- At moment order one the full two-point function gives a pointwise majorant.
private theorem aux38_restore {L : ℕ} {β βy : ℝ≥0}
    (hχ : 0 < chiReal L β) (hy : βy ≤ β) (g : Site → ℝ≥0∞) (C : Set Site) (w : Site) :
    explorationRate L βy g C w ≤ ENNReal.ofReal (chiReal L β) *
      testedSum ((fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊
        ((fun x => ENNReal.ofReal (normalizedTwoPoint L β x)) ⋆ᵣ₊ g)) C w := by
  let J := fun x => ENNReal.ofReal (interaction L x)
  let μ := fun x => ENNReal.ofReal (normalizedTwoPoint L β x)
  let χ := ENNReal.ofReal (chiReal L β)
  have hτ (x : Site) : twoPoint L β x = χ * μ x := by
    dsimp [χ, μ]
    rw [← ENNReal.ofReal_mul hχ.le, normalizedTwoPoint, mul_div_cancel₀ _ hχ.ne',
      ENNReal.ofReal_toReal (twoPoint_ne_top _ _ _)]
  unfold explorationRate
  by_cases hC : C.Finite
  · lift C to Finset Site using hC
    rw [finLift_coe]
    let F := μ ⋆ᵣ₊ g
    have hinner (i : Site) :
        (∑' v, twoPoint L β (v - i) * g (v - w)) = χ * F (i - w) := by
      rw [show F (i - w) = (μ ⋆ᵣ₊ g) (i - w) from rfl, Auxiliary523.conv_eq',
        ← ENNReal.tsum_mul_left]
      refine ((Equiv.addRight w).tsum_eq
        (fun v => twoPoint L β (v - i) * g (v - w))).symm.trans (tsum_congr fun v => ?_)
      change twoPoint L β (v + w - i) * g (v + w - w) =
        χ * (μ (i - w - v) * g v)
      rw [add_sub_cancel_right]
      rw [show v + w - i = -(i - w - v) by abel, twoPoint_neg, hτ, mul_assoc]
    refine le_trans (b := ∑' i : {i : Site // i ∉ C},
      ENNReal.ofReal (attachWeight L C i) * (χ * F (i.1 - w))) ?_ ?_
    · refine tsum_le_tsum fun i => mul_le_mul_right ?_ _
      rw [← hinner]
      refine tsum_le_tsum fun v => mul_le_mul_left ?_ _
      exact (Auxiliary227.twoPointOff_le_twoPoint L βy C i v).trans
        (Auxiliary817.twoPoint_mono_intensity L hy (v - i))
    have hattach (i : Site) : ENNReal.ofReal (attachWeight L C i) =
        ∑' x : (C : Set Site), J (i - x) := by
      rw [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg _ _)]
      exact (Finset.tsum_subtype C (fun x => J (i - x))).symm
    simp_rw [mul_left_comm _ χ, ENNReal.tsum_mul_left]
    apply mul_le_mul_right
    refine le_trans (b := ∑' i : Site, ENNReal.ofReal (attachWeight L C i) * F (i - w))
      (CompleteLattice.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun _ _ => zero_le) (fun _ => le_rfl) CompleteLattice.summable) ?_
    simp_rw [hattach, ← ENNReal.tsum_mul_right]
    rw [tsum_comm, testedSum]
    refine le_of_eq (tsum_congr fun x => ?_)
    change (∑' i, J (i - x.1) * F (i - w)) = (J ⋆ᵣ₊ F) (x.1 - w)
    rw [Auxiliary523.conv_eq]
    refine ((Equiv.subLeft x.1).tsum_eq (fun i => J (i - x.1) * F (i - w))).symm.trans
      (tsum_congr fun i => ?_)
    change ENNReal.ofReal (interaction L (x.1 - i - x.1)) * F (x.1 - i - w) =
      ENNReal.ofReal (interaction L i) * F (x.1 - w - i)
    rw [show x.1 - i - x.1 = -i by abel, Bridge.interaction_neg, sub_right_comm]
  · simp [finLift, hC]

private theorem aux38_phi_sq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {q P d : ℝ} (hq : 2 < q)
    (hP : 0 < P) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hi : Integrable (fun θ => phi L β θ ^ q) (nuMeasure L β))
    (hu : (∫ θ, phi L β θ ^ q ∂nuMeasure L β) ≤ P * (1 + (Real.log (1 / d)) ^ 4)) :
    eLpNorm (phi L β) (ENNReal.ofReal q) (nuMeasure L β) ^ 2 ≤
      ENNReal.ofReal (24 * (1 + 2 * P) * d⁻¹) := by
  have hq₀ : 0 < q := by linarith
  have hq' := (ENNReal.ofReal_pos.mpr hq₀).ne'
  have hφ (θ : UnitAddTorus (Fin 6)) := (phi_bounds hL hβ θ).1
  have hmem : MemLp (phi L β) (ENNReal.ofReal q) (nuMeasure L β) := by
    apply (integrable_norm_rpow_iff (Auxiliary215.continuous_phi hβ).aestronglyMeasurable hq'
      ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_of_nonneg (hφ _), ENNReal.toReal_ofReal hq₀.le] using hi
  let I := ∫ θ, phi L β θ ^ q ∂nuMeasure L β
  have hI : 0 ≤ I := integral_nonneg fun θ => Real.rpow_nonneg (hφ θ) _
  have hd' : 1 ≤ 1 / d := (le_div_iff₀ hd).mpr (by simpa using hd₁)
  have hpow := Real.pow_div_factorial_le_exp (Real.log (1 / d)) (Real.log_nonneg hd') 4
  rw [Real.exp_log (by positivity)] at hpow
  norm_num [Nat.factorial] at hpow
  have hI' : I ≤ 24 * (1 + 2 * P) * d⁻¹ := by
    have hlog : Real.log (1 / d) ^ 4 ≤ 24 * d⁻¹ := by
      rw [one_div, Real.log_inv, neg_pow, show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul]
      linarith
    have hd'' : 1 ≤ d⁻¹ := by simpa only [one_div] using hd'
    unfold I
    calc
      _ ≤ P * (1 + Real.log (1 / d) ^ 4) := hu
      _ ≤ P * (1 + 24 * d⁻¹) := by gcongr
      _ ≤ _ := by nlinarith
  have hbig : 1 ≤ 24 * (1 + 2 * P) * d⁻¹ := by
    have hd'' : 1 ≤ d⁻¹ := by simpa only [one_div] using hd'
    exact one_le_mul_of_one_le_of_one_le (by linarith) hd''
  rw [hmem.eLpNorm_eq_integral_rpow_norm hq' ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hq₀.le, Real.norm_of_nonneg (hφ _)]
  change ENNReal.ofReal (I ^ q⁻¹) ^ 2 ≤ _
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hI _), ← Real.rpow_natCast (I ^ q⁻¹),
    ← Real.rpow_mul hI]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow hI hI' (by positivity)).trans ?_
  have he : q⁻¹ * (2 : ℕ) ≤ (1 : ℝ) := by
    rw [← div_eq_inv_mul, div_le_iff₀ hq₀]
    push_cast
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le hbig he).trans_eq (Real.rpow_one _)

/-- Young exponents with the tree exponent `2r ∈ (3, 4]` and `1 ≤ s < 3/2`. -/
theorem crude_exponents {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) :
    ∃ r s : ℝ, 3 / 2 < r ∧ r ≤ 2 ∧ 1 ≤ s ∧ s < 3 / 2 ∧
      s⁻¹ + p⁻¹ = 1 + r⁻¹ := by
  have hp₀ : 0 < p := by linarith
  have ha : (1 / 2 : ℝ) ≤ p⁻¹ := by
    rw [← one_div, le_div_iff₀ hp₀]
    linarith
  have hb : p⁻¹ < 1 := by rw [← one_div, div_lt_one hp₀]; exact hp
  let w := (max (1 / 2 : ℝ) (p⁻¹ - 1 / 3) + 2 / 3) / 2
  have hw1 : max (1 / 2 : ℝ) (p⁻¹ - 1 / 3) < w := by
    have : max (1 / 2 : ℝ) (p⁻¹ - 1 / 3) < 2 / 3 := max_lt (by norm_num) (by linarith)
    simp only [w]; linarith
  have hw2 : w < 2 / 3 := by
    have : max (1 / 2 : ℝ) (p⁻¹ - 1 / 3) < 2 / 3 := max_lt (by norm_num) (by linarith)
    simp only [w]; linarith
  have hm1 := le_max_left (1 / 2 : ℝ) (p⁻¹ - 1 / 3)
  have hm2 := le_max_right (1 / 2 : ℝ) (p⁻¹ - 1 / 3)
  let u := min p⁻¹ w
  have hu₁ : (1 / 2 : ℝ) ≤ u := le_min ha (by linarith)
  have hu₂ : u < 2 / 3 := lt_of_le_of_lt (min_le_right _ _) hw2
  have hu₃ : u ≤ p⁻¹ := min_le_left _ _
  have hu₄ : p⁻¹ - 1 / 3 < u := lt_min (by linarith) (by linarith)
  have hu₀ : 0 < u := by linarith
  let v := 1 + u - p⁻¹
  have hv₁ : (2 / 3 : ℝ) < v := by simp only [v]; linarith
  have hv₂ : v ≤ 1 := by simp only [v]; linarith
  have hv₀ : 0 < v := by linarith
  refine ⟨u⁻¹, v⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← one_div, lt_div_iff₀ hu₀]; linarith
  · rw [← one_div, div_le_iff₀ hu₀]; linarith
  · rw [← one_div, le_div_iff₀ hv₀]; linarith
  · rw [← one_div, div_lt_iff₀ hv₀]; linarith
  · simp only [inv_inv, v]
    ring

/-- The crude rate bound at one intensity, with `d = j`. -/
theorem crude_point {L : ℕ} (hL : 1 ≤ L) {β βy : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hy : βy ≤ β) (hχ : 0 < chiReal L β) (hξ : 0 < corrLength L β)
    {d m q Ct P K : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hCt : 0 < Ct) (hP : 0 < P)
    {r s : ℝ} (hr₁ : 3 / 2 < r) (hs₁ : 1 ≤ s) (hrs : s⁻¹ + (q / 2)⁻¹ = 1 + r⁻¹)
    (hq : 1 ≤ q / 2)
    (tree : ∀ f : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, f x < ⊤) →
      eLpNorm (fun z : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum f z.1 z.2) (ENNReal.ofReal m)
          (rootedLaw L β) ≤
        ENNReal.ofReal (Ct * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal (2 * r)) (nuMeasure L β)) ^ 2 *
          scaledNorm L β (ENNReal.ofReal (2 * r / 2)) (fun x => (f x).toReal))
    (hφint : Integrable (fun θ => phi L β θ ^ (2 * r)) (nuMeasure L β))
    (hφle : (∫ θ, phi L β θ ^ (2 * r) ∂nuMeasure L β) ≤ P * (1 + (Real.log (1 / d)) ^ 4))
    (hμs : scaledNorm L β (ENNReal.ofReal s) (normalizedTwoPoint L β) ≤ ENNReal.ofReal (K / d))
    (g : (Fin 6 → ℤ) → ℝ≥0∞) (hmass : (∑' x, g x) < ⊤) :
    eLpNorm (fun z : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => explorationRateNorm L βy β g z.1 z.2)
        (ENNReal.ofReal m) (rootedLaw L β) ≤
      ENNReal.ofReal (Ct * (24 * (1 + 2 * P)) * K * d ^ (-2 : ℝ)) *
        scaledNorm L β (ENNReal.ofReal (q / 2)) (fun x => (g x).toReal) := by
  set p := q / 2 with hpdef
  have hp₀ : 0 < p := by linarith
  have hr : 1 ≤ r := by linarith
  have hr₀ : 0 < r := by linarith
  have hφ := aux38_phi_sq hL hβ (show 2 < 2 * r by linarith) hP hd hd₁ hφint hφle
  let X := ENNReal.ofReal (corrLength L β ^ 6)
  have hX₀ : X ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hξ 6)).ne'
  have hXtop : X ≠ ⊤ := ENNReal.ofReal_ne_top
  let J : Site → ℝ≥0∞ := fun x => ENNReal.ofReal (interaction L x)
  let μ : Site → ℝ≥0∞ := fun x => ENNReal.ofReal (normalizedTwoPoint L β x)
  let f := J ⋆ᵣ₊ (μ ⋆ᵣ₊ g)
  have hJ : ∑' x, J x = 1 := by
    dsimp [J]
    rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]
  have hμ : ∑' x, μ x = 1 := by
    dsimp [μ]
    rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L β)
      (summable_normalizedTwoPoint hβ), tsum_normalizedTwoPoint hβ, ENNReal.ofReal_one]
  have hgfin (x : Site) : g x < ⊤ := (le_tsum g x).trans_lt hmass
  have hffin (x : Site) : f x < ⊤ := by
    refine (le_tsum f x).trans_lt ?_
    simpa only [f, Auxiliary523.tsum_conv, hJ, hμ, one_mul] using hmass
  have hμreal : (fun x => (μ x).toReal) = normalizedTwoPoint L β :=
    funext fun x => ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg L β x)
  have hμs' : aux38_scaled X s μ ≤ ENNReal.ofReal (K / d) := by
    rw [aux38_scaled_real hξ (by linarith) (fun _ => ENNReal.ofReal_lt_top), hμreal]
    exact hμs
  have hf : aux38_scaled X r f ≤ ENNReal.ofReal (K / d) * aux38_scaled X p g := by
    have h := aux38_scaled_young X hX₀ hXtop le_rfl hr hr (by simp) J (μ ⋆ᵣ₊ g)
    rw [aux38_scaled_one, hJ, one_mul] at h
    exact h.trans ((aux38_scaled_young X hX₀ hXtop hs₁ hq hr hrs μ g).trans
      (mul_le_mul' hμs' le_rfl))
  let Hf := fun z : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum f z.1 z.2
  have htree : eLpNorm Hf (ENNReal.ofReal m) (rootedLaw L β) ≤
      ENNReal.ofReal (Ct * chiReal L β ^ 2 / corrLength L β ^ 6) *
        (eLpNorm (phi L β) (ENNReal.ofReal (2 * r)) (nuMeasure L β)) ^ 2 *
        aux38_scaled X r f := by
    rw [aux38_scaled_real hξ hr₀ hffin]
    simpa only [Hf, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using tree f hffin
  let χ := chiReal L β
  let a := ENNReal.ofReal (corrLength L β ^ 6 / χ ^ 2)
  have hχ₀ : χ ≠ 0 := hχ.ne'
  have hξ₀ : corrLength L β ≠ 0 := hξ.ne'
  have hχenn : ENNReal.ofReal χ = susceptibility L β := by
    change ENNReal.ofReal (chiReal L β) = _
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hnormal : X / susceptibility L β ^ 3 * ENNReal.ofReal χ = a := by
    change ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 3 * ENNReal.ofReal χ =
      ENNReal.ofReal (corrLength L β ^ 6 / χ ^ 2)
    rw [← hχenn, ← ENNReal.ofReal_pow (show 0 ≤ χ from hχ.le),
      ← ENNReal.ofReal_div_of_pos (pow_pos (show 0 < χ from hχ) 3),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hχ₀]
  let rate := fun z : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => explorationRateNorm L βy β g z.1 z.2
  have hrate : eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤
      a * eLpNorm Hf (ENNReal.ofReal m) (rootedLaw L β) := by
    rw [← eLpNorm_const_mul_ennreal (Auxiliary343.aestronglyMeasurable_rootedLaw L β Hf)]
    refine eLpNorm_mono_eNorm (Auxiliary343.aestronglyMeasurable_rootedLaw L β _) fun z => ?_
    simp only [eNorm_eq_self, rate, Hf, explorationRateNorm]
    have h := mul_le_mul_right (aux38_restore hχ hy g z.1 z.2) (X / susceptibility L β ^ 3)
    rwa [← mul_assoc, hnormal] at h
  have hcancel : a * ENNReal.ofReal (Ct * χ ^ 2 / corrLength L β ^ 6) = ENNReal.ofReal Ct := by
    change ENNReal.ofReal (corrLength L β ^ 6 / χ ^ 2) * _ = _
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hχ₀, hξ₀]
  change eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤ _
  rw [← aux38_scaled_real hξ hp₀ hgfin]
  refine hrate.trans ((mul_le_mul_right htree a).trans ?_)
  rw [← mul_assoc, ← mul_assoc, hcancel]
  refine (mul_le_mul' (mul_le_mul_right hφ _) hf).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hCt.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [show (-2 : ℝ) = ((-1 : ℝ) * (2 : ℕ)) by norm_num, Real.rpow_mul_natCast hd.le,
    Real.rpow_neg_one]
  field_simp

theorem scaledNorm_one_mu {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    scaledNorm L β (ENNReal.ofReal 1) (normalizedTwoPoint L β) ≤ 1 := by
  unfold scaledNorm
  rw [ENNReal.ofReal_one, ENNReal.toReal_one, inv_one, sub_self, mul_zero, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul, eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count]
  have h : ∑' x, ‖normalizedTwoPoint L β x‖ₑ = ENNReal.ofReal (∑' x, normalizedTwoPoint L β x) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L β)
      (summable_normalizedTwoPoint hβ)]
    exact tsum_congr fun x => Real.eNorm_of_nonneg (normalizedTwoPoint_nonneg L β x)
  rw [h, tsum_normalizedTwoPoint hβ, ENNReal.ofReal_one]

/-- The crude rate bound on the early window: rate ≤ C j⁻² ‖g‖_(q/2). -/
theorem crude (Klook : ℝ) (hK : 0 ≤ Klook) (hco : CoarseFacts) (hT3 : T3Prop Klook)
    (hT6 : T6Prop Klook) (m : ℝ) (hm : 1 ≤ m) (q : ℝ) (hq2 : 2 < q) (hq4 : q ≤ 4) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ β : ℝ≥0, Win Klook L β →
      ∀ βy : ℝ≥0, βy ≤ β → ∀ g : (Fin 6 → ℤ) → ℝ≥0∞, (∑' x, g x) < ⊤ →
      eLpNorm (fun z : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => explorationRateNorm L βy β g z.1 z.2)
          (ENNReal.ofReal m) (rootedLaw L β) ≤
        ENNReal.ofReal (C * entryJ L ^ (-2 : ℝ)) *
          scaledNorm L β (ENNReal.ofReal (q / 2)) (fun x => (g x).toReal) := by
  obtain ⟨r, s, hr₁, hr₂, hs₁, hs₂, hrs⟩ := crude_exponents (p := q / 2) (by linarith) (by linarith)
  obtain ⟨Ct, hCt, Lt, -, tree⟩ := hT6 m hm (2 * r) (by linarith) (by linarith)
  obtain ⟨C3, hC3, late⟩ := hT3
  obtain ⟨P, hP, Lp, -, lateq⟩ := late (2 * r) (by linarith)
  obtain ⟨c, hc, Lw, hLw, facts⟩ := window_facts Klook hK hco
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  obtain ⟨K, hK0, hKμ⟩ : ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, Lw ≤ L → max Lp Lt ≤ L →
      ∀ β : ℝ≥0, Win Klook L β →
      scaledNorm L β (ENNReal.ofReal s) (normalizedTwoPoint L β) ≤
        ENNReal.ofReal (K / entryJ L) := by
    rcases hs₁.lt_or_eq with hs | hs
    · refine ⟨(1 + continuumC4 / c) +
        2 * (s * (1 / (s - 1) + 1 / (3 / 2 - s))) ^ (1 / s) * (1 + 25 * C3), by positivity, ?_⟩
      intro L hL hL' β hw
      obtain ⟨hL1, hj, hj1, hH, hhalf, hβ2, hχ1, hξ, -, -, hcl, -⟩ := facts L hL β hw
      obtain ⟨-, -, -, hlamf⟩ := Auxiliary269.stopped_facts hL1 hw.1 hhalf
      have hweak := (lateq L ((le_max_left _ _).trans hL') β hw.1 hw.2.1 hw.2.2).1
      have hw' : latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)) ^ 3 ≤
          ENNReal.ofReal (25 * C3 / entryJ L) := by
        refine hweak.trans (ENNReal.ofReal_le_ofReal ?_)
        have h4 := log_pow_four_le hj hj1
        have h1 : 1 ≤ 1 / entryJ L := by rw [le_div_iff₀ hj]; linarith
        have : 25 * C3 / entryJ L = C3 * (1 / entryJ L) + C3 * (24 / entryJ L) := by ring
        rw [this]
        have : 24 / entryJ L = 24 * (1 / entryJ L) := by ring
        nlinarith
      exact mu_scaled_le hw.1 hξ hχ1 hβ2 hc hj hj1 hcl hlamf (by positivity) hw' hs hs₂
    · refine ⟨1, one_pos, ?_⟩
      intro L hL hL' β hw
      obtain ⟨-, hj, hj1, -⟩ := facts L hL β hw
      rw [← hs]
      refine (scaledNorm_one_mu hw.1).trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hj]; linarith)
  refine ⟨Ct * (24 * (1 + 2 * P)) * K, by positivity, max Lw (max Lp Lt), hLw.trans (le_max_left _ _),
    ?_⟩
  intro L hL β hw βy hy g hmass
  have hLw' : Lw ≤ L := (le_max_left _ _).trans hL
  have hL' : max Lp Lt ≤ L := (le_max_right _ _).trans hL
  obtain ⟨hL1, hj, hj1, -, hhalf, -, hχ1, hξ, -⟩ := facts L hLw' β hw
  obtain ⟨-, hφint, hφle⟩ := lateq L ((le_max_left _ _).trans hL') β hw.1 hw.2.1 hw.2.2
  have htree := tree L ((le_max_right _ _).trans hL') β hw.1 hw.2.1 hw.2.2
  have hres := crude_point (m := m) (q := q) hL1 hw.1 hy (by linarith) hξ hj hj1 hCt hP hr₁ hs₁ hrs
    (by linarith) (fun f hf => htree f hf) hφint hφle (hKμ L hLw' hL' β hw) g hmass
  refine hres.trans_eq ?_
  congr 2

theorem tsum_lt_top_of_class {g : (Fin 6 → ℤ) → ℝ≥0∞} {Z : ℝ} {X : ℝ≥0∞}
    (hg : eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + X ≤ ENNReal.ofReal Z) :
    (∑' x, g x) < ⊤ := by
  have hg1 : eLpNorm g 1 Measure.count < ⊤ :=
    lt_of_le_of_lt (le_trans (le_trans le_self_add le_self_add) hg) ENNReal.ofReal_lt_top
  simpa [eLpNorm_one_eq_lintegral_eNorm, AEStronglyMeasurable.of_discrete, lintegral_count]
    using hg1

theorem high_part (Klook : ℝ) (hK : 0 ≤ Klook) (hco : CoarseFacts) (hT3 : T3Prop Klook)
    (hT6 : T6Prop Klook) (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 3 < q₀) (hq₄ : q₀ ≤ 4)
    (B : ℝ) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ β : ℝ≥0, Win Klook L β →
      ∀ βy : ℝ≥0, βy ≤ β → ∀ g : (Fin 6 → ℤ) → ℝ≥0∞, (∑' x, g x) < ⊤ →
      eLpNorm (fun z : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => explorationRateNorm L βy β
          (fun x => if ENNReal.ofReal (entryJ L ^ (-B) *
              (scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal)).toReal *
              corrLength L β ^ (-(6 : ℝ))) < g x then g x else 0) z.1 z.2)
          (ENNReal.ofReal m) (rootedLaw L β) ≤
        ENNReal.ofReal (C * entryJ L ^ (B * (q₀ / 2) / 3 - 2)) *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) := by
  set p := q₀ / 2 with hpdef
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = 3 * p / (p + 3) := ⟨_, rfl⟩
  have hp0 : 0 < p := by linarith
  have hr1 : 1 < r := by
    rw [hrdef, lt_div_iff₀ (by linarith)]; linarith
  have hr0 : 0 < r := by linarith
  have hr6 : r ≤ 6 / 5 := by
    rw [hrdef, div_le_iff₀ (by linarith)]; linarith
  have hrp : r < p := by
    rw [hrdef, div_lt_iff₀ (by linarith)]; nlinarith
  have hrel : 3 * (p - r) = p * r := by
    rw [hrdef]; field_simp; ring
  obtain ⟨C, hC, L₀, hL₀1, hcr⟩ := crude Klook hK hco hT3 hT6 m hm (2 * r) (by linarith)
    (by linarith)
  obtain ⟨c, -, Lw, -, facts⟩ := window_facts Klook hK hco
  refine ⟨C, hC, max L₀ Lw, hL₀1.trans (le_max_left _ _), ?_⟩
  intro L hL β hw βy hy g hmass
  obtain ⟨-, hd, -, -, -, -, -, hξ, -⟩ := facts L ((le_max_right _ _).trans hL) β hw
  set N := scaledNorm L β (ENNReal.ofReal p) (fun x => (g x).toReal) with hN
  set h : ℝ := entryJ L ^ (-B) * N.toReal * corrLength L β ^ (-(6 : ℝ)) with hh
  set ghi := fun x => if ENNReal.ofReal h < g x then g x else 0 with hghi
  have hle : ∀ x, ghi x ≤ g x := fun x => by
    by_cases hx : ENNReal.ofReal h < g x
    · simp only [ghi, hx, ↓reduceIte, le_refl]
    · simp only [ghi, hx, ↓reduceIte, zero_le]
  have hmass' : (∑' x, ghi x) < ⊤ := (tsum_le_tsum hle).trans_lt hmass
  have hcr' := hcr L ((le_max_left _ _).trans hL) β hw βy hy ghi hmass'
  have hscaled : scaledNorm L β (ENNReal.ofReal (2 * r / 2)) (fun x => (ghi x).toReal) ≤
      ENNReal.ofReal (entryJ L ^ (B * p / 3)) * N := by
    have key := Auxiliary2992.aux39_scaled (corrLength L β) (entryJ L) p r B hξ hd hr0 hrp hrel g
    have h2 : 2 * r / 2 = r := by ring
    rw [h2]
    simpa only [scaledNorm, ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal hp0.le, ghi, h,
      N] using key
  refine hcr'.trans ?_
  calc ENNReal.ofReal (C * entryJ L ^ (-2 : ℝ)) *
        scaledNorm L β (ENNReal.ofReal (2 * r / 2)) (fun x => (ghi x).toReal)
      ≤ ENNReal.ofReal (C * entryJ L ^ (-2 : ℝ)) *
        (ENNReal.ofReal (entryJ L ^ (B * p / 3)) * N) := by gcongr
    _ = ENNReal.ofReal (C * entryJ L ^ (B * p / 3 - 2)) * N := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub hd,
          Real.rpow_neg hd.le, div_eq_mul_inv]
        congr 2
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring

end Auxiliary2622
end Z6
