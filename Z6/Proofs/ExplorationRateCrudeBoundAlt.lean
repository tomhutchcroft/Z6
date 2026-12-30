module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Defs.EntryStanding
import Z6.Assembly.PhiBounds
import Z6.External.YoungConvolution
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.TwoPointDerivPivotalAux

/-!
# Crude normalized exploration rate

Restore the deleted cluster at the terminal intensity. Use Young's inequality with the normalized
two-point function before applying the unrefined tree norm.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary2992

private abbrev Site := Fin 6 → ℤ

-- Choose the output exponent for Young so that the tree sees an exponent above three.
private theorem aux38_exponents {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) :
    ∃ r s : ℝ, 3 / 2 < r ∧ r ≤ 2 ∧ 1 ≤ s ∧ s ≤ 3 / 2 ∧
      s⁻¹ + p⁻¹ = 1 + r⁻¹ := by
  have hp₀ : 0 < p := by linarith
  have ha : (1 / 2 : ℝ) ≤ p⁻¹ := by
    rw [← one_div, le_div_iff₀ hp₀]
    linarith
  have hb : p⁻¹ < 1 := by rw [← one_div, div_lt_one hp₀]; exact hp
  let u := max (1 / 2 : ℝ) (p⁻¹ - 1 / 3)
  have hu₁ : (1 / 2 : ℝ) ≤ u := le_max_left _ _
  have hu₂ : u < 2 / 3 := max_lt (by norm_num) (by linarith)
  have hu₀ : 0 < u := by linarith
  let v := 1 + u - p⁻¹
  have hv₁ : (2 / 3 : ℝ) ≤ v := by
    have := le_max_right (1 / 2 : ℝ) (p⁻¹ - 1 / 3)
    change p⁻¹ - 1 / 3 ≤ u at this
    unfold v
    linarith
  have hv₂ : v ≤ 1 := by
    have hu : u ≤ p⁻¹ := max_le ha (by linarith)
    unfold v
    linarith
  have hv₀ : 0 < v := by linarith
  refine ⟨u⁻¹, v⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← one_div, lt_div_iff₀ hu₀]; linarith
  · rw [← one_div, div_le_iff₀ hu₀]; linarith
  · rw [← one_div, le_div_iff₀ hv₀]; linarith
  · rw [← one_div, div_le_iff₀ hv₀]; linarith
  · simp only [inv_inv, v]
    ring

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

private theorem aux38_scaled_pow {X : ℝ≥0∞} (hX₀ : X ≠ 0) (hXtop : X ≠ ⊤)
    {p : ℝ} (hp : 0 < p) (f : Site → ℝ≥0∞) :
    aux38_scaled X p f ^ p = X⁻¹ * ∑' x, (X * f x) ^ p := by
  unfold aux38_scaled
  rw [Auxiliary343.eLpNorm_enn_eq _ .of_discrete hp, lintegral_count,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one,
    show (1 - p⁻¹) * p = p - 1 by field_simp,
    ENNReal.rpow_sub _ _ hX₀ hXtop, ENNReal.rpow_one, div_eq_mul_inv]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.tsum_mul_left]
  ac_rfl

private theorem aux38_scaled_interpolate {X : ℝ≥0∞} (hX₀ : X ≠ 0) (hXtop : X ≠ ⊤)
    {s : ℝ} (hs₁ : 1 ≤ s) (hs₂ : s ≤ 3 / 2) (f : Site → ℝ≥0∞) :
    aux38_scaled X s f ^ s ≤
      aux38_scaled X 1 f + aux38_scaled X (3 / 2) f ^ (3 / 2 : ℝ) := by
  rw [← ENNReal.rpow_one (aux38_scaled X 1 f),
    aux38_scaled_pow hX₀ hXtop (lt_of_lt_of_le zero_lt_one hs₁),
    aux38_scaled_pow hX₀ hXtop zero_lt_one,
    aux38_scaled_pow hX₀ hXtop (by norm_num : (0 : ℝ) < 3 / 2), ← mul_add,
    ← tsum_add]
  refine mul_le_mul_right (tsum_le_tsum fun x => ?_) _
  by_cases hx : X * f x ≤ 1
  · exact (ENNReal.rpow_le_rpow_of_exponent_ge hx hs₁).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hs₂).trans le_add_self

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

private theorem aux38_kernel_bound {X : ℝ≥0∞} (hX₀ : X ≠ 0) (hXtop : X ≠ ⊤)
    {s U d : ℝ} (hs₁ : 1 ≤ s) (hs₂ : s ≤ 3 / 2)
    (hU : 0 < U) (hd : 0 < d) (hd₁ : d ≤ 1) {μ : Site → ℝ≥0∞}
    (hμ₁ : ∑' x, μ x = 1)
    (hμ : aux38_scaled X (3 / 2) μ ^ 3 ≤ ENNReal.ofReal (U * d ^ (-3 : ℝ))) :
    aux38_scaled X s μ ≤ ENNReal.ofReal (2 * ((1 + U) * d⁻¹) ^ 2) := by
  let B := (1 + U) * d⁻¹
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith)
    (by rwa [← one_div, le_div_iff₀ hd, one_mul])
  have hB₀ : 0 ≤ B := by linarith
  have hB₁ : 1 ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hB
  have hμB : aux38_scaled X (3 / 2) μ ≤ ENNReal.ofReal B := by
    apply le_of_not_gt
    intro hlt
    have hcube := ENNReal.rpow_lt_rpow hlt (by norm_num : (0 : ℝ) < (3 : ℕ))
    rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast] at hcube
    apply hcube.not_ge
    refine hμ.trans ?_
    rw [← ENNReal.ofReal_pow hB₀]
    apply ENNReal.ofReal_le_ofReal
    have hU' : U ≤ (1 + U) ^ 3 := by
      exact (by linarith : U ≤ 1 + U).trans (le_self_pow₀ (by linarith) (by decide))
    unfold B
    rw [mul_pow, ← Real.rpow_neg_one d, ← Real.rpow_mul_natCast hd.le]
    rw [show (-1 : ℝ) * (3 : ℕ) = -3 by norm_num]
    gcongr
  have h := aux38_scaled_interpolate hX₀ hXtop hs₁ hs₂ μ
  rw [aux38_scaled_one, hμ₁] at h
  have h' : aux38_scaled X s μ ^ s ≤ 1 + (ENNReal.ofReal B) ^ (2 : ℕ) := by
    refine h.trans (add_le_add_right ?_ _)
    rw [← ENNReal.rpow_natCast]
    exact (ENNReal.rpow_le_rpow hμB (by norm_num)).trans
      (ENNReal.rpow_le_rpow_of_exponent_le hB₁ (by norm_num))
  have hbig : 1 ≤ ENNReal.ofReal (2 * B ^ 2) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [one_le_pow₀ (n := 2) hB])
  by_cases hsmall : aux38_scaled X s μ ≤ 1
  · exact hsmall.trans hbig
  · refine ((ENNReal.rpow_one _).symm.le.trans
      (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hsmall) hs₁)).trans (h'.trans ?_)
    rw [← ENNReal.ofReal_pow hB₀, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (sq_nonneg B)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [one_le_pow₀ (n := 2) hB])

end Auxiliary2992

open Z6.Auxiliary2992 in
/-- Crude linear bound of the normalized exploration rate, generic in the tree exponent q:
restoration (k = 0) plus the unrefined tree norm. No truncation, Fourier support or radius is
involved. -/
theorem aux37_exploration_rate_crude_bound_of_inputs
    (h_rooted_test_tree_norm : ∀ (m : ℝ) (_hm : 1 ≤ m) (q₀ : ℝ) (_hq₀ : 2 < q₀) (_hq₄ : q₀ ≤ 4) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤ ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6) *
        (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 * scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal))
    (h_fourier_tree_estimate : ∀ {ι : Type*} {q₀ : ℝ} (_hq₀ : 2 < q₀) (_hq₀' : q₀ ≤ 4)
    (E : UnitAddTorus (Fin 6) → ℝ) (_hE : ∀ k, 0 ≤ E k) (_hEm : AEStronglyMeasurable E volume)
    (F : ι → UnitAddTorus (Fin 6) → ℝ) (_hF : ∀ i k, 0 ≤ F i k)
    (_hFm : ∀ i, AEStronglyMeasurable (F i) volume),
    (∀ T : FreeMagma ι,
      eLpNorm (branchTransform E F T) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume ≤
        eLpNorm E (ENNReal.ofReal q₀) volume ^ (T.length - 1) *
          FreeMagma.lift (fun i => eLpNorm (E * F i) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume)
            T) ∧
    (∀ (x₁ : FreeMagma ι) (xs : List (FreeMagma ι)),
      ∫⁻ k, ENNReal.ofReal
          (xs.foldl
            (fun p x => E * convolution p (branchTransform E F x) (ContinuousLinearMap.mul ℝ ℝ)
              volume)
            (fun k => E 0 * E k * branchTransform E F x₁ k) k) ≤
        ENNReal.ofReal (E 0) *
          ((x₁ :: xs).map fun x =>
            eLpNorm E (ENNReal.ofReal q₀) volume ^ x.length *
              FreeMagma.lift
                (fun i => eLpNorm (E * F i) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume) x).prod))
    (h_stopped_late_fourier_bounds : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      (latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
    (h_one_sub_phi_le : ∀ {L : ℕ} (_hL : 1 ≤ L) {β : ℝ≥0} (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)),
    1 - phi L β θ ≤ torusFreqNorm θ ^ 2 * xiSqReal L β / 12)
    (h_stopped_scale_window : ∀
    (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_exploration_kernel_polynomial_bounds : ∀ (W : ℝ) (_hW : 0 < W) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀)
    (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    (W : ℝ) (hW : 0 < W) (m : ℝ) (hm : 1 ≤ m) (q : ℝ) (hq2 : 2 < q) (hq4 : q ≤ 4) (A : ℝ) (hA : 0 < A)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ D₀ > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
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
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
          flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
          chiReal L βy ≤ chiReal L β / 2 →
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
        ENNReal.ofReal (C * flowLambda L β ^ (-D₀)) *
          scaledNorm L β (ENNReal.ofReal (q / 2)) (fun x => (g x).toReal) := by
  have _ := @h_fourier_tree_estimate
  have _ := @h_one_sub_phi_le
  have _ := h_stopped_scale_window
  have _ := hA
  let p := q / 2
  have hp : 1 < p := by dsimp [p]; linarith
  have hp₀ : 0 < p := by linarith
  obtain ⟨r, s, hr₁, hr₂, hs₁, hs₂, hrs⟩ :=
    Auxiliary2992.aux38_exponents hp (by dsimp [p]; linarith)
  have hr : 1 ≤ r := by linarith
  have hr₀ : 0 < r := by linarith
  obtain ⟨Ct, hCt, Lt, tree⟩ := h_rooted_test_tree_norm m hm (2 * r) (by linarith)
    (by linarith) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨τ₁, hτ₁, late⟩ := h_stopped_late_fourier_bounds Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₂, hτ₂, kernels⟩ := h_exploration_kernel_polynomial_bounds W hW Cb CopAbs δ M c₀
    K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨3, by norm_num, min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro τe hτ hτ' Klook po co mo tail Re ae radius threshold cut CI Cweak Cop Cprofile
    Cmark Cform cc pc tc pvc sc trc spc ec
  obtain ⟨_, _, late'⟩ := late τe hτ (hτ'.trans (min_le_left _ _)) Klook po co mo tail
    Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform cc pc tc pvc sc trc spc ec
  obtain ⟨P, hP, Lp, lateq⟩ := late' (2 * r) (by linarith)
  obtain ⟨U, hU, _, _, Lu, kernel⟩ :=
    kernels τe hτ (hτ'.trans (min_le_right _ _)) Klook po co mo tail
      Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform cc pc tc pvc sc trc spc ec
  obtain ⟨Ls, small⟩ := Auxiliary269.exists_entryJ_small hc₀ zero_lt_one
  let C := Ct * (24 * (1 + 2 * P)) * (2 * (1 + U) ^ 2)
  refine ⟨C, by dsimp [C]; positivity, max 1 (max Lt (max Lp (max Lu Ls))), ?_⟩
  intro L hL T hist _ _ _ _ _ _ _ _ _ β hβ ht hT βy hy _ _ _ g hpoly
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨hhalf, hdmax⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hist.1 hβ ht hT
  obtain ⟨hχ, hd, hξ, _⟩ := Auxiliary269.stopped_facts hL₁ hβ hhalf
  let d := flowLambda L β
  have hd₁ : d ≤ 1 := hdmax.trans (small L (by omega) hL₁)
  obtain ⟨_, hφint, hφle⟩ := lateq L (by omega) T hist β hβ ht hT
  have hφ := Auxiliary2992.aux38_phi_sq hL₁ hβ (show 2 < 2 * r by linarith) hP hd hd₁ hφint hφle
  let X := ENNReal.ofReal (corrLength L β ^ 6)
  have hX₀ : X ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hξ 6)).ne'
  have hXtop : X ≠ ⊤ := ENNReal.ofReal_ne_top
  let J : Site → ℝ≥0∞ := fun x => ENNReal.ofReal (interaction L x)
  let μ : Site → ℝ≥0∞ := fun x => ENNReal.ofReal (normalizedTwoPoint L β x)
  let f := J ⋆ᵣ₊ (μ ⋆ᵣ₊ g)
  have hJ : ∑' x, J x = 1 := by
    dsimp [J]
    rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL₁, ENNReal.ofReal_one]
  have hμ : ∑' x, μ x = 1 := by
    dsimp [μ]
    rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L β)
      (summable_normalizedTwoPoint hβ), tsum_normalizedTwoPoint hβ, ENNReal.ofReal_one]
  have hmass : (∑' x, g x) < ⊤ := by
    have hg1 : eLpNorm g 1 Measure.count < ⊤ :=
      lt_of_le_of_lt (le_trans (le_trans le_self_add le_self_add) hpoly) ENNReal.ofReal_lt_top
    simpa [eLpNorm_one_eq_lintegral_eNorm, AEStronglyMeasurable.of_discrete, lintegral_count]
      using hg1
  have hgfin (x : Site) : g x < ⊤ := (le_tsum g x).trans_lt hmass
  have hffin (x : Site) : f x < ⊤ := by
    refine (le_tsum f x).trans_lt ?_
    simpa only [f, Auxiliary523.tsum_conv, hJ, hμ, one_mul] using hmass
  have hμreal : (fun x => (μ x).toReal) = normalizedTwoPoint L β :=
    funext fun x => ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg L β x)
  have hμcube : aux38_scaled X (3 / 2) μ ^ 3 ≤ ENNReal.ofReal (U * d ^ (-3 : ℝ)) := by
    rw [aux38_scaled_real hξ (by norm_num) (fun _ => ENNReal.ofReal_lt_top), hμreal]
    exact (kernel L (by omega) T hist β hβ ht hT).2.1
  have hμs := aux38_kernel_bound hX₀ hXtop hs₁ hs₂ hU hd hd₁ hμ hμcube
  have hf : aux38_scaled X r f ≤
      ENNReal.ofReal (2 * ((1 + U) * d⁻¹) ^ 2) * aux38_scaled X p g := by
    have h := aux38_scaled_young X hX₀ hXtop le_rfl hr hr (by simp) J (μ ⋆ᵣ₊ g)
    rw [aux38_scaled_one, hJ, one_mul] at h
    exact h.trans ((aux38_scaled_young X hX₀ hXtop hs₁ hp.le hr hrs μ g).trans
      (mul_le_mul_left hμs _))
  let Hf := fun z : Set Site × Site => testedSum f z.1 z.2
  have htree : eLpNorm Hf (ENNReal.ofReal m) (rootedLaw L β) ≤
      ENNReal.ofReal (Ct * chiReal L β ^ 2 / corrLength L β ^ 6) *
        (eLpNorm (phi L β) (ENNReal.ofReal (2 * r)) (nuMeasure L β)) ^ 2 *
        aux38_scaled X r f := by
    rw [aux38_scaled_real hξ hr₀ hffin]
    simpa only [Hf, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      mul_comm 2 r] using tree L (by omega) T hist.1 β hβ ht hT f hffin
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
  let rate := fun z : Set Site × Site => explorationRateNorm L βy β g z.1 z.2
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
  change eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤
    ENNReal.ofReal (C * d ^ (-3 : ℝ)) * scaledNorm L β (ENNReal.ofReal p) (fun x => (g x).toReal)
  rw [← aux38_scaled_real hξ hp₀ hgfin]
  refine hrate.trans ((mul_le_mul_right htree a).trans ?_)
  rw [← mul_assoc, ← mul_assoc, hcancel]
  refine (mul_le_mul' (mul_le_mul_right hφ _) hf).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hCt.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold C
  rw [← Real.rpow_neg_one d, mul_pow, ← Real.rpow_mul_natCast hd.le,
    show (-1 : ℝ) * (2 : ℕ) = -2 by norm_num,
    show (-3 : ℝ) = -1 + -2 by norm_num, Real.rpow_add hd]
  ring

end Z6
