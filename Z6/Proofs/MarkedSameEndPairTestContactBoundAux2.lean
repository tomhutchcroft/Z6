module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.RootedLaw
import Z6.Assembly.FlowGFlowVBounds
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.ConditionalContactRowSecondMoment
import Z6.Proofs.MarkedRowCrudeSquareBound
public import Z6.Proofs.MarkedSameEndPairTestContactBoundAux

/-! # Estimates for seeded volume and marked shape tests -/

public section

open Classical MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1038

theorem half_power_mul (x y : ℝ≥0∞) :
    (x * y) ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

theorem le_half_power_of_sq_le {x y : ℝ≥0∞} (h : x ^ (2 : ℕ) ≤ y) :
    x ≤ y ^ (1 / 2 : ℝ) := by
  have hs := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by
    norm_num, ENNReal.rpow_one] at hs

/-- A cutoff for marks of total degree at most two, with polynomial domination on its
complement. The high power compensates for the small fixed cutoff exponent. -/
theorem marked_pointwise (x y f s b a B : ℝ≥0∞) (i j : ℕ)
    (hij : i + j ≤ 2) (hb : 1 ≤ b) (hrescale : a * b ^ (128000 : ℕ) = 1)
    (hf : f ≤ B) :
    x ^ i * y ^ j * f * s ≤ b ^ 2 * (f * s) + s ^ 2 +
      (a * B ^ 2) * (x ^ (128004 : ℕ) + y ^ (128004 : ℕ)) := by
  set w := max x y
  have hm : x ^ i * y ^ j ≤ w ^ (i + j) := by
    rw [pow_add]
    exact mul_le_mul' (pow_le_pow_left' (le_max_left _ _) _) (pow_le_pow_left' (le_max_right _ _) _)
  by_cases hw : w ≤ b
  · have hcap := (hm.trans (pow_le_pow_left' hw _)).trans
        (pow_le_pow_right' hb hij)
    rw [mul_assoc]
    exact (mul_le_mul_left hcap _).trans (le_self_add.trans le_self_add)
  · have hw₁ : 1 ≤ w := hb.trans (le_of_not_ge hw)
    have hcap : x ^ i * y ^ j ≤ w ^ 2 := hm.trans (pow_le_pow_right' hw₁ hij)
    have hs : w ^ 4 ≤ a * w ^ (128004 : ℕ) := by
      calc
        _ = w ^ 4 * (a * b ^ (128000 : ℕ)) := by rw [hrescale, mul_one]
        _ ≤ w ^ 4 * (a * w ^ (128000 : ℕ)) :=
           mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' (le_of_not_ge hw) _) _) _
        _ = _ := by rw [show (128004 : ℕ) = 4 + 128000 by decide, pow_add]; ac_rfl
    have hp : w ^ (128004 : ℕ) ≤ x ^ (128004 : ℕ) + y ^ (128004 : ℕ) := by
      rcases le_total x y with h | h
      · rw [show w = y from max_eq_right h]
        exact le_add_self
      · rw [show w = x from max_eq_left h]
        exact le_self_add
    have hsq : (w ^ 2 * B) ^ 2 ≤
        (a * B ^ 2) * (x ^ (128004 : ℕ) + y ^ (128004 : ℕ)) := by
      rw [mul_pow, ← pow_mul, show (2 * 2 : ℕ) = 4 by decide]
      exact (mul_le_mul_left (hs.trans (mul_le_mul_right hp _)) _).trans_eq (mul_right_comm _ _ _)
    have hyoung (u v : ℝ≥0∞) : u * v ≤ v ^ 2 + u ^ 2 := by
      rcases le_total u v with h | h
      · simpa only [pow_two] using
          ((mul_le_mul_left h v).trans (le_self_add : v * v ≤ v * v + u * u))
      · simpa only [pow_two] using
          ((mul_le_mul_right h u).trans (le_add_self : u * u ≤ v * v + u * u))
    calc
      _ ≤ (w ^ 2 * B) * s := mul_le_mul_left (mul_le_mul' hcap hf) _
      _ ≤ s ^ 2 + (w ^ 2 * B) ^ 2 := hyoung _ _
      _ ≤ _ := (add_le_add_right hsq _).trans (add_le_add_left (le_add_self : s ^ 2 ≤ b ^ 2 * (f * s) + s ^ 2) _)

/-- Integrate a bound for the absolute derivatives against countably many nonnegative weights. -/
private theorem weighted_abs_derivative {ι : Type*} (w : ι → ℝ≥0∞) (hw : ∀ i, w i ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (F F' : ℝ → ι → ℝ) (V V' : ℝ → ℝ)
    (hF : ∀ i x, x ∈ Set.Icc a b →
      HasDerivWithinAt (fun u => F u i) (F' x i) (Set.Icc a b) x)
    (hV : ∀ x ∈ Set.Icc a b, HasDerivWithinAt V (V' x) (Set.Icc a b) x)
    (hV' : ∀ x ∈ Set.Icc a b, 0 ≤ V' x)
    (hbound : ∀ x ∈ Set.Icc a b, (∑' i, w i * ENNReal.ofReal |F' x i|) ≤ ENNReal.ofReal (V' x)) :
    (∑' i, w i * ENNReal.ofReal |F b i|) ≤
      (∑' i, w i * ENNReal.ofReal |F a i|) + ENNReal.ofReal (V b - V a) := by
  classical
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let sign i : ℝ := if 0 ≤ F b i then 1 else -1
  let H x := ∑ i ∈ S, (w i).toReal * (sign i * F x i)
  let A x := ∑ i ∈ S, (w i).toReal * |F x i|
  have hsign (i : ι) (r : ℝ) : sign i * r ≤ |r| := by
    unfold sign
    split_ifs <;> simp [le_abs_self, neg_le_abs]
  have hA x : ENNReal.ofReal (A x) = ∑ i ∈ S, w i * ENNReal.ofReal |F x i| := by
    dsimp only [A]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hw i)]
  have hHb : H b = A b := by
    exact Finset.sum_congr rfl fun i _ => by
      dsimp only [sign]
      split_ifs with h <;> simp [abs_of_nonneg, abs_of_nonpos, h, le_of_not_ge]
  have hHa : H a ≤ A a :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsign i _) ENNReal.toReal_nonneg
  have hHD (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivWithinAt H (∑ i ∈ S, (w i).toReal * (sign i * F' x i)) (Set.Icc a b) x :=
    HasDerivWithinAt.fun_sum fun i _ => ((hF i x hx).const_mul (sign i)).const_mul (w i).toReal
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) :
      0 ≤ V' x - ∑ i ∈ S, (w i).toReal * (sign i * F' x i) := by
    have hs : (∑ i ∈ S, w i * ENNReal.ofReal |F' x i|) ≤ ENNReal.ofReal (V' x) :=
      (sum_le_tsum S).trans (hbound x hx)
    have he : ENNReal.ofReal (∑ i ∈ S, (w i).toReal * |F' x i|) =
        ∑ i ∈ S, w i * ENNReal.ofReal |F' x i| := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))]
      exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hw i)]
    rw [← he] at hs
    have hr := (ENNReal.ofReal_le_ofReal_iff (hV' x hx)).mp hs
    have hh := Finset.sum_le_sum (s := S) fun i _ =>
      mul_le_mul_of_nonneg_left (hsign i (F' x i)) (ENNReal.toReal_nonneg (a := w i))
    exact sub_nonneg.mpr (hh.trans hr)
  have hmono : MonotoneOn (fun x => V x - H x) (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => ((hV x hx).sub (hHD x hx)).continuousWithinAt)
      (fun x hx => (((hV x (interior_subset hx)).sub (hHD x (interior_subset hx))).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        change 0 ≤ deriv (V - H) x
        rw [(((hV x (interior_subset hx)).sub (hHD x (interior_subset hx))).hasDerivAt
          (mem_interior_iff_mem_nhds.mp hx)).deriv]
        exact hd x (interior_subset hx))
  have hfinal := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hle : A b ≤ A a + max 0 (V b - V a) := by linarith [le_max_right 0 (V b - V a), hHb]
  rw [← hA b]
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  rw [ENNReal.ofReal_add (by dsimp [A]; positivity) (le_max_left _ _), ENNReal.ofReal_max,
    ENNReal.ofReal_zero, max_eq_right (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal _ from bot_le), hA a]
  exact add_le_add (sum_le_tsum (f := fun i => w i * ENNReal.ofReal |F a i|) S) le_rfl

private theorem rooted_shape_integral {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    (∫⁻ p, F p.1 ∂rootedLaw L b) = volumeBiased L b F := by
  rw [lintegral_rootedLaw_eq_volumeBiased hb]
  unfold volumeBiased
  congr 1
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω h => ?_)
  simp only [ENNReal.tsum_set_const, ← mul_assoc, ENNReal.mul_inv_cancel
    (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' h, one_mul]

private theorem rooted_shape_norm {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (f : Finset (Fin 6 → ℤ) → ℝ) :
    eLpNorm (fun p => finLift f p.1) 1 (rootedLaw L b) =
      volumeBiased L b (finLift fun A => ENNReal.ofReal |f A|) := by
  let F : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ := fun p => finLift f p.1
  have hF : Measurable F := (Auxiliary52.meas_finLift f).comp measurable_fst
  change eLpNorm F 1 (rootedLaw L b) = _
  rw [eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable]
  change (∫⁻ p, ‖finLift f p.1‖ₑ ∂rootedLaw L b) = _
  rw [rooted_shape_integral hb (fun A => ‖finLift f A‖ₑ)]
  congr 1
  funext A
  by_cases hA : A.Finite <;> simp [finLift, hA, ← ofReal_norm, Real.norm_eq_abs]

private theorem seeded_transport_norm {L : ℕ} {s t : ℝ≥0}
    (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (f : Set (Fin 6 → ℤ) → ℝ) (hf : Measurable f) :
    let P := fun A : Finset (Fin 6 → ℤ) => (chiReal L s / (chiReal L t * A.card)) *
      ∫ q, ((Auxiliary52.later A q).encard : ℝ≥0∞).toReal * f (Auxiliary52.later A q) ∂Auxiliary52.seedLaw L s t
    eLpNorm (fun p => finLift P p.1) 1 (rootedLaw L s) ≤
      volumeBiased L t (fun A => ENNReal.ofReal |f A|) := by
  intro P
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  let F := fun A : Set (Fin 6 → ℤ) => ENNReal.ofReal |f A|
  have hm : volumeBiased L s (finLift (Auxiliary52.posOp L s t F)) = volumeBiased L t F :=
    Auxiliary52.pos_mean L hst ht F (ENNReal.measurable_ofReal.comp hf.abs)
  rw [rooted_shape_norm hs]
  refine le_trans ?_ hm.le
  apply Auxiliary301.volumeBiased_mono_root
  intro B hB
  by_cases hfin : B.Finite
  · obtain ⟨A, rfl⟩ : ∃ A : Finset (Fin 6 → ℤ), B = (A : Set (Fin 6 → ℤ)) :=
      ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩
    have hAn : A.Nonempty := ⟨0, hB⟩
    have hcard : (0 : ℝ) < A.card := by exact_mod_cast hAn.card_pos
    have hχ := Auxiliary214.chiReal_pos' ht
    have hχs := Auxiliary214.chiReal_pos' hs
    rw [finLift_coe, finLift_coe]
    dsimp only [P, Auxiliary52.posOp]
    rw [abs_mul, abs_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos (mul_pos hχ hcard), ENNReal.ofReal_mul hχ.le,
      ENNReal.ofReal_natCast, Auxiliary214.ofReal_chiReal hs, Auxiliary214.ofReal_chiReal ht]
    refine mul_le_mul_right ?_ _
    rw [← Real.norm_eq_abs, ofReal_norm]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun q => by
      rw [eNorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul' ENNReal.ofReal_toReal_le
        (le_of_eq (by simp only [F, ← ofReal_norm, Real.norm_eq_abs])))
  · simp [finLift, hfin]

theorem seeded_error_norm {L : ℕ} {b c : ℝ≥0} (hbc : b ≤ c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (d B : ℝ) (hdpos : 0 < d) (hdsmall : d ≤ 1) (hB : 0 ≤ B)
    (hv : |vRate L c| ≤ 14 * d)
    (hη₁ : eta1 L c ≤ ENNReal.ofReal (2 * d)) (hη₂ : eta2 L c ≤ ENNReal.ofReal (2 * d))
    (hZ : volumeBiased L c (fun A => ENNReal.ofReal (normalizedVolume L c A) ^ 2) ≤ ENNReal.ofReal B)
    (hmeanOne : volumeBiasedReal L c (finLift (attachRate L c 1)) = 1)
    (hmeanTwo : volumeBiasedReal L c (finLift (attachRate L c 2)) = 1 + vRate L c / 3) :
    let err := fun c => Auxiliary1038.seedErr L c 1
    eLpNorm (fun q => finLift (fun A => Auxiliary1038.seedP L b c A (err c)) q.1) 1 (rootedLaw L b) ≤
      ENNReal.ofReal ((10 + 4 * Real.sqrt B) * Real.sqrt d) := by
  intro err
  let Site := Fin 6 → ℤ
  let e1 := finLift fun A => ENNReal.ofReal |attachRate L c 1 A - 1|
  let e2 := finLift fun A => ENNReal.ofReal |centredD2 L c A|
  let Z := fun A => ENNReal.ofReal (normalizedVolume L c A)
  let V := volumeBiased L c
  have he1 : V (fun A => e1 A ^ 2) = eta1 L c := by
    dsimp only [V, e1]
    rw [volumeBiased_eq_tsum hc, eta1, hmeanOne, volumeBiased_eq_tsum hc]
    congr 1
    refine tsum_congr fun A => ?_
    simp only [finLift_coe, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have he2 : V (fun A => e2 A ^ 2) = eta2 L c := by
    dsimp only [V, e2]
    rw [volumeBiased_eq_tsum hc, eta2, volumeBiased_eq_tsum hc]
    congr 1
    refine tsum_congr fun A => ?_
    simp only [finLift_coe, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hsqr : ENNReal.ofReal (2 * d) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (2 * Real.sqrt d) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]) (Real.sqrt_nonneg d))
  have hcauchy (u v : Set Site → ℝ≥0∞) :
      V (fun A => u A * v A) ≤ V (fun A => u A ^ 2) ^ (1 / 2 : ℝ) *
        V (fun A => v A ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← half_power_mul]
    exact le_half_power_of_sq_le (Auxiliary214.volumeBiased_cs hc u v)
  have h2norm : V e2 ≤ ENNReal.ofReal (2 * Real.sqrt d) := by
    have hv2 := hcauchy (fun _ => 1) e2
    simp only [one_pow, one_mul, he2] at hv2
    have hOne : V (fun _ => 1) = 1 := Auxiliary2967.vb_one hc
    rw [hOne, ENNReal.one_rpow, one_mul] at hv2
    exact hv2.trans ((ENNReal.rpow_le_rpow hη₂ (by norm_num)).trans hsqr)
  have hmix : V (fun A => Z A * e1 A) ≤
      ENNReal.ofReal (Real.sqrt B) * ENNReal.ofReal (2 * Real.sqrt d) := by
    refine (hcauchy Z e1).trans ?_
    rw [he1, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hB
      (by norm_num)]
    exact mul_le_mul' (ENNReal.rpow_le_rpow hZ (by norm_num))
      ((ENNReal.rpow_le_rpow hη₁ (by norm_num)).trans hsqr)
  refine (seeded_transport_norm hbc hc (err c) (Auxiliary52.meas_finLift _)).trans ?_
  have hpt : V (fun A => ENNReal.ofReal |err c A|) ≤
      V (fun A => e2 A + ENNReal.ofReal (|vRate L c| / 3) + 2 * (Z A * e1 A)) := by
    apply Auxiliary301.volumeBiased_mono_root
    intro A hA
    by_cases ha : A.Finite
    · obtain ⟨D, rfl⟩ : ∃ D : Finset Site, A = (D : Set Site) :=
        ⟨ha.toFinset, ha.coe_toFinset.symm⟩
      dsimp only [err, Auxiliary1038.seedErr, e1, e2, Z]
      simp only [show (1 : ℕ) ≠ 0 by decide, ite_false]
      rw [finLift_coe, finLift_coe, finLift_coe]
      have hZ₀ : 0 ≤ normalizedVolume L c (D : Set Site) :=
        div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (Auxiliary2967.zeta_one_at hc))
      rw [← ENNReal.ofReal_mul hZ₀,
        ← ENNReal.ofReal_add (abs_nonneg _) (by positivity), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have ha := abs_add_le (attachRate L c 2 D - 1)
        (2 * normalizedVolume L c (D : Set Site) * (attachRate L c 1 D - 1))
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hZ₀)] at ha
      have hb : |attachRate L c 2 D - 1| ≤ |centredD2 L c D| + |vRate L c| / 3 := by
        have heq : attachRate L c 2 D - 1 = centredD2 L c D + vRate L c / 3 := by
          rw [centredD2, hmeanTwo]; ring
        rw [heq]
        simpa only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)] using
          abs_add_le (centredD2 L c D) (vRate L c / 3)
      exact ha.trans (by linarith only [hb])
    · simp [err, Auxiliary1038.seedErr, finLift, ha]
  have hsqr' : d ≤ Real.sqrt d := by
    have hs : Real.sqrt d ≤ 1 := by simpa using Real.sqrt_le_sqrt hdsmall
    nlinarith [Real.sq_sqrt hdpos.le, mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg d)]
  refine hpt.trans ?_
  dsimp only [V]
  have hconstant (a : ℝ≥0∞) : volumeBiased L c (fun _ => a) = a := by
    simpa only [mul_one, Auxiliary2967.vb_one hc] using volumeBiased_const_mul hc a (fun _ => 1)
  rw [Auxiliary2967.vb_add hc, Auxiliary2967.vb_add hc, Auxiliary214.volumeBiased_const_mul' L c 2 (by norm_num),
    hconstant]
  have hv' : |vRate L c| / 3 ≤ 5 * Real.sqrt d := by
    linarith [Real.sqrt_nonneg d]
  refine (add_le_add (add_le_add h2norm (ENNReal.ofReal_le_ofReal hv'))
    (mul_le_mul_right hmix 2)).trans ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [Real.sqrt_nonneg d]

private theorem seeded_mark_initial {L : ℕ} {b : ℝ≥0}
    (hbsub : (b : ℝ≥0∞) < criticalIntensity L) :
    eLpNorm (fun q => finLift (fun A => (Auxiliary1038.seedU L b b 1 A).toReal - 1) q.1)
      1 (rootedLaw L b) ≤ 2 := by
  let Site := Fin 6 → ℤ
  let U := Auxiliary1038.seedU L
  let Z := fun A : Set Site => (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)
  have hzeta := Auxiliary214.zetaReal_pos' hbsub
  have hz0 : ENNReal.ofReal (zetaReal L b) ≠ 0 := (ENNReal.ofReal_pos.mpr hzeta).ne'
  have hpos (A : Finset Site) : Auxiliary52.posOp L b b Z A = U b b 1 A := by
    dsimp only [Auxiliary52.posOp, Auxiliary52.mass, Z, U, Auxiliary1038.seedU, Auxiliary924.law, Auxiliary52.later, Auxiliary52.seedLaw]
    simp only [pow_one, Nat.one_add]
    have poly (x : ℝ≥0∞) : x * (x / ENNReal.ofReal (zetaReal L b)) =
        x ^ (2 : ℕ) * (ENNReal.ofReal (zetaReal L b))⁻¹ := by
      rw [div_eq_mul_inv, pow_two, mul_assoc]
    simp_rw [poly]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hz0)]
    simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inr hz0)]
    ac_rfl
  have hzV : volumeBiased L b Z = 1 := by
    have he : volumeBiased L b Z =
        volumeBiased L b (fun A => ENNReal.ofReal (normalizedVolume L b A) ^ 1) := by
      rw [volumeBiased_eq_tsum hbsub, volumeBiased_eq_tsum hbsub]
      congr 1
      refine tsum_congr fun A => ?_
      have htop : ((A : Set Site).encard : ℝ≥0∞) ≠ ⊤ := by
        simp [Set.encard_coe_eq_coe_finsetCard]
      simp only [Z, pow_one, normalizedVolume, ENNReal.ofReal_div_of_pos hzeta,
        ENNReal.ofReal_toReal htop]
    rw [he, Auxiliary2967.volumeBiased_normalizedVolume_pow hbsub 1, volumeMoment_two,
      volumeSecondMoment_toReal_eq hbsub, pow_one, div_self
        (mul_pos (Auxiliary214.chiReal_pos' hbsub) hzeta).ne', ENNReal.ofReal_one]
  have hu : volumeBiased L b (finLift (U b b 1)) = 1 := by
    have hm := Auxiliary52.pos_mean L (s := b) (t := b) le_rfl hbsub Z
      (show Measurable Z from Bridge.measurable_coe_encard.div_const _)
    rw [← funext hpos, hm, hzV]
  have hi : eLpNorm (fun q => finLift (fun A => (U b b 1 A).toReal - 1) q.1)
      1 (rootedLaw L b) ≤ 2 := by
    rw [rooted_shape_norm hbsub]
    refine (Auxiliary301.volumeBiased_mono_root L b (F' := fun A => finLift (U b b 1) A + 1) ?_).trans ?_
    · intro A _
      by_cases hfin : A.Finite
      · obtain ⟨D, rfl⟩ : ∃ D : Finset Site, A = (D : Set Site) :=
          ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩
        rw [finLift_coe, finLift_coe]
        have habs : |(U b b 1 D).toReal - 1| ≤ (U b b 1 D).toReal + 1 := by
          simpa only [sub_zero, zero_sub, abs_neg, abs_one,
            abs_of_nonneg ENNReal.toReal_nonneg] using abs_sub_le (U b b 1 D).toReal 0 1
        refine (ENNReal.ofReal_le_ofReal habs).trans ?_
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_one]
        exact add_le_add ENNReal.ofReal_toReal_le le_rfl
      · simp [finLift, hfin]
    · rw [Auxiliary2967.vb_add hbsub, hu, Auxiliary2967.vb_one hbsub]
      norm_num
  exact hi

private theorem scale_comparison {a b : ℝ} (hab : a ≤ b)
    (τ S J v : ℝ → ℝ) (h : ℝ) (hh : τ a = τ b - h)
    (hτ : ∀ x ∈ Set.Icc a b, HasDerivWithinAt τ (J x) (Set.Icc a b) x)
    (hS : ∀ x ∈ Set.Icc a b, HasDerivWithinAt S (S x * (1 + v x) * J x) (Set.Icc a b) x)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < S x)
    (hJ : ∀ x ∈ Set.Icc a b, 0 ≤ J x) (hv : ∀ x ∈ Set.Icc a b, 1 / 2 ≤ 1 + v x) :
    S a ≤ Real.exp (-h / 2) * S b := by
  let R (x : ℝ) := S x * Real.exp (-τ x / 2)
  have hr (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivWithinAt R (Real.exp (-τ x / 2) * S x * J x * (1 + v x - 1 / 2))
        (Set.Icc a b) x := by
    apply ((hS x hx).mul (((hτ x hx).neg.div_const 2).exp)).congr_deriv
    change (S x * (1 + v x) * J x) * Real.exp (-τ x / 2) +
      S x * (Real.exp (-τ x / 2) * (-J x / 2)) = _
    ring
  have hmono : MonotoneOn R (Set.Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (hr x hx).continuousWithinAt)
    (fun x hx => ((hr x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx' := interior_subset hx
      rw [((hr x hx').hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hpos x hx').le)
        (hJ x hx')) (sub_nonneg.mpr (hv x hx')))
  have hR := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hrel : -τ b / 2 = -τ a / 2 + -h / 2 := by linarith only [hh]
  dsimp only [R] at hR
  rw [hrel, Real.exp_add] at hR
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-τ a / 2))
  exact hR.trans_eq (by ring)

private theorem scaled_seed_derivative {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0} (hbc : b ≤ c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty)
    (x : ℝ) (he : (c : ℝ) = x) (hcx : x.toNNReal = c) (I : Set ℝ) (hI : I ⊆ Set.Ici (b : ℝ))
    (S S' : ℝ) (F : ℝ → ℝ)
    (hF : HasDerivWithinAt F S' I x)
    (hS : S = F x) (hS' : S' = S * (1 + vRate L x) * (flowG L x * chiReal L x)) :
    HasDerivWithinAt (fun y => F y * ((Auxiliary1038.seedU L b y.toNNReal 1 A).toReal - 1))
      ((S * (flowG L x * chiReal L x)) *
        ((seedSpatialMoment L b x.toNNReal 0 A).toReal - 1 +
          Auxiliary1038.seedP L b x.toNNReal A (Auxiliary1038.seedErr L x.toNNReal 1) - vRate L x)) I x := by
  have hd : HasDerivWithinAt (fun y : ℝ => (Auxiliary1038.seedU L b y.toNNReal 1 A).toReal)
      ((flowG L c * chiReal L c) * ((seedSpatialMoment L b c 0 A).toReal +
        Auxiliary1038.seedP L b c A (Auxiliary1038.seedErr L c 1) - (1 + vRate L c) * (Auxiliary1038.seedU L b c 1 A).toReal))
      (Set.Ici (b : ℝ)) (c : ℝ) :=
    (Auxiliary1038.seed_volume_derivative hL hbc hc A hA 1 (Or.inr rfl)).2.2
  rw [he] at hd
  rw [hcx]
  apply (hF.mul ((hd.mono hI).sub_const 1)).congr_deriv
  rw [hcx, ← hS, hS']
  ring

theorem seeded_mark_final_bound {L : ℕ} {b t : ℝ≥0} (hL₁ : 1 ≤ L) (hbt : b ≤ t)
    (d h B : ℝ) (hdpos : 0 < d) (hdsmall : d ≤ 1 / 64) (hh : 0 ≤ h)
    (hbsub : (b : ℝ≥0∞) < criticalIntensity L)
    (hb : flowTime L b = flowTime L t - h)
    (hsub : ∀ c : ℝ≥0, b ≤ c → c ≤ t → (c : ℝ≥0∞) < criticalIntensity L)
    (hvbound : ∀ c : ℝ≥0, b ≤ c → c ≤ t → |vRate L c| ≤ 14 * d)
    (hD0 : ∀ c : ℝ≥0, b ≤ c → c ≤ t →
      eLpNorm (fun q => finLift (fun A => (seedSpatialMoment L b c 0 A).toReal - 1) q.1)
        1 (rootedLaw L b) ≤ ENNReal.ofReal (2 * h * Real.sqrt d))
    (herr : ∀ c : ℝ≥0, b ≤ c → c ≤ t →
      eLpNorm (fun q => finLift (fun A => Auxiliary1038.seedP L b c A (Auxiliary1038.seedErr L c 1)) q.1)
        1 (rootedLaw L b) ≤ ENNReal.ofReal ((10 + 4 * Real.sqrt B) * Real.sqrt d))
    (hclock : ∀ x ∈ Set.Icc (b : ℝ) t,
      HasDerivWithinAt (flowTime L) (flowG L x * chiReal L x) (Set.Ici 0) x)
    (hspeed : ∀ x ∈ Set.Icc (b : ℝ) t, 0 ≤ flowG L x * chiReal L x) :
    eLpNorm (fun q => finLift (fun A => (Auxiliary1038.seedU L b t 1 A).toReal - 1) q.1)
      1 (rootedLaw L b) ≤ ENNReal.ofReal (2 * Real.exp (-h / 2) +
        (100 * (1 + Real.sqrt B)) * (1 + h) * Real.sqrt d) := by
  let Site := Fin 6 → ℤ
  let C := 100 * (1 + Real.sqrt B)
  let U1 := fun c A => (Auxiliary1038.seedU L b c 1 A).toReal
  let D0 := fun c A => (seedSpatialMoment L b c 0 A).toReal
  let P := fun b c f A => Auxiliary1038.seedP L b c A f
  let err := fun c => Auxiliary1038.seedErr L c 1
  let jac := fun x : ℝ => flowG L x * chiReal L x
  have realPoint (x : ℝ) (hx : x ∈ Set.Icc (b : ℝ) t) :
      (x.toNNReal : ℝ) = x ∧ b ≤ x.toNNReal ∧ x.toNNReal ≤ t := by
    have hcoe := Real.coe_toNNReal x (b.coe_nonneg.trans hx.1)
    exact ⟨hcoe, by exact_mod_cast hx.1.trans hcoe.ge, by exact_mod_cast hcoe.trans_le hx.2⟩
  let w := Auxiliary52.wgt L b
  let N := fun f : Finset Site → ℝ => ∑' A, w A * ENNReal.ofReal |f A|
  have hN (f : Finset Site → ℝ) :
      N f = eLpNorm (fun q => finLift f q.1) 1 (rootedLaw L b) := by
    rw [rooted_shape_norm hbsub]
    dsimp only [N, w, Auxiliary52.wgt, Auxiliary52.rootShape]
    rw [volumeBiased_eq_tsum hbsub, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun A => ?_
    rw [Measure.map_apply (Bridge.measurable_cluster 0) (measurableSet_singleton _)]
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, finLift_coe, div_eq_mul_inv]
    ac_rfl
  have hi : N (fun A => U1 b A - 1) ≤ 2 := (hN _).le.trans (seeded_mark_initial hbsub)
  let S (x : ℝ) := (chiReal L x * zetaReal L x) / chiReal L x ^ 2
  let Berr := (26 + 4 * Real.sqrt B) * ((1 + h) * Real.sqrt d)
  have hSpos (x : ℝ) (hx : x ∈ Set.Icc (b : ℝ) t) : 0 < S x := by
    obtain ⟨he, hb, ht⟩ := realPoint x hx
    have h₁ := Auxiliary214.chiReal_pos' (hsub x.toNNReal hb ht)
    have h₂ := Auxiliary214.zetaReal_pos' (hsub x.toNNReal hb ht)
    rw [he] at h₁ h₂
    dsimp only [S]
    positivity
  have hdS (x : ℝ) (hx : x ∈ Set.Icc (b : ℝ) t) :
      HasDerivWithinAt S (S x * (1 + vRate L x) * jac x) (Set.Ici 0) x := by
    obtain ⟨he, hb, ht⟩ := realPoint x hx
    have hc := hsub x.toNNReal hb ht
    have hχ := Auxiliary214.chiReal_pos' hc
    have h := (Auxiliary1038.scale_derivative hL₁ hc 1)
    have hχ' := Auxiliary2967.chi_deriv_of_pos (flowG_flowV_bounds hL₁ hc).1 hχ
    rw [he] at h hχ' hχ
    have hd := h.div (hχ'.fun_pow 2) (pow_ne_zero _ hχ.ne')
    simp only [pow_one] at hd
    apply hd.congr_deriv
    dsimp only [S, jac]
    push_cast
    field_simp
    ring
  have hvr (x : ℝ) (hx : x ∈ Set.Icc (b : ℝ) t) : 1 / 2 ≤ 1 + vRate L x := by
    obtain ⟨he, hb, ht⟩ := realPoint x hx
    have hv := (abs_le.mp (hvbound x.toNNReal hb ht)).1
    rw [he] at hv
    linarith
  have hcompare := scale_comparison (a := (b : ℝ)) (b := (t : ℝ))
    (by exact_mod_cast hbt) (flowTime L) S jac (vRate L) h hb
    (fun x hx => (hclock x hx).mono (fun _ hy => b.coe_nonneg.trans hy.1))
    (fun x hx => (hdS x hx).mono (fun _ hy => b.coe_nonneg.trans hy.1)) hSpos hspeed hvr
  let F x (A : Finset Site) := if A.Nonempty then S x * (U1 x.toNNReal A - 1) else 0
  let f' x (A : Finset Site) := if A.Nonempty then (S x * jac x) *
    (D0 x.toNNReal A - 1 + P b x.toNNReal (err x.toNNReal) A - vRate L x) else 0
  have hF (A : Finset Site) (x : ℝ) (hx : x ∈ Set.Icc (b : ℝ) t) :
      HasDerivWithinAt (fun y => F y A) (f' x A) (Set.Icc (b : ℝ) t) x := by
    dsimp only [F, f']
    split_ifs with hA
    · obtain ⟨he, hb, ht⟩ := realPoint x hx
      exact scaled_seed_derivative hL₁ hb (hsub x.toNNReal hb ht) A hA x he rfl _
        Set.Icc_subset_Ici_self _ _ S
        ((hdS x hx).mono (fun _ hy => b.coe_nonneg.trans hy.1)) rfl rfl
    · exact hasDerivWithinAt_const _ _ _
  have hsum (x : ℝ) (hx : x ∈ Set.Icc (b : ℝ) t) :
      (∑' A, w A * ENNReal.ofReal |f' x A|) ≤
        ENNReal.ofReal (2 * Berr * (S x * (1 + vRate L x) * jac x)) := by
    let c := x.toNNReal
    obtain ⟨he, hbc, hct⟩ := realPoint x hx
    have hn1 : N (fun A => D0 c A - 1) ≤ ENNReal.ofReal (2 * h * Real.sqrt d) :=
      (hN _).le.trans (hD0 c hbc hct)
    have hn2 : N (P b c (err c)) ≤ ENNReal.ofReal ((10 + 4 * Real.sqrt B) * Real.sqrt d) :=
      (hN _).le.trans (herr c hbc hct)
    have hv := hvbound c hbc hct
    have hroot : (∑' A, w A) ≤ 1 := by
      have hz : N (fun _ => 1) = ∑' A, w A := by simp [N]
      rw [← hz, hN, rooted_shape_norm hbsub, ← Auxiliary2967.vb_one hbsub]
      apply Auxiliary301.volumeBiased_mono_root
      intro A _
      by_cases hfin : A.Finite <;> simp [finLift, hfin]
    have hδ : |vRate L x| ≤ 14 * Real.sqrt d := by
      rw [he] at hv
      have hd' := Real.sq_sqrt hdpos.le
      have hs : Real.sqrt d ≤ 1 := (Real.sqrt_le_sqrt (show d ≤ 1 by linarith)).trans_eq Real.sqrt_one
      have hdle : d ≤ Real.sqrt d := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg d)]
      exact hv.trans (mul_le_mul_of_nonneg_left hdle (by norm_num))
    have hcap : 0 ≤ S x * jac x := mul_nonneg (hSpos x hx).le (hspeed x hx)
    calc
      _ ≤ ∑' A, w A * (ENNReal.ofReal (S x * jac x) *
          (ENNReal.ofReal |D0 c A - 1| + ENNReal.ofReal |P b c (err c) A| +
            ENNReal.ofReal |vRate L x|)) := by
        apply tsum_le_tsum
        intro A
        apply mul_le_mul_right
        dsimp only [f']
        split_ifs
        · rw [abs_mul, abs_of_nonneg hcap, ENNReal.ofReal_mul hcap,
            ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (by
            linarith [abs_add_le (D0 c A - 1) (P b c (err c) A)]))) _
        · simp
      _ = ENNReal.ofReal (S x * jac x) *
          (N (fun A => D0 c A - 1) + N (P b c (err c)) +
            (∑' A, w A) * ENNReal.ofReal |vRate L x|) := by
        dsimp only [N]
        calc
          _ = ∑' A, ENNReal.ofReal (S x * jac x) *
              (w A * ENNReal.ofReal |D0 c A - 1| + w A * ENNReal.ofReal |P b c (err c) A| +
                w A * ENNReal.ofReal |vRate L x|) := tsum_congr fun A => by
              rw [← mul_add, ← mul_add]
              ac_rfl
          _ = _ := by
            simp_rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_right]
      _ ≤ ENNReal.ofReal (S x * jac x) * ENNReal.ofReal Berr := by
        apply mul_le_mul_right
        refine (add_le_add (add_le_add hn1 hn2)
          ((mul_le_mul' hroot (ENNReal.ofReal_le_ofReal hδ)).trans_eq (one_mul _))).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [Berr]
        nlinarith [Real.sqrt_nonneg d, Real.sqrt_nonneg B,
          mul_nonneg (Real.sqrt_nonneg B) (mul_nonneg hh (Real.sqrt_nonneg d))]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hcap]
        apply ENNReal.ofReal_le_ofReal
        have hf : 1 ≤ 2 * (1 + vRate L x) := by linarith [hvr x hx]
        have hq := mul_le_mul_of_nonneg_left hf
          (mul_nonneg hcap (show 0 ≤ Berr by dsimp [Berr]; positivity))
        linarith only [hq, show S x * jac x * Berr * (2 * (1 + vRate L x)) =
          2 * Berr * (S x * (1 + vRate L x) * jac x) by ring]
  have hnorm := weighted_abs_derivative w (Auxiliary52.wgt_finite L b)
    (by exact_mod_cast hbt) F f' (fun x => 2 * Berr * S x)
    (fun x => 2 * Berr * (S x * (1 + vRate L x) * jac x)) hF
    (fun x hx => ((hdS x hx).const_mul _).mono (fun _ hy => b.coe_nonneg.trans hy.1))
    (fun x hx => mul_nonneg (by dsimp [Berr]; positivity)
      (mul_nonneg (mul_nonneg (hSpos x hx).le
        (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (hvr x hx))) (hspeed x hx))) hsum
  have hsN (x : ℝ) (hx : x ∈ Set.Icc (b : ℝ) t) :
      (∑' A, w A * ENNReal.ofReal |F x A|) =
        ENNReal.ofReal (S x) * N (fun A => U1 x.toNNReal A - 1) := by
    dsimp only [N]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun A => ?_
    by_cases hA : A.Nonempty
    · simp only [F, hA, ite_true, abs_mul, abs_of_nonneg (hSpos x hx).le,
        ENNReal.ofReal_mul (hSpos x hx).le]
      exact mul_left_comm _ _ _
    · have hw0 : w A = 0 := by
        by_contra h
        exact hA (Auxiliary52.wgt_nonempty h)
      simp [hw0]
  have htmem : (t : ℝ) ∈ Set.Icc (b : ℝ) t := ⟨by exact_mod_cast hbt, le_rfl⟩
  have hbmem : (b : ℝ) ∈ Set.Icc (b : ℝ) t := ⟨le_rfl, by exact_mod_cast hbt⟩
  rw [hsN _ htmem, hsN _ hbmem, Real.toNNReal_coe, Real.toNNReal_coe] at hnorm
  rw [← hN]
  have hSnonneg := (hSpos _ htmem).le
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (hSpos _ htmem)).ne'
    ENNReal.ofReal_ne_top).mp (hnorm.trans ?_)
  have hs₂ : ENNReal.ofReal (S b) * N (fun A => U1 b A - 1) ≤
      ENNReal.ofReal (S t * (2 * Real.exp (-h/2))) := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hcompare) hi).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hrest : ENNReal.ofReal (2 * Berr * S t - 2 * Berr * S b) ≤
      ENNReal.ofReal (S t * (C * (1 + h) * Real.sqrt d)) := by
    apply ENNReal.ofReal_le_ofReal
    have hs₁ : 0 ≤ 2 * Berr * S b := mul_nonneg (by dsimp [Berr]; positivity) (hSpos _ hbmem).le
    have hs₂ : 2 * Berr ≤ C * (1 + h) * Real.sqrt d := by
      dsimp only [Berr, C]
      nlinarith [Real.sqrt_nonneg B, Real.sqrt_nonneg d,
        mul_nonneg (Real.sqrt_nonneg d) hh]
    linarith only [mul_le_mul_of_nonneg_right hs₂ hSnonneg, hs₁]
  refine (add_le_add hs₂ hrest).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hSnonneg]
  congr 1
  ring

end Auxiliary1038
end Z6
end
