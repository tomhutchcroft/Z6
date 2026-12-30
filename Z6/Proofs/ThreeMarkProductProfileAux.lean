module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZeroAux2
import Z6.Proofs.CycleProfilesOnInitialHistoryAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Assembly.PhiBounds
import Z6.Foundations.SmallFrequency
import Z6.Foundations.FlowVariables
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux

/-! # Estimates for the three-mark product profile -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary1203

private theorem representative {ξ : ℝ} (hξ : 0 < ξ) (θ : UnitAddTorus (Fin 6)) :
    ∃ w : EuclideanSpace ℝ (Fin 6), ‖w‖ = torusFreqNorm θ * ξ ∧
      θ = F19.rescaledTorusFrequency ξ w := by
  let a (i : Fin 6) : ℝ := AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)
  have he (i : Fin 6) : (a i : UnitAddCircle) = θ i := AddCircle.coe_equivIoc
  have hn (i : Fin 6) : ‖θ i‖ = |a i| := by
    rw [← he i]
    apply (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2
    have ha : a i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
      (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).property
    rw [abs_one]
    exact abs_le.2 ⟨ha.1.le, by linarith only [ha.2]⟩
  refine ⟨(2 * Real.pi * ξ) • (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin 6)), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), EuclideanSpace.norm_eq, torusFreqNorm]
    simp only [hn, Real.norm_eq_abs]
    ring
  · funext i
    simp only [F19.rescaledTorusFrequency, PiLp.smul_apply, smul_eq_mul]
    rw [mul_div_cancel_left₀ _ (by positivity), he]

open Auxiliary853

private theorem triple_sub_one (a b c : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a * (b * c) - 1‖ ≤ ‖a - 1‖ + ‖b - 1‖ + ‖c - 1‖ := by
  rw [show a * (b * c) - 1 = (a - 1 + a * (b - 1)) + a * b * (c - 1) by ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add le_rfl ?_)) ?_)
  · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) ha
  · rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)

private theorem initial_test {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (h : Fin 3 → UnitAddTorus (Fin 6))
    (hh : ∀ i, ∃ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ ρ ∧
      h i = F19.rescaledTorusFrequency (corrLength L β) w)
    (A : Set (Fin 6 → ℤ)) :
    let G := (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (h i) A
    ‖G‖ ≤ normalizedVolume L β A ∧
    ENNReal.ofReal ‖G - (normalizedVolume L β A : ℂ)‖ ≤
      2 * devBound L β (fun x => R * corrLength L β < ‖latticeEuclid x‖)
        (ENNReal.ofReal (2 * R * ρ)) A := by
  dsimp only
  by_cases hA : A.Finite
  · obtain ⟨F, rfl⟩ := hA.exists_finset_coe
    have hZ : 0 ≤ normalizedVolume L β F :=
      div_nonneg ENNReal.toReal_nonneg (zetaReal_pos' hβ).le
    have hu (i) : ‖fourierMark (h i) F‖ ≤ 1 := by
      obtain ⟨w, -, he⟩ := hh i
      rw [he]; exact norm_fourierMark_le_one hξ w F
    constructor
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ, norm_prod]
      exact mul_le_of_le_one_right hZ (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hu i))
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simp [normalizedVolume_empty]
    have hn : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
    let g := ((F.filter fun x => R * corrLength L β < ‖latticeEuclid x‖).card : ℝ) / (F.card : ℝ)
    have hg0 : 0 ≤ g := by unfold g; positivity
    have he (i) : ‖fourierMark (h i) F - 1‖ ≤ 2 * g + R * ρ := by
      obtain ⟨w, hw, hw'⟩ := hh i
      rw [hw']; exact norm_fourierMark_sub_one_le hξ hR.le w hw F hF
    have hreal : ‖(normalizedVolume L β F : ℂ) * (∏ i, fourierMark (h i) F) -
        (normalizedVolume L β F : ℂ)‖ ≤ 2 * (normalizedVolume L β F * (4 * g + 2 * R * ρ)) := by
      rw [← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ,
        Fin.prod_univ_three, mul_assoc, mul_left_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ hZ
      refine (triple_sub_one _ _ _ (hu 0) (hu 1)).trans ?_
      linarith only [he 0, he 1, he 2, hg0, mul_nonneg hR.le hρ]
    have hgE : ENNReal.ofReal g =
        ((F.filter fun x => R * corrLength L β < ‖latticeEuclid x‖).card : ℝ≥0∞) /
          (F.card : ℝ≥0∞) := by
      unfold g
      rw [ ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hZ,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      hgE, devBound, finLift_coe]
    norm_num
    exact le_of_eq (by ring)
  · simp [normalizedVolume_infinite L β hA]

theorem initial_mark {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) {C : ℝ} (hC : 0 < C)
    (hm : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ≤
      ENNReal.ofReal C) {d : ℝ} (hd : 0 < d) (k : Fin 3 → UnitAddTorus (Fin 6))
    (hr : ∀ i, torusFreqNorm (k i) * corrLength L β ≤
      4 * d ^ (1 / 4 : ℝ)) :
    ‖volumeBiasedComplex L β (fun _ A =>
      (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A) - 1‖ ≤
      24 * C ^ (1 / 2 : ℝ) * d ^ (1 / 8 : ℝ) := by
  have hrep (i) : ∃ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 4 * d ^ (1 / 4 : ℝ) ∧
      k i = F19.rescaledTorusFrequency (corrLength L β) w := by
    obtain ⟨w, hw, he⟩ := representative hξ (k i)
    exact ⟨w, hw.le.trans (hr i), he⟩
  let R := d ^ (-(1 / 8 : ℝ))
  let ρ := 4 * d ^ (1 / 4 : ℝ)
  have hR : 0 < R := by unfold R; positivity
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hsq : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal (C ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num)]
    exact ENNReal.rpow_le_rpow hm (by norm_num)
  have htail := spatial_tail hβ hξ hR
  dsimp only at htail
  obtain ⟨-, -, -, h2q, h3⟩ := htail
  set q := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) *
    finLift (fun F => ((F.filter fun x : Fin 6 → ℤ => R * corrLength L β < ‖latticeEuclid x‖).card :
      ℝ≥0∞) / (F.card : ℝ≥0∞)) A) with hq
  have hq' : q ≤ ENNReal.ofReal (C ^ (1 / 2 : ℝ)) / ENNReal.ofReal R := by
    have h2 := h2q.trans h3
    rw [mul_div_assoc] at h2
    have h2' := (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).1 h2
    exact h2'.trans (by gcongr)
  have hdev := volumeBiased_devBound_le hβ
    (fun x : Fin 6 → ℤ => R * corrLength L β < ‖latticeEuclid x‖)
    (c := ENNReal.ofReal (2 * R * ρ)) ENNReal.ofReal_ne_top
  have hT : volumeBiased L β (devBound L β (fun x : Fin 6 → ℤ => R * corrLength L β < ‖latticeEuclid x‖)
      (ENNReal.ofReal (2 * R * ρ))) ≤
      ENNReal.ofReal (4 * C ^ (1 / 2 : ℝ) / R + 2 * R * ρ * C ^ (1 / 2 : ℝ)) := by
    refine hdev.trans ?_
    calc 4 * q + ENNReal.ofReal (2 * R * ρ) * volumeBiased L β
          (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ^ (1 / 2 : ℝ)
        ≤ 4 * (ENNReal.ofReal (C ^ (1 / 2 : ℝ)) / ENNReal.ofReal R) +
            ENNReal.ofReal (2 * R * ρ) * ENNReal.ofReal (C ^ (1 / 2 : ℝ)) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_div_of_pos hR, ← ENNReal.ofReal_mul (by positivity),
            show 4 * C ^ (1 / 2 : ℝ) / R = 4 * (C ^ (1 / 2 : ℝ) / R) by ring,
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num), ENNReal.ofReal_ofNat]
  let G := fun A => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
  have hG : Measurable G := by
    apply (measurable_const (a := (0 : ℂ))).measurable_of_countable_ne
    refine Set.Countable.ofPred_finite.mono fun A hA => ?_
    by_contra hn
    exact hA (by simp [G, normalizedVolume_infinite L β hn])
  let B := devBound L β (fun x => R * corrLength L β < ‖latticeEuclid x‖)
      (ENNReal.ofReal (2 * R * ρ))
  have hB : volumeBiased L β (fun A => 2 * B A) ≤
      ENNReal.ofReal (2 * (4 * C ^ (1 / 2 : ℝ) / R + 2 * R * ρ * C ^ (1 / 2 : ℝ))) := by
    simp only [volumeBiased_eq_lintegral hβ, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [← volumeBiased_eq_lintegral hβ]
    exact mul_le_mul_right hT _
  have hpw := initial_test hβ hξ hR hρ k hrep
  have h := (norm_vbc_sub_one_le hβ G hG (fun A => (hpw A).1) _
    (hB.trans_lt ENNReal.ofReal_lt_top) (fun A => (hpw A).2)).trans
      (ENNReal.toReal_le_of_le_ofReal (by positivity) hB)
  dsimp only [R, ρ] at h
  refine h.trans (le_of_eq ?_)
  have hp : d ^ (1 / 4 : ℝ) = d ^ (1 / 8 : ℝ) * d ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hd]; norm_num
  rw [hp, Real.rpow_neg hd.le]
  field_simp
  ring

/-- Integrate a uniform bound in flow time along a real intensity interval. -/
theorem variation {L : ℕ} {a b : ℝ≥0} (hab : a ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {F : ℝ → ℂ} {B : ℝ}
    (h : ∀ y ∈ Set.Icc a b, 0 < flowG L y ∧
      ∃ D : ℂ, HasDerivWithinAt F ((derivWithin (flowTime L) (Set.Ici 0) (y : ℝ) : ℝ) * D)
        (Set.Ici 0) (y : ℝ) ∧ ‖D‖ ≤ B) :
    ‖F b - F a‖ ≤ B * (flowTime L b - flowTime L a) := by
  let t := flowTime L
  let t' := derivWithin t (Set.Ici 0)
  have hp (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) :
      0 < t' x ∧ HasDerivWithinAt t (t' x) (Set.Ici 0) x ∧
      ∃ D : ℂ, HasDerivWithinAt F ((t' x : ℂ) * D) (Set.Ici 0) x ∧ ‖D‖ ≤ B := by
    have hx0 := a.coe_nonneg.trans hx.1
    let y : ℝ≥0 := ⟨x, hx0⟩
    have hy : y ∈ Set.Icc a b := hx
    obtain ⟨hg, hd⟩ := h y hy
    have hc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using hb)
    have ht : 0 < t' x := by
      unfold t' t
      rw [derivWithin_flowTime hx0 hc]
      exact mul_pos hg (chiReal_pos hc)
    exact ⟨ht, (differentiableWithinAt_of_derivWithin_ne_zero ht.ne').hasDerivWithinAt, hd⟩
  choose! D hD hB using fun x hx => (hp x hx).2.2
  have hs : Set.Icc (a : ℝ) b ⊆ Set.Ici 0 := fun _ hx => a.coe_nonneg.trans hx.1
  have hF (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) :=
    (hD x hx).sub_const (F a)
  have hT (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) :=
    ((hp x hx).2.1.sub_const (t a)).const_mul B
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun x => F x - F a) (f' := fun x => (t' x : ℂ) * D x)
    (B := fun x => B * (t x - t a)) (B' := fun x => B * t' x)
    (fun x hx => ((hF x hx).mono hs).continuousWithinAt)
    (fun x hx => (hF x (Set.Ico_subset_Icc_self hx)).mono
      (Set.Ici_subset_Ici.mpr (a.coe_nonneg.trans hx.1))) (by simp)
    (fun x hx => ((hT x hx).mono hs).continuousWithinAt)
    (fun x hx => (hT x (Set.Ico_subset_Icc_self hx)).mono
      (Set.Ici_subset_Ici.mpr (a.coe_nonneg.trans hx.1))) ?_ (show (b : ℝ) ∈
        Set.Icc (a : ℝ) b from ⟨hab, le_rfl⟩)
  intro x hx
  have hx' := Set.Ico_subset_Icc_self hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp x hx').1.le, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB x hx') (hp x hx').1.le

private theorem log_bound {d : ℝ} (hd : 0 < d) :
    Real.log (1 / d) ≤ 8 * d ^ (-(1 / 8 : ℝ)) := by
  have h := Real.log_le_rpow_div (one_div_nonneg.mpr hd.le) (by norm_num : (0 : ℝ) < 1 / 8)
  rw [one_div, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le] at h
  simpa [mul_comm] using h

theorem small_scale {C c d : ℝ} (hC : 0 < C) (hc : 0 < c) (hd : 0 < d) (hd1 : d ≤ 1)
    (h1 : d ≤ (1 / (8 * C)) ^ 2) (h2 : d ≤ (c / 2) ^ 2) :
    C * d * Real.log (1 / d) ≤ 1 ∧ 2 * d ≤ c * Real.sqrt d := by
  have hs : d ^ (1 / 2 : ℝ) ≤ 1 / (8 * C) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, h1⟩
  constructor
  · calc
      _ ≤ C * d * (8 * d ^ (-(1 / 8 : ℝ))) :=
        mul_le_mul_of_nonneg_left (log_bound hd) (by positivity)
      _ = 8 * C * d ^ (1 + -(1 / 8 : ℝ)) := by rw [Real.rpow_add hd, Real.rpow_one]; ring
      _ ≤ 8 * C * (1 / (8 * C)) := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)).trans hs) (by positivity)
      _ = 1 := by field_simp
  · have := (Real.sqrt_le_iff).mpr (show 0 ≤ c / 2 ∧ d ≤ (c / 2) ^ 2 from ⟨by positivity, h2⟩)
    nlinarith only [mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg d), Real.sq_sqrt hd.le]

theorem radii {L : ℕ} {s t : ℝ≥0} {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hξ : 0 < corrLength L t) (h : flowTime L s ≤ flowTime L t)
    (hw : xiSqReal L s / (xiSqReal L t * Real.exp (-(flowTime L t - flowTime L s))) - 1 ≤ 1)
    (θ : UnitAddTorus (Fin 6))
    (hθ : torusFreqNorm θ * corrLength L t ≤ 2 * d ^ (-(1 / 1000000 : ℝ))) :
    max 1 (torusFreqNorm θ * corrLength L s) ≤ 4 * d ^ (-(1 / 1000000 : ℝ)) ∧
    (flowTime L t - flowTime L s = Real.log (1 / d) →
      torusFreqNorm θ * corrLength L s ≤ 4 * d ^ (1 / 4 : ℝ)) := by
  let u := Real.exp (-(flowTime L t - flowTime L s))
  have hu : 0 < u := Real.exp_pos _
  have ht : 0 < xiSqReal L t := Real.sqrt_pos.mp hξ
  have hsq : xiSqReal L s ≤ 2 * (xiSqReal L t * u) :=
    (div_le_iff₀ (mul_pos ht hu)).mp (by unfold u; linarith only [hw])
  have hξs : corrLength L s ≤ 2 * corrLength L t * Real.sqrt u := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hu.le, corrLength, Real.sq_sqrt ht.le]
    nlinarith only [hsq, mul_pos ht hu]
  have hn : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
  have hb : torusFreqNorm θ * corrLength L s ≤
      4 * d ^ (-(1 / 1000000 : ℝ)) * Real.sqrt u := calc
    _ ≤ torusFreqNorm θ * (2 * corrLength L t * Real.sqrt u) := by gcongr
    _ = 2 * (torusFreqNorm θ * corrLength L t) * Real.sqrt u := by ring
    _ ≤ 2 * (2 * d ^ (-(1 / 1000000 : ℝ))) * Real.sqrt u := by gcongr
    _ = _ := by ring
  constructor
  · apply max_le
    · have h1 : 1 ≤ d ^ (-(1 / 1000000 : ℝ)) := by
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hd hd1
          (by norm_num : -(1 / 1000000 : ℝ) ≤ 0)
      linarith
    · refine hb.trans (mul_le_of_le_one_right (by positivity) ?_)
      exact Real.sqrt_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr h)))
  · intro he
    have hu' : u = d := by
      unfold u
      rw [he, one_div, Real.log_inv, neg_neg, Real.exp_log hd]
    refine hb.trans ?_
    rw [hu', Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hd]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) (by norm_num)

theorem in_range {x d p : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hp : 0 < p)
    (hp' : p ≤ Real.sqrt d) (hx : x ≤ 4 * d ^ (-(1 / 1000000 : ℝ))) :
    x ≤ 4 * p ^ (-(1 / 128 : ℝ)) := by
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hp hp' (by norm_num : -(1 / 128 : ℝ) ≤ 0))
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd.le]
  exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)

theorem inverse_bound {L : ℕ} {s : ℝ≥0} {θ : UnitAddTorus (Fin 6)} {A C d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1)
    (hφ : 0 < phi L s θ)
    (hr : max 1 (torusFreqNorm θ * corrLength L s) ≤ 4 * d ^ (-(1 / 1000000 : ℝ)))
    (hl : F22.psiAtFrequency L s θ / C ≤ phi L s θ)
    (hu : phi L s θ ≤ C * F22.psiAtFrequency L s θ) (hC : C ≤ A) :
    (phi L s θ)⁻¹ ≤ 3 * A * d ^ (-(2 / 1000000 : ℝ)) := by
  rw [F22.psiAtFrequency, Auxiliary138.point_profile] at hl hu
  let x := torusFreqNorm θ * corrLength L s
  have hx : 0 ≤ x := by unfold x torusFreqNorm corrLength; positivity
  have hC0 : 0 < C := pos_of_mul_pos_left (hφ.trans_le hu) (by positivity)
  have hp : 0 < 1 + x ^ 2 / 12 := by positivity
  have h1 : (phi L s θ)⁻¹ ≤ C * (1 + x ^ 2 / 12) := by
    change (1 + x ^ 2 / 12)⁻¹ / C ≤ _ at hl
    rw [inv_le_iff_one_le_mul₀ hφ]
    rw [div_le_iff₀ hC0, inv_le_iff_one_le_mul₀ hp] at hl
    linarith only [hl]
  have h2 : 1 ≤ d ^ (-(2 / 1000000 : ℝ)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hd hd1
      (by norm_num : -(2 / 1000000 : ℝ) ≤ 0)
  have h3 := pow_le_pow_left₀ hx ((le_max_right _ _).trans hr) 2
  rw [mul_pow (4 : ℝ), ← Real.rpow_mul_natCast hd.le,
    show -(1 / 1000000 : ℝ) * ↑(2 : ℕ) = -(2 / 1000000 : ℝ) by norm_num] at h3
  refine h1.trans ?_
  rw [mul_comm 3, mul_assoc]
  exact mul_le_mul hC (by linarith only [h2, h3]) hp.le (hC0.le.trans hC)

theorem denom_inv {d A : ℝ} (hd : 0 < d) (p : Fin 3 → ℝ) (hp : ∀ i, 0 < p i)
    (hi : ∀ i, (p i)⁻¹ ≤ 3 * A * d ^ (-(2 / 1000000 : ℝ))) :
    (∏ i, p i)⁻¹ ≤ (3 * A) ^ 3 * d ^ (-(6 / 1000000 : ℝ)) := by
  rw [← Finset.prod_inv_distrib]
  refine (Finset.prod_le_prod₀ (fun i _ => (inv_pos.mpr (hp i)).le) (fun i _ => hi i)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
    ← Real.rpow_mul_natCast hd.le]
  norm_num

private theorem product_diff {p q : Fin 3 → ℝ} {E : ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (he : ∀ i, |p i - q i| ≤ E) : |∏ i, p i - ∏ i, q i| ≤ 3 * E := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
      (i : Fin 3) : |x * y * (p i - q i)| ≤ E := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hx hy)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left hy hx').trans hy')).trans (he i)
  have H (i j k : Fin 3) := h (p i) (q j) (hp i).1 (hp i).2 (hq j).1 (hq j).2 k
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have h1 := h (p 0) (p 1) (hp 0).1 (hp 0).2 (hp 1).1 (hp 1).2 2
  have h2 := h (q 1) (q 2) (hq 1).1 (hq 1).2 (hq 2).1 (hq 2).2 0
  rw [abs_le] at h1 h2
  have h3 := abs_le.mp (H 0 2 1)
  rw [abs_le]
  constructor <;> linarith only [h1, h2, h3]

theorem initial_product {L : ℕ} (hL : 1 ≤ L) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (k : Fin 3 → UnitAddTorus (Fin 6))
    (hr : ∀ i, torusFreqNorm (k i) * corrLength L s ≤ 4 * d ^ (1 / 4 : ℝ)) :
    |(∏ i, phi L s (k i)) - 1| ≤ 6 * d ^ (1 / 8 : ℝ) := by
  have hp (i) := phi_bounds hL hs (k i)
  have he (i) : |phi L s (k i) - 1| ≤ 2 * d ^ (1 / 8 : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hp i).2.1)]
    refine (one_sub_phi_le hL hs (k i)).trans ?_
    have hξ : corrLength L s ^ 2 = xiSqReal L s :=
      Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rw [← hξ, ← mul_pow]
    have hb := pow_le_pow_left₀ (by unfold torusFreqNorm corrLength; positivity) (hr i) 2
    rw [mul_pow (4 : ℝ), ← Real.rpow_mul_natCast hd.le] at hb
    have hm := Real.rpow_le_rpow_of_exponent_ge hd hd1
      (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4 * ↑(2 : ℕ))
    linarith only [hm, hb, Real.rpow_pos_of_pos hd (1 / 8)]
  have hh := product_diff (p := fun i => phi L s (k i)) (q := fun _ => 1)
    (fun i => ⟨(hp i).1, (hp i).2.1⟩) (fun _ => ⟨zero_le_one, le_rfl⟩) he
  simpa only [Finset.prod_const_one, ← mul_assoc, show (3 : ℝ) * 2 = 6 by norm_num] using hh

theorem final_product {L : ℕ} (hL : 1 ≤ L) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (k : Fin 3 → UnitAddTorus (Fin 6)) {E : ℝ}
    (he : ∀ i, |(phi L t (k i))⁻¹ - 1 - (torusFreqNorm (k i) * corrLength L t) ^ 2 / 12| ≤ E) :
    |(∏ i, phi L t (k i)) - ∏ i, F22.psiAtFrequency L t (k i)| ≤ 3 * E := by
  have hp (i) := phi_bounds hL ht (k i)
  have hψ (i) : 0 ≤ F22.psiAtFrequency L t (k i) ∧ F22.psiAtFrequency L t (k i) ≤ 1 := by
    rw [F22.psiAtFrequency, Auxiliary138.point_profile]
    exact ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩
  refine product_diff (fun i => ⟨(hp i).1, (hp i).2.1⟩) hψ ?_
  intro i
  let p := phi L t (k i)
  let q := F22.psiAtFrequency L t (k i)
  let x := (torusFreqNorm (k i) * corrLength L t) ^ 2 / 12
  have hpos : 0 < p := (hp i).2.2.1.trans_le (hp i).2.2.2
  have hq : q = (1 + x)⁻¹ := Auxiliary138.point_profile _
  have hx : 0 < 1 + x := by unfold x; positivity
  have hid : q - p = p * q * (p⁻¹ - 1 - x) := by
    rw [hq]
    field_simp
    ring
  change |p - q| ≤ E
  rw [abs_sub_comm, hid, abs_mul, abs_of_nonneg (mul_nonneg hpos.le (hψ i).1)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (hψ i).1 (hp i).2.1).trans (hψ i).2)).trans (he i)

theorem rate {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (H : EntryHistory L δ M c₀ K K' T) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (hs0 : (1 / 2 : ℝ) ≤ s) (hlo : entryS0 L / 2 ≤ flowTime L s) (hhi : flowTime L s ≤ T)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hlam : flowLambda L s ≤ 2 * d)
    (k : Fin 3 → UnitAddTorus (Fin 6)) :
    |vRate L s| + ∑ i, Real.sqrt ((markVariance L s (k i)).toReal) ≤ 20 * Real.sqrt d := by
  have hc : ENNReal.ofReal (s : ℝ) < criticalIntensity L := by simpa using hs
  have hp := flowLambda_pos hL (by linarith only [hs0] : (0 : ℝ) < s) hc
  obtain ⟨-, hδ, -, hpro⟩ := H.1
  obtain ⟨-, hv, -, hm, -⟩ := hpro _ s.coe_nonneg hc hlo hhi
  rw [Real.toNNReal_coe] at hm
  have hv' : |vRate L s| ≤ 14 * d := by
    have h : |vRate L s / flowLambda L s| ≤ 7 := by
      rw [abs_le] at hv ⊢
      norm_num at hδ
      constructor <;> linarith only [hv, hδ]
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
    linarith only [h, hlam]
  have hm' (i) : Real.sqrt ((markVariance L s (k i)).toReal) ≤ 2 * Real.sqrt d := by
    have ha : markVariance L s (k i) ≤ ENNReal.ofReal (flowLambda L s) :=
      (le_iSup (markVariance L s) (k i)).trans ((le_add_self).trans hm)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hd.le]
    linarith only [hd, hlam, ENNReal.toReal_le_of_le_ofReal hp.le ha]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm' i)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsum
  have hds : d ≤ Real.sqrt d := by
    rw [Real.le_sqrt hd.le hd.le]
    exact pow_le_of_le_one hd.le hd1 (by decide)
  push_cast at hsum
  linarith only [hsum, hv', hds]

theorem slope {d C B p V : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hC : 0 < C)
    (hB : 0 < B) (hp : 0 < p) (hi : p⁻¹ ≤ B * d ^ (-(6 / 1000000 : ℝ)))
    (hv : V ≤ 20 * Real.sqrt d) : C * V / p ≤ 20 * C * B * d ^ (1 / 4 : ℝ) := by
  calc
    _ ≤ C * (20 * Real.sqrt d) * (B * d ^ (-(6 / 1000000 : ℝ))) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hv hC.le) hi (by positivity) (by positivity)
    _ = 20 * C * B * d ^ (1 / 2 + -(6 / 1000000 : ℝ)) := by
      rw [Real.rpow_add hd, Real.sqrt_eq_rpow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1
      (by norm_num)) (by positivity)

theorem combine {C B E d p q ψ : ℝ} {X Y : ℂ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hC : 0 < C) (hB : 0 < B) (hE : 0 < E)
    (hp : 0 < p) (hq : 0 < q) (hq1 : q ≤ 1)
    (hi : p⁻¹ ≤ B * d ^ (-(6 / 1000000 : ℝ)))
    (hX : ‖X - 1‖ ≤ E * d ^ (1 / 8 : ℝ))
    (hp1 : |p - 1| ≤ 6 * d ^ (1 / 8 : ℝ))
    (hvar : ‖Y / (q : ℂ) - X / (p : ℂ)‖ ≤ C * d ^ (1 / 4 : ℝ) * Real.log (1 / d))
    {U : ℝ} (hf : |q - ψ| ≤ U * d ^ (2 / 100000 : ℝ)) :
    ‖Y - (ψ : ℂ)‖ ≤ (8 * C + (E + 6) * B + U) * d ^ (2 / 100000 : ℝ) := by
  have tri (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  have hstart : ‖X / (p : ℂ) - 1‖ ≤ (E + 6) * B * d ^ (2 / 100000 : ℝ) := by
    have hp' : ‖(1 : ℂ) - (p : ℂ)‖ ≤ 6 * d ^ (1 / 8 : ℝ) := by
      rw [norm_sub_rev, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
      exact hp1
    rw [div_sub_one (Complex.ofReal_ne_zero.mpr hp.ne'), norm_div, Complex.norm_real,
      Real.norm_of_nonneg hp.le, div_eq_mul_inv]
    calc
      _ ≤ (E * d ^ (1 / 8 : ℝ) + 6 * d ^ (1 / 8 : ℝ)) * (B * d ^ (-(6 / 1000000 : ℝ))) :=
        mul_le_mul ((tri _ 1 _).trans (add_le_add hX hp')) hi (by positivity) (by positivity)
      _ = (E + 6) * B * d ^ (1 / 8 + -(6 / 1000000 : ℝ)) := by rw [Real.rpow_add hd]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1
        (by norm_num)) (by positivity)
  have hmove : ‖Y / (q : ℂ) - X / (p : ℂ)‖ ≤ 8 * C * d ^ (2 / 100000 : ℝ) := by
    refine hvar.trans ?_
    calc
      _ ≤ C * d ^ (1 / 4 : ℝ) * (8 * d ^ (-(1 / 8 : ℝ))) :=
        mul_le_mul_of_nonneg_left (log_bound hd) (by positivity)
      _ = 8 * C * d ^ (1 / 4 + -(1 / 8 : ℝ)) := by rw [Real.rpow_add hd]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1
        (by norm_num)) (by positivity)
  have hlast : ‖(q : ℂ) - (ψ : ℂ)‖ ≤ U * d ^ (2 / 100000 : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact hf
  rw [add_mul, add_mul]
  refine (tri _ (q : ℂ) _).trans (add_le_add ?_ hlast)
  have he : Y - (q : ℂ) = (Y / (q : ℂ) - 1) * q := by
    rw [sub_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hq.ne'), one_mul]
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le]
  exact (mul_le_of_le_one_right (norm_nonneg _) hq1).trans
    ((tri _ (X / (p : ℂ)) _).trans (add_le_add hmove hstart))

end Z6.Auxiliary1203

end
