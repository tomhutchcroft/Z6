module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Exit
public import Z6.TwoPoint.Tilt.TiltedRow
public import Z6.TwoPoint.Tilt.Iterate
public import Z6.TwoPoint.Library
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Propagation of one exponential moment
-/

public section
open MeasureTheory Filter Asymptotics Set
open scoped NNReal ENNReal Topology Classical Nat

namespace Z6.TwoPoint.Tilt

/-- Hölder in the tilt, in its linear form. -/
theorem tilt_interp {L : ℕ} {β : ℝ≥0} (hβ : Subcritical L β) {i : Fin 6} {a r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1)
    (hs : Summable (tilted L β i a)) (h2 : (∑' x, tilted L β i a x) ≤ 2) :
    Summable (tilted L β i (r * a)) ∧ (∑' x, tilted L β i (r * a) x) ≤ 1 + r := by
  have hle (x : Pt) : tilted L β i (r * a) x ≤
      (1 - r) * normalizedTwoPoint L β x + r * tilted L β i a x := by
    have h1 := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (a * x i)) (sub_nonneg.2 hr.2) hr.1
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (normalizedTwoPoint_nonneg L β x)
    simp only [tilted, expWeight]
    rw [mul_assoc r a]
    linarith
  have hsum := ((summable_normalizedTwoPoint hβ).mul_left (1 - r)).add (hs.mul_left r)
  have hs' : Summable (tilted L β i (r * a)) := Summable.of_nonneg_of_le
    (fun x => mul_nonneg (normalizedTwoPoint_nonneg L β x) (Real.exp_pos _).le) hle hsum
  refine ⟨hs', (hs'.tsum_le_tsum hle hsum).trans ?_⟩
  rw [((summable_normalizedTwoPoint hβ).mul_left (1 - r)).tsum_add (hs.mul_left r), tsum_mul_left,
    tsum_mul_left, tsum_normalizedTwoPoint hβ]
  nlinarith [hr.1]

theorem stepTilt_bounds {L : ℕ} (hL : 1 ≤ L) (i : Fin 6) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    0 ≤ stepTilt L i b ∧ stepTilt L i b ≤ Real.exp L := by
  have h1 := tsum_interaction_real hL
  have hs : Summable (interaction L) := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h] at h1
    exact zero_ne_one h1
  have h0 (v : Pt) : 0 ≤ interaction L v * expWeight i b v :=
    mul_nonneg (Bridge.interaction_nonneg L v) (Real.exp_pos _).le
  have hle (v : Pt) : interaction L v * expWeight i b v ≤ interaction L v * Real.exp L := by
    by_cases hv : interaction L v = 0
    · simp [hv]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Bridge.interaction_nonneg L v)
    have h2 : |v i| ≤ (L : ℤ) := by
      by_contra h
      exact hv (by rw [interaction, ite_eq_right]; exact fun h' => h (h'.2 i))
    have h3 : |(v i : ℝ)| ≤ L := by exact_mod_cast h2
    calc b * (v i : ℝ) ≤ b * |(v i : ℝ)| := mul_le_mul_of_nonneg_left (le_abs_self _) hb.1
      _ ≤ 1 * L := mul_le_mul hb.2 h3 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine ⟨tsum_nonneg h0, ?_⟩
  refine ((Summable.of_nonneg_of_le h0 hle (hs.mul_right _)).tsum_le_tsum hle
    (hs.mul_right _)).trans ?_
  rw [tsum_mul_right, h1, one_mul]

theorem positiveError_le (L : ℕ) (β : ℝ≥0) (i : Fin 6) (b g : ℝ) :
    positiveError L β i b g ≤ volumeBiased L β (fun K => ENNReal.ofReal
      (expMean i b K * |Drow L β i (-b) K - g * expMean i (-b) K|)) := by
  unfold positiveError volumeBiased
  gcongr with ω
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (max_le (le_abs_self _) (abs_nonneg _)) ?_)
  exact div_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) ENNReal.toReal_nonneg

/-- The numerical closure of the criterion. -/
private theorem closure_arith {θ p g q m e : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 4) (hp0 : 0 ≤ p)
    (hp : p ≤ 1 - θ + θ / 100) (hg : g ≤ 1 + θ / 4) (hq : q ≤ θ / 100)
    (hm : m ≤ 1.1) (he : e ≤ 0.1) :
    0 < 1 - p * g - q ∧ θ * ((m + e) / (1 - p * g - q)) ≤ 2 := by
  have h1 : p * g ≤ (1 - θ + θ / 100) * (1 + θ / 4) :=
    (mul_le_mul_of_nonneg_left hg hp0).trans (mul_le_mul_of_nonneg_right hp (by linarith))
  have h2 : 2 / 3 * θ ≤ 1 - p * g - q := by nlinarith
  have h3 : 0 < 1 - p * g - q := by linarith
  refine ⟨h3, ?_⟩
  rw [mul_div_assoc', div_le_iff₀ h3]
  nlinarith

private theorem ratio_small {ρ : ℝ} (h0 : 0 ≤ ρ) (h2 : ρ ^ 2 ≤ 2 * Real.exp (-240)) :
    ρ ≤ Real.exp (-100) / 4 ∧ ρ ≤ 0.1 := by
  have hsmall {a c : ℝ} (hc : 0 < c) (h : c ≤ a + 1) : Real.exp (-a) ≤ 1 / c := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hc (h.trans (Real.add_one_le_exp a))
  have h1 : Real.exp (-240) = Real.exp (-40) * Real.exp (-100) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h3 : Real.exp (-40) ≤ 1 / 32 := hsmall (by norm_num) (by norm_num)
  have h4 : Real.exp (-100) ≤ 1 / 101 := hsmall (by norm_num) (by norm_num)
  have h5 : 2 * Real.exp (-240) ≤ (Real.exp (-100) / 4) ^ 2 := by
    rw [h1]
    have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (Real.exp (-100)))
    linarith
  have h6 : ρ ≤ Real.exp (-100) / 4 := (sq_le_sq₀ h0 (by positivity)).1 (h2.trans h5)
  exact ⟨h6, by linarith⟩

private theorem gain_small {θ A ρ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 4) (hA : A ∈ Ioc (0 : ℝ) 1)
    (h2 : ρ ^ 2 ≤ 2 * θ) :
    0 ≤ (1 - (A * ρ) ^ 2 / 12)⁻¹ ∧ (1 - (A * ρ) ^ 2 / 12)⁻¹ ≤ 1 + θ / 4 := by
  have hv2 : (A * ρ) ^ 2 ≤ 2 * θ := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg ρ) (pow_le_one₀ hA.1.le hA.2)).trans h2
  have hc : 0 < 1 - (A * ρ) ^ 2 / 12 := by linarith
  refine ⟨(inv_pos.2 hc).le, ?_⟩
  rw [inv_le_iff_one_le_mul₀ hc]
  have h3 : (1 + θ / 4) * (1 - 2 * θ / 12) ≤ (1 + θ / 4) * (1 - (A * ρ) ^ 2 / 12) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine le_trans ?_ h3
  have h4 : θ * θ ≤ 1 / 4 * θ := mul_le_mul_of_nonneg_right hθ1 hθ.le
  linarith

/-- One time step of length `240`, with the late-time estimates as hypotheses. -/
private theorem step_core {L : ℕ} (hL : 1 ≤ L) {s CG C θ : ℝ} (hCG : 0 < CG) (hC : 0 < C)
    (hθdef : θ = Real.exp (-240)) (hθ : 0 < θ) (hθsmall : θ ≤ 1 / 4)
    (hGs : (flowG L (intAt L s))⁻¹ ≤ CG * s ^ (2 / 7 : ℝ))
    (hξs : 1 ≤ len L s) (hξt : 1 ≤ len L (s + 240))
    (hrows : ∀ (i : Fin 6) (A v : ℝ), A ∈ Ioc (0 : ℝ) 1 →
      v ∈ Icc (0 : ℝ) (A * Real.exp (-100) / 4) →
      Summable (tilted L (intAt L s) i (A / len L s)) →
      (∑' x, tilted L (intAt L s) i (A / len L s) x) ≤ 2 →
      volumeBiased L (intAt L s) (fun K => ENNReal.ofReal (expMean i (v / len L s) K *
        |Drow L (intAt L s) i (-(v / len L s)) K -
          (1 - v ^ 2 / 12)⁻¹ * expMean i (-(v / len L s)) K|)) ≤
        ENNReal.ofReal (C * s ^ (-(40/100) : ℝ)))
    (hs : 0 < s)
    (hp : kappa L (intAt L s) (intAt L (s + 240)) * flowG L (intAt L s) *
      chiReal L (intAt L s) ≤ 1 - θ + θ / 100)
    (hξr : (len L s / len L (s + 240)) ^ 2 ≤ θ + θ / 100)
    (herr1 : CG * Real.exp L * C * s ^ (-(4 / 35) : ℝ) ≤ θ / 100)
    (herr2 : C * s ^ (-(40 / 100) : ℝ) ≤ 0.1) {A : ℝ} (hA : A ∈ Ioc (0 : ℝ) 1)
    (hgood : Good L A s) : Good L A (s + 240) := by
  intro i
  obtain ⟨hsum, h2⟩ := hgood i
  set t := s + 240 with ht
  have ht0 : 0 ≤ t := by linarith
  set βs := intAt L s
  set βt := intAt L t
  have hβs := (intAt_spec hL hs.le).1
  have hβt := (intAt_spec hL ht0).1
  have hle : βs ≤ βt := intAt_mono hL hs.le (by linarith)
  have hG0 : 0 < flowG L βs := flowG_pos hL hβs
  have hχs : chiReal L βs = Real.exp s := chi_intAt hL hs.le
  have hχt : chiReal L βt = Real.exp t := chi_intAt hL ht0
  have hξs0 : 0 < len L s := by linarith
  have hξt0 : 0 < len L t := by linarith
  set ρ := len L s / len L t with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ2 : ρ ^ 2 ≤ 2 * θ := by linarith
  rw [hθdef] at hρ2
  obtain ⟨hρe, hρ1⟩ := ratio_small hρ0 hρ2
  rw [← hθdef] at hρ2
  set b := A / len L t with hb
  have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨by have := hA.1; positivity,
    by rw [hb, div_le_one hξt0]; linarith [hA.2]⟩
  -- the earlier tilt
  set v := A * ρ with hv
  have hvb : v / len L s = b := by rw [hv, hρ, hb]; field_simp
  have hvI : v ∈ Icc (0 : ℝ) (A * Real.exp (-100) / 4) := by
    refine ⟨mul_nonneg hA.1.le hρ0, ?_⟩
    rw [hv, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hρe hA.1.le
  have hrb : ρ * (A / len L s) = b := by rw [hρ, hb]; field_simp
  obtain ⟨hM, hm⟩ := tilt_interp hβs (r := ρ) ⟨hρ0, by linarith⟩ hsum h2
  rw [hrb] at hM hm
  -- the row error
  set g := (1 - v ^ 2 / 12)⁻¹ with hgdef
  obtain ⟨hg0, hg⟩ : 0 ≤ g ∧ g ≤ 1 + θ / 4 := gain_small hθ hθsmall hA hρ2
  have hη : positiveError L βs i b g ≤ ENNReal.ofReal (C * s ^ (-(40 / 100) : ℝ)) := by
    have h1 := hrows i A v hA hvI hsum h2
    rw [hvb] at h1
    exact (positiveError_le L βs i b g).trans h1
  have hs40 : 0 ≤ C * s ^ (-(40 / 100) : ℝ) := by positivity
  have hηr : (positiveError L βs i b g).toReal ≤ C * s ^ (-(40 / 100) : ℝ) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hη
    rwa [ENNReal.toReal_ofReal hs40] at this
  obtain ⟨-, hcrit⟩ := tiltCriterion L hL βs βt hβs hle i b g hg0 hM
  set η := (positiveError L βs i b g).toReal
  have hη0 : 0 ≤ η := ENNReal.toReal_nonneg
  set κ := kappa L βs βt
  have hκ0 : 0 ≤ κ := Exit.kappa_nonneg L hle
  set p := κ * flowG L βs * chiReal L βs with hpdef
  have hχ0 : 0 < chiReal L βs := by rw [hχs]; exact Real.exp_pos _
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by linarith
  obtain ⟨hJ0, hJ1⟩ := stepTilt_bounds hL i hb01
  have hq : p * κ * stepTilt L i b * chiReal L βs * η ≤ θ / 100 := by
    have h1 : p * κ * stepTilt L i b * chiReal L βs * η =
        p ^ 2 * (flowG L βs)⁻¹ * stepTilt L i b * η := by
      rw [hpdef]; field_simp
    rw [h1]
    calc _ ≤ 1 * (CG * s ^ (2 / 7 : ℝ)) * Real.exp L * (C * s ^ (-(40 / 100) : ℝ)) := by
          gcongr
          exact pow_le_one₀ hp0 hp1
      _ = CG * Real.exp L * C * (s ^ (2 / 7 : ℝ) * s ^ (-(40 / 100) : ℝ)) := by ring
      _ = CG * Real.exp L * C * s ^ (-(4 / 35) : ℝ) := by
          rw [← Real.rpow_add hs]; norm_num
      _ ≤ _ := herr1
  have hpη : p * η ≤ 0.1 := by
    calc p * η ≤ 1 * (C * s ^ (-(40 / 100) : ℝ)) := by gcongr
      _ ≤ _ := by rw [one_mul]; exact herr2
  obtain ⟨hd, hfin⟩ := closure_arith (m := ∑' x, tilted L βs i b x) hθ hθsmall hp0 hp hg hq
    (by linarith) hpη
  obtain ⟨hlater, hbound⟩ := hcrit hd
  have hχt0 : 0 < chiReal L βt := by rw [hχt]; exact Real.exp_pos _
  have htilt : tilted L βt i b = fun x => (chiReal L βt)⁻¹ * (expWeight i b x * tau L βt x) := by
    ext x
    rw [tilted, normalizedTwoPoint, tau]
    ring
  rw [htilt]
  refine ⟨hlater.mul_left _, ?_⟩
  rw [tsum_mul_left]
  have hχr : (chiReal L βt)⁻¹ * chiReal L βs = θ := by
    rw [hχt, hχs, ← Real.exp_neg, ← Real.exp_add, hθdef, ht]; ring_nf
  calc _ ≤ (chiReal L βt)⁻¹ * _ := mul_le_mul_of_nonneg_left hbound (inv_pos.2 hχt0).le
    _ = ((chiReal L βt)⁻¹ * chiReal L βs) * (((∑' x, tilted L βs i b x) + p * η) /
        (1 - p * g - p * κ * stepTilt L i b * chiReal L βs * η)) := by ring
    _ ≤ 2 := by rw [hχr]; exact hfin

/-- One time step of length `240`. -/
theorem good_step : ∀ᶠ L : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ A ∈ Ioc (0 : ℝ) 1,
    Good L A s → Good L A (s + 240) := by
  filter_upwards [late_data, tilted_row] with L ⟨hL, ⟨CG, hCG, hG⟩, hlen, hratio⟩ ⟨C, hC, hrow⟩
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = Real.exp (-240) := ⟨_, rfl⟩
  have hθ : 0 < θ := hθdef ▸ Real.exp_pos _
  have hθsmall : θ ≤ 1 / 4 := by
    have h1 := Real.add_one_le_exp (240 : ℝ)
    rw [hθdef, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsh : Tendsto (fun t : ℝ => t + 240) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hdec (K a : ℝ) (ha : 0 < a) : Tendsto (fun s : ℝ => K * s ^ (-a)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop ha).const_mul K
  filter_upwards [hG, hlen, hsh.eventually hlen, hrow, eventually_gt_atTop 0,
    hratio 240 (θ / 100) (by norm_num) (by positivity),
    (hdec (CG * Real.exp L * C) (4 / 35) (by norm_num)).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < θ / 100)),
    (hdec C (40 / 100) (by norm_num)).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 0.1))]
    with s hGs hξs hξt hrows hs ⟨hp, hξr⟩ herr1 herr2
  rw [← hθdef] at hp hξr
  exact fun A hA hgood => step_core hL hCG hC hθdef hθ hθsmall hGs hξs hξt hrows hs hp hξr
    herr1 herr2 hA hgood

end Z6.TwoPoint.Tilt
end
