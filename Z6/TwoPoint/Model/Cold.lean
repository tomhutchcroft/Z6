module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Model.Limits
public import Z6.TwoPoint.Library
public import Z6.Concentration.FirstEdge
public import Z6.Evolution.AttachmentNormalizationAux
public import Z6.Proofs.LastVisitPairDeletionBoundAux
public import Z6.Proofs.SeparatedTripleDampedTransportAux4

/-!
# Small intensities

The path count of the paper is replaced by the first edge inequality
`τ(x) ≤ ∑_y β J(y) τ(x - y)` for `x ≠ 0`, iterated.
-/

public section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Model

/-- Reaching a site which needs `n` steps costs `β ^ n`. -/
theorem twoPoint_le_pow {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (n : ℕ) :
    ∀ x : Pt, (∃ i, (L : ℤ) * n < |x i| + L) → twoPoint L β x ≤ (β : ℝ≥0∞) ^ n := by
  induction n with
  | zero => intro x _; simpa using twoPoint_le_one L β x
  | succ n ih =>
    rintro x ⟨i, hi⟩
    push_cast at hi
    have hn : (0 : ℤ) ≤ (L : ℤ) * n := by positivity
    have hx : x ≠ 0 := by
      rintro rfl
      simp only [Pi.zero_apply, abs_zero] at hi
      linarith
    refine (Auxiliary17.twoPoint_le_firstEdge L β hx).trans ?_
    calc _ ≤ ∑' y : Pt, ENNReal.ofReal (interaction L y) * ((β : ℝ≥0∞) * (β : ℝ≥0∞) ^ n) := by
          refine tsum_le_tsum fun y => ?_
          rw [ENNReal.ofReal_mul β.coe_nonneg, ENNReal.ofReal_coe_nnreal]
          by_cases hy : interaction L y = 0
          · simp [hy]
          · have h1 := abs_le_of_interaction_ne hy i
            have h2 : |x i| ≤ |(x - y) i| + |y i| := by
              have := abs_add_le ((x - y) i) (y i)
              simpa using this
            have h3 := ih (x - y) ⟨i, by linarith⟩
            calc _ ≤ (β : ℝ≥0∞) * ENNReal.ofReal (interaction L y) * (β : ℝ≥0∞) ^ n := by gcongr
              _ = _ := by ring
      _ = (β : ℝ≥0∞) ^ (n + 1) := by
          rw [ENNReal.tsum_mul_right, tsum_interaction hL, one_mul, pow_succ']

theorem tau_zero_intensity {L : ℕ} (hL : 1 ≤ L) {x : Pt} (hx : x ≠ 0) : tau L 0 x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h := twoPoint_le_pow hL 0 1 x ⟨i, by
    have : 0 < |x i| := abs_pos.2 hi
    push_cast; linarith⟩
  have h' : twoPoint L 0 x = 0 := by simpa using h
  simp [tau, h']

/-- The small intensity decay, with the exponent linear in the distance. -/
theorem tau_le_rpow {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (h0 : 0 < β) (h1 : β ≤ 1) (x : Pt) :
    tau L β x ≤ (β : ℝ) ^ (rad x / (3 * L)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set n := ⌈‖x‖ / L⌉₊ with hn
  have hex : ∃ i, (L : ℤ) * n < |x i| + L := by
    by_contra hcon
    push Not at hcon
    rcases Nat.eq_zero_or_pos n with h | h
    · have := hcon 0
      rw [h] at this
      have h2 := abs_nonneg (x 0)
      have h3 : (1 : ℤ) ≤ L := by exact_mod_cast hL
      push_cast at this
      linarith
    · have h2 : ‖x‖ ≤ (L : ℝ) * ((n : ℝ) - 1) := by
        have h3 : (1 : ℝ) ≤ n := by exact_mod_cast h
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL'.le (by linarith))).2 fun i => ?_
        rw [Int.norm_eq_abs]
        have h4 := hcon i
        have h5 : ((|x i| : ℤ) : ℝ) + L ≤ L * n := by exact_mod_cast h4
        push_cast at h5
        linarith
      have h3 : n - 1 < ⌈‖x‖ / L⌉₊ := by omega
      have h4 := Nat.lt_ceil.1 h3
      rw [Nat.cast_sub h, lt_div_iff₀ hL'] at h4
      push_cast at h4
      linarith
  have h2 : tau L β x ≤ (β : ℝ) ^ n := by
    have := ENNReal.toReal_mono (by finiteness) (twoPoint_le_pow hL β n x hex)
    simpa [tau] using this
  refine h2.trans ?_
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.2 h0) (by exact_mod_cast h1) ?_
  refine le_trans ?_ (Nat.le_ceil _)
  rw [div_le_div_iff₀ (by positivity) hL']
  have := rad_le x
  nlinarith

/-! ### The length at small intensity -/

theorem spatial_eq_tsum (L : ℕ) (β : ℝ≥0) :
    spatialSecondMoment L β = ∑' x : Pt, ENNReal.ofReal (rad x ^ 2) * twoPoint L β x := by
  have h (ω : Config) : (∑' x : cluster ω 0,
      ENNReal.ofReal (∑ i, (((x : Fin 6 → ℤ) i : ℤ) : ℝ) ^ 2)) =
      ∑' x : Pt, {η : Config | x ∈ cluster η 0}.indicator
        (fun _ => ENNReal.ofReal (rad x ^ 2)) ω := by
    rw [tsum_subtype (cluster ω 0) (fun x : Pt => ENNReal.ofReal (∑ i, ((x i : ℤ) : ℝ) ^ 2))]
    refine tsum_congr fun x => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, rad_sq]
  unfold spatialSecondMoment
  simp_rw [h]
  rw [lintegral_tsum fun x =>
    (measurable_const.indicator (measurableSet_mem_cluster x)).aemeasurable]
  exact tsum_congr fun x => lintegral_indicator_const (measurableSet_mem_cluster x) _

theorem spatial_mono (L : ℕ) {β γ : ℝ≥0} (h : β ≤ γ) :
    spatialSecondMoment L β ≤ spatialSecondMoment L γ := by
  rw [spatial_eq_tsum, spatial_eq_tsum]
  exact tsum_le_tsum fun x =>
    mul_le_mul_right (twoPoint_mono_intensity L h x) _

theorem rad_add_sq (y z : Pt) : rad (y + z) ^ 2 ≤ 2 * rad y ^ 2 + 2 * rad z ^ 2 := by
  simp only [rad_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  push_cast
  nlinarith [sq_nonneg (((y i : ℤ) : ℝ) - z i)]

/-- `χ ξ²` is at most linear in the intensity on a compact subcritical interval. -/
theorem spatial_le_linear {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : Subcritical L b) :
    ∃ M : ℝ, 0 < M ∧ ∀ β ≤ b, spatialSecondMoment L β ≤ ENNReal.ofReal (M * β) := by
  set K : ℝ≥0∞ := ENNReal.ofReal (12 * L ^ 2) * susceptibility L b +
    2 * spatialSecondMoment L b with hK
  have hKt : K ≠ ⊤ := by
    have h1 := (susceptibility_lt_top hb).ne
    have h2 : spatialSecondMoment L b ≠ ⊤ := (spatialSecondMoment_lt_top hb).ne
    rw [hK]
    finiteness
  refine ⟨K.toReal + 1, by positivity, fun β hβ => ?_⟩
  have hpt (x : Pt) : ENNReal.ofReal (rad x ^ 2) * twoPoint L β x ≤
      ∑' y : Pt, ENNReal.ofReal (rad x ^ 2) *
        ((β : ℝ≥0∞) * ENNReal.ofReal (interaction L y) * twoPoint L β (x - y)) := by
    by_cases hx : x = 0
    · subst hx
      simp [rad_sq]
    · rw [ENNReal.tsum_mul_left]
      gcongr
      refine (Auxiliary17.twoPoint_le_firstEdge L β hx).trans (le_of_eq ?_)
      exact tsum_congr fun y => by rw [ENNReal.ofReal_mul β.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hrow (y : Pt) : (∑' x : Pt, ENNReal.ofReal (rad x ^ 2) *
        ((β : ℝ≥0∞) * ENNReal.ofReal (interaction L y) * twoPoint L β (x - y))) ≤
      ENNReal.ofReal (interaction L y) * ((β : ℝ≥0∞) * K) := by
    by_cases hy : interaction L y = 0
    · simp [hy]
    have hyr : rad y ^ 2 ≤ 6 * (L : ℝ) ^ 2 := by
      rw [rad_sq]
      calc _ ≤ ∑ _i : Fin 6, (L : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
            have h : ((|y i| : ℤ) : ℝ) ≤ L := by exact_mod_cast abs_le_of_interaction_ne hy i
            rw [Int.cast_abs] at h
            exact sq_le_sq' (by linarith [neg_abs_le ((y i : ℤ) : ℝ)]) ((le_abs_self _).trans h)
        _ = _ := by simp
    rw [← (Equiv.addRight y).tsum_eq]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    calc _ ≤ ∑' z : Pt, ENNReal.ofReal (interaction L y) * ((β : ℝ≥0∞) *
          (ENNReal.ofReal (12 * L ^ 2) * twoPoint L b z +
            2 * (ENNReal.ofReal (rad z ^ 2) * twoPoint L b z))) := by
          refine tsum_le_tsum fun z => ?_
          have h1 : ENNReal.ofReal (rad (z + y) ^ 2) ≤
              ENNReal.ofReal (12 * L ^ 2) + 2 * ENNReal.ofReal (rad z ^ 2) := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by linarith [rad_add_sq z y])
          calc _ ≤ (ENNReal.ofReal (12 * L ^ 2) + 2 * ENNReal.ofReal (rad z ^ 2)) *
                ((β : ℝ≥0∞) * ENNReal.ofReal (interaction L y) * twoPoint L b z) := by
                gcongr
                exact twoPoint_mono_intensity L hβ z
            _ = _ := by ring
      _ = _ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_add,
            ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_twoPoint, ← spatial_eq_tsum]
  calc spatialSecondMoment L β ≤ _ := (spatial_eq_tsum L β).trans_le (tsum_le_tsum hpt)
    _ = _ := tsum_comm
    _ ≤ ∑' y : Pt, ENNReal.ofReal (interaction L y) * ((β : ℝ≥0∞) * K) :=
        tsum_le_tsum hrow
    _ = (β : ℝ≥0∞) * K := by rw [ENNReal.tsum_mul_right, tsum_interaction hL, one_mul]
    _ ≤ _ := by
        rw [mul_comm (K.toReal + 1), ENNReal.ofReal_mul β.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        gcongr
        exact ENNReal.le_ofReal_iff_toReal_le hKt (by positivity) |>.2 (by linarith)

/-- A single bond gives a lower bound linear in the intensity. -/
theorem bond_lower {L : ℕ} {b : ℝ≥0} {x : Pt} (hx : x ≠ 0) (hJ : 0 < interaction L x) :
    ∃ k : ℝ, 0 < k ∧ ∀ β ≤ b, k * β ≤ tau L β x := by
  refine ⟨interaction L x / (1 + b * interaction L x), by positivity, fun β hβ => ?_⟩
  have h1 : ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L x))) ≤ twoPoint L β x := by
    have h := measure_bond_open L β (Ne.symm hx)
    rw [sub_zero] at h
    rw [← h]
    exact measure_mono fun ω hω => Relation.ReflTransGen.single ⟨Ne.symm hx, hω⟩
  have h2 := (ENNReal.ofReal_le_iff_le_toReal (twoPoint_ne_top L β x)).1 h1
  refine le_trans ?_ h2
  set u := (β : ℝ) * interaction L x with hu
  have hu0 : 0 ≤ u := by positivity
  have hub : u ≤ b * interaction L x := by
    have : (β : ℝ) ≤ b := by exact_mod_cast hβ
    exact mul_le_mul_of_nonneg_right this hJ.le
  have h3 : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp u])
  calc _ = u / (1 + b * interaction L x) := by rw [hu]; ring
    _ ≤ u / (1 + u) := by gcongr
    _ = 1 - 1 / (1 + u) := by field_simp; ring
    _ ≤ _ := by linarith

theorem single_ne (a : ℤ) (ha : a ≠ 0) : (Pi.single 0 a : Pt) ≠ 0 := fun h => ha (by
  simpa using congrFun h 0)

theorem rad_single (a : ℤ) : rad (Pi.single 0 a) ^ 2 = (a : ℝ) ^ 2 := by
  rw [rad_sq, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · simp

theorem interaction_single {L : ℕ} (hL : 1 ≤ L) {a : ℤ} (ha : a ≠ 0) (haL : |a| ≤ L) :
    0 < interaction L (Pi.single 0 a) := by
  have hc : (Pi.single 0 a : Pt) ≠ 0 ∧ ∀ i, |(Pi.single 0 a : Pt) i| ≤ (L : ℤ) :=
    ⟨single_ne a ha, fun i => by
      rcases eq_or_ne i 0 with rfl | hi
      · simpa using haL
      · simp [hi]⟩
  rw [interaction_eq_ite, ite_eq_left_of_eq_true _ _ (eq_true hc)]
  exact entryJ_pos hL

/-- Two-sided linear bounds for `ξ²`. -/
theorem xiSq_bounds {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : Subcritical L b) :
    ∃ k M : ℝ, 0 < k ∧ 0 < M ∧ ∀ β ≤ b, k * β ≤ xiSqReal L β ∧ xiSqReal L β ≤ M * β := by
  obtain ⟨M, hM, hMb⟩ := spatial_le_linear hL hb
  obtain ⟨k, hk, hkb⟩ := bond_lower (b := b) (single_ne 1 one_ne_zero)
    (interaction_single hL one_ne_zero (by simpa using hL))
  have hsub (β : ℝ≥0) (h : β ≤ b) : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rw [ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.coe_le_coe.2 h).trans_lt hb
  have hχb := chiReal_pos (hsub b le_rfl)
  refine ⟨k / chiReal L b, M, by positivity, hM, fun β hβ => ?_⟩
  have h1 := one_le_chiReal (hsub β hβ)
  have h2 : chiReal L β ≤ chiReal L b := by
    simp only [chiReal_coe]
    exact ENNReal.toReal_mono (susceptibility_lt_top hb).ne (susceptibility_mono L hβ)
  have hfin : spatialSecondMoment L β ≠ ⊤ :=
    (spatialSecondMoment_lt_top (by simpa using hsub β hβ)).ne
  rw [xiSqReal, Real.toNNReal_coe]
  constructor
  · have h3 : tau L β (Pi.single 0 1) ≤ (spatialSecondMoment L β).toReal := by
      refine ENNReal.toReal_mono hfin ?_
      rw [spatial_eq_tsum]
      refine le_trans (le_of_eq ?_) (le_tsum (fun x : Pt =>
        ENNReal.ofReal (rad x ^ 2) * twoPoint L β x) (Pi.single 0 1))
      rw [rad_single]; simp
    calc _ = k * β / chiReal L b := by ring
      _ ≤ (spatialSecondMoment L β).toReal / chiReal L b := by
          gcongr; exact (hkb β hβ).trans h3
      _ ≤ _ := by gcongr
  · have h3 := ENNReal.toReal_le_of_le_ofReal (by positivity) (hMb β hβ)
    exact (div_le_self ENNReal.toReal_nonneg h1).trans h3

/-! ### The two parts of the lemma -/

theorem gaugeU_lower {r : ℝ} (hr : 2 ≤ r) : 1 / r ^ 4 ≤ gaugeU r := by
  unfold gaugeU
  gcongr
  refine Real.one_le_rpow ?_ (by norm_num)
  have := Real.log_le_log (by norm_num) hr
  linarith [Real.log_two_gt_d9]

theorem pay_power {a r : ℝ} (ha : 0 < a) (hr : 2 ≤ r) :
    Real.exp (-a * r) ≤ 24 / a ^ 4 * gaugeU r := by
  have hr0 : 0 < r := by linarith
  have h := Real.pow_div_factorial_le_exp (a * r) (by positivity) 4
  have h1 : (a * r) ^ 4 / 24 ≤ Real.exp (a * r) := by
    simpa [Nat.factorial] using h
  calc Real.exp (-a * r) = (Real.exp (a * r))⁻¹ := by rw [neg_mul, Real.exp_neg]
    _ ≤ ((a * r) ^ 4 / 24)⁻¹ := inv_anti₀ (by positivity) h1
    _ = 24 / a ^ 4 * (1 / r ^ 4) := by field_simp
    _ ≤ _ := by gcongr; exact gaugeU_lower hr

/-- Source: `tp:cold`, first part. -/
theorem smallBeta_upper {L : ℕ} (hL : 1 ≤ L) {β₁ : ℝ≥0} (hs : Subcritical L β₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : Pt, 2 ≤ rad x →
      ∀ β ≤ β₁, tau L β x ≤ C * gaugeU (rad x) * decayFactor L β c (rad x) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hdec⟩ := tau_decay hL hs
  obtain ⟨k, M, hk, hM, hxi⟩ := xiSq_bounds hL hs
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set K : ℝ := 1 + (Real.sqrt k)⁻¹ with hKdef
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hK1 : 1 ≤ K := by rw [hKdef]; linarith [inv_pos.2 hsk]
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK1
  set c : ℝ := min (1 / (3 * L)) (c₀ / (4 * (Real.log K + 1))) with hcdef
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hc1 : c ≤ 1 / (3 * L) := min_le_left _ _
  have hc2 : c * Real.log K ≤ c₀ / 4 := by
    have h : c * (4 * (Real.log K + 1)) ≤ c₀ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  refine ⟨c, Real.sqrt C₀ * (24 / (c₀ / 4) ^ 4), hc, by positivity, fun x hx β hβ => ?_⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : rad (0 : Pt) = 0 := by simpa using rad_sq 0
    linarith
  rcases eq_or_ne β 0 with rfl | hβ0
  · rw [tau_zero_intensity hL hx0, decayFactor, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_zero]
  have hβp : 0 < β := pos_iff_ne_zero.2 hβ0
  have hβr : (0 : ℝ) < β := NNReal.coe_pos.2 hβp
  have hne : (β : ℝ≥0∞) ≠ criticalIntensity L :=
    ((ENNReal.coe_le_coe.2 hβ).trans_lt hs).ne
  rw [decayFactor, ite_eq_right_of_eq_false _ _ (eq_false hβ0),
    ite_eq_right_of_eq_false _ _ (eq_false hne)]
  set r := rad x with hr
  have hr0 : 0 < r := by linarith
  set m : ℝ := min 1 β with hm
  have hm0 : 0 < m := lt_min one_pos hβr
  have hm1 : m ≤ 1 := min_le_left _ _
  have hlm : Real.log m ≤ 0 := Real.log_nonpos hm0.le hm1
  -- two bounds for `τ`
  have ht1 : tau L β x ≤ Real.exp (r / (3 * L) * Real.log m) := by
    rcases le_total β 1 with h | h
    · have h' : m = β := min_eq_right (by exact_mod_cast h)
      rw [h', mul_comm, ← Real.rpow_def_of_pos hβr]
      exact tau_le_rpow hL hβp h x
    · have h' : m = 1 := min_eq_left (by exact_mod_cast h)
      rw [h']
      simpa using tau_le_one L β x
  have ht2 := hdec β hβ x
  have ht : tau L β x ≤ Real.sqrt C₀ * Real.exp (-(c₀ / 2) * r + r / (6 * L) * Real.log m) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC₀.le, ← Real.exp_nat_mul, pow_two]
    calc _ ≤ (C₀ * Real.exp (-c₀ * r)) * Real.exp (r / (3 * L) * Real.log m) :=
          mul_le_mul ht2 ht1 (tau_nonneg L β x) (by positivity)
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          field_simp
          ring
  -- the length
  have hxi0 : 0 < corrLength L β := Real.sqrt_pos.2
    ((mul_pos hk hβr).trans_le (hxi β hβ).1)
  have hxil : Real.sqrt k * Real.sqrt m ≤ corrLength L β := by
    rw [← Real.sqrt_mul hk.le, corrLength]
    refine Real.sqrt_le_sqrt (le_trans ?_ (hxi β hβ).1)
    gcongr
    exact min_le_right _ _
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  have hsm1 : Real.sqrt m ≤ 1 := Real.sqrt_le_one.2 hm1
  have hA : 1 + (corrLength L β)⁻¹ ≤ K * (Real.sqrt m)⁻¹ := by
    have h1 : (corrLength L β)⁻¹ ≤ (Real.sqrt k)⁻¹ * (Real.sqrt m)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) hxil
    have h2 : 1 ≤ (Real.sqrt m)⁻¹ := (one_le_inv₀ hsm).2 hsm1
    rw [hKdef, add_mul, one_mul]
    linarith
  have hApos : 0 < 1 + (corrLength L β)⁻¹ := by positivity
  have hlA : Real.log (1 + (corrLength L β)⁻¹) ≤ Real.log K - Real.log m / 2 := by
    refine (Real.log_le_log hApos hA).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_sqrt hm0.le]
    ring
  rw [Real.rpow_def_of_pos hApos]
  have hexp : -(c₀ / 2) * r + r / (6 * L) * Real.log m ≤
      -(c₀ / 4) * r + Real.log (1 + (corrLength L β)⁻¹) * (-c * r) := by
    have h1 : Real.log (1 + (corrLength L β)⁻¹) * (c * r) ≤
        (Real.log K - Real.log m / 2) * (c * r) :=
      mul_le_mul_of_nonneg_right hlA (by positivity)
    have h2 : c * Real.log K * r ≤ c₀ / 4 * r := mul_le_mul_of_nonneg_right hc2 hr0.le
    have h3 : 1 / (3 * L) * (r * (-Real.log m / 2)) ≥ c * (r * (-Real.log m / 2)) :=
      mul_le_mul_of_nonneg_right hc1 (mul_nonneg hr0.le (by linarith))
    have h4 : 1 / (3 * (L : ℝ)) * (r * (-Real.log m / 2)) = -(r / (6 * L) * Real.log m) := by
      field_simp
      ring
    nlinarith
  calc tau L β x ≤ _ := ht
    _ ≤ Real.sqrt C₀ * (Real.exp (-(c₀ / 4) * r) *
        Real.exp (Real.log (1 + (corrLength L β)⁻¹) * (-c * r))) := by
        rw [← Real.exp_add]; gcongr
    _ ≤ Real.sqrt C₀ * ((24 / (c₀ / 4) ^ 4 * gaugeU r) *
        Real.exp (Real.log (1 + (corrLength L β)⁻¹) * (-c * r))) := by
        gcongr
        exact pay_power (by positivity) hx
    _ = _ := by ring

/-- Source: `tp:cold`, second part. -/
theorem smallBeta_sharp {L : ℕ} (hL : 2 ≤ L) {β₁ : ℝ≥0} (hp : 0 < β₁) (hs : Subcritical L β₁)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : ∃ x : Pt, 2 = rad x ∧
      ∃ β ∈ Ioc (0 : ℝ≥0) β₁,
        C * gaugeU (rad x) * Real.exp (-c * rad x / corrLength L β) < tau L β x := by
  have hL1 : 1 ≤ L := by omega
  obtain ⟨k, M, hk, hM, hxi⟩ := xiSq_bounds hL1 hs
  obtain ⟨a, ha, hab⟩ := bond_lower (b := β₁) (single_ne 2 two_ne_zero)
    (interaction_single hL1 two_ne_zero (by simpa using (by exact_mod_cast hL : (2 : ℤ) ≤ L)))
  have hr : rad (Pi.single 0 2 : Pt) = 2 := by
    have h := rad_single 2
    have h0 := rad_nonneg (Pi.single 0 2 : Pt)
    push_cast at h
    nlinarith
  refine ⟨Pi.single 0 2, hr.symm, ?_⟩
  rw [hr]
  have hU : 0 < gaugeU 2 := lt_of_lt_of_le (by positivity) (gaugeU_lower le_rfl)
  -- the exponential is at most `Q β²`
  set Q : ℝ := C * gaugeU 2 * (24 * M ^ 2 / (2 * c) ^ 4) with hQ
  have hQ0 : 0 < Q := by positivity
  set β : ℝ≥0 := min β₁ (Real.toNNReal (a / (2 * Q))) with hβ
  have hβ0 : 0 < β := lt_min hp (Real.toNNReal_pos.2 (by positivity))
  have hβle : β ≤ β₁ := min_le_left _ _
  have hβr : (0 : ℝ) < β := NNReal.coe_pos.2 hβ0
  have hβa : (β : ℝ) ≤ a / (2 * Q) := by
    have h : β ≤ Real.toNNReal (a / (2 * Q)) := min_le_right _ _
    exact (Real.le_toNNReal_iff_coe_le (by positivity)).1 h
  refine ⟨β, ⟨hβ0, hβle⟩, lt_of_lt_of_le ?_ (hab β hβle)⟩
  obtain ⟨hx1, hx2⟩ := hxi β hβle
  set ξ := corrLength L β with hξ
  have hξ0 : 0 < ξ := Real.sqrt_pos.2 ((mul_pos hk hβr).trans_le hx1)
  have hξ2 : ξ ^ 2 ≤ M * β := by rw [hξ, corrLength_sq]; exact hx2
  have hξ4 : ξ ^ 4 ≤ M ^ 2 * (β : ℝ) ^ 2 := by
    calc ξ ^ 4 = (ξ ^ 2) ^ 2 := by ring
      _ ≤ (M * β) ^ 2 := by gcongr
      _ = _ := by ring
  have h := Real.pow_div_factorial_le_exp (2 * c / ξ) (by positivity) 4
  have h1 : (2 * c / ξ) ^ 4 / 24 ≤ Real.exp (2 * c / ξ) := by simpa [Nat.factorial] using h
  have he : Real.exp (-c * 2 / ξ) ≤ 24 * M ^ 2 / (2 * c) ^ 4 * (β : ℝ) ^ 2 := by
    calc Real.exp (-c * 2 / ξ) = (Real.exp (2 * c / ξ))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
      _ ≤ ((2 * c / ξ) ^ 4 / 24)⁻¹ := inv_anti₀ (by positivity) h1
      _ = 24 / (2 * c) ^ 4 * ξ ^ 4 := by field_simp
      _ ≤ 24 / (2 * c) ^ 4 * (M ^ 2 * (β : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  calc C * gaugeU 2 * Real.exp (-c * 2 / ξ)
      ≤ C * gaugeU 2 * (24 * M ^ 2 / (2 * c) ^ 4 * (β : ℝ) ^ 2) := by gcongr
    _ = Q * β * β := by rw [hQ]; ring
    _ ≤ Q * (a / (2 * Q)) * β := by gcongr
    _ = a / 2 * β := by field_simp
    _ < a * β := by gcongr; linarith

end Z6.TwoPoint.Model
end
