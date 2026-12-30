module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Contact.Square
public import Z6.TwoPoint.Library

/-!
# The pinned test
Source: `tp:pin`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Contact

/-- A bound on the extended pinned expectation bounds the real one. -/
theorem pinnedMean_le_of_pinE {L : ℕ} {β : ℝ≥0} (x : Pt) {f : Shape → Shape → ℝ}
    (h0 : ∀ A B, 0 ≤ f A B)
    {c : ℝ} (hc : 0 ≤ c) (h : pinE L β x (fun A B => ENNReal.ofReal (f A B)) ≤ ENNReal.ofReal c) :
    pinnedMean L β x f ≤ c := by
  refine (le_abs_self _).trans (((Real.norm_eq_abs _).symm.le.trans
    (norm_integral_le_lintegral_norm _)).trans ?_)
  rw [← ENNReal.toReal_ofReal hc]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) h)
  refine lintegral_congr fun ω => ?_
  split_ifs
  · simp
  · rw [Real.norm_of_nonneg (h0 _ _)]

theorem approx_shift (L : ℕ) (β : ℝ≥0) (d : ℝ) (A B : Shape) (v : Pt) :
    approxContact L β d ((· + v) '' A) ((· + v) '' B) = approxContact L β d A B := by
  have hi : Function.Injective (fun a : Pt => a + v) := add_left_injective v
  unfold approxContact
  congr 1
  rw [tsum_image (fun a : Pt => ∑' b : (· + v) '' B,
    gauss d ((corrLength L β)⁻¹ • latticeEuclid ((b : Pt) - a))) hi.injOn]
  refine tsum_congr fun a => ?_
  rw [tsum_image (fun b : Pt => gauss d ((corrLength L β)⁻¹ • latticeEuclid (b - (a + v))))
    hi.injOn]
  simp only [add_sub_add_right_eq_sub]

theorem volume_shift (L : ℕ) (β : ℝ≥0) (A : Shape) (v : Pt) :
    normalizedVolume L β ((· + v) '' A) = normalizedVolume L β A := by
  have hi : Function.Injective (fun a : Pt => a + v) := add_left_injective v
  simp only [normalizedVolume, hi.encard_image]

theorem rescaledContact_shift (L : ℕ) (β : ℝ≥0) (A B : Shape) (v : Pt) :
    rescaledContact L β ((· + v) '' A) ((· + v) '' B) = rescaledContact L β A B := by
  simp only [rescaledContact, contact, mergeRate_shift]

/-- The weighted square of the number of pinned labels. -/
theorem label_square {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (x : Pt) :
    ∫⁻ p : FPair, shiftCount (p.1 : Shape) p.2 x ^ 2 * ENNReal.ofReal
      (normalizedVolume L β p.1 * normalizedVolume L β p.2) ∂pairMeasure L β ≤
    ENNReal.ofReal (chiReal L β ^ 2 * ∑' u, markedKernel L β u ^ 2) := by
  have hζ := zeta_pos hb
  have hχ := chi_pos hb
  let z := ENNReal.ofReal ((zetaReal L β)⁻¹)
  let g : Pt → ℝ≥0∞ := fun y => if y = x then 1 else 0
  have hg : ∀ A B : Shape, shiftCount A B x = ∑' u : A, ∑' v : B, g ((v : Pt) - u) := by
    intro A B
    rw [← sum_shiftCount, tsum_eq_single x (fun y hy => by simp [g, hy])]
    simp [g]
  have h1 : ∀ p : FPair, shiftCount (p.1 : Shape) p.2 x ^ 2 * ENNReal.ofReal
      (normalizedVolume L β p.1 * normalizedVolume L β p.2) = z^2 *
        (shiftCount (p.1 : Shape) p.2 x *
        (((p.1 : Shape).encard : ℝ≥0∞) * ((p.2 : Shape).encard : ℝ≥0∞) *
          ∑' u : (p.1 : Shape), ∑' v : (p.2 : Shape), g ((v : Pt) - u))) := by
    intro p
    rw [ENNReal.ofReal_mul (vol_nonneg hζ _), ofReal_volume hb, ofReal_volume hb, ← hg]
    simp only [z]; ring
  simp_rw [h1]
  rw [lintegral_const_mul _ Measurable.of_discrete]
  have h2 := pinE_eq hb x (fun A B : Shape => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) *
    ∑' u : A, ∑' v : B, g ((v : Pt) - u)) (by
      intro A B v
      have hi : Function.Injective (fun a : Pt => a + v) := add_left_injective v
      simp only [hi.encard_image]
      congr 1
      rw [tsum_image (fun a : Pt => ∑' b : (· + v) '' B, g ((b : Pt) - a)) hi.injOn]
      refine tsum_congr fun a => ?_
      rw [tsum_image (fun b : Pt => g (b - (a + v))) hi.injOn]
      simp only [add_sub_add_right_eq_sub])
  rw [← h2]
  have h3 := pinnedMean_sum_le hb x (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞)) g _
    (mark_groups L β x)
  have h4 : ∀ u : Pt, ∑' v, g (v - u) * (hm L β u * hm L β (v - x)) = hm L β u * hm L β u := by
    intro u
    rw [tsum_eq_single (u + x) (fun v hv => by
      have : v - u ≠ x := fun h => hv (by rw [← h]; abel)
      simp [g, this])]
    simp [g]
  simp_rw [h4] at h3
  refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
  have hq := hasSum_q hb
  have hq1 : ∀ u, markedKernel L β u ≤ 1 := fun u =>
    le_hasSum hq u fun v _ => q_nonneg L β v
  have hqs : Summable fun u => markedKernel L β u ^ 2 :=
    Summable.of_nonneg_of_le (fun u => sq_nonneg _)
      (fun u => by rw [pow_two]; exact mul_le_of_le_one_left (q_nonneg L β u) (hq1 u)) hq.summable
  have h5 : ∀ u, hm L β u * hm L β u =
      ENNReal.ofReal ((chiReal L β * zetaReal L β)^2) *
        ENNReal.ofReal (markedKernel L β u ^ 2) := by
    intro u
    rw [hm_eq hb, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (q_nonneg L β u)]
    ring
  simp_rw [h5]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun u => sq_nonneg _) hqs]
  simp only [z]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

/-- Cauchy–Schwarz for the extended pinned test, at fixed parameters. -/
theorem pinE_fixed {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (hξ : 0 < corrLength L β) (d : ℝ)
    {h S Q : ℝ}
    (hh : 0 < h) (hS : 0 ≤ S) (hQ : 0 ≤ Q) (h1 : contactSqErr L β d ≤ ENNReal.ofReal S)
    (h2 : corrLength L β ^ 6 * ∑' u, markedKernel L β u ^ 2 ≤ Q) (x : Pt) :
    pinE L β x (fun A B => ENNReal.ofReal (if BothLarge L β h A B then
      |rescaledContact L β A B - approxContact L β d A B| else 0)) ≤
    ENNReal.ofReal ((h^2)⁻¹ * (Real.sqrt S * (contactMult L β / corrLength L β ^3) *
      (Real.sqrt Q * (chiReal L β / corrLength L β ^3)))) := by
  have hζ := zeta_pos hb
  have hχ := chi_pos hb
  have hM := contactMult_pos hb hξ
  set M := contactMult L β with hMdef
  set ξ := corrLength L β with hξdef
  let D : Shape → Shape → ℝ := fun A B => |rescaledContact L β A B - approxContact L β d A B|
  let a : FPair → ℝ := fun p => normalizedVolume L β p.1 * normalizedVolume L β p.2
  have ha : ∀ p, 0 ≤ a p := fun p => mul_nonneg (vol_nonneg hζ _) (vol_nonneg hζ _)
  have hD : ∀ A B, 0 ≤ D A B := fun A B => abs_nonneg _
  have hq0 : 0 ≤ ∑' u, markedKernel L β u ^ 2 := tsum_nonneg fun u => sq_nonneg _
  -- the first factor
  have f1 : ∫⁻ p, ENNReal.ofReal (Real.sqrt (a p) * D p.1 p.2) ^ (2:ℝ) ∂pairMeasure L β ≤
      ENNReal.ofReal (S * (M^2 / ξ^6)) := by
    have e : ∀ p : FPair, ENNReal.ofReal (Real.sqrt (a p) * D p.1 p.2) ^ (2:ℝ) =
        ENNReal.ofReal (normalizedVolume L β p.1 * normalizedVolume L β p.2 *
          (rescaledContact L β p.1 p.2 - approxContact L β d p.1 p.2)^2) := by
      intro p
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (hD _ _)),
        mul_pow, Real.sq_sqrt (ha p), sq_abs]
    simp_rw [e]
    rw [contactSqErr, pairBracket_eq hb, ← hMdef, ← hξdef] at h1
    set P := ∫⁻ p : FPair, ENNReal.ofReal (normalizedVolume L β p.1 * normalizedVolume L β p.2 *
          (rescaledContact L β p.1 p.2 - approxContact L β d p.1 p.2)^2) ∂pairMeasure L β
    have : P = ENNReal.ofReal (M^2 / ξ^6) * (ENNReal.ofReal (ξ^6 / M^2) * P) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        show M^2 / ξ^6 * (ξ^6 / M^2) = 1 by field_simp, ENNReal.ofReal_one, one_mul]
    rw [this, mul_comm S, ENNReal.ofReal_mul (by positivity)]
    gcongr
  -- the second factor
  have f2 : ∫⁻ p : FPair,
    (shiftCount (p.1 : Shape) p.2 x * ENNReal.ofReal (Real.sqrt (a p))) ^ (2:ℝ)
      ∂pairMeasure L β ≤ ENNReal.ofReal (Q * (chiReal L β ^ 2 / ξ^6)) := by
    have e : ∀ p : FPair,
      (shiftCount (p.1 : Shape) p.2 x * ENNReal.ofReal (Real.sqrt (a p))) ^ (2:ℝ) =
        shiftCount (p.1 : Shape) p.2 x ^ 2 * ENNReal.ofReal
          (normalizedVolume L β p.1 * normalizedVolume L β p.2) := by
      intro p
      rw [ENNReal.rpow_two, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (ha p)]
    simp_rw [e]
    refine (label_square hb x).trans (ENNReal.ofReal_le_ofReal ?_)
    calc _ = (ξ^6 * ∑' u, markedKernel L β u ^ 2) * (chiReal L β ^ 2 / ξ^6) := by field_simp
      _ ≤ _ := by gcongr
  -- Cauchy–Schwarz
  have f3 := ENNReal.lintegral_mul_le_Lp_mul_Lq (pairMeasure L β) Real.HolderConjugate.two_two
    (f := fun p : FPair => ENNReal.ofReal (Real.sqrt (a p) * D p.1 p.2))
    (g := fun p : FPair => shiftCount (p.1 : Shape) p.2 x * ENNReal.ofReal (Real.sqrt (a p)))
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have f4 := f3.trans (mul_le_mul' (ENNReal.rpow_le_rpow f1 (by norm_num : (0:ℝ) ≤ 1/2))
    (ENNReal.rpow_le_rpow f2 (by norm_num : (0:ℝ) ≤ 1/2)))
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at f4
  have hdiv1 : Real.sqrt (M^2 / ξ^6) = M / ξ^3 := by
    rw [show M^2 / ξ^6 = (M/ξ^3)^2 by ring, Real.sqrt_sq (by positivity)]
  have hdiv2 : Real.sqrt (chiReal L β ^ 2 / ξ^6) = chiReal L β / ξ^3 := by
    rw [show chiReal L β ^ 2 / ξ^6 = (chiReal L β/ξ^3)^2 by ring, Real.sqrt_sq (by positivity)]
  rw [Real.sqrt_mul hS, Real.sqrt_mul hQ, hdiv1, hdiv2] at f4
  -- removing the cutoff
  have f5 : pinE L β x (fun A B => ENNReal.ofReal (if BothLarge L β h A B then D A B else 0)) ≤
      ENNReal.ofReal
        ((h^2)⁻¹ * (Real.sqrt S * (M / ξ^3) * (Real.sqrt Q * (chiReal L β / ξ^3)))) := by
    rw [pinE_eq hb x _ (by
      intro A B v
      simp only [BothLarge, D, volume_shift, rescaledContact_shift, approx_shift]
      by_cases hc : h ≤ normalizedVolume L β A ∧ h ≤ normalizedVolume L β B <;> simp [hc])]
    rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul_right f4 _)
    rw [← lintegral_const_mul _ Measurable.of_discrete]
    refine lintegral_mono fun p => ?_
    simp only [Pi.mul_apply]
    have : ENNReal.ofReal (if BothLarge L β h p.1 p.2 then D p.1 p.2 else 0) ≤
        ENNReal.ofReal ((h^2)⁻¹) * (ENNReal.ofReal (Real.sqrt (a p) * D p.1 p.2) *
          ENNReal.ofReal (Real.sqrt (a p))) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (hD _ _)),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have e : (h^2)⁻¹ * (Real.sqrt (a p) * D p.1 p.2 * Real.sqrt (a p)) =
          a p / h^2 * D p.1 p.2 := by
        have := Real.mul_self_sqrt (ha p)
        calc _ = (h^2)⁻¹ * (Real.sqrt (a p) * Real.sqrt (a p)) * D p.1 p.2 := by ring
          _ = _ := by rw [this]; ring
      rw [e]
      split_ifs with hbig
      · refine le_mul_of_one_le_left (hD _ _) ?_
        rw [one_le_div (by positivity), pow_two]
        exact mul_le_mul hbig.1 hbig.2 hh.le (vol_nonneg hζ _)
      · exact mul_nonneg (div_nonneg (ha p) (by positivity)) (hD _ _)
    refine (mul_le_mul_right this _).trans (le_of_eq ?_)
    ring
  exact f5

/-- The pinned test at fixed parameters. -/
theorem pinnedMean_fixed {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (hξ : 0 < corrLength L β) (d : ℝ)
    {h S Q : ℝ}
    (hh : 0 < h) (hS : 0 ≤ S) (hQ : 0 ≤ Q) (h1 : contactSqErr L β d ≤ ENNReal.ofReal S)
    (h2 : corrLength L β ^ 6 * ∑' u, markedKernel L β u ^ 2 ≤ Q) (x : Pt) :
    corrLength L β ^ 6 / (contactMult L β * chiReal L β) *
      pinnedMean L β x (fun A B => if BothLarge L β h A B then
      |rescaledContact L β A B - approxContact L β d A B| else 0) ≤ Real.sqrt S *
        Real.sqrt Q / h^2 := by
  have hχ := chi_pos hb
  have hM := contactMult_pos hb hξ
  have f6 := pinnedMean_le_of_pinE x (f := fun A B => if BothLarge L β h A B then
      |rescaledContact L β A B - approxContact L β d A B| else 0)
    (fun A B => by split_ifs; exacts [abs_nonneg _, le_rfl]) (by positivity)
    (pinE_fixed hb hξ d hh hS hQ h1 h2 x)
  refine (mul_le_mul_of_nonneg_left f6 (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- Source: `tp:pin`. -/
theorem pinTest_proof :
    EventuallyThin fun L α C t =>
      let β := intAt L t
      let d := t ^ (-α)
      let h := d ^ (1/4 : ℝ)
      ∀ x, len L t ^ 6 / (contactMult L β * chiReal L β) *
        pinnedMean L β x (fun A B => if BothLarge L β h A B then
          |rescaledContact L β A B - approxContact L β d A B| else 0) ≤ C * d / h^2 := by
  filter_upwards [contactSquare_proof, late_basic, profiles] with L hs hb hp
  obtain ⟨a, ha, hs⟩ := hs
  obtain ⟨Q, hQ, hp⟩ := hp
  refine ⟨a, ha, fun α hα => ?_⟩
  obtain ⟨S, hS, hs⟩ := hs α hα
  refine ⟨Real.sqrt S * Real.sqrt Q, by positivity, ?_⟩
  filter_upwards [hs, hb.2, hp] with t hs hb hp
  obtain ⟨ht, hsub, -, -, -, hξ⟩ := hb
  have ht0 : 0 < t := by linarith
  have hd : 0 < t ^ (-α) := by positivity
  intro β d h x
  have := pinnedMean_fixed hsub ((Real.exp_pos _).trans_le hξ) d (h := h) (by positivity)
    (by positivity) hQ.le hs hp.1 x
  refine this.trans (le_of_eq ?_)
  rw [Real.sqrt_mul hS.le, Real.sqrt_sq hd.le]
  ring

end Z6.TwoPoint.Contact
end
