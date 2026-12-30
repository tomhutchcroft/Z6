module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux
public import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux2
import Z6.Proofs.CommonBoundaryBulkArmNormsAux
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux3
import Z6.Proofs.MixedReturnHighFrequencyNormsSuppliersAux
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Bridge.Law

/-! # Kernel norms and the product majorant of the three-arm test -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2630

/-- The real identity behind the interpolation between exponents one and three halves. -/
theorem interp_identity {U ξ p θ : ℝ} (hU : 0 ≤ U) (hξ : 0 < ξ) (hp : 1 < p)
    (hθ : θ = 3 - 2 * p) :
    ξ ^ (6 * (1 - p⁻¹)) * (U ^ θ * ((U / ξ ^ (2 : ℝ)) ^ (3 / 2 : ℝ)) ^ (1 - θ)) ^ (1 / p) = U := by
  have hp0 : 0 < p := by linarith
  have hξ2 : 0 < ξ ^ (2 : ℝ) := Real.rpow_pos_of_pos hξ _
  have h1 : ((U / ξ ^ (2 : ℝ)) ^ (3 / 2 : ℝ)) ^ (1 - θ) =
      U ^ (3 / 2 * (1 - θ)) / ξ ^ (3 * (1 - θ)) := by
    rw [← Real.rpow_mul (div_nonneg hU hξ2.le), Real.div_rpow hU hξ2.le, ← Real.rpow_mul hξ.le]
    congr 2; ring
  have h2 : U ^ θ * (U ^ (3 / 2 * (1 - θ)) / ξ ^ (3 * (1 - θ))) =
      U ^ p / ξ ^ (3 * (1 - θ)) := by
    rw [mul_div_assoc', ← Real.rpow_add' hU (by rw [hθ]; nlinarith)]
    congr 2; rw [hθ]; ring
  have h3 : (U ^ p / ξ ^ (3 * (1 - θ))) ^ (1 / p) = U / ξ ^ (3 * (1 - θ) / p) := by
    rw [Real.div_rpow (Real.rpow_nonneg hU _) (Real.rpow_nonneg hξ.le _), ← Real.rpow_mul hU,
      ← Real.rpow_mul hξ.le, mul_one_div_cancel hp0.ne', Real.rpow_one, mul_one_div]
  have h4 : 6 * (1 - p⁻¹) = 3 * (1 - θ) / p := by rw [hθ]; field_simp; ring
  rw [h1, h2, h3, h4]
  have : 0 < ξ ^ (3 * (1 - θ) / p) := Real.rpow_pos_of_pos hξ _
  field_simp

/-- Interpolation of a scaled norm between the exponents one and three halves. -/
theorem sn_le_of_32 (L : ℕ) (β : ℝ≥0) (f : (Fin 6 → ℤ) → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (h1 : scaledNorm L β 1 f ≤ ENNReal.ofReal U)
    (h32 : scaledNorm L β (ENNReal.ofReal (3 / 2)) f ≤ ENNReal.ofReal U) {p : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ 3 / 2) : scaledNorm L β (ENNReal.ofReal p) f ≤ ENNReal.ofReal U := by
  rcases eq_or_lt_of_le hp1 with hp | hp
  · rw [← hp, ENNReal.ofReal_one]; exact h1
  have hp0 : 0 < p := by linarith
  have hξ0 := corrLength_nonneg L β
  rw [Auxiliary2526.scaledNorm_eq_tsum L β hp0]
  set ξ := corrLength L β with hξdef
  rcases eq_or_lt_of_le hξ0 with hξ | hξ
  · rw [← hξ, Real.zero_rpow (by
      have : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
      nlinarith), ENNReal.ofReal_zero, zero_mul]
    exact zero_le
  set K : (Fin 6 → ℤ) → ℝ≥0∞ := fun x => ‖f x‖ₑ with hK
  set θ : ℝ := 3 - 2 * p with hθ
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hint := Auxiliary2525.tsum_rpow_interp K hθ0 hθ1
  rw [show θ + 3 / 2 * (1 - θ) = p by rw [hθ]; ring] at hint
  have hS1 : ∑' y, K y ≤ ENNReal.ofReal U := by
    rwa [Auxiliary2479.scaledNorm_one_eq] at h1
  have h32' := h32
  rw [Auxiliary2526.scaledNorm_eq_tsum L β (by norm_num : (0 : ℝ) < 3 / 2)] at h32'
  have hξ2 : corrLength L β ^ (6 * (1 - (3 / 2 : ℝ)⁻¹)) = ξ ^ (2 : ℝ) := by
    rw [hξdef]; norm_num
  rw [hξ2] at h32'
  have hξ2pos : 0 < ξ ^ (2 : ℝ) := Real.rpow_pos_of_pos hξ _
  have h3 : (∑' y, K y ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) ≤ ENNReal.ofReal (U / ξ ^ (2 : ℝ)) :=
    Auxiliary2525.le_ofReal_div_of_mul_le hξ2pos h32'
  have hS3 : ∑' y, K y ^ (3 / 2 : ℝ) ≤ ENNReal.ofReal ((U / ξ ^ (2 : ℝ)) ^ (3 / 2 : ℝ)) :=
    Auxiliary2525.le_ofReal_rpow_of_rpow_le (div_nonneg hU hξ2pos.le) (by norm_num) h3
  set V : ℝ := U ^ θ * ((U / ξ ^ (2 : ℝ)) ^ (3 / 2 : ℝ)) ^ (1 - θ) with hV
  have hV0 : 0 ≤ V := by positivity
  have hA : ∑' y, K y ^ p ≤ ENNReal.ofReal V := by
    refine hint.trans ?_
    rw [hV, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hU hθ0,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
    exact mul_le_mul' (ENNReal.rpow_le_rpow hS1 hθ0) (ENNReal.rpow_le_rpow hS3 (by linarith))
  have hA' : (∑' y, K y ^ p) ^ (1 / p) ≤ ENNReal.ofReal (V ^ (1 / p)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hV0 (by positivity)]
    exact ENNReal.rpow_le_rpow hA (by positivity)
  calc ENNReal.ofReal (ξ ^ (6 * (1 - p⁻¹))) * (∑' x, ‖f x‖ₑ ^ p) ^ (1 / p)
      ≤ ENNReal.ofReal (ξ ^ (6 * (1 - p⁻¹))) * ENNReal.ofReal (V ^ (1 / p)) :=
        mul_le_mul' le_rfl hA'
    _ = ENNReal.ofReal U := by
        rw [← ENNReal.ofReal_mul (by positivity), hV, interp_identity hU hξ hp hθ]

/-- Young and Hölder chain with real exponents. -/
theorem chainR (L : ℕ) (β : ℝ≥0) {a c f m r : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hb1 : r⁻¹ ≤ a⁻¹) (he0 : c⁻¹ < 1 + r⁻¹ - a⁻¹)
    (hsum : 2 + r⁻¹ = a⁻¹ + c⁻¹ + f⁻¹ + m⁻¹) (k s u q : (Fin 6 → ℤ) → ℝ) :
    scaledNorm L β (ENNReal.ofReal r) (fun x => ∑' y, k y *
        (corrLength L β ^ 6 * s (x - y) * ∑' z, u z * q (x - y - z))) ≤
      scaledNorm L β (ENNReal.ofReal a) k * (scaledNorm L β (ENNReal.ofReal c) s *
        (scaledNorm L β (ENNReal.ofReal f) u * scaledNorm L β (ENNReal.ofReal m) q)) := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have hf0 : 0 < f := by linarith
  have hm0 : 0 < m := by linarith
  have hr0 : 0 < r := by linarith
  have hcinv : 0 < c⁻¹ := inv_pos.2 hc0
  have hainv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  set ib := 1 + r⁻¹ - a⁻¹ with hib
  set ie := ib - c⁻¹ with hie
  have hib0 : 0 < ib := by linarith
  have hie0 : 0 < ie := by linarith
  have hib1 : ib ≤ 1 := by linarith
  have hie1 : ie ≤ 1 := by linarith
  have hb : 1 ≤ ib⁻¹ := one_le_inv₀ hib0 |>.2 hib1
  have he : 1 ≤ ie⁻¹ := one_le_inv₀ hie0 |>.2 hie1
  have hy₁ := young_ofReal ha0 (inv_pos.2 hib0) hr0 (by rw [inv_inv, hib]; ring)
  have hT := holderTriple_ofReal (c := ib⁻¹) hc0 (inv_pos.2 hie0)
    (by rw [inv_inv, inv_inv, hie]; ring)
  have hy₂ := young_ofReal hf0 hm0 (inv_pos.2 hie0) (by rw [inv_inv, hie, hib]; linarith)
  exact chain L β (ENNReal.one_le_ofReal.2 ha) (ENNReal.one_le_ofReal.2 hb)
    (ENNReal.one_le_ofReal.2 hc) (ENNReal.one_le_ofReal.2 he) (ENNReal.one_le_ofReal.2 hf)
    (ENNReal.one_le_ofReal.2 hm) (ENNReal.one_le_ofReal.2 hr) hy₁ hT hy₂ k s u q

/-- Hölder then Young for the product test, with real exponents. -/
theorem chain0 (L : ℕ) (β : ℝ≥0) {c f m r : ℝ} (hc : 1 ≤ c) (hf : 1 ≤ f)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (he0 : c⁻¹ < r⁻¹)
    (hsum : 1 + r⁻¹ = c⁻¹ + f⁻¹ + m⁻¹) (s u q : (Fin 6 → ℤ) → ℝ) :
    scaledNorm L β (ENNReal.ofReal r) (fun x =>
        corrLength L β ^ 6 * s x * ∑' z, u z * q (x - z)) ≤
      scaledNorm L β (ENNReal.ofReal c) s *
        (scaledNorm L β (ENNReal.ofReal f) u * scaledNorm L β (ENNReal.ofReal m) q) := by
  have hc0 : 0 < c := by linarith
  have hf0 : 0 < f := by linarith
  have hm0 : 0 < m := by linarith
  have hr0 : 0 < r := by linarith
  have hrinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  set ie := r⁻¹ - c⁻¹ with hie
  have hie0 : 0 < ie := by linarith
  have hie1 : ie ≤ 1 := by have := inv_pos.2 hc0; linarith
  have he : 1 ≤ ie⁻¹ := one_le_inv₀ hie0 |>.2 hie1
  have hT := holderTriple_ofReal (c := r) hc0 (inv_pos.2 hie0)
    (by rw [inv_inv, hie]; ring)
  have hy₂ := young_ofReal hf0 hm0 (inv_pos.2 hie0) (by rw [inv_inv, hie]; linarith)
  have h2 := holder_scaled L β (hT := hT) (ENNReal.one_le_ofReal.2 hc)
    (ENNReal.one_le_ofReal.2 he) (ENNReal.one_le_ofReal.2 hr) s
    (fun x => ∑' z, u z * q (x - z))
  refine h2.trans (mul_le_mul' le_rfl ?_)
  exact scaledNorm_convolution_le L β (ENNReal.one_le_ofReal.2 hf) (ENNReal.one_le_ofReal.2 hm)
    (ENNReal.one_le_ofReal.2 he) hy₂ u q

/-- Smoothing by the interaction. -/
noncomputable def smJ (L : ℕ) (k : (Fin 6 → ℤ) → ℝ) (x : Fin 6 → ℤ) : ℝ :=
  ∑' y, interaction L y * k (x - y)

theorem smJ_def (L : ℕ) (k : (Fin 6 → ℤ) → ℝ) :
    smJ L k = fun x => ∑' y, interaction L y * k (x - y) := by
  funext x; rfl

theorem summable_mul_bdd {f g : (Fin 6 → ℤ) → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Summable f)
    (hg0 : ∀ x, 0 ≤ g x) {B : ℝ} (hgB : ∀ x, g x ≤ B) (x : Fin 6 → ℤ) :
    Summable fun y => f y * g (x - y) :=
  Summable.of_nonneg_of_le (fun y => mul_nonneg (hf0 y) (hg0 _))
    (fun y => mul_le_mul_of_nonneg_left (hgB _) (hf0 y)) (hf.mul_right B)

/-- Basic facts on a smoothed bounded kernel. -/
theorem smJ_facts {L : ℕ} (hL : 1 ≤ L) {k : (Fin 6 → ℤ) → ℝ} (hk0 : ∀ x, 0 ≤ k x)
    {B M : ℝ} (hkB : ∀ x, k x ≤ B) (hks : Summable k) (hkM : ∑' x, k x ≤ M) :
    (∀ x, 0 ≤ smJ L k x) ∧ (∀ x, smJ L k x ≤ B) ∧ Summable (smJ L k) ∧
      ∑' x, smJ L k x ≤ M := by
  have hJ0 := Bridge.interaction_nonneg L
  have hJs := Bridge.summable_interaction L
  obtain ⟨_, hs, hmass⟩ := conv_mass hJ0 hk0 hJs hks
  refine ⟨fun x => tsum_nonneg fun y => mul_nonneg (hJ0 y) (hk0 _), fun x => ?_, hs, ?_⟩
  · calc smJ L k x ≤ ∑' y, interaction L y * B :=
          Summable.tsum_le_tsum (fun y => mul_le_mul_of_nonneg_left (hkB _) (hJ0 y))
            (summable_mul_bdd hJ0 hJs hk0 hkB x) (hJs.mul_right B)
      _ = B := by rw [tsum_mul_right, tsum_J hL, one_mul]
  · change ∑' x, ∑' y, interaction L y * k (x - y) ≤ M
    rw [hmass, tsum_J hL, one_mul]; exact hkM

/-- The smoothed arm is dominated by the smoothed real kernel. -/
theorem smoothed_le (L : ℕ) (a : (Fin 6 → ℤ) → ℝ≥0∞) {k : (Fin 6 → ℤ) → ℝ}
    (hk0 : ∀ x, 0 ≤ k x) {B : ℝ} (hkB : ∀ x, k x ≤ B)
    (ha : ∀ w, a w ≤ ENNReal.ofReal (k w)) (x : Fin 6 → ℤ) :
    ∑' z, ENNReal.ofReal (interaction L z) * a (x - z) ≤ ENNReal.ofReal (smJ L k x) := by
  have hJ0 := Bridge.interaction_nonneg L
  calc ∑' z, ENNReal.ofReal (interaction L z) * a (x - z)
      ≤ ∑' z, ENNReal.ofReal (interaction L z * k (x - z)) := by
        refine tsum_le_tsum fun z => ?_
        rw [ENNReal.ofReal_mul (hJ0 z)]
        exact mul_le_mul' le_rfl (ha _)
    _ = ENNReal.ofReal (smJ L k x) := by
        rw [smJ, ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (hJ0 z) (hk0 _))
          (summable_mul_bdd hJ0 (Bridge.summable_interaction L) hk0 hkB x)]

/-- The product test `Φ_ij` is dominated by the two real kernels of the positive split. -/
theorem phi_major {L : ℕ} (hL : 1 ≤ L) (a b : (Fin 6 → ℤ) → ℝ≥0∞)
    {ka kb : (Fin 6 → ℤ) → ℝ} (hka0 : ∀ x, 0 ≤ ka x) (hkb0 : ∀ x, 0 ≤ kb x)
    {B : ℝ} (hkaB : ∀ x, ka x ≤ B) (hkbB : ∀ x, kb x ≤ B) (hkas : Summable ka)
    (hkbs : Summable kb)
    (ha : ∀ w, a w ≤ ENNReal.ofReal (ka w)) (hb : ∀ w, b w ≤ ENNReal.ofReal (kb w))
    (q q₀ q₁ : (Fin 6 → ℤ) → ℝ) (hq₀ : ∀ x, 0 ≤ q₀ x) (hq₁ : ∀ x, 0 ≤ q₁ x)
    (hq : ∀ x, q x = q₀ x + q₁ x) {Q : ℝ} (hqQ : ∀ x, q x ≤ Q) {ξ6 : ℝ} (hξ : 0 ≤ ξ6)
    (x : Fin 6 → ℤ) :
    ENNReal.ofReal ξ6 * (∑' z, ENNReal.ofReal (interaction L z) * a (x - z)) *
        ∑' z, (∑' w, ENNReal.ofReal (interaction L w) * b (z - w)) *
          ENNReal.ofReal (q (x - z)) ≤
      ENNReal.ofReal (ξ6 * smJ L ka x * ∑' z, smJ L kb z * q₀ (x - z) +
        ξ6 * smJ L ka x * ∑' z, smJ L kb z * q₁ (x - z)) := by
  have hJ0 := Bridge.interaction_nonneg L
  obtain ⟨hsb0, -, hsbs, -⟩ := smJ_facts hL hkb0 hkbB hkbs le_rfl
  have hsa0 := fun x => (smJ_facts hL hka0 hkaB hkas le_rfl).1 x
  have hqq : ∀ x, 0 ≤ q x := fun x => by rw [hq]; exact add_nonneg (hq₀ x) (hq₁ x)
  have hq₀Q : ∀ x, q₀ x ≤ Q := fun x => (le_add_of_nonneg_right (hq₁ x)).trans ((hq x) ▸ hqQ x)
  have hq₁Q : ∀ x, q₁ x ≤ Q := fun x => (le_add_of_nonneg_left (hq₀ x)).trans ((hq x) ▸ hqQ x)
  have hS0 := summable_mul_bdd hsb0 hsbs hq₀ hq₀Q x
  have hS1 := summable_mul_bdd hsb0 hsbs hq₁ hq₁Q x
  have hsplit : ∑' z, smJ L kb z * q (x - z) =
      ∑' z, smJ L kb z * q₀ (x - z) + ∑' z, smJ L kb z * q₁ (x - z) := by
    rw [← hS0.tsum_add hS1]
    exact tsum_congr fun z => by rw [hq]; ring
  have h2 : ∑' z, (∑' w, ENNReal.ofReal (interaction L w) * b (z - w)) *
      ENNReal.ofReal (q (x - z)) ≤ ENNReal.ofReal (∑' z, smJ L kb z * q (x - z)) := by
    calc ∑' z, (∑' w, ENNReal.ofReal (interaction L w) * b (z - w)) *
          ENNReal.ofReal (q (x - z))
        ≤ ∑' z, ENNReal.ofReal (smJ L kb z * q (x - z)) := by
          refine tsum_le_tsum fun z => ?_
          rw [ENNReal.ofReal_mul (hsb0 z)]
          exact mul_le_mul' (smoothed_le L b hkb0 hkbB hb z) le_rfl
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (hsb0 z) (hqq _))
          (summable_mul_bdd hsb0 hsbs hqq hqQ x)).symm
  calc ENNReal.ofReal ξ6 * (∑' z, ENNReal.ofReal (interaction L z) * a (x - z)) *
        ∑' z, (∑' w, ENNReal.ofReal (interaction L w) * b (z - w)) *
          ENNReal.ofReal (q (x - z))
      ≤ ENNReal.ofReal ξ6 * ENNReal.ofReal (smJ L ka x) *
          ENNReal.ofReal (∑' z, smJ L kb z * q (x - z)) :=
        mul_le_mul' (mul_le_mul' le_rfl (smoothed_le L a hka0 hkaB ha x)) h2
    _ = _ := by
        rw [← ENNReal.ofReal_mul hξ, ← ENNReal.ofReal_mul (mul_nonneg hξ (hsa0 x)), hsplit]
        congr 1; ring

/-- The entry kernel is at most twice the normalized two-point function at the endpoint. -/
theorem entry_le_two_mu (L : ℕ) {β b : ℝ≥0} (hbβ : b ≤ β) {c : ℝ} (hc : 0 < c)
    (hχb : chiReal L b = c * chiReal L β) (hχ : 0 < chiReal L β) (z : Fin 6 → ℤ) :
    2 * c * normalizedTwoPoint L b z ≤ 2 * normalizedTwoPoint L β z := by
  unfold normalizedTwoPoint
  rw [hχb]
  have hmono : (twoPoint L b z).toReal ≤ (twoPoint L β z).toReal :=
    ENNReal.toReal_mono (twoPoint_ne_top L β z) (Auxiliary519.twoPoint_mono_intensity L hbβ z)
  have : 2 * c * ((twoPoint L b z).toReal / (c * chiReal L β)) =
      2 * ((twoPoint L b z).toReal / chiReal L β) := by field_simp
  rw [this]
  gcongr

end Auxiliary2630

end Z6
