module

public import Z6.TwoPoint.Main.Crude
public import Z6.TwoPoint.Contact
public import Z6.TwoPoint.Lower

/-!
# The derivative comparison

Source: `tp:crude`, step 3.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Main

theorem envelope_anti {η k k' z : ℝ} (hz : 0 ≤ z) (hk : k' ≤ k) :
    envelope η k z ≤ envelope η k' z := by
  unfold envelope
  have : Real.exp (-k * z) ≤ Real.exp (-k' * z) := Real.exp_le_exp.2 (by nlinarith)
  gcongr

theorem envelope_nonneg {η k z : ℝ} (hz : 0 ≤ z) : 0 ≤ envelope η k z := by
  unfold envelope; positivity

/-! ### The algebra of step 3, on real numbers -/

theorem algebra_size {A M K ρ : ℝ} (hM : 0 < M) (hK : 1 ≤ K) (hρ0 : 0 < ρ)
    (hA2 : A ≤ M * (ρ ^ (7 / 2 : ℝ) + ρ ^ 4)) :
    2 * A + 81 * K ≤ (4 * M + 81) * (K * (1 + ρ ^ 4)) := by
  have h1 : ρ ^ (7 / 2 : ℝ) ≤ 1 + ρ ^ 4 := by
    have := rpow_le_one_add_sq (sq_nonneg ρ) (by norm_num : (0 : ℝ) ≤ 7 / 4) (by norm_num)
    have e1 : (ρ ^ 2) ^ (7 / 4 : ℝ) = ρ ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hρ0.le]; norm_num
    rw [e1] at this
    linarith [show (ρ ^ 2) ^ 2 = ρ ^ 4 by ring]
  have h4 : 0 < ρ ^ 4 := by positivity
  have h2 : A ≤ 2 * M * (1 + ρ ^ 4) :=
    hA2.trans (by nlinarith)
  have h3 : 1 + ρ ^ 4 ≤ K * (1 + ρ ^ 4) := le_mul_of_one_le_left (by positivity) hK
  have h5 : K ≤ K * (1 + ρ ^ 4) := le_mul_of_one_le_right (by linarith) (by linarith)
  have h6 : 4 * M * (1 + ρ ^ 4) ≤ 4 * M * (K * (1 + ρ ^ 4)) := by gcongr
  linarith

theorem algebra_up {A s h I D q q' ρ K M C₀ Cu Cl : ℝ} (hM : 0 < M) (hCu : 0 < Cu)
    (hCl : 0 < Cl) (hC₀ : 0 < C₀) (hK : 1 ≤ K) (hA : 0 < A)
    (hA2 : A ≤ M * (ρ ^ (7 / 2 : ℝ) + ρ ^ 4)) (hρ0 : 0 < ρ) (hq : 0 < q) (hD : 0 < D)
    (hAD : A * D = 81 * K) (hI : |I - h| ≤ Cu * q) (hq' : q' ≤ q)
    (hs : s ≤ I + Cu * q' * (1 + D)) :
    A * s - A * h ≤ ((Cu + Cl) * (4 * M + 81) + 2 * C₀) * K * (q * (1 + ρ ^ 4)) := by
  have h0 := algebra_size hM hK hρ0 hA2
  have h1 : s - h ≤ Cu * q * (2 + D) := by
    have : Cu * q' * (1 + D) ≤ Cu * q * (1 + D) := by gcongr
    linarith [(abs_le.1 hI).2]
  have h2 : 0 ≤ Cl * (4 * M + 81) * (K * (q * (1 + ρ ^ 4))) := by positivity
  have h3 : 0 ≤ C₀ * (K * (q * (1 + ρ ^ 4))) := by positivity
  calc A * s - A * h = A * (s - h) := by ring
    _ ≤ A * (Cu * q * (2 + D)) := by gcongr
    _ = Cu * q * (2 * A + A * D) := by ring
    _ = Cu * q * (2 * A + 81 * K) := by rw [hAD]
    _ ≤ Cu * q * ((4 * M + 81) * (K * (1 + ρ ^ 4))) := by gcongr
    _ ≤ _ := by linarith

theorem algebra_low {A s h I D q ρ K M C₀ Cu Cl : ℝ} (hM : 0 < M) (hCu : 0 < Cu)
    (hCl : 0 < Cl) (hC₀ : 0 < C₀) (hK : 1 ≤ K) (hA : 0 < A)
    (hA2 : A ≤ M * (ρ ^ (7 / 2 : ℝ) + ρ ^ 4)) (hρ0 : 0 < ρ) (hq : 0 < q) (hD : 0 < D)
    (hAD : A * D = 81 * K) (hI : |I - h| ≤ Cu * q)
    (hs : I - Cl * q * (1 + D) ≤ s) :
    -(((Cu + Cl) * (4 * M + 81) + 2 * C₀) * K * (q * (1 + ρ ^ 4))) ≤ A * s - A * h := by
  have h0 := algebra_size hM hK hρ0 hA2
  have h1 : h - s ≤ (Cu + Cl) * q * (2 + D) := by
    have h2 : 0 ≤ Cl * q := by positivity
    have h3 : 0 ≤ Cu * q * (1 + D) := by positivity
    linarith [(abs_le.1 hI).1]
  have h3 : 0 ≤ C₀ * (K * (q * (1 + ρ ^ 4))) := by positivity
  have h4 : A * h - A * s ≤ (Cu + Cl) * (4 * M + 81) * (K * (q * (1 + ρ ^ 4))) := by
    calc A * h - A * s = A * (h - s) := by ring
      _ ≤ A * ((Cu + Cl) * q * (2 + D)) := by gcongr
      _ = (Cu + Cl) * q * (2 * A + A * D) := by ring
      _ = (Cu + Cl) * q * (2 * A + 81 * K) := by rw [hAD]
      _ ≤ (Cu + Cl) * q * ((4 * M + 81) * (K * (1 + ρ ^ 4))) := by gcongr
      _ = _ := by ring
  linarith

theorem algebra_short {A s h q ρ K M C₀ c₀ Cu Cl : ℝ} (hM : 0 < M) (hCu : 0 < Cu)
    (hCl : 0 < Cl) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hK : 1 ≤ K) (hA : 0 < A) (hs : 0 ≤ s)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hq : 0 < q) (hρq : ρ ^ (3 / 2 : ℝ) ≤ q)
    (hm : A * h ≤ C₀ * (ρ ^ (3 / 2 : ℝ) + ρ ^ (2 : ℝ)) * Real.exp (-c₀ * ρ)) :
    -(((Cu + Cl) * (4 * M + 81) + 2 * C₀) * K * (q * (1 + ρ ^ 4))) ≤ A * s - A * h := by
  have h1 : A * h ≤ 2 * C₀ * q := by
    have h2 : ρ ^ (2 : ℝ) ≤ q :=
      (Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (by norm_num)).trans hρq
    have h4 : Real.exp (-c₀ * ρ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc A * h ≤ C₀ * (ρ ^ (3 / 2 : ℝ) + ρ ^ (2 : ℝ)) * Real.exp (-c₀ * ρ) := hm
      _ ≤ C₀ * (q + q) * 1 := by gcongr
      _ = _ := by ring
  have h5 : q ≤ K * (q * (1 + ρ ^ 4)) := by
    have h6 : q ≤ q * (1 + ρ ^ 4) :=
      le_mul_of_one_le_right hq.le (by linarith [pow_pos hρ0 4])
    exact h6.trans (le_mul_of_one_le_left (by positivity) hK)
  have h7 : 0 ≤ A * s := mul_nonneg hA.le hs
  have h8 : 0 ≤ (Cu + Cl) * (4 * M + 81) * (K * (q * (1 + ρ ^ 4))) := by positivity
  have h9 : 2 * C₀ * q ≤ 2 * C₀ * (K * (q * (1 + ρ ^ 4))) := by gcongr
  linarith

/-- The uniform error, without decay. Source: `tp:crude`, step 3. -/
theorem Clock.deriv_uniform {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS)
    {α Cu Cl : ℝ} (hα : 0 < α) (hα2 : α < 1 / 1000) (hCu : 0 < Cu) (hCl : 0 < Cl)
    (hu : ∀ᶠ t : ℝ in atTop, ∀ x : Pt,
      |gaussSmoothing L (intAt L t) (t ^ (-α)) x - smoothKernelH (t ^ (-α)) (rad x / len L t)| ≤
        Cu / (t ^ (-α)) ^ 6 * t ^ (-(1/40) : ℝ) ∧
      (3 * Real.sqrt 6 * L < rad x → ∀ D : ℝ, 0 < D →
        (∀ u, rad x / 3 ≤ rad u → scaledMu L (intAt L t) u ≤ D) →
        scaledSigma L (intAt L t) x ≤
          gaussSmoothing L (intAt L t) (t ^ (-α)) x + Cu * t^(-(α/16)) * (1+D)))
    (hlo : ∀ᶠ t : ℝ in atTop, ∀ x : Pt, 3 * Real.sqrt 6 * L < rad x →
      Real.sqrt (t ^ (-α)) ≤ rad x / len L t →
        ∀ D : ℝ, 0 < D → (∀ u, rad x / 3 ≤ rad u → scaledMu L (intAt L t) u ≤ D) →
        gaussSmoothing L (intAt L t) (t ^ (-α)) x - Cl * t^(-(α/128)) * (1+D) ≤
          scaledSigma L (intAt L t) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ N ≥ t, ∀ x : Pt, 6 ≤ rad x →
      3 * Real.sqrt 6 * L < rad x →
      |unitFactor L t (rad x) * scaledSigma L (intAt L t) x -
        unitFactor L t (rad x) * smoothKernelH (t ^ (-α)) (rad x / len L t)| ≤
        C * supRel L N * (t ^ (-(α / 128)) * (1 + (rad x / len L t) ^ 4)) := by
  obtain ⟨M, hM, hA⟩ := H.unitFactor_le
  obtain ⟨C₀, c₀, hC₀, hc₀, hmain⟩ := H.main_le
  refine ⟨(Cu + Cl) * (4 * M + 81) + 2 * C₀, by positivity, ?_⟩
  filter_upwards [hu, hlo, hA, hmain, eventually_ge_atTop 1]
    with t hu hlo hA hmain ht N hN x hx hx2
  have ht0 : 0 < t := by linarith
  have hl := H.len_pos ht0
  have hAp := H.unitFactor_pos ht0 (by linarith : 2 ≤ rad x)
  have hcap := one_le_supRel L N
  have hA2 := (hA (rad x) hx).2
  have hs0 := H.scaledSigma_nonneg ht0 x
  have hd0 : 0 < t ^ (-α) := by positivity
  have hd1 : t ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
  obtain ⟨hm0, hm1⟩ := hmain (rad x) hx _ ⟨hd0, hd1⟩
  obtain ⟨hu1, hu2⟩ := hu x
  have hD : 0 < 81 * supRel L N / unitFactor L t (rad x) := by positivity
  have hDm := fun u hu => H.scaledMu_le ht0 hN hx u hu
  have hu3 := hu2 hx2 _ hD hDm
  have hlo2 := fun h => hlo x hx2 h _ hD hDm
  have hAD : unitFactor L t (rad x) * (81 * supRel L N / unitFactor L t (rad x)) = 81 *
    supRel L N := by
    field_simp
  have hρ0 : 0 < rad x / len L t := by
    have : 0 < rad x := by linarith
    positivity
  have hq0 : 0 < t ^ (-(α / 128)) := by positivity
  have e1 : Cu / (t ^ (-α)) ^ 6 * t ^ (-(1/40) : ℝ) ≤ Cu * t ^ (-(α / 128)) := by
    have : ((t ^ (-α)) ^ 6)⁻¹ * t ^ (-(1/40) : ℝ) ≤ t ^ (-(α / 128)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_neg ht0.le,
        ← Real.rpow_add ht0]
      refine Real.rpow_le_rpow_of_exponent_le ht ?_
      push_cast
      linarith
    calc _ = Cu * (((t ^ (-α)) ^ 6)⁻¹ * t ^ (-(1/40) : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have e2 : t ^ (-(α / 16)) ≤ t ^ (-(α / 128)) :=
    Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have hcut : rad x / len L t < Real.sqrt (t ^ (-α)) →
      rad x / len L t ≤ 1 ∧ (rad x / len L t) ^ (3 / 2 : ℝ) ≤ t ^ (-(α / 128)) := by
    intro hc
    refine ⟨hc.le.trans (Real.sqrt_le_one.2 hd1), ?_⟩
    calc (rad x / len L t) ^ (3 / 2 : ℝ) ≤ Real.sqrt (t ^ (-α)) ^ (3 / 2 : ℝ) := by gcongr
      _ = t ^ (-(3 * α / 4)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le]
        ring_nf
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  refine abs_le.2 ⟨?_, ?_⟩
  · rcases le_or_gt (Real.sqrt (t ^ (-α))) (rad x / len L t) with hc | hc
    · exact algebra_low hM hCu hCl hC₀ hcap hAp hA2 hρ0 hq0 hD hAD (hu1.trans e1) (hlo2 hc)
    · obtain ⟨h1, h2⟩ := hcut hc
      exact algebra_short hM hCu hCl hC₀ hc₀ hcap hAp hs0 hρ0 h1 hq0 h2 hm1
  · exact algebra_up hM hCu hCl hC₀ hcap hAp hA2 hρ0 hq0 hD hAD (hu1.trans e1) e2 hu3

/-- Source: `tp:crude`. -/
theorem differential_proof :
    ∀ᶠ L : ℕ in atTop, ∃ a : ℝ, 0 < a ∧ ∀ α ∈ Ioo (0 : ℝ) a,
    ∃ C c η t₁ r₁ : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ 1 ≤ t₁ ∧ 6 ≤ r₁ ∧
    ∀ N ≥ t₁, ∀ t ∈ Icc t₁ N, ∀ x : Pt, r₁ ≤ rad x →
      let ρ := rad x / len L t
      let main := unitFactor L t (rad x) * smoothKernelH (t^(-α)) ρ
      0 ≤ main ∧ main ≤ C * envelope η c ρ ∧
        |deriv (relTau L x) t - main| ≤ C * supRel L N * t^(-η) * envelope η c ρ := by
  filter_upwards [eventually_clock, eventually_tails, smoothUpper, smoothLower]
    with L ⟨βc, cG, cS, H⟩ ⟨a, K, T⟩ ⟨a₁, ha₁, hU⟩ ⟨a₂, ha₂, hLo⟩
  refine ⟨min (1 / 1000) (min a₁ a₂), by positivity, fun α hα => ?_⟩
  have hα0 := hα.1
  have hα1 : α < 1 / 1000 := hα.2.trans_le (min_le_left _ _)
  have hα2 : α < a₁ := hα.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hα3 : α < a₂ := hα.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Cu, hCu, hu⟩ := hU α ⟨hα0, hα2⟩
  obtain ⟨Cl, hCl, hlo⟩ := hLo α ⟨hα0, hα3⟩
  obtain ⟨C₂, hC₂, h2⟩ := H.deriv_uniform hα0 hα1 hCu hCl hu hlo
  obtain ⟨C₁, hC₁, h1⟩ := H.deriv_crude T
  obtain ⟨C₀, c₀, hC₀, hc₀, h0⟩ := H.main_le
  have ha := T.ha
  set c₁ := min (a / 12) (c₀ / 2) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hc₁c : c₁ < c₀ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨E, hE, hexp⟩ := rpow_exp_le hc₁c
  set b := α / 128 with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b < 1 := by rw [hb]; linarith
  obtain ⟨C₃, k, hC₃, hk, h3⟩ := integrateBounds.1 b c₁ hb0 hc₁0
  set η := b / (2 * (4 + b)) with hη
  have hη0 : 0 < η := by positivity
  have hηb : η ≤ b / 2 := by
    rw [hη]
    exact div_le_div_of_nonneg_left hb0.le (by norm_num) (by linarith)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((h0.and h1).and (h2.and (eventually_ge_atTop 1)))
  have hr6 : 0 ≤ 3 * Real.sqrt 6 * L := by positivity
  refine ⟨2 * C₀ * E + (C₁ + 2 * C₀ * E + C₂) * C₃, min k c₁, η, max t₀ 1,
    7 + 3 * Real.sqrt 6 * L, by positivity, by positivity, hη0, le_max_right _ _,
    by linarith, ?_⟩
  intro N _ t ht x hx
  obtain ⟨⟨h0, h1⟩, h2, ht1⟩ := ht₀ t ((le_max_left _ _).trans ht.1)
  have ht0 : 0 < t := by linarith
  have hx6 : 6 ≤ rad x := by linarith
  have hx2 : 3 * Real.sqrt 6 * L < rad x := by linarith
  have hl := H.len_pos ht0
  have hρ0 : 0 < rad x / len L t := by
    have : 0 < rad x := by linarith
    positivity
  have hd0 : 0 < t ^ (-α) := by positivity
  have hd1 : t ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
  obtain ⟨hm0, hm1⟩ := h0 (rad x) hx6 _ ⟨hd0, hd1⟩
  have h1 := h1 N ht.2 x hx6 hx2
  have h2 := h2 N ht.2 x hx6 hx2
  have h3 := h3 t ht1 _ hρ0
  have hf0 : 0 ≤ unitFactor L t (rad x) * scaledSigma L (intAt L t) x :=
    mul_nonneg (H.unitFactor_pos ht0 (by linarith)).le (H.scaledSigma_nonneg ht0 x)
  have hcap := one_le_supRel L N
  simp only
  rw [(H.hasDeriv_relTau ht0 x).deriv]
  set f := unitFactor L t (rad x) * scaledSigma L (intAt L t) x with hf
  set ρ := rad x / len L t with hρ
  set main := unitFactor L t (rad x) * smoothKernelH (t ^ (-α)) ρ with hmain
  have hmq : ∀ q : ℝ, 0 ≤ q → q ≤ 3 / 2 →
      main ≤ 2 * C₀ * E * (ρ ^ q * Real.exp (-c₁ * ρ)) := by
    intro q hq0 hq
    have e1 := hexp (3 / 2) q hq (by linarith) ρ hρ0
    have e2 := hexp 2 q (by linarith) (by linarith) ρ hρ0
    calc main ≤ C₀ * (ρ ^ (3 / 2 : ℝ) + ρ ^ (2 : ℝ)) * Real.exp (-c₀ * ρ) := hm1
      _ = C₀ * (ρ ^ (3 / 2 : ℝ) * Real.exp (-c₀ * ρ) + ρ ^ (2 : ℝ) * Real.exp (-c₀ * ρ)) := by
        ring
      _ ≤ C₀ * (E * (ρ ^ q * Real.exp (-c₁ * ρ)) + E * (ρ ^ q * Real.exp (-c₁ * ρ))) := by
        gcongr
      _ = _ := by ring
  have henv0 : 0 ≤ envelope η (min k c₁) ρ := envelope_nonneg hρ0.le
  refine ⟨hm0.le, ?_, ?_⟩
  · calc main ≤ 2 * C₀ * E * envelope η c₁ ρ := hmq η hη0.le (by linarith)
      _ ≤ 2 * C₀ * E * envelope η (min k c₁) ρ := by
        gcongr
        exact envelope_anti hρ0.le (min_le_right _ _)
      _ ≤ _ := by
        have : 0 ≤ (C₁ + 2 * C₀ * E + C₂) * C₃ * envelope η (min k c₁) ρ := by positivity
        linarith
  · set X := t ^ 4 * ρ * Real.exp (-c₁ * ρ) with hX
    set Y := t ^ (-b) * (1 + ρ ^ 4) with hY
    have hX0 : 0 ≤ X := by positivity
    have hY0 : 0 ≤ Y := by positivity
    have b1 : |f - main| ≤ (C₁ + 2 * C₀ * E + C₂) * supRel L N * X := by
      have e1 : f ≤ C₁ * supRel L N * X := by
        refine h1.trans ?_
        have : Real.exp (-(a / 12) * ρ) ≤ Real.exp (-c₁ * ρ) := by
          have := min_le_left (a / 12) (c₀ / 2)
          exact Real.exp_le_exp.2 (by nlinarith)
        calc _ ≤ C₁ * supRel L N * t ^ 4 * ρ * Real.exp (-c₁ * ρ) := by gcongr
          _ = _ := by rw [hX]; ring
      have e2 : main ≤ 2 * C₀ * E * supRel L N * X := by
        have e3 := hmq 1 zero_le_one (by norm_num)
        rw [Real.rpow_one] at e3
        have e4 : ρ * Real.exp (-c₁ * ρ) ≤ supRel L N * X := by
          have e5 : ρ * Real.exp (-c₁ * ρ) ≤ X := by
            rw [hX, mul_assoc]
            exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht1)
          exact e5.trans (le_mul_of_one_le_left hX0 hcap)
        calc main ≤ _ := e3
          _ ≤ 2 * C₀ * E * (supRel L N * X) := by gcongr
          _ = _ := by ring
      have p1 : 0 ≤ C₁ * supRel L N * X := by positivity
      have p2 : 0 ≤ 2 * C₀ * E * supRel L N * X := by positivity
      have p3 : 0 ≤ C₂ * supRel L N * X := by positivity
      have := hm0.le
      rw [abs_le]
      constructor <;> linarith
    have b2 : |f - main| ≤ (C₁ + 2 * C₀ * E + C₂) * supRel L N * Y := by
      refine h2.trans ?_
      have p1 : 0 ≤ (C₁ + 2 * C₀ * E) * supRel L N * Y := by positivity
      linarith
    calc |f - main| ≤ (C₁ + 2 * C₀ * E + C₂) * supRel L N * min X Y := by
          rcases min_choice X Y with h | h <;> rw [h]
          exacts [b1, b2]
      _ ≤ (C₁ + 2 * C₀ * E + C₂) * supRel L N *
          (C₃ * t ^ (-(b / 2)) * envelope η k ρ) := by gcongr
      _ ≤ (C₁ + 2 * C₀ * E + C₂) * supRel L N *
          (C₃ * t ^ (-η) * envelope η (min k c₁) ρ) := by
          have p1 : t ^ (-(b / 2)) ≤ t ^ (-η) :=
            Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
          have p2 := envelope_anti (η := η) hρ0.le (min_le_left k c₁)
          have p3 : 0 ≤ envelope η k ρ := envelope_nonneg hρ0.le
          gcongr
      _ = (C₁ + 2 * C₀ * E + C₂) * C₃ * (supRel L N * t ^ (-η) * envelope η (min k c₁) ρ) := by
          ring
      _ ≤ (2 * C₀ * E + (C₁ + 2 * C₀ * E + C₂) * C₃) *
          (supRel L N * t ^ (-η) * envelope η (min k c₁) ρ) := by
          have : 0 ≤ supRel L N := by linarith
          have : 0 ≤ 2 * C₀ * E := by positivity
          gcongr
          linarith
      _ = _ := by ring

end Z6.TwoPoint.Main
end
