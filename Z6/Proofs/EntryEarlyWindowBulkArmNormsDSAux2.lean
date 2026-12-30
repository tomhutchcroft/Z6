module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Proofs.EntryEarlyWindowBulkArmNormsDSAux
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2

/-!
# Products of the incoming and distal arms

Hölder for `Φ = ξ⁶ p_v D_j` in the scaled norms of exponents `1` and `q₀/2`, from the bounds on
the incoming arm `p_v` and the distal arms `D_j`.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary2565

theorem const_bounds {a b c e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hf : 0 ≤ f) :
    a * b * c * e ≤ (1 + a) * (1 + b) * (1 + c) * (1 + e + f) ∧
    a * b * c * f ≤ (1 + a) * (1 + b) * (1 + c) * (1 + e + f) ∧
    b * c * e ≤ (1 + a) * (1 + b) * (1 + c) * (1 + e + f) ∧
    b * c * f ≤ (1 + a) * (1 + b) * (1 + c) * (1 + e + f) ∧
    b ≤ (1 + a) * (1 + b) * (1 + c) * (1 + e + f) ∧
    a ≤ (1 + a) * (1 + b) * (1 + c) * (1 + e + f) := by
  have h1 : (1 : ℝ) ≤ 1 + a := by linarith
  have h2 : (1 : ℝ) ≤ 1 + b := by linarith
  have h3 : (1 : ℝ) ≤ 1 + c := by linarith
  have h4 : (1 : ℝ) ≤ 1 + e + f := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · gcongr <;> linarith
  · gcongr <;> linarith
  · calc b * c * e = 1 * b * c * e := by ring
      _ ≤ _ := by gcongr <;> linarith
  · calc b * c * f = 1 * b * c * f := by ring
      _ ≤ _ := by gcongr <;> linarith
  · calc b = 1 * b * 1 * 1 := by ring
      _ ≤ _ := by gcongr; linarith
  · calc a = a * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr; linarith

theorem exp_bound {k ε η r : ℝ} (hk : 0 < k) (hη2 : η ≤ ε / (4 * k))
    (hr1 : 3 / 2 ≤ r) (hr2 : r ≤ 3 / 2 + η / 2) : k * |2 - 3 / r| ≤ ε / 6 := by
  have hr0 : 0 < r := by linarith
  have habs : |2 - 3 / r| = 2 - 3 / r := by
    rw [abs_of_nonneg]
    rw [sub_nonneg, div_le_iff₀ hr0]; linarith
  have hle : 2 - 3 / r ≤ 2 * η / 3 := by
    have e : 2 - 3 / r = (2 * r - 3) / r := by field_simp
    rw [e, div_le_iff₀ hr0]
    nlinarith
  rw [habs]
  calc k * (2 - 3 / r) ≤ k * (2 * η / 3) := mul_le_mul_of_nonneg_left hle hk.le
    _ ≤ k * (2 * (ε / (4 * k)) / 3) := by gcongr
    _ = ε / 6 := by field_simp; ring

/-- Hölder for the products of the incoming and distal arms. -/
theorem phi_part {L : ℕ} {β : ℝ≥0} {d ε k η v Cq Kb Lg C₀ C₁ C : ℝ}
    (pvv : (Fin 6 → ℤ) → ℝ) (D : Fin 2 → (Fin 6 → ℤ) → ℝ) (hgt : Fin 2 → ℝ) (hh0 : hgt 0 = 1)
    (hh1 : hgt 1 = d ^ (7 / 100 : ℝ))
    (hd : 0 < d) (hd1 : d ≤ 1) (hε : 0 < ε) (hk : 0 < k) (hη1 : η ≤ 1 / 4)
    (hη2 : η ≤ ε / (4 * k)) (hvpos : 0 < v) (hv1 : v ≤ 1) (hvk : d ^ k ≤ v)
    (hCq0 : 0 < Cq) (hKb0 : 0 < Kb) (hLg0 : 0 < Lg) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hC1 : Cq * Kb * Lg * C₀ ≤ C) (hC2 : Cq * Kb * Lg * C₁ ≤ C) (hC6 : Cq ≤ C)
    (hlog5 : Real.log (1 / d) ^ 5 ≤ Lg * d ^ (-ε / 4))
    (hpv : ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      scaledNorm L β (ENNReal.ofReal p) pvv ≤ ENNReal.ofReal (Cq * v ^ (3 / p - 2)))
    (hd0 : scaledNorm L β ⊤ (D 0) ≤
      ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * (C₀ * d ^ (-ε / 4))))
    (hd16 : scaledNorm L β (ENNReal.ofReal 6) (D 1) ≤
      ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * (C₁ * d ^ (7 / 100 : ℝ))))
    (hd1r : ∀ r : ℝ, 3 / 2 ≤ r → r ≤ 7 / 4 →
      scaledNorm L β (ENNReal.ofReal (2 * r / (2 - r))) (D 1) ≤
        ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * d ^ (-k * |2 - 3 / r|) *
          (C₁ * d ^ (7 / 100 : ℝ)))) :
    (∀ p ∈ Set.Icc (1 : ℝ) 2, scaledNorm L β (ENNReal.ofReal p) pvv ≤
      ENNReal.ofReal (C * v ^ (3 / p - 2))) ∧
    ∀ j : Fin 2, scaledNorm L β 1 (fun x => corrLength L β ^ 6 * pvv x * D j x) ≤
        ENNReal.ofReal (C * d ^ (-ε) * hgt j * v ^ (twoSourceExponent j)) ∧
      ∀ q₀ ∈ Set.Icc (3 : ℝ) (3 + η),
        scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => corrLength L β ^ 6 * pvv x * D j x) ≤
          ENNReal.ofReal (C * d ^ (-ε) * hgt j * v ^ (twoSourceExponent j - 1)) := by
  have one_le : ∀ x : ℝ, 1 ≤ x → (1 : ℝ≥0∞) ≤ ENNReal.ofReal x := fun x hx => by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hx
  have hC0 : 0 ≤ C := hCq0.le.trans hC6
  have hD4 : 0 < d ^ (-ε / 4) := Real.rpow_pos_of_pos hd _
  have hD6 : 0 < d ^ (-ε / 6) := Real.rpow_pos_of_pos hd _
  have hDD : d ^ (-ε / 4) * d ^ (-ε / 4) ≤ d ^ (-ε) := by
    rw [← Real.rpow_add hd]; exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith only [hε])
  have hDDD : d ^ (-ε / 4) * d ^ (-ε / 4) * d ^ (-ε / 6) ≤ d ^ (-ε) := by
    rw [← Real.rpow_add hd, ← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith only [hε])
  have hD46 : d ^ (-ε / 4) * d ^ (-ε / 6) ≤ d ^ (-ε) := by
    rw [← Real.rpow_add hd]; exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith only [hε])
  have hl5 : 0 ≤ Real.log (1 / d) ^ 5 := by
    have : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith only [hd1])
    positivity
  have hd7 : 0 < d ^ (7 / 100 : ℝ) := Real.rpow_pos_of_pos hd _
  have hwin : ∀ p : ℝ, 0 < p → v ^ (3 / p - 2) ≤ d ^ (-k * |2 - 3 / p|) := by
    intro p hp
    rw [abs_sub_comm]
    exact pow_window hd hd1 hk.le hvk hv1
  have hkr : ∀ r : ℝ, 3 / 2 ≤ r → r ≤ 3 / 2 + η / 2 → d ^ (-k * |2 - 3 / r|) ≤ d ^ (-ε / 6) := by
    intro r hr1 hr2
    have hk' := exp_bound hk hη2 hr1 hr2
    rw [show -k * |2 - 3 / r| = -(k * |2 - 3 / r|) by ring, show -ε / 6 = -(ε / 6) by ring]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith only [hk'])
  have ha0 : twoSourceExponent 0 = 1 := rfl
  have ha1 : twoSourceExponent 1 = 1 / 2 := rfl
  refine ⟨fun p hp => (hpv p hp.1 hp.2).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hC6 (Real.rpow_nonneg hvpos.le _))), ?_⟩
  have hpv1 : scaledNorm L β 1 pvv ≤ ENNReal.ofReal (Cq * v) := by
    have h := hpv (1 : ℝ) (le_refl (1 : ℝ)) one_le_two
    rw [ENNReal.ofReal_one, show (3 : ℝ) / 1 - 2 = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hpv65 : scaledNorm L β (ENNReal.ofReal (6 / 5)) pvv ≤
      ENNReal.ofReal (Cq * v ^ (1 / 2 : ℝ)) := by
    have h := hpv (6 / 5 : ℝ) (by norm_num) (by norm_num)
    rw [show (3 : ℝ) / (6 / 5) - 2 = 1 / 2 by norm_num] at h
    exact h
  have hpv2 : scaledNorm L β (ENNReal.ofReal 2) pvv ≤
      ENNReal.ofReal (Cq * v ^ (1 / 2 - 1 : ℝ)) := by
    have h := hpv (2 : ℝ) one_le_two (le_refl (2 : ℝ))
    rw [show (3 : ℝ) / 2 - 2 = 1 / 2 - 1 by norm_num] at h
    exact h
  have hvh : 0 ≤ v ^ (1 / 2 : ℝ) := Real.rpow_nonneg hvpos.le _
  have hvh' : 0 ≤ v ^ (1 / 2 - 1 : ℝ) := Real.rpow_nonneg hvpos.le _
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [hh0]
      show scaledNorm L β 1 (fun x => corrLength L β ^ 6 * pvv x * D 0 x) ≤
        ENNReal.ofReal (C * d ^ (-ε) * 1 * v ^ (1 : ℝ))
      have := Auxiliary2565.holderTriple_top 1
      refine (Auxiliary2565.holder_scaled L β (p := 1) (s := ⊤) (r := 1) le_rfl le_top le_rfl _ _).trans ?_
      calc _ ≤ ENNReal.ofReal (Cq * v) *
            ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * (C₀ * d ^ (-ε / 4))) := by
            gcongr
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.rpow_one]
            calc Cq * v * (Kb * Real.log (1 / d) ^ 5 * (C₀ * d ^ (-ε / 4)))
                ≤ Cq * v * (Kb * (Lg * d ^ (-ε / 4)) * (C₀ * d ^ (-ε / 4))) := by gcongr
              _ = (Cq * Kb * Lg * C₀) * (d ^ (-ε / 4) * d ^ (-ε / 4)) * v := by ring
              _ ≤ C * d ^ (-ε) * v := by gcongr
              _ = C * d ^ (-ε) * 1 * v := by ring
    · intro q₀ hq₀
      set r := q₀ / 2 with hr
      have hr1 : 3 / 2 ≤ r := by rw [hr]; linarith only [hq₀.1]
      have hr2 : r ≤ 3 / 2 + η / 2 := by rw [hr]; linarith only [hq₀.2]
      have hr2' : r ≤ 2 := by linarith only [hr2, hη1]
      rw [hh0]
      show scaledNorm L β (ENNReal.ofReal r)
          (fun x => corrLength L β ^ 6 * pvv x * D 0 x) ≤
        ENNReal.ofReal (C * d ^ (-ε) * 1 * v ^ ((1 : ℝ) - 1))
      have := Auxiliary2565.holderTriple_top (ENNReal.ofReal r)
      refine (Auxiliary2565.holder_scaled L β (p := ENNReal.ofReal r) (s := ⊤) (r := ENNReal.ofReal r)
        (one_le r (by linarith only [hr1])) le_top (one_le r (by linarith only [hr1])) _ _).trans ?_
      have hw := (hwin r (by linarith only [hr1])).trans (hkr r hr1 hr2)
      have hv0 : 0 ≤ v ^ (3 / r - 2) := Real.rpow_nonneg hvpos.le _
      calc _ ≤ ENNReal.ofReal (Cq * v ^ (3 / r - 2)) *
            ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * (C₀ * d ^ (-ε / 4))) := by
            gcongr
            exact hpv r (by linarith only [hr1]) hr2'
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [sub_self, Real.rpow_zero]
            calc Cq * v ^ (3 / r - 2) * (Kb * Real.log (1 / d) ^ 5 * (C₀ * d ^ (-ε / 4)))
                ≤ Cq * d ^ (-ε / 6) * (Kb * (Lg * d ^ (-ε / 4)) * (C₀ * d ^ (-ε / 4))) := by
                  gcongr
              _ = (Cq * Kb * Lg * C₀) * (d ^ (-ε / 4) * d ^ (-ε / 4) * d ^ (-ε / 6)) := by ring
              _ ≤ C * d ^ (-ε) := by gcongr
              _ = C * d ^ (-ε) * 1 * 1 := by ring
  · refine ⟨?_, ?_⟩
    · simp only [hh1, ha1]
      show scaledNorm L β 1 (fun x => corrLength L β ^ 6 * pvv x * D 1 x) ≤
        ENNReal.ofReal (C * d ^ (-ε) * d ^ (7 / 100 : ℝ) * v ^ (1 / 2 : ℝ))
      have := Auxiliary2565.holderTriple_ofReal (a := 6 / 5) (b := 6) (c := 1) (by norm_num)
        (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_one]
      refine (Auxiliary2565.holder_scaled L β (p := ENNReal.ofReal (6 / 5)) (s := ENNReal.ofReal 6)
        (r := ENNReal.ofReal 1) (one_le _ (by norm_num)) (one_le _ (by norm_num))
        (one_le _ le_rfl) _ _).trans ?_
      calc _ ≤ ENNReal.ofReal (Cq * v ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * (C₁ * d ^ (7 / 100 : ℝ))) := by
            gcongr
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc Cq * v ^ (1 / 2 : ℝ) * (Kb * Real.log (1 / d) ^ 5 * (C₁ * d ^ (7 / 100 : ℝ)))
                ≤ Cq * v ^ (1 / 2 : ℝ) *
                  (Kb * (Lg * d ^ (-ε / 4)) * (C₁ * d ^ (7 / 100 : ℝ))) := by gcongr
              _ = (Cq * Kb * Lg * C₁) * d ^ (-ε / 4) * d ^ (7 / 100 : ℝ) * v ^ (1 / 2 : ℝ) := by
                  ring
              _ ≤ C * d ^ (-ε) * d ^ (7 / 100 : ℝ) * v ^ (1 / 2 : ℝ) := by
                  have hx : d ^ (-ε / 4) ≤ d ^ (-ε) :=
                    Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith only [hε])
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul hC2 hx hD4.le hC0) hd7.le) hvh
    · intro q₀ hq₀
      set r := q₀ / 2 with hr
      have hr1 : 3 / 2 ≤ r := by rw [hr]; linarith only [hq₀.1]
      have hr2 : r ≤ 3 / 2 + η / 2 := by rw [hr]; linarith only [hq₀.2]
      have hr2' : r ≤ 7 / 4 := by linarith only [hr2, hη1]
      have h2r : 0 < 2 - r := by linarith only [hr2']
      simp only [hh1, ha1]
      show scaledNorm L β (ENNReal.ofReal r)
          (fun x => corrLength L β ^ 6 * pvv x * D 1 x) ≤
        ENNReal.ofReal (C * d ^ (-ε) * d ^ (7 / 100 : ℝ) * v ^ ((1 / 2 : ℝ) - 1))
      have := Auxiliary2565.holderTriple_ofReal (a := 2) (b := 2 * r / (2 - r)) (c := r) (by norm_num)
        (by positivity) (by field_simp; ring)
      refine (Auxiliary2565.holder_scaled L β (p := ENNReal.ofReal 2)
        (s := ENNReal.ofReal (2 * r / (2 - r))) (r := ENNReal.ofReal r)
        (one_le _ (by norm_num)) (one_le _ (by rw [le_div_iff₀ h2r]; linarith only [hr1, hr2']))
        (one_le r (by linarith only [hr1])) _ _).trans ?_
      have hw := hkr r hr1 hr2
      calc _ ≤ ENNReal.ofReal (Cq * v ^ (1 / 2 - 1 : ℝ)) *
            ENNReal.ofReal (Kb * Real.log (1 / d) ^ 5 * d ^ (-k * |2 - 3 / r|) *
              (C₁ * d ^ (7 / 100 : ℝ))) := by
            gcongr
            exact hd1r r hr1 hr2'
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc Cq * v ^ (1 / 2 - 1 : ℝ) * (Kb * Real.log (1 / d) ^ 5 *
                  d ^ (-k * |2 - 3 / r|) * (C₁ * d ^ (7 / 100 : ℝ)))
                ≤ Cq * v ^ (1 / 2 - 1 : ℝ) * (Kb * (Lg * d ^ (-ε / 4)) *
                  d ^ (-ε / 6) * (C₁ * d ^ (7 / 100 : ℝ))) := by gcongr
              _ = (Cq * Kb * Lg * C₁) * (d ^ (-ε / 4) * d ^ (-ε / 6)) * d ^ (7 / 100 : ℝ) *
                  v ^ (1 / 2 - 1 : ℝ) := by ring
              _ ≤ C * d ^ (-ε) * d ^ (7 / 100 : ℝ) * v ^ (1 / 2 - 1 : ℝ) := by gcongr

/-- Facts at one earlier scale `b` of the mixture, from the comparison of the squared correlation
lengths `ξ_β² v ≤ 2 ξ_b²` and the bounded energy at `b`. -/
theorem point_facts' {L : ℕ} {β b : ℝ≥0} {A v : ℝ} (hA : 0 ≤ A)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hv : 0 < v)
    (hXβ : 0 < xiSqReal L β) (hXb : 0 < xiSqReal L b)
    (hratio : xiSqReal L β * v ≤ 2 * xiSqReal L b)
    (hE : markedSquareIntegral L b ≤ A) :
    (∀ x, 0 ≤ markedKernel L b x) ∧ (∀ x, markedKernel L b x ≤ 1) ∧
    Summable (markedKernel L b) ∧ ∑' x, markedKernel L b x = 1 ∧
    ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      scaledNorm L β (ENNReal.ofReal p) (markedKernel L b) ≤
        ENNReal.ofReal (3 * (1 + A) * v ^ (3 / p - 3)) := by
  obtain ⟨hsum, h1⟩ := Auxiliary75.marked_mass hb
  have hq0 := markedKernel_nonneg L b
  have hq1 : ∀ x, markedKernel L b x ≤ 1 := fun x => by
    rw [← h1]; exact hsum.le_tsum x (fun y _ => hq0 y)
  refine ⟨hq0, hq1, hsum, h1, fun p hp1 hp2 => ?_⟩
  have hξb : 0 < corrLength L b := Real.sqrt_pos.2 hXb
  have hxi2 : corrLength L β ^ 2 * v ≤ 2 * corrLength L b ^ 2 := by
    rw [corrLength, corrLength, Real.sq_sqrt hXβ.le, Real.sq_sqrt hXb.le]
    exact hratio
  have hpar := (Auxiliary426.parseval_marked hb).trans (ENNReal.ofReal_le_ofReal hE)
  exact q_scaled_le L (markedKernel L b) hq0 hsum h1 hA hv hp1 hp2 hξb hxi2 hpar

end Z6.Auxiliary2565
