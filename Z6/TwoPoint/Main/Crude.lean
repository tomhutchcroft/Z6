module

public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Main.Scales
public import Z6.TwoPoint.Tilt
public import Z6.Proofs.ClockThinningInequalityFreeBoxLimitAux2

/-!
# The bound of the derivative by a long displacement

Source: `tp:crude`, step 2.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Main

/-! ### One step -/

theorem tsum_J_le (L : ℕ) : ∑' v, interaction L v ≤ 1 := by
  have h := Auxiliary1019.tsum_interaction_le_one L
  rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
    (Bridge.summable_interaction L)] at h
  exact ENNReal.ofReal_le_one.1 h

/-- Averaging over one step. -/
theorem average_le {L : ℕ} {c : Pt → ℝ} {K : ℝ} (hc : ∀ v, 0 ≤ c v) (hK : 0 ≤ K)
    (h : ∀ v, interaction L v ≠ 0 → c v ≤ K) : ∑' v, interaction L v * c v ≤ K := by
  have h0 := Bridge.interaction_nonneg L
  have h1 : ∀ v, interaction L v * c v ≤ interaction L v * K := by
    intro v
    by_cases hv : interaction L v = 0
    · simp [hv]
    · exact mul_le_mul_of_nonneg_left (h v hv) (h0 v)
  have h2 : Summable fun v => interaction L v * K := (Bridge.summable_interaction L).mul_right K
  have h3 : Summable fun v => interaction L v * c v :=
    Summable.of_nonneg_of_le (fun v => mul_nonneg (h0 v) (hc v)) h1 h2
  calc _ ≤ ∑' v, interaction L v * K := h3.tsum_le_tsum h1 h2
    _ = (∑' v, interaction L v) * K := tsum_mul_right
    _ ≤ 1 * K := by gcongr; exact tsum_J_le L
    _ = K := one_mul K

/-! ### Size of the long part -/

/-- Source: `tp:crude`, step 2: `ξ⁶ μ(u) ≤ C D_N / A_t` on long displacements. -/
theorem Clock.scaledMu_le {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS) {t N r : ℝ}
    (ht : 0 < t) (hN : t ≤ N) (hr : 6 ≤ r) (u : Pt) (hu : r / 3 ≤ rad u) :
    scaledMu L (intAt L t) u ≤ 81 * supRel L N / unitFactor L t r := by
  have hu2 : 2 ≤ rad u := by linarith
  have hA := H.unitFactor_pos ht (by linarith : 2 ≤ r)
  have hAu := H.unitFactor_pos ht hu2
  have hl := H.len_pos ht
  have hU := gaugeU_pos (by linarith : 2 ≤ r)
  have hUu := gaugeU_pos hu2
  have h1 : relTau L u t ≤ supRel L N := by
    refine le_trans ?_ (H.relTau_le_supRel (ht.le.trans hN) hu2)
    exact div_le_div_of_nonneg_right (H.tau_mono_time ht.le hN u) hUu.le
  rw [H.relTau_eq ht] at h1
  rw [le_div_iff₀ hA]
  have h3 : unitFactor L t r ≤ 81 * unitFactor L t (rad u) := by
    have h4 := gaugeU_third hr hu
    have hχ : 0 < chiReal L (intAt L t) := by rw [H.chi ht.le]; positivity
    unfold unitFactor
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = chiReal L (intAt L t) * len L t ^ 6 * gaugeU (rad u) := by ring
      _ ≤ chiReal L (intAt L t) * len L t ^ 6 * (81 * gaugeU r) := by gcongr
      _ = _ := by ring
  have hm : 0 ≤ scaledMu L (intAt L t) u :=
    mul_nonneg (by unfold corrLength; positivity) (normalizedTwoPoint_nonneg _ _ _)
  nlinarith

/-- The derivative is nonnegative. -/
theorem Clock.scaledSigma_nonneg {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS) {t : ℝ}
    (ht : 0 < t) (x : Pt) : 0 ≤ scaledSigma L (intAt L t) x := by
  have h := joinLaw L H.hL (intAt L t) (H.int_pos ht) (H.sub_int t ht.le)
  have hG := h.1
  rw [scaledSigma, (h.2.2.2 x).2.1]
  refine mul_nonneg (by unfold corrLength; positivity) (div_nonneg ?_ (by positivity))
  unfold pinnedMean
  refine integral_nonneg fun ω => ?_
  simp only
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- The inequality at one time, with all constants visible. -/
theorem Clock.scaledSigma_le_supRel {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ} (H : Clock L βc cG cS)
    {t N B a K : ℝ} (ht : 0 < t) (hN : t ≤ N) (hB : 0 ≤ B) (hK : 0 < K) (ha : 0 < a)
    (hw : WeakBound (len L t ^ 6) B (normalizedTwoPoint L (intAt L t)))
    (hs : Summable fun x => normalizedTwoPoint L (intAt L t) x *
      Real.exp (a * rad x / len L t))
    (hle : ∑' x, normalizedTwoPoint L (intAt L t) x * Real.exp (a * rad x / len L t) ≤ K)
    (x : Pt) (hx : 6 ≤ rad x) (hx2 : 3 * Real.sqrt 6 * L < rad x) :
    scaledSigma L (intAt L t) x ≤ (flowG L (intAt L t))⁻¹ * (2 * (1 + B) *
      (81 * supRel L N / unitFactor L t (rad x)) ^ (3 / 4 : ℝ) *
      (K * Real.exp (-(a / 3) * (rad x / len L t))) ^ (1 / 4 : ℝ)) := by
  set β := intAt L t with hβ
  set r := rad x with hr
  have hl := H.len_pos ht
  have hr0 : 0 < r := by linarith
  have hsub := H.sub_int t ht.le
  have hj := joinLaw L H.hL β (H.int_pos ht) hsub
  have hG := hj.1
  have hA := H.unitFactor_pos ht (by linarith : 2 ≤ r)
  have hcap : 0 < supRel L N := by linarith [one_le_supRel L N]
  have hμ := normalizedTwoPoint_nonneg L β
  have hsum : HasSum (normalizedTwoPoint L β) 1 := by
    have h := (summable_normalizedTwoPoint hsub).hasSum
    rwa [tsum_normalizedTwoPoint hsub] at h
  set D := 81 * supRel L N / unitFactor L t r with hD
  set ℓ := K * Real.exp (-(a / 3) * (r / len L t)) with hℓ
  have hD0 : 0 < D := by positivity
  have hℓ0 : 0 < ℓ := by positivity
  have htail : (∑' u, if r / 3 ≤ rad u then normalizedTwoPoint L β u else 0) ≤ ℓ := by
    have h1 : ∀ u, (if r / 3 ≤ rad u then normalizedTwoPoint L β u else 0) ≤
        normalizedTwoPoint L β u * Real.exp (a * rad u / len L t) *
          Real.exp (-(a / 3) * (r / len L t)) := by
      intro u
      split_ifs with h
      · rw [mul_assoc, ← Real.exp_add]
        refine le_mul_of_one_le_right (hμ u) (Real.one_le_exp ?_)
        have : a * rad u / len L t + -(a / 3) * (r / len L t) =
            a / len L t * (rad u - r / 3) := by field_simp; ring
        rw [this]
        exact mul_nonneg (by positivity) (by linarith)
      · exact mul_nonneg (mul_nonneg (hμ u) (Real.exp_pos _).le) (Real.exp_pos _).le
    have h2 := hs.mul_right (Real.exp (-(a / 3) * (r / len L t)))
    have h3 : Summable fun u => if r / 3 ≤ rad u then normalizedTwoPoint L β u else 0 :=
      Summable.of_nonneg_of_le (fun u => by split_ifs; exacts [hμ u, le_rfl]) h1 h2
    calc _ ≤ _ := h3.tsum_le_tsum h1 h2
      _ = (∑' u, normalizedTwoPoint L β u * Real.exp (a * rad u / len L t)) *
          Real.exp (-(a / 3) * (r / len L t)) := tsum_mul_right
      _ ≤ ℓ := by rw [hℓ]; gcongr
  have hleg : ∀ y : Pt, 2 * r / 3 ≤ rad y →
      len L t ^ 6 * latticeConv (normalizedTwoPoint L β) (normalizedTwoPoint L β) y ≤
        2 * (1 + B) * D ^ (3 / 4 : ℝ) * ℓ ^ (1 / 4 : ℝ) := fun y hy =>
    (longLeg (normalizedTwoPoint L β) (normalizedTwoPoint L β) hμ hsum
      (fun x => ⟨hμ x, le_rfl⟩) (len L t ^ 6) B r D 1 ℓ (by positivity) hB hD0 one_pos hℓ0
      hw hsum.tsum_eq.le (fun u hu => H.scaledMu_le ht hN hx u hu) htail y hy).2
  have hconv0 : ∀ y, 0 ≤ latticeConv (normalizedTwoPoint L β) (normalizedTwoPoint L β) y := fun y =>
    tsum_nonneg fun u => mul_nonneg (hμ _) (hμ _)
  have hσ := (hj.2.2.2 x).2.2
  have hav : ∑' v, interaction L v *
      (len L t ^ 6 * latticeConv (normalizedTwoPoint L β) (normalizedTwoPoint L β) (x - v)) ≤
        2 * (1 + B) * D ^ (3 / 4 : ℝ) * ℓ ^ (1 / 4 : ℝ) := by
    refine average_le (fun v => mul_nonneg (by positivity) (hconv0 _)) (by positivity) ?_
    intro v hv
    refine hleg _ ?_
    have h1 := rad_step hv
    have h2 := rad_sub_ge x v
    linarith
  calc scaledSigma L β x = len L t ^ 6 * sigmaLaw L β x := rfl
    _ ≤ len L t ^ 6 * ((flowG L β)⁻¹ * ∑' v : Pt, interaction L v *
          latticeConv (normalizedTwoPoint L β) (normalizedTwoPoint L β) (x - v)) := by
        gcongr
        exact hσ
    _ = (flowG L β)⁻¹ * ∑' v, interaction L v *
      (len L t ^ 6 * latticeConv (normalizedTwoPoint L β) (normalizedTwoPoint L β) (x - v)) := by
        rw [mul_left_comm, ← tsum_mul_left]
        congr 2
        ext v
        ring
    _ ≤ _ := by gcongr

/-- The conclusions of the two profile lemmas used here, at a fixed range. -/
structure Tails (L : ℕ) (a K : ℝ) : Prop where
  ha : 0 < a
  hK : 0 < K
  weak : ∀ᶠ t : ℝ in atTop, WeakBound (len L t ^ 6) (K * (1 + Real.log t) ^ 2)
    (normalizedTwoPoint L (intAt L t))
  mom : ∀ᶠ t : ℝ in atTop,
    (Summable fun x => normalizedTwoPoint L (intAt L t) x * Real.exp (a * rad x / len L t)) ∧
    ∑' x, normalizedTwoPoint L (intAt L t) x * Real.exp (a * rad x / len L t) ≤ K

theorem eventually_tails : ∀ᶠ L : ℕ in atTop, ∃ a K : ℝ, Tails L a K := by
  filter_upwards [expMoment, profiles] with L h1 h2
  obtain ⟨a, C, ha, hC, h1⟩ := h1
  obtain ⟨C', hC', h2⟩ := h2
  refine ⟨a, max C C', ha, lt_max_of_lt_left hC, ?_, ?_⟩
  · filter_upwards [h2] with t ht E
    refine (ht.2.1 E).trans ?_
    have : 0 ≤ ((E.card : ℝ) / len L t ^ 6) ^ (1 / 3 : ℝ) := by
      have : 0 ≤ len L t := Real.sqrt_nonneg _
      positivity
    gcongr
    exact le_max_right _ _
  · filter_upwards [h1] with t ht
    exact ⟨ht.1, ht.2.trans (le_max_left _ _)⟩

/-- Source: `tp:crude`, end of step 2. -/
theorem Clock.deriv_crude {L : ℕ} {βc : ℝ≥0} {cG cS a K : ℝ} (H : Clock L βc cG cS)
    (T : Tails L a K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ N ≥ t, ∀ x : Pt, 6 ≤ rad x →
      3 * Real.sqrt 6 * L < rad x →
      unitFactor L t (rad x) * scaledSigma L (intAt L t) x ≤
        C * supRel L N * t ^ 4 * (rad x / len L t) * Real.exp (-(a / 12) * (rad x / len L t)) := by
  obtain ⟨M, hM, hA⟩ := H.unitFactor_le
  have ha := T.ha
  have hK := T.hK
  have hcG := H.cG_pos
  refine ⟨2 / cG * (2 * (1 + K) * 81) * M ^ (1 / 4 : ℝ) * K ^ (1 / 4 : ℝ), by positivity, ?_⟩
  filter_upwards [hA, H.G_upper, T.weak, T.mom, eventually_ge_atTop 1]
    with t hA hG hw hm ht N hN x hx hx2
  have ht0 : 0 < t := by linarith
  have hl := H.len_pos ht0
  have hAp := H.unitFactor_pos ht0 (by linarith : 2 ≤ rad x)
  have h := H.scaledSigma_le_supRel ht0 hN (by positivity) hK ha hw hm.1 hm.2 x hx hx2
  have hcap := one_le_supRel L N
  have hA1 := (hA (rad x) hx).1
  set A := unitFactor L t (rad x) with hAdef
  set ρ := rad x / len L t with hρ
  have hρ0 : 0 < ρ := by have : 0 < rad x := by linarith
                         positivity
  -- the three factors
  have f1 : A * (81 * supRel L N / A) ^ (3 / 4 : ℝ) ≤ 81 * supRel L N * A ^ (1 / 4 : ℝ) := by
    have e1 : A = A ^ (1 / 4 : ℝ) * A ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hAp]; norm_num
    have hc1 : (81 * supRel L N) ^ (3 / 4 : ℝ) ≤ 81 * supRel L N := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 81 * supRel L N)
        (by norm_num : (3 / 4 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    rw [Real.div_rpow (by positivity) hAp.le]
    calc _ = A ^ (1 / 4 : ℝ) * A ^ (3 / 4 : ℝ) *
          ((81 * supRel L N) ^ (3 / 4 : ℝ) / A ^ (3 / 4 : ℝ)) := by rw [← e1]
      _ = A ^ (1 / 4 : ℝ) * (81 * supRel L N) ^ (3 / 4 : ℝ) := by field_simp
      _ ≤ A ^ (1 / 4 : ℝ) * (81 * supRel L N) := by gcongr
      _ = _ := by ring
  have f2 : A ^ (1 / 4 : ℝ) ≤ M ^ (1 / 4 : ℝ) * t ^ (1 / 84 : ℝ) * ρ := by
    calc A ^ (1 / 4 : ℝ) ≤ (M * t ^ (1 / 21 : ℝ) * ρ ^ 4) ^ (1 / 4 : ℝ) := by gcongr
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hM.le (by positivity),
          ← Real.rpow_mul ht0.le, ← Real.rpow_natCast ρ 4, ← Real.rpow_mul hρ0.le]
        norm_num
  have f3 : (K * Real.exp (-(a / 3) * ρ)) ^ (1 / 4 : ℝ) =
      K ^ (1 / 4 : ℝ) * Real.exp (-(a / 12) * ρ) := by
    rw [Real.mul_rpow hK.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  have f4 : 1 + K * (1 + Real.log t) ^ 2 ≤ (1 + K) * t ^ (2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos ht0
    have h2 := Real.log_nonneg ht
    have h3 : (1 + Real.log t) ^ 2 ≤ t ^ 2 := by gcongr; linarith
    have h4 : 1 ≤ t ^ 2 := one_le_pow₀ ht
    rw [Real.rpow_two]
    nlinarith
  have f5 : t ^ (2 / 7 : ℝ) * t ^ (2 : ℝ) * t ^ (1 / 84 : ℝ) ≤ t ^ 4 := by
    rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have hGi : 0 < (flowG L (intAt L t))⁻¹ := inv_pos.2 hG.1
  have hB0 : 0 ≤ 1 + K * (1 + Real.log t) ^ 2 := by positivity
  calc A * scaledSigma L (intAt L t) x
      ≤ A * ((flowG L (intAt L t))⁻¹ * (2 * (1 + K * (1 + Real.log t) ^ 2) *
        (81 * supRel L N / A) ^ (3 / 4 : ℝ) * (K * Real.exp (-(a / 3) * ρ)) ^ (1 / 4 : ℝ))) := by
        gcongr
    _ = (flowG L (intAt L t))⁻¹ * (2 * (1 + K * (1 + Real.log t) ^ 2)) *
        (A * (81 * supRel L N / A) ^ (3 / 4 : ℝ)) *
          (K ^ (1 / 4 : ℝ) * Real.exp (-(a / 12) * ρ)) := by
        rw [f3]; ring
    _ ≤ (2 / cG * t ^ (2 / 7 : ℝ)) * (2 * ((1 + K) * t ^ (2 : ℝ))) *
        (81 * supRel L N * (M ^ (1 / 4 : ℝ) * t ^ (1 / 84 : ℝ) * ρ)) *
          (K ^ (1 / 4 : ℝ) * Real.exp (-(a / 12) * ρ)) := by
        have f12 := f1.trans (mul_le_mul_of_nonneg_left f2 (by positivity))
        have hG2 := hG.2
        gcongr
    _ = 2 / cG * (2 * (1 + K) * 81) * M ^ (1 / 4 : ℝ) * K ^ (1 / 4 : ℝ) * supRel L N *
        (t ^ (2 / 7 : ℝ) * t ^ (2 : ℝ) * t ^ (1 / 84 : ℝ)) * ρ * Real.exp (-(a / 12) * ρ) := by
        ring
    _ ≤ _ := by gcongr

end Z6.TwoPoint.Main
end
