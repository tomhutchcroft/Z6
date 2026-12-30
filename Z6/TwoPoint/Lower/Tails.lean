module

public import Z6.TwoPoint.Defs

/-!
# The integrable envelope
Source: `tp:tails`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set
open scoped NNReal ENNReal Topology

namespace Z6.TwoPoint.Lower

/-- A power times a decaying exponential is bounded on the half line. -/
theorem exists_pow_mul_exp_le (p k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 1 ≤ z → z ^ p * Real.exp (-k * z) ≤ C := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p k hk).eventually
    (Iio_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨max 1 ((max 1 N) ^ |p|), by positivity, fun z hz => ?_⟩
  by_cases hzN : N ≤ z
  · exact (hN z hzN).le.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have h1 : Real.exp (-k * z) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have h2 : z ^ p ≤ z ^ |p| := Real.rpow_le_rpow_of_exponent_le hz (le_abs_self p)
    have h3 : z ^ |p| ≤ (max 1 N) ^ |p| :=
      Real.rpow_le_rpow (by linarith) ((not_le.1 hzN).le.trans (le_max_right _ _)) (abs_nonneg p)
    have h4 : 0 ≤ z ^ p := Real.rpow_nonneg (by linarith) p
    calc z ^ p * Real.exp (-k * z) ≤ z ^ p * 1 := by gcongr
      _ ≤ _ := by linarith

/-- Source: `tp:tails` `eq:tp-min`. -/
theorem min_le_envelope (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    let η := b / (2*(4+b))
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧ ∀ t ≥ (1 : ℝ), ∀ z : ℝ, 0 < z →
      min (t^4*z*Real.exp (-c*z)) (t^(-b)*(1+z^4)) ≤
        C * t^(-(b/2)) * envelope η k z := by
  intro η
  have hη : 0 < η := by positivity
  have hη1 : η < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hηb : 4 * η + -b * (1 - η) = -(b / 2) := by
    simp only [η]; field_simp; ring
  obtain ⟨C, hC, hCz⟩ := exists_pow_mul_exp_le 4 (c * η / 2) (by positivity)
  refine ⟨2 * (1 + C), c * η / 2, by positivity, by positivity, fun t ht z hz => ?_⟩
  have ht0 : 0 < t := by linarith
  set x := t^4*z*Real.exp (-c*z) with hx
  set y := t^(-b)*(1+z^4) with hy
  have hx0 : 0 < x := by positivity
  have hy0 : 0 < y := by positivity
  have h1 : min x y ≤ x ^ η * y ^ (1 - η) := by
    have hm : 0 < min x y := lt_min hx0 hy0
    calc min x y = min x y ^ η * min x y ^ (1 - η) := by
          rw [← Real.rpow_add hm]; simp
      _ ≤ _ := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
  have hxe : x ^ η = t ^ (4 * η) * z ^ η * Real.exp (-(c * η) * z) := by
    rw [hx, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hz.le,
      ← Real.exp_mul, ← Real.rpow_natCast t 4, ← Real.rpow_mul ht0.le]
    push_cast
    congr 2
    ring
  have hye : y ^ (1 - η) ≤ t ^ (-b * (1 - η)) * (1 + z ^ 4) := by
    rw [hy, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht0.le]
    gcongr
    have : (1 + z ^ 4) ^ (1 - η) ≤ (1 + z ^ 4) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [pow_pos hz 4]) (by linarith)
    simpa using this
  have hz4 : (1 + z ^ 4) * Real.exp (-(c * η / 2) * z) ≤ 2 * (1 + C) := by
    have he : Real.exp (-(c * η / 2) * z) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 < c * η / 2 * z := by positivity
      linarith
    have he0 := Real.exp_pos (-(c * η / 2) * z)
    rcases le_total 1 z with h | h
    · have := hCz z h
      have e4 : z ^ (4 : ℝ) = z ^ 4 := by exact_mod_cast Real.rpow_natCast z 4
      rw [e4] at this
      nlinarith
    · have : z ^ 4 ≤ 1 := pow_le_one₀ hz.le h
      nlinarith
  have hsplit : Real.exp (-(c * η) * z) =
      Real.exp (-(c * η / 2) * z) * Real.exp (-(c * η / 2) * z) := by
    rw [← Real.exp_add]; congr 1; ring
  calc min x y ≤ x ^ η * y ^ (1 - η) := h1
    _ ≤ (t ^ (4 * η) * z ^ η * Real.exp (-(c * η) * z)) * (t ^ (-b * (1 - η)) * (1 + z ^ 4)) := by
        rw [hxe]; gcongr
    _ = (t ^ (4 * η) * t ^ (-b * (1 - η))) * (z ^ η * Real.exp (-(c * η / 2) * z)) *
          ((1 + z ^ 4) * Real.exp (-(c * η / 2) * z)) := by rw [hsplit]; ring
    _ ≤ (t ^ (4 * η) * t ^ (-b * (1 - η))) * (z ^ η * Real.exp (-(c * η / 2) * z)) *
          (2 * (1 + C)) := by gcongr
    _ = _ := by
        rw [← Real.rpow_add ht0, hηb, envelope]; ring

/-- Source: `tp:tails` `eq:tp-integrable`. -/
theorem integral_envelope_le (η k : ℝ) (hη : 0 < η) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a u : ℝ) (ρ : ℝ → ℝ), a ≤ u →
      (∀ t ∈ Icc a u, 0 < ρ t ∧ ContDiffAt ℝ 1 ρ t ∧
        deriv (fun s => Real.log (ρ s)) t ≤ -(1/3 : ℝ)) →
      (∫ t in a..u, envelope η k (ρ t)) ≤
        C * min ((ρ a)^η) (Real.exp (-k * ρ u / 2)) := by
  obtain ⟨B, hB, hBz⟩ := exists_pow_mul_exp_le (2 * η) (k / 2) (by positivity)
  refine ⟨3 / η * (4 + 4 * B), by positivity, fun a u ρ hau h => ?_⟩
  -- the derivative of a power of `ρ`
  have hder : ∀ t ∈ Icc a u, ∃ q : ℝ, η / 3 * ρ t ^ η ≤ -q ∧
      HasDerivAt (fun s => ρ s ^ η) q t := by
    intro t ht
    obtain ⟨h0, hc, hd⟩ := h t ht
    have h1 := (hc.differentiableAt one_ne_zero).hasDerivAt
    have h2 := (h1.log h0.ne').deriv
    rw [h2] at hd
    refine ⟨deriv ρ t * η * ρ t ^ (η - 1), ?_, h1.rpow_const (Or.inl h0.ne')⟩
    have e : ρ t ^ (η - 1) = ρ t ^ η / ρ t := by rw [Real.rpow_sub h0, Real.rpow_one]
    rw [e]
    have hp : 0 < ρ t ^ η := Real.rpow_pos_of_pos h0 η
    have : deriv ρ t * η * (ρ t ^ η / ρ t) = deriv ρ t / ρ t * (η * ρ t ^ η) := by ring
    rw [this]
    nlinarith [mul_pos hη hp]
  have hcont : ContinuousOn ρ (Icc a u) := fun t ht =>
    ((h t ht).2.1.continuousAt).continuousWithinAt
  have hpc : ContinuousOn (fun s => ρ s ^ η) (Icc a u) := fun t ht => by
    obtain ⟨q, -, hq⟩ := hder t ht
    exact hq.continuousAt.continuousWithinAt
  have hec : ContinuousOn (fun s => envelope η k (ρ s)) (Icc a u) := by
    unfold envelope
    exact hpc.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont))
  have hanti : ∀ t ∈ Icc a u, ρ u ≤ ρ t := by
    have hm : AntitoneOn (fun s => ρ s ^ η) (Icc a u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a u) hpc ?_ ?_
      · intro t ht
        obtain ⟨q, -, hq⟩ := hder t (interior_subset ht)
        exact hq.differentiableAt.differentiableWithinAt
      · intro t ht
        obtain ⟨q, hq1, hq⟩ := hder t (interior_subset ht)
        rw [hq.deriv]
        have : 0 < ρ t ^ η := Real.rpow_pos_of_pos (h t (interior_subset ht)).1 η
        nlinarith [mul_pos hη this]
    intro t ht
    have := hm ht (right_mem_Icc.2 hau) ht.2
    exact (Real.rpow_le_rpow_iff (h u (right_mem_Icc.2 hau)).1.le (h t ht).1.le hη).1 this
  have hu0 := (h u (right_mem_Icc.2 hau)).1
  have ha0 := (h a (left_mem_Icc.2 hau)).1
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · -- small arguments
    have key : (∫ t in a..u, envelope η k (ρ t)) ≤
        (-(3 / η) * ρ u ^ η) - (-(3 / η) * ρ a ^ η) := by
      choose! q hq1 hq using hder
      refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
        (g := fun s => -(3 / η) * ρ s ^ η) (g' := fun s => -(3 / η) * q s) hau
        (continuousOn_const.mul hpc)
        (fun t ht => ((hq t (Ioo_subset_Icc_self ht)).const_mul _).hasDerivWithinAt)
        hec.integrableOn_Icc fun t ht => ?_
      have ht' := Ioo_subset_Icc_self ht
      have h1 := hq1 t ht'
      have h0 := (h t ht').1
      have he : envelope η k (ρ t) ≤ ρ t ^ η := by
        unfold envelope
        have : Real.exp (-k * ρ t) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith
        exact mul_le_of_le_one_right (Real.rpow_nonneg h0.le η) this
      calc _ ≤ ρ t ^ η := he
        _ = 3 / η * (η / 3 * ρ t ^ η) := by field_simp
        _ ≤ 3 / η * (- q t) := by gcongr
        _ = _ := by ring
    have h1 : 0 < ρ u ^ η := Real.rpow_pos_of_pos hu0 η
    have h2 : 0 < ρ a ^ η := Real.rpow_pos_of_pos ha0 η
    have h3 : 0 < 3 / η := by positivity
    calc _ ≤ _ := key
      _ ≤ 3 / η * 1 * ρ a ^ η := by nlinarith [mul_pos h3 h1]
      _ ≤ _ := by gcongr; linarith
  · -- large arguments
    set E := Real.exp (-k * ρ u / 2) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have key : (∫ t in a..u, envelope η k (ρ t)) ≤
        (3 / η * (4 + 4 * B) * E * (1 + ρ u ^ η)⁻¹) -
          (3 / η * (4 + 4 * B) * E * (1 + ρ a ^ η)⁻¹) := by
      choose! q hq1 hq using hder
      have hpos : ∀ t ∈ Icc a u, 0 < 1 + ρ t ^ η := fun t ht => by
        have := Real.rpow_pos_of_pos (h t ht).1 η
        linarith
      refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
        (g := fun s => 3 / η * (4 + 4 * B) * E * (1 + ρ s ^ η)⁻¹)
        (g' := fun s => 3 / η * (4 + 4 * B) * E * (-(q s) / (1 + ρ s ^ η) ^ 2)) hau
        (continuousOn_const.mul ((continuousOn_const.add hpc).inv₀ fun t ht => (hpos t ht).ne'))
        (fun t ht => ((((hq t (Ioo_subset_Icc_self ht)).const_add 1).fun_inv
          (hpos t (Ioo_subset_Icc_self ht)).ne').const_mul _).hasDerivWithinAt)
        hec.integrableOn_Icc fun t ht => ?_
      have ht' := Ioo_subset_Icc_self ht
      have h1 := hq1 t ht'
      have h0 := (h t ht').1
      set P := ρ t ^ η with hP
      have hP0 : 0 < P := Real.rpow_pos_of_pos h0 η
      have hexp : Real.exp (-k * ρ t) ≤ E * Real.exp (-(k/2) * ρ t) := by
        rw [hE, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [hanti t ht']
      have hsq : (1 + P) ^ 2 * Real.exp (-(k/2) * ρ t) ≤ 4 + 4 * B := by
        have he : Real.exp (-(k/2) * ρ t) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith
        have he0 := Real.exp_pos (-(k/2) * ρ t)
        rcases le_total 1 (ρ t) with hr | hr
        · have h2 := hBz _ hr
          have e2 : ρ t ^ (2 * η) = P ^ 2 := by
            rw [mul_comm, Real.rpow_mul h0.le, hP]; exact_mod_cast Real.rpow_natCast _ 2
          rw [e2] at h2
          nlinarith [mul_nonneg (sq_nonneg (P - 1)) he0.le]
        · have : P ≤ 1 := Real.rpow_le_one h0.le hr hη.le
          nlinarith [mul_nonneg hP0.le he0.le]
      have hP2 : 0 < (1 + P) ^ 2 := by positivity
      calc envelope η k (ρ t) = P * Real.exp (-k * ρ t) := rfl
        _ ≤ P * (E * Real.exp (-(k/2) * ρ t)) := by gcongr
        _ = E * P * ((1 + P) ^ 2 * Real.exp (-(k/2) * ρ t)) / (1 + P) ^ 2 := by
            field_simp
        _ ≤ E * P * (4 + 4 * B) / (1 + P) ^ 2 := by gcongr
        _ = 3 / η * (4 + 4 * B) * E * ((η / 3 * P) / (1 + P) ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    have h1 : 0 < ρ u ^ η := Real.rpow_pos_of_pos hu0 η
    have h2 : 0 < ρ a ^ η := Real.rpow_pos_of_pos ha0 η
    have h3 : (1 + ρ u ^ η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h4 : 0 ≤ (1 + ρ a ^ η)⁻¹ := by positivity
    have h5 : 0 < 3 / η * (4 + 4 * B) * E := by positivity
    calc _ ≤ _ := key
      _ ≤ 3 / η * (4 + 4 * B) * E * 1 - 0 := by gcongr; positivity
      _ = _ := by ring

end Z6.TwoPoint.Lower
end
