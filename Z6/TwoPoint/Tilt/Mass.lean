module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Tilt.Attach

/-!
# Absolute sums over shapes and displacements
-/

public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Classical

namespace Z6.TwoPoint.Tilt

/-- The volume-biased mass of a finite shape. -/
@[expose] noncomputable def qw (L : ℕ) (β : ℝ≥0) (A : Finset Pt) : ℝ :=
  (percolationMeasure L β {ω | cluster ω 0 = (A : Shape)}).toReal * A.card / chiReal L β

/-- Exponential weight of the absolute projection. -/
@[expose] noncomputable def wt (i : Fin 6) (ξ b : ℝ) (x : Pt) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (b * |(x i : ℝ) / ξ|))

/-- The complex exponential mark, `z` in units of the inverse length. -/
@[expose] noncomputable def Xz (i : Fin 6) (ξ : ℝ) (z : ℂ) (A : Finset Pt) : ℂ :=
  (A.card : ℂ)⁻¹ * ∑ u ∈ A, Complex.exp (Complex.I * ((u i / ξ : ℝ) : ℂ) * z)

/-- The summand of the row, indexed by a shape `A`, a site of `A` and a displacement: a weight `φ`
of the shape times its volume-biased mass times a rate `r`. -/
@[expose] noncomputable def cf (L : ℕ) (β : ℝ≥0) (φ : Finset Pt → ℂ) (r : Finset Pt → Pt → ℝ)
    (p : Finset Pt × Pt × Pt) : ℂ :=
  φ p.1 * ((qw L β p.1 * ((if p.2.1 ∈ p.1 then (p.1.card : ℝ)⁻¹ else 0) * r p.1 p.2.2) : ℝ) : ℂ)

/-- The frequency attached to a summand `cf`: the difference of the rescaled coordinates. -/
@[expose] noncomputable def tf (i : Fin 6) (ξ : ℝ) (p : Finset Pt × Pt × Pt) : ℝ :=
  (p.2.2 i : ℝ) / ξ - (p.2.1 i : ℝ) / ξ

theorem ofReal_chi {L : ℕ} {β : ℝ≥0} (hβ : Subcritical L β) :
    ENNReal.ofReal (chiReal L β) = susceptibility L β := by
  rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]

theorem qw_nonneg {L : ℕ} {β : ℝ≥0} (hβ : Subcritical L β) (A : Finset Pt) : 0 ≤ qw L β A :=
  div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) (chi_pos hβ).le

theorem qw_empty (L : ℕ) (β : ℝ≥0) : qw L β ∅ = 0 := by simp [qw]

theorem vb_sum {L : ℕ} {β : ℝ≥0} (hβ : Subcritical L β) (F : Shape → ℝ≥0∞) :
    volumeBiased L β F = ∑' A : Finset Pt, ENNReal.ofReal (qw L β A) * F A := by
  rw [volumeBiased, lintegral_comp_cluster_eq_tsum hβ (fun A => (A.encard : ℝ≥0∞) * F A),
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  rw [qw, ENNReal.ofReal_div_of_pos (chi_pos hβ), ofReal_chi hβ,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_natCast, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, div_eq_mul_inv]
  ring

theorem real_of_ennreal {ι : Type*} {f : ι → ℝ} (hf : ∀ x, 0 ≤ f x) {M : ℝ} (hM : 0 ≤ M)
    (h : (∑' x, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal M) : Summable f ∧ (∑' x, f x) ≤ M := by
  have hne : (∑' x, ENNReal.ofReal (f x)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs : Summable f := (ENNReal.summable_toReal hne).congr fun x => ENNReal.toReal_ofReal (hf x)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hs] at h
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 h

variable {L : ℕ} {β : ℝ≥0} {i : Fin 6} {ξ b κ : ℝ} {φ : Finset Pt → ℂ} {r : Finset Pt → Pt → ℝ}

theorem cf_bound (hβ : Subcritical L β) (hφ : ∀ A, ‖φ A‖ ≤ 1) (hr : ∀ A y, 0 ≤ r A y) (hκ : 0 ≤ κ)
    (H : ∀ A : Finset Pt, ∀ u ∈ A, (∑' y, ENNReal.ofReal (r A y) * wt i ξ b (y - u)) ≤
      ENNReal.ofReal κ * ((A.card : ℝ≥0∞)⁻¹ * ∑ a ∈ A, wt i ξ b (a - u)))
    (hm : (∑' x, twoPoint L β x * wt i ξ b x) ≤ ENNReal.ofReal (4 * chiReal L β)) :
    Summable (fun p => ‖cf L β φ r p‖ * Real.exp (b * |tf i ξ p|)) ∧
    (∑' p, ‖cf L β φ r p‖ * Real.exp (b * |tf i ξ p|)) ≤ 4 * κ := by
  refine real_of_ennreal (fun p => by positivity) (by positivity) ?_
  have hterm (A : Finset Pt) (u y : Pt) :
      ENNReal.ofReal (‖cf L β φ r (A, u, y)‖ * Real.exp (b * |tf i ξ (A, u, y)|)) ≤
        ENNReal.ofReal (qw L β A) * (if u ∈ A then (A.card : ℝ≥0∞)⁻¹ *
          (ENNReal.ofReal (r A y) * wt i ξ b (y - u)) else 0) := by
    by_cases hu : u ∈ A
    · have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨u, hu⟩
      have h1 : ‖cf L β φ r (A, u, y)‖ ≤ qw L β A * ((A.card : ℝ)⁻¹ * r A y) := by
        have h0 : 0 ≤ qw L β A * ((A.card : ℝ)⁻¹ * r A y) :=
          mul_nonneg (qw_nonneg hβ A) (mul_nonneg (by positivity) (hr A y))
        rw [cf, norm_mul, Complex.norm_real]
        simp only [hu, ite_true]
        rw [Real.norm_of_nonneg h0]
        exact mul_le_of_le_one_left h0 (hφ A)
      have h2 : tf i ξ (A, u, y) = ((y - u) i : ℝ) / ξ := by
        simp only [tf, Pi.sub_apply]; push_cast; ring
      rw [ite_eq_left hu, wt, ← h2]
      calc _ ≤ ENNReal.ofReal (qw L β A * ((A.card : ℝ)⁻¹ * r A y) *
            Real.exp (b * |tf i ξ (A, u, y)|)) := by gcongr
        _ = _ := by
          rw [ENNReal.ofReal_mul (mul_nonneg (qw_nonneg hβ A) (mul_nonneg (by positivity)
            (hr A y))), ENNReal.ofReal_mul (qw_nonneg hβ A), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]
          ring
    · simp [cf, hu]
  calc _ ≤ ∑' A : Finset Pt, ∑' u : Pt, ∑' y : Pt, ENNReal.ofReal (qw L β A) *
          (if u ∈ A then (A.card : ℝ≥0∞)⁻¹ *
            (ENNReal.ofReal (r A y) * wt i ξ b (y - u)) else 0) := by
        rw [tsum_prod']
        refine tsum_le_tsum fun A => ?_
        rw [tsum_prod']
        exact tsum_le_tsum fun u => tsum_le_tsum fun y => hterm A u y
    _ ≤ ∑' A : Finset Pt, ENNReal.ofReal κ * (ENNReal.ofReal (qw L β A) *
          ((A.card : ℝ≥0∞)⁻¹ * ∑ u ∈ A, (A.card : ℝ≥0∞)⁻¹ * ∑ a ∈ A, wt i ξ b (a - u))) := by
        refine tsum_le_tsum fun A => ?_
        have h3 (u : Pt) : (∑' y : Pt, ENNReal.ofReal (qw L β A) *
            (if u ∈ A then (A.card : ℝ≥0∞)⁻¹ *
              (ENNReal.ofReal (r A y) * wt i ξ b (y - u)) else 0)) ≤
            if u ∈ A then ENNReal.ofReal (qw L β A) * ((A.card : ℝ≥0∞)⁻¹ *
              (ENNReal.ofReal κ * ((A.card : ℝ≥0∞)⁻¹ * ∑ a ∈ A, wt i ξ b (a - u)))) else 0 := by
          by_cases hu : u ∈ A
          · simp only [hu, ite_true, ENNReal.tsum_mul_left]
            gcongr
            exact H A u hu
          · simp [hu]
        refine (tsum_le_tsum h3).trans (le_of_eq ?_)
        rw [tsum_eq_sum (s := A) fun u hu => ite_eq_right hu, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [ite_eq_left hu]
        ring
    _ = ENNReal.ofReal κ * ((∑' x, twoPoint L β x * wt i ξ b x) / susceptibility L β) := by
        rw [ENNReal.tsum_mul_left, ← reroot_pair hβ, vb_sum hβ]
        congr 1
        refine tsum_congr fun A => ?_
        rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
        congr 2
        rw [Finset.tsum_subtype' A fun u => (A.card : ℝ≥0∞)⁻¹ *
          ∑' w : ((A : Shape) : Set Pt), wt i ξ b ((w : Pt) - u)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.tsum_subtype' A fun w => wt i ξ b (w - u)]
    _ ≤ ENNReal.ofReal κ * (ENNReal.ofReal (4 * chiReal L β) / susceptibility L β) := by gcongr
    _ = ENNReal.ofReal (4 * κ) := by
        rw [← ofReal_chi hβ, ← ENNReal.ofReal_div_of_pos (chi_pos hβ), ← ENNReal.ofReal_mul hκ,
          mul_div_cancel_right₀ _ (chi_pos hβ).ne', mul_comm]

theorem norm_exp_le {t : ℝ} {z : ℂ} (hz : ‖z‖ ≤ b) :
    ‖Complex.exp (Complex.I * (t : ℂ) * z)‖ ≤ Real.exp (b * |t|) := by
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  gcongr

/-- Sum the displacements for each shape first. -/
theorem cf_hasSum (hs : Summable (fun p => ‖cf L β φ r p‖ * Real.exp (b * |tf i ξ p|)))
    {z : ℂ} (hz : ‖z‖ ≤ b) :
    HasSum (fun A : Finset Pt => φ A * ((qw L β A : ℂ) * (Xz i ξ (-z) A *
        ∑' y : Pt, (r A y : ℂ) * Complex.exp (Complex.I * ((y i / ξ : ℝ) : ℂ) * z))))
      (∑' p, cf L β φ r p * Complex.exp (Complex.I * tf i ξ p * z)) := by
  have hsum : Summable fun p => cf L β φ r p * Complex.exp (Complex.I * tf i ξ p * z) := by
    refine Summable.of_norm_bounded hs fun p => ?_
    rw [norm_mul]
    gcongr
    exact norm_exp_le hz
  refine hsum.hasSum.prod_fiberwise fun A => ?_
  have hA := hsum.prod_factor A
  convert hA.hasSum using 1
  rw [hA.tsum_prod]
  have h1 (u : Pt) : (∑' y, cf L β φ r (A, u, y) * Complex.exp (Complex.I * tf i ξ (A, u, y) * z)) =
      if u ∈ A then φ A * ((qw L β A : ℂ) * ((A.card : ℂ)⁻¹ *
        Complex.exp (Complex.I * ((u i / ξ : ℝ) : ℂ) * (-z)) *
        ∑' y : Pt, (r A y : ℂ) * Complex.exp (Complex.I * ((y i / ξ : ℝ) : ℂ) * z))) else 0 := by
    by_cases hu : u ∈ A
    · rw [ite_eq_left hu, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun y => ?_
      have h2 : Complex.exp (Complex.I * tf i ξ (A, u, y) * z) =
          Complex.exp (Complex.I * ((u i / ξ : ℝ) : ℂ) * (-z)) *
            Complex.exp (Complex.I * ((y i / ξ : ℝ) : ℂ) * z) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [tf]
        push_cast
        ring
      rw [h2]
      simp only [cf, hu, ite_true]
      push_cast
      ring
    · simp [cf, hu]
  simp_rw [h1]
  rw [tsum_eq_sum (s := A) fun u hu => ite_eq_right hu, Xz, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u hu => (ite_eq_left hu).symm

/-- Both signed exponentials pay for the absolute projection. -/
theorem abs_mass (hβ : Subcritical L β) {A₀ : ℝ} (hbA : b ≤ A₀)
    (hs : Summable (tilted L β i (A₀ / ξ))) (h2 : (∑' x, tilted L β i (A₀ / ξ) x) ≤ 2) :
    (∑' x, twoPoint L β x * wt i ξ b x) ≤ ENNReal.ofReal (4 * chiReal L β) := by
  have hχ := chi_pos hβ
  have hnn (x : Pt) : 0 ≤ tilted L β i (A₀ / ξ) x :=
    mul_nonneg (normalizedTwoPoint_nonneg L β x) (Real.exp_pos _).le
  have hneg : Summable fun x => tilted L β i (A₀ / ξ) (-x) := (Equiv.neg Pt).summable_iff.2 hs
  have hle (x : Pt) : twoPoint L β x * wt i ξ b x ≤ ENNReal.ofReal (chiReal L β *
      (tilted L β i (A₀ / ξ) x + tilted L β i (A₀ / ξ) (-x))) := by
    have h3 : twoPoint L β x = ENNReal.ofReal (chiReal L β * normalizedTwoPoint L β x) := by
      rw [normalizedTwoPoint, mul_div_cancel₀ _ hχ.ne',
        ENNReal.ofReal_toReal (twoPoint_ne_top L β x)]
    rw [h3, wt, ← ENNReal.ofReal_mul (mul_nonneg hχ.le (normalizedTwoPoint_nonneg L β x))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [tilted, tilted, normalizedTwoPoint_neg, ← mul_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (normalizedTwoPoint_nonneg L β x)) hχ.le
    have h4 : b * |(x i : ℝ) / ξ| ≤ |A₀ / ξ * x i| := by
      rcases le_or_gt 0 b with hb | hb
      · rw [show A₀ / ξ * (x i : ℝ) = A₀ * ((x i : ℝ) / ξ) by ring, abs_mul]
        gcongr
        exact hbA.trans (le_abs_self _)
      · exact (mul_nonpos_of_nonpos_of_nonneg hb.le (abs_nonneg _)).trans (abs_nonneg _)
    have h5 := Real.exp_le_exp.2 h4
    simp only [expWeight, Pi.neg_apply]
    rcases abs_cases (A₀ / ξ * (x i : ℝ)) with h | h
    · rw [h.1] at h5; exact h5.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [h.1] at h5
      refine h5.trans ((le_of_eq ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le))
      push_cast
      ring_nf
  refine (tsum_le_tsum hle).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg hχ.le (add_nonneg (hnn x) (hnn (-x))))
    ((hs.add hneg).mul_left _), tsum_mul_left, hs.tsum_add hneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : (∑' x, tilted L β i (A₀ / ξ) (-x)) = ∑' x, tilted L β i (A₀ / ξ) x :=
    (Equiv.neg Pt).tsum_eq _
  rw [h6]
  nlinarith

end Z6.TwoPoint.Tilt
end
