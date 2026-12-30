module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.EntryItems

/-! # Analytic identities for the one-coordinate cycle transform -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary726

abbrev Frequency := EuclideanSpace ℝ (Fin 6)

theorem psi_nonneg (w : Frequency) : 0 ≤ profilePsi w := by
  unfold profilePsi
  positivity

private theorem psi_le_one (w : Frequency) : profilePsi w ≤ 1 := by
  unfold profilePsi
  apply (div_le_one (by positivity)).2
  exact le_add_of_nonneg_right (by positivity)

theorem psi_measurable : Measurable profilePsi := by
  unfold profilePsi
  fun_prop

theorem clock_parameter {n u : ℝ} (hn : 1 ≤ n) (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) :
    let z := n * (1 - Real.exp (-u / n))
    z ∈ Set.Icc (u / 2) u ∧ |z - u| ≤ u ^ 2 / n ∧
      ∀ j : ℕ, Real.exp (-u * scaledClock n j) = clockTest n z j := by
  intro z
  have hn₀ : 0 < n := by linarith
  let x := u / n
  have hx : 0 ≤ x := div_nonneg hu hn₀.le
  have hx' : x ≤ 1 / 2 := (div_le_iff₀ hn₀).2 (by linarith)
  have hnx : n * x = u := by dsimp [x]; field_simp [hn₀.ne']
  have hupper : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have hrem := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rw [abs_neg, abs_of_nonneg hx]; linarith)
  rw [neg_sq] at hrem
  have hlower : x / 2 ≤ 1 - Real.exp (-x) := by
    nlinarith only [(abs_le.mp hrem).2, mul_nonneg hx (sub_nonneg.mpr hx')]
  have hz : z = n * (1 - Real.exp (-x)) := by dsimp [z, x]; rw [neg_div]
  have hdiff : z - u = -(n * (Real.exp (-x) - 1 - -x)) := by rw [hz, ← hnx]; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hz, ← hnx, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hlower hn₀.le
  · rw [hz, ← hnx]
    exact mul_le_mul_of_nonneg_left hupper hn₀.le
  · rw [hdiff, abs_neg, abs_mul, abs_of_pos hn₀]
    calc
      _ ≤ n * x ^ 2 := mul_le_mul_of_nonneg_left hrem hn₀.le
      _ = u ^ 2 / n := by dsimp [x]; field_simp [hn₀.ne']
  · intro j
    have hbase : 1 - z / n = Real.exp (-x) := by rw [hz]; field_simp [hn₀.ne']; ring
    change Real.exp (-u * ((j : ℝ) / n)) = (1 - z / n) ^ j
    rw [hbase, ← Real.exp_nat_mul]
    congr 1
    dsimp [x]
    ring

theorem kernel_bounds {z r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) :
    0 ≤ clockRadialKernel z r ∧ clockRadialKernel z r ≤ 1 := by
  change 0 ≤ (1 + z * r)⁻¹ ∧ (1 + z * r)⁻¹ ≤ 1
  have h : 1 ≤ 1 + z * r := le_add_of_nonneg_right (mul_nonneg hz hr)
  exact ⟨by positivity, inv_le_one_of_one_le₀ h⟩

private theorem exp_laplace {t : ℝ} (ht : 0 ≤ t) :
    (∫ x : ℝ, Real.exp (-t * (x.toNNReal : ℝ)) ∂ProbabilityTheory.expMeasure 1) = (1 + t)⁻¹ := by
  let f := ProbabilityTheory.exponentialPDFReal 1
  have hf : Measurable (fun x => (f x).toNNReal) :=
    (ProbabilityTheory.measurable_exponentialPDFReal 1).real_toNNReal
  have hmeasure : ProbabilityTheory.expMeasure 1 = volume.withDensity (fun x => ↑(f x).toNNReal) := by
    rfl
  rw [hmeasure, integral_withDensity_eq_integral_smul hf]
  have heq : (fun x : ℝ => (f x).toNNReal • Real.exp (-t * (x.toNNReal : ℝ))) =
      (Set.Ici 0).indicator (fun x => Real.exp (-(1 + t) * x)) := by
    funext x
    have hp : f x = if 0 ≤ x then Real.exp (-x) else 0 := by
      unfold f ProbabilityTheory.exponentialPDFReal ProbabilityTheory.gammaPDFReal
      simp [Real.Gamma_one]
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx)]
      change (↑(f x).toNNReal : ℝ) * _ = _
      rw [hp, ite_eq_left hx, Real.coe_toNNReal _ (Real.exp_nonneg _), Real.coe_toNNReal _ hx, ← Real.exp_add]
      congr 1
      ring
    · simp [hp, hx]
  rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (by linarith : -(1 + t) < 0) 0]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

private theorem bounded_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x)
    (h₁ : ∀ x, f x ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h₀ x)]; exact h₁ x)

theorem model_transform {d : ℕ} (ν : Measure Frequency) (i : Fin d) {u C : ℝ}
    (hu : 0 ≤ u) :
    let μ := Measure.pi fun _ : Fin d => ProbabilityTheory.expMeasure 1
    let f := fun p : Frequency × (Fin d → ℝ) => fun j => (profilePsi p.1 * p.2 j).toNNReal
    let π := (ν.prod μ).map f
    (∫⁻ v, ENNReal.ofReal (1 + ∑ j, (v j : ℝ) ^ 3) ∂π) ≤ ENNReal.ofReal C →
    Integrable (fun v => Real.exp (-u * v i)) π ∧
      (∫ v, Real.exp (-u * v i) ∂π) = ∫ w, clockRadialKernel u (profilePsi w) ∂ν ∧
      ν Set.univ ≤ ENNReal.ofReal C := by
  intro μ f π hmass
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hf : Measurable f := by
    dsimp only [f]
    apply Measurable.of_eval
    intro j
    exact ((psi_measurable.comp measurable_fst).mul
      ((measurable_pi_apply (X := fun _ : Fin d => ℝ) j).comp measurable_snd)).real_toNNReal
  have hm : π Set.univ = ν Set.univ := by
    rw [show π = (ν.prod μ).map f from rfl, Measure.map_apply hf MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod]
    simp [μ]
  have hπ : π Set.univ ≤ ENNReal.ofReal C := by
    refine le_trans ?_ hmass
    rw [← lintegral_one]
    exact lintegral_mono fun v => by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
  have : IsFiniteMeasure ν := ⟨(hm ▸ hπ).trans_lt ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure π := ⟨hπ.trans_lt ENNReal.ofReal_lt_top⟩
  let F := fun v : Fin d → ℝ≥0 => Real.exp (-u * v i)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hF₀ v : 0 ≤ F v := Real.exp_nonneg _
  have hF₁ v : F v ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (NNReal.coe_nonneg _))
  refine ⟨bounded_integrable hF hF₀ hF₁, ?_, hm ▸ hπ⟩
  rw [show π = (ν.prod μ).map f from rfl, integral_map hf.aemeasurable hF.aestronglyMeasurable]
  change (∫ x, (F ∘ f) x ∂ν.prod μ) = _
  rw [integral_prod _ (bounded_integrable (hF.comp hf) (fun p => hF₀ (f p)) (fun p => hF₁ (f p)))]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have he (x : ℝ) : ((profilePsi w * x).toNNReal : ℝ) = profilePsi w * (x.toNNReal : ℝ) := by
    rw [Real.toNNReal_mul (psi_nonneg w)]
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (psi_nonneg w)]
  simp only [Function.comp_apply, F, f, he, ← mul_assoc]
  let φ := fun x : ℝ => Real.exp ((-u * profilePsi w) * (x.toNNReal : ℝ))
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  change (∫ v, φ (v i) ∂μ) = _
  have hp := measurePreserving_eval (fun _ : Fin d => ProbabilityTheory.expMeasure 1) i
  rw [← integral_map hp.measurable.aemeasurable (f := φ) hφ.aestronglyMeasurable, hp.map_eq]
  simpa only [φ, neg_mul, clockRadialKernel, RCLike.ofReal_real_eq_id, id_eq] using exp_laplace (mul_nonneg hu (psi_nonneg w))

theorem kernel_integral_error (ν : Measure Frequency) [IsFiniteMeasure ν]
    {z u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u) :
    |(∫ w, clockRadialKernel z (profilePsi w) ∂ν) -
      (∫ w, clockRadialKernel u (profilePsi w) ∂ν)| ≤ |z - u| * (ν Set.univ).toReal := by
  have hi (v : ℝ) (hv : 0 ≤ v) : Integrable (fun w => clockRadialKernel v (profilePsi w)) ν :=
    bounded_integrable (by
      change Measurable (fun w => (1 + v * profilePsi w)⁻¹)
      exact (measurable_const.add (measurable_const.mul psi_measurable)).inv)
      (fun w => (kernel_bounds hv (psi_nonneg w)).1) (fun w => (kernel_bounds hv (psi_nonneg w)).2)
  rw [← integral_sub (hi z hz) (hi u (hz.trans hzu)), ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  refine Eventually.of_forall fun w => ?_
  let r := profilePsi w
  have hr : 0 ≤ r := psi_nonneg w
  have h₁ : 1 ≤ 1 + z * r := le_add_of_nonneg_right (mul_nonneg hz hr)
  have h₂ : 1 ≤ 1 + u * r := le_add_of_nonneg_right (mul_nonneg (hz.trans hzu) hr)
  have hd : 1 ≤ (1 + z * r) * (1 + u * r) := one_le_mul_of_one_le_of_one_le h₁ h₂
  change ‖(1 + z * r)⁻¹ - (1 + u * r)⁻¹‖ ≤ |z - u|
  have hd₀ : 0 < (1 + z * r) * (1 + u * r) := zero_lt_one.trans_le hd
  rw [Real.norm_eq_abs, inv_sub_inv (zero_lt_one.trans_le h₁).ne' (zero_lt_one.trans_le h₂).ne',
    show (1 + u * r) - (1 + z * r) = (u - z) * r by ring,
    abs_div, abs_mul, abs_sub_comm u z, abs_of_nonneg hr, abs_of_pos hd₀]
  apply (div_le_iff₀ hd₀).2
  exact mul_le_mul_of_nonneg_left ((psi_le_one w).trans hd) (abs_nonneg _)

theorem profile_at_frequency (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    profilePsi (WithLp.toLp 2 (fun j => 2 * Real.pi * corrLength L β *
      ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ j)).val))) = F22.psiAtFrequency L β θ := by
  have he (j : Fin 6) :
      |((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ j)).val)| = ‖θ j‖ := by
    let e := AddCircle.equivIoc (1 : ℝ) (-(1 / 2))
    have hc : (((e (θ j)).val : ℝ) : UnitAddCircle) = θ j := e.symm_apply_apply _
    change |(e (θ j)).val| = ‖θ j‖
    conv_rhs => rw [← hc]
    apply ((AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (by norm_num)).2 _).symm
    have hb := (e (θ j)).property
    change -(1 / 2 : ℝ) < _ ∧ _ ≤ -(1 / 2 : ℝ) + 1 at hb
    rw [abs_le]
    norm_num
    constructor <;> linarith [hb.1, hb.2]
  unfold F22.psiAtFrequency profilePsi
  rw [PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq]
  simp only [mul_pow, ← Finset.mul_sum, ← sq_abs ((AddCircle.equivIoc _ _ _).val), he]
  rw [torusFreqNorm, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow]
  ring

theorem trace_error {z u a B lam e c : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hu : u = 0 ∨ u = a ∨ u = 2 * a) (hz : z ∈ Set.Icc (u / 2) u)
    (hB : 0 ≤ B) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hce : c ≤ e) (hc₂ : c ≤ 0.000002) :
    B * lam ^ e / z ^ 2 + lam ^ (0.000002 : ℝ) ≤ (4 * B + 1) * (lam ^ c / a ^ 2) := by
  have hpow₁ := Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ hce
  have hpow₂ := Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ hc₂
  have ha₂ : 0 < a ^ 2 := pow_pos ha.1 _
  have ha₂' : a ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg ha.1.le (sub_nonneg.mpr ha.2), ha.2]
  rw [add_mul, one_mul]
  apply add_le_add
  · by_cases h : u = 0
    · have hz' : z = 0 := le_antisymm (by simpa only [h] using hz.2)
        (by simpa only [h, zero_div] using hz.1)
      rw [hz', zero_pow (by decide : (2 : ℕ) ≠ 0), div_zero]
      positivity
    · have hau : a ≤ u := by
        rcases hu with h' | rfl | rfl
        · exact (h h').elim
        · exact le_rfl
        · linarith only [ha.1]
      have ha_z : a / 2 ≤ z := (div_le_div_of_nonneg_right hau (by norm_num)).trans hz.1
      have hz_pos := (div_pos ha.1 (by norm_num : (0 : ℝ) < 2)).trans_le ha_z
      have hz₂ : 0 < z ^ 2 := pow_pos hz_pos _
      have hsq : a ^ 2 ≤ 4 * z ^ 2 := by
        have := (sq_le_sq₀ (div_nonneg ha.1.le (by norm_num)) hz_pos.le).2 ha_z
        nlinarith only [this]
      calc
        B * lam ^ e / z ^ 2 ≤ B * lam ^ c / z ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow₁ hB) hz₂.le
        _ ≤ 4 * B * (lam ^ c / a ^ 2) := by
          rw [← mul_div_assoc, div_le_div_iff₀ hz₂ ha₂]
          calc
            _ ≤ (B * lam ^ c) * (4 * z ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = _ := by ring
  · exact hpow₂.trans ((le_div_iff₀ ha₂).2 (mul_le_of_le_one_right (Real.rpow_nonneg hlam.le _) ha₂'))

end Z6.Auxiliary726
