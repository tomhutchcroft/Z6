module

public import Z6.TwoPoint.Gauss.Basic

/-!
# Mesh sums and the frequency tail
Source: `tp:mesh`.
-/

public section
open MeasureTheory Filter Set
open scoped Topology

namespace Z6.TwoPoint.Gauss

/-- The mesh label of a point. -/
noncomputable def cell (h : ℝ) (u : Vec) : Pt := fun i => ⌊u i / h⌋

theorem measurable_cell (h : ℝ) : Measurable (cell h) := by
  unfold cell
  refine Measurable.of_eval fun i => ?_
  exact Int.measurable_floor.comp (by fun_prop : Measurable fun u : Vec => u i / h)

theorem mem_cell {h : ℝ} (hh : 0 < h) (z : Pt) (u : Vec) :
    cell h u = z ↔ ∀ i, h * z i ≤ u i ∧ u i < h * z i + h := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [cell, Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem volume_cell {h : ℝ} (hh : 0 < h) (z : Pt) :
    volume.real (cell h ⁻¹' {z}) = h ^ 6 := by
  have e : cell h ⁻¹' {z} = (MeasurableEquiv.toLp 2 (Fin 6 → ℝ)).symm ⁻¹'
      (Set.pi univ fun i => Ico (h * z i) (h * z i + h)) := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, mem_cell hh, Set.mem_pi, mem_univ, true_imp_iff,
      mem_Ico]
    rfl
  rw [Measure.real, e, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 6)).measure_preimage (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico]
  simp [ENNReal.toReal_ofReal hh.le]

theorem dist_cell {h : ℝ} (hh : 0 < h) {z : Pt} {u : Vec} (hu : cell h u = z) :
    ‖u - h • latticeEuclid z‖ ≤ 3 * h := by
  rw [mem_cell hh] at hu
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ i, ‖(u - h • latticeEuclid z) i‖ ^ 2 ≤ ∑ _i : Fin 6, h ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨h1, h2⟩ := hu i
        have e : (u - h • latticeEuclid z) i = u i - h * z i := by simp [latticeEuclid]
        rw [e, Real.norm_eq_abs, sq_abs]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ ≤ (3 * h) ^ 2 := by simp; nlinarith [sq_nonneg h]

/-- Source: `tp:mesh`: from a modulus of continuity to a mesh sum. -/
theorem mesh_general {h K : ℝ} (hh : 0 < h) {f E : Vec → ℝ} (hf : Integrable f)
    (hE : Integrable E)
    (hfE : ∀ u v : Vec, ‖u - v‖ ≤ 3 * h → |f u - f v| ≤ K * E u) :
    Summable (fun z : Pt => f (h • latticeEuclid z)) ∧
      |h^6 * (∑' z : Pt, f (h • latticeEuclid z)) - (∫ x, f x)| ≤ K * ∫ x, E x := by
  have hm : ∀ z : Pt, MeasurableSet (cell h ⁻¹' {z}) := fun z =>
    measurable_cell h (measurableSet_singleton z)
  have hd : Pairwise (Function.onFun Disjoint fun z : Pt => cell h ⁻¹' {z}) := fun z w hzw =>
    Disjoint.preimage _ (disjoint_singleton.mpr hzw)
  have hU : (⋃ z : Pt, cell h ⁻¹' {z}) = univ := by
    ext u; simp
  have hsum : ∀ g : Vec → ℝ, Integrable g →
      HasSum (fun z : Pt => ∫ u in cell h ⁻¹' {z}, g u) (∫ u, g u) := fun g hg => by
    have := hasSum_integral_iUnion hm hd (f := g) (μ := volume) hg.integrableOn
    rwa [hU, setIntegral_univ] at this
  have hKE := hsum _ (hE.const_mul K)
  rw [integral_const_mul] at hKE
  have hfin : ∀ z : Pt, volume (cell h ⁻¹' {z}) ≠ ⊤ := fun z ht => by
    have := volume_cell hh z
    rw [Measure.real, ht] at this
    simp at this
    exact absurd this.symm (by positivity)
  have hcell : ∀ z : Pt, ‖h ^ 6 * f (h • latticeEuclid z) - ∫ u in cell h ⁻¹' {z}, f u‖ ≤
      ∫ u in cell h ⁻¹' {z}, K * E u := fun z => by
    have hc : IntegrableOn (fun _ : Vec => f (h • latticeEuclid z)) (cell h ⁻¹' {z}) :=
      integrableOn_const (hfin z)
    have e : h ^ 6 * f (h • latticeEuclid z) =
        ∫ _u in cell h ⁻¹' {z}, f (h • latticeEuclid z) := by
      rw [setIntegral_const, volume_cell hh, smul_eq_mul]
    rw [e, ← integral_sub hc hf.integrableOn]
    refine norm_integral_le_of_norm_le (hE.const_mul K).integrableOn ?_
    filter_upwards [ae_restrict_mem (hm z)] with u hu
    rw [norm_sub_rev, Real.norm_eq_abs]
    exact hfE u _ (dist_cell hh hu)
  have hdiff : Summable fun z : Pt =>
      h ^ 6 * f (h • latticeEuclid z) - ∫ u in cell h ⁻¹' {z}, f u :=
    Summable.of_norm_bounded hKE.summable hcell
  have hs6 : Summable fun z : Pt => h ^ 6 * f (h • latticeEuclid z) := by
    simpa using hdiff.add (hsum f hf).summable
  refine ⟨(summable_mul_left_iff (by positivity)).mp hs6, ?_⟩
  rw [← tsum_mul_left, ← (hsum f hf).tsum_eq, ← hs6.tsum_sub (hsum f hf).summable,
    ← hKE.tsum_eq, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hKE.summable.hasSum hcell

/-- The absolute constant in the modulus of continuity. -/
noncomputable def modC : ℝ := 12 * Real.exp (9 / 2) * (1 + Real.exp (9 / 2))

theorem exp_half {d : ℝ} (hd : 0 < d) {u v : Vec} (huv : ‖u - v‖ ≤ 3 * d) :
    Real.exp (-(1 / (2 * d ^ 2)) * ‖v‖ ^ 2) ≤
      Real.exp (9 / 2) * Real.exp (-(1 / (4 * d ^ 2)) * ‖u‖ ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : ‖u‖ ≤ ‖v‖ + 3 * d := by
    have := norm_sub_norm_le u v; linarith
  have h2 : ‖u‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 18 * d ^ 2 := by
    nlinarith [norm_nonneg u, norm_nonneg v, sq_nonneg (‖v‖ - 3 * d)]
  have h3 : 0 ≤ (2 * ‖v‖ ^ 2 + 18 * d ^ 2 - ‖u‖ ^ 2) / (4 * d ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  have h4 : (2 * ‖v‖ ^ 2 + 18 * d ^ 2 - ‖u‖ ^ 2) / (4 * d ^ 2) =
      (9 / 2 + -(1 / (4 * d ^ 2)) * ‖u‖ ^ 2) - -(1 / (2 * d ^ 2)) * ‖v‖ ^ 2 := by
    field_simp; ring
  linarith

theorem abs_exp_sub_le {p q M : ℝ} (hp : Real.exp p ≤ M) (hq : Real.exp q ≤ M) :
    |Real.exp p - Real.exp q| ≤ |p - q| * M := by
  wlog hpq : q ≤ p generalizing p q
  · rw [abs_sub_comm, abs_sub_comm p q]
    exact this hq hp (le_of_not_ge hpq)
  rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr hpq]), abs_of_nonneg (by linarith)]
  have h1 := Real.add_one_le_exp (q - p)
  have h2 : Real.exp q = Real.exp p * Real.exp (q - p) := by rw [← Real.exp_add]; ring_nf
  have h3 := Real.exp_pos p
  calc Real.exp p - Real.exp q = Real.exp p * (1 - Real.exp (q - p)) := by rw [h2]; ring
    _ ≤ Real.exp p * (p - q) := mul_le_mul_of_nonneg_left (by linarith) h3.le
    _ ≤ M * (p - q) := mul_le_mul_of_nonneg_right hp (by linarith)
    _ = _ := mul_comm _ _

/-- Source: `tp:mesh`: the mean value estimate on a cell. -/
theorem exp_modulus {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (hhd : h ≤ d) {u v : Vec}
    (huv : ‖u - v‖ ≤ 3 * h) :
    |Real.exp (-(1 / (2 * d ^ 2)) * ‖u‖ ^ 2) - Real.exp (-(1 / (2 * d ^ 2)) * ‖v‖ ^ 2)| ≤
      12 * Real.exp (9 / 2) * (h / d) * Real.exp (-(1 / (8 * d ^ 2)) * ‖u‖ ^ 2) := by
  have huv' : ‖u - v‖ ≤ 3 * d := huv.trans (by linarith)
  have hu := exp_half hd (u := u) (v := u) (by simp; positivity)
  refine (abs_exp_sub_le hu (exp_half hd huv')).trans ?_
  set ρ : ℝ := ‖u‖ / d with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hu1 : ‖u‖ = ρ * d := by rw [hρ]; field_simp
  have h1 : |(-(1 / (2 * d ^ 2)) * ‖u‖ ^ 2) - (-(1 / (2 * d ^ 2)) * ‖v‖ ^ 2)| ≤
      (h / d) * (3 * ρ + 9 / 2) := by
    have e : (-(1 / (2 * d ^ 2)) * ‖u‖ ^ 2) - (-(1 / (2 * d ^ 2)) * ‖v‖ ^ 2) =
        (‖v‖ - ‖u‖) * (‖v‖ + ‖u‖) / (2 * d ^ 2) := by field_simp; ring
    have h2 : |‖v‖ - ‖u‖| ≤ 3 * h := by
      rw [abs_sub_comm]; exact (abs_norm_sub_norm_le u v).trans huv
    have h3 : ‖v‖ + ‖u‖ ≤ 2 * (ρ * d) + 3 * d := by
      have := (abs_le.mp h2).2; rw [← hu1]; linarith
    rw [e, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ + ‖u‖),
      abs_of_pos (by positivity : 0 < 2 * d ^ 2)]
    calc |‖v‖ - ‖u‖| * (‖v‖ + ‖u‖) / (2 * d ^ 2)
        ≤ 3 * h * (2 * (ρ * d) + 3 * d) / (2 * d ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have h4 : 3 * ρ + 9 / 2 ≤ 12 * Real.exp (ρ ^ 2 / 8) := by
    have := Real.add_one_le_exp (ρ ^ 2 / 8)
    nlinarith [sq_nonneg (ρ - 1)]
  have e1 : -(1 / (4 * d ^ 2)) * ‖u‖ ^ 2 = -(ρ ^ 2 / 4) := by rw [hu1]; field_simp
  have e2 : -(1 / (8 * d ^ 2)) * ‖u‖ ^ 2 = -(ρ ^ 2 / 8) := by rw [hu1]; field_simp
  have e3 : Real.exp (ρ ^ 2 / 8) * Real.exp (-(ρ ^ 2 / 4)) = Real.exp (-(ρ ^ 2 / 8)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2, ← e3]
  calc _ ≤ (h / d) * (12 * Real.exp (ρ ^ 2 / 8)) *
        (Real.exp (9 / 2) * Real.exp (-(ρ ^ 2 / 4))) := by gcongr; exact h1.trans (by gcongr)
    _ = _ := by ring

theorem gauss_modulus {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (hhd : h ≤ d) {u v : Vec}
    (huv : ‖u - v‖ ≤ 3 * h) :
    |gauss d u - gauss d v| ≤ (1 / (2 * Real.pi * d ^ 2)) ^ 3 *
      (12 * Real.exp (9 / 2) * (h / d) * Real.exp (-(1 / (8 * d ^ 2)) * ‖u‖ ^ 2)) := by
  have hp := Real.pi_pos
  rw [gauss_eq hd, gauss_eq hd, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (exp_modulus hd hh hhd huv) (by positivity)

theorem gauss_le_prefactor {d : ℝ} (hd : 0 < d) (u : Vec) :
    gauss d u ≤ (1 / (2 * Real.pi * d ^ 2)) ^ 3 := by
  have hp := Real.pi_pos
  rw [gauss_eq hd]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  have : 0 ≤ 1 / (2 * d ^ 2) * ‖u‖ ^ 2 := by positivity
  linarith

theorem exp_eighth_le_one (d : ℝ) (u : Vec) : Real.exp (-(1 / (8 * d ^ 2)) * ‖u‖ ^ 2) ≤ 1 := by
  refine Real.exp_le_one_iff.mpr ?_
  have : 0 ≤ 1 / (8 * d ^ 2) * ‖u‖ ^ 2 := by positivity
  linarith

theorem product_modulus {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (hhd : h ≤ d) (b : Vec) {u v : Vec}
    (huv : ‖u - v‖ ≤ 3 * h) :
    |gauss d u * gauss d (u + b) - gauss d v * gauss d (v + b)| ≤
      ((1 / (2 * Real.pi * d ^ 2)) ^ 3) ^ 2 * modC * (h / d) *
        Real.exp (-(1 / (8 * d ^ 2)) * ‖u‖ ^ 2) := by
  have hp := Real.pi_pos
  have h1 := gauss_modulus hd hh hhd huv
  have h2 := gauss_modulus hd hh hhd (u := u + b) (v := v + b) (by simpa using huv)
  have h3 := gauss_le_prefactor hd (u + b)
  have h4 : gauss d v ≤ (1 / (2 * Real.pi * d ^ 2)) ^ 3 *
      (Real.exp (9 / 2) * Real.exp (-(1 / (8 * d ^ 2)) * ‖u‖ ^ 2)) := by
    rw [gauss_eq hd]
    refine mul_le_mul_of_nonneg_left ((exp_half hd (huv.trans (by linarith))).trans ?_)
      (by positivity)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have : 1 / (8 * d ^ 2) ≤ 1 / (4 * d ^ 2) := by gcongr; norm_num
    nlinarith [sq_nonneg ‖u‖]
  have h5 := exp_eighth_le_one d (u + b)
  have g1 := (gauss_pos hd (u + b)).le
  have g2 := (gauss_pos hd v).le
  set A : ℝ := (1 / (2 * Real.pi * d ^ 2)) ^ 3 with hA
  have hA0 : 0 < A := by positivity
  set e : ℝ := Real.exp (-(1 / (8 * d ^ 2)) * ‖u‖ ^ 2) with he
  have he0 : 0 < e := Real.exp_pos _
  have hhd0 : 0 < h / d := by positivity
  have h6 : |gauss d (u + b) - gauss d (v + b)| ≤ A * (12 * Real.exp (9 / 2) * (h / d)) := by
    exact h2.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) h5) hA0.le)
  calc |gauss d u * gauss d (u + b) - gauss d v * gauss d (v + b)|
      = |(gauss d u - gauss d v) * gauss d (u + b) +
          gauss d v * (gauss d (u + b) - gauss d (v + b))| := by ring_nf
    _ ≤ |gauss d u - gauss d v| * gauss d (u + b) +
          gauss d v * |gauss d (u + b) - gauss d (v + b)| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg g1, abs_of_nonneg g2]
    _ ≤ (A * (12 * Real.exp (9 / 2) * (h / d) * e)) * A +
          (A * (Real.exp (9 / 2) * e)) * (A * (12 * Real.exp (9 / 2) * (h / d))) := by gcongr
    _ = _ := by rw [modC]; ring

/-- Source: `tp:mesh`. -/
theorem freq_tail {d D : ℝ} (hd : 0 < d) (hD : 0 ≤ D) :
    (∫ u in {u : Vec | D < ‖u‖}, Real.exp (-(d^2) * ‖u‖^2 / 2)) ≤
      (4 * Real.pi) ^ 3 / d^6 * Real.exp (-(d^2) * D^2 / 4) := by
  have hp := Real.pi_pos
  have hS : MeasurableSet {u : Vec | D < ‖u‖} := measurableSet_lt measurable_const measurable_norm
  have hi := integrable_exp_sq (b := d ^ 2 / 2) (by positivity)
  have hi4 := (integrable_exp_sq (b := d ^ 2 / 4) (by positivity)).const_mul
    (Real.exp (-(d^2) * D^2 / 4))
  have e : ∀ u : Vec, Real.exp (-(d^2) * ‖u‖^2 / 2) = Real.exp (-(d ^ 2 / 2) * ‖u‖ ^ 2) :=
    fun u => by congr 1; ring
  simp_rw [e]
  calc ∫ u in {u : Vec | D < ‖u‖}, Real.exp (-(d ^ 2 / 2) * ‖u‖ ^ 2)
      ≤ ∫ u in {u : Vec | D < ‖u‖},
          Real.exp (-(d^2) * D^2 / 4) * Real.exp (-(d ^ 2 / 4) * ‖u‖ ^ 2) := by
        refine setIntegral_mono_on hi.integrableOn hi4.integrableOn hS fun u hu => ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        have h1 : D ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ hD (le_of_lt hu) 2
        nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg d)]
    _ ≤ ∫ u : Vec, Real.exp (-(d^2) * D^2 / 4) * Real.exp (-(d ^ 2 / 4) * ‖u‖ ^ 2) :=
        setIntegral_le_integral hi4 (ae_of_all _ fun u => by positivity)
    _ = _ := by
        rw [integral_const_mul, integral_exp_sq (by positivity)]
        field_simp

/-- Source: `tp:mesh`. -/
theorem meshEstimate_aux :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, d ∈ Ioc (0 : ℝ) 1 →
    (∀ h ∈ Ioc (0 : ℝ) d, ∀ f : Vec → ℝ,
      (f = gauss d ∨ ∃ b : Vec, f = fun x => gauss d x * gauss d (x + b)) →
      Summable (fun z : Pt => f (h • latticeEuclid z)) ∧
      |h^6 * (∑' z : Pt, f (h • latticeEuclid z)) - (∫ x, f x)| ≤ C*h/d^13) ∧
    (∀ D : ℝ, 1 ≤ D →
      (∫ u in {u : Vec | D < ‖u‖}, Real.exp (-(d^2) * ‖u‖^2 / 2)) ≤
        C / d^6 * Real.exp (-(d^2) * D^2 / 4)) := by
  have hp := Real.pi_pos
  have hp3 := Real.pi_gt_three
  have hM : 0 < modC := by unfold modC; positivity
  refine ⟨64 * modC + (4 * Real.pi) ^ 3, by positivity, fun d hd => ⟨?_, ?_⟩⟩
  · intro h hh f hf
    have hd0 := hd.1
    have hh0 := hh.1
    have hE := integrable_exp_sq (b := 1 / (8 * d ^ 2)) (by positivity)
    have hIE := integral_exp_sq (b := 1 / (8 * d ^ 2)) (by positivity)
    have hpow : ∀ k : ℕ, k ≤ 13 → 1 / d ^ k ≤ 1 / d ^ 13 := fun k hk =>
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hd0.le hd.2 hk)
    have hfinal : ∀ k : ℕ, k ≤ 13 → ∀ x : ℝ, x ≤ 64 * modC * h * (1 / d ^ k) →
        x ≤ (64 * modC + (4 * Real.pi) ^ 3) * h / d ^ 13 := fun k hk x hx => by
      calc x ≤ 64 * modC * h * (1 / d ^ 13) := hx.trans
            (mul_le_mul_of_nonneg_left (hpow k hk) (by positivity))
        _ ≤ (64 * modC + (4 * Real.pi) ^ 3) * h * (1 / d ^ 13) := by
            gcongr; linarith [pow_pos (by positivity : 0 < 4 * Real.pi) 3]
        _ = _ := by ring
    rcases hf with rfl | ⟨b, rfl⟩
    · have h1 := mesh_general (K := (1 / (2 * Real.pi * d ^ 2)) ^ 3 * modC * (h / d)) hh0
        (integrable_gauss hd0) hE (fun u v huv => by
          refine (gauss_modulus hd0 hh0 hh.2 huv).trans ?_
          have h2 : 12 * Real.exp (9 / 2) ≤ modC := by
            rw [modC]
            nlinarith [Real.exp_pos (9 / 2)]
          calc _ ≤ (1 / (2 * Real.pi * d ^ 2)) ^ 3 *
                (modC * (h / d) * Real.exp (-(1 / (8 * d ^ 2)) * ‖u‖ ^ 2)) := by gcongr
            _ = _ := by ring)
      refine ⟨h1.1, hfinal 1 (by norm_num) _ (h1.2.trans_eq ?_)⟩
      rw [hIE]
      field_simp
      norm_num
    · have hcont : Continuous (gauss d) := by
        rw [show gauss d = fun y : Vec => (1 / (2 * Real.pi * d ^ 2)) ^ 3 *
          Real.exp (-(1 / (2 * d ^ 2)) * ‖y‖ ^ 2) from funext (gauss_eq hd0)]
        fun_prop
      have hint : Integrable fun x => gauss d x * gauss d (x + b) := by
        refine (integrable_gauss hd0).mul_bdd (c := (1 / (2 * Real.pi * d ^ 2)) ^ 3)
          (hcont.comp (continuous_id.add continuous_const)).aestronglyMeasurable
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (gauss_pos hd0 _).le]
        exact gauss_le_prefactor hd0 _
      have h1 := mesh_general (K := ((1 / (2 * Real.pi * d ^ 2)) ^ 3) ^ 2 * modC * (h / d)) hh0
        hint hE (fun u v huv => product_modulus hd0 hh0 hh.2 b huv)
      refine ⟨h1.1, hfinal 7 (by norm_num) _ (h1.2.trans ?_)⟩
      rw [hIE]
      have h3 : (1 / (2 * Real.pi)) ^ 3 ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        rw [div_le_one (by positivity)]
        linarith
      calc _ = (1 / (2 * Real.pi)) ^ 3 * (64 * modC * h * (1 / d ^ 7)) := by
            field_simp
            norm_num
        _ ≤ 1 * (64 * modC * h * (1 / d ^ 7)) := by gcongr
        _ = _ := one_mul _
  · intro D hD
    refine (freq_tail hd.1 (by linarith)).trans ?_
    have hd0 := hd.1
    gcongr
    linarith

end Z6.TwoPoint.Gauss
