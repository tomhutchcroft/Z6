module

public import Mathlib
public import Z6.Foundations.ContinuumIntegrals

/-! # Auxiliary facts on the continuum profile `ψ` -/

public section

open MeasureTheory Set Filter
open scoped ContDiff

namespace Z6

namespace Auxiliary861

private lemma psi_eq (x : EuclideanSpace ℝ (Fin 6)) :
    profilePsi x = (1 + ‖x‖ ^ 2 / 12)⁻¹ := by
  unfold profilePsi; rw [one_div]

lemma psi_pos (x : EuclideanSpace ℝ (Fin 6)) : 0 < profilePsi x := by
  rw [psi_eq]; positivity

lemma contDiff_psi : ContDiff ℝ ∞ profilePsi := by
  have : profilePsi = fun x : EuclideanSpace ℝ (Fin 6) => (1 + ‖x‖ ^ 2 / 12)⁻¹ :=
    funext psi_eq
  rw [this]
  refine ContDiff.inv (contDiff_const.add ((contDiff_norm_sq ℝ).div_const 12))
    fun x => by positivity

lemma hasFDerivAt_psi (x : EuclideanSpace ℝ (Fin 6)) :
    HasFDerivAt profilePsi (-((1 / 6 : ℝ) * profilePsi x ^ 2) • innerSL ℝ x) x := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 6) => ‖x‖ ^ 2)
      (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 6) => 1 + (1 / 12 : ℝ) * ‖x‖ ^ 2)
      ((1 / 12 : ℝ) • (2 • innerSL ℝ x)) x :=
    (h0.const_mul (1 / 12 : ℝ)).const_add 1
  have hq : (1 + (1 / 12 : ℝ) * ‖x‖ ^ 2) ≠ 0 := by positivity
  have h2 := (hasDerivAt_inv hq).comp_hasFDerivAt x h1
  have e : profilePsi = (fun y : ℝ => y⁻¹) ∘
      fun x : EuclideanSpace ℝ (Fin 6) => 1 + (1 / 12 : ℝ) * ‖x‖ ^ 2 := by
    funext y; rw [psi_eq]; simp [div_eq_mul_inv, mul_comm]
  rw [← e] at h2
  refine h2.congr_fderiv ?_
  have : profilePsi x = (1 + (1 / 12 : ℝ) * ‖x‖ ^ 2)⁻¹ := by
    rw [psi_eq]; simp [div_eq_mul_inv, mul_comm]
  rw [this]
  ext v
  simp [smul_smul]
  ring

lemma norm_fderiv_psi_sq (x : EuclideanSpace ℝ (Fin 6)) :
    ‖fderiv ℝ profilePsi x‖ ^ 2 = profilePsi x ^ 3 * (1 - profilePsi x) / 3 := by
  rw [(hasFDerivAt_psi x).fderiv, norm_smul, innerSL_apply_norm, mul_pow]
  have h := psi_pos x
  have h1 : profilePsi x * (1 + ‖x‖ ^ 2 / 12) = 1 := by
    rw [psi_eq]; field_simp
  have h2 : 1 - profilePsi x = profilePsi x * ‖x‖ ^ 2 / 12 := by nlinarith [h1]
  rw [h2, Real.norm_eq_abs, sq_abs]
  have : (-((1 / 6 : ℝ) * profilePsi x ^ 2)) ^ 2 = (1 / 36) * profilePsi x ^ 4 := by ring
  rw [this]; ring

lemma psi_pow_integral {n : ℕ} (hn : 4 ≤ n) :
    Integrable (fun p => profilePsi p ^ n) omegaMeasure ∧
      ∫ p, profilePsi p ^ n ∂omegaMeasure = 6 / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
  have hr : (3 : ℝ) < n := by exact_mod_cast (by omega : 3 < n)
  obtain ⟨hi, _⟩ := continuum_integrals
  obtain ⟨hint, hval⟩ := hi (n : ℝ) hr
  simp only [Real.rpow_natCast] at hint hval
  have hC : (0 : ℝ) < 1 / ((2 * Real.pi) ^ 6 * continuumC4) := by
    unfold continuumC4; positivity
  refine ⟨?_, ?_⟩
  · unfold omegaMeasure
    exact hint.smul_measure ENNReal.ofReal_ne_top
  · unfold omegaMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal hC.le, smul_eq_mul]
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
    have hp : Real.pi ≠ 0 := Real.pi_ne_zero
    have e : (∫ w : EuclideanSpace ℝ (Fin 6), profilePsi w ^ n) =
        (2 * Real.pi) ^ 6 * (27 / (Real.pi ^ 3 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)))) := by
      rw [← hval]; field_simp
    rw [e]
    unfold continuumC4
    field_simp
    norm_num

lemma grad_integral {R : ℕ} (hR : 1 ≤ R) :
    Integrable (fun p => profilePsi p ^ R * ‖fderiv ℝ profilePsi p‖ ^ 2) omegaMeasure ∧
      ∫ p, profilePsi p ^ R * ‖fderiv ℝ profilePsi p‖ ^ 2 ∂omegaMeasure =
        6 / ((R : ℝ) * (R + 1) * (R + 2) * (R + 3)) := by
  obtain ⟨i1, v1⟩ := psi_pow_integral (n := R + 3) (by omega)
  obtain ⟨i2, v2⟩ := psi_pow_integral (n := R + 4) (by omega)
  have e : (fun p => profilePsi p ^ R * ‖fderiv ℝ profilePsi p‖ ^ 2) =
      fun p => (1 / 3 : ℝ) * (profilePsi p ^ (R + 3) - profilePsi p ^ (R + 4)) := by
    funext p; rw [norm_fderiv_psi_sq]; ring
  rw [e]
  refine ⟨(i1.sub i2).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub i1 i2, v1, v2]
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have q1 : (((R + 3 : ℕ) : ℝ) - 1) * (((R + 3 : ℕ) : ℝ) - 2) * (((R + 3 : ℕ) : ℝ) - 3) =
      (R + 2) * (R + 1) * R := by push_cast; ring
  have q2 : (((R + 4 : ℕ) : ℝ) - 1) * (((R + 4 : ℕ) : ℝ) - 2) * (((R + 4 : ℕ) : ℝ) - 3) =
      (R + 3) * (R + 2) * (R + 1) := by push_cast; ring
  rw [q1, q2]
  field_simp
  ring

private lemma norm_iteratedFDeriv_clm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin 6) →L[ℝ] F) (n : ℕ) (x : EuclideanSpace ℝ (Fin 6)) :
    ‖iteratedFDeriv ℝ n (fun y => A y) x‖ ≤ ‖A‖ * (1 + ‖x‖) := by
  have hA := norm_nonneg A
  have hx := norm_nonneg x
  rcases n with _ | _ | n
  · rw [norm_iteratedFDeriv_zero]
    exact (A.le_opNorm x).trans (by nlinarith)
  · have : fderiv ℝ (fun y => A y) x = A := A.fderiv
    rw [norm_iteratedFDeriv_one, this]
    nlinarith
  · have h : fderiv ℝ (fun y => A y) = fun _ => A := funext fun y => A.fderiv
    rw [← norm_iteratedFDeriv_fderiv, h, iteratedFDeriv_succ_const]
    simp only [Pi.zero_apply, norm_zero]
    positivity

private lemma psi_mul_le (x : EuclideanSpace ℝ (Fin 6)) :
    profilePsi x * (1 + ‖x‖) ≤ 3 := by
  rw [psi_eq]
  have hx := norm_nonneg x
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖x‖ - 2)]

private lemma fderiv_psi_pow (s : ℕ) (y : EuclideanSpace ℝ (Fin 6)) :
    fderiv ℝ (fun z => profilePsi z ^ s) y =
      (-((s : ℝ) / 6) * profilePsi y ^ (s + 1)) • innerSL ℝ y := by
  rcases s with _ | s
  · simp
  · rw [((hasFDerivAt_psi y).pow (s + 1)).fderiv]
    ext v
    simp only [Nat.add_sub_cancel, smul_smul, smul_apply]
    push_cast
    ring

lemma iteratedFDeriv_psi_pow_le (n : ℕ) : ∀ s : ℕ, ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin 6),
    ‖iteratedFDeriv ℝ n (fun y => profilePsi y ^ s) x‖ ≤ C * profilePsi x ^ s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s
    rcases n with _ | n
    · exact ⟨1, fun x => by
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (pow_pos (psi_pos x) _)]
        simp⟩
    · have hC : ∀ i, i ≤ n → ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin 6),
          ‖iteratedFDeriv ℝ i (fun y => profilePsi y ^ (s + 1)) x‖ ≤ C * profilePsi x ^ (s + 1) :=
        fun i hi => ih i (by omega) (s + 1)
      choose! C hCb using hC
      let A : EuclideanSpace ℝ (Fin 6) →L[ℝ] (EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ) :=
        (-((s : ℝ) / 6)) •
          (innerSL ℝ : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ)
      refine ⟨(∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |C i|) * ‖A‖ * 3, fun x => ?_⟩
      have hfd : fderiv ℝ (fun z => profilePsi z ^ s) =
          fun y => profilePsi y ^ (s + 1) • (fun y => A y) y := by
        funext y
        rw [fderiv_psi_pow]
        simp only [A, smul_apply, smul_smul]
        congr 1; ring
      have hsm : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 6) => profilePsi y ^ (s + 1)) :=
        contDiff_psi.pow _
      have hAm : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 6) => A y) := A.contDiff
      rw [← norm_iteratedFDeriv_fderiv, hfd]
      refine (norm_iteratedFDeriv_smul_le hsm hAm x (n := n) (by exact_mod_cast le_top)).trans ?_
      have hpsi := psi_pos x
      have hmul := psi_mul_le x
      have hAn := norm_nonneg A
      calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y => profilePsi y ^ (s + 1)) x‖ *
              ‖iteratedFDeriv ℝ (n - i) (fun y => A y) x‖
          ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (|C i| * profilePsi x ^ (s + 1)) *
              (‖A‖ * (1 + ‖x‖)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
            have h1 := (hCb i hi' x).trans
              (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
            have h2 := norm_iteratedFDeriv_clm_le A (n - i) x
            have : (0 : ℝ) ≤ (n.choose i : ℝ) := by positivity
            gcongr
        _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |C i|) * ‖A‖ *
              (profilePsi x ^ s * (profilePsi x * (1 + ‖x‖))) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
        _ ≤ _ := by
            have : (0 : ℝ) ≤ (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |C i|) * ‖A‖ := by
              positivity
            have h3 : profilePsi x ^ s * (profilePsi x * (1 + ‖x‖)) ≤ profilePsi x ^ s * 3 :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
            nlinarith

private lemma psi_shift_le {p x : EuclideanSpace ℝ (Fin 6)} (hx : ‖x‖ < 2) :
    profilePsi (p + x) ≤ 2 * profilePsi p := by
  rw [psi_eq, psi_eq]
  have h1 : ‖p‖ ≤ ‖p + x‖ + ‖x‖ := by
    have := norm_sub_le (p + x) x
    simpa using this
  have h1' : ‖p‖ ^ 2 ≤ (‖p + x‖ + ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2 : ‖p‖ ^ 2 ≤ 2 * ‖p + x‖ ^ 2 + 8 := by
    nlinarith [norm_nonneg x, norm_nonneg (p + x), sq_nonneg (‖p + x‖ - ‖x‖)]
  calc (1 + ‖p + x‖ ^ 2 / 12)⁻¹ ≤ ((1 + ‖p‖ ^ 2 / 12) / 2)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
    _ = 2 * (1 + ‖p‖ ^ 2 / 12)⁻¹ := by field_simp

private lemma iter_integrand (a b : ℕ) (p' x : EuclideanSpace ℝ (Fin 6)) (i : ℕ) :
    iteratedFDeriv ℝ i (fun y => profilePsi p' ^ a * profilePsi (p' + y) ^ b) x =
      profilePsi p' ^ a • iteratedFDeriv ℝ i (fun y => profilePsi y ^ b) (p' + x) := by
  have hg : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 6) => profilePsi y ^ b) :=
    contDiff_psi.pow b
  have hc : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 6) => profilePsi (p' + y) ^ b) :=
    hg.comp (contDiff_const.add contDiff_id)
  have h1 : (fun y => profilePsi p' ^ a * profilePsi (p' + y) ^ b) =
      fun y => profilePsi p' ^ a • (fun y => profilePsi (p' + y) ^ b) y := by
    funext y; simp [smul_eq_mul]
  rw [h1, iteratedFDeriv_const_smul_apply' (hc.contDiffAt.of_le (by exact_mod_cast le_top))]
  congr 1
  exact iteratedFDeriv_comp_add_left (f := fun y => profilePsi y ^ b) i p' x

lemma integral_smooth (a b : ℕ) (hab : 4 ≤ a + b) (N : ℕ) :
    ContDiffOn ℝ N (fun w : EuclideanSpace ℝ (Fin 6) =>
      ∫ p, profilePsi p ^ a * profilePsi (p + w) ^ b ∂omegaMeasure)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 2) ∧
    ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 2, ∀ m ≤ N,
      iteratedFDeriv ℝ m (fun w : EuclideanSpace ℝ (Fin 6) =>
        ∫ p, profilePsi p ^ a * profilePsi (p + w) ^ b ∂omegaMeasure) w =
        ∫ p, profilePsi p ^ a • iteratedFDeriv ℝ m (fun y => profilePsi y ^ b) (p + w)
          ∂omegaMeasure := by
  choose Cb hCb using fun m => iteratedFDeriv_psi_pow_le m b
  have hg : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 6) => profilePsi y ^ b) :=
    contDiff_psi.pow b
  have hint := (psi_pow_integral hab).1
  have hT : HasFTaylorSeriesUpToOn (N : ℕ∞) (fun w : EuclideanSpace ℝ (Fin 6) =>
      ∫ p, profilePsi p ^ a * profilePsi (p + w) ^ b ∂omegaMeasure)
      (fun w i => ∫ p, ftaylorSeries ℝ (fun y => profilePsi p ^ a * profilePsi (p + y) ^ b) w i
        ∂omegaMeasure) (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 2) := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := fun i p =>
      |Cb i| * 2 ^ b * profilePsi p ^ (a + b)) Metric.isOpen_ball ?_ ?_ ?_ ?_
    · intro x hx i hi
      refine Continuous.aestronglyMeasurable ?_
      have : (fun p => ftaylorSeries ℝ (fun y => profilePsi p ^ a * profilePsi (p + y) ^ b) x i) =
          fun p => profilePsi p ^ a • iteratedFDeriv ℝ i (fun y => profilePsi y ^ b) (p + x) := by
        funext p; exact iter_integrand a b p x i
      rw [this]
      exact (contDiff_psi.continuous.pow a).smul
        ((hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
          (continuous_id.add continuous_const))
    · refine Filter.Eventually.of_forall fun p x hx i hi => ?_
      have hx2 : ‖x‖ < 2 := by simpa using hx
      change ‖iteratedFDeriv ℝ i (fun y => profilePsi p ^ a * profilePsi (p + y) ^ b) x‖ ≤ _
      rw [iter_integrand, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (psi_pos p) _)]
      have h1 := hCb i (p + x)
      have h2 := psi_shift_le (p := p) hx2
      have h3 : profilePsi (p + x) ^ b ≤ (2 * profilePsi p) ^ b :=
        pow_le_pow_left₀ (psi_pos _).le h2 b
      have hp := psi_pos p
      calc profilePsi p ^ a * ‖iteratedFDeriv ℝ i (fun y => profilePsi y ^ b) (p + x)‖
          ≤ profilePsi p ^ a * (|Cb i| * profilePsi (p + x) ^ b) := by
            gcongr
            exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos (psi_pos _) _).le)
        _ ≤ profilePsi p ^ a * (|Cb i| * (2 * profilePsi p) ^ b) := by gcongr
        _ = _ := by rw [mul_pow, pow_add]; ring
    · intro i hi
      exact hint.const_mul (|Cb i| * 2 ^ b)
    · refine Filter.Eventually.of_forall fun p => ?_
      have hc : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 6) =>
          profilePsi p ^ a * profilePsi (p + y) ^ b) :=
        contDiff_const.mul (hg.comp (contDiff_const.add contDiff_id))
      exact ((hc.ftaylorSeries).hasFTaylorSeriesUpToOn _).of_le (by exact_mod_cast le_top)
  refine ⟨hT.contDiffOn, fun w hw m hm => ?_⟩
  have h1 := hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := m) (by exact_mod_cast hm)
    Metric.isOpen_ball.uniqueDiffOn hw
  rw [iteratedFDerivWithin_of_isOpen m Metric.isOpen_ball hw] at h1
  rw [← h1]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => iter_integrand a b p w m)

lemma iteratedDeriv_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ)
    (f : EuclideanSpace ℝ (Fin 6) → V) (x v : EuclideanSpace ℝ (Fin 6))
    (hf : ContDiffAt ℝ n f x) :
    iteratedDeriv n (fun u : ℝ => f (x + u • v)) 0 = iteratedFDeriv ℝ n f x (fun _ => v) := by
  obtain ⟨w, hwd, hwo, hxw⟩ := eventually_nhds_iff.1 (hf.eventually (by simp))
  have hfw : ContDiffOn ℝ n f w := fun y hy => (hwd y hy).contDiffWithinAt
  set s' : Set (EuclideanSpace ℝ (Fin 6)) := (fun z => x + z) ⁻¹' w with hs'
  have hs'o : IsOpen s' := hwo.preimage (continuous_const.add continuous_id)
  have h0 : ContDiffOn ℝ n (fun z => f (x + z)) s' :=
    hfw.comp (contDiffOn_const.add contDiffOn_id) (fun z hz => hz)
  set L := ContinuousLinearMap.toSpanSingleton ℝ v with hL
  have hmem : L 0 ∈ s' := by simp [hL, hs', hxw]
  have e : (fun u : ℝ => f (x + u • v)) = (fun z => f (x + z)) ∘ L := by
    funext u; simp [hL]
  have hLo : IsOpen (L ⁻¹' s') := hs'o.preimage L.continuous
  have key := L.iteratedFDerivWithin_comp_right h0 hs'o.uniqueDiffOn hLo.uniqueDiffOn
    hmem (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hLo (by simpa using hmem),
    iteratedFDerivWithin_of_isOpen n hs'o hmem] at key
  rw [e, iteratedDeriv_eq_iteratedFDeriv, key]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h2 : iteratedFDeriv ℝ n (fun z => f (x + z)) (L 0) = iteratedFDeriv ℝ n f x := by
    simpa using iteratedFDeriv_comp_add_left (f := f) n x 0
  rw [h2]
  congr 1
  funext i
  simp [hL]

lemma iteratedDeriv_two_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : EuclideanSpace ℝ (Fin 6) → V) (x v : EuclideanSpace ℝ (Fin 6))
    (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun u : ℝ => f (x + u • v)) 0 = iteratedFDeriv ℝ 2 f x ![v, v] := by
  rw [iteratedDeriv_line 2 f x v (by exact_mod_cast hf)]
  congr 1
  funext i
  fin_cases i <;> simp

lemma laplacian_eq_sum_lines {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : EuclideanSpace ℝ (Fin 6) → V) (x : EuclideanSpace ℝ (Fin 6))
    (hf : ContDiffAt ℝ 2 f x) :
    Laplacian.laplacian f x = ∑ e : Fin 6,
      iteratedDeriv 2 (fun u : ℝ => f (x + u • EuclideanSpace.single e (1 : ℝ))) 0 := by
  have := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 6) ℝ)) x
  rw [this]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [iteratedDeriv_two_line f x _ hf]
  simp

lemma iteratedDeriv_two_mul {g h : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) (hh : ContDiffAt ℝ 2 h 0) :
    iteratedDeriv 2 (fun u => g u * h u) 0 =
      iteratedDeriv 2 g 0 * h 0 + 2 * deriv g 0 * deriv h 0 + g 0 * iteratedDeriv 2 h 0 := by
  have hgd : ∀ᶠ u in nhds (0 : ℝ), DifferentiableAt ℝ g u :=
    (hg.eventually (by simp)).mono fun u hu => hu.differentiableAt (by norm_num)
  have hhd : ∀ᶠ u in nhds (0 : ℝ), DifferentiableAt ℝ h u :=
    (hh.eventually (by simp)).mono fun u hu => hu.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (deriv g) 0 := by
    have := (hg.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    exact (this.differentiableAt (by norm_num))
  have hh1 : DifferentiableAt ℝ (deriv h) 0 := by
    have := (hh.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    exact (this.differentiableAt (by norm_num))
  have e1 : deriv (fun u => g u * h u) =ᶠ[nhds 0] fun u => deriv g u * h u + g u * deriv h u := by
    filter_upwards [hgd, hhd] with u hu1 hu2
    exact (hu1.hasDerivAt.mul hu2.hasDerivAt).deriv
  have hg0 : DifferentiableAt ℝ g 0 := hgd.self_of_nhds
  have hh0 : DifferentiableAt ℝ h 0 := hhd.self_of_nhds
  rw [iteratedDeriv_succ, iteratedDeriv_one, e1.deriv_eq]
  have := ((hg1.hasDerivAt.mul hh0.hasDerivAt).add (hg0.hasDerivAt.mul hh1.hasDerivAt))
  change deriv (deriv g * h + g * deriv h) 0 = _
  rw [this.deriv]
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  ring

private lemma hasDerivAt_invPow (A c : ℝ) (hQ : ∀ u : ℝ, 0 < A + c * u + u ^ 2 / 12) (k : ℕ)
    (u : ℝ) :
    HasDerivAt (fun u : ℝ => ((A + c * u + u ^ 2 / 12)⁻¹) ^ k)
      (-(k : ℝ) * (c + u / 6) * ((A + c * u + u ^ 2 / 12)⁻¹) ^ (k + 1)) u := by
  have hq : HasDerivAt (fun u : ℝ => A + c * u + u ^ 2 / 12) (c + u / 6) u := by
    have h1 : HasDerivAt (fun u : ℝ => c * u) c u := by simpa using (hasDerivAt_id u).const_mul c
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 12) (u / 6) u := by
      have := (hasDerivAt_pow 2 u).div_const 12
      convert this using 1; norm_num; ring
    exact (h1.const_add A).add h2
  have hne := (hQ u).ne'
  have hi := hq.inv hne
  rcases k with _ | k
  · simpa using hasDerivAt_const u (1 : ℝ)
  · refine HasDerivAt.congr_deriv (hi.pow (k + 1)) ?_
    simp only [Pi.inv_apply, Nat.add_sub_cancel]
    push_cast
    generalize A + c * u + u ^ 2 / 12 = W at hne ⊢
    rw [pow_succ _ (k + 1), pow_succ _ k]
    field_simp

private lemma psi_line (p : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) (u : ℝ) :
    profilePsi (p + u • EuclideanSpace.single e (1 : ℝ)) =
      ((1 + ‖p‖ ^ 2 / 12) + (p e / 6) * u + u ^ 2 / 12)⁻¹ := by
  rw [psi_eq]
  congr 1
  have hn : ‖EuclideanSpace.single e (1 : ℝ)‖ = 1 := by simp
  rw [norm_add_sq_real, norm_smul, inner_smul_right, mul_pow, hn]
  simp only [EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs, one_pow, mul_one,
    conj_trivial]
  ring

private lemma line_pos (p : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) (u : ℝ) :
    0 < (1 + ‖p‖ ^ 2 / 12) + (p e / 6) * u + u ^ 2 / 12 := by
  have := psi_pos (p + u • EuclideanSpace.single e (1 : ℝ))
  rw [psi_line] at this
  exact inv_pos.mp this

lemma deriv_psi_pow_line (b : ℕ) (p : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) :
    deriv (fun u : ℝ => profilePsi (p + u • EuclideanSpace.single e (1 : ℝ)) ^ b) 0 =
      -((b : ℝ) * (p e / 6)) * profilePsi p ^ (b + 1) := by
  have : (fun u : ℝ => profilePsi (p + u • EuclideanSpace.single e (1 : ℝ)) ^ b) =
      fun u : ℝ => (((1 + ‖p‖ ^ 2 / 12) + (p e / 6) * u + u ^ 2 / 12)⁻¹) ^ b := by
    funext u; rw [psi_line]
  rw [this, (hasDerivAt_invPow _ _ (line_pos p e) b 0).deriv]
  have h0 := psi_line p e 0
  rw [zero_smul, add_zero] at h0
  rw [← h0]; simp

lemma iteratedDeriv_two_psi_pow_line (b : ℕ) (p : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) :
    iteratedDeriv 2 (fun u : ℝ => profilePsi (p + u • EuclideanSpace.single e (1 : ℝ)) ^ b) 0 =
      -((b : ℝ) / 6) * profilePsi p ^ (b + 1) +
        (b : ℝ) * (b + 1) * (p e) ^ 2 / 36 * profilePsi p ^ (b + 2) := by
  set A : ℝ := 1 + ‖p‖ ^ 2 / 12 with hA
  set c : ℝ := p e / 6 with hc
  have hQ := line_pos p e
  have h1 : (fun u : ℝ => profilePsi (p + u • EuclideanSpace.single e (1 : ℝ)) ^ b) =
      fun u : ℝ => ((A + c * u + u ^ 2 / 12)⁻¹) ^ b := by
    funext u; rw [psi_line]
  have h2 : deriv (fun u : ℝ => ((A + c * u + u ^ 2 / 12)⁻¹) ^ b) =
      fun u => (-(b : ℝ) * (c + u / 6)) * ((A + c * u + u ^ 2 / 12)⁻¹) ^ (b + 1) :=
    funext fun u => (hasDerivAt_invPow A c hQ b u).deriv
  rw [h1, iteratedDeriv_succ, iteratedDeriv_one, h2]
  have hd : HasDerivAt (fun u : ℝ => (-(b : ℝ) * (c + u / 6))) (-(b : ℝ) * (1 / 6)) 0 := by
    have : HasDerivAt (fun u : ℝ => c + u / 6) (1 / 6) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const 6).const_add c
    exact this.const_mul _
  have := hd.mul (hasDerivAt_invPow A c hQ (b + 1) 0)
  refine this.deriv.trans ?_
  have h0 : ((A + c * 0 + 0 ^ 2 / 12)⁻¹) = profilePsi p := by
    have := psi_line p e 0
    rw [zero_smul, add_zero] at this
    exact this.symm
  rw [h0]
  simp only [zero_div, add_zero]
  rw [hc]
  push_cast
  ring

lemma laplacian_psi_pow (b : ℕ) (p : EuclideanSpace ℝ (Fin 6)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 6) => profilePsi y ^ b) p =
      (b : ℝ) * ((b : ℝ) - 2) / 3 * profilePsi p ^ (b + 1) -
        (b : ℝ) * (b + 1) / 3 * profilePsi p ^ (b + 2) := by
  rw [laplacian_eq_sum_lines _ p ((contDiff_psi.pow b).contDiffAt.of_le (by norm_num))]
  simp only [iteratedDeriv_two_psi_pow_line]
  have hn : ∑ e : Fin 6, (p e) ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ e : Fin 6, (-((b : ℝ) / 6) * profilePsi p ^ (b + 1) +
      (b : ℝ) * (b + 1) * (p e) ^ 2 / 36 * profilePsi p ^ (b + 2)) =
      6 * (-((b : ℝ) / 6) * profilePsi p ^ (b + 1)) +
        ((b : ℝ) * (b + 1) / 36 * profilePsi p ^ (b + 2)) * ∑ e : Fin 6, (p e) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hsum, hn]
  have h := psi_pos p
  have h1 : profilePsi p * (1 + ‖p‖ ^ 2 / 12) = 1 := by
    rw [psi_eq]; field_simp
  have h2 : ‖p‖ ^ 2 * profilePsi p = 12 * (1 - profilePsi p) := by nlinarith [h1]
  have h3 : ‖p‖ ^ 2 * profilePsi p ^ (b + 2) = 12 * (1 - profilePsi p) * profilePsi p ^ (b + 1) := by
    rw [pow_succ (profilePsi p) (b + 1)]
    calc ‖p‖ ^ 2 * (profilePsi p ^ (b + 1) * profilePsi p) =
        (‖p‖ ^ 2 * profilePsi p) * profilePsi p ^ (b + 1) := by ring
      _ = _ := by rw [h2]
  have : (b : ℝ) * (b + 1) / 36 * profilePsi p ^ (b + 2) * ‖p‖ ^ 2 =
      (b : ℝ) * (b + 1) / 36 * (‖p‖ ^ 2 * profilePsi p ^ (b + 2)) := by ring
  rw [this, h3]
  ring

lemma integrable_term (a b : ℕ) (hab : 4 ≤ a + b) (m : ℕ) (w : EuclideanSpace ℝ (Fin 6))
    (hw : ‖w‖ < 2) :
    Integrable (fun p => profilePsi p ^ a • iteratedFDeriv ℝ m (fun y => profilePsi y ^ b) (p + w))
      omegaMeasure := by
  obtain ⟨Cb, hCb⟩ := iteratedFDeriv_psi_pow_le m b
  have hint := (psi_pow_integral hab).1
  have hg : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 6) => profilePsi y ^ b) :=
    contDiff_psi.pow b
  refine Integrable.mono' (hint.const_mul (|Cb| * 2 ^ b)) ?_ (Filter.Eventually.of_forall fun p => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    exact (contDiff_psi.continuous.pow a).smul
        ((hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
          (continuous_id.add continuous_const))
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (psi_pos p) _)]
    have h1 := hCb (p + w)
    have h2 := psi_shift_le (p := p) hw
    have h3 : profilePsi (p + w) ^ b ≤ (2 * profilePsi p) ^ b :=
      pow_le_pow_left₀ (psi_pos _).le h2 b
    have hp := psi_pos p
    calc profilePsi p ^ a * ‖iteratedFDeriv ℝ m (fun y => profilePsi y ^ b) (p + w)‖
        ≤ profilePsi p ^ a * (|Cb| * profilePsi (p + w) ^ b) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos (psi_pos _) _).le)
      _ ≤ profilePsi p ^ a * (|Cb| * (2 * profilePsi p) ^ b) := by gcongr
      _ = _ := by rw [mul_pow, pow_add]; ring

lemma laplacian_integral_zero (a b : ℕ) (hab : 4 ≤ a + b) :
    Laplacian.laplacian (fun w : EuclideanSpace ℝ (Fin 6) =>
      ∫ p, profilePsi p ^ a * profilePsi (p + w) ^ b ∂omegaMeasure) 0 =
      ∫ p, profilePsi p ^ a * Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 6) =>
        profilePsi y ^ b) p ∂omegaMeasure := by
  obtain ⟨_, hd⟩ := integral_smooth a b hab 2
  have h0 : (0 : EuclideanSpace ℝ (Fin 6)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 2 := by
    simp
  have hD := hd 0 h0 2 le_rfl
  have := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun w : EuclideanSpace ℝ (Fin 6) =>
      ∫ p, profilePsi p ^ a * profilePsi (p + w) ^ b ∂omegaMeasure)
    (EuclideanSpace.basisFun (Fin 6) ℝ)) 0
  rw [this]
  simp only [hD]
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 6))‖ < 2 := by simp
  have hI := integrable_term a b hab 2 0 hnorm
  have key : ∀ i : Fin 6, (∫ p, profilePsi p ^ a • iteratedFDeriv ℝ 2 (fun y => profilePsi y ^ b)
      (p + 0) ∂omegaMeasure) ![(EuclideanSpace.basisFun (Fin 6) ℝ) i,
        (EuclideanSpace.basisFun (Fin 6) ℝ) i] =
      ∫ p, profilePsi p ^ a * iteratedFDeriv ℝ 2 (fun y => profilePsi y ^ b) p
        ![(EuclideanSpace.basisFun (Fin 6) ℝ) i, (EuclideanSpace.basisFun (Fin 6) ℝ) i]
          ∂omegaMeasure := by
    intro i
    rw [ContinuousMultilinearMap.integral_apply hI]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp
  simp only [key]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [← Finset.mul_sum]
    congr 1
    have := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (fun y : EuclideanSpace ℝ (Fin 6) => profilePsi y ^ b)
      (EuclideanSpace.basisFun (Fin 6) ℝ)) p
    simpa using this.symm
  · intro i _
    have := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 6)) ℝ
      ![(EuclideanSpace.basisFun (Fin 6) ℝ) i, (EuclideanSpace.basisFun (Fin 6) ℝ) i]).integrable_comp hI
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    simp

/-- The value `∫ ψ^n dω = 6/((n-1)(n-2)(n-3))`. -/
@[expose] noncomputable def kappa (n : ℕ) : ℝ := 6 / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))

lemma kappa_eq (n : ℕ) : kappa n = 6 / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := rfl

lemma laplacian_profile_zero (a b : ℕ) (hab : 4 ≤ a + b) :
    Laplacian.laplacian (fun w : EuclideanSpace ℝ (Fin 6) =>
      profilePsi w ^ 2 * ∫ p, profilePsi p ^ a * profilePsi (p + w) ^ b ∂omegaMeasure) 0 =
      -2 * kappa (a + b) + (b : ℝ) * ((b : ℝ) - 2) / 3 * kappa (a + b + 1) -
        (b : ℝ) * (b + 1) / 3 * kappa (a + b + 2) := by
  obtain ⟨hs, _⟩ := integral_smooth a b hab 2
  set I : EuclideanSpace ℝ (Fin 6) → ℝ := fun w =>
    ∫ p, profilePsi p ^ a * profilePsi (p + w) ^ b ∂omegaMeasure with hI
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 2 ∈ nhds 0 :=
    Metric.ball_mem_nhds _ (by norm_num)
  have hIc : ContDiffAt ℝ 2 I 0 := (hs.contDiffAt hball)
  have hψc : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 6) => profilePsi w ^ 2) 0 :=
    ((contDiff_psi.pow 2).contDiffAt).of_le (by norm_num)
  have hPc : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 6) => profilePsi w ^ 2 * I w) 0 :=
    hψc.mul hIc
  rw [laplacian_eq_sum_lines _ 0 hPc]
  have hline : ∀ e : Fin 6, iteratedDeriv 2 (fun u : ℝ =>
      profilePsi (0 + u • EuclideanSpace.single e (1 : ℝ)) ^ 2 *
        I (0 + u • EuclideanSpace.single e (1 : ℝ))) 0 =
      -(1 / 3) * I 0 + iteratedDeriv 2 (fun u : ℝ => I (0 + u • EuclideanSpace.single e (1 : ℝ))) 0 := by
    intro e
    have hl : ContDiffAt ℝ 2 (fun u : ℝ => (0 : EuclideanSpace ℝ (Fin 6)) + u • EuclideanSpace.single e (1 : ℝ)) 0 :=
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    have hg : ContDiffAt ℝ 2 (fun u : ℝ =>
        profilePsi (0 + u • EuclideanSpace.single e (1 : ℝ)) ^ 2) 0 :=
      ((contDiff_psi.pow 2).contDiffAt.of_le (by norm_num)).comp 0 hl
    have hh : ContDiffAt ℝ 2 (fun u : ℝ => I (0 + u • EuclideanSpace.single e (1 : ℝ))) 0 := by
      have : ContDiffAt ℝ 2 I ((fun u : ℝ => (0 : EuclideanSpace ℝ (Fin 6)) +
          u • EuclideanSpace.single e (1 : ℝ)) 0) := by simpa using hIc
      exact ContDiffAt.comp (g := I) (f := fun u : ℝ => (0 : EuclideanSpace ℝ (Fin 6)) +
        u • EuclideanSpace.single e (1 : ℝ)) 0 this hl
    rw [iteratedDeriv_two_mul hg hh, iteratedDeriv_two_psi_pow_line, deriv_psi_pow_line]
    have h0 : profilePsi (0 : EuclideanSpace ℝ (Fin 6)) = 1 := by
      simp [profilePsi]
    simp only [zero_smul, add_zero, h0, PiLp.zero_apply, one_pow]
    ring
  simp only [hline, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← laplacian_eq_sum_lines I 0 hIc]
  have hI0 : I 0 = kappa (a + b) := by
    simp only [hI, add_zero, ← pow_add]
    exact (psi_pow_integral hab).2
  have hLI := laplacian_integral_zero a b hab
  rw [show (fun w : EuclideanSpace ℝ (Fin 6) =>
      ∫ p, profilePsi p ^ a * profilePsi (p + w) ^ b ∂omegaMeasure) = I from rfl] at hLI
  rw [hLI, hI0]
  simp only [laplacian_psi_pow]
  obtain ⟨i1, v1⟩ := psi_pow_integral (n := a + b + 1) (by omega)
  obtain ⟨i2, v2⟩ := psi_pow_integral (n := a + b + 2) (by omega)
  have e : (fun p => profilePsi p ^ a * ((b : ℝ) * ((b : ℝ) - 2) / 3 * profilePsi p ^ (b + 1) -
      (b : ℝ) * (b + 1) / 3 * profilePsi p ^ (b + 2))) =
      fun p => (b : ℝ) * ((b : ℝ) - 2) / 3 * profilePsi p ^ (a + b + 1) -
        (b : ℝ) * (b + 1) / 3 * profilePsi p ^ (a + b + 2) := by
    funext p; ring
  rw [e, integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    v1, v2]
  unfold kappa
  push_cast
  ring

end Auxiliary861

end Z6

end
