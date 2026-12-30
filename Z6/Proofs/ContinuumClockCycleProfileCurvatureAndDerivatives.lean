module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Foundations.ContinuumIntegrals

/-! # Curvature and derivative bounds of the tested two-frequency cycle profile -/

open Filter MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate ContDiff RealInnerProductSpace

public section

namespace Z6

namespace Auxiliary740

private abbrev E := EuclideanSpace ℝ (Fin 6)

private noncomputable def vL : E →L[ℝ] (E →L[ℝ] ℝ) :=
  (1 / 6 : ℝ) • (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).toContinuousLinearMap

private lemma vL_apply (x u : E) : vL x u = (1 / 6 : ℝ) * inner ℝ x u := by
  simp [vL]

private lemma psi_eq (x : E) : profilePsi x = (1 + ‖x‖ ^ 2 / 12)⁻¹ := by
  simp [profilePsi]

private lemma q_pos (x : E) : 0 < 1 + ‖x‖ ^ 2 / 12 := by positivity

private lemma hasFDerivAt_q (x : E) :
    HasFDerivAt (fun y : E => 1 + ‖y‖ ^ 2 / 12) (vL x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := (h.const_smul (1 / 12 : ℝ)).const_add 1
  convert h2 using 1
  · ext y; simp [div_eq_inv_mul]
  · ext u
    simp [vL_apply]
    ring

private lemma hasFDerivAt_psi_pow (m : ℕ) (x : E) :
    HasFDerivAt (fun y : E => profilePsi y ^ m)
      ((-((m : ℝ) * profilePsi x ^ (m + 1))) • vL x) x := by
  have hg : ∀ t : ℝ, t ≠ 0 → HasDerivAt (fun t : ℝ => (t⁻¹) ^ m) (-((m : ℝ) * t⁻¹ ^ (m + 1))) t := by
    intro t ht
    have h1 := (hasDerivAt_inv ht).pow m
    convert h1 using 1
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      have : (t ^ 2)⁻¹ = t⁻¹ * t⁻¹ := by rw [sq, mul_inv]
      rw [this]
      push_cast
      ring
  have h := (hg _ (q_pos x).ne').comp_hasFDerivAt x (hasFDerivAt_q x)
  have e : (fun y : E => profilePsi y ^ m) = ((fun t : ℝ => (t⁻¹) ^ m) ∘ fun y : E => 1 + ‖y‖ ^ 2 / 12) := by
    funext y; simp [psi_eq]
  rw [e, psi_eq]
  exact h

private lemma psi_pos (x : E) : 0 < profilePsi x := by
  rw [psi_eq]; exact inv_pos.2 (q_pos x)

private lemma psi_le_one (x : E) : profilePsi x ≤ 1 := by
  rw [psi_eq]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖x‖])

private lemma psi_mul_q (x : E) : profilePsi x * (1 + ‖x‖ ^ 2 / 12) = 1 := by
  rw [psi_eq]; exact inv_mul_cancel₀ (q_pos x).ne'

private lemma contDiff_psi : ContDiff ℝ ∞ profilePsi := by
  have : profilePsi = fun x : E => (1 + ‖x‖ ^ 2 / 12)⁻¹ := funext psi_eq
  rw [this]
  exact (contDiff_const.add ((contDiff_norm_sq ℝ).div_const 12)).inv (fun x => (q_pos x).ne')

private lemma fderiv_psi_pow (m : ℕ) :
    fderiv ℝ (fun y : E => profilePsi y ^ m) =
      fun y => profilePsi y ^ (m + 1) • (((-(m : ℝ)) • vL) y) := by
  funext y
  rw [(hasFDerivAt_psi_pow m y).fderiv]
  ext u
  simp
  ring

private lemma norm_iteratedFDeriv_clm (L : E →L[ℝ] (E →L[ℝ] ℝ)) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (⇑L) x‖ ≤ ‖L‖ * (1 + ‖x‖) := by
  rcases k with _ | _ | k
  · rw [norm_iteratedFDeriv_zero]
    nlinarith [L.le_opNorm x, norm_nonneg L, norm_nonneg x]
  · rw [norm_iteratedFDeriv_one, L.fderiv]
    nlinarith [norm_nonneg L, norm_nonneg x]
  · rw [← norm_iteratedFDeriv_fderiv]
    have : fderiv ℝ (⇑L) = fun _ => L := funext fun y => L.fderiv
    rw [this, iteratedFDeriv_succ_const]
    simp only [Pi.zero_apply, norm_zero]
    positivity

private lemma psi_mul_one_add (x : E) : (1 + ‖x‖) * profilePsi x ≤ 12 := by
  have h := psi_mul_q x
  have hp := psi_pos x
  nlinarith [sq_nonneg (‖x‖ - 6), norm_nonneg x]

private lemma psi_pow_iter : ∀ (j m : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : E, ‖iteratedFDeriv ℝ j (fun y : E => profilePsi y ^ m) x‖ ≤ C * profilePsi x ^ m := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro m
    rcases j with _ | j
    · exact ⟨1, zero_le_one, fun x => by simp [abs_of_pos (psi_pos x)]⟩
    · have hC : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (i ≤ j → ∀ x : E,
          ‖iteratedFDeriv ℝ i (fun y : E => profilePsi y ^ (m + 1)) x‖ ≤
            C * profilePsi x ^ (m + 1)) := by
        intro i
        by_cases hi : i ≤ j
        · obtain ⟨C, h0, h1⟩ := ih i (by omega) (m + 1)
          exact ⟨C, h0, fun _ => h1⟩
        · exact ⟨0, le_rfl, fun h => absurd h hi⟩
      choose Cf hCf0 hCf using hC
      set Lm : E →L[ℝ] (E →L[ℝ] ℝ) := (-(m : ℝ)) • vL with hLm
      refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cf i * (‖Lm‖ * 12), ?_, fun x => ?_⟩
      · exact Finset.sum_nonneg fun i _ => by
          have := hCf0 i
          positivity
      · rw [← norm_iteratedFDeriv_fderiv, fderiv_psi_pow m]
        have hf : ContDiff ℝ ∞ (fun y : E => profilePsi y ^ (m + 1)) := contDiff_psi.pow _
        have hg : ContDiff ℝ ∞ (⇑Lm) := Lm.contDiff
        refine (norm_iteratedFDeriv_smul_le hf hg x (n := j) (by exact_mod_cast le_top)).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
        have h1 := hCf i hij x
        have h2 := norm_iteratedFDeriv_clm Lm (j - i) x
        have h3 : (1 + ‖x‖) * profilePsi x ^ (m + 1) ≤ 12 * profilePsi x ^ m := by
          have := psi_mul_one_add x
          have hp : 0 ≤ profilePsi x ^ m := (pow_pos (psi_pos x) m).le
          calc (1 + ‖x‖) * profilePsi x ^ (m + 1) = ((1 + ‖x‖) * profilePsi x) * profilePsi x ^ m := by ring
            _ ≤ 12 * profilePsi x ^ m := by gcongr
        have hc : (0 : ℝ) ≤ (j.choose i : ℝ) := by positivity
        have hC0 := hCf0 i
        have hpp : 0 ≤ profilePsi x := (psi_pos x).le
        calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y : E => profilePsi y ^ (m + 1)) x‖ *
              ‖iteratedFDeriv ℝ (j - i) (⇑Lm) x‖
            ≤ (j.choose i : ℝ) * (Cf i * profilePsi x ^ (m + 1)) * (‖Lm‖ * (1 + ‖x‖)) := by
              gcongr
          _ = (j.choose i : ℝ) * Cf i * ‖Lm‖ * ((1 + ‖x‖) * profilePsi x ^ (m + 1)) := by ring
          _ ≤ (j.choose i : ℝ) * Cf i * ‖Lm‖ * (12 * profilePsi x ^ m) := by
              have := hCf0 i
              gcongr
          _ = (j.choose i : ℝ) * Cf i * (‖Lm‖ * 12) * profilePsi x ^ m := by ring

private def Good {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : E → F) : Prop :=
  ContDiff ℝ ∞ k ∧ ∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j k x‖ ≤ C * profilePsi x ^ 2

private lemma good_psi_sq : Good (fun y : E => profilePsi y ^ 2) :=
  ⟨contDiff_psi.pow 2, fun j => by
    obtain ⟨C, _, h⟩ := psi_pow_iter j 2
    exact ⟨C, h⟩⟩

private lemma good_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : E → F}
    (hk : Good k) : Good (fderiv ℝ k) := by
  refine ⟨hk.1.fderiv_right (by simp), fun j => ?_⟩
  obtain ⟨C, hC⟩ := hk.2 (j + 1)
  exact ⟨C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hC x⟩

private lemma psi_shift_le (p w : E) : profilePsi (p + w) ≤ (2 + ‖w‖ ^ 2 / 6) * profilePsi p := by
  have h1 : ‖p‖ ≤ ‖p + w‖ + ‖w‖ := by
    have := norm_sub_le (p + w) w
    simpa using this
  have h2 : ‖p‖ ^ 2 ≤ 2 * ‖p + w‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖p + w‖ - ‖w‖), norm_nonneg p, norm_nonneg w, norm_nonneg (p + w)]
  have hq : 1 + ‖p‖ ^ 2 / 12 ≤ (2 + ‖w‖ ^ 2 / 6) * (1 + ‖p + w‖ ^ 2 / 12) := by
    nlinarith [sq_nonneg ‖p + w‖, sq_nonneg ‖w‖, mul_nonneg (sq_nonneg ‖w‖) (sq_nonneg ‖p + w‖)]
  have hp := q_pos p
  have hpw := q_pos (p + w)
  rw [psi_eq, psi_eq]
  rw [show (1 + ‖p + w‖ ^ 2 / 12)⁻¹ = (1 + ‖p‖ ^ 2 / 12)⁻¹ *
      ((1 + ‖p‖ ^ 2 / 12) / (1 + ‖p + w‖ ^ 2 / 12)) by field_simp]
  rw [mul_comm (2 + ‖w‖ ^ 2 / 6)]
  gcongr
  rw [div_le_iff₀ hpw]
  exact hq

private lemma integrable_psi_pow (N : ℕ) (hN : 3 < N) :
    Integrable (fun p : E => profilePsi p ^ N) omegaMeasure := by
  have := (continuum_integrals.1 (N : ℝ) (by exact_mod_cast hN)).1
  simp only [Real.rpow_natCast] at this
  exact this.smul_measure ENNReal.ofReal_ne_top

private def Wt (R : ℕ) (h : E → ℝ) : Prop :=
  2 ≤ R ∧ Continuous h ∧ ∀ p, ‖h p‖ ≤ profilePsi p ^ R

private lemma dom_bound {R : ℕ} {h : E → ℝ} (hW : Wt R h) {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : E → G} {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C * profilePsi x ^ 2) {ρ : ℝ}
    {w : E} (hw : ‖w‖ ≤ ρ) (p : E) :
    ‖h p • g (p + w)‖ ≤ C * (2 + ρ ^ 2 / 6) ^ 2 * profilePsi p ^ (R + 2) := by
  have hC0 : 0 ≤ C := by
    have h0 := (norm_nonneg (g 0)).trans (hC 0)
    have := psi_pos (0 : E)
    by_contra hneg
    have hneg' := not_le.mp hneg
    nlinarith [pow_pos this 2]
  have hp := psi_pos p
  have hp0 : 0 ≤ profilePsi p := hp.le
  have h1 : ‖h p‖ ≤ profilePsi p ^ R := hW.2.2 p
  have h2 := hC (p + w)
  have h3 := psi_shift_le p w
  have hA : (2 + ‖w‖ ^ 2 / 6) ≤ (2 + ρ ^ 2 / 6) := by
    have : ‖w‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
    linarith
  have h4 : profilePsi (p + w) ≤ (2 + ρ ^ 2 / 6) * profilePsi p :=
    h3.trans (by gcongr)
  have h5 : profilePsi (p + w) ^ 2 ≤ ((2 + ρ ^ 2 / 6) * profilePsi p) ^ 2 :=
    pow_le_pow_left₀ (psi_pos _).le h4 2
  rw [norm_smul]
  calc ‖h p‖ * ‖g (p + w)‖ ≤ profilePsi p ^ R * (C * profilePsi (p + w) ^ 2) := by
        gcongr
    _ ≤ profilePsi p ^ R * (C * ((2 + ρ ^ 2 / 6) * profilePsi p) ^ 2) := by gcongr
    _ = C * (2 + ρ ^ 2 / 6) ^ 2 * profilePsi p ^ (R + 2) := by ring

private lemma integrable_integrand {R : ℕ} {h : E → ℝ} (hW : Wt R h) {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C * profilePsi x ^ 2) (w : E) :
    Integrable (fun p => h p • g (p + w)) omegaMeasure := by
  refine ((integrable_psi_pow (R + 2) (by have := hW.1; omega)).const_mul
    (C * (2 + ‖w‖ ^ 2 / 6) ^ 2)).mono' ?_ (ae_of_all _ fun p => ?_)
  · exact (hW.2.1.smul (hg.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  · simpa only [mul_assoc] using dom_bound hW hC (le_refl ‖w‖) p

private noncomputable def Iop {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : E → ℝ)
    (k : E → F) (w : E) : F :=
  ∫ p, h p • k (p + w) ∂omegaMeasure

private lemma hasFDerivAt_Iop {R : ℕ} {h : E → ℝ} (hW : Wt R h) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : E → F} (hk : Good k)
    (w₀ : E) : HasFDerivAt (Iop h k) (Iop h (fderiv ℝ k) w₀) w₀ := by
  obtain ⟨C0, hC0⟩ := hk.2 0
  obtain ⟨C1, hC1⟩ := hk.2 1
  have hkd : Differentiable ℝ k := hk.1.differentiable (by simp)
  have hk0 : ∀ x, ‖k x‖ ≤ C0 * profilePsi x ^ 2 := fun x => by simpa using hC0 x
  have hk1 : ∀ x, ‖fderiv ℝ k x‖ ≤ C1 * profilePsi x ^ 2 := fun x => by
    simpa [norm_iteratedFDeriv_one] using hC1 x
  have hkc : Continuous k := hk.1.continuous
  have hkdc : Continuous (fderiv ℝ k) := hk.1.continuous_fderiv (by simp)
  have := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := omegaMeasure)
    (F := fun x a => h a • k (a + x)) (F' := fun x a => h a • fderiv ℝ k (a + x))
    (x₀ := w₀) (s := Metric.ball w₀ 1)
    (bound := fun a => C1 * (2 + (‖w₀‖ + 1) ^ 2 / 6) ^ 2 * profilePsi a ^ (R + 2))
    (Metric.ball_mem_nhds _ one_pos)
    (Filter.Eventually.of_forall fun x =>
      (hW.2.1.smul (hkc.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
    (integrable_integrand hW hkc hk0 w₀)
    (hW.2.1.smul (hkdc.comp (continuous_id.add continuous_const))).aestronglyMeasurable
    (ae_of_all _ fun a x hx => by
      refine dom_bound hW hk1 (ρ := ‖w₀‖ + 1) ?_ a
      have : ‖x - w₀‖ < 1 := by simpa [dist_eq_norm] using hx
      have := norm_le_insert' x w₀
      linarith)
    ((integrable_psi_pow (R + 2) (by have := hW.1; omega)).const_mul _)
    (ae_of_all _ fun a x _ => by
      have h1 : HasFDerivAt (fun y : E => a + y) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).const_add a
      have h2 := ((hkd (a + x)).hasFDerivAt.comp x h1).const_smul (h a)
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2)
  exact this

private instance : omegaMeasure.IsAddRightInvariant := by
  unfold omegaMeasure
  infer_instance

private lemma fderiv_Iop {R : ℕ} {h : E → ℝ} (hW : Wt R h) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : E → F} (hk : Good k) :
    fderiv ℝ (Iop h k) = Iop h (fderiv ℝ k) :=
  funext fun w => (hasFDerivAt_Iop hW hk w).fderiv

private lemma Iop_bound0 {R : ℕ} (hR : 2 ≤ R) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : E → F} (hk : Good k) :
    ∃ C : ℝ, ∀ h : E → ℝ, Wt R h → ∀ w, ‖Iop h k w‖ ≤ C := by
  obtain ⟨C0, hC0⟩ := hk.2 0
  have hk0 : ∀ x, ‖k x‖ ≤ C0 * profilePsi x ^ 2 := fun x => by simpa using hC0 x
  have hC0nn : 0 ≤ C0 := by
    have h0 := (norm_nonneg (k 0)).trans (hk0 0)
    have := psi_pos (0 : E)
    by_contra hneg
    have hneg' := not_le.mp hneg
    nlinarith [pow_pos this 2]
  have hI1 : Integrable (fun p : E => profilePsi p ^ (2 * R)) omegaMeasure :=
    integrable_psi_pow _ (by omega)
  have hI2 : Integrable (fun p : E => profilePsi p ^ 4) omegaMeasure :=
    integrable_psi_pow _ (by omega)
  refine ⟨C0 / 2 * ((∫ p, profilePsi p ^ (2 * R) ∂omegaMeasure) +
    ∫ p, profilePsi p ^ 4 ∂omegaMeasure), fun h hW w => ?_⟩
  have hI3 : Integrable (fun p : E => profilePsi (p + w) ^ 4) omegaMeasure :=
    hI2.comp_add_right w
  have hI3' : ∫ p, profilePsi (p + w) ^ 4 ∂omegaMeasure = ∫ p, profilePsi p ^ 4 ∂omegaMeasure :=
    integral_add_right_eq_self (fun p : E => profilePsi p ^ 4) w
  have hg : Integrable (fun p : E => C0 / 2 * (profilePsi p ^ (2 * R) + profilePsi (p + w) ^ 4))
      omegaMeasure := (hI1.add hI3).const_mul _
  calc ‖Iop h k w‖ ≤ ∫ p, ‖h p • k (p + w)‖ ∂omegaMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ p, C0 / 2 * (profilePsi p ^ (2 * R) + profilePsi (p + w) ^ 4) ∂omegaMeasure := by
        refine integral_mono_of_nonneg (ae_of_all _ fun p => norm_nonneg _) hg
          (ae_of_all _ fun p => ?_)
        dsimp only
        rw [norm_smul]
        have h1 := hW.2.2 p
        have h2 := hk0 (p + w)
        have hp := psi_pos p
        have hp2 := psi_pos (p + w)
        calc ‖h p‖ * ‖k (p + w)‖ ≤ profilePsi p ^ R * (C0 * profilePsi (p + w) ^ 2) := by gcongr
          _ ≤ C0 / 2 * (profilePsi p ^ (2 * R) + profilePsi (p + w) ^ 4) := by
              have : 2 * (profilePsi p ^ R * profilePsi (p + w) ^ 2) ≤
                  profilePsi p ^ (2 * R) + profilePsi (p + w) ^ 4 := by
                have e1 : profilePsi p ^ (2 * R) = (profilePsi p ^ R) ^ 2 := pow_mul' _ _ _
                have e2 : profilePsi (p + w) ^ 4 = (profilePsi (p + w) ^ 2) ^ 2 := by ring
                rw [e1, e2]
                nlinarith [sq_nonneg (profilePsi p ^ R - profilePsi (p + w) ^ 2)]
              nlinarith
    _ = C0 / 2 * ((∫ p, profilePsi p ^ (2 * R) ∂omegaMeasure) +
          ∫ p, profilePsi p ^ 4 ∂omegaMeasure) := by
        rw [integral_const_mul, integral_add hI1 hI3, hI3']

private lemma main_Iop {R : ℕ} (hR : 2 ≤ R) : ∀ n : ℕ, ∀ (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (k : E → F), Good k →
    (∀ h : E → ℝ, Wt R h → ContDiff ℝ n (Iop h k)) ∧
    ∀ j : ℕ, j ≤ n → ∃ C : ℝ, ∀ h : E → ℝ, Wt R h → ∀ w, ‖iteratedFDeriv ℝ j (Iop h k) w‖ ≤ C := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ k hk
    refine ⟨fun h hW => ?_, fun j hj => ?_⟩
    · have : Continuous (Iop h k) :=
        continuous_iff_continuousAt.2 fun w => (hasFDerivAt_Iop hW hk w).continuousAt
      have h0 : ContDiff ℝ 0 (Iop h k) := contDiff_zero.2 this
      simpa using h0
    · obtain rfl : j = 0 := by omega
      obtain ⟨C, hC⟩ := Iop_bound0 hR hk
      exact ⟨C, fun h hW w => by rw [norm_iteratedFDeriv_zero]; exact hC h hW w⟩
  | succ n ih =>
    intro F _ _ _ k hk
    obtain ⟨hsm, hbd⟩ := ih (E →L[ℝ] F) (fderiv ℝ k) (good_fderiv hk)
    refine ⟨fun h hW => ?_, fun j hj => ?_⟩
    · have hd : Differentiable ℝ (Iop h k) := fun w => (hasFDerivAt_Iop hW hk w).differentiableAt
      have e : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
      rw [e, contDiff_succ_iff_fderiv]
      refine ⟨hd, fun h => absurd h (by simp), ?_⟩
      rw [fderiv_Iop hW hk]
      exact hsm h hW
    · rcases j with _ | j
      · obtain ⟨C, hC⟩ := Iop_bound0 hR hk
        exact ⟨C, fun h hW w => by rw [norm_iteratedFDeriv_zero]; exact hC h hW w⟩
      · obtain ⟨C, hC⟩ := hbd j (by omega)
        refine ⟨C, fun h hW w => ?_⟩
        rw [← norm_iteratedFDeriv_fderiv, fderiv_Iop hW hk]
        exact hC h hW w

private lemma second_deriv_psi_sq (p u v : E) :
    fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) p v u =
      -(1 / 3) * profilePsi p ^ 3 * inner ℝ v u +
        (1 / 6) * profilePsi p ^ 4 * (inner ℝ p v * inner ℝ p u) := by
  rw [fderiv_psi_pow 2]
  have hd := (hasFDerivAt_psi_pow 3 p).smul (((-((2 : ℕ) : ℝ)) • vL).hasFDerivAt (x := p))
  have e : (fun y : E => profilePsi y ^ (2 + 1) • (((-((2 : ℕ) : ℝ)) • vL) y)) =
      (fun y : E => profilePsi y ^ 3) • ⇑((-((2 : ℕ) : ℝ)) • vL) := rfl
  rw [e, hd.fderiv]
  simp [vL_apply]
  ring

private lemma lap_psi_sq (p : E) :
    ∑ i, fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) p
      ((EuclideanSpace.basisFun (Fin 6) ℝ) i) ((EuclideanSpace.basisFun (Fin 6) ℝ) i) =
      -2 * profilePsi p ^ 4 := by
  set b := EuclideanSpace.basisFun (Fin 6) ℝ with hb
  simp_rw [second_deriv_psi_sq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ i, inner ℝ (b i) (b i) = 6 := by
    simp [hb]
  have h2 : ∑ i, (inner ℝ p (b i) * inner ℝ p (b i)) = ‖p‖ ^ 2 := by
    have := b.sum_inner_mul_inner p p
    simp_rw [real_inner_comm p (b _)] at this
    rw [this, real_inner_self_eq_norm_sq]
  rw [h1, h2]
  have hq := psi_mul_q p
  have hp := psi_pos p
  have : ‖p‖ ^ 2 = 12 * (1 / profilePsi p - 1) := by
    field_simp
    nlinarith
  rw [this]
  field_simp
  ring

private lemma good_fderiv2 : Good (fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2))) :=
  good_fderiv (good_fderiv good_psi_sq)

private lemma integrable_D2_apply {R : ℕ} {h : E → ℝ} (hW : Wt R h) (w v : E) :
    Integrable (fun p => h p • fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) (p + w) v)
      omegaMeasure := by
  have hg := good_fderiv2
  obtain ⟨C, hC⟩ := hg.2 0
  refine integrable_integrand hW (g := fun x => fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) x v)
    (C := C * ‖v‖) (hg.1.continuous.clm_apply continuous_const) (fun x => ?_) w
  have h1 := hC x
  rw [norm_iteratedFDeriv_zero] at h1
  calc ‖fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) x v‖
      ≤ ‖fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * profilePsi x ^ 2 * ‖v‖ := by gcongr
    _ = C * ‖v‖ * profilePsi x ^ 2 := by ring

private lemma integrable_D2_apply2 {R : ℕ} {h : E → ℝ} (hW : Wt R h) (w v u : E) :
    Integrable (fun p => h p * fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) (p + w) v u)
      omegaMeasure := by
  have hg := good_fderiv2
  obtain ⟨C, hC⟩ := hg.2 0
  refine integrable_integrand hW (g := fun x => fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) x v u)
    (C := C * ‖v‖ * ‖u‖)
    ((hg.1.continuous.clm_apply continuous_const).clm_apply continuous_const) (fun x => ?_) w
  have h1 := hC x
  rw [norm_iteratedFDeriv_zero] at h1
  have h2 : ‖fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) x v u‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) x‖ * ‖v‖ * ‖u‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact ContinuousLinearMap.le_opNorm _ _))
  calc ‖fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) x v u‖
      ≤ ‖fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) x‖ * ‖v‖ * ‖u‖ := h2
    _ ≤ C * profilePsi x ^ 2 * ‖v‖ * ‖u‖ := by gcongr
    _ = C * ‖v‖ * ‖u‖ * profilePsi x ^ 2 := by ring

private lemma Iop_apply2 {R : ℕ} {h : E → ℝ} (hW : Wt R h) (w v u : E) :
    Iop h (fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2))) w v u =
      ∫ p, h p * fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) (p + w) v u ∂omegaMeasure := by
  have hg := good_fderiv2
  obtain ⟨C, hC⟩ := hg.2 0
  have hC' : ∀ x, ‖fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) x‖ ≤
      C * profilePsi x ^ 2 := fun x => by simpa using hC x
  have hi := integrable_integrand hW hg.1.continuous hC' w
  have hi2 := integrable_D2_apply hW w v
  unfold Iop
  rw [ContinuousLinearMap.integral_apply hi v]
  simp only [smul_apply]
  rw [ContinuousLinearMap.integral_apply hi2 u]
  simp

private lemma lap_Iop {R : ℕ} {h : E → ℝ} (hW : Wt R h) :
    ∑ i, fderiv ℝ (fderiv ℝ (Iop h (fun y : E => profilePsi y ^ 2))) 0
      ((EuclideanSpace.basisFun (Fin 6) ℝ) i) ((EuclideanSpace.basisFun (Fin 6) ℝ) i) =
      -2 * ∫ p, h p * profilePsi p ^ 4 ∂omegaMeasure := by
  have e1 : fderiv ℝ (fderiv ℝ (Iop h (fun y : E => profilePsi y ^ 2))) =
      Iop h (fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2))) := by
    rw [fderiv_Iop hW good_psi_sq, fderiv_Iop hW (good_fderiv good_psi_sq)]
  rw [e1]
  simp_rw [Iop_apply2 hW]
  rw [← integral_finsetSum _ (fun i _ => integrable_D2_apply2 hW 0 _ _)]
  have : ∀ p : E, ∑ i, h p * fderiv ℝ (fderiv ℝ (fun y : E => profilePsi y ^ 2)) (p + 0)
      ((EuclideanSpace.basisFun (Fin 6) ℝ) i) ((EuclideanSpace.basisFun (Fin 6) ℝ) i) =
      -2 * (h p * profilePsi p ^ 4) := fun p => by
    rw [← Finset.mul_sum, add_zero, lap_psi_sq]; ring
  simp_rw [this]
  rw [integral_const_mul]

private lemma differentiable_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ ∞ f) : Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)

private lemma lap_prod {R : ℕ} (hR : 2 ≤ R) {h : E → ℝ} (hW : Wt R h) :
    -Laplacian.laplacian (fun w : E => profilePsi w ^ 2 * Iop h (fun y : E => profilePsi y ^ 2) w) 0 =
      2 * Iop h (fun y : E => profilePsi y ^ 2) 0 + 2 * ∫ p, h p * profilePsi p ^ 4 ∂omegaMeasure := by
  set a : E → ℝ := fun y => profilePsi y ^ 2 with ha_def
  set b : E → ℝ := Iop h a with hb_def
  have ha : ContDiff ℝ ∞ a := contDiff_psi.pow 2
  have hb : ContDiff ℝ ∞ b :=
    contDiff_infty.2 fun n => (main_Iop hR n ℝ a good_psi_sq).1 h hW
  have hDa0 : fderiv ℝ a 0 = 0 := by
    rw [ha_def, fderiv_psi_pow]
    simp
  have ha0 : a 0 = 1 := by simp [ha_def, profilePsi]
  have e1 : fderiv ℝ (fun w => a w * b w) =
      fun w => a w • fderiv ℝ b w + b w • fderiv ℝ a w :=
    funext fun w => fderiv_mul (ha.differentiable (by simp) w) (hb.differentiable (by simp) w)
  have h1 := (ha.differentiable (by simp) 0).hasFDerivAt.smul
    ((differentiable_fderiv hb) 0).hasFDerivAt
  have h2 := (hb.differentiable (by simp) 0).hasFDerivAt.smul
    ((differentiable_fderiv ha) 0).hasFDerivAt
  have key : ∀ v u : E, fderiv ℝ (fderiv ℝ (fun w => a w * b w)) 0 v u =
      fderiv ℝ (fderiv ℝ b) 0 v u + b 0 * fderiv ℝ (fderiv ℝ a) 0 v u := by
    intro v u
    have e2 : HasFDerivAt (fun w => a w • fderiv ℝ b w + b w • fderiv ℝ a w) _ 0 := h1.add h2
    rw [e1, e2.fderiv]
    simp [hDa0, ha0]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 6) ℝ)]
  beta_reduce
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (fun w : E => profilePsi w ^ 2 * b w) = fun w => a w * b w from rfl]
  simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [lap_Iop hW, lap_psi_sq, show profilePsi (0 : E) = 1 by simp [profilePsi]]
  ring

private noncomputable def hfun (R : ℕ) (z : ℝ) (p : E) : ℝ :=
  profilePsi p ^ R * (1 + z * profilePsi p)⁻¹

private lemma continuous_psi : Continuous profilePsi := contDiff_psi.continuous

private lemma wt_hfun {R : ℕ} (hR : 2 ≤ R) {z : ℝ} (hz : 0 ≤ z) : Wt R (hfun R z) := by
  have hden : ∀ p : E, 1 ≤ 1 + z * profilePsi p := fun p => by
    have := mul_nonneg hz (psi_pos p).le
    linarith
  refine ⟨hR, ?_, fun p => ?_⟩
  · unfold hfun
    exact (continuous_psi.pow R).mul
      ((continuous_const.add (continuous_const.mul continuous_psi)).inv₀
        fun p => (zero_lt_one.trans_le (hden p)).ne')
  · unfold hfun
    have h1 : (1 + z * profilePsi p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hden p)
    have h2 : 0 ≤ (1 + z * profilePsi p)⁻¹ := inv_nonneg.2 (zero_le_one.trans (hden p))
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (psi_pos p).le R), Real.norm_of_nonneg h2]
    have h3 : 0 ≤ profilePsi p ^ R := pow_nonneg (psi_pos p).le R
    calc profilePsi p ^ R * (1 + z * profilePsi p)⁻¹ ≤ profilePsi p ^ R * 1 := by gcongr
      _ = profilePsi p ^ R := mul_one _

private lemma tested_eq (R : ℕ) (hR : 2 ≤ R) (z : ℝ) (hz : F22.IsRadialClockParameter z) (w : E) :
    testedTwoFrequencyCycleProfile R hR w z hz =
      profilePsi w ^ 2 * Iop (hfun R z) (fun y : E => profilePsi y ^ 2) w := by
  unfold testedTwoFrequencyCycleProfile Iop hfun
  simp only [RCLike.ofReal_real_eq_id, id]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [smul_eq_mul]
  ring

private instance radial_fin : IsFiniteMeasure clockRadialMeasure := by
  unfold clockRadialMeasure
  apply isFiniteMeasure_withDensity_ofReal
  exact (((by fun_prop : Continuous fun r : ℝ => 3 * (1 - r) ^ 2).integrableOn_Icc
    (a := 0) (b := 1)).mono_set Set.Ioo_subset_Icc_self).hasFiniteIntegral

private lemma radial_ae_mem : ∀ᵐ r ∂clockRadialMeasure, r ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold clockRadialMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

private lemma int_eq (f : ℝ → ℝ) :
    ∫ r, f r ∂clockRadialMeasure = ∫ r in (0 : ℝ)..1, (3 * (1 - r) ^ 2) • f r := by
  unfold clockRadialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (ENNReal.ofReal (3 * (1 - x) ^ 2)).toReal • f x = (3 * (1 - x) ^ 2) • f x := by
    intro x _
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [setIntegral_congr_fun measurableSet_Ioo this, ← integral_Ioc_eq_integral_Ioo]

private lemma phi_meas (z : ℝ) (k : ℕ) :
    Measurable fun r : ℝ => r ^ k * clockRadialKernel z r := by
  unfold clockRadialKernel
  simp only [RCLike.ofReal_real_eq_id, id]
  fun_prop

private lemma phi_int {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    Integrable (fun r : ℝ => r ^ k * clockRadialKernel z r) clockRadialMeasure := by
  refine Integrable.of_bound (phi_meas z k).aestronglyMeasurable 1 ?_
  filter_upwards [radial_ae_mem] with r hr
  unfold clockRadialKernel
  simp only [RCLike.ofReal_real_eq_id, id]
  have h1 : 1 ≤ 1 + z * r := by nlinarith [hr.1]
  have h2 : (1 + z * r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h3 : 0 ≤ (1 + z * r)⁻¹ := inv_nonneg.2 (by linarith)
  have h4 : r ^ k ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
  have h5 : 0 ≤ r ^ k := pow_nonneg hr.1.le k
  rw [norm_mul, Real.norm_of_nonneg h5, Real.norm_of_nonneg h3]
  calc r ^ k * (1 + z * r)⁻¹ ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

private def Push : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (Φ : ℝ → 𝕜) (_ : Measurable Φ) (_ : Integrable Φ clockRadialMeasure),
    Integrable (fun w => Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ)) omegaMeasure ∧
    (∫ w, Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ) ∂omegaMeasure) =
      ∫ r, Φ r ∂clockRadialMeasure

private lemma push_eq (hP : Push) {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    ∫ w : E, profilePsi w ^ k * (1 + z * profilePsi w)⁻¹ * profilePsi w ^ 4 ∂omegaMeasure =
      ∫ r, r ^ k * clockRadialKernel z r ∂clockRadialMeasure := by
  have := (hP ℝ (fun r : ℝ => r ^ k * clockRadialKernel z r) (phi_meas z k) (phi_int hz k)).2
  rw [← this]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp [clockRadialKernel]

private lemma part1 (hP : Push) {R : ℕ} (hR : 2 ≤ R) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : F22.IsRadialClockParameter z) :
    Integrable (fun r : ℝ => (r ^ (R - 2) + r ^ R) * clockRadialKernel z r) clockRadialMeasure ∧
    ContDiff ℝ ∞ (fun w => testedTwoFrequencyCycleProfile R hR w z hz) ∧
    -Laplacian.laplacian (fun w => testedTwoFrequencyCycleProfile R hR w z hz) 0 =
      2 * ∫ r, (r ^ (R - 2) + r ^ R) * clockRadialKernel z r ∂clockRadialMeasure := by
  have hW := wt_hfun hR hz0
  have hfe : (fun w => testedTwoFrequencyCycleProfile R hR w z hz) =
      fun w => profilePsi w ^ 2 * Iop (hfun R z) (fun y : E => profilePsi y ^ 2) w :=
    funext (tested_eq R hR z hz)
  have hS : (fun r : ℝ => (r ^ (R - 2) + r ^ R) * clockRadialKernel z r) =
      fun r => r ^ (R - 2) * clockRadialKernel z r + r ^ R * clockRadialKernel z r :=
    funext fun r => add_mul _ _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hS]; exact (phi_int hz0 _).add (phi_int hz0 _)
  · rw [hfe]
    exact good_psi_sq.1.mul (contDiff_infty.2 fun n => (main_Iop hR n ℝ _ good_psi_sq).1 _ hW)
  · rw [hfe, lap_prod hR hW, hS, integral_add (phi_int hz0 _) (phi_int hz0 _),
      ← push_eq hP hz0 (R - 2), ← push_eq hP hz0 R]
    obtain ⟨R', rfl⟩ : ∃ R', R = R' + 2 := ⟨R - 2, by omega⟩
    have e1 : Iop (hfun (R' + 2) z) (fun y : E => profilePsi y ^ 2) 0 =
        ∫ w : E, profilePsi w ^ (R' + 2 - 2) * (1 + z * profilePsi w)⁻¹ * profilePsi w ^ 4
          ∂omegaMeasure := by
      unfold Iop hfun
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [add_zero, smul_eq_mul, Nat.add_sub_cancel]
      ring
    have e2 : ∫ p, hfun (R' + 2) z p * profilePsi p ^ 4 ∂omegaMeasure =
        ∫ w : E, profilePsi w ^ (R' + 2) * (1 + z * profilePsi w)⁻¹ * profilePsi w ^ 4
          ∂omegaMeasure := rfl
    rw [e1, e2]
    ring

private lemma part2 {R : ℕ} (hR : 2 ≤ R) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ hz : F22.IsRadialClockParameter z,
      ∀ w : E, ‖iteratedFDeriv ℝ j (fun u => testedTwoFrequencyCycleProfile R hR u z hz) w‖ ≤ C := by
  have hA : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E,
      ‖iteratedFDeriv ℝ i (fun y : E => profilePsi y ^ 2) x‖ ≤ C * profilePsi x ^ 2 :=
    fun i => psi_pow_iter i 2
  choose Ca hCa0 hCa using hA
  have hB : ∀ i : ℕ, ∃ C : ℝ, i ≤ j → ∀ h : E → ℝ, Wt R h → ∀ w,
      ‖iteratedFDeriv ℝ i (Iop h (fun y : E => profilePsi y ^ 2)) w‖ ≤ C := by
    intro i
    by_cases hi : i ≤ j
    · obtain ⟨C, hC⟩ := ((main_Iop hR j ℝ _ good_psi_sq).2 i hi)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Cb hCb using hB
  refine ⟨1 + ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Ca i * |Cb (j - i)|,
    by have : 0 ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Ca i * |Cb (j - i)| :=
         Finset.sum_nonneg fun i _ => by have := hCa0 i; positivity
       linarith, fun z hz hzp w => ?_⟩
  have hW := wt_hfun hR hz.1
  have hfe : (fun u => testedTwoFrequencyCycleProfile R hR u z hzp) =
      fun w => profilePsi w ^ 2 * Iop (hfun R z) (fun y : E => profilePsi y ^ 2) w :=
    funext (tested_eq R hR z hzp)
  have hb : ContDiff ℝ ∞ (Iop (hfun R z) (fun y : E => profilePsi y ^ 2)) :=
    contDiff_infty.2 fun n => (main_Iop hR n ℝ _ good_psi_sq).1 _ hW
  rw [hfe]
  refine (norm_iteratedFDeriv_mul_le good_psi_sq.1 hb w (n := j) (by exact_mod_cast le_top)).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine Finset.sum_le_sum fun i hi => ?_
  have hij : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
  have h1 : ‖iteratedFDeriv ℝ i (fun y : E => profilePsi y ^ 2) w‖ ≤ Ca i := by
    refine (hCa i w).trans ?_
    have : profilePsi w ^ 2 ≤ 1 := pow_le_one₀ (psi_pos w).le (psi_le_one w)
    have := hCa0 i
    nlinarith
  have h2 : ‖iteratedFDeriv ℝ (j - i) (Iop (hfun R z) (fun y : E => profilePsi y ^ 2)) w‖ ≤
      |Cb (j - i)| :=
    (hCb (j - i) (Nat.sub_le _ _) _ hW w).trans (le_abs_self _)
  have hc : (0 : ℝ) ≤ (j.choose i : ℝ) := by positivity
  have hCa0' := hCa0 i
  calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y : E => profilePsi y ^ 2) w‖ *
        ‖iteratedFDeriv ℝ (j - i) (Iop (hfun R z) (fun y : E => profilePsi y ^ 2)) w‖
      ≤ (j.choose i : ℝ) * Ca i * |Cb (j - i)| := by gcongr

private lemma radial_value :
    ∫ r, (r ^ (2 - 2) + r ^ 2) * clockRadialKernel (0 : ℝ) r ∂clockRadialMeasure = 11 / 10 := by
  rw [int_eq]
  have e : (fun r : ℝ => (3 * (1 - r) ^ 2) • ((r ^ (2 - 2) + r ^ 2) * clockRadialKernel (0 : ℝ) r)) =
      fun r => 3 - 6 * r + 6 * r ^ 2 - 6 * r ^ 3 + 3 * r ^ 4 := by
    funext r
    simp [clockRadialKernel]
    ring
  rw [e]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop)
    [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul 6 (fun x : ℝ => x)]
  norm_num

end Auxiliary740

open Auxiliary740 in
/-- Conditional form: the radial law `clock_radial_profile_pushforward_integral` is the first
hypothesis, with its universe-polymorphic field instantiated at `Type`. -/
theorem continuum_clock_cycle_profile_curvature_and_derivatives_of_inputs
    (h_clock_radial_profile_pushforward_integral :
      ∀ (𝕜 : Type) [RCLike 𝕜] (Φ : ℝ → 𝕜) (hΦ : Measurable Φ)
        (hInt : Integrable Φ clockRadialMeasure),
        Integrable (fun w => Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ)) omegaMeasure ∧
        (∫ w, Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ) ∂omegaMeasure) =
          ∫ r, Φ r ∂clockRadialMeasure)
    (R : ℕ) (hR : 2 ≤ R) :
    let S (z : ℝ) (r : ℝ) := (r ^ (R - 2) + r ^ R) * clockRadialKernel z r
    (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∃ hz : F22.IsRadialClockParameter z,
        let f (w : EuclideanSpace ℝ (Fin 6)) := testedTwoFrequencyCycleProfile R hR w z hz
        Integrable (S z) clockRadialMeasure ∧ ContDiff ℝ ∞ f ∧
        -Laplacian.laplacian f 0 = 2 * ∫ r, S z r ∂clockRadialMeasure) ∧
    (∀ j : ℕ, ∃ C > (0 : ℝ), ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∀ hz : F22.IsRadialClockParameter z, ∀ w : EuclideanSpace ℝ (Fin 6),
      ‖iteratedFDeriv ℝ j (fun u => testedTwoFrequencyCycleProfile R hR u z hz) w‖ ≤ C) ∧
    (let f := twoFrequencyCycleProfile 2 (by omega)
     ContDiffAt ℝ 2 f 0 ∧ -Laplacian.laplacian f 0 = 2 * cycleConst 2 + 2 * cycleConst 4 ∧
       -Laplacian.laplacian f 0 = 11 / 5) := by
  intro S
  have hP : Push := h_clock_radial_profile_pushforward_integral
  refine ⟨fun z hz => ?_, fun j => part2 hR j, ?_⟩
  · have hz0 : 0 ≤ z := hz.1
    have hzp : F22.IsRadialClockParameter z :=
      F22.isRadialClockParameter_of_re_nonneg (by simpa using hz0)
    refine ⟨hzp, ?_⟩
    intro f
    exact part1 hP hR hz0 hzp
  · intro f
    obtain ⟨_, hsm, hlap⟩ := part1 hP (R := 2) le_rfl (z := 0) le_rfl (fun _ _ => by simp)
    have hfeq : f = fun w => testedTwoFrequencyCycleProfile 2 (by omega) w (0 : ℝ)
        (fun _ _ => by simp) := by
      funext w
      have := testedTwoFrequencyCycleProfile_zero (𝕜 := ℝ) 2 (by omega) w
      simpa using this.symm
    have hlap' : -Laplacian.laplacian f 0 = 11 / 5 := by
      rw [hfeq, hlap, radial_value]
      norm_num
    refine ⟨?_, ?_, hlap'⟩
    · rw [hfeq]
      exact (hsm.of_le (by simp)).contDiffAt
    · rw [hlap']
      norm_num [cycleConst]

end Z6
