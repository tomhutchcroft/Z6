module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Analysis.Interpolation
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.EarlierClusterAttachmentException

/-!
# Curvature of the genuine cycle top-rank profile

cyc:spatial-cycle
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary861

private lemma iteratedDeriv_re' {n : ℕ} {g : ℝ → ℂ} {x : ℝ} (hg : ContDiffAt ℝ n g x) :
    iteratedDeriv n (fun u => (g u).re) x = (iteratedDeriv n g x).re := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  have := Complex.reCLM.iteratedFDeriv_comp_left hg (i := n) le_rfl
  have h2 : (fun u => (g u).re) = Complex.reCLM ∘ g := rfl
  rw [h2, this]
  rfl

private lemma interp_line {m : ℕ} (hm2 : 2 ≤ m) {Cint : ℝ}
    (hC : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (ε K : ℝ),
      ContDiffOn ℝ ((2 * m : ℕ) : WithTop ℕ∞) f (Set.Icc (-1) 1) →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖f t‖ ≤ ε) →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖iteratedDerivWithin (2 * m) f (Set.Icc (-1) 1) t‖ ≤ K) →
        ‖iteratedDerivWithin 2 f (Set.Icc (-1) 1) 0‖ ≤
          Cint * (ε + ε ^ (1 - 1 / (m : ℝ)) * K ^ (1 / (m : ℝ))))
    (f : ℝ → ℝ) (ε K : ℝ) (hf : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ ((2 * m : ℕ) : WithTop ℕ∞) f t)
    (hε : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t| ≤ ε)
    (hK : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv (2 * m) f t| ≤ K) :
    |iteratedDeriv 2 f 0| ≤ Cint * (ε + ε ^ (1 - 1 / (m : ℝ)) * K ^ (1 / (m : ℝ))) := by
  have hon : ContDiffOn ℝ ((2 * m : ℕ) : WithTop ℕ∞) f (Set.Icc (-1) 1) :=
    fun t ht => (hf t ht).contDiffWithinAt
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have := hC ℝ f ε K hon (fun t ht => by simpa using hε t ht) (fun t ht => by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) (hf t ht) ht]
    simpa using hK t ht)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
    ((hf 0 h0).of_le (by exact_mod_cast (by omega : 2 ≤ 2 * m))) h0] at this
  simpa using this

private lemma line_scale {n : ℕ} (F : EuclideanSpace ℝ (Fin 6) → ℂ) (ξ : ℝ) (U : ℂ)
    (w : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) (hF : ContDiffAt ℝ n F (ξ⁻¹ • w)) :
    iteratedDeriv n (fun s : ℝ => F (ξ⁻¹ • (w + s • EuclideanSpace.single e (1 : ℝ))) / U) 0 =
      ξ⁻¹ ^ n • (iteratedDeriv n (fun u : ℝ =>
        F (ξ⁻¹ • w + u • EuclideanSpace.single e (1 : ℝ))) 0 / U) := by
  have h1 : (fun s : ℝ => F (ξ⁻¹ • (w + s • EuclideanSpace.single e (1 : ℝ))) / U) =
      fun s : ℝ => F (ξ⁻¹ • w + s • (ξ⁻¹ • EuclideanSpace.single e (1 : ℝ))) / U := by
    funext s; rw [smul_add, smul_comm]
  rw [h1, iteratedDeriv_div_const, iteratedDeriv_line n F _ _ hF, iteratedDeriv_line n F _ _ hF]
  have := (iteratedFDeriv ℝ n F (ξ⁻¹ • w)).map_smul_univ (fun _ => ξ⁻¹)
    (fun _ => EuclideanSpace.single e (1 : ℝ))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [this, smul_div_assoc]

theorem core_curvature {m : ℕ} (hm2 : 2 ≤ m) :
    ∃ Cint : ℝ, ∀ (F : EuclideanSpace ℝ (Fin 6) → ℂ) (P : EuclideanSpace ℝ (Fin 6) → ℝ)
      (ξ U ε K1 K2 : ℝ), 0 < ξ → 0 < U → 0 ≤ ε → 0 ≤ K1 → 0 ≤ K2 →
      (∀ w, ‖w‖ ≤ 1 → ContDiffAt ℝ ((2 * m : ℕ) : WithTop ℕ∞) F (ξ⁻¹ • w)) →
      (∀ w, ‖w‖ ≤ 1 → ContDiffAt ℝ ((2 * m : ℕ) : WithTop ℕ∞) P w) →
      (∀ w, ‖w‖ ≤ 1 → ‖F (ξ⁻¹ • w) / (U : ℂ) - (P w : ℂ)‖ ≤ ε) →
      (∀ w, ‖w‖ ≤ 1 → ∀ e : Fin 6, ‖iteratedDeriv (2 * m) (fun u : ℝ =>
        F (ξ⁻¹ • w + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤ K1 * ξ ^ (2 * m) * U) →
      (∀ w, ‖w‖ ≤ 1 → ∀ e : Fin 6, |iteratedDeriv (2 * m) (fun u : ℝ =>
        P (w + u • EuclideanSpace.single e (1 : ℝ))) 0| ≤ K2) →
      |(Laplacian.laplacian F 0).re / (U * ξ ^ 2) - Laplacian.laplacian P 0| ≤
        6 * Cint * (ε + ε ^ (1 - 1 / (m : ℝ)) * (K1 + K2) ^ (1 / (m : ℝ))) := by
  obtain ⟨Cint, hC⟩ := interpolation_bound.{0} (m := m) hm2
  refine ⟨Cint, ?_⟩
  intro F P ξ U ε K1 K2 hξ hU hε0 hK10 hK20 hFc hPc hFP hKF hKP
  let ℓ : Fin 6 → ℝ → ℂ := fun e t =>
    F (ξ⁻¹ • ((0 : EuclideanSpace ℝ (Fin 6)) + t • EuclideanSpace.single e (1 : ℝ))) / (U : ℂ)
  let Pl : Fin 6 → ℝ → ℝ := fun e t =>
    P ((0 : EuclideanSpace ℝ (Fin 6)) + t • EuclideanSpace.single e (1 : ℝ))
  let f : Fin 6 → ℝ → ℝ := fun e t => (ℓ e t).re - Pl e t
  have hw : ∀ (e : Fin 6) (t : ℝ), |t| ≤ 1 →
      ‖(0 : EuclideanSpace ℝ (Fin 6)) + t • EuclideanSpace.single e (1 : ℝ)‖ ≤ 1 := by
    intro e t ht
    simpa [norm_smul] using ht
  have hlin : ∀ e : Fin 6, ContDiff ℝ ((2 * m : ℕ) : WithTop ℕ∞) (fun t : ℝ =>
      (0 : EuclideanSpace ℝ (Fin 6)) + t • EuclideanSpace.single e (1 : ℝ)) := fun e =>
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hℓc : ∀ e t, |t| ≤ 1 → ContDiffAt ℝ ((2 * m : ℕ) : WithTop ℕ∞) (ℓ e) t := by
    intro e t ht
    have h1 := hFc _ (hw e t ht)
    have h2 : ContDiffAt ℝ ((2 * m : ℕ) : WithTop ℕ∞) (fun t : ℝ => ξ⁻¹ • ((0 : EuclideanSpace ℝ (Fin 6)) +
        t • EuclideanSpace.single e (1 : ℝ))) t :=
      (((hlin e).const_smul ξ⁻¹).contDiffAt)
    exact (h1.comp t h2).div_const _
  have hPlc : ∀ e t, |t| ≤ 1 → ContDiffAt ℝ ((2 * m : ℕ) : WithTop ℕ∞) (Pl e) t := by
    intro e t ht
    have h1 := hPc _ (hw e t ht)
    exact h1.comp t ((hlin e).contDiffAt)
  have hfc : ∀ e t, |t| ≤ 1 → ContDiffAt ℝ ((2 * m : ℕ) : WithTop ℕ∞) (f e) t := fun e t ht =>
    ((Complex.reCLM.contDiff.contDiffAt).comp t (hℓc e t ht)).sub (hPlc e t ht)
  have hfε : ∀ e t, |t| ≤ 1 → |f e t| ≤ ε := by
    intro e t ht
    have h := hFP _ (hw e t ht)
    have e1 : f e t = (ℓ e t - (Pl e t : ℂ)).re := by
      simp [f]
    rw [e1]
    exact (Complex.abs_re_le_norm _).trans h
  -- bound on the high derivative
  have hshift : ∀ (g : ℝ → ℝ) (t : ℝ) (n : ℕ), iteratedDeriv n g t =
      iteratedDeriv n (fun s => g (t + s)) 0 := by
    intro g t n
    have := congrFun (iteratedDeriv_comp_const_add n g t) 0
    simpa using this.symm
  have hshiftC : ∀ (g : ℝ → ℂ) (t : ℝ) (n : ℕ), iteratedDeriv n g t =
      iteratedDeriv n (fun s => g (t + s)) 0 := by
    intro g t n
    have := congrFun (iteratedDeriv_comp_const_add n g t) 0
    simpa using this.symm
  have hℓK : ∀ e t, |t| ≤ 1 → ‖iteratedDeriv (2 * m) (ℓ e) t‖ ≤ K1 := by
    intro e t ht
    rw [hshiftC]
    have e1 : (fun s => ℓ e (t + s)) = fun s : ℝ =>
        F (ξ⁻¹ • (t • EuclideanSpace.single e (1 : ℝ) +
          s • EuclideanSpace.single e (1 : ℝ))) / (U : ℂ) := by
      funext s; simp [ℓ, add_smul]
    rw [e1, line_scale F ξ U _ e (hFc _ (by simpa [norm_smul] using ht))]
    have h := hKF (t • EuclideanSpace.single e (1 : ℝ)) (by simpa [norm_smul] using ht) e
    rw [norm_smul, norm_div, Complex.norm_real]
    simp only [Real.norm_eq_abs, abs_of_pos hU, abs_of_pos (pow_pos (inv_pos.2 hξ) _)]
    have hξn : 0 < ξ ^ (2 * m) := pow_pos hξ _
    calc ξ⁻¹ ^ (2 * m) * (‖iteratedDeriv (2 * m) (fun u : ℝ =>
          F (ξ⁻¹ • (t • EuclideanSpace.single e (1 : ℝ)) +
          u • EuclideanSpace.single e (1 : ℝ))) 0‖ / U) ≤
        ξ⁻¹ ^ (2 * m) * (K1 * ξ ^ (2 * m) * U / U) := by
          gcongr
      _ = K1 := by
          rw [inv_pow]; field_simp
  have hPK : ∀ e t, |t| ≤ 1 → |iteratedDeriv (2 * m) (Pl e) t| ≤ K2 := by
    intro e t ht
    rw [hshift]
    have e1 : (fun s => Pl e (t + s)) = fun s : ℝ =>
        P (t • EuclideanSpace.single e (1 : ℝ) + s • EuclideanSpace.single e (1 : ℝ)) := by
      funext s; simp [Pl, add_smul]
    rw [e1]
    exact hKP _ (by simpa [norm_smul] using ht) e
  have hsub : ∀ e t, |t| ≤ 1 → ∀ n : ℕ, n ≤ 2 * m →
      iteratedDeriv n (f e) t = (iteratedDeriv n (ℓ e) t).re - iteratedDeriv n (Pl e) t := by
    intro e t ht n hn
    have h1 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun u => (ℓ e u).re) t :=
      ((Complex.reCLM.contDiff.contDiffAt).comp t (hℓc e t ht)).of_le (by exact_mod_cast hn)
    have h2 : ContDiffAt ℝ (n : WithTop ℕ∞) (Pl e) t :=
      (hPlc e t ht).of_le (by exact_mod_cast hn)
    have h3 : ContDiffAt ℝ (n : WithTop ℕ∞) (ℓ e) t :=
      (hℓc e t ht).of_le (by exact_mod_cast hn)
    have := iteratedDeriv_fun_sub h1 h2
    change iteratedDeriv n (fun u => (ℓ e u).re - Pl e u) t = _ at this
    rw [show f e = fun u => (ℓ e u).re - Pl e u from rfl, this, iteratedDeriv_re' h3]
  have hfK : ∀ e t, |t| ≤ 1 → |iteratedDeriv (2 * m) (f e) t| ≤ K1 + K2 := by
    intro e t ht
    rw [hsub e t ht _ le_rfl]
    calc |(iteratedDeriv (2 * m) (ℓ e) t).re - iteratedDeriv (2 * m) (Pl e) t|
        ≤ |(iteratedDeriv (2 * m) (ℓ e) t).re| + |iteratedDeriv (2 * m) (Pl e) t| := abs_sub _ _
      _ ≤ K1 + K2 := add_le_add ((Complex.abs_re_le_norm _).trans (hℓK e t ht)) (hPK e t ht)
  have hbd : ∀ e, |iteratedDeriv 2 (f e) 0| ≤
      Cint * (ε + ε ^ (1 - 1 / (m : ℝ)) * (K1 + K2) ^ (1 / (m : ℝ))) := fun e =>
    interp_line hm2 hC (f e) ε (K1 + K2)
      (fun t ht => hfc e t (abs_le.2 ⟨ht.1, ht.2⟩))
      (fun t ht => hfε e t (abs_le.2 ⟨ht.1, ht.2⟩))
      (fun t ht => hfK e t (abs_le.2 ⟨ht.1, ht.2⟩))
  -- the Laplacian identities
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin 6))‖ ≤ 1 := by simp
  have hF2 : ContDiffAt ℝ 2 F 0 := by
    have := hFc 0 h0
    simp only [smul_zero] at this
    exact this.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * m))
  have hP2 : ContDiffAt ℝ 2 P 0 :=
    (hPc 0 h0).of_le (by exact_mod_cast (by omega : 2 ≤ 2 * m))
  have hLF := laplacian_eq_sum_lines F 0 hF2
  have hLP := laplacian_eq_sum_lines P 0 hP2
  have hℓ2 : ∀ e, iteratedDeriv 2 (ℓ e) 0 = ξ⁻¹ ^ 2 • (iteratedDeriv 2 (fun u : ℝ =>
      F (0 + u • EuclideanSpace.single e (1 : ℝ))) 0 / (U : ℂ)) := by
    intro e
    have := line_scale (n := 2) F ξ (U : ℂ) 0 e (by simpa using hF2)
    simp only [smul_zero] at this
    exact this
  have hsum : ∑ e : Fin 6, iteratedDeriv 2 (f e) 0 =
      (Laplacian.laplacian F 0).re / (U * ξ ^ 2) - Laplacian.laplacian P 0 := by
    have hs2 : ∀ e : Fin 6, iteratedDeriv 2 (f e) 0 =
        ξ⁻¹ ^ 2 * ((iteratedDeriv 2 (fun u : ℝ =>
          F (0 + u • EuclideanSpace.single e (1 : ℝ))) 0).re / U) -
          iteratedDeriv 2 (fun u : ℝ => P (0 + u • EuclideanSpace.single e (1 : ℝ))) 0 := by
      intro e
      rw [hsub e 0 (by simp) 2 (by omega), hℓ2, Complex.smul_re, Complex.div_ofReal_re,
        smul_eq_mul]
    simp only [hs2]
    rw [Finset.sum_sub_distrib, ← hLP, hLF, Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_div]
    congr 1
    field_simp
  rw [← hsum]
  calc |∑ e : Fin 6, iteratedDeriv 2 (f e) 0| ≤ ∑ e : Fin 6, |iteratedDeriv 2 (f e) 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : Fin 6, Cint * (ε + ε ^ (1 - 1 / (m : ℝ)) * (K1 + K2) ^ (1 / (m : ℝ))) :=
        Finset.sum_le_sum fun e _ => hbd e
    _ = 6 * Cint * (ε + ε ^ (1 - 1 / (m : ℝ)) * (K1 + K2) ^ (1 / (m : ℝ))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

lemma profile_data (a b : ℕ) (hab : 4 ≤ a + b) (N : ℕ) :
    (∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1,
      ContDiffAt ℝ (N : WithTop ℕ∞) (fun w : EuclideanSpace ℝ (Fin 6) =>
        profilePsi w ^ 2 * ∫ p, profilePsi p ^ a * profilePsi (p + w) ^ b ∂omegaMeasure) w) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1,
      |profilePsi w ^ 2 * ∫ p, profilePsi p ^ a * profilePsi (p + w) ^ b ∂omegaMeasure| ≤ K ∧
      ∀ e : Fin 6, |iteratedDeriv N (fun u : ℝ => (fun w : EuclideanSpace ℝ (Fin 6) =>
        profilePsi w ^ 2 * ∫ p, profilePsi p ^ a * profilePsi (p + w) ^ b ∂omegaMeasure)
          (w + u • EuclideanSpace.single e (1 : ℝ))) 0| ≤ K := by
  obtain ⟨hs, _⟩ := integral_smooth a b hab N
  set P : EuclideanSpace ℝ (Fin 6) → ℝ := fun w =>
    profilePsi w ^ 2 * ∫ p, profilePsi p ^ a * profilePsi (p + w) ^ b ∂omegaMeasure with hP
  have hPon : ContDiffOn ℝ (N : WithTop ℕ∞) P (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 2) :=
    (((contDiff_psi.pow 2).contDiffOn).of_le (by exact_mod_cast le_top)).mul hs
  have hPat : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 2,
      ContDiffAt ℝ (N : WithTop ℕ∞) P w := fun w hw =>
    hPon.contDiffAt (Metric.isOpen_ball.mem_nhds hw)
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1 ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 2 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hcont : ContinuousOn (iteratedFDeriv ℝ N P) (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 2) :=
    (hPon.continuousOn_iteratedFDerivWithin le_rfl Metric.isOpen_ball.uniqueDiffOn).congr
      (fun w hw => (iteratedFDerivWithin_of_isOpen N Metric.isOpen_ball hw).symm)
  obtain ⟨K1, hK1⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1).exists_bound_of_continuousOn
    (hcont.mono hsub)
  obtain ⟨K2, hK2⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1).exists_bound_of_continuousOn
    ((hPon.continuousOn).mono hsub)
  refine ⟨fun w hw => hPat w (hsub hw), |K1| + |K2|, by positivity, fun w hw => ⟨?_, fun e => ?_⟩⟩
  · exact (hK2 w hw).trans (by linarith [le_abs_self K2, abs_nonneg K1])
  · rw [iteratedDeriv_line N P w _ (hPat w (hsub hw))]
    have h1 : ‖iteratedFDeriv ℝ N P w (fun _ => EuclideanSpace.single e (1 : ℝ))‖ ≤
        ‖iteratedFDeriv ℝ N P w‖ := by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp
    rw [← Real.norm_eq_abs]
    exact h1.trans ((hK1 w hw).trans (by linarith [le_abs_self K1, abs_nonneg K2]))

lemma neg_laplacian_profile (R i : ℕ) (hR : 2 ≤ R) (hi : i < R) :
    -(Laplacian.laplacian (fun w : EuclideanSpace ℝ (Fin 6) =>
      profilePsi w ^ 2 * ∫ p, profilePsi p ^ (R - i + 1) * profilePsi (p + w) ^ (i + 1)
        ∂omegaMeasure) 0) = spatialCycleConst R i := by
  have hab : 4 ≤ (R - i + 1) + (i + 1) := by omega
  rw [laplacian_profile_zero (R - i + 1) (i + 1) hab]
  have hn : R - i + 1 + (i + 1) = R + 2 := by omega
  rw [hn]
  have k2 : kappa (R + 2) = 6 / (((R : ℝ) + 1) * R * ((R : ℝ) - 1)) := by
    rw [kappa_eq]; push_cast; congr 1; ring
  have k3 : kappa (R + 2 + 1) = 6 / (((R : ℝ) + 2) * ((R : ℝ) + 1) * R) := by
    rw [kappa_eq]; push_cast; congr 1; ring
  have k4 : kappa (R + 2 + 2) = 6 / (((R : ℝ) + 3) * ((R : ℝ) + 2) * ((R : ℝ) + 1)) := by
    rw [kappa_eq]; push_cast; congr 1; ring
  rw [k2, k3, k4]
  unfold spatialCycleConst cycleConst spatialConst
  have hx : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have h0 : (R : ℝ) ≠ 0 := by linarith
  have h1 : (R : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (R : ℝ) + 1 ≠ 0 := by linarith
  have h3 : (R : ℝ) + 2 ≠ 0 := by linarith
  have h4 : (R : ℝ) + 3 ≠ 0 := by linarith
  have e1 : (((R + 2 : ℕ) : ℝ) - 2) = R := by push_cast; ring
  have e2 : (((R + 2 : ℕ) : ℝ) - 1) = R + 1 := by push_cast; ring
  have e3 : (((R + 2 : ℕ) : ℝ) + 1) = R + 3 := by push_cast; ring
  rw [e1, e2, e3]
  have e4 : (((R + 2 : ℕ) : ℝ)) = R + 2 := by push_cast; ring
  rw [e4]
  push_cast
  field_simp
  ring

private lemma power_bound {m : ℕ} (hm : 2 ≤ m) {c1 C1 Cm KP lam c : ℝ} (hc1 : 0 < c1)
    (hC1 : 0 ≤ C1) (hCm : 0 ≤ Cm) (hKP : 0 ≤ KP) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hc : c = c1 * (1 - 1 / (m : ℝ)) - 2 / (m : ℝ)) :
    C1 * lam ^ c1 + (C1 * lam ^ c1) ^ (1 - 1 / (m : ℝ)) *
        ((Cm * lam ^ (-2 : ℝ)) + KP) ^ (1 / (m : ℝ)) ≤
      (C1 + C1 ^ (1 - 1 / (m : ℝ)) * (Cm + KP) ^ (1 / (m : ℝ))) * lam ^ c := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ0 : 0 < 1 / (m : ℝ) := by positivity
  have hθ1 : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm0]; exact_mod_cast (by omega : 1 ≤ m)
  have hcle : c ≤ c1 := by
    rw [hc]
    have : 0 ≤ c1 * (1 / (m : ℝ)) := by positivity
    have h2 : 0 ≤ 2 / (m : ℝ) := by positivity
    nlinarith [mul_one_div c1 (m : ℝ)]
  have t1 : C1 * lam ^ c1 ≤ C1 * lam ^ c :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam hlam1 hcle) hC1
  have hl2 : 1 ≤ lam ^ (-2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1 (by norm_num)
  have hl2p : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlam _
  have h3 : (Cm * lam ^ (-2 : ℝ)) + KP ≤ (Cm + KP) * lam ^ (-2 : ℝ) := by nlinarith
  have h4 : ((Cm * lam ^ (-2 : ℝ)) + KP) ^ (1 / (m : ℝ)) ≤
      ((Cm + KP) * lam ^ (-2 : ℝ)) ^ (1 / (m : ℝ)) :=
    Real.rpow_le_rpow (by positivity) h3 hθ0.le
  have h5 : ((Cm + KP) * lam ^ (-2 : ℝ)) ^ (1 / (m : ℝ)) =
      (Cm + KP) ^ (1 / (m : ℝ)) * lam ^ (-2 * (1 / (m : ℝ))) := by
    rw [Real.mul_rpow (by positivity) hl2p.le, ← Real.rpow_mul hlam.le]
  have h6 : (C1 * lam ^ c1) ^ (1 - 1 / (m : ℝ)) =
      C1 ^ (1 - 1 / (m : ℝ)) * lam ^ (c1 * (1 - 1 / (m : ℝ))) := by
    rw [Real.mul_rpow hC1 (by positivity), ← Real.rpow_mul hlam.le]
  have h7 : lam ^ (c1 * (1 - 1 / (m : ℝ))) * lam ^ (-2 * (1 / (m : ℝ))) = lam ^ c := by
    rw [← Real.rpow_add hlam, hc]
    congr 1
    ring
  have hA : 0 ≤ C1 ^ (1 - 1 / (m : ℝ)) := Real.rpow_nonneg hC1 _
  have hB : 0 ≤ lam ^ (c1 * (1 - 1 / (m : ℝ))) := (Real.rpow_pos_of_pos hlam _).le
  calc C1 * lam ^ c1 + (C1 * lam ^ c1) ^ (1 - 1 / (m : ℝ)) *
        ((Cm * lam ^ (-2 : ℝ)) + KP) ^ (1 / (m : ℝ))
      ≤ C1 * lam ^ c + (C1 * lam ^ c1) ^ (1 - 1 / (m : ℝ)) *
          ((Cm + KP) ^ (1 / (m : ℝ)) * lam ^ (-2 * (1 / (m : ℝ)))) := by
        rw [← h5]
        gcongr
    _ = (C1 + C1 ^ (1 - 1 / (m : ℝ)) * (Cm + KP) ^ (1 / (m : ℝ))) * lam ^ c := by
        rw [h6, ← h7]
        ring

end Auxiliary861

open Auxiliary861

end Z6

end
