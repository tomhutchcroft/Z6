module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryPivotalPointwiseInequalitiesAux
public import Z6.Proofs.EntryPivotalPointwiseInequalitiesAux2
public import Z6.Proofs.EntryPivotalPointwiseInequalitiesAux3

/-! # Derivative of a convolution of powers of `J` and `τ_b` -/

public section

open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6
namespace Auxiliary527

open DiscreteConvolution

theorem cpE_conv (K g : Pt → ℝ≥0∞) (a : ℕ) :
    cpE K a ⋆ᵣ₊ (K ⋆ᵣ₊ g) = cpE K (a + 1) ⋆ᵣ₊ g := by
  cases a with
  | zero =>
    rw [cpE_zero, atomE_conv, cpE_one]
  | succ k =>
    rw [← conv_assoc, conv_comm (cpE K (k + 1)) K, ← cpE_succ]

section Deriv

variable {L : ℕ}
  (hFL : ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal c < criticalIntensity L → ∀ z : Pt,
    DifferentiableWithinAt ℝ (fun b : ℝ => (twoPoint L b.toNNReal z).toReal) (Set.Ici 0) c ∧
      dtau L c z ≤ ((jE L ⋆ᵣ₊ (tauE L c ⋆ᵣ₊ tauE L c)) z).toReal)

include hFL

theorem conv_dE_le {b : ℝ} (hb0 : 0 ≤ b) (hb : ENNReal.ofReal b < criticalIntensity L)
    (a n : ℕ) (z : Pt) :
    ∑' w, (cpE (jE L) a w).toReal * (dE L b n (z - w)).toReal ≤
      ((n + 1 : ℕ) : ℝ) * ((cpE (jE L) (a + 1) ⋆ᵣ₊ cpE (tauE L b) (n + 2)) z).toReal := by
  have hτ := tsum_tauE_ne_top hb
  have hJ := tsum_jE_ne_top L
  have hJa : ∀ x, cpE (jE L) a x ≠ ⊤ := cpE_ne_top hJ a
  have hP : ∑' x, (jE L ⋆ᵣ₊ cpE (tauE L b) (n + 2)) x ≠ ⊤ := by
    refine tsum_conv_ne_top hJ ?_
    rw [tsum_cpE]; exact ENNReal.pow_ne_top hτ
  have hdE := tsum_dE_ne_top hFL hb0 hb n
  rw [← conv_toReal_tsum hJa (ne_top_of_tsum hdE)]
  have hle : (cpE (jE L) a ⋆ᵣ₊ dE L b n) z ≤
      (cpE (jE L) a ⋆ᵣ₊ (fun x => ((n + 1 : ℕ) : ℝ≥0∞) * (jE L ⋆ᵣ₊ cpE (tauE L b) (n + 2)) x)) z :=
    conv_mono (fun _ => le_rfl) (fun x => dE_le L b (dtau_le_K2 hFL hb0 hb) n x) z
  have hfin : (cpE (jE L) a ⋆ᵣ₊ (fun x => ((n + 1 : ℕ) : ℝ≥0∞) *
      (jE L ⋆ᵣ₊ cpE (tauE L b) (n + 2)) x)) z ≠ ⊤ := by
    refine conv_ne_top (by rw [tsum_cpE]; exact ENNReal.pow_ne_top hJ) ?_ z
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hP
  refine (ENNReal.toReal_mono hfin hle).trans_eq ?_
  rw [conv_smul_right, cpE_conv, ENNReal.toReal_mul, ENNReal.toReal_natCast]

theorem hasDerivWithinAt_conv_cpE (a n : ℕ) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) (z : Pt) :
    HasDerivWithinAt (fun c : ℝ => (cpR (fun x => (jE L x).toReal) a ⋆ᵣ₊
        cpR (fun x => (tauE L c x).toReal) (n + 1)) z)
      (∑' w, (cpE (jE L) a w).toReal * (dE L b n (z - w)).toReal) (Set.Ici 0) b := by
  obtain ⟨b₁, hbb₁, hb₁⟩ := exists_gt_crit hb
  have hb₁0 : 0 ≤ b₁ := hb0.trans hbb₁.le
  have hcc : ∀ c ∈ Set.Icc (0 : ℝ) b₁, ENNReal.ofReal c < criticalIntensity L := fun c hc =>
    (ENNReal.ofReal_le_ofReal hc.2).trans_lt hb₁
  have hJ := tsum_jE_ne_top L
  have hJa : ∀ x, cpE (jE L) a x ≠ ⊤ := cpE_ne_top hJ a
  have hJs : ∑' x, cpE (jE L) a x ≠ ⊤ := by rw [tsum_cpE]; exact ENNReal.pow_ne_top hJ
  have hτ := fun c (hc : c ∈ Set.Icc (0 : ℝ) b₁) => tsum_tauE_ne_top (hcc c hc)
  have hP : ∀ c ∈ Set.Icc (0 : ℝ) b₁, ∀ m, ∑' x, cpE (tauE L c) m x ≠ ⊤ := by
    intro c hc m; rw [tsum_cpE]; exact ENNReal.pow_ne_top (hτ c hc)
  have hb1 : b₁ ∈ Set.Icc (0 : ℝ) b₁ := ⟨hb₁0, le_rfl⟩
  have hb' : b ∈ Set.Icc (0 : ℝ) b₁ := ⟨hb0, hbb₁.le⟩
  have hJP : ∑' x, (((n + 1 : ℕ) : ℝ≥0∞) * (jE L ⋆ᵣ₊ cpE (tauE L b₁) (n + 2)) x) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (tsum_conv_ne_top hJ (hP b₁ hb1 _))
  have key := hasDerivWithinAt_tsum_Ici
    (g := fun w c => (cpE (jE L) a w).toReal * (cpE (tauE L c) (n + 1) (z - w)).toReal)
    (g' := fun w c => (cpE (jE L) a w).toReal * (dE L c n (z - w)).toReal)
    (u := fun w => (cpE (jE L) a w).toReal *
      ((((n + 1 : ℕ) : ℝ≥0∞) * (jE L ⋆ᵣ₊ cpE (tauE L b₁) (n + 2)) (z - w))).toReal)
    hb0 hbb₁ ?_ ?_ ?_ ?_
  · refine key.congr_of_eventuallyEq ?_ ?_
    · have : Set.Icc (0 : ℝ) b₁ ∈ 𝓝[Set.Ici 0] b := by
        rw [mem_nhdsWithin]
        exact ⟨Set.Iio b₁, isOpen_Iio, hbb₁, fun x hx => ⟨hx.2, hx.1.le⟩⟩
      filter_upwards [this] with c hc
      rw [conv_eq_tsum, cpR_eq hJ, cpR_eq (tsum_tauE_ne_top (hcc c hc))]
    · rw [conv_eq_tsum, cpR_eq hJ, cpR_eq (tsum_tauE_ne_top hb)]
  · intro w c hc
    exact (hasDerivWithinAt_const c (Set.Ici 0) _).mul
      (hasDerivWithinAt_cpE hFL n c hc.1 (hcc c hc) (z - w)) |>.congr_deriv (by simp)
  · exact summable_conv_term hJs hJP z
  · intro w c hc
    have hcb : c ≤ b₁ := hc.2
    show ‖(cpE (jE L) a w).toReal * (dE L c n (z - w)).toReal‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine ENNReal.toReal_mono (ne_top_of_tsum hJP (z - w)) ?_
    refine (dE_le L c (dtau_le_K2 hFL hc.1 (hcc c hc)) n (z - w)).trans ?_
    exact mul_le_mul_right (conv_mono (fun _ => le_rfl)
      (fun x => cpE_mono (tauE_mono L hcb) _ x) _) _
  · exact summable_conv_term hJs (hP b hb' (n + 1)) z

end Deriv

end Auxiliary527
end Z6
