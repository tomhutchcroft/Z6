module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw

/-!
# The two-constants theorem on the upper half disk

We apply the maximum modulus principle to the quotient by a holomorphic comparison
function obtained from the logarithm of the Cayley transform.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology

universe u

namespace Z6

private theorem halfDisk_cayley_re (z : ℂ) :
    (((1 + z) / (1 - z)) : ℂ).re = (1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) := by
  rw [Complex.div_re, ← add_div, ← Complex.normSq_eq_norm_sq z, Complex.normSq_apply z]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im, zero_add, zero_sub]
  congr 1
  ring

private theorem halfDisk_cayley_im (z : ℂ) :
    (((1 + z) / (1 - z)) : ℂ).im = (2 * z.im) / Complex.normSq (1 - z) := by
  rw [Complex.div_im, ← sub_div]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im, zero_add, zero_sub]
  congr 1
  ring

/-- **Two-constants theorem on the upper half disk.** Let `E` be holomorphic on a neighbourhood of the
closed upper half disk, `|E| ≤ M` on the semicircle and `|E| ≤ ε` on the diameter `[-1, 1]`. Then
`|E(ζ)| ≤ M^ω(ζ) ε^(1-ω(ζ))` in the open half disk, where `ω(ζ) = (2/π) arg((1+ζ)/(1-ζ))` is the
harmonic measure of the semicircle. Stated for the half disk with its explicit harmonic measure
(Mathlib has no harmonic measure of a general Jordan domain); this is the only use, in coordinates
`ζ = 8(z - 1/4)`; a zero of `E` needs no upper regularization in this multiplicative form. -/
theorem two_constants_half_disk {E : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : {ζ : ℂ | ‖ζ‖ ≤ 1 ∧ 0 ≤ ζ.im} ⊆ U) (hE : DifferentiableOn ℂ E U) {M ε : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (harc : ∀ ζ : ℂ, ‖ζ‖ = 1 → 0 ≤ ζ.im → ‖E ζ‖ ≤ M)
    (hdiam : ∀ x : ℝ, |x| ≤ 1 → ‖E x‖ ≤ ε) :
    ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < ζ.im →
      ‖E ζ‖ ≤ M ^ (2 / Real.pi * Complex.arg ((1 + ζ) / (1 - ζ))) *
        ε ^ (1 - 2 / Real.pi * Complex.arg ((1 + ζ) / (1 - ζ))) := by
  let K : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}
  let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
  let w (z : ℂ) := (1 + z) / (1 - z)
  let ω (z : ℂ) := 2 / Real.pi * (w z).arg
  let B (z : ℂ) := M ^ (ω z) * ε ^ (1 - ω z)
  let a := (2 / Real.pi) * (Real.log M - Real.log ε)
  let G (z : ℂ) := Complex.exp ((Real.log ε : ℂ) - (a : ℂ) * Complex.I * (w z).log)
  let F (z : ℂ) := E z / G z

  have hK : IsClosed K :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  have hD : IsOpen D :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hDK : D ⊆ K := fun _ hz => ⟨hz.1.le, hz.2.le⟩
  have hdiam' (z : ℂ) (hn : ‖z‖ ≤ 1) (hi : z.im = 0) : ‖E z‖ ≤ ε := by
    have heq : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using hi.symm)
    simpa only [heq] using hdiam z.re ((Complex.abs_re_le_norm z).trans hn)

  have hGnorm (z : ℂ) : ‖G z‖ = B z := by
    change ‖Complex.exp ((Real.log ε : ℂ) - (a : ℂ) * Complex.I * (w z).log)‖ =
      M ^ (ω z) * ε ^ (1 - ω z)
    rw [Complex.norm_exp, Real.rpow_def_of_pos hM, Real.rpow_def_of_pos hε, ← Real.exp_add]
    apply congrArg Real.exp
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.log_im, a, ω]
    ring
  have hBpos (z : ℂ) : 0 < B z :=
    mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hε _)
  have hF_le (z : ℂ) (c : ℝ) : ‖F z‖ ≤ c ↔ ‖E z‖ ≤ c * B z := by
    dsimp only [F]
    rw [norm_div, hGnorm, div_le_iff₀ (hBpos z)]

  have hw_re (z : ℂ) (hn : ‖z‖ ≤ 1) : 0 ≤ (w z).re := by
    dsimp only [w]
    rw [halfDisk_cayley_re]
    exact div_nonneg (by nlinarith [norm_nonneg z]) (Complex.normSq_nonneg _)
  have hw_im (z : ℂ) (hi : 0 ≤ z.im) : 0 ≤ (w z).im := by
    dsimp only [w]
    rw [halfDisk_cayley_im]
    exact div_nonneg (by positivity) (Complex.normSq_nonneg _)
  have hscale : 2 / Real.pi * (Real.pi / 2) = 1 := by
    field_simp [Real.pi_ne_zero]
  have hω (z : ℂ) (hz : z ∈ K) : 0 ≤ ω z ∧ ω z ≤ 1 := by
    have harg₀ := Complex.arg_nonneg_iff.mpr (hw_im z hz.2)
    have harg₁ := Complex.arg_le_pi_div_two_iff.mpr (Or.inl (hw_re z hz.1))
    have hscale₀ : 0 ≤ 2 / Real.pi := by positivity
    exact ⟨mul_nonneg hscale₀ harg₀,
      (mul_le_mul_of_nonneg_left harg₁ hscale₀).trans_eq hscale⟩

  let m := min M ε
  have hm : 0 < m := lt_min hM hε
  have hmB (z : ℂ) (hz : z ∈ K) : m ≤ B z := by
    obtain ⟨hω₀, hω₁⟩ := hω z hz
    calc
      m = m ^ (ω z) * m ^ (1 - ω z) := by
        rw [← Real.rpow_add hm, add_sub_cancel, Real.rpow_one]
      _ ≤ B z :=
        mul_le_mul (Real.rpow_le_rpow hm.le (min_le_left _ _) hω₀)
          (Real.rpow_le_rpow hm.le (min_le_right _ _) (sub_nonneg.mpr hω₁))
          (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hM.le _)

  intro ζ hn hi
  change ‖E ζ‖ ≤ B ζ
  suffices h : ‖F ζ‖ ≤ 1 by simpa only [one_mul] using (hF_le ζ 1).mp h
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  by_contra! hbad
  have hc₀ : 0 < c := zero_lt_one.trans hc
  have hcm : m < c * m := by simpa only [one_mul] using mul_lt_mul_of_pos_right hc hm

  -- A superlevel set of ‖E‖ stays away from the two corners in its closure.
  let V := D ∩ (U ∩ (fun z => ‖E z‖) ⁻¹' Ioi (c * m))
  have hV : IsOpen V := hD.inter (hE.continuousOn.norm.isOpen_inter_preimage hU isOpen_Ioi)
  have hclosure : closure V ⊆ K ∩ (fun z => ‖E z‖) ⁻¹' Ici (c * m) :=
    closure_minimal (fun _ hz => ⟨hDK hz.1, hz.2.2.le⟩)
      ((hE.continuousOn.mono hsub).norm.preimage_isClosed_of_isClosed hK isClosed_Ici)
  have hζD : ζ ∈ D := ⟨hn, hi⟩
  have hζK := hDK hζD
  have hζV : ζ ∈ V := by
    refine ⟨hζD, hsub hζK, ?_⟩
    exact (mul_le_mul_of_nonneg_left (hmB ζ hζK) hc₀.le).trans_lt
      (lt_of_not_ge (fun h => hbad.not_ge ((hF_le ζ c).mpr h)))

  have hregular (z : ℂ) (hz : z ∈ closure V) : ‖z‖ < 1 ∨ 0 < z.im := by
    obtain ⟨hzK, hzE⟩ := hclosure hz
    by_contra! h
    have hnz := le_antisymm hzK.1 h.1
    have hiz := le_antisymm h.2 hzK.2
    have hmin : ‖E z‖ ≤ m := le_min (harc z hnz hzK.2) (hdiam' z hzK.1 hiz)
    exact hcm.not_ge (le_trans hzE hmin)
  have hden (z : ℂ) (hz : z ∈ closure V) : 1 - z ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    simpa using hregular 1 hz
  have hSlit (z : ℂ) (hz : z ∈ closure V) : w z ∈ Complex.slitPlane := by
    have hd : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr (hden z hz)
    rw [Complex.mem_slitPlane_iff]
    rcases hregular z hz with hnz | hiz
    · left
      dsimp only [w]
      rw [halfDisk_cayley_re]
      exact div_pos (by nlinarith [norm_nonneg z]) hd
    · right
      dsimp only [w]
      rw [halfDisk_cayley_im]
      exact (div_pos (by positivity) hd).ne'

  have hFd : DiffContOnCl ℂ F V := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hw : DifferentiableAt ℂ w z := by
      exact (differentiableAt_id.const_add 1).div (differentiableAt_id.const_sub 1) (hden z hz)
    have hlog := hw.clog (hSlit z hz)
    have hG : DifferentiableAt ℂ G z :=
      ((differentiableAt_const _).sub (hlog.const_mul _)).cexp
    have hEz := hE.differentiableAt (hU.mem_nhds (hsub (hclosure hz).1))
    exact (hEz.div hG (Complex.exp_ne_zero _)).differentiableWithinAt
  have hb : Bornology.IsBounded V :=
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset (fun z hz => by
      simpa only [Metric.mem_ball, dist_zero_right] using (show ‖z‖ < 1 from hz.1.1))

  have hfront (z : ℂ) (hz : z ∈ frontier V) : ‖F z‖ ≤ c := by
    rw [hV.frontier_eq] at hz
    obtain ⟨hzcl, hzout⟩ := hz
    have hzK := (hclosure hzcl).1
    apply (hF_le z c).mpr
    by_cases hnz : ‖z‖ = 1
    · have hiz : 0 < z.im := (hregular z hzcl).resolve_left (not_lt_of_ge hnz.ge)
      have harg : (w z).arg = Real.pi / 2 := by
        apply Complex.arg_eq_pi_div_two_iff.mpr
        exact ⟨by simp [w, halfDisk_cayley_re, hnz],
          by
            dsimp only [w]
            rw [halfDisk_cayley_im]
            exact div_pos (by positivity) (Complex.normSq_pos.mpr (hden z hzcl))⟩
      have hBM : B z = M := by simp [B, ω, harg, hscale]
      rw [hBM]
      exact (harc z hnz hiz.le).trans (le_mul_of_one_le_left hM.le hc.le)
    · by_cases hiz : z.im = 0
      · have harg : (w z).arg = 0 := by
          apply Complex.arg_eq_zero_iff.mpr
          exact ⟨hw_re z hzK.1, by simp [w, halfDisk_cayley_im, hiz]⟩
        have hBε : B z = ε := by simp [B, ω, harg]
        rw [hBε]
        exact (hdiam' z hzK.1 hiz).trans (le_mul_of_one_le_left hε.le hc.le)
      · have hzE : ‖E z‖ ≤ c * m := by
          apply le_of_not_gt
          intro hzgt
          exact hzout ⟨⟨lt_of_le_of_ne hzK.1 hnz, lt_of_le_of_ne hzK.2 (Ne.symm hiz)⟩,
            hsub hzK, hzgt⟩
        exact hzE.trans (mul_le_mul_of_nonneg_left (hmB z hzK) hc₀.le)

  exact hbad.not_ge
    (Complex.norm_le_of_forall_mem_frontier_norm_le hb hFd hfront (subset_closure hζV))

end Z6
