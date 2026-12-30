module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Model.Monotonicity
import Z6.Bridge.Critical

/-!
# Initial bounds on the walk interval

We sum the first-merger loss by dominated convergence of slopes, use the walk loops to integrate
the reciprocal bound, and estimate the fourth moment by pairing opposite walk increments.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6
namespace Auxiliary517

open Set

private abbrev Site := Fin 6 → ℤ

private theorem conv_eq_tsum (f g : (Fin 6 → ℤ) → ℝ≥0∞) (x : Fin 6 → ℤ) :
    (f ⋆ᵣ₊ g) x = ∑' y, f y * g (-y + x) := by
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : (Fin 6 → ℤ) ≃ DiscreteConvolution.addFiber x :=
    { toFun := fun y => ⟨(y, -y + x), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab => ab.1.1
      left_inv := fun y => rfl
      right_inv := fun ab => by
        obtain ⟨⟨a, b⟩, hab⟩ := ab
        have h : a + b = x := DiscreteConvolution.mem_addFiber.1 hab
        subst h
        simp }
  exact (e.tsum_eq fun ab => f ab.1.1 * g ab.1.2).symm

private theorem conv_mono {f g F G : Site → ℝ≥0∞} (hf : f ≤ F) (hg : g ≤ G) :
    f ⋆ᵣ₊ g ≤ F ⋆ᵣ₊ G := by
  intro z
  rw [conv_eq_tsum, conv_eq_tsum]
  exact tsum_le_tsum fun y => mul_le_mul' (hf y) (hg _)

private theorem conv_mass (f g : Site → ℝ≥0∞) :
    (∑' x, (f ⋆ᵣ₊ g) x) = (∑' x, f x) * ∑' y, g y := by
  simp_rw [conv_eq_tsum]
  rw [tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left]
  exact congrArg (f x * ·) ((Equiv.addLeft (-x)).tsum_eq g)

private theorem J_mass {L : ℕ} (hL : 1 ≤ L) : ∑' z, ENNReal.ofReal (interaction L z) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
    (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
    PercLib.Analysis.tsum_boxStep (by decide) hL, ENNReal.ofReal_one]

private theorem origin (L : ℕ) (β : ℝ≥0) (g : Site → ℝ≥0∞) :
    (∑' x, twoPoint L β x * ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ g) x) =
      ((fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ g)) 0 := by
  simp only [conv_eq_tsum, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← (Equiv.neg Site).tsum_eq (fun x => twoPoint L β x * (ENNReal.ofReal (interaction L y) * g (-y + x)))]
  refine tsum_congr fun x => ?_
  simp only [Equiv.neg_apply, twoPoint_neg, zero_add, add_comm (-y), mul_left_comm]

private noncomputable def kTwo (L : ℕ) (β : ℝ≥0) :=
  (fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β)

private theorem kTwo_mass {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) :
    ∑' z, kTwo L β z = susceptibility L β ^ 2 := by
  rw [kTwo, conv_mass, conv_mass, J_mass hL, tsum_twoPoint, one_mul, sq]

private noncomputable def pt (L : ℕ) (z : Site) (x : ℝ) :=
  (twoPoint L x.toNNReal z).toReal

private theorem twoPoint_mono_intensity (L : ℕ) {β γ : ℝ≥0} (h : β ≤ γ) (x : Site) :
    twoPoint L β x ≤ twoPoint L γ x := by
  classical
  rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
  refine lintegral_cluster_mono L h (measurable_one.indicator (measurableSet_mem x)) ?_
  intro A B hAB
  by_cases hx : x ∈ A
  · simp [hx, hAB hx]
  · simp [Set.indicator_apply, hx]

private theorem pt_mono (L : ℕ) (z : Site) : Monotone (pt L z) :=
  fun _ _ h => ENNReal.toReal_mono (twoPoint_ne_top _ _ _)
    (twoPoint_mono_intensity L (Real.toNNReal_mono h) z)

private theorem sum_deriv {f : Site → ℝ → ℝ} {g : ℝ → ℝ} {u : Site → ℝ}
    {b c : ℝ} (hb : 0 ≤ b) (hbc : b < c) (hu : Summable u)
    (hs : ∀ x ∈ Icc 0 c, HasSum (fun z => f z x) (g x))
    (hd : ∀ z x, x ∈ Icc 0 c → DifferentiableWithinAt ℝ (f z) (Ici 0) x)
    (hbound : ∀ z x, x ∈ Icc 0 c → ‖derivWithin (f z) (Ici 0) x‖ ≤ u z) :
    Summable (fun z => derivWithin (f z) (Ici 0) b) ∧
    HasDerivWithinAt g (∑' z, derivWithin (f z) (Ici 0) b) (Ici 0) b := by
  have hb' : b ∈ Icc 0 c := ⟨hb, hbc.le⟩
  refine ⟨Summable.of_norm_bounded hu (fun z => hbound z b hb'), ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hev : ∀ᶠ y in 𝓝[Ici 0 \ {b}] b, y ∈ Icc 0 c ∧ y ≠ b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hbc)]
      with y hy hyc using ⟨⟨hy.1, le_of_lt hyc⟩, hy.2⟩
  have heq : (fun y => ∑' z, slope (f z) b y) =ᶠ[𝓝[Ici 0 \ {b}] b] slope g b := by
    filter_upwards [hev] with y hy
    simp only [slope_def_field]
    exact (((hs y hy.1).sub (hs b hb')).div_const (y - b)).tsum_eq
  refine Tendsto.congr' heq (tendsto_tsum_of_dominated_convergence hu
    (fun z => hasDerivWithinAt_iff_tendsto_slope.mp (hd z b hb').hasDerivWithinAt) ?_)
  filter_upwards [hev] with y hy z
  rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy.2))]
  exact (convex_Icc (0 : ℝ) c).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd z x hx).hasDerivWithinAt.mono Icc_subset_Ici_self)
    (hbound z) hb' hy.1

private theorem chi_deriv {L : ℕ} (hL : 1 ≤ L)
    (hsub : ∀ b : ℝ≥0, b < 1 → (b : ℝ≥0∞) < criticalIntensity L)
    (hpt : ∀ (b : ℝ≥0), b < 1 → ∀ z,
      DifferentiableWithinAt ℝ (pt L z) (Ici 0) b ∧
      derivWithin (pt L z) (Ici 0) b ≤ (kTwo L b z).toReal)
    {β : ℝ≥0} (hb : β < 1) :
    Summable (fun z => derivWithin (pt L z) (Ici 0) β) ∧
    HasDerivWithinAt (chiReal L) (∑' z, derivWithin (pt L z) (Ici 0) β) (Ici 0) β := by
  obtain ⟨c,hbc,hc⟩ := exists_between hb
  have hc' := hsub c hc
  have hfin : (∑' z, kTwo L c z) ≠ ⊤ := by
    rw [kTwo_mass hL]
    exact ENNReal.pow_ne_top (susceptibility_lt_top hc').ne
  have hxle (x : ℝ) (hx : x ∈ Icc 0 (c : ℝ)) : x.toNNReal ≤ c := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx.1]
    exact hx.2
  have hp (x : ℝ) (hx : x ∈ Icc 0 (c : ℝ)) (z : Site) :
      DifferentiableWithinAt ℝ (pt L z) (Ici 0) x ∧
      derivWithin (pt L z) (Ici 0) x ≤ (kTwo L x.toNNReal z).toReal := by
    simpa only [Real.coe_toNNReal _ hx.1] using hpt _ ((hxle x hx).trans_lt hc) z
  refine sum_deriv β.coe_nonneg (NNReal.coe_lt_coe.mpr hbc)
    (ENNReal.summable_toReal hfin) ?_ (fun z x hx => (hp x hx z).1) ?_
  · intro x hx
    have hs := summable_twoPoint_toReal ((ENNReal.coe_le_coe.mpr (hxle x hx)).trans_lt hc')
    rw [chiReal, ← tsum_twoPoint, ENNReal.tsum_toReal_eq (twoPoint_ne_top _ _)]
    exact hs.hasSum
  · intro z x hx
    rw [Real.norm_of_nonneg ((pt_mono L z).monotoneOn _).derivWithin_nonneg]
    have hm : twoPoint L x.toNNReal ≤ twoPoint L c := twoPoint_mono_intensity L (hxle x hx)
    exact (hp x hx z).2.trans (ENNReal.toReal_mono
      (ne_top_of_le_ne_top hfin (le_tsum _ z)) (conv_mono le_rfl (conv_mono hm hm) z))

private theorem real_mass {f : Site → ℝ≥0∞} {a : ℝ≥0∞} (h : ∑' z, f z = a)
    (ha : a ≠ ⊤) : HasSum (fun z => (f z).toReal) a.toReal := by
  subst a
  rw [ENNReal.tsum_toReal_eq (fun z => ne_top_of_le_ne_top ha (le_tsum _ z))]
  exact (ENNReal.summable_toReal ha).hasSum

private theorem mass_loss {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : Summable (fun z => derivWithin (pt L z) (Ici 0) β))
    (hd : HasDerivWithinAt (chiReal L) (∑' z, derivWithin (pt L z) (Ici 0) β) (Ici 0) β) :
    let τ := twoPoint L β
    let τ2 := τ ⋆ᵣ₊ τ
    let K3 := (fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
    let upper := τ2 ⋆ᵣ₊ (fun z => τ z * kTwo L β z)
    K3 0 < ⊤ →
    (∀ z, let loss := (kTwo L β z).toReal - derivWithin (pt L z) (Ici 0) β
          0 ≤ loss ∧ loss ≤ (upper z).toReal) →
    0 ≤ 1 - flowG L β ∧ 1 - flowG L β ≤ (K3 0).toReal := by
  intro τ τ2 K3 upper hfin hl
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hχ2 := ENNReal.pow_ne_top (n := 2) (susceptibility_lt_top hb).ne
  have hup : ∑' z, upper z = susceptibility L β ^ 2 * K3 0 := by
    unfold upper τ2 τ kTwo K3
    rw [conv_mass, conv_mass, tsum_twoPoint, origin, sq]
  have hu := real_mass hup (ENNReal.mul_ne_top hχ2 hfin.ne)
  have hk := real_mass (kTwo_mass hL β) hχ2
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ← chiReal_coe] at hu
  rw [ENNReal.toReal_pow, ← chiReal_coe] at hk
  have hd' := hd.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)
  have hsum := hk.sub hs.hasSum
  have hlo := hasSum_le (fun z => (hl z).1) hasSum_zero hsum
  have hhi := hasSum_le (fun z => (hl z).2) hsum hu
  rw [flowG, hd', one_sub_div (pow_ne_zero 2 hχ.ne')]
  exact ⟨div_nonneg hlo (by positivity), (div_le_iff₀ (by positivity)).mpr
    (hhi.trans_eq (mul_comm _ _))⟩

private theorem primitive {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun t : ℝ => 2 * t + (1 - t) * Real.log (1 - t))
      (1 + Real.log (1 - x)⁻¹) x := by
  have h := (hasDerivAt_id' x).const_sub 1
  have hx' := (sub_pos.mpr hx).ne'
  have hd := ((hasDerivAt_id' x).const_mul 2).add (h.mul (h.log hx'))
  convert hd using 1
  rw [Real.log_inv]
  field_simp
  ring

private theorem reciprocal {L : ℕ} {A b : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ b) (hb' : b < 1)
    (hd : ∀ x ∈ Icc 0 b, 0 < chiReal L x ∧ DifferentiableWithinAt ℝ (chiReal L) (Ici 0) x ∧
      1 - flowG L x ≤ A * (1 + Real.log (1 - x)⁻¹)) :
    (chiReal L b)⁻¹ ≤ 1 - b + 2 * A := by
  let F (x : ℝ) := (chiReal L x)⁻¹ + x
  let B (x : ℝ) := 1 + A * (2 * x + (1 - x) * Real.log (1 - x))
  have hF (x : ℝ) (hx : x ∈ Icc 0 b) :
      HasDerivWithinAt F (1 - flowG L x) (Ici 0) x := by
    obtain ⟨hχ, h, -⟩ := hd x hx
    rw [flowG, sub_eq_add_neg, add_comm, ← neg_div]
    exact (h.hasDerivWithinAt.inv hχ.ne').add (hasDerivAt_id' x).hasDerivWithinAt
  have hB (x : ℝ) (hx : x ∈ Icc 0 b) :
      HasDerivAt B (A * (1 + Real.log (1 - x)⁻¹)) x :=
    ((primitive (hx.2.trans_lt hb')).const_mul A).const_add 1
  have hz : F 0 ≤ B 0 := by
    simp [F, B, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero]
  have h : F b ≤ B b := image_le_of_deriv_right_le_deriv_boundary
    (f' := fun x => 1 - flowG L x) (B' := fun x => A * (1 + Real.log (1 - x)⁻¹))
    (fun x hx => ((hF x hx).mono Icc_subset_Ici_self).continuousWithinAt)
    (fun x hx => (hF x (Ico_subset_Icc_self hx)).mono (Ici_subset_Ici.mpr hx.1)) hz
    (fun x hx => (hB x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hB x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => (hd x (Ico_subset_Icc_self hx)).2.2) ⟨hb, le_rfl⟩
  have hlog := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hb').le
    (Real.log_nonpos (sub_pos.mpr hb').le (sub_le_self 1 hb))
  have hle : 2 * b + (1 - b) * Real.log (1 - b) ≤ 2 := by linarith
  unfold F B at h
  linarith [mul_le_mul_of_nonneg_left hle ha]

/-! ### Fourth moment of the walk -/

private theorem weighted_conv (f g w : Site → ℝ≥0∞) :
    (∑' z, w z * (f ⋆ᵣ₊ g) z) = ∑' x, f x * ∑' y, w (x + y) * g y := by
  simp only [conv_eq_tsum, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [← (Equiv.addLeft x).tsum_eq (fun z => w z * (f x * g (-x + z)))]
  exact tsum_congr fun y => by simp [mul_left_comm]

private theorem paired_step {J : Site → ℝ≥0∞} (hJ : ∑' x, J x = 1)
    (hs : ∀ x, J (-x) = J x) (g : Site → ℝ≥0∞) (w v : Site → ℝ)
    (hw : ∀ z, 0 ≤ w z) (h : ∀ x, J x ≠ 0 → ∀ y, w (x + y) + w (-x + y) ≤ 2 * v y) :
    (∑' z, ENNReal.ofReal (w z) * (J ⋆ᵣ₊ g) z) ≤ ∑' y, ENNReal.ofReal (v y) * g y := by
  let f x := J x * ∑' y, ENNReal.ofReal (w (x + y)) * g y
  rw [weighted_conv]
  change (∑' x, f x) ≤ _
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by finiteness)).mp
  calc
    2 * ∑' x, f x = ∑' x, (f x + f (-x)) := by
      rw [two_mul, tsum_add]
      exact congrArg ((∑' x, f x) + ·) ((Equiv.neg Site).tsum_eq f).symm
    _ ≤ ∑' x, J x * (2 * ∑' y, ENNReal.ofReal (v y) * g y) := by
      refine tsum_le_tsum fun x => ?_
      unfold f
      rw [hs, ← mul_add]
      by_cases hx : J x = 0
      · simp [hx]
      apply mul_le_mul_right _ _
      rw [← tsum_add, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun y => ?_
      rw [← add_mul, ← mul_assoc]
      apply mul_le_mul_left _ _
      rw [← ENNReal.ofReal_add (hw _) (hw _), ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (h x hx y)
    _ = _ := by rw [ENNReal.tsum_mul_right, hJ, one_mul]

private theorem pair_geometry (x y : Site) :
    ‖latticeEuclid (x + y)‖ ^ 2 + ‖latticeEuclid (-x + y)‖ ^ 2 =
      2 * (‖latticeEuclid y‖ ^ 2 + ‖latticeEuclid x‖ ^ 2) ∧
    ‖latticeEuclid (x + y)‖ ^ 4 + ‖latticeEuclid (-x + y)‖ ^ 4 ≤
      2 * (‖latticeEuclid y‖ ^ 4 + 6 * ‖latticeEuclid x‖ ^ 2 * ‖latticeEuclid y‖ ^ 2 +
        (‖latticeEuclid x‖ ^ 2) ^ 2) := by
  have ha : latticeEuclid (x + y) = latticeEuclid y + latticeEuclid x := by
    ext i
    simp [latticeEuclid, add_comm]
  have hs : latticeEuclid (-x + y) = latticeEuclid y - latticeEuclid x := by
    ext i
    simp [latticeEuclid, sub_eq_neg_add]
  have hi := real_inner_mul_inner_self_le (latticeEuclid y) (latticeEuclid x)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
  have h4 (t : ℝ) : t ^ 4 = (t ^ 2) ^ 2 := by ring
  simp only [ha, hs, h4, norm_add_sq_real, norm_sub_sq_real]
  constructor
  · ring
  · linarith

private theorem range_sq {L : ℕ} {x : Site} (hx : ENNReal.ofReal (interaction L x) ≠ 0) :
    ‖latticeEuclid x‖ ^ 2 ≤ 6 * (L : ℝ) ^ 2 := by
  rw [interaction_eq_ite] at hx
  split_ifs at hx with h
  · rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin 6, (L : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        change (x i : ℝ) ^ 2 ≤ _
        have h' : |(x i : ℝ)| ≤ L := by exact_mod_cast h.2 i
        exact sq_le_sq' (abs_le.mp h').1 (abs_le.mp h').2
      _ = _ := by simp
  · simp at hx

private noncomputable def momentE (p : ℕ) (g : Site → ℝ≥0∞) :=
  ∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ p) * g z

private theorem step_moments {J : Site → ℝ≥0∞} (hJ : ∑' x, J x = 1)
    (hs : ∀ x, J (-x) = J x) {Q : ℝ} (hq : 0 ≤ Q)
    (hr : ∀ x, J x ≠ 0 → ‖latticeEuclid x‖ ^ 2 ≤ Q)
    (g : Site → ℝ≥0∞) (hg : ∑' y, g y = 1) :
    momentE 2 (J ⋆ᵣ₊ g) ≤ momentE 2 g + ENNReal.ofReal Q ∧
    momentE 4 (J ⋆ᵣ₊ g) ≤ momentE 4 g + ENNReal.ofReal (6 * Q) * momentE 2 g +
      ENNReal.ofReal (Q ^ 2) := by
  constructor
  · refine (paired_step hJ hs g (fun y => ‖latticeEuclid y‖ ^ 2)
      (fun y => ‖latticeEuclid y‖ ^ 2 + Q) (fun y => sq_nonneg _) ?_).trans_eq ?_
    · intro x hx y
      rw [(pair_geometry x y).1]
      gcongr
      exact hr x hx
    · simp_rw [ENNReal.ofReal_add (sq_nonneg _) hq, add_mul]
      rw [tsum_add, ENNReal.tsum_mul_left, hg, mul_one]
      rfl
  · refine (paired_step hJ hs g (fun y => ‖latticeEuclid y‖ ^ 4)
      (fun y => ‖latticeEuclid y‖ ^ 4 + 6 * Q * ‖latticeEuclid y‖ ^ 2 + Q ^ 2)
      (fun y => by positivity) ?_).trans_eq ?_
    · intro x hx y
      apply (pair_geometry x y).2.trans
      have := hr x hx
      gcongr
    · have hexp (y : Site) :
          ENNReal.ofReal (‖latticeEuclid y‖ ^ 4 + 6 * Q * ‖latticeEuclid y‖ ^ 2 + Q ^ 2) =
            ENNReal.ofReal (‖latticeEuclid y‖ ^ 4) +
              ENNReal.ofReal (6 * Q) * ENNReal.ofReal (‖latticeEuclid y‖ ^ 2) +
              ENNReal.ofReal (Q ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity)]
      simp_rw [hexp, add_mul, mul_assoc]
      rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hg, mul_one]
      rfl

private theorem walk_moments {J : Site → ℝ≥0∞} (hJ : ∑' x, J x = 1)
    (hs : ∀ x, J (-x) = J x) {Q : ℝ} (hq : 0 ≤ Q)
    (hr : ∀ x, J x ≠ 0 → ‖latticeEuclid x‖ ^ 2 ≤ Q) (n : ℕ) :
    let atom : Site → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let W := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
    (∑' z, W z) = 1 ∧ momentE 2 W ≤ ENNReal.ofReal (n * Q) ∧
      momentE 4 W ≤ ENNReal.ofReal (3 * (n : ℝ) ^ 2 * Q ^ 2) := by
  let atom : Site → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
  induction n with
  | zero =>
    have hz : latticeEuclid 0 = 0 := by ext i; simp [latticeEuclid]
    simp [momentE, mul_ite, hz]
  | succ n ih =>
    let g := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
    obtain ⟨hg,h2,h4⟩ := ih
    obtain ⟨h2',h4'⟩ := step_moments hJ hs hq hr g hg
    dsimp only
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [conv_mass, hg, hJ, one_mul], h2'.trans ?_, h4'.trans ?_⟩
    · refine (add_le_add h2 le_rfl).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) hq, Nat.cast_succ, add_mul, one_mul]
    · refine (add_le_add (add_le_add h4 (mul_le_mul_right h2 _)) le_rfl).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      linarith [sq_nonneg Q]

private theorem series_fourth {J : Site → ℝ≥0∞} (hJ : ∑' x, J x = 1)
    (hs : ∀ x, J (-x) = J x) {Q : ℝ} (hq : 0 ≤ Q)
    (hr : ∀ x, J x ≠ 0 → ‖latticeEuclid x‖ ^ 2 ≤ Q)
    {β : ℝ≥0} (hβ : β < 1) :
    let atom : Site → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let U z := ∑' n : ℕ, (β : ℝ≥0∞) ^ n * (((fun f => J ⋆ᵣ₊ f)^[n]) atom) z
    momentE 4 U ≤ ENNReal.ofReal (6 * Q ^ 2 * ((1 - (β : ℝ))⁻¹) ^ 3) := by
  intro atom U
  let W (n : ℕ) := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
  have hb : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hb' : ‖(β : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg β.coe_nonneg]
  have hsum := (hasSum_sq_mul_geometric_of_norm_lt_one hb').mul_left (3 * Q ^ 2)
  calc
    momentE 4 U = ∑' n : ℕ, (β : ℝ≥0∞) ^ n * momentE 4 (W n) := by
      simp only [momentE, U, ← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      exact tsum_congr fun n => tsum_congr fun z => mul_left_comm _ _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (3 * Q ^ 2 * ((n : ℝ) ^ 2 * (β : ℝ) ^ n)) := by
      refine tsum_le_tsum fun n => ?_
      refine (mul_le_mul_right (walk_moments hJ hs hq hr n).2.2 _).trans_eq ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow β.coe_nonneg,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ = ENNReal.ofReal (3 * Q ^ 2 * ((β : ℝ) * (1 + β) / (1 - β : ℝ) ^ 3)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [div_eq_mul_inv, ← inv_pow, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left
        (show (β : ℝ) * (1 + β) ≤ 2 by nlinarith [β.coe_nonneg]) (sq_nonneg Q)]

private theorem normalized_fourth {L : ℕ} {β : ℝ≥0} {C : ℝ}
    (hχ : 0 < chiReal L β) (hc : 0 ≤ C)
    (h : momentE 4 (twoPoint L β) ≤
      ENNReal.ofReal (C * (entryQJ L * chiReal L β) ^ 2 * chiReal L β)) :
    Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
    twoPointMoment L β 4 ≤ C * (entryQJ L * chiReal L β) ^ 2 := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs := real_mass (show (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 4) * twoPoint L β z) =
    momentE 4 (twoPoint L β) from rfl) hfin
  have he (z : Site) : (ENNReal.ofReal (‖latticeEuclid z‖ ^ 4) * twoPoint L β z).toReal /
      chiReal L β = ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), normalizedTwoPoint,
      mul_div_assoc]
  have hs' := hs.div_const (chiReal L β)
  simp only [he] at hs'
  refine ⟨hs'.summable, hs'.tsum_eq.trans_le ((div_le_iff₀ hχ).mpr ?_)⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem fourth_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : β < 1)
    {C D k : ℝ} (hk : 0 < k) (hq : 6 * (L : ℝ) ^ 2 ≤ k * entryQJ L)
    (hD : 0 < D) (hc : 6 * k ^ 2 * D ^ 3 ≤ C)
    (hχ : 0 < chiReal L β) (hd : (1 - (β : ℝ))⁻¹ ≤ D * chiReal L β) :
    let J := fun z => ENNReal.ofReal (interaction L z)
    let atom : Site → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let U z := ∑' n : ℕ, (β : ℝ≥0∞) ^ n * (((fun f => J ⋆ᵣ₊ f)^[n]) atom) z
    (∀ z, twoPoint L β z ≤ U z) →
    Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
    twoPointMoment L β 4 ≤ C * (entryQJ L * chiReal L β) ^ 2 := by
  intro J atom U hu
  have hb' : (β : ℝ) < 1 := by exact_mod_cast hb
  have hpos := sub_pos.mpr hb'
  have hs : ∀ x, J (-x) = J x := fun x => by simp [J, Bridge.interaction_neg]
  refine normalized_fourth hχ (le_trans (by positivity) hc) ?_
  calc
    momentE 4 (twoPoint L β) ≤ momentE 4 U := tsum_le_tsum fun z => mul_le_mul_right (hu z) _
    _ ≤ ENNReal.ofReal (6 * (k * entryQJ L) ^ 2 * ((1 - (β : ℝ))⁻¹) ^ 3) :=
      series_fourth (J_mass hL) hs (le_trans (by positivity) hq)
        (fun _ hx => (range_sq hx).trans hq) hb
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ 6 * (k * entryQJ L) ^ 2 * (D * chiReal L β) ^ 3 := by gcongr
        _ = 6 * k ^ 2 * D ^ 3 * (entryQJ L * chiReal L β) ^ 2 * chiReal L β := by ring
        _ ≤ _ := by gcongr

/-! ### Comparison on the initial interval -/

private theorem entry_gap {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : β ≤ (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal) :
    β < 1 ∧ entryJ L ≤ 1 - (β : ℝ) := by
  have hj := entryJ_pos hL
  have hj' : entryJ L ≤ 1 :=
    inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ rangeCount L by exact_mod_cast rangeCount_pos hL)
  have hp := Real.rpow_le_one hj.le hj' (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have h := Real.rpow_le_rpow_of_exponent_ge hj hj' (by norm_num : (1 : ℝ) / 100 ≤ 1)
  rw [Real.rpow_one] at h
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.mpr hp)] at hb
  exact ⟨NNReal.coe_lt_coe.mp (by rw [NNReal.coe_one]; linarith), by linarith⟩

private theorem log_nonneg {β : ℝ≥0} (hb : β < 1) :
    0 ≤ 1 + Real.log (1 - (β : ℝ))⁻¹ := by
  have hb' : (β : ℝ) < 1 := by exact_mod_cast hb
  rw [Real.log_inv]
  linarith [Real.log_nonpos (sub_pos.mpr hb').le (sub_le_self 1 β.coe_nonneg)]

private theorem comparison {L : ℕ} {A : ℝ} (ha : 0 < A) (hj : 0 < entryJ L)
    (hsub : ∀ b : ℝ≥0, b < 1 → (b : ℝ≥0∞) < criticalIntensity L)
    (hd : ∀ b : ℝ≥0, b < 1 → DifferentiableWithinAt ℝ (chiReal L) (Ici 0) b ∧
      1 - flowG L b ≤ A * entryJ L * (1 + Real.log (1 - (b : ℝ))⁻¹))
    {β : ℝ≥0} (hb : β < 1) (hgap : entryJ L ≤ 1 - (β : ℝ)) :
    (chiReal L β)⁻¹ ≤ 1 - (β : ℝ) + 2 * A * entryJ L ∧
    (1 - (β : ℝ))⁻¹ ≤ (1 + 2 * A) * chiReal L β := by
  have hb' : (β : ℝ) < 1 := by exact_mod_cast hb
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hsub β hb)
  have hrec : (chiReal L β)⁻¹ ≤ 1 - (β : ℝ) + 2 * (A * entryJ L) := by
    refine reciprocal (by positivity) β.coe_nonneg hb' ?_
    intro x h
    have h' : x.toNNReal < 1 := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h.1, NNReal.coe_one]
      exact h.2.trans_lt hb'
    refine ⟨chiReal_pos (hsub x.toNNReal h'), ?_⟩
    simpa only [Real.coe_toNNReal _ h.1] using hd _ h'
  refine ⟨by rw [mul_assoc]; exact hrec, ?_⟩
  have hx' : (chiReal L β)⁻¹ ≤ (1 + 2 * A) * (1 - (β : ℝ)) := by
    nlinarith
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hb')]
  rw [inv_le_iff_one_le_mul₀ hx] at hx'
  exact hx'.trans_eq (by ring)

end Auxiliary517

open Auxiliary517

set_option linter.unusedVariables false in
theorem entry_walk_initial_bounds_of_inputs
    (h_entry_first_merger_loss : ∀ (L : ℕ) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let K2 := J ⋆ᵣ₊ τ2
      let upper := τ2 ⋆ᵣ₊ (fun z => τ z * K2 z)
      ∀ z, let f := fun b : ℝ => (twoPoint L b.toNNReal z).toReal
        let loss := (K2 z).toReal - derivWithin f (Set.Ici 0) β
        DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧ K2 z < ⊤ ∧ upper z < ⊤ ∧
          0 ≤ loss ∧ loss ≤ (upper z).toReal)
    (h_entry_walk_loop_bounds :
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, β < 1 →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
        let U z := ∑' n : ℕ, (β : ℝ≥0∞) ^ n * (((fun f => J ⋆ᵣ₊ f)^[n]) atom) z
        let U2 := U ⋆ᵣ₊ U
        (⨆ z, (J ⋆ᵣ₊ (U ⋆ᵣ₊ U2)) z) ≤
          ENNReal.ofReal (C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))) ∧
        (⨆ z, (J ⋆ᵣ₊ (U2 ⋆ᵣ₊ U2)) z) ≤
          ENNReal.ofReal (C * entryJ L * (1 - (β : ℝ))⁻¹))
    (h_entry_walk_path_domination : ∀ (L : ℕ) (β : ℝ≥0) (hβ : β < 1),
      let J := fun z => ENNReal.ofReal (interaction L z)
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let U z := ∑' n : ℕ, (β : ℝ≥0∞) ^ n * (((fun f => J ⋆ᵣ₊ f)^[n]) atom) z
      (∀ z, twoPoint L β z ≤ U z) ∧
        susceptibility L β ≤ ENNReal.ofReal ((1 - (β : ℝ))⁻¹) ∧ susceptibility L β < ⊤) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      ∀ β : ℝ≥0, β ≤ βe →
        let χ := chiReal L β
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
        let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let logBound := C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))
        (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
        DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
        1 - (β : ℝ) ≤ χ⁻¹ ∧ χ⁻¹ ≤ 1 - (β : ℝ) + C * entryJ L ∧
        C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
        0 ≤ 1 - flowG L β ∧ K3 0 < ⊤ ∧ 1 - flowG L β ≤ (K3 0).toReal ∧
        (⨆ z, K3 z) ≤ ENNReal.ofReal logBound ∧
        (⨆ z, K4 z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2 := by
  obtain ⟨A,hA,hloops⟩ := h_entry_walk_loop_bounds
  obtain ⟨c,_,hc,_,hparam⟩ := entry_parameters.2
  let k := 6 / c
  let D := 1 + 2 * A
  let C := max D (max (A * D) (6 * k ^ 2 * D ^ 3))
  have hk : 0 < k := by unfold k; positivity
  have hD : 1 ≤ D := by unfold D; linarith
  have hDC : D ≤ C := le_max_left _ _
  have hAD : A * D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hM : 6 * k ^ 2 * D ^ 3 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hAC : 2 * A ≤ C := (show 2 * A ≤ D by unfold D; linarith).trans hDC
  have hC := hD.trans hDC
  refine ⟨C, hC, ?_⟩
  intro L hL βe β he χ J τ τ2 K3 K4 logBound
  have hj := entryJ_pos hL
  obtain ⟨hb,hgap⟩ := entry_gap hL he
  -- Path domination gives subcriticality on the full open walk interval.
  have hsub (b : ℝ≥0) (h : b < 1) : (b : ℝ≥0∞) < criticalIntensity L := by
    obtain ⟨u,hbu,hu⟩ := exists_between h
    apply (ENNReal.coe_lt_coe.mpr hbu).trans_le
    unfold criticalIntensity
    exact le_iSup₂ (f := fun t (_ : susceptibility L t < ⊤) => (t : ℝ≥0∞))
      u (h_entry_walk_path_domination L u hu).2.2
  -- Transfer both walk loop bounds and sum the first-merger loss.
  have hlocal (b : ℝ≥0) (h : b < 1) :
      let t := twoPoint L b
      let t2 := t ⋆ᵣ₊ t
      let T := J ⋆ᵣ₊ (t ⋆ᵣ₊ t2)
      DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) b ∧
      0 ≤ 1 - flowG L b ∧ T 0 < ⊤ ∧ 1 - flowG L b ≤ (T 0).toReal ∧
      (⨆ z, T z) ≤ ENNReal.ofReal (A * entryJ L * (1 + Real.log (1 - (b : ℝ))⁻¹)) ∧
      (⨆ z, (J ⋆ᵣ₊ (t2 ⋆ᵣ₊ t2)) z) ≤ ENNReal.ofReal (A * entryJ L * (1 - (b : ℝ))⁻¹) := by
    intro t t2 T
    have hp := (h_entry_walk_path_domination L b h).1
    have hp2 := conv_mono hp hp
    obtain ⟨hl3,hl4⟩ := hloops L hL b h
    have ht : (⨆ z, T z) ≤ ENNReal.ofReal (A * entryJ L * (1 + Real.log (1 - (b : ℝ))⁻¹)) :=
      (iSup_mono (conv_mono (le_refl J) (conv_mono hp hp2))).trans hl3
    have hf : T 0 < ⊤ := ((le_iSup T 0).trans ht).trans_lt ENNReal.ofReal_lt_top
    obtain ⟨hs,hd⟩ := chi_deriv hL hsub (fun u hu z => by
      have hm := h_entry_first_merger_loss L u (hsub u hu) z
      exact ⟨hm.1, sub_nonneg.mp hm.2.2.2.1⟩) h
    have hm := mass_loss hL (hsub b h) hs hd hf
      (fun z => (h_entry_first_merger_loss L b (hsub b h) z).2.2.2)
    exact ⟨hd.differentiableWithinAt, hm.1, hf, hm.2, ht,
      (iSup_mono (conv_mono (le_refl J) (conv_mono hp2 hp2))).trans hl4⟩
  obtain ⟨hrec,hd⟩ := comparison hA hj hsub (fun b h => by
    obtain ⟨hd,_,_,hl,ht,_⟩ := hlocal b h
    refine ⟨hd, hl.trans ?_⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((le_iSup _ 0).trans ht)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (mul_pos hA hj).le (log_nonneg h)))) hb hgap
  obtain ⟨hdiff,hg,hfin,hloss,h3,h4⟩ := hlocal β hb
  obtain ⟨hpath,hup,hs⟩ := h_entry_walk_path_domination L β hb
  have hχ : 0 < χ := chiReal_pos (by simpa using hsub β hb)
  have hgap' := hj.trans_le hgap
  have hu : χ ≤ (1 - (β : ℝ))⁻¹ := by
    unfold χ
    rw [chiReal_coe]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hup).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  refine ⟨hsub β hb, hs, hdiff, (le_inv_comm₀ hgap' hχ).mpr hu,
    hrec.trans (by gcongr), ?_, hu.trans (le_mul_of_one_le_left (by positivity) hC),
    hg, hfin, hloss, h3.trans ?_, h4.trans ?_, ?_⟩
  · rw [inv_mul_le_iff₀ (zero_lt_one.trans_le hC)]
    exact hd.trans (mul_le_mul_of_nonneg_right hDC hχ.le)
  · apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : A ≤ C)
      hj.le) (log_nonneg hb)
  · apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ A * entryJ L * (D * χ) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = A * D * entryJ L * χ := by ring
      _ ≤ _ := by gcongr
  · have hq : 6 * (L : ℝ) ^ 2 ≤ k * entryQJ L := by
      unfold k
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith [(hparam L hL).1]
    exact fourth_bound hL hb hk hq (zero_lt_one.trans_le hD) hM hχ hd hpath

end Z6

end
