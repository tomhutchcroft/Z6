/-
Parts of this file are adapted, with changes, from:
* TauCeti/Analysis/Fourier/Kronecker.lean
  Copyright (c) 2026 The Tau Ceti contributors. Apache License 2.0.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.External.HausdorffYoung
import Z6.Foundations.TwoPoint
import Z6.Foundations.Brackets
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.TreeGraphBounds
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Auxiliary lemmas for the marked row crude square bound
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate

namespace Z6
namespace Auxiliary214

abbrev Site := Fin 6 → ℤ

/-- Orthogonality of the characters on the torus. -/
theorem integral_mFourier' (n : Fin 6 → ℤ) :
    ∫ x : UnitAddTorus (Fin 6), mFourier n x = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp orthonormal_mFourier) 0 n
  simp only [ContinuousMap.inner_toLp, mFourier_zero, ContinuousMap.one_apply, map_one,
    mul_one, eq_comm (a := (0 : Fin 6 → ℤ))] at h
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, ← h]
  rfl

theorem finite_of_mem_clustersOff {A : Finset Site} {ω : Bond → Bool}
    (hω : ∀ x, (cluster ω x).Finite) (C : clustersOff A ω) : (C : Set Site).Finite := by
  obtain ⟨C, x, hx, rfl⟩ := C
  exact (hω x).subset (fun y hy => isUpperSet_connection x y (Auxiliary13.closeAt_le A ω) hy)

theorem weighted_partition_id {L : ℕ} {A : Finset Site} {ω : Bond → Bool}
    (θ : UnitAddTorus (Fin 6)) (hfin : ∀ C : clustersOff A ω, (C : Set Site).Finite)
    (hR : (∑' x, mergeRate L (A : Set Site) (clusterOff A ω x)) < ⊤) :
    (∑' C : clustersOff A ω, (mergeRate L A C.1).toReal • (∑' z : C.1, mFourier z θ)) =
      ∑' x, (mergeRate L (A : Set Site) (clusterOff A ω x)).toReal • mFourier x θ := by
  classical
  have hi : Summable (fun x : Site => (mergeRate L (A : Set Site) (clusterOff A ω x)).toReal • mFourier x θ) := by
    apply (ENNReal.summable_toReal hR.ne).of_norm_bounded
    intro x
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary23.norm_mFourier_apply_le θ x)
  have hs := Auxiliary57.exterior_complex_partition A ω
    (fun C => (mergeRate L A C).toReal) (fun x => mFourier x θ) hfin
    (by
      convert hi.subtype (fun x => x ∉ A) using 1
      funext x
      rw [Function.comp_apply, show mergeRate L (A : Set Site) (clusterOff A ω x) = mergeRate L A (clusterOff A ω x) from rfl,
        clusterOff_of_notMem x.2])
  rw [hs.2.2]
  calc
    _ = ∑' x : ↑((↑A : Set Site)ᶜ), (mergeRate L (A : Set Site) (clusterOff A ω x)).toReal • mFourier x θ := by
      apply tsum_congr
      intro x
      rw [show mergeRate L (A : Set Site) (clusterOff A ω x) = mergeRate L A (clusterOff A ω x) from rfl,
        clusterOff_of_notMem (show (x : Site) ∉ A from x.2)]
    _ = _ := by
      rw [tsum_subtype ((↑A : Set Site)ᶜ) (fun x => (mergeRate L (A : Set Site) (clusterOff A ω x)).toReal • mFourier x θ)]
      exact tsum_congr fun x => by
        by_cases hx : x ∈ A
        · simp [mergeRate, clusterOff_of_mem hx]
        · simp [hx]

theorem contactOperator_fourierMark_coe {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    contactOperator L β (fourierMark θ) (A : Set Site) =
      ((flowG L β * chiReal L β * A.card : ℝ) : ℂ)⁻¹ *
        ∫ ω, ∑' x, ((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ) * mFourier x θ
          ∂percolationMeasure L β := by
  rw [contactOperator, finLift_coe]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Auxiliary2966.cluster_finite_ae L hβ, Auxiliary2966.exterior_rate_finite_ae L hL hβ A] with
    ω h1 h2
  have hfin := finite_of_mem_clustersOff (A := A) h1
  have := weighted_partition_id (L := L) θ hfin h2
  simp only [Complex.real_smul] at this
  rw [← this]
  refine tsum_congr fun C => ?_
  have hm := Auxiliary2966.mass_smul_fourierMark θ C.1 (hfin C)
  rw [Complex.real_smul] at hm
  rw [← hm]
  ring

/-! ### Parseval inequalities from Hausdorff–Young at exponent two -/

theorem holder_two : (2 : ℝ≥0∞).HolderConjugate 2 :=
  ENNReal.HolderConjugate.instTwoTwo

/-- The Fourier series of a summable coefficient family is continuous. -/
theorem continuous_hat (c : Site → ℂ) (hc : Summable fun x => ‖c x‖) :
    Continuous fun θ : UnitAddTorus (Fin 6) => ∑' x, c x • mFourier x θ := by
  refine continuous_tsum (fun x => (mFourier x).continuous.const_smul (c x)) hc
    (fun x θ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Auxiliary23.norm_mFourier_apply_le θ x)

/-- Parseval, upper bound: `∫ |f̂|² ≤ ∑ |f|²`. -/
theorem hy_forward (c : Site → ℂ) (hc : Summable fun x => ‖c x‖) :
    ∫⁻ θ : UnitAddTorus (Fin 6), ‖∑' x, c x • mFourier x θ‖ₑ ^ 2 ≤ ∑' x, ‖c x‖ₑ ^ 2 := by
  have := holder_two
  have h := UnitAddTorus.eLpNorm_tsum_smul_mFourier_le_tsum (d := Fin 6) hc (p := 2) (q := 2)
    le_rfl
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (continuous_hat c hc).aestronglyMeasurable] at h
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).1 h

theorem tsum_enorm_ne_top {c : Site → ℂ} (hc : Summable fun x => ‖c x‖) :
    ∑' x, ‖c x‖ₑ ≠ ⊤ := by
  have : ∑' x, ‖c x‖ₑ = ENNReal.ofReal (∑' x, ‖c x‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hc]
    simp_rw [ofReal_norm]
  rw [this]
  exact ENNReal.ofReal_ne_top

theorem enorm_smul_mFourier_le (z : ℂ) (n : Site) (θ : UnitAddTorus (Fin 6)) :
    ‖z • mFourier n θ‖ₑ ≤ ‖z‖ₑ := by
  rw [eNorm_smul]
  calc ‖z‖ₑ * ‖mFourier n θ‖ₑ ≤ ‖z‖ₑ * 1 := by
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.2 (Auxiliary23.norm_mFourier_apply_le θ _)
    _ = _ := mul_one _

theorem mFourierCoeff_hat (c : Site → ℂ) (hc : Summable fun x => ‖c x‖) (n : Site) :
    mFourierCoeff (fun θ : UnitAddTorus (Fin 6) => ∑' x, c x • mFourier x θ) n = c n := by
  classical
  unfold mFourierCoeff
  change ∫ t : UnitAddTorus (Fin 6), mFourier (-n) t • ∑' x, c x • mFourier x t
    ∂(Measure.pi fun _ => (AddCircle.haarAddCircle : Measure UnitAddCircle)) = c n
  rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have h1 : ∀ θ : UnitAddTorus (Fin 6),
      mFourier (-n) θ • ∑' x, c x • mFourier x θ = ∑' x, c x • mFourier (x - n) θ := by
    intro θ
    have hs : Summable fun x => c x • mFourier x θ := by
      refine Summable.of_norm_bounded hc (fun x => ?_)
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Auxiliary23.norm_mFourier_apply_le θ x)
    rw [smul_eq_mul, ← hs.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [show x - n = -n + x by abel, mFourier_add]
    simp only [smul_eq_mul]
    ring
  simp_rw [h1]
  have hmeas : ∀ x, AEStronglyMeasurable (fun θ : UnitAddTorus (Fin 6) => c x • mFourier (x - n) θ)
      volume := fun x => ((mFourier (x - n)).continuous.const_smul (c x)).aestronglyMeasurable
  have hfin : ∑' x, ∫⁻ θ : UnitAddTorus (Fin 6), ‖c x • mFourier (x - n) θ‖ₑ ≠ ⊤ := by
    have hle : ∀ x, ∫⁻ θ : UnitAddTorus (Fin 6), ‖c x • mFourier (x - n) θ‖ₑ ≤ ‖c x‖ₑ := by
      intro x
      calc ∫⁻ θ : UnitAddTorus (Fin 6), ‖c x • mFourier (x - n) θ‖ₑ
          ≤ ∫⁻ θ : UnitAddTorus (Fin 6), ‖c x‖ₑ :=
            lintegral_mono fun θ => enorm_smul_mFourier_le _ _ _
        _ = ‖c x‖ₑ := by simp
    exact ne_top_of_le_ne_top (tsum_enorm_ne_top hc) (tsum_le_tsum hle)
  refine (integral_tsum hmeas hfin).trans ?_
  rw [tsum_eq_single n]
  · rw [integral_smul, integral_mFourier']
    simp
  · intro x hx
    rw [integral_smul, integral_mFourier']
    simp [sub_eq_zero, hx]

/-- Parseval, lower bound: `∑ |f|² ≤ ∫ |f̂|²`. -/
theorem hy_dual (c : Site → ℂ) (hc : Summable fun x => ‖c x‖) :
    ∑' x, ‖c x‖ₑ ^ 2 ≤ ∫⁻ θ : UnitAddTorus (Fin 6), ‖∑' x, c x • mFourier x θ‖ₑ ^ 2 := by
  have := holder_two
  have h := UnitAddTorus.eLpNorm_mFourierCoeff_le_tsum (d := Fin 6)
    (g := fun θ : UnitAddTorus (Fin 6) => ∑' x, c x • mFourier x θ)
    (continuous_hat c hc).aestronglyMeasurable (p := 2) (q := 2) le_rfl ENNReal.ofNat_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (continuous_hat c hc).aestronglyMeasurable] at h
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, mFourierCoeff_hat c hc] at h
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).1 h

/-! ### The transform of a convolution -/

/-- The shear `(z, y) ↦ (z, z - y)` of `ℤ⁶ × ℤ⁶`. -/
def shear : Site × Site ≃ Site × Site where
  toFun p := (p.1, p.1 - p.2)
  invFun p := (p.1, p.1 - p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem conv_transform (f g : Site → ℂ) (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖) (θ : UnitAddTorus (Fin 6)) :
    Summable (fun y => ‖∑' z, f z * g (z - y)‖) ∧
      ∑' y, (∑' z, f z * g (z - y)) * mFourier y θ =
        (∑' z, f z * mFourier z θ) * ∑' v, g v * mFourier (-v) θ := by
  have hG : Summable fun p : Site × Site => ‖f p.1 * g p.2‖ := by
    simpa only [norm_mul] using
      hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hP : Summable fun p : Site × Site => ‖f p.1 * g (p.1 - p.2)‖ :=
    (shear.summable_iff (f := fun p : Site × Site => ‖f p.1 * g p.2‖)).2 hG
  -- the family in the order `(y, z)`
  have hP' : Summable fun p : Site × Site => ‖f p.2 * g (p.2 - p.1)‖ :=
    (Equiv.prodComm Site Site).summable_iff (f := fun p : Site × Site => ‖f p.1 * g (p.1 - p.2)‖) |>.2 hP
  have hQ' : Summable fun p : Site × Site => ‖f p.2 * g (p.2 - p.1) * mFourier p.1 θ‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hP'
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Auxiliary23.norm_mFourier_apply_le θ _)
  have hslice : ∀ y, Summable fun z => ‖f z * g (z - y)‖ := fun y => hP'.prod_factor y
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => ?_) hP'.prod
    exact norm_tsum_le_tsum_norm (hslice y)
  · have hQ'c : Summable fun p : Site × Site => f p.2 * g (p.2 - p.1) * mFourier p.1 θ :=
      hQ'.of_norm
    have h1 : ∑' y, (∑' z, f z * g (z - y)) * mFourier y θ =
        ∑' p : Site × Site, f p.2 * g (p.2 - p.1) * mFourier p.1 θ := by
      rw [hQ'c.tsum_prod]
      refine tsum_congr fun y => ?_
      rw [← tsum_mul_right]
    have h2 : ∑' p : Site × Site, f p.2 * g (p.2 - p.1) * mFourier p.1 θ =
        ∑' p : Site × Site, (f p.1 * mFourier p.1 θ) * (g p.2 * mFourier (-p.2) θ) := by
      rw [← (Equiv.prodComm Site Site).tsum_eq, ← shear.tsum_eq]
      refine tsum_congr fun p => ?_
      simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, shear, Equiv.coe_fn_mk]
      have : mFourier (p.1 - p.2) θ = mFourier p.1 θ * mFourier (-p.2) θ := by
        rw [sub_eq_add_neg, mFourier_add]
      rw [sub_sub_cancel, this]
      ring
    rw [h1, h2, tsum_mul_tsum_of_summable_norm]
    · have hf' : Summable fun x => ‖f x * mFourier x θ‖ := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) hf
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (Auxiliary23.norm_mFourier_apply_le θ _)
      exact hf'
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) hg
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Auxiliary23.norm_mFourier_apply_le θ _)

/-! ### The majorant `1_A * J * τ` -/

/-- The majorant `t_A(y) = ∑_(a ∈ A) ∑_z J(z - a) τ(z - y)` of the exterior coefficients. -/
noncomputable def tw (L : ℕ) (β : ℝ≥0) (A : Finset Site) (y : Site) : ℝ :=
  ∑ a ∈ A, ∑' z, interaction L (z - a) * (twoPoint L β (z - y)).toReal

theorem summable_norm_ofReal {f : Site → ℝ} (h : Summable f) (hn : ∀ x, 0 ≤ f x) :
    Summable fun x => ‖(f x : ℂ)‖ := by
  refine h.congr fun x => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (hn x)]

theorem summable_J (L : ℕ) (a : Site) : Summable fun z : Site => interaction L (z - a) :=
  (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)

theorem norm_Jhat_le {L : ℕ} (hL : 1 ≤ L) (θ : UnitAddTorus (Fin 6)) :
    ‖∑' w : Site, (interaction L w : ℂ) * mFourier w θ‖ ≤ 1 := by
  have hs : Summable fun w : Site => interaction L w := Bridge.summable_interaction L
  calc ‖∑' w : Site, (interaction L w : ℂ) * mFourier w θ‖
      ≤ ∑' w : Site, ‖(interaction L w : ℂ) * mFourier w θ‖ := norm_tsum_le_tsum_norm (by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => ?_) hs
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Bridge.interaction_nonneg L w)]
        exact mul_le_of_le_one_right (Bridge.interaction_nonneg L w)
          (Auxiliary23.norm_mFourier_apply_le θ _))
    _ ≤ ∑' w : Site, interaction L w := by
        refine Summable.tsum_le_tsum (fun w => ?_) (by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => ?_) hs
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Bridge.interaction_nonneg L w)]
          exact mul_le_of_le_one_right (Bridge.interaction_nonneg L w)
            (Auxiliary23.norm_mFourier_apply_le θ _)) hs
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Bridge.interaction_nonneg L w)]
        exact mul_le_of_le_one_right (Bridge.interaction_nonneg L w)
          (Auxiliary23.norm_mFourier_apply_le θ _)
    _ = 1 := Auxiliary269.tsum_interaction_eq_one hL

theorem tauhat_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    ∑' v : Site, ((twoPoint L β v).toReal : ℂ) * mFourier (-v) θ =
      (chiReal L β : ℂ) * (phi L β θ : ℂ) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : (chiReal L β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (chiReal_pos hβ').ne'
  rw [← phiHat_eq_ofReal_phi, phiHat, ← tsum_mul_left]
  rw [← (Equiv.neg Site).tsum_eq (fun v => ((twoPoint L β v).toReal : ℂ) * mFourier (-v) θ)]
  refine tsum_congr fun v => ?_
  simp only [Equiv.neg_apply, neg_neg, smul_eq_mul, normalizedTwoPoint]
  rw [show (twoPoint L β (-v)).toReal = (twoPoint L β v).toReal by rw [twoPoint_neg]]
  push_cast
  field_simp

theorem tw_facts {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) :
    (∀ y, 0 ≤ tw L β A y) ∧ Summable (tw L β A) ∧
      ∀ θ : UnitAddTorus (Fin 6), ‖∑' y, (tw L β A y : ℂ) • mFourier y θ‖ ≤
        ‖∑ a ∈ A, mFourier a θ‖ * (chiReal L β * |phi L β θ|) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  let τ : Site → ℝ := fun v => (twoPoint L β v).toReal
  let ha : Site → Site → ℝ := fun a y => ∑' z, interaction L (z - a) * τ (z - y)
  let f : Site → Site → ℂ := fun a z => ((interaction L (z - a) : ℝ) : ℂ)
  let g : Site → ℂ := fun v => (τ v : ℂ)
  have hf : ∀ a, Summable fun z => ‖f a z‖ := fun a =>
    summable_norm_ofReal (summable_J L a) (fun z => Bridge.interaction_nonneg L _)
  have hg : Summable fun v => ‖g v‖ :=
    summable_norm_ofReal (summable_twoPoint_toReal hβ) (fun _ => ENNReal.toReal_nonneg)
  have hcast : ∀ a y, (ha a y : ℂ) = ∑' z, f a z * g (z - y) := by
    intro a y
    simp only [ha, f, g]
    rw [Complex.ofReal_tsum]
    simp
  have hnn : ∀ a y, 0 ≤ ha a y := fun a y =>
    tsum_nonneg fun z => mul_nonneg (Bridge.interaction_nonneg L _) ENNReal.toReal_nonneg
  have hsum : ∀ a, Summable (ha a) := fun a => by
    have := (conv_transform (f a) g (hf a) hg 0).1
    refine Summable.of_norm ?_
    refine this.congr fun y => ?_
    rw [← hcast, Complex.norm_real]
  have htw : ∀ y, tw L β A y = ∑ a ∈ A, ha a y := fun y => rfl
  refine ⟨fun y => by rw [htw]; exact Finset.sum_nonneg fun a _ => hnn a y, ?_, ?_⟩
  · have : tw L β A = fun y => ∑ a ∈ A, ha a y := funext htw
    rw [this]
    exact summable_sum fun a _ => hsum a
  · intro θ
    have hbd : ∀ a, Summable fun y => ‖(ha a y : ℂ) • mFourier y θ‖ := fun a => by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => ?_) (hsum a)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hnn a y)]
      exact mul_le_of_le_one_right (hnn a y) (Auxiliary23.norm_mFourier_apply_le θ _)
    have hsm : ∀ a, Summable fun y => (ha a y : ℂ) • mFourier y θ := fun a => (hbd a).of_norm
    have h1 : ∑' y, (tw L β A y : ℂ) • mFourier y θ =
        ∑ a ∈ A, ∑' y, (ha a y : ℂ) • mFourier y θ := by
      rw [← Summable.tsum_finsetSum (fun a _ => hsm a)]
      refine tsum_congr fun y => ?_
      rw [htw]
      push_cast
      rw [Finset.sum_smul]
    have h2 : ∀ a, ∑' y, (ha a y : ℂ) • mFourier y θ =
        mFourier a θ * (∑' w : Site, (interaction L w : ℂ) * mFourier w θ) *
          ((chiReal L β : ℂ) * (phi L β θ : ℂ)) := by
      intro a
      have hct := (conv_transform (f a) g (hf a) hg θ).2
      simp_rw [← hcast] at hct
      have e1 : ∑' y, (ha a y : ℂ) • mFourier y θ = ∑' y, (ha a y : ℂ) * mFourier y θ :=
        tsum_congr fun y => by rw [smul_eq_mul]
      rw [e1, hct, tauhat_eq hβ]
      congr 2
      rw [← (Equiv.addRight a).tsum_eq (fun z => f a z * mFourier z θ)]
      rw [mul_comm]
      rw [← tsum_mul_right]
      refine tsum_congr fun w => ?_
      simp only [Equiv.coe_addRight, f, add_sub_cancel_right, mFourier_add]
      ring
    rw [h1, Finset.sum_congr rfl fun a _ => h2 a, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [norm_mul, norm_mul]
    have hphi : ‖((chiReal L β : ℂ) * (phi L β θ : ℂ))‖ = chiReal L β * |phi L β θ| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hχ.le,
        Real.norm_eq_abs]
    rw [hphi]
    calc ‖∑ a ∈ A, mFourier a θ‖ * ‖∑' w : Site, (interaction L w : ℂ) * mFourier w θ‖ *
          (chiReal L β * |phi L β θ|)
        ≤ ‖∑ a ∈ A, mFourier a θ‖ * 1 * (chiReal L β * |phi L β θ|) := by
          gcongr
          exact norm_Jhat_le hL θ
      _ = _ := by rw [mul_one]

/-! ### The exterior coefficients -/

/-- The expected exterior merger rate at a site, in `ℝ≥0∞`. -/
noncomputable def cE (L : ℕ) (β : ℝ≥0) (A : Finset Site) (y : Site) : ℝ≥0∞ :=
  ∫⁻ ω, mergeRate L (A : Set Site) (clusterOff A ω y) ∂percolationMeasure L β

/-- The expected exterior merger rate at a site, as a real number. -/
noncomputable def coef (L : ℕ) (β : ℝ≥0) (A : Finset Site) (y : Site) : ℝ :=
  ∫ ω, (mergeRate L (A : Set Site) (clusterOff A ω y)).toReal ∂percolationMeasure L β

theorem measurable_ext (L : ℕ) (A : Finset Site) (y : Site) :
    Measurable fun ω : Bond → Bool => mergeRate L (A : Set Site) (clusterOff A ω y) :=
  (Auxiliary2966.mergeRate_measurable L A).comp (Auxiliary2966.off_measurable A y)

theorem coef_eq (L : ℕ) (β : ℝ≥0) (A : Finset Site) (y : Site) :
    coef L β A y = (cE L β A y).toReal :=
  integral_toReal (measurable_ext L A y).aemeasurable
    (ae_of_all _ fun _ => Auxiliary57.mergeRate_lt_top L A _)

theorem tsum_cE_ne_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) : ∑' y, cE L β A y ≠ ⊤ := by
  have h : ∑' y, cE L β A y =
      ∫⁻ ω, ∑' x : Site, mergeRate L (A : Set Site) (clusterOff A ω x) ∂percolationMeasure L β :=
    (lintegral_tsum fun x => (measurable_ext L A x).aemeasurable).symm
  rw [h]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (susceptibility_lt_top hβ).ne) (Auxiliary2966.exterior_rate_bound L hL β A)

theorem cE_ne_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (y : Site) : cE L β A y ≠ ⊤ :=
  ne_top_of_le_ne_top (tsum_cE_ne_top hL hβ A) (le_tsum _ y)

theorem coef_nonneg (L : ℕ) (β : ℝ≥0) (A : Finset Site) (y : Site) : 0 ≤ coef L β A y :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

theorem summable_coef {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) : Summable (coef L β A) := by
  have : coef L β A = fun y => (cE L β A y).toReal := funext (coef_eq L β A)
  rw [this]
  exact ENNReal.summable_toReal (tsum_cE_ne_top hL hβ A)

theorem integral_ext_series {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    ∫ ω, ∑' x, ((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ) * mFourier x θ
        ∂percolationMeasure L β =
      ∑' x, (coef L β A x : ℂ) * mFourier x θ := by
  have hmeas : ∀ x, AEStronglyMeasurable (fun ω : Bond → Bool =>
      ((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ) * mFourier x θ)
      (percolationMeasure L β) := fun x =>
    ((Complex.measurable_ofReal.comp (measurable_ext L A x).ennreal_toReal).mul_const
      _).aestronglyMeasurable
  have hle : ∀ x, ∫⁻ ω, ‖((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ) *
      mFourier x θ‖ₑ ∂percolationMeasure L β ≤ cE L β A x := by
    intro x
    refine lintegral_mono fun ω => ?_
    rw [eNorm_mul]
    calc ‖((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ)‖ₑ * ‖mFourier x θ‖ₑ
        ≤ ‖((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ)‖ₑ * 1 := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.2 (Auxiliary23.norm_mFourier_apply_le θ _)
      _ = mergeRate L (A : Set Site) (clusterOff A ω x) := by
          rw [mul_one, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (Auxiliary57.mergeRate_lt_top L A _).ne]
  have hfin : ∑' x, ∫⁻ ω, ‖((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ) *
      mFourier x θ‖ₑ ∂percolationMeasure L β ≠ ⊤ :=
    ne_top_of_le_ne_top (tsum_cE_ne_top hL hβ A) (tsum_le_tsum hle)
  rw [integral_tsum hmeas hfin]
  refine tsum_congr fun x => ?_
  rw [integral_mul_const, integral_complex_ofReal]
  rfl

theorem measure_mem_cluster (L : ℕ) (β : ℝ≥0) (y z : Site) :
    percolationMeasure L β {ω | z ∈ cluster ω y} = twoPoint L β (z - y) := by
  classical
  have h := lintegral_cluster_add L β 0 y ({S : Set Site | z ∈ S}.indicator 1)
  simp only [zero_add] at h
  have e1 : ∫⁻ ω, ({S : Set Site | z ∈ S}.indicator 1 : Set Site → ℝ≥0∞) (cluster ω y)
      ∂percolationMeasure L β = percolationMeasure L β {ω | z ∈ cluster ω y} := by
    have hs : MeasurableSet {ω : Bond → Bool | z ∈ cluster ω y} :=
      Bridge.measurable_cluster y (measurableSet_mem z)
    rw [← lintegral_indicator_one hs]
    refine lintegral_congr fun ω => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have e2 : ∫⁻ ω, ({S : Set Site | z ∈ S}.indicator 1 : Set Site → ℝ≥0∞)
      ((· + y) '' cluster ω 0) ∂percolationMeasure L β = twoPoint L β (z - y) := by
    rw [twoPoint_eq_lintegral]
    refine lintegral_congr fun ω => ?_
    have : z ∈ (· + y) '' cluster ω 0 ↔ z - y ∈ cluster ω 0 := by
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa using hw
      · intro hz
        exact ⟨z - y, hz, by simp⟩
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, this]
  rw [← e1, h, e2]

theorem clusterOff_subset (A : Finset Site) (ω : Bond → Bool) (y : Site) :
    clusterOff A ω y ⊆ cluster ω y := by
  by_cases hy : y ∈ A
  · rw [clusterOff_of_mem hy]
    exact Set.empty_subset _
  · rw [clusterOff_of_notMem hy]
    intro w hw
    exact isUpperSet_connection y w (Auxiliary13.closeAt_le A ω) hw

theorem coef_le_tw {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (y : Site) : coef L β A y ≤ tw L β A y := by
  classical
  rw [coef_eq]
  have hnn : 0 ≤ tw L β A y := (tw_facts hL hβ A).1 y
  have hsl : ∀ a, Summable fun z => interaction L (z - a) * (twoPoint L β (z - y)).toReal := by
    intro a
    refine Summable.of_nonneg_of_le (fun z => mul_nonneg (Bridge.interaction_nonneg L _)
      ENNReal.toReal_nonneg) (fun z => ?_) (summable_J L a)
    have : (twoPoint L β (z - y)).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (twoPoint_le_one L β (z - y))
      simpa using this
    exact mul_le_of_le_one_right (Bridge.interaction_nonneg L _) this
  have hm : ∀ a z, Measurable fun ω : Bond → Bool => (cluster ω y).indicator
      (fun z => ENNReal.ofReal (interaction L (z - a))) z := by
    intro a z
    have hs : MeasurableSet {ω : Bond → Bool | z ∈ cluster ω y} :=
      Bridge.measurable_cluster y (measurableSet_mem z)
    simp only [Set.indicator_apply]
    exact Measurable.ite hs measurable_const measurable_const
  have key : cE L β A y ≤ ENNReal.ofReal (tw L β A y) := by
    calc cE L β A y ≤ ∫⁻ ω, mergeRate L (A : Set Site) (cluster ω y) ∂percolationMeasure L β :=
          lintegral_mono fun ω => Auxiliary2966.mergeRate_mono L A (clusterOff_subset A ω y)
      _ = ∫⁻ ω, ∑ a ∈ A, ∑' z, (cluster ω y).indicator
            (fun z => ENNReal.ofReal (interaction L (z - a))) z ∂percolationMeasure L β := by
          simp_rw [Auxiliary2966.mergeRate_as_sum]
      _ = ∑ a ∈ A, ∑' z, ENNReal.ofReal (interaction L (z - a)) * twoPoint L β (z - y) := by
          rw [lintegral_finsetSum _ (fun a _ => Measurable.tsum fun z => hm a z)]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [lintegral_tsum fun z => (hm a z).aemeasurable]
          refine tsum_congr fun z => ?_
          have : ∀ ω, (cluster ω y).indicator (fun z => ENNReal.ofReal (interaction L (z - a))) z =
              {ω : Bond → Bool | z ∈ cluster ω y}.indicator
                (fun _ => ENNReal.ofReal (interaction L (z - a))) ω := by
            intro ω
            simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          simp_rw [this]
          have hs : MeasurableSet {ω : Bond → Bool | z ∈ cluster ω y} :=
            Bridge.measurable_cluster y (measurableSet_mem z)
          rw [lintegral_indicator_const hs, measure_mem_cluster]
      _ = ENNReal.ofReal (tw L β A y) := by
          rw [tw, ENNReal.ofReal_sum_of_nonneg (fun a _ => tsum_nonneg fun z =>
            mul_nonneg (Bridge.interaction_nonneg L _) ENNReal.toReal_nonneg)]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (Bridge.interaction_nonneg L _)
            ENNReal.toReal_nonneg) (hsl a)]
          refine tsum_congr fun z => ?_
          rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg L _),
            ENNReal.ofReal_toReal (twoPoint_ne_top L β _)]
  exact ENNReal.toReal_le_of_le_ofReal hnn key

/-! ### The per-cluster square bound -/

theorem ofReal_norm_sq (z : ℂ) : ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem fourierMark_coe (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    fourierMark θ (A : Set Site) = ((A.card : ℝ) : ℂ)⁻¹ * ∑ a ∈ A, mFourier a θ := by
  classical
  simp only [fourierMark, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, Finset.tsum_subtype' A (fun x => mFourier x θ)]

theorem contactOperator_fourierMark_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    contactOperator L β (fourierMark θ) (A : Set Site) =
      (((flowG L β * chiReal L β * A.card)⁻¹ : ℝ) : ℂ) *
        ∑' y, (coef L β A y : ℂ) • mFourier y θ := by
  rw [contactOperator_fourierMark_coe hL hβ θ A, integral_ext_series hL hβ θ A, Complex.ofReal_inv]
  simp only [smul_eq_mul]

theorem core {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) :
    ∫⁻ θ : UnitAddTorus (Fin 6),
        ENNReal.ofReal (‖contactOperator L β (fourierMark θ) (A : Set Site)‖ ^ 2) ≤
      ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) *
        ∫⁻ θ : UnitAddTorus (Fin 6),
          ENNReal.ofReal (‖fourierMark θ (A : Set Site)‖ ^ 2 * phi L β θ ^ 2) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  set c0 : ℝ := (flowG L β * chiReal L β * A.card)⁻¹ with hc0
  have hcs : Summable fun y => ‖(coef L β A y : ℂ)‖ :=
    summable_norm_ofReal (summable_coef hL hβ A) (coef_nonneg L β A)
  obtain ⟨htw0, htws, htwb⟩ := tw_facts hL hβ A
  have htwn : Summable fun y => ‖(tw L β A y : ℂ)‖ := summable_norm_ofReal htws htw0
  -- the parseval chain
  have h1 : ∫⁻ θ : UnitAddTorus (Fin 6), ‖∑' y, (coef L β A y : ℂ) • mFourier y θ‖ₑ ^ 2 ≤
      ∫⁻ θ : UnitAddTorus (Fin 6),
        (‖∑ a ∈ A, mFourier a θ‖ₑ * ENNReal.ofReal (chiReal L β * |phi L β θ|)) ^ 2 := by
    calc ∫⁻ θ : UnitAddTorus (Fin 6), ‖∑' y, (coef L β A y : ℂ) • mFourier y θ‖ₑ ^ 2
        ≤ ∑' y, ‖(coef L β A y : ℂ)‖ₑ ^ 2 := hy_forward _ hcs
      _ ≤ ∑' y, ‖(tw L β A y : ℂ)‖ₑ ^ 2 := by
          refine tsum_le_tsum fun y => ?_
          gcongr
          rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (coef_nonneg L β A y), Real.norm_of_nonneg (htw0 y)]
          exact ENNReal.ofReal_le_ofReal (coef_le_tw hL hβ A y)
      _ ≤ ∫⁻ θ : UnitAddTorus (Fin 6), ‖∑' y, (tw L β A y : ℂ) • mFourier y θ‖ₑ ^ 2 :=
          hy_dual _ htwn
      _ ≤ _ := by
          refine lintegral_mono fun θ => ?_
          gcongr
          rw [← ofReal_norm, ← ofReal_norm]
          rw [← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (htwb θ)
  have hT : ∀ θ : UnitAddTorus (Fin 6),
      ENNReal.ofReal (‖contactOperator L β (fourierMark θ) (A : Set Site)‖ ^ 2) =
        ENNReal.ofReal (c0 ^ 2) * ‖∑' y, (coef L β A y : ℂ) • mFourier y θ‖ₑ ^ 2 := by
    intro θ
    rw [contactOperator_fourierMark_eq hL hβ θ A, ofReal_norm_sq, eNorm_mul, mul_pow,
      ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      sq_abs]
  have hR : ∀ θ : UnitAddTorus (Fin 6),
      ENNReal.ofReal (c0 ^ 2) * (‖∑ a ∈ A, mFourier a θ‖ₑ *
          ENNReal.ofReal (chiReal L β * |phi L β θ|)) ^ 2 =
        ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) *
          ENNReal.ofReal (‖fourierMark θ (A : Set Site)‖ ^ 2 * phi L β θ ^ 2) := by
    intro θ
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_pow
      (mul_nonneg (norm_nonneg _) (mul_nonneg hχ.le (abs_nonneg _))),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [fourierMark_coe, norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
    have hcχ : c0 * chiReal L β = (flowG L β)⁻¹ * ((A.card : ℝ))⁻¹ := by
      rw [hc0, mul_inv, mul_inv]
      have : (chiReal L β)⁻¹ * chiReal L β = 1 := inv_mul_cancel₀ hχ.ne'
      calc (flowG L β)⁻¹ * (chiReal L β)⁻¹ * (A.card : ℝ)⁻¹ * chiReal L β
          = (flowG L β)⁻¹ * (A.card : ℝ)⁻¹ * ((chiReal L β)⁻¹ * chiReal L β) := by ring
        _ = _ := by rw [this, mul_one]
    calc c0 ^ 2 * (‖∑ a ∈ A, mFourier a θ‖ * (chiReal L β * |phi L β θ|)) ^ 2
        = (c0 * chiReal L β) ^ 2 * ‖∑ a ∈ A, mFourier a θ‖ ^ 2 * phi L β θ ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]; ring
      _ = _ := by rw [hcχ]; ring
  calc ∫⁻ θ : UnitAddTorus (Fin 6),
        ENNReal.ofReal (‖contactOperator L β (fourierMark θ) (A : Set Site)‖ ^ 2)
      = ENNReal.ofReal (c0 ^ 2) * ∫⁻ θ : UnitAddTorus (Fin 6),
          ‖∑' y, (coef L β A y : ℂ) • mFourier y θ‖ₑ ^ 2 := by
        simp_rw [hT]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (c0 ^ 2) * ∫⁻ θ : UnitAddTorus (Fin 6),
          (‖∑ a ∈ A, mFourier a θ‖ₑ * ENNReal.ofReal (chiReal L β * |phi L β θ|)) ^ 2 := by
        gcongr
    _ = ∫⁻ θ : UnitAddTorus (Fin 6), ENNReal.ofReal (c0 ^ 2) * (‖∑ a ∈ A, mFourier a θ‖ₑ *
          ENNReal.ofReal (chiReal L β * |phi L β θ|)) ^ 2 :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = _ := by
        simp_rw [hR]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem flowG_nonneg' {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 ≤ flowG L β :=
  flowG_nonneg (by rwa [ENNReal.ofReal_coe_nnreal])

/-- The contact operator on a Fourier mark is bounded by `1 / G`. -/
theorem norm_contactOperator_fourierMark_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (K : Set Site) :
    ‖contactOperator L β (fourierMark θ) K‖ ≤ (flowG L β)⁻¹ := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hG := flowG_nonneg' hβ
  by_cases hK : K.Finite
  · obtain ⟨A, rfl⟩ : ∃ A : Finset Site, (A : Set Site) = K := ⟨hK.toFinset, hK.coe_toFinset⟩
    rw [contactOperator_fourierMark_coe hL hβ θ A, norm_mul]
    have hint : ‖∫ ω, ∑' x, ((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ) *
        mFourier x θ ∂percolationMeasure L β‖ ≤ 1 * (A.card * chiReal L β) := by
      have := Auxiliary2966.norm_exterior_integral_le hL hβ A (fun x => mFourier x θ)
        (fun x => Auxiliary23.norm_mFourier_apply_le θ x) (fun r => r) (D := 1) zero_le_one
        (fun r hr => ⟨hr, by rw [one_mul]⟩)
      simpa only [Complex.real_smul] using this
    by_cases hA : A.card = 0
    · rw [hA]
      simp [inv_nonneg.2 hG]
    · have hAp : (0 : ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero hA
      calc ‖(((flowG L β * chiReal L β * A.card : ℝ) : ℂ))⁻¹‖ * ‖∫ ω, ∑' x,
            ((mergeRate L (A : Set Site) (clusterOff A ω x)).toReal : ℂ) * mFourier x θ
              ∂percolationMeasure L β‖
          ≤ ‖(((flowG L β * chiReal L β * A.card : ℝ) : ℂ))⁻¹‖ * (1 * (A.card * chiReal L β)) := by
            gcongr
        _ = (flowG L β)⁻¹ := by
            rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_inv, mul_inv]
            field_simp
  · have : contactOperator L β (fourierMark θ) K = 0 := by
      simp [contactOperator, finLift, hK]
    rw [this, norm_zero]
    exact inv_nonneg.2 hG

end Auxiliary214
end Z6
