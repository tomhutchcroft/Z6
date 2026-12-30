module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.FourierMarkNorm
import Z6.Bridge.Critical

/-! # Curvature identity -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ

private def mapBond (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) : Bond ≃ Bond where
  toFun b := ⟨b.1.map e, (Sym2.isDiag_map e.injective).not.mpr b.2⟩
  invFun b := ⟨b.1.map e.symm, (Sym2.isDiag_map e.symm.injective).not.mpr b.2⟩
  left_inv := by
    rintro ⟨b, hb⟩
    induction b using Sym2.ind with
    | _ x y => simp
  right_inv := by
    rintro ⟨b, hb⟩
    induction b using Sym2.ind with
    | _ x y => simp

private noncomputable def mapConfig (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) :
    (Bond → Bool) ≃ᵐ (Bond → Bool) :=
  MeasurableEquiv.piCongrLeft (fun _ => Bool) (mapBond e)

private theorem mapConfig_apply (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) (ω : Bond → Bool)
    (x y : Fin 6 → ℤ) (h : x ≠ y) :
    mapConfig e ω ⟨s(e x, e y), Sym2.mk_isDiag_iff.not.mpr (e.injective.ne h)⟩ =
      ω ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩ :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bool) (mapBond e) ω
    ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr h⟩

private theorem mem_cluster_mapConfig (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) (ω : Bond → Bool)
    (x y : Fin 6 → ℤ) : e y ∈ cluster (mapConfig e ω) (e x) ↔ y ∈ cluster ω x := by
  have hadj (u v : Fin 6 → ℤ) :
      (∃ h : e u ≠ e v, mapConfig e ω ⟨s(e u, e v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) ↔
      ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true := by
    constructor
    · rintro ⟨h, hω⟩
      have h' := fun huv => h (congrArg e huv)
      exact ⟨h', (mapConfig_apply e ω u v h').symm.trans hω⟩
    · rintro ⟨h, hω⟩
      exact ⟨e.injective.ne h, (mapConfig_apply e ω u v h).trans hω⟩
  simp only [cluster, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h' := Relation.ReflTransGen.lift
      (p := fun a b => ∃ h : a ≠ b, ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true)
      e.symm (fun u v huv => by
      apply (hadj (e.symm u) (e.symm v)).1
      simpa only [Equiv.apply_symm_apply] using huv) _ _ h
    simpa only [Function.onFun, Equiv.symm_apply_apply] using h'
  · exact Relation.ReflTransGen.lift e (fun u v => (hadj u v).2) _ _

/-- Relabelling the lattice preserves the two-point law if it fixes the origin and
preserves the interaction of each bond. -/
private theorem twoPoint_map (L : ℕ) (β : ℝ≥0) (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ))
    (h0 : e 0 = 0) (hJ : ∀ x y, interaction L (e y - e x) = interaction L (y - x))
    (x : Fin 6 → ℤ) : twoPoint L β (e x) = twoPoint L β x := by
  have law : MeasurePreserving (mapConfig e) (percolationMeasure L β)
      (percolationMeasure L β) := by
    refine ⟨(mapConfig e).measurable, ?_⟩
    unfold percolationMeasure
    apply Eq.trans _ (Measure.infinitePi_map_piCongrLeft _ (mapBond e))
    congr 1
    exact congrArg Measure.infinitePi (funext fun ⟨b, hb⟩ => by
      induction b using Sym2.ind with
      | _ u v => simp only [mapBond, Equiv.coe_fn_mk, Sym2.map_mk, Sym2.lift_mk, hJ])
  simp only [twoPoint]
  rw [← law.measure_preimage (measurableSet_mem_cluster (e x)).nullMeasurableSet]
  congr 1
  ext ω
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, h0] using mem_cluster_mapConfig e ω 0 x

private theorem interaction_map (L : ℕ) (e : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ))
    (h0 : e 0 = 0) (z : Fin 6 → ℤ)
    (hb : (∀ i, |e z i| ≤ (L : ℤ)) ↔ ∀ i, |z i| ≤ (L : ℤ)) :
    interaction L (e z) = interaction L z := by
  have hz : e z = e 0 ↔ z = 0 := e.injective.eq_iff
  rw [h0] at hz
  simp only [interaction, ne_eq, hz, hb]

private def swapCoords (i j : Fin 6) : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ) where
  toFun x k := x (Equiv.swap i j k)
  invFun x k := x (Equiv.swap i j k)
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp

private theorem twoPoint_swap (L : ℕ) (β : ℝ≥0) (i j : Fin 6) (x : Fin 6 → ℤ) :
    twoPoint L β (swapCoords i j x) = twoPoint L β x := by
  have h0 : swapCoords i j 0 = 0 := rfl
  refine twoPoint_map L β (swapCoords i j) h0 (fun u v => ?_) x
  change interaction L (swapCoords i j (v - u)) = interaction L (v - u)
  apply interaction_map L (swapCoords i j) h0 (v - u)
  exact ((Equiv.swap i j).surjective.forall (p := fun a => |(v - u) a| ≤ (L : ℤ))).symm

private theorem sigma_swap (L : ℕ) (β : ℝ≥0) (i j : Fin 6) (x : Site) :
    sigmaLaw L β (swapCoords i j x) = sigmaLaw L β x := by
  simp only [sigmaLaw, twoPoint_swap]

private theorem coord_sq_le (x : Site) (i : Fin 6) :
    (x i : ℝ) ^ 2 ≤ ‖latticeEuclid x‖ ^ 2 := by
  have h : |(x i : ℝ)| ≤ ‖latticeEuclid x‖ :=
    PiLp.norm_apply_le (latticeEuclid x) i
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem radial_sq (x : Site) :
    ‖latticeEuclid x‖ ^ 2 = ∑ i, (x i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [latticeEuclid, Real.norm_eq_abs]

private theorem axis_moment (q : Site → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hs : Summable fun x => ‖latticeEuclid x‖ ^ 2 * q x)
    (hswap : ∀ i j x, q (swapCoords i j x) = q x) :
    (∑' x, (x 0 : ℝ) ^ 2 * q x) = (∑' x, ‖latticeEuclid x‖ ^ 2 * q x) / 6 := by
  have hcoord (i : Fin 6) : Summable fun x => (x i : ℝ) ^ 2 * q x :=
    hs.of_nonneg_of_le (fun x => mul_nonneg (sq_nonneg _) (hq x))
      (fun x => mul_le_mul_of_nonneg_right (coord_sq_le x i) (hq x))
  have hdiag (i : Fin 6) :
      (∑' x, (x i : ℝ) ^ 2 * q x) = ∑' x, (x 0 : ℝ) ^ 2 * q x := by
    have h := (swapCoords i 0).tsum_eq (fun x => (x i : ℝ) ^ 2 * q x)
    simp only [hswap] at h
    simpa only [swapCoords, Equiv.coe_fn_mk, Equiv.swap_apply_left] using h.symm
  simp_rw [radial_sq, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun i _ => hcoord i)]
  simp_rw [hdiag]
  simp

private theorem axis_phase {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    (w : ℝ) (z : Site) :
    mFourier z (axisFrequency L β w) =
      Complex.exp ((w * ((z 0 : ℝ) / corrLength L β) : ℝ) * Complex.I) := by
  classical
  simp only [mFourier, ContinuousMap.coe_mk, axisFrequency]
  rw [Finset.prod_eq_single (0 : Fin 6)]
  · simp only [Pi.single_eq_same, fourier_coe_apply, Complex.ofReal_one, div_one,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    congr 1
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hξ' : (corrLength L β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
    field_simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem cosine_transform {ι : Type*} {L : ℕ} {β : ℝ≥0}
    (hξ : 0 < corrLength L β) (z : ι → Site) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : Summable q) (w : ℝ) :
    (∑' i, (q i : ℂ) • mFourier (z i) (axisFrequency L β w)).re =
      ∑' i, q i * Real.cos (w * ((z i 0 : ℝ) / corrLength L β)) := by
  have hn : Summable fun i => ‖(q i : ℂ) • mFourier (z i) (axisFrequency L β w)‖ := by
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq i)]
    exact mul_le_of_le_one_right (hq i) (Auxiliary23.norm_mFourier_apply_le _ _)
  rw [Complex.re_tsum hn.of_norm]
  refine tsum_congr fun i => ?_
  rw [axis_phase hξ, smul_eq_mul, Complex.mul_re, Complex.exp_re]
  simp

private theorem cosine_derivatives {ι : Type*} (q a : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : Summable q)
    (hm : Summable fun i => q i * a i ^ 2) :
    let f := fun w : ℝ => ∑' i, q i * Real.cos (w * a i)
    Differentiable ℝ f ∧ f 0 = ∑' i, q i ∧ deriv f 0 = 0 ∧
      HasDerivAt (deriv f) (-(∑' i, q i * a i ^ 2)) 0 := by
  let f (w : ℝ) := ∑' i, q i * Real.cos (w * a i)
  let g (w : ℝ) := ∑' i, -q i * a i * Real.sin (w * a i)
  have hb : Summable (fun i => q i * |a i|) := by
    apply (hs.add hm).of_nonneg_of_le (fun i => mul_nonneg (hq i) (abs_nonneg _))
    intro i
    have hi : |a i| ≤ 1 + a i ^ 2 := by
      nlinarith only [sq_nonneg (|a i| - 1), sq_abs (a i)]
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hi (hq i)
  have hd (w : ℝ) : HasDerivAt f (g w) w := by
    refine hasDerivAt_tsum (y₀ := (0 : ℝ)) hb
      (g := fun i w => q i * Real.cos (w * a i))
      (g' := fun i w => -q i * a i * Real.sin (w * a i)) ?_ ?_ ?_ w
    · intro i y
      convert ((Real.hasDerivAt_cos (y * a i)).comp y ((hasDerivAt_id y).mul_const (a i))).const_mul
        (q i) using 1
      all_goals simp [mul_assoc, mul_comm]
    · intro i y
      simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hq i)]
      exact mul_le_of_le_one_right (mul_nonneg (hq i) (abs_nonneg _)) (Real.abs_sin_le_one _)
    · simpa using hs
  have hdd : HasDerivAt g (∑' i, -(q i * a i ^ 2)) 0 := by
    have h := hasDerivAt_tsum (y₀ := (0 : ℝ)) hm
      (g := fun i w => -q i * a i * Real.sin (w * a i))
      (g' := fun i y => -(q i * a i ^ 2) * Real.cos (y * a i)) ?_ ?_ ?_ 0
    · simpa only [zero_mul, Real.cos_zero, mul_one, g] using h
    · intro i y
      convert ((Real.hasDerivAt_sin (y * a i)).comp y ((hasDerivAt_id y).mul_const (a i))).const_mul
        (-q i * a i) using 1
      all_goals simp [mul_assoc, mul_comm, mul_left_comm, pow_two]
    · intro i y
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (hq i) (sq_nonneg _))]
      exact mul_le_of_le_one_right (mul_nonneg (hq i) (sq_nonneg _)) (Real.abs_cos_le_one _)
    · simp
  have he : deriv f = g := funext fun w => (hd w).deriv
  change Differentiable ℝ f ∧ f 0 = _ ∧ deriv f 0 = _ ∧ _
  rw [he]
  exact ⟨fun w => (hd w).differentiableAt, by simp [f], by simp [g], by rwa [← tsum_neg]⟩

private theorem Fourier_derivatives {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    (q : Site → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : Summable q)
    (hm : Summable fun x => ‖latticeEuclid x‖ ^ 2 * q x)
    (hswap : ∀ i j x, q (swapCoords i j x) = q x) :
    let f := fun w : ℝ => (∑' x, (q x : ℂ) • mFourier x (axisFrequency L β w)).re
    Differentiable ℝ f ∧ f 0 = ∑' x, q x ∧ deriv f 0 = 0 ∧
      HasDerivAt (deriv f) (-(∑' x, ‖latticeEuclid x‖ ^ 2 * q x) /
        (6 * xiSqReal L β)) 0 := by
  let a (x : Site) := (x 0 : ℝ) / corrLength L β
  have hcoord : Summable fun x => (x 0 : ℝ) ^ 2 * q x :=
    hm.of_nonneg_of_le (fun x => mul_nonneg (sq_nonneg _) (hq x))
      (fun x => mul_le_mul_of_nonneg_right (coord_sq_le x 0) (hq x))
  have hscale (x : Site) : q x * a x ^ 2 = (x 0 : ℝ) ^ 2 * q x / corrLength L β ^ 2 := by
    dsimp [a]
    rw [div_pow, ← mul_div_assoc, mul_comm (q x)]
  have hd := cosine_derivatives q a hq hs (by simpa only [hscale] using hcoord.div_const _)
  dsimp only
  have he : (fun w : ℝ => (∑' x, (q x : ℂ) • mFourier x (axisFrequency L β w)).re) =
      fun w => ∑' x, q x * Real.cos (w * a x) := funext (cosine_transform hξ id q hq hs)
  rw [he]
  refine ⟨hd.1, (cosine_transform hξ id q hq hs 0).trans hd.2.1, hd.2.2.1, ?_⟩
  convert hd.2.2.2 using 1
  simp_rw [hscale, tsum_div_const, axis_moment q hq hm hswap, corrLength_sq]
  ring

private theorem profile_second (φ K ω : ℝ → ℝ)
    (hφ : Differentiable ℝ φ) (hK : Differentiable ℝ K) (hω : Differentiable ℝ ω)
    (hφ₀ : φ 0 = 1) (hω₀ : ω 0 = 1) (hφ₁ : deriv φ 0 = 0) (hω₁ : deriv ω 0 = 0)
    {φ₂ ω₂ : ℝ} (hφ₂ : HasDerivAt (deriv φ) φ₂ 0)
    (hK₂ : DifferentiableAt ℝ (deriv K) 0) (hω₂ : HasDerivAt (deriv ω) ω₂ 0) :
    iteratedDeriv 2 (fun w => φ w * K w - ω w ^ 2) 0 =
      φ₂ * K 0 + iteratedDeriv 2 K 0 - 2 * ω₂ := by
  have hfirst : deriv (fun w => φ w * K w - ω w ^ 2) =
      fun w => deriv φ w * K w + φ w * deriv K w -
        (deriv ω w * ω w + ω w * deriv ω w) := by
    funext w
    simp_rw [pow_two]
    exact ((((hφ w).hasDerivAt.mul (hK w).hasDerivAt).sub
      ((hω w).hasDerivAt.mul (hω w).hasDerivAt))).deriv
  simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ (n := 1), iteratedDeriv_one, hfirst]
  have hd := (((hφ₂.mul (hK 0).hasDerivAt).add ((hφ 0).hasDerivAt.mul hK₂.hasDerivAt)).sub
    ((hω₂.mul (hω 0).hasDerivAt).add ((hω 0).hasDerivAt.mul hω₂))).deriv
  change deriv (deriv φ * K + φ * deriv K - (deriv ω * ω + ω * deriv ω)) 0 = _
  rw [hd]
  rw [hφ₀, hω₀, hφ₁, hω₁]
  ring

private theorem tsum_attachMeasure (L : ℕ) (b : ℝ≥0) (A : Finset Site) :
    (∑' z, attachMeasure L b A z) = attachMoment L b A 1 := by
  unfold attachMeasure attachMoment
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, Auxiliary47.offMoment_one_eq_tsum_twoPointOff]

private theorem attachMeasure_ne_top {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (z : Site) :
    attachMeasure L b A z ≠ ⊤ :=
  ne_top_of_le_ne_top (by
    rw [tsum_attachMeasure]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (susceptibility_lt_top hb).ne) (Auxiliary49.attachMoment_one_le hL b A)) (le_tsum _ z)

private theorem clusterAverage_finLift_mono (L : ℕ) (β : ℝ≥0) {f g : Finset Site → ℝ≥0∞}
    (h : ∀ A, f A ≤ g A) :
    clusterAverage L β (finLift f) ≤ clusterAverage L β (finLift g) := by
  apply lintegral_mono
  intro ω
  apply ENNReal.div_le_div_right
  unfold finLift
  split_ifs with hf
  · exact h _
  · exact le_rfl

private theorem attach_second_ae {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hT : clusterAverage L β (finLift fun A => (A.card : ℝ≥0∞) *
      attachSecondMoment L β A) < ⊤) :
    ∀ᵐ ω ∂percolationMeasure L β, ∃ A : Finset Site, (A : Set Site) = cluster ω 0 ∧
      attachSecondMoment L β A ≠ ⊤ := by
  let f := finLift fun A => (A.card : ℝ≥0∞) * attachSecondMoment L β A
  have h := ae_lt_top' (aemeasurable_comp_cluster' hβ
    (fun C => f C / (C.encard : ℝ≥0∞))) hT.ne
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, h] with ω hf ht
  have hA : (hf 0).toFinset.Nonempty := ⟨0, (hf 0).mem_toFinset.mpr (mem_cluster_self ω 0)⟩
  refine ⟨(hf 0).toFinset, (hf 0).coe_toFinset, ?_⟩
  have hn : (↑(hf 0).toFinset.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hA
  change f (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞) < ⊤ at ht
  rw [← (hf 0).coe_toFinset] at ht
  simp only [f, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at ht
  rw [mul_comm, ENNReal.mul_div_cancel_right hn (ENNReal.natCast_ne_top _)] at ht
  exact ht.ne

private theorem attach_first_sq_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    (hT : attachSecondMoment L β A ≠ ⊤) :
    ‖attachFirstMoment L β A‖ ^ 2 ≤
      (attachMoment L β A 1).toReal * (attachSecondMoment L β A).toReal := by
  let s (z : Site) := (attachMeasure L β A z).toReal
  let x (z : Site) := latticeEuclid z - clusterCentre A
  have hS : (∑' z, attachMeasure L β A z) ≠ ⊤ := by
    rw [tsum_attachMeasure]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (susceptibility_lt_top hβ).ne) (Auxiliary49.attachMoment_one_le hL β A)
  have hs : Summable s := ENNReal.summable_toReal hS
  have hst : (∑' z, s z) = (attachMoment L β A 1).toReal := by
    dsimp only [s]
    rw [← ENNReal.tsum_toReal_eq (attachMeasure_ne_top hL hβ A), tsum_attachMeasure]
  have hts (z : Site) :
      (ENNReal.ofReal (‖x z‖ ^ 2) * attachMeasure L β A z).toReal = s z * ‖x z‖ ^ 2 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), mul_comm]
  have hl := ENNReal.summable_toReal hT
  change Summable (fun z => (ENNReal.ofReal (‖x z‖ ^ 2) * attachMeasure L β A z).toReal) at hl
  simp only [hts] at hl
  have hv : (∑' z, s z * ‖x z‖ ^ 2) = (attachSecondMoment L β A).toReal := by
    simp_rw [← hts]
    exact (ENNReal.tsum_toReal_eq fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (attachMeasure_ne_top hL hβ A _)).symm
  have hn (z : Site) : 0 ≤ s z := ENNReal.toReal_nonneg
  have hi : Summable fun z => s z * ‖x z‖ := by
    apply (hs.add hl).of_nonneg_of_le (fun z => mul_nonneg (hn z) (norm_nonneg _))
    intro z
    change s z * ‖x z‖ ≤ s z + s z * ‖x z‖ ^ 2
    simpa only [mul_add, mul_one] using
      mul_le_mul_of_nonneg_left (show ‖x z‖ ≤ 1 + ‖x z‖ ^ 2 by
        nlinarith only [sq_nonneg (‖x z‖ - 1)]) (hn z)
  have hk : (∑' z, s z * ‖x z‖)^2 ≤
      (∑' z, s z) * (∑' z, s z * ‖x z‖ ^ 2) := by
    have hs' : Tendsto (fun t : Finset Site => ∑ z ∈ t, s z) atTop (𝓝 (∑' z, s z)) := hs.hasSum
    have hl' : Tendsto (fun t : Finset Site => ∑ z ∈ t, s z * ‖x z‖ ^ 2) atTop
        (𝓝 (∑' z, s z * ‖x z‖ ^ 2)) := hl.hasSum
    apply le_of_tendsto_of_tendsto (hi.hasSum.pow 2) (hs'.mul hl')
    exact Eventually.of_forall fun t => Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t
      (f := s) (g := fun z => s z * ‖x z‖ ^ 2)
      (fun z _ => hn z) (fun z _ => mul_nonneg (hn z) (sq_nonneg _))
      (fun z _ => le_of_eq (by ring))
  rw [hst, hv] at hk
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hk
  have hn' (z : Site) : ‖s z • x z‖ = s z * ‖x z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hn z)]
  change ‖∑' z, s z • x z‖ ≤ _
  have hsn : Summable fun z => ‖s z • x z‖ := by simpa only [hn'] using hi
  exact (norm_tsum_le_tsum_norm hsn).trans_eq (tsum_congr hn')

private theorem square_differentiable {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hξ : 0 < corrLength L β)
    (hm : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    let K := fun w : ℝ => (volumeBiased L β fun C =>
      (‖contactOperator L β (fourierMark (axisFrequency L β w)) C‖₊ : ℝ≥0∞) ^ 2).toReal
    Differentiable ℝ K ∧ DifferentiableAt ℝ (deriv K) 0 := by
  let d (p : Finset Site × (Site × Site)) := p.2.1 - p.2.2
  let q (p : Finset Site × (Site × Site)) := (Auxiliary103.squareWeight L β p).toReal
  let a (p : Finset Site × (Site × Site)) := (d p 0 : ℝ) / corrLength L β
  have hbound (j : ℕ) :
      (∑' p, Auxiliary103.radial j (d p) * Auxiliary103.squareWeight L β p) < ⊤ :=
    (Auxiliary103.square_radial_le hL hβ hG hm j).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Auxiliary103.sigma_radial_lt_top hL hβ hG hm j))
  have hq : Summable q := ENNReal.summable_toReal (by simpa [Auxiliary103.radial] using (hbound 0).ne)
  have hm₂ := ENNReal.summable_toReal (hbound 2).ne
  simp only [Auxiliary103.radial, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hm₂
  have ha : Summable fun p => q p * a p ^ 2 := by
    apply (hm₂.div_const (corrLength L β ^ 2)).of_nonneg_of_le (fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    intro p
    dsimp only [a, q]
    rw [div_pow, ← mul_div_assoc, mul_comm ((Auxiliary103.squareWeight L β p).toReal)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (coord_sq_le (d p) 0) ENNReal.toReal_nonneg) (sq_nonneg _)
  have hd := cosine_derivatives q a (fun _ => ENNReal.toReal_nonneg) hq ha
  have he : (fun w : ℝ => (volumeBiased L β fun C =>
      (‖contactOperator L β (fourierMark (axisFrequency L β w)) C‖₊ : ℝ≥0∞) ^ 2).toReal) =
        fun w => ∑' p, q p * Real.cos (w * a p) := by
    funext w
    rw [Auxiliary103.square_series hL hβ hG hm, ← show (fun p : Finset Site × (Site × Site) =>
      (q p : ℂ) • mFourier (d p) (axisFrequency L β w)) =
        (fun p => q p • mFourier (d p) (axisFrequency L β w)) from
      funext fun p => (Complex.real_smul).symm]
    exact cosine_transform hξ d q (fun _ => ENNReal.toReal_nonneg) hq w
  dsimp only
  rw [he]
  exact ⟨hd.1, hd.2.2.2.differentiableAt⟩

private theorem clusterAverage_real {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Finset Site → ℝ≥0∞)
    (hf : clusterAverage L β (finLift f) < ⊤) :
    let g := fun ω => finLift (fun A => (f A).toReal) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal
    Integrable g (percolationMeasure L β) ∧
      (∫ ω, g ω ∂percolationMeasure L β) = (clusterAverage L β (finLift f)).toReal := by
  let F := fun C : Set Site => finLift f C / (C.encard : ℝ≥0∞)
  have hm := aemeasurable_comp_cluster' hβ F
  have he (ω : Bond → Bool) : (F (cluster ω 0)).toReal =
      finLift (fun A => (f A).toReal) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal := by
    simp only [F, ENNReal.toReal_div, finLift]
    split_ifs <;> simp
  simpa only [he, clusterAverage, F] using
    And.intro (integrable_toReal_of_lintegral_ne_top hm hf.ne)
      (integral_toReal hm (ae_lt_top' hm hf.ne))

private theorem centered_average {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let S := fun A => attachMoment L β A 1
    let T := attachSecondMoment L β
    let I := clusterInertia
    let c := flowG L β * chiReal L β
    let P := fun A => ‖attachFirstMoment L β A‖ ^ 2
    let B := fun A => ENNReal.ofReal (I A) * S A + (A.card : ℝ≥0∞) * T A
    let H := fun A => (A.card : ℝ≥0∞) * ENNReal.ofReal (I A)
    clusterAverage L β (finLift B) < ⊤ →
    clusterAverage L β (finLift H) < ⊤ →
    clusterAverageReal L β (finLift fun A =>
      ((S A).toReal - c * A.card) * ((T A).toReal - c * I A) - P A) =
      clusterAverageReal L β (finLift fun A => (S A).toReal * (T A).toReal - P A) -
        c * (clusterAverage L β (finLift B)).toReal +
        c ^ 2 * (clusterAverage L β (finLift H)).toReal := by
  intros S T I c P B H hB hH
  let Q := fun A => (S A).toReal * (T A).toReal - P A
  let μ := percolationMeasure L β
  let g (f : Finset Site → ℝ) (ω : Bond → Bool) :=
    finLift f (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal
  have hT : clusterAverage L β (finLift fun A => (A.card : ℝ≥0∞) * T A) < ⊤ :=
    (clusterAverage_finLift_mono L β (g := B) fun A =>
      le_add_left (b := ENNReal.ofReal (I A) * S A) le_rfl).trans_lt hB
  have hA := attach_second_ae hβ hT
  have hS (A : Finset Site) : S A ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (susceptibility_lt_top hβ).ne) (Auxiliary49.attachMoment_one_le hL β A)
  have hI (A : Finset Site) : 0 ≤ I A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdom : clusterAverage L β (finLift fun A => S A * T A) < ⊤ := by
    refine (clusterAverage_finLift_mono L β (g := fun A =>
        susceptibility L β * ((A.card : ℝ≥0∞) * T A)) fun A => ?_).trans_lt ?_
    · rw [← mul_assoc, mul_comm (susceptibility L β) (A.card : ℝ≥0∞)]
      exact mul_le_mul_left (Auxiliary49.attachMoment_one_le hL β A) _
    · have he (C : Set Site) : finLift (fun A => susceptibility L β * ((A.card : ℝ≥0∞) * T A)) C =
          susceptibility L β * finLift (fun A => (A.card : ℝ≥0∞) * T A) C := by
        simp only [finLift]
        split_ifs <;> simp
      unfold clusterAverage
      simp_rw [he, div_eq_mul_inv, mul_assoc]
      rw [lintegral_const_mul'' _ (aemeasurable_comp_cluster' hβ
        (fun C => finLift (fun A => (A.card : ℝ≥0∞) * T A) C * (C.encard : ℝ≥0∞)⁻¹))]
      exact ENNReal.mul_lt_top (susceptibility_lt_top hβ) hT
  have hQ : Integrable (g Q) μ := by
    refine (clusterAverage_real hβ _ hdom).1.mono'
      ((((Auxiliary52.meas_finLift Q).comp (Bridge.measurable_cluster 0)).aemeasurable.div
        (measurable_encard_cluster.ennreal_toReal.aemeasurable)).aestronglyMeasurable) ?_
    filter_upwards [hA] with ω hω
    obtain ⟨A, ha, hTA⟩ := hω
    simp only [g, ← ha, finLift_coe]
    rw [ENNReal.toReal_mul, Real.norm_of_nonneg
      (div_nonneg (sub_nonneg.mpr (attach_first_sq_le hL hβ A hTA)) ENNReal.toReal_nonneg)]
    exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) ENNReal.toReal_nonneg
  have hBi := clusterAverage_real hβ B hB
  have hHi := clusterAverage_real hβ H hH
  unfold clusterAverageReal
  change (∫ ω, g (fun A => ((S A).toReal - c * A.card) * ((T A).toReal - c * I A) - P A) ω ∂μ)
    = (∫ ω, g Q ω ∂μ) - c * (clusterAverage L β (finLift B)).toReal +
        c ^ 2 * (clusterAverage L β (finLift H)).toReal
  calc
    _ = ∫ ω, g Q ω - c * g (fun A => (B A).toReal) ω +
        c ^ 2 * g (fun A => (H A).toReal) ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [hA] with ω hω
      obtain ⟨A, ha, hTA⟩ := hω
      simp only [g, ← ha, finLift_coe, B, H, Q]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hS A))
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hTA)]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hI A), ENNReal.toReal_natCast]
      ring
    _ = _ := by
      have hb : Integrable (g (fun A => (B A).toReal)) μ := hBi.1
      have hh : Integrable (g (fun A => (H A).toReal)) μ := hHi.1
      change (∫ ω, ((g Q - fun x => c * g (fun A => (B A).toReal) x) +
        fun x => c ^ 2 * g (fun A => (H A).toReal) x) ω ∂μ) = _
      rw [integral_add' (hQ.sub (hb.const_mul c)) (hh.const_mul (c ^ 2)),
        integral_sub' hQ (hb.const_mul c), integral_const_mul, integral_const_mul]
      exact congrArg₂ (fun b h : ℝ => (∫ ω, g Q ω ∂μ) - c * b + c ^ 2 * h) hBi.2 hHi.2

/-- **Curvature identity.** With `Γ_S = 4⟨(S₁ - G χ a)(T_A - G χ I_A) - |p_A|²⟩`, `-6 F''(0) = η₁ +
Γ_S/(2 G² χ³ ξ²)`, where `F = markProfileF`. Stated for `L ≥ 1` and `0 < β < β_c`, where `G, χ, ξ >
0`. -/
theorem curvature_identity_of_inputs
    (h_attachment_square_curvature : ∀ (L : ℕ) (_hL : 1 ≤ L)
      (β : ℝ≥0) (_hβ0 : 0 < β) (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
        -6 * iteratedDeriv 2
            (fun w : ℝ => (volumeBiased L β fun K =>
                (‖contactOperator L β (fourierMark (axisFrequency L β w)) K‖₊ : ℝ≥0∞) ^ 2).toReal) 0 =
          2 * clusterAverageReal L β (finLift fun A =>
              (attachMoment L β A 1).toReal * (attachSecondMoment L β A).toReal -
                ‖attachFirstMoment L β A‖ ^ 2) /
            (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β))
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
        (∀ k : ℕ, 1 ≤ k →
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                mergeRate L A B *
                  (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                    ((A.encard : ℝ≥0∞) ^ (k + 1) +
                      ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
          HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
            ((rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                mergeRate L A B *
                  (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                    ((A.encard : ℝ≥0∞) ^ (k + 1) +
                      ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
            (Set.Ici 0) β) ∧
        volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
        (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  f A) =
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
              volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
        (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  f B) =
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
              volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        vRate L β = 3 * vbCov L β (attachRate L β 1)
          (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_spatial_moment_flow : ∀ (L : ℕ) (_hL : 1 ≤ L)
      (β : ℝ≥0) (_hβ0 : 0 < β) (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
        Summable (fun z => ‖latticeEuclid z‖ ^ p * normalizedTwoPoint L β z) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ p * sigmaLaw L β z) ∧
        DifferentiableAt ℝ (fun b : ℝ => twoPointMoment L b.toNNReal p) β ∧
        timeDeriv L (fun b : ℝ => twoPointMoment L b.toNNReal p) β + twoPointMoment L β p =
          sigmaMoment L β p ∧
        twoPointMoment L β 2 = xiSqReal L β ∧
        sigmaMoment L β 2 = (2 + uRate L β) * xiSqReal L β ∧
        (spatialSecondMoment L β).toReal = chiReal L β * twoPointMoment L β 2)
    (h_mark_profile_attachment_representation : ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        phi L β θ * (markVariance L β θ).toReal =
          phi L β θ * (volumeBiased L β fun K =>
                (‖contactOperator L β (fourierMark (θ)) K‖₊ : ℝ≥0∞) ^ 2).toReal -
            ((∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ))).re ^ 2)
    (h_spatial_mass_first_derivative : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
        spatialSecondMoment L β =
          2 * clusterAverage L β (finLift fun A =>
            (A.card : ℝ≥0∞) * ENNReal.ofReal (clusterInertia A)) ∧
        clusterAverage L β (finLift fun A => ENNReal.ofReal (clusterInertia A) * attachMoment L β A 1 +
          (A.card : ℝ≥0∞) * attachSecondMoment L β A) < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (spatialSecondMoment L b.toNNReal).toReal)
          (clusterAverage L β (finLift fun A =>
            ENNReal.ofReal (clusterInertia A) * attachMoment L β A 1 +
              (A.card : ℝ≥0∞) * attachSecondMoment L β A)).toReal
          (Set.Ici 0) β)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    -6 * iteratedDeriv 2 (markProfileF L β) 0 =
      (eta1 L β).toReal +
        4 * clusterAverageReal L β (finLift fun A =>
            ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                ((attachSecondMoment L β A).toReal -
                  flowG L β * chiReal L β * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2) /
          (2 * flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β) := by
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hβpos : 0 < (β : ℝ) := NNReal.coe_pos.mpr hβ0
  have hχ := chiReal_pos hβr
  have hmean := (h_moment_generator L hL β hβ).2.1
  have hG := Auxiliary49.flowG_pos_of_mean_one hβ hmean
  have hξ := Auxiliary92.corrLength_pos hL hβpos hβ
  have hξ₂ : 0 < xiSqReal L β := by rw [← corrLength_sq]; exact pow_pos hξ 2
  let φ (w : ℝ) := phi L β (axisFrequency L β w)
  let ω (w : ℝ) := (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (axisFrequency L β w)).re
  let K (w : ℝ) := (volumeBiased L β fun C =>
    (‖contactOperator L β (fourierMark (axisFrequency L β w)) C‖₊ : ℝ≥0∞) ^ 2).toReal
  have hrep : markProfileF L β = fun w => φ w * K w - ω w ^ 2 :=
    funext fun w => h_mark_profile_attachment_representation L β hβ (axisFrequency L β w)
  have hF₂ := h_spatial_moment_flow L hL β hβ0 hβ 2
  have hphi := Fourier_derivatives hξ (normalizedTwoPoint L β) (normalizedTwoPoint_nonneg L β)
    (summable_normalizedTwoPoint hβ) hF₂.1 (fun i j z => by simp only [normalizedTwoPoint, twoPoint_swap])
  have hphi₀ : φ 0 = 1 := hphi.2.1.trans (tsum_normalizedTwoPoint hβ)
  have hphi₂ : HasDerivAt (deriv φ) (-1 / 6) 0 := by
    have he : -(∑' z, ‖latticeEuclid z‖ ^ 2 * normalizedTwoPoint L β z) /
        (6 * xiSqReal L β) = -1 / 6 := by
      change -twoPointMoment L β 2 / (6 * xiSqReal L β) = _
      rw [hF₂.2.2.2.2.1]
      field_simp
    exact he ▸ hphi.2.2.2
  have hσn := Auxiliary103.sigma_nonneg hL hβ hG hmean
  have hσs : Summable (sigmaLaw L β) := by simpa using (h_spatial_moment_flow L hL β hβ0 hβ 0).2.1
  have hωmass : (∑' z, sigmaLaw L β z) = 1 :=
    (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hσn) zero_le_one).mp (by
      rw [ENNReal.ofReal_tsum_of_nonneg hσn hσs, Auxiliary103.sigma_mass hL hβ hG hmean, ENNReal.ofReal_one])
  have hω := Fourier_derivatives hξ (sigmaLaw L β) hσn hσs hF₂.2.1 (sigma_swap L β)
  have hω₀ : ω 0 = 1 := hω.2.1.trans hωmass
  have hω₂ : HasDerivAt (deriv ω) (-(2 + uRate L β) / 6) 0 := by
    have he : -(∑' z, ‖latticeEuclid z‖ ^ 2 * sigmaLaw L β z) /
        (6 * xiSqReal L β) = -(2 + uRate L β) / 6 := by
      change -sigmaMoment L β 2 / (6 * xiSqReal L β) = _
      rw [hF₂.2.2.2.2.2.1]
      field_simp
    exact he ▸ hω.2.2.2
  have hnorm := fun (l : ℕ) (hl : 1 ≤ l) (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity l) =>
    attachment_normalization_of_inputs.{0} (fun _ _ _ J hJ f _ h => merger_generator_deriv J hJ f h)
      (fun l b A x _ hE => cluster_conditioning_indep l b A x hE) hl hb
  have hvar := (mark_residual_and_kernel_identities_of_inputs hnorm
    (fun _ _ hb θ => fourier_mark_norm hb θ) hL hβ (0 : UnitAddTorus (Fin 6))).2.2.1
  have hK₀ : K 0 = 1 + (eta1 L β).toReal := by
    have ha : axisFrequency L β 0 = 0 := by ext i; simp [axisFrequency]
    have h := congrFun hrep 0
    rw [hphi₀, hω₀] at h
    simp only [markProfileF, ha, hvar] at h
    have hv : phi L β 0 = 1 := by simpa only [φ, ha] using hphi₀
    rw [hv] at h
    linarith
  have hK := square_differentiable hL hβ hG hξ hmean
  have hdiff := profile_second φ K ω hphi.1 hK.1 hω.1 hphi₀ hω₀
    hphi.2.2.1 hω.2.2.1 hphi₂ hK.2 hω₂
  let B := fun A : Finset Site => ENNReal.ofReal (clusterInertia A) * attachMoment L β A 1 +
    (A.card : ℝ≥0∞) * attachSecondMoment L β A
  let H := fun A : Finset Site => (A.card : ℝ≥0∞) * ENNReal.ofReal (clusterInertia A)
  obtain ⟨hsH, hsB, hsD⟩ := h_spatial_mass_first_derivative L hL β hβ
  change spatialSecondMoment L β = 2 * clusterAverage L β (finLift H) at hsH
  change clusterAverage L β (finLift B) < ⊤ at hsB
  have hHfin : clusterAverage L β (finLift H) < ⊤ := by
    have hf := spatialSecondMoment_lt_top hβ
    rw [hsH] at hf
    exact (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_lt hf
  have hH : (clusterAverage L β (finLift H)).toReal = chiReal L β * xiSqReal L β / 2 := by
    have hh := congrArg ENNReal.toReal hsH
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, hF₂.2.2.2.2.2.2, hF₂.2.2.2.2.1] at hh
    linarith
  let M := fun b : ℝ => twoPointMoment L b.toNNReal 2
  have hM : HasDerivWithinAt M
      (flowG L β * chiReal L β * ((2 + uRate L β) * xiSqReal L β - xiSqReal L β)) (Ici 0) β := by
    have hd := hF₂.2.2.1.hasDerivAt.hasDerivWithinAt (s := Ici 0)
    have ht := hF₂.2.2.2.1
    rw [timeDeriv_eq (L := L) _ β.coe_nonneg hβr, hF₂.2.2.2.2.1, hF₂.2.2.2.2.2.1] at ht
    have he := (div_eq_iff (mul_pos hG hχ).ne').mp (eq_sub_of_add_eq ht)
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hβpos), he] at hd
    simpa only [mul_comm] using hd
  have hchiD := (hnorm L hL β hβ).2.1
  have hdχ : HasDerivWithinAt (chiReal L) (flowG L β * chiReal L β ^ 2) (Ici 0) β := by
    rw [flowG, hchiD.derivWithin (uniqueDiffOn_Ici 0 β β.coe_nonneg),
      div_mul_cancel₀ _ (pow_ne_zero _ hχ.ne')]
    exact hchiD
  have hevent : (fun b : ℝ => (spatialSecondMoment L b.toNNReal).toReal) =ᶠ[𝓝[Ici 0] (β : ℝ)]
      (fun b => chiReal L b * M b) := by
    have hsub : {b : ℝ | (b.toNNReal : ℝ≥0∞) < criticalIntensity L} ∈ 𝓝 (β : ℝ) :=
      (isOpen_lt (ENNReal.continuous_coe.comp continuous_real_toNNReal)
        continuous_const).mem_nhds (by simpa using hβ)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hsub, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hβpos)]
      with b hb hbp
    have hbp' : 0 < b.toNNReal := Real.toNNReal_pos.mpr hbp
    have hh := (h_spatial_moment_flow L hL b.toNNReal hbp' hb 2).2.2.2.2.2.2
    simpa only [M, Real.coe_toNNReal b hbp.le] using hh
  have hdS := (hdχ.mul hM).congr_of_eventuallyEq_of_mem hevent β.coe_nonneg
  have hB : (clusterAverage L β (finLift B)).toReal =
      flowG L β * chiReal L β ^ 2 * (2 + uRate L β) * xiSqReal L β := by
    have hu := uniqueDiffOn_Ici 0 (β : ℝ) β.coe_nonneg
    have hh := (hsD.derivWithin hu).symm.trans (hdS.derivWithin hu)
    change (clusterAverage L β (finLift B)).toReal =
      flowG L β * chiReal L β ^ 2 * M β + chiReal L β *
        (flowG L β * chiReal L β * ((2 + uRate L β) * xiSqReal L β - xiSqReal L β)) at hh
    rw [show M β = xiSqReal L β by simpa only [M, Real.toNNReal_coe] using hF₂.2.2.2.2.1] at hh
    rw [hh]
    ring
  have hcenter := centered_average hL hβ hsB hHfin
  have hsquare := h_attachment_square_curvature L hL β hβ0 hβ
  change -6 * iteratedDeriv 2 K 0 = _ at hsquare
  rw [hrep, hdiff, hcenter, hB, hH]
  rw [show -6 * (-1 / 6 * K 0 + iteratedDeriv 2 K 0 -
        2 * (-(2 + uRate L β) / 6)) =
      K 0 + (-6 * iteratedDeriv 2 K 0) - 2 * (2 + uRate L β) by ring, hsquare, hK₀]
  field_simp [hG.ne', hχ.ne', hξ₂.ne']
  ring

end Z6
