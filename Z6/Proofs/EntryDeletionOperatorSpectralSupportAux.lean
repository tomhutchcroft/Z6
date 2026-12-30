module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Evolution.MarkedAttachmentMeansAux

/-! entry:deletion-spectrum -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary504

open UniformSpace

/-- Symmetry and a bound at the origin suffice, even for a map on representatives
that need not be linear before taking the quotient by null vectors. -/
private theorem extendSymmetric {E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E → E) (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖T x‖ ≤ C * ‖x‖) :
    ∃ D : Completion E →L[ℂ] Completion E, IsSelfAdjoint D ∧ ∀ x : E, D x = T x := by
  have hl : LipschitzWith ⟨C, hC⟩ T := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    change ‖T x - T y‖ ≤ C * ‖x - y‖
    by_cases h : ‖T x - T y‖ = 0
    · rw [h]; positivity
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
    calc
      _ = ‖inner ℂ (T x - T y) (T x - T y)‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq]
      _ = ‖inner ℂ (x - y) (T (T x - T y))‖ := by rw [inner_sub_left, hs, hs, ← inner_sub_left]
      _ ≤ ‖x - y‖ * ‖T (T x - T y)‖ := norm_inner_le_norm _ _
      _ ≤ ‖x - y‖ * (C * ‖T x - T y‖) := by gcongr; apply hb
      _ = _ := by ring
  let D := Completion.map T
  have hc : Continuous D := Completion.continuous_map
  have he (x : E) : D x = (T x : Completion E) := Completion.map_coe hl.uniformContinuous x
  have hd (x y : Completion E) : inner ℂ (D x) y = inner ℂ x (D y) := by
    refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a b
    rw [he, he, Completion.inner_coe, Completion.inner_coe, hs]
  let A : Completion E →L[ℂ] Completion E :=
    { toFun := D
      map_add' := by
        intro x y
        apply ext_inner_right ℂ
        intro z
        rw [hd, inner_add_left, inner_add_left, hd, hd]
      map_smul' := by
        intro c x
        apply ext_inner_right ℂ
        intro z
        rw [hd, inner_smul_left, inner_smul_left, hd, RingHom.id_apply]
      cont := hc }
  exact ⟨A, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hd, he⟩

universe u v

open scoped ComplexOrder in
private noncomputable abbrev liftRC : RCLike (ULift.{u} ℂ) where
  toNormedField := { dist_eq := fun x y => dist_eq_norm_neg_add x.down y.down
                     norm_mul := fun x y => norm_mul x.down y.down }
  lt_norm_lt := fun _ _ h₀ h => by
    obtain ⟨z, hz⟩ := NormedField.exists_lt_norm_lt ℂ h₀ h
    exact ⟨ULift.up z, hz⟩
  toNormedAlgebra := inferInstance
  toCompleteSpace := inferInstance
  star := fun z => ULift.up (conj z.down)
  star_involutive z := congrArg ULift.up (star_star z.down)
  star_mul z w := congrArg ULift.up (star_mul z.down w.down)
  star_add z w := congrArg ULift.up (star_add z.down w.down)
  re := Complex.reAddGroupHom.comp (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).toRingHom.toAddMonoidHom
  im := Complex.imAddGroupHom.comp (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).toRingHom.toAddMonoidHom
  I := ULift.up Complex.I
  I_re_ax := Complex.I_re
  I_mul_I_ax := Or.inr (congrArg ULift.up Complex.I_mul_I)
  re_add_im_ax z := congrArg ULift.up (Complex.re_add_im z.down)
  ofReal_re_ax := Complex.ofReal_re
  ofReal_im_ax := Complex.ofReal_im
  mul_re_ax z w := Complex.mul_re z.down w.down
  mul_im_ax z w := Complex.mul_im z.down w.down
  conj_re_ax z := Complex.conj_re z.down
  conj_im_ax z := Complex.conj_im z.down
  conj_I_ax := congrArg ULift.up Complex.conj_I
  norm_sq_eq_def_ax z := RCLike.norm_sq_eq_def (z := z.down)
  mul_im_I_ax z := by change z.down.im * Complex.I.im = z.down.im; simp
  le_iff_re_im := Complex.le_def
  toDecidableEq := Classical.decEq _

private noncomputable abbrev liftIP (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    letI := liftRC.{u}
    InnerProductSpace (ULift.{u} ℂ) (ULift.{v} E) :=
  letI := liftRC.{u}
  { toModule := inferInstance
    norm_smul_le := fun z x => (norm_smul_le z.down x.down)
    inner := fun x y => ULift.up (inner ℂ x.down y.down)
    norm_sq_eq_re_inner := fun x => norm_sq_eq_re_inner (𝕜 := ℂ) x.down
    conj_inner_symm := fun x y => congrArg ULift.up (inner_conj_symm (𝕜 := ℂ) x.down y.down)
    add_left := fun x y z => congrArg ULift.up (inner_add_left (𝕜 := ℂ) x.down y.down z.down)
    smul_left := fun x y r => congrArg ULift.up (inner_smul_left x.down y.down r.down) }

/-- The two universes of the spectral input are arbitrary. Lift the scalars and
the completed space separately, then read the real moments back in ℂ. -/
private theorem complexSupport
    (h_spectral_measure_support : ∀ (𝕜 : Type u) (E : Type v) (_ : RCLike 𝕜) (_ : NormedAddCommGroup E)
      (_ : InnerProductSpace 𝕜 E) (_ : CompleteSpace E) (D : E →L[𝕜] E) (_hD : IsSelfAdjoint D) (F : E),
      ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
        (∀ m : ℕ, inner 𝕜 F ((D ^ m) F) = ∫ x, ((x ^ m : ℝ) : 𝕜) ∂μ) ∧
        ∀ c r : ℝ, 0 ≤ r → (∀ m : ℕ, ‖(D ^ m) F‖ ≤ c * r ^ m) →
          μ (Set.Icc (-r) r)ᶜ = 0)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : E →L[ℂ] E) (hD : IsSelfAdjoint D) (F : E) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      (∀ m : ℕ, inner ℂ F ((D ^ m) F) = ∫ x, ((x ^ m : ℝ) : ℂ) ∂μ) ∧
      ∀ c r : ℝ, 0 ≤ r → (∀ m : ℕ, ‖(D ^ m) F‖ ≤ c * r ^ m) →
        μ (Set.Icc (-r) r)ᶜ = 0 := by
  let := liftRC.{u}
  let := liftIP.{u,v} E
  let A : ULift.{v} E →L[ULift.{u} ℂ] ULift.{v} E :=
    { toFun := fun x => ULift.up (D x.down)
      map_add' := fun x y => congrArg ULift.up (map_add D x.down y.down)
      map_smul' := fun c x => congrArg ULift.up (map_smul D c.down x.down)
      cont := continuous_uliftUp.comp (D.continuous.comp continuous_uliftDown) }
  have hA : IsSelfAdjoint A := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    exact fun x y => congrArg ULift.up (hD.isSymmetric x.down y.down)
  have he (n : ℕ) : (A ^ n) (ULift.up F) = ULift.up ((D ^ n) F) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      rfl
  obtain ⟨μ, hμ, hm, ht⟩ :=
    h_spectral_measure_support _ _ _ _ _ _ A hA (ULift.up F)
  refine ⟨μ, hμ, fun m => ?_, fun c r hr hg => ht c r hr fun m => ?_⟩
  · specialize hm m
    rw [he, integral_ofReal] at hm
    rw [integral_complex_ofReal]
    exact congrArg ULift.down hm
  · rw [he, ULift.norm_up]
    exact hg m

private theorem spectralOfGrowth
    (h_spectral_measure_support : ∀ (𝕜 E : Type*) (_ : RCLike 𝕜) (_ : NormedAddCommGroup E)
      (_ : InnerProductSpace 𝕜 E) (_ : CompleteSpace E) (D : E →L[𝕜] E) (_hD : IsSelfAdjoint D) (F : E),
      ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
        (∀ m : ℕ, inner 𝕜 F ((D ^ m) F) = ∫ x, ((x ^ m : ℝ) : 𝕜) ∂μ) ∧
        ∀ c r : ℝ, 0 ≤ r → (∀ m : ℕ, ‖(D ^ m) F‖ ≤ c * r ^ m) →
          μ (Set.Icc (-r) r)ᶜ = 0)
    {E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] (T : E → E)
    (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    (v : E) (a r : ℝ) (hr : 0 ≤ r) (hg : ∀ n : ℕ, ‖T^[n] v‖ ≤ a * r ^ n) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc (-r) r)ᶜ = 0 ∧
      ∀ m : ℕ, Integrable (fun x : ℝ => ((x ^ m : ℝ) : ℂ)) μ ∧
        inner ℂ v (T^[m] v) = ∫ x, ((x ^ m : ℝ) : ℂ) ∂μ := by
  obtain ⟨D, hD, he⟩ := extendSymmetric T hs C hC hb
  have hpow (n : ℕ) : (D ^ n) v = (T^[n] v : Completion E) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, he, Function.iterate_succ_apply']
  obtain ⟨μ, hμ, hm, ht⟩ :=
    complexSupport h_spectral_measure_support D hD v
  have ht' := ht a r hr (fun n => by rw [hpow, Completion.norm_coe]; exact hg n)
  refine ⟨μ, hμ, ht', fun m => ⟨?_, ?_⟩⟩
  · let := hμ
    rw [← Measure.restrict_eq_self_of_ae_mem (s := Set.Icc (-r) r) (μ := μ) ht']
    exact Continuous.integrableOn_Icc (by fun_prop)
  · rw [← hm, hpow, Completion.inner_coe]

abbrev Site := Fin 6 → ℤ
abbrev Fn := Set Site → ℂ
abbrev Ker := Site → ℝ≥0∞

private theorem conv (f g : Ker) (x : Site) :
    (f ⋆ᵣ₊ g) x = ∑' y, f y * g (-y + x) := by
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : Site ≃ DiscreteConvolution.addFiber x :=
    { toFun := fun y => ⟨(y, -y + x), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab => ab.1.1
      left_inv := fun y => rfl
      right_inv := fun ab => by
        obtain ⟨⟨a, b⟩, hab⟩ := ab
        have h : a + b = x := DiscreteConvolution.mem_addFiber.1 hab
        subst h
        simp }
  exact (e.tsum_eq fun ab => f ab.1.1 * g ab.1.2).symm

private theorem assoc (f g h : Ker) : (f ⋆ᵣ₊ g) ⋆ᵣ₊ h = f ⋆ᵣ₊ (g ⋆ᵣ₊ h) := by
  funext x
  simp only [conv]
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← (Equiv.addLeft y).tsum_eq]
  refine tsum_congr fun w => ?_
  simp only [Equiv.coe_addLeft, neg_add_cancel_left, neg_add_rev, add_assoc, mul_assoc]

private theorem conv_even {f g : Ker} (hf : ∀ z, f (-z) = f z) (hg : ∀ z, g (-z) = g z)
    (z : Site) : (f ⋆ᵣ₊ g) (-z) = (f ⋆ᵣ₊ g) z := by
  rw [conv, conv, ← (Equiv.neg Site).tsum_eq]
  refine tsum_congr fun y => ?_
  rw [Equiv.neg_apply, hf, neg_neg, show y + -z = -(-y + z) by abel, hg]

private theorem mass {f g : Ker} (hf : ∑' x, f x < ⊤) (hg : ∑' x, g x < ⊤) :
    ∑' x, (f ⋆ᵣ₊ g) x < ⊤ := by
  simp_rw [conv]
  rw [tsum_comm]
  apply lt_of_eq_of_lt _ (ENNReal.mul_lt_top hf hg)
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left]
  exact congrArg (f y * ·) ((Equiv.addLeft (-y)).tsum_eq g)

theorem sup_finite {f : Ker} (hf : ∑' x, f x < ⊤) : (⨆ x, f x) < ⊤ :=
  lt_of_le_of_lt (iSup_le fun x => le_tsum f x) hf

theorem test_finite {τ b : Ker} (hτ : ∑' x, τ x < ⊤) (hb : ∀ z, b z ≤ 1) :
    (⨆ x, (b ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) x) < ⊤ := by
  rw [DiscreteConvolution.addRingConvolution_comm b]
  refine lt_of_le_of_lt (iSup_le fun x => ?_) (mass hτ hτ)
  rw [conv]
  exact tsum_le_tsum fun y => (mul_le_mul_right (hb _) _).trans (mul_one _).le

theorem finite_radius {J τ : Ker} {s : ℝ≥0∞}
    (hJ : ∑' x, J x < ⊤) (hτ : ∑' x, τ x < ⊤) (hs : s ≠ 0) :
    let τ2 := τ ⋆ᵣ₊ τ
    (⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z) +
      2 * ((⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / s) < ⊤ := by
  have h := mass hτ hτ
  exact ENNReal.add_lt_top.mpr ⟨sup_finite (mass hJ (mass hτ h)),
    ENNReal.mul_lt_top (by simp) (ENNReal.div_lt_top (sup_finite (mass hJ (mass h h))).ne hs)⟩

private theorem conv_scale (f g : Ker) (c : ℝ≥0∞) (x : Site) :
    (f ⋆ᵣ₊ fun w => g w * c) x = (f ⋆ᵣ₊ g) x * c := by
  simp only [conv, ← ENNReal.tsum_mul_right, mul_assoc]

private theorem conv_linear (f g h : Ker) (c d : ℝ≥0∞) (x : Site) :
    (f ⋆ᵣ₊ fun w => c * g w + d * h w) x = c * (f ⋆ᵣ₊ g) x + d * (f ⋆ᵣ₊ h) x := by
  simp only [conv, mul_add, ← ENNReal.tsum_mul_left, ← tsum_add]
  exact tsum_congr fun y => by ring

noncomputable def stepKernel (J τ t : Ker) (s : ℝ≥0∞) : Ker :=
  J ⋆ᵣ₊ (fun z => s * t 0 * τ z + 2 * (τ ⋆ᵣ₊ (fun w => τ w * t w)) z)

theorem step_even {J τ b : Ker} (s : ℝ≥0∞) (hJ : ∀ z, J (-z) = J z)
    (hτ : ∀ z, τ (-z) = τ z) (hb : ∀ z, b (-z) = b z) :
    ∀ z, stepKernel J τ (b ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) s (-z) = stepKernel J τ (b ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) s z := by
  have ht := conv_even hb (conv_even hτ hτ)
  have hw := conv_even hτ (g := fun w => τ w * (b ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) w)
    (fun z => by rw [ht, hτ])
  exact conv_even hJ fun z => by rw [hw, hτ]

theorem step_bound (J τ t : Ker) {s : ℝ≥0∞} (hs : s ≠ 0) (hs' : s ≠ ⊤) :
    let τ2 := τ ⋆ᵣ₊ τ
    let K := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
    let H := ⨆ z, K z
    let U := (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / s
    let t' := stepKernel J τ t s ⋆ᵣ₊ τ2
    (∀ z, t' z / s = K z * t 0 + 2 * (K ⋆ᵣ₊ (fun w => τ w / s * t w)) z) ∧
      (⨆ z, t' z) ≤ s * (H + 2 * U) * (⨆ z, t z) := by
  intro τ2 K H U t'
  let w := fun x => τ x * t x
  have hK : (J ⋆ᵣ₊ τ2) ⋆ᵣ₊ τ = K := by
    rw [assoc, DiscreteConvolution.addRingConvolution_comm τ2 τ]
  have he (z : Site) : t' z = s * t 0 * K z + 2 * (K ⋆ᵣ₊ w) z := by
    change ((J ⋆ᵣ₊ (fun x => s * t 0 * τ x + 2 * (τ ⋆ᵣ₊ w) x)) ⋆ᵣ₊ τ2) z = _
    rw [assoc, DiscreteConvolution.addRingConvolution_comm _ τ2, ← assoc,
      conv_linear, ← assoc _ τ w, hK]
  constructor
  · intro z
    have hw : (fun x => τ x / s * t x) = fun x => w x * s⁻¹ := by
      funext x
      rw [div_eq_mul_inv]
      dsimp [w]
      ring
    rw [he, hw, conv_scale, div_eq_mul_inv, add_mul]
    have h : s * t 0 * K z * s⁻¹ = K z * t 0 := by
      calc _ = K z * t 0 * (s * s⁻¹) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel hs hs', mul_one]
    rw [h, mul_assoc 2]
  · let M := ⨆ z, t z
    refine iSup_le fun z => ?_
    have hw : (K ⋆ᵣ₊ w) z ≤ s * U * M := by
      have h4 : K ⋆ᵣ₊ τ = J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2) := by
        rw [← hK, assoc, assoc]
      calc
        _ ≤ (K ⋆ᵣ₊ fun x => τ x * M) z := by
          rw [conv, conv]
          exact tsum_le_tsum fun y => mul_le_mul_right (mul_le_mul_right (le_iSup t _) _) _
        _ = (K ⋆ᵣ₊ τ) z * M := conv_scale _ _ _ _
        _ ≤ s * U * M := by
          unfold U
          rw [h4, ENNReal.mul_div_cancel hs hs']
          exact mul_le_mul_left (le_iSup _ z) _
    rw [he]
    calc
      _ ≤ s * M * H + 2 * (s * U * M) := by
        have h₁ : t 0 ≤ M := le_iSup t 0
        have h₂ : K z ≤ H := le_iSup K z
        gcongr
      _ = _ := by change _ = s * (H + 2 * U) * M; ring

def Dominated (f : Fn) (b : Ker) : Prop :=
  ∀ B C : Finset Site, B ⊆ C →
    ‖(((C : Set Site).encard : ℝ≥0∞).toReal : ℂ) * f C -
      (((B : Set Site).encard : ℝ≥0∞).toReal : ℂ) * f B‖ₑ ≤
      ∑ p ∈ (C ×ˢ C) \ (B ×ˢ B), b (p.2 - p.1)

theorem of_pair_sum {f : Fn} {b : Ker} (p : Site × Site → ℂ)
    (h : ∀ A : Finset Site, (A.card : ℂ) * f A = ∑ q ∈ A ×ˢ A, p q)
    (hp : ∀ q, ‖p q‖ₑ ≤ b (q.2 - q.1)) : Dominated f b := by
  intro B C hBC
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    Complex.ofReal_natCast, h, ← Finset.sum_sdiff_eq_sub (Finset.product_subset_product hBC hBC)]
  exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => hp q)

theorem volume_dominated : Dominated
    (fun A => ((A.encard : ℝ≥0∞).toReal : ℂ)) (fun _ => 1) := by
  apply of_pair_sum (fun _ => 1)
  · intro A
    simp [Finset.card_product]
  · simp

theorem mark_dominated {θ : UnitAddTorus (Fin 6)} {f : Fn}
    (hf : ∀ A : Finset Site, (A.card : ℂ) * f A = ∑ x ∈ A, mFourier x θ) :
    Dominated f (fun z => if z = 0 then 1 else 0) := by
  apply of_pair_sum (fun q => if q.2 = q.1 then mFourier q.1 θ else 0)
  · intro A
    rw [hf, Finset.sum_product]
    exact Finset.sum_congr rfl fun x hx => by simp [hx]
  · intro q
    simp only [sub_eq_zero]
    split
    · rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal ((mFourier q.1).norm_coe_le_norm θ)).trans
        (by rw [mFourier_norm, ENNReal.ofReal_one])
    · simp

theorem dominated_bound {f : Fn} {b : Ker} (hf : Dominated f b) {A : Finset Site}
    (ha : A.Nonempty) :
    ‖f A‖ₑ ≤ (∑ x ∈ A, ∑ y ∈ A, b (y - x)) / (A.card : ℝ≥0∞) := by
  have hi := hf ∅ A (Finset.empty_subset _)
  have h0 : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
  rw [ENNReal.le_div_iff_mul_le (.inl h0) (.inl (ENNReal.natCast_ne_top _)), mul_comm]
  simpa [Finset.sum_product, eNorm_mul, ← ofReal_norm] using hi

theorem sqrt_bound {χ : ℝ} (hχ : 0 ≤ χ) {x t : ℝ≥0∞} (h : x ≤ 3 * t ^ 2) :
    (ENNReal.ofReal χ * x) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt (3 * χ)) * t := by
  refine (ENNReal.rpow_le_rpow (mul_le_mul_right h _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [← mul_assoc, mul_comm _ 3, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast_mul, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem iterate_estimate {H : Set Fn} {D : Fn → Fn} {N : Fn → ℝ≥0∞}
    {S : Ker → Ker} {M : Ker → ℝ≥0∞} {a r : ℝ≥0∞}
    (hd : ∀ f ∈ H, D f ∈ H)
    (he : ∀ b, (∀ z, b (-z) = b z) → ∀ z, S b (-z) = S b z)
    (hs : ∀ f ∈ H, ∀ b, (∀ z, b (-z) = b z) → Dominated f b → Dominated (D f) (S b))
    (hm : ∀ b, M (S b) ≤ r * M b)
    (hn : ∀ f b, (∀ z, b (-z) = b z) → Dominated f b → N f ≤ a * M b)
    (f : Fn) (hf : f ∈ H) (b : Ker) (hb : ∀ z, b (-z) = b z) (hi : Dominated f b)
    (n : ℕ) : N (D^[n] f) ≤ a * M b * r ^ n := by
  induction n generalizing f b with
  | zero => simpa using hn f b hb hi
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (D f) (hd f hf) (S b) (he b hb) (hs f hf b hb hi)).trans
      ((mul_le_mul_left (mul_le_mul_right (hm b) _) _).trans_eq (by rw [pow_succ]; ring))

private theorem rank_bound {E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E → E) (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (C : ℝ) (hb : ∀ x, ‖T x‖ ≤ C * ‖x‖) (X : E) (c : ℂ) (hc : conj c = c) :
    let D := fun x => (c * inner ℂ X x) • X - T x
    (∀ x y, inner ℂ (D x) y = inner ℂ x (D y)) ∧
      ∀ x, ‖D x‖ ≤ (‖c‖ * ‖X‖ ^ 2 + C) * ‖x‖ := by
  constructor
  · intro x y
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      map_mul, hc, inner_conj_symm, hs]
    ring
  · intro x
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_mul]
    calc
      _ ≤ ‖c‖ * (‖X‖ * ‖x‖) * ‖X‖ + C * ‖x‖ := by gcongr; apply norm_inner_le_norm; apply hb
      _ = _ := by ring

variable {L : ℕ} {β : ℝ≥0}

private noncomputable def space (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) : Submodule ℂ Fn where
  carrier := clusterHilbert L β θ
  zero_mem' := by
    constructor
    · intro A hA x; simp
    · simp [volumeBiased]
  add_mem' := by
    intro f g hf hg
    constructor
    · intro A hA x
      simp only [Pi.add_apply, hf.1 A hA, hg.1 A hA, mul_add]
    · exact (Auxiliary265.nsq_add_le hβ f g).trans_lt (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by simp) hf.2, ENNReal.mul_lt_top (by simp) hg.2⟩)
  smul_mem' := by
    intro c f hf
    constructor
    · intro A hA x
      simp only [Pi.smul_apply, smul_eq_mul, hf.1 A hA]
      ring
    · change Auxiliary265.nsq L β (fun A => c * f A) < ⊤
      rw [Auxiliary265.nsq_const_mul hβ]
      exact ENNReal.mul_lt_top (by finiteness) hf.2

private theorem conj_inner (L : ℕ) (β : ℝ≥0) (f g : Fn) :
    conj (clusterInner L β f g) = clusterInner L β g f := by
  simp only [clusterInner, volumeBiasedComplex, map_div₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

private theorem self_inner (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Fn) :
    clusterInner L β f f = ((Auxiliary265.nsq L β f).toReal : ℂ) := by
  have h := volumeBiasedComplex_ofReal L β (fun A => ‖f A‖ ^ 2)
  rw [Auxiliary49.volumeBiasedReal_eq_toReal hβ _ (fun _ => by positivity)] at h
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Complex.ofReal_pow] at h
  simp only [clusterInner, Complex.conj_mul']
  exact h

private noncomputable abbrev core (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) : PreInnerProductSpace.Core ℂ (space hβ θ) where
  inner x y := (chiReal L β : ℂ) * clusterInner L β x y
  conj_inner_symm x y := by rw [map_mul, Complex.conj_ofReal, conj_inner]
  re_inner_nonneg x := by
    rw [self_inner hβ, ← Complex.ofReal_mul]
    change 0 ≤ chiReal L β * (Auxiliary265.nsq L β x).toReal
    rw [chiReal_coe]
    positivity
  add_left x y z := by
    change _ * clusterInner L β (fun A => x.val A + y.val A) z = _
    have hx : Auxiliary265.nsq L β x ≠ ⊤ := x.property.2.ne
    have hy : Auxiliary265.nsq L β y ≠ ⊤ := y.property.2.ne
    have hz : Auxiliary265.nsq L β z ≠ ⊤ := z.property.2.ne
    rw [← conj_inner, Auxiliary265.inner_add_right hβ hz hx hy, map_add, conj_inner, conj_inner, mul_add]
  smul_left x y c := by
    change _ * clusterInner L β (fun A => c * x.val A) y = _
    rw [Auxiliary265.inner_const_mul_left, mul_left_comm]

private theorem mark_mem (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    fourierMark θ ∈ clusterHilbert L β θ :=
  ⟨Auxiliary265.isCovariant_fourierMark θ, (Auxiliary265.nsq_fourierMark_le_one hβ θ).trans_lt ENNReal.one_lt_top⟩

private theorem hat_real (L : ℕ) (θ : UnitAddTorus (Fin 6)) :
    conj (∑' z, (interaction L z : ℂ) * mFourier z θ) =
      ∑' z, (interaction L z : ℂ) * mFourier z θ := by
  rw [Complex.conj_tsum]
  refine Eq.trans ?_ ((Equiv.neg Site).tsum_eq (fun z => (interaction L z : ℂ) * mFourier z θ))
  exact tsum_congr fun z => by
    rw [Equiv.neg_apply, Bridge.interaction_neg, mFourier_neg, map_mul, Complex.conj_ofReal]

private theorem energy_le (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f : Fn} {b : Ker}
    (hf : Dominated f b) :
    Auxiliary265.nsq L β f ≤ volumeBiased L β (finLift fun A => pairEnergy b A ^ 2) := by
  unfold Auxiliary265.nsq
  rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ]
  refine ENNReal.div_le_div_right (tsum_le_tsum fun A => mul_le_mul_right ?_ _) _
  rw [finLift_coe]
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  · exact mul_le_mul_right (pow_le_pow_left' (dominated_bound hf h) 2) _

private theorem mark_inc (θ : UnitAddTorus (Fin 6)) :
    Dominated (fourierMark θ) (fun z => if z = 0 then 1 else 0) := by
  apply mark_dominated (θ := θ)
  intro A
  simp only [fourierMark, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, Complex.ofReal_natCast, Finset.tsum_subtype' A (fun x => mFourier x θ)]
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast h.card_pos.ne'), one_mul]

private theorem volume_cov :
    IsCovariant 0 (fun A => ((A.encard : ℝ≥0∞).toReal : ℂ)) := by
  intro A hA x
  simp [Set.encard_vadd_set, mFourier]

private theorem norm_toReal (χ : ℝ) (hχ : 0 ≤ χ) (x : ℝ≥0∞) :
    ((ENNReal.ofReal χ * x) ^ (1 / 2 : ℝ)).toReal = Real.sqrt (χ * x.toReal) := by
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hχ, Real.sqrt_eq_rpow]

private theorem rescale {χ : ℝ} (hχ : 0 ≤ χ) {x y : ℝ≥0∞} (hy : y ≠ ⊤)
    (h : x ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal χ * y ^ (1 / 2 : ℝ)) :
    Real.sqrt (χ * x.toReal) ≤ χ * Real.sqrt (χ * y.toReal) := by
  have h' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hy)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hχ, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h'
  rw [Real.sqrt_mul hχ, Real.sqrt_mul hχ, mul_left_comm χ]
  exact mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg _)

/-- Restrict the rank-one difference to the cluster submodule and carry its
iterates through the separated completion. -/
private theorem operator_support
    (h_spectral_measure_support : ∀ (𝕜 E : Type*) (_ : RCLike 𝕜) (_ : NormedAddCommGroup E)
      (_ : InnerProductSpace 𝕜 E) (_ : CompleteSpace E) (D : E →L[𝕜] E) (_hD : IsSelfAdjoint D) (F : E),
      ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
        (∀ m : ℕ, inner 𝕜 F ((D ^ m) F) = ∫ x, ((x ^ m : ℝ) : 𝕜) ∂μ) ∧
        ∀ c r : ℝ, 0 ≤ r → (∀ m : ℕ, ‖(D ^ m) F‖ ≤ c * r ^ m) →
          μ (Set.Icc (-r) r)ᶜ = 0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (T : Fn → Fn)
    (ht : ∀ f ∈ clusterHilbert L β θ, T f ∈ clusterHilbert L β θ ∧
      Auxiliary265.nsq L β (T f) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (chiReal L β) *
        Auxiliary265.nsq L β f ^ (1 / 2 : ℝ))
    (hs : ∀ f ∈ clusterHilbert L β θ, ∀ g ∈ clusterHilbert L β θ,
      clusterInner L β f (T g) = clusterInner L β (T f) g) :
    let χ := chiReal L β
    let X := fourierMark θ
    let c := ∑' z, (interaction L z : ℂ) * mFourier z θ
    let D := fun (f : Fn) A => (χ : ℂ) * c * X A * clusterInner L β X f - T f A
    (∀ f ∈ clusterHilbert L β θ, D f ∈ clusterHilbert L β θ) ∧
      ∀ f ∈ clusterHilbert L β θ, ∀ a : ℝ≥0∞, a ≠ ⊤ → ∀ r : ℝ, 0 ≤ r →
        (∀ m : ℕ, (ENNReal.ofReal χ * Auxiliary265.nsq L β (D^[m] f)) ^ (1 / 2 : ℝ) ≤
          a * ENNReal.ofReal r ^ m) →
        ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc (-r) r)ᶜ = 0 ∧
          ∀ m : ℕ, Integrable (fun x : ℝ => ((x ^ m : ℝ) : ℂ)) μ ∧
            (χ : ℂ) * clusterInner L β f (D^[m] f) = ∫ x, ((x ^ m : ℝ) : ℂ) ∂μ := by
  intro χ X c D
  have hχ : 0 ≤ χ := by unfold χ; rw [chiReal_coe]; positivity
  let := InnerProductSpace.Core.toSeminormedAddCommGroup (c := core hβ θ)
  let := InnerProductSpace.ofCore (core hβ θ)
  have hn (x : space hβ θ) : ‖x‖ = Real.sqrt (χ * (Auxiliary265.nsq L β x).toReal) := by
    change Real.sqrt ((χ : ℂ) * clusterInner L β x x).re = _
    rw [self_inner hβ, ← Complex.ofReal_mul, Complex.ofReal_re]
  let S : space hβ θ → space hβ θ := fun x => ⟨T x, (ht _ x.property).1⟩
  have hsym (x y : space hβ θ) : inner ℂ (S x) y = inner ℂ x (S y) :=
    congrArg ((χ : ℂ) * ·) (hs _ x.property _ y.property).symm
  have hbound (x : space hβ θ) : ‖S x‖ ≤ χ * ‖x‖ := by
    rw [hn, hn]
    exact rescale hχ (x := Auxiliary265.nsq L β (T x)) x.property.2.ne (ht _ x.property).2
  let v : space hβ θ := ⟨X, mark_mem hβ θ⟩
  let A := fun x : space hβ θ => (c * inner ℂ v x) • v - S x
  have he (x : space hβ θ) : (A x).val = D x := by
    funext B
    change c * ((χ : ℂ) * clusterInner L β X x) * X B - T x B = _
    unfold D
    ring
  refine ⟨fun f hf => he ⟨f, hf⟩ ▸ (A ⟨f, hf⟩).property, ?_⟩
  intro f hf a ha r hr hg
  let x : space hβ θ := ⟨f, hf⟩
  have hit (m : ℕ) : (A^[m] x).val = D^[m] f := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', he, ih, Function.iterate_succ_apply']
  have hg' (m : ℕ) : ‖A^[m] x‖ ≤ a.toReal * r ^ m := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ha (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (hg m)
    rw [norm_toReal χ hχ, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr] at h
    rw [hn, hit]
    exact h
  obtain ⟨h₁, h₂⟩ := rank_bound S hsym χ hbound v c (hat_real L θ)
  obtain ⟨μ, hμ, hsupport, hm⟩ := spectralOfGrowth h_spectral_measure_support A h₁
    (‖c‖ * ‖v‖ ^ 2 + χ) (by positivity) h₂ x a.toReal r hr hg'
  refine ⟨μ, hμ, hsupport, fun m => ⟨(hm m).1, ?_⟩⟩
  rw [← hit]
  exact (hm m).2

end Auxiliary504
end Z6
