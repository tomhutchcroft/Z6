/-
Parts of this file are adapted, with changes, from:
* lean/Z6/Staging/TorusHausdorffYoung.lean (perclib_research)
  Author: Tejas Oke.
See NOTICE.
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Function.LpSeminorm.Count
public import TauCeti.MeasureTheory.Integral.RieszThorin
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# The Hausdorff–Young inequality from `ℤᵈ` to the torus

For a summable `f: (d → ℤ) → ℂ` and `1 ≤ p ≤ 2` with conjugate exponent `p'`, the Fourier series
`f̂ k = ∑' x, f x • mFourier x k` on the torus `UnitAddTorus d = (ℝ/ℤ)ᵈ` with its Haar probability
measure satisfies the `L^p'` norm of `f̂` is at most the `ℓ^p` norm of `f`
(`UnitAddTorus.eLpNorm_tsum_smul_mFourier_le`, with the `ℓ^p` norm written as `eLpNorm f p
Measure.count`, and `UnitAddTorus.eLpNorm_tsum_smul_mFourier_le_tsum` with it written as a sum).

The proof is the Riesz–Thorin theorem in the form
`ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm` (Tau Ceti), applied to the
isometry `T : L²(ℤᵈ, count) → L²(𝕋ᵈ)` that sends `f` to `∑ f x e_x` (Mathlib's Hilbert basis
`mFourierBasis`). The two endpoints are `‖T f‖_∞ ≤ ‖f‖₁` (for summable `f` the series converges
uniformly, to a continuous function representing `T f`) and `‖T‖ ≤ 1`.

The dual form, from the torus to `ℤᵈ`, is `UnitAddTorus.eLpNorm_mFourierCoeff_le` (Riesz–Thorin
for the coefficient operator on `L²`, then truncation and Fatou's lemma for general `g`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace UnitAddTorus

variable {d : Type*} [Fintype d]

section Haar

/- Mathlib's Fourier basis `mFourierBasis` lives on `L²` for the product of the Haar probability
measures `AddCircle.haarAddCircle`, given by this instance; it is the global `volume` by
`TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle`. -/
attribute [local instance 2000] instMeasureSpaceUnitAddCircle

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- An element of `L²(ℤᵈ, count)` as an element of `ℓ²(ℤᵈ)`. -/
noncomputable def lpCountToLp :
    Lp ℂ 2 (Measure.count : Measure (d → ℤ)) →ₗ[ℂ] lp (fun _ : d → ℤ => ℂ) 2 where
  toFun f := ⟨⇑f, (memℓp_iff_eLpNorm_count_lt_top two_ne_zero).2 (Lp.eLpNorm_lt_top f)⟩
  map_add' f g := by
    ext x
    exact Measure.ae_count_iff.1 (Lp.coeFn_add f g) x
  map_smul' c f := by
    ext x
    exact Measure.ae_count_iff.1 (Lp.coeFn_smul c f) x

lemma lpCountToLp_apply (f : Lp ℂ 2 (Measure.count : Measure (d → ℤ))) (x : d → ℤ) :
    lpCountToLp f x = f x := rfl

lemma norm_lpCountToLp (f : Lp ℂ 2 (Measure.count : Measure (d → ℤ))) :
    ‖lpCountToLp f‖ = ‖f‖ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have h := lp.eLpNorm_count (lpCountToLp f)
  change eLpNorm (⇑f) 2 _ = _ at h
  rw [Lp.norm_def, h, toReal_eNorm]

/-- The Fourier series operator `f ↦ ∑ f x e_x` from `L²(ℤᵈ, count)` to `L²(𝕋ᵈ)`. -/
noncomputable def fourierSeriesL2 :
    Lp ℂ 2 (Measure.count : Measure (d → ℤ)) →L[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  (mFourierBasis.repr.symm.toLinearIsometry.toContinuousLinearMap).comp
    (LinearMap.mkContinuous lpCountToLp 1 fun f => by rw [norm_lpCountToLp, one_mul])

lemma norm_fourierSeriesL2_le : ‖(fourierSeriesL2 : Lp ℂ 2 (Measure.count : Measure (d → ℤ)) →L[ℂ]
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    simp [fourierSeriesL2, norm_lpCountToLp]

/-- For summable `f`, `T f` is represented by the uniformly convergent Fourier series. -/
lemma fourierSeriesL2_ae_eq (f : Lp ℂ 2 (Measure.count : Measure (d → ℤ)))
    (hf : Summable fun x => ‖f x‖) :
    fourierSeriesL2 f =ᵐ[volume] fun k => ∑' x, f x • mFourier x k := by
  let c : (d → ℤ) → C(UnitAddTorus d, ℂ) := fun x => f x • mFourier x
  have hc : Summable c := Summable.of_norm (by simpa [c, norm_smul, mFourier_norm] using hf)
  have h₁ : HasSum (fun x => ContinuousMap.toLp 2 volume ℂ (c x))
      (ContinuousMap.toLp 2 volume ℂ (∑' x, c x)) :=
    (ContinuousMap.toLp 2 volume ℂ).hasSum hc.hasSum
  have h₂ : HasSum (fun x => ContinuousMap.toLp 2 volume ℂ (c x)) (fourierSeriesL2 f) := by
    have := mFourierBasis.hasSum_repr_symm (lpCountToLp f)
    simp only [coe_mFourierBasis, lpCountToLp_apply, mFourierLp] at this
    exact this
  rw [h₂.unique h₁]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) (∑' x, c x)]
    with k hk
  rw [hk]
  exact ((ContinuousMap.evalCLM ℂ k).hasSum hc.hasSum).tsum_eq.symm

/-- The endpoint `‖T f‖_∞ ≤ ‖f‖₁`. -/
lemma eLpNorm_fourierSeriesL2_top_le (f : Lp ℂ 2 (Measure.count : Measure (d → ℤ)))
    (hf : Integrable f Measure.count) :
    eLpNorm (fourierSeriesL2 f) ∞ volume ≤ ((1 : NNReal) : ℝ≥0∞) * eLpNorm f 1 Measure.count := by
  have hs : Summable fun x => ‖f x‖ := integrable_count_iff.1 hf
  have hae := fourierSeriesL2_ae_eq f hs
  rw [eLpNorm_congr_ae hae, ENNReal.coe_one, one_mul,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, lintegral_count,
    eLpNorm_exponent_top ((Lp.aestronglyMeasurable _).congr hae)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun k => ?_)
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun x => ?_)
  rw [eNorm_smul]
  have hk : ‖mFourier x k‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((ContinuousMap.norm_coe_le_norm _ k).trans mFourier_norm.le)
  exact mul_le_of_le_one_right zero_le hk

/-- A summable function on `ℤᵈ` lies in `ℓ^p` for every `p ≥ 1`, as a function in `L^p(count)`. -/
lemma memLp_count_of_summable {f : (d → ℤ) → ℂ} (hf : Summable fun x => ‖f x‖) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : MemLp f p Measure.count := by
  have h1 : Memℓp f 1 := memℓp_gen (by simpa using hf)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  exact (memℓp_iff_eLpNorm_count_lt_top hp0).1 (h1.of_exponent_ge hp)

/-- The Hausdorff–Young inequality for the Haar probability measure written as
`Measure.pi fun _ => AddCircle.haarAddCircle` (the measure of Mathlib's `mFourierBasis`). -/
theorem eLpNorm_tsum_smul_mFourier_le_haar {f : (d → ℤ) → ℂ} (hf : Summable fun x => ‖f x‖)
    {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] (hp : p ≤ 2) :
    eLpNorm (fun k => ∑' x, f x • mFourier x k) q
      (Measure.pi fun _ : d => AddCircle.haarAddCircle) ≤ eLpNorm f p Measure.count := by
  have hq : 2 ≤ q := by
    rw [← ENNReal.inv_le_inv, ← ENNReal.HolderConjugate.one_sub_inv p q, ← ENNReal.one_sub_inv_two]
    exact tsub_le_tsub_left (ENNReal.inv_le_inv.2 hp) 1
  let g := (memLp_count_of_summable hf one_le_two).toLp f
  have hg : ∀ x, g x = f x := Measure.ae_count_iff.1 (MemLp.coeFn_toLp _)
  have hgf : (g : (d → ℤ) → ℂ) = f := funext hg
  have hgp : MemLp g p Measure.count := by
    rw [hgf]; exact memLp_count_of_summable hf (ENNReal.HolderConjugate.one_le p q)
  have h := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm (M₀ := 1) (M₁ := 1)
    fourierSeriesL2 eLpNorm_fourierSeriesL2_top_le (by exact_mod_cast norm_fourierSeriesL2_le)
    hq g hgp
  rw [NNReal.one_rpow, NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul, hgf] at h
  have hae := fourierSeriesL2_ae_eq g (by rw [hgf]; exact hf)
  rw [hgf] at hae
  exact (eLpNorm_congr_ae hae).symm.trans_le h

end Haar

section HaarDual

attribute [local instance 2000] instMeasureSpaceUnitAddCircle

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma memLp_count_lp (a : lp (fun _ : d → ℤ => ℂ) 2) :
    MemLp (fun x => a x) 2 (Measure.count : Measure (d → ℤ)) :=
  (memℓp_iff_eLpNorm_count_lt_top two_ne_zero).1 a.2

/-- An element of `ℓ²(ℤᵈ)` as an element of `L²(ℤᵈ, count)`. -/
noncomputable def lpToL2 (a : lp (fun _ : d → ℤ => ℂ) 2) :
    Lp ℂ 2 (Measure.count : Measure (d → ℤ)) :=
  (memLp_count_lp a).toLp (fun x => a x)

lemma lpToL2_apply (a : lp (fun _ : d → ℤ => ℂ) 2) (x : d → ℤ) : lpToL2 a x = a x :=
  Measure.ae_count_iff.1 (MemLp.coeFn_toLp (memLp_count_lp a)) x

/-- An element of `ℓ²(ℤᵈ)` as an element of `L²(ℤᵈ, count)`, as a linear map. -/
noncomputable def lpToLpCount :
    lp (fun _ : d → ℤ => ℂ) 2 →ₗ[ℂ] Lp ℂ 2 (Measure.count : Measure (d → ℤ)) where
  toFun := lpToL2
  map_add' a b := by
    refine Lp.ext (Measure.ae_count_iff.2 fun x => ?_)
    rw [Measure.ae_count_iff.1 (Lp.coeFn_add _ _) x]
    simp only [Pi.add_apply, lpToL2_apply, lp.coeFn_add]
  map_smul' c a := by
    refine Lp.ext (Measure.ae_count_iff.2 fun x => ?_)
    rw [Measure.ae_count_iff.1 (Lp.coeFn_smul _ _) x]
    simp only [Pi.smul_apply, lpToL2_apply, lp.coeFn_smul, RingHom.id_apply]

lemma lpToLpCount_apply (a : lp (fun _ : d → ℤ => ℂ) 2) (x : d → ℤ) :
    lpToLpCount a x = a x := lpToL2_apply a x

lemma norm_lpToLpCount (a : lp (fun _ : d → ℤ => ℂ) 2) : ‖lpToLpCount a‖ = ‖a‖ := by
  have h : lpCountToLp (lpToLpCount a) = a := by
    ext x
    rw [lpCountToLp_apply, lpToLpCount_apply]
  rw [← norm_lpCountToLp, h]

/-- The Fourier coefficient operator `f ↦ (mFourierCoeff f n)ₙ` from `L²(𝕋ᵈ)` to
`L²(ℤᵈ, count)`. -/
noncomputable def fourierCoeffL2 :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) →L[ℂ] Lp ℂ 2 (Measure.count : Measure (d → ℤ)) :=
  (LinearMap.mkContinuous lpToLpCount 1 fun a => by rw [norm_lpToLpCount, one_mul]).comp
    (mFourierBasis.repr.toLinearIsometry.toContinuousLinearMap)

lemma fourierCoeffL2_apply (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (x : d → ℤ) :
    fourierCoeffL2 f x = mFourierCoeff f x := by
  change lpToLpCount (mFourierBasis.repr f) x = _
  rw [lpToLpCount_apply, mFourierBasis_repr]

lemma norm_fourierCoeffL2_le : ‖(fourierCoeffL2 : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
    Lp ℂ 2 (Measure.count : Measure (d → ℤ)))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    simp [fourierCoeffL2, norm_lpToLpCount]

/-- A Fourier coefficient is bounded by the `L¹` norm. -/
lemma eNorm_mFourierCoeff_le (g : UnitAddTorus d → ℂ) (x : d → ℤ) :
    ‖mFourierCoeff g x‖ₑ ≤ ∫⁻ t, ‖g t‖ₑ := by
  rw [mFourierCoeff]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  rw [eNorm_smul]
  have hk : ‖mFourier (-x) t‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((ContinuousMap.norm_coe_le_norm _ t).trans mFourier_norm.le)
  exact mul_le_of_le_one_left zero_le hk

/-- The endpoint `‖S f‖_∞ ≤ ‖f‖₁` of the coefficient operator. -/
lemma eLpNorm_fourierCoeffL2_top_le (g : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (hg : Integrable g volume) :
    eLpNorm (fourierCoeffL2 g) ∞ Measure.count ≤ ((1 : NNReal) : ℝ≥0∞) * eLpNorm g 1 volume := by
  rw [eLpNorm_count_top, ENNReal.coe_one, one_mul,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
  refine iSup_le fun x => ?_
  rw [fourierCoeffL2_apply]
  exact eNorm_mFourierCoeff_le _ x

/-- Hausdorff–Young from the torus to `ℤᵈ` for `L²` functions in `L^p`. -/
lemma eLpNorm_mFourierCoeff_le_of_memLp_two {g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] (hp : p ≤ 2) (hgp : MemLp g p volume) :
    eLpNorm (fun x => mFourierCoeff g x) q Measure.count ≤ eLpNorm g p volume := by
  have hq : 2 ≤ q := by
    rw [← ENNReal.inv_le_inv, ← ENNReal.HolderConjugate.one_sub_inv p q, ← ENNReal.one_sub_inv_two]
    exact tsub_le_tsub_left (ENNReal.inv_le_inv.2 hp) 1
  have h := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm (M₀ := 1) (M₁ := 1)
    fourierCoeffL2 eLpNorm_fourierCoeffL2_top_le (by exact_mod_cast norm_fourierCoeffL2_le)
    hq g hgp
  rw [NNReal.one_rpow, NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul] at h
  have hae : (fun x => mFourierCoeff g x) = ⇑(fourierCoeffL2 g) :=
    funext fun x => (fourierCoeffL2_apply g x).symm
  rw [hae]
  exact h

/-- The truncation of `g` to the set where `‖g‖ ≤ n`. -/
noncomputable def truncAt (g : UnitAddTorus d → ℂ) (n : ℕ) : UnitAddTorus d → ℂ :=
  {t | ‖g t‖ ≤ n}.indicator g

omit [Fintype d] in
lemma norm_truncAt_le (g : UnitAddTorus d → ℂ) (n : ℕ) (t : UnitAddTorus d) :
    ‖truncAt g n t‖ ≤ ‖g t‖ := by
  by_cases h : ‖g t‖ ≤ n <;> simp [truncAt, Set.indicator, h]

omit [Fintype d] in
lemma norm_truncAt_le_nat (g : UnitAddTorus d → ℂ) (n : ℕ) (t : UnitAddTorus d) :
    ‖truncAt g n t‖ ≤ n := by
  by_cases h : ‖g t‖ ≤ n
  · simp [truncAt, Set.indicator, h]
  · simp [truncAt, Set.indicator, h]

omit [Fintype d] in
lemma truncAt_eventually (g : UnitAddTorus d → ℂ) (t : UnitAddTorus d) :
    ∀ᶠ n in Filter.atTop, truncAt g n t = g t := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖g t‖
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have : ‖g t‖ ≤ n := hN.trans (by exact_mod_cast hn)
  simp [truncAt, Set.indicator, this]

omit [Fintype d] in
lemma stronglyMeasurable_truncAt {g : UnitAddTorus d → ℂ} (hg : StronglyMeasurable g) (n : ℕ) :
    StronglyMeasurable (truncAt g n) :=
  hg.indicator (measurableSet_le hg.measurable.norm measurable_const)

lemma eLpNorm_mFourierCoeff_truncAt_le {g : UnitAddTorus d → ℂ} (hg : StronglyMeasurable g)
    {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] (hp : p ≤ 2) (hgp : MemLp g p volume) (n : ℕ) :
    eLpNorm (fun x => mFourierCoeff (truncAt g n) x) q Measure.count ≤ eLpNorm g p volume := by
  have hm := stronglyMeasurable_truncAt hg n
  have h2 : MemLp (truncAt g n) 2 volume :=
    MemLp.of_bound hm.aestronglyMeasurable n
      (Filter.Eventually.of_forall fun t => norm_truncAt_le_nat g n t)
  have hGae := MemLp.coeFn_toLp h2
  have hcoef : ∀ x, mFourierCoeff (h2.toLp (truncAt g n)) x = mFourierCoeff (truncAt g n) x :=
    fun x => integral_congr_ae (by filter_upwards [hGae] with t ht; rw [ht])
  have hle : ∀ᵐ t ∂(volume : Measure (UnitAddTorus d)),
      ‖(h2.toLp (truncAt g n) : UnitAddTorus d → ℂ) t‖ ≤ ‖g t‖ := by
    filter_upwards [hGae] with t ht
    rw [ht]
    exact norm_truncAt_le g n t
  have hpG : MemLp (h2.toLp (truncAt g n) : UnitAddTorus d → ℂ) p volume :=
    hgp.mono (Lp.aestronglyMeasurable _) hle
  have h := eLpNorm_mFourierCoeff_le_of_memLp_two (q := q) hp hpG
  simp_rw [hcoef] at h
  exact h.trans (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hle)

lemma tendsto_mFourierCoeff_truncAt {g : UnitAddTorus d → ℂ} (hg : StronglyMeasurable g)
    (hint : Integrable g volume) (x : d → ℤ) :
    Filter.Tendsto (fun n : ℕ => mFourierCoeff (truncAt g n) x) Filter.atTop
      (nhds (mFourierCoeff g x)) := by
  have hk : ∀ t, ‖mFourier (-x) t‖ ≤ 1 := fun t =>
    (ContinuousMap.norm_coe_le_norm _ t).trans mFourier_norm.le
  refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖) (fun n => ?_) hint.norm
    (fun n => Filter.Eventually.of_forall fun t => ?_) (Filter.Eventually.of_forall fun t => ?_)
  · exact (mFourier (-x)).continuous.aestronglyMeasurable.smul
      (stronglyMeasurable_truncAt hg n).aestronglyMeasurable
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hk t)).trans (norm_truncAt_le g n t)
  · exact tendsto_const_nhds.congr' (by filter_upwards [truncAt_eventually g t] with n hn; rw [hn])

lemma eLpNorm_mFourierCoeff_le_haar_aux {g : UnitAddTorus d → ℂ} (hg : StronglyMeasurable g)
    {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] (hp : p ≤ 2) :
    eLpNorm (fun x => mFourierCoeff g x) q Measure.count ≤ eLpNorm g p volume := by
  by_cases htop : eLpNorm g p volume = ∞
  · rw [htop]; exact le_top
  have hgp : MemLp g p volume := lt_top_iff_ne_top.2 htop
  have hint : Integrable g volume :=
    hgp.integrable (hpq.one_le)
  rcases eq_or_ne q ∞ with rfl | hqt
  · obtain rfl : p = 1 := ENNReal.HolderTriple.unique_of_ne_zero ∞ p 1 one_ne_zero
    rw [eLpNorm_count_top, eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
    exact iSup_le fun x => eNorm_mFourierCoeff_le g x
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hQ : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  set E := eLpNorm g p volume with hE
  have hbd : ∀ n : ℕ, ∑' x, ‖mFourierCoeff (truncAt g n) x‖ₑ ^ q.toReal ≤ E ^ q.toReal := by
    intro n
    have h := eLpNorm_mFourierCoeff_truncAt_le (q := q) hg hp hgp n
    rw [eLpNorm_count_eq_tsum hq0 hqt] at h
    have h2 := ENNReal.rpow_le_rpow h hQ.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hQ.ne', ENNReal.rpow_one] at h2
  have hfatou : ∑' x, ‖mFourierCoeff g x‖ₑ ^ q.toReal ≤
      Filter.liminf (fun n : ℕ => ∑' x, ‖mFourierCoeff (truncAt g n) x‖ₑ ^ q.toReal)
        Filter.atTop := by
    calc ∑' x, ‖mFourierCoeff g x‖ₑ ^ q.toReal
        = ∫⁻ x, ‖mFourierCoeff g x‖ₑ ^ q.toReal ∂Measure.count := (lintegral_count _).symm
      _ = ∫⁻ x, Filter.liminf (fun n : ℕ => ‖mFourierCoeff (truncAt g n) x‖ₑ ^ q.toReal)
            Filter.atTop ∂Measure.count := by
          refine lintegral_congr fun x => ?_
          have h1 := tendsto_mFourierCoeff_truncAt hg hint x
          have h2 : Filter.Tendsto (fun n : ℕ => ‖mFourierCoeff (truncAt g n) x‖ₑ ^ q.toReal)
              Filter.atTop (nhds (‖mFourierCoeff g x‖ₑ ^ q.toReal)) :=
            ((ENNReal.continuous_rpow_const (y := q.toReal)).tendsto _).comp
              ((continuous_eNorm.tendsto _).comp h1)
          exact h2.liminf_eq.symm
      _ ≤ Filter.liminf (fun n : ℕ => ∫⁻ x, ‖mFourierCoeff (truncAt g n) x‖ₑ ^ q.toReal
            ∂Measure.count) Filter.atTop :=
          lintegral_liminf_le fun n => Measurable.of_discrete
      _ = _ := by simp_rw [lintegral_count]
  have hsum : ∑' x, ‖mFourierCoeff g x‖ₑ ^ q.toReal ≤ E ^ q.toReal :=
    hfatou.trans (Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently
      (Filter.Eventually.of_forall hbd)))
  rw [eLpNorm_count_eq_tsum hq0 hqt]
  calc (∑' x, ‖mFourierCoeff g x‖ₑ ^ q.toReal) ^ (1 / q.toReal)
      ≤ (E ^ q.toReal) ^ (1 / q.toReal) := ENNReal.rpow_le_rpow hsum (by positivity)
    _ = E := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hQ.ne', ENNReal.rpow_one]

lemma eLpNorm_mFourierCoeff_le_haar {g : UnitAddTorus d → ℂ} (hg : AEStronglyMeasurable g volume)
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : p ≤ 2) :
    eLpNorm (fun x => mFourierCoeff g x) q Measure.count ≤ eLpNorm g p volume := by
  have hcoef : (fun x => mFourierCoeff g x) = fun x => mFourierCoeff (hg.mk g) x :=
    funext fun x => integral_congr_ae (by filter_upwards [hg.ae_eq_mk] with t ht; rw [ht])
  rw [hcoef, eLpNorm_congr_ae hg.ae_eq_mk]
  exact eLpNorm_mFourierCoeff_le_haar_aux hg.stronglyMeasurable_mk hp

end HaarDual

/-- **The Hausdorff–Young inequality from `ℤᵈ` to the torus**: for summable `f: (d → ℤ) → ℂ` and `1 ≤
p ≤ 2` with conjugate exponent `q`, the Fourier series `f̂ k = ∑' x, f x • mFourier x k` satisfies
`the L^q norm of f̂ on the torus is at most the ℓ^p norm of f`, the `ℓ^p` norm being `eLpNorm f p
Measure.count`. -/
theorem eLpNorm_tsum_smul_mFourier_le {f : (d → ℤ) → ℂ} (hf : Summable fun x => ‖f x‖)
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : p ≤ 2) :
    eLpNorm (fun k => ∑' x, f x • mFourier x k) q volume ≤ eLpNorm f p Measure.count := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact eLpNorm_tsum_smul_mFourier_le_haar hf hp

/-- The Hausdorff–Young inequality `eLpNorm_tsum_smul_mFourier_le` with the `ℓ^p` norm written as
the sum `(∑' x, ‖f x‖ₑ ^ p) ^ (1 / p)`. -/
theorem eLpNorm_tsum_smul_mFourier_le_tsum {f : (d → ℤ) → ℂ} (hf : Summable fun x => ‖f x‖)
    {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] (hp : p ≤ 2) :
    eLpNorm (fun k => ∑' x, f x • mFourier x k) q volume ≤
      (∑' x, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := ENNReal.HolderConjugate.ne_zero p q
  have hptop : p ≠ ∞ := (hp.trans_lt ENNReal.ofNat_lt_top).ne
  rw [← eLpNorm_count_eq_tsum hp0 hptop]
  exact eLpNorm_tsum_smul_mFourier_le hf hp

/-- **The Hausdorff–Young inequality from the torus to `ℤᵈ`**: for a function `g` on the torus with `1
≤ p ≤ 2` and conjugate exponent `q`, the Fourier coefficients `ĝ n = ∫ mFourier (-n) k • g k`
satisfy the ℓ^q norm of `ĝ` is at most the L^p norm of `g`. Only measurability is assumed: if `g ∉
L^p` the right side is `∞`. -/
theorem eLpNorm_mFourierCoeff_le {g : UnitAddTorus d → ℂ} (hg : AEStronglyMeasurable g volume)
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : p ≤ 2) :
    eLpNorm (fun n => mFourierCoeff g n) q Measure.count ≤ eLpNorm g p volume := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle] at hg ⊢
  exact eLpNorm_mFourierCoeff_le_haar hg hp

/-- The inequality `eLpNorm_mFourierCoeff_le` with the `ℓ^q` norm of the coefficients written as a
sum, for `q < ∞` (that is `1 < p`). -/
theorem eLpNorm_mFourierCoeff_le_tsum {g : UnitAddTorus d → ℂ}
    (hg : AEStronglyMeasurable g volume) {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] (hp : p ≤ 2)
    (hqt : q ≠ ∞) :
    (∑' n, ‖mFourierCoeff g n‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤ eLpNorm g p volume := by
  rw [← eLpNorm_count_eq_tsum (ENNReal.HolderConjugate.ne_zero q p) hqt]
  exact eLpNorm_mFourierCoeff_le hg hp

/-- The inequality on the six-dimensional torus, at the exponent pair `(4/3, 4)`. -/
example (f : (Fin 6 → ℤ) → ℂ) (hf : Summable fun x => ‖f x‖) :
    eLpNorm (fun k => ∑' x, f x • mFourier x k) 4 volume ≤ eLpNorm f (4 / 3) Measure.count := by
  have : (4 : ℝ≥0∞).HolderConjugate (4 / 3) := by
    rw [ENNReal.holderConjugate_iff, ENNReal.inv_div (by simp) (by simp), ← one_div,
      ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 3 = 4 by norm_num]
    exact ENNReal.div_self (by simp) (by simp)
  have : (4 / 3 : ℝ≥0∞).HolderConjugate 4 := ENNReal.HolderConjugate.symm
  refine eLpNorm_tsum_smul_mFourier_le hf ?_
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
  norm_num

end UnitAddTorus
