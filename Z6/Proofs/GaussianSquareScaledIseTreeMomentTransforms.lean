module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import Z6.ISE.MixingIntegral
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Tree moment transforms of the Gaussian-square scaled ISE

The reduced-tree edge lengths, scaled by the square root of the mass and weighted by its `j`-th
power, are mixed over the law of a squared standard Gaussian. The mixing integral turns the
density into the product of mean-one exponential laws. Each shape then contributes the product of
the profile factors.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

namespace Z6

namespace Auxiliary791

/-- The density of the square of a standard Gaussian on the positive half-line. -/
noncomputable def massDens (m : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi * m))⁻¹ * Real.exp (-m / 2))

private theorem gaussianPDF_even (x : ℝ) : gaussianPDF 0 1 (-x) = gaussianPDF 0 1 x := by
  simp [gaussianPDF, gaussianPDFReal]

/-- Lintegral against the law of the square of a standard Gaussian. -/
theorem lintegral_massLaw (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ m, f m ∂((gaussianReal 0 1).map (fun g => g ^ 2)) =
      ∫⁻ m in Set.Ioi (0 : ℝ), massDens m * f m := by
  rw [lintegral_map hf (by fun_prop), gaussianReal_of_var_ne_zero _ (by norm_num),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
      (show Measurable fun x : ℝ => f (x ^ 2) from hf.comp (by fun_prop))]
  simp only [Pi.mul_apply]
  set H : ℝ → ℝ≥0∞ := fun x => gaussianPDF 0 1 x * f (x ^ 2) with hH
  have hHeven : ∀ x, H (-x) = H x := fun x => by simp [hH, gaussianPDF_even]
  have hneg : ∫⁻ x in Set.Iio (0 : ℝ), H x = ∫⁻ x in Set.Ioi (0 : ℝ), H x := by
    have := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x : ℝ => -x) (f' := fun _ => -1)
      (s := Set.Ioi 0) measurableSet_Ioi (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
      neg_injective.injOn H
    simp only [hHeven, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at this
    rw [← this]
    congr 1
    ext x
    simp
  have hsplit : ∫⁻ x, H x = 2 * ∫⁻ x in Set.Ioi (0 : ℝ), H x := by
    rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), Set.compl_Ioi,
      setLIntegral_congr Iio_ae_eq_Iic.symm, hneg, two_mul]
  rw [hsplit]
  have hsq := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x : ℝ => x ^ 2)
    (f' := fun x => 2 * x) (s := Set.Ioi 0) measurableSet_Ioi
    (fun x _ => ((hasDerivAt_pow 2 x).congr_deriv (by simp)).hasDerivWithinAt)
    (fun a ha b hb h => (sq_eq_sq₀ (show (0 : ℝ) < a from ha).le
      (show (0 : ℝ) < b from hb).le).1 h)
    (fun m => massDens m * f m)
  have himg : (fun x : ℝ => x ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact pow_pos hx 2
    · intro hy
      exact ⟨Real.sqrt y, Real.sqrt_pos.2 hy, Real.sq_sqrt hy.le⟩
  rw [himg] at hsq
  rw [hsq, ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  simp only [hH, massDens, gaussianPDF, gaussianPDFReal]
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← mul_assoc (ENNReal.ofReal |2 * x|), ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 2
  have h1 : Real.sqrt (2 * Real.pi * (x ^ 2)) = Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) * x := by
    rw [show 2 * Real.pi * x ^ 2 = (2 * Real.pi * (1 : ℝ≥0)) * x ^ 2 by simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hx0.le]
  rw [h1]
  have hpos : 0 < Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) := Real.sqrt_pos.2 (by positivity)
  simp only [NNReal.coe_one, mul_one, abs_of_pos (mul_pos two_pos hx0)] at *
  field_simp
  congr 2
  ring

theorem expMeasure_one_eq :
    expMeasure 1 = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-x))) := by
  ext s hs
  rw [expMeasure, gammaMeasure, withDensity_apply _ hs, withDensity_apply _ hs,
    Measure.restrict_restrict hs]
  have h : ∀ x : ℝ, gammaPDF 1 1 x =
      (Set.Ici (0 : ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (-x))) x := by
    intro x
    by_cases hx : 0 ≤ x
    · simp [gammaPDF_of_nonneg hx, hx]
    · simp [gammaPDF_of_neg (not_le.1 hx), hx]
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Set.inter_comm (Set.Ici 0),
    Measure.restrict_congr_set (EventuallyEqSet.inter (EventuallyEqSet.refl _ _) (Ioi_ae_eq_Ici (a := (0 : ℝ))))]

private theorem lintegral_pi_exp {ι : Type*} [Fintype ι] (t : ι → Set ℝ)
    (ht : ∀ i, t i ⊆ Set.Ioi 0) :
    ∫⁻ x : ι → ℝ, ∏ i, ENNReal.ofReal (Real.exp (-x i)) ∂Measure.pi (fun i => volume.restrict (t i)) =
      ∏ i, ∫⁻ y in t i, ENNReal.ofReal (Real.exp (-y)) := by
  have hint : ∀ i, Integrable (fun y : ℝ => Real.exp (-y)) (volume.restrict (t i)) :=
    fun i => (integrableOn_exp_neg_Ioi 0).mono_set (ht i)
  have hpi : Integrable (fun x : ι → ℝ => ∏ i, Real.exp (-x i))
      (Measure.pi (fun i => volume.restrict (t i))) :=
    Integrable.fintype_prod (f := fun _ y => Real.exp (-y)) hint
  have hnn : ∀ y : ℝ, 0 ≤ Real.exp (-y) := fun y => (Real.exp_pos _).le
  calc ∫⁻ x : ι → ℝ, ∏ i, ENNReal.ofReal (Real.exp (-x i))
        ∂Measure.pi (fun i => volume.restrict (t i))
      = ∫⁻ x : ι → ℝ, ENNReal.ofReal (∏ i, Real.exp (-x i))
        ∂Measure.pi (fun i => volume.restrict (t i)) :=
        lintegral_congr fun x => (ENNReal.ofReal_prod_of_nonneg fun i _ => hnn _).symm
    _ = ENNReal.ofReal (∫ x : ι → ℝ, ∏ i, Real.exp (-x i)
        ∂Measure.pi (fun i => volume.restrict (t i))) :=
        (ofReal_integral_eq_lintegral_ofReal hpi
          (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => hnn _)).symm
    _ = ENNReal.ofReal (∏ i, ∫ y, Real.exp (-y) ∂(volume.restrict (t i))) := by
        rw [integral_fintype_prod_eq_prod (f := fun _ y => Real.exp (-y))]
    _ = ∏ i, ENNReal.ofReal (∫ y, Real.exp (-y) ∂(volume.restrict (t i))) :=
        ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg hnn
    _ = ∏ i, ∫⁻ y in t i, ENNReal.ofReal (Real.exp (-y)) :=
        Finset.prod_congr rfl fun i _ =>
          ofReal_integral_eq_lintegral_ofReal (hint i) (ae_of_all _ hnn)

theorem pi_expMeasure_eq (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι => expMeasure 1) =
      (volume.restrict (Set.pi Set.univ fun _ : ι => Set.Ioi (0 : ℝ))).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-∑ i, x i))) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    Measure.restrict_restrict (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, volume_pi,
    Measure.restrict_pi_pi]
  have hg : ∀ x : ι → ℝ, ENNReal.ofReal (Real.exp (-∑ i, x i)) =
      ∏ i, ENNReal.ofReal (Real.exp (-x i)) := fun x => by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
      Finset.sum_neg_distrib]
  simp_rw [hg]
  rw [lintegral_pi_exp (fun i => s i ∩ Set.Ioi (0 : ℝ)) (fun i => Set.inter_subset_right)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [expMeasure_one_eq, withDensity_apply _ (hs i), Measure.restrict_restrict (hs i)]

/-- The reduced-tree edge-length density, a nonnegative extended real. -/
noncomputable def treeDens {ι : Type*} [Fintype ι] (ℓ : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∑ A, ℓ A) * Real.exp (-(∑ A, ℓ A) ^ 2 / 2))

theorem measurable_treeDens {ι : Type*} [Fintype ι] : Measurable (treeDens (ι := ι)) := by
  unfold treeDens
  fun_prop

/-- The positive orthant. -/
abbrev orthant (ι : Type*) : Set (ι → ℝ) := Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ)

theorem measurableSet_orthant (ι : Type*) [Finite ι] : MeasurableSet (orthant ι) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioi

theorem smul_mem_orthant_iff {ι : Type*} {r : ℝ} (hr : 0 < r) (ℓ : ι → ℝ) :
    r • ℓ ∈ orthant ι ↔ ℓ ∈ orthant ι := by
  simp only [orthant, Set.mem_pi, Set.mem_univ, Set.mem_Ioi, Pi.smul_apply, smul_eq_mul,
    forall_true_left]
  exact forall_congr' fun i => mul_pos_iff_of_pos_left hr

/-- Scaling the edge lengths of one shape by `r`. -/
theorem lintegral_scale_orthant {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r)
    (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ℓ in orthant ι, treeDens ℓ * f (r • ℓ) =
      ENNReal.ofReal ((r ^ Fintype.card ι)⁻¹) *
        ∫⁻ x in orthant ι, treeDens (r⁻¹ • x) * f x := by
  set h : (ι → ℝ) → ℝ≥0∞ :=
    (orthant ι).indicator (fun x => treeDens (r⁻¹ • x) * f x) with hh
  have hhm : Measurable h :=
    (((measurable_treeDens.comp (measurable_const_smul r⁻¹)).mul hf)).indicator
      (measurableSet_orthant ι)
  have h1 : ∫⁻ ℓ in orthant ι, treeDens ℓ * f (r • ℓ) = ∫⁻ ℓ, h (r • ℓ) := by
    rw [← lintegral_indicator (measurableSet_orthant ι)]
    refine lintegral_congr fun ℓ => ?_
    by_cases hℓ : ℓ ∈ orthant ι
    · have : r • ℓ ∈ orthant ι := (smul_mem_orthant_iff hr ℓ).2 hℓ
      simp [hh, Set.indicator_of_mem hℓ, Set.indicator_of_mem this, smul_smul, hr.ne']
    · have : r • ℓ ∉ orthant ι := fun h => hℓ ((smul_mem_orthant_iff hr ℓ).1 h)
      simp [hh, Set.indicator_of_notMem hℓ, Set.indicator_of_notMem this]
  have h2 : ∫⁻ ℓ, h (r • ℓ) = ∫⁻ x, h x ∂(volume.map (r • · : (ι → ℝ) → ι → ℝ)) := by
    rw [lintegral_map hhm (measurable_const_smul r)]
  rw [h1, h2, Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure]
  simp only [hh, lintegral_indicator (measurableSet_orthant ι), Module.finrank_fintype_fun_eq_card,
    abs_inv, abs_pow, abs_of_pos hr, smul_eq_mul]

/-- The algebra of the Gaussian-square mixing kernel after scaling. -/
theorem kernel_eq (j : ℕ) {m : ℝ} (hm : 0 < m) (S : ℝ) :
    (Real.sqrt (2 * Real.pi * m))⁻¹ * Real.exp (-m / 2) * m ^ j *
        ((Real.sqrt m ^ (2 * j + 1))⁻¹ *
          (((Real.sqrt m)⁻¹ * S) * Real.exp (-((Real.sqrt m)⁻¹ * S) ^ 2 / 2))) =
      S / Real.sqrt (2 * Real.pi) * (m ^ (-3 / 2 : ℝ) * Real.exp (-(m + S ^ 2 / m) / 2)) := by
  have hr : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hm2 : m = Real.sqrt m ^ 2 := (Real.sq_sqrt hm.le).symm
  have hpow : m ^ (-3 / 2 : ℝ) = (Real.sqrt m ^ 3)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm.le, ← Real.rpow_neg hm.le]
    norm_num
  have hexp : Real.exp (-m / 2) * Real.exp (-((Real.sqrt m)⁻¹ * S) ^ 2 / 2) =
      Real.exp (-(m + S ^ 2 / m) / 2) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    rw [Real.sq_sqrt hm.le]
    ring
  have hs2 : Real.sqrt (2 * Real.pi * m) = Real.sqrt (2 * Real.pi) * Real.sqrt m :=
    Real.sqrt_mul (by positivity) m
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [hpow, hs2, ← hexp]
  have hmj : m ^ j = Real.sqrt m ^ (2 * j) := by
    rw [pow_mul, Real.sq_sqrt hm.le]
  rw [hmj]
  field_simp
  ring

theorem sum_pos_of_mem_orthant {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ}
    (hx : x ∈ orthant ι) : 0 < ∑ i, x i :=
  Finset.sum_pos (fun i _ => hx i (Set.mem_univ i)) Finset.univ_nonempty

/-- The pushforward of the mixed edge-length law is the product of mean-one exponentials. -/
theorem map_scale_eq_pi {ι : Type*} [Fintype ι] (j : ℕ) (hcard : Fintype.card ι = 2 * j + 1) :
    ((((gaussianReal 0 1).map (fun g : ℝ => g ^ 2)).prod
        ((volume.restrict (orthant ι)).withDensity treeDens)).withDensity
          (fun p => ENNReal.ofReal (p.1 ^ j))).map
        (fun p : ℝ × (ι → ℝ) => fun A => Real.sqrt p.1 * p.2 A) =
      Measure.pi (fun _ : ι => expMeasure 1) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hscale : Measurable (fun p : ℝ × (ι → ℝ) => fun A => Real.sqrt p.1 * p.2 A) := by
    fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hw : Measurable (fun p : ℝ × (ι → ℝ) => ENNReal.ofReal (p.1 ^ j)) := by fun_prop
  rw [lintegral_map hf hscale, lintegral_withDensity_eq_lintegral_mul _ hw
      (show Measurable fun p : ℝ × (ι → ℝ) => f fun A => Real.sqrt p.1 * p.2 A from
        hf.comp hscale)]
  simp only [Pi.mul_apply]
  rw [lintegral_prod (fun p : ℝ × (ι → ℝ) =>
      ENNReal.ofReal (p.1 ^ j) * f fun A => Real.sqrt p.1 * p.2 A)
      ((hw.mul (hf.comp hscale)).aemeasurable), pi_expMeasure_eq,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable fun x : ι → ℝ => ENNReal.ofReal (Real.exp (-∑ i, x i)) by fun_prop) hf]
  simp only [Pi.mul_apply]
  have hF : Measurable (fun m : ℝ => ∫⁻ ℓ, ENNReal.ofReal (m ^ j) *
      f (fun A => Real.sqrt m * ℓ A) ∂((volume.restrict (orthant ι)).withDensity treeDens)) :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ × (ι → ℝ) =>
      ENNReal.ofReal (p.1 ^ j) * f fun A => Real.sqrt p.1 * p.2 A) (hw.mul (hf.comp hscale))
  rw [lintegral_massLaw _ hF]
  -- pointwise identification for a positive mass
  have key : ∀ m ∈ Set.Ioi (0 : ℝ), massDens m * ∫⁻ ℓ, ENNReal.ofReal (m ^ j) *
      f (fun A => Real.sqrt m * ℓ A) ∂((volume.restrict (orthant ι)).withDensity treeDens) =
      ∫⁻ x in orthant ι, ENNReal.ofReal ((∑ i, x i) / Real.sqrt (2 * Real.pi) *
        (m ^ (-3 / 2 : ℝ) * Real.exp (-(m + (∑ i, x i) ^ 2 / m) / 2))) * f x := by
    intro m hm
    have hm0 : (0 : ℝ) < m := hm
    have hr : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
    rw [lintegral_withDensity_eq_lintegral_mul _ measurable_treeDens
      (show Measurable fun ℓ : ι → ℝ => ENNReal.ofReal (m ^ j) *
        f (fun A => Real.sqrt m * ℓ A) from
        measurable_const.mul (hf.comp (by fun_prop)))]
    simp only [Pi.mul_apply]
    have hscl := lintegral_scale_orthant hr f hf
    have h1 : ∫⁻ a in orthant ι, treeDens a * (ENNReal.ofReal (m ^ j) * f fun A => Real.sqrt m * a A) =
        ENNReal.ofReal (m ^ j) * ∫⁻ a in orthant ι, treeDens a * f (Real.sqrt m • a) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun a => ?_
      rw [mul_left_comm]
      rfl
    rw [h1, hscl, ← mul_assoc, ← mul_assoc, ← lintegral_const_mul' _ _ (by unfold massDens; finiteness)]
    refine setLIntegral_congr_fun (measurableSet_orthant ι) fun x hx => ?_
    have hS := sum_pos_of_mem_orthant hx
    rw [← mul_assoc]
    congr 1
    rw [← kernel_eq j hm0 (∑ i, x i), hcard]
    have hsm : ∑ i, ((Real.sqrt m)⁻¹ • x) i = (Real.sqrt m)⁻¹ * ∑ i, x i := by
      simp [Finset.mul_sum]
    set S := ∑ i, x i with hSdef
    have hA : 0 ≤ (Real.sqrt (2 * Real.pi * m))⁻¹ * Real.exp (-m / 2) := by positivity
    have hmj : 0 ≤ m ^ j := by positivity
    have hB : 0 ≤ (Real.sqrt m ^ (2 * j + 1))⁻¹ := by positivity
    rw [ENNReal.ofReal_mul (mul_nonneg hA hmj), ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hB]
    unfold massDens treeDens
    simp only [hsm]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi key]
  have hmeas : Measurable (Function.uncurry fun (m : ℝ) (x : ι → ℝ) =>
      ENNReal.ofReal ((∑ i, x i) / Real.sqrt (2 * Real.pi) *
        (m ^ (-3 / 2 : ℝ) * Real.exp (-(m + (∑ i, x i) ^ 2 / m) / 2))) * f x) := by
    unfold Function.uncurry
    refine Measurable.mul (Measurable.ennreal_ofReal ?_) (hf.comp measurable_snd)
    fun_prop
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine setLIntegral_congr_fun (measurableSet_orthant ι) fun x hx => ?_
  have hS := sum_pos_of_mem_orthant hx
  set S := ∑ i, x i with hSdef
  have hnn : ∀ m ∈ Set.Ioi (0 : ℝ), 0 ≤ S / Real.sqrt (2 * Real.pi) *
      (m ^ (-3 / 2 : ℝ) * Real.exp (-(m + S ^ 2 / m) / 2)) := fun m hm => by
    have : (0 : ℝ) < m := hm
    positivity
  have hint : Integrable (fun m : ℝ => S / Real.sqrt (2 * Real.pi) *
      (m ^ (-3 / 2 : ℝ) * Real.exp (-(m + S ^ 2 / m) / 2))) (volume.restrict (Set.Ioi 0)) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_const_mul, ISE.mixing_integral hS]
    exact (Real.exp_pos _).ne'
  rw [lintegral_mul_const _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hnn)),
    integral_const_mul, ISE.mixing_integral hS]

/-- The ambient space. -/
abbrev E6 : Type := EuclideanSpace ℝ (Fin 6)

/-- The map sending a mass `m` and a probability measure `ν` to `m` times the dilation of `ν`
by the quarter power of `m`. -/
noncomputable def mixMap (p : ℝ × ProbabilityMeasure E6) : FiniteMeasure E6 :=
  p.1.toNNReal • p.2.toFiniteMeasure.map (fun x => p.1 ^ (1 / 4 : ℝ) • x)

theorem measurable_mixMap : Measurable mixMap := by
  have hpm : Measurable fun p : ℝ × ProbabilityMeasure E6 => p.2.toFiniteMeasure :=
    (measurable_subtype_coe.comp measurable_snd).subtype_mk
  have hmap : Measurable fun p : ℝ × ProbabilityMeasure E6 =>
      (p.2.toFiniteMeasure : Measure E6).map (fun x => p.1 ^ (1 / 4 : ℝ) • x) :=
    (TauCeti.MeasureTheory.measurable_map_finiteMeasure_of_measurable_uncurry
      (f := fun (c : ℝ) (x : E6) => c ^ (1 / 4 : ℝ) • x) (by fun_prop)).comp
      (hpm.prodMk measurable_fst)
  have hcoe : Measurable fun p : ℝ × ProbabilityMeasure E6 => ((mixMap p : FiniteMeasure E6) : Measure E6) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have : ∀ p : ℝ × ProbabilityMeasure E6, ((mixMap p : FiniteMeasure E6) : Measure E6) A =
        (p.1.toNNReal : ℝ≥0∞) *
          ((p.2.toFiniteMeasure : Measure E6).map (fun x => p.1 ^ (1 / 4 : ℝ) • x)) A := by
      intro p
      unfold mixMap
      rw [FiniteMeasure.toMeasure_smul, smul_apply, ENNReal.smul_def, smul_eq_mul]
      rfl
    simp_rw [this]
    exact (measurable_fst.real_toNNReal.coe_nnreal_ennreal).mul ((Measure.measurable_coe hA).comp hmap)
  exact hcoe.subtype_mk

theorem measurable_integral_finiteMeasure {g : E6 → ℝ} (hg : Measurable g) (C : ℝ)
    (hC : ∀ x, |g x| ≤ C) :
    Measurable fun m : FiniteMeasure E6 => ∫ x, g x ∂(m : Measure E6) := by
  have hint : ∀ m : FiniteMeasure E6, Integrable g (m : Measure E6) := fun m =>
    Integrable.of_bound hg.aestronglyMeasurable C
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hC x)
  have e : (fun m : FiniteMeasure E6 => ∫ x, g x ∂(m : Measure E6)) = fun m : FiniteMeasure E6 =>
      (∫⁻ x, ENNReal.ofReal (g x) ∂(m : Measure E6)).toReal -
        (∫⁻ x, ENNReal.ofReal (-g x) ∂(m : Measure E6)).toReal :=
    funext fun m => integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint m)
  rw [e]
  exact (((Measure.measurable_lintegral hg.ennreal_ofReal).comp
      measurable_subtype_coe).ennreal_toReal).sub
    (((Measure.measurable_lintegral hg.neg.ennreal_ofReal).comp
      measurable_subtype_coe).ennreal_toReal)

theorem measurable_charFun_finiteMeasure (t : E6) :
    Measurable fun m : FiniteMeasure E6 => charFun (m : Measure E6) t := by
  have hint : ∀ m : FiniteMeasure E6,
      Integrable (fun x : E6 => Complex.exp (((inner ℝ x t : ℝ) : ℂ) * Complex.I))
        (m : Measure E6) := fun m =>
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun x => by simp [Complex.norm_exp_ofReal_mul_I])
  refine measurable_of_re_im ?_ ?_
  · have : ∀ m : FiniteMeasure E6, RCLike.re (charFun (m : Measure E6) t) =
        ∫ x, RCLike.re (Complex.exp (((inner ℝ x t : ℝ) : ℂ) * Complex.I)) ∂(m : Measure E6) :=
      fun m => (integral_re (hint m)).symm
    simp_rw [this]
    refine measurable_integral_finiteMeasure (by fun_prop) 1 fun x => ?_
    simpa [Complex.norm_exp_ofReal_mul_I] using
      Complex.abs_re_le_norm (Complex.exp (((inner ℝ x t : ℝ) : ℂ) * Complex.I))
  · have : ∀ m : FiniteMeasure E6, RCLike.im (charFun (m : Measure E6) t) =
        ∫ x, RCLike.im (Complex.exp (((inner ℝ x t : ℝ) : ℂ) * Complex.I)) ∂(m : Measure E6) :=
      fun m => (integral_im (hint m)).symm
    simp_rw [this]
    refine measurable_integral_finiteMeasure (by fun_prop) 1 fun x => ?_
    simpa [Complex.norm_exp_ofReal_mul_I] using
      Complex.abs_im_le_norm (Complex.exp (((inner ℝ x t : ℝ) : ℂ) * Complex.I))

theorem charFun_mixMap (m : ℝ) (ν : ProbabilityMeasure E6) (t : E6) :
    charFun ((mixMap (m, ν) : FiniteMeasure E6) : Measure E6) t =
      (m.toNNReal : ℂ) * charFun (ν : Measure E6) (m ^ (1 / 4 : ℝ) • t) := by
  unfold mixMap
  simp only
  rw [FiniteMeasure.toMeasure_smul, charFun_apply, integral_smul_nnreal_measure,
    ← charFun_apply, FiniteMeasure.toMeasure_map]
  have : ((ν.toFiniteMeasure : FiniteMeasure E6) : Measure E6) = (ν : Measure E6) := rfl
  rw [this, charFun_map_smul, NNReal.smul_def, Complex.real_smul]

theorem integral_test_mixMap (P : Measure (ProbabilityMeasure E6)) (hP : IsISELaw P) (j : ℕ)
    (w : Fin j → E6) {m : ℝ} (hm : 0 ≤ m) :
    ∫ ν, ∏ i, charFun ((mixMap (m, ν) : FiniteMeasure E6) : Measure E6) (w i) ∂P =
      ((m ^ j * iseMomentTransform (j + 1)
        (fun i => m ^ (1 / 4 : ℝ) • (Fin.snoc w (0 : E6) : Fin (j + 1) → E6) i) : ℝ) : ℂ) := by
  have h1 : ∀ ν : ProbabilityMeasure E6, ∏ i, charFun ((mixMap (m, ν) : FiniteMeasure E6) : Measure E6) (w i) =
      ((m ^ j : ℝ) : ℂ) * ∏ i : Fin (j + 1), charFun (ν : Measure E6)
        (m ^ (1 / 4 : ℝ) • (Fin.snoc w (0 : E6) : Fin (j + 1) → E6) i) := by
    intro ν
    simp_rw [charFun_mixMap]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fin.prod_univ_castSucc]
    simp [Real.coe_toNNReal m hm, charFun_zero]
  simp_rw [h1]
  rw [integral_const_mul, hP.2 (j + 1) (by omega)
    (fun i => m ^ (1 / 4 : ℝ) • (Fin.snoc w (0 : E6) : Fin (j + 1) → E6) i)]
  push_cast
  rfl

theorem psi_integral {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun l : ℝ => Real.exp (-l) * Real.exp (-l * b)) (Set.Ioi 0) ∧
      (∫ l in Set.Ioi (0 : ℝ), Real.exp (-l) * Real.exp (-l * b)) = 1 / (1 + b) := by
  have h : ∀ l : ℝ, Real.exp (-l) * Real.exp (-l * b) = Real.exp (-(1 + b) * l) := fun l => by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  have ha : -(1 + b) < 0 := by linarith
  refine ⟨integrableOn_exp_mul_Ioi ha 0, ?_⟩
  rw [integral_exp_mul_Ioi ha, mul_zero, Real.exp_zero, neg_div_neg_eq]

theorem ae_nonneg_massLaw :
    ∀ᵐ m ∂((gaussianReal 0 1).map (fun g : ℝ => g ^ 2)), 0 ≤ m :=
  (ae_map_iff (by fun_prop) (measurableSet_Ici (a := (0 : ℝ)))).2
    (ae_of_all _ fun g => sq_nonneg g)

theorem integral_expMeasure_exp (N : ℝ) :
    ∫ x, Real.exp (-x * N ^ 2 / 12) ∂(expMeasure 1) = 1 / (1 + N ^ 2 / 12) := by
  rw [expMeasure_one_eq, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [← (psi_integral (b := N ^ 2 / 12) (by positivity)).2]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_div_assoc]

/-- One shape's contribution after mixing over the Gaussian square. -/
theorem tree_term {ι : Type*} [Fintype ι] (j : ℕ) (hcard : Fintype.card ι = 2 * j + 1)
    (N : ι → ℝ) :
    Integrable (fun m : ℝ => m ^ j * ∫ ℓ in orthant ι, (∑ A, ℓ A) * Real.exp (-(∑ A, ℓ A) ^ 2 / 2) *
        ∏ A, Real.exp (-(Real.sqrt m * ℓ A) * N A ^ 2 / 12))
      ((gaussianReal 0 1).map (fun g : ℝ => g ^ 2)) ∧
    ∫ m, m ^ j * (∫ ℓ in orthant ι, (∑ A, ℓ A) * Real.exp (-(∑ A, ℓ A) ^ 2 / 2) *
        ∏ A, Real.exp (-(Real.sqrt m * ℓ A) * N A ^ 2 / 12))
      ∂((gaussianReal 0 1).map (fun g : ℝ => g ^ 2)) = ∏ A, 1 / (1 + N A ^ 2 / 12) := by
  set μm := (gaussianReal 0 1).map (fun g : ℝ => g ^ 2) with hμm
  set red := (volume.restrict (orthant ι)).withDensity treeDens with hred
  set G : (ι → ℝ) → ℝ := fun x => ∏ A, Real.exp (-(x A) * N A ^ 2 / 12) with hG
  have hscale : Measurable (fun p : ℝ × (ι → ℝ) => fun A => Real.sqrt p.1 * p.2 A) := by
    fun_prop
  have hGm : Measurable G := by simp only [hG]; fun_prop
  have hmap := map_scale_eq_pi (ι := ι) j hcard
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : ι => expMeasure 1), x ∈ orthant ι := by
    rw [pi_expMeasure_eq]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_orthant ι))
  have hGi : Integrable G (Measure.pi fun _ : ι => expMeasure 1) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hGm.aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun A _ => (Real.exp_pos _).le)]
    refine Finset.prod_le_one₀ (fun A _ => (Real.exp_pos _).le) fun A _ => ?_
    rw [Real.exp_le_one_iff, neg_mul, neg_div]
    have h0 : (0 : ℝ) < x A := hx A (Set.mem_univ A)
    exact neg_nonpos.2 (div_nonneg (mul_nonneg h0.le (sq_nonneg _)) (by norm_num))
  have hGρ : Integrable (G ∘ fun p : ℝ × (ι → ℝ) => fun A => Real.sqrt p.1 * p.2 A)
      ((μm.prod red).withDensity fun p => ENNReal.ofReal (p.1 ^ j)) :=
    (integrable_map_measure hGm.aestronglyMeasurable hscale.aemeasurable).1
      (by rw [hmap]; exact hGi)
  have hwm : Measurable fun p : ℝ × (ι → ℝ) => ENNReal.ofReal (p.1 ^ j) := by fun_prop
  have hlt : ∀ᵐ p ∂(μm.prod red), ENNReal.ofReal (p.1 ^ j) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hρ := (integrable_withDensity_iff_integrable_smul' hwm hlt).1 hGρ
  have hnn : ∀ᵐ p ∂(μm.prod red), 0 ≤ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_nonneg_massLaw
  have hint2 : Integrable (fun p : ℝ × (ι → ℝ) =>
      p.1 ^ j * G (fun A => Real.sqrt p.1 * p.2 A)) (μm.prod red) := by
    refine hρ.congr ?_
    filter_upwards [hnn] with p hp
    simp only [smul_eq_mul, Function.comp_apply]
    rw [ENNReal.toReal_ofReal (pow_nonneg hp j)]
  have hΨ : ∀ m : ℝ, m ^ j * (∫ ℓ in orthant ι, (∑ A, ℓ A) * Real.exp (-(∑ A, ℓ A) ^ 2 / 2) *
        ∏ A, Real.exp (-(Real.sqrt m * ℓ A) * N A ^ 2 / 12)) =
      ∫ ℓ, m ^ j * G (fun A => Real.sqrt m * ℓ A) ∂red := by
    intro m
    rw [integral_const_mul, hred, integral_withDensity_eq_integral_toReal_smul measurable_treeDens
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    refine setIntegral_congr_fun (measurableSet_orthant ι) fun ℓ hℓ => ?_
    simp only [smul_eq_mul, treeDens, hG]
    rw [ENNReal.toReal_ofReal (mul_nonneg
      (Finset.sum_nonneg fun A _ => (show (0 : ℝ) < ℓ A from hℓ A (Set.mem_univ A)).le)
      (Real.exp_pos _).le)]
  refine ⟨?_, ?_⟩
  · exact (hint2.integral_prod_left).congr (ae_of_all _ fun m => (hΨ m).symm)
  · calc ∫ m, m ^ j * (∫ ℓ in orthant ι, (∑ A, ℓ A) * Real.exp (-(∑ A, ℓ A) ^ 2 / 2) *
            ∏ A, Real.exp (-(Real.sqrt m * ℓ A) * N A ^ 2 / 12)) ∂μm
        = ∫ m, ∫ ℓ, m ^ j * G (fun A => Real.sqrt m * ℓ A) ∂red ∂μm :=
          integral_congr_ae (ae_of_all _ hΨ)
      _ = ∫ p, p.1 ^ j * G (fun A => Real.sqrt p.1 * p.2 A) ∂(μm.prod red) :=
          (integral_prod _ hint2).symm
      _ = ∫ p, (ENNReal.ofReal (p.1 ^ j)).toReal •
            G (fun A => Real.sqrt p.1 * p.2 A) ∂(μm.prod red) := by
          refine integral_congr_ae ?_
          filter_upwards [hnn] with p hp
          simp only [smul_eq_mul]
          rw [ENNReal.toReal_ofReal (pow_nonneg hp j)]
      _ = ∫ p, G (fun A => Real.sqrt p.1 * p.2 A)
            ∂((μm.prod red).withDensity fun p => ENNReal.ofReal (p.1 ^ j)) :=
          (integral_withDensity_eq_integral_toReal_smul hwm hlt _).symm
      _ = ∫ x, G x ∂(Measure.pi fun _ : ι => expMeasure 1) := by
          rw [← hmap, integral_map hscale.aemeasurable hGm.aestronglyMeasurable]
      _ = ∏ A, ∫ x, Real.exp (-x * N A ^ 2 / 12) ∂(expMeasure 1) :=
          integral_fintype_prod_eq_prod (f := fun A x => Real.exp (-x * N A ^ 2 / 12))
      _ = ∏ A, 1 / (1 + N A ^ 2 / 12) :=
          Finset.prod_congr rfl fun A _ => integral_expMeasure_exp (N A)

theorem card_tree {j : ℕ} (T : ↥(trivalentTrees j)) : Fintype.card ↥T.1 = 2 * j + 1 := by
  have h := T.2
  simp only [trivalentTrees, binaryHierarchies, Finset.mem_filter] at h
  rw [Fintype.card_coe, h.2.2.2.2.2]
  omega

theorem weight_expand (j : ℕ) (w : Fin j → E6) (u : Fin (j + 2) → E6)
    (hu : ∀ i : Fin (j + 1), u i.succ = (Fin.snoc w (0 : E6) : Fin (j + 1) → E6) i)
    {m : ℝ} (hm : 0 ≤ m) :
    m ^ j * iseMomentTransform (j + 1)
        (fun i => m ^ (1 / 4 : ℝ) • (Fin.snoc w (0 : E6) : Fin (j + 1) → E6) i) =
      ∑ T : ↥(trivalentTrees j), m ^ j * ∫ ℓ in orthant ↥T.1,
        (∑ A, ℓ A) * Real.exp (-(∑ A, ℓ A) ^ 2 / 2) *
          ∏ A, Real.exp (-(Real.sqrt m * ℓ A) * ‖trivalentEdgeFrequency u T A‖ ^ 2 / 12) := by
  have hc : (m ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt m := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm]
    norm_num
  have hc0 : 0 ≤ m ^ (1 / 4 : ℝ) := Real.rpow_nonneg hm _
  unfold iseMomentTransform
  rw [Finset.mul_sum, ← Finset.sum_coe_sort (binaryHierarchies (j + 1))]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  refine setIntegral_congr_fun (measurableSet_orthant _) fun ℓ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun A _ => ?_
  congr 1
  have h1 : ∑ i ∈ (A : Finset (Fin (j + 1))),
      m ^ (1 / 4 : ℝ) • (Fin.snoc w (0 : E6) : Fin (j + 1) → E6) i =
        m ^ (1 / 4 : ℝ) • trivalentEdgeFrequency u T A := by
    unfold trivalentEdgeFrequency
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hu]
  rw [h1, norm_smul, mul_pow, Real.norm_of_nonneg hc0, hc]
  ring

end Auxiliary791

/-- The Gaussian and ISE are integrated against their product law. The mixed edge-length measure is
the product of mean-one exponential laws. -/
theorem gaussian_square_scaled_ise_tree_moment_transforms
    (P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)))) (hP : IsISELaw P) :
    let E := EuclideanSpace ℝ (Fin 6)
    let massLaw := (gaussianReal 0 1).map (fun g => g ^ 2)
    let mixed := (massLaw.prod P).map (fun p : ℝ × ProbabilityMeasure E =>
      p.1.toNNReal • p.2.toFiniteMeasure.map (fun x => p.1 ^ (1 / 4 : ℝ) • x))
    (∀ (j : ℕ) (T : ↥(trivalentTrees j)),
      let lengths := Set.pi Set.univ (fun _ : ↥T.1 => Set.Ioi (0 : ℝ))
      let reduced := (volume.restrict lengths).withDensity (fun ℓ =>
        ENNReal.ofReal ((∑ A, ℓ A) * Real.exp (-(∑ A, ℓ A) ^ 2 / 2)))
      let scale := fun p : ℝ × (↥T.1 → ℝ) => fun A => Real.sqrt p.1 * p.2 A
      (((massLaw.prod reduced).withDensity (fun p => ENNReal.ofReal (p.1 ^ j))).map scale) =
        Measure.pi (fun _ : ↥T.1 => expMeasure 1)) ∧
    (∀ w : E,
      IntegrableOn (fun l : ℝ => Real.exp (-l) * Real.exp (-l * ‖w‖ ^ 2 / 12)) (Set.Ioi 0) ∧
      (∫ l in Set.Ioi (0 : ℝ), Real.exp (-l) * Real.exp (-l * ‖w‖ ^ 2 / 12)) = profilePsi w) ∧
    ∀ (j : ℕ) (w : Fin j → E), 1 ≤ j →
      let u := Fin.cons (-∑ i, w i) (Fin.snoc w 0)
      let test := fun m : FiniteMeasure E => ∏ i, charFun (m : Measure E) (w i)
      Integrable test mixed ∧
      ∫ m, test m ∂mixed =
        ((∑ T : ↥(trivalentTrees j), ∏ A : ↥T.1,
          profilePsi (trivalentEdgeFrequency u T A) : ℝ) : ℂ) := by
  intro E massLaw mixed
  refine ⟨?_, ?_, ?_⟩
  · intro j T lengths reduced scale
    exact Auxiliary791.map_scale_eq_pi j (Auxiliary791.card_tree T)
  · intro w
    have h := Auxiliary791.psi_integral (b := ‖w‖ ^ 2 / 12) (by positivity)
    simp_rw [mul_div_assoc]
    exact ⟨h.1, h.2.trans rfl⟩
  · intro j w _ u test
    have hP1 : IsProbabilityMeasure P := hP.1
    have hmT : Measurable test :=
      Finset.measurable_fun_prod _ fun i _ => Auxiliary791.measurable_charFun_finiteMeasure (w i)
    have hΦ := Auxiliary791.measurable_mixMap
    have hb : ∀ p : ℝ × ProbabilityMeasure E, ‖test (Auxiliary791.mixMap p)‖ ≤ (p.1.toNNReal : ℝ) ^ j := by
      intro p
      show ‖∏ i, charFun ((Auxiliary791.mixMap (p.1, p.2) : FiniteMeasure E) : Measure E) (w i)‖ ≤ _
      rw [norm_prod]
      calc ∏ i, ‖charFun ((Auxiliary791.mixMap (p.1, p.2) : FiniteMeasure E) : Measure E) (w i)‖
          ≤ ∏ _i : Fin j, (p.1.toNNReal : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
            rw [Auxiliary791.charFun_mixMap, norm_mul]
            calc ‖((p.1.toNNReal : ℝ≥0) : ℂ)‖ * ‖charFun (p.2 : Measure E) _‖
                ≤ (p.1.toNNReal : ℝ) * 1 :=
                  mul_le_mul (le_of_eq (Complex.norm_of_nonneg (NNReal.coe_nonneg _))) (norm_charFun_le_one _) (norm_nonneg _) (by positivity)
              _ = _ := mul_one _
        _ = _ := by simp
    have hmom : Integrable (fun g : ℝ => (g ^ 2) ^ j) (gaussianReal 0 1) := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := 1) ((2 * j : ℕ) : ℝ≥0)).integrable_norm_pow'
      simpa [pow_mul, sq_abs] using h
    have hbm : Integrable (fun m : ℝ => (m.toNNReal : ℝ) ^ j) massLaw := by
      refine (integrable_map_measure (by fun_prop) (by fun_prop)).2 ?_
      refine hmom.congr (ae_of_all _ fun g => ?_)
      simp only [Function.comp_apply, Real.coe_toNNReal _ (sq_nonneg g)]
    have hbi : Integrable (fun p : ℝ × ProbabilityMeasure E => (p.1.toNNReal : ℝ) ^ j)
        (massLaw.prod P) := hbm.comp_fst P
    have hint : Integrable (test ∘ Auxiliary791.mixMap) (massLaw.prod P) :=
      Integrable.mono' hbi (hmT.comp hΦ).aestronglyMeasurable (ae_of_all _ hb)
    refine ⟨(integrable_map_measure hmT.aestronglyMeasurable hΦ.aemeasurable).2 hint, ?_⟩
    have hu : ∀ i : Fin (j + 1), u i.succ = (Fin.snoc w (0 : E) : Fin (j + 1) → E) i :=
      fun i => Fin.cons_succ _ _ i
    have hfun : ∀ m : ℝ, 0 ≤ m → ∫ ν, (test ∘ Auxiliary791.mixMap) (m, ν) ∂P =
        ((∑ T : ↥(trivalentTrees j), m ^ j * ∫ ℓ in Auxiliary791.orthant ↥T.1,
          (∑ A, ℓ A) * Real.exp (-(∑ A, ℓ A) ^ 2 / 2) *
            ∏ A, Real.exp (-(Real.sqrt m * ℓ A) *
              ‖trivalentEdgeFrequency u T A‖ ^ 2 / 12) : ℝ) : ℂ) := by
      intro m hm
      show ∫ ν, ∏ i, charFun ((Auxiliary791.mixMap (m, ν) : FiniteMeasure E) : Measure E) (w i) ∂P = _
      rw [Auxiliary791.integral_test_mixMap P hP j w hm, Auxiliary791.weight_expand j w u hu hm]
    have htree := fun T : ↥(trivalentTrees j) =>
      Auxiliary791.tree_term j (Auxiliary791.card_tree T) (fun A => ‖trivalentEdgeFrequency u T A‖)
    change ∫ m, test m ∂((massLaw.prod P).map Auxiliary791.mixMap) = _
    rw [integral_map hΦ.aemeasurable hmT.aestronglyMeasurable]
    refine (integral_prod (test ∘ Auxiliary791.mixMap) hint).trans ?_
    rw [integral_congr_ae (Auxiliary791.ae_nonneg_massLaw.mono fun m hm => hfun m hm),
      integral_complex_ofReal, integral_finsetSum _ fun T _ => (htree T).1]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [(htree T).2]
    exact Finset.prod_congr rfl fun A _ => rfl

end Z6
