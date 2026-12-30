module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9

/-!
# Finite coefficient calculation for the clock resolvent

clk:finite-coefficients
-/

public section

open MeasureTheory
open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped NNReal ENNReal Topology ContDiff

namespace Z6
namespace Auxiliary718

/-- The open parameter box on which `1 + z r` is nonzero. -/
private def box : Set (ℝ × ℝ) := {p | |p.1| < 2 ∧ |p.2| < 1 / 2}

private lemma isOpen_box : IsOpen box := by
  unfold box
  exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

private lemma box_ne {p : ℝ × ℝ} (hp : p ∈ box) : 1 + p.2 * p.1 ≠ 0 := by
  obtain ⟨h1, h2⟩ := hp
  have hlt : |p.2 * p.1| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg p.1, abs_nonneg p.2]
  intro h
  have e : p.2 * p.1 = -1 := by linarith
  rw [e] at hlt
  norm_num at hlt

private lemma cd_inv (φ : ℝ × ℝ → MvPowerSeries (Fin 2) ℝ)
    (hφ : ∀ a, ContDiffOn ℝ ∞ (fun p => MvPowerSeries.coeff a (φ p)) box)
    (h0 : ∀ p ∈ box, MvPowerSeries.constantCoeff (φ p) ≠ 0) :
    ∀ a, ContDiffOn ℝ ∞ (fun p => MvPowerSeries.coeff a (φ p)⁻¹) box := by
  intro a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    have hfun : (fun p => MvPowerSeries.coeff a (φ p)⁻¹) = fun p =>
        if a = 0 then (MvPowerSeries.constantCoeff (φ p))⁻¹
        else -(MvPowerSeries.constantCoeff (φ p))⁻¹ *
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal a, if x.2 < a then
            MvPowerSeries.coeff x.1 (φ p) * MvPowerSeries.coeff x.2 (φ p)⁻¹ else 0 := by
      funext p; exact MvPowerSeries.coeff_inv a (φ p)
    have hc : ContDiffOn ℝ ∞ (fun p => MvPowerSeries.constantCoeff (φ p)) box := by
      simpa only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using hφ 0
    have hci := hc.inv h0
    rw [hfun]
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte]; exact hci
    · simp only [ha, ↓reduceIte]
      refine hci.neg.mul (ContDiffOn.sum fun x _ => ?_)
      by_cases hx : x.2 < a
      · simp only [hx, ↓reduceIte]; exact (hφ x.1).mul (ih x.2 hx)
      · simp only [hx, ↓reduceIte]; exact contDiffOn_const

private lemma cd_add {φ ψ : ℝ × ℝ → MvPowerSeries (Fin 2) ℝ}
    (hφ : ∀ a, ContDiffOn ℝ ∞ (fun p => MvPowerSeries.coeff a (φ p)) box)
    (hψ : ∀ a, ContDiffOn ℝ ∞ (fun p => MvPowerSeries.coeff a (ψ p)) box) :
    ∀ a, ContDiffOn ℝ ∞ (fun p => MvPowerSeries.coeff a (φ p + ψ p)) box := by
  intro a
  simpa only [map_add] using (hφ a).add (hψ a)

private lemma cd_mul {φ ψ : ℝ × ℝ → MvPowerSeries (Fin 2) ℝ}
    (hφ : ∀ a, ContDiffOn ℝ ∞ (fun p => MvPowerSeries.coeff a (φ p)) box)
    (hψ : ∀ a, ContDiffOn ℝ ∞ (fun p => MvPowerSeries.coeff a (ψ p)) box) :
    ∀ a, ContDiffOn ℝ ∞ (fun p => MvPowerSeries.coeff a (φ p * ψ p)) box := by
  intro a
  simp only [MvPowerSeries.coeff_mul]
  exact ContDiffOn.sum fun x _ => (hφ x.1).mul (hψ x.2)

private lemma cd_sub' {φ ψ : ℝ × ℝ → MvPowerSeries (Fin 2) ℝ}
    (hφ : ∀ a, ContDiffOn ℝ ∞ (fun p => MvPowerSeries.coeff a (φ p)) box)
    (hψ : ∀ a, ContDiffOn ℝ ∞ (fun p => MvPowerSeries.coeff a (ψ p)) box) :
    ∀ a, ContDiffOn ℝ ∞ (fun p => MvPowerSeries.coeff a (φ p - ψ p)) box := by
  intro a
  simpa only [map_sub] using (hφ a).sub (hψ a)

private lemma cd_C {c : ℝ × ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c box) :
    ∀ a, ContDiffOn ℝ ∞ (fun p => MvPowerSeries.coeff a
      (MvPowerSeries.C (c p) : MvPowerSeries (Fin 2) ℝ)) box := by
  intro a
  simp only [MvPowerSeries.coeff_C]
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]; exact hc
  · simp only [ha, ↓reduceIte]; exact contDiffOn_const

private lemma cd_const (ψ : MvPowerSeries (Fin 2) ℝ) :
    ∀ a, ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ => MvPowerSeries.coeff a ψ) box :=
  fun _ => contDiffOn_const

private lemma cd_pow {φ : ℝ × ℝ → MvPowerSeries (Fin 2) ℝ}
    (hφ : ∀ a, ContDiffOn ℝ ∞ (fun p => MvPowerSeries.coeff a (φ p)) box) (k : ℕ) :
    ∀ a, ContDiffOn ℝ ∞ (fun p => MvPowerSeries.coeff a (φ p ^ k)) box := by
  induction k with
  | zero => intro a; simpa only [pow_zero] using cd_const 1 a
  | succ k ih => intro a; simp only [pow_succ]; exact cd_mul ih hφ a

private lemma markingSeries_eq (r : ℝ) :
    (clockMarkingSeries r : MvPowerSeries (Fin 2) ℝ) = 1 + MvPowerSeries.C r * MvPowerSeries.X 0 +
      MvPowerSeries.C (clockMarkWeight 2 r / 2) * MvPowerSeries.X 0 ^ 2 := by
  simp [clockMarkingSeries]

private lemma shiftSeries_eq (n z : ℝ) :
    (clockShiftSeries n z : MvPowerSeries (Fin 2) ℝ) = MvPowerSeries.C z -
      MvPowerSeries.C (1 - z / n) * MvPowerSeries.X 1 -
      MvPowerSeries.C ((1 - z / n) / (2 * n)) * MvPowerSeries.X 1 ^ 2 := by
  simp [clockShiftSeries]

private lemma markWeight_two (r : ℝ) : clockMarkWeight 2 r = r + 2 * r ^ 2 := by
  simp [clockMarkWeight]

private lemma cd_resolvent (n : ℝ) (a : Fin 2 →₀ ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (clockFiniteResolvent n p.2 p.1 :
      MvPolynomial (Fin 2) ℝ).coeff a) box := by
  have hA : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
      MvPowerSeries.coeff a (clockMarkingSeries p.1 : MvPowerSeries (Fin 2) ℝ)) box := by
    have h := cd_add (cd_add (cd_const 1) (cd_mul (cd_C (c := fun p : ℝ × ℝ => p.1)
      (by fun_prop)) (cd_const (MvPowerSeries.X 0))))
      (cd_mul (cd_C (c := fun p : ℝ × ℝ => clockMarkWeight 2 p.1 / 2) (by
        simp only [markWeight_two]; fun_prop)) (cd_pow (cd_const (MvPowerSeries.X 0)) 2))
    simpa only [markingSeries_eq] using h
  have hS : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
      MvPowerSeries.coeff a (clockShiftSeries n p.2 : MvPowerSeries (Fin 2) ℝ)) box := by
    have h := cd_sub' (cd_sub' (cd_C (c := fun p : ℝ × ℝ => p.2) (by fun_prop))
      (cd_mul (cd_C (c := fun p : ℝ × ℝ => 1 - p.2 / n) (by fun_prop))
        (cd_const (MvPowerSeries.X 1))))
      (cd_mul (cd_C (c := fun p : ℝ × ℝ => (1 - p.2 / n) / (2 * n)) (by fun_prop))
        (cd_pow (cd_const (MvPowerSeries.X 1)) 2))
    simpa only [shiftSeries_eq] using h
  have hAi := cd_inv _ hA (fun p _ => by simp [markingSeries_eq])
  have hB := cd_add hAi (cd_mul (cd_C (c := fun p : ℝ × ℝ => p.1) (by fun_prop)) hS)
  have hBi := cd_inv _ hB (fun p hp => by
    have := box_ne hp
    simpa [markingSeries_eq, shiftSeries_eq, mul_comm] using this)
  by_cases ha : a.degree < 3
  · have := hBi a
    simpa [clockFiniteResolvent, MvPowerSeries.coeff_truncTotal _ ha] using this
  · have h0 : ∀ p : ℝ × ℝ, (clockFiniteResolvent n p.2 p.1 :
        MvPolynomial (Fin 2) ℝ).coeff a = 0 := fun p => by
      unfold clockFiniteResolvent
      exact MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp ha)
    simp only [h0]
    exact contDiffOn_const

private lemma exists_partial (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ ∞ F box) (m : ℕ) :
    ∃ G : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ G box ∧
      ∀ r z, (r, z) ∈ box → iteratedDeriv m (fun z => F (r, z)) z = G (r, z) := by
  induction m with
  | zero => exact ⟨F, hF, fun r z _ => by simp⟩
  | succ m ih =>
    obtain ⟨G, hG, hGe⟩ := ih
    refine ⟨fun p => fderiv ℝ G p (0, 1), ?_, ?_⟩
    · have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ G y) box :=
        hG.fderiv_of_isOpen isOpen_box (by simp)
      exact h1.clm_apply contDiffOn_const
    · intro r z hz
      have hopen : IsOpen {z' : ℝ | (r, z') ∈ box} :=
        isOpen_box.preimage (by fun_prop)
      have hev : (iteratedDeriv m (fun z => F (r, z))) =ᶠ[nhds z] fun z' => G (r, z') := by
        filter_upwards [hopen.mem_nhds hz] with z' hz'
        exact hGe r z' hz'
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hd : DifferentiableAt ℝ G (r, z) :=
        (hG.differentiableOn (by simp)).differentiableAt (isOpen_box.mem_nhds hz)
      have h2 : HasDerivAt (fun z' : ℝ => ((r, z') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) z :=
        (hasDerivAt_const z r).prodMk (hasDerivAt_id z)
      exact (hd.hasFDerivAt.comp_hasDerivAt z h2).deriv

private lemma lip_of_zero (g : ℝ → ℝ) (hg : ContDiffOn ℝ ∞ g (Set.Ioo (-2) 2)) (h0 : g 0 = 0) :
    ∃ K : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) 1, |g r| ≤ K * r := by
  have hc : ContinuousOn (deriv g) (Set.Ioo (-2) 2) :=
    hg.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-2) 2 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.mono hsub)
  refine ⟨K, fun r hr => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Set.Icc (0 : ℝ) 1) (C := K)
    (fun x hx => (hg.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub hx))) hK (convex_Icc 0 1) (x := 0) (y := r)
    ⟨le_rfl, zero_le_one⟩ hr
  simpa [h0, abs_of_nonneg hr.1] using this

private lemma resolvent_zero (n z : ℝ) :
    (clockFiniteResolvent n z 0 : MvPolynomial (Fin 2) ℝ) =
      MvPowerSeries.truncTotal 3 (1 : MvPowerSeries (Fin 2) ℝ) := by
  simp [clockFiniteResolvent, markingSeries_eq, markWeight_two]

/-- Key regularity: the filtered coefficient is `O(r)` and measurable-friendly. -/
private lemma filtered_coeff (n : ℝ) (a : Fin 2 →₀ ℕ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Set.Ioo (-2) 2) ∧
      (∀ r : ℝ, |r| < 2 → iteratedDeriv m
        (fun z => (clockFiniteResolvent n z r : MvPolynomial (Fin 2) ℝ).coeff a) (1 / 4) = g r) ∧
      ∃ K : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) 1, |g r| ≤ K * r := by
  obtain ⟨G, hG, hGe⟩ := exists_partial _ (cd_resolvent n a) m
  have hmem : ∀ r : ℝ, |r| < 2 → ((r, (1 / 4 : ℝ)) : ℝ × ℝ) ∈ box := fun r hr => by
    refine ⟨hr, ?_⟩
    simp only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num
  have hgc : ContDiffOn ℝ ∞ (fun r : ℝ => G (r, 1 / 4)) (Set.Ioo (-2) 2) := by
    refine hG.comp (by fun_prop : ContDiffOn ℝ ∞ (fun r : ℝ => ((r, (1 / 4 : ℝ)) : ℝ × ℝ)) _) ?_
    intro r hr
    exact hmem r (abs_lt.mpr ⟨hr.1, hr.2⟩)
  have he : ∀ r : ℝ, |r| < 2 → iteratedDeriv m
        (fun z => (clockFiniteResolvent n z r : MvPolynomial (Fin 2) ℝ).coeff a) (1 / 4) =
        G (r, 1 / 4) := fun r hr => hGe r (1 / 4) (hmem r hr)
  refine ⟨fun r => G (r, 1 / 4), hgc, he, ?_⟩
  refine lip_of_zero _ hgc ?_
  rw [← he 0 (by norm_num)]
  have : (fun z => (clockFiniteResolvent n z 0 : MvPolynomial (Fin 2) ℝ).coeff a) =
      fun _ => (MvPowerSeries.truncTotal 3 (1 : MvPowerSeries (Fin 2) ℝ)).coeff a := by
    funext z; rw [resolvent_zero]
  rw [this, iteratedDeriv_const]
  simp [Nat.pos_iff_ne_zero.mp hm]

private lemma markingSeries_sum (r : ℝ) :
    (clockMarkingSeries r : MvPowerSeries (Fin 2) ℝ) = ∑ c : Fin 3,
      MvPowerSeries.C (clockMarkWeight c r / (c.val.factorial : ℝ)) *
        MvPowerSeries.X (0 : Fin 2) ^ c.val := by
  rw [markingSeries_eq, Fin.sum_univ_three]
  simp only [clockMarkWeight]
  simp

private lemma coeff_marking_pow (r : ℝ) (l i : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i)
      ((clockMarkingSeries r : MvPowerSeries (Fin 2) ℝ) ^ (l + 1)) =
      ∑ a ∈ (Finset.univ.filter fun a : Fin (l + 1) → Fin 3 => (∑ k, (a k).val) = i),
        ∏ k, clockMarkWeight (a k) r / ((a k).val.factorial : ℝ) := by
  rw [markingSeries_sum, ← Fin.prod_const (l + 1), Finset.prod_univ_sum, map_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr (by simp) fun a _ => ?_
  have e : ∏ k : Fin (l + 1), (MvPowerSeries.C (clockMarkWeight (a k) r / ((a k).val.factorial : ℝ)) *
      MvPowerSeries.X (0 : Fin 2) ^ (a k).val : MvPowerSeries (Fin 2) ℝ) =
      MvPowerSeries.C (∏ k, clockMarkWeight (a k) r / ((a k).val.factorial : ℝ)) *
        MvPowerSeries.X (0 : Fin 2) ^ (∑ k, (a k).val) := by
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  rw [e, MvPowerSeries.coeff_C_mul, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
  by_cases h : (∑ k, (a k).val) = i
  · simp [h]
  · have : Finsupp.single (0 : Fin 2) (∑ k, (a k).val) ≠ Finsupp.single (0 : Fin 2) i :=
      fun hh => h (Finsupp.single_injective (0 : Fin 2) hh)
    simp [h, Ne.symm this]

private lemma geom_model (A S : MvPowerSeries (Fin 2) ℝ) (r : ℝ)
    (hA : MvPowerSeries.constantCoeff A ≠ 0)
    (hB : MvPowerSeries.constantCoeff (A⁻¹ + MvPowerSeries.C r * S) ≠ 0) (l : ℕ) :
    ∑ k ∈ Finset.range l, (-MvPowerSeries.C r * S * A) ^ k * A +
      (-MvPowerSeries.C r * S * A) ^ l * (A⁻¹ + MvPowerSeries.C r * S)⁻¹ =
      (A⁻¹ + MvPowerSeries.C r * S)⁻¹ := by
  set B := A⁻¹ + MvPowerSeries.C r * S with hBdef
  set u := -MvPowerSeries.C r * S * A with hu
  have hAA : A⁻¹ * A = 1 := MvPowerSeries.inv_mul_cancel A hA
  have hBR : B * B⁻¹ = 1 := MvPowerSeries.mul_inv_cancel B hB
  have hBA : B * A = 1 - u := by
    rw [hBdef, hu, add_mul, hAA]; ring
  have key : B * (∑ k ∈ Finset.range l, u ^ k * A + u ^ l * B⁻¹) = 1 := by
    rw [mul_add, Finset.mul_sum]
    have h1 : ∀ k ∈ Finset.range l, B * (u ^ k * A) = u ^ k * (1 - u) := by
      intro k _
      rw [← hBA]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    have h2 : B * (u ^ l * B⁻¹) = u ^ l := by
      calc B * (u ^ l * B⁻¹) = u ^ l * (B * B⁻¹) := by ring
        _ = u ^ l := by rw [hBR, mul_one]
    rw [h2]
    have := geom_sum_mul_neg u l
    rw [this]; ring
  calc _ = B⁻¹ * (B * (∑ k ∈ Finset.range l, u ^ k * A + u ^ l * B⁻¹)) := by
        rw [← mul_assoc, mul_comm B⁻¹ B, hBR, one_mul]
    _ = B⁻¹ := by rw [key, mul_one]

private lemma clockTest_identity (n z z' : ℝ) (hn : n ≠ 0) (N : ℕ) :
    clockTest n z N * Real.exp (z' * (N : ℝ) / n) =
      clockTest n (n * (1 - (1 - z / n) * Real.exp (z' / n))) N := by
  have h1 : Real.exp (z' * (N : ℝ) / n) = Real.exp (z' / n) ^ N := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : 1 - n * (1 - (1 - z / n) * Real.exp (z' / n)) / n = (1 - z / n) * Real.exp (z' / n) := by
    field_simp; ring
  simp only [clockTest, RCLike.ofReal_real_eq_id, id_eq]
  rw [h1, h2, mul_pow]

private lemma shift_identity (n z : ℝ) :
    (1 - MvPowerSeries.C n⁻¹ * (clockShiftSeries n z : MvPowerSeries (Fin 2) ℝ)) =
      MvPowerSeries.C (1 - z / n) * (1 + MvPowerSeries.C n⁻¹ * MvPowerSeries.X (R := ℝ) (1 : Fin 2) +
        MvPowerSeries.C (1 / (2 * n ^ 2)) * MvPowerSeries.X (R := ℝ) (1 : Fin 2) ^ 2) := by
  rw [shiftSeries_eq]
  have e1 : (MvPowerSeries.C (1 - z / n) : MvPowerSeries (Fin 2) ℝ) =
      1 - MvPowerSeries.C z * MvPowerSeries.C n⁻¹ := by
    rw [map_sub, map_one, div_eq_mul_inv, map_mul]
  have e2 : (MvPowerSeries.C ((1 - z / n) / (2 * n)) : MvPowerSeries (Fin 2) ℝ) =
      (1 - MvPowerSeries.C z * MvPowerSeries.C n⁻¹) * (MvPowerSeries.C 2⁻¹ * MvPowerSeries.C n⁻¹) := by
    rw [div_eq_mul_inv, map_mul, e1, mul_inv, map_mul]
  have e3 : (MvPowerSeries.C (1 / (2 * n ^ 2)) : MvPowerSeries (Fin 2) ℝ) =
      MvPowerSeries.C 2⁻¹ * MvPowerSeries.C n⁻¹ * MvPowerSeries.C n⁻¹ := by
    rw [← map_mul, ← map_mul]
    congr 1
    rw [one_div, mul_inv, ← inv_pow]
    ring
  rw [e1, e2, e3]
  ring

private lemma radial_ae_mem : ∀ᵐ r ∂clockRadialMeasure, r ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold clockRadialMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

private instance radial_fin : IsFiniteMeasure clockRadialMeasure := by
  unfold clockRadialMeasure
  apply isFiniteMeasure_withDensity_ofReal
  exact (((by fun_prop : Continuous fun r : ℝ => 3 * (1 - r) ^ 2).integrableOn_Icc
    (a := 0) (b := 1)).mono_set Set.Ioo_subset_Icc_self).hasFiniteIntegral

private lemma psi_pos (w : EuclideanSpace ℝ (Fin 6)) : 0 < profilePsi w := by
  unfold profilePsi; positivity

private lemma psi_le_one (w : EuclideanSpace ℝ (Fin 6)) : profilePsi w ≤ 1 := by
  unfold profilePsi
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg ‖w‖]

end Auxiliary718

end Z6

end
