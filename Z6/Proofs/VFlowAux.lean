/-
Parts of this file are adapted, with changes, from:
* PercLib/Percolation/Bond/SubcriticalAnalyticity.lean
  Copyright (c) 2026 PercLib contributors. Apache License 2.0.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Bridge.Law
import Z6.Bridge.Moments
import Z6.Bridge.Critical
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.SubcriticalAnalyticity

/-!
# Analytic extensions of the root-cluster moments up to the origin

PercLib proves that the cluster-size moments of a transitive finite-range model are real analytic on
the open interval `(0, β_c)`. The evolution equation of `v` is stated on `[0, β_c)` with one-sided
derivatives at the origin, so this file proves the same statement at the centre `β = 0` as well: for
every `β ≥ 0` below criticality there is a real function that is analytic at every point of `[0, b)`
(some `b > β` below criticality) and agrees with the moment there.
-/

public section

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary822

theorem analyticAt_re_tsum_Ico {ι : Type*} (size : ι → ℕ)
    (F : ι → ℂ → ℂ) (p : ℝ → ι → ℝ) (w : ι → ℝ) (m : ℕ)
    {b R α C K : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hw : ∀ i, |w i| ≤ K * ((size i : ℝ) + 1) ^ m)
    (hF : ∀ i, Differentiable ℂ (F i))
    (hp : ∀ u ∈ Ico 0 b, Summable (p u) ∧ ∀ i, 0 ≤ p u i)
    (hmass : ∀ u ∈ Ico 0 b, ∀ n,
      (∑' i : {i // size i = n}, p u i) ≤ C * Real.exp (-α * n))
    (hbound : ∀ i z u, u ∈ Ico 0 b → ‖z‖ ≤ u →
      ‖F i z‖ ≤ Real.exp ((u - z.re) * R * size i) * p u i) :
    ∀ β ∈ Ico 0 b, AnalyticAt ℝ (fun β : ℝ => (∑' i, (w i : ℂ) * F i β).re) β := by
  intro β hβ
  let δ := min ((b - β) / 2) (α / (4 * (R + 1)))
  have hδ : 0 < δ := lt_min (by linarith [hβ.2]) (by positivity)
  have hδβ : δ ≤ (b - β) / 2 := min_le_left _ _
  have hδR : δ ≤ α / (4 * (R + 1)) := min_le_right _ _
  have hε : 2 * δ * R < α := by
    have h := (le_div_iff₀ (show 0 < 4 * (R + 1) by positivity)).mp hδR
    nlinarith
  let u := β + δ
  have hu : u ∈ Ico 0 b := ⟨by dsimp [u]; linarith [hβ.1], by dsimp [u]; linarith [hβ.2]⟩
  obtain ⟨hpu, hp₀⟩ := hp u hu
  have hs := PercLib.Percolation.Bond.summable_pow_mul_exp_mul_of_size_mass_le size (p u) hpu hp₀
    hC hε (hmass u hu) m
  refine PercLib.Percolation.Bond.analyticAt_re_tsum_of_summable_majorant Metric.isOpen_ball
    (Metric.mem_ball_self hδ)
    (hs.mul_left K) (fun i => (hF i).const_mul _) ?_
  intro i z hz
  have hzδ : ‖z - (β : ℂ)‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hzNorm : ‖z‖ ≤ u := by
    calc ‖z‖ = ‖(z - (β : ℂ)) + (β : ℂ)‖ := by rw [sub_add_cancel]
         _ ≤ ‖z - (β : ℂ)‖ + ‖(β : ℂ)‖ := norm_add_le _ _
         _ ≤ u := by
           rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ.1]
           dsimp [u]
           linarith
  have hzRe : u - z.re ≤ 2 * δ := by
    have h := Complex.abs_re_le_norm (z - (β : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    have h' := (neg_le_abs (z.re - β)).trans h
    dsimp [u]
    linarith
  have hcost : Real.exp ((u - z.re) * R * size i) ≤ Real.exp (2 * δ * R * size i) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hzRe hR) (Nat.cast_nonneg _))
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (K * ((size i : ℝ) + 1) ^ m) * (Real.exp ((u - z.re) * R * size i) * p u i) :=
      mul_le_mul (hw i) (hbound i z u hu hzNorm) (norm_nonneg _) (by positivity)
    _ ≤ (K * ((size i : ℝ) + 1) ^ m) * (Real.exp (2 * δ * R * size i) * p u i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost (hp₀ i)) (by positivity)
    _ = _ := by ring

open PercLib.Percolation.Bond in
theorem ext_functional {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (hJ : ∀ u, Summable fun v => (J s(u, v) : ℝ)) {R : ℝ}
    (hR₀ : 0 ≤ R) (hR : ∀ u, ∑' v, (J s(u, v) : ℝ) ≤ R)
    {b : ℝ≥0} (hM : ∃ M : ℝ≥0, ∀ x, PercLib.Percolation.Bond.chi (PercLib.Percolation.Bond.intensityProfile J b) x ≤ M)
    (o : V) (f : Set V → ℝ) {K : ℝ} (hK : 0 ≤ K) (m : ℕ)
    (hf : ∀ A : Finset V, |f (A : Set V)| ≤ K * ((A.card : ℝ) + 1) ^ m) :
    ∃ g : ℝ → ℝ, (∀ β ∈ Ico 0 (b : ℝ), AnalyticAt ℝ g β) ∧
      ∀ u ∈ Ico 0 (b : ℝ),
        g u = ∫ ω, f (PercLib.Percolation.Bond.cluster ω o) ∂PercLib.Percolation.Bond.law (PercLib.Percolation.Bond.intensityProfile J u.toNNReal) := by
  classical
  let I := {A : Finset V // o ∈ A}
  let size : I → ℕ := fun A => A.1.card
  let w : I → ℝ := fun A => f (A.1 : Set V)
  let p : ℝ → I → ℝ := fun β A =>
    (PercLib.Percolation.Bond.law (PercLib.Percolation.Bond.intensityProfile J β.toNNReal)).real {ω | PercLib.Percolation.Bond.cluster ω o = (A.1 : Set V)}
  have hrate (A : I) := cluster_internal_boundary_intensity_le J hJ A.1 hR
  choose F hF hreal hbound using fun A : I =>
    exists_differentiable_clusterProbability J A.1 A.2 (hrate A).1
  obtain ⟨α, C, hα, hC, htail⟩ := exists_uniform_real_cluster_tail J b o hM
  have hp (u : ℝ) : Summable (p u) ∧ ∀ A, 0 ≤ p u A :=
    ⟨(summable_real_clusterMass_and_size_le (PercLib.Percolation.Bond.intensityProfile J u.toNNReal) o).1,
      fun _ => measureReal_nonneg⟩
  have hs (u : ℝ) (hu : u ∈ Ico 0 (b : ℝ)) (n : ℕ) :
      (∑' i : {i // size i = n}, p u i) ≤ C * Real.exp (-α * n) :=
    ((summable_real_clusterMass_and_size_le (PercLib.Percolation.Bond.intensityProfile J u.toNNReal) o).2 n).trans
      (htail u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu.2.le) n)
  have hnorm (A : I) (z : ℂ) (u : ℝ) (hu : u ∈ Ico 0 (b : ℝ)) (hz : ‖z‖ ≤ u) :
      ‖F A z‖ ≤ Real.exp ((u - z.re) * R * size A) * p u A := by
    have hu' := Real.coe_toNNReal u hu.1
    have hz' : ‖z‖ ≤ (u.toNNReal : ℝ) := by rwa [hu']
    have h := hbound A z u.toNNReal hz'
    rw [hu'] at h
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ((hp u).2 A))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrate A).2
      (sub_nonneg.mpr ((Complex.re_le_norm z).trans hz))
  have hana := analyticAt_re_tsum_Ico size F p w m hR₀ hα hC hK
    (fun i => hf i.1) hF (fun u _ => hp u) hs hnorm
  refine ⟨fun β : ℝ => (∑' i, (w i : ℂ) * F i β).re, hana, fun u hu => ?_⟩
  have hu' := Real.coe_toNNReal u hu.1
  have hp' : u.toNNReal ≤ b := Real.toNNReal_le_iff_le_coe.mpr hu.2.le
  obtain ⟨M, hM⟩ := hM
  have hχ : PercLib.Percolation.Bond.chi (PercLib.Percolation.Bond.intensityProfile J u.toNNReal) o ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top
      ((chi_mono (fun e => intensityProfile_mono J hp' e) o).trans (hM o))
  have hfin : ∀ᵐ ω ∂PercLib.Percolation.Bond.law (PercLib.Percolation.Bond.intensityProfile J u.toNNReal), (PercLib.Percolation.Bond.cluster ω o).Finite := by
    rw [ae_iff]
    exact law_cluster_infinite_eq_zero_of_chi_ne_top _ o hχ
  have hw := summable_pow_mul_exp_mul_of_size_mass_le size (p u) (hp u).1 (hp u).2
    hC hα (hs u hu) m
  have hw' : Summable fun A : I => ‖w A‖ * p u A := by
    refine Summable.of_nonneg_of_le (fun A => mul_nonneg (norm_nonneg _) ((hp u).2 A))
      (fun A => ?_) ((by simpa only [zero_mul, Real.exp_zero, mul_one] using hw :
        Summable fun A => ((size A : ℝ) + 1) ^ m * p u A).mul_left K)
    rw [Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf A.1) ((hp u).2 A)
  rw [integral_cluster_eq_tsum_of_summable _ o f hfin hw']
  have hc (A : I) : F A u = (p u A : ℂ) := by
    have h := hreal A u.toNNReal
    change F A ((u.toNNReal : ℝ) : ℂ) = _ at h
    rw [hu'] at h
    exact h
  simp_rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rfl

open PercLib.Percolation.Bond in
theorem ext_moment (L m : ℕ) {β : ℝ} (h0 : 0 ≤ β) (h : ENNReal.ofReal β < criticalIntensity L) :
    ∃ (g : ℝ → ℝ) (b : ℝ), β < b ∧ ENNReal.ofReal b < criticalIntensity L ∧
      (∀ x ∈ Ico 0 b, AnalyticAt ℝ g x) ∧
      ∀ x ∈ Ico 0 b, g x = ∫ ω, ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ) ^ m
          ∂PercLib.Percolation.Bond.law
            (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) x.toNNReal) := by
  have hc : (β.toNNReal : ℝ≥0∞) < rootCriticalIntensity (Bridge.boxKernel L) 0 := by
    rw [← Bridge.criticalIntensity_eq_rootCriticalIntensity]
    exact h
  obtain ⟨b, hβb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  have hlt : β < (b : ℝ) := by
    have := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hβb)
    rwa [Real.coe_toNNReal β h0] at this
  have hbc : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
    rw [ENNReal.ofReal_coe_nnreal, Bridge.criticalIntensity_eq_rootCriticalIntensity]
    exact hb
  let R := ∑' v, ((Bridge.boxKernel L) s((0 : Fin 6 → ℤ), v) : ℝ)
  have hR₀ : 0 ≤ R := tsum_nonneg fun _ => NNReal.coe_nonneg _
  have hR (u : Fin 6 → ℤ) : (∑' v, ((Bridge.boxKernel L) s(u, v) : ℝ)) ≤ R :=
    (real_intensity_row_eq_of_transitive _ (Bridge.boxKernel_transitive L) 0 u).le
  obtain ⟨g, hg, hge⟩ := ext_functional (Bridge.boxKernel L) (Bridge.boxKernel_summable L) hR₀ hR
    (exists_nnreal_bound_chi_of_lt_rootCriticalIntensity _ (Bridge.boxKernel_transitive L)
      (Bridge.boxKernel_summable L) hb) (0 : Fin 6 → ℤ) (fun A => (A.ncard : ℝ) ^ m)
    zero_le_one m (by
      intro A
      rw [abs_of_nonneg (by positivity), one_mul, Set.ncard_coe_finset]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _)
  exact ⟨g, b, hlt, hbc, hg, hge⟩

end Auxiliary822
end Z6
