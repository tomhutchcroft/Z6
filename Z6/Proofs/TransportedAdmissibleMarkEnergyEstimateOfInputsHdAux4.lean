module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.Sec6
public import Z6.Proofs.BackwardAdditiveMarkDissipationAux
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.TwoPoint.Translation

/-!
# The initial value of the transported energy

At the start of the transport (`b = s`) backward averaging does not enlarge a function, and the
operator bound of op:mixed (a bilinear bound over finitely supported tests) bounds the weighted
square of `K⁺ v` for a unit vector `v`.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2342

open Auxiliary77 (Site Shape)

/-- At the start of the transport backward averaging keeps only the shape itself. -/
theorem back_self_le {L : ℕ} {s : ℝ≥0} (f : Shape → ℂ) (A : Shape) :
    ‖Auxiliary831.back L s s f A‖ ≤ ‖f A‖ := by
  classical
  have hJ : ∀ D, D ≠ A → Auxiliary831.J L s s A D = 0 := by
    intro D hD
    have hsub : Auxiliary831.event A D ⊆ Set.univ ×ˢ {x : Bond → Bool | x ≠ fun _ => false} := by
      rintro q ⟨h1, h2, h3⟩
      refine ⟨trivial, fun h0 => hD ?_⟩
      have hp : Auxiliary120.present q = q.1 := by
        funext e
        simp [Auxiliary120.present, show q.2 = fun _ => false from h0]
      rw [hp] at h1
      obtain ⟨x, hx, hxA⟩ := Auxiliary150.atom_empty_iff.mp h1
      obtain ⟨y, hy, hyD⟩ := Auxiliary150.atom_empty_iff.mp h2
      have hyA : y ∈ cluster q.1 x := by
        rw [hxA]
        exact_mod_cast h3 hy
      apply Subtype.ext
      apply Finset.coe_injective
      rw [← hyD, ← hxA, cluster_eq_of_mem hyA]
    have h0 : Auxiliary120.coupling L s s (Set.univ ×ˢ {x : Bond → Bool | x ≠ fun _ => false}) = 0 := by
      rw [Auxiliary120.coupling, Measure.prod_prod, tsub_self, Auxiliary243.percolationMeasure_zero,
        Measure.dirac_apply]
      simp
    have h : Auxiliary120.coupling L s s (Auxiliary831.event A D) = 0 :=
      le_antisymm ((measure_mono hsub).trans h0.le) (by positivity)
    simp [Auxiliary831.J, measureReal_def, h]
  have hc : ∀ D, D ≠ A → Auxiliary831.coeff L s s A D = 0 := fun D hD => by
    rw [Auxiliary831.coeff_eq, hJ D hD]
    simp
  have hle : Auxiliary120.coupling L s s (Auxiliary831.event A A) ≤ Auxiliary831.prob L s A := by
    change _ ≤ percolationMeasure L s (Auxiliary150.atom ∅ A)
    rw [← Auxiliary120.map_present L le_rfl,
      Measure.map_apply Auxiliary120.measurable_present (Auxiliary150.atom_measurable _ _)]
    exact measure_mono fun _ h => h.1
  have hAA0 : 0 ≤ Auxiliary831.coeff L s s A A := by
    rw [Auxiliary831.coeff_eq]
    positivity
  have hAA1 : Auxiliary831.coeff L s s A A ≤ 1 := by
    rw [Auxiliary831.coeff_eq, div_self (by exact_mod_cast A.2.card_pos.ne'), one_mul]
    refine div_le_one_of_le₀ ?_ ENNReal.toReal_nonneg
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle
  have hb : Auxiliary831.back L s s f A = (Auxiliary831.coeff L s s A A : ℂ) * f A := by
    unfold Auxiliary831.back
    rw [tsum_eq_single A fun D hD => by rw [hc D hD]; simp]
  rw [hb, norm_mul, Complex.norm_real, Real.norm_of_nonneg hAA0]
  exact mul_le_of_le_one_left (norm_nonneg _) hAA1

private theorem bilinear_bound {x : ℝ≥0∞} {n B : ℝ} (hn : 0 ≤ n) (hB : 0 ≤ B)
    (h : x / ENNReal.ofReal n ≤ ENNReal.ofReal B) : x ≤ ENNReal.ofReal (B * n) := by
  rcases hn.eq_or_lt with rfl | hn
  · by_cases hx : x = 0
    · simp [hx]
    · rw [ENNReal.ofReal_zero, ENNReal.div_zero hx] at h
      exact absurd h (by simp)
  · rw [ENNReal.div_le_iff (by simpa using hn) ENNReal.ofReal_ne_top] at h
    rwa [ENNReal.ofReal_mul hB]

/-- A bilinear bound over finitely supported tests bounds the weighted square of the image of
a unit vector. -/
theorem op_l2 {ι : Type*} (ws wt : ι → ℝ) (hws : ∀ i, 0 ≤ ws i) (hwt : ∀ i, 0 ≤ wt i)
    (J : ι → ι → ℂ) (v : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hop : (⨆ f : ι →₀ ℂ, ⨆ g : ι →₀ ℂ,
      ‖f.sum (fun A z => g.sum fun C y => (ws A * wt C : ℝ) • (conj z * J A C * y))‖ₑ /
        ENNReal.ofReal (Real.sqrt (f.sum fun A z => ws A * ‖z‖ ^ 2) *
          Real.sqrt (g.sum fun C y => wt C * ‖y‖ ^ 2))) ≤ ENNReal.ofReal B)
    (hrow : ∀ A, 0 < ws A → Summable fun C => (wt C : ℂ) * J A C * v C)
    (hv : (∑' C, ENNReal.ofReal (wt C) * ‖v C‖ₑ ^ 2) = 1) :
    (∑' A, ENNReal.ofReal (ws A) * ‖∑' C, (wt C : ℂ) * J A C * v C‖ₑ ^ 2) ≤
      ENNReal.ofReal (B ^ 2) := by
  classical
  let K (A : ι) := ∑' C, (wt C : ℂ) * J A C * v C
  have hform : ∀ f g : ι →₀ ℂ,
      ‖f.sum (fun A z => g.sum fun C y => (ws A * wt C : ℝ) • (conj z * J A C * y))‖ ≤
        B * (Real.sqrt (f.sum fun A z => ws A * ‖z‖ ^ 2) *
          Real.sqrt (g.sum fun C y => wt C * ‖y‖ ^ 2)) := by
    intro f g
    have h1 := (le_iSup₂ (f := fun (f : ι →₀ ℂ) (g : ι →₀ ℂ) =>
      ‖f.sum (fun A z => g.sum fun C y => (ws A * wt C : ℝ) • (conj z * J A C * y))‖ₑ /
        ENNReal.ofReal (Real.sqrt (f.sum fun A z => ws A * ‖z‖ ^ 2) *
          Real.sqrt (g.sum fun C y => wt C * ‖y‖ ^ 2))) f g).trans hop
    have h2 := bilinear_bound (by positivity) hB h1
    rw [← ofReal_norm] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  -- finite partial sums
  have hS : ∀ S : Finset ι, (∑ A ∈ S, ws A * ‖K A‖ ^ 2) ≤ B ^ 2 := by
    intro S
    set X := ∑ A ∈ S, ws A * ‖K A‖ ^ 2 with hX
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun A _ => mul_nonneg (hws A) (sq_nonneg _)
    let f : ι →₀ ℂ := Finsupp.onFinset S (fun A => if A ∈ S then K A else 0)
      (fun A h => by by_contra hA; exact h (by simp [hA]))
    have hfs : (f.sum fun A z => ws A * ‖z‖ ^ 2) = X := by
      rw [Finsupp.onFinset_sum _ (fun A => by simp)]
      exact Finset.sum_congr rfl fun A hA => by simp only [hA, ite_true]
    let g (T : Finset ι) : ι →₀ ℂ := Finsupp.onFinset T (fun C => if C ∈ T then v C else 0)
      (fun C h => by by_contra hC; exact h (by simp [hC]))
    have hgs (T : Finset ι) : (g T).sum (fun C y => wt C * ‖y‖ ^ 2) ≤ 1 := by
      rw [Finsupp.onFinset_sum _ (fun C => by simp)]
      have hs : (∑ C ∈ T, wt C * ‖if C ∈ T then v C else 0‖ ^ 2) =
          ∑ C ∈ T, wt C * ‖v C‖ ^ 2 := Finset.sum_congr rfl fun C hC => by simp only [hC, ite_true]
      rw [hs]
      have hle : (∑ C ∈ T, ENNReal.ofReal (wt C) * ‖v C‖ₑ ^ 2) ≤ 1 :=
        hv ▸ sum_le_tsum T
      have he : (∑ C ∈ T, ENNReal.ofReal (wt C) * ‖v C‖ₑ ^ 2) =
          ENNReal.ofReal (∑ C ∈ T, wt C * ‖v C‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun C _ => mul_nonneg (hwt C) (sq_nonneg _)]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [ENNReal.ofReal_mul (hwt C), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [he] at hle
      exact (ENNReal.ofReal_le_one).mp hle
    have hform' (T : Finset ι) : (f.sum fun A z => (g T).sum fun C y =>
        (ws A * wt C : ℝ) • (conj z * J A C * y)) =
        ∑ A ∈ S, (ws A : ℂ) * conj (K A) * ∑ C ∈ T, (wt C : ℂ) * J A C * v C := by
      rw [Finsupp.onFinset_sum _ (fun A => by simp)]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [Finsupp.onFinset_sum _ (fun C => by simp), Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC => ?_
      simp only [hA, hC, ite_true, Complex.real_smul]
      push_cast
      ring
    have hlim : Tendsto (fun T : Finset ι => ∑ A ∈ S, (ws A : ℂ) * conj (K A) *
        ∑ C ∈ T, (wt C : ℂ) * J A C * v C) atTop (𝓝 (X : ℂ)) := by
      have he : (X : ℂ) = ∑ A ∈ S, (ws A : ℂ) * conj (K A) * K A := by
        rw [hX]
        push_cast
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [mul_assoc, Complex.conj_mul']
      rw [he]
      refine tendsto_finsetSum _ fun A _ => ?_
      rcases (hws A).eq_or_lt with h0 | hpos
      · simp [← h0]
      · exact tendsto_const_nhds.mul (hrow A hpos).hasSum
    have hbound (T : Finset ι) : ‖∑ A ∈ S, (ws A : ℂ) * conj (K A) *
        ∑ C ∈ T, (wt C : ℂ) * J A C * v C‖ ≤ B * Real.sqrt X := by
      rw [← hform' T]
      refine (hform f (g T)).trans ?_
      rw [hfs]
      have h1 : Real.sqrt ((g T).sum fun C y => wt C * ‖y‖ ^ 2) ≤ 1 :=
        Real.sqrt_le_one.mpr (hgs T)
      have h2 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    have hlimn := hlim.norm
    have hXle : ‖(X : ℂ)‖ ≤ B * Real.sqrt X :=
      le_of_tendsto' hlimn hbound
    rw [Complex.norm_real, Real.norm_of_nonneg hX0] at hXle
    have hsq := Real.sq_sqrt hX0
    have hs0 := Real.sqrt_nonneg X
    nlinarith [hXle, sq_nonneg (Real.sqrt X - B)]
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  have he : (∑ A ∈ S, ENNReal.ofReal (ws A) * ‖K A‖ₑ ^ 2) =
      ENNReal.ofReal (∑ A ∈ S, ws A * ‖K A‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun A _ => mul_nonneg (hws A) (sq_nonneg _)]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [ENNReal.ofReal_mul (hws A), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  exact he.trans_le (ENNReal.ofReal_le_ofReal (hS S))

end Auxiliary2342
end Z6
