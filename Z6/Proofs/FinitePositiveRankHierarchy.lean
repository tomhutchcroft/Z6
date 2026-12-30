module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw

import Z6.Proofs.FinitePositiveRankHierarchyAux

/-! # Finite positive hierarchy -/

public section

namespace Z6
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Auxiliary158

variable {n₀ n N : ℕ} {s t a b : ℝ} {d : ℕ → ℕ}
    {p : (l : ℕ) → Fin (d l) → Fin (d (l + 1)) → ℝ}
    {f S : (l : ℕ) → Fin (d l) → ℝ → ℝ}

theorem factors (n₀ N : ℕ) (a b : ℝ)
    (hpos : ∀ l ∈ Finset.Icc n₀ N, 0 < (l : ℝ) + a ∧ 0 < (l : ℝ) + b)
    (n : ℕ) (hn : n ∈ Finset.Icc n₀ N) :
    let Q := fun l r : ℕ => ∏ v ∈ Finset.Ico l r, ((v : ℝ) + b) / ((v : ℝ) + a)
    let w := fun l : ℕ => (Q n₀ l)⁻¹
    w n₀ = 1 ∧
    (∀ l ∈ Finset.Icc n₀ N, 0 < w l) ∧
    (∀ l ∈ Finset.Ico n₀ N, w (l + 1) = w l * ((l : ℝ) + a) / ((l : ℝ) + b)) ∧
    (∀ r ∈ Finset.Icc n N, w n / w r = Q n r) := by
  intro Q w
  have hq (l : ℕ) (hl : l ∈ Finset.Icc n₀ N) : 0 < Q n₀ l := by
    refine Finset.prod_pos fun k hk => ?_
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨ha,hb⟩ := hpos k (Finset.mem_Icc.mpr
      ⟨h1,h2.le.trans (Finset.mem_Icc.mp hl).2⟩)
    exact div_pos hb ha
  refine ⟨by simp [w,Q], fun l hl => inv_pos.mpr (hq l hl), ?_, ?_⟩
  · intro l hl
    simp only [w,Q, Finset.prod_Ico_succ_top (Finset.mem_Ico.mp hl).1,
      mul_inv, inv_div, mul_div_assoc]
  · intro r hr
    have he : Q n₀ n * Q n r = Q n₀ r :=
      Finset.prod_Ico_consecutive _ (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hr).1
    unfold w
    rw [← he, div_inv_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hq n hn).ne', one_mul]

theorem reverseTime (s t : ℝ) : MeasurePreserving (fun u => t - u)
    (volume.restrict (Icc 0 (t-s))) (volume.restrict (Icc s t)) := by
  have e : (fun u => t - u) ⁻¹' Icc s t = Icc 0 (t-s) := by
    ext u
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  rw [← e]
  exact (volume.measurePreserving_sub_left t).restrict_preimage measurableSet_Icc

private noncomputable def rev (w : ℕ → ℝ) (t : ℝ) (f : (l : ℕ) → Fin (d l) → ℝ → ℝ)
    (l : ℕ) (i : Fin (d l)) (u : ℝ) := f l i (t-u) / w l

private theorem normalize {w : ℕ → ℝ} (hst : s ≤ t)
    (hpos : ∀ l ∈ Finset.Ico n N, 0 < (l : ℝ) + a ∧ 0 < (l : ℝ) + b)
    (hw : ∀ l ∈ Finset.Icc n N, 0 < w l)
    (he : ∀ l ∈ Finset.Ico n N, w (l + 1) = w l * ((l : ℝ) + a) / ((l : ℝ) + b))
    (hf : ∀ l ∈ Finset.Ico n N, ∀ i, ContinuousOn (f l i) (Icc s t))
    (htop : ∀ i, IntegrableOn (f N i) (Icc s t))
    (hS : ∀ l ∈ Finset.Ico n N, ∀ i, IntervalIntegrable (S l i) volume s t)
    (hode : ∀ l ∈ Finset.Ico n N, ∀ i u, u ∈ Ioo s t →
      HasDerivAt (f l i)
        (((l : ℝ) + b) * (∑ j, p l i j * f (l + 1) j u) +
          S l i u - ((l : ℝ) + a) * f l i u) u) :
    (∀ l ∈ Finset.Icc n N, ∀ i, IntegrableOn (rev w t f l i) (Icc 0 (t-s))) ∧
    ∀ l ∈ Finset.Ico n N, ∀ i, Auxiliary158.Flow ((l : ℝ) + a) (t-s) (rev w t f l i)
      (mix p (rev w t f) l i) (rev w t S l i) := by
  have hi (l) (hl : l ∈ Finset.Icc n N) (i) :
      IntegrableOn (rev w t f l i) (Icc 0 (t-s)) := by
    have h : IntegrableOn (f l i) (Icc s t) := by
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hl
      rcases h2.eq_or_lt with rfl|h2
      · exact htop i
      · exact (hf l (Finset.mem_Ico.mpr ⟨h1,h2⟩) i).integrableOn_Icc
    exact ((reverseTime s t).integrable_comp_of_integrable h).div_const _
  refine ⟨hi, ?_⟩
  intro l hl i
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hl
  have hnext : l+1 ∈ Finset.Icc n N :=
    Finset.mem_Icc.mpr ⟨h1.trans (Nat.le_succ _),h2⟩
  refine ⟨?_,?_,?_,?_⟩
  · have hm : MapsTo (fun u => t-u) (Icc 0 (t-s)) (Icc s t) := by
      rintro u ⟨hu,hv⟩
      exact ⟨by linarith,by linarith⟩
    exact ((hf l hl i).comp (by fun_prop) hm).div_const _
  · have hg := IntervalIntegrable.sum Finset.univ (fun j _ =>
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (sub_nonneg.mpr hst)).mpr
        (hi _ hnext j)).const_mul (p l i j))
    unfold mix
    convert hg using 1
    ext u
    rw [Finset.sum_apply]
  · unfold rev
    simpa only [sub_self] using ((hS l hl i).comp_sub_left t).symm.div_const (w l)
  · intro u hu
    have hv : t-u ∈ Ioo s t := ⟨by linarith [hu.2],by linarith [hu.1]⟩
    have hd := (hode l hl i (t-u) hv).comp u ((hasDerivAt_id' u).const_sub t)
    convert hd.div_const (w l) using 1
    · rfl
    obtain ⟨ha,hb⟩ := hpos l hl
    have hwl := hw l (Finset.mem_Icc.mpr ⟨h1,h2.le⟩)
    simp only [rev,mix,← mul_div_assoc,← Finset.sum_div,he l hl]
    field_simp
    ring

private theorem estimate {w : ℕ → ℝ} {Q : ℕ → ℕ → ℝ} (hst : s ≤ t)
    (hn : n ≤ N) (hw : ∀ l ∈ Finset.Icc n N, 0 < w l)
    (hQ : ∀ l ∈ Finset.Icc n N, w n / w l = Q n l)
    (ha : ∀ k : Tick n N, 0 < (k : ℝ) + a)
    (hp : ∀ l ∈ Finset.Ico n N, ∀ i, (∀ j, 0 ≤ p l i j) ∧ ∑ j, p l i j = 1)
    (hfl : ∀ l ∈ Finset.Ico n N, ∀ i, Auxiliary158.Flow ((l : ℝ)+a) (t-s) (rev w t f l i)
      (mix p (rev w t f) l i) (rev w t S l i))
    (i : Fin (d n)) (B I : ℝ) (D : ℕ → ℝ) (hB : 0 ≤ B) (hI : 0 ≤ I)
    (hD : ∀ l ∈ Finset.Ico n N, 0 ≤ D l)
    (ht : ∀ j u, u ∈ Icc s t → |f N j u| ≤ B)
    (hf : ∀ l ∈ Finset.Ico n N, ∀ j, |f l j s| ≤ I * w l)
    (hs : ∀ l ∈ Finset.Ico n N, ∀ j, ∀ᵐ u ∂(volume.restrict (Icc s t)), |S l j u| ≤ D l) :
    |f n i t| ≤ Q n N * B + w n * I +
      ∑ l ∈ Finset.Ico n N, Q n l * D l / ((l : ℝ) + a) := by
  have hm : N ∈ Finset.Icc n N := Finset.mem_Icc.mpr ⟨hn,le_rfl⟩
  have hc : Finset.Ico n N ⊆ Finset.Icc n N := Finset.Ico_subset_Icc_self
  have hwn := hw n (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩)
  have ht' (j) (u : ℝ) (hu : u ∈ Icc 0 (t-s)) : |rev w t f N j u| ≤ B / w N := by
    rw [rev,abs_div,abs_of_pos (hw N hm)]
    exact div_le_div_of_nonneg_right (ht j _ ⟨by linarith [hu.2],by linarith [hu.1]⟩)
      (hw N hm).le
  have hf' (l) (hl : l ∈ Finset.Ico n N) (j) : |rev w t f l j (t-s)| ≤ I := by
    rw [rev,sub_sub_cancel,abs_div,abs_of_pos (hw l (hc hl))]
    exact (div_le_iff₀ (hw _ (hc hl))).mpr (hf l hl j)
  have hs' (l) (hl : l ∈ Finset.Ico n N) (j) :
      ∀ᵐ u ∂volume.restrict (Icc 0 (t-s)), |rev w t S l j u| ≤ D l / w l := by
    filter_upwards [(reverseTime s t).quasiMeasurePreserving.ae (hs l hl j)] with u hu
    rw [rev,abs_div,abs_of_pos (hw _ (hc hl))]
    exact div_le_div_of_nonneg_right hu (hw _ (hc hl)).le
  have he := uniform ha p _ _ (sub_nonneg.mpr hst) hfl hn hp
    (div_nonneg hB (hw N hm).le) hI (D := fun l => D l / w l)
    (fun l hl => div_nonneg (hD l hl) (hw _ (hc hl)).le) ht' hf' hs' i
  rw [rev,sub_zero,abs_div,abs_of_pos hwn,div_le_iff₀ hwn,mul_comm _ (w n),
    mul_add,mul_add,Finset.mul_sum] at he
  refine he.trans_eq (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l hl => ?_))
  · rw [← hQ N hm]
    ring
  · rw [← hQ l (hc hl)]
    ring

end Auxiliary158

set_option linter.unusedVariables false in
/-- Finitely many indices at each rank are enumerated by Fin. The chain is represented by its
independent exponential holding times and its embedded sequence of indices with the product
transition weights. A sum of integrals over the visited ranks writes the stopped source integral.
The time-uniform bound uses separate rank bounds for the source and takes absolute values of the
boundary and initial data. The Dynkin formula is a hypothesis but is not used: the proof obtains the
stopped formula directly by conditioning, allowing integrable sources. -/
theorem finite_positive_rank_hierarchy_of_inputs
    (h_dynkin_formula : ∀ (Ω : Type*) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ mΩ) (S : Type*) (_ : Fintype S) (_ : DecidableEq S)
        (_ : MeasurableSpace S) (_ : MeasurableSingletonClass S) (Q : Matrix S S ℝ)
        (hQoff : ∀ s s', s ≠ s' → 0 ≤ Q s s') (hQrow : ∀ s, ∑ s', Q s s' = 0)
        (X : ℝ → Ω → S) (hXadapt : ∀ t, Measurable[ℱ t] (X t))
        (hXright : ∀ ω t, ∃ η > 0, ∀ v, t ≤ v → v < t + η → X v ω = X t ω)
        (hXmarkov : ∀ s t, 0 ≤ s → s ≤ t → ∀ y : S,
          P[fun ω => if X t ω = y then (1 : ℝ) else 0 | ℱ s] =ᵐ[P]
            fun ω => NormedSpace.exp ((t - s) • Q) (X s ω) y)
        (f g : ℝ → S → ℝ) (hg : ∀ s, Continuous fun v => g v s)
        (hf : ∀ v s, HasDerivAt (fun v => f v s) (-(∑ s', Q s s' * f v s') - g v s) v)
        (τ : Ω → ℝ) (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ)) (h : ℝ)
        (hτ0 : ∀ ω, 0 ≤ τ ω) (hτh : ∀ ω, τ ω ≤ h),
        ∫ ω, (f (τ ω) (X (τ ω) ω) + ∫ v in (0 : ℝ)..τ ω, g v (X v ω)) ∂P =
          ∫ ω, f 0 (X 0 ω) ∂P)
    (n₀ N : ℕ) (d : ℕ → ℕ) (a b : ℝ)
    (p : (l : ℕ) → Fin (d l) → Fin (d (l + 1)) → ℝ)
    (f S : (l : ℕ) → Fin (d l) → ℝ → ℝ)
    (s t : ℝ) (hst : s ≤ t)
    (hpos : ∀ l ∈ Finset.Icc n₀ N, 0 < (l : ℝ) + a ∧ 0 < (l : ℝ) + b)
    (hp : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l),
      (∀ j, 0 ≤ p l i j) ∧ ∑ j, p l i j = 1)
    (hf : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l), ContinuousOn (f l i) (Icc s t))
    (htop : ∀ i : Fin (d N), IntegrableOn (f N i) (Icc s t))
    (hS : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l), IntervalIntegrable (S l i) volume s t)
    (hode : ∀ l ∈ Finset.Ico n₀ N, ∀ (i : Fin (d l)) (u : ℝ), u ∈ Ioo s t →
      HasDerivAt (f l i)
        (((l : ℝ) + b) * (∑ j, p l i j * f (l + 1) j u) +
          S l i u - ((l : ℝ) + a) * f l i u) u)
    (n : ℕ) (hn : n ∈ Finset.Icc n₀ N) (i : Fin (d n)) :
    let Q := fun l r : ℕ =>
      ∏ v ∈ Finset.Ico l r, ((v : ℝ) + b) / ((v : ℝ) + a)
    let w := fun l : ℕ => (Q n₀ l)⁻¹
    let x := fun (l : ℕ) (j : Fin (d l)) (u : ℝ) => f l j u / w l
    let μ := Measure.pi (fun l : ↥(Finset.Ico n N) => ProbabilityTheory.expMeasure ((l : ℝ) + a))
    let τ := fun (z : ↥(Finset.Ico n N) → ℝ) (r : ℕ) =>
      ∑ l : ↥(Finset.Ico n N), if l.val < r then z l else 0
    let h := t - s
    let weight := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r)) =>
      if j ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hn).2⟩⟩ = i then
        ∏ l : ↥(Finset.Ico n N),
          p l (j ⟨l, Finset.mem_Icc.mpr
            ⟨(Finset.mem_Ico.mp l.property).1, (Finset.mem_Ico.mp l.property).2.le⟩⟩)
            (j ⟨l + 1, Finset.mem_Icc.mpr
              ⟨(Finset.mem_Ico.mp l.property).1.trans (Nat.le_succ l), (Finset.mem_Ico.mp l.property).2⟩⟩)
      else 0
    let boundary := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r))
        (z : ↥(Finset.Ico n N) → ℝ) =>
      if τ z N ≤ h then
        x N (j ⟨N, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).2, le_rfl⟩⟩) (t - τ z N)
      else 0
    let initial := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r))
        (z : ↥(Finset.Ico n N) → ℝ) =>
      ∑ l : ↥(Finset.Icc n N),
        if l.val < N ∧ τ z l ≤ h ∧ h < τ z (l + 1) then x l (j l) s else 0
    let source := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r))
        (z : ↥(Finset.Ico n N) → ℝ) =>
      ∑ l : ↥(Finset.Icc n N),
        if l.val < N ∧ τ z l ≤ h then
          ∫ u in τ z l..min (τ z (l + 1)) h, S l (j l) (t - u) / w l
        else 0
    w n₀ = 1 ∧
    (∀ l ∈ Finset.Icc n₀ N, 0 < w l) ∧
    (∀ l ∈ Finset.Ico n₀ N, w (l + 1) = w l * ((l : ℝ) + a) / ((l : ℝ) + b)) ∧
    (∀ r ∈ Finset.Icc n N, w n / w r = Q n r) ∧
    (∀ j, Integrable (boundary j) μ ∧ Integrable (initial j) μ ∧ Integrable (source j) μ) ∧
    x n i t =
      (∑ j, weight j * ∫ z, boundary j z ∂μ) +
      (∑ j, weight j * ∫ z, initial j z ∂μ) +
      (∑ j, weight j * ∫ z, source j z ∂μ) ∧
    (∀ (B I : ℝ) (D : ℕ → ℝ), 0 ≤ B → 0 ≤ I →
      (∀ l ∈ Finset.Ico n N, 0 ≤ D l) →
      (∀ j u, u ∈ Icc s t → |f N j u| ≤ B) →
      (∀ l ∈ Finset.Ico n N, ∀ j, |f l j s| ≤ I * w l) →
      (∀ l ∈ Finset.Ico n N, ∀ j, ∀ᵐ u ∂(volume.restrict (Icc s t)), |S l j u| ≤ D l) →
      |f n i t| ≤ Q n N * B + w n * I +
        ∑ l ∈ Finset.Ico n N, Q n l * D l / ((l : ℝ) + a)) ∧
    ∀ q : ℝ, 0 < q → q < (n : ℝ) + a →
      Integrable (fun z => Real.exp (q * τ z N)) μ ∧
      (∫ z, Real.exp (q * τ z N) ∂μ) =
        ∏ l ∈ Finset.Ico n N, ((l : ℝ) + a) / ((l : ℝ) + a - q) := by
  clear h_dynkin_formula
  intro Q w x μ τ h weight boundary initial source
  obtain ⟨hw₀,hw,he,hQ⟩ := Auxiliary158.factors n₀ N a b hpos n hn
  have hn₀ := (Finset.mem_Icc.mp hn).1
  have hnN := (Finset.mem_Icc.mp hn).2
  have hc : Finset.Icc n N ⊆ Finset.Icc n₀ N := Finset.Icc_subset_Icc hn₀ le_rfl
  have ho : Finset.Ico n N ⊆ Finset.Ico n₀ N := Finset.Ico_subset_Ico hn₀ le_rfl
  have hr (l) (hl : l ∈ Finset.Ico n N) :=
    hpos l (hc (Finset.Ico_subset_Icc_self hl))
  have ha (k : Auxiliary158.Tick n N) : 0 < (k : ℝ) + a := (hr _ k.property).1
  have hw' (l) (hl : l ∈ Finset.Icc n N) : 0 < w l := hw l (hc hl)
  have hp' (l) (hl : l ∈ Finset.Ico n N) := hp l (ho hl)
  obtain ⟨hi,hfl⟩ := Auxiliary158.normalize hst hr hw' (fun l hl => he l (ho hl))
    (fun l hl => hf l (ho hl)) htop (fun l hl => hS l (ho hl)) (fun l hl => hode l (ho hl))
  have hrep := Auxiliary158.represent ha p _ _ (sub_nonneg.mpr hst) hi hfl hnN
    (fun l hl j => (hp' l hl j).2) i
  simp only [Auxiliary158.initAt, Auxiliary158.rev, sub_sub_cancel, sub_zero] at hrep
  exact ⟨hw₀,hw,he,hQ,hrep.1,hrep.2,Auxiliary158.estimate hst hnN hw' hQ ha hp' hfl i,
    fun q _ hq => Auxiliary158.clock_mgf ha hq⟩

end Z6
