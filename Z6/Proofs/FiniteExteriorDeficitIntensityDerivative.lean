module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.FiniteExteriorDeficitIntensityDerivativeAux

/-!
# Finite exterior deficit: intensity derivative and domain order

We prove the comparison for nonnegative increasing cluster observables vanishing on the empty set,
then specialize to moments and connection indicators. We use the finite profile derivative and the
opening sum from GeneratorAux for arbitrary initial intensities. Finite conditioning follows by
splitting the coordinates into bonds touching the exposed clusters and bonds in their complement.
-/

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

public section
noncomputable section
namespace Z6
namespace Auxiliary553

open PercLib.Probability.FiniteProfile

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The product weight of the statement. -/
def wt (I H : Sym2 Λ → ℝ) (t : ℝ) (ω : Bd Λ → Bool) : ℝ :=
  ∏ e, if ω e = true then 1 - Real.exp (-(I e.1 + t * H e.1))
    else Real.exp (-(I e.1 + t * H e.1))

/-- Expectation for the product weight. -/
def Ex (I H : Sym2 Λ → ℝ) (t : ℝ) (F : (Bd Λ → Bool) → ℝ) : ℝ := ∑ ω, wt I H t ω * F ω

theorem wt_eq (I H : Sym2 Λ → ℝ) (t : ℝ) (ω : Bd Λ → Bool) :
    wt I H t ω = weight (fun e : Bd Λ => 1 - Real.exp (-(I e.1 + t * H e.1))) ω := by
  unfold wt weight
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs
  · rfl
  · ring

theorem Ex_eq (I H : Sym2 Λ → ℝ) (t : ℝ) (F : (Bd Λ → Bool) → ℝ) :
    Ex I H t F = expectation (fun e : Bd Λ => 1 - Real.exp (-(I e.1 + t * H e.1))) F := by
  simp only [Ex, expectation, wt_eq, mul_comm]
  exact Finset.sum_congr (by ext x; simp) (fun x _ => rfl)

theorem hasDerivAt_Ex (I H : Sym2 Λ → ℝ) (t : ℝ) (Φ : (Bd Λ → Bool) → ℝ) :
    HasDerivAt (fun s => Ex I H s Φ)
      (Ex I H t (fun ω => ∑ e : Bd Λ, H e.1 * (Φ (force e true ω) - Φ ω))) t := by
  have hq : ∀ e : Bd Λ, HasDerivAt (fun s : ℝ => 1 - Real.exp (-(I e.1 + s * H e.1)))
      (H e.1 * Real.exp (-(I e.1 + t * H e.1))) t := by
    intro e
    have := (((hasDerivAt_id t).mul_const (H e.1)).const_add (I e.1)).neg.exp.const_sub 1
    convert this using 1
    · funext x; rfl
    · show _ = -(Real.exp (-(I e.1 + t * H e.1)) * -(1 * H e.1))
      ring
  have h := expectation_hasDerivAt (fun (e : Bd Λ) (s : ℝ) => 1 - Real.exp (-(I e.1 + s * H e.1)))
    (fun e => H e.1 * Real.exp (-(I e.1 + t * H e.1))) t hq Φ
  have e1 : (fun s => Ex I H s Φ) = fun u => expectation
      (fun e : Bd Λ => 1 - Real.exp (-(I e.1 + u * H e.1))) Φ := by
    funext s; exact Ex_eq I H s Φ
  rw [e1, Ex_eq]
  refine h.congr_deriv ?_
  calc _ = ∑ e : Bd Λ, H e.1 * expectation (fun e : Bd Λ => 1 - Real.exp (-(I e.1 + t * H e.1)))
        (fun ω => Φ (force e true ω) - Φ ω) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Auxiliary27.expectation_increment]
        have : Real.exp (-(I e.1 + t * H e.1)) =
            1 - (1 - Real.exp (-(I e.1 + t * H e.1))) := by ring
        rw [mul_assoc, ← this]
    _ = _ := by
        simp only [expectation, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]

/-- Merger drift of the first root. -/
def Tf (H : Sym2 Λ → ℝ) (S : Finset Λ) (u : Λ) (f : Finset Λ → ℝ) (ω : Bd Λ → Bool) : ℝ :=
  ∑ F ∈ (part S ω).erase (Kc S ω u),
    WH H (Kc S ω u) F * (f (Kc S ω u ∪ F) - f (Kc S ω u))

/-- Merger drift of the distinct-cluster term. -/
def GDt (H : Sym2 Λ → ℝ) (S : Finset Λ) (u v : Λ) (f g : Finset Λ → ℝ)
    (ω : Bd Λ → Bool) : ℝ :=
  if Kc S ω u ≠ Kc S ω v then
    -(WH H (Kc S ω u) (Kc S ω v) * (f (Kc S ω u) * g (Kc S ω v))) +
      ∑ F ∈ ((part S ω).erase (Kc S ω u)).erase (Kc S ω v),
        WH H (Kc S ω u) F * ((f (Kc S ω u ∪ F) - f (Kc S ω u)) * g (Kc S ω v)) +
      ∑ F ∈ ((part S ω).erase (Kc S ω v)).erase (Kc S ω u),
        WH H (Kc S ω v) F * (f (Kc S ω u) * (g (Kc S ω v ∪ F) - g (Kc S ω v)))
  else 0

/-- First line of the derivative. -/
def A1t (H : Sym2 Λ → ℝ) (S : Finset Λ) (u v : Λ) (f g : Finset Λ → ℝ) (m : ℝ)
    (ω : Bd Λ → Bool) : ℝ :=
  ∑ F ∈ (part S ω).erase (Kc S ω u), WH H (Kc S ω u) F *
    (f (Kc S ω u ∪ F) - f (Kc S ω u)) *
    (m - if Kc S ω v ≠ Kc S ω u ∧ Kc S ω v ≠ F then g (Kc S ω v) else 0)

/-- Third line of the derivative. -/
def A3t (H : Sym2 Λ → ℝ) (S : Finset Λ) (u v : Λ) (f g : Finset Λ → ℝ)
    (ω : Bd Λ → Bool) : ℝ :=
  if Kc S ω u ≠ Kc S ω v then WH H (Kc S ω u) (Kc S ω v) * f (Kc S ω u) * g (Kc S ω v) else 0

omit [Fintype Λ] in
theorem sum_ite_ne (s : Finset (Finset Λ)) (c : Finset Λ) (h : Finset Λ → ℝ) :
    ∑ F ∈ s, (if c ≠ F then h F else 0) = ∑ F ∈ s.erase c, h F := by
  rw [← Finset.sum_filter, Finset.filter_ne]

omit [Fintype Λ] in
theorem A1t_eq (H : Sym2 Λ → ℝ) (S : Finset Λ) (u v : Λ) (f g : Finset Λ → ℝ) (m : ℝ)
    (ω : Bd Λ → Bool) :
    A1t H S u v f g m ω = Tf H S u f ω * m - if Kc S ω u ≠ Kc S ω v then
      ∑ F ∈ ((part S ω).erase (Kc S ω u)).erase (Kc S ω v),
        WH H (Kc S ω u) F * ((f (Kc S ω u ∪ F) - f (Kc S ω u)) * g (Kc S ω v)) else 0 := by
  unfold A1t Tf
  rw [Finset.sum_congr rfl (fun F _ => mul_sub _ _ _), Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1
  by_cases h : Kc S ω u = Kc S ω v
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
    rw [← sum_ite_ne ((part S ω).erase (Kc S ω u)) (Kc S ω v)]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : Kc S ω v = F
    · simp [hF]
    · simp [hF, Ne.symm h, mul_assoc]

omit [Fintype Λ] in
theorem pt_identity (H : Sym2 Λ → ℝ) (S : Finset Λ) (u v : Λ) (f g : Finset Λ → ℝ)
    (mf mg : ℝ) (ω : Bd Λ → Bool) :
    Tf H S u f ω * mg + mf * Tf H S v g ω - GDt H S u v f g ω =
      A1t H S u v f g mg ω + A1t H S v u g f mf ω + A3t H S u v f g ω := by
  rw [A1t_eq, A1t_eq]
  unfold GDt A3t
  by_cases h : Kc S ω u = Kc S ω v
  · simp [h]
    ring
  · simp only [ne_eq, h, Ne.symm h, not_false_eq_true, ↓reduceIte]
    have hS2 : ∑ F ∈ ((part S ω).erase (Kc S ω v)).erase (Kc S ω u),
        WH H (Kc S ω v) F * ((g (Kc S ω v ∪ F) - g (Kc S ω v)) * f (Kc S ω u)) =
        ∑ F ∈ ((part S ω).erase (Kc S ω v)).erase (Kc S ω u),
        WH H (Kc S ω v) F * (f (Kc S ω u) * (g (Kc S ω v ∪ F) - g (Kc S ω v))) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hS2]
    ring

/-- First line of the derivative, averaged. -/
def A1 (I H : Sym2 Λ → ℝ) (S : Finset Λ) (u v : Λ) (f g : Finset Λ → ℝ) : ℝ :=
  ∑ ω, wt I H 0 ω * A1t H S u v f g (Ex I H 0 (fun ω' => g (Kc S ω' v))) ω

/-- Third line of the derivative, averaged. -/
def A3 (I H : Sym2 Λ → ℝ) (S : Finset Λ) (u v : Λ) (f g : Finset Λ → ℝ) : ℝ :=
  ∑ ω, wt I H 0 ω * A3t H S u v f g ω

/-- The exterior deficit at intensity `I + t H`. -/
def qf (I H : Sym2 Λ → ℝ) (f g : Finset Λ → ℝ) (u v : Λ) (t : ℝ) (S : Finset Λ) : ℝ :=
  Ex I H t (fun ω => f (Kc S ω u)) * Ex I H t (fun ω => g (Kc S ω v)) -
    Ex I H t (Gc S u v f g)

theorem Ex_Tf (I H : Sym2 Λ → ℝ) (S : Finset Λ) (u : Λ) (hu : u ∈ S) (f : Finset Λ → ℝ) :
    Ex I H 0 (fun ω => ∑ e : Bd Λ, H e.1 * (f (Kc S (force e true ω) u) - f (Kc S ω u))) =
      Ex I H 0 (Tf H S u f) := by
  unfold Ex
  exact Finset.sum_congr rfl fun ω _ => congrArg (fun x => wt I H 0 ω * x) (genF S H ω f hu)

theorem hasDerivAt_qf (I H : Sym2 Λ → ℝ) (S : Finset Λ) {u v : Λ} (hu : u ∈ S) (hv : v ∈ S)
    (f g : Finset Λ → ℝ) :
    HasDerivAt (fun t => qf I H f g u v t S)
      (A1 I H S u v f g + A1 I H S v u g f + A3 I H S u v f g) 0 := by
  have hf := hasDerivAt_Ex I H 0 (fun ω => f (Kc S ω u))
  have hg := hasDerivAt_Ex I H 0 (fun ω => g (Kc S ω v))
  have hG := hasDerivAt_Ex I H 0 (Gc S u v f g)
  have h := (hf.mul hg).sub hG
  refine h.congr_deriv ?_
  rw [Ex_Tf I H S u hu f, Ex_Tf I H S v hv g]
  have hGD : Ex I H 0 (fun ω => ∑ e : Bd Λ, H e.1 * (Gc S u v f g (force e true ω) -
      Gc S u v f g ω)) = Ex I H 0 (GDt H S u v f g) := by
    unfold Ex
    exact Finset.sum_congr rfl fun ω _ =>
      congrArg (fun x => wt I H 0 ω * x) (genD S H ω f g hu hv)
  rw [hGD]
  calc _ = ∑ ω, wt I H 0 ω * (Tf H S u f ω * Ex I H 0 (fun ω' => g (Kc S ω' v)) +
        Ex I H 0 (fun ω' => f (Kc S ω' u)) * Tf H S v g ω - GDt H S u v f g ω) := by
        generalize Ex I H 0 (fun ω' => g (Kc S ω' v)) = mg
        generalize Ex I H 0 (fun ω' => f (Kc S ω' u)) = mf
        simp only [Ex, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ = _ := by
        simp only [A1, A3, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by rw [pt_identity, mul_add, mul_add]

theorem wt_nonneg (I H : Sym2 Λ → ℝ) (hI : ∀ e, 0 ≤ I e) (hH : ∀ e, 0 ≤ H e) {t : ℝ}
    (ht : 0 ≤ t) (ω : Bd Λ → Bool) : 0 ≤ wt I H t ω := by
  unfold wt
  refine Finset.prod_nonneg fun e _ => ?_
  split_ifs
  · rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
    exact add_nonneg (hI _) (mul_nonneg ht (hH _))
  · exact (Real.exp_pos _).le

theorem Ex_indep (I H : Sym2 Λ → ℝ) (t : ℝ) (p : Bd Λ → Prop) [DecidablePred p]
    (F G : (Bd Λ → Bool) → ℝ) (hF : ∀ ω ω', (∀ e, p e → ω e = ω' e) → F ω = F ω')
    (hG : ∀ ω ω', (∀ e, ¬ p e → ω e = ω' e) → G ω = G ω') :
    Ex I H t (fun ω => F ω * G ω) = Ex I H t F * Ex I H t G := by
  have := sum_indep p (fun e : Bd Λ => 1 - Real.exp (-(I e.1 + t * H e.1))) F G hF hG
  simp only [Ex, wt_eq]
  exact this

theorem Ex_mono (I H : Sym2 Λ → ℝ) (hI : ∀ e, 0 ≤ I e) (hH : ∀ e, 0 ≤ H e) {t : ℝ}
    (ht : 0 ≤ t) {F G : (Bd Λ → Bool) → ℝ} (h : ∀ ω, F ω ≤ G ω) :
    Ex I H t F ≤ Ex I H t G :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (wt_nonneg I H hI hH ht ω)

theorem Ex_nonneg (I H : Sym2 Λ → ℝ) (hI : ∀ e, 0 ≤ I e) (hH : ∀ e, 0 ≤ H e) {t : ℝ}
    (ht : 0 ≤ t) {F : (Bd Λ → Bool) → ℝ} (h : ∀ ω, 0 ≤ F ω) : 0 ≤ Ex I H t F :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (wt_nonneg I H hI hH ht ω) (h ω)

theorem Ex_sub (I H : Sym2 Λ → ℝ) (t : ℝ) (F G : (Bd Λ → Bool) → ℝ) :
    Ex I H t (fun ω => F ω - G ω) = Ex I H t F - Ex I H t G := by
  simp only [Ex, mul_sub, Finset.sum_sub_distrib]

theorem Ex_const_mul (I H : Sym2 Λ → ℝ) (t c : ℝ) (F : (Bd Λ → Bool) → ℝ) :
    Ex I H t (fun ω => c * F ω) = c * Ex I H t F := by
  simp only [Ex, Finset.mul_sum, mul_left_comm]

/-- Conditioning on the clusters `A` of `u` and `F`: the exterior moment is at most the mean. -/
theorem cond_nonneg (I H : Sym2 Λ → ℝ) (hI : ∀ e, 0 ≤ I e) (hH : ∀ e, 0 ≤ H e) (S : Finset Λ)
    (u v : Λ) (g : Finset Λ → ℝ) (hgm : ∀ A B, A ⊆ B → g A ≤ g B) (hgn : ∀ A, 0 ≤ g A)
    (A F : Finset Λ) :
    0 ≤ ∑ ω, wt I H 0 ω * (if Kc S ω u = A ∧ F ∈ (part S ω).erase A then
      (Ex I H 0 (fun ω' => g (Kc S ω' v)) -
        if Kc S ω v ≠ A ∧ Kc S ω v ≠ F then g (Kc S ω v) else 0) else 0) := by
  set m := Ex I H 0 (fun ω' => g (Kc S ω' v)) with hm
  let S' : Finset Λ := S \ (A ∪ F)
  let E : (Bd Λ → Bool) → Prop := fun ω => Kc S ω u = A ∧ F ∈ (part S ω).erase A
  let p : Bd Λ → Prop := fun e => ∃ z ∈ e.1, z ∈ A ∪ F
  have hEdep : ∀ ω ω', (∀ e, p e → ω e = ω' e) → E ω → E ω' := by
    rintro ω ω' hag ⟨hKu, hFp⟩
    obtain ⟨hFA, hFp⟩ := Finset.mem_erase.1 hFp
    obtain ⟨y, hy, hKy⟩ := Finset.mem_image.1 hFp
    have h1 : Kc S ω' u = A := by
      rw [Kc_dep S ω ω' u (fun e ⟨z, hz, hzK⟩ => hag e ⟨z, hz, by
        rw [hKu] at hzK; exact Finset.mem_union_left _ hzK⟩), hKu]
    have h2 : Kc S ω' y = F := by
      rw [Kc_dep S ω ω' y (fun e ⟨z, hz, hzK⟩ => hag e ⟨z, hz, by
        rw [hKy] at hzK; exact Finset.mem_union_right _ hzK⟩), hKy]
    exact ⟨h1, Finset.mem_erase.2 ⟨hFA, Finset.mem_image.2 ⟨y, hy, h2⟩⟩⟩
  let GS : (Bd Λ → Bool) → ℝ := fun ω => g (Kc S' ω v)
  let ind : (Bd Λ → Bool) → ℝ := fun ω => if E ω then 1 else 0
  have hindDep : ∀ ω ω', (∀ e, p e → ω e = ω' e) → ind ω = ind ω' := by
    intro ω ω' hag
    by_cases h : E ω
    · simp [ind, h, hEdep ω ω' hag h]
    · have h' : ¬ E ω' := fun h' => h (hEdep ω' ω (fun e he => (hag e he).symm) h')
      simp [ind, h, h']
  have hGdep : ∀ ω ω', (∀ e, ¬ p e → ω e = ω' e) → GS ω = GS ω' := by
    intro ω ω' hag
    simp only [GS]
    rw [Kc_depS S' ω ω' v (fun e he => hag e (fun ⟨z, hz, hzC⟩ =>
      (Finset.mem_sdiff.1 (he z hz)).2 hzC))]
  have hEpt : ∀ ω, E ω → (if Kc S ω v ≠ A ∧ Kc S ω v ≠ F then g (Kc S ω v) else 0) ≤ GS ω := by
    rintro ω ⟨hKu, hFp⟩
    obtain ⟨hFA, hFp'⟩ := Finset.mem_erase.1 hFp
    obtain ⟨y, hy, hKy⟩ := Finset.mem_image.1 hFp'
    split_ifs with hcond
    · obtain ⟨hvA, hvF⟩ := hcond
      have hvC : v ∉ A ∪ F := by
        intro hv'
        rcases Finset.mem_union.1 hv' with h | h
        · exact hvA ((Kc_eq_of_mem S ω (by rw [hKu]; exact h)).trans hKu)
        · exact hvF ((Kc_eq_of_mem S ω (by rw [hKy]; exact h)).trans hKy)
      have hC : ∀ a ∈ A ∪ F, ∀ b ∈ S, ∀ hd : ¬ (s(a, b)).IsDiag, ω ⟨s(a, b), hd⟩ = true →
          b ∈ A ∪ F := by
        intro a ha b hb hd ho
        rcases Finset.mem_union.1 ha with h | h
        · refine Finset.mem_union_left _ ?_
          rw [← hKu]; exact Kc_closed S ω (by rw [hKu]; exact h) hb hd ho
        · refine Finset.mem_union_right _ ?_
          rw [← hKy]; exact Kc_closed S ω (by rw [hKy]; exact h) hb hd ho
      by_cases hvS : v ∈ S
      · exact le_of_eq (by simp only [GS]; rw [Kc_restrict S (A ∪ F) ω hvS hvC hC])
      · simp only [GS]
        rw [Kc_of_not_mem S ω hvS, Kc_of_not_mem S' ω (fun h => hvS (Finset.sdiff_subset h))]
    · exact hgn _
  have hGle : Ex I H 0 GS ≤ m := Ex_mono I H hI hH le_rfl fun ω =>
    hgm _ _ (Kc_mono Finset.sdiff_subset ω v)
  have hind0 : 0 ≤ Ex I H 0 ind := Ex_nonneg I H hI hH le_rfl fun ω => by
    simp only [ind]; split_ifs <;> norm_num
  have h1 : ∑ ω, wt I H 0 ω * (ind ω * (m - GS ω)) ≤ ∑ ω, wt I H 0 ω *
      (if E ω then (m - if Kc S ω v ≠ A ∧ Kc S ω v ≠ F then g (Kc S ω v) else 0) else 0) := by
    refine Finset.sum_le_sum fun ω _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg I H hI hH le_rfl ω)
    by_cases h : E ω
    · simp only [ind, h, ↓reduceIte, one_mul]
      linarith [hEpt ω h]
    · simp [ind, h]
  have h2 : ∑ ω, wt I H 0 ω * (ind ω * (m - GS ω)) = Ex I H 0 ind * (m - Ex I H 0 GS) := by
    have := Ex_indep I H 0 p ind GS hindDep hGdep
    have e1 : Ex I H 0 (fun ω => ind ω * (m - GS ω)) =
        m * Ex I H 0 ind - Ex I H 0 (fun ω => ind ω * GS ω) := by
      rw [← Ex_const_mul, ← Ex_sub]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [this] at e1
    unfold Ex at e1 ⊢
    linarith
  calc (0 : ℝ) ≤ Ex I H 0 ind * (m - Ex I H 0 GS) := mul_nonneg hind0 (sub_nonneg.2 hGle)
    _ = _ := h2.symm
    _ ≤ _ := h1

omit [Fintype Λ] [DecidableEq Λ] in
theorem WH_nonneg (H : Sym2 Λ → ℝ) (hH : ∀ e, 0 ≤ H e) (A B : Finset Λ) : 0 ≤ WH H A B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hH _

omit [Fintype Λ] in
theorem A1t_expand (H : Sym2 Λ → ℝ) (S : Finset Λ) (u v : Λ) (f g : Finset Λ → ℝ) (m : ℝ)
    (ω : Bd Λ → Bool) :
    A1t H S u v f g m ω = ∑ A ∈ S.powerset, ∑ F ∈ S.powerset,
      if Kc S ω u = A ∧ F ∈ (part S ω).erase A then
        WH H A F * (f (A ∪ F) - f A) *
          (m - if Kc S ω v ≠ A ∧ Kc S ω v ≠ F then g (Kc S ω v) else 0) else 0 := by
  symm
  rw [Finset.sum_eq_single (Kc S ω u)
    (fun A _ hA => Finset.sum_eq_zero fun F _ => by simp [Ne.symm hA])
    (fun h => absurd (Finset.mem_powerset.2 (Kc_subset S ω u)) h)]
  simp only [true_and]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2]
  · rfl
  · intro F hF
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hF).2
    exact Finset.mem_powerset.2 (Kc_subset S ω y)

theorem A1_nonneg (I H : Sym2 Λ → ℝ) (hI : ∀ e, 0 ≤ I e) (hH : ∀ e, 0 ≤ H e) (S : Finset Λ)
    (u v : Λ) (f g : Finset Λ → ℝ) (hfm : ∀ A B, A ⊆ B → f A ≤ f B)
    (hgm : ∀ A B, A ⊆ B → g A ≤ g B) (hgn : ∀ A, 0 ≤ g A) : 0 ≤ A1 I H S u v f g := by
  set m := Ex I H 0 (fun ω' => g (Kc S ω' v)) with hm
  unfold A1
  simp only [A1t_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun F _ => ?_
  have hc : 0 ≤ WH H A F * (f (A ∪ F) - f A) :=
    mul_nonneg (WH_nonneg H hH A F) (sub_nonneg.2 (hfm _ _ Finset.subset_union_left))
  have := mul_nonneg hc (cond_nonneg I H hI hH S u v g hgm hgn A F)
  rw [Finset.mul_sum] at this
  refine le_of_le_of_eq this (Finset.sum_congr rfl fun ω _ => ?_)
  split_ifs <;> ring

theorem A3_nonneg (I H : Sym2 Λ → ℝ) (hI : ∀ e, 0 ≤ I e) (hH : ∀ e, 0 ≤ H e) (S : Finset Λ)
    (u v : Λ) (f g : Finset Λ → ℝ) (hfn : ∀ A, 0 ≤ f A) (hgn : ∀ A, 0 ≤ g A) :
    0 ≤ A3 I H S u v f g := by
  refine Finset.sum_nonneg fun ω _ => mul_nonneg (wt_nonneg I H hI hH le_rfl ω) ?_
  unfold A3t
  split_ifs
  · exact mul_nonneg (mul_nonneg (WH_nonneg H hH _ _) (hfn _)) (hgn _)
  · exact le_rfl

omit [Fintype Λ] [DecidableEq Λ] in
theorem WH_empty_left (H : Sym2 Λ → ℝ) (B : Finset Λ) : WH H ∅ B = 0 := by simp [WH]

omit [Fintype Λ] [DecidableEq Λ] in
theorem WH_empty_right (H : Sym2 Λ → ℝ) (A : Finset Λ) : WH H A ∅ = 0 := by simp [WH]

theorem A1_zero_left (I H : Sym2 Λ → ℝ) (S : Finset Λ) (u v : Λ) (f g : Finset Λ → ℝ)
    (h : ∀ ω, Kc S ω u = ∅) : A1 I H S u v f g = 0 := by
  unfold A1
  refine Finset.sum_eq_zero fun ω _ => ?_
  unfold A1t
  simp [h ω, WH_empty_left]

theorem A1_zero_right (I H : Sym2 Λ → ℝ) (S : Finset Λ) (u v : Λ) (f g : Finset Λ → ℝ)
    (h : ∀ ω, g (Kc S ω v) = 0) : A1 I H S u v f g = 0 := by
  unfold A1
  refine Finset.sum_eq_zero fun ω _ => ?_
  unfold A1t
  have hm : Ex I H 0 (fun ω' => g (Kc S ω' v)) = 0 := by simp [Ex, h]
  simp [hm, h ω]

theorem degenerate (I H : Sym2 Λ → ℝ) (S : Finset Λ) (u v : Λ) (f g : Finset Λ → ℝ)
    (hf0 : f ∅ = 0) (hg0 : g ∅ = 0)
    (h : (∀ ω, Kc S ω u = ∅) ∨ (∀ ω, Kc S ω v = ∅)) :
    A1 I H S u v f g = 0 ∧ A1 I H S v u g f = 0 ∧ A3 I H S u v f g = 0 ∧
      ∀ t, qf I H f g u v t S = 0 := by
  rcases h with h | h
  · refine ⟨A1_zero_left I H S u v f g h, A1_zero_right I H S v u g f (fun ω => by simp [h, hf0]),
      ?_, fun t => ?_⟩
    · unfold A3; refine Finset.sum_eq_zero fun ω _ => ?_
      unfold A3t; simp [h ω, WH_empty_left]
    · unfold qf; simp [Ex, Gc, h, hf0]
  · refine ⟨A1_zero_right I H S u v f g (fun ω => by simp [h, hg0]), A1_zero_left I H S v u g f h,
      ?_, fun t => ?_⟩
    · unfold A3; refine Finset.sum_eq_zero fun ω _ => ?_
      unfold A3t; simp [h ω, WH_empty_right]
    · unfold qf; simp [Ex, Gc, h, hg0]

theorem core_deriv (I H : Sym2 Λ → ℝ) (hI : ∀ e, 0 ≤ I e) (hH : ∀ e, 0 ≤ H e)
    (f g : Finset Λ → ℝ) (hfm : ∀ A B, A ⊆ B → f A ≤ f B) (hfn : ∀ A, 0 ≤ f A)
    (hgm : ∀ A B, A ⊆ B → g A ≤ g B) (hgn : ∀ A, 0 ≤ g A) (hf0 : f ∅ = 0) (hg0 : g ∅ = 0)
    (S : Finset Λ) (u v : Λ) :
    0 ≤ A1 I H S u v f g ∧ 0 ≤ A1 I H S v u g f ∧ 0 ≤ A3 I H S u v f g ∧
      HasDerivAt (fun t => qf I H f g u v t S)
        (A1 I H S u v f g + A1 I H S v u g f + A3 I H S u v f g) 0 := by
  by_cases huv : u ∈ S ∧ v ∈ S
  · exact ⟨A1_nonneg I H hI hH S u v f g hfm hgm hgn, A1_nonneg I H hI hH S v u g f hgm hfm hfn,
      A3_nonneg I H hI hH S u v f g hfn hgn, hasDerivAt_qf I H S huv.1 huv.2 f g⟩
  · have hd : (∀ ω, Kc S ω u = ∅) ∨ (∀ ω, Kc S ω v = ∅) := by
      by_cases hu : u ∈ S
      · exact Or.inr fun ω => Kc_of_not_mem S ω fun hv => huv ⟨hu, hv⟩
      · exact Or.inl fun ω => Kc_of_not_mem S ω hu
    obtain ⟨h1, h2, h3, h4⟩ := degenerate I H S u v f g hf0 hg0 hd
    refine ⟨h1.ge, h2.ge, h3.ge, ?_⟩
    have : (fun t => qf I H f g u v t S) = fun _ => 0 := funext h4
    rw [this, h1, h2, h3]
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)

theorem wt_congr (I H I' H' : Sym2 Λ → ℝ) (t t' : ℝ)
    (h : ∀ e, I e + t * H e = I' e + t' * H' e) (ω : Bd Λ → Bool) :
    wt I H t ω = wt I' H' t' ω := by
  unfold wt
  exact Finset.prod_congr rfl fun e _ => by rw [h e.1]

theorem qf_congr (I H I' H' : Sym2 Λ → ℝ) (t t' : ℝ)
    (h : ∀ e, I e + t * H e = I' e + t' * H' e) (f g : Finset Λ → ℝ) (u v : Λ)
    (S : Finset Λ) : qf I H f g u v t S = qf I' H' f g u v t' S := by
  unfold qf Ex
  simp only [wt_congr I H I' H' t t' h]

theorem qf_mono_path (I D : Sym2 Λ → ℝ) (hI : ∀ e, 0 ≤ I e) (hD : ∀ e, 0 ≤ D e)
    (f g : Finset Λ → ℝ) (hfm : ∀ A B, A ⊆ B → f A ≤ f B) (hfn : ∀ A, 0 ≤ f A)
    (hgm : ∀ A B, A ⊆ B → g A ≤ g B) (hgn : ∀ A, 0 ≤ g A) (hf0 : f ∅ = 0) (hg0 : g ∅ = 0)
    (S : Finset Λ) (u v : Λ) :
    qf I D f g u v 0 S ≤ qf I D f g u v 1 S := by
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ d : ℝ, 0 ≤ d ∧
      HasDerivAt (fun x => qf I D f g u v x S) d t := by
    intro t ht
    have hI' : ∀ e, 0 ≤ I e + t * D e := fun e => add_nonneg (hI e) (mul_nonneg ht.1 (hD e))
    obtain ⟨h1, h2, h3, h4⟩ := core_deriv (fun e => I e + t * D e) D hI' hD f g hfm hfn hgm hgn
      hf0 hg0 S u v
    refine ⟨_, add_nonneg (add_nonneg h1 h2) h3, ?_⟩
    have eq : (fun x => qf I D f g u v x S) =
        fun x => qf (fun e => I e + t * D e) D f g u v (x - t) S := by
      funext x
      exact qf_congr _ _ _ _ _ _ (fun e => by ring) f g u v S
    rw [eq]
    apply HasDerivAt.comp_sub_const (f := fun x => qf (fun e => I e + t * D e) D f g u v x S) t t
    rw [sub_self]
    exact h4
  have hm : MonotoneOn (fun x => qf I D f g u v x S) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro x hx
      obtain ⟨_, _, hd⟩ := hder x hx
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_, _, hd⟩ := hder x (interior_subset hx)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_, h, hd⟩ := hder x (interior_subset hx)
      rw [hd.deriv]
      exact h
  exact hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

theorem qf_mono_intensity (I J H : Sym2 Λ → ℝ) (hJ : ∀ e, 0 ≤ J e) (hJI : ∀ e, J e ≤ I e)
    (f g : Finset Λ → ℝ) (hfm : ∀ A B, A ⊆ B → f A ≤ f B) (hfn : ∀ A, 0 ≤ f A)
    (hgm : ∀ A B, A ⊆ B → g A ≤ g B) (hgn : ∀ A, 0 ≤ g A) (hf0 : f ∅ = 0) (hg0 : g ∅ = 0)
    (S : Finset Λ) (u v : Λ) :
    qf J H f g u v 0 S ≤ qf I H f g u v 0 S := by
  let D := fun e => I e - J e
  calc
    _ = qf J D f g u v 0 S := qf_congr _ _ _ _ _ _ (fun e => by simp) f g u v S
    _ ≤ qf J D f g u v 1 S := qf_mono_path J D hJ (fun e => sub_nonneg.2 (hJI e))
        f g hfm hfn hgm hgn hf0 hg0 S u v
    _ = _ := qf_congr _ _ _ _ _ _ (fun e => by dsimp [D]; ring) f g u v S

theorem wt_zero_of_open (J H : Sym2 Λ → ℝ) (ω : Bd Λ → Bool) (e : Bd Λ)
    (he : J e.1 = 0) (ho : ω e = true) : wt J H 0 ω = 0 := by
  unfold wt
  exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he, ho])

theorem Ex_zero (H : Sym2 Λ → ℝ) (F : (Bd Λ → Bool) → ℝ) :
    Ex 0 H 0 F = F (fun _ => false) := by
  unfold Ex
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [wt]
  · intro ω _ hω
    obtain ⟨e, he⟩ := Function.ne_iff.mp hω
    rw [wt_zero_of_open 0 H ω e rfl (by simpa using he), zero_mul]
  · simp

/-- With zero intensities the clusters are deterministic. This gives the initial
value for the comparison when the smaller domain omits a root. -/
theorem qf_nonneg (I H : Sym2 Λ → ℝ) (hI : ∀ e, 0 ≤ I e)
    (f g : Finset Λ → ℝ) (hfm : ∀ A B, A ⊆ B → f A ≤ f B) (hfn : ∀ A, 0 ≤ f A)
    (hgm : ∀ A B, A ⊆ B → g A ≤ g B) (hgn : ∀ A, 0 ≤ g A) (hf0 : f ∅ = 0) (hg0 : g ∅ = 0)
    (S : Finset Λ) (u v : Λ) : 0 ≤ qf I H f g u v 0 S := by
  refine le_trans ?_ (qf_mono_intensity I 0 H (fun _ => le_rfl) hI f g hfm hfn hgm hgn
    hf0 hg0 S u v)
  rw [qf, Ex_zero, Ex_zero, Ex_zero, Gc]
  split_ifs
  · exact sub_nonneg.mpr le_rfl
  · rw [sub_zero]
    exact mul_nonneg (hfn _) (hgn _)

/-- Restricting the domain has the same effect on the surviving roots as setting
all rates outside the smaller domain to zero. -/
theorem Ex_restrict (I H : Sym2 Λ → ℝ) {S T : Finset Λ} (hT : T ⊆ S)
    {u v : Λ} (hu : u ∈ T) (hv : v ∈ T) (F : Finset Λ → Finset Λ → ℝ) :
    Ex I H 0 (fun ω => F (Kc T ω u) (Kc T ω v)) =
      Ex (genJ T I) H 0 (fun ω => F (Kc S ω u) (Kc S ω v)) := by
  calc
    _ = Ex (genJ T I) H 0 (fun ω => F (Kc T ω u) (Kc T ω v)) := by
      simp only [Ex, wt_eq]
      refine sum_marginal (fun e : Bd Λ => ∀ z ∈ e.1, z ∈ T) _ _ ?_ _ ?_
      · intro e he
        rw [genJ_of T I he]
      · intro ω ω' hag
        rw [Kc_depS T ω ω' u hag, Kc_depS T ω ω' v hag]
    _ = _ := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hw : wt (genJ T I) H 0 ω = 0
      · simp only [hw, zero_mul]
      have hω : ∀ e : Bd Λ, ¬ (∀ z ∈ e.1, z ∈ T) → ω e = false := by
        intro e he
        cases ho : ω e with
        | false => rfl
        | true => exact (hw (wt_zero_of_open _ _ ω e (genJ_of_not T I he) ho)).elim
      simp only [Kc_support hT ω hω hu, Kc_support hT ω hω hv]

theorem qf_domain (I H : Sym2 Λ → ℝ) (hI : ∀ e, 0 ≤ I e)
    (f g : Finset Λ → ℝ) (hfm : ∀ A B, A ⊆ B → f A ≤ f B) (hfn : ∀ A, 0 ≤ f A)
    (hgm : ∀ A B, A ⊆ B → g A ≤ g B) (hgn : ∀ A, 0 ≤ g A) (hf0 : f ∅ = 0) (hg0 : g ∅ = 0)
    (S : Finset Λ) (u v : Λ) (T : Finset Λ) (hT : T ⊆ S) :
    qf I H f g u v 0 T ≤ qf I H f g u v 0 S := by
  by_cases huv : u ∈ T ∧ v ∈ T
  · have hJ : ∀ e, 0 ≤ genJ T I e := by
      intro e; unfold genJ; split; exacts [hI e, le_rfl]
    have hJI : ∀ e, genJ T I e ≤ I e := by
      intro e; unfold genJ; split; exacts [le_rfl, hI e]
    refine le_trans (le_of_eq ?_) (qf_mono_intensity I (genJ T I) H hJ hJI f g
      hfm hfn hgm hgn hf0 hg0 S u v)
    unfold qf Gc
    rw [Ex_restrict I H hT huv.1 huv.2 (fun A _ => f A),
      Ex_restrict I H hT huv.1 huv.2 (fun _ C => g C),
      Ex_restrict I H hT huv.1 huv.2 (fun A C => if A ≠ C then f A * g C else 0)]
  · have hd : (∀ ω, Kc T ω u = ∅) ∨ (∀ ω, Kc T ω v = ∅) := by
      by_cases hu : u ∈ T
      · exact Or.inr fun ω => Kc_of_not_mem T ω fun hv => huv ⟨hu, hv⟩
      · exact Or.inl fun ω => Kc_of_not_mem T ω hu
    rw [(degenerate I H T u v f g hf0 hg0 hd).2.2.2 0]
    exact qf_nonneg I H hI f g hfm hfn hgm hgn hf0 hg0 S u v

def Good (f : Finset Λ → ℝ) : Prop :=
  (∀ A B, A ⊆ B → f A ≤ f B) ∧ (∀ A, 0 ≤ f A) ∧ f ∅ = 0

omit [Fintype Λ] [DecidableEq Λ] in
theorem good_pow (p : ℕ+) : Good (fun A : Finset Λ => (A.card : ℝ) ^ (p : ℕ)) := by
  refine ⟨fun A B h => ?_, fun A => ?_, ?_⟩
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_le_card h)) _
  · positivity
  · simp [zero_pow p.pos.ne']

omit [Fintype Λ] in
theorem good_mem (z : Λ) : Good (fun A : Finset Λ => if z ∈ A then 1 else 0) := by
  refine ⟨fun A B h => ?_, fun A => ?_, ?_⟩
  · by_cases hz : z ∈ A
    · simp [hz, h hz]
    · simp only [hz, ↓reduceIte]; split <;> norm_num
  · by_cases h : z ∈ A <;> simp [h]
  · simp

theorem general (I H : Sym2 Λ → ℝ) (hI : ∀ e, 0 ≤ I e) (hH : ∀ e, 0 ≤ H e) (u v : Λ)
    {f g : Finset Λ → ℝ} (hf : Good f) (hg : Good g) (S : Finset Λ) :
    0 ≤ A1 I H S u v f g ∧ 0 ≤ A1 I H S v u g f ∧ 0 ≤ A3 I H S u v f g ∧
      HasDerivWithinAt (fun t => qf I H f g u v t S)
        (A1 I H S u v f g + A1 I H S v u g f + A3 I H S u v f g) (Ici 0) 0 ∧
      ∀ T ⊆ S, qf I H f g u v 0 T ≤ qf I H f g u v 0 S := by
  obtain ⟨ha, hb, hc, hd⟩ := core_deriv I H hI hH f g hf.1 hf.2.1 hg.1 hg.2.1 hf.2.2 hg.2.2 S u v
  exact ⟨ha, hb, hc, hd.hasDerivWithinAt,
    qf_domain I H hI f g hf.1 hf.2.1 hg.1 hg.2.1 hf.2.2 hg.2.2 S u v⟩

omit [Fintype Λ] in
theorem specialize_claim (claim : (Finset Λ → ℝ) → (Finset Λ → ℝ) → Prop)
    (h : ∀ f g, Good f → Good g → claim f g) :
    (∀ p q : ℕ+, claim (fun A => (A.card : ℝ) ^ (p : ℕ))
      (fun A => (A.card : ℝ) ^ (q : ℕ))) ∧
    ∀ z y : Λ, claim (fun A => if z ∈ A then 1 else 0) (fun A => if y ∈ A then 1 else 0) :=
  ⟨fun p q => h _ _ (good_pow p) (good_pow q), fun z y => h _ _ (good_mem z) (good_mem y)⟩

end Auxiliary553

open Auxiliary553

set_option linter.unusedVariables false in
/-- Use the finite product weights and unordered bonds of the finite merger generator, now with
arbitrary initial intensities and a nonnegative intensity direction. The active vertex set is
reduced in the domain comparison, and a removed root contributes zero. -/
theorem finite_exterior_deficit_intensity_derivative_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (instF : Fintype Λ) (instD : DecidableEq Λ)
    (J : Sym2 Λ → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (hβ : 0 ≤ β),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (I H : Sym2 Λ → ℝ)
    (hI : ∀ e, 0 ≤ I e) (hH : ∀ e, 0 ≤ H e) (u v : Λ) :
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun t ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(I e.1 + t * H e.1))
        else Real.exp (-(I e.1 + t * H e.1))
    let K : Finset Λ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Λ → Finset Λ := fun S ω x =>
      S.filter fun y =>
        x ∈ S ∧ Relation.ReflTransGen
          (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ h : ¬ (s(a, b)).IsDiag, ω ⟨s(a, b), h⟩ = true) x y
    let W (A B : Finset Λ) := ∑ a ∈ A, ∑ b ∈ B, H s(a, b)
    let claim (f g : Finset Λ → ℝ) :=
      let mean (t : ℝ) (S : Finset Λ) (x : Λ) (F : Finset Λ → ℝ) :=
        ∑ ω, weight t ω * F (K S ω x)
      let q (t : ℝ) (S : Finset Λ) :=
        mean t S u f * mean t S v g -
          ∑ ω, weight t ω * (if K S ω u ≠ K S ω v then f (K S ω u) * g (K S ω v) else 0)
      ∀ S : Finset Λ,
        let part (ω : {e : Sym2 Λ // ¬ e.IsDiag} → Bool) := S.image (K S ω)
        let a₁ := ∑ ω, weight 0 ω *
          ∑ F ∈ (part ω).erase (K S ω u),
            W (K S ω u) F * (f (K S ω u ∪ F) - f (K S ω u)) *
              (mean 0 S v g - if K S ω v ≠ K S ω u ∧ K S ω v ≠ F then g (K S ω v) else 0)
        let a₂ := ∑ ω, weight 0 ω *
          ∑ F ∈ (part ω).erase (K S ω v),
            W (K S ω v) F * (g (K S ω v ∪ F) - g (K S ω v)) *
              (mean 0 S u f - if K S ω u ≠ K S ω v ∧ K S ω u ≠ F then f (K S ω u) else 0)
        let a₃ := ∑ ω, weight 0 ω *
          (if K S ω u ≠ K S ω v then W (K S ω u) (K S ω v) * f (K S ω u) * g (K S ω v)
            else 0)
        0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧
        HasDerivWithinAt (fun t => q t S) (a₁ + a₂ + a₃) (Ici 0) 0 ∧
        ∀ S' ⊆ S, q 0 S' ≤ q 0 S
    (∀ p q : ℕ+, claim (fun A => (A.card : ℝ) ^ (p : ℕ))
      (fun A => (A.card : ℝ) ^ (q : ℕ))) ∧
    ∀ z y : Λ, claim (fun A => if z ∈ A then 1 else 0) (fun A => if y ∈ A then 1 else 0) := by
  -- For arbitrary initial intensities we differentiate the finite product directly.
  -- Conditioning also follows directly from the disjoint sets of bond coordinates.
  clear h_merger_generator_deriv h_cluster_conditioning_indep
  intro weight K W claim
  refine specialize_claim claim ?_
  intro f g hf hg
  have h := general I H hI hH u v hf hg
  dsimp only [A1, A3, A1t, A3t, qf, Gc, part, WH, Ex, wt, Kc, rel, Bd] at h
  exact h

end Z6
