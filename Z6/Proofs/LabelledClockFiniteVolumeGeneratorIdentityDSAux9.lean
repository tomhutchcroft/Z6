module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Proofs.LabelledClockFiniteVolumeGeneratorIdentityDSAux8

/-!
# The seed part is the merger source

Off `W = V ∪ K_x`, the seed part of the opening sum on `K_x` has, at each appended root `z`, the
domain difference `τ^W(y,y') - τ^(W ∪ K_z)(y,y')`, whose average is `P^W(z, y' ∈ K_y^W)`: it is
the merger of the two root clusters `K_x` and `K_y`. The configuration off `W ∪ K_u` may be
replaced by an independent copy (`p3_ind`).
-/

open MeasureTheory
open scoped NNReal ENNReal

@[expose] public section
noncomputable section

namespace Z6
namespace Auxiliary2576

open Z6.TreeWitnesses (Site)
open PercLib.Probability.FiniteProfile

section Lin

variable (L : ℕ) (box : Finset Site) (s : ℝ)

theorem p3_Ex_add (Φ Ψ : (Bond → Bool) → ℂ) :
    Ex L box s (fun ω => Φ ω + Ψ ω) = Ex L box s Φ + Ex L box s Ψ := by
  unfold Ex
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _

theorem p3_Ex_sub (Φ Ψ : (Bond → Bool) → ℂ) :
    Ex L box s (fun ω => Φ ω - Ψ ω) = Ex L box s Φ - Ex L box s Ψ := by
  unfold Ex
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_sub _ _ _

theorem p3_Ex_mul (c : ℂ) (Φ : (Bond → Bool) → ℂ) :
    Ex L box s (fun ω => c * Φ ω) = c * Ex L box s Φ := by
  unfold Ex
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem p3_Ex_sum {ι : Type*} (S : Finset ι) (Φ : ι → (Bond → Bool) → ℂ) :
    Ex L box s (fun ω => ∑ i ∈ S, Φ i ω) = ∑ i ∈ S, Ex L box s (Φ i) := by
  unfold Ex
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem p3_Ex_congr {Φ Ψ : (Bond → Bool) → ℂ} (h : ∀ η, Φ (ext box η) = Ψ (ext box η)) :
    Ex L box s Φ = Ex L box s Ψ := by
  unfold Ex
  exact Finset.sum_congr rfl fun η _ => by rw [h]

end Lin

/-- The configuration off `W ∪ K_u^W` may be replaced by an independent copy. -/
theorem p3_ind (L : ℕ) (box : Finset Site) (s : ℝ) (W : Finset Site) {u : Site}
    (hu : u ∈ box) (H : Finset Site → (Bond → Bool) → ℂ)
    (hinv : ∀ C ω, H C (closeAt (W ∪ C) ω) = H C ω) :
    Ex L box s (fun ω => H (p3_cl box W ω u) ω) =
      Ex L box s (fun ω => Ex L box s (fun ω' => H (p3_cl box W ω u) ω')) := by
  rw [p3_condI L box s W hu H hinv,
    p3_condI L box s W hu (fun C _ => Ex L box s (H C)) fun _ _ => rfl]
  simp only [p3_Ex_const]

theorem p3_clusterOff_closeAt_union (W C : Finset Site) (ω : Bond → Bool) (v : Site) :
    clusterOff (W ∪ C) (closeAt W ω) v = clusterOff (W ∪ C) ω v :=
  p3_clusterOff_closeAt Finset.subset_union_left ω v

theorem p3_cl_closeAt_self (box W C : Finset Site) (ω : Bond → Bool) (v : Site) :
    p3_cl box (W ∪ C) (closeAt (W ∪ C) ω) v = p3_cl box (W ∪ C) ω v :=
  p3_cl_closeAt box (subset_refl _) ω v

theorem p3_clusterOff_closeAt_self (W : Finset Site) (ω : Bond → Bool) (v : Site) :
    clusterOff W (closeAt W ω) v = clusterOff W ω v :=
  p3_clusterOff_closeAt (subset_refl _) ω v

open Classical in
/-- At an appended root `z ∉ W`, the average domain difference is the probability that `z`
and `y'` are both joined to `y` off `W`. -/
theorem p3_E1 (L : ℕ) (box : Finset Site) (s : ℝ) (W : Finset Site) {y z y' : Site}
    (hy : y ∈ box) (hz : z ∈ box) (hy' : y' ∈ box) :
    Ex L box s (fun ω => ((tauF (PR L box s) W y y' -
        tauF (PR L box s) (W ∪ p3_cl box W ω z) y y' : ℝ) : ℂ)) =
      Ex L box s (fun ω =>
        if z ∈ p3_cl box W ω y ∧ y' ∈ p3_cl box W ω y then 1 else 0) := by
  have h1 : Ex L box s (fun ω => ((tauF (PR L box s) W y y' -
      tauF (PR L box s) (W ∪ p3_cl box W ω z) y y' : ℝ) : ℂ)) =
      Ex L box s (fun ω => (if y' ∈ clusterOff W ω y then 1 else 0) -
        if y' ∈ clusterOff (W ∪ p3_cl box W ω z) ω y then 1 else 0) := by
    simp only [Complex.ofReal_sub]
    rw [p3_Ex_sub, p3_Ex_sub, p3_Ex_const, p3_tau_eq]
    congr 1
    simp only [p3_tau_eq]
    exact (p3_ind L box s W hz (fun C ω => if y' ∈ clusterOff (W ∪ C) ω y then 1 else 0)
      fun C ω => by simp only [p3_clusterOff_closeAt_self]).symm
  rw [h1]
  refine p3_Ex_congr L box s fun η => ?_
  set Kz := p3_cl box W (ext box η) z
  have hKz : clusterOff W (ext box η) z = (Kz : Set Site) := (p3_coe_cl η hz).symm
  have hmem : ∀ v, v ∈ box → (v ∈ clusterOff W (ext box η) y ↔ v ∈ p3_cl box W (ext box η) y) :=
    fun v hv => by rw [p3_mem_cl]; tauto
  by_cases hyK : y ∈ Kz
  · have hzy : z ∈ p3_cl box W (ext box η) y := (p3_mem_cl_comm hy hz).2 hyK
    rw [p3_clusterOff_union_of_mem hyK]
    simp [hzy, hmem y' hy']
  · have hzy : z ∉ p3_cl box W (ext box η) y := fun h => hyK ((p3_mem_cl_comm hy hz).1 h)
    rw [p3_clusterOff_union hKz hyK]
    simp [hzy]

open Classical in
/-- The seed part of the opening sum on `K_x^V`: at each appended root `z`, the seed-weighted
domain difference averages to the event that `z` and `y'` lie in `K_y^(V ∪ K_x)`. -/
theorem p3_D4 (L : ℕ) (box : Finset Site) (t : ℝ) (V : Finset Site) (f : Site → ℂ)
    {x y : Site} (hx : x ∈ box) (hy : y ∈ box) :
    Ex L box t (fun ω => ∑ z ∈ (box \ V) \ p3_cl box V ω x,
        (attachWeight L (p3_cl box V ω x) z : ℂ) *
          p3_T box (PR L box t) f y (p3_cl box V ω x) (V ∪ p3_cl box V ω x)
            (V ∪ p3_cl box V ω x ∪ p3_cl box V ω z)) =
      Ex L box t (fun ω => ∑ z ∈ (box \ V) \ p3_cl box V ω x,
        (attachWeight L (p3_cl box V ω x) z : ℂ) *
          ∑ x' ∈ p3_cl box V ω x, ∑ y' ∈ box, f (y' - x') *
            if z ∈ p3_cl box (V ∪ p3_cl box V ω x) ω y ∧
                y' ∈ p3_cl box (V ∪ p3_cl box V ω x) ω y then 1 else 0) := by
  set H1 : Finset Site → (Bond → Bool) → ℂ := fun A ω => ∑ z ∈ (box \ V) \ A,
    (attachWeight L A z : ℂ) * p3_T box (PR L box t) f y A (V ∪ A) (V ∪ A ∪ p3_cl box (V ∪ A) ω z)
    with hH1
  set H2 : Finset Site → (Bond → Bool) → ℂ := fun A ω => ∑ z ∈ (box \ V) \ A,
    (attachWeight L A z : ℂ) * ∑ x' ∈ A, ∑ y' ∈ box, f (y' - x') *
      if z ∈ p3_cl box (V ∪ A) ω y ∧ y' ∈ p3_cl box (V ∪ A) ω y then 1 else 0 with hH2
  have e1 : Ex L box t (fun ω => ∑ z ∈ (box \ V) \ p3_cl box V ω x,
        (attachWeight L (p3_cl box V ω x) z : ℂ) *
          p3_T box (PR L box t) f y (p3_cl box V ω x) (V ∪ p3_cl box V ω x)
            (V ∪ p3_cl box V ω x ∪ p3_cl box V ω z)) =
      Ex L box t (fun ω => H1 (p3_cl box V ω x) ω) := by
    refine p3_Ex_congr L box t fun η => Finset.sum_congr rfl fun z hz => ?_
    rw [p3_cl_union box (p3_coe_cl η hx).symm (Finset.mem_sdiff.1 hz).2]
  rw [e1, p3_ind L box t V hx H1 fun A ω => by simp only [hH1, p3_cl_closeAt_self],
    p3_ind L box t V hx H2 fun A ω => by simp only [hH2, p3_cl_closeAt_self]]
  congr 1
  funext ω
  generalize p3_cl box V ω x = A
  simp only [hH1, hH2]
  rw [p3_Ex_sum, p3_Ex_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' := Finset.mem_sdiff.1 hz
  rw [p3_Ex_mul, p3_Ex_mul]
  congr 1
  unfold p3_T
  rw [p3_Ex_sum, p3_Ex_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [p3_Ex_sum, p3_Ex_sum]
  refine Finset.sum_congr rfl fun y' hy' => ?_
  rw [p3_Ex_mul, p3_Ex_mul]
  congr 1
  exact p3_E1 L box t (V ∪ A) hy (Finset.mem_sdiff.1 hz'.1).1 hy'

open Classical in
/-- The intensity derivative of `τ^W(y,y')`: the rate of appending the cluster of `y'` to
`K_y^W`. -/
theorem p3_tauD_eq (L : ℕ) (box : Finset Site) (t : ℝ) (W : Finset Site) {y : Site}
    (hy : y ∈ box) (y' : Site) :
    (tauF (PR' L box t) W y y' : ℂ) =
      Ex L box t (fun ω => ∑ z ∈ (box \ W) \ p3_cl box W ω y,
        (attachWeight L (p3_cl box W ω y) z : ℂ) * if y' ∈ p3_cl box W ω z then 1 else 0) := by
  by_cases hyW : y ∈ W
  · have h0 : tauF (PR' L box t) W y y' = 0 := by
      simp [tauF, PR', p3_clusterOff_of_mem hyW]
    rw [h0, Complex.ofReal_zero]
    unfold Ex
    simp [p3_cl_of_mem box hyW, attachWeight]
  have hind : ∀ η : boxBonds box → Bool,
      (if ext box η ∈ {ω | y' ∈ clusterOff W ω y} then (1 : ℝ) else 0) =
        ((fun B : Finset Site => if y' ∈ B then (1 : ℝ) else 0)
          (p3_cl box W (ext box η) y)) := by
    intro η
    simp only [Set.mem_ofPred_eq, ← p3_coe_cl η hy, Finset.mem_coe]
  unfold tauF PR' Ex
  simp only [hind]
  push_cast
  refine Finset.sum_congr rfl fun η _ => ?_
  congr 1
  have := p3_russo_cl L box W hyW (fun B => if y' ∈ B then (1 : ℂ) else 0) η
  simp only [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_one, Complex.ofReal_zero] at this ⊢
  rw [this]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' := Finset.mem_sdiff.1 hz
  have hz'' := Finset.mem_sdiff.1 hz'.1
  have hd := p3_disjoint_cl (ext box η) hz''.1 hz''.2 hz'.2
  congr 1
  by_cases h1 : y' ∈ p3_cl box W (ext box η) y
  · have h2 : y' ∉ p3_cl box W (ext box η) z := Finset.disjoint_left.1 hd h1
    simp [h1, h2]
  · simp [h1]

open Classical in
/-- The appending rate of the cluster of `y'` to `K_y^W`. -/
def p3_Psi (L : ℕ) (box W : Finset Site) (ω : Bond → Bool) (y y' : Site) : ℂ :=
  ∑ z ∈ (box \ W) \ p3_cl box W ω y,
    (attachWeight L (p3_cl box W ω y) z : ℂ) * if y' ∈ p3_cl box W ω z then 1 else 0

theorem p3_attachWeight_empty (L : ℕ) (z : Site) : attachWeight L ∅ z = 0 := by
  simp [attachWeight]

theorem p3_swap3 {S Z B : Finset Site} {C : Site → Finset Site} (hC : ∀ z ∈ Z, C z ⊆ B)
    (a : Site → ℂ) (g : Site → Site → ℂ) :
    open Classical in
    ∑ x' ∈ S, ∑ y' ∈ B, g x' y' * ∑ z ∈ Z, a z * (if y' ∈ C z then 1 else 0) =
      ∑ z ∈ Z, a z * ∑ w ∈ C z, ∑ x' ∈ S, g x' w := by
  classical
  calc _ = ∑ x' ∈ S, ∑ y' ∈ B, ∑ z ∈ Z, a z * (if y' ∈ C z then g x' y' else 0) := by
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> ring
    _ = ∑ z ∈ Z, a z * ∑ x' ∈ S, ∑ y' ∈ B, (if y' ∈ C z then g x' y' else 0) := by
        rw [Finset.sum_congr rfl fun x' _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun z hz => ?_
        congr 1
        rw [Finset.sum_comm]
        have h : ∀ y', ∑ x' ∈ S, (if y' ∈ C z then g x' y' else 0) =
            if y' ∈ C z then ∑ x' ∈ S, g x' y' else 0 := fun y' => by split_ifs <;> simp
        simp_rw [h]
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hC z hz)]

open Classical in
/-- Pointwise matching of the second-root parts after both conditionings. -/
theorem p3_D5_pt (L : ℕ) (box V : Finset Site) (f : Site → ℂ) {x y : Site} (hx : x ∈ box)
    (hy : y ∈ box) (ω : Bond → Bool)
    (hcoe : ∀ u ∈ box, clusterOff V ω u = (p3_cl box V ω u : Set Site)) :
    ∑ x' ∈ p3_cl box V ω x, ∑ y' ∈ box, f (y' - x') *
        p3_Psi L box (V ∪ p3_cl box V ω x) ω y y' =
      ∑ z ∈ (box \ V) \ p3_cl box V ω y,
        (attachWeight L (p3_cl box V ω y) z : ℂ) *
          ∑ w ∈ p3_cl box (V ∪ p3_cl box V ω y) ω z, ∑ x' ∈ box,
            f (-(x' - w)) * if x' ∈ clusterOff (V ∪ p3_cl box V ω y ∪
              p3_cl box (V ∪ p3_cl box V ω y) ω z) ω x then 1 else 0 := by
  have hKx := hcoe x hx
  have hKy := hcoe y hy
  by_cases hyK : y ∈ p3_cl box V ω x
  · have hxK : x ∈ p3_cl box V ω y := (p3_mem_cl_comm hx hy).1 hyK
    unfold p3_Psi
    rw [p3_cl_union_mem box hyK]
    simp only [p3_attachWeight_empty, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
      mul_zero]
    symm
    refine Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun x' _ => ?_)
    rw [p3_clusterOff_of_mem (Finset.mem_union_left _ (Finset.mem_union_right V hxK))]
    simp
  have hxK : x ∉ p3_cl box V ω y := fun h => hyK ((p3_mem_cl_comm hy hx).1 h)
  unfold p3_Psi
  rw [p3_cl_union box hKx hyK,
    p3_swap3 (fun z _ => p3_cl_subset box (V ∪ p3_cl box V ω x) ω z) _
      (fun x' y' => f (y' - x'))]
  have hset : ((box \ V) \ p3_cl box V ω y).filter (fun z => z ∉ p3_cl box V ω x) =
      (box \ (V ∪ p3_cl box V ω x)) \ p3_cl box V ω y := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [← hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' := Finset.mem_sdiff.1 hz
  have hzb := (Finset.mem_sdiff.1 hz'.1).1
  rw [p3_cl_union box hKy hz'.2]
  by_cases hzK : z ∈ p3_cl box V ω x
  · have hxz : x ∈ p3_cl box V ω z := (p3_mem_cl_comm hzb hx).2 hzK
    simp only [hzK, not_true_eq_false, ite_false]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun x' _ => ?_)
    rw [p3_clusterOff_of_mem (Finset.mem_union_right _ hxz)]
    simp
  · simp only [hzK, not_false_eq_true, ite_true]
    rw [p3_cl_union box hKx hzK]
    congr 1
    have hxz : x ∉ p3_cl box V ω z := fun h => hzK ((p3_mem_cl_comm hzb hx).1 h)
    have hKz' : clusterOff (V ∪ p3_cl box V ω y) ω z = (p3_cl box V ω z : Set Site) := by
      rw [p3_clusterOff_union hKy hz'.2]
      exact hcoe z hzb
    rw [p3_clusterOff_union hKz' hxz, p3_clusterOff_union hKy hxK, hKx]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Finset.mem_coe, mul_ite, mul_one, mul_zero, neg_sub]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (p3_cl_subset box V ω x)]

open Classical in
open Classical in
theorem p3_sum_box_ind {box K : Finset Site} (hK : K ⊆ box) (g : Site → Site → ℂ) :
    ∑ x' ∈ box, ∑ y' ∈ box, g x' y' * (if x' ∈ K then 1 else 0) =
      ∑ x' ∈ K, ∑ y' ∈ box, g x' y' := by
  calc _ = ∑ x' ∈ K, ∑ y' ∈ box, g x' y' * (if x' ∈ K then 1 else 0) :=
        (Finset.sum_subset hK fun x' _ hx' => by simp [hx']).symm
    _ = _ := Finset.sum_congr rfl fun x' hx' => by simp [hx']

open Classical in
/-- The second-root part: the average of `G'(K_x^V)` is the attachment and appended-cluster
parts at the second root, with the phase reversed. -/
theorem p3_D5 (L : ℕ) (box : Finset Site) (t : ℝ) (V : Finset Site) (f : Site → ℂ)
    {x y : Site} (hx : x ∈ box) (hy : y ∈ box) :
    Ex L box t (fun ω => p3_G box (PR' L box t) V f y (p3_cl box V ω x)) =
      Ex L box t (fun ω => ∑ z ∈ (box \ V) \ p3_cl box V ω y,
        (attachWeight L (p3_cl box V ω y) z : ℂ) *
          p3_T box (PR L box t) (fun d => f (-d)) x (p3_cl box V ω z) V
            (V ∪ p3_cl box V ω y ∪ p3_cl box V ω z)) := by
  -- left side: replace the derivative off `V ∪ K_x` by its appending rate
  set H : Finset Site → (Bond → Bool) → ℂ := fun A ω => ∑ x' ∈ A, ∑ y' ∈ box, f (y' - x') *
    ((tauF (PR' L box t) V y y' : ℂ) - p3_Psi L box (V ∪ A) ω y y') with hH
  have hHinv : ∀ A ω, H A (closeAt (V ∪ A) ω) = H A ω := fun A ω => by
    simp only [hH, p3_Psi, p3_cl_closeAt_self]
  have hEH : ∀ A, Ex L box t (H A) = p3_G box (PR' L box t) V f y A := by
    intro A
    simp only [hH, p3_G, p3_T]
    rw [p3_Ex_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [p3_Ex_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [p3_Ex_mul, p3_Ex_sub, p3_Ex_const, Complex.ofReal_sub,
      p3_tauD_eq L box t (V ∪ A) hy y']
    rfl
  have hLHS : Ex L box t (fun ω => p3_G box (PR' L box t) V f y (p3_cl box V ω x)) =
      Ex L box t (fun ω => H (p3_cl box V ω x) ω) := by
    rw [p3_ind L box t V hx H hHinv]
    simp only [hEH]
  rw [hLHS]
  have hsplitL : (fun ω => H (p3_cl box V ω x) ω) = fun ω =>
      (∑ x' ∈ box, ∑ y' ∈ box, f (y' - x') * (tauF (PR' L box t) V y y' : ℂ) *
          (if x' ∈ p3_cl box V ω x then 1 else 0)) -
        ∑ x' ∈ p3_cl box V ω x, ∑ y' ∈ box, f (y' - x') *
          p3_Psi L box (V ∪ p3_cl box V ω x) ω y y' := by
    funext ω
    simp only [hH, mul_sub, Finset.sum_sub_distrib]
    congr 1
    exact (p3_sum_box_ind (p3_cl_subset box V ω x) _).symm
  have hsplitR : (fun ω => ∑ z ∈ (box \ V) \ p3_cl box V ω y,
      (attachWeight L (p3_cl box V ω y) z : ℂ) *
        p3_T box (PR L box t) (fun d => f (-d)) x (p3_cl box V ω z) V
          (V ∪ p3_cl box V ω y ∪ p3_cl box V ω z)) = fun ω =>
      (∑ z ∈ (box \ V) \ p3_cl box V ω y, (attachWeight L (p3_cl box V ω y) z : ℂ) *
        ∑ w ∈ p3_cl box V ω z, ∑ x' ∈ box, f (-(x' - w)) * (tauF (PR L box t) V x x' : ℂ)) -
      ∑ z ∈ (box \ V) \ p3_cl box V ω y, (attachWeight L (p3_cl box V ω y) z : ℂ) *
        ∑ w ∈ p3_cl box V ω z, ∑ x' ∈ box, f (-(x' - w)) *
          (tauF (PR L box t) (V ∪ p3_cl box V ω y ∪ p3_cl box V ω z) x x' : ℂ) := by
    funext ω
    simp only [p3_T, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
  rw [hsplitL, hsplitR, p3_Ex_sub, p3_Ex_sub]
  congr 1
  · -- first parts: both are `∑ f τ^V(x,x') τ'^V(y,y')`
    have hR1 : ∀ ω, (∑ z ∈ (box \ V) \ p3_cl box V ω y, (attachWeight L (p3_cl box V ω y) z : ℂ) *
        ∑ w ∈ p3_cl box V ω z, ∑ x' ∈ box, f (-(x' - w)) * (tauF (PR L box t) V x x' : ℂ)) =
        ∑ x' ∈ box, ∑ y' ∈ box, f (y' - x') * (tauF (PR L box t) V x x' : ℂ) *
          p3_Psi L box V ω y y' := by
      intro ω
      unfold p3_Psi
      rw [p3_swap3 (fun z _ => p3_cl_subset box V ω z)]
      simp only [neg_sub]
    simp only [hR1]
    rw [p3_Ex_sum, p3_Ex_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [p3_Ex_sum, p3_Ex_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [p3_Ex_mul, p3_Ex_mul, p3_tauD_eq L box t V hy y', p3_tau_eq L box t V x x']
    have hc : Ex L box t (fun ω => if x' ∈ p3_cl box V ω x then (1 : ℂ) else 0) =
        Ex L box t (fun ω => if x' ∈ clusterOff V ω x then 1 else 0) :=
      p3_Ex_congr L box t fun η => by
        rw [← p3_coe_cl η hx]
        by_cases h : x' ∈ p3_cl box V (ext box η) x <;> simp [h]
    rw [hc]
    unfold p3_Psi
    ring
  · set Q1 : Finset Site → (Bond → Bool) → ℂ := fun B ω => ∑ z ∈ (box \ V) \ B,
      (attachWeight L B z : ℂ) * ∑ w ∈ p3_cl box (V ∪ B) ω z, ∑ x' ∈ box,
        f (-(x' - w)) * if x' ∈ clusterOff (V ∪ B ∪ p3_cl box (V ∪ B) ω z) ω x then 1 else 0
      with hQ1
    set Q2 : Finset Site → (Bond → Bool) → ℂ := fun B ω => ∑ z ∈ (box \ V) \ B,
      (attachWeight L B z : ℂ) * ∑ w ∈ p3_cl box (V ∪ B) ω z, ∑ x' ∈ box,
        f (-(x' - w)) * (tauF (PR L box t) (V ∪ B ∪ p3_cl box (V ∪ B) ω z) x x' : ℂ)
      with hQ2
    have e1 : Ex L box t (fun ω => ∑ x' ∈ p3_cl box V ω x, ∑ y' ∈ box, f (y' - x') *
        p3_Psi L box (V ∪ p3_cl box V ω x) ω y y') =
        Ex L box t (fun ω => Q1 (p3_cl box V ω y) ω) :=
      p3_Ex_congr L box t fun η =>
        p3_D5_pt L box V f hx hy (ext box η) fun u hu => (p3_coe_cl η hu).symm
    have e2 : Ex L box t (fun ω => ∑ z ∈ (box \ V) \ p3_cl box V ω y,
        (attachWeight L (p3_cl box V ω y) z : ℂ) *
        ∑ w ∈ p3_cl box V ω z, ∑ x' ∈ box, f (-(x' - w)) *
          (tauF (PR L box t) (V ∪ p3_cl box V ω y ∪ p3_cl box V ω z) x x' : ℂ)) =
        Ex L box t (fun ω => Q2 (p3_cl box V ω y) ω) :=
      p3_Ex_congr L box t fun η => by
        simp only [hQ2]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [p3_cl_union box (p3_coe_cl η hy).symm (Finset.mem_sdiff.1 hz).2]
    rw [e1, e2, p3_ind L box t V hy Q1 fun B ω => by
        simp only [hQ1, p3_cl_closeAt_self, p3_clusterOff_closeAt_union],
      p3_ind L box t V hy Q2 fun B ω => by simp only [hQ2, p3_cl_closeAt_self]]
    refine congrArg (Ex L box t) (funext fun ω => ?_)
    generalize p3_cl box V ω y = B
    simp only [hQ1, hQ2]
    rw [p3_Ex_sum, p3_Ex_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzb : z ∈ box := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hz).1).1
    rw [p3_Ex_mul, p3_Ex_mul]
    refine congrArg (fun c => (attachWeight L B z : ℂ) * c) ?_
    set R : Finset Site → (Bond → Bool) → ℂ := fun C ω => ∑ w ∈ C, ∑ x' ∈ box,
      f (-(x' - w)) * if x' ∈ clusterOff (V ∪ B ∪ C) ω x then 1 else 0 with hR
    have e3 : Ex L box t (fun ω => ∑ w ∈ p3_cl box (V ∪ B) ω z, ∑ x' ∈ box, f (-(x' - w)) *
        if x' ∈ clusterOff (V ∪ B ∪ p3_cl box (V ∪ B) ω z) ω x then 1 else 0) =
        Ex L box t (fun ω => R (p3_cl box (V ∪ B) ω z) ω) := rfl
    rw [e3, p3_ind L box t (V ∪ B) hzb R fun C ω => by
      simp only [hR, p3_clusterOff_closeAt_self]]
    refine congrArg (Ex L box t) (funext fun ω => ?_)
    simp only [hR]
    rw [p3_Ex_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [p3_Ex_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [p3_Ex_mul, p3_tau_eq]

/-- The attachment part at the first root. -/
def p3_AXi (L : ℕ) (box : Finset Site) (t : ℝ) (f : Site → ℂ) (V : Finset Site) (x y : Site) :
    ℂ :=
  Ex L box t (fun ω => ∑ z ∈ (box \ V) \ p3_cl box V ω x,
    (attachWeight L (p3_cl box V ω x) z : ℂ) *
      p3_T box (PR L box t) f y (p3_cl box V ω z) V (V ∪ p3_cl box V ω x))

/-- The appended-cluster part at the first root. -/
def p3_RXi (L : ℕ) (box : Finset Site) (t : ℝ) (f : Site → ℂ) (V : Finset Site) (x y : Site) :
    ℂ :=
  Ex L box t (fun ω => ∑ z ∈ (box \ V) \ p3_cl box V ω x,
    (attachWeight L (p3_cl box V ω x) z : ℂ) *
      p3_T box (PR L box t) f y (p3_cl box V ω z) (V ∪ p3_cl box V ω x)
        (V ∪ p3_cl box V ω x ∪ p3_cl box V ω z))

open Classical in
/-- The merger of the two root clusters. -/
def p3_SRi (L : ℕ) (box : Finset Site) (t : ℝ) (f : Site → ℂ) (V : Finset Site) (x y : Site) :
    ℂ :=
  Ex L box t (fun ω => ∑ z ∈ (box \ V) \ p3_cl box V ω x,
    (attachWeight L (p3_cl box V ω x) z : ℂ) *
      ∑ x' ∈ p3_cl box V ω x, ∑ y' ∈ box, f (y' - x') *
        if z ∈ p3_cl box (V ∪ p3_cl box V ω x) ω y ∧
            y' ∈ p3_cl box (V ∪ p3_cl box V ω x) ω y then 1 else 0)

/-- The pointwise split of the deficit derivative: merger source, attachment and appended-cluster
parts at both roots (the second with the phase reversed). -/
theorem p3_pt (L : ℕ) (box : Finset Site) (t : ℝ) (V : Finset Site) (f : Site → ℂ)
    {x y : Site} (hx : x ∈ box) (hxV : x ∉ V) (hy : y ∈ box) :
    ∑ x' ∈ box, ∑ y' ∈ box, f (y' - x') * (DF' (PR L box t) (PR' L box t) V x x' y y' : ℂ) =
      p3_AXi L box t f V x y + p3_RXi L box t f V x y + p3_SRi L box t f V x y +
        p3_AXi L box t (fun d => f (-d)) V y x + p3_RXi L box t (fun d => f (-d)) V y x := by
  rw [p3_D1 L box t V f hx hxV y]
  change Ex L box t (fun ω => (∑ z ∈ (box \ V) \ p3_cl box V ω x,
      (attachWeight L (p3_cl box V ω x) z : ℂ) *
        (p3_T box (PR L box t) f y (p3_cl box V ω z) V (V ∪ p3_cl box V ω x) +
          p3_T box (PR L box t) f y (p3_cl box V ω z) (V ∪ p3_cl box V ω x)
            (V ∪ p3_cl box V ω x ∪ p3_cl box V ω z) +
          p3_T box (PR L box t) f y (p3_cl box V ω x) (V ∪ p3_cl box V ω x)
            (V ∪ p3_cl box V ω x ∪ p3_cl box V ω z))) +
      p3_G box (PR' L box t) V f y (p3_cl box V ω x)) = _
  simp only [mul_add, Finset.sum_add_distrib]
  rw [p3_Ex_add, p3_Ex_add, p3_Ex_add, p3_D4 L box t V f hx hy, p3_D5 L box t V f hx hy]
  have htr : ∀ (ω : Bond → Bool) (z : Site),
      p3_T box (PR L box t) (fun d => f (-d)) x (p3_cl box V ω z) V
        (V ∪ p3_cl box V ω y ∪ p3_cl box V ω z) =
      p3_T box (PR L box t) (fun d => f (-d)) x (p3_cl box V ω z) V (V ∪ p3_cl box V ω y) +
        p3_T box (PR L box t) (fun d => f (-d)) x (p3_cl box V ω z) (V ∪ p3_cl box V ω y)
          (V ∪ p3_cl box V ω y ∪ p3_cl box V ω z) := fun ω z => p3_T_trans _ _ _ _ _ _ _ _
  simp only [htr, mul_add, Finset.sum_add_distrib]
  rw [p3_Ex_add]
  unfold p3_AXi p3_RXi p3_SRi
  ring

/-! ### The appended-cluster part is the appended deficit -/

theorem p3_T_zero (L : ℕ) (box : Finset Site) (t : ℝ) (f : Site → ℂ) {y : Site}
    {S W₁ W₂ : Finset Site} (h1 : y ∈ W₁) (h2 : y ∈ W₂) :
    p3_T box (PR L box t) f y S W₁ W₂ = 0 := by
  have h0 : ∀ W : Finset Site, y ∈ W → ∀ y', tauF (PR L box t) W y y' = 0 := by
    intro W hW y'
    unfold tauF PR
    simp [p3_clusterOff_of_mem hW]
  unfold p3_T
  simp [h0 _ h1, h0 _ h2]

/-- The appended-cluster sums for the appended seed `A`. -/
def p3_H (L : ℕ) (box : Finset Site) (t : ℝ) (f : Site → ℂ) (F : Finset Site) (c : Site)
    (A : Finset Site) (ω : Bond → Bool) : ℂ :=
  ∑ z ∈ box \ (F ∪ A), (attachWeight L A z : ℂ) * ∑ y ∈ box \ (F ∪ A),
    (interaction L (y - c) : ℂ) * p3_T box (PR L box t) f y (p3_cl box (F ∪ A) ω z) (F ∪ A)
      (F ∪ A ∪ p3_cl box (F ∪ A) ω z)

theorem p3_Ex_H (L : ℕ) (box : Finset Site) (t : ℝ) (f : Site → ℂ) (F : Finset Site)
    (c : Site) (A : Finset Site) :
    Ex L box t (fun ω => p3_H L box t f F c A ω) = p3_Phi L box (PR L box t) f F A c := by
  unfold p3_H p3_Phi gF
  rw [p3_Ex_sum, Finset.sum_comm (s := A)]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzb : z ∈ box := (Finset.mem_sdiff.1 hz).1
  rw [p3_Ex_mul, p3_Ex_sum, attachWeight, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [p3_Ex_mul, p3_I1 L box t (F ∪ A) f hzb y]
  unfold p3_G
  ring

/-- The appended-cluster part of the deficit derivative is the appended deficit `R(F,b,c)`. -/
theorem p3_RX (L : ℕ) (box : Finset Site) (t : ℝ) (F : Finset Site) (f : Site → ℂ)
    (b c : Site) :
    ∑ x ∈ box \ F, ∑ y ∈ box \ F, (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
        p3_RXi L box t f F x y = p3_RG L box t (PR L box t) f F b c := by
  unfold p3_RG
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hxb, -⟩ := Finset.mem_sdiff.1 hx
  have h1 : ∑ y ∈ box \ F, (interaction L (y - c) : ℂ) * p3_RXi L box t f F x y =
      Ex L box t (fun ω => p3_H L box t f F c (p3_cl box F ω x) ω) := by
    simp only [p3_RXi, ← p3_Ex_mul]
    rw [← p3_Ex_sum]
    refine p3_Ex_congr L box t fun η => ?_
    have hA : clusterOff F (ext box η) x = (p3_cl box F (ext box η) x : Set Site) :=
      (p3_coe_cl η hxb).symm
    unfold p3_H
    rw [show (box \ F) \ p3_cl box F (ext box η) x = box \ (F ∪ p3_cl box F (ext box η) x) from
      sdiff_sdiff_left]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzA : z ∉ p3_cl box F (ext box η) x := fun h =>
      (Finset.mem_sdiff.1 hz).2 (Finset.mem_union_right _ h)
    rw [p3_cl_union box hA hzA]
    rw [← Finset.sum_subset (Finset.sdiff_subset_sdiff (subset_refl box)
      Finset.subset_union_left) fun y hy hy' => by
        have hyW : y ∈ F ∪ p3_cl box F (ext box η) x := by
          by_contra hno
          exact hy' (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hy).1, hno⟩)
        rw [p3_T_zero L box t f hyW (Finset.mem_union_left _ hyW), mul_zero, mul_zero]]
    exact Finset.sum_congr rfl fun y _ => by ring
  calc _ = (interaction L (x - b) : ℂ) *
        ∑ y ∈ box \ F, (interaction L (y - c) : ℂ) * p3_RXi L box t f F x y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by
        rw [h1, p3_ind L box t F hxb (p3_H L box t f F c) fun C ω => by
          unfold p3_H
          simp only [p3_cl_closeAt_self]]
        simp only [p3_Ex_H]

/-- `∑_(x,y ∉ F) J(x-b) J(y-c) X(x,y)`. -/
def p3_d (L : ℕ) (box F : Finset Site) (X : Site → Site → ℂ) (b c : Site) : ℂ :=
  ∑ x ∈ box \ F, ∑ y ∈ box \ F, (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) *
    X x y

/-- The deficit derivative `g'` splits into the merger source, the attachment and the appended-cluster
parts at both roots. -/
theorem p3_gF'_split (L : ℕ) (box : Finset Site) (t : ℝ) (F : Finset Site) (f : Site → ℂ)
    (b c : Site) :
    gF' L box (PR L box t) (PR' L box t) F f b c =
      p3_d L box F (p3_AXi L box t f F) b c + p3_d L box F (p3_RXi L box t f F) b c +
        p3_d L box F (p3_SRi L box t f F) b c +
        p3_d L box F (p3_AXi L box t (fun d => f (-d)) F) c b +
        p3_d L box F (p3_RXi L box t (fun d => f (-d)) F) c b := by
  have hsw : ∀ X : Site → Site → ℂ, ∑ x ∈ box \ F, ∑ y ∈ box \ F,
      (interaction L (x - b) : ℂ) * (interaction L (y - c) : ℂ) * X y x = p3_d L box F X c b := by
    intro X
    unfold p3_d
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  unfold gF'
  rw [← hsw, ← hsw]
  unfold p3_d
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [p3_pt L box t F f (Finset.mem_sdiff.1 hx).1 (Finset.mem_sdiff.1 hx).2
    (Finset.mem_sdiff.1 hy).1]
  ring

end Auxiliary2576
end Z6
