module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.AlternatingCycleNearDeletionChargeAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.CommonBoundaryWeightForm

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary1292
noncomputable section

abbrev p := ContactGraph.path 1794 false
abbrev o : Fin p.n := ⟨0, by decide⟩
abbrev j₀ : Fin p.n := ⟨897, by decide⟩
abbrev l₀ : Fin p.m := ⟨896, by decide⟩
abbrev e₀ : Fin p.m := ⟨897, by decide⟩
abbrev a₀ : Fin p.n → ℕ := markVector [o, Fin.last 1794]
abbrev c : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)

theorem inc : Incident p := by
  intro i
  change Fin (1794 + 1) at i
  cases i using Fin.cases with
  | zero => exact ⟨⟨0,by decide⟩, Or.inl rfl⟩
  | succ i => exact ⟨i, Or.inr rfl⟩

theorem mod2 {x n : ℕ} (h : x < n+n) : x % n = x ∨ x % n = x-n ∧ n ≤ x := by
  by_cases hx : x < n
  · exact Or.inl (Nat.mod_eq_of_lt hx)
  · exact Or.inr ⟨(Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega)), by omega⟩

theorem window {n i j s : ℕ} (hn : 2700 ≤ n) (hi : i < n) (hj : j < n) (hs : s < n)
    (hj' : s + 897 = j ∨ s + 897 = j + n) :
    min ((j+n-i)%n) ((i+n-j)%n) ≤ 897 ↔ (i+n-s)%n < 1795 := by
  have := mod2 (x := j+n-i) (n := n) (by omega)
  have := mod2 (x := i+n-j) (n := n) (by omega)
  have := mod2 (x := i+n-s) (n := n) (by omega)
  have := Nat.mod_lt (j+n-i) (show 0 < n by omega)
  have := Nat.mod_lt (i+n-j) (show 0 < n by omega)
  have := Nat.mod_lt (i+n-s) (show 0 < n by omega)
  omega

theorem inv {n i s u : ℕ} (hi : i < n) (hs : s < n) (hu : u < n) :
    (s + u) % n = i ↔ u = (i+n-s)%n := by
  have := mod2 (x := s + u) (n := n) (by omega)
  have := mod2 (x := i+n-s) (n := n) (by omega)
  have := Nat.mod_lt (s+u) (show 0 < n by omega)
  have := Nat.mod_lt (i+n-s) (show 0 < n by omega)
  omega

variable {k : ℕ}
abbrev arc (i j : Fin (2*k)) := (j.val + 2*k - i.val) % (2*k)
abbrev neighborhood (A : Tup (.cycle k)) (j : Fin (2*k)) :=
  (Finset.univ.filter fun i => (ContactGraph.cycle k).odd i = false ∧
    min (arc i j) (arc j i) ≤ 897).biUnion A
abbrev emb (s : Fin (2*k)) (i : Fin p.n) : Fin (2*k) :=
  ⟨(s.val + i.val) % (2*k), Nat.mod_lt _ s.pos⟩
abbrev ed (s : Fin (2*k)) (e : Fin p.m) : Fin (2*k) :=
  ⟨(s.val + e.val) % (2*k), Nat.mod_lt _ s.pos⟩

theorem localize (hk : 2700 ≤ 2*k) (j : Fin (2*k)) (hj : (ContactGraph.cycle k).odd j = true) :
    ∃ s : Fin (2*k), (ContactGraph.cycle k).odd s = false ∧ emb s j₀ = j ∧ ed s e₀ = j ∧
      ed s l₀ = (finRotate (2*k)).symm j ∧
      ∀ A, p.evenUnion (A ∘ emb s) = neighborhood A j := by
  let s : Fin (2*k) := ⟨if j.val < 897 then j.val + 2*k - 897 else j.val - 897,
    by split <;> omega⟩
  have hsj : s.val + 897 = j.val ∨ s.val + 897 = j.val + 2*k := by
    dsimp [s]; split <;> omega
  change (j.val % 2 == 1) = true at hj
  have hj' := beq_iff_eq.mp hj
  have he : s.val % 2 = 0 := by omega
  have hc : emb s j₀ = j := by
    apply Fin.ext
    change (s.val + 897) % (2*k) = j.val
    rcases hsj with h|h <;> simp [h, Nat.mod_eq_of_lt j.isLt]
  refine ⟨s, by change (s.val % 2 == 1) = false; simp [he], hc, hc, ?_, ?_⟩
  · have : NeZero (2*k) := ⟨by omega⟩
    have hn : j ≠ 0 := fun h => by rw [h, Fin.val_zero] at hj'; omega
    apply Fin.ext
    rw [coe_finRotate_symm_of_ne_zero hn]
    change (s.val + 896) % (2*k) = j.val - 1
    have := mod2 (x := s.val+896) (n := 2*k) (by omega)
    have := Nat.mod_lt (s.val+896) (show 0 < 2*k by omega)
    omega
  · have par (i : Fin p.n) : (ContactGraph.cycle k).odd (emb s i) = p.odd i := by
      have hi : i.val < 1795 := i.isLt
      have := mod2 (x := s.val+i.val) (n := 2*k) (by omega)
      have hh : (s.val+i.val) % (2*k) % 2 = i.val % 2 := by omega
      change ((s.val+i.val) % (2*k) % 2 == 1) = ((i.val % 2 == 1) != false)
      simp [hh]
    intro A
    ext x
    simp only [ContactGraph.evenUnion, neighborhood, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i,hi,hx⟩
      have hu : i.val < 1795 := i.isLt
      refine Finset.mem_biUnion.mpr ⟨emb s i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (par i).trans hi, ?_⟩, hx⟩
      apply (window hk (emb s i).isLt j.isLt s.isLt hsj).mpr
      rw [← (inv (emb s i).isLt s.isLt (show i.val < 2*k by omega)).mp rfl]
      exact hu
    · intro hh
      obtain ⟨u,hu',hx⟩ := Finset.mem_biUnion.mp hh
      obtain ⟨_,hu,hd⟩ := Finset.mem_filter.mp hu'
      have hv := (window hk u.isLt j.isLt s.isLt hsj).mp hd
      let i : Fin p.n := ⟨_, hv⟩
      have h : emb s i = u :=
        Fin.ext ((inv u.isLt s.isLt (show i.val < 2*k from hv.trans_le (by omega))).mpr rfl)
      exact ⟨i, by rw [← par, h]; exact hu, by rw [h]; exact hx⟩

variable {L : ℕ} {β : ℝ≥0}
theorem finite_path (hb : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin p.n → ℕ) :
    raw L β p o p.evenNeighbourUnion a (one p) < ⊤ :=
  raw_lt hb (by decide) inc (.inr ⟨1794, false, rfl⟩) a

abbrev Odd := {i : Fin p.n // p.odd i = true}
abbrev mid : Odd := ⟨j₀, by decide⟩
abbrev test (m : ℝ) (η : Odd → Conf) (A : Tup p) (ℓ : Lab p) :=
  cost m (A j₀) (ℓ e₀).1 (clusterOff (p.evenUnion A) (η mid) (ℓ l₀).2) / 5
abbrev readPath (m : ℝ) : Test p :=
  fun η A ℓ => test m (fun i => inside (A i) (η i)) A ℓ
abbrev readCycle (m : ℝ) (s : Fin (2*k)) : Test (.cycle k) :=
  fun η A ℓ => test m (fun i => inside (A (emb s i)) (η (emb s i))) (A ∘ emb s) (ℓ ∘ ed s)

theorem meas_test (m : ℝ) (A : Tup p) (ℓ : Lab p) : Measurable fun η => test m η A ℓ :=
  ((meas_cost m (A j₀) (p.evenUnion A) (ℓ l₀).2 (ℓ e₀).1).comp
    (measurable_pi_apply mid)).div_const _

theorem read_bound (hb : (β : ℝ≥0∞) < criticalIntensity L) (m : ℝ) :
    mass L β p o a₀ (readPath m) ≤
      (mass L β p o a₀ (missed p j₀ l₀ e₀) + 4 * mass L β p o a₀ (lost p j₀ l₀ m)) / 5 := by
  let F := missed p j₀ l₀ e₀
  let G := lost p j₀ l₀ m
  let H : Test p := fun η A ℓ => F η A ℓ + 4 * G η A ℓ
  have hm (A : Tup p) (ℓ : Lab p) : Measurable fun η => F η A ℓ := by
    apply Measurable.ite _ measurable_const measurable_const
    exact (Auxiliary257.measurableSet_mem_clusterOff _ _ _).compl.preimage (measurable_pi_apply _)
  have hu (η A ℓ) : H η A ℓ / 5 ≤ 1 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num), one_mul]
    refine le_trans (b := 1 + 4 * (1 : ℝ≥0∞)) (add_le_add ?_ (mul_le_mul_right ?_ _)) (by norm_num)
    · unfold F missed; split <;> simp
    · unfold G lost; split
      · exact frac_le _ _
      · exact bot_le
  refine le_trans (mass_mono hb (finite_path hb a₀) hu ?_) ?_
  · intro ω ℓ A h
    have hx : (ℓ l₀).2 ∈ A j₀ := (h.2 l₀).2
    have he := restrict _ (p.evenUnion A) _ _ (rooted h.1.1 j₀ hx)
    dsimp only [readPath, test, mid]
    rw [he]
    apply ENNReal.div_le_div_right
    apply add_le_add _ le_rfl
    unfold F missed R
    split_ifs <;> simp_all only [and_false, not_true_eq_false, zero_le, le_refl]
  · rw [mass_div _ _ _ _ _ H]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (mass_add L β p o a₀ F (fun η A ℓ => 4 * G η A ℓ) hm
      (Auxiliary164.exposureUnit_nonneg hb _ _)).trans ?_
    rw [mass_scale _ _ _ _ _ G 4 (by norm_num)]
    norm_num [F, G]

abbrev retained (j : Fin (2*k)) (η : Eff (.cycle k)) (A : Tup (.cycle k)) (ℓ : Lab (.cycle k)) :=
  clusterOff (neighborhood A j) (η j) (ℓ ((finRotate (2*k)).symm j)).2

abbrev bill (m : ℝ) (j : Fin (2*k)) : Test (.cycle k) :=
  fun η A ℓ => cost m (A j) (ℓ j).1 (retained j η A ℓ)

theorem transfer (hb : (β : ℝ≥0∞) < criticalIntensity L) (hk : 2700 ≤ 2*k)
    (r : Fin (2*k)) (a : Fin (2*k) → ℕ) (m : ℝ) (j : Fin (2*k))
    (hj : (ContactGraph.cycle k).odd j = true)
    (hf : raw L β (.cycle k) r (ContactGraph.cycle k).evenNeighbourUnion a (one (.cycle k)) < ⊤) :
    ∃ s : Fin (2*k), (ContactGraph.cycle k).odd s = false ∧
      mass L β (.cycle k) r a (bill m j) / 5 ≤ mass L β (.cycle k) r a (readCycle m s) := by
  obtain ⟨s,hs,hj',he,hl,hU⟩ := localize hk j hj
  refine ⟨s,hs,?_⟩
  rw [← mass_div L β (.cycle k) r a (bill m j)]
  refine mass_mono (F := fun η A ℓ => bill m j η A ℓ / 5) (G := readCycle m s) hb hf (fun _ _ _ => cost_div ..) ?_
  intro ω ℓ A h
  have hx' : (ℓ ((finRotate (2*k)).symm j)).2 ∈ A j := by
    have hi := (h.2 ((finRotate (2*k)).symm j)).2
    change _ ∈ A (finRotate (2*k) ((finRotate (2*k)).symm j)) at hi
    rwa [Equiv.apply_symm_apply] at hi
  dsimp only [readCycle, test, mid]
  erw [hU]
  dsimp only [Function.comp]
  erw [hj', he, hl, restrict _ _ _ _ (rooted h.1.1 j hx')]

theorem tail_bound {u D B γ t : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hD : 0 < D) (hB : 0 < B)
    (hγ : γ ≤ c / 2) (ht : t ≤ D * u ^ (c / 2)) :
    B * (u + u ^ (-4 * (c / 64)) * (Real.sqrt t + u ^ (2e-6 : ℝ))) ≤
      B * (1 + (Real.sqrt D + 1)) * u ^ (γ / 4) := by
  have hC : c / 4 ≤ (2e-6 : ℝ) := by norm_num [c, min_def]
  have hc : 0 < c := by norm_num [c, min_def]
  have hh : Real.sqrt t ≤ Real.sqrt D * u ^ (c / 4) := by
    refine (Real.sqrt_le_sqrt ht).trans_eq ?_
    rw [Real.sqrt_mul hD.le, Real.sqrt_eq_rpow (u ^ (c / 2)),
        ← Real.rpow_mul hu.le, show c / 2 * (1 / 2) = c / 4 by ring]
  have hd : Real.sqrt t + u ^ (2e-6 : ℝ) ≤ (Real.sqrt D + 1) * u ^ (c / 4) := by
    rw [add_mul, one_mul]
    exact add_le_add hh (Real.rpow_le_rpow_of_exponent_ge hu hu' hC)
  rw [mul_assoc B (1 + _), add_mul (1 : ℝ), one_mul]
  apply mul_le_mul_of_nonneg_left _ hB.le
  apply add_le_add
  · exact (Real.rpow_one u).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge hu hu' (by linarith))
  · refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ u ^ (-4 * (c / 64)))).trans ?_
    rw [mul_left_comm, ← Real.rpow_add hu]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hu hu' (by linarith))
      (by positivity)

theorem path_bounds (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {D u γ : ℝ} (hD : 0 < D) (hu : 0 < u) (hu' : u ≤ 1) (hγ : γ ≤ c / 2)
    (h₁ : loss L β p o a₀ ≤ D * u ^ c)
    (h₂ : loss L β p o (markVector [o, Fin.last 1794, j₀]) ≤ D * u ^ c) :
    let m := u ^ γ * zetaReal L β
    mass L β p o a₀ (missed p j₀ l₀ e₀) ≤ D * u ^ c ∧
    mass L β p o a₀ (lost p j₀ l₀ m) ≤ D * u ^ (c / 2) ∧
    mass L β p o a₀ (readPath m) ≤ D * u ^ (c / 2) := by
  intro m
  have h1 := (first (g := p) (j := j₀) (l := l₀) (e := e₀) (by decide) rfl rfl hb
    (r := o) (by decide) inc a₀ (finite_path hb _)).trans h₁
  have ht := Real.rpow_pos_of_pos hu γ
  have h2 : mass L β p o a₀ (lost p j₀ l₀ m) ≤ D * u ^ (c / 2) := by
    apply le_of_mul_le_mul_left _ ht
    refine (second (g := p) (j := j₀) (l := l₀) (by decide) rfl hb (r := o)
      (by decide) inc [o, Fin.last 1794] rfl ht (finite_path hb _)).trans (h₂.trans ?_)
    rw [mul_left_comm, ← Real.rpow_add hu]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hu hu' (by linarith)) hD.le
  refine ⟨h1,h2,(read_bound hb m).trans ?_⟩
  have hc : 0 < c := by norm_num [c, min_def]
  have h1' := h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hu hu' (show c / 2 ≤ c by linarith)) hD.le)
  linarith only [h1',h2]

end
end Auxiliary1292
open Auxiliary1292

end Z6
