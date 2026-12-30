module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Proofs.ClockClosureCutCycleSeedExposureAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux4

/-!
# Seed exposure form of the closure functional: the exposure side

The exposure sum of the rank-two cycle, marginalised to the shared configuration and evaluated
against the seed cluster.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
open Z6.TreeWitnesses (Site)

namespace Z6
namespace ClockClosureCutCycleIdentification

/-- The cycle of rank two, position of the closing cluster and the seed. -/
abbrev b1a_A2 : Fin (ContactGraph.cycle 1).n → ℕ := fun l => if l.val = 0 then 2 else 0

noncomputable abbrev b1a_F0 (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞)
    (η : Fin (ContactGraph.cycle 1).n → Bond → Bool)
    (A : Fin (ContactGraph.cycle 1).n → Finset Site)
    (ℓ : Fin (ContactGraph.cycle 1).m → Site × Site) : ℝ≥0∞ :=
  G (A ⟨1, show 1 < 2 * 1 by norm_num⟩)
    ((TreeWitnesses.toBonds (A ⟨1, show 1 < 2 * 1 by norm_num⟩).sym2).filter fun e =>
      η ⟨1, show 1 < 2 * 1 by norm_num⟩ e = true)
    (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2 (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1
    (pivotalDist (η ⟨1, show 1 < 2 * 1 by norm_num⟩) (ℓ ⟨0, show 0 < 2 * 1 by norm_num⟩).2
      (ℓ ⟨1, show 1 < 2 * 1 by norm_num⟩).1)

noncomputable abbrev b1a_T (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞) :
    LabelledTest (ContactGraph.cycle 1) b1a_A2 := fun η A ℓ _ => b1a_F0 G η A ℓ

theorem b1a_tsum_fin2 {X : Type*} (f : (Fin 2 → X) → ℝ≥0∞) :
    ∑' ℓ : Fin 2 → X, f ℓ = ∑' a : X, ∑' b : X, f ![a, b] := by
  rw [← (piFinTwoEquiv (fun _ : Fin 2 => X)).symm.tsum_eq]
  exact tsum_prod (f := fun a b => f ![a, b])

theorem b1a_lw_zero (L : ℕ) (g : ContactGraph)
    (F0 : (Fin g.n → Bond → Bool) → (Fin g.n → Finset Site) →
      (Fin g.m → Site × Site) → ℝ≥0∞)
    (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset Site) :
    labelledWeight L g (fun _ => 0) (fun η A ℓ _ => F0 η A ℓ) η A =
      ∑' ℓ : Fin g.m → Site × Site,
        (∏ e, open Classical in if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
          ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) * F0 η A ℓ := by
  classical
  have h0 := Auxiliary2976.AlternatingCycleLocalPathTestBound.count_marks (fun _ : Fin g.n => 0) A
  simp only [pow_zero, Finset.prod_const_one] at h0
  unfold labelledWeight
  refine tsum_congr fun ℓ => ?_
  simp_rw [mul_assoc, mul_comm (∏ i, ∏ s, _) (F0 η A ℓ), ← mul_assoc]
  rw [ENNReal.tsum_mul_left, h0, mul_one]

theorem b1a_lw0 (L : ℕ) (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞)
    (η : Fin (ContactGraph.cycle 1).n → Bond → Bool)
    (A : Fin (ContactGraph.cycle 1).n → Finset Site) :
    labelledWeight L (ContactGraph.cycle 1) (fun _ => 0) (fun η A ℓ _ => b1a_F0 G η A ℓ) η A =
      ∑' a : Site × Site, ∑' b : Site × Site,
        (open Classical in if a.1 ∈ A ⟨0, show 0 < 2 * 1 by norm_num⟩ ∧
            a.2 ∈ A ⟨1, show 1 < 2 * 1 by norm_num⟩ then
          ENNReal.ofReal (interaction L (a.2 - a.1)) else 0) *
        (open Classical in if b.1 ∈ A ⟨1, show 1 < 2 * 1 by norm_num⟩ ∧
            b.2 ∈ A ⟨0, show 0 < 2 * 1 by norm_num⟩ then
          ENNReal.ofReal (interaction L (b.2 - b.1)) else 0) *
        G (A ⟨1, show 1 < 2 * 1 by norm_num⟩)
          ((TreeWitnesses.toBonds (A ⟨1, show 1 < 2 * 1 by norm_num⟩).sym2).filter fun e =>
            η ⟨1, show 1 < 2 * 1 by norm_num⟩ e = true) a.2 b.1
          (pivotalDist (η ⟨1, show 1 < 2 * 1 by norm_num⟩) a.2 b.1) := by
  rw [b1a_lw_zero L (ContactGraph.cycle 1) (b1a_F0 G) η A]
  erw [b1a_tsum_fin2]
  refine tsum_congr fun a => tsum_congr fun b => ?_
  erw [Fin.prod_univ_two]
  rfl

/-- The closing cluster `A0` and the seed `F`, with the two contact labels summed out. -/
noncomputable def b1a_K2 (L : ℕ)
    (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞) (cfg : Bond → Bool)
    (A0 F : Finset Site) : ℝ≥0∞ :=
  ∑' a : Site × Site, ∑' b : Site × Site,
    (open Classical in if a.1 ∈ A0 ∧ a.2 ∈ F then ENNReal.ofReal (interaction L (a.2 - a.1))
      else 0) *
    (open Classical in if b.1 ∈ F ∧ b.2 ∈ A0 then ENNReal.ofReal (interaction L (b.2 - b.1))
      else 0) *
    G F ((TreeWitnesses.toBonds F.sym2).filter fun e => cfg e = true) a.2 b.1
      (pivotalDist cfg a.2 b.1)

theorem b1a_lw (L : ℕ) (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞)
    (cfg : Bond → Bool) (A0 F : Finset Site) :
    labelledWeight L (ContactGraph.cycle 1) b1a_A2 (b1a_T G) (fun _ => cfg) ![A0, F] =
      (A0.card : ℝ≥0∞) ^ 2 * b1a_K2 L G cfg A0 F := by
  have h0 := b1a_lw0 L G (fun _ => cfg) ![A0, F]
  have hp : (∏ i : Fin (ContactGraph.cycle 1).n, ((![A0, F] i).card : ℝ≥0∞) ^ b1a_A2 i) =
      (A0.card : ℝ≥0∞) ^ 2 := by
    refine (Fin.prod_univ_two (fun i : Fin 2 =>
      ((![A0, F] i).card : ℝ≥0∞) ^ (if i.val = 0 then 2 else 0))).trans ?_
    simp
  exact (Auxiliary2976.AlternatingCycleLocalPathTestBound.labelledWeight_marks L (ContactGraph.cycle 1)
    b1a_A2 (b1a_F0 G) _ _).trans ((congrArg₂ (· * ·) hp h0).trans rfl)

open Classical in
/-- The integrand of the exposure sum for the cycle of rank two, as a function of the one
configuration. -/
noncomputable def b1a_Phi (L : ℕ)
    (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞) (cfg : Bond → Bool) : ℝ≥0∞ :=
  ∑' A : Fin (ContactGraph.cycle 1).n → Finset Site,
    if ((∀ l, (A l : Set Site) ∈ clusters cfg) ∧ Function.Injective A) ∧
        (0 : Site) ∈ A ⟨1, show 1 < 2 * 1 by norm_num⟩ then
      labelledWeight L (ContactGraph.cycle 1) b1a_A2 (b1a_T G) (fun _ => cfg) A /
        ((A ⟨1, show 1 < 2 * 1 by norm_num⟩).card : ℝ≥0∞)
    else 0

theorem b1a_p0 : 0 < (ContactGraph.cycle 1).n := by
  show 0 < 2 * 1
  norm_num

theorem b1a_p1 : 1 < (ContactGraph.cycle 1).n := by
  show 1 < 2 * 1
  norm_num

theorem b1a_inj_two (A0 F : Finset Site) :
    Function.Injective (![A0, F] : Fin (ContactGraph.cycle 1).n → Finset Site) ↔ A0 ≠ F := by
  constructor
  · intro h hAF
    have := @h ⟨0, b1a_p0⟩ ⟨1, b1a_p1⟩ (show A0 = F from hAF)
    exact absurd (Fin.mk.inj this) (by norm_num)
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exact absurd hij h) | (exact absurd hij.symm h)

theorem b1a_ite_iff {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} (hPQ : P ↔ Q)
    {x y : ℝ≥0∞} (hxy : Q → x = y) : (if P then x else 0) = if Q then y else 0 := by
  by_cases hq : Q
  · have hp := hPQ.2 hq
    simp only [hp, hq, ↓reduceIte]
    exact hxy hq
  · have hp : ¬P := fun h => hq (hPQ.1 h)
    simp only [hp, hq, ↓reduceIte]

theorem b1a_phi_reindex (L : ℕ)
    (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞) (cfg : Bond → Bool) :
    b1a_Phi L G cfg = ∑' F : Finset Site, ∑' A0 : Finset Site,
      (open Classical in if (((A0 : Set Site) ∈ clusters cfg ∧ (F : Set Site) ∈ clusters cfg) ∧
          A0 ≠ F) ∧ (0 : Site) ∈ F then
        ((A0.card : ℝ≥0∞) ^ 2 * b1a_K2 L G cfg A0 F) / (F.card : ℝ≥0∞) else 0) := by
  classical
  unfold b1a_Phi
  erw [b1a_tsum_fin2 (X := Finset Site)]
  rw [tsum_comm]
  refine tsum_congr fun F => tsum_congr fun A0 => ?_
  have hc : (((∀ l : Fin (ContactGraph.cycle 1).n, ((![A0, F] : Fin (ContactGraph.cycle 1).n →
        Finset Site) l : Set Site) ∈ clusters cfg) ∧ Function.Injective
          (![A0, F] : Fin (ContactGraph.cycle 1).n → Finset Site)) ∧
        (0 : Site) ∈ (![A0, F] : Fin (ContactGraph.cycle 1).n → Finset Site)
          ⟨1, show 1 < 2 * 1 by norm_num⟩) ↔
      (((A0 : Set Site) ∈ clusters cfg ∧ (F : Set Site) ∈ clusters cfg) ∧ A0 ≠ F) ∧
        (0 : Site) ∈ F := by
    rw [b1a_inj_two]
    refine and_congr (and_congr ?_ Iff.rfl) Iff.rfl
    constructor
    · intro h
      exact ⟨(h ⟨0, b1a_p0⟩ : (A0 : Set Site) ∈ clusters cfg),
        (h ⟨1, b1a_p1⟩ : (F : Set Site) ∈ clusters cfg)⟩
    · rintro ⟨h0, h1⟩ l
      fin_cases l
      · exact h0
      · exact h1
  exact b1a_ite_iff hc fun _ => congrArg (fun t => t / (F.card : ℝ≥0∞)) (b1a_lw L G cfg A0 F)
theorem b1a_cl_eq {cfg : Bond → Bool} {A0 : Finset Site} {x : Site}
    (hA : (A0 : Set Site) ∈ clusters cfg) (hx : x ∈ A0) : (A0 : Set Site) = cluster cfg x := by
  obtain ⟨z, hz⟩ := hA
  have hxz : x ∈ cluster cfg z := by rw [hz]; exact hx
  rw [← hz]
  exact (cluster_eq_of_mem hxz).symm

theorem b1a_part_single {cfg : Bond → Bool} {F : Finset Site}
    (hK : cluster cfg 0 = (F : Set Site)) (hfin : ∀ x, (cluster cfg x).Finite) (x : Site)
    (ψ : Finset Site → ℝ≥0∞) :
    ∑' A0 : Finset Site, (open Classical in
      if ((A0 : Set Site) ∈ clusters cfg ∧ A0 ≠ F) ∧ x ∈ A0 then ψ A0 else 0) =
      (open Classical in if x ∈ F then 0 else ψ (hfin x).toFinset) := by
  classical
  by_cases hx : x ∈ F
  · simp only [hx, ↓reduceIte]
    refine (tsum_congr fun A0 => ?_).trans tsum_zero
    by_cases h : ((A0 : Set Site) ∈ clusters cfg ∧ A0 ≠ F) ∧ x ∈ A0
    · exfalso
      refine h.1.2 ?_
      have h1 := b1a_cl_eq h.1.1 h.2
      have hx' : x ∈ cluster cfg 0 := by rw [hK]; exact hx
      rw [cluster_eq_of_mem hx', hK] at h1
      exact_mod_cast h1
    · simp only [h, ↓reduceIte]
  · simp only [hx, ↓reduceIte]
    rw [tsum_eq_single (hfin x).toFinset]
    · have hxm : x ∈ (hfin x).toFinset := (hfin x).mem_toFinset.2 (mem_cluster_self cfg x)
      have h1 : (((hfin x).toFinset : Set Site) ∈ clusters cfg) := by
        rw [Set.Finite.coe_toFinset]; exact ⟨x, rfl⟩
      have h2 : (hfin x).toFinset ≠ F := fun h => hx (h ▸ hxm)
      simp only [h1, h2, hxm, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    · intro A0 hA0
      by_cases h : ((A0 : Set Site) ∈ clusters cfg ∧ A0 ≠ F) ∧ x ∈ A0
      · exfalso
        apply hA0
        have h1 := b1a_cl_eq h.1.1 h.2
        ext y
        have := Set.ext_iff.1 h1 y
        simp only [Finset.mem_coe] at this
        rw [Set.Finite.mem_toFinset]
        exact this
      · simp only [h, ↓reduceIte]

theorem b1a_sum_ite {A0 : Finset Site} (f : Site → ℝ≥0∞) :
    ∑ x ∈ A0, f x = ∑' x : Site, (open Classical in if x ∈ A0 then f x else 0) := by
  classical
  rw [tsum_eq_sum (s := A0) (fun x hx => by simp [hx])]
  exact Finset.sum_congr rfl fun x hx => by simp [hx]

theorem b1a_rhs_inner {cfg : Bond → Bool} {F : Finset Site}
    (hfin : ∀ x, (cluster cfg x).Finite) (j1 j2 : Site → ℝ≥0∞) {x : Site} (hx : x ∉ F)
    (hK : cluster cfg 0 = (F : Set Site)) :
    ∑' y : {y : Site // y ∉ F}, j1 x * j2 y.val * b1a_Psi x y.val cfg =
      j1 x * (((hfin x).toFinset.card : ℝ≥0∞) ^ 2 * ∑ y ∈ (hfin x).toFinset, j2 y) := by
  classical
  have hsub : Function.support (fun y : Site => j1 x * j2 y * b1a_Psi x y cfg) ⊆
      {y : Site | y ∉ F} := by
    intro y hy hyF
    apply hy
    have hyc : y ∉ cluster cfg x := by
      intro hyc
      have h0 : y ∈ cluster cfg 0 := by rw [hK]; exact hyF
      have h1 := cluster_eq_of_mem h0
      have h2 := cluster_eq_of_mem hyc
      have h3 : cluster cfg x = (F : Set Site) := by rw [← h2, h1, hK]
      have hx' : x ∈ cluster cfg x := mem_cluster_self cfg x
      rw [h3] at hx'
      exact hx (by exact_mod_cast hx')
    simp [b1a_Psi, hyc]
  have h1 := tsum_subtype_eq_of_support_subset (f := fun y : Site => j1 x * j2 y * b1a_Psi x y cfg)
    (s := {y : Site | y ∉ F}) hsub
  refine h1.trans ?_
  rw [tsum_eq_sum (s := (hfin x).toFinset) ?_]
  · have hc : ((cluster cfg x).encard : ℝ≥0∞) = ((hfin x).toFinset.card : ℝ≥0∞) := by
      rw [Set.Finite.encard_eq_coe_toFinset_card (hfin x)]
      simp
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy' : y ∈ cluster cfg x := (hfin x).mem_toFinset.1 hy
    simp only [b1a_Psi, hy', ↓reduceIte, hc]
    ring
  · intro y hy
    have hy' : y ∉ cluster cfg x := fun h => hy ((hfin x).mem_toFinset.2 h)
    simp [b1a_Psi, hy']

theorem b1a_key {cfg : Bond → Bool} {F : Finset Site}
    (hK : cluster cfg 0 = (F : Set Site)) (hfin : ∀ x, (cluster cfg x).Finite)
    (j1 j2 : Site → ℝ≥0∞) :
    ∑' A0 : Finset Site, (open Classical in
      if (A0 : Set Site) ∈ clusters cfg ∧ A0 ≠ F then
        (A0.card : ℝ≥0∞) ^ 2 * ((∑ x ∈ A0, j1 x) * ∑ y ∈ A0, j2 y) else 0) =
      ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        j1 x.val * j2 y.val * b1a_Psi x.val y.val cfg := by
  classical
  have h1 : ∀ A0 : Finset Site, (if (A0 : Set Site) ∈ clusters cfg ∧ A0 ≠ F then
        (A0.card : ℝ≥0∞) ^ 2 * ((∑ x ∈ A0, j1 x) * ∑ y ∈ A0, j2 y) else 0) =
      ∑' x : Site, if ((A0 : Set Site) ∈ clusters cfg ∧ A0 ≠ F) ∧ x ∈ A0 then
        j1 x * ((A0.card : ℝ≥0∞) ^ 2 * ∑ y ∈ A0, j2 y) else 0 := by
    intro A0
    by_cases hC : (A0 : Set Site) ∈ clusters cfg ∧ A0 ≠ F
    · simp only [hC.1, hC.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, true_and]
      rw [← b1a_sum_ite (A0 := A0) (fun x => j1 x * ((A0.card : ℝ≥0∞) ^ 2 * ∑ y ∈ A0, j2 y)),
        ← Finset.sum_mul]
      ring
    · simp only [hC, false_and, ↓reduceIte, tsum_zero]
  simp only [h1]
  rw [tsum_comm]
  have h2 := fun x => b1a_part_single hK hfin x
    (fun A0 => j1 x * ((A0.card : ℝ≥0∞) ^ 2 * ∑ y ∈ A0, j2 y))
  simp only [h2]
  have h3 := tsum_subtype ({x : Site | x ∉ F}) (fun x : Site =>
    ∑' y : {y : Site // y ∉ F}, j1 x * j2 y.val * b1a_Psi x y.val cfg)
  refine Eq.trans ?_ h3.symm
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ F
  · simp only [hx, ↓reduceIte]
    exact (Set.indicator_of_notMem (show x ∉ {x : Site | x ∉ F} from fun h => h hx) _).symm
  · simp only [hx, ↓reduceIte]
    rw [Set.indicator_of_mem (show x ∈ {x : Site | x ∉ F} from hx)]
    exact (b1a_rhs_inner hfin j1 j2 hx hK).symm

theorem b1a_K2_fin (L : ℕ) (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞)
    (cfg : Bond → Bool) (A0 F : Finset Site) :
    b1a_K2 L G cfg A0 F = ∑ β ∈ F, ∑ γ ∈ F,
      ((∑ x ∈ A0, ENNReal.ofReal (interaction L (β - x))) *
        (∑ y ∈ A0, ENNReal.ofReal (interaction L (y - γ)))) *
      G F ((TreeWitnesses.toBonds F.sym2).filter fun e => cfg e = true) β γ
        (pivotalDist cfg β γ) := by
  classical
  unfold b1a_K2
  have hin : ∀ a : Site × Site, (∑' b : Site × Site,
      (open Classical in if a.1 ∈ A0 ∧ a.2 ∈ F then ENNReal.ofReal (interaction L (a.2 - a.1))
        else 0) *
      (open Classical in if b.1 ∈ F ∧ b.2 ∈ A0 then ENNReal.ofReal (interaction L (b.2 - b.1))
        else 0) *
      G F ((TreeWitnesses.toBonds F.sym2).filter fun e => cfg e = true) a.2 b.1
        (pivotalDist cfg a.2 b.1)) =
      ∑ b ∈ F ×ˢ A0,
      (open Classical in if a.1 ∈ A0 ∧ a.2 ∈ F then ENNReal.ofReal (interaction L (a.2 - a.1))
        else 0) *
      ENNReal.ofReal (interaction L (b.2 - b.1)) *
      G F ((TreeWitnesses.toBonds F.sym2).filter fun e => cfg e = true) a.2 b.1
        (pivotalDist cfg a.2 b.1) := by
    intro a
    rw [tsum_eq_sum (s := F ×ˢ A0)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have := Finset.mem_product.1 hb
      simp [this]
    · intro b hb
      have : ¬ (b.1 ∈ F ∧ b.2 ∈ A0) := fun h => hb (Finset.mem_product.2 h)
      simp [this]
  simp only [hin]
  rw [tsum_eq_sum (s := A0 ×ˢ F)]
  · simp only [Finset.sum_product, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [hx, hβ, Finset.mul_sum, Finset.sum_mul]
  · intro a ha
    have : ¬ (a.1 ∈ A0 ∧ a.2 ∈ F) := fun h => ha (Finset.mem_product.2 h)
    simp [this]

theorem b1a_ite_pos {α : Type*} {P : Prop} {_ : Decidable P} (h : P) (x y : α) :
    (if P then x else y) = x := by
  simp only [h, ↓reduceIte]

theorem b1a_ite_neg {α : Type*} {P : Prop} {_ : Decidable P} (h : ¬P) (x y : α) :
    (if P then x else y) = y := by
  simp only [h, ↓reduceIte]

theorem b1a_Wc_eq (L : ℕ) (F : Finset Site) (b c : Site) (cfg : Bond → Bool) :
    b1a_Wc L F b c cfg = ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
      ENNReal.ofReal (interaction L (b - x.val)) * ENNReal.ofReal (interaction L (y.val - c)) *
        b1a_Psi x.val y.val cfg := by
  unfold b1a_Wc
  refine tsum_congr fun x => tsum_congr fun y => ?_
  rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg L _), ← neg_sub b x.val,
    Bridge.interaction_neg]

theorem b1a_perF (L : ℕ) (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞)
    {cfg : Bond → Bool} (hfin : ∀ x, (cluster cfg x).Finite) (F : Finset Site) :
    ∑' A0 : Finset Site, (open Classical in
      if (((A0 : Set Site) ∈ clusters cfg ∧ (F : Set Site) ∈ clusters cfg) ∧ A0 ≠ F) ∧
          (0 : Site) ∈ F then
        ((A0.card : ℝ≥0∞) ^ 2 * b1a_K2 L G cfg A0 F) / (F.card : ℝ≥0∞) else 0) =
      ∑ b ∈ F, ∑ c ∈ F, b1a_Theta L G F b c cfg := by
  classical
  by_cases hK : cluster cfg 0 = (F : Set Site)
  · have hFcl : (F : Set Site) ∈ clusters cfg := ⟨0, hK⟩
    have h0F : (0 : Site) ∈ F := by
      have := mem_cluster_self cfg 0
      rw [hK] at this
      exact_mod_cast this
    set E := (TreeWitnesses.toBonds F.sym2).filter fun e => cfg e = true with hE
    -- termwise rewriting of the left side
    have h1 : ∀ A0 : Finset Site, (if (((A0 : Set Site) ∈ clusters cfg ∧
          (F : Set Site) ∈ clusters cfg) ∧ A0 ≠ F) ∧ (0 : Site) ∈ F then
        ((A0.card : ℝ≥0∞) ^ 2 * b1a_K2 L G cfg A0 F) / (F.card : ℝ≥0∞) else 0) =
        (F.card : ℝ≥0∞)⁻¹ * ∑ b ∈ F, ∑ c ∈ F, G F E b c (pivotalDist cfg b c) *
          (if (A0 : Set Site) ∈ clusters cfg ∧ A0 ≠ F then
            (A0.card : ℝ≥0∞) ^ 2 * ((∑ x ∈ A0, ENNReal.ofReal (interaction L (b - x))) *
              ∑ y ∈ A0, ENNReal.ofReal (interaction L (y - c))) else 0) := by
      intro A0
      by_cases hC : (A0 : Set Site) ∈ clusters cfg ∧ A0 ≠ F
      · have hc : (((A0 : Set Site) ∈ clusters cfg ∧ (F : Set Site) ∈ clusters cfg) ∧ A0 ≠ F) ∧
            (0 : Site) ∈ F := ⟨⟨⟨hC.1, hFcl⟩, hC.2⟩, h0F⟩
        rw [b1a_ite_pos hc]
        have hrhs : ∀ b c : Site, (if (A0 : Set Site) ∈ clusters cfg ∧ A0 ≠ F then
            (A0.card : ℝ≥0∞) ^ 2 * ((∑ x ∈ A0, ENNReal.ofReal (interaction L (b - x))) *
              ∑ y ∈ A0, ENNReal.ofReal (interaction L (y - c))) else 0) =
            (A0.card : ℝ≥0∞) ^ 2 * ((∑ x ∈ A0, ENNReal.ofReal (interaction L (b - x))) *
              ∑ y ∈ A0, ENNReal.ofReal (interaction L (y - c))) := fun b c => b1a_ite_pos hC _ _
        simp only [hrhs]
        rw [b1a_K2_fin, Finset.mul_sum, ENNReal.div_eq_inv_mul]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
      · have hc : ¬ ((((A0 : Set Site) ∈ clusters cfg ∧ (F : Set Site) ∈ clusters cfg) ∧
            A0 ≠ F) ∧ (0 : Site) ∈ F) := fun h => hC ⟨h.1.1.1, h.1.2⟩
        rw [b1a_ite_neg hc]
        simp only [b1a_ite_neg hC, mul_zero, Finset.sum_const_zero]
    rw [tsum_congr h1, ENNReal.tsum_mul_left]
    have h2 : ∑' A0 : Finset Site, ∑ b ∈ F, ∑ c ∈ F, G F E b c (pivotalDist cfg b c) *
          (if (A0 : Set Site) ∈ clusters cfg ∧ A0 ≠ F then
            (A0.card : ℝ≥0∞) ^ 2 * ((∑ x ∈ A0, ENNReal.ofReal (interaction L (b - x))) *
              ∑ y ∈ A0, ENNReal.ofReal (interaction L (y - c))) else 0) =
        ∑ b ∈ F, ∑ c ∈ F, G F E b c (pivotalDist cfg b c) * ∑' A0 : Finset Site,
          (if (A0 : Set Site) ∈ clusters cfg ∧ A0 ≠ F then
            (A0.card : ℝ≥0∞) ^ 2 * ((∑ x ∈ A0, ENNReal.ofReal (interaction L (b - x))) *
              ∑ y ∈ A0, ENNReal.ofReal (interaction L (y - c))) else 0) := by
      rw [Summable.tsum_finsetSum (fun b _ => CompleteLattice.summable)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Summable.tsum_finsetSum (fun c _ => CompleteLattice.summable)]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact ENNReal.tsum_mul_left
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hkey := b1a_key hK hfin (fun x => ENNReal.ofReal (interaction L (b - x)))
      (fun y => ENNReal.ofReal (interaction L (y - c)))
    rw [hkey, ← b1a_Wc_eq]
    unfold b1a_Theta
    rw [Set.indicator_of_mem (show cfg ∈ {ω : Bond → Bool | cluster ω 0 = (F : Set Site)} from hK)]
    ring
  · have hnot : ∀ A0 : Finset Site, ¬ ((((A0 : Set Site) ∈ clusters cfg ∧
        (F : Set Site) ∈ clusters cfg) ∧ A0 ≠ F) ∧ (0 : Site) ∈ F) := by
      intro A0 h
      obtain ⟨z, hz⟩ := h.1.1.2
      have h0z : (0 : Site) ∈ cluster cfg z := by rw [hz]; exact h.2
      have := cluster_eq_of_mem h0z
      exact hK (this.trans hz)
    refine (tsum_congr fun A0 => b1a_ite_neg (hnot A0) _ _).trans tsum_zero |>.trans ?_
    refine (Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_).symm
    unfold b1a_Theta
    exact Set.indicator_of_notMem (show cfg ∉ {ω : Bond → Bool | cluster ω 0 = (F : Set Site)} from hK) _

theorem b1a_pt (L : ℕ) (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞)
    {cfg : Bond → Bool} (hfin : ∀ x, (cluster cfg x).Finite) :
    b1a_Phi L G cfg = ∑' F : Finset Site, ∑ b ∈ F, ∑ c ∈ F, b1a_Theta L G F b c cfg := by
  rw [b1a_phi_reindex]
  exact tsum_congr fun F => b1a_perF L G hfin F

theorem b1a_rhs (L : ℕ) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞) :
    exposureSum L β (ContactGraph.cycle 1) ⟨1, b1a_p1⟩
      (fun w A => (∀ l, (A l : Set Site) ∈ clusters (w none)) ∧ Function.Injective A)
      (fun w _ _ => w none) b1a_A2 (b1a_T G) =
      ∫⁻ ω, ∑' F : Finset Site, ∑ b ∈ F, ∑ c ∈ F, b1a_Theta L G F b c ω
        ∂percolationMeasure L β := by
  have hp := measurePreserving_eval
    (fun _ : Option (Fin (ContactGraph.cycle 1).n) => percolationMeasure L β) none
  have hmeas : Measurable fun ω : Bond → Bool =>
      ∑' F : Finset Site, ∑ b ∈ F, ∑ c ∈ F, b1a_Theta L G F b c ω :=
    Measurable.tsum fun F => Finset.measurable_sum _ fun b _ =>
      Finset.measurable_sum _ fun c _ => b1a_Theta_meas L G F b c
  have hae : ∀ᵐ ω ∂(Measure.pi fun _ : Option (Fin (ContactGraph.cycle 1).n) =>
      percolationMeasure L β), b1a_Phi L G (ω none) =
      ∑' F : Finset Site, ∑ b ∈ F, ∑ c ∈ F, b1a_Theta L G F b c (ω none) :=
    hp.quasiMeasurePreserving.ae ((Auxiliary45.ae_all_clusters_finite hβ).mono fun cfg h => b1a_pt L G h)
  calc _ = ∫⁻ ω, b1a_Phi L G (ω none) ∂(Measure.pi fun _ :
        Option (Fin (ContactGraph.cycle 1).n) => percolationMeasure L β) := by
        classical
        unfold exposureSum b1a_Phi
        exact lintegral_congr fun ω => tsum_congr fun A => b1a_ite_iff Iff.rfl fun _ => rfl
    _ = ∫⁻ ω, ∑' F : Finset Site, ∑ b ∈ F, ∑ c ∈ F, b1a_Theta L G F b c (ω none) ∂(Measure.pi
        fun _ : Option (Fin (ContactGraph.cycle 1).n) => percolationMeasure L β) :=
      lintegral_congr_ae hae
    _ = _ := hp.lintegral_comp hmeas

end ClockClosureCutCycleIdentification
end Z6
