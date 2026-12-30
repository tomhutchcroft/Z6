module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
import Z6.Proofs.ClockGeneratorInternalBondBoundAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux2
import Z6.Evolution.DeficitPositivityAux

/-!
# Internal-bond opening bound: auxiliary lemmas 3

Merging two clusters by opening a bond.
-/

@[expose] public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary631
open TreeWitnesses

/-- Opening a bond joining a point of the cluster of `b` to a point of the cluster of `c`
merges the two clusters. -/
theorem cluster_update_true_merge {η : Bond → Bool} {d : Bond} {u v b c : Site}
    (hdv : d.val = s(u, v)) (hu : u ∈ cluster η b) (hv : v ∈ cluster η c) :
    cluster (Function.update η d true) b = cluster η b ∪ cluster η c := by
  ext w
  constructor
  · intro hw
    induction hw with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail a a' _ hab ih =>
      rcases adj_update_cases hab with h1 | h1
      · rcases ih with ih | ih
        · exact Or.inl (ih.tail h1)
        · exact Or.inr (ih.tail h1)
      · rw [hdv] at h1
        rcases Sym2.eq_iff.1 h1 with ⟨-, h2⟩ | ⟨-, h2⟩
        · subst h2; exact Or.inr hv
        · subst h2; exact Or.inl hu
  · rintro (hw | hw)
    · exact cluster_mono (le_update_true η d) b hw
    · have hvb : v ∈ cluster (Function.update η d true) b := by
        have hne : u ≠ v := by
          intro h
          subst h
          exact absurd hdv (by
            intro h'
            exact d.2 (by rw [h']; exact Sym2.mk_isDiag_iff.2 rfl))
        refine (cluster_mono (le_update_true η d) b hu).tail ⟨hne, ?_⟩
        have : (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) = d := Subtype.ext hdv.symm
        rw [this]; simp
      have hcv : cluster η c = cluster η v := (cluster_eq_of_mem hv).symm
      rw [hcv] at hw
      exact hvb.trans (cluster_mono (le_update_true η d) v hw)

/-- The first input (`clock_ordered_contact_switching`), as a closed proposition. -/
def SwitchInput : Prop :=
  ∀ {L : ℕ} (_hL : 1 ≤ L) {β : ℝ≥0} (_hβ0 : 0 < β)
    (allowed : Set Bond) (_hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (_hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
    (x y : Site),
    open Classical in
    let R := Finset.univ.map r
    let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
    let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
      Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
      x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
      ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
    let orderedCut (ω : Bond → Bool) :=
      y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
        StrictMono (fun i => p.edges.idxOf (r i).val)
    let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
    (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
      chain ω A →
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
    (∀ ω : Bond → Bool, orderedCut ω →
      (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
    (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (entryJ L ^ j) *
        (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
          then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ j) *
        (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β))

open Classical in
/-- One bond: switching a pivotal bond between two sites. -/
theorem switch_pair (hS : SwitchInput) {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (d : Bond)
    (hd : bondRate L d = entryJ L) (x y : Site) (f : (Bond → Bool) → ℝ≥0∞) (hf : Measurable f) :
    ENNReal.ofReal (entryJ L) *
      (∫⁻ ω, (if ω d = false ∧ cluster ω x ≠ cluster ω y ∧
          ∃ u ∈ cluster ω x, ∃ v ∈ cluster ω y, d.val = s(u, v)
        then f (Function.update ω d true) else 0) ∂percolationMeasure L β) =
    ENNReal.ofReal (switchingFactor L β) *
      (∫⁻ ω, (if d ∈ pivotalBonds ω x y then f ω else 0) ∂percolationMeasure L β) := by
  let r : Fin 1 ↪ Bond := ⟨fun _ => d, fun a b _ => Subsingleton.elim a b⟩
  have h := (hS hL hβ0 Set.univ (Or.inr hβ) 1 r (fun i => ⟨Set.mem_univ _, hd⟩) x y).2.2 f hf
  simp only [pow_one] at h
  simp only [Set.mem_univ, ↓reduceIte] at h
  have hmem : ∀ e, e ∈ Finset.map r Finset.univ ↔ e = d := by
    intro e
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, -, rfl⟩; rfl
    · rintro rfl; exact ⟨0, Finset.mem_univ _, rfl⟩
  have hopen : ∀ ω : Bond → Bool,
      (fun e => if e ∈ Finset.map r Finset.univ then true else ω e) = Function.update ω d true := by
    intro ω; funext e
    rw [Function.update_apply]
    simp only [hmem]
  simp only [hopen] at h
  have hc1 : ∀ ω : Bond → Bool, (ω d = false ∧ cluster ω x ≠ cluster ω y ∧
        ∃ u ∈ cluster ω x, ∃ v ∈ cluster ω y, d.val = s(u, v)) ↔
      ((∀ e ∈ Finset.map r Finset.univ, ω e = false) ∧ ∃ A : Fin (1 + 1) → Set Site,
        Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧ x ∈ A 0 ∧ y ∈ A (Fin.last 1) ∧
          ∀ i : Fin 1, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)) := by
    intro ω
    have hR : (∀ e ∈ Finset.map r Finset.univ, ω e = false) ↔ ω d = false := by
      constructor
      · intro h; exact h d ((hmem d).2 rfl)
      · intro h e he; rw [(hmem e).1 he]; exact h
    rw [hR]
    constructor
    · rintro ⟨h1, h2, u, hu, v, hv, h3⟩
      refine ⟨h1, ![cluster ω x, cluster ω y], ?_, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij h2
        · exact absurd hij.symm h2
        · rfl
      · intro i
        fin_cases i
        · exact ⟨x, rfl⟩
        · exact ⟨y, rfl⟩
      · exact mem_cluster_self ω x
      · exact mem_cluster_self ω y
      · intro i
        fin_cases i
        exact ⟨u, hu, v, hv, h3⟩
    · rintro ⟨h1, A, hinj, hcl, hx, hy, hch⟩
      obtain ⟨x', hx'⟩ := hcl 0
      obtain ⟨y', hy'⟩ := hcl (Fin.last 1)
      have hAx : cluster ω x = A 0 := by
        rw [← hx']; exact cluster_eq_of_mem (hx' ▸ hx)
      have hAy : cluster ω y = A (Fin.last 1) := by
        rw [← hy']; exact cluster_eq_of_mem (hy' ▸ hy)
      refine ⟨h1, ?_, ?_⟩
      · rw [hAx, hAy]
        intro h
        have := hinj h
        exact absurd this (by decide)
      · obtain ⟨u, hu, v, hv, h3⟩ := hch 0
        exact ⟨u, hAx ▸ hu, v, hAy ▸ hv, h3⟩
  have hc2g : ∀ η ω : Bond → Bool, η = ω →
      ((y ∈ cluster ω x ∧ (∀ i : Fin 1, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph η).Walk x y, p.IsPath ∧
        StrictMono (fun i : Fin 1 => p.edges.idxOf (r i).val)) ↔ d ∈ pivotalBonds ω x y) := by
    intro η ω hηω
    subst hηω
    constructor
    · rintro ⟨-, h, -⟩
      exact h 0
    · intro hp
      have hyx : y ∈ cluster η x := hp.2.1
      refine ⟨hyx, fun _ => hp, ?_⟩
      have hreach : (TreeWitnesses.openGraph η).Reachable x y :=
        (SimpleGraph.reachable_iff_reflTransGen (G := TreeWitnesses.openGraph η) x y).2 hyx
      obtain ⟨p, hp'⟩ := hreach.exists_isPath
      exact ⟨p, hp', fun a b hab => absurd hab (by omega)⟩
  let M : (Bond → Bool) → (Bond → Bool) := fun ω e => if e ∈ (Set.univ : Set Bond) then ω e else false
  have hM : ∀ ω, M ω = ω := fun ω => by funext e; simp [M]
  rw [show (∫⁻ ω, (if ω d = false ∧ cluster ω x ≠ cluster ω y ∧
        ∃ u ∈ cluster ω x, ∃ v ∈ cluster ω y, d.val = s(u, v)
        then f (Function.update ω d true) else 0) ∂percolationMeasure L β) =
      ∫⁻ ω, (if (∀ e ∈ Finset.map r Finset.univ, ω e = false) ∧ ∃ A : Fin (1 + 1) → Set Site,
        Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧ x ∈ A 0 ∧ y ∈ A (Fin.last 1) ∧
          ∀ i : Fin 1, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
        then f (Function.update ω d true) else 0) ∂percolationMeasure L β from
      lintegral_congr fun ω => if_congr (hc1 ω) rfl rfl]
  rw [show (∫⁻ ω, (if d ∈ pivotalBonds ω x y then f ω else 0) ∂percolationMeasure L β) =
      ∫⁻ ω, (if y ∈ cluster ω x ∧ (∀ i : Fin 1, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph (M ω)).Walk x y, p.IsPath ∧
        StrictMono (fun i : Fin 1 => p.edges.idxOf (r i).val) then f ω else 0)
        ∂percolationMeasure L β from
      lintegral_congr fun ω => if_congr (hc2g (M ω) ω (hM ω)).symm rfl rfl]
  convert h using 5
  exact (hc2g _ _ (hM _)).trans (hc2g _ _ (by funext e; simp)).symm

open Classical in
/-- The set of pivotal bonds joined by the opening of `e` (as in the target). -/
def jset (ω : Bond → Bool) (b c : Site) (e : Bond) : Set Bond :=
  {d ∈ pivotalBonds ω b c |
    ∃ u ∈ e.val, ∃ v ∈ e.val,
      u ∈ cluster (Function.update ω d false) b ∧
      v ∉ cluster (Function.update ω d false) b}

open Classical in
/-- The internal-bond functional of the target. -/
noncomputable def intl (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Bond → Bool) (A : Set Site) : ℝ :=
  finLift (fun F =>
    ∑ e ∈ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = false),
      bondRate L e * ∑ b ∈ F, ∑ c ∈ F, clockDeficit L β F 1 1 b c *
        (φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c))) A

theorem clockDeficit_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (b c : Site) : 0 ≤ clockDeficit L β U 1 1 b c := by
  unfold clockDeficit F18.contactSum
  refine tsum_nonneg fun x => tsum_nonneg fun y => ?_
  exact mul_nonneg (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))
    (Auxiliary47.offDeficit_nonneg hβ U 1 1 le_rfl le_rfl _ _)

theorem bondRate_nonneg (L : ℕ) (e : Bond) : 0 ≤ bondRate L e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ x y => simpa [bondRate] using Bridge.interaction_nonneg L (y - x)

open Classical in
theorem internal_abs_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ)
    (hφ : BddAbove (Set.range fun N => |φ N|)) (ω : Bond → Bool)
    (hK : (cluster ω 0).Finite) :
    |intl L β φ ω (cluster ω 0)| ≤ (clockDiscreteLip φ).toReal *
      ∑ e ∈ (TreeWitnesses.toBonds hK.toFinset.sym2).filter (fun e => ω e = false),
        ∑ b ∈ hK.toFinset, ∑ c ∈ hK.toFinset,
          bondRate L e * clockDeficit L β hK.toFinset 1 1 b c * ((jset ω b c e).ncard : ℝ) := by
  have hint : intl L β φ ω (cluster ω 0) =
      ∑ e ∈ (TreeWitnesses.toBonds hK.toFinset.sym2).filter (fun e => ω e = false),
      bondRate L e * ∑ b ∈ hK.toFinset, ∑ c ∈ hK.toFinset, clockDeficit L β hK.toFinset 1 1 b c *
        (φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)) := by
    unfold intl finLift
    simp only [hK, dite_true]
  rw [hint, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [Finset.mem_filter, TreeWitnesses.mem_toBonds, Finset.mem_sym2_iff] at he
  obtain ⟨he1, he2⟩ := he
  have hterm : ∀ b ∈ hK.toFinset, ∀ c ∈ hK.toFinset,
      |clockDeficit L β hK.toFinset 1 1 b c *
        (φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c))| ≤
      clockDeficit L β hK.toFinset 1 1 b c *
        ((clockDiscreteLip φ).toReal * ((jset ω b c e).ncard : ℝ)) := by
    intro b hb c hc
    have hb' : b ∈ cluster ω 0 := by simpa using hb
    have hc' : c ∈ cluster ω 0 := by simpa using hc
    have hcl : cluster ω b = cluster ω 0 := cluster_eq_of_mem hb'
    have hcb : c ∈ cluster ω b := by rw [hcl]; exact hc'
    have hin : ∀ u ∈ e.val, u ∈ cluster ω b := fun u hu => by
      rw [hcl]; simpa using he1 u hu
    have h2 := (first_conjunct φ hφ ω b c e hcb he2 hin).2
    rw [abs_mul, abs_of_nonneg (clockDeficit_nonneg hβ _ b c)]
    exact mul_le_mul_of_nonneg_left h2 (clockDeficit_nonneg hβ _ b c)
  have h1 : |∑ b ∈ hK.toFinset, ∑ c ∈ hK.toFinset, clockDeficit L β hK.toFinset 1 1 b c *
        (φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c))| ≤
      ∑ b ∈ hK.toFinset, ∑ c ∈ hK.toFinset, clockDeficit L β hK.toFinset 1 1 b c *
        ((clockDiscreteLip φ).toReal * ((jset ω b c e).ncard : ℝ)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => hterm b hb c hc))
  rw [abs_mul, abs_of_nonneg (bondRate_nonneg L e)]
  calc _ ≤ bondRate L e * ∑ b ∈ hK.toFinset, ∑ c ∈ hK.toFinset,
        clockDeficit L β hK.toFinset 1 1 b c *
          ((clockDiscreteLip φ).toReal * ((jset ω b c e).ncard : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (bondRate_nonneg L e)
    _ = _ := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        ring

theorem ite_pos' {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) : (if P then a else b) = a := by
  simp [h]

theorem ite_neg' {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) : (if P then a else b) = b := by
  simp [h]

open Classical in
/-- The weight of one `(b, c, d, e)` configuration in the opening bound. -/
noncomputable def tm (L : ℕ) (β : ℝ≥0) (ω : Bond → Bool) (b c : Site) (d e : Bond) : ℝ≥0∞ :=
  if c ∈ cluster ω b ∧ d ∈ jset ω b c e ∧ ω e = false ∧ (∀ u ∈ e.val, u ∈ cluster ω b) then
    ENNReal.ofReal (bondRate L e) *
      ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 b c) (cluster ω b))
  else 0

/-- The weight of one root `b`. -/
noncomputable def Zf (L : ℕ) (β : ℝ≥0) (ω : Bond → Bool) (b : Site) : ℝ≥0∞ :=
  ∑' c, ∑' d, ∑' e, tm L β ω b c d e

open Classical in
theorem tsum_d_tm {L : ℕ} {β : ℝ≥0} (ω : Bond → Bool) (b c : Site) (e : Bond)
    (hcb : c ∈ cluster ω b) :
    ∑' d, tm L β ω b c d e =
      if ω e = false ∧ (∀ u ∈ e.val, u ∈ cluster ω b) then
        ENNReal.ofReal (bondRate L e) *
          ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 b c) (cluster ω b)) *
            ((jset ω b c e).ncard : ℝ≥0∞) else 0 := by
  have hfin : (jset ω b c e).Finite := (pivotalBonds_finite hcb).subset fun d hd => hd.1
  by_cases hE : ω e = false ∧ (∀ u ∈ e.val, u ∈ cluster ω b)
  · rw [ite_pos' hE]
    have : ∀ d, tm L β ω b c d e = (jset ω b c e).indicator (fun _ =>
        ENNReal.ofReal (bondRate L e) *
          ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 b c) (cluster ω b))) d := by
      intro d
      unfold tm
      by_cases hd : d ∈ jset ω b c e
      · rw [ite_pos' ⟨hcb, hd, hE.1, hE.2⟩, Set.indicator_of_mem hd]
      · rw [ite_neg' (fun h => hd h.2.1), Set.indicator_of_notMem hd]
    have h2 : ((jset ω b c e).encard : ℝ≥0∞) = ((jset ω b c e).ncard : ℝ≥0∞) := by
      rw [← hfin.cast_ncard_eq]; rfl
    rw [tsum_congr this, ← tsum_subtype (jset ω b c e) (fun _ =>
      ENNReal.ofReal (bondRate L e) *
        ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 b c) (cluster ω b))),
      ENNReal.tsum_set_const, h2, mul_comm]
  · rw [ite_neg' hE]
    refine tsum_eq_zero_iff.2 fun d => ?_
    unfold tm
    simp [hE]

open Classical in
theorem sum_Zf {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ω : Bond → Bool)
    (hK : (cluster ω 0).Finite) :
    ENNReal.ofReal (∑ e ∈ (TreeWitnesses.toBonds hK.toFinset.sym2).filter (fun e => ω e = false),
        ∑ b ∈ hK.toFinset, ∑ c ∈ hK.toFinset,
          bondRate L e * clockDeficit L β hK.toFinset 1 1 b c * ((jset ω b c e).ncard : ℝ)) =
      ∑ b ∈ hK.toFinset, Zf L β ω b := by
  set F := hK.toFinset with hFdef
  have hF : (F : Set Site) = cluster ω 0 := hK.coe_toFinset
  have hnn : ∀ b c, 0 ≤ clockDeficit L β F 1 1 b c := fun b c => clockDeficit_nonneg hβ F b c
  have hX : ∀ e b c, 0 ≤ bondRate L e * clockDeficit L β F 1 1 b c * ((jset ω b c e).ncard : ℝ) :=
    fun e b c => mul_nonneg (mul_nonneg (bondRate_nonneg L e) (hnn b c)) (Nat.cast_nonneg _)
  rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg
    fun c _ => hX e b c)]
  have hE : ∀ e, ENNReal.ofReal (∑ b ∈ F, ∑ c ∈ F, bondRate L e * clockDeficit L β F 1 1 b c *
      ((jset ω b c e).ncard : ℝ)) = ∑ b ∈ F, ∑ c ∈ F, ENNReal.ofReal (bondRate L e *
        clockDeficit L β F 1 1 b c * ((jset ω b c e).ncard : ℝ)) := by
    intro e
    rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => Finset.sum_nonneg fun c _ => hX e b c)]
    exact Finset.sum_congr rfl fun b _ => ENNReal.ofReal_sum_of_nonneg fun c _ => hX e b c
  simp_rw [hE]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' : b ∈ cluster ω 0 := by simpa [hFdef] using hb
  have hcl : cluster ω b = cluster ω 0 := cluster_eq_of_mem hb'
  have hFb : (F : Set Site) = cluster ω b := by rw [hcl, hF]
  unfold Zf
  have hc0 : ∀ c, c ∉ F → ∑' d, ∑' e, tm L β ω b c d e = 0 := by
    intro c hc
    refine tsum_eq_zero_iff.2 fun d =>
      tsum_eq_zero_iff.2 fun e => ?_
    unfold tm
    have : ¬ (c ∈ cluster ω b ∧ d ∈ jset ω b c e ∧ ω e = false ∧ ∀ u ∈ e.val, u ∈ cluster ω b) :=
      fun h => hc (by rw [Finset.mem_coe.symm, hFb]; exact h.1)
    rw [ite_neg' this]
  rw [tsum_eq_sum (s := F) (fun c hc => hc0 c hc)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' : c ∈ cluster ω b := by rw [← hFb]; exact hc
  rw [tsum_comm]
  have hrow : ∀ e : Bond, ∑' d, tm L β ω b c d e = _ := fun e => tsum_d_tm ω b c e hc'
  simp_rw [hrow]
  have hsupp : ∀ e ∉ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = false),
      (if ω e = false ∧ (∀ u ∈ e.val, u ∈ cluster ω b) then
        ENNReal.ofReal (bondRate L e) *
          ENNReal.ofReal (finLift (fun F => clockDeficit L β F 1 1 b c) (cluster ω b)) *
            ((jset ω b c e).ncard : ℝ≥0∞) else 0) = 0 := by
    intro e he
    rw [ite_eq_right_iff]
    intro h
    exfalso
    apply he
    rw [Finset.mem_filter, TreeWitnesses.mem_toBonds, Finset.mem_sym2_iff]
    exact ⟨fun a ha => by rw [← Finset.mem_coe, hFb]; exact h.2 a ha, h.1⟩
  rw [tsum_eq_sum hsupp]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_filter, TreeWitnesses.mem_toBonds, Finset.mem_sym2_iff] at he
  rw [ite_pos' ⟨he.2, fun u hu => by
      have := he.1 u hu
      rw [← Finset.mem_coe, hFb] at this
      exact this⟩]
  rw [← hFb, finLift_coe, ENNReal.ofReal_mul (mul_nonneg (bondRate_nonneg L e) (hnn b c)),
    ENNReal.ofReal_mul (bondRate_nonneg L e), ENNReal.ofReal_natCast]

open Classical in
theorem enorm_integrand_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ)
    (hφ : BddAbove (Set.range fun N => |φ N|)) (ω : Bond → Bool) (hK : (cluster ω 0).Finite) :
    ‖intl L β φ ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal‖ₑ ≤
      clockDiscreteLip φ * ((∑' b, if b ∈ cluster ω 0 then Zf L β ω b else 0) /
        ((cluster ω 0).encard : ℝ≥0∞)) := by
  have hlip := lip_lt_top φ hφ
  have hA := internal_abs_le hβ φ hφ ω hK
  set S := ∑ e ∈ (TreeWitnesses.toBonds hK.toFinset.sym2).filter (fun e => ω e = false),
        ∑ b ∈ hK.toFinset, ∑ c ∈ hK.toFinset,
          bondRate L e * clockDeficit L β hK.toFinset 1 1 b c * ((jset ω b c e).ncard : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg
    fun c _ => mul_nonneg (mul_nonneg (bondRate_nonneg L e) (clockDeficit_nonneg hβ _ b c))
      (Nat.cast_nonneg _)
  have hn : ((cluster ω 0).encard : ℝ≥0∞) ≠ ⊤ := encard_ne_top_of_finite hK
  have hsum : (∑' b, if b ∈ cluster ω 0 then Zf L β ω b else 0) = ENNReal.ofReal S := by
    rw [hS, sum_Zf hβ ω hK]
    rw [tsum_eq_sum (s := hK.toFinset)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      exact ite_pos' (by simpa using hb)
    · intro b hb
      exact ite_neg' (by simpa using hb)
  rw [hsum, ← ofReal_norm, Real.norm_eq_abs, abs_div]
  set n := ((cluster ω 0).encard : ℝ≥0∞).toReal with hndef
  have hnn : 0 ≤ n := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hnn]
  have hlt : ENNReal.ofReal n = ((cluster ω 0).encard : ℝ≥0∞) := ENNReal.ofReal_toReal hn
  have hnpos : 0 < n := by
    have h1 : (1 : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) := by
      exact_mod_cast one_le_encard_cluster ω
    have := ENNReal.toReal_mono hn h1
    simpa [hndef] using lt_of_lt_of_le one_pos this
  rw [← hlt, ← ENNReal.ofReal_toReal hlip.ne, ← ENNReal.ofReal_div_of_pos hnpos,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hA hnn

theorem measure_open_le (L : ℕ) (β : ℝ≥0) (e : Bond) :
    percolationMeasure L β {ω | ω e = true} ≤ ENNReal.ofReal ((β : ℝ) * bondRate L e) := by
  have hm : MeasurableSet {ω : Bond → Bool | ω e = true} :=
    measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  have heq : {ω : Bond → Bool | ω e = true} = (fun ω => ω e) ⁻¹' {true} := rfl
  rw [heq, ← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton true),
    percolationMeasure, Measure.infinitePi_map_eval,
    ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton true) rfl (by simp)]
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  change 1 - Real.exp (-((β : ℝ) * bondRate L e)) ≤ _
  have hExp := Real.add_one_le_exp (-((β : ℝ) * bondRate L e))
  linarith

theorem bondRate_eq_zero_or {L : ℕ} (e : Bond) :
    bondRate L e = entryJ L ∨ bondRate L e = 0 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [bondRate, Sym2.lift_mk, interaction, entryJ, rangeCount]
    by_cases h : y - x ≠ 0 ∧ ∀ i, |(y - x) i| ≤ (L : ℤ)
    · left; rw [ite_pos' h]
    · right; rw [ite_neg' h]

theorem ae_closed_of_rate_ne {L : ℕ} {β : ℝ≥0} (d : Bond) (hd : bondRate L d ≠ entryJ L) :
    ∀ᵐ ω ∂percolationMeasure L β, ω d = false := by
  have h0 : bondRate L d = 0 := (bondRate_eq_zero_or d).resolve_left hd
  have := measure_open_le L β d
  rw [h0, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at this
  rw [ae_iff]
  simpa using this

open Classical in
theorem measurable_finLift (F : Finset Site → ℝ≥0∞) : Measurable (finLift F) := by
  have h : finLift F = fun K => ∑' A : Finset Site, if K = (A : Set Site) then F A else 0 := by
    funext K
    by_cases hK : K.Finite
    · rw [tsum_eq_single hK.toFinset]
      · simp [finLift, hK]
      · intro A hA
        have : K ≠ (A : Set Site) := fun h => hA (by rw [← Finset.coe_inj, hK.coe_toFinset, h])
        simp [this]
    · have : ∀ A : Finset Site, K ≠ (A : Set Site) := fun A h => hK (h ▸ A.finite_toSet)
      simp [finLift, hK, this]
  rw [h]
  exact Measurable.tsum fun A => Measurable.ite (measurableSet_singleton _) measurable_const
    measurable_const

end Auxiliary631
end Z6
