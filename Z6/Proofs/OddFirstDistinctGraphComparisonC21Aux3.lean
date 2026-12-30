module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
public import Z6.Proofs.OddFirstDistinctGraphComparisonC21Aux
public import Z6.Proofs.OddFirstDistinctGraphComparisonC21Aux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux5

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-! # Cell bookkeeping for the odd-root odd-first comparison -/

public section

namespace Z6
namespace Auxiliary2412

private theorem coeff_mono (L : ℕ) {g : ContactGraph} (root : Fin g.n) {a : Fin g.n → ℕ}
    {H H' : LabelledTest g a} (h : ∀ η A ℓ v, H η A ℓ v ≤ H' η A ℓ v)
    (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g) :
    Auxiliary164.Ex.coeff L root H A B ≤ Auxiliary164.Ex.coeff L root H' A B := by
  unfold Auxiliary164.Ex.coeff
  split_ifs
  · apply ENNReal.div_le_div_right
    unfold labelledWeight
    exact tsum_le_tsum fun ℓ => tsum_le_tsum fun v => mul_le_mul_right (h _ _ _ _) _
  · exact le_rfl

/-- Equal positions of a same-configuration tuple are equal or both even. -/
private theorem same_rel {g : ContactGraph} {A : Auxiliary164.Ex.Shapes g} {B : Auxiliary164.Ex.Marks g}
    {ω0 : Config} (hω0 : ω0 ∈ Auxiliary164.Ex.joint g Set.univ A B ∧ ∀ i, g.odd i = false →
      ω0 ∈ Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)) :
    ∀ i j, A i = A j → i = j ∨ (g.odd i = false ∧ g.odd j = false) := by
  have hnon : ∀ i, (A i).Nonempty := by
    intro i
    have hcell : ω0 ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i) := by
      cases hi : g.odd i
      · exact ((cell_off_iff (joint_closed hω0.1) _ _).1 (hω0.2 i hi)).1
      · exact hω0.1.2 i ((mem_parity i true).2 hi)
    have hc := ((mem_cell_univ _ _ _).1 hcell).1
    have := mem_cluster_self ω0 (Auxiliary164.Ex.pick (A i))
    rw [hc] at this
    exact ⟨_, this⟩
  have hdis : ∀ i, g.odd i = false → Disjoint (A i) (g.oddUnion A) := fun i hi =>
    ((cell_off_iff (joint_closed hω0.1) _ _).1 (hω0.2 i hi)).2
  have hinjo := (Auxiliary164.Ex.inj A).1 hω0.1.1
  intro i j h
  rcases Bool.eq_false_or_eq_true (g.odd i) with hi | hi <;>
    rcases Bool.eq_false_or_eq_true (g.odd j) with hj | hj
  · exact Or.inl (hinjo i j hi hj h)
  · exfalso
    obtain ⟨x, hx⟩ := hnon j
    have hxi : x ∈ A i := h ▸ hx
    exact Finset.disjoint_left.1 (hdis j hj) hx (mem_oddUnion.2 ⟨i, hi, hxi⟩)
  · exfalso
    obtain ⟨x, hx⟩ := hnon i
    have hxj : x ∈ A j := h ▸ hx
    exact Finset.disjoint_left.1 (hdis i hi) hx (mem_oddUnion.2 ⟨j, hj, hxj⟩)
  · exact Or.inr ⟨hi, hj⟩

/-- A non-injective tuple whose coincidences are even realizes an even identification. -/
private theorem exists_ident {g : ContactGraph} (A : Fin g.n → Finset Site)
    (hrel : ∀ i j, A i = A j → i = j ∨ (g.odd i = false ∧ g.odd j = false))
    (hinj : ¬ Function.Injective A) :
    ∃ π ∈ (Finset.univ.filter fun π :
        Finpartition (g.parityClass false) × Finpartition (g.parityClass true) =>
          partitionIdentifies π.1 ∧ ¬ partitionIdentifies π.2),
      ∀ i j, A i = A j ↔
        (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p) := by
  let πe := Finpartition.ofSetSetoid (Setoid.ker A) (g.parityClass false)
  have hpart : ∀ i j, (∃ p ∈ πe.parts, i ∈ p ∧ j ∈ p) ↔
      j ∈ g.parityClass false ∧ i ∈ g.parityClass false ∧ A j = A i := by
    intro i j
    rw [← Finpartition.mem_part_iff_exists, Finpartition.mem_part_ofSetSetoid_iff_rel]
    rfl
  refine ⟨(πe, ⊥), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, A i = A j ∧ i ≠ j := by
      by_contra hc
      exact hinj fun i j h => by
        by_contra hne
        exact hc ⟨i, j, h, hne⟩
    obtain ⟨hi, hj⟩ := (hrel i j hij).resolve_left hne
    have hi' := (mem_parity i false).2 hi
    have hj' := (mem_parity j false).2 hj
    refine ⟨πe.part i, πe.part_mem.2 hi', ?_⟩
    refine Finset.one_lt_card.2 ⟨i, πe.mem_part hi', j, ?_, hne⟩
    rw [Finpartition.mem_part_ofSetSetoid_iff_rel]
    exact ⟨hi', hj', hij⟩
  · rintro ⟨p, hp, hc⟩
    obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.1 hp
    simp at hc
  · intro i j
    constructor
    · intro h
      rcases hrel i j h with rfl | ⟨hi, hj⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ((hpart i j).2
          ⟨(mem_parity j false).2 hj, (mem_parity i false).2 hi, h.symm⟩))
    · rintro (rfl | hp | ⟨p, hp, hi, hj⟩)
      · rfl
      · exact ((hpart i j).1 hp).2.2.symm
      · obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.1 hp
        rw [Finset.mem_singleton] at hi hj
        rw [hi, hj]

/-- One same-configuration cell term is at most its genuine or identified term. -/
private theorem term_le (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n)
    {a : Fin g.n → ℕ} (H H1 : LabelledTest g a) (hH1 : ∀ η A ℓ v, H η A ℓ v ≤ H1 η A ℓ v)
    (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g) :
    Auxiliary164.Ex.coeff L root H A B *
      percolationMeasure L β {ω | ω ∈ Auxiliary164.Ex.joint g Set.univ A B ∧ ∀ i, g.odd i = false →
        ω ∈ Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)} ≤
    Auxiliary164.Ex.coeff L root H A B * percolationMeasure L β
        {ω | Function.Injective A ∧ ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)} +
      ∑ π ∈ (Finset.univ.filter fun π :
          Finpartition (g.parityClass false) × Finpartition (g.parityClass true) =>
            partitionIdentifies π.1 ∧ ¬ partitionIdentifies π.2),
        Auxiliary164.Ex.coeff L root H1 A B * percolationMeasure L β
          {ω | (∀ i j, A i = A j ↔
              (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p)) ∧
            ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)} := by
  have hall : ∀ ω : Config, (ω ∈ Auxiliary164.Ex.joint g Set.univ A B ∧ ∀ i, g.odd i = false →
      ω ∈ Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)) →
      ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i) := by
    intro ω hω i
    rcases Bool.eq_false_or_eq_true (g.odd i) with hi | hi
    · exact hω.1.2 i ((mem_parity i true).2 hi)
    · exact ((cell_off_iff (joint_closed hω.1) _ _).1 (hω.2 i hi)).1
  by_cases hne : ∃ ω0 : Config, ω0 ∈ Auxiliary164.Ex.joint g Set.univ A B ∧ ∀ i, g.odd i = false →
      ω0 ∈ Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)
  swap
  · have : {ω | ω ∈ Auxiliary164.Ex.joint g Set.univ A B ∧ ∀ i, g.odd i = false →
        ω ∈ Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun ω hω => hne ⟨ω, hω⟩
    rw [this, measure_empty, mul_zero]
    exact zero_le
  obtain ⟨ω0, hω0⟩ := hne
  by_cases hinj : Function.Injective A
  · refine le_trans ?_ le_self_add
    refine mul_le_mul_right (measure_mono ?_) _
    intro ω hω
    exact ⟨hinj, hall ω hω⟩
  obtain ⟨π, hmem, hPI⟩ := exists_ident A (same_rel hω0) hinj
  have hle : Auxiliary164.Ex.coeff L root H A B *
      percolationMeasure L β {ω | ω ∈ Auxiliary164.Ex.joint g Set.univ A B ∧ ∀ i, g.odd i = false →
        ω ∈ Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)} ≤
      Auxiliary164.Ex.coeff L root H1 A B * percolationMeasure L β
          {ω | (∀ i j, A i = A j ↔
              (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p)) ∧
            ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)} :=
    mul_le_mul' (coeff_mono L root hH1 A B) (measure_mono fun ω hω => ⟨hPI, hall ω hω⟩)
  refine le_add_left (hle.trans ?_)
  let Fπ : Finpartition (g.parityClass false) × Finpartition (g.parityClass true) → ℝ≥0∞ :=
    fun π => Auxiliary164.Ex.coeff L root H1 A B * percolationMeasure L β
      {ω | (∀ i j, A i = A j ↔
          (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p)) ∧
        ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)}
  exact Finset.single_le_sum (f := Fπ) (fun _ _ => zero_le) hmem

/-- The same-configuration cell sum is at most the genuine graph plus the even identifications. -/
theorem same_le (L : ℕ) (β : ℝ≥0)
    (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ) (γ : ℝ) (H : LabelledTest g a)
    (hH : Auxiliary164.Ex.Internal H) (hH1 : ∀ η A ℓ v, H η A ℓ v ≤ withCutoff L β g a γ
      (fun _ _ _ _ => 1) η A ℓ v) :
    ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g, Auxiliary164.Ex.coeff L root H A B *
      percolationMeasure L β {ω | ω ∈ Auxiliary164.Ex.joint g Set.univ A B ∧ ∀ i, g.odd i = false →
        ω ∈ Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)} ≤
    exposureSum L β g root
        (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
        (fun ω _ _ => ω none) a H +
      ∑ π ∈ (Finset.univ.filter fun π :
          Finpartition (g.parityClass false) × Finpartition (g.parityClass true) =>
            partitionIdentifies π.1 ∧ ¬ partitionIdentifies π.2),
        exposureSum L β g root
          (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            ∀ i j, A i = A j ↔
              (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p))
          (fun ω _ _ => ω none) a (withCutoff L β g a γ fun _ _ _ _ => 1) := by
  have h1i : Auxiliary164.Ex.Internal (withCutoff L β g a γ fun _ _ _ _ => (1 : ℝ≥0∞)) :=
    Auxiliary164.withCutoff_internal L β g a γ _ fun _ _ _ _ _ _ => rfl
  have eG : exposureSum L β g root
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a H = ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g,
        Auxiliary164.Ex.coeff L root H A B * percolationMeasure L β
          {ω | Function.Injective A ∧ ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)} := by
    have : (fun (ω : Auxiliary164.Ex.Sample g) (A : Auxiliary164.Ex.Shapes g) =>
        (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A) =
        fun (ω : Auxiliary164.Ex.Sample g) (A : Auxiliary164.Ex.Shapes g) =>
          Function.Injective A ∧ ∀ i, (A i : Set Site) ∈ clusters (ω none) := by
      funext ω A
      exact propext and_comm
    rw [this]
    exact one_expand L β g root a H hH _
  have eI : ∀ π : Finpartition (g.parityClass false) × Finpartition (g.parityClass true),
      exposureSum L β g root
        (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
          ∀ i j, A i = A j ↔
            (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p))
        (fun ω _ _ => ω none) a (withCutoff L β g a γ fun _ _ _ _ => 1) =
      ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g,
        Auxiliary164.Ex.coeff L root (withCutoff L β g a γ fun _ _ _ _ => 1) A B *
          percolationMeasure L β {ω | (∀ i j, A i = A j ↔
            (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p)) ∧
            ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)} := by
    intro π
    have : (fun (ω : Auxiliary164.Ex.Sample g) (A : Auxiliary164.Ex.Shapes g) =>
        (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
          ∀ i j, A i = A j ↔
            (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p)) =
        fun (ω : Auxiliary164.Ex.Sample g) (A : Auxiliary164.Ex.Shapes g) => (∀ i j, A i = A j ↔
            (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p)) ∧
          ∀ i, (A i : Set Site) ∈ clusters (ω none) := by
      funext ω A
      exact propext and_comm
    rw [this]
    exact one_expand L β g root a _ h1i _
  rw [eG, Finset.sum_congr rfl fun π _ => eI π,
    ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← tsum_add]
  refine tsum_le_tsum fun A => ?_
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← tsum_add]
  refine tsum_le_tsum fun B => ?_
  exact term_le L β g root H _ hH1 A B

/-! ### The odd-first side -/

private theorem swap4 {α β γ δ : Type*} (F : α → β → γ → δ → ℝ≥0∞) :
    ∑' a, ∑' b, ∑' c, ∑' d, F a b c d = ∑' c, ∑' d, ∑' a, ∑' b, F a b c d := by
  calc ∑' a, ∑' b, ∑' c, ∑' d, F a b c d = ∑' a, ∑' c, ∑' d, ∑' b, F a b c d :=
        tsum_congr fun a => by
          rw [tsum_comm]
          exact tsum_congr fun c => tsum_comm
    _ = _ := by
        rw [tsum_comm]
        exact tsum_congr fun c => tsum_comm

/-- On a cycle or a path, a position other than a given one has a contact. -/
private theorem exists_contact (g : ContactGraph)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (i j : Fin g.n) (hij : i ≠ j) : ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i := by
  rcases hg with ⟨k, rfl⟩ | ⟨r, c, rfl⟩
  · exact ⟨i, Or.inl rfl⟩
  · by_cases hi : i.val < r
    · exact ⟨⟨i.val, hi⟩, Or.inl (Fin.ext rfl)⟩
    · have hjr : j.val < r := by
        have h1 := j.2
        have h2 := i.2
        have h3 : i.val ≠ j.val := fun h => hij (Fin.ext h)
        change j.val < r + 1 at h1
        change i.val < r + 1 at h2
        omega
      refine ⟨⟨r - 1, (by change r - 1 < r; omega)⟩, Or.inr (Fin.ext ?_)⟩
      have h2 := i.2
      change i.val < r + 1 at h2
      change r - 1 + 1 = i.val
      omega

/-- A label point of position `i`. -/
private noncomputable def lab (g : ContactGraph) (ℓ : Fin g.m → Site × Site) (i : Fin g.n) :
    Site :=
  if h : ∃ e, (g.ends e).1 = i then (ℓ h.choose).1
  else if h' : ∃ e, (g.ends e).2 = i then (ℓ h'.choose).2 else 0

/-- The label-free part of the weight. -/
private noncomputable def Kw (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (ℓ : Fin g.m → Site × Site) (v : (i : Fin g.n) → Fin (a i) → Site) : ℝ≥0∞ :=
  b (ℓ, v) * ∏ e, ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))

/-- The root weight. -/
private noncomputable def Rt (A : Finset Site) : ℝ≥0∞ :=
  if (0 : Site) ∈ A then ((A.card : ℝ≥0∞))⁻¹ else 0

/-- The one-position weight. -/
private noncomputable def Ψw (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (ℓ : Fin g.m → Site × Site) (v : (i : Fin g.n) → Fin (a i) → Site) (i : Fin g.n)
    (A : Finset Site) (C : Finset Bond) : ℝ≥0∞ :=
  (∏ e ∈ Finset.univ.filter (fun e => (g.ends e).1 = i), if (ℓ e).1 ∈ A then 1 else 0) *
    (∏ e ∈ Finset.univ.filter (fun e => (g.ends e).2 = i), if (ℓ e).2 ∈ A then 1 else 0) *
    (∏ s, if v i s ∈ A then 1 else 0) *
    (if flowLambda L β ^ γ ≤ normalizedVolume L β (A : Set Site) then 1 else 0) *
    f i (ℓ, v) (A, {e : Bond | decide (e ∈ C) = true ∧ ∀ x ∈ e.1, x ∈ A})

private theorem ind_mono {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then (1 : ℝ≥0∞) else 0) ≤ if q then 1 else 0 := by
  by_cases hp : p
  · simp [hp, h hp]
  · simp [hp]

private theorem Ψw_mono (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (hf : ∀ i l, Monotone (f i l)) (ℓ : Fin g.m → Site × Site)
    (v : (i : Fin g.n) → Fin (a i) → Site) (i : Fin g.n) (A A' : Finset Site)
    (C C' : Finset Bond) (hA : A ⊆ A') (hC : C ⊆ C') :
    Ψw L β γ g a f ℓ v i A C ≤ Ψw L β γ g a f ℓ v i A' C' := by
  unfold Ψw
  have hv : normalizedVolume L β (A : Set Site) ≤ normalizedVolume L β (A' : Set Site) := by
    unfold normalizedVolume
    refine div_le_div_of_nonneg_right (ENNReal.toReal_mono ?_ ?_) ?_
    · rw [Set.encard_coe_eq_coe_finsetCard]
      exact ENNReal.coe_ne_top
    · exact_mod_cast Set.encard_le_encard (Finset.coe_subset.mpr hA)
    · unfold zetaReal
      exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' ?_ ?_) ?_) ?_) ?_
  · exact Finset.prod_le_prod fun e _ => ind_mono fun h => hA h
  · exact Finset.prod_le_prod fun e _ => ind_mono fun h => hA h
  · exact Finset.prod_le_prod fun s _ => ind_mono fun h => hA h
  · exact ind_mono fun h => h.trans hv
  · refine hf i (ℓ, v) ⟨hA, fun e he => ⟨?_, fun x hx => hA (he.2 x hx)⟩⟩
    have := he.1
    simp only [decide_eq_true_eq] at this ⊢
    exact hC this

private theorem Ψw_pin (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (ℓ : Fin g.m → Site × Site) (v : (i : Fin g.n) → Fin (a i) → Site) (i : Fin g.n)
    (hex : ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i) (A : Finset Site) (C : Finset Bond)
    (hne : Ψw L β γ g a f ℓ v i A C ≠ 0) : lab g ℓ i ∈ A := by
  unfold lab
  split_ifs with h1 h2
  · by_contra hc
    apply hne
    unfold Ψw
    rw [Finset.prod_eq_zero (i := h1.choose)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.choose_spec⟩) (by simp [hc])]
    simp
  · by_contra hc
    apply hne
    unfold Ψw
    rw [Finset.prod_eq_zero (s := Finset.univ.filter (fun e => (g.ends e).2 = i))
      (i := h2.choose) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.choose_spec⟩) (by simp [hc])]
    simp
  · exfalso
    obtain ⟨e, he | he⟩ := hex
    · exact h1 ⟨e, he⟩
    · exact h2 ⟨e, he⟩

private theorem coeff_decomp (L : ℕ) (β : ℝ≥0) (γ : ℝ) (g : ContactGraph) (root : Fin g.n)
    (a : Fin g.n → ℕ)
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g) :
    Auxiliary164.Ex.coeff L root (withCutoff L β g a γ fun η A ℓ v => b (ℓ, v) *
        ∏ i, f i (ℓ, v) (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})) A B =
      ∑' ℓ, ∑' v, Kw L g a b ℓ v * (Rt (A root) * ∏ i, Ψw L β γ g a f ℓ v i (A i) (B i)) := by
  unfold Auxiliary164.Ex.coeff labelledWeight
  split_ifs with h0
  · rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ℓ => ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun v => ?_
    have e1 : (∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) =
        (∏ e, ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
          ((∏ e, if (ℓ e).1 ∈ A (g.ends e).1 then (1 : ℝ≥0∞) else 0) *
            ∏ e, if (ℓ e).2 ∈ A (g.ends e).2 then (1 : ℝ≥0∞) else 0) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases h1 : (ℓ e).1 ∈ A (g.ends e).1 <;> by_cases h2 : (ℓ e).2 ∈ A (g.ends e).2 <;>
        simp [h1, h2]
    have e2 : (∏ e, if (ℓ e).1 ∈ A (g.ends e).1 then (1 : ℝ≥0∞) else 0) =
        ∏ i, ∏ e ∈ Finset.univ.filter (fun e => (g.ends e).1 = i),
          if (ℓ e).1 ∈ A i then (1 : ℝ≥0∞) else 0 := by
      rw [← Finset.prod_fiberwise Finset.univ (fun e => (g.ends e).1)]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.1 he).2]
    have e3 : (∏ e, if (ℓ e).2 ∈ A (g.ends e).2 then (1 : ℝ≥0∞) else 0) =
        ∏ i, ∏ e ∈ Finset.univ.filter (fun e => (g.ends e).2 = i),
          if (ℓ e).2 ∈ A i then (1 : ℝ≥0∞) else 0 := by
      rw [← Finset.prod_fiberwise Finset.univ (fun e => (g.ends e).2)]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.1 he).2]
    rw [e1, e2, e3]
    simp only [Ψw, Kw, Rt, h0, ↓reduceIte, Finset.prod_mul_distrib, withCutoff, cutoffWeight,
      Auxiliary164.Ex.readMarks]
    ring
  · simp [Rt, h0]

/-- The odd-first cell sum is at most the same-configuration one (odd root). -/
theorem jo_le_same (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (hroot : g.odd root = true) (a : Fin g.n → ℕ) (γ : ℝ)
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (hf : ∀ i l, Monotone (f i l))
    (hFi : Auxiliary164.Ex.Internal (withCutoff L β g a γ fun η A ℓ v => b (ℓ, v) *
        ∏ i, f i (ℓ, v) (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i}))) :
    exposureSum L β g root (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a (withCutoff L β g a γ
        fun η A ℓ v => b (ℓ, v) *
          ∏ i, f i (ℓ, v) (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})) ≤
    ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g,
      Auxiliary164.Ex.coeff L root (withCutoff L β g a γ fun η A ℓ v => b (ℓ, v) *
        ∏ i, f i (ℓ, v) (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})) A B *
      percolationMeasure L β {ω | ω ∈ Auxiliary164.Ex.joint g Set.univ A B ∧ ∀ i, g.odd i = false →
        ω ∈ Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)} := by
  rw [Auxiliary164.jo_expand L β g root a _ hFi]
  simp only [lawMeasure_atom]
  have expand : ∀ M : Auxiliary164.Ex.Shapes g → Auxiliary164.Ex.Marks g → ℝ≥0∞,
      ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g,
        Auxiliary164.Ex.coeff L root (withCutoff L β g a γ fun η A ℓ v => b (ℓ, v) *
          ∏ i, f i (ℓ, v) (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})) A B * M A B =
      ∑' ℓ, ∑' v, Kw L g a b ℓ v * ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g,
        Rt (A root) * (∏ i, Ψw L β γ g a f ℓ v i (A i) (B i)) * M A B := by
    intro M
    calc _ = ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g, ∑' ℓ, ∑' v, Kw L g a b ℓ v *
          (Rt (A root) * (∏ i, Ψw L β γ g a f ℓ v i (A i) (B i)) * M A B) := by
          refine tsum_congr fun A => tsum_congr fun B => ?_
          rw [coeff_decomp, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun ℓ => ?_
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun v => ?_
          ring
      _ = _ := by
          rw [swap4]
          refine tsum_congr fun ℓ => tsum_congr fun v => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun A => ?_
          rw [← ENNReal.tsum_mul_left]
  rw [expand, expand]
  refine tsum_le_tsum fun ℓ => tsum_le_tsum fun v => mul_le_mul_right ?_ _
  refine main_labels L β hβ g root hroot (Ψw L β γ g a f ℓ v) Rt (lab g ℓ) ?_ ?_
  · intro i _ A A' C C' hA hC
    exact Ψw_mono L β γ g a f hf ℓ v i A A' C C' hA hC
  · intro i hi A C hne
    have hir : i ≠ root := fun h => by rw [h, hroot] at hi; exact Bool.noConfusion hi
    exact Ψw_pin L β γ g a f ℓ v i (exists_contact g hg i root hir) A C hne

end Auxiliary2412
end Z6
