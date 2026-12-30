module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
public import Z6.Proofs.ConditionalAlternatingExposureChainAux
public import Z6.Proofs.ConditionalAlternatingExposureChainAux5
public import Z6.Proofs.ConditionalAlternatingExposureChainAux8
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux5

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-!
# The exposure-level steps of the identification bound

At an even root, `I^all` is at most the exposure sum with the odd positions clusters of one
configuration off the even union, any coincidences allowed (Harris on the odd class); that sum
splits into `I` and the part where two odd shapes coincide. At an odd root, the odd-first exposure
sum with two coinciding odd shapes is at most the sum of the genuine graph measures over the
partitions identifying two odd positions (Harris on the even class, then the coincidence pattern
of the one-configuration tuple).
-/

@[expose] public section

namespace Z6
namespace Aux8X

variable {g : ContactGraph} {a : Fin g.n → ℕ}

/-- The law of the left side of the parity exchange. -/
abbrev premL (g : ContactGraph) :
    (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop :=
  fun ω A => (∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
    (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenUnion A) (ω none))

/-- The effective configurations of the left side of the parity exchange. -/
noncomputable abbrev premη (g : ContactGraph) :
    (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Bond → Bool :=
  fun ω A i => if g.odd i then closeAt (g.evenUnion A) (ω none) else ω (some i)

/-- The law of the right side of the parity exchange. -/
abbrev qL (g : ContactGraph) :
    (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop :=
  fun ω A => (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
    ∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i))

/-- The effective configurations of the right side of the parity exchange. -/
noncomputable abbrev qη (g : ContactGraph) :
    (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Bond → Bool :=
  fun ω A i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))

/-- The law of the genuine graph measure of a pair of partitions. -/
abbrev idL (g : ContactGraph)
    (π : Finpartition (g.parityClass false) × Finpartition (g.parityClass true)) :
    (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop :=
  fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
    ∀ i j, A i = A j ↔
      (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p)

theorem prem_expand (L : ℕ) (β : ℝ≥0) (root : Fin g.n) (H : LabelledTest g a)
    (hH : Auxiliary164.Ex.Internal H) :
    exposureSum L β g root (premL g) (premη g) a H =
      ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g, Auxiliary164.Ex.coeff L root H A B *
        (percolationMeasure L β (jointN g (Set.univ \ (g.evenUnion A : Set Site)) A B) *
          ∏ i, (if g.odd i = false then percolationMeasure L β
            (Auxiliary164.Ex.cell Set.univ (A i) (B i)) else 1)) := by
  refine expandN L β root H hH (fun _ => Set.univ)
    (fun A => Set.univ \ (g.evenUnion A : Set Site)) _ _ ?_ ?_
  · intro ω A
    simp only [validN, Auxiliary164.Ex.hit_all, Auxiliary164.Ex.hit_off]
  · intro ω A
    funext i
    simp only [Auxiliary164.Ex.effective, Auxiliary164.Ex.cut_all, Auxiliary164.Ex.cut_off]

theorem q_expand (L : ℕ) (β : ℝ≥0) (root : Fin g.n) (H : LabelledTest g a)
    (hH : Auxiliary164.Ex.Internal H) :
    exposureSum L β g root (qL g) (qη g) a H =
      ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g, Auxiliary164.Ex.coeff L root H A B *
        (percolationMeasure L β (jointN g Set.univ A B) *
          ∏ i, (if g.odd i = false then percolationMeasure L β
            (Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)) else 1)) := by
  refine expandN L β root H hH (fun A => Set.univ \ (g.oddUnion A : Set Site))
    (fun _ => Set.univ) _ _ ?_ ?_
  · intro ω A
    simp only [validN, Auxiliary164.Ex.hit_all, Auxiliary164.Ex.hit_off]
    exact and_comm
  · intro ω A
    funext i
    simp only [Auxiliary164.Ex.effective, Auxiliary164.Ex.cut_all, Auxiliary164.Ex.cut_off]

/-- Harris on the odd class at an even root (or on the one-position graph). -/
theorem iall_le_prem (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (hroot : g.odd root = false ∨ g.n = 1)
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (hf : ∀ i l, Monotone (f i l)) (hFi : Auxiliary164.Ex.Internal (cutT L β g a γ b f)) :
    exposureSum L β g root (Auxiliary2410.lawD g (Auxiliary2410.DIall g)) (Auxiliary2410.etaD g (Auxiliary2410.DIall g)) a
        (cutT L β g a γ b f) ≤
      exposureSum L β g root (premL g) (premη g) a (cutT L β g a γ b f) := by
  rw [Auxiliary2410.Chain.iall_expand L β root _ hFi, prem_expand L β root _ hFi]
  by_cases hr : g.odd root = false
  · exact harris_odd L β hβ γ hg root hr b f hf
  have hn := hroot.resolve_left hr
  have hr' : g.odd root = true := by simpa using hr
  have h1 : ∀ j : Fin g.n, j = root := fun j => Fin.ext (by
    have := j.isLt
    have := root.isLt
    omega)
  refine tsum_le_tsum fun A => tsum_le_tsum fun B => mul_le_mul_right ?_ _
  rw [Finset.prod_eq_single root (fun j _ hj => absurd (h1 j) hj) (by simp),
    Finset.prod_eq_single root (fun j _ hj => absurd (h1 j) hj) (by simp)]
  simp only [Auxiliary2410.Chain.domI, hr', ↓reduceIte, Bool.true_eq_false, mul_one]
  refine measure_mono fun ω hω => ?_
  intro i _
  rw [h1 i]
  exact hω

/-- The left side of the parity exchange splits into `I` and the coincidence part. -/
theorem prem_split (L : ℕ) (β : ℝ≥0) (root : Fin g.n) (H : LabelledTest g a)
    (hH : Auxiliary164.Ex.Internal H) :
    exposureSum L β g root (premL g) (premη g) a H =
      exposureSum L β g root (Auxiliary2410.Chain.lawI g) (Auxiliary2410.Chain.etaI g) a H +
        exposureSum L β g root (premL g) (premη g) a
          (fun η A ℓ v => H η A ℓ v * nonInj g A) := by
  have hH' : Auxiliary164.Ex.Internal (fun η A ℓ v => H η A ℓ v * nonInj g A) := by
    intro η η' A ℓ v h
    show H η A ℓ v * nonInj g A = H η' A ℓ v * nonInj g A
    rw [hH η η' A ℓ v h]
  rw [prem_expand L β root H hH, prem_expand L β root _ hH', Auxiliary2410.Chain.i_expand L β root H hH]
  simp only [Auxiliary164.Ex.coeff_mul]
  rw [← tsum_add]
  refine tsum_congr fun A => ?_
  rw [← tsum_add]
  refine tsum_congr fun B => ?_
  by_cases hI : Set.InjOn A (g.parityClass true : Set (Fin g.n))
  · have hJ : Auxiliary164.Ex.joint g (Set.univ \ (g.evenUnion A : Set Site)) A B =
        jointN g (Set.univ \ (g.evenUnion A : Set Site)) A B := by
      ext ω
      simp [Auxiliary164.Ex.joint, jointN, hI]
    rw [hJ]
    simp [nonInj, hI]
  · have hJ : Auxiliary164.Ex.joint g (Set.univ \ (g.evenUnion A : Set Site)) A B = ∅ := by
      ext ω
      simp [Auxiliary164.Ex.joint, hI]
    rw [hJ]
    simp [nonInj, hI]

theorem nonInj_zero (h : ∀ i j, g.odd i = true → g.odd j = true → i = j)
    (A : Auxiliary164.Ex.Shapes g) : nonInj g A = 0 := by
  have : Set.InjOn A (g.parityClass true : Set (Fin g.n)) :=
    (Auxiliary164.Ex.inj A).2 fun i j hi hj _ => h i j hi hj
  simp [nonInj, this]

theorem exposureSum_zero (L : ℕ) (β : ℝ≥0) (root : Fin g.n)
    (law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n →
      Bond → Bool) :
    exposureSum L β g root law η a (fun _ _ _ _ => 0) = 0 := by
  simp [exposureSum, labelledWeight]

/-- One cell term of the odd-coincidence sum is at most its identified terms. -/
theorem term_le' (L : ℕ) (β : ℝ≥0) (root : Fin g.n) (H H1 : LabelledTest g a)
    (hH1 : ∀ η A ℓ v, H η A ℓ v ≤ H1 η A ℓ v) (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g) :
    Auxiliary164.Ex.coeff L root H A B * (nonInj g A *
      percolationMeasure L β {ω | ω ∈ jointN g Set.univ A B ∧ ∀ i, g.odd i = false →
        ω ∈ Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)}) ≤
    ∑ π ∈ (Finset.univ.filter fun π :
        Finpartition (g.parityClass false) × Finpartition (g.parityClass true) =>
          partitionIdentifies π.2),
      Auxiliary164.Ex.coeff L root H1 A B * percolationMeasure L β
        {ω | (∀ i j, A i = A j ↔
            (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p)) ∧
          ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)} := by
  set S : Set Config := {ω | ω ∈ jointN g Set.univ A B ∧ ∀ i, g.odd i = false →
    ω ∈ Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)} with hS
  have hall : ∀ ω ∈ S, ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i) := by
    intro ω hω i
    rcases Bool.eq_false_or_eq_true (g.odd i) with hi | hi
    · exact hω.1 i ((mem_parity i true).2 hi)
    · exact ((cell_off_iff (joint_closed hω.1) _ _).1 (hω.2 i hi)).1
  by_cases hI : Set.InjOn A (g.parityClass true : Set (Fin g.n))
  · simp [nonInj, hI]
  by_cases hne : ∃ ω0, ω0 ∈ S
  swap
  · have : S = ∅ := Set.eq_empty_iff_forall_notMem.2 fun ω hω => hne ⟨ω, hω⟩
    rw [this, measure_empty]
    simp
  obtain ⟨ω0, hω0⟩ := hne
  have hnon : ∀ i, (A i).Nonempty := by
    intro i
    have hc := ((mem_cell_univ _ _ _).1 (hall ω0 hω0 i)).1
    have := mem_cluster_self ω0 (Auxiliary164.Ex.pick (A i))
    rw [hc] at this
    exact ⟨_, this⟩
  have hdis : ∀ i, g.odd i = false → Disjoint (A i) (g.oddUnion A) := fun i hi =>
    ((cell_off_iff (joint_closed hω0.1) _ _).1 (hω0.2 i hi)).2
  have hrel : ∀ i j, A i = A j → g.odd i = g.odd j := by
    intro i j h
    rcases Bool.eq_false_or_eq_true (g.odd i) with hi | hi <;>
      rcases Bool.eq_false_or_eq_true (g.odd j) with hj | hj
    · rw [hi, hj]
    · exfalso
      obtain ⟨x, hx⟩ := hnon j
      have hxi : x ∈ A i := h ▸ hx
      exact Finset.disjoint_left.1 (hdis j hj) hx (mem_oddUnion.2 ⟨i, hi, hxi⟩)
    · exfalso
      obtain ⟨x, hx⟩ := hnon i
      have hxj : x ∈ A j := h ▸ hx
      exact Finset.disjoint_left.1 (hdis i hi) hx (mem_oddUnion.2 ⟨j, hj, hxj⟩)
    · rw [hi, hj]
  have hpart : ∀ (s : Finset (Fin g.n)) i j,
      (∃ p ∈ (Finpartition.ofSetSetoid (Setoid.ker A) s).parts, i ∈ p ∧ j ∈ p) ↔
        j ∈ s ∧ i ∈ s ∧ A j = A i := by
    intro s i j
    rw [← Finpartition.mem_part_iff_exists, Finpartition.mem_part_ofSetSetoid_iff_rel]
    rfl
  let πe := Finpartition.ofSetSetoid (Setoid.ker A) (g.parityClass false)
  let πo := Finpartition.ofSetSetoid (Setoid.ker A) (g.parityClass true)
  have hmem : (πe, πo) ∈ (Finset.univ.filter fun π :
      Finpartition (g.parityClass false) × Finpartition (g.parityClass true) =>
        partitionIdentifies π.2) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only [Auxiliary164.Ex.inj, not_forall, exists_prop] at hI
    obtain ⟨i, j, hi, hj, hij, hne⟩ := hI
    have hi' := (mem_parity i true).2 hi
    have hj' := (mem_parity j true).2 hj
    refine ⟨πo.part i, πo.part_mem.2 hi', ?_⟩
    refine Finset.one_lt_card.2 ⟨i, πo.mem_part hi', j, ?_, hne⟩
    rw [Finpartition.mem_part_ofSetSetoid_iff_rel]
    exact ⟨hi', hj', hij⟩
  have hPI : ∀ i j, A i = A j ↔
      (i = j ∨ (∃ p ∈ πe.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ πo.parts, i ∈ p ∧ j ∈ p) := by
    intro i j
    constructor
    · intro h
      by_cases hij : i = j
      · exact Or.inl hij
      right
      have hp := hrel i j h
      rcases Bool.eq_false_or_eq_true (g.odd i) with hi | hi
      · have hj : g.odd j = true := by rw [← hp]; exact hi
        exact Or.inr ((hpart _ i j).2 ⟨(mem_parity j true).2 hj, (mem_parity i true).2 hi,
          h.symm⟩)
      · have hj : g.odd j = false := by rw [← hp]; exact hi
        exact Or.inl ((hpart _ i j).2 ⟨(mem_parity j false).2 hj, (mem_parity i false).2 hi,
          h.symm⟩)
    · rintro (rfl | hp | hp)
      · rfl
      · exact ((hpart _ i j).1 hp).2.2.symm
      · exact ((hpart _ i j).1 hp).2.2.symm
  let Fπ : Finpartition (g.parityClass false) × Finpartition (g.parityClass true) → ℝ≥0∞ :=
    fun π => Auxiliary164.Ex.coeff L root H1 A B * percolationMeasure L β
      {ω | (∀ i j, A i = A j ↔
          (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p)) ∧
        ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)}
  refine le_trans ?_ (Finset.single_le_sum (f := Fπ) (fun _ _ => zero_le) hmem)
  refine mul_le_mul' (coeff_mono L root hH1 A B) ?_
  rw [show nonInj g A = 1 by simp [nonInj, hI], one_mul]
  exact measure_mono fun ω hω => ⟨hPI, hall ω hω⟩

/-- The odd-coincidence cell sum is at most the identified graph measures. -/
theorem ident_le (L : ℕ) (β : ℝ≥0) (root : Fin g.n) (γ : ℝ) (H : LabelledTest g a)
    (hH1 : ∀ η A ℓ v, H η A ℓ v ≤ withCutoff L β g a γ (fun _ _ _ _ => 1) η A ℓ v) :
    ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g, Auxiliary164.Ex.coeff L root H A B *
      (nonInj g A * percolationMeasure L β {ω | ω ∈ jointN g Set.univ A B ∧
        ∀ i, g.odd i = false →
          ω ∈ Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)}) ≤
    ∑ π ∈ (Finset.univ.filter fun π :
        Finpartition (g.parityClass false) × Finpartition (g.parityClass true) =>
          partitionIdentifies π.2),
      exposureSum L β g root (idL g π) (fun ω _ _ => ω none) a
        (withCutoff L β g a γ fun _ _ _ _ => 1) := by
  have h1i : Auxiliary164.Ex.Internal (withCutoff L β g a γ fun _ _ _ _ => (1 : ℝ≥0∞)) :=
    Auxiliary164.withCutoff_internal L β g a γ _ fun _ _ _ _ _ _ => rfl
  have eI : ∀ π : Finpartition (g.parityClass false) × Finpartition (g.parityClass true),
      exposureSum L β g root (idL g π) (fun ω _ _ => ω none) a
        (withCutoff L β g a γ fun _ _ _ _ => 1) =
      ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g,
        Auxiliary164.Ex.coeff L root (withCutoff L β g a γ fun _ _ _ _ => 1) A B *
          percolationMeasure L β {ω | (∀ i j, A i = A j ↔
            (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p)) ∧
            ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)} := by
    intro π
    have : idL g π = fun (ω : Auxiliary164.Ex.Sample g) (A : Auxiliary164.Ex.Shapes g) => (∀ i j, A i = A j ↔
            (i = j ∨ (∃ p ∈ π.1.parts, i ∈ p ∧ j ∈ p) ∨ ∃ p ∈ π.2.parts, i ∈ p ∧ j ∈ p)) ∧
          ∀ i, (A i : Set Site) ∈ clusters (ω none) := by
      funext ω A
      exact propext and_comm
    rw [this]
    exact one_expand L β g root a _ h1i _
  rw [Finset.sum_congr rfl fun π _ => eI π,
    ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun A => ?_
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun B => ?_
  exact term_le' L β root H _ hH1 A B

/-- Harris on the even class at an odd root, then the coincidence pattern. -/
theorem q_le_ident (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (hroot : g.odd root = true)
    (b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞)
    (f : Fin g.n → (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) ×
      ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (hf : ∀ i l, Monotone (f i l)) (hFi : Auxiliary164.Ex.Internal (cutT L β g a γ b f))
    (hF1 : ∀ η A ℓ v, cutT L β g a γ b f η A ℓ v ≤
      withCutoff L β g a γ (fun _ _ _ _ => 1) η A ℓ v) :
    exposureSum L β g root (qL g) (qη g) a
        (fun η A ℓ v => cutT L β g a γ b f η A ℓ v * nonInj g A) ≤
    ∑ π ∈ (Finset.univ.filter fun π :
        Finpartition (g.parityClass false) × Finpartition (g.parityClass true) =>
          partitionIdentifies π.2),
      exposureSum L β g root (idL g π) (fun ω _ _ => ω none) a
        (withCutoff L β g a γ fun _ _ _ _ => 1) := by
  have hH' : Auxiliary164.Ex.Internal (fun η A ℓ v => cutT L β g a γ b f η A ℓ v * nonInj g A) := by
    intro η η' A ℓ v h
    show cutT L β g a γ b f η A ℓ v * nonInj g A = cutT L β g a γ b f η' A ℓ v * nonInj g A
    rw [hFi η η' A ℓ v h]
  rw [q_expand L β root _ hH']
  simp only [Auxiliary164.Ex.coeff_mul]
  refine le_trans (le_of_eq ?_) ((harris_even L β hβ γ hg root hroot b f hf).trans
    (ident_le L β root γ _ hF1))
  exact tsum_congr fun A => tsum_congr fun B => by ring

end Aux8X
end Z6
