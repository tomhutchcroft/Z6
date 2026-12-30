module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation

/-!
# Expansion of the odd-first exposure sum over finite internal configurations

The additive split of the test of the odd-first exposure sum along a partition of unity depending
only on the shapes.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary164
namespace Ex
noncomputable section
abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
variable {g : ContactGraph}
abbrev Sample (g : ContactGraph) := Option (Fin g.n) → Config
abbrev Shapes (g : ContactGraph) := Fin g.n → Finset Site
abbrev Marks (g : ContactGraph) := Fin g.n → Finset Bond

def pick (A : Finset Site) : Site := if h : A.Nonempty then h.choose else 0

def cut (D : Set Site) (ω : Config) : Config :=
  fun e => if ∀ x ∈ e.1, x ∈ D then ω e else false

def hit (D : Set Site) (A : Finset Site) (ω : Config) : Prop :=
  pick A ∈ D ∧ cluster (cut D ω) (pick A) = (A : Set Site)

theorem cut_all (ω : Config) : cut Set.univ ω = ω := by
  funext e
  simp [cut]

theorem cut_off (U : Finset Site) (ω : Config) :
    cut (Set.univ \ (U : Set Site)) ω = closeAt U ω := by
  funext e
  unfold cut closeAt
  split_ifs with h k k
  · obtain ⟨x, hx, he⟩ := k
    exact ((h x he).2 hx).elim
  · rfl
  · rfl
  · exact (h fun x he => ⟨Set.mem_univ _, fun hx => k ⟨x, hx, he⟩⟩).elim

theorem rep {A : Finset Site} {ω : Config} {x : Site}
    (h : cluster ω x = (A : Set Site)) : pick A ∈ cluster ω x := by
  have hn : A.Nonempty := ⟨x, show x ∈ (A : Set Site) from h ▸ mem_cluster_self ω x⟩
  rw [h, pick, dite_eq_left hn]
  exact hn.choose_spec

theorem hit_all (A : Finset Site) (ω : Config) :
    hit Set.univ A ω ↔ (A : Set Site) ∈ clusters ω := by
  rw [hit, cut_all]
  exact ⟨fun h => ⟨_, h.2⟩, fun ⟨_, h⟩ =>
    ⟨Set.mem_univ _, (cluster_eq_of_mem (rep h)).trans h⟩⟩

theorem hit_off (U A : Finset Site) (ω : Config) :
    hit (Set.univ \ (U : Set Site)) A ω ↔ (A : Set Site) ∈ clustersOff U ω := by
  rw [hit, cut_off]
  refine ⟨fun h => ⟨_, h.1.2, h.2.symm⟩, ?_⟩
  rintro ⟨x, hx, h⟩
  have hr := rep h.symm
  refine ⟨⟨Set.mem_univ _, ?_⟩, (cluster_eq_of_mem hr).trans h.symm⟩
  -- As in notMem_of_mem_cluster_closeAt in Z6/Defs/Sec5.
  generalize pick A = y at hr ⊢
  rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨b, -, _, hb⟩
  · exact hx
  intro hy
  unfold closeAt at hb
  rw [ite_eq_left ⟨y, hy, Sym2.mem_mk_right b y⟩] at hb
  exact Bool.false_ne_true hb

def records (A : Finset Site) (B : Finset Bond) (ω : Config) : Prop :=
  ∀ e, e ∈ B ↔ (∀ x ∈ e.1, x ∈ A) ∧ ω e = true

theorem exists_records (A : Finset Site) (ω : Config) : ∃ B, records A B ω := by
  have hf : {e : Bond | (∀ x ∈ e.1, x ∈ A) ∧ ω e = true}.Finite :=
    ((A.sym2.finite_toSet).preimage (f := fun e : Bond => e.val)
      Subtype.val_injective.injOn).subset fun _ h => Finset.mem_sym2_iff.mpr h.1
  exact ⟨hf.toFinset, fun _ => Set.Finite.mem_toFinset _⟩

def cell (D : Set Site) (A : Finset Site) (B : Finset Bond) : Set Config :=
  {ω | pick A ∈ D ∧ cluster (cut D ω) (pick A) = (A : Set Site) ∧ records A B (cut D ω)}

theorem mem_cell (D : Set Site) (A : Finset Site) (B : Finset Bond) (ω : Config) :
    ω ∈ cell D A B ↔ hit D A ω ∧ records A B (cut D ω) := and_assoc.symm

theorem meas_cell (D : Set Site) (A : Finset Site) (B : Finset Bond) :
    MeasurableSet (cell D A B) := by
  have hm : Measurable (cut D) := by
    refine measurable_pi_iff.mpr fun e => ?_
    unfold cut
    split_ifs
    · exact measurable_pi_apply e
    · exact measurable_const
  simp only [cell, ← and_assoc, Set.ofPred_and]
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.const _)
    ((measurableSet_cluster_eq (pick A) A).preimage hm)) ?_
  unfold records
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun e => MeasurableSet.iff (MeasurableSet.const _) ?_
  rw [Set.ofPred_and]
  exact
    ((MeasurableSet.const _).inter (((measurable_pi_apply e).comp hm)
      (measurableSet_singleton true)))

def joint (g : ContactGraph) (D : Set Site) (A : Shapes g) (B : Marks g) : Set Config :=
  {ω | Set.InjOn A (g.parityClass true : Set (Fin g.n)) ∧
    ∀ i ∈ g.parityClass true, ω ∈ cell D (A i) (B i)}

def sides (g : ContactGraph) (E O : Set Site) (A : Shapes g) (B : Marks g) :
    Option (Fin g.n) → Set Config
  | none => joint g O A B
  | some i => if g.odd i = false then cell E (A i) (B i) else Set.univ

def atom (g : ContactGraph) (E O : Set Site) (A : Shapes g) (B : Marks g) : Set (Sample g) :=
  Set.univ.pi (sides g E O A B)

theorem meas_atom (E O : Set Site) (A : Shapes g) (B : Marks g) :
    MeasurableSet (atom g E O A B) := by
  apply MeasurableSet.univ_pi
  rintro (_ | i)
  · simp only [sides, joint, Set.ofPred_and]
    refine MeasurableSet.inter (MeasurableSet.const _) ?_
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => meas_cell _ _ _
  · rw [sides]
    split_ifs
    · exact meas_cell _ _ _
    · exact MeasurableSet.univ

def valid (g : ContactGraph) (E O : Set Site) (ω : Sample g) (A : Shapes g) : Prop :=
  (∀ i ∈ g.parityClass false, hit E (A i) (ω (some i))) ∧
  (∀ i ∈ g.parityClass true, hit O (A i) (ω none)) ∧
  Set.InjOn A (g.parityClass true : Set (Fin g.n))

def effective (g : ContactGraph) (E O : Set Site) (ω : Sample g) (i : Fin g.n) : Config :=
  if g.odd i then cut O (ω none) else cut E (ω (some i))

theorem mem_atom (E O : Set Site) (A : Shapes g) (B : Marks g) (ω : Sample g) :
    ω ∈ atom g E O A B ↔ valid g E O ω A ∧
      ∀ i, records (A i) (B i) (effective g E O ω i) := by
  have parity (i : Fin g.n) (p : Bool) : i ∈ g.parityClass p ↔ g.odd i = p := by
    simp [ContactGraph.parityClass]
  constructor
  · intro h
    have ho : ω none ∈ joint g O A B := h none (Set.mem_univ _)
    have he (i) (hi : i ∈ g.parityClass false) : ω (some i) ∈ cell E (A i) (B i) := by
      simpa only [sides, (parity i false).mp hi, ↓reduceIte] using h (some i) (Set.mem_univ _)
    refine ⟨⟨fun i hi => ((mem_cell _ _ _ _).mp (he i hi)).1, fun i hi => ((mem_cell _ _ _ _).mp (ho.2 i hi)).1, ho.1⟩, fun i => ?_⟩
    cases hi : g.odd i
    · simpa [effective, hi] using (he i ((parity i false).mpr hi)).2.2
    · simpa [effective, hi] using (ho.2 i ((parity i true).mpr hi)).2.2
  · rintro ⟨⟨he, ho, hinj⟩, hr⟩ (_ | i) _
    · refine ⟨hinj, fun i hi => (mem_cell _ _ _ _).mpr ⟨ho i hi, ?_⟩⟩
      simpa [effective, (parity i true).mp hi] using hr i
    · rw [sides]
      split_ifs with hi
      · exact (mem_cell _ _ _ _).mpr ⟨he i ((parity i false).mpr hi), by simpa [effective, hi] using hr i⟩
      · exact Set.mem_univ _

def readMarks (B : Marks g) (i : Fin g.n) (e : Bond) : Bool := decide (e ∈ B i)

variable {a : Fin g.n → ℕ}

@[expose] def Internal (F : LabelledTest g a) : Prop :=
  ∀ η η' A ℓ v, (∀ i e, (∀ x ∈ e.1, x ∈ A i) → η i e = η' i e) →
    F η A ℓ v = F η' A ℓ v

theorem weight_eq (L : ℕ) (F : LabelledTest g a) (hF : Internal F)
    (η : Fin g.n → Config) (A : Shapes g) (B : Marks g)
    (hr : ∀ i, records (A i) (B i) (η i)) :
    labelledWeight L g a F η A = labelledWeight L g a F (readMarks B) A := by
  have he : F η A = F (readMarks B) A := by
    funext ℓ v
    apply hF
    intro i e h
    simp [readMarks, hr i e]
    exact fun _ => h
  simp only [labelledWeight, he]

def coeff (L : ℕ) (root : Fin g.n) (F : LabelledTest g a) (A : Shapes g) (B : Marks g) :
    ℝ≥0∞ :=
  if (0 : Site) ∈ A root then
    labelledWeight L g a F (readMarks B) A / ((A root).card : ℝ≥0∞) else 0

theorem split_weight (L : ℕ) (root : Fin g.n) (F : LabelledTest g a) (hF : Internal F)
    (E O : Set Site) (ω : Sample g) (A : Shapes g) :
    (if valid g E O ω A ∧ (0 : Site) ∈ A root then
      labelledWeight L g a F (effective g E O ω) A / ((A root).card : ℝ≥0∞) else 0) =
    ∑' B : Marks g, (atom g E O A B).indicator (fun _ => coeff L root F A B) ω := by
  choose B hB using fun i => exists_records (A i) (effective g E O ω i)
  rw [tsum_eq_single B]
  · rw [Set.indicator_apply, mem_atom, weight_eq L F hF _ A B hB]
    simp [coeff, hB, ite_and]
  · intro C hC
    apply Set.indicator_of_notMem
    intro h
    have hc := ((mem_atom _ _ _ _ _).mp h).2
    apply hC
    funext i
    exact Finset.ext fun e => (hc i e).trans (hB i e).symm

def lawMeasure (g : ContactGraph) (L : ℕ) (β : ℝ≥0) : Measure (Sample g) :=
  Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β

theorem expand (L : ℕ) (β : ℝ≥0) (root : Fin g.n) (F : LabelledTest g a) (hF : Internal F)
    (E O : Shapes g → Set Site)
    (law : Sample g → Shapes g → Prop) (η : Sample g → Shapes g → Fin g.n → Config)
    (hl : ∀ ω A, law ω A ↔ valid g (E A) (O A) ω A)
    (he : ∀ ω A, η ω A = effective g (E A) (O A) ω) :
    exposureSum L β g root law η a F =
      ∑' A : Shapes g, ∑' B : Marks g,
        coeff L root F A B * lawMeasure g L β (atom g (E A) (O A) A B) := by
  let f := fun (A : Shapes g) (B : Marks g) =>
    (atom g (E A) (O A) A B).indicator (fun _ => coeff L root F A B)
  have hm (A B) : Measurable (f A B) := measurable_const.indicator (meas_atom _ _ _ _)
  calc
    _ = ∫⁻ ω, ∑' A, ∑' B, f A B ω ∂lawMeasure g L β := by
      unfold exposureSum
      apply lintegral_congr
      intro ω
      apply tsum_congr
      intro A
      simp only [hl, he]
      exact split_weight L root F hF _ _ ω A
    _ = _ := by
      rw [lintegral_tsum fun A => (Measurable.tsum (hm A)).aemeasurable]
      apply tsum_congr
      intro A
      rw [lintegral_tsum fun B => (hm A B).aemeasurable]
      apply tsum_congr
      intro B
      exact lintegral_indicator_const (meas_atom _ _ _ _) _

theorem coeff_mul (L : ℕ) (root : Fin g.n) (F : LabelledTest g a)
    (t : Shapes g → ℝ≥0∞) (A : Shapes g) (B : Marks g) :
    coeff L root (fun η C ℓ v => F η C ℓ v * t C) A B = coeff L root F A B * t A := by
  unfold coeff
  split_ifs
  · simp only [labelledWeight, ← mul_assoc, ENNReal.tsum_mul_right, div_eq_mul_inv]
    ac_rfl
  · exact (zero_mul _).symm

theorem inj (A : Shapes g) :
    Set.InjOn A (g.parityClass true : Set (Fin g.n)) ↔
      ∀ i j, g.odd i = true → g.odd j = true → A i = A j → i = j := by
  simp only [Set.InjOn, Finset.mem_coe, ContactGraph.parityClass, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun h i j hi hj => h hi hj, fun h i hi j hj => h i j hi hj⟩

end
end Ex

/-- The law of the odd-first exposure sum. -/
abbrev joLaw (g : ContactGraph) :
    (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop :=
  fun ω A => (∀ i, g.odd i = true → (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
    (∀ i j, g.odd i = true → g.odd j = true → A i = A j → i = j) ∧
    ∀ i, g.odd i = false → (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i))

/-- The effective configurations of the odd-first exposure sum. -/
noncomputable abbrev joEta (g : ContactGraph) :
    (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n → Bond → Bool :=
  fun ω A i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))

/-- Expansion of the odd-first exposure sum over finite internal configurations. -/
theorem jo_expand (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ)
    (H : LabelledTest g a) (hH : Ex.Internal H) :
    exposureSum L β g root (joLaw g) (joEta g) a H =
      ∑' A : Ex.Shapes g, ∑' B : Ex.Marks g, Ex.coeff L root H A B *
        Ex.lawMeasure g L β (Ex.atom g (Set.univ \ (g.oddUnion A : Set (Fin 6 → ℤ)))
          Set.univ A B) := by
  refine Ex.expand L β root H hH (fun A => Set.univ \ (g.oddUnion A : Set (Fin 6 → ℤ)))
    (fun _ => Set.univ) (joLaw g) (joEta g) ?_ ?_
  · intro ω A
    simp only [Ex.valid, Ex.hit_all, Ex.hit_off, joLaw,
      ContactGraph.parityClass, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun i hi => h3 i hi, fun i hi => h1 i hi, (Ex.inj A).mpr h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun i hi => h2 i hi, (Ex.inj A).mp h3, fun i hi => h1 i hi⟩
  · intro ω A
    funext i
    simp only [joEta, Ex.effective, Ex.cut_all, Ex.cut_off]

/-- The additive split of the test along a partition of unity depending on the shapes. -/
theorem jo_split (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ)
    (H : LabelledTest g a) (hH : Ex.Internal H) (t s : Ex.Shapes g → ℝ≥0∞)
    (hts : ∀ A, t A + s A = 1) :
    exposureSum L β g root (joLaw g) (joEta g) a H =
      exposureSum L β g root (joLaw g) (joEta g) a (fun η A ℓ v => H η A ℓ v * t A) +
      exposureSum L β g root (joLaw g) (joEta g) a (fun η A ℓ v => H η A ℓ v * s A) := by
  have hi (u : Ex.Shapes g → ℝ≥0∞) :
      Ex.Internal (fun η A ℓ v => H η A ℓ v * u A) := by
    intro η η' A ℓ v he
    exact congrArg (· * u A) (hH η η' A ℓ v he)
  rw [jo_expand L β g root a H hH, jo_expand L β g root a _ (hi t),
    jo_expand L β g root a _ (hi s), ← tsum_add]
  refine tsum_congr fun A => ?_
  rw [← tsum_add]
  refine tsum_congr fun B => ?_
  rw [Ex.coeff_mul, Ex.coeff_mul, ← add_mul, ← mul_add, hts, mul_one]

end Auxiliary164
end Z6
