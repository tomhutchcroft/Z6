module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Assembly.ParityExchangeLatticeExhaustion

public section
namespace Z6
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Auxiliary2424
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
  {ω | ∀ i ∈ g.parityClass true, ω ∈ cell D (A i) (B i)}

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
  · simp only [sides, joint]
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => meas_cell _ _ _
  · rw [sides]
    split_ifs
    · exact meas_cell _ _ _
    · exact MeasurableSet.univ

theorem mass (μ : Measure Config) [IsProbabilityMeasure μ] (E O : Set Site)
    (A : Shapes g) (B : Marks g) :
    (Measure.pi fun _ : Option (Fin g.n) => μ) (atom g E O A B) =
      μ (joint g O A B) * ∏ i ∈ g.parityClass false, μ (cell E (A i) (B i)) := by
  rw [atom, Measure.pi_pi, Fintype.prod_option, ContactGraph.parityClass, Finset.prod_filter]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [sides, apply_ite μ]

def valid (g : ContactGraph) (E O : Set Site) (ω : Sample g) (A : Shapes g) : Prop :=
  (∀ i ∈ g.parityClass false, hit E (A i) (ω (some i))) ∧
  (∀ i ∈ g.parityClass true, hit O (A i) (ω none))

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
    refine ⟨⟨fun i hi => ((mem_cell _ _ _ _).mp (he i hi)).1, fun i hi => ((mem_cell _ _ _ _).mp (ho i hi)).1, ⟩, fun i => ?_⟩
    cases hi : g.odd i
    · simpa [effective, hi] using (he i ((parity i false).mpr hi)).2.2
    · simpa [effective, hi] using (ho i ((parity i true).mpr hi)).2.2
  · rintro ⟨⟨he, ho⟩, hr⟩ (_ | i) _
    · refine fun i hi => (mem_cell _ _ _ _).mpr ⟨ho i hi, ?_⟩
      simpa [effective, (parity i true).mp hi] using hr i
    · rw [sides]
      split_ifs with hi
      · exact (mem_cell _ _ _ _).mpr ⟨he i ((parity i false).mpr hi), by simpa [effective, hi] using hr i⟩
      · exact Set.mem_univ _

def readMarks (B : Marks g) (i : Fin g.n) (e : Bond) : Bool := decide (e ∈ B i)

variable {a : Fin g.n → ℕ}

def Internal (F : LabelledTest g a) : Prop :=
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

theorem extract {ι : Type} {m n : ι → ℝ≥0∞}
    (h : ∀ F : ι → ℝ≥0∞, (∑' q, F q * m q) = ∑' q, F q * n q) (q : ι) : m q = n q := by
  simpa [ite_mul] using h (fun i => if i = q then 1 else 0)

theorem exhaust : ∃ V : ℕ → Finset Site, Monotone V ∧ ∀ v, ∃ n, v ∈ V n := by
  let f : Site → ℕ := Encodable.encode
  have hf : Function.Injective f := Encodable.encode_injective
  refine ⟨fun n => ((Set.finite_Iic n).preimage hf.injOn).toFinset, ?_, ?_⟩
  · intro m n h v hv
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_Iic] at hv ⊢
    exact hv.trans h
  · intro v
    exact ⟨f v, (Set.Finite.mem_toFinset _).mpr (show f v ≤ f v from le_rfl)⟩

theorem coeff_mul (L : ℕ) (root : Fin g.n) (F : LabelledTest g a)
    (t : Shapes g → ℝ≥0∞) (A : Shapes g) (B : Marks g) :
    coeff L root (fun η C ℓ v => F η C ℓ v * t C) A B = coeff L root F A B * t A := by
  unfold coeff
  split_ifs
  · simp only [labelledWeight, ← mul_assoc, ENNReal.tsum_mul_right, div_eq_mul_inv]
    ac_rfl
  · exact (zero_mul _).symm

def keep (g : ContactGraph) (A : Shapes g) : Finset (Fin g.n) :=
  Finset.univ.filter fun i => g.odd i = false ∨ ∀ j, j < i → ¬ (g.odd j = true ∧ A j = A i)

def sub (g : ContactGraph) (A : Shapes g) : ContactGraph where
  n := (keep g A).card
  m := 0
  ends := fun k => Fin.elim0 k
  odd := fun k => g.odd (((keep g A).equivFin.symm k) : Fin g.n)
  cyclic := false

def emb (g : ContactGraph) (A : Shapes g) (k : Fin (sub g A).n) : Fin g.n :=
  (((keep g A).equivFin.symm k) : Fin g.n)

theorem emb_mem (g : ContactGraph) (A : Shapes g) (k : Fin (sub g A).n) : emb g A k ∈ keep g A :=
  ((keep g A).equivFin.symm k).2

theorem emb_inj (g : ContactGraph) (A : Shapes g) : Function.Injective (emb g A) :=
  Subtype.val_injective.comp (keep g A).equivFin.symm.injective

theorem emb_surj (g : ContactGraph) (A : Shapes g) {i : Fin g.n} (h : i ∈ keep g A) :
    ∃ k, emb g A k = i :=
  ⟨(keep g A).equivFin ⟨i, h⟩, by simp [emb]⟩

theorem odd_sub (g : ContactGraph) (A : Shapes g) (k : Fin (sub g A).n) :
    (sub g A).odd k = g.odd (emb g A k) := by
  simp [sub, emb]

theorem even_mem_keep (g : ContactGraph) (A : Shapes g) {i : Fin g.n} (h : g.odd i = false) :
    i ∈ keep g A := by
  simp [keep, h]

theorem exists_rep (g : ContactGraph) (A : Shapes g) {i : Fin g.n} (hi : g.odd i = true) :
    ∃ j ∈ keep g A, g.odd j = true ∧ A j = A i := by
  obtain ⟨j, ⟨hj, hjA⟩, hmin⟩ := wellFounded_lt.has_min {j : Fin g.n | g.odd j = true ∧ A j = A i}
    ⟨i, hi, rfl⟩
  refine ⟨j, ?_, hj, hjA⟩
  simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and]
  right
  intro j' hj' ⟨h1, h2⟩
  exact hmin j' ⟨h1, h2.trans hjA⟩ hj'

theorem evenUnion_sub (g : ContactGraph) (A : Shapes g) :
    (sub g A).evenUnion (fun k => A (emb g A k)) = g.evenUnion A := by
  ext x
  simp only [ContactGraph.evenUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, odd_sub]
  constructor
  · rintro ⟨k, hk, hx⟩
    exact ⟨_, hk, hx⟩
  · rintro ⟨i, hi, hx⟩
    obtain ⟨k, rfl⟩ := emb_surj g A (even_mem_keep g A hi)
    exact ⟨k, hi, hx⟩

theorem oddUnion_sub (g : ContactGraph) (A : Shapes g) :
    (sub g A).oddUnion (fun k => A (emb g A k)) = g.oddUnion A := by
  ext x
  simp only [ContactGraph.oddUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, odd_sub]
  constructor
  · rintro ⟨k, hk, hx⟩
    exact ⟨_, hk, hx⟩
  · rintro ⟨i, hi, hx⟩
    obtain ⟨j, hjk, hjo, hjA⟩ := exists_rep g A hi
    obtain ⟨k, rfl⟩ := emb_surj g A hjk
    exact ⟨k, hjo, hjA ▸ hx⟩

theorem sum_emb {M : Type*} [AddCommMonoid M] (g : ContactGraph) (A : Shapes g)
    (P : Fin g.n → Prop) [DecidablePred P] (hP : ∀ i, P i → i ∈ keep g A) (F : Fin g.n → M) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (sub g A).n => P (emb g A k)), F (emb g A k) =
      ∑ i ∈ Finset.univ.filter P, F i := by
  refine Finset.sum_nbij (emb g A) ?_ ((emb_inj g A).injOn) ?_ (fun _ _ => rfl)
  · intro k hk
    simpa using hk
  · intro i hi
    have hi' : P i := by simpa using hi
    obtain ⟨k, hk⟩ := emb_surj g A (hP i hi')
    exact ⟨k, by simpa [hk] using hi', hk⟩

theorem prod_emb {M : Type*} [CommMonoid M] (g : ContactGraph) (A : Shapes g)
    (P : Fin g.n → Prop) [DecidablePred P] (hP : ∀ i, P i → i ∈ keep g A) (F : Fin g.n → M) :
    ∏ k ∈ Finset.univ.filter (fun k : Fin (sub g A).n => P (emb g A k)), F (emb g A k) =
      ∏ i ∈ Finset.univ.filter P, F i := by
  refine Finset.prod_nbij (emb g A) ?_ ((emb_inj g A).injOn) ?_ (fun _ _ => rfl)
  · intro k hk
    simpa using hk
  · intro i hi
    have hi' : P i := by simpa using hi
    obtain ⟨k, hk⟩ := emb_surj g A (hP i hi')
    exact ⟨k, by simpa [hk] using hi', hk⟩

theorem sharedBoundary_sub (L : ℕ) (g : ContactGraph) (A : Shapes g) :
    sharedBoundary L (sub g A) (fun k => A (emb g A k)) = sharedBoundary L g A := by
  unfold sharedBoundary
  rw [evenUnion_sub, oddUnion_sub]
  congr 2
  have := sum_emb g A (fun i => g.odd i = false) (fun i hi => even_mem_keep g A hi)
    (fun i => mergeRate L (A i) (g.oddUnion A))
  simpa only [odd_sub] using this

def Consistent (g : ContactGraph) (A : Shapes g) (B : Marks g) : Prop :=
  ∀ i j, g.odd i = true → g.odd j = true → A i = A j → B i = B j

theorem records_unique {A : Finset Site} {B B' : Finset Bond} {ω : Config}
    (h : records A B ω) (h' : records A B' ω) : B = B' :=
  Finset.ext fun e => (h e).trans (h' e).symm

theorem joint_empty (D : Set Site) (A : Shapes g) (B : Marks g) (h : ¬ Consistent g A B) :
    joint g D A B = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ω hω => h fun i j hi hj hij => ?_
  have h1 := (hω i (by simp [ContactGraph.parityClass, hi])).2.2
  have h2 := (hω j (by simp [ContactGraph.parityClass, hj])).2.2
  rw [hij] at h1
  exact records_unique h1 h2

theorem joint_sub (D : Set Site) (A : Shapes g) (B : Marks g) (h : Consistent g A B) :
    joint g D A B = joint (sub g A) D (fun k => A (emb g A k)) (fun k => B (emb g A k)) := by
  ext ω
  constructor
  · intro hω k hk
    exact hω (emb g A k) (by simpa [ContactGraph.parityClass, odd_sub] using hk)
  · intro hω i hi
    have hi' : g.odd i = true := by simpa [ContactGraph.parityClass] using hi
    obtain ⟨j, hjk, hjo, hjA⟩ := exists_rep g A hi'
    obtain ⟨k, rfl⟩ := emb_surj g A hjk
    have := hω k (by simpa [ContactGraph.parityClass, odd_sub] using hjo)
    have hB : B (emb g A k) = B i := h _ _ hjo hi' hjA
    simp only at this
    rw [hjA, hB] at this
    exact this

theorem keep_inj (g : ContactGraph) (A : Shapes g) {i j : Fin g.n} (hi : i ∈ keep g A)
    (hj : j ∈ keep g A) (hio : g.odd i = true) (hjo : g.odd j = true) (h : A i = A j) : i = j := by
  simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rcases hj with hj | hj
    · rw [hjo] at hj; exact absurd hj (by decide)
    · exact (hj i hlt ⟨hio, h⟩).elim
  · rfl
  · rcases hi with hi | hi
    · rw [hio] at hi; exact absurd hi (by decide)
    · exact (hi j hgt ⟨hjo, h.symm⟩).elim

theorem hmass (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (A : Shapes g) (B : Marks g) :
    lawMeasure g L β (atom g Set.univ (Set.univ \ (g.evenUnion A : Set Site)) A B) =
      lawMeasure g L β (atom g (Set.univ \ (g.oddUnion A : Set Site)) Set.univ A B) *
        ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A)) := by
  unfold lawMeasure
  rw [mass, mass]
  by_cases hc : Consistent g A B
  swap
  · rw [joint_empty _ _ _ hc, joint_empty _ _ _ hc]
    simp
  obtain ⟨V, hV, hex⟩ := exhaust
  have h := extract (parity_exchange_lattice_exhaustion L β hβ (sub g A)
    (fun k => pick (A (emb g A k))) V hV hex).2.1 (fun k => (A (emb g A k), B (emb g A k)))
  have hinj : Set.InjOn (fun k => A (emb g A k)) (((sub g A).parityClass true : Finset _) : Set _) := by
    intro k hk k' hk' hkk
    simp only [Finset.mem_coe, ContactGraph.parityClass, Finset.mem_filter, Finset.mem_univ,
      true_and, odd_sub] at hk hk'
    exact emb_inj g A (keep_inj g A (emb_mem g A k) (emb_mem g A k') hk hk' hkk)
  beta_reduce at h
  simp only [hinj, true_and, evenUnion_sub, oddUnion_sub, sharedBoundary_sub] at h
  have hp1 : ∏ i ∈ g.parityClass false, percolationMeasure L β (cell Set.univ (A i) (B i)) =
      ∏ k ∈ (sub g A).parityClass false,
        percolationMeasure L β (cell Set.univ (A (emb g A k)) (B (emb g A k))) := by
    have := prod_emb g A (fun i => g.odd i = false) (fun i hi => even_mem_keep g A hi)
      (fun i => percolationMeasure L β (cell Set.univ (A i) (B i)))
    simpa only [ContactGraph.parityClass, odd_sub] using this.symm
  have hp2 : ∏ i ∈ g.parityClass false, percolationMeasure L β
        (cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)) =
      ∏ k ∈ (sub g A).parityClass false, percolationMeasure L β
        (cell (Set.univ \ (g.oddUnion A : Set Site)) (A (emb g A k)) (B (emb g A k))) := by
    have := prod_emb g A (fun i => g.odd i = false) (fun i hi => even_mem_keep g A hi)
      (fun i => percolationMeasure L β (cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)))
    simpa only [ContactGraph.parityClass, odd_sub] using this.symm
  rw [joint_sub _ _ _ hc, joint_sub _ _ _ hc, hp1, hp2]
  exact (mul_comm _ _).trans h

theorem internal_intro {g : ContactGraph} {a : Fin g.n → ℕ} {F : LabelledTest g a}
    (h : ∀ η η' A ℓ v, (∀ i e, (∀ x ∈ e.1, x ∈ A i) → η i e = η' i e) →
      F η A ℓ v = F η' A ℓ v) : Internal F := h

theorem any_pattern_core (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph)
    (root : Fin g.n) (a : Fin g.n → ℕ) (F : LabelledTest g a)
    (hF : ∀ η η' A ℓ v, (∀ i e, (∀ x ∈ e.1, x ∈ A i) → η i e = η' i e) →
      F η A ℓ v = F η' A ℓ v) :
    let tilted : LabelledTest g a := fun η A ℓ v => F η A ℓ v *
      ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))
    exposureSum L β g root
        (fun ω A => (∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
          (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenUnion A) (ω none)))
        (fun ω A i => if g.odd i then closeAt (g.evenUnion A) (ω none) else ω (some i)) a F =
      exposureSum L β g root
        (fun ω A => (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
          ∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i)))
        (fun ω A i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))) a tilted := by
  intro tilted
  let t := fun A : Shapes g => ENNReal.ofReal
    (Real.exp (-(β : ℝ) * sharedBoundary L g A))
  let E := fun A : Shapes g => Set.univ \ (g.oddUnion A : Set Site)
  let O := fun A : Shapes g => Set.univ \ (g.evenUnion A : Set Site)
  have ht : Internal tilted := internal_intro fun η η' A ℓ v he =>
    congrArg (· * t A) (hF η η' A ℓ v he)
  rw [expand L β root F (internal_intro hF) (fun _ => Set.univ) O,
      expand L β root tilted ht E (fun _ => Set.univ)]
  · apply tsum_congr
    intro A
    apply tsum_congr
    intro B
    rw [hmass L β hβ g A B, show coeff L root tilted A B = _ from coeff_mul L root F t A B]
    ac_rfl
  · intro ω A
    simp only [valid, E, hit_all, hit_off, and_comm]
  · intro ω A
    funext i
    simp only [effective, E, cut_all, cut_off]
  · intro ω A
    simp only [valid, O, hit_all, hit_off]
  · intro ω A
    funext i
    simp only [effective, O, cut_all, cut_off]

end
end Auxiliary2424

end Z6
