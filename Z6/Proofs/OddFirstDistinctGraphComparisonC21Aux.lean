module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.IncreasingDistinctClusterComparisonAlt
import Z6.Evolution.AttachmentNormalizationAux
import Z6.External.ProductBernoulli

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

public section

namespace Z6
namespace Auxiliary2412

/-- Sites. -/
abbrev Site := Fin 6 → ℤ
/-- Configurations. -/
abbrev Config := Bond → Bool

/-- A sum over tuples of a product is the product of the sums. -/
theorem tsum_pi_prod {α : Type*} : ∀ (n : ℕ) (h : Fin n → α → ℝ≥0∞),
    ∑' t : Fin n → α, ∏ i, h i (t i) = ∏ i, ∑' x, h i x
  | 0, h => by
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → α) (fun t ht => (ht (funext fun i => i.elim0)).elim)]
    simp
  | n + 1, h => by
    rw [← (Fin.consEquiv fun _ => α).tsum_eq, Fin.prod_univ_succ, tsum_prod']
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← tsum_pi_prod n (fun i => h i.succ)]
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- Grouping a sum along a map. -/
theorem tsum_group {τ σ : Type*} (op : τ → σ) (Φ : τ → ℝ≥0∞) :
    ∑' t, Φ t = ∑' s, ∑' t, if op t = s then Φ t else 0 := by
  rw [tsum_comm]
  refine tsum_congr fun t => ?_
  rw [tsum_eq_single (op t) (fun s hs => ite_eq_right (Ne.symm hs)), ite_eq_left rfl]

/-- Independence of an event determined by the bonds touching `U` and the configuration off `U`. -/
theorem indep_inter (L : ℕ) (β : ℝ≥0) (U : Finset Site) {J F : Set Config}
    (hJ : MeasurableSet J) (hF : MeasurableSet F)
    (hdet : ∀ ω ω' : Config, (∀ e : Bond, (∃ a ∈ U, a ∈ e.1) → ω e = ω' e) → (ω ∈ J ↔ ω' ∈ J)) :
    percolationMeasure L β (J ∩ closeAt U ⁻¹' F) =
      percolationMeasure L β J * percolationMeasure L β (closeAt U ⁻¹' F) := by
  have hC : MeasurableSet (closeAt U ⁻¹' F) := hF.preimage (measurable_closeAt U)
  rw [percolationMeasure_eq_bernoulliPi, bernoulliPi_apply, bernoulliPi_apply, bernoulliPi_apply,
    Set.image_inter (openSetEquiv Bond).injective]
  have hmem : ∀ (K : Set Config) (s : Set Bond), s ∈ openSetEquiv Bond '' K ↔
      (openSetEquiv Bond).symm s ∈ K := by
    intro K s
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨_, h, by simp⟩
  have hval : ∀ (s : Set Bond) (b : Bond), (openSetEquiv Bond).symm s b = true ↔ b ∈ s := by
    intro s b
    rw [← mem_openSetEquiv, MeasurableEquiv.apply_symm_apply]
  refine PercLib.Probability.prodBernoulli_inter_of_determined_inter _
    {b | ∃ a ∈ U, a ∈ b.1} {b | ∃ a ∈ U, a ∈ b.1}ᶜ disjoint_compl_right
    ((openSetEquiv Bond).measurableSet_image.2 hJ)
    ((openSetEquiv Bond).measurableSet_image.2 hC) ?_ ?_
  · intro s
    rw [hmem, hmem]
    apply hdet
    intro b hb
    apply Bool.eq_iff_iff.2
    rw [hval, hval]
    simp [hb]
  · intro s
    rw [hmem, hmem]
    simp only [Set.mem_preimage]
    have : closeAt U ((openSetEquiv Bond).symm s) =
        closeAt U ((openSetEquiv Bond).symm (s ∩ {b | ∃ a ∈ U, a ∈ b.1}ᶜ)) := by
      funext b
      unfold closeAt
      split_ifs with hb
      · rfl
      · apply Bool.eq_iff_iff.2
        rw [hval, hval]
        simp [hb]
    rw [this]

/-- The function form of `indep_inter`. -/
theorem indep_lintegral (L : ℕ) (β : ℝ≥0) (U : Finset Site) {J : Set Config}
    (hJ : MeasurableSet J)
    (hdet : ∀ ω ω' : Config, (∀ e : Bond, (∃ a ∈ U, a ∈ e.1) → ω e = ω' e) → (ω ∈ J ↔ ω' ∈ J))
    {Y : Config → ℝ≥0∞} (hY : Measurable Y) :
    ∫⁻ ω, J.indicator 1 ω * Y (closeAt U ω) ∂percolationMeasure L β =
      percolationMeasure L β J * ∫⁻ ω, Y (closeAt U ω) ∂percolationMeasure L β := by
  have hm := measurable_closeAt U
  have key : ((percolationMeasure L β).restrict J).map (closeAt U) =
      percolationMeasure L β J • (percolationMeasure L β).map (closeAt U) := by
    ext F hF
    rw [Measure.map_apply hm hF, Measure.restrict_apply (hF.preimage hm), smul_apply,
      Measure.map_apply hm hF, smul_eq_mul, Set.inter_comm, indep_inter L β U hJ hF hdet]
  calc ∫⁻ ω, J.indicator 1 ω * Y (closeAt U ω) ∂percolationMeasure L β
      = ∫⁻ ω in J, Y (closeAt U ω) ∂percolationMeasure L β := by
        rw [← lintegral_indicator hJ]
        congr 1
        funext ω
        by_cases h : ω ∈ J <;> simp [h]
    _ = ∫⁻ y, Y y ∂((percolationMeasure L β).restrict J).map (closeAt U) :=
        (lintegral_map hY hm).symm
    _ = _ := by rw [key, lintegral_smul_measure, lintegral_map hY hm, smul_eq_mul]

theorem closeAt_le (U : Finset Site) (ω : Config) : closeAt U ω ≤ ω := by
  intro e
  unfold closeAt
  split_ifs
  · exact Bool.false_le _
  · exact le_rfl

/-- Closing the bonds at a union of clusters does not change the other clusters. -/
theorem cluster_closeAt_eq {U : Finset Site} {ω : Config} (hU : ∀ y ∈ U, cluster ω y ⊆ U)
    {x : Site} (hx : x ∉ U) : cluster (closeAt U ω) x = cluster ω x := by
  refine (cluster_mono (closeAt_le U ω) x).antisymm ?_
  have hout : ∀ z ∈ cluster ω x, z ∉ U := by
    intro z hz hzU
    apply hx
    apply hU z hzU
    rw [cluster_eq_of_mem hz]
    exact mem_cluster_self ω x
  intro y hy
  unfold cluster at hy ⊢
  simp only [Set.mem_ofPred_eq] at hy ⊢
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hxb hbc ih =>
    obtain ⟨hne, hω⟩ := hbc
    have hb : b ∈ cluster ω x := hxb
    have hc : c ∈ cluster ω x := Relation.ReflTransGen.tail hxb ⟨hne, hω⟩
    refine Relation.ReflTransGen.tail ih ⟨hne, ?_⟩
    unfold closeAt
    rw [ite_eq_right]
    · exact hω
    · rintro ⟨a, ha, hae⟩
      rcases Sym2.mem_iff.1 hae with rfl | rfl
      · exact hout _ hb ha
      · exact hout _ hc ha

/-- A cluster equation is determined by the bonds touching the cluster. -/
theorem cluster_eq_agree {ω ω' : Config} {x : Site} {A : Set Site}
    (h : cluster ω x = A) (hag : ∀ e : Bond, (∃ a ∈ A, a ∈ e.1) → ω e = ω' e) :
    cluster ω' x = A := by
  apply Set.Subset.antisymm
  · intro y hy
    unfold cluster at hy
    simp only [Set.mem_ofPred_eq] at hy
    induction hy with
    | refl => rw [← h]; exact mem_cluster_self ω x
    | @tail b c _ hbc ih =>
      obtain ⟨hne, hω⟩ := hbc
      have hω' : ω ⟨s(b, c), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
        rw [hag _ ⟨b, ih, Sym2.mem_mk_left b c⟩]
        exact hω
      have hb : b ∈ cluster ω x := h ▸ ih
      rw [← h]
      exact Relation.ReflTransGen.tail hb ⟨hne, hω'⟩
  · intro y hy
    rw [← h] at hy
    unfold cluster at hy ⊢
    simp only [Set.mem_ofPred_eq] at hy ⊢
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hxb hbc ih =>
      obtain ⟨hne, hω⟩ := hbc
      have hb : b ∈ A := h ▸ hxb
      refine Relation.ReflTransGen.tail ih ⟨hne, ?_⟩
      rw [← hag _ ⟨b, hb, Sym2.mem_mk_left b c⟩]
      exact hω

/-- Clusters of a cut configuration stay in the domain. -/
theorem cluster_cut_subset {D : Set Site} {ω : Config} {y : Site} (hy : y ∈ D) :
    cluster (Auxiliary164.Ex.cut D ω) y ⊆ D := by
  intro z hz
  unfold cluster at hz
  simp only [Set.mem_ofPred_eq] at hz
  induction hz with
  | refl => exact hy
  | @tail b c _ hbc _ =>
    obtain ⟨hne, hω⟩ := hbc
    unfold Auxiliary164.Ex.cut at hω
    split_ifs at hω with h
    · exact h c (Sym2.mem_mk_right b c)

theorem records_congr {A : Finset Site} {B : Finset Bond} {ω ω' : Config}
    (h : ∀ e : Bond, (∀ x ∈ e.1, x ∈ A) → ω e = ω' e) :
    Auxiliary164.Ex.records A B ω ↔ Auxiliary164.Ex.records A B ω' := by
  unfold Auxiliary164.Ex.records
  exact forall_congr' fun e => iff_congr Iff.rfl (and_congr_right fun he => by rw [h e he])

theorem exists_mem_bond (e : Bond) : ∃ a, a ∈ e.1 := ⟨_, Sym2.out_fst_mem e.1⟩

theorem mem_cell_univ (A : Finset Site) (B : Finset Bond) (ω : Config) :
    ω ∈ Auxiliary164.Ex.cell Set.univ A B ↔
      cluster ω (Auxiliary164.Ex.pick A) = (A : Set Site) ∧ Auxiliary164.Ex.records A B ω := by
  simp [Auxiliary164.Ex.cell, Auxiliary164.Ex.cut_all]

/-- Membership in a full-space cell is determined by the bonds touching the cell. -/
theorem cell_univ_det {A : Finset Site} {B : Finset Bond} {ω ω' : Config}
    (hag : ∀ e : Bond, (∃ a ∈ A, a ∈ e.1) → ω e = ω' e) :
    ω ∈ Auxiliary164.Ex.cell Set.univ A B ↔ ω' ∈ Auxiliary164.Ex.cell Set.univ A B := by
  have hrec : Auxiliary164.Ex.records A B ω ↔ Auxiliary164.Ex.records A B ω' := records_congr fun e he => by
    obtain ⟨a, ha⟩ := exists_mem_bond e
    exact hag e ⟨a, he a ha, ha⟩
  rw [mem_cell_univ, mem_cell_univ, hrec]
  constructor
  · rintro ⟨h, hr⟩
    exact ⟨cluster_eq_agree h (by simpa using hag), hr⟩
  · rintro ⟨h, hr⟩
    exact ⟨cluster_eq_agree h (by simpa using fun e he => (hag e he).symm), hr⟩

theorem mem_parity {g : ContactGraph} (i : Fin g.n) (p : Bool) :
    i ∈ g.parityClass p ↔ g.odd i = p := by
  simp [ContactGraph.parityClass]

theorem mem_oddUnion {g : ContactGraph} {A : Fin g.n → Finset Site} {y : Site} :
    y ∈ g.oddUnion A ↔ ∃ j, g.odd j = true ∧ y ∈ A j := by
  simp [ContactGraph.oddUnion]

/-- A cell off a union of clusters is a full-space cell avoiding the union. -/
theorem cell_off_iff {U : Finset Site} {ω : Config} (hU : ∀ y ∈ U, cluster ω y ⊆ U)
    (A : Finset Site) (B : Finset Bond) :
    ω ∈ Auxiliary164.Ex.cell (Set.univ \ (U : Set Site)) A B ↔
      ω ∈ Auxiliary164.Ex.cell Set.univ A B ∧ Disjoint A U := by
  have hrec : ∀ _ : Disjoint A U,
      Auxiliary164.Ex.records A B (closeAt U ω) ↔ Auxiliary164.Ex.records A B ω := fun hd =>
    records_congr fun e he => by
      unfold closeAt
      split_ifs with h
      · obtain ⟨a, haU, hae⟩ := h
        exact absurd haU (Finset.disjoint_left.1 hd (he a hae))
      · rfl
  rw [mem_cell_univ]
  unfold Auxiliary164.Ex.cell
  simp only [Set.mem_ofPred_eq, Auxiliary164.Ex.cut_off, Set.mem_sdiff, Set.mem_univ, true_and,
    Finset.mem_coe]
  constructor
  · rintro ⟨hp, hcl, hr⟩
    have hcl' : cluster ω (Auxiliary164.Ex.pick A) = A := by
      rw [← cluster_closeAt_eq hU hp]
      exact hcl
    have hd : Disjoint A U := by
      rw [Finset.disjoint_left]
      intro x hx hxU
      have hx' : x ∈ cluster ω (Auxiliary164.Ex.pick A) := by
        rw [hcl']
        exact hx
      apply hp
      apply hU x hxU
      rw [cluster_eq_of_mem hx']
      exact mem_cluster_self ω _
    exact ⟨⟨hcl', (hrec hd).1 hr⟩, hd⟩
  · rintro ⟨⟨hcl, hr⟩, hd⟩
    have hpA : Auxiliary164.Ex.pick A ∈ A := by
      have := mem_cluster_self ω (Auxiliary164.Ex.pick A)
      rw [hcl] at this
      exact this
    have hp : Auxiliary164.Ex.pick A ∉ U := Finset.disjoint_left.1 hd hpA
    exact ⟨hp, by rw [cluster_closeAt_eq hU hp]; exact hcl, (hrec hd).2 hr⟩

theorem joint_closed {g : ContactGraph} {A : Auxiliary164.Ex.Shapes g} {B : Auxiliary164.Ex.Marks g}
    {ω : Config} (h : ω ∈ Auxiliary164.Ex.joint g Set.univ A B) :
    ∀ y ∈ g.oddUnion A, cluster ω y ⊆ g.oddUnion A := by
  intro y hy
  obtain ⟨j, hj, hyj⟩ := mem_oddUnion.1 hy
  have hc := ((mem_cell_univ _ _ _).1 (h.2 j ((mem_parity j true).2 hj))).1
  have hy' : y ∈ cluster ω (Auxiliary164.Ex.pick (A j)) := by
    rw [hc]
    exact hyj
  rw [cluster_eq_of_mem hy', hc]
  intro z hz
  exact mem_oddUnion.2 ⟨j, hj, hz⟩

theorem joint_det {g : ContactGraph} (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g)
    (ω ω' : Config) (hag : ∀ e : Bond, (∃ a ∈ g.oddUnion A, a ∈ e.1) → ω e = ω' e) :
    ω ∈ Auxiliary164.Ex.joint g Set.univ A B ↔ ω' ∈ Auxiliary164.Ex.joint g Set.univ A B := by
  unfold Auxiliary164.Ex.joint
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
    cell_univ_det fun e ⟨a, ha, hae⟩ => hag e ⟨a, ?_, hae⟩
  exact mem_oddUnion.2 ⟨i, (mem_parity i true).1 hi, ha⟩

theorem meas_joint (g : ContactGraph) (D : Set Site) (A : Auxiliary164.Ex.Shapes g)
    (B : Auxiliary164.Ex.Marks g) : MeasurableSet (Auxiliary164.Ex.joint g D A B) := by
  simp only [Auxiliary164.Ex.joint, Set.ofPred_and]
  refine MeasurableSet.inter (MeasurableSet.const _) ?_
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => Auxiliary164.Ex.meas_cell _ _ _

theorem joint_congr {g : ContactGraph} (D : Set Site) {A A' : Auxiliary164.Ex.Shapes g}
    {B B' : Auxiliary164.Ex.Marks g} (h : ∀ i, g.odd i = true → A i = A' i ∧ B i = B' i) :
    Auxiliary164.Ex.joint g D A B = Auxiliary164.Ex.joint g D A' B' := by
  ext ω
  unfold Auxiliary164.Ex.joint
  simp only [Set.mem_ofPred_eq]
  have hinj : Set.InjOn A ↑(g.parityClass true) ↔ Set.InjOn A' ↑(g.parityClass true) := by
    rw [Auxiliary164.Ex.inj, Auxiliary164.Ex.inj]
    refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hi =>
      forall_congr' fun hj => ?_
    rw [(h i hi).1, (h j hj).1]
  rw [hinj]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  have := h i ((mem_parity i true).1 hi)
  rw [this.1, this.2]

theorem oddUnion_congr {g : ContactGraph} {A A' : Fin g.n → Finset Site}
    (h : ∀ i, g.odd i = true → A i = A' i) : g.oddUnion A = g.oddUnion A' :=
  Finset.biUnion_congr rfl fun i hi => h i (by simpa using hi)

theorem lawMeasure_atom (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (E O : Set Site)
    (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g) :
    Auxiliary164.Ex.lawMeasure g L β (Auxiliary164.Ex.atom g E O A B) =
      percolationMeasure L β (Auxiliary164.Ex.joint g O A B) *
        ∏ i, (if g.odd i = false then percolationMeasure L β (Auxiliary164.Ex.cell E (A i) (B i))
          else 1) := by
  rw [Auxiliary164.Ex.lawMeasure, Auxiliary164.Ex.atom, Measure.pi_pi, Fintype.prod_option]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Auxiliary164.Ex.sides]
  split_ifs <;> simp

theorem mem_one_set {g : ContactGraph} (P : Auxiliary164.Ex.Shapes g → Prop)
    (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g) (ω : Config) :
    ω ∈ {ω : Config | P A ∧ ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)} ↔
      (P A ∧ ∀ i, (A i : Set Site) ∈ clusters ω) ∧ ∀ i, Auxiliary164.Ex.records (A i) (B i) ω := by
  simp only [Set.mem_ofPred_eq, Auxiliary164.Ex.mem_cell, Auxiliary164.Ex.cut_all, Auxiliary164.Ex.hit_all]
  constructor
  · rintro ⟨hP, h⟩
    exact ⟨⟨hP, fun i => (h i).1⟩, fun i => (h i).2⟩
  · rintro ⟨⟨hP, h1⟩, h2⟩
    exact ⟨hP, fun i => ⟨h1 i, h2 i⟩⟩

theorem meas_one_set {g : ContactGraph} (P : Auxiliary164.Ex.Shapes g → Prop)
    (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g) :
    MeasurableSet {ω : Config | P A ∧ ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)} := by
  by_cases hP : P A
  · have : {ω : Config | P A ∧ ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)} =
        ⋂ i, Auxiliary164.Ex.cell Set.univ (A i) (B i) := by
      ext ω
      simp [hP]
    rw [this]
    exact MeasurableSet.iInter fun i => Auxiliary164.Ex.meas_cell _ _ _
  · have : {ω : Config | P A ∧ ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)} = ∅ := by
      ext ω
      simp [hP]
    rw [this]
    exact MeasurableSet.empty

/-- Expansion of a one-configuration exposure sum over cells. -/
theorem one_expand (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n)
    (a : Fin g.n → ℕ) (H : LabelledTest g a) (hH : Auxiliary164.Ex.Internal H)
    (P : Auxiliary164.Ex.Shapes g → Prop) :
    exposureSum L β g root (fun ω A => P A ∧ ∀ i, (A i : Set Site) ∈ clusters (ω none))
      (fun ω _ _ => ω none) a H =
    ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g, Auxiliary164.Ex.coeff L root H A B *
      percolationMeasure L β {ω | P A ∧ ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)} := by
  let T : Auxiliary164.Ex.Shapes g → Auxiliary164.Ex.Marks g → Set Config :=
    fun A B => {ω | P A ∧ ∀ i, ω ∈ Auxiliary164.Ex.cell Set.univ (A i) (B i)}
  have hT : ∀ A B, MeasurableSet (T A B) := fun A B => meas_one_set P A B
  let f := fun (A : Auxiliary164.Ex.Shapes g) (B : Auxiliary164.Ex.Marks g) =>
    (Function.eval none ⁻¹' T A B : Set (Auxiliary164.Ex.Sample g)).indicator
      (fun _ => Auxiliary164.Ex.coeff L root H A B)
  have hm (A B) : Measurable (f A B) :=
    measurable_const.indicator ((hT A B).preimage (measurable_pi_apply none))
  have hsplit : ∀ (ω : Auxiliary164.Ex.Sample g) (A : Auxiliary164.Ex.Shapes g),
      (if (P A ∧ ∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ (0 : Site) ∈ A root then
        labelledWeight L g a H (fun _ => ω none) A / ((A root).card : ℝ≥0∞) else 0) =
      ∑' B, f A B ω := by
    intro ω A
    choose B hB using fun i => Auxiliary164.Ex.exists_records (A i) (ω none)
    rw [tsum_eq_single B]
    · simp only [f, Set.indicator_apply, Set.mem_preimage, Function.eval, T]
      simp only [mem_one_set, hB, implies_true, and_true]
      rw [Auxiliary164.Ex.weight_eq L H hH _ A B hB]
      simp [Auxiliary164.Ex.coeff, ite_and]
    · intro C hC
      apply Set.indicator_of_notMem
      intro h
      apply hC
      funext i
      exact Finset.ext fun e => (((mem_one_set P A C _).1 h).2 i e).trans (hB i e).symm
  calc _ = ∫⁻ ω, ∑' A, ∑' B, f A B ω ∂Measure.pi fun _ : Option (Fin g.n) =>
        percolationMeasure L β := by
        unfold exposureSum
        exact lintegral_congr fun ω => tsum_congr fun A => by convert hsplit ω A
    _ = _ := by
        rw [lintegral_tsum fun A => (Measurable.tsum (hm A)).aemeasurable]
        refine tsum_congr fun A => ?_
        rw [lintegral_tsum fun B => (hm A B).aemeasurable]
        refine tsum_congr fun B => ?_
        rw [lintegral_indicator_const ((hT A B).preimage (measurable_pi_apply none))]
        congr 1
        exact (measurePreserving_eval (fun _ => percolationMeasure L β) none).measure_preimage
          (hT A B).nullMeasurableSet

theorem cut_le (D : Set Site) (ω : Config) : Auxiliary164.Ex.cut D ω ≤ ω := by
  intro e
  unfold Auxiliary164.Ex.cut
  split_ifs
  · exact le_rfl
  · exact Bool.false_le _

theorem harris_core (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) {n : ℕ}
    (odd : Fin n → Bool) (U : Finset Site) (c : Fin n → ℝ≥0∞)
    (ψ : Fin n → Finset Site × Finset Bond → ℝ≥0∞) (r : Fin n → Site)
    (hmono : ∀ i, odd i = false → ∀ x y : Finset Site × Finset Bond, x.1 ⊆ y.1 → x.2 ⊆ y.2 →
      ψ i x ≤ ψ i y)
    (hpin : ∀ i, odd i = false → ∀ x, ψ i x ≠ 0 → r i ∈ x.1) :
    ∏ i, ∫⁻ ω, (if odd i then c i else ∑' x, ψ i x *
        (Auxiliary164.Ex.cell (Set.univ \ (U : Set Site)) x.1 x.2).indicator 1 ω) ∂percolationMeasure L β ≤
      ∫⁻ ω, ∏ i, (if odd i then c i else ∑' x, ψ i x *
        (Auxiliary164.Ex.cell (Set.univ \ (U : Set Site)) x.1 x.2).indicator 1 ω) ∂percolationMeasure L β := by
  set D : Set Site := Set.univ \ (U : Set Site) with hD
  set Y : Fin n → Config → ℝ≥0∞ := fun i ω => if odd i then c i else
    ∑' x, ψ i x * (Auxiliary164.Ex.cell D x.1 x.2).indicator 1 ω with hY
  have hcellD : ∀ ω (x : Finset Site × Finset Bond), ω ∈ Auxiliary164.Ex.cell D x.1 x.2 →
      (x.1 : Set Site) ⊆ D := by
    intro ω x h
    obtain ⟨hp, hcl, -⟩ := h
    exact hcl ▸ cluster_cut_subset hp
  by_cases hr : ∀ i, odd i = false → r i ∈ D
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 hr
    obtain ⟨hi, hri⟩ := not_imp.1 hi
    have hz : ∀ ω, Y i ω = 0 := by
      intro ω
      simp only [Y, hi, Bool.false_eq_true, ↓reduceIte]
      refine tsum_eq_zero_iff.2 fun x => ?_
      by_cases hψ : ψ i x = 0
      · simp [hψ]
      · rw [Set.indicator_of_notMem, mul_zero]
        intro hx
        exact hri (hcellD ω x hx (hpin i hi x hψ))
    calc ∏ i, ∫⁻ ω, Y i ω ∂percolationMeasure L β = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz])
      _ ≤ _ := zero_le
  obtain ⟨d0, hd0⟩ := Infinite.exists_notMem_finset U
  let r' : Fin n → Site := fun i => if odd i then d0 else r i
  have hr' : ∀ i, r' i ∈ D := by
    intro i
    simp only [r']
    split_ifs with h
    · exact ⟨Set.mem_univ _, hd0⟩
    · exact hr i (by simpa using h)
  let f : Fin n → Set Site × Set Bond → ℝ≥0∞ := fun i p =>
    if odd i then c i else ⨆ x : Finset Site × Finset Bond,
      if (x.1 : Set Site) ⊆ p.1 ∧ (x.2 : Set Bond) ⊆ p.2 then ψ i x else 0
  have hfm : ∀ i, Monotone (f i) := by
    intro i p q hpq
    simp only [f]
    split_ifs
    · exact le_rfl
    · refine iSup_mono fun x => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.1.trans hpq.1, h1.2.trans hpq.2⟩ h2
      · exact zero_le
      · exact le_rfl
  have hfmeas : ∀ i, Measurable (f i) := by
    intro i
    simp only [f]
    split_ifs
    · exact measurable_const
    · refine Measurable.iSup fun x => Measurable.ite ?_ measurable_const measurable_const
      have h1 : MeasurableSet {p : Set Site × Set Bond | (x.1 : Set Site) ⊆ p.1} := by
        have : {p : Set Site × Set Bond | (x.1 : Set Site) ⊆ p.1} = ⋂ y ∈ x.1, {p | y ∈ p.1} := by
          ext p
          simp [Set.subset_def]
        rw [this]
        exact Finset.measurableSet_biInter _ fun y _ =>
          measurableSet_setOfPred.2 ((measurable_set_mem y).comp measurable_fst)
      have h2 : MeasurableSet {p : Set Site × Set Bond | (x.2 : Set Bond) ⊆ p.2} := by
        have : {p : Set Site × Set Bond | (x.2 : Set Bond) ⊆ p.2} = ⋂ e ∈ x.2, {p | e ∈ p.2} := by
          ext p
          simp [Set.subset_def]
        rw [this]
        exact Finset.measurableSet_biInter _ fun e _ =>
          measurableSet_setOfPred.2 ((measurable_set_mem e).comp measurable_snd)
      exact h1.inter h2
  obtain ⟨-, H⟩ := increasing_distinct_cluster_comparison L β hβ D r' hr'
  have HH := H f hfm hfmeas
  have hae : ∀ᵐ ω ∂percolationMeasure L β, ∀ i, Y i ω =
      f i (cluster (Auxiliary164.Ex.cut D ω) (r' i), {e | Auxiliary164.Ex.cut D ω e = true ∧
        ∀ x ∈ e.1, x ∈ cluster (Auxiliary164.Ex.cut D ω) (r' i)}) := by
    filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
    intro i
    by_cases hi : odd i = true
    · simp [Y, f, hi]
    have hi' : odd i = false := by simpa using hi
    set σ := Auxiliary164.Ex.cut D ω
    have hfin : (cluster σ (r i)).Finite := (hω (r i)).subset (cluster_mono (cut_le D ω) (r i))
    set a := hfin.toFinset
    have ha : (a : Set Site) = cluster σ (r i) := hfin.coe_toFinset
    obtain ⟨b, hb⟩ := Auxiliary164.Ex.exists_records a σ
    have hra : r' i = r i := by simp [r', hi']
    have hpk : Auxiliary164.Ex.pick a ∈ cluster σ (r i) := Auxiliary164.Ex.rep ha.symm
    have hY1 : Y i ω = ψ i (a, b) := by
      simp only [Y, hi', Bool.false_eq_true, ↓reduceIte]
      rw [tsum_eq_single (a, b)]
      · rw [Set.indicator_of_mem, Pi.one_apply, mul_one]
        exact ⟨cluster_cut_subset (hr i hi') hpk, (cluster_eq_of_mem hpk).trans ha.symm, hb⟩
      · intro x hx
        by_cases hψ : ψ i x = 0
        · simp [hψ]
        rw [Set.indicator_of_notMem, mul_zero]
        intro hcell
        obtain ⟨-, hcl, hrec⟩ := hcell
        apply hx
        have hrx : r i ∈ cluster σ (Auxiliary164.Ex.pick x.1) := by
          rw [hcl]
          exact hpin i hi' x hψ
        have h1 : x.1 = a := by
          apply Finset.coe_injective
          rw [ha, cluster_eq_of_mem hrx, hcl]
        have h2 : x.2 = b := Finset.ext fun e => (hrec e).trans (by rw [h1]; exact (hb e).symm)
        exact Prod.ext h1 h2
    rw [hY1]
    simp only [f, hi', Bool.false_eq_true, ↓reduceIte, hra]
    apply le_antisymm
    · refine le_iSup_of_le (a, b) ?_
      rw [ite_eq_left]
      refine ⟨ha.le, fun e he => ?_⟩
      have := (hb e).1 he
      exact ⟨this.2, fun y hy => by rw [← ha]; exact this.1 y hy⟩
    · refine iSup_le fun x => ?_
      split_ifs with hx
      · apply hmono i hi' x (a, b)
        · intro y hy
          have := hx.1 hy
          rw [← ha] at this
          exact this
        · intro e he
          have := hx.2 he
          rw [hb e]
          exact ⟨fun y hy => by have := this.2 y hy; rw [← ha] at this; exact this, this.1⟩
      · exact zero_le
  calc ∏ i, ∫⁻ ω, Y i ω ∂percolationMeasure L β
      = ∏ i, ∫⁻ ω, f i (cluster (Auxiliary164.Ex.cut D ω) (r' i), {e | Auxiliary164.Ex.cut D ω e = true ∧
        ∀ x ∈ e.1, x ∈ cluster (Auxiliary164.Ex.cut D ω) (r' i)}) ∂percolationMeasure L β :=
        Finset.prod_congr rfl fun i _ => lintegral_congr_ae (hae.mono fun ω h => h i)
    _ ≤ ∫⁻ ω, ∏ i, f i (cluster (Auxiliary164.Ex.cut D ω) (r' i), {e | Auxiliary164.Ex.cut D ω e = true ∧
        ∀ x ∈ e.1, x ∈ cluster (Auxiliary164.Ex.cut D ω) (r' i)}) ∂percolationMeasure L β := HH
    _ = ∫⁻ ω, ∏ i, Y i ω ∂percolationMeasure L β :=
        lintegral_congr_ae (hae.mono fun ω h => Finset.prod_congr rfl fun i _ => (h i).symm)

theorem tsum_tuple {g : ContactGraph} (Φ : Auxiliary164.Ex.Shapes g → Auxiliary164.Ex.Marks g → ℝ≥0∞) :
    ∑' A, ∑' B, Φ A B =
      ∑' t : Fin g.n → Finset Site × Finset Bond, Φ (fun i => (t i).1) (fun i => (t i).2) := by
  calc ∑' A, ∑' B, Φ A B = ∑' p : Auxiliary164.Ex.Shapes g × Auxiliary164.Ex.Marks g, Φ p.1 p.2 :=
        (tsum_prod' (f := fun p => Φ p.1 p.2)).symm
    _ = _ := ((Equiv.arrowProdEquivProdArrow (Fin g.n) (fun _ => Finset Site)
        (fun _ => Finset Bond)).tsum_eq (fun p => Φ p.1 p.2)).symm

theorem closeAt_idem (U : Finset Site) (ω : Config) :
    closeAt U (closeAt U ω) = closeAt U ω := by
  funext e
  unfold closeAt
  split_ifs <;> rfl

theorem cell_closeAt (U : Finset Site) (A : Finset Site) (B : Finset Bond) (ω : Config) :
    closeAt U ω ∈ Auxiliary164.Ex.cell (Set.univ \ (U : Set Site)) A B ↔
      ω ∈ Auxiliary164.Ex.cell (Set.univ \ (U : Set Site)) A B := by
  unfold Auxiliary164.Ex.cell
  simp only [Set.mem_ofPred_eq, Auxiliary164.Ex.cut_off, closeAt_idem]

end Auxiliary2412
end Z6
