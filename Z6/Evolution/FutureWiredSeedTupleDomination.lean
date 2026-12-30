module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.External.BK
import Z6.Foundations.TwoPoint.Translation

/-!
# Tuple domination for two wired seeds

Paths in the two distinct terminal clusters supply disjoint finite witnesses for the single-seed
tuple events.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary58

private abbrev Site := Fin 6 → ℤ
private abbrev Coord := Bond ⊕ Bond
private abbrev Sample := (Bond → Bool) × (Bond → Bool)
private abbrev splitSample : (Coord → Bool) ≃ᵐ Sample :=
  MeasurableEquiv.sumPiEquivProdPi fun _ => Bool

private theorem map_join (p r : Bond → unitInterval) :
    ((bernoulliPi p).prod (bernoulliPi r)).map splitSample.symm =
      bernoulliPi (Sum.elim p r) := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  rw [MeasurableEquiv.map_apply]
  have hrect : splitSample.symm ⁻¹' Set.pi (s : Set Coord) t =
      Set.pi (s.toLeft : Set Bond) (fun e => t (.inl e)) ×ˢ
        Set.pi (s.toRight : Set Bond) (fun e => t (.inr e)) := by
    ext q
    constructor
    · intro h
      exact ⟨fun e he => h (.inl e) (Finset.mem_toLeft.mp he),
        fun e he => h (.inr e) (Finset.mem_toRight.mp he)⟩
    · rintro ⟨hl, hr⟩ (e | e) he
      · exact hl e (Finset.mem_toLeft.mpr he)
      · exact hr e (Finset.mem_toRight.mpr he)
  rw [hrect, Measure.prod_prod, bernoulliPi_eq, bernoulliPi_eq,
    Measure.infinitePi_pi _ (fun e _ => ht (.inl e)),
    Measure.infinitePi_pi _ (fun e _ => ht (.inr e)),
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  rfl

private noncomputable abbrev both (A B : Finset Site) (q : Sample) :=
  seedConfig A (seedConfig B q.1 q.2) q.2

private abbrev seeded (A : Finset Site) (ω : Bond → Bool) : Set Site :=
  ⋃ a ∈ A, cluster ω a

private noncomputable abbrev single (A : Finset Site) (q : Sample) :=
  seeded A (seedConfig A q.1 q.2)

private noncomputable abbrev merged (A B : Finset Site) (q : Sample) :=
  seeded A (both A B q)

private theorem both_comm {A B : Finset Site} (hd : Disjoint A B) (q : Sample) :
    both A B q = both B A q := by
  classical
  funext e
  by_cases ha : ∃ a ∈ A, a ∈ e.val <;> by_cases hb : ∃ b ∈ B, b ∈ e.val
  · obtain ⟨a, haA, hae⟩ := ha
    obtain ⟨b, hbB, hbe⟩ := hb
    have hA : ¬ ∀ z ∈ e.val, z ∈ A := fun h => Finset.disjoint_left.mp hd (h b hbe) hbB
    have hB : ¬ ∀ z ∈ e.val, z ∈ B := fun h => Finset.disjoint_left.mp hd haA (h a hae)
    simp [both, seedConfig, hA, hB, show ∃ a ∈ A, a ∈ e.val from ⟨a, haA, hae⟩,
      show ∃ b ∈ B, b ∈ e.val from ⟨b, hbB, hbe⟩]
  all_goals simp [both, seedConfig, ha, hb]

private theorem seeded_eq {A : Finset Site} {x : Site} (hx : x ∈ A)
    (ω ω' : Bond → Bool) : seeded A (seedConfig A ω ω') = cluster (seedConfig A ω ω') x := by
  classical
  ext z
  simp only [seeded, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨a, ha, hz⟩
    have hxa : a ∈ cluster (seedConfig A ω ω') x := by
      by_cases h : x = a
      · subst a
        exact mem_cluster_self _ _
      refine Relation.ReflTransGen.single ⟨h, ?_⟩
      simp only [seedConfig, ite_eq_left (show ∃ b ∈ A, b ∈ s(x, a) from
        ⟨x, hx, Sym2.mem_mk_left ..⟩), ite_eq_left (Sym2.forall_mem_pair.mpr ⟨hx, ha⟩)]
    exact cluster_eq_of_mem hxa ▸ hz
  · exact fun hz => ⟨x, hx, hz⟩

private theorem merged_disjoint {A B : Finset Site} (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) {q : Sample} (hne : merged A B q ≠ merged B A q) :
    Disjoint (merged A B q) (merged B A q) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have hA : merged A B q = cluster (both A B q) x := seeded_eq hx _ _
  have hB : merged B A q = cluster (both A B q) y := by
    rw [both_comm hd]
    exact seeded_eq hy _ _
  rw [hA, hB] at hne ⊢
  exact Set.disjoint_left.mpr fun z hz hz' =>
    hne ((cluster_eq_of_mem hz).symm.trans (cluster_eq_of_mem hz'))

private theorem mem_seeded {A : Finset Site} {a : Site} (ha : a ∈ A) (ω : Bond → Bool) :
    a ∈ seeded A ω := by
  simp only [seeded, mem_iUnion, exists_prop]
  exact ⟨a, ha, mem_cluster_self _ _⟩

private def underlying (k : Coord) : Bond := Sum.elim id id k

private def localTo (C : Set Site) (k : Coord) : Prop :=
  ∀ z ∈ (underlying k).val, z ∈ C

private theorem local_incompatible {C D : Set Site} (hd : Disjoint C D) (k : Coord) :
    localTo C k → localTo D k → False := by
  intro hc hd'
  obtain ⟨z, hz⟩ : ∃ z, z ∈ (underlying k).val := by
    generalize (underlying k).val = e
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left ..⟩
  exact Set.disjoint_left.mp hd (hc _ hz) (hd' _ hz)

private theorem edge_witness (A : Finset Site) (x : Coord → Bool) (e : Bond) (C : Set Site)
    (hl : ∀ z ∈ e.val, z ∈ C) (ho : seedConfig A (splitSample x).1 (splitSample x).2 e = true) :
    ∃ F : Finset Coord, (∀ k ∈ F, localTo C k ∧ x k = true) ∧
      ∀ y : Coord → Bool, (∀ k ∈ F, y k = true) →
        seedConfig A (splitSample y).1 (splitSample y).2 e = true := by
  classical
  unfold seedConfig at ho ⊢
  split_ifs at ho ⊢ with ht hi
  · exact ⟨∅, by simp, by simp⟩
  · refine ⟨{.inr e}, ?_, fun y hy => hy (.inr e) (by simp)⟩
    simpa only [Finset.mem_singleton, forall_eq] using
      (show localTo C (.inr e) ∧ x (.inr e) = true from ⟨hl, ho⟩)
  · refine ⟨{.inl e}, ?_, fun y hy => hy (.inl e) (by simp)⟩
    simpa only [Finset.mem_singleton, forall_eq] using
      (show localTo C (.inl e) ∧ x (.inl e) = true from ⟨hl, ho⟩)

private theorem path_witness {A B : Finset Site} {x : Coord → Bool} {a z : Site}
    (ha : a ∈ A) (hd : Disjoint (merged A B (splitSample x)) (merged B A (splitSample x)))
    (hz : z ∈ cluster (both A B (splitSample x)) a) :
    ∃ F : Finset Coord, (∀ k ∈ F, localTo (merged A B (splitSample x)) k ∧ x k = true) ∧
      ∀ y : Coord → Bool, (∀ k ∈ F, y k = true) →
        z ∈ cluster (seedConfig A (splitSample y).1 (splitSample y).2) a := by
  classical
  let C := merged A B (splitSample x)
  have hC {v : Site} (hv : v ∈ cluster (both A B (splitSample x)) a) : v ∈ C :=
    mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, hv⟩⟩
  induction hz with
  | refl => exact ⟨∅, by simp, fun _ _ => mem_cluster_self _ _⟩
  | @tail v w hv hvw ih =>
    obtain ⟨hne, hopen⟩ := hvw
    let e : Bond := ⟨s(v, w), Sym2.mk_isDiag_iff.not.mpr hne⟩
    have hl : ∀ t ∈ e.val, t ∈ C :=
      Sym2.forall_mem_pair.mpr ⟨hC hv, hC (hv.tail ⟨hne, hopen⟩)⟩
    have hbt : ¬ ∃ b ∈ B, b ∈ e.val := by
      rintro ⟨b, hb, hbe⟩
      exact Set.disjoint_left.mp hd (hl b hbe) (mem_seeded hb _)
    have hs : seedConfig A (splitSample x).1 (splitSample x).2 e = true := by
      change both A B (splitSample x) e = true at hopen
      simpa only [both, seedConfig, ite_eq_right hbt] using hopen
    obtain ⟨F, hF, hpath⟩ := ih
    obtain ⟨G, hG, hedge⟩ := edge_witness A x e C hl hs
    refine ⟨F ∪ G, fun k hk => (Finset.mem_union.mp hk).elim (hF k) (hG k), ?_⟩
    intro y hy
    exact (hpath y fun k hk => hy k (Finset.mem_union_left _ hk)).tail
      ⟨hne, hedge y fun k hk => hy k (Finset.mem_union_right _ hk)⟩

private def tupleEvent {n : ℕ} (A : Finset Site) (u : Fin n → Site) : Set (Coord → Bool) :=
  {x | ∀ i, u i ∈ single A (splitSample x)}

private theorem tuple_upper {n : ℕ} (A : Finset Site) (u : Fin n → Site) :
    IsUpperSet (tupleEvent A u) := by
  intro x y hxy hx i
  have hcfg : seedConfig A (splitSample x).1 (splitSample x).2 ≤
      seedConfig A (splitSample y).1 (splitSample y).2 := by
    intro e
    unfold seedConfig
    split_ifs
    · rfl
    · exact hxy (.inr e)
    · exact hxy (.inl e)
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hx i)
  obtain ⟨ha, hz⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, cluster_mono hcfg a hz⟩⟩

private theorem tuple_witness {n : ℕ} {A B : Finset Site} {u : Fin n → Site}
    {x : Coord → Bool} (hd : Disjoint (merged A B (splitSample x)) (merged B A (splitSample x)))
    (hu : ∀ i, u i ∈ merged A B (splitSample x)) :
    ∃ F : Finset Coord, (∀ k ∈ F, localTo (merged A B (splitSample x)) k ∧ x k = true) ∧
      ∀ y : Coord → Bool, (∀ k ∈ F, y k = true) → y ∈ tupleEvent A u := by
  classical
  have each (i : Fin n) : ∃ F : Finset Coord,
      (∀ k ∈ F, localTo (merged A B (splitSample x)) k ∧ x k = true) ∧
      ∀ y : Coord → Bool, (∀ k ∈ F, y k = true) → u i ∈ single A (splitSample y) := by
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hu i)
    obtain ⟨ha, hz⟩ := mem_iUnion.mp ha
    obtain ⟨F, hopen, hforce⟩ := path_witness ha hd hz
    exact ⟨F, hopen, fun y hy => mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, hforce y hy⟩⟩⟩
  choose F hopen hforce using each
  refine ⟨Finset.univ.biUnion F, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hk
    exact hopen i k hi
  · intro y hy i
    exact hforce i y fun k hk => hy k (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hk⟩)

private theorem distinct_subset_disjointOccurrence {n m : ℕ} {A B : Finset Site}
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B) (u : Fin n → Site) (v : Fin m → Site) :
    {x | (∀ i, u i ∈ merged A B (splitSample x)) ∧ (∀ j, v j ∈ merged B A (splitSample x)) ∧
      merged A B (splitSample x) ≠ merged B A (splitSample x)} ⊆
      DisjointOccurrence (tupleEvent A u) (tupleEvent B v) := by
  rintro x ⟨hu, hv, hne⟩
  have hdis := merged_disjoint ha hb hd hne
  obtain ⟨F, hF, hFA⟩ := tuple_witness hdis hu
  obtain ⟨G, hG, hGB⟩ := tuple_witness hdis.symm hv
  exact ⟨F, G, Finset.disjoint_left.mpr (fun {k} hk hk' =>
    local_incompatible hdis k (hF k hk).1 (hG k hk').1),
    fun k hk => (hF k hk).2, fun k hk => (hG k hk).2, hFA, hGB⟩

private theorem measure_split (p r : Bond → unitInterval) (E : Set Sample) :
    ((bernoulliPi p).prod (bernoulliPi r)) E =
      bernoulliPi (Sum.elim p r) (splitSample ⁻¹' E) := by
  rw [← map_join, MeasurableEquiv.map_apply]
  simp

private theorem tuple_bound (L : ℕ) (b c : ℝ≥0) {A B : Finset Site} (ha : A.Nonempty)
    (hb : B.Nonempty) (hd : Disjoint A B) {n m : ℕ} (u : Fin n → Site) (v : Fin m → Site)
    (scale : ℝ≥0∞) :
    let μ := (percolationMeasure L c).prod (percolationMeasure L (c - b))
    scale * μ {q | (∀ i, u i ∈ merged A B q) ∧ (∀ j, v j ∈ merged B A q) ∧
      merged A B q ≠ merged B A q} ≤
      scale * μ {q | ∀ i, u i ∈ single A q} * μ {q | ∀ j, v j ∈ single B q} := by
  dsimp only
  simp only [percolationMeasure_eq_bernoulliPi, measure_split, mul_assoc]
  apply mul_le_mul_right
  exact (measure_mono (distinct_subset_disjointOccurrence ha hb hd u v)).trans
    (bernoulliPi_bk _ (tuple_upper A u) (tuple_upper B v))

private theorem singleton_probability (L : ℕ) (b c : ℝ≥0) (A : Finset Site) (u : Site) :
    ((percolationMeasure L c).prod (percolationMeasure L (c - b))) {q | u ∈ single A q} =
      futureJoinProb L b c A u := by
  simp only [futureJoinProb, single, seeded, mem_iUnion, exists_prop]

end Auxiliary58

set_option linter.unusedVariables false in
/-- The conditional law wires both seeds, puts later percolation off their union, and uses common
residual clocks on every exterior bond incident to either seed. -/
theorem future_wired_seed_tuple_domination_of_inputs
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
        (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
        percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
          percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
            percolationMeasure L β (closeAt A ⁻¹' E))
    (h_future_volume_exterior_formula : ∀ (L : ℕ) (hL : 1 ≤ L) (βs βt : ℝ≥0) (hst : βs ≤ βt)
        (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
        (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty),
      let Site := Fin 6 → ℤ
      let seedLaw := fun (b c : ℝ≥0) =>
        (percolationMeasure L c).prod (percolationMeasure L (c - b))
      let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let Δ := (βt : ℝ) - βs
      let θ := chiReal L βs / chiReal L βt
      let hit := fun C : Set Site => ENNReal.ofReal (1 - Real.exp (-(Δ * (mergeRate L A C).toReal)))
      let total := ∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) * hit C
        ∂percolationMeasure L βt
      total < ⊤ ∧ seedSpatialMoment L βs βt 0 A < ⊤ ∧
      (seedSpatialMoment L βs βt 0 A).toReal = θ + θ / A.card * total.toReal ∧
      ∀ w : Site → ℂ,
        (∫⁻ q, ∑' z : later A q, ‖w z‖ₑ ∂seedLaw βs βt) < ⊤ →
        (∀ᵐ q ∂seedLaw βs βt, Summable (fun z : later A q => w z)) ∧
        (∀ᵐ ω ∂percolationMeasure L βt,
          (∀ C : clustersOff A ω, Summable (fun z : (C : Set Site) => w z)) ∧
            Summable (fun C : clustersOff A ω => (hit C).toReal • (∑' z : (C : Set Site), w z))) ∧
        Integrable (fun q => ∑' z : later A q, w z) (seedLaw βs βt) ∧
        Integrable (fun ω => ∑' C : clustersOff A ω, (hit C).toReal • (∑' z : (C : Set Site), w z))
          (percolationMeasure L βt) ∧
        (θ / A.card) • (∫ q, ∑' z : later A q, w z ∂seedLaw βs βt) =
          (θ / A.card) • ((∑ a ∈ A, w a) + ∫ ω,
            ∑' C : clustersOff A ω, (hit C).toReal • (∑' z : (C : Set Site), w z) ∂percolationMeasure L βt))
    (h_future_volume_sprinkling : ∀ (κ : ℝ) (hκ : κ < 1),
      ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        (∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
          let Site := Fin 6 → ℤ
          let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
          let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
          (∀ A : Finset Site, A.Nonempty → ∀ v : Site,
            let term := fun w : Site =>
              (∑ a ∈ A, interaction L (w - a)) * (twoPoint L βt (v - w)).toReal
            Summable term ∧
            futureJoinProb L βs βt A v ≤
              (if v ∈ A then 1 else 0) + ENNReal.ofReal (((βt : ℝ) - βs) * ∑' w, term w)) ∧
          (∀ A : Finset Site, A.Nonempty →
            seedSpatialMoment L βs βt 0 A < ⊤ ∧
            D βs βt A ≤ chiReal L βs / chiReal L βt +
              chiReal L βs * ((βt : ℝ) - βs)) ∧
          chiReal L βs / chiReal L βt + chiReal L βs * ((βt : ℝ) - βs) ≤ C / flowG L βs ∧
          Dinf ≤ ENNReal.ofReal (C / flowG L βs))
    {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0} (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L) :
  let Site := Fin 6 → ℤ
  let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
  let single := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
    ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
  let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
    ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
  let scale := fun (A B : Finset Site) =>
    susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
  ∀ A B : Finset Site, A.Nonempty → B.Nonempty → Disjoint A B →
    (∀ u v : Site,
      scale A B * seedLaw {q | u ∈ merged A B q ∧ v ∈ merged B A q ∧
        merged A B q ≠ merged B A q} ≤
        scale A B * futureJoinProb L βs βt A u * futureJoinProb L βs βt B v) ∧
    ∀ (i j : ℕ) (u : Fin i → Site) (v : Fin j → Site),
      scale A B * seedLaw {q | (∀ a, u a ∈ merged A B q) ∧
        (∀ b, v b ∈ merged B A q) ∧ merged A B q ≠ merged B A q} ≤
        scale A B * seedLaw {q | ∀ a, u a ∈ single A q} *
          seedLaw {q | ∀ b, v b ∈ single B q} := by
  intro Site seedLaw single merged scale A B hA hB hd
  have htuple := fun {n m : ℕ} (u : Fin n → Site) (v : Fin m → Site) =>
    Auxiliary58.tuple_bound L βs βt hA hB hd u v (scale A B)
  constructor
  · intro u v
    simpa only [Fin.forall_fin_one, Auxiliary58.singleton_probability] using
      (htuple (fun _ : Fin 1 => u) (fun _ : Fin 1 => v))
  · exact fun _ _ => htuple

end Z6
