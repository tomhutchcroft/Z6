module
public import Z6.Defs.Sec6
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
public import Z6.Evolution.AlternatingClusterKernel
import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Evolution.FutureDistinctSeedMeanMassAux

/-! # Cluster paths and their probabilities -/

@[expose] public section
open MeasureTheory Filter
open scoped NNReal ENNReal

namespace Z6.Auxiliary150
open Set Classical
abbrev Site := Auxiliary77.Site
abbrev Shape := Auxiliary77.Shape
abbrev Config := Bond → Bool
abbrev Sample := Config × Config
abbrev Coord := Bond ⊕ Bond
abbrev splitSample : (Coord → Bool) ≃ᵐ Sample := MeasurableEquiv.sumPiEquivProdPi fun _ => Bool
def atom (U : Finset Site) (A : Shape) : Set Config := {ω | (A.1 : Set Site) ∈ clustersOff U ω}
theorem atom_measurable (U : Finset Site) (A : Shape) : MeasurableSet (atom U A) := Auxiliary45.measurableSet_mem_clustersOff U A.1
theorem atom_iff {U : Finset Site} {A : Shape} {ω : Config} : ω ∈ atom U A ↔ ∃ x ∈ A.1, clusterOff U ω x = (A.1 : Set Site) := by
  obtain ⟨a, ha⟩ := A.2
  exact ⟨fun h => ⟨a, ha, (Auxiliary93.mem_shape_event ha).mp h⟩, fun ⟨_, hx, h⟩ => (Auxiliary93.mem_shape_event hx).mpr h⟩
theorem atom_empty_iff {A : Shape} {ω : Config} : ω ∈ atom ∅ A ↔ ∃ x ∈ A.1, cluster ω x = (A.1 : Set Site) := by
  have he : closeAt ∅ ω = ω := by funext e; simp [closeAt]
  simp [atom_iff, clusterOff, he]
def touching (U : Finset Site) : Set Bond := {e | ∃ x ∈ U, x ∈ e.1}
def contact (A B : Finset Site) : Set Bond := {e | ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a ∈ e.1 ∧ b ∈ e.1}
theorem contact_comm (A B : Finset Site) : contact A B = contact B A := by
  ext e
  constructor <;> rintro ⟨a, ha, b, hb, hne, h₁, h₂⟩ <;> exact ⟨b, hb, a, ha, hne.symm, h₂, h₁⟩
theorem contact_subset_touching (A B : Finset Site) : contact A B ⊆ touching A := fun _ ⟨a, ha, _, _, _, he, _⟩ => ⟨a, ha, he⟩
def contactEvent (A B : Finset Site) : Set Config := {ω | ∃ e ∈ contact A B, ω e = true}
theorem hit_iff_contact {A B : Finset Site} {ω : Config} : (∃ a ∈ A, ∃ b ∈ B, ∃ hne : a ≠ b, ω ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true) ↔ ω ∈ contactEvent A B := by
  constructor
  · rintro ⟨a, ha, b, hb, hne, he⟩
    exact ⟨_, ⟨a, ha, b, hb, hne, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩, he⟩
  · rintro ⟨e, ⟨a, ha, b, hb, hne, h₁, h₂⟩, he⟩
    have h : e = ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hne⟩ := Subtype.ext ((Sym2.mem_and_mem_iff hne).mp ⟨h₁, h₂⟩)
    exact ⟨a, ha, b, hb, hne, h ▸ he⟩
theorem contactEvent_comm (A B : Finset Site) : contactEvent A B = contactEvent B A := by simp only [contactEvent, contact_comm A B]
theorem hit_measurable (A B : Finset Site) : MeasurableSet (contactEvent A B) := by
  have h : contactEvent A B = ⋃ e : contact A B, {ω : Config | ω e = true} := by ext ω; simp [contactEvent]
  rw [h]
  exact MeasurableSet.iUnion fun e => (measurableSet_singleton true).preimage (measurable_pi_apply e.1)
def determined {ι : Type*} (S : Set ι) (E : Set (ι → Bool)) : Prop := ∀ f g, (∀ i ∈ S, f i = g i) → (f ∈ E ↔ g ∈ E)
theorem determined.mono {ι : Type*} {S T : Set ι} {E : Set (ι → Bool)} (h : determined S E) (hST : S ⊆ T) : determined T E := fun f g hag => h f g (fun i hi => hag i (hST hi))
theorem determined.compl {ι : Type*} {S : Set ι} {E : Set (ι → Bool)} (h : determined S E) : determined S Eᶜ := fun f g hag => not_congr (h f g hag)
theorem determined.iInter {ι κ : Type*} {S : κ → Set ι} {E : κ → Set (ι → Bool)} (h : ∀ i, determined (S i) (E i)) : determined (⋃ i, S i) (⋂ i, E i) := by
  intro f g hag
  simp only [mem_iInter]
  exact forall_congr' fun i => h i f g fun j hj => hag j (mem_iUnion.2 ⟨i, hj⟩)
theorem determined_openSet {ι : Type*} {S : Set ι} {E : Set (ι → Bool)} (h : determined S E) (f g : Set ι) (hag : f ∩ S = g ∩ S) :
    f ∈ openSetEquiv ι '' E ↔ g ∈ openSetEquiv ι '' E := by
  rw [← (openSetEquiv ι).apply_symm_apply f, ← (openSetEquiv ι).apply_symm_apply g, mem_image_openSetEquiv, mem_image_openSetEquiv]
  apply h
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [← mem_openSetEquiv, ← mem_openSetEquiv, MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]
  simpa only [mem_inter_iff, hi, and_true] using eq_iff_iff.mp (congrArg (fun V : Set ι => i ∈ V) hag)
theorem bernoulli_inter {ι : Type*} (p : ι → unitInterval) {S T : Set ι} (hd : Disjoint S T) {E F : Set (ι → Bool)} (hEm : MeasurableSet E) (hFm : MeasurableSet F)
    (hE : determined S E) (hF : determined T F) : bernoulliPi p (E ∩ F) = bernoulliPi p E * bernoulliPi p F := by
  simp only [bernoulliPi_apply, image_inter (openSetEquiv ι).injective]
  exact PercLib.Probability.prodBernoulli_inter_of_determined p hd ((openSetEquiv ι).measurableSet_image.2 hEm) ((openSetEquiv ι).measurableSet_image.2 hFm)
    (determined_openSet hE) (determined_openSet hF)
theorem bernoulli_iInter {ι : Type*} (p : ι → unitInterval) {n : ℕ} {S : Fin n → Set ι} (hd : Pairwise (Function.onFun Disjoint S))
    {E : Fin n → Set (ι → Bool)} (hm : ∀ i, MeasurableSet (E i)) (h : ∀ i, determined (S i) (E i)) : bernoulliPi p (⋂ i, E i) = ∏ i, bernoulliPi p (E i) := by
  simp only [bernoulliPi_apply, image_iInter (openSetEquiv ι).bijective]
  exact PercLib.Probability.prodBernoulli_iInter_fin_of_determined p hd (fun i => (openSetEquiv ι).measurableSet_image.2 (hm i)) (fun i => determined_openSet (h i))
theorem map_join (p r : Bond → unitInterval) : ((bernoulliPi p).prod (bernoulliPi r)).map splitSample.symm = bernoulliPi (Sum.elim p r) := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  rw [MeasurableEquiv.map_apply]
  have hrect : splitSample.symm ⁻¹' Set.pi (s : Set Coord) t = Set.pi (s.toLeft : Set Bond) (fun e => t (.inl e)) ×ˢ
        Set.pi (s.toRight : Set Bond) (fun e => t (.inr e)) := by
    ext q
    constructor
    · intro h
      exact ⟨fun e he => h (.inl e) (Finset.mem_toLeft.mp he), fun e he => h (.inr e) (Finset.mem_toRight.mp he)⟩
    · rintro ⟨hl, hr⟩ (e | e) he
      · exact hl e (Finset.mem_toLeft.mpr he)
      · exact hr e (Finset.mem_toRight.mpr he)
  rw [hrect, Measure.prod_prod, bernoulliPi_eq, bernoulliPi_eq, Measure.infinitePi_pi _ (fun e _ => ht (.inl e)), Measure.infinitePi_pi _ (fun e _ => ht (.inr e)),
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  rfl
theorem atom_determined (U : Finset Site) (A : Shape) : determined (touching A.1 \ touching U) (atom U A) := by
  obtain ⟨x, hx⟩ := A.2
  intro ω η hag
  by_cases hU : x ∈ U
  · simp [atom, Auxiliary93.mem_shape_event hx, clusterOff_of_mem hU]
  simp only [atom, mem_ofPred_eq, Auxiliary93.mem_shape_event hx, clusterOff_of_notMem hU]
  apply Auxiliary59.cluster_eq_of_agree_touching A.1 x hx
  intro e he
  by_cases h : e ∈ touching U
  · simp [closeAt, show ∃ a ∈ U, a ∈ e.1 from h]
  · simpa [closeAt, show ¬ (∃ a ∈ U, a ∈ e.1) from h] using hag e ⟨he, h⟩
theorem hit_determined (A B : Finset Site) : determined (contact A B) (contactEvent A B) := by
  intro f g hag
  simp only [contactEvent, mem_ofPred_eq]
  exact exists_congr fun e => and_congr_right fun he => by rw [hag e he]
theorem no_hit_probability (L : ℕ) (b : ℝ≥0) {A B : Finset Site} (hd : Disjoint A B) : percolationMeasure L b (contactEvent A B)ᶜ = Auxiliary93.closedFactor L b A (B : Set Site) := by
  let e : A × B → Sym2 Site := fun p => s((p.1 : Site), (p.2 : Site))
  have hd' : Disjoint (B : Set Site) (A : Set Site) := by exact_mod_cast hd.symm
  have he : Function.Injective e := Auxiliary57.boundary_pair_injective A B hd'
  have hs : Summable (fun p : A × B => (Bridge.boxKernel L (e p) : ℝ)) := Summable.of_finite
  rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig (hit_measurable _ _).compl]
  have hpre : Bridge.toBondConfig ⁻¹' (contactEvent A B)ᶜ = {η : Set (Sym2 Site) | ∀ p : A × B, e p ∉ η} := by
    ext η
    change (¬ Bridge.toBondConfig η ∈ contactEvent A B) ↔ ∀ p : A × B, e p ∉ η
    rw [← hit_iff_contact]
    simp only [not_exists, Bridge.toBondConfig_apply, e, Subtype.forall, Prod.forall]
    refine ⟨fun h a ha b hb hm => h a ⟨ha, b, hb, ?_, hm⟩, fun h a ⟨ha, b, hb, _, hm⟩ => h a ha b hb hm⟩
    exact fun heq => Finset.disjoint_left.mp hd ha (heq ▸ hb)
  rw [hpre, PercLib.Percolation.Bond.law_all_closed_exponential e he (Bridge.boxKernel L) b hs]
  have hsum : (∑' p : A × B, (Bridge.boxKernel L (e p) : ℝ)) = (mergeRate L A B).toReal := by
    rw [Auxiliary57.mergeRate_toReal_eq_tsum]
    change (∑' p : A × B, (Bridge.boxKernel L (e p) : ℝ)) = ∑' a : A, ∑' b : B, interaction L ((b : Site) - a)
    simpa only [e, Bridge.coe_boxKernel_mk] using hs.tsum_prod
  rw [hsum]
  simp only [Auxiliary93.closedFactor, neg_mul]
theorem hit_probability_le (L : ℕ) (b : ℝ≥0) {A B : Finset Site} (hd : Disjoint A B) : percolationMeasure L b (contactEvent A B) ≤ (b : ℝ≥0∞) * mergeRate L A B := by
  rw [← compl_compl (contactEvent A B), prob_compl_eq_one_sub (hit_measurable A B).compl, no_hit_probability L b hd, Auxiliary93.closedFactor, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
  by_cases h : mergeRate L A B = ⊤
  · simp [h]
  have hex := Real.add_one_le_exp (-((b : ℝ) * (mergeRate L A B).toReal))
  have he : 1 - Real.exp (-((b : ℝ) * (mergeRate L A B).toReal)) ≤ (b : ℝ) * (mergeRate L A B).toReal := by linarith
  rw [neg_mul]
  refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg b), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal h]
/-- A reachable pair in a graph has an injective ordered list of vertices. -/
theorem injective_path {V : Type*} (G : SimpleGraph V) {a b : V} (h : Relation.ReflTransGen G.Adj a b) :
    ∃ n : ℕ, ∃ p : Fin (n + 1) → V, Function.Injective p ∧ p 0 = a ∧ p (Fin.last n) = b ∧ ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ) := by
  obtain ⟨p, hp⟩ := ((G.reachable_iff_reflTransGen a b).mpr h).exists_isPath
  refine ⟨p.length, fun i => p.getVert i, ?_, p.getVert_zero, p.getVert_length, ?_⟩
  · intro i j hij
    exact Fin.ext (hp.getVert_injOn (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) hij)
  · intro i
    exact p.adj_getVert_succ i.isLt
theorem atom_disjoint {U : Finset Site} {A : Shape} {ω : Config} (h : ω ∈ atom U A) : Disjoint A.1 U := by
  exact Finset.disjoint_left.mpr fun _ ha hu =>
    Set.disjoint_left.mp (Auxiliary57.clustersOff_disjoint_seed U ω h) ha hu
theorem atom_same_of_common {U : Finset Site} {A B : Shape} {ω : Config} (hA : ω ∈ atom U A) (hB : ω ∈ atom U B) {x : Site} (ha : x ∈ A.1) (hb : x ∈ B.1) : A = B := by
  apply Subtype.ext
  exact Finset.coe_injective (((Auxiliary93.mem_shape_event ha).mp hA).symm.trans ((Auxiliary93.mem_shape_event hb).mp hB))
theorem touch_union (A B : Finset Site) : touching (A ∪ B) = touching A ∪ touching B := by
  ext e
  simp only [touching, mem_ofPred_eq, Finset.mem_union, mem_union]
  aesop
theorem touch_mono {A B : Finset Site} (h : A ⊆ B) : touching A ⊆ touching B := fun _ ⟨a, ha, he⟩ => ⟨a, h ha, he⟩
theorem atom_delete {U V : Finset Site} {A : Shape} {ω : Config} (hd : Disjoint A.1 (U ∪ V)) (hVU : Disjoint V U) :
    ω ∈ atom U A ↔ ω ∈ atom (U ∪ V) A ∧ ω ∉ contactEvent A.1 V := by
  obtain ⟨x, hx⟩ := A.2
  have haj := Finset.disjoint_left.mp hd
  have hxU : x ∉ U := fun hu => haj hx (Finset.mem_union_left _ hu)
  simp only [atom, mem_ofPred_eq, Auxiliary93.mem_shape_event hx, clusterOff_of_notMem hxU, clusterOff_of_notMem (haj hx)]
  have agree (hc : ω ∉ contactEvent A.1 V) (e : Bond) (he : e ∈ touching A.1) : closeAt U ω e = closeAt (U ∪ V) ω e := by
    have hu := congrArg (fun S : Set Bond => e ∈ S) (touch_union U V)
    change (e ∈ touching (U ∪ V)) = (e ∈ touching U ∨ e ∈ touching V) at hu
    by_cases hU : e ∈ touching U
    · have hUV : e ∈ touching (U ∪ V) := hu.mpr (Or.inl hU)
      exact (ite_eq_left hU).trans (ite_eq_left hUV).symm
    · by_cases hV : e ∈ touching V
      · obtain ⟨a, ha, hae⟩ := he
        obtain ⟨b, hb, hbe⟩ := hV
        have hne : a ≠ b := fun h => haj ha (h.symm ▸ Finset.mem_union_right U hb)
        have hbit : ω e = false := Bool.eq_false_of_not_eq_true fun ht =>
          hc ⟨e, ⟨a, ha, b, hb, hne, hae, hbe⟩, ht⟩
        exact (ite_eq_right hU).trans (hbit.trans (ite_eq_left (hu.mpr (Or.inr ⟨b, hb, hbe⟩))).symm)
      · exact (ite_eq_right hU).trans (ite_eq_right fun h => (hu.mp h).elim hU hV).symm
  constructor
  · intro hA
    have hc : ω ∉ contactEvent A.1 V := by
      rw [← hit_iff_contact]
      rintro ⟨a, ha, b, hb, hne, hbit⟩
      have haU : a ∉ U := fun hu => haj ha (Finset.mem_union_left _ hu)
      have hbU : b ∉ U := Finset.disjoint_left.mp hVU hb
      have ho := (Auxiliary57.closeAt_exterior U ω haU hbU hne).trans hbit
      have haC : a ∈ cluster (closeAt U ω) x := hA.symm ▸ ha
      have hbC : b ∈ cluster (closeAt U ω) x := haC.tail ⟨hne, ho⟩
      have hbA : b ∈ (A.1 : Set Site) := hA ▸ hbC
      exact haj hbA (Finset.mem_union_right _ hb)
    exact ⟨(Auxiliary59.cluster_eq_of_agree_touching A.1 x hx _ _ (agree hc)).mp hA, hc⟩
  · rintro ⟨hA, hc⟩
    exact (Auxiliary59.cluster_eq_of_agree_touching A.1 x hx _ _ (agree hc)).mpr hA
def pathUnion {n : ℕ} (B : Fin (n + 1) → Shape) : Finset Site := Finset.univ.biUnion fun i => (B i).1
theorem mem_pathUnion {n : ℕ} {B : Fin (n + 1) → Shape} {x : Site} : x ∈ pathUnion B ↔ ∃ i, x ∈ (B i).1 := by simp [pathUnion]
def pathAtoms {n : ℕ} (U : Finset Site) (B : Fin (n + 1) → Shape) : Set Config := ⋂ i, atom U (B i)
theorem pathAtoms_measurable {n : ℕ} (U : Finset Site) (B : Fin (n + 1) → Shape) : MeasurableSet (pathAtoms U B) := MeasurableSet.iInter fun i => atom_measurable U (B i)
theorem pathAtoms_determined {n : ℕ} (U : Finset Site) (B : Fin (n + 1) → Shape) : determined (touching (pathUnion B) \ touching U) (pathAtoms U B) :=
  (determined.iInter fun i => atom_determined U (B i)).mono (by
    rintro e he
    obtain ⟨i, hi, hu⟩ := mem_iUnion.mp he
    exact ⟨touch_mono (fun _ hx => mem_pathUnion.mpr ⟨i, hx⟩) hi, hu⟩)
theorem pathAtoms_delete {n : ℕ} {U V : Finset Site} {B : Fin (n + 1) → Shape} (hd : Disjoint (pathUnion B) (U ∪ V)) (hVU : Disjoint V U) : pathAtoms U B =
      pathAtoms (U ∪ V) B ∩ {ω | ω ∉ contactEvent (pathUnion B) V} := by
  ext ω
  simp only [pathAtoms, mem_iInter, mem_inter_iff, mem_ofPred_eq]
  have hd' (i) : Disjoint (B i).1 (U ∪ V) := hd.mono_left fun _ hx => mem_pathUnion.mpr ⟨i, hx⟩
  have hh : ω ∈ contactEvent (pathUnion B) V ↔ ∃ i, ω ∈ contactEvent (B i).1 V := by
    simp only [← hit_iff_contact]
    constructor
    · rintro ⟨a, ha, b, hb, hne, he⟩
      obtain ⟨i, hi⟩ := mem_pathUnion.mp ha
      exact ⟨i, a, hi, b, hb, hne, he⟩
    · rintro ⟨i, a, ha, b, hb, hne, he⟩
      exact ⟨a, mem_pathUnion.mpr ⟨i, ha⟩, b, hb, hne, he⟩
  simp only [fun i => atom_delete (ω := ω) (hd' i) hVU, forall_and, hh, not_exists]
theorem pathAtoms_probability_delete {n : ℕ} (L : ℕ) (b : ℝ≥0) {U V : Finset Site} {B : Fin (n + 1) → Shape} (hd : Disjoint (pathUnion B) (U ∪ V)) (hVU : Disjoint V U) :
    percolationMeasure L b (pathAtoms U B) = percolationMeasure L b (pathAtoms (U ∪ V) B) * Auxiliary93.closedFactor L b (pathUnion B) (V : Set Site) := by
  rw [pathAtoms_delete hd hVU, percolationMeasure_eq_bernoulliPi]
  change bernoulliPi _ (pathAtoms (U ∪ V) B ∩ (contactEvent (pathUnion B) V)ᶜ) = _
  have hdis : Disjoint (touching (pathUnion B) \ touching (U ∪ V)) (contact (pathUnion B) V) := Set.disjoint_left.mpr fun e he hk => he.2 (touch_mono Finset.subset_union_right
      (contact_subset_touching V (pathUnion B) (show e ∈ contact V (pathUnion B) by rwa [contact_comm])))
  rw [bernoulli_inter _ hdis (pathAtoms_measurable _ _) (hit_measurable _ _).compl (pathAtoms_determined _ _) (hit_determined _ _).compl]
  simp only [← percolationMeasure_eq_bernoulliPi]
  exact congrArg (_ * ·) (no_hit_probability L b (hd.mono_right Finset.subset_union_right))
theorem joint_atom {n : ℕ} (L : ℕ) (b : ℝ≥0) {A : Shape} {B : Fin (n + 1) → Shape} (hd : Disjoint (pathUnion B) A.1) : percolationMeasure L b (atom ∅ A ∩ pathAtoms ∅ B) =
      percolationMeasure L b (atom ∅ A) * percolationMeasure L b (pathAtoms A.1 B) := by
  have heq : atom ∅ A ∩ pathAtoms ∅ B = atom ∅ A ∩ pathAtoms A.1 B := by
    have ht : Disjoint (pathUnion B) (∅ ∪ A.1) := by simpa using hd
    rw [pathAtoms_delete ht (Finset.disjoint_empty_right _), Finset.empty_union]
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff, and_iff_left_iff_imp]
    intro ha _
    rw [contactEvent_comm]
    have hh : Disjoint A.1 (∅ ∪ pathUnion B) := by simpa using hd.symm
    exact ((atom_delete hh (Finset.disjoint_empty_right _) (ω := ω)).mp ha).2
  rw [heq, percolationMeasure_eq_bernoulliPi]
  have hdis : Disjoint (touching A.1 \ touching ∅) (touching (pathUnion B) \ touching A.1) := Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.1
  rw [bernoulli_inter _ hdis (atom_measurable _ _) (pathAtoms_measurable _ _) (atom_determined _ _) (pathAtoms_determined _ _)]
noncomputable abbrev law (L : ℕ) (b c : ℝ≥0) : Measure Sample := (percolationMeasure L b).prod (percolationMeasure L (c - b))
theorem sample_apply (L : ℕ) (b c : ℝ≥0) (E : Set Sample) : law L b c E = bernoulliPi (Sum.elim (percolationProfile L b) (percolationProfile L (c - b))) (splitSample ⁻¹' E) := by
  rw [← map_join, MeasurableEquiv.map_apply]
  rw [preimage_preimage]
  rfl
def pathContacts {n : ℕ} (B : Fin (n + 1) → Shape) : Set Config := ⋂ i : Fin n, contactEvent (B i.castSucc).1 (B i.succ).1
def pathContactBonds {n : ℕ} (B : Fin (n + 1) → Shape) : Set Bond := ⋃ i : Fin n, contact (B i.castSucc).1 (B i.succ).1
theorem pathContacts_le {n : ℕ} (L : ℕ) (b : ℝ≥0) {B : Fin (n + 1) → Shape} (hp : Pairwise (Function.onFun Disjoint fun i => (B i).1)) :
    percolationMeasure L b (pathContacts B) ≤ (b : ℝ≥0∞) ^ n * ∏ i : Fin n, mergeRate L (B i.castSucc).1 (B i.succ).1 := by
  have hdis (i j : Fin n) (hij : i ≠ j) :
      Disjoint (contact (B i.castSucc).1 (B i.succ).1) (contact (B j.castSucc).1 (B j.succ).1) := by
    refine Set.disjoint_left.mpr ?_
    rintro e ⟨a, ha, b, hb, hab, hae, hbe⟩ ⟨c, hc, d, hd, hcd, hce, hde⟩
    rw [(Sym2.mem_and_mem_iff hab).mp ⟨hae, hbe⟩] at hce hde
    have hsame {i j : Fin (n + 1)} {x : Site} (hi : x ∈ (B i).1) (hj : x ∈ (B j).1) :
        i = j := by by_contra h; exact Finset.disjoint_left.mp (hp h) hi hj
    obtain rfl | rfl := Sym2.mem_iff.mp hce
    · exact hij (Fin.castSucc_injective _ (hsame ha hc))
    · obtain rfl | rfl := Sym2.mem_iff.mp hde
      · have e₁ := congrArg Fin.val (hsame hb hc)
        have e₂ := congrArg Fin.val (hsame ha hd)
        simp at e₁ e₂
        omega
      · exact hcd rfl
  rw [pathContacts, percolationMeasure_eq_bernoulliPi, bernoulli_iInter _ hdis (fun _ => hit_measurable _ _) (fun _ => hit_determined _ _),
     show (b : ℝ≥0∞) ^ n = ∏ i : Fin n, (fun _ : Fin n => (b : ℝ≥0∞)) i by
       simp, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro i _
  exact hit_probability_le L b (hp (Fin.castSucc_lt_succ (i := i)).ne)
theorem expose_path {n : ℕ} (L : ℕ) (b c : ℝ≥0) (U : Finset Site) (B : Fin (n + 1) → Shape) {E : Set Sample} (hE : MeasurableSet E) (hindep : determined
      (Sum.inl '' (touching (pathUnion B))ᶜ ∪ Sum.inr '' (pathContactBonds B)ᶜ) (splitSample ⁻¹' E)) : law L b c ((pathAtoms U B ×ˢ pathContacts B) ∩ E) =
      percolationMeasure L b (pathAtoms U B) * percolationMeasure L (c - b) (pathContacts B) * law L b c E := by
  rw [← Measure.prod_prod]
  change law L b c ((pathAtoms U B ×ˢ pathContacts B) ∩ E) = law L b c (pathAtoms U B ×ˢ pathContacts B) * law L b c E
  simp only [sample_apply, preimage_inter]
  apply bernoulli_inter _ (S := Sum.inl '' touching (pathUnion B) ∪ Sum.inr '' pathContactBonds B)
    _ ((pathAtoms_measurable _ _).prod (MeasurableSet.iInter fun _ => hit_measurable _ _)
      |>.preimage splitSample.measurable) (hE.preimage splitSample.measurable) _ hindep
  · refine Set.disjoint_left.mpr ?_
    rintro k (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) (⟨f, hf, hh⟩ | ⟨f, hf, hh⟩)
    · exact hf ((Sum.inl.inj hh) ▸ he)
    · cases hh
    · cases hh
    · exact hf ((Sum.inr.inj hh) ▸ he)
  · intro f g hag
    change (splitSample f).1 ∈ pathAtoms U B ∧ (splitSample f).2 ∈ pathContacts B ↔ _
    refine and_congr (pathAtoms_determined U B _ _ fun e he => hag (.inl e) (Or.inl ⟨e, he.1, rfl⟩)) ?_
    exact (determined.iInter fun i : Fin n => hit_determined (B i.castSucc).1 (B i.succ).1)
      _ _ fun e he => hag (.inr e) (Or.inr ⟨e, he, rfl⟩)
abbrev laterConfig (q : Sample) : Config := fun e => q.1 e || q.2 e
theorem laterConfig_measurable : Measurable laterConfig := by
  refine measurable_pi_iff.mpr fun e => ?_
  change Measurable (fun q : Sample => q.1 e || q.2 e)
  fun_prop
def joined (U : Finset Site) (u v : Site) : Set Sample := {q | v ∈ clusterOff U (laterConfig q) u}
theorem joined_measure (L : ℕ) {b c : ℝ≥0} (hbc : b ≤ c) (U : Finset Site) (u v : Site) : law L b c (joined U u v) = twoPointOff L c U u v := by
  have hm : MeasurableSet {ω : Config | v ∈ clusterOff U ω u} := by
    by_cases hu : u ∈ U
    · simp [clusterOff_of_mem hu]
    · simp only [clusterOff_of_notMem hu]
      exact ((Bridge.measurable_cluster u).comp (measurable_closeAt U)) (measurableSet_mem v)
  change law L b c (laterConfig ⁻¹' {ω : Config | v ∈ clusterOff U ω u}) = _
  rw [← Measure.map_apply laterConfig_measurable hm, Auxiliary59.superposition_law L b c hbc]
  rfl
theorem wire_later (S : Finset Site) (q : Sample) : seedConfig S (laterConfig q) q.2 = Auxiliary59.forcedUnion (Auxiliary59.innerSeedEdges S ∅) (closeAt S q.1) q.2 := by
  funext e
  have he : ∃ z : Site, z ∈ e.1 := by
    rcases e with ⟨e, _⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨x, Sym2.mem_mk_left _ _⟩
  obtain ⟨z, hz⟩ := he
  have h0 : ¬ ∀ z ∈ e.1, z ∈ (∅ : Finset Site) := fun h => Finset.notMem_empty z (h z hz)
  simp only [seedConfig, Auxiliary59.forcedUnion, Auxiliary59.innerSeedEdges, mem_ofPred_eq, closeAt, laterConfig, h0, or_false]
  by_cases ht : ∃ a ∈ S, a ∈ e.1
  · by_cases hi : ∀ x ∈ e.1, x ∈ S <;> simp [ht, hi]
  · have hi : ¬ ∀ x ∈ e.1, x ∈ S := fun h => ht ⟨z, h z hz, hz⟩
    simp [ht, hi]
theorem seed_later_law (L : ℕ) {b c : ℝ≥0} (hbc : b ≤ c) (S : Finset Site) : (law L b c).map (fun q => seedConfig S (laterConfig q) q.2) =
      ((percolationMeasure L c).prod (percolationMeasure L (c - b))).map (fun q : Sample => seedConfig S q.1 q.2) := by
  have hF : (fun q : Sample => seedConfig S (laterConfig q) q.2) = (fun q : Sample => Auxiliary59.forcedUnion (Auxiliary59.innerSeedEdges S ∅) q.1 q.2) ∘
        Prod.map (closeAt S) id := funext (wire_later S)
  have h_empty (ω η : Config) : seedConfig ∅ ω η = ω := by
    funext e
    simp [seedConfig]
  rw [hF, ← Measure.map_map (Auxiliary59.measurable_forcedUnion _) ((measurable_closeAt S).prodMap measurable_id)]
  unfold law
  rw [← Measure.map_prod_map _ _ (measurable_closeAt S) measurable_id, Measure.map_id, ← (show closeAt (S ∪ ∅) = closeAt S by rw [Finset.union_empty]),
    Auxiliary59.masked_seed_law L b c hbc S ∅, ← Auxiliary59.double_seed_law L c (c - b) S ∅ (Finset.disjoint_empty_right S)]
  simp only [h_empty]
def seedReaches (S : Finset Site) (v : Site) (η : Config) : Prop := ∃ a ∈ S, v ∈ cluster η a
theorem seedReaches_measurable (S : Finset Site) (v : Site) : MeasurableSet {η : Config | seedReaches S v η} := by
  have h : {η : Config | seedReaches S v η} = ⋃ a : S, {η : Config | v ∈ cluster η a} := by
    ext η
    simp [seedReaches]
  rw [h]
  exact MeasurableSet.iUnion fun a => Bridge.measurable_cluster a (measurableSet_mem v)
def suffix (S V : Finset Site) (v : Site) : Set Sample := {q | seedReaches S v (closeAt V (seedConfig S (laterConfig q) q.2))}
theorem suffix_measurable (S V : Finset Site) (v : Site) : MeasurableSet (suffix S V v) := (seedReaches_measurable S v).preimage ((measurable_closeAt V).comp
    ((Auxiliary59.measurable_seedConfig S).comp (laterConfig_measurable.prodMk measurable_snd)))
theorem suffix_le (L : ℕ) {b c : ℝ≥0} (hbc : b ≤ c) (S V : Finset Site) (v : Site) : law L b c (suffix S V v) ≤ futureJoinProb L b c S v := by
  calc
    _ ≤ law L b c {q | seedReaches S v (seedConfig S (laterConfig q) q.2)} := by
      apply measure_mono
      rintro q ⟨a, ha, h⟩
      exact ⟨a, ha, cluster_mono (show closeAt V _ ≤ _ from fun e => by
        unfold closeAt
        split_ifs <;> simp) _ h⟩
    _ = _ := by
      change law L b c ((fun q => seedConfig S (laterConfig q) q.2) ⁻¹'
        {η | seedReaches S v η}) = _
      have hm : Measurable (fun q : Sample => seedConfig S (laterConfig q) q.2) := (Auxiliary59.measurable_seedConfig S).comp (laterConfig_measurable.prodMk measurable_snd)
      rw [← Measure.map_apply hm (seedReaches_measurable S v), seed_later_law L hbc S, Measure.map_apply (Auxiliary59.measurable_seedConfig S) (seedReaches_measurable S v)]
      rfl
def goodJoin (U : Finset Site) (good : Shape → Prop) (u v : Site) : Set Sample := {q | ∃ A B : Shape, u ∈ A.1 ∧ v ∈ B.1 ∧ (q.1 ∈ atom U A ∧ good A) ∧ (q.1 ∈ atom U B ∧ good B) ∧
    Relation.ReflTransGen (fun C D : Shape => (q.1 ∈ atom U C ∧ good C) ∧ (q.1 ∈ atom U D ∧ good D) ∧ q.2 ∈ contactEvent C.1 D.1) A B}
def shapeGraph (U : Finset Site) (q : Sample) (good : Shape → Prop) : SimpleGraph Shape where
  Adj A B := A ≠ B ∧ (q.1 ∈ atom U A ∧ good A) ∧ (q.1 ∈ atom U B ∧ good B) ∧
    q.2 ∈ contactEvent A.1 B.1
  symm := ⟨fun A B h => ⟨h.1.symm, h.2.2.1, h.2.1, contactEvent_comm A.1 B.1 ▸ h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
theorem graph_path {U : Finset Site} {q : Sample} {good : Shape → Prop} {A B : Shape} (hA : q.1 ∈ atom U A ∧ good A) (h : Relation.ReflTransGen (shapeGraph U q good).Adj A B) :
    ∃ n : ℕ, ∃ p : Fin (n + 1) → Shape, Function.Injective p ∧ p 0 = A ∧ p (Fin.last n) = B ∧ (∀ i, q.1 ∈ atom U (p i) ∧ good (p i)) ∧ q.2 ∈ pathContacts p := by
  obtain ⟨n, p, hinj, h0, hlast, hs⟩ := injective_path _ h
  refine ⟨n, p, hinj, h0, hlast, ?_, mem_iInter.mpr fun i => (hs i).2.2.2⟩
  intro i
  induction i using Fin.induction with
  | zero => simpa only [h0] using hA
  | succ i _ => exact (hs i).2.2.1
theorem good_path_iff {U : Finset Site} {q : Sample} {good : Shape → Prop} {u v : Site} : q ∈ goodJoin U good u v ↔ ∃ n : ℕ, ∃ p : Fin (n + 1) → Shape, Function.Injective p ∧
        u ∈ (p 0).1 ∧ v ∈ (p (Fin.last n)).1 ∧ (∀ i, q.1 ∈ atom U (p i) ∧ good (p i)) ∧ q.2 ∈ pathContacts p := by
  constructor
  · rintro ⟨A, B, hu, hv, hA, -, h⟩
    have lift {B : Shape} (h : Relation.ReflTransGen (fun C D : Shape => (q.1 ∈ atom U C ∧ good C) ∧ (q.1 ∈ atom U D ∧ good D) ∧ q.2 ∈ contactEvent C.1 D.1) A B) :
        Relation.ReflTransGen (shapeGraph U q good).Adj A B := by
      induction h with
      | refl => exact .refl
      | @tail C D _ he ih =>
        by_cases heq : C = D
        · exact heq ▸ ih
        · exact ih.tail ⟨heq, he⟩
    obtain ⟨n, p, hi, h0, hend, ha, hc⟩ := graph_path hA (lift h)
    exact ⟨n, p, hi, h0.symm ▸ hu, hend.symm ▸ hv, ha, hc⟩
  · rintro ⟨n, p, _, hu, hv, ha, hc⟩
    refine ⟨p 0, p (Fin.last n), hu, hv, ha 0, ha _, ?_⟩
    have reach (i : Fin (n + 1)) : Relation.ReflTransGen (fun C D : Shape => (q.1 ∈ atom U C ∧ good C) ∧ (q.1 ∈ atom U D ∧ good D) ∧ q.2 ∈ contactEvent C.1 D.1) (p 0) (p i) := by
      induction i using Fin.induction with
      | zero => exact .refl
      | succ i ih => exact ih.tail ⟨ha _, ha _, mem_iInter.mp hc i⟩
    exact reach _
theorem goodJoin_measurable (U : Finset Site) (good : Shape → Prop) (u v : Site) : MeasurableSet (goodJoin U good u v) := by
  have heq : goodJoin U good u v = ⋃ n : ℕ, ⋃ p : Fin (n + 1) → Shape, {q : Sample | Function.Injective p ∧ u ∈ (p 0).1 ∧ v ∈ (p (Fin.last n)).1 ∧
        (∀ i, q.1 ∈ atom U (p i) ∧ good (p i)) ∧ q.2 ∈ pathContacts p} := by
    ext q
    simpa only [mem_iUnion, mem_ofPred_eq] using good_path_iff (q := q)
  rw [heq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun p => ?_
  let E (i : Fin (n + 1)) := {q : Sample | q.1 ∈ atom U (p i) ∧ good (p i)}
  have hE (i) : MeasurableSet (E i) := ((atom_measurable _ _).preimage measurable_fst).inter (MeasurableSet.const _)
  have hc : MeasurableSet (pathContacts p) := MeasurableSet.iInter fun _ => hit_measurable _ _
  have hset : {q : Sample | Function.Injective p ∧ u ∈ (p 0).1 ∧ v ∈ (p (Fin.last n)).1 ∧ (∀ i, q.1 ∈ atom U (p i) ∧ good (p i)) ∧ q.2 ∈ pathContacts p} =
      {q : Sample | Function.Injective p ∧ u ∈ (p 0).1 ∧ v ∈ (p (Fin.last n)).1} ∩ (⋂ i, E i) ∩ Prod.snd ⁻¹' pathContacts p := by
    ext q
    simp [E, and_assoc]
  rw [hset]
  exact ((MeasurableSet.const _).inter (MeasurableSet.iInter hE)).inter (hc.preimage measurable_snd)
theorem atom_connected {U : Finset Site} {A : Shape} {x y : Site} {ω : Config} (hA : ω ∈ atom U A) (hx : x ∈ A.1) (hy : y ∈ A.1) : y ∈ cluster (closeAt U ω) x := by
  rw [← clusterOff_of_notMem (Finset.disjoint_left.mp (atom_disjoint hA) hx), (Auxiliary93.mem_shape_event hx).mp hA]
  exact hy
theorem atom_connected_restricted {U V : Finset Site} {A : Shape} {x y : Site} {ω η : Config} (hA : ω ∈ atom U A) (hx : x ∈ A.1) (hy : y ∈ A.1)
    (hd : Disjoint A.1 V) (hopen : ∀ e : Bond, (∀ z ∈ e.1, z ∈ A.1) → ω e = true → η e = true) : y ∈ cluster (closeAt V η) x := by
  have hxy := atom_connected hA hx hy
  have hroot : cluster (closeAt U ω) x = (A.1 : Set Site) := by
    simpa only [clusterOff_of_notMem (Finset.disjoint_left.mp (atom_disjoint hA) hx)] using (Auxiliary93.mem_shape_event hx).mp hA
  clear hy
  induction hxy with
  | refl => exact mem_cluster_self _ x
  | @tail a b ha hab ih =>
    obtain ⟨hne, hbit⟩ := hab
    let e : Bond := ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hne⟩
    have hmem : a ∈ cluster (closeAt U ω) x := ha
    have haA : a ∈ (A.1 : Set Site) := hroot ▸ hmem
    have he := Auxiliary59.open_edge_touching_cluster_internal _ A.1 x hroot e
      ⟨a, haA, Sym2.mem_mk_left _ _⟩ hbit
    have haV : a ∉ V := Finset.disjoint_left.mp hd haA
    have hbV : b ∉ V := Finset.disjoint_left.mp hd (he b (Sym2.mem_mk_right _ _))
    have hw : ω e = true := by
      have ht := hbit
      unfold closeAt at ht
      split_ifs at ht; simp_all [e]
    have hh : closeAt V η e = true := (Auxiliary57.closeAt_exterior V η haV hbV hne).trans (hopen e he hw)
    exact ih.tail ⟨hne, hh⟩
theorem contact_connected {U : Finset Site} {A B : Shape} {q : Sample} (hA : q.1 ∈ atom U A) (hB : q.1 ∈ atom U B) (hc : q.2 ∈ contactEvent A.1 B.1)
    {x y : Site} (hx : x ∈ A.1) (hy : y ∈ B.1) : y ∈ cluster (closeAt U (laterConfig q)) x := by
  obtain ⟨a, ha, b, hb, hne, hbit⟩ := hit_iff_contact.mpr hc
  have hat := atom_connected_restricted hA hx ha (atom_disjoint hA) (η := laterConfig q)
    fun e _ ho => by simp [laterConfig, ho]
  have hbt := atom_connected_restricted hB hb hy (atom_disjoint hB) (η := laterConfig q)
    fun e _ ho => by simp [laterConfig, ho]
  have hbetween := (Auxiliary57.closeAt_exterior U (laterConfig q) (Finset.disjoint_left.mp (atom_disjoint hA) ha) (Finset.disjoint_left.mp (atom_disjoint hB) hb) hne
      ).trans (show laterConfig q _ = true by simp [laterConfig, hbit])
  exact (hat.tail ⟨hne, hbetween⟩).trans hbt
theorem goodJoin_subset (U : Finset Site) (good : Shape → Prop) (u v : Site) : goodJoin U good u v ⊆ joined U u v := by
  rintro q ⟨A, B, hu, hv, hA, hB, hreach⟩
  have hnot := Finset.disjoint_left.mp (atom_disjoint hA.1) hu
  change v ∈ clusterOff U (laterConfig q) u
  rw [clusterOff_of_notMem hnot]
  revert hv hB
  generalize hv' : v = w
  clear hv'
  revert w
  induction hreach with
  | refl =>
    intro v hv _
    exact atom_connected_restricted hA.1 hu hv (atom_disjoint hA.1)
      fun e _ he => by simp [laterConfig, he]
  | @tail C D _ he ih =>
    intro v hv _
    obtain ⟨x, hx⟩ := C.2
    exact (ih x hx he.1).trans (contact_connected he.1.1 he.2.1.1 he.2.2 hx hv)
theorem atom_exists {U : Finset Site} {ω : Config} (hfin : ∀ x, (cluster ω x).Finite) {x : Site} (hx : x ∉ U) : ∃ A : Shape, x ∈ A.1 ∧ ω ∈ atom U A := by
  have hf : (cluster (closeAt U ω) x).Finite := (hfin x).subset (cluster_mono (show closeAt U ω ≤ ω from fun e => by
      unfold closeAt
      split_ifs <;> simp) x)
  exact ⟨⟨hf.toFinset, ⟨x, hf.mem_toFinset.mpr (mem_cluster_self _ _)⟩⟩, hf.mem_toFinset.mpr (mem_cluster_self _ _), x, hx, hf.coe_toFinset⟩
theorem joined_path {U : Finset Site} {q : Sample} {u v : Site} (hfin : ∀ x, (cluster q.1 x).Finite) (h : q ∈ joined U u v) :
    ∃ n : ℕ, ∃ p : Fin (n + 1) → Shape, Function.Injective p ∧ u ∈ (p 0).1 ∧ v ∈ (p (Fin.last n)).1 ∧ q.1 ∈ pathAtoms U p ∧ q.2 ∈ pathContacts p := by
  obtain ⟨hu, hv⟩ := h
  obtain ⟨A, huA, hA⟩ := atom_exists hfin hu
  have reach : ∃ B : Shape, v ∈ B.1 ∧ q.1 ∈ atom U B ∧ Relation.ReflTransGen (shapeGraph U q (fun _ => True)).Adj A B := by
    induction hv with
    | refl => exact ⟨A, huA, hA, .refl⟩
    | @tail a b _ hab ih =>
      obtain ⟨B, haB, hB, hp⟩ := ih
      obtain ⟨hne, hbit⟩ := hab
      have haU := Finset.disjoint_left.mp (atom_disjoint hB) haB
      have hbU : b ∉ U := by
        intro hb
        have ht : ∃ c ∈ U, c ∈ (s(a,b) : Sym2 Site) := ⟨b, hb, Sym2.mem_mk_right _ _⟩
        have hf : closeAt U (laterConfig q) ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hne⟩ = false := ite_eq_left ht
        exact Bool.false_ne_true (hf.symm.trans hbit)
      rw [Auxiliary57.closeAt_exterior U _ haU hbU hne] at hbit
      change q.1 _ || q.2 _ = true at hbit
      rcases Bool.or_eq_true_iff.mp hbit with hs | ht
      · have haC := atom_connected hB haB haB
        have hbB : b ∈ cluster (closeAt U q.1) a := haC.tail ⟨hne, (Auxiliary57.closeAt_exterior U q.1 haU hbU hne).trans hs⟩
        have hbB' : b ∈ clusterOff U q.1 a := ⟨haU, hbB⟩
        have hmem : b ∈ (B.1 : Set Site) := (Auxiliary93.mem_shape_event haB).mp hB ▸ hbB'
        exact ⟨B, hmem, hB, hp⟩
      · obtain ⟨C, hbC, hC⟩ := atom_exists hfin hbU
        by_cases hBC : B = C
        · exact ⟨B, hBC.symm ▸ hbC, hB, hp⟩
        · exact ⟨C, hbC, hC, hp.tail
            ⟨hBC, ⟨hB, trivial⟩, ⟨hC, trivial⟩, hit_iff_contact.mp ⟨a, haB, b, hbC, hne, ht⟩⟩⟩
  obtain ⟨B, hvB, _, hp⟩ := reach
  obtain ⟨n, p, hi, h0, hlast, ha, hc⟩ := graph_path ⟨hA, trivial⟩ hp
  exact ⟨n, p, hi, h0.symm ▸ huA, hlast.symm ▸ hvB, mem_iInter.mpr fun i => (ha i).1, hc⟩
/-- Expand the expectation of a function of the exterior partition using its finite atoms. -/
theorem exterior_atoms {L : ℕ} {c : ℝ≥0} (hc : (c : ℝ≥0∞) < criticalIntensity L) (H : Finset Site) (f : Set Site → ℝ≥0∞) :
    (∑' C : Shape, (C.1.card : ℝ≥0∞) * percolationMeasure L c (atom H C) * f C.1) = ∫⁻ ω, ∑' C : clustersOff H ω, ((C : Set Site).encard : ℝ≥0∞) * f C
        ∂percolationMeasure L c := by
  let F (C : Set Site) := (C.encard : ℝ≥0∞) * f C
  let F₀ (C : Set Site) := if C.Finite then F C else 0
  calc
    _ = ∑' C : Finset Site, Auxiliary93.shapeProb L c H C * F C := by
      rw [← tsum_subtype_eq_of_support_subset (s := {A : Finset Site | A.Nonempty})]
      · exact tsum_congr fun C => by simp [F, atom, Auxiliary93.shapeProb, mul_left_comm, mul_assoc]
      · intro A hA
        by_contra hn
        have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        simp [he, F] at hA
    _ = ∫⁻ ω, ∑' C : clustersOff H ω, F₀ C ∂percolationMeasure L c := by
      simp_rw [Auxiliary45.tsum_clustersOff_eq_finset H _ F₀ (fun B hB => ite_eq_right hB)]
      simpa only [F₀, Finset.finite_toSet, ite_true, Set.indicator_apply] using (Auxiliary93.shape_lintegral L c H fun C => F C).symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hc] with ω hω
      refine tsum_congr fun C => ?_
      obtain ⟨x, _, hx⟩ := C.2
      have hf := (hω x).subset (cluster_mono (show closeAt H ω ≤ ω from fun e => by
        unfold closeAt
        split_ifs <;> simp) x)
      have hC : (C : Set Site).Finite := hx ▸ hf
      simp only [F₀, hC, ite_true, F]
abbrev last {n : ℕ} (B : Fin (n + 1) → Shape) := B (Fin.last n)
def eligible {n : ℕ} (ok : Bool) (U : Finset Site) (good : Shape → Prop) (u v : Site) (B : Fin (n + 1) → Shape) : Prop :=
  Function.Injective B ∧ Disjoint (pathUnion B) U ∧ u ∈ (B 0).1 ∧ (∀ i : Fin n, good (B i.castSucc)) ∧ if ok then good (last B) ∧ v ∈ (last B).1 else ¬ good (last B)
noncomputable abbrev removed {n : ℕ} (U : Finset Site) (B : Fin (n + 1) → Shape) := U ∪ (pathUnion B \ (last B).1)
noncomputable def tailEvent {n : ℕ} (ok : Bool) (U : Finset Site) (v : Site) (B : Fin (n + 1) → Shape) : Set Sample := if ok then univ else suffix (last B).1 (removed U B) v
theorem atoms_disjoint {n : ℕ} {U : Finset Site} {B : Fin (n + 1) → Shape} {ω : Config} (hB : ω ∈ pathAtoms U B) (hi : Function.Injective B) :
    Pairwise (Function.onFun Disjoint fun i => (B i).1) := fun i j hne => Finset.disjoint_left.mpr fun _ hx hy =>
    hne (hi (atom_same_of_common (mem_iInter.mp hB i) (mem_iInter.mp hB j) hx hy))
theorem union_disjoint {n : ℕ} {U : Finset Site} {B : Fin (n + 1) → Shape} {ω : Config} (hB : ω ∈ pathAtoms U B) : Disjoint (pathUnion B) U := by
  refine Finset.disjoint_left.mpr fun x hx hu => ?_
  obtain ⟨i, hi⟩ := mem_pathUnion.mp hx
  exact Finset.disjoint_left.mp (atom_disjoint (mem_iInter.mp hB i)) hi hu
theorem seed_sprinkle (S : Finset Site) (q : Sample) (e : Bond) (he : q.2 e = true) : seedConfig S (laterConfig q) q.2 e = true := by
  unfold seedConfig
  split_ifs <;> simp [laterConfig, he]
theorem seed_internal_or_disjoint (S A : Finset Site) (q : Sample) (e : Bond) (hA : A = S ∨ Disjoint A S) (he : ∀ z ∈ e.1, z ∈ A) (ho : q.1 e = true) :
    seedConfig S (laterConfig q) q.2 e = true := by
  rcases hA with rfl | hd
  · unfold seedConfig
    split_ifs with ht
    · rfl
    · change (q.1 e || q.2 e) = true
      simp [ho]
  · have h : ¬ ∃ a ∈ S, a ∈ e.1 := fun ⟨a, ha, hae⟩ =>
      Finset.disjoint_left.mp hd (he a hae) ha
    simp [seedConfig, h, laterConfig, ho]
theorem reaches_suffix {n k : ℕ} (hk : k ≤ n) {U : Finset Site} {p : Fin (n + 1) → Shape} {q : Sample} {v : Site} (hi : Function.Injective p)
    (hat : q.1 ∈ pathAtoms U p) (hedge : q.2 ∈ pathContacts p) (hv : v ∈ (last p).1) : q ∈ suffix (p ⟨k, by omega⟩).1 (removed U (p ∘ Fin.castLE (Nat.succ_le_succ hk))) v := by
  let r := p ∘ Fin.castLE (Nat.succ_le_succ hk)
  let S := (last r).1
  let V := removed U r
  let η := seedConfig S (laterConfig q) q.2
  have hd := atoms_disjoint hat hi
  have hout (i : Fin (n + 1)) (hik : k ≤ i.val) : Disjoint (p i).1 V := by
    refine Finset.disjoint_left.mpr fun x hx hxV => ?_
    rcases Finset.mem_union.mp hxV with hxU | hxV
    · exact Finset.disjoint_left.mp (atom_disjoint (mem_iInter.mp hat i)) hx hxU
    · obtain ⟨hxR, hxS⟩ := Finset.mem_sdiff.mp hxV
      obtain ⟨j, hxj⟩ := mem_pathUnion.mp hxR
      have he : Fin.castLE (Nat.succ_le_succ hk) j = i := by
        by_contra hn
        exact Finset.disjoint_left.mp (hd hn) hxj hx
      have hjk : j = Fin.last k := Fin.ext (by
        have hval : j.val = i.val := congrArg Fin.val he
        change j.val = k
        omega)
      rw [hjk] at hxj
      exact hxS hxj
  obtain ⟨a, ha⟩ := (last r).2
  refine ⟨a, ha, ?_⟩
  have reach (j : ℕ) (hj : j ≤ n) (hkj : k ≤ j) :
      ∀ x ∈ (p ⟨j, by omega⟩).1, x ∈ cluster (closeAt V η) a := by
    induction j, hkj using Nat.le_induction with
    | base =>
      intro x hx
      exact atom_connected_restricted (mem_iInter.mp hat ⟨k, by omega⟩) ha hx
        (hout _ le_rfl) fun e he ho => seed_internal_or_disjoint S _ q e (Or.inl rfl) he ho
    | succ j hkj ih =>
      intro x hx
      let i : Fin n := ⟨j, by omega⟩
      obtain ⟨y, hy, z, hz, hn, ho⟩ := hit_iff_contact.mpr (mem_iInter.mp hedge i)
      have hyV := Finset.disjoint_left.mp (hout i.castSucc hkj) hy
      have hzV := Finset.disjoint_left.mp (hout i.succ (show k ≤ j + 1 by omega)) hz
      have hstep := (Auxiliary57.closeAt_exterior V η hyV hzV hn).trans (seed_sprinkle S q _ ho)
      have hS : Disjoint (p i.succ).1 S := hd (by
        intro h
        have := congrArg Fin.val h
        change j + 1 = k at this
        omega)
      exact ((ih (by omega) y hy).tail ⟨hn, hstep⟩).trans (atom_connected_restricted (mem_iInter.mp hat i.succ) hz hx (hout i.succ (show k ≤ j + 1 by omega))
          fun e he ho => seed_internal_or_disjoint S _ q e (Or.inr hS) he ho)
  exact reach n le_rfl hk v hv
theorem path_cover {U : Finset Site} {good : Shape → Prop} {u v : Site} {q : Sample} (hfin : ∀ x, (cluster q.1 x).Finite) (ok : Bool)
    (h : q ∈ if ok then goodJoin U good u v else joined U u v \ goodJoin U good u v) : ∃ n : ℕ, ∃ B : Fin (n + 1) → Shape,
      eligible ok U good u v B ∧ q ∈ (pathAtoms U B ×ˢ pathContacts B) ∩ tailEvent ok U v B := by
  cases ok
  · obtain ⟨hjoin, hbad⟩ := h
    obtain ⟨n, p, hi, hu, hv, hat, hc⟩ := joined_path hfin hjoin
    have hex : ∃ j : ℕ, ∃ hj : j < n + 1, ¬ good (p ⟨j, hj⟩) := by
      by_contra hnone
      apply hbad
      exact good_path_iff.mpr ⟨n, p, hi, hu, hv, fun i => ⟨mem_iInter.mp hat i, by_contra fun h' => hnone ⟨i, i.isLt, h'⟩⟩, hc⟩
    obtain ⟨hk, hlast⟩ := Nat.find_spec hex
    let B := p ∘ Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ hk))
    have hAt : q.1 ∈ pathAtoms U B := mem_iInter.mpr fun i => mem_iInter.mp hat _
    have hCt : q.2 ∈ pathContacts B := mem_iInter.mpr fun i =>
      mem_iInter.mp hc ⟨i, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ hk)⟩
    refine ⟨Nat.find hex, B, ⟨hi.comp (Fin.castLE_injective _), union_disjoint hAt, hu, fun i => by_contra fun h' => (Nat.find_min hex i.isLt) ⟨by omega, h'⟩, hlast⟩,
      ⟨hAt, hCt⟩, reaches_suffix (Nat.le_of_lt_succ hk) hi hat hc hv⟩
  · obtain ⟨n, B, hi, hu, hv, ha, hc⟩ := good_path_iff.mp h
    have hat : q.1 ∈ pathAtoms U B := mem_iInter.mpr fun i => (ha i).1
    exact ⟨n, B, ⟨hi, union_disjoint hat, hu, fun i => (ha _).2, (ha _).2, hv⟩, ⟨hat, hc⟩, mem_univ _⟩
theorem tail_determined {n : ℕ} (ok : Bool) (U : Finset Site) (v : Site) {B : Fin (n + 1) → Shape} (hd : Pairwise (Function.onFun Disjoint fun i => (B i).1)) :
    determined (Sum.inl '' (touching (pathUnion B))ᶜ ∪ Sum.inr '' (pathContactBonds B)ᶜ) (splitSample ⁻¹' tailEvent ok U v B) := by
  cases ok
  · intro f g hag
    have heq : (closeAt (removed U B) (seedConfig (last B).1 (laterConfig (splitSample f)) (splitSample f).2)) = closeAt (removed U B) (seedConfig (last B).1
          (laterConfig (splitSample g)) (splitSample g).2) := by
      funext e
      by_cases hv : e ∈ touching (removed U B)
      · exact (ite_eq_left hv).trans (ite_eq_left hv).symm
      have h₂ : f (.inr e) = g (.inr e) := hag _ (Or.inr ⟨_, fun h => hv (by
        obtain ⟨i, hi⟩ := mem_iUnion.mp h
        obtain ⟨a, ha, _, _, _, hae, _⟩ := hi
        refine ⟨a, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨mem_pathUnion.mpr ⟨_, ha⟩, ?_⟩), hae⟩
        exact Finset.disjoint_left.mp (hd (by
          intro he
          have hv : i.val = n := congrArg Fin.val he
          exact i.isLt.ne hv)) ha), rfl⟩)
      by_cases hl : ∃ x ∈ (last B).1, x ∈ e.1
      · simp [closeAt, seedConfig, hl, show (splitSample f).2 e = (splitSample g).2 e from h₂]
      · have h₁ : f (.inl e) = g (.inl e) := hag _ (Or.inl ⟨_, fun ⟨a, ha, hae⟩ =>
          hv ⟨a, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, fun h => hl ⟨a, h, hae⟩⟩), hae⟩, rfl⟩)
        simp [closeAt, seedConfig, hl, laterConfig, show (splitSample f).1 e = (splitSample g).1 e from h₁, show (splitSample f).2 e = (splitSample g).2 e from h₂]
    change seedReaches _ _ _ ↔ seedReaches _ _ _
    rw [heq]
  · simp [tailEvent, determined]
theorem exposure_le {n : ℕ} (L : ℕ) (hL : 1 ≤ L) {b c : ℝ≥0} (hbc : b ≤ c) (A C : Shape) (B : Fin (n + 1) → Shape) (hd : Disjoint (pathUnion B) (A.1 ∪ C.1)) :
    percolationMeasure L b (atom ∅ A) * percolationMeasure L c (atom ∅ C) * percolationMeasure L b (pathAtoms (A.1 ∪ C.1) B) ≤ percolationMeasure L b (atom ∅ A ∩ pathAtoms ∅ B) *
        percolationMeasure L c (atom (pathUnion B) C) * Auxiliary93.closedFactor L (c - b) (pathUnion B) (C.1 : Set Site) := by
  let H := pathUnion B
  let V := C.1 \ A.1
  have hV : A.1 ∪ V = A.1 ∪ C.1 := Finset.union_sdiff_self_eq_union
  have hA : Disjoint H A.1 := hd.mono_right Finset.subset_union_left
  have hC : Disjoint C.1 H := (hd.mono_right Finset.subset_union_right).symm
  have hprob := pathAtoms_probability_delete L b (B := B) (show Disjoint H (A.1 ∪ V) by rwa [hV])
    (Finset.disjoint_left.mpr fun _ hv ha => (Finset.mem_sdiff.mp hv).2 ha)
  rw [hV] at hprob
  have hz := Auxiliary93.shapeProb_delete hL c hC
  change percolationMeasure L c (atom ∅ C) = Auxiliary93.closedFactor L c C.1 (H : Set Site) * percolationMeasure L c (atom H C) at hz
  have hw : (mergeRate L H V).toReal ≤ (mergeRate L H C.1).toReal := by
    exact ENNReal.toReal_mono (Auxiliary57.mergeRate_lt_top L H C.1).ne (Auxiliary2966.mergeRate_mono L H (by exact_mod_cast Finset.sdiff_subset (s := C.1) (t := A.1)))
  have he : Auxiliary93.closedFactor L c C.1 (H : Set Site) ≤ Auxiliary93.closedFactor L b H (V : Set Site) * Auxiliary93.closedFactor L (c - b) H (C.1 : Set Site) := by
    rw [Auxiliary93.closedFactor, Auxiliary93.closedFactor, Auxiliary93.closedFactor, Auxiliary45.mergeRate_symm L (C.1 : Set Site) H, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, NNReal.coe_sub hbc]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    nlinarith only [mul_le_mul_of_nonneg_left hw (NNReal.coe_nonneg b)]
  rw [hz, joint_atom L b hA, hprob]
  calc
    _ ≤ percolationMeasure L b (atom ∅ A) * ((Auxiliary93.closedFactor L b H (V : Set Site) * Auxiliary93.closedFactor L (c - b) H (C.1 : Set Site)) *
        percolationMeasure L c (atom H C)) * percolationMeasure L b (pathAtoms (A.1 ∪ C.1) B) := by gcongr
    _ = _ := by ac_rfl
theorem shift_mem (shiftShape : Shape → Site → Shape)
    (hS : ∀ (A : Shape) (z : Site), (shiftShape A z).val = A.val.map (Equiv.addRight z).toEmbedding) (A : Shape) (x z : Site) : x + z ∈ (shiftShape A z).1 ↔ x ∈ A.1 := by
  rw [hS, Auxiliary77.mem_shift]
theorem shift_add (shiftShape : Shape → Site → Shape)
    (hS : ∀ (A : Shape) (z : Site), (shiftShape A z).val = A.val.map (Equiv.addRight z).toEmbedding) (A : Shape) (z w : Site) : shiftShape (shiftShape A z) w = shiftShape A (z + w) := by
  apply Subtype.ext
  simp only [hS, Finset.map_map]
  congr 1
  exact Function.Embedding.ext fun x => add_assoc x z w
theorem shift_zero (shiftShape : Shape → Site → Shape)
    (hS : ∀ (A : Shape) (z : Site), (shiftShape A z).val = A.val.map (Equiv.addRight z).toEmbedding) (A : Shape) : shiftShape A 0 = A := by
  apply Subtype.ext
  rw [hS]
  have he : (Equiv.addRight (0 : Site)).toEmbedding = Function.Embedding.refl Site := Function.Embedding.ext fun x => add_zero x
  rw [he, Finset.map_refl]
theorem atom_shift (shiftShape : Shape → Site → Shape)
    (hS : ∀ (A : Shape) (z : Site), (shiftShape A z).val = A.val.map (Equiv.addRight z).toEmbedding) (U : Finset Site) (A : Shape) (ω : Config) (z : Site) :
    shiftConfig z ω ∈ atom (U.map (Equiv.addRight z).toEmbedding) (shiftShape A z) ↔ ω ∈ atom U A := by
  obtain ⟨x, hx⟩ := A.2
  have hz : x + z ∈ (shiftShape A z).1 := (shift_mem shiftShape hS A x z).mpr hx
  simp only [atom, mem_ofPred_eq, Auxiliary93.mem_shape_event hz, Auxiliary93.mem_shape_event hx]
  rw [hS]
  by_cases hu : x ∈ U
  · rw [clusterOff_of_mem hu, clusterOff_of_mem ((Auxiliary77.mem_shift U x z).mpr hu)]
    apply iff_of_false
    · intro h
      exact Set.notMem_empty _ (h.symm ▸ (show x + z ∈ (↑(A.1.map (Equiv.addRight z).toEmbedding) : Set Site) from (Auxiliary77.mem_shift A.1 x z).mpr hx))
    · intro h
      exact Set.notMem_empty _ (h.symm ▸ (show x ∈ (A.1 : Set Site) from hx))
  · rw [clusterOff_of_notMem hu, clusterOff_of_notMem (mt (Auxiliary77.mem_shift U x z).mp hu), Auxiliary77.close_shift, cluster_shiftConfig, Finset.coe_map]
    exact (add_left_injective z).image_injective.eq_iff
theorem contact_shift (shiftShape : Shape → Site → Shape)
    (hS : ∀ (A : Shape) (z : Site), (shiftShape A z).val = A.val.map (Equiv.addRight z).toEmbedding) (A C : Shape) (ω : Config) (z : Site) :
    shiftConfig z ω ∈ contactEvent (shiftShape A z).1 (shiftShape C z).1 ↔ ω ∈ contactEvent A.1 C.1 := by
  rw [← hit_iff_contact, ← hit_iff_contact]
  constructor
  · rintro ⟨x, hx, y, hy, hn, he⟩
    obtain ⟨a, rfl⟩ := (Equiv.addRight z).surjective x
    obtain ⟨b, rfl⟩ := (Equiv.addRight z).surjective y
    have hab : a ≠ b := fun h => hn (congrArg (· + z) h)
    exact ⟨a, (shift_mem shiftShape hS A a z).mp hx, b, (shift_mem shiftShape hS C b z).mp hy, hab,
      (shiftConfig_apply_bondTranslate z ω ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hab⟩).symm.trans (by simpa only [bondTranslate_mk, Equiv.coe_addRight] using he)⟩
  · rintro ⟨a, ha, b, hb, hab, he⟩
    refine ⟨a + z, (shift_mem shiftShape hS A a z).mpr ha, b + z, (shift_mem shiftShape hS C b z).mpr hb, (add_left_injective z).ne hab, ?_⟩
    simpa only [bondTranslate_mk] using (show shiftConfig z ω (bondTranslate z ⟨s(a,b), Sym2.mk_isDiag_iff.not.mpr hab⟩) = true by
        rw [shiftConfig_apply_bondTranslate, he])
theorem good_shift (shiftShape : Shape → Site → Shape)
    (hS : ∀ (A : Shape) (z : Site), (shiftShape A z).val = A.val.map (Equiv.addRight z).toEmbedding) (U : Finset Site) (good : Shape → Prop)
    (hg : ∀ A z, good (shiftShape A z) ↔ good A) (u v z : Site) (q : Sample) : (shiftConfig z q.1, shiftConfig z q.2) ∈
      goodJoin (U.map (Equiv.addRight z).toEmbedding) good (u + z) (v + z) ↔ q ∈ goodJoin U good u v := by
  let shiftEquiv : Shape ≃ Shape := ⟨fun A => shiftShape A z, fun A => shiftShape A (-z),
      fun A => by dsimp only; rw [shift_add shiftShape hS, add_neg_cancel, shift_zero shiftShape hS],
      fun A => by dsimp only; rw [shift_add shiftShape hS, neg_add_cancel, shift_zero shiftShape hS]⟩
  rw [good_path_iff, good_path_iff]
  apply exists_congr
  intro n
  let equiv := Equiv.piCongrRight (fun _ : Fin (n + 1) => shiftEquiv)
  rw [equiv.symm.exists_congr_left]
  apply exists_congr
  intro p
  simp only [Equiv.symm_symm, equiv, Equiv.piCongrRight_apply]
  have hi : Function.Injective ((Equiv.piCongrRight fun _ => shiftEquiv) p) ↔ Function.Injective p := shiftEquiv.injective.of_comp_iff p
  rw [hi]
  have hpath : (Equiv.piCongrRight (fun _ => shiftEquiv)) p = shiftEquiv ∘ p := rfl
  rw [hpath]
  simp only [show (⇑shiftEquiv : Shape → Shape) = (fun A => shiftShape A z) from rfl, Pi.map_apply, Function.comp_apply,
    shift_mem shiftShape hS, atom_shift shiftShape hS, hg, pathContacts, mem_iInter, contact_shift shiftShape hS]
abbrev RootShape := {A : Finset Site // 0 ∈ A}
abbrev rootShape (A : RootShape) : Shape := ⟨A.1, ⟨0, A.2⟩⟩
theorem rooted_occurs (A : RootShape) (ω : Config) : ω ∈ atom ∅ (rootShape A) ↔ cluster ω 0 = (A.1 : Set Site) := by
  have h : closeAt ∅ ω = ω := by funext e; simp [closeAt]
  simp only [atom, mem_ofPred_eq, Auxiliary93.mem_shape_event A.2, clusterOff_of_notMem (Finset.notMem_empty _), h]
abbrev sets {n : ℕ} (A : Shape) (B : Fin (n + 1) → Shape) : Fin (n + 1 + 1) → Set Site := Fin.cons (α := fun _ => Set Site) A.1 (fun i => (B i).1)
noncomputable def path_equiv (ω : Config) (n : ℕ) (hfin : ∀ x, (cluster ω x).Finite) : {p : RootShape × (Fin (n+1) → Shape) // ω ∈
      {_ω : Config | Function.Injective (sets (rootShape p.1) p.2)} ∩ (atom ∅ (rootShape p.1) ∩ pathAtoms ∅ p.2)} ≃ cycleTuples (n+1+1) ω (cluster ω 0) := by
  let I := RootShape × (Fin (n+1) → Shape)
  let E (p : I) := {_ω : Config | Function.Injective (sets (rootShape p.1) p.2)} ∩ (atom ∅ (rootShape p.1) ∩ pathAtoms ∅ p.2)
  have hvalid (p : I) : ω ∈ E p ↔ sets (rootShape p.1) p.2 ∈ cycleTuples (n+1+1) ω (cluster ω 0) := by
    have ha (A : Shape) : (A.1 : Set Site) ∈ clusters ω ↔ ω ∈ atom ∅ A := by
      rw [atom_empty_iff]
      exact ⟨fun ⟨x, hx⟩ => ⟨x, (show x ∈ (A.1 : Set Site) from hx ▸ mem_cluster_self _ _), hx⟩, fun ⟨x, _, hx⟩ => ⟨x, hx⟩⟩
    have hx : (∀ j, sets (rootShape p.1) p.2 j ∈ clusters ω) ↔ (p.1.1 : Set Site) ∈ clusters ω ∧ ∀ i, ((p.2 i).1 : Set Site) ∈ clusters ω := by
      rw [Fin.forall_fin_succ]
      rfl
    simp only [E, cycleTuples, mem_inter_iff, mem_ofPred_eq, pathAtoms, mem_iInter, hx, ha, rooted_occurs, sets, Fin.cons_zero, eq_comm (a := cluster ω 0)]
    tauto
  exact Equiv.ofBijective (fun p => ⟨sets (rootShape p.1.1) p.1.2, (hvalid p.1).mp p.2⟩) (by
      constructor
      · intro p q h
        have hc := congrArg Subtype.val h
        apply Subtype.ext
        exact Prod.ext (Subtype.ext (Finset.coe_injective (congrFun hc 0))) (funext fun i => Subtype.ext (Finset.coe_injective (congrFun hc i.succ)))
      · intro q
        have hf (i) : (q.1 i).Finite := by obtain ⟨x, hx⟩ := q.2.1 i; exact hx ▸ hfin x
        let A : RootShape := ⟨(hf 0).toFinset, (hf 0).mem_toFinset.mpr (q.2.2.2.symm ▸ mem_cluster_self _ _)⟩
        let B (i : Fin (n+1)) : Shape := ⟨(hf i.succ).toFinset, by
          obtain ⟨x, hx⟩ := q.2.1 i.succ
          exact ⟨x, (hf i.succ).mem_toFinset.mpr (hx ▸ mem_cluster_self _ _)⟩⟩
        have h : sets (rootShape A) B = q.1 := funext (Fin.cases (hf 0).coe_toFinset (fun i => (hf i.succ).coe_toFinset))
        exact ⟨⟨(A,B), (hvalid (A,B)).mpr (h.symm ▸ q.2)⟩, Subtype.ext h⟩)
theorem attach_one_shift (L : ℕ) (s : ℝ≥0) (A : Finset Site) (z : Site) : attachRate L s 1 (A.image (· + z)) = attachRate L s 1 A := by
  classical
  have hmem (x : Site) : x + z ∈ A.image (· + z) ↔ x ∈ A := by simp
  let e := (Equiv.addRight z).subtypeEquiv (p := fun x => x ∉ A) (q := fun x => x ∉ A.image (· + z)) (fun x : Site => (not_congr (hmem x)).symm)
  have hm : attachMoment L s (A.image (· + z)) 1 = attachMoment L s A 1 := by
    unfold attachMoment
    rw [← e.tsum_eq]
    refine tsum_congr fun x => ?_
    change ENNReal.ofReal (attachWeight L (A.image (· + z)) ((x : Site) + z)) * offMoment L s (A.image (· + z)) 1 ((x : Site) + z) = _
    rw [Auxiliary276.attachWeight_image, Auxiliary276.offMoment_image]
  simp only [attachRate, hm, Finset.card_image_of_injective _ (add_left_injective z)]

theorem exterior_as_sites (H : Finset Site) (ω : Config) {f : Set Site → ℝ≥0∞} (hf : f ∅ = 0) : (∑' C : clustersOff H ω, ((C : Set Site).encard : ℝ≥0∞) * f C) =
      ∑' x, f (clusterOff H ω x) := by
  rw [← Auxiliary57.tsum_exterior_cluster_partition H ω f]
  trans ∑' x : {x : Site | x ∉ H}, f (clusterOff H ω x)
  · exact tsum_congr fun x => by rw [clusterOff_of_notMem x.2]
  · rw [tsum_subtype {x : Site | x ∉ H} (fun x : Site => f (clusterOff H ω x))]
    exact tsum_congr fun x => by by_cases hx : x ∈ H <;> simp [hx, clusterOff_of_mem, hf]
noncomputable def hitMass (L : ℕ) (b c : ℝ≥0) (S : Shape) (C : Set Site) : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) * (mergeRate L S.1 C).toReal)))
theorem hitMass_mono (L : ℕ) (b c : ℝ≥0) (S : Shape) : Monotone (hitMass L b c S) := by
  intro X Y hXY
  have hm := ENNReal.toReal_mono (Auxiliary57.mergeRate_lt_top L S.1 Y).ne (Auxiliary2966.mergeRate_mono L S.1 hXY)
  unfold hitMass
  gcongr
end Z6.Auxiliary150
