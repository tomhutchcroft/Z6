module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Library
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Combinatorics.TreeWitnesses
public import Z6.Evolution.DeficitPositivityAux
public import Z6.Foundations.TwoPoint.Translation
public import PercLib.Probability.MassTransport
public import Z6.Concentration.TreeConsumersAux

/-!
# Rerooting of pairs and separation of groups
-/

public section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Model

/-- Restriction of a pair function to finite sets, to make it measurable. -/
noncomputable def cut (f : Shape → Shape → ℝ≥0∞) (A B : Shape) : ℝ≥0∞ :=
  if A.Finite ∧ B.Finite then f A B else 0

theorem cut_of_finite (f : Shape → Shape → ℝ≥0∞) {A B : Shape} (hA : A.Finite) (hB : B.Finite) :
    cut f A B = f A B := by simp [cut, hA, hB]

theorem finite_image_add {A : Shape} (v : Pt) : ((· + v) '' A).Finite ↔ A.Finite :=
  Set.finite_image_iff (add_left_injective v).injOn

theorem cut_inv {f : Shape → Shape → ℝ≥0∞}
    (hinv : ∀ A B : Shape, ∀ v : Pt, f ((· + v) '' A) ((· + v) '' B) = f A B) (A B : Shape)
    (v : Pt) : cut f ((· + v) '' A) ((· + v) '' B) = cut f A B := by
  simp only [cut, finite_image_add, hinv]

theorem measurable_cut (f : Shape → Shape → ℝ≥0∞) (x y : Pt) :
    Measurable fun ω : Config => cut f (cluster ω x) (cluster ω y) :=
  Auxiliary45.measurable_pair_of_zero_infinite (cut f)
    (fun A B h => by simp [cut, h]) (fun A B h => by simp [cut, h]) x y

theorem measurableSet_cluster_eq_cluster (x y : Pt) :
    MeasurableSet {ω : Config | cluster ω x = cluster ω y} := by
  have : {ω : Config | cluster ω x = cluster ω y} = {ω | y ∈ cluster ω x} := by
    ext ω
    exact ⟨fun h => by rw [Set.mem_ofPred_eq, h]; exact mem_cluster_self ω y,
      fun h => (cluster_eq_of_mem h).symm⟩
  rw [this]
  exact Bridge.measurable_cluster x (measurableSet_mem y)

theorem size_ne_zero (ω : Config) (x : Pt) : ((cluster ω x).encard : ℝ≥0∞) ≠ 0 := by
  have : (cluster ω x).Nonempty := ⟨x, mem_cluster_self ω x⟩
  simpa using this.ne_empty

theorem size_ne_top {ω : Config} {x : Pt} (h : (cluster ω x).Finite) :
    ((cluster ω x).encard : ℝ≥0∞) ≠ ⊤ := by
  exact_mod_cast Set.encard_ne_top_iff.mpr h

theorem image_encard (A : Shape) (v : Pt) : ((· + v) '' A).encard = A.encard :=
  (add_left_injective v).encard_image A

/-- Source: `tp:root`. -/
theorem pairFlip_aux {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (f : Shape → Shape → ℝ≥0∞)
    (hinv : ∀ A B : Shape, ∀ v : Pt, f ((· + v) '' A) ((· + v) '' B) = f A B) :
    pairMass L β f = pairMass L β (fun B A => f A B) := by
  let H : Shape → Shape → ℝ≥0∞ := cut fun A B =>
    f A B * (A.encard : ℝ≥0∞)⁻¹ * (B.encard : ℝ≥0∞)⁻¹
  have hH : ∀ z A B, H ((· + z) '' A) ((· + z) '' B) = H A B := fun z A B =>
    cut_inv (fun A B v => by simp only [hinv, image_encard]) A B z
  have hHm (x y : Pt) : Measurable fun ω : Config =>
      if cluster ω x = cluster ω y then 0 else H (cluster ω x) (cluster ω y) :=
    Measurable.ite (measurableSet_cluster_eq_cluster x y) measurable_const (measurable_cut _ x y)
  have key (g : Shape → Shape → ℝ≥0∞) (G : Shape → Shape → ℝ≥0∞)
      (hG : ∀ A B : Shape, A.Finite → B.Finite →
        G A B = g A B * (A.encard : ℝ≥0∞)⁻¹ * (B.encard : ℝ≥0∞)⁻¹) :
      pairMass L β g = ∫⁻ ω, ∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * G (cluster ω 0) B.1 ∂percolationMeasure L β := by
    unfold pairMass rootBracket
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_clusters_finite hb] with ω hω
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun B => ?_
    obtain ⟨B, ⟨y, rfl⟩, hne⟩ := B
    change g (cluster ω 0) (cluster ω y) * _ =
      ((cluster ω y).encard : ℝ≥0∞) * G (cluster ω 0) (cluster ω y)
    rw [hG _ _ (hω 0) (hω y), mul_comm (_ : ℝ≥0∞) (_ * _ * _), mul_assoc _ _ (_ : ℝ≥0∞),
      ENNReal.inv_mul_cancel (size_ne_zero ω y) (size_ne_top (hω y)), mul_one]
  rw [key f H (fun A B hA hB => cut_of_finite _ hA hB),
    Auxiliary45.pair_mass_transport H hH hHm L β,
    key (fun B A => f A B) (fun B A => H A B) (fun A B hA hB => by
      simp only [H, cut_of_finite _ hB hA]
      ring)]

/-- Source: `tp:root`. -/
theorem pairCount_aux {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (x : Pt)
    (f : Shape → Shape → ℝ≥0∞)
    (hinv : ∀ A B : Shape, ∀ v : Pt, f ((· + v) '' A) ((· + v) '' B) = f A B) :
    (∫⁻ ω, (if cluster ω 0 = cluster ω x then 0 else f (cluster ω 0) (cluster ω x))
       ∂percolationMeasure L β) =
    rootBracket L β (fun ω A =>
      ∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ A}, shiftCount A B x * f A B) := by
  -- a unit of mass is sent from the root to the uniform label `u`
  let T : Config → Pt → Pt → ℝ≥0∞ := fun ω z u =>
    if u ∈ cluster ω z then
      (if cluster ω u = cluster ω (u + x) then 0 else
        cut (fun A B => f A B * (A.encard : ℝ≥0∞)⁻¹) (cluster ω u) (cluster ω (u + x))) else 0
  have hTm (z u : Pt) : Measurable fun ω => T ω z u :=
    Measurable.ite (Bridge.measurable_cluster z (measurableSet_mem u))
      (Measurable.ite (measurableSet_cluster_eq_cluster _ _) measurable_const
        (measurable_cut _ _ _)) measurable_const
  have hTs (ω : Config) (v z u : Pt) : T (shiftConfig v ω) (v + z) (v + u) = T ω z u := by
    have h1 : v + u ∈ cluster (shiftConfig v ω) (v + z) ↔ u ∈ cluster ω z := by
      rw [add_comm v u, add_comm v z, add_mem_cluster_shiftConfig_iff]
    have h2 : cluster (shiftConfig v ω) (v + u) = (· + v) '' cluster ω u := by
      rw [add_comm v u, cluster_shiftConfig]
    have h3 : cluster (shiftConfig v ω) (v + u + x) = (· + v) '' cluster ω (u + x) := by
      rw [show v + u + x = (u + x) + v by abel, cluster_shiftConfig]
    simp only [T, h1, h2, h3, (add_left_injective v).image_injective.eq_iff]
    rw [cut_inv (fun A B v => by simp only [hinv, image_encard])]
  have hmt := PercLib.Probability.lintegral_mass_transport_add (μ := percolationMeasure L β)
    (fun z ω => shiftConfig z ω) (fun z => measurePreserving_shiftConfig L β z) T hTm hTs
  have hin : (∫⁻ ω, ∑' z, T ω z 0 ∂percolationMeasure L β) =
      ∫⁻ ω, (if cluster ω 0 = cluster ω x then 0 else f (cluster ω 0) (cluster ω x))
        ∂percolationMeasure L β := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_clusters_finite hb] with ω hω
    have h1 (z : Pt) : T ω z 0 = (cluster ω 0).indicator (fun _ =>
        if cluster ω 0 = cluster ω x then 0 else
          f (cluster ω 0) (cluster ω x) * ((cluster ω 0).encard : ℝ≥0∞)⁻¹) z := by
      have hz : (0 : Pt) ∈ cluster ω z ↔ z ∈ cluster ω 0 := mem_cluster_comm ω z 0
      simp only [T, zero_add, cut_of_finite _ (hω 0) (hω x), Set.indicator_apply, hz]
    simp_rw [h1]
    rw [← tsum_subtype (cluster ω 0), ENNReal.tsum_set_const]
    split_ifs with h
    · simp
    · rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (size_ne_zero ω 0) (size_ne_top (hω 0)),
        mul_one]
  rw [← hin, ← hmt]
  unfold rootBracket
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_clusters_finite hb] with ω hω
  have h1 : ∑' u, T ω 0 u = ∑' u : cluster ω 0,
      (if cluster ω 0 = cluster ω (u + x) then 0 else
        f (cluster ω 0) (cluster ω (u + x)) * ((cluster ω 0).encard : ℝ≥0∞)⁻¹) := by
    rw [tsum_subtype (cluster ω 0) (fun u => if cluster ω 0 = cluster ω (u + x) then 0 else
        f (cluster ω 0) (cluster ω (u + x)) * ((cluster ω 0).encard : ℝ≥0∞)⁻¹)]
    refine tsum_congr fun u => ?_
    by_cases hu : u ∈ cluster ω 0
    · simp only [T, hu, ite_true, Set.indicator_of_mem, cluster_eq_of_mem hu,
        cut_of_finite _ (hω 0) (hω (u + x))]
    · simp only [T, hu, ite_false, Set.indicator_of_notMem, not_false_eq_true]
  rw [h1, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  have h2 (B : {B : Shape // B ∈ clusters ω ∧ B ≠ cluster ω 0}) :
      shiftCount (cluster ω 0) B.1 x * f (cluster ω 0) B.1 * ((cluster ω 0).encard : ℝ≥0∞)⁻¹ =
        ∑' u : cluster ω 0, if (u : Pt) + x ∈ B.1 then
          f (cluster ω 0) B.1 * ((cluster ω 0).encard : ℝ≥0∞)⁻¹ else 0 := by
    rw [shiftCount, mul_assoc, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun u => by split_ifs <;> simp
  simp_rw [h2]
  rw [tsum_comm]
  refine tsum_congr fun u => ?_
  have huniq (B : {B : Shape // B ∈ clusters ω ∧ B ≠ cluster ω 0}) (h : (u : Pt) + x ∈ B.1) :
      cluster ω (u + x) = B.1 := by
    obtain ⟨B, ⟨y, rfl⟩, hne⟩ := B
    exact cluster_eq_of_mem h
  by_cases h : cluster ω 0 = cluster ω (u + x)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    symm
    refine tsum_eq_zero_iff.2 fun B => ?_
    split_ifs with hB
    · exact absurd ((huniq B hB).symm.trans h.symm) B.2.2
    · rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    rw [tsum_eq_single ⟨cluster ω (u + x), ⟨_, rfl⟩, fun h' => h h'.symm⟩]
    · simp [mem_cluster_self]
    · intro B hB
      split_ifs with hB'
      · exact absurd (Subtype.ext (huniq B hB').symm) hB
      · rfl

/-- Source: `tp:root`. The proof uses the iterated BK inequality, so holds at all `β`. -/
theorem separateGroups_aux (L : ℕ) (β : ℝ≥0) {n : ℕ} (u : Fin n → Pt)
    (targets : Fin n → Finset Pt) :
    percolationMeasure L β {ω |
      Function.Injective (fun i => cluster ω (u i)) ∧
      ∀ i, (targets i : Shape) ⊆ cluster ω (u i)} ≤
      ∏ i, percolationMeasure L β {ω | (targets i : Shape) ⊆ cluster ω (u i)} := by
  refine (measure_mono ?_).trans (percolationMeasure_disjointFamily_le L β
    (E := fun i => {ω | (targets i : Shape) ⊆ cluster ω (u i)}) ?_ Finset.univ)
  · rintro ω ⟨hinj, hsub⟩
    have hw (i : Fin n) (y : Pt) (hy : y ∈ targets i) :=
      Auxiliary47.connection_witness (U := ∅) (ω := ω) (x := u i) (y := y)
        (by rw [closeAt_empty]; exact hsub i hy)
    simp only [closeAt_empty] at hw
    choose F hF1 hF2 hF3 using hw
    refine ⟨fun i => (targets i).attach.biUnion fun y => F i y.1 y.2, ?_, ?_⟩
    · intro i _ j _ hij
      refine Finset.disjoint_left.2 fun e hi hj => hij (hinj ?_)
      obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.1 hi
      obtain ⟨z, -, hz⟩ := Finset.mem_biUnion.1 hj
      have he := Sym2.out_fst_mem e.1
      exact (cluster_eq_of_mem (hF3 i y.1 y.2 e hy _ he)).symm.trans
        (cluster_eq_of_mem (hF3 j z.1 z.2 e hz _ he))
    · intro i _
      refine ⟨fun e he => ?_, fun η hη y hy => ?_⟩
      · obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.1 he
        exact hF1 i y.1 y.2 e hy
      · exact hF2 i y hy η fun e he => hη e
          (Finset.mem_biUnion.2 ⟨⟨y, hy⟩, Finset.mem_attach _ _, he⟩)
  · intro i ω ω' hle h y hy
    exact isUpperSet_connection (u i) y hle (h hy)

end Z6.TwoPoint.Model
end
