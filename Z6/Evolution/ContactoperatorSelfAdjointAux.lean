module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.RootedLaw
import Z6.Foundations.TreeGraphBounds
import PercLib.Probability.MassTransport

/-! # Contact operator and the symmetric contact pair -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary45
theorem mergeRate_symm (L : ℕ) (A B : Set (Fin 6 → ℤ)) :
    mergeRate L A B = mergeRate L B A := by
  unfold mergeRate
  rw [tsum_comm]
  refine tsum_congr fun b => tsum_congr fun a => ?_
  rw [← Bridge.interaction_neg L ((a : Fin 6 → ℤ) - b)]
  congr 1
  abel
theorem mergeRate_shift (L : ℕ) (A B : Set (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) :
    mergeRate L ((· + x) '' A) ((· + x) '' B) = mergeRate L A B := by
  unfold mergeRate
  rw [tsum_image (fun a : Fin 6 → ℤ =>
    ∑' b : (· + x) '' B,
      ENNReal.ofReal (interaction L (b - a)))
    (add_left_injective x).injOn]
  refine tsum_congr fun a => ?_
  rw [tsum_image (fun b : Fin 6 → ℤ =>
    ENNReal.ofReal (interaction L (b - (a + x))))
    (add_left_injective x).injOn]
  simp only [add_sub_add_right_eq_sub]
theorem pairMark_shift (θ : UnitAddTorus (Fin 6))
    (f g : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      f ((· + x) '' A) = mFourier x θ * f A)
    (hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)),
      g ((· + x) '' A) = mFourier x θ * g A)
    (x : Fin 6 → ℤ) (A B : Set (Fin 6 → ℤ)) :
    conj (f ((· + x) '' A)) * g ((· + x) '' B) = conj (f A) * g B := by
  rw [hf, hg, map_mul, mul_mul_mul_comm]
  have h : conj (mFourier x θ) * mFourier x θ = 1 := by
    rw [← mFourier_neg, ← mFourier_add, neg_add_cancel, mFourier_zero]
    rfl
  rw [h, one_mul]

def clusterMemberEquiv (ω : Bond → Bool) :
    (Σ C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω}, C.1) ≃ (Fin 6 → ℤ) where
  toFun p := p.2.1
  invFun y := ⟨⟨cluster ω y, ⟨y, rfl⟩⟩, ⟨y, mem_cluster_self ω y⟩⟩
  left_inv p := by
    rcases p with ⟨⟨C, hC⟩, ⟨y, hy⟩⟩
    have hCy : cluster ω y = C := by
      rcases hC with ⟨x, rfl⟩
      exact cluster_eq_of_mem hy
    cases hCy
    rfl
  right_inv _ := rfl
theorem tsum_cluster_partition (ω : Bond → Bool)
    (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    (∑' y : Fin 6 → ℤ, F (cluster ω y)) =
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω},
        ((C.1.encard : ℝ≥0∞) * F C.1) := by
  calc
    (∑' y : Fin 6 → ℤ, F (cluster ω y)) =
        ∑' p : Σ C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω}, C.1,
          F (cluster ω p.2.1) :=
      ((clusterMemberEquiv ω).tsum_eq (fun y => F (cluster ω y))).symm
    _ = ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω},
          ∑' y : C.1, F C.1 := by
      rw [tsum_sigma']
      refine tsum_congr fun C => tsum_congr fun y => ?_
      rcases C with ⟨C, ⟨x, rfl⟩⟩
      exact congrArg F (cluster_eq_of_mem y.2)
    _ = _ := by
      refine tsum_congr fun C => ?_
      exact ENNReal.tsum_set_const C.1 (F C.1)

def neqClusterEquiv (ω : Bond → Bool) (A : Set (Fin 6 → ℤ)) :
    {C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω} // C.1 ≠ A} ≃
      {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A} where
  toFun C := ⟨C.1.1, C.1.2, C.2⟩
  invFun C := ⟨⟨C.1, C.2.1⟩, C.2.2⟩
  left_inv C := by cases C; rfl
  right_inv C := by cases C; rfl
theorem tsum_cluster_partition_except (ω : Bond → Bool)
    (A : Set (Fin 6 → ℤ)) (H : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    (∑' y : Fin 6 → ℤ, if cluster ω y = A then 0 else H (cluster ω y)) =
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (C.1.encard : ℝ≥0∞) * H C.1 := by
  let S : Set {C : Set (Fin 6 → ℤ) // C ∈ clusters ω} := {C | C.1 ≠ A}
  calc
    (∑' y : Fin 6 → ℤ, if cluster ω y = A then 0 else H (cluster ω y)) =
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω},
        (C.1.encard : ℝ≥0∞) * (if C.1 = A then 0 else H C.1) :=
      tsum_cluster_partition ω (fun C => if C = A then 0 else H C)
    (∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω},
      (C.1.encard : ℝ≥0∞) * (if C.1 = A then 0 else H C.1)) =
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω},
        S.indicator (fun C => (C.1.encard : ℝ≥0∞) * H C.1) C := by
      refine tsum_congr fun C => ?_
      by_cases h : C.1 = A <;> simp [S, h]
    _ = ∑' C : S, (C.1.1.encard : ℝ≥0∞) * H C.1.1 := by
      exact (tsum_subtype S (fun C => (C.1.encard : ℝ≥0∞) * H C.1)).symm
    _ = _ := by
      exact (neqClusterEquiv ω A).tsum_eq
        (fun C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A} =>
          (C.1.encard : ℝ≥0∞) * H C.1)
theorem pair_mass_transport
    (H : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hH : ∀ z A B, H ((· + z) '' A) ((· + z) '' B) = H A B)
    (hHm : ∀ x y : Fin 6 → ℤ,
      Measurable fun ω : Bond → Bool =>
        if cluster ω x = cluster ω y then 0 else H (cluster ω x) (cluster ω y))
    (L : ℕ) (β : ℝ≥0) :
    (∫⁻ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * H (cluster ω 0) B.1 ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' A : {A : Set (Fin 6 → ℤ) // A ∈ clusters ω ∧ A ≠ cluster ω 0},
        (A.1.encard : ℝ≥0∞) * H A.1 (cluster ω 0) ∂percolationMeasure L β := by
  let t : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ :=
    fun ω x y => if cluster ω x = cluster ω y then 0 else H (cluster ω x) (cluster ω y)
  have hinv : ∀ ω z x y, t (shiftConfig z ω) (z + x) (z + y) = t ω x y := by
    intro ω z x y
    have hi : Function.Injective (fun a : Fin 6 → ℤ => a + z) := fun _ _ h =>
      add_right_cancel h
    have heq : (cluster (shiftConfig z ω) (z + x) =
        cluster (shiftConfig z ω) (z + y)) ↔ cluster ω x = cluster ω y := by
      simp only [add_comm z, cluster_shiftConfig]
      exact hi.image_injective.eq_iff
    simp only [t, heq]
    by_cases hxy : cluster ω x = cluster ω y
    · simp only [hxy, ite_true]
    · simp only [hxy, ite_false]
      rw [show z + x = x + z by abel, show z + y = y + z by abel,
        cluster_shiftConfig, cluster_shiftConfig, hH]
  have h := PercLib.Probability.lintegral_mass_transport_add
    (fun z ω => shiftConfig z ω)
    (fun z => measurePreserving_shiftConfig L β z) t hHm hinv
  have hout (ω : Bond → Bool) :
      (∑' y, t ω 0 y) =
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
          (B.1.encard : ℝ≥0∞) * H (cluster ω 0) B.1 := by
    calc
      (∑' y, t ω 0 y) =
          ∑' y, if cluster ω y = cluster ω 0 then 0 else H (cluster ω 0) (cluster ω y) := by
        refine tsum_congr fun y => ?_
        dsimp only [t]
        by_cases h : cluster ω 0 = cluster ω y
        · simp only [h, ite_true]
        · have hs : cluster ω y ≠ cluster ω 0 := fun h' => h h'.symm
          simp only [h, hs, ite_false]
      _ = _ := tsum_cluster_partition_except ω (cluster ω 0) (H (cluster ω 0))
  have hin (ω : Bond → Bool) :
      (∑' x, t ω x 0) =
        ∑' A : {A : Set (Fin 6 → ℤ) // A ∈ clusters ω ∧ A ≠ cluster ω 0},
          (A.1.encard : ℝ≥0∞) * H A.1 (cluster ω 0) :=
    tsum_cluster_partition_except ω (cluster ω 0) (fun A => H A (cluster ω 0))
  calc
    (∫⁻ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * H (cluster ω 0) B.1 ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' y, t ω 0 y ∂percolationMeasure L β := by
        apply lintegral_congr
        intro ω
        exact (hout ω).symm
    _ = ∫⁻ ω, ∑' x, t ω x 0 ∂percolationMeasure L β := h
    _ = _ := by
      apply lintegral_congr
      intro ω
      exact hin ω
theorem cluster_disjoint_of_root_cluster_eq (ω : Bond → Bool)
    (A : Finset (Fin 6 → ℤ)) (hA : cluster ω 0 = (A : Set (Fin 6 → ℤ)))
    {y : Fin 6 → ℤ} (hy : y ∉ A) {z : Fin 6 → ℤ}
    (hz : z ∈ cluster ω y) : z ∉ A := by
  intro hzA
  have hz0 : z ∈ cluster ω 0 := hA.symm ▸ hzA
  have hzy := cluster_eq_of_mem hz
  have hz0' := cluster_eq_of_mem hz0
  have hy0 : y ∈ cluster ω 0 := by
    rw [← hz0', hzy]
    exact mem_cluster_self ω y
  rw [hA] at hy0
  exact hy (Finset.mem_coe.mp hy0)
theorem cluster_closeAt_eq_of_root_cluster_eq (ω : Bond → Bool)
    (A : Finset (Fin 6 → ℤ)) (hA : cluster ω 0 = (A : Set (Fin 6 → ℤ)))
    {y : Fin 6 → ℤ} (hy : y ∉ A) :
    cluster (closeAt A ω) y = cluster ω y := by
  apply Set.Subset.antisymm
  · intro z hz
    exact isUpperSet_connection y z (Auxiliary13.closeAt_le A ω) hz
  · intro z hz
    have hdisj : ∀ u ∈ cluster ω y, u ∉ A :=
      fun u hu => cluster_disjoint_of_root_cluster_eq ω A hA hy hu
    change Relation.ReflTransGen _ y z at hz ⊢
    induction hz with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hpath hedge ih =>
      obtain ⟨hne, hopen⟩ := hedge
      have hb : b ∉ A := hdisj b hpath
      have hc : c ∉ A := hdisj c (Relation.ReflTransGen.tail hpath ⟨hne, hopen⟩)
      refine Relation.ReflTransGen.tail ih ⟨hne, ?_⟩
      unfold closeAt
      rw [ite_eq_right]
      · exact hopen
      · rintro ⟨u, hu, humem⟩
        rcases Sym2.mem_iff.mp humem with rfl | rfl
        · exact hb hu
        · exact hc hu
theorem clustersOff_eq_of_root_cluster_eq (ω : Bond → Bool)
    (A : Finset (Fin 6 → ℤ)) (hA : cluster ω 0 = (A : Set (Fin 6 → ℤ))) :
    clustersOff A ω =
      {B : Set (Fin 6 → ℤ) | B ∈ clusters ω ∧ B ≠ (A : Set (Fin 6 → ℤ))} := by
  ext B
  constructor
  · rintro ⟨x, hx, rfl⟩
    have heq := cluster_closeAt_eq_of_root_cluster_eq ω A hA hx
    refine ⟨⟨x, heq.symm⟩, ?_⟩
    intro h
    have hself : x ∈ cluster (closeAt A ω) x := mem_cluster_self _ _
    exact hx (Finset.mem_coe.mp (h ▸ hself))
  · rintro ⟨⟨x, rfl⟩, hne⟩
    have hx : x ∉ A := by
      intro hx
      have hx0 : x ∈ cluster ω 0 := hA.symm ▸ (Finset.mem_coe.mpr hx)
      exact hne ((cluster_eq_of_mem hx0).trans hA)
    refine ⟨x, hx, ?_⟩
    exact (cluster_closeAt_eq_of_root_cluster_eq ω A hA hx).symm
private theorem closeAt_idem (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) :
    closeAt A (closeAt A ω) = closeAt A ω := by
  funext e
  simp only [closeAt]
  split_ifs <;> rfl
theorem clustersOff_closeAt (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) :
    clustersOff A (closeAt A ω) = clustersOff A ω := by
  ext B
  simp only [clustersOff, Set.mem_ofPred_eq, closeAt_idem]
theorem measurableSet_mem_clustersOff (A : Finset (Fin 6 → ℤ))
    (B : Set (Fin 6 → ℤ)) :
    MeasurableSet {ω : Bond → Bool | B ∈ clustersOff A ω} := by
  have h (x : Fin 6 → ℤ) :
      MeasurableSet {ω : Bond → Bool | x ∉ A ∧ B = cluster (closeAt A ω) x} := by
    by_cases hx : x ∉ A
    · have hm := (measurableSet_cluster_eq x B).preimage (measurable_closeAt A)
      convert hm using 1
      ext ω
      simp [hx, eq_comm]
    · have he : {ω : Bond → Bool | x ∉ A ∧ B = cluster (closeAt A ω) x} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, hx, false_and, Set.mem_empty_iff_false]
      rw [he]
      exact MeasurableSet.empty
  have hu : MeasurableSet (⋃ x : Fin 6 → ℤ,
      {ω : Bond → Bool | x ∉ A ∧ B = cluster (closeAt A ω) x}) :=
    MeasurableSet.iUnion h
  convert hu using 1
  ext ω
  simp only [Set.mem_ofPred_eq, clustersOff, Set.mem_iUnion]

/-- The discrete measurable structure on an optional finite cluster; the only such instance in the project. -/
instance instMeasurableSpaceOptionFinsetP45 : MeasurableSpace (Option (Finset (Fin 6 → ℤ))) := ⊤

noncomputable def finiteCluster (x : Fin 6 → ℤ) (ω : Bond → Bool) :
    Option (Finset (Fin 6 → ℤ)) :=
  open Classical in if h : (cluster ω x).Finite then some h.toFinset else none
theorem measurable_finiteCluster (x : Fin 6 → ℤ) : Measurable (finiteCluster x) := by
  have hfin : MeasurableSet {ω : Bond → Bool | (cluster ω x).Finite} := by
    have heq : {ω : Bond → Bool | (cluster ω x).Finite} =
        ⋃ A : Finset (Fin 6 → ℤ), {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} := by
      ext ω
      constructor
      · intro h
        exact Set.mem_iUnion.mpr ⟨h.toFinset, by simp⟩
      · intro h
        obtain ⟨A, hA⟩ := Set.mem_iUnion.mp h
        change cluster ω x = (A : Set (Fin 6 → ℤ)) at hA
        change (cluster ω x).Finite
        rw [hA]
        exact A.finite_toSet
    rw [heq]
    exact MeasurableSet.iUnion fun A => measurableSet_cluster_eq x A
  have hsingle (v : Option (Finset (Fin 6 → ℤ))) :
      MeasurableSet {ω : Bond → Bool | finiteCluster x ω = v} := by
    cases v with
    | none =>
      have heq : {ω : Bond → Bool | finiteCluster x ω = none} =
          {ω | (cluster ω x).Finite}ᶜ := by
        ext ω
        simp [finiteCluster]
      rw [heq]
      exact hfin.compl
    | some A =>
      have heq : {ω : Bond → Bool | finiteCluster x ω = some A} =
          {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} := by
        ext ω
        by_cases hf : (cluster ω x).Finite
        · simp only [Set.mem_ofPred_eq, finiteCluster, dite_eq_left hf, Option.some.injEq]
          constructor
          · intro h
            have h' := congrArg (fun B : Finset (Fin 6 → ℤ) => (B : Set (Fin 6 → ℤ))) h
            simpa only [hf.coe_toFinset] using h'
          · intro h
            apply Finset.coe_inj.mp
            rw [hf.coe_toFinset]
            exact h
        · have hne : cluster ω x ≠ (A : Set (Fin 6 → ℤ)) := by
            intro h
            apply hf
            rw [h]
            exact A.finite_toSet
          simp [finiteCluster, hf, hne]
      rw [heq]
      exact measurableSet_cluster_eq x A
  intro s _
  have heq : finiteCluster x ⁻¹' s =
      ⋃ v ∈ s, {ω : Bond → Bool | finiteCluster x ω = v} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨finiteCluster x ω, h, rfl⟩,
      fun ⟨v, hv, heq⟩ => heq ▸ hv⟩
  rw [heq]
  exact MeasurableSet.biUnion s.to_countable fun v _ => hsingle v
theorem measurable_pair_of_zero_infinite {R : Type*} [MeasurableSpace R] [Zero R]
    (H : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → R)
    (hA : ∀ A B, ¬A.Finite → H A B = 0)
    (hB : ∀ A B, ¬B.Finite → H A B = 0)
    (x y : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => H (cluster ω x) (cluster ω y) := by
  let F : Option (Finset (Fin 6 → ℤ)) → Option (Finset (Fin 6 → ℤ)) → R :=
    fun a b => match a, b with
      | some A, some B => H (A : Set (Fin 6 → ℤ)) (B : Set (Fin 6 → ℤ))
      | _, _ => 0
  have heq : (fun ω : Bond → Bool => H (cluster ω x) (cluster ω y)) =
      fun ω => F (finiteCluster x ω) (finiteCluster y ω) := by
    funext ω
    by_cases hx : (cluster ω x).Finite
    · by_cases hy : (cluster ω y).Finite
      · simp [F, finiteCluster, hx, hy]
      · simp [F, finiteCluster, hx, hy, hB _ _ hy]
    · simp [F, finiteCluster, hx, hA _ _ hx]
  rw [heq]
  exact (measurable_of_countable (fun p : Option (Finset (Fin 6 → ℤ)) ×
    Option (Finset (Fin 6 → ℤ)) => F p.1 p.2)).comp
      ((measurable_finiteCluster x).prodMk (measurable_finiteCluster y))

noncomputable def finsetFiniteEquiv :
    Finset (Fin 6 → ℤ) ≃ {B : Set (Fin 6 → ℤ) // B.Finite} where
  toFun B := ⟨(B : Set (Fin 6 → ℤ)), B.finite_toSet⟩
  invFun B := B.2.toFinset
  left_inv B := by simp
  right_inv B := by
    apply Subtype.ext
    simp
theorem tsum_clustersOff_eq_finset (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool)
    (H : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hH : ∀ B, ¬B.Finite → H B = 0) :
    (∑' B : clustersOff A ω, H B.1) =
      ∑' B : Finset (Fin 6 → ℤ),
        (clustersOff A ω).indicator H (B : Set (Fin 6 → ℤ)) := by
  classical
  let S := clustersOff A ω
  calc
    (∑' B : S, H B.1) = ∑' B : Set (Fin 6 → ℤ), S.indicator H B :=
      tsum_subtype S H
    _ = ∑' B : {B : Set (Fin 6 → ℤ) // B.Finite}, S.indicator H B.1 := by
      calc
        (∑' B : Set (Fin 6 → ℤ), S.indicator H B) =
          ∑' B : Set (Fin 6 → ℤ),
            ({B | B.Finite} : Set (Set (Fin 6 → ℤ))).indicator (S.indicator H) B := by
          refine tsum_congr fun B => ?_
          by_cases hfin : B.Finite
          · simp [hfin]
          · simp [hfin, hH B hfin, Set.indicator_apply]
        _ = _ := (tsum_subtype {B : Set (Fin 6 → ℤ) | B.Finite} (S.indicator H)).symm
    _ = ∑' B : Finset (Fin 6 → ℤ), S.indicator H (B : Set (Fin 6 → ℤ)) := by
      calc
        _ = ∑' B : Finset (Fin 6 → ℤ), S.indicator H (finsetFiniteEquiv B).1 :=
          (finsetFiniteEquiv.tsum_eq
            (fun B : {B : Set (Fin 6 → ℤ) // B.Finite} => S.indicator H B.1)).symm
        _ = _ := by
          refine tsum_congr fun B => ?_
          rfl
    _ = _ := rfl
theorem measurable_tsum_clustersOff (A : Finset (Fin 6 → ℤ))
    (H : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hH : ∀ B, ¬B.Finite → H B = 0) :
    Measurable fun ω : Bond → Bool => ∑' B : clustersOff A ω, H B.1 := by
  classical
  have heq : (fun ω : Bond → Bool => ∑' B : clustersOff A ω, H B.1) =
      fun ω => ∑' B : Finset (Fin 6 → ℤ),
        (clustersOff A ω).indicator H (B : Set (Fin 6 → ℤ)) := by
    funext ω
    exact tsum_clustersOff_eq_finset A ω H hH
  rw [heq]
  exact Measurable.tsum fun B =>
    measurable_const.indicator (measurableSet_mem_clustersOff A B)
theorem integral_cluster_event_closeAt
    (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ)
    (hindep : ∀ E : Set (Bond → Bool), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩
        closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (F : (Bond → Bool) → ℂ) (hF : Measurable F) :
    ∫ ω in {ω | cluster ω x = (A : Set (Fin 6 → ℤ))}, F (closeAt A ω)
        ∂percolationMeasure L β =
      (percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))}).toReal *
        ∫ ω, F (closeAt A ω) ∂percolationMeasure L β := by
  let μ := percolationMeasure L β
  let S : Set (Bond → Bool) := {ω | cluster ω x = (A : Set (Fin 6 → ℤ))}
  have hS : MeasurableSet S := measurableSet_cluster_eq x _
  have hm : (μ.restrict S).map (closeAt A) = μ S • μ.map (closeAt A) := by
    ext E hE
    rw [Measure.map_apply (measurable_closeAt A) hE,
      Measure.restrict_apply (hE.preimage (measurable_closeAt A)),
      smul_apply, Measure.map_apply (measurable_closeAt A) hE]
    simpa only [μ, S, Set.inter_comm, smul_eq_mul] using hindep E hE
  calc
    ∫ ω in S, F (closeAt A ω) ∂μ = ∫ η, F η ∂((μ.restrict S).map (closeAt A)) := by
      rw [integral_map (measurable_closeAt A).aemeasurable hF.aestronglyMeasurable]
    _ = (μ S).toReal * ∫ η, F η ∂(μ.map (closeAt A)) := by
      rw [hm, integral_smul_measure, Complex.real_smul]
    _ = (μ S).toReal * ∫ ω, F (closeAt A ω) ∂μ := by
      rw [integral_map (measurable_closeAt A).aemeasurable hF.aestronglyMeasurable]
theorem flowG_pos_of_attachment_mean {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    0 < flowG L β := by
  have hnonneg : 0 ≤ flowG L β := by
    apply flowG_nonneg
    simpa only [ENNReal.ofReal_coe_nnreal] using hβ
  apply lt_of_le_of_ne hnonneg
  intro hG
  have hrate : attachRate L β 1 = fun _ => 0 := by
    funext A
    rw [attachRate, ← hG]
    simp
  simp [hrate, finLift, volumeBiasedReal] at hmean
theorem offMoment_one_le_susceptibility (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) (hx : x ∉ A) :
    offMoment L β A 1 x ≤ susceptibility L β := by
  simp only [offMoment, pow_one, clusterOff_of_notMem hx]
  calc
    _ ≤ ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      apply ENat.toENNReal_le.mpr
      apply encard_le_encard
      intro y hy
      exact isUpperSet_connection x y (Auxiliary13.closeAt_le A ω) hy
    _ = _ := by
      have h := lintegral_cluster_add L β 0 x (fun s => (s.encard : ℝ≥0∞))
      simpa only [zero_add, (add_left_injective x).encard_image, susceptibility] using h
theorem attachMoment_one_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) :
    attachMoment L β A 1 ≤ A.card * susceptibility L β := by
  have hrow (a : Fin 6 → ℤ) :
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L (x - a)) = 1 := by
    calc
      _ = ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L x) :=
        (Equiv.subRight a).tsum_eq _
      _ = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
        simp
  calc
    _ ≤ ∑' x : {x : Fin 6 → ℤ // x ∉ A},
        ENNReal.ofReal (attachWeight L A x) * susceptibility L β :=
      tsum_le_tsum fun x => mul_le_mul_right
        (offMoment_one_le_susceptibility L β A x x.property) _
    _ ≤ ∑' x : Fin 6 → ℤ,
        ENNReal.ofReal (attachWeight L A x) * susceptibility L β :=
      tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun x : Fin 6 → ℤ => x ∉ A))
        (fun x => ENNReal.ofReal (attachWeight L A x) * susceptibility L β)
    _ = _ := by
      rw [ENNReal.tsum_mul_right]
      congr 1
      simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Bridge.interaction_nonneg L _),
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
        hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
theorem attachRate_one_le_inv_flowG {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (A : Finset (Fin 6 → ℤ)) :
    attachRate L β 1 A ≤ (flowG L β)⁻¹ := by
  have hχ : 0 < chiReal L β :=
    chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have htop : (A.card : ℝ≥0∞) * susceptibility L β < ⊤ := by
    exact ENNReal.mul_lt_top (by simp) (susceptibility_lt_top hβ)
  have hnum : (attachMoment L β A 1).toReal ≤ (A.card : ℝ) * chiReal L β := by
    have h := ENNReal.toReal_mono htop.ne (attachMoment_one_le hL β A)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, chiReal_coe] using h
  by_cases hA : A.card = 0
  · simp [attachRate, hA, le_of_lt (inv_pos.mpr hG)]
  · have hcard : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA
    have hden : 0 < flowG L β * (A.card : ℝ) * chiReal L β :=
      mul_pos (mul_pos hG hcard) hχ
    rw [attachRate, volumeMoment_one, ← chiReal_coe]
    apply (div_le_iff₀ hden).mpr
    calc
      (attachMoment L β A 1).toReal ≤ (A.card : ℝ) * chiReal L β := hnum
      _ = (flowG L β)⁻¹ * (flowG L β * (A.card : ℝ) * chiReal L β) := by
        field_simp
theorem finLift_attachRate_one_bounds {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (K : Set (Fin 6 → ℤ)) :
    0 ≤ finLift (attachRate L β 1) K ∧
      finLift (attachRate L β 1) K ≤ (flowG L β)⁻¹ := by
  by_cases hK : K.Finite
  · simp only [finLift, dite_eq_left hK]
    constructor
    · unfold attachRate
      positivity
    · exact attachRate_one_le_inv_flowG hL hβ hG hK.toFinset
  · simp [finLift, hK, le_of_lt (inv_pos.mpr hG)]

noncomputable def pairTerm (L : ℕ)
    (f g : Set (Fin 6 → ℤ) → ℂ) (A B : Set (Fin 6 → ℤ)) : ℂ :=
  (((A.encard : ℝ≥0∞).toReal : ℂ) *
      (((B.encard : ℝ≥0∞).toReal : ℂ)) *
      ((mergeRate L A B).toReal : ℂ)) * (conj (f A) * g B)
theorem pairTerm_eq (L : ℕ) (f g : Set (Fin 6 → ℤ) → ℂ)
    (A B : Set (Fin 6 → ℤ)) :
    pairTerm L f g A B =
      (((A.encard : ℝ≥0∞).toReal : ℂ) *
        (((B.encard : ℝ≥0∞).toReal : ℂ)) *
        ((mergeRate L A B).toReal : ℂ)) * (conj (f A) * g B) := rfl
theorem pairTerm_eq_zero_of_infinite_second (L : ℕ)
    (f g : Set (Fin 6 → ℤ) → ℂ) (A B : Set (Fin 6 → ℤ))
    (hB : ¬B.Finite) : pairTerm L f g A B = 0 := by
  have htop : B.encard = ⊤ := Set.encard_eq_top_iff.mpr hB
  simp [pairTerm, htop]
theorem ae_all_clusters_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, ∀ x : Fin 6 → ℤ, (cluster ω x).Finite := by
  rw [ae_all_iff]
  intro x
  have hm : Measurable (fun ω : Bond → Bool => ((cluster ω x).encard : ℝ≥0∞)) :=
    Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)
  have hc : (∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞)
      ∂percolationMeasure L β) = susceptibility L β := by
    have h := lintegral_cluster_add L β 0 x (fun C => (C.encard : ℝ≥0∞))
    simpa only [zero_add, (add_left_injective x).encard_image, susceptibility] using h
  filter_upwards [ae_lt_top' hm.aemeasurable (hc ▸ (susceptibility_lt_top hβ).ne)]
    with ω hω
  exact Set.encard_ne_top_iff.mp (by exact_mod_cast hω.ne)
theorem aemeasurable_pair_row {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (H : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    AEMeasurable (fun ω : Bond → Bool =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        H (cluster ω 0) B.1) (percolationMeasure L β) := by
  classical
  let Q (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : ℝ≥0∞ :=
    ∑' B : clustersOff A ω, if B.1.Finite then H (A : Set (Fin 6 → ℤ)) B.1 else 0
  have hQ (A : Finset (Fin 6 → ℤ)) : Measurable (Q A) := by
    exact measurable_tsum_clustersOff A
      (fun B => if B.Finite then H (A : Set (Fin 6 → ℤ)) B else 0)
      (fun B hB => by simp [hB])
  have heq : (fun ω : Bond → Bool =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        H (cluster ω 0) B.1) =ᵐ[percolationMeasure L β]
      fun ω => ∑' A : Finset (Fin 6 → ℤ),
        {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator (Q A) ω := by
    filter_upwards [ae_encard_cluster_ne_top hβ, ae_all_clusters_finite hβ]
      with ω hfin hall
    have hf : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hfin (by rw [htop]; rfl)
    rw [tsum_eq_single hf.toFinset]
    · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, Set.Finite.coe_toFinset])]
      simp only [Q]
      rw [clustersOff_eq_of_root_cluster_eq ω hf.toFinset (by simp)]
      have hcoef : ((hf.toFinset : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) =
          cluster ω 0 := hf.coe_toFinset
      rw [hcoef]
      apply tsum_congr
      intro B
      have hB : B.1.Finite := by
        obtain ⟨x, hx⟩ := B.2.1
        rw [← hx]
        exact hall x
      rw [ite_eq_left hB]
    · intro A hA
      refine Set.indicator_of_notMem (fun h => hA ?_) _
      simp only [Set.mem_ofPred_eq] at h
      rw [← Finset.coe_inj, Set.Finite.coe_toFinset, h]
  exact (Measurable.tsum fun A => (hQ A).indicator (measurableSet_cluster_eq 0 _)).aemeasurable.congr
    heq.symm

theorem lintegral_pair_row_eq_rootBracket
    {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    (∫⁻ ω, ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) *
        F (cluster ω 0) B.1 ∂percolationMeasure L β) =
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          ((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1) *
            F A B.1) := by
  unfold rootBracket
  apply lintegral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
  have hzero : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  change _ = (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    (((cluster ω 0).encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) *
      mergeRate L (cluster ω 0) B.1) * F (cluster ω 0) B.1) /
      ((cluster ω 0).encard : ℝ≥0∞)
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro B
  calc
    (B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1 * F (cluster ω 0) B.1 =
        (((cluster ω 0).encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) *
          mergeRate L (cluster ω 0) B.1) * F (cluster ω 0) B.1 *
            ((cluster ω 0).encard : ℝ≥0∞)⁻¹ := by
      calc
        _ = ((cluster ω 0).encard : ℝ≥0∞) *
            ((cluster ω 0).encard : ℝ≥0∞)⁻¹ *
            ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1 *
              F (cluster ω 0) B.1) := by
            rw [ENNReal.mul_inv_cancel hzero hfin, one_mul]
        _ = _ := by ac_rfl

theorem rootBracket_pair_add {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    rootBracket L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        (F A B.1 + G A B.1)) =
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A}, F A B.1) +
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A}, G A B.1) := by
  unfold rootBracket
  have hF := (Auxiliary45.aemeasurable_pair_row hβ F).div measurable_encard_cluster.aemeasurable
  have heq (ω : Bond → Bool) :
      (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (F (cluster ω 0) B.1 + G (cluster ω 0) B.1)) /
        ((cluster ω 0).encard : ℝ≥0∞) =
      (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        F (cluster ω 0) B.1) /
        ((cluster ω 0).encard : ℝ≥0∞) +
      (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        G (cluster ω 0) B.1) /
        ((cluster ω 0).encard : ℝ≥0∞) := by
    rw [tsum_add]
    exact ENNReal.add_div
  simp_rw [heq]
  exact lintegral_add_left' hF _

theorem integral_comp_cluster_eq_tsum_complex
    {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set (Fin 6 → ℤ) → ℂ)
    (hnorm : (∫⁻ ω, ‖F (cluster ω 0)‖ₑ ∂percolationMeasure L β) < ⊤) :
    (∫ ω, F (cluster ω 0) ∂percolationMeasure L β) =
      ∑' A : Finset (Fin 6 → ℤ),
        (percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))}).toReal *
          F (A : Set (Fin 6 → ℤ)) := by
  let μ := percolationMeasure L β
  let T (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : ℂ :=
    {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
      (fun _ => F (A : Set (Fin 6 → ℤ))) ω
  have hpoint : (fun ω => F (cluster ω 0)) =ᵐ[μ] fun ω => ∑' A, T A ω := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
    have hf : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hfin (by rw [htop]; rfl)
    rw [tsum_eq_single hf.toFinset]
    · simp [T, hf.coe_toFinset]
    · intro A hA
      have hnot : ω ∉ {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))} := by
        intro h
        apply hA
        exact Finset.coe_inj.mp (hf.coe_toFinset.trans h).symm
      simp [T, hnot]
  have hnormpoint : (fun ω => ‖F (cluster ω 0)‖ₑ) =ᵐ[μ]
      fun ω => ∑' A, ‖T A ω‖ₑ := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
    have hf : (cluster ω 0).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      exact hfin (by rw [htop]; rfl)
    rw [tsum_eq_single hf.toFinset]
    · simp [T, hf.coe_toFinset]
    · intro A hA
      have hnot : ω ∉ {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))} := by
        intro h
        apply hA
        exact Finset.coe_inj.mp (hf.coe_toFinset.trans h).symm
      simp [T, hnot]
  have hmeas (A : Finset (Fin 6 → ℤ)) : Measurable (T A) :=
    measurable_const.indicator (measurableSet_cluster_eq 0 _)
  have hsum : (∑' A, ∫⁻ ω, ‖T A ω‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum fun A => (hmeas A).eNorm.aemeasurable,
      ← lintegral_congr_ae hnormpoint]
    exact hnorm.ne
  rw [integral_congr_ae hpoint,
    integral_tsum (fun A => (hmeas A).aestronglyMeasurable) hsum]
  apply tsum_congr
  intro A
  change (∫ ω, {η : Bond → Bool | cluster η 0 = (A : Set (Fin 6 → ℤ))}.indicator
    (fun _ => F (A : Set (Fin 6 → ℤ))) ω ∂μ) = _
  rw [integral_indicator_const _ (measurableSet_cluster_eq 0 _)]
  simp [Complex.real_smul, measureReal_def, μ]

theorem measurable_tsum_clustersOff_complex (A : Finset (Fin 6 → ℤ))
    (H : Set (Fin 6 → ℤ) → ℂ) (hH : ∀ B, ¬B.Finite → H B = 0) :
    Measurable fun ω : Bond → Bool => ∑' B : clustersOff A ω, H B.1 := by
  classical
  have heq : (fun ω : Bond → Bool => ∑' B : clustersOff A ω, H B.1) =
      fun ω => ∑' B : Finset (Fin 6 → ℤ),
        (clustersOff A ω).indicator H (B : Set (Fin 6 → ℤ)) := by
    funext ω
    let S := clustersOff A ω
    calc
      (∑' B : S, H B.1) = ∑' B : Set (Fin 6 → ℤ), S.indicator H B :=
        tsum_subtype S H
      _ = ∑' B : {B : Set (Fin 6 → ℤ) // B.Finite}, S.indicator H B.1 := by
        calc
          _ = ∑' B : Set (Fin 6 → ℤ),
              ({B | B.Finite} : Set (Set (Fin 6 → ℤ))).indicator (S.indicator H) B := by
                refine tsum_congr fun B => ?_
                by_cases hfin : B.Finite
                · simp [hfin]
                · simp [hfin, hH B hfin, Set.indicator_apply]
          _ = _ := (tsum_subtype {B : Set (Fin 6 → ℤ) | B.Finite} (S.indicator H)).symm
      _ = ∑' B : Finset (Fin 6 → ℤ), S.indicator H (B : Set (Fin 6 → ℤ)) := by
        calc
          _ = ∑' B : Finset (Fin 6 → ℤ), S.indicator H (Auxiliary45.finsetFiniteEquiv B).1 :=
            (Auxiliary45.finsetFiniteEquiv.tsum_eq
              (fun B : {B : Set (Fin 6 → ℤ) // B.Finite} => S.indicator H B.1)).symm
          _ = _ := tsum_congr fun B => rfl
  rw [heq]
  exact Measurable.tsum fun B =>
    measurable_const.indicator (Auxiliary45.measurableSet_mem_clustersOff A B)

theorem complex_integral_mass_transport (L : ℕ) (β : ℝ≥0)
    (t : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℂ)
    (ht : ∀ x y, Measurable fun ω => t ω x y)
    (hinv : ∀ ω z x y, t (shiftConfig z ω) (x + z) (y + z) = t ω x y)
    (hout : (∑' y, ∫⁻ ω, ‖t ω 0 y‖ₑ ∂percolationMeasure L β) ≠ ⊤)
    (hin : (∑' x, ∫⁻ ω, ‖t ω x 0‖ₑ ∂percolationMeasure L β) ≠ ⊤) :
    (∫ ω, ∑' y, t ω 0 y ∂percolationMeasure L β) =
      ∫ ω, ∑' x, t ω x 0 ∂percolationMeasure L β := by
  have hstep (x : Fin 6 → ℤ) :
      (∫ ω, t ω x 0 ∂percolationMeasure L β) =
        ∫ ω, t ω 0 (-x) ∂percolationMeasure L β := by
    calc
      (∫ ω, t ω x 0 ∂percolationMeasure L β) =
          ∫ ω, t (shiftConfig (-x) ω) 0 (-x) ∂percolationMeasure L β := by
        apply integral_congr_ae
        filter_upwards [] with ω
        have h := hinv ω (-x) x 0
        simpa only [add_neg_cancel, zero_add] using h.symm
      _ = ∫ ω, t ω 0 (-x) ∂percolationMeasure L β :=
        MeasurePreserving.integral_comp'
          (measurePreserving_shiftConfig L β (-x)) (fun ω => t ω 0 (-x))
  rw [integral_tsum (fun y => (ht 0 y).aestronglyMeasurable) hout,
    integral_tsum (fun x => (ht x 0).aestronglyMeasurable) hin]
  calc
    (∑' y, ∫ ω, t ω 0 y ∂percolationMeasure L β) =
      ∑' x, ∫ ω, t ω 0 (-x) ∂percolationMeasure L β := by
        exact ((Equiv.neg (Fin 6 → ℤ)).tsum_eq
          (fun y => ∫ ω, t ω 0 y ∂percolationMeasure L β)).symm
    _ = ∑' x, ∫ ω, t ω x 0 ∂percolationMeasure L β := by
      exact tsum_congr fun x => (hstep x).symm

theorem volumeBiasedComplex_conj (L : ℕ) (β : ℝ≥0)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → ℂ) :
    volumeBiasedComplex L β (fun ω A => conj (F ω A)) =
      conj (volumeBiasedComplex L β F) := by
  unfold volumeBiasedComplex
  rw [map_div₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ω
  simp [map_mul, Complex.conj_ofReal]
end Z6.Auxiliary45

end
