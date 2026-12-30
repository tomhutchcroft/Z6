module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry

/-!
# Aux for the normalized attachment pair row tail

The pair law as a measure.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary1014

/-- an injection of sites into naturals -/
noncomputable def enc : (Fin 6 → ℤ) → ℕ := Classical.choose (exists_injective_nat (Fin 6 → ℤ))

theorem enc_inj : Function.Injective enc := Classical.choose_spec (exists_injective_nat _)

/-- `y` is the first site of its cluster -/
def IsRep (ω : Bond → Bool) (y : Fin 6 → ℤ) : Prop := ∀ y' ∈ cluster ω y, enc y ≤ enc y'

theorem tsum_clusters_eq (ω : Bond → Bool) (A : Set (Fin 6 → ℤ)) (g : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A}, g C =
      ∑' y : Fin 6 → ℤ, if IsRep ω y ∧ cluster ω y ≠ A then g (cluster ω y) else 0 := by
  have h1 : ∑' y : Fin 6 → ℤ, (if IsRep ω y ∧ cluster ω y ≠ A then g (cluster ω y) else 0) =
      ∑' y : {y : Fin 6 → ℤ // IsRep ω y ∧ cluster ω y ≠ A}, g (cluster ω y) := by
    have := tsum_subtype {y : Fin 6 → ℤ | IsRep ω y ∧ cluster ω y ≠ A} (fun y => g (cluster ω y))
    refine Eq.trans (tsum_congr fun y => ?_) this.symm
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [h1]
  symm
  let f : {y : Fin 6 → ℤ // IsRep ω y ∧ cluster ω y ≠ A} →
      {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A} :=
    fun y => ⟨cluster ω y.1, ⟨y.1, rfl⟩, y.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨y, hy, hyA⟩ ⟨y', hy', hy'A⟩ h
      have h' : cluster ω y = cluster ω y' := congrArg Subtype.val h
      have e1 : y' ∈ cluster ω y := h' ▸ mem_cluster_self ω y'
      have e2 : y ∈ cluster ω y' := h'.symm ▸ mem_cluster_self ω y
      have := le_antisymm (hy y' e1) (hy' y e2)
      exact Subtype.ext (enc_inj this)
    · rintro ⟨C, ⟨x, rfl⟩, hC⟩
      have hne : ∃ n, ∃ y ∈ cluster ω x, enc y = n := ⟨_, x, mem_cluster_self ω x, rfl⟩
      obtain ⟨y, hy, hyn⟩ := Nat.find_spec hne
      refine ⟨⟨y, ?_, ?_⟩, ?_⟩
      · intro y' hy'
        have hy'x : y' ∈ cluster ω x := by
          rw [cluster_eq_of_mem hy] at hy'; exact hy'
        rw [hyn]
        exact Nat.find_min' hne ⟨y', hy'x, rfl⟩
      · rw [cluster_eq_of_mem hy]; exact hC
      · exact Subtype.ext (cluster_eq_of_mem hy)
  exact Equiv.tsum_eq (Equiv.ofBijective f hf) (fun C => g C.1)

theorem measurable_mergeRate (L : ℕ) :
    Measurable fun p : Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) => mergeRate L p.1 p.2 := by
  have : (fun p : Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) => mergeRate L p.1 p.2) =
      fun p => ∑' a : Fin 6 → ℤ, ∑' b : Fin 6 → ℤ, if a ∈ p.1 then
        (if b ∈ p.2 then ENNReal.ofReal (interaction L (b - a)) else 0) else 0 := by
    funext p
    unfold mergeRate
    rw [tsum_subtype p.1 (fun a => ∑' b : p.2, ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a)))]
    refine tsum_congr fun a => ?_
    simp only [Set.indicator_apply]
    split_ifs with h
    · rw [tsum_subtype p.2 (fun b => ENNReal.ofReal (interaction L (b - a)))]
      refine tsum_congr fun b => ?_
      simp only [Set.indicator_apply]
    · simp
  rw [this]
  refine Measurable.tsum fun a => Measurable.tsum fun b => ?_
  refine Measurable.ite (measurableSet_mem a |>.preimage measurable_fst) ?_ measurable_const
  exact Measurable.ite ((measurableSet_mem b).preimage measurable_snd) measurable_const
    measurable_const

theorem measurableSet_isRep (y : Fin 6 → ℤ) : MeasurableSet {ω : Bond → Bool | IsRep ω y} := by
  have : {ω : Bond → Bool | IsRep ω y} =
      ⋂ y' : Fin 6 → ℤ, {ω | y' ∈ cluster ω y → enc y ≤ enc y'} := by
    ext ω; simp [IsRep]
  rw [this]
  refine MeasurableSet.iInter fun y' => ?_
  by_cases h : enc y ≤ enc y'
  · simp [h]
  · simp only [h, imp_false]
    exact (Bridge.measurable_cluster y (measurableSet_mem y')).compl

theorem cluster_eq_iff (ω : Bond → Bool) (y : Fin 6 → ℤ) :
    cluster ω y = cluster ω 0 ↔ y ∈ cluster ω 0 := by
  constructor
  · intro h; rw [← h]; exact mem_cluster_self ω y
  · intro h; exact cluster_eq_of_mem h

theorem measurableSet_cond (y : Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | IsRep ω y ∧ cluster ω y ≠ cluster ω 0} := by
  have h1 : MeasurableSet {ω : Bond → Bool | y ∉ cluster ω 0} :=
    (Bridge.measurable_cluster 0 (measurableSet_mem y)).compl
  have := (measurableSet_isRep y).inter h1
  convert this using 1
  ext ω
  simp [cluster_eq_iff]

/-- the density of the pair law at the representative `y` -/
noncomputable def wt (L : ℕ) (y : Fin 6 → ℤ) (ω : Bond → Bool) : ℝ≥0∞ :=
  if IsRep ω y ∧ cluster ω y ≠ cluster ω 0 then
    (((cluster ω 0).encard : ℝ≥0∞) * ((cluster ω y).encard : ℝ≥0∞) *
      mergeRate L (cluster ω 0) (cluster ω y)) * ((cluster ω 0).encard : ℝ≥0∞)⁻¹ else 0

theorem measurable_wt (L : ℕ) (y : Fin 6 → ℤ) : Measurable (wt L y) := by
  unfold wt
  refine Measurable.ite (measurableSet_cond y) ?_ measurable_const
  have h0 := Bridge.measurable_cluster (0 : Fin 6 → ℤ)
  have hy := Bridge.measurable_cluster y
  have he := Bridge.measurable_coe_encard
  have hm := (measurable_mergeRate L).comp (h0.prodMk hy)
  exact ((he.comp h0).mul (he.comp hy) |>.mul hm).mul (he.comp h0).inv

theorem exists_pairLaw (L : ℕ) (β : ℝ≥0) {Mk : Type*} [MeasurableSpace Mk]
    (φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → Mk)
    (hφ : Measurable fun p : Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) => φ p.1 p.2) :
    ∃ μ : Measure Mk, ∀ f : Mk → ℝ≥0∞, Measurable f →
      ∫⁻ m, f m ∂μ = rootBracket L β (fun ω A =>
        ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
            f (φ A C)) := by
  have hg : ∀ y : Fin 6 → ℤ, Measurable fun ω : Bond → Bool =>
      φ (cluster ω 0) (cluster ω y) := fun y =>
    hφ.comp ((Bridge.measurable_cluster 0).prodMk (Bridge.measurable_cluster y))
  refine ⟨Measure.sum fun y => (percolationMeasure L β).withDensity (wt L y) |>.map
    (fun ω => φ (cluster ω 0) (cluster ω y)), fun f hf => ?_⟩
  rw [lintegral_sum_measure]
  have h1 : ∀ y : Fin 6 → ℤ, ∫⁻ m, f m ∂(((percolationMeasure L β).withDensity (wt L y)).map
      (fun ω => φ (cluster ω 0) (cluster ω y))) =
      ∫⁻ ω, wt L y ω * f (φ (cluster ω 0) (cluster ω y)) ∂percolationMeasure L β := by
    intro y
    rw [lintegral_map hf (hg y)]
    exact lintegral_withDensity_eq_lintegral_mul _ (measurable_wt L y)
      (hf.comp (hg y) : Measurable fun ω => f (φ (cluster ω 0) (cluster ω y)))
  simp_rw [h1]
  rw [← lintegral_tsum (f := fun y ω => wt L y ω * f (φ (cluster ω 0) (cluster ω y)))
    fun y => ((measurable_wt L y).mul (hf.comp (hg y))).aemeasurable]
  unfold rootBracket
  refine lintegral_congr fun ω => ?_
  beta_reduce
  rw [tsum_clusters_eq ω (cluster ω 0) (fun C => ((cluster ω 0).encard : ℝ≥0∞) *
      (C.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) C * f (φ (cluster ω 0) C)), div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  unfold wt
  split_ifs with h
  · ring
  · simp

/-- The pair functional `E` of the statement. -/
@[expose] noncomputable def pairE (L : ℕ) (β : ℝ≥0)
    (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
    ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

theorem measurable_finLift {R : Type*} [Zero R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (F : Finset (Fin 6 → ℤ) → R) : Measurable (finLift F) := by
  intro s hs
  have : finLift F ⁻¹' s = (⋃ A : Finset (Fin 6 → ℤ),
      if F A ∈ s then {K : Set (Fin 6 → ℤ) | K = (A : Set (Fin 6 → ℤ))} else ∅) ∪
      {K | ¬ K.Finite ∧ (0 : R) ∈ s} := by
    ext K
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, finLift]
    by_cases hK : K.Finite
    · simp only [hK, dite_true]
      constructor
      · intro h
        left
        refine ⟨hK.toFinset, ?_⟩
        simp [h]
      · rintro (⟨A, hA⟩ | ⟨h, _⟩)
        · split_ifs at hA with hAs
          · have hKA : K = (A : Set (Fin 6 → ℤ)) := hA
            subst hKA
            simpa using hAs
          · simp at hA
        · exact absurd hK h
    · simp only [hK, dite_false]
      constructor
      · intro h; right; exact ⟨hK, h⟩
      · rintro (⟨A, hA⟩ | ⟨_, h⟩)
        · split_ifs at hA with hAs
          · exact absurd (hA ▸ A.finite_toSet) hK
          · simp at hA
        · exact h
  rw [this]
  refine MeasurableSet.union (MeasurableSet.iUnion fun A => ?_) ?_
  · split_ifs
    · exact measurableSet_singleton _
    · exact MeasurableSet.empty
  · by_cases h0 : (0 : R) ∈ s
    · simp only [h0, and_true]
      have : {K : Set (Fin 6 → ℤ) | ¬ K.Finite} = (⋃ A : Finset (Fin 6 → ℤ),
          {K : Set (Fin 6 → ℤ) | K = (A : Set (Fin 6 → ℤ))})ᶜ := by
        ext K
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
        constructor
        · rintro hK ⟨A, hA⟩; exact hK (hA ▸ A.finite_toSet)
        · intro h hK; exact h ⟨hK.toFinset, by simp⟩
      rw [this]
      exact (MeasurableSet.iUnion fun A => measurableSet_singleton _).compl
    · simp [h0]

/-- The marks `(Z_A, Z_C, Y, D₁(A), D₂(A))`. -/
abbrev Mk : Type := ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × ℝ × ℝ

/-- The mark map of a joining pair. -/
@[expose] noncomputable def phi (L : ℕ) (β : ℝ≥0) (A C : Set (Fin 6 → ℤ)) : Mk :=
  ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β),
    (C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β),
    mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β),
    finLift (attachRate L β 1) A, finLift (attachRate L β 2) A)

theorem measurable_phi (L : ℕ) (β : ℝ≥0) :
    Measurable fun p : Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) => phi L β p.1 p.2 := by
  have he := Bridge.measurable_coe_encard
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_
    (Measurable.prodMk ?_ ?_)))
  · exact (he.comp measurable_fst).div_const _
  · exact (he.comp measurable_snd).div_const _
  · exact (measurable_mergeRate L).div_const _
  · exact (measurable_finLift _).comp measurable_fst
  · exact (measurable_finLift _).comp measurable_fst

theorem exists_pairMeasure (L : ℕ) (β : ℝ≥0) :
    ∃ μ : Measure Mk, ∀ f : Mk → ℝ≥0∞, Measurable f →
      ∫⁻ m, f m ∂μ = pairE L β (fun A C => f (phi L β A C)) := by
  obtain ⟨μ, hμ⟩ := exists_pairLaw L β (phi L β) (measurable_phi L β)
  refine ⟨(ENNReal.ofReal (flowG L β * chiReal L β ^ 2))⁻¹ • μ, fun f hf => ?_⟩
  rw [lintegral_smul_measure, hμ f hf]
  unfold pairE
  rw [div_eq_mul_inv, smul_eq_mul, mul_comm]

/-- The pair law on marks. -/
noncomputable def pairMeasure (L : ℕ) (β : ℝ≥0) : Measure Mk :=
  Classical.choose (exists_pairMeasure L β)

theorem lintegral_pairMeasure (L : ℕ) (β : ℝ≥0) (f : Mk → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ m, f m ∂pairMeasure L β = pairE L β (fun A C => f (phi L β A C)) :=
  Classical.choose_spec (exists_pairMeasure L β) f hf

theorem pairMeasure_apply (L : ℕ) (β : ℝ≥0) (S : Set Mk) (hS : MeasurableSet S) :
    pairMeasure L β S = pairE L β (fun A C => S.indicator 1 (phi L β A C)) := by
  rw [← lintegral_pairMeasure L β _ (measurable_one.indicator hS), lintegral_indicator_one hS]

theorem pairE_mono (L : ℕ) (β : ℝ≥0) {f g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ A C, f A C ≤ g A C) : pairE L β f ≤ pairE L β g := by
  unfold pairE rootBracket
  refine ENNReal.div_le_div_right (lintegral_mono fun ω => ?_) _
  refine ENNReal.div_le_div_right (tsum_le_tsum fun C => ?_) _
  gcongr
  exact h _ _

theorem pairE_const_mul (L : ℕ) (β : ℝ≥0) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairE L β (fun A C => c * f A C) = c * pairE L β f := by
  unfold pairE rootBracket
  rw [← mul_div_assoc, ← lintegral_const_mul' c _ hc]
  congr 2
  funext ω
  beta_reduce
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  congr 2
  funext C
  ring

theorem pairE_zero (L : ℕ) (β : ℝ≥0) : pairE L β (fun _ _ => 0) = 0 := by
  simp [pairE, rootBracket]

theorem pairMeasure_eq_zero (L : ℕ) (β : ℝ≥0) (S : Set Mk) (hS : MeasurableSet S)
    (h : ∀ A C, phi L β A C ∉ S) : pairMeasure L β S = 0 := by
  rw [pairMeasure_apply L β S hS]
  have : (fun A C => S.indicator (1 : Mk → ℝ≥0∞) (phi L β A C)) = fun _ _ => 0 := by
    funext A C
    exact Set.indicator_of_notMem (h A C) _
  rw [this, pairE_zero]

end Auxiliary1014

end Z6
