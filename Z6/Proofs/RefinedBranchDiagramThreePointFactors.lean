module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
public import Z6.Defs.Entry

/-!
# Refined branch diagram: three-point factors

The combinatorial part is a depth-parity two-colouring of the internal vertices of a binary
hierarchy. The analytic part writes the three-point sum as `E[Ĉ(k₁) Ĉ(k₂)]` for the Fourier
transform `Ĉ` of the cluster of the origin, bounds it by Cauchy-Schwarz, and identifies `E|Ĉ(k)|²`
with `m₂ q̂(k)` by translation invariance.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary216

/-- Depth in a hierarchy: the number of strict supersets. -/
private noncomputable def depth {n : ℕ} (H : Finset (Finset (Fin n))) (A : ↥H) : ℕ :=
  open Classical in (Finset.univ.filter fun B : ↥H => A.1 ⊂ B.1).card

private theorem depth_parOf {n : ℕ} (H : ↥(binaryHierarchies n)) {A B : ↥H.1}
    (h : TreeGraph.parOf H.1 A = some B) : depth H.1 A = depth H.1 B + 1 := by
  classical
  obtain ⟨hAB, hmin⟩ := TreeGraph.parOf_some h
  have hlam := (Finset.mem_filter.1 H.2).2.2.2.2.1
  have hne := (Finset.mem_filter.1 H.2).2.2.2.1
  have hset : (Finset.univ.filter fun C : ↥H.1 => A.1 ⊂ C.1) =
      insert B (Finset.univ.filter fun C : ↥H.1 => B.1 ⊂ C.1) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hC
      by_cases hCB : C = B
      · exact Or.inl hCB
      · right
        rcases hlam B.1 B.2 C.1 C.2 with h1 | h1 | h1
        · exact Finset.ssubset_iff_subset_ne.2 ⟨h1, fun e => hCB (Subtype.ext e.symm)⟩
        · exfalso
          have := Finset.eq_of_subset_of_card_le h1 (hmin C hC)
          exact hCB (Subtype.ext this)
        · exfalso
          obtain ⟨x, hx⟩ := hne A.1 A.2
          exact Finset.disjoint_left.1 h1 (hAB.1 hx) (hC.1 hx)
    · rintro (rfl | hC)
      · exact hAB
      · exact hAB.trans hC
  unfold depth
  rw [hset, Finset.card_insert_of_notMem]
  simp

private theorem card_internal {n : ℕ} (hn : 1 ≤ n) (H : ↥(binaryHierarchies n)) :
    (open Classical in (Finset.univ.filter fun A : ↥H.1 => 1 < A.1.card)).card = n - 1 := by
  classical
  have hH := (Finset.mem_filter.1 H.2).2
  have hne := hH.2.2.1
  have hcard := hH.2.2.2.2
  have h1 : (Finset.univ.filter fun A : ↥H.1 => 1 < A.1.card).card =
      (H.1.filter fun A => 1 < A.card).card := by
    refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
    · intro A hA
      simpa using hA
    · intro A _ B _ h
      exact Subtype.ext h
    · intro A hA
      exact ⟨⟨A, (Finset.mem_filter.1 hA).1⟩, by simpa using (Finset.mem_filter.1 hA).2, rfl⟩
  have h2 : (H.1.filter fun A => ¬ 1 < A.card) =
      (Finset.univ : Finset (Fin n)).image fun i => ({i} : Finset (Fin n)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hA, hlt⟩
      have : A.card = 1 := le_antisymm (not_lt.1 hlt) (Finset.card_pos.2 (hne A hA))
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 this
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨hH.1 i, by simp⟩
  have h3 : ((Finset.univ : Finset (Fin n)).image fun i => ({i} : Finset (Fin n))).card = n := by
    rw [Finset.card_image_of_injective _ (fun i j h => by simpa using h)]
    simp
  have h4 := Finset.card_filter_add_card_filter_not (s := H.1) (fun A : Finset (Fin n) => 1 < A.card)
  rw [h2, h3] at h4
  omega

theorem exists_independent (n : ℕ) (hn : 1 ≤ n) (H : ↥(binaryHierarchies n)) :
    ∃ S : Finset ↥H.1, S.card = n / 2 ∧
        (∀ A ∈ S, 1 < A.1.card) ∧ ∀ A ∈ S, ∀ B ∈ S, TreeGraph.parOf H.1 A ≠ some B := by
  classical
  set I : Finset ↥H.1 := Finset.univ.filter fun A : ↥H.1 => 1 < A.1.card with hI
  have hIc : I.card = n - 1 := card_internal hn H
  set E := I.filter fun A => Even (depth H.1 A) with hE
  set O := I.filter fun A => ¬ Even (depth H.1 A) with hO
  have hsum : E.card + O.card = n - 1 := by
    rw [hE, hO, Finset.card_filter_add_card_filter_not, hIc]
  have key : ∀ T : Finset ↥H.1, T ⊆ I →
      (∀ A ∈ T, ∀ B ∈ T, (Even (depth H.1 A) ↔ Even (depth H.1 B))) → n / 2 ≤ T.card →
      ∃ S : Finset ↥H.1, S.card = n / 2 ∧
        (∀ A ∈ S, 1 < A.1.card) ∧ ∀ A ∈ S, ∀ B ∈ S, TreeGraph.parOf H.1 A ≠ some B := by
    intro T hTI hpar hc
    obtain ⟨S, hST, hSc⟩ := Finset.exists_subset_card_eq hc
    refine ⟨S, hSc, fun A hA => ?_, fun A hA B hB hAB => ?_⟩
    · have := hTI (hST hA)
      simpa [hI] using this
    · have h1 := depth_parOf H hAB
      have h2 := hpar A (hST hA) B (hST hB)
      rw [h1, Nat.even_add_one] at h2
      tauto
  by_cases hc : n / 2 ≤ E.card
  · exact key E (Finset.filter_subset _ _) (fun A hA B hB => by
      simp only [hE, Finset.mem_filter] at hA hB
      exact ⟨fun _ => hB.2, fun _ => hA.2⟩) hc
  · refine key O (Finset.filter_subset _ _) (fun A hA B hB => by
      simp only [hO, Finset.mem_filter] at hA hB
      exact ⟨fun h => absurd h hA.2, fun h => absurd h hB.2⟩) ?_
    omega

/-! ### Analytic part -/

/-- The event that both sites lie in the cluster of the origin. -/
private def pairSet (p : (Fin 6 → ℤ) × (Fin 6 → ℤ)) : Set (Bond → Bool) :=
  {ω | p.1 ∈ cluster ω 0 ∧ p.2 ∈ cluster ω 0}

private theorem measurableSet_pairSet (p : (Fin 6 → ℤ) × (Fin 6 → ℤ)) :
    MeasurableSet (pairSet p) :=
  (measurableSet_mem_cluster p.1).inter (measurableSet_mem_cluster p.2)

/-- The three-point function. -/
private noncomputable def w (L : ℕ) (β : ℝ≥0) (p : (Fin 6 → ℤ) × (Fin 6 → ℤ)) : ℝ :=
  (percolationMeasure L β (pairSet p)).toReal

private theorem w_nonneg (L : ℕ) (β : ℝ≥0) (p : (Fin 6 → ℤ) × (Fin 6 → ℤ)) : 0 ≤ w L β p :=
  ENNReal.toReal_nonneg

private theorem tsum_pairSet_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∑' p, percolationMeasure L β (pairSet p) < ⊤ := by
  have h := volumeMoment_lt_top hβ 2
  rw [TreeGraph.volumeMoment_eq_tsum] at h
  have e : ∑' y : Fin 2 → Fin 6 → ℤ, percolationMeasure L β (pairSet (y 0, y 1)) =
      ∑' p, percolationMeasure L β (pairSet p) :=
    Equiv.tsum_eq (piFinTwoEquiv fun _ : Fin 2 => Fin 6 → ℤ)
      (fun p => percolationMeasure L β (pairSet p))
  rw [← e]
  refine lt_of_le_of_lt (le_of_eq (tsum_congr fun y => ?_)) h
  congr 1
  ext ω
  simp [pairSet, Fin.forall_fin_two]

private theorem summable_w {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Summable (w L β) :=
  ENNReal.summable_toReal (tsum_pairSet_lt_top hβ).ne

/-- The sum of `a` over the cluster of the origin. -/
private noncomputable def sSum (a : (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) : ℂ :=
  ∑' x, (cluster ω 0).indicator a x

private theorem ae_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, (cluster ω 0).Finite :=
  (ae_encard_cluster_ne_top hβ).mono fun ω h => by
    refine Set.encard_ne_top_iff.1 fun h' => h ?_
    simp [h']

private theorem summable_indicator_of_finite {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {S : Set (Fin 6 → ℤ)} (hS : S.Finite) (a : (Fin 6 → ℤ) → E) : Summable (S.indicator a) :=
  summable_of_ne_finset_zero (s := hS.toFinset) fun x hx =>
    Set.indicator_of_notMem (by simpa using hx) a

private theorem hasSum_sSum_of_finite {ω : Bond → Bool} (hω : (cluster ω 0).Finite)
    (a : (Fin 6 → ℤ) → ℂ) :
    HasSum (fun x => (cluster ω 0).indicator a x) (sSum a ω) :=
  (summable_indicator_of_finite hω a).hasSum

private theorem aestronglyMeasurable_sSum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : (Fin 6 → ℤ) → ℂ) :
    AEStronglyMeasurable (sSum a) (percolationMeasure L β) := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (Fin 6 → ℤ)))
    (f := fun s ω => ∑ x ∈ s, (cluster ω 0).indicator a x) (fun s => ?_) ?_
  · refine (Finset.measurable_sum s fun x _ => ?_).aestronglyMeasurable
    have : (fun ω : Bond → Bool => (cluster ω 0).indicator a x) =
        {ω : Bond → Bool | x ∈ cluster ω 0}.indicator (fun _ => a x) := by
      rfl
    rw [this]
    exact measurable_const.indicator (measurableSet_mem_cluster x)
  · filter_upwards [ae_finite hβ] with ω hω
    exact hasSum_sSum_of_finite hω a

private theorem norm_sSum_le {ω : Bond → Bool} (hω : (cluster ω 0).Finite)
    (a : (Fin 6 → ℤ) → ℂ) (ha : ∀ x, ‖a x‖ ≤ 1) :
    ‖sSum a ω‖ ≤ ((cluster ω 0).encard : ℝ≥0∞).toReal := by
  have h : sSum a ω = ∑ x ∈ hω.toFinset, a x := by
    rw [sSum, tsum_eq_sum (s := hω.toFinset)
      (fun x hx => Set.indicator_of_notMem (by simpa using hx) a)]
    exact Finset.sum_congr rfl fun x hx => Set.indicator_of_mem (by simpa using hx) a
  rw [h, hω.encard_eq_coe_toFinset_card]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := hω.toFinset) (fun x _ => ha x)

private theorem integral_sSum_mul {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a b : (Fin 6 → ℤ) → ℂ) (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ x, ‖b x‖ ≤ 1) :
    ∫ ω, sSum a ω * sSum b ω ∂percolationMeasure L β =
      ∑' p, (w L β p : ℂ) * (a p.1 * b p.2) := by
  classical
  set μ := percolationMeasure L β with hμ
  let F : (Fin 6 → ℤ) × (Fin 6 → ℤ) → (Bond → Bool) → ℂ := fun p =>
    (pairSet p).indicator (fun _ => a p.1 * b p.2)
  have hint : ∀ p, Integrable (F p) μ := fun p =>
    (integrable_const _).indicator (measurableSet_pairSet p)
  have hnorm : ∀ p, ∫ ω, ‖F p ω‖ ∂μ ≤ w L β p := by
    intro p
    have : (fun ω => ‖F p ω‖) = (pairSet p).indicator (fun _ => ‖a p.1 * b p.2‖) := by
      funext ω
      simp only [F, Set.indicator_apply]
      split_ifs <;> simp
    rw [this, integral_indicator_const _ (measurableSet_pairSet p), smul_eq_mul, w,
      Measure.real]
    calc _ ≤ (μ (pairSet p)).toReal * 1 := by
          gcongr
          rw [norm_mul]
          exact one_mul (1 : ℝ) ▸ mul_le_mul (ha _) (hb _) (norm_nonneg _) zero_le_one
      _ = _ := mul_one _
  have hsum : Summable fun p => ∫ ω, ‖F p ω‖ ∂μ :=
    Summable.of_nonneg_of_le (fun p => integral_nonneg fun ω => norm_nonneg _) hnorm
      (summable_w hβ)
  have h1 := integral_tsum_of_summable_integral_norm hint hsum
  have h2 : ∀ᵐ ω ∂μ, ∑' p, F p ω = sSum a ω * sSum b ω := by
    filter_upwards [ae_finite hβ] with ω hω
    have hna : Summable fun x => ‖(cluster ω 0).indicator a x‖ := by
      simpa only [norm_indicator_eq_indicator_norm] using
        summable_indicator_of_finite hω (fun x => ‖a x‖)
    have hnb : Summable fun x => ‖(cluster ω 0).indicator b x‖ := by
      simpa only [norm_indicator_eq_indicator_norm] using
        summable_indicator_of_finite hω (fun x => ‖b x‖)
    rw [sSum, sSum, tsum_mul_tsum_of_summable_norm hna hnb]
    refine tsum_congr fun p => ?_
    simp only [F, pairSet, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  rw [integral_congr_ae (h2.mono fun ω h => h.symm), ← h1]
  refine tsum_congr fun p => ?_
  simp only [F]
  rw [integral_indicator_const _ (measurableSet_pairSet p), Complex.real_smul, Measure.real]
  rfl

private theorem measure_pairSet_shift (L : ℕ) (β : ℝ≥0) (x y : Fin 6 → ℤ) :
    percolationMeasure L β (pairSet (x - y, -y)) = percolationMeasure L β (pairSet (x, y)) := by
  classical
  let Φ : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun A => if x - y ∈ A ∧ -y ∈ A then 1 else 0
  have h := lintegral_cluster_add L β y (-y) Φ
  rw [add_neg_cancel] at h
  have e1 : ∀ ω : Bond → Bool, Φ (cluster ω 0) = (pairSet (x - y, -y)).indicator 1 ω := by
    intro ω
    simp only [Φ, pairSet, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have e2 : ∀ ω : Bond → Bool,
      Φ ((· + -y) '' cluster ω y) = (pairSet (x, y)).indicator 1 ω := by
    intro ω
    have hc : ∀ z, z ∈ (· + -y) '' cluster ω y ↔ z + y ∈ cluster ω y := by
      intro z
      constructor
      · rintro ⟨s, hs, rfl⟩
        simpa using hs
      · intro hz
        exact ⟨z + y, hz, by simp⟩
    simp only [Φ, pairSet, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hc,
      sub_add_cancel, neg_add_cancel]
    have key : (x ∈ cluster ω y ∧ y ∈ cluster ω 0) ↔ (x ∈ cluster ω 0 ∧ y ∈ cluster ω 0) := by
      constructor
      · rintro ⟨h1, h2⟩
        rw [cluster_eq_of_mem h2] at h1
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        rw [cluster_eq_of_mem h2]
        exact ⟨h1, h2⟩
    have key2 : (0 : Fin 6 → ℤ) ∈ cluster ω y ↔ y ∈ cluster ω 0 := (mem_cluster_comm ω 0 y).symm
    simp only [key2]
    simp only [key]
  simp only [e1, e2] at h
  rwa [lintegral_indicator_one (measurableSet_pairSet _),
    lintegral_indicator_one (measurableSet_pairSet _)] at h

private theorem w_shift (L : ℕ) (β : ℝ≥0) (x y : Fin 6 → ℤ) :
    w L β (x - y, -y) = w L β (x, y) := by
  simp only [w, measure_pairSet_shift]

private theorem tsum_pairSet_snd (L : ℕ) (β : ℝ≥0) (u : Fin 6 → ℤ) :
    ∑' v, percolationMeasure L β (pairSet (u, v)) = volumeMarkedTwoPoint L β u := by
  classical
  have henc : ∀ ω : Bond → Bool, ((cluster ω 0).encard : ℝ≥0∞) =
      ∑' x, {ω' : Bond → Bool | x ∈ cluster ω' 0}.indicator 1 ω := by
    intro ω
    rw [← ENNReal.tsum_set_one, tsum_subtype (cluster ω 0) fun _ => (1 : ℝ≥0∞)]
    refine tsum_congr fun x => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hmeas : ∀ v : Fin 6 → ℤ, Measurable
      (({ω : Bond → Bool | u ∈ cluster ω 0}).indicator
        (fun ω => {ω' : Bond → Bool | v ∈ cluster ω' 0}.indicator (1 : (Bond → Bool) → ℝ≥0∞) ω)) :=
    fun v => (measurable_one.indicator (measurableSet_mem_cluster v)).indicator
      (measurableSet_mem_cluster u)
  have h1 : ∀ v, percolationMeasure L β (pairSet (u, v)) =
      ∫⁻ ω, ({ω : Bond → Bool | u ∈ cluster ω 0}).indicator
        (fun ω => {ω' : Bond → Bool | v ∈ cluster ω' 0}.indicator
          (1 : (Bond → Bool) → ℝ≥0∞) ω) ω ∂percolationMeasure L β := by
    intro v
    rw [← lintegral_indicator_one (measurableSet_pairSet (u, v))]
    refine lintegral_congr fun ω => ?_
    simp only [pairSet, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> simp_all
  simp_rw [h1]
  rw [← lintegral_tsum fun v => (hmeas v).aemeasurable, volumeMarkedTwoPoint,
    ← lintegral_indicator (measurableSet_mem_cluster u)]
  refine lintegral_congr fun ω => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with h
  · exact (henc ω).symm
  · simp

private theorem tsum_w_snd (L : ℕ) (β : ℝ≥0) (u : Fin 6 → ℤ) : ∑' v, w L β (u, v) = (volumeMarkedTwoPoint L β u).toReal := by
  have hne : ∀ v, percolationMeasure L β (pairSet (u, v)) ≠ ⊤ := fun v => measure_ne_top _ _
  rw [← tsum_pairSet_snd, ENNReal.tsum_toReal_eq hne]
  rfl

private theorem one_le_volumeMoment_two_toReal {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : 1 ≤ (volumeMoment L β 2).toReal := by
  have h1 : (1 : ℝ≥0∞) ≤ volumeMoment L β 2 := by
    calc (1 : ℝ≥0∞) = ∫⁻ _ω, 1 ∂percolationMeasure L β := by simp
      _ ≤ _ := lintegral_mono fun ω => one_le_pow₀ (one_le_encard_cluster ω)
  have := ENNReal.toReal_mono (volumeMoment_lt_top hβ 2).ne h1
  simpa using this

private theorem norm_mFourier_apply_le (n : Fin 6 → ℤ) (θ : UnitAddTorus (Fin 6)) :
    ‖mFourier n θ‖ ≤ 1 := by
  have := (mFourier n).norm_coe_le_norm θ
  rwa [mFourier_norm] at this

private theorem integral_normSq_sSum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : UnitAddTorus (Fin 6)) :
    ∫ ω, ‖sSum (fun x => mFourier x k) ω‖ ^ 2 ∂percolationMeasure L β =
      (volumeMoment L β 2).toReal * (markedKernelHat L β k).re := by
  classical
  set a : (Fin 6 → ℤ) → ℂ := fun x => mFourier x k with ha
  set b : (Fin 6 → ℤ) → ℂ := fun x => conj (mFourier x k) with hb
  have hJ := integral_sSum_mul hβ a b (fun x => norm_mFourier_apply_le x k)
    (fun x => by simpa [hb] using norm_mFourier_apply_le x k)
  have hconj : ∀ ω, sSum b ω = conj (sSum a ω) := by
    intro ω
    rw [sSum, sSum, Complex.conj_tsum]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ cluster ω 0 <;> simp [Set.indicator, hx, hb, ha]
  have hL : ∫ ω, sSum a ω * sSum b ω ∂percolationMeasure L β =
      ((∫ ω, ‖sSum a ω‖ ^ 2 ∂percolationMeasure L β : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [hconj, Complex.mul_conj']
    push_cast
    rfl
  have e1 : ∀ p : (Fin 6 → ℤ) × (Fin 6 → ℤ), a p.1 * b p.2 = mFourier (p.1 - p.2) k := by
    intro p
    simp [ha, hb, sub_eq_add_neg, mFourier_add, mFourier_neg]
  let g : (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℂ := fun q => (w L β q : ℂ) * mFourier q.1 k
  have hg : Summable g := by
    refine Summable.of_norm_bounded (summable_w hβ) fun q => ?_
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w_nonneg L β q)]
    exact mul_le_of_le_one_right (w_nonneg L β q) (norm_mFourier_apply_le _ _)
  let e : ((Fin 6 → ℤ) × (Fin 6 → ℤ)) ≃ ((Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
    { toFun := fun p => (p.1 - p.2, -p.2)
      invFun := fun p => (p.1 - p.2, -p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hR : ∑' p, (w L β p : ℂ) * (a p.1 * b p.2) = ∑' q, g q := by
    rw [← e.tsum_eq g]
    refine tsum_congr fun p => ?_
    simp only [g, e, Equiv.coe_fn_mk, e1, w_shift]
  have hS : ∑' q, g q = ∑' u, ((volumeMarkedTwoPoint L β u).toReal : ℂ) * mFourier u k := by
    rw [hg.tsum_prod]
    refine tsum_congr fun u => ?_
    simp only [g]
    rw [tsum_mul_right, ← tsum_w_snd L β u, Complex.ofReal_tsum]
  have hm2 : (volumeMoment L β 2).toReal ≠ 0 :=
    (zero_lt_one.trans_le (one_le_volumeMoment_two_toReal hβ)).ne'
  have hK : ((volumeMoment L β 2).toReal : ℂ) * markedKernelHat L β k =
      ∑' u, ((volumeMarkedTwoPoint L β u).toReal : ℂ) * mFourier u k := by
    rw [markedKernelHat, ← tsum_mul_left]
    refine tsum_congr fun u => ?_
    simp only [markedKernel, smul_eq_mul]
    rw [← mul_assoc]
    congr 1
    push_cast
    rw [mul_div_cancel₀ _ (by exact_mod_cast hm2)]
  have := hJ
  rw [hL, hR, hS, ← hK] at this
  have := congrArg Complex.re this
  simpa using this

private theorem integrable_encard_sq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞).toReal ^ 2)
      (percolationMeasure L β) := by
  simp_rw [← ENNReal.toReal_pow]
  exact integrable_toReal_of_lintegral_ne_top (measurable_encard_cluster.pow_const 2).aemeasurable
    (volumeMoment_lt_top hβ 2).ne

private theorem integrable_normSq_sSum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a : (Fin 6 → ℤ) → ℂ) (ha : ∀ x, ‖a x‖ ≤ 1) :
    Integrable (fun ω => ‖sSum a ω‖ ^ 2) (percolationMeasure L β) := by
  refine (integrable_encard_sq hβ).mono' ((aestronglyMeasurable_sSum hβ a).norm.pow 2) ?_
  filter_upwards [ae_finite hβ] with ω hω
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sSum_le hω a ha) 2

private theorem three_point_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k₁ k₂ : UnitAddTorus (Fin 6)) (P₁ P₂ : ℝ) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (h₁ : (markedKernelHat L β k₁).re ≤ P₁ ^ 2) (h₂ : (markedKernelHat L β k₂).re ≤ P₂ ^ 2) :
    Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        (w L β p : ℂ) * mFourier p.1 k₁ * mFourier p.2 k₂) ∧
      ‖∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ),
        (w L β p : ℂ) * mFourier p.1 k₁ * mFourier p.2 k₂‖ ≤
        (volumeMoment L β 2).toReal * (P₁ * P₂) := by
  set μ := percolationMeasure L β with hμ
  set a : (Fin 6 → ℤ) → ℂ := fun x => mFourier x k₁ with ha
  set b : (Fin 6 → ℤ) → ℂ := fun x => mFourier x k₂ with hb
  have ha1 : ∀ x, ‖a x‖ ≤ 1 := fun x => norm_mFourier_apply_le x k₁
  have hb1 : ∀ x, ‖b x‖ ≤ 1 := fun x => norm_mFourier_apply_le x k₂
  have hf : ∀ p : (Fin 6 → ℤ) × (Fin 6 → ℤ),
      (w L β p : ℂ) * mFourier p.1 k₁ * mFourier p.2 k₂ = (w L β p : ℂ) * (a p.1 * b p.2) :=
    fun p => by simp only [ha, hb, mul_assoc]
  simp_rw [hf]
  refine ⟨?_, ?_⟩
  · refine Summable.of_norm_bounded (summable_w hβ) fun p => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w_nonneg L β p), norm_mul]
    exact mul_le_of_le_one_right (w_nonneg L β p)
      ((mul_le_mul (ha1 _) (hb1 _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  · rw [← integral_sSum_mul hβ a b ha1 hb1]
    have hA := integral_normSq_sSum hβ k₁
    have hB := integral_normSq_sSum hβ k₂
    have hm : 0 ≤ (volumeMoment L β 2).toReal := ENNReal.toReal_nonneg
    have iA := integrable_normSq_sSum hβ a ha1
    have iB := integrable_normSq_sSum hβ b hb1
    set c : ℝ := P₂ / P₁ with hc
    have hc0 : 0 < c := div_pos hP₂ hP₁
    have hpt : ∀ ω, ‖sSum a ω * sSum b ω‖ ≤ c / 2 * ‖sSum a ω‖ ^ 2 + c⁻¹ / 2 * ‖sSum b ω‖ ^ 2 := by
      intro ω
      rw [norm_mul]
      set x := ‖sSum a ω‖
      set y := ‖sSum b ω‖
      have : 0 ≤ (c * x - y) ^ 2 := sq_nonneg _
      have hcx : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0.ne'
      nlinarith [mul_nonneg (inv_nonneg.2 hc0.le) this]
    calc ‖∫ ω, sSum a ω * sSum b ω ∂μ‖ ≤ ∫ ω, ‖sSum a ω * sSum b ω‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (c / 2 * ‖sSum a ω‖ ^ 2 + c⁻¹ / 2 * ‖sSum b ω‖ ^ 2) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => norm_nonneg _)
            ((iA.const_mul _).add (iB.const_mul _)) (Filter.Eventually.of_forall hpt)
      _ = c / 2 * ∫ ω, ‖sSum a ω‖ ^ 2 ∂μ + c⁻¹ / 2 * ∫ ω, ‖sSum b ω‖ ^ 2 ∂μ := by
          rw [integral_add (iA.const_mul _) (iB.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ c / 2 * ((volumeMoment L β 2).toReal * P₁ ^ 2) +
            c⁻¹ / 2 * ((volumeMoment L β 2).toReal * P₂ ^ 2) := by
          rw [hA, hB]
          gcongr
      _ = _ := by
          rw [hc]
          field_simp
          ring

private theorem torusFreqNorm_nonneg (θ : UnitAddTorus (Fin 6)) : 0 ≤ torusFreqNorm θ := by
  unfold torusFreqNorm
  positivity

private theorem rpow_sq_eq (x ε : ℝ) (hx : 0 ≤ x) :
    ((x) ^ (-2 + ε)) ^ 2 = x ^ (-4 + 2 * ε) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

private theorem one_le_sq_mul_rpow (t x ε : ℝ) (ht : 1 ≤ t) (hx : 0 ≤ x) (hxt : 1 + x ≤ t)
    (hε : 0 ≤ ε) (hε2 : ε ≤ 2) : 1 ≤ t ^ 2 * (1 + x) ^ (-2 + ε) := by
  have ht0 : 0 < t := by linarith
  have h1 : t ^ (-2 + ε) ≤ (1 + x) ^ (-2 + ε) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hxt (by linarith)
  have h2 : t ^ 2 * t ^ (-2 + ε) = t ^ ε := by
    rw [← Real.rpow_two, ← Real.rpow_add ht0]
    congr 1
    ring
  calc (1 : ℝ) ≤ t ^ ε := Real.one_le_rpow ht hε
    _ = t ^ 2 * t ^ (-2 + ε) := h2.symm
    _ ≤ _ := by gcongr

end Auxiliary216

universe u

theorem refined_branch_diagram_three_point_factors_of_inputs
    (h_fourier_tree_estimate : ∀ (ι : Type u) (q₀ : ℝ) (_ : 2 < q₀) (_ : q₀ ≤ 4)
      (E : UnitAddTorus (Fin 6) → ℝ) (_ : ∀ k, 0 ≤ E k) (_ : AEStronglyMeasurable E volume)
      (F : ι → UnitAddTorus (Fin 6) → ℝ) (_ : ∀ i k, 0 ≤ F i k)
      (_ : ∀ i, AEStronglyMeasurable (F i) volume),
      (∀ T : FreeMagma ι,
        eLpNorm (branchTransform E F T) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume ≤
          eLpNorm E (ENNReal.ofReal q₀) volume ^ (T.length - 1) *
            FreeMagma.lift (fun i => eLpNorm (E * F i) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume)
              T) ∧
      (∀ (x₁ : FreeMagma ι) (xs : List (FreeMagma ι)),
        ∫⁻ k, ENNReal.ofReal
            (xs.foldl
              (fun p x => E * convolution p (branchTransform E F x) (ContinuousLinearMap.mul ℝ ℝ)
                volume)
              (fun k => E 0 * E k * branchTransform E F x₁ k) k) ≤
          ENNReal.ofReal (E 0) *
            ((x₁ :: xs).map fun x =>
              eLpNorm E (ENNReal.ofReal q₀) volume ^ x.length *
                FreeMagma.lift
                  (fun i => eLpNorm (E * F i) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume) x).prod))
    (n : ℕ) (hn : 1 ≤ n) (q₀ ε Cₑ : ℝ) (hq₂ : 2 < q₀) (hq₄ : q₀ ≤ 4)
    (hε : 0 < ε) (hCₑ : 0 < Cₑ) (hdecay : 6 < q₀ * (2 - ε)) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ (R : ℝ), 1 ≤ R → flowV L β * R ^ 2 ≤ 1 →
      (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ (n : ℝ) * R →
        phi L β θ ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L β) ^ (-2 + ε) ∧
        (markedKernelHat L β θ).re ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L β) ^ (-4 + 2 * ε)) →
      ∀ (g : (Fin 6 → ℤ) → ℝ), (∀ x, 0 ≤ g x) → Summable g →
      (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * corrLength L β → (∑' x : Fin 6 → ℤ, ((g x : ℝ) : ℂ) • mFourier x θ) = 0) →
      (∀ H : ↥(binaryHierarchies n), ∃ S : Finset ↥H.1, S.card = n / 2 ∧
        (∀ A ∈ S, 1 < A.1.card) ∧ ∀ A ∈ S, ∀ B ∈ S,
          TreeGraph.parOf H.1 A ≠ some B) ∧
      ∀ k : Fin 3 → UnitAddTorus (Fin 6), (∑ i, k i) = 0 →
        (∀ i, torusFreqNorm (k i) * corrLength L β ≤ (n : ℝ) * R) →
        let T₃ := fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) => (percolationMeasure L β
          {ω | p.1 ∈ cluster ω 0 ∧ p.2 ∈ cluster ω 0}).toReal
        let f := fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
          (T₃ p : ℂ) * mFourier p.1 (k 1) * mFourier p.2 (k 2)
        Summable f ∧ ‖∑' p, f p‖ ≤
          C * flowV L β * (1 + (n : ℝ) * R) ^ 2 *
            ∏ i : Fin 3, chiReal L β * (1 + torusFreqNorm (k i) * corrLength L β) ^ (-2 + ε) := by
  have _ := h_fourier_tree_estimate
  have _ := hc₀
  have _ := hc₀1
  refine ⟨Cₑ, hCₑ, 0, fun L _ T _ β hβ _ _ R hR _ hbd g _ _ _ => ?_⟩
  refine ⟨fun H => Auxiliary216.exists_independent n hn H, fun k _ hk => ?_⟩
  intro T₃ f
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hm2 : (volumeMoment L β 2).toReal = chiReal L β * zetaReal L β :=
    volumeSecondMoment_toReal_eq hβ
  have hζ : 0 ≤ zetaReal L β := div_nonneg ENNReal.toReal_nonneg hχ.le
  have hε2 : ε < 1 / 2 := by nlinarith
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hnR : 1 ≤ (n : ℝ) * R := by nlinarith
  have hξ : 0 ≤ corrLength L β := Real.sqrt_nonneg _
  set χ := chiReal L β with hχdef
  set ζ := zetaReal L β with hζdef
  set t : ℝ := 1 + (n : ℝ) * R with ht
  have ht1 : 1 ≤ t := by linarith
  have hx0 : ∀ i, 0 ≤ torusFreqNorm (k i) * corrLength L β := fun i =>
    mul_nonneg (Auxiliary216.torusFreqNorm_nonneg _) hξ
  have hpos : ∀ i, 0 < (1 + torusFreqNorm (k i) * corrLength L β) ^ (-2 + ε) := fun i =>
    Real.rpow_pos_of_pos (by have := hx0 i; positivity) _
  have hkey : ∀ i, (markedKernelHat L β (k i)).re ≤
      (Real.sqrt Cₑ * (1 + torusFreqNorm (k i) * corrLength L β) ^ (-2 + ε)) ^ 2 := by
    intro i
    have := (hbd (k i) (hk i)).2
    rw [mul_pow, Real.sq_sqrt hCₑ.le, Auxiliary216.rpow_sq_eq _ _ (by linarith [hx0 i])]
    exact this
  have hP : ∀ i, 0 < Real.sqrt Cₑ * (1 + torusFreqNorm (k i) * corrLength L β) ^ (-2 + ε) :=
    fun i => mul_pos (Real.sqrt_pos.2 hCₑ) (hpos i)
  obtain ⟨hsum, hnorm⟩ := Auxiliary216.three_point_bound hβ (k 1) (k 2) _ _ (hP 1) (hP 2) (hkey 1) (hkey 2)
  refine ⟨hsum, hnorm.trans ?_⟩
  have hk0 := Auxiliary216.one_le_sq_mul_rpow t (torusFreqNorm (k 0) * corrLength L β) ε ht1 (hx0 0)
    (by linarith [hk 0]) hε.le (by linarith)
  rw [Fin.prod_univ_three, hm2, show flowV L (β : ℝ) = ζ / χ ^ 2 from rfl]
  have hp1 := hpos 1
  have hp2 := hpos 2
  set p0 := (1 + torusFreqNorm (k 0) * corrLength L β) ^ (-2 + ε)
  set p1 := (1 + torusFreqNorm (k 1) * corrLength L β) ^ (-2 + ε)
  set p2 := (1 + torusFreqNorm (k 2) * corrLength L β) ^ (-2 + ε)
  have e1 : χ * ζ * (Real.sqrt Cₑ * p1 * (Real.sqrt Cₑ * p2)) = χ * ζ * Cₑ * p1 * p2 := by
    have := Real.mul_self_sqrt hCₑ.le
    calc _ = χ * ζ * (Real.sqrt Cₑ * Real.sqrt Cₑ) * p1 * p2 := by ring
      _ = _ := by rw [this]
  have e2 : Cₑ * (ζ / χ ^ 2) * t ^ 2 * (χ * p0 * (χ * p1) * (χ * p2)) =
      χ * ζ * Cₑ * p1 * p2 * (t ^ 2 * p0) := by
    field_simp
  rw [e1, e2]
  have h0 : 0 ≤ χ * ζ * Cₑ * p1 * p2 := by positivity
  simpa using mul_le_mul_of_nonneg_left hk0 h0

end Z6
