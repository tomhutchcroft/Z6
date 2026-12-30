module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
/-!
# Positivity of exterior deficits
sec:foundations
-/
public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary47
theorem displacement_term_eq_vertexDeficit (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (x y u z : Fin 6 → ℤ) :
    (twoPointOff L β A x u * twoPointOff L β A y (u + z)).toReal -
      (percolationMeasure L β
        {ω | u ∈ clusterOff A ω x ∧ u + z ∈ clusterOff A ω y ∧
          clusterOff A ω x ≠ clusterOff A ω y}).toReal =
      vertexDeficit L β A x u y (u + z) := by
  have hevent :
      {ω : Bond → Bool | u ∈ clusterOff A ω x ∧ u + z ∈ clusterOff A ω y ∧
        clusterOff A ω x ≠ clusterOff A ω y} =
      {ω : Bond → Bool | u ∈ clusterOff A ω x ∧ u + z ∈ clusterOff A ω y ∧
        y ∉ clusterOff A ω x} := by
    ext ω
    constructor
    · rintro ⟨hu, hv, hne⟩
      exact ⟨hu, hv,
        (clusterOff_ne_iff_not_mem_of_marks A ω x y u (u + z) hu hv).1 hne⟩
    · rintro ⟨hu, hv, hnot⟩
      exact ⟨hu, hv,
        (clusterOff_ne_iff_not_mem_of_marks A ω x y u (u + z) hu hv).2 hnot⟩
  rw [hevent]
  simp only [vertexDeficit]
def displacementShear :
    ((Fin 6 → ℤ) × (Fin 6 → ℤ)) ≃ ((Fin 6 → ℤ) × (Fin 6 → ℤ)) where
  toFun p := (p.2, p.2 + p.1)
  invFun p := (p.2 - p.1, p.1)
  left_inv := by
    intro p
    ext <;> simp
  right_inv := by
    intro p
    ext <;> simp
theorem displacement_deficit_mass {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
      (twoPointOff L β A x p.2 * twoPointOff L β A y (p.2 + p.1)).toReal -
        (percolationMeasure L β
          {ω | p.2 ∈ clusterOff A ω x ∧ p.2 + p.1 ∈ clusterOff A ω y ∧
            clusterOff A ω x ≠ clusterOff A ω y}).toReal) ∧
    (∑' z : Fin 6 → ℤ, ∑' u : Fin 6 → ℤ,
      ((twoPointOff L β A x u * twoPointOff L β A y (u + z)).toReal -
        (percolationMeasure L β
          {ω | u ∈ clusterOff A ω x ∧ u + z ∈ clusterOff A ω y ∧
            clusterOff A ω x ≠ clusterOff A ω y}).toReal)) =
      offDeficit L β A 1 1 x y := by
  have hs := (offDeficit_one_eq_tsum_vertex hβ A x y).1
  have hmass := (offDeficit_one_eq_tsum_vertex hβ A x y).2
  have hs' : Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
      vertexDeficit L β A x p.2 y (p.2 + p.1)) :=
    (displacementShear.summable_iff).mpr hs
  have heq (p : (Fin 6 → ℤ) × (Fin 6 → ℤ)) :
      (twoPointOff L β A x p.2 * twoPointOff L β A y (p.2 + p.1)).toReal -
        (percolationMeasure L β
          {ω | p.2 ∈ clusterOff A ω x ∧ p.2 + p.1 ∈ clusterOff A ω y ∧
            clusterOff A ω x ≠ clusterOff A ω y}).toReal =
      vertexDeficit L β A x p.2 y (p.2 + p.1) :=
    displacement_term_eq_vertexDeficit L β A x y p.2 p.1
  refine ⟨by simpa only [heq] using hs', ?_⟩
  simp_rw [displacement_term_eq_vertexDeficit]
  rw [← hs'.tsum_prod]
  have hshear : (∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ),
      vertexDeficit L β A x p.2 y (p.2 + p.1)) =
      ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ),
        vertexDeficit L β A x p.1 y p.2 := by
    simpa only [displacementShear, Equiv.coe_fn_mk] using
      (displacementShear.tsum_eq fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        vertexDeficit L β A x p.1 y p.2)
  rw [hshear]
  exact hmass.symm
def attachCandidates (L : ℕ) (A : Finset (Fin 6 → ℤ)) : Finset (Fin 6 → ℤ) :=
  A.biUnion fun a =>
    (Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))).image
      (fun d => a + d)
theorem attachWeight_zero_of_notMem (L : ℕ) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (hx : x ∉ attachCandidates L A) :
    attachWeight L A x = 0 := by
  unfold attachWeight
  apply Finset.sum_eq_zero
  intro a ha
  have hbox : x - a ∉
      Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ)) := by
    intro hmem
    apply hx
    unfold attachCandidates
    apply Finset.mem_biUnion.mpr
    refine ⟨a, ha, Finset.mem_image.mpr ⟨x - a, hmem, ?_⟩⟩
    simp
  exact Bridge.interaction_eq_zero_of_notMem L (x - a) hbox
theorem double_tsum_eq_finite {α : Type*} (S : Finset α) (f : α → α → ℝ)
    (hx : ∀ x ∉ S, ∀ y, f x y = 0)
    (hy : ∀ y ∉ S, ∀ x, f x y = 0) :
    (∑' x, ∑' y, f x y) = ∑ x ∈ S, ∑ y ∈ S, f x y := by
  rw [tsum_eq_sum (s := S)]
  · apply Finset.sum_congr rfl
    intro x hxS
    rw [tsum_eq_sum (s := S)]
    intro y hyS
    exact hy y hyS x
  · intro x hxS
    simp only [hx x hxS, tsum_zero]

noncomputable def attachCandidatesOff (L : ℕ) (A : Finset (Fin 6 → ℤ)) :
    Finset {x : Fin 6 → ℤ // x ∉ A} :=
  open Classical in (attachCandidates L A).subtype (fun x => x ∉ A)

theorem attachWeight_zero_of_notMem_off (L : ℕ) (A : Finset (Fin 6 → ℤ))
    (x : {x : Fin 6 → ℤ // x ∉ A}) (hx : x ∉ attachCandidatesOff L A) :
    attachWeight L A x = 0 := by
  apply attachWeight_zero_of_notMem
  intro hmem
  apply hx
  change x ∈ (attachCandidates L A).subtype (fun x => x ∉ A)
  exact Finset.mem_subtype.mpr hmem

theorem summable_displacement_section {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    Summable (fun z : Fin 6 → ℤ =>
      ∑' u : Fin 6 → ℤ, vertexDeficit L β A x u y (u + z)) := by
  have h := (displacement_deficit_mass hβ A x y).1.prod
  simpa only [displacement_term_eq_vertexDeficit] using h

theorem qDispAt_eq_boundaryDeficit {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) :
    Summable (fun z : Fin 6 → ℤ =>
      ∑' x : {x : Fin 6 → ℤ // x ∉ A}, ∑' y : {y : Fin 6 → ℤ // y ∉ A},
        attachWeight L A x * attachWeight L A y *
          ∑' u : Fin 6 → ℤ, vertexDeficit L β A x u y (u + z)) ∧
    (∑' z : Fin 6 → ℤ,
      ∑' x : {x : Fin 6 → ℤ // x ∉ A}, ∑' y : {y : Fin 6 → ℤ // y ∉ A},
        attachWeight L A x * attachWeight L A y *
          ∑' u : Fin 6 → ℤ, vertexDeficit L β A x u y (u + z)) =
      boundaryDeficit L β A 1 1 := by
  let S := attachCandidatesOff L A
  let f : (Fin 6 → ℤ) → {x : Fin 6 → ℤ // x ∉ A} →
      {y : Fin 6 → ℤ // y ∉ A} → ℝ := fun z x y =>
    attachWeight L A x * attachWeight L A y *
      ∑' u : Fin 6 → ℤ, vertexDeficit L β A x u y (u + z)
  have hzeroX (z : Fin 6 → ℤ) (x : {x : Fin 6 → ℤ // x ∉ A})
      (hx : x ∉ S) (y : {y : Fin 6 → ℤ // y ∉ A}) : f z x y = 0 := by
    simp [f, attachWeight_zero_of_notMem_off L A x hx]
  have hzeroY (z : Fin 6 → ℤ) (y : {y : Fin 6 → ℤ // y ∉ A})
      (hy : y ∉ S) (x : {x : Fin 6 → ℤ // x ∉ A}) : f z x y = 0 := by
    simp [f, attachWeight_zero_of_notMem_off L A y hy]
  have hreduce (z : Fin 6 → ℤ) :
      (∑' x : {x : Fin 6 → ℤ // x ∉ A}, ∑' y : {y : Fin 6 → ℤ // y ∉ A},
        f z x y) = ∑ x ∈ S, ∑ y ∈ S, f z x y :=
    double_tsum_eq_finite S (f z) (hzeroX z) (hzeroY z)
  have hxy (x y : {v : Fin 6 → ℤ // v ∉ A}) : Summable (fun z => f z x y) := by
    exact (summable_displacement_section hβ A x y).mul_left _
  have hfinite : Summable (fun z : Fin 6 → ℤ => ∑ x ∈ S, ∑ y ∈ S, f z x y) := by
    apply summable_sum
    intro x hx
    apply summable_sum
    intro y hy
    exact hxy x y
  refine ⟨by simpa only [f, hreduce] using hfinite, ?_⟩
  have hboundary : boundaryDeficit L β A 1 1 =
      ∑ x ∈ S, ∑ y ∈ S,
        attachWeight L A x * attachWeight L A y * offDeficit L β A 1 1 x y := by
    unfold boundaryDeficit
    exact double_tsum_eq_finite S _
      (fun x hx y => by simp [attachWeight_zero_of_notMem_off L A x hx])
      (fun y hy x => by simp [attachWeight_zero_of_notMem_off L A y hy])
  calc
    (∑' z, ∑' x : {x : Fin 6 → ℤ // x ∉ A}, ∑' y : {y : Fin 6 → ℤ // y ∉ A},
      f z x y) = ∑' z, ∑ x ∈ S, ∑ y ∈ S, f z x y := tsum_congr hreduce
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑' z, f z x y := by
      rw [Summable.tsum_finsetSum (fun x _ => summable_sum fun y _ => hxy x y)]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Summable.tsum_finsetSum (fun y _ => hxy x y)]
    _ = boundaryDeficit L β A 1 1 := by
      rw [hboundary]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      simp only [f]
      rw [tsum_mul_left]
      have hmassxy := (displacement_deficit_mass hβ A x y).2
      simp_rw [displacement_term_eq_vertexDeficit] at hmassxy
      exact congrArg (fun t : ℝ => attachWeight L A x * attachWeight L A y * t)
        hmassxy

theorem offMoment_one_le_susceptibility (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    offMoment L β A 1 x ≤ susceptibility L β := by
  calc
    offMoment L β A 1 x ≤
        ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ∂percolationMeasure L β := by
      unfold offMoment
      simp only [pow_one]
      apply lintegral_mono
      intro ω
      change ((clusterOff A ω x).encard : ℝ≥0∞) ≤
        ((cluster ω x).encard : ℝ≥0∞)
      exact ENat.toENNReal_le.2
        (Set.encard_le_encard (clusterOff_subset_cluster A ω x))
    _ = susceptibility L β := by
      have h := lintegral_cluster_add L β 0 x (fun K => (K.encard : ℝ≥0∞))
      simpa only [zero_add, (add_left_injective x).encard_image, susceptibility] using h

theorem attachWeight_tsum_le_card {L : ℕ} (hL : 1 ≤ L)
    (A : Finset (Fin 6 → ℤ)) :
    (∑' x : {x : Fin 6 → ℤ // x ∉ A}, ENNReal.ofReal (attachWeight L A x)) ≤
      (A.card : ℝ≥0∞) := by
  have hrow (a : Fin 6 → ℤ) :
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L (x - a)) = 1 := by
    calc
      (∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L (x - a))) =
          ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L x) :=
        (Equiv.subRight a).tsum_eq
          (fun x : Fin 6 → ℤ => ENNReal.ofReal (interaction L x))
      _ = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
        simp
  calc
    (∑' x : {x : Fin 6 → ℤ // x ∉ A}, ENNReal.ofReal (attachWeight L A x)) ≤
        ∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) :=
      tsum_comp_le_tsum_of_injective
        (Subtype.val_injective (p := fun x : Fin 6 → ℤ => x ∉ A))
        (fun x : Fin 6 → ℤ => ENNReal.ofReal (attachWeight L A x))
    _ = (A.card : ℝ≥0∞) := by
      simp only [attachWeight,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _),
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), hrow,
        Finset.sum_const, nsmul_eq_mul, mul_one]

theorem attachWeight_sum_le_card {L : ℕ} (hL : 1 ≤ L)
    (A : Finset (Fin 6 → ℤ)) :
    ∑ x ∈ attachCandidatesOff L A, attachWeight L A x ≤ (A.card : ℝ) := by
  let S := attachCandidatesOff L A
  have hnonneg : 0 ≤ ∑ x ∈ S, attachWeight L A x :=
    Finset.sum_nonneg fun x _ => attachWeight_nonneg L A x
  have h := attachWeight_tsum_le_card hL A
  have hzero (x : {x : Fin 6 → ℤ // x ∉ A}) (hx : x ∉ S) :
      ENNReal.ofReal (attachWeight L A x) = 0 := by
    rw [attachWeight_zero_of_notMem_off L A x hx, ENNReal.ofReal_zero]
  rw [tsum_eq_sum hzero] at h
  rw [← ENNReal.ofReal_sum_of_nonneg
    (f := fun x : {x : Fin 6 → ℤ // x ∉ A} => attachWeight L A x)
    (s := S) (fun x _ => attachWeight_nonneg L A x)] at h
  have hr := ENNReal.toReal_mono (show (A.card : ℝ≥0∞) ≠ ⊤ by simp) h
  simpa only [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_natCast] using hr

theorem offDeficit_one_le_moments {L : ℕ} {β : ℝ≥0}
    (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    offDeficit L β U 1 1 x y ≤
      (offMoment L β U 1 x).toReal * (offMoment L β U 1 y).toReal := by
  unfold offDeficit
  exact sub_le_self _ ENNReal.toReal_nonneg

theorem boundaryDeficit_one_le_card_sq {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) :
    boundaryDeficit L β A 1 1 ≤
      (A.card : ℝ) ^ 2 * (susceptibility L β).toReal ^ 2 := by
  let S := attachCandidatesOff L A
  let c : ℝ := (susceptibility L β).toReal
  have hχ : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hmx (x : Fin 6 → ℤ) :
      (offMoment L β A 1 x).toReal ≤ c :=
    ENNReal.toReal_mono hχ (offMoment_one_le_susceptibility L β A x)
  have hq (x y : Fin 6 → ℤ) : offDeficit L β A 1 1 x y ≤ c ^ 2 := by
    calc
      offDeficit L β A 1 1 x y ≤
          (offMoment L β A 1 x).toReal * (offMoment L β A 1 y).toReal :=
        offDeficit_one_le_moments A x y
      _ ≤ c ^ 2 := by
        rw [pow_two]
        gcongr
        · exact hmx x
        · exact hmx y
  have hreduce : boundaryDeficit L β A 1 1 =
      ∑ x ∈ S, ∑ y ∈ S,
        attachWeight L A x * attachWeight L A y * offDeficit L β A 1 1 x y := by
    unfold boundaryDeficit
    exact double_tsum_eq_finite S _
      (fun x hx y => by simp [attachWeight_zero_of_notMem_off L A x hx])
      (fun y hy x => by simp [attachWeight_zero_of_notMem_off L A y hy])
  let w : ℝ := ∑ x ∈ S, attachWeight L A x
  have hw0 : 0 ≤ w := Finset.sum_nonneg fun x _ => attachWeight_nonneg L A x
  have hw : w ≤ A.card := attachWeight_sum_le_card hL A
  have hbound : boundaryDeficit L β A 1 1 ≤ w ^ 2 * c ^ 2 := by
    rw [hreduce]
    calc
      (∑ x ∈ S, ∑ y ∈ S,
        attachWeight L A x * attachWeight L A y * offDeficit L β A 1 1 x y) ≤
          ∑ x ∈ S, ∑ y ∈ S, attachWeight L A x * attachWeight L A y * c ^ 2 := by
            apply Finset.sum_le_sum
            intro x hx
            apply Finset.sum_le_sum
            intro y hy
            exact mul_le_mul_of_nonneg_left (hq x y)
              (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L A y))
      _ = w ^ 2 * c ^ 2 := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        simp only [w]
        ring
  calc
    boundaryDeficit L β A 1 1 ≤ w ^ 2 * c ^ 2 := hbound
    _ ≤ (A.card : ℝ) ^ 2 * c ^ 2 := by
      gcongr
    _ = _ := rfl

noncomputable def qDispAt (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) : ℝ :=
  ∑' x : {x : Fin 6 → ℤ // x ∉ A}, ∑' y : {y : Fin 6 → ℤ // y ∉ A},
    attachWeight L A x * attachWeight L A y *
      ∑' u : Fin 6 → ℤ, vertexDeficit L β A x u y (u + z)

theorem qDispAt_nonneg (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    0 ≤ qDispAt L β A z := by
  unfold qDispAt
  apply tsum_nonneg
  intro x
  apply tsum_nonneg
  intro y
  apply mul_nonneg
  · exact mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L A y)
  · apply tsum_nonneg
    intro u
    exact vertexDeficit_nonneg L β A x u y (u + z)

theorem qDispAt_sum (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) :
    Summable (qDispAt L β A) ∧
      (∑' z, qDispAt L β A z) = boundaryDeficit L β A 1 1 := by
  exact qDispAt_eq_boundaryDeficit hβ A

theorem qDispAt_le_boundary {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    qDispAt L β A z ≤ boundaryDeficit L β A 1 1 := by
  have h := (qDispAt_sum L β hβ A).1.sum_le_tsum ({z} : Finset (Fin 6 → ℤ))
    (fun w _ => qDispAt_nonneg L β A w)
  simpa only [Finset.sum_singleton, (qDispAt_sum L β hβ A).2] using h

theorem lossQDisp_eq_average_qDispAt (L : ℕ) (β : ℝ≥0)
    (z : Fin 6 → ℤ) :
    lossQDisp L β z = clusterAverageReal L β (finLift (fun A => qDispAt L β A z)) := by
  unfold lossQDisp qDispAt
  congr 1
  funext K
  unfold finLift
  split_ifs with hK
  · simp_rw [displacement_term_eq_vertexDeficit]
  · rfl

private noncomputable def qSection (L : ℕ) (β : ℝ≥0)
    (z : Fin 6 → ℤ) (ω : Bond → Bool) : ℝ :=
  finLift (fun A => qDispAt L β A z) (cluster ω 0) /
    ((cluster ω 0).encard : ℝ≥0∞).toReal

private theorem qSection_nonneg (L : ℕ) (β : ℝ≥0)
    (z : Fin 6 → ℤ) (ω : Bond → Bool) :
    0 ≤ qSection L β z ω := by
  unfold qSection
  apply div_nonneg
  · unfold finLift
    split_ifs with h
    · exact qDispAt_nonneg L β h.toFinset z
    · exact le_rfl
  · exact ENNReal.toReal_nonneg

private theorem qSection_aemeasurable {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Fin 6 → ℤ) :
    AEMeasurable (qSection L β z) (percolationMeasure L β) := by
  have h := (aemeasurable_comp_cluster' hβ
    (fun K => ENNReal.ofReal (finLift (fun A => qDispAt L β A z) K))).ennreal_toReal
  have h' : AEMeasurable
      (fun ω => finLift (fun A => qDispAt L β A z) (cluster ω 0))
      (percolationMeasure L β) := by
    convert h using 1
    funext ω
    apply (ENNReal.toReal_ofReal _).symm
    unfold finLift
    split_ifs with hK
    · exact qDispAt_nonneg L β hK.toFinset z
    · exact le_rfl
  exact h'.div measurable_encard_cluster.ennreal_toReal.aemeasurable

private theorem qSection_tsum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ω : Bond → Bool) :
    (∑' z : Fin 6 → ℤ, qSection L β z ω) =
      finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal := by
  rw [show (∑' z : Fin 6 → ℤ, qSection L β z ω) =
      (∑' z : Fin 6 → ℤ,
        finLift (fun A => qDispAt L β A z) (cluster ω 0)) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal from by
      simp only [qSection, tsum_div_const]]
  by_cases hfin : (cluster ω 0).Finite
  · simp only [finLift, dite_eq_left hfin]
    exact congrArg (· / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      ((qDispAt_sum L β hβ hfin.toFinset).2)
  · simp [finLift, hfin]

private theorem qSection_tsum_le {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ω : Bond → Bool) :
    (∑' z : Fin 6 → ℤ, qSection L β z ω) ≤
      ((cluster ω 0).encard : ℝ≥0∞).toReal ^ 2 *
        (susceptibility L β).toReal ^ 2 := by
  rw [qSection_tsum hβ]
  by_cases hfin : (cluster ω 0).Finite
  · let A := hfin.toFinset
    have hA : 0 ∈ A := by
      simp only [A, Set.Finite.mem_toFinset]
      exact mem_cluster_self ω 0
    have hcard : (1 : ℝ) ≤ A.card := by
      exact_mod_cast Finset.one_le_card.mpr ⟨0, hA⟩
    have hbound := boundaryDeficit_one_le_card_sq hL hβ A
    simp only [finLift, dite_eq_left hfin] at *
    rw [show ((cluster ω 0).encard : ℝ≥0∞).toReal = (A.card : ℝ) by
      simp [A, hfin.encard_eq_coe_toFinset_card]]
    exact (div_le_self (by
      exact boundaryDeficit_nonneg_of_off L β
        (fun U k l hk hl x y => offDeficit_nonneg hβ U k l hk hl x y)
        A 1 1 (by omega) (by omega)) hcard).trans hbound
  · simp [finLift, hfin, mul_nonneg]

private theorem qSection_summable {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ω : Bond → Bool) :
    Summable (fun z : Fin 6 → ℤ => qSection L β z ω) := by
  by_cases hfin : (cluster ω 0).Finite
  · simpa only [qSection, finLift, dite_eq_left hfin] using
      (qDispAt_sum L β hβ hfin.toFinset).1.div_const
        ((cluster ω 0).encard : ℝ≥0∞).toReal
  · simp [qSection, finLift, hfin]

private theorem qSection_enorm_tsum_lt_top {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, ∑' z : Fin 6 → ℤ, ‖qSection L β z ω‖ₑ
      ∂percolationMeasure L β) < ⊤ := by
  let c : ℝ := (susceptibility L β).toReal ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  have hpoint (ω : Bond → Bool) :
      (∑' z : Fin 6 → ℤ, ‖qSection L β z ω‖ₑ) ≤
        ((cluster ω 0).encard : ℝ≥0∞) ^ 2 * ENNReal.ofReal c := by
    have heq : (∑' z : Fin 6 → ℤ, ‖qSection L β z ω‖ₑ) =
        ENNReal.ofReal (∑' z : Fin 6 → ℤ, qSection L β z ω) := by
      calc
        _ = ∑' z : Fin 6 → ℤ, ENNReal.ofReal (qSection L β z ω) :=
          tsum_congr fun z => Real.eNorm_eq_ofReal (qSection_nonneg L β z ω)
        _ = _ := (ENNReal.ofReal_tsum_of_nonneg (qSection_nonneg L β · ω)
          (qSection_summable hβ ω)).symm
    rw [heq]
    calc
      ENNReal.ofReal (∑' z, qSection L β z ω) ≤
          ENNReal.ofReal (((cluster ω 0).encard : ℝ≥0∞).toReal ^ 2 * c) :=
        ENNReal.ofReal_le_ofReal (qSection_tsum_le hL hβ ω)
      _ ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ 2 * ENNReal.ofReal c := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg]
        gcongr
        exact ENNReal.ofReal_toReal_le
  have h := lintegral_mono (μ := percolationMeasure L β) hpoint
  rw [lintegral_mul_const _ (measurable_encard_cluster.pow_const 2)] at h
  exact lt_of_le_of_lt h (ENNReal.mul_lt_top
    (lintegral_encard_pow_lt_top hβ 2) (by simp))

theorem lossQDisp_summable_and_mass {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Summable (lossQDisp L β) ∧
      (∑' z, lossQDisp L β z) = lossQ L β := by
  let g : (Fin 6 → ℤ) → ℝ≥0∞ := fun z =>
    ∫⁻ ω, ‖qSection L β z ω‖ₑ ∂percolationMeasure L β
  have hgm (z : Fin 6 → ℤ) :
      AEMeasurable (fun ω => ‖qSection L β z ω‖ₑ)
        (percolationMeasure L β) :=
    (qSection_aemeasurable hβ z).eNorm
  have hgt : (∑' z, g z) < ⊤ := by
    rw [← lintegral_tsum hgm]
    exact qSection_enorm_tsum_lt_top hL hβ
  have hgi (z : Fin 6 → ℤ) : g z < ⊤ :=
    (le_tsum g z).trans_lt hgt
  have hi (z : Fin 6 → ℤ) :
      Integrable (qSection L β z) (percolationMeasure L β) := by
    refine ⟨(qSection_aemeasurable hβ z).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact hgi z
  have hmeas (z : Fin 6 → ℤ) :
      AEStronglyMeasurable (qSection L β z) (percolationMeasure L β) :=
    (hi z).aestronglyMeasurable
  have hsum : Summable (fun z => ∫ ω, qSection L β z ω ∂percolationMeasure L β) := by
    apply Summable.of_nonneg_of_le
      (fun z => integral_nonneg fun ω => qSection_nonneg L β z ω)
      (fun z => ?_) (ENNReal.summable_toReal hgt.ne)
    ·
      have h := eNorm_integral_le_lintegral_eNorm
        (μ := percolationMeasure L β) (qSection L β z)
      rw [Real.eNorm_eq_ofReal (integral_nonneg fun ω => qSection_nonneg L β z ω)] at h
      have hr := ENNReal.toReal_mono (hgi z).ne h
      simpa only [ENNReal.toReal_ofReal (integral_nonneg fun ω =>
        qSection_nonneg L β z ω)] using hr
  have heq (z : Fin 6 → ℤ) :
      lossQDisp L β z = ∫ ω, qSection L β z ω ∂percolationMeasure L β := by
    rw [lossQDisp_eq_average_qDispAt]
    rfl
  refine ⟨by convert hsum using 1; funext z; exact heq z, ?_⟩
  simp_rw [heq]
  rw [← integral_tsum hmeas (by simpa only [g] using hgt.ne)]
  simp_rw [qSection_tsum hβ]
  rfl

private theorem allClustersFinite_ae {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β,
      ∀ x : Fin 6 → ℤ, (cluster ω x).Finite := by
  rw [ae_all_iff]
  intro x
  have hm : Measurable (fun ω : Bond → Bool =>
      ((cluster ω x).encard : ℝ≥0∞)) :=
    Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)
  have hc : (∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞)
      ∂percolationMeasure L β) = susceptibility L β := by
    have h := lintegral_cluster_add L β 0 x
      (fun C => (C.encard : ℝ≥0∞))
    simpa only [zero_add, (add_left_injective x).encard_image, susceptibility] using h
  filter_upwards [ae_lt_top' hm.aemeasurable
    (hc ▸ (susceptibility_lt_top hβ).ne)] with ω hω
  exact Set.encard_lt_top_iff.mp (ENat.toENNReal_lt_top.mp hω)

private noncomputable def pAt (L : ℕ) (z : Fin 6 → ℤ)
    (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : ℝ≥0∞ := by
  classical
  exact ∑' B : clustersOff A ω,
    if (B.1).Finite then
      mergeRate L (A : Set (Fin 6 → ℤ)) B.1 ^ 2 *
        ∑' u : (A : Set (Fin 6 → ℤ)), ∑' v : B.1,
          if (v : Fin 6 → ℤ) - u = z then (1 : ℝ≥0∞) else 0
    else 0

private noncomputable def pAtMass (L : ℕ)
    (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool) : ℝ≥0∞ := by
  classical
  exact ∑' B : clustersOff A ω,
    if (B.1).Finite then
      ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        (B.1.encard : ℝ≥0∞) * mergeRate L (A : Set (Fin 6 → ℤ)) B.1 ^ 2
    else 0

private theorem pAt_measurable (L : ℕ) (z : Fin 6 → ℤ)
    (A : Finset (Fin 6 → ℤ)) : Measurable (pAt L z A) := by
  classical
  let H : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun B =>
    if B.Finite then mergeRate L (A : Set (Fin 6 → ℤ)) B ^ 2 *
      ∑' u : (A : Set (Fin 6 → ℤ)), ∑' v : B,
        if (v : Fin 6 → ℤ) - u = z then (1 : ℝ≥0∞) else 0
    else 0
  change Measurable (fun ω => ∑' B : clustersOff A ω, H B.1)
  exact Auxiliary45.measurable_tsum_clustersOff A H (by intro B hB; simp [H, hB])

private theorem pAt_tsum (L : ℕ) (A : Finset (Fin 6 → ℤ))
    (ω : Bond → Bool) :
    (∑' z : Fin 6 → ℤ, pAt L z A ω) = pAtMass L A ω := by
  classical
  unfold pAt pAtMass
  rw [tsum_comm]
  apply tsum_congr
  intro B
  by_cases hB : (B.1).Finite
  · simp only [hB, ↓reduceIte]
    rw [ENNReal.tsum_mul_left, displacement_count_mass]
    ac_rfl
  · simp only [hB, ↓reduceIte, tsum_zero]

private theorem pAt_eq_original (L : ℕ) (z : Fin 6 → ℤ)
    (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool)
    (hroot : cluster ω 0 = (A : Set (Fin 6 → ℤ)))
    (hall : ∀ x : Fin 6 → ℤ, (cluster ω x).Finite) :
    pAt L z A ω =
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ (A : Set (Fin 6 → ℤ))},
        mergeRate L (A : Set (Fin 6 → ℤ)) B.1 ^ 2 *
          ∑' u : (A : Set (Fin 6 → ℤ)), ∑' v : B.1,
            if (v : Fin 6 → ℤ) - u = z then (1 : ℝ≥0∞) else 0 := by
  classical
  unfold pAt
  rw [Auxiliary45.clustersOff_eq_of_root_cluster_eq ω A hroot]
  apply tsum_congr
  intro B
  have hB : (B.1).Finite := by
    obtain ⟨x, hx⟩ := B.2.1
    exact hx ▸ hall x
  simp only [hB, ↓reduceIte]

private theorem pAtMass_eq_original (L : ℕ)
    (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool)
    (hroot : cluster ω 0 = (A : Set (Fin 6 → ℤ)))
    (hall : ∀ x : Fin 6 → ℤ, (cluster ω x).Finite) :
    pAtMass L A ω =
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ (A : Set (Fin 6 → ℤ))},
        ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
          (B.1.encard : ℝ≥0∞) * mergeRate L (A : Set (Fin 6 → ℤ)) B.1 ^ 2 := by
  classical
  unfold pAtMass
  rw [Auxiliary45.clustersOff_eq_of_root_cluster_eq ω A hroot]
  apply tsum_congr
  intro B
  have hB : (B.1).Finite := by
    obtain ⟨x, hx⟩ := B.2.1
    exact hx ▸ hall x
  simp only [hB, ↓reduceIte]

private noncomputable def pSection (L : ℕ) (_β : ℝ≥0)
    (z : Fin 6 → ℤ) (ω : Bond → Bool) : ℝ≥0∞ :=
  finLift (fun A => pAt L z A ω) (cluster ω 0) /
    ((cluster ω 0).encard : ℝ≥0∞)

private noncomputable def pMassSection (L : ℕ) (_β : ℝ≥0)
    (ω : Bond → Bool) : ℝ≥0∞ :=
  finLift (fun A => pAtMass L A ω) (cluster ω 0) /
    ((cluster ω 0).encard : ℝ≥0∞)

private theorem pSection_aemeasurable {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Fin 6 → ℤ) :
    AEMeasurable (pSection L β z) (percolationMeasure L β) := by
  have hnum := aemeasurable_comp_cluster hβ
    (F := fun ω K => finLift (fun A => pAt L z A ω) K)
    (fun A => by simpa [finLift] using pAt_measurable L z A)
  exact hnum.div measurable_encard_cluster.aemeasurable

private theorem pSection_tsum (L : ℕ) (β : ℝ≥0) (ω : Bond → Bool) :
    (∑' z : Fin 6 → ℤ, pSection L β z ω) = pMassSection L β ω := by
  unfold pSection pMassSection
  simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  congr 1
  by_cases hfin : (cluster ω 0).Finite
  · simp only [finLift, dite_eq_left hfin]
    exact pAt_tsum L hfin.toFinset ω
  · simp [finLift, hfin]

private theorem pSection_eq_raw_ae {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (z : Fin 6 → ℤ) :
    (fun ω => pSection L β z ω) =ᵐ[percolationMeasure L β]
      (fun ω =>
        (∑' B : {B : Set (Fin 6 → ℤ) //
            B ∈ clusters ω ∧ B ≠ cluster ω 0},
          mergeRate L (cluster ω 0) B.1 ^ 2 *
            ∑' u : cluster ω 0, ∑' v : B.1,
              if (v : Fin 6 → ℤ) - u = z then (1 : ℝ≥0∞) else 0) /
          ((cluster ω 0).encard : ℝ≥0∞)) := by
  filter_upwards [ae_encard_cluster_ne_top hβ, allClustersFinite_ae hβ] with ω hf hall
  have hfin : (cluster ω 0).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro h
    exact hf (by rw [h]; rfl)
  let A := hfin.toFinset
  have hroot : cluster ω 0 = (A : Set (Fin 6 → ℤ)) := by
    simp [A]
  change finLift (fun A => pAt L z A ω) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞) = _
  rw [show finLift (fun A => pAt L z A ω) (cluster ω 0) = pAt L z A ω by
    simp [finLift, hfin, A]]
  rw [pAt_eq_original L z A ω hroot hall]
  rw [hroot]

private theorem pMassSection_eq_raw_ae {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (fun ω => pMassSection L β ω) =ᵐ[percolationMeasure L β]
      (fun ω =>
        (∑' B : {B : Set (Fin 6 → ℤ) //
            B ∈ clusters ω ∧ B ≠ cluster ω 0},
          ((cluster ω 0).encard : ℝ≥0∞) *
            (B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1 ^ 2) /
          ((cluster ω 0).encard : ℝ≥0∞)) := by
  filter_upwards [ae_encard_cluster_ne_top hβ, allClustersFinite_ae hβ] with ω hf hall
  have hfin : (cluster ω 0).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro h
    exact hf (by rw [h]; rfl)
  let A := hfin.toFinset
  have hroot : cluster ω 0 = (A : Set (Fin 6 → ℤ)) := by
    simp [A]
  change finLift (fun A => pAtMass L A ω) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞) = _
  rw [show finLift (fun A => pAtMass L A ω) (cluster ω 0) = pAtMass L A ω by
    simp [finLift, hfin, A]]
  rw [pAtMass_eq_original L A ω hroot hall]
  rw [hroot]

theorem lossPDisp_mass {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' z, lossPDisp L β z) = lossP L β := by
  calc
    (∑' z, lossPDisp L β z) =
        ∑' z : Fin 6 → ℤ,
          ∫⁻ ω, pSection L β z ω ∂percolationMeasure L β := by
      apply tsum_congr
      intro z
      exact (lintegral_congr_ae (pSection_eq_raw_ae hβ z)).symm
    _ = ∫⁻ ω, ∑' z : Fin 6 → ℤ, pSection L β z ω
          ∂percolationMeasure L β :=
      (lintegral_tsum fun z => pSection_aemeasurable hβ z).symm
    _ = ∫⁻ ω, pMassSection L β ω ∂percolationMeasure L β := by
      apply lintegral_congr
      intro ω
      exact pSection_tsum L β ω
    _ = lossP L β := by
      exact lintegral_congr_ae (pMassSection_eq_raw_ae hβ)

end Auxiliary47

/-- The conditional positivity and mass identities for the deficits. -/
theorem deficit_positivity_of_inputs
    (h_cluster_conditioning_indep :
      ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
        (x : Fin 6 → ℤ) (E : Set (Bond → Bool)), MeasurableSet E →
        percolationMeasure L β
          ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
          percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
            percolationMeasure L β (closeAt A ⁻¹' E))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∀ (U : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y : Fin 6 → ℤ,
      0 ≤ offDeficit L β U k l x y) ∧
    (∀ (U : Finset (Fin 6 → ℤ)) (x x' y y' : Fin 6 → ℤ),
      0 ≤ vertexDeficit L β U x x' y y') ∧
    (∀ (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ),
      Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        vertexDeficit L β U x p.1 y p.2) ∧
      offDeficit L β U 1 1 x y =
        ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ),
          vertexDeficit L β U x p.1 y p.2) ∧
    (∀ (A : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l →
      0 ≤ boundaryDeficit L β A k l) ∧
    (∀ z : Fin 6 → ℤ, 0 ≤ lossQDisp L β z) ∧
    ∑' z, lossPDisp L β z = lossP L β ∧
    Summable (lossQDisp L β) ∧ ∑' z, lossQDisp L β z = lossQ L β ∧
    0 ≤ lossQ L β := by
  have _ := h_cluster_conditioning_indep
  have hOff : ∀ (U : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l →
      ∀ x y : Fin 6 → ℤ, 0 ≤ offDeficit L β U k l x y :=
    fun U k l hk hl x y => Auxiliary47.offDeficit_nonneg hβ U k l hk hl x y
  have hBoundary : ∀ (A : Finset (Fin 6 → ℤ)) (k l : ℕ),
      1 ≤ k → 1 ≤ l → 0 ≤ boundaryDeficit L β A k l :=
    fun A k l hk hl => Auxiliary47.boundaryDeficit_nonneg_of_off L β hOff A k l hk hl
  have hQ := Auxiliary47.lossQDisp_summable_and_mass hL hβ
  exact ⟨hOff,
    (fun U x x' y y' => Auxiliary47.vertexDeficit_nonneg L β U x x' y y'),
    (fun U x y => Auxiliary47.offDeficit_one_eq_tsum_vertex hβ U x y),
    hBoundary,
    (fun z => Auxiliary47.lossQDisp_nonneg L β z),
    Auxiliary47.lossPDisp_mass hβ,
    hQ.1, hQ.2,
    Auxiliary47.lossQ_nonneg_of_boundary L β hBoundary⟩

end Z6

end
