module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Foundations.RootedLaw
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Proofs.LastVisitPairDeletionBound

/-!
# Contact integrals and cluster exposure

The small-end contact estimate uses symmetry of the contact integral and conditioning on the root
cluster. The unconditioned shape score is translation-invariant and agrees with the score at any
vertex of the shape.
-/

@[expose] public section

open Classical MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary83

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool

noncomputable def contactIntegral (L : ℕ) (β : ℝ≥0)
    (F : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      (A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 * F A B.1)

theorem contactIntegral_rows {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → Set Site → ℝ≥0∞) :
    contactIntegral L β F =
      ∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1 * F (cluster ω 0) B.1
        ∂percolationMeasure L β :=
  (Auxiliary45.lintegral_pair_row_eq_rootBracket hβ F).symm

theorem contactIntegral_mono {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {F H : Set Site → Set Site → ℝ≥0∞}
    (hle : ∀ᵐ ω ∂percolationMeasure L β,
      ∀ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        F (cluster ω 0) B.1 ≤ H (cluster ω 0) B.1) :
    contactIntegral L β F ≤ contactIntegral L β H := by
  rw [contactIntegral_rows hβ, contactIntegral_rows hβ]
  apply lintegral_mono_ae
  filter_upwards [hle] with ω hω
  exact tsum_le_tsum fun B => mul_le_mul_right (hω B) _

theorem contactIntegral_add {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F H : Set Site → Set Site → ℝ≥0∞) :
    contactIntegral L β (fun A B => F A B + H A B) =
      contactIntegral L β F + contactIntegral L β H := by
  simpa only [contactIntegral, mul_add] using
    Auxiliary45.rootBracket_pair_add hβ
      (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * F A B)
      (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * H A B)

theorem contactIntegral_mul {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (d : ℝ≥0∞) (hd : d ≠ ⊤)
    (F : Set Site → Set Site → ℝ≥0∞) :
    contactIntegral L β (fun A B => d * F A B) = d * contactIntegral L β F := by
  simp only [contactIntegral_rows hβ]
  have h (ω : Config) :
      (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1 *
          (d * F (cluster ω 0) B.1)) =
      d * ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1 * F (cluster ω 0) B.1 := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun B => by ac_rfl
  simp_rw [h]
  exact lintegral_const_mul' d _ hd

theorem contactIntegral_swap {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → Set Site → ℝ≥0∞)
    (hF : ∀ z A B, F ((· + z) '' A) ((· + z) '' B) = F A B) :
    contactIntegral L β F = contactIntegral L β (fun A B => F B A) := by
  let H (A B : Set Site) := if A.Finite ∧ B.Finite then mergeRate L A B * F A B else 0
  have hH (z : Site) (A B : Set Site) :
      H ((· + z) '' A) ((· + z) '' B) = H A B := by
    simp only [H, finite_image_iff (add_left_injective z).injOn, Auxiliary45.mergeRate_shift, hF]
  have hm (x y : Site) :
      Measurable fun ω : Config => if cluster ω x = cluster ω y then 0
        else H (cluster ω x) (cluster ω y) := by
    apply Measurable.ite
    · have heq : {ω : Config | cluster ω x = cluster ω y} =
          {ω | y ∈ cluster ω x} := by
        ext ω
        change cluster ω x = cluster ω y ↔ y ∈ cluster ω x
        exact ⟨fun h => h.symm ▸ mem_cluster_self ω y, fun h => (cluster_eq_of_mem h).symm⟩
      rw [heq]
      exact (Bridge.measurable_cluster x) (measurableSet_mem y)
    · exact measurable_const
    · apply Auxiliary45.measurable_pair_of_zero_infinite H
      · intro A B hA
        simp [H, hA]
      · intro A B hB
        simp [H, hB]
  rw [contactIntegral_rows hβ, contactIntegral_rows hβ]
  calc
    _ = ∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
          (B.1.encard : ℝ≥0∞) * H (cluster ω 0) B.1 ∂percolationMeasure L β := by
      apply lintegral_congr_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
      apply tsum_congr
      rintro ⟨B, ⟨x, rfl⟩, _⟩
      simp only [H, hω, and_self, ite_true, mul_assoc]
    _ = ∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
          (B.1.encard : ℝ≥0∞) * H B.1 (cluster ω 0) ∂percolationMeasure L β :=
      Auxiliary45.pair_mass_transport H hH hm L β
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
      apply tsum_congr
      rintro ⟨B, ⟨x, rfl⟩, _⟩
      simp only [H, hω, and_self, ite_true, mul_assoc,
        Auxiliary45.mergeRate_symm L (cluster ω x) (cluster ω 0)]

theorem clusterOff_empty (ω : Config) (x : Site) :
    clusterOff ∅ ω x = cluster ω x := by
  have h : closeAt ∅ ω = ω := by
    funext e
    simp [closeAt]
  rw [clusterOff_of_notMem (Finset.notMem_empty x), h]

private theorem clusterOff_event_eq (U : Finset Site) {A : Set Site} {x y : Site}
    (hx : x ∈ A) (hy : y ∈ A) :
    {ω : Config | clusterOff U ω x = A} = {ω | clusterOff U ω y = A} := by
  have step (x y : Site) (hy : y ∈ A) (ω : Config) (h : clusterOff U ω x = A) :
      clusterOff U ω y = A := by
    have hy' : y ∈ clusterOff U ω x := h ▸ hy
    rcases hy' with ⟨hxU, hxy⟩
    have hyU := Auxiliary49.not_mem_of_mem_cluster_closeAt hxU hxy
    rw [clusterOff_of_notMem hyU, cluster_eq_of_mem hxy, ← clusterOff_of_notMem hxU, h]
  ext ω
  exact ⟨step x y hy ω, step y x hx ω⟩

noncomputable def siteScore (L : ℕ) (b : ℝ) (U : Finset Site)
    (x : Site) (A : Set Site) : ℝ :=
  deriv (fun s : ℝ => Real.log
    (percolationMeasure L s.toNNReal {ω | clusterOff U ω x = A}).toReal) b

noncomputable def shapeScore (L : ℕ) (b : ℝ) (U : Finset Site) (A : Set Site) : ℝ :=
  if h : A.Nonempty then siteScore L b U h.some A else 0

theorem shapeScore_eq (L : ℕ) (b : ℝ) (U : Finset Site)
    {A : Set Site} {x : Site} (hx : x ∈ A) : shapeScore L b U A = siteScore L b U x A := by
  have h : A.Nonempty := ⟨x, hx⟩
  rw [shapeScore, dite_eq_left h, siteScore, siteScore, clusterOff_event_eq U h.some_mem hx]

theorem shapeScore_shift (L : ℕ) (b : ℝ) (z : Site) (A : Set Site) :
    shapeScore L b ∅ ((· + z) '' A) = shapeScore L b ∅ A := by
  by_cases hA : A.Nonempty
  · obtain ⟨x, hx⟩ := hA
    rw [shapeScore_eq L b ∅ (mem_image_of_mem _ hx), shapeScore_eq L b ∅ hx]
    unfold siteScore
    congr 1
    funext s
    simp only [clusterOff_empty]
    congr 2
    rw [← (measurePreserving_shiftConfig L s.toNNReal z).measure_preimage
      (measurableSet_cluster_eq (x + z) _).nullMeasurableSet]
    congr 1
    ext ω
    change cluster (shiftConfig z ω) (x + z) = (· + z) '' A ↔ cluster ω x = A
    rw [cluster_shiftConfig, (add_left_injective z).image_injective.eq_iff]
  · have hz : ¬((· + z) '' A).Nonempty := fun hn => hA (Set.Nonempty.of_image hn)
    simp only [shapeScore, dite_eq_right hA, dite_eq_right hz]

theorem ae_shape_probability_pos {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, ∀ x : Site,
      0 < (percolationMeasure L β {η | cluster η x = cluster ω x}).toReal := by
  let μ := percolationMeasure L β
  have h (x : Site) (A : Finset Site) :
      ∀ᵐ ω ∂μ, cluster ω x = (A : Set Site) → 0 < (μ {η | cluster η x = (A : Set Site)}).toReal := by
    by_cases hp : μ {η | cluster η x = (A : Set Site)} = 0
    · have hnull : ∀ᵐ ω ∂μ, cluster ω x ≠ (A : Set Site) := by
        rw [ae_iff]
        simpa using hp
      filter_upwards [hnull] with ω hω heq
      exact (hω heq).elim
    · exact ae_of_all _ fun _ _ => ENNReal.toReal_pos hp (measure_ne_top _ _)
  have hall (x : Site) := ae_all_iff.2 (h x)
  have hx : ∀ᵐ ω ∂μ, ∀ x : Site, ∀ A : Finset Site,
      cluster ω x = (A : Set Site) → 0 < (μ {η | cluster η x = (A : Set Site)}).toReal :=
    ae_all_iff.2 hall
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, hx] with ω hω hp x
  simpa only [(hω x).coe_toFinset] using hp x (hω x).toFinset (hω x).coe_toFinset.symm

private theorem ae_clusterOff_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (x : Site) :
    ∀ᵐ ω ∂percolationMeasure L β, (clusterOff U ω x).Finite :=
  (Auxiliary45.ae_all_clusters_finite hβ).mono fun ω hω =>
    (hω x).subset (Auxiliary47.clusterOff_subset_cluster U ω x)

private theorem aemeasurable_comp_clusterOff {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset Site) (x : Site)
    (f : Set Site → ℝ≥0∞) :
    AEMeasurable (fun ω => f (clusterOff U ω x)) (percolationMeasure L β) := by
  refine ((Auxiliary59.measurable_finLift_ennreal (fun A => f A)).comp
    (Auxiliary47.measurable_clusterOff' U x)).aemeasurable.congr ?_
  filter_upwards [ae_clusterOff_finite hβ U x] with ω hω
  rw [Function.comp_apply, ← hω.coe_toFinset, finLift_coe]

private theorem exterior_row {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (f : Set Site → ℝ≥0∞) :
    (∫⁻ ω, ∑' B : clustersOff A ω, (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 * f B.1
        ∂percolationMeasure L β) =
      ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
        ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * f (clusterOff A ω x)
          ∂percolationMeasure L β := by
  have h (ω : Config) :
      (∑' B : clustersOff A ω, (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 * f B.1) =
      ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
        (((clusterOff A ω x).encard : ℝ≥0∞) * f (clusterOff A ω x)) := by
    calc
      _ = ∑' B : clustersOff A ω, ∑' x : B.1,
          ENNReal.ofReal (attachWeight L A x) * ((B.1.encard : ℝ≥0∞) * f B.1) := by
        apply tsum_congr
        intro B
        rw [ENNReal.tsum_mul_right, ← Auxiliary49.mergeRate_finite_left]
        ac_rfl
      _ = _ := by
        rw [Auxiliary49.tsum_clustersOff_vertices A ω
          (fun B x => ENNReal.ofReal (attachWeight L A x) * ((B.encard : ℝ≥0∞) * f B))]
        exact tsum_congr fun x => by rw [clusterOff_of_notMem x.2]
  simp_rw [h]
  have hm (x : {x : Site // x ∉ A}) :
      AEMeasurable (fun ω => ((clusterOff A ω x).encard : ℝ≥0∞) * f (clusterOff A ω x))
        (percolationMeasure L β) :=
    aemeasurable_comp_clusterOff hβ A x (fun B => (B.encard : ℝ≥0∞) * f B)
  have hm' (x : {x : Site // x ∉ A}) : AEMeasurable
      (fun ω => ENNReal.ofReal (attachWeight L A x) *
        (((clusterOff A ω x).encard : ℝ≥0∞) * f (clusterOff A ω x))) (percolationMeasure L β) :=
    aemeasurable_const.mul (hm x)
  rw [lintegral_tsum hm']
  exact tsum_congr fun x => lintegral_const_mul'' _ (hm x)

private theorem contactIntegral_expose {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → Set Site → ℝ≥0∞)
    (hF : ∀ A B, ¬B.Finite → F A B = 0) :
    contactIntegral L β F = ∑' A : Finset Site,
      percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
          ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * F A (clusterOff A ω x)
            ∂percolationMeasure L β := by
  rw [contactIntegral_rows hβ, Auxiliary227.lintegral_pairs_eq_tsum hβ
    (fun B A => (B.encard : ℝ≥0∞) * mergeRate L A B * F A B)
    (fun B A hB => by rw [hF A B hB, mul_zero])]
  exact tsum_congr fun A => congrArg (_ * ·) (exterior_row hβ A (F A))

theorem contactIntegral_exterior_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → Set Site → ℝ≥0∞)
    (hF : ∀ A B, ¬B.Finite → F A B = 0) (d : ℝ≥0∞)
    (hbound : ∀ (A : Finset Site) (x : {x : Site // x ∉ A}),
      (∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * F A (clusterOff A ω x)
        ∂percolationMeasure L β) ≤ d * offMoment L β A 1 x) :
    contactIntegral L β F ≤ d * contactIntegral L β (fun _ _ => 1) := by
  let oneFinite (_ B : Set Site) : ℝ≥0∞ := if B.Finite then 1 else 0
  have hfinite : contactIntegral L β oneFinite = contactIntegral L β (fun _ _ => 1) := by
    rw [contactIntegral_rows hβ, contactIntegral_rows hβ]
    apply lintegral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    apply tsum_congr
    rintro ⟨B, ⟨x, rfl⟩, _⟩
    simp only [oneFinite, hω, ite_true]
  rw [← hfinite, contactIntegral_expose hβ F hF,
    contactIntegral_expose hβ oneFinite (by intro A B hB; simp [oneFinite, hB]),
    ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro A
  dsimp only
  rw [mul_left_comm d]
  apply mul_le_mul_right
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro x
  dsimp only
  have h1 : (∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) *
      oneFinite A (clusterOff A ω x) ∂percolationMeasure L β) = offMoment L β A 1 x := by
    unfold offMoment
    apply lintegral_congr_ae
    filter_upwards [ae_clusterOff_finite hβ A x] with ω hω
    simp only [oneFinite, hω, ite_true, mul_one, pow_one]
  rw [h1, mul_left_comm d]
  exact mul_le_mul_right (hbound A x) _

end Z6.Auxiliary83
