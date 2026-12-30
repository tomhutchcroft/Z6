module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.LastVisitExitWeightBounds
import Z6.Proofs.LastVisitPairDeletionBound
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.PairNormalizedContactMomentAux

/-! # Global contact moments -/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

private theorem contactIntegral_rows {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → Set Site → ℝ≥0∞) :
    Auxiliary415.pairNum L β F =
      ∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1 * F (cluster ω 0) B.1
        ∂percolationMeasure L β :=
  (Auxiliary45.lintegral_pair_row_eq_rootBracket hβ F).symm

private theorem contactIntegral_mono {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {F H : Set Site → Set Site → ℝ≥0∞}
    (hle : ∀ᵐ ω ∂percolationMeasure L β,
      ∀ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        F (cluster ω 0) B.1 ≤ H (cluster ω 0) B.1) :
    Auxiliary415.pairNum L β F ≤ Auxiliary415.pairNum L β H := by
  rw [contactIntegral_rows hβ, contactIntegral_rows hβ]
  apply lintegral_mono_ae
  filter_upwards [hle] with ω hω
  exact tsum_le_tsum fun B => mul_le_mul_right (hω B) _

private theorem clusterOff_empty (ω : Config) (x : Site) :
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

private noncomputable def siteScore (L : ℕ) (b : ℝ) (U : Finset Site)
    (x : Site) (A : Set Site) : ℝ :=
  deriv (fun s : ℝ => Real.log
    (percolationMeasure L s.toNNReal {ω | clusterOff U ω x = A}).toReal) b

private noncomputable def shapeScore (L : ℕ) (b : ℝ) (U : Finset Site) (A : Set Site) : ℝ :=
  if h : A.Nonempty then siteScore L b U h.some A else 0

private theorem shapeScore_eq (L : ℕ) (b : ℝ) (U : Finset Site)
    {A : Set Site} {x : Site} (hx : x ∈ A) : shapeScore L b U A = siteScore L b U x A := by
  have h : A.Nonempty := ⟨x, hx⟩
  rw [shapeScore, dite_eq_left h, siteScore, siteScore, clusterOff_event_eq U h.some_mem hx]

private theorem shapeScore_shift (L : ℕ) (b : ℝ) (z : Site) (A : Set Site) :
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

private theorem ae_shape_probability_pos {L : ℕ} {β : ℝ≥0}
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
    Auxiliary415.pairNum L β F = ∑' A : Finset Site,
      percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
          ∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * F A (clusterOff A ω x)
            ∂percolationMeasure L β := by
  rw [contactIntegral_rows hβ, Auxiliary227.lintegral_pairs_eq_tsum hβ
    (fun B A => (B.encard : ℝ≥0∞) * mergeRate L A B * F A B)
    (fun B A hB => by rw [hF A B hB, mul_zero])]
  exact tsum_congr fun A => congrArg (_ * ·) (exterior_row hβ A (F A))

private theorem contactIntegral_exterior_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → Set Site → ℝ≥0∞)
    (hF : ∀ A B, ¬B.Finite → F A B = 0) (d : ℝ≥0∞)
    (hbound : ∀ (A : Finset Site) (x : {x : Site // x ∉ A}),
      (∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * F A (clusterOff A ω x)
        ∂percolationMeasure L β) ≤ d * offMoment L β A 1 x) :
    Auxiliary415.pairNum L β F ≤ d * Auxiliary415.pairNum L β (fun _ _ => 1) := by
  let oneFinite (_ B : Set Site) : ℝ≥0∞ := if B.Finite then 1 else 0
  have hfinite : Auxiliary415.pairNum L β oneFinite = Auxiliary415.pairNum L β (fun _ _ => 1) := by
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

private theorem score_difference_pow_le (j : ℕ) {W : ℝ≥0∞} (hW : W ≠ ⊤) {s t : ℝ}
    (h : W.toReal = s - t) :
    W ^ j ≤ ENNReal.ofReal ((2 : ℝ) ^ (j - 1)) *
      (ENNReal.ofReal (|t| ^ j) + ENNReal.ofReal (|s| ^ j)) := by
  have hnn : 0 ≤ s - t := h ▸ ENNReal.toReal_nonneg
  have hle : (s - t) ^ j ≤ (2 : ℝ) ^ (j - 1) * (|t| ^ j + |s| ^ j) := by
    calc
      _ ≤ (|s| + |t|) ^ j := by
        gcongr
        simpa only [abs_of_nonneg hnn] using abs_sub s t
      _ ≤ _ := by simpa only [add_comm (|s| ^ j)] using add_pow_le (abs_nonneg s) (abs_nonneg t) j
  have hc := ENNReal.ofReal_le_ofReal hle
  rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_pow hnn, ← h, ENNReal.ofReal_toReal hW] at hc

private noncomputable def scoreScale (L : ℕ) (β : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (zetaReal L β))

private noncomputable def scaledScore (L : ℕ) (β : ℝ≥0) (U : Finset Site)
    (A : Set Site) : ℝ≥0∞ :=
  ENNReal.ofReal |shapeScore L β U A| / scoreScale L β

private noncomputable def relativeVolume (L : ℕ) (β : ℝ≥0) (A : Set Site) : ℝ≥0∞ :=
  (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)

private noncomputable def dampedScore (j L : ℕ) (β : ℝ≥0) (U : Finset Site)
    (A : Set Site) : ℝ≥0∞ :=
  scaledScore L β U A ^ (4 * j) / max 1 (relativeVolume L β A) ^ (3 * j)

private theorem scoreScale_sq {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    scoreScale L β ^ 2 = ENNReal.ofReal (zetaReal L β) := by
  rw [scoreScale, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (Auxiliary214.zetaReal_pos' hβ).le]

private theorem scoreScale_ne_zero {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : scoreScale L β ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 (Auxiliary214.zetaReal_pos' hβ))).ne'

private theorem scoreScale_ne_top (L : ℕ) (β : ℝ≥0) : scoreScale L β ≠ ⊤ :=
  ENNReal.ofReal_ne_top

private theorem scaledScore_pow (L : ℕ) (β : ℝ≥0) (U : Finset Site)
    (A : Set Site) (k : ℕ) :
    scaledScore L β U A ^ k =
      ENNReal.ofReal (|shapeScore L β U A| ^ k) / scoreScale L β ^ k := by
  rw [scaledScore, div_eq_mul_inv, mul_pow, ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.inv_pow, ← div_eq_mul_inv]

private theorem exterior_damped_integral {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : ℕ) (hj : 1 ≤ j)
    (A : Finset Site) (x : Site) (hx : x ∉ A) (D : ℝ≥0∞)
    (hcut : ∀ R : ℝ, 0 < R →
      (∫⁻ ω in {ω | ((clusterOff A ω x).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ENNReal.ofReal (((clusterOff A ω x).encard : ℝ≥0∞).toReal *
          |siteScore L β A x (clusterOff A ω x)| ^ (4 * j)) ∂percolationMeasure L β) ≤
      D * ENNReal.ofReal R ^ (2 * j) * offMoment L β A 1 x) :
    (∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) * dampedScore j L β A (clusterOff A ω x)
        ∂percolationMeasure L β) ≤
      ((2 : ℝ≥0∞) ^ (2 * j + 1) * D) * offMoment L β A 1 x := by
  let C (ω : Config) := clusterOff A ω x
  let v (ω : Config) : ℝ≥0∞ := (C ω).encard
  let t (ω : Config) := relativeVolume L β (C ω)
  let f (ω : Config) := v ω * scaledScore L β A (C ω) ^ (4 * j)
  let s := scoreScale L β
  let ζ := zetaReal L β
  have hζ : 0 < ζ := Auxiliary214.zetaReal_pos' hβ
  have hζ0 : ENNReal.ofReal ζ ≠ 0 := (ENNReal.ofReal_pos.mpr hζ).ne'
  have hs0 : s ≠ 0 := scoreScale_ne_zero hβ
  have hst : s ≠ ⊤ := scoreScale_ne_top _ _
  have hss : s ^ 2 = ENNReal.ofReal ζ := scoreScale_sq hβ
  have hv : Measurable v := Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' A x)
  have ht : Measurable t := hv.div_const _
  have htop : ∀ᵐ ω ∂percolationMeasure L β, t ω ≠ ⊤ := by
    filter_upwards [ae_clusterOff_finite hβ A x] with ω hω
    exact ENNReal.mul_ne_top (by simp [C, hω.encard_lt_top.ne])
      (ENNReal.inv_ne_top.mpr hζ0)
  have hf : AEMeasurable f (percolationMeasure L β) :=
    aemeasurable_comp_clusterOff hβ A x
      (fun B => (B.encard : ℝ≥0∞) * scaledScore L β A B ^ (4 * j))
  have hpoint (ω : Config) : v ω * dampedScore j L β A (C ω) =
      f ω / max 1 (t ω) ^ (3 * j) := by
    simp only [dampedScore, div_eq_mul_inv, f, t, mul_assoc]
  change (∫⁻ ω, v ω * dampedScore j L β A (C ω) ∂percolationMeasure L β) ≤ _
  simp_rw [hpoint]
  rw [mul_assoc]
  apply Auxiliary84.lintegral_div_max_pow_le _ j hj ht htop hf
  intro n
  let R := ζ * (2 : ℝ) ^ (n + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRe : ENNReal.ofReal R = ENNReal.ofReal ζ * (2 : ℝ≥0∞) ^ (n + 1) := by
    dsimp [R]
    rw [ENNReal.ofReal_mul hζ.le, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hE : {ω | t ω ≤ (2 : ℝ≥0∞) ^ (n + 1)} = {ω | v ω ≤ ENNReal.ofReal R} := by
    ext ω
    change v ω / ENNReal.ofReal ζ ≤ _ ↔ v ω ≤ _
    rw [hRe, ENNReal.div_le_iff' hζ0 ENNReal.ofReal_ne_top]
  let g (ω : Config) := v ω * ENNReal.ofReal (|shapeScore L β A (C ω)| ^ (4 * j))
  have hg : AEMeasurable g (percolationMeasure L β) :=
    aemeasurable_comp_clusterOff hβ A x
      (fun B => (B.encard : ℝ≥0∞) * ENNReal.ofReal (|shapeScore L β A B| ^ (4 * j)))
  have hfg (ω : Config) : f ω = g ω * (s ^ (4 * j))⁻¹ := by
    simp only [f, g, scaledScore_pow, div_eq_mul_inv, mul_assoc, s]
  have hG : (∫⁻ ω in {ω | v ω ≤ ENNReal.ofReal R}, g ω ∂percolationMeasure L β) ≤
      D * ENNReal.ofReal R ^ (2 * j) * offMoment L β A 1 x := by
    refine (le_of_eq (setLIntegral_congr_fun (measurableSet_le hv measurable_const) ?_)).trans
      (hcut R hR)
    intro ω hω
    have hfin : v ω ≠ ⊤ := ((show v ω ≤ ENNReal.ofReal R from hω).trans_lt
      ENNReal.ofReal_lt_top).ne
    have hmem : x ∈ C ω := ⟨hx, mem_cluster_self _ _⟩
    change g ω = ENNReal.ofReal ((v ω).toReal * |siteScore L β A x (C ω)| ^ (4 * j))
    simp only [g, shapeScore_eq L β A hmem, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfin]
  rw [hE]
  simp_rw [hfg]
  rw [lintegral_mul_const'' _ hg.restrict]
  calc
    _ ≤ (D * ENNReal.ofReal R ^ (2 * j) * offMoment L β A 1 x) * (s ^ (4 * j))⁻¹ :=
      mul_le_mul_left hG _
    _ = _ := by
      rw [hRe, mul_pow, ← hss, ← pow_mul, show 2 * (2 * j) = 4 * j by omega]
      calc
        _ = (s ^ (4 * j) * (s ^ (4 * j))⁻¹) *
            ((D * offMoment L β A 1 x) * ((2 : ℝ≥0∞) ^ (n + 1)) ^ (2 * j)) := by ring
        _ = _ := by
          rw [ENNReal.mul_inv_cancel (pow_ne_zero _ hs0) (ENNReal.pow_ne_top hst), one_mul]

set_option linter.unusedVariables false in
theorem pair_normalized_contact_moment_of_inputs
    (h_shape_score_weighted : ∀ (j : ℕ) (hj : 1 ≤ j),
    ∃ C : ℝ, ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 0 < R →
      ∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ENNReal.ofReal (((clusterOff U ω u).encard : ℝ≥0∞).toReal *
            |deriv (fun b : ℝ => Real.log
              (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ j) ∂percolationMeasure L β.toNNReal ≤
        ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ ((j : ℝ) / 2) * R ^ ((j : ℝ) / 2)) *
          offMoment L β.toNNReal U 1 u)
    (h_exploration_scores : ∀ (j : ℕ) (hj : 1 ≤ j),
    ∃ C : ℝ,
      (∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), u ∉ U →
          ∀ R : ℝ, 0 < R → ∀ next : List (Bond × Bool) → Option Bond,
          let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
            (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, closeAt U ω e)])^[m] []
          let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
            insert u {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
          let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
            (T.map fun p => if p.2 = true then
                bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
                  (1 - Real.exp (-(b * bondRate L p.1)))
              else -bondRate L p.1).sum
          (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
          (∀ ω m e, next (run ω m) = some e →
            ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
          (∀ ω m e, next (run ω m) = some e → ∀ x, x ∈ (e : Bond).1 → x ∉ U) →
          (∀ ω m, ⌊R⌋₊ + 1 ≤ (disc (run ω m)).ncard → next (run ω m) = none) →
          ∀ N : ℕ,
            ∫⁻ ω, ENNReal.ofReal (|score β (run ω N)| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
              ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j) *
                ∫⁻ ω, min ((clusterOff U ω u).encard : ℝ≥0∞) (ENNReal.ofReal (R + 1)) ^ j
                  ∂percolationMeasure L β.toNNReal) ∧
      (∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 0 < R →
        (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ENNReal.ofReal (|deriv (fun b : ℝ => Real.log
                (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
          ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j * R ^ (j - 1)) * offMoment L β.toNNReal U 1 u) ∧
        ∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ENNReal.ofReal (((clusterOff U ω u).encard : ℝ≥0∞).toReal *
              |deriv (fun b : ℝ => Real.log
                (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ j) ∂percolationMeasure L β.toNNReal ≤
          ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ ((j : ℝ) / 2) * R ^ ((j : ℝ) / 2)) *
            offMoment L β.toNNReal U 1 u) ∧
      ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        ∫⁻ ω, ENNReal.ofReal (|deriv (fun b : ℝ => Real.log
                (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
          ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j) * offMoment L β.toNNReal U j u)
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (∀ k : ℕ, 1 ≤ k →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
        ((rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    vRate L β = 3 * vbCov L β (attachRate L β 1)
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_cluster_shape_score_difference : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ) (hβ : 0 < β)
    (U A C : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (hu : u ∈ A)
    (hA : Disjoint A (U ∪ C)) (hC : Disjoint C U),
    let π (V : Finset (Fin 6 → ℤ)) (b : ℝ) :=
      (percolationMeasure L b.toNNReal {ω | clusterOff V ω u = (A : Set (Fin 6 → ℤ))}).toReal
    let W := (mergeRate L (A : Set (Fin 6 → ℤ)) (C : Set (Fin 6 → ℤ))).toReal
    π U β = Real.exp (-β * W) * π (U ∪ C) β ∧
      (0 < π U β →
        DifferentiableAt ℝ (fun b : ℝ => Real.log (π U b)) β ∧
        DifferentiableAt ℝ (fun b : ℝ => Real.log (π (U ∪ C) b)) β ∧
        W = deriv (fun b : ℝ => Real.log (π (U ∪ C) b)) β -
          deriv (fun b : ℝ => Real.log (π U b)) β))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
        pair (fun A C => Y A C ^ j) ≤
          ENNReal.ofReal (C₁ * flowB L β ^ j) *
            (1 + eta1 L β) ^ (1 / 2 : ℝ) * (1 + z (2 * j + 1)) ^ (1 / 2 : ℝ) := by
  obtain ⟨Cw, hCw⟩ := h_shape_score_weighted (4 * j) (by omega)
  obtain ⟨Cs, _, _, hCs⟩ := h_exploration_scores (2 * j) (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, Lw, hwindow⟩ :=
    h_stopped_scale_window 0 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  let Dw := ENNReal.ofReal (max Cw 0 * (5 : ℝ) ^ (2 * j))
  let Ds := ENNReal.ofReal (max Cs 0 * (5 : ℝ) ^ (2 * j))
  let c := (2 * (1 + Ds)) ^ (1 / 2 : ℝ)
  let e := (2 : ℝ≥0∞) ^ (2 * j + 1) * Dw
  let q := ENNReal.ofReal ((2 : ℝ) ^ (j - 1))
  let C := q * (c + (e + (1 + c)))
  have hCtop : C ≠ ⊤ := by
    dsimp [C, c, e, q, Dw, Ds]
    finiteness
  refine ⟨C.toReal, max Lw 1, ?_⟩
  intro L hL T history β hβ ht hT G χ pair Y Z z
  have hL₁ := (le_max_right Lw 1).trans hL
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by
    have hn : 0 ≤ entryS0 L := by rw [entryS0_eq]; positivity
    linarith
  have hbl := ((hwindow L ((le_max_left Lw 1).trans hL) T history).2.2 β hβ hhalf hT).1
  have hb : 0 < (β : ℝ) := by linarith
  have hb₅ := Auxiliary84.beta_factor_le hbl
  have hG := Auxiliary226.flow_pos hL₁ hβ
  have hχ := Auxiliary214.chiReal_pos' hβ
  have hζ := Auxiliary214.zetaReal_pos' hβ
  obtain ⟨_, hmean, hleft, hright, _⟩ := h_moment_generator L hL₁ β hβ
  let N := ENNReal.ofReal (G * χ ^ 2)
  have hN0 : N ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG (sq_pos_of_pos hχ))).ne'
  have hNt : N ≠ ⊤ := ENNReal.ofReal_ne_top
  change Auxiliary415.pairNum L β (fun A B => Y A B ^ j) / N ≤ _
  let P (F : Set Site → Set Site → ℝ≥0∞) := Auxiliary415.pairNum L β F / N
  have hPadd (f g : Set Site → Set Site → ℝ≥0∞) :
      P (fun A B => f A B + g A B) = P f + P g := by
    simp only [P, Auxiliary415.pairNum_add hβ, ENNReal.add_div]
  have hPmul (d : ℝ≥0∞) (hd : d ≠ ⊤) (f : Set Site → Set Site → ℝ≥0∞) :
      P (fun A B => d * f A B) = d * P f := by
    simp only [P, Auxiliary415.pairNum_const_mul hd, mul_div_assoc]
  let d (A : Set Site) := ENNReal.ofReal (finLift (attachRate L β 1) A)
  obtain ⟨hdmean, hdweighted⟩ := Auxiliary84.attachment_marginal_bounds hβ hG hL₁ hmean
  have hmass : Auxiliary415.pairNum L β (fun _ _ => 1) = N := by
    have hm : Auxiliary415.pairNum L β (fun _ _ => 1) = N * volumeBiased L β (fun A => d A * 1) :=
      hleft (fun _ => 1)
    simp only [mul_one] at hm
    rwa [hdmean, mul_one] at hm
  have hPone : P (fun _ _ => 1) = 1 := by
    simp only [P]
    rw [hmass, ENNReal.div_self hN0 hNt]
  let p (A : Set Site) := scaledScore L β ∅ A ^ j
  let g (A B : Set Site) := finLift (fun U => dampedScore j L β U B) A
  let S := (1 + eta1 L β) ^ (1 / 2 : ℝ) * (1 + z (2 * j + 1)) ^ (1 / 2 : ℝ)
  have hS : 1 ≤ S := by
    simpa only [one_mul] using mul_le_mul'
      (ENNReal.one_le_rpow (le_self_add : 1 ≤ 1 + eta1 L β) (by norm_num : (0 : ℝ) < 1 / 2))
      (ENNReal.one_le_rpow (le_self_add : 1 ≤ 1 + z (2 * j + 1)) (by norm_num : (0 : ℝ) < 1 / 2))

  -- The full-space shape score is controlled by the second pair marginal.
  have hraw : (∫⁻ ω, ENNReal.ofReal (|shapeScore L β ∅ (cluster ω 0)| ^ (4 * j))
      ∂percolationMeasure L β) ≤ Ds * volumeMoment L β (2 * j) := by
    have h := hCs L β hb ∅ 0
    simp only [Real.toNNReal_coe, clusterOff_empty, show 2 * (2 * j) = 4 * j by omega,
      offMoment] at h
    refine (le_of_eq (lintegral_congr fun ω => ?_)).trans
      (h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
    · rw [shapeScore_eq L β ∅ (mem_cluster_self ω 0), siteScore]
      simp only [clusterOff_empty]
    · calc
        _ ≤ max Cs 0 * (1 + ((β : ℝ) ^ 2)⁻¹) ^ (2 * j) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max Cs 0 * (5 : ℝ) ^ (2 * j) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb₅ _) (le_max_right _ _)
  have hscaled : (∫⁻ ω, scaledScore L β ∅ (cluster ω 0) ^ (4 * j)
      ∂percolationMeasure L β) ≤
      Ds * (volumeMoment L β (2 * j) / ENNReal.ofReal (zetaReal L β) ^ (2 * j)) := by
    have he : scoreScale L β ^ (4 * j) = ENNReal.ofReal (zetaReal L β) ^ (2 * j) := by
      rw [← scoreScale_sq hβ, ← pow_mul, show 2 * (2 * j) = 4 * j by omega]
    simp_rw [scaledScore_pow, he, div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hζ).ne')), ← mul_assoc]
    exact mul_le_mul_left hraw _
  have hp₂ : volumeBiased L β (fun A => p A ^ 2) ≤ (1 + Ds) * (1 + z (2 * j + 1)) := by
    simpa only [p, z, Z, Nat.add_sub_cancel, relativeVolume] using
      Auxiliary84.volumeBiased_scaled_score_sq hβ j hj (scaledScore L β ∅) Ds hscaled
  have hMarg (f : Set Site → ℝ≥0∞)
      (hf : ∀ x A, f ((· + x) '' A) = f A)
      (hfs : volumeBiased L β (fun A => f A ^ 2) ≤ (1 + Ds) * (1 + z (2 * j + 1))) :
      P (fun _ B => f B) ≤ c * S := by
    have hm : Auxiliary415.pairNum L β (fun _ B => f B) =
        N * volumeBiased L β (fun A => d A * f A) := hright f hf
    simp only [P]
    rw [hm, Auxiliary415.mul_div_cancel_left_ennreal _ hN0 hNt]
    refine (hdweighted f).trans ?_
    have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
    calc
      _ ≤ (2 * (1 + eta1 L β)) ^ (1 / 2 : ℝ) *
          ((1 + Ds) * (1 + z (2 * j + 1))) ^ (1 / 2 : ℝ) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hfs hh) _
      _ = _ := by
        simp only [c, S, ENNReal.mul_rpow_of_nonneg _ _ hh]
        ac_rfl
  have hp : P (fun _ B => p B) ≤ c * S :=
    hMarg p (fun x A => by simp only [p, scaledScore, shapeScore_shift L β x A]) hp₂
  have hvolume : P (fun _ B => Z B ^ j) ≤ c * S := by
    apply hMarg _ (Auxiliary416.Z_shift_inv (zetaReal L β) j)
    simp_rw [← pow_mul, show j * 2 = 2 * j by omega]
    change z (2 * j + 1) ≤ _
    calc
      _ ≤ 1 + z (2 * j + 1) := le_add_self
      _ = 1 * (1 + z (2 * j + 1)) := by rw [one_mul]
      _ ≤ _ := mul_le_mul_left le_self_add _

  -- On exposing the root cluster, the other score is taken under the deleted law.
  have hg : P (fun A B => g A B) ≤ e := by
    have hbound : Auxiliary415.pairNum L β g ≤ e * Auxiliary415.pairNum L β (fun _ _ => 1) := by
      refine contactIntegral_exterior_le hβ g ?_ e ?_
      · intro A B hB
        have htB : B.encard = ⊤ := Set.encard_eq_top_iff.mpr hB
        have h3 : 3 * j ≠ 0 := by omega
        by_cases hA : A.Finite <;>
          simp [g, finLift, hA, dampedScore, relativeVolume, htB,
            ENNReal.top_div_of_ne_top, h3]
      · intro A x
        simp only [g, finLift_coe]
        apply exterior_damped_integral hβ j hj A (x : Site) x.2 Dw
        intro R hR
        have h := hCw L β hb A x R hR
        simp only [Real.toNNReal_coe, siteScore] at h ⊢
        rw [show ((↑(4 * j : ℕ) : ℝ) / 2) = ↑(2 * j : ℕ) by push_cast; ring,
          Real.rpow_natCast, Real.rpow_natCast] at h
        refine h.trans (mul_le_mul_left ?_ _)
        have hcoef : 0 ≤ max Cw 0 * (5 : ℝ) ^ (2 * j) :=
          mul_nonneg (le_max_right _ _) (by positivity)
        rw [← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul hcoef]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ max Cw 0 * (1 + ((β : ℝ) ^ 2)⁻¹) ^ (2 * j) * R ^ (2 * j) := by
            gcongr
            exact le_max_left _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb₅ _) (le_max_right _ _))
            (pow_nonneg hR.le _)
    exact (ENNReal.div_le_div_right (hbound.trans_eq (congrArg (e * ·) hmass)) N).trans_eq
      (ENNReal.mul_div_cancel_right hN0 hNt)

  have hsplit : P (fun A B => (mergeRate L A B / scoreScale L β) ^ j) ≤ C * S := by
    have hexp :
        Auxiliary415.pairNum L β (fun A B => (mergeRate L A B / scoreScale L β) ^ j) ≤
          Auxiliary415.pairNum L β (fun A B => q * (p B + (g A B + (1 + Z B ^ j)))) := by
      apply contactIntegral_mono hβ
      filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, ae_shape_probability_pos hβ] with ω hfin hpos
      rintro ⟨B, ⟨x, rfl⟩, hne⟩
      let U := (hfin 0).toFinset
      let A := (hfin x).toFinset
      have hU : (U : Set Site) = cluster ω 0 := (hfin 0).coe_toFinset
      have hA : (A : Set Site) = cluster ω x := (hfin x).coe_toFinset
      have hxU : x ∉ U := fun h => hne (cluster_eq_of_mem (hU ▸ (show x ∈ (U : Set Site) from h)))
      have hxA : x ∈ (A : Set Site) := hA.symm ▸ mem_cluster_self ω x
      have hdis : Disjoint A (∅ ∪ U) := by
        rw [Finset.empty_union]
        exact Finset.disjoint_left.2 fun y hy =>
          Auxiliary45.cluster_disjoint_of_root_cluster_eq ω U hU.symm hxU
            (hA ▸ (show y ∈ (A : Set Site) from hy))
      have hprob := hpos x
      rw [← hA] at hprob
      have hdiff := (h_cluster_shape_score_difference L hL₁ β hb ∅ A U x hxA hdis
        (Finset.disjoint_empty_right U)).2
        (by simpa only [clusterOff_empty, Real.toNNReal_coe] using hprob)
      have hw : (mergeRate L A U).toReal = shapeScore L β U A - shapeScore L β ∅ A := by
        simpa only [Finset.empty_union, shapeScore_eq L β U hxA, shapeScore_eq L β ∅ hxA,
          siteScore] using hdiff.2.2
      change (mergeRate L (cluster ω 0) (cluster ω x) / scoreScale L β) ^ j ≤
        q * (p (cluster ω x) + (g (cluster ω 0) (cluster ω x) + (1 + Z (cluster ω x) ^ j)))
      rw [← hU, ← hA, Auxiliary45.mergeRate_symm L U A]
      have hW := score_difference_pow_le j (Auxiliary57.mergeRate_lt_top L A U).ne hw
      have hbase : (mergeRate L A U / scoreScale L β) ^ j ≤
          q * (p A + scaledScore L β U A ^ j) := by
        simpa only [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, p, scaledScore_pow, mul_assoc,
          add_mul, q] using mul_le_mul_left hW ((scoreScale L β ^ j)⁻¹)
      apply hbase.trans
      apply mul_le_mul_right
      apply add_le_add_right _ (p A)
      change scaledScore L β U A ^ j ≤ finLift (fun U => dampedScore j L β U A) (U : Set Site) +
        (1 + Z A ^ j)
      rw [finLift_coe]
      let v := max 1 (Z A)
      have hv : v ^ j ≠ 0 := pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne'
      have hvt : v ^ j ≠ ⊤ := ENNReal.pow_ne_top (max_lt_iff.mpr ⟨by simp, by
        change ((A : Set Site).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) < ⊤
        exact ENNReal.div_lt_top (by simp) (ENNReal.ofReal_pos.mpr hζ).ne'⟩).ne
      have hmax : v ^ j ≤ 1 + Z A ^ j := by
        rcases le_total (Z A) 1 with h | h
        · simpa only [v, max_eq_left h, one_pow] using (le_self_add : 1 ≤ 1 + Z A ^ j)
        · simpa only [v, max_eq_right h] using (le_add_self : Z A ^ j ≤ 1 + Z A ^ j)
      have hy := Auxiliary84.le_add_div_cube (scaledScore L β U A ^ j) (v ^ j) hv hvt
      simp only [← pow_mul, show j * 4 = 4 * j by omega, show j * 3 = 3 * j by omega] at hy
      exact hy.trans (by rw [add_comm]; exact add_le_add_right hmax _)
    refine (ENNReal.div_le_div_right hexp N).trans ?_
    change P (fun A B => q * (p B + (g A B + (1 + Z B ^ j)))) ≤ C * S
    rw [hPmul q ENNReal.ofReal_ne_top, hPadd, hPadd, hPadd, hPone]
    dsimp only [C]
    rw [mul_assoc]
    apply mul_le_mul_right
    calc
      _ ≤ c * S + (e + (1 + c * S)) := add_le_add hp (add_le_add hg (add_le_add le_rfl hvolume))
      _ ≤ _ := by
        simp only [add_mul, one_mul]
        exact add_le_add le_rfl (add_le_add (by simpa using mul_le_mul_right hS e)
          (add_le_add hS le_rfl))

  let H := ENNReal.ofReal (G * χ)
  have hB : 0 ≤ flowB L β := by unfold flowB; positivity
  have hscale : scoreScale L β / H = ENNReal.ofReal (flowB L β) := by
    dsimp only [scoreScale, H]
    rw [← ENNReal.ofReal_div_of_pos (mul_pos hG hχ), flowB, flowV,
      Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le]
    congr 1
    change Real.sqrt (zetaReal L β) / (flowG L β * chiReal L β) =
      Real.sqrt (zetaReal L β) / chiReal L β / flowG L β
    field_simp
  have hmark (A B : Set Site) :
      Y A B ^ j = ENNReal.ofReal (flowB L β ^ j) *
        (mergeRate L A B / scoreScale L β) ^ j := by
    change (mergeRate L A B / H) ^ j = _
    rw [ENNReal.ofReal_pow hB, ← hscale, ← mul_pow]
    congr 1
    simp only [div_eq_mul_inv]
    symm
    calc
      _ = (scoreScale L β * (scoreScale L β)⁻¹) * (mergeRate L A B * H⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel (scoreScale_ne_zero hβ) (scoreScale_ne_top _ _), one_mul]
  change P (fun A B => Y A B ^ j) ≤ _
  simp_rw [hmark]
  rw [hPmul _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hCtop]
  calc
    _ ≤ ENNReal.ofReal (flowB L β ^ j) * (C * S) := mul_le_mul_right hsplit _
    _ = _ := by dsimp only [S]; ac_rfl

end Z6

end
