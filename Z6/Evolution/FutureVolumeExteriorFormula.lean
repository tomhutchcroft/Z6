module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Foundations.TreeGraphBounds

/-!
# Future volume exterior formula

The conditional exterior formula combines the positive volume identity with the marked
identity under an absolutely integrable carrier.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary57

/-- The finite scalar part of the exterior formula. -/
theorem scalar_exterior_formula {L : ℕ} (hL : 1 ≤ L)
    {βs βt : ℝ≥0} (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) :
    let θ := chiReal L βs / chiReal L βt
    let total := ∫⁻ ω, ∑' C : clustersOff A ω,
      ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        ENNReal.ofReal (1 - Real.exp (-(((βt : ℝ) - βs) *
          (mergeRate L A C).toReal))) ∂percolationMeasure L βt
    total < ⊤ ∧ seedSpatialMoment L βs βt 0 A < ⊤ ∧
      (seedSpatialMoment L βs βt 0 A).toReal = θ + θ / A.card * total.toReal := by
  dsimp only
  let total : ℝ≥0∞ := ∫⁻ ω, ∑' C : clustersOff A ω,
    ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
      ENNReal.ofReal (1 - Real.exp (-(((βt : ℝ) - βs) *
        (mergeRate L A C).toReal))) ∂percolationMeasure L βt
  have htotal : total < ⊤ := by
    dsimp [total]
    simpa only [NNReal.coe_sub hst] using
      exterior_total_lt_top hL (b := βs) hβt A
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) hβt
  have hχs := susceptibility_lt_top hβs
  have hχt := susceptibility_lt_top hβt
  have hχt0 : susceptibility L βt ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L βt)).ne'
  have hn : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hmoment : seedSpatialMoment L βs βt 0 A < ⊤ := by
    rw [seedSpatialMoment_zero_eq_exterior L βs βt A hA]
    simp only [NNReal.coe_sub hst]
    change susceptibility L βs /
      (susceptibility L βt * (A.card : ℝ≥0∞)) *
        ((A.card : ℝ≥0∞) + total) < ⊤
    finiteness
  refine ⟨htotal, hmoment, ?_⟩
  rw [seedSpatialMoment_zero_eq_exterior L βs βt A hA]
  simp only [NNReal.coe_sub hst]
  change (susceptibility L βs /
      (susceptibility L βt * (A.card : ℝ≥0∞)) *
        ((A.card : ℝ≥0∞) + total)).toReal =
    chiReal L βs / chiReal L βt +
      (chiReal L βs / chiReal L βt) / A.card * total.toReal
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.natCast_ne_top _) htotal.ne]
  simp only [ENNReal.toReal_natCast, ← chiReal_coe]
  have hχpos : 0 < chiReal L βt := chiReal_pos (by simpa using hβt)
  have hnpos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  field_simp

/-- The positive marked exterior identity, site by site. -/
theorem tsum_weighted_futureJoinProb_eq_exterior (L : ℕ) (b c : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (f : (Fin 6 → ℤ) → ℝ≥0∞) :
    (∑' v : Fin 6 → ℤ, f v * futureJoinProb L b c A v) =
      (∑ a ∈ A, f a) +
        ∫⁻ ω, ∑' C : clustersOff A ω,
          ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
            (mergeRate L A C).toReal))) *
            (∑' z : (C : Set (Fin 6 → ℤ)), f z)
          ∂percolationMeasure L c := by
  let hit : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun C =>
    ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
      (mergeRate L A C).toReal)))
  have hseed : (∑ a ∈ A, f a * futureJoinProb L b c A a) = ∑ a ∈ A, f a := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [futureJoinProb_of_mem L b c A ha, mul_one]
  have hout :
      (∑' v : {v : Fin 6 → ℤ // v ∉ A}, f v * futureJoinProb L b c A v) =
        ∫⁻ ω, ∑' C : clustersOff A ω,
          hit C * (∑' z : (C : Set (Fin 6 → ℤ)), f z)
          ∂percolationMeasure L c := by
    calc
      _ = ∑' v : {v : Fin 6 → ℤ // v ∉ A},
          ∫⁻ ω, f v * hit (cluster (closeAt A ω) v)
            ∂percolationMeasure L c := by
        apply tsum_congr
        intro v
        rw [futureJoinProb_eq_lintegral_hit L b c A v.property,
          lintegral_const_mul _ (measurable_hit_cluster L (c - b) A v.property)]
      _ = ∫⁻ ω, ∑' v : {v : Fin 6 → ℤ // v ∉ A},
          f v * hit (cluster (closeAt A ω) v)
            ∂percolationMeasure L c := by
        exact (lintegral_tsum fun v =>
          (measurable_const.mul
            (measurable_hit_cluster L (c - b) A v.property)).aemeasurable).symm
      _ = _ := by
        apply lintegral_congr
        intro ω
        rw [← Auxiliary49.tsum_clustersOff_vertices A ω
          (fun C z => f z * hit C)]
        apply tsum_congr
        intro C
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro z
        exact mul_comm _ _
  have hsplit := sum_add_tsum_compl A (fun v => f v * futureJoinProb L b c A v)
  change (∑ a ∈ A, f a * futureJoinProb L b c A a) +
    (∑' v : {v : Fin 6 → ℤ // v ∉ A}, f v * futureJoinProb L b c A v) = _ at hsplit
  rw [← hsplit, hseed, hout]

/-- Tonelli turns the positive marked wired volume into sitewise joining probabilities. -/
theorem lintegral_later_mark_eq_tsum (L : ℕ) (b c : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (f : (Fin 6 → ℤ) → ℝ≥0∞) :
    (∫⁻ q, ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a, f z
      ∂(percolationMeasure L c).prod (percolationMeasure L (c - b))) =
      ∑' v, f v * futureJoinProb L b c A v := by
  have hpoint (q : (Bond → Bool) × (Bond → Bool)) :
      (∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a, f z) =
        ∑' v : Fin 6 → ℤ,
          {q' : (Bond → Bool) × (Bond → Bool) |
            v ∈ ⋃ a ∈ A, cluster (seedConfig A q'.1 q'.2) a}.indicator
            (fun _ => f v) q := by
    rw [tsum_subtype]
    exact tsum_congr fun v => rfl
  simp_rw [hpoint]
  rw [lintegral_tsum fun v =>
    (measurable_const.indicator (measurableSet_mem_later A v)).aemeasurable]
  exact tsum_congr fun v => by
    rw [lintegral_indicator_const (measurableSet_mem_later A v)]
    congr 1
    unfold futureJoinProb
    congr 1
    ext q
    simp

/-- Positive marked exterior formula, retaining extended nonnegative values. -/
theorem lintegral_later_mark_eq_exterior (L : ℕ) (b c : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (f : (Fin 6 → ℤ) → ℝ≥0∞) :
    (∫⁻ q, ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a, f z
      ∂(percolationMeasure L c).prod (percolationMeasure L (c - b))) =
      (∑ a ∈ A, f a) +
        ∫⁻ ω, ∑' C : clustersOff A ω,
          ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
            (mergeRate L A C).toReal))) *
            (∑' z : (C : Set (Fin 6 → ℤ)), f z)
          ∂percolationMeasure L c := by
  rw [lintegral_later_mark_eq_tsum, tsum_weighted_futureJoinProb_eq_exterior]

/-- Absolute extended norm control permits exchange of a complex series and an integral. -/
theorem complex_integral_tsum {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) (F : ι → Ω → ℂ)
    (hF : ∀ i, Measurable (F i))
    (h : (∫⁻ ω, ∑' i, ‖F i ω‖ₑ ∂μ) < ⊤) :
    (∀ᵐ ω ∂μ, Summable (fun i => F i ω)) ∧
      Integrable (fun ω => ∑' i, F i ω) μ ∧
      (∫ ω, ∑' i, F i ω ∂μ) = ∑' i, ∫ ω, F i ω ∂μ := by
  have hm : Measurable (fun ω => ∑' i, ‖F i ω‖ₑ) :=
    Measurable.tsum fun i => (hF i).eNorm
  have hae : ∀ᵐ ω ∂μ, Summable (fun i => F i ω) := by
    filter_upwards [ae_lt_top hm h.ne] with ω hω
    exact (tsum_eNorm_ne_top_iff_summable_norm.mp hω.ne).of_norm
  have hi : Integrable (fun ω => ∑' i, F i ω) μ := by
    have hsm : Measurable (fun ω => ∑' i, F i ω) :=
      Measurable.tsum hF
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact (lintegral_mono fun ω => eNorm_tsum_le_tsum_eNorm).trans_lt h
  refine ⟨hae, hi, ?_⟩
  apply integral_tsum (fun i => (hF i).aestronglyMeasurable)
  rw [← lintegral_tsum fun i => (hF i).eNorm.aemeasurable]
  exact h.ne

/-- A complex site mark on the later cluster has an integrable series representation. -/
theorem integrable_later_mark_and_integral (L : ℕ) (b c : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (w : (Fin 6 → ℤ) → ℂ)
    (h : (∫⁻ q, ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a,
      ‖w z‖ₑ ∂(percolationMeasure L c).prod (percolationMeasure L (c - b))) < ⊤) :
    (∀ᵐ q ∂(percolationMeasure L c).prod (percolationMeasure L (c - b)),
      Summable (fun z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a => w z)) ∧
    Integrable (fun q => ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a, w z)
      ((percolationMeasure L c).prod (percolationMeasure L (c - b))) ∧
    (∫ q, ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a, w z
      ∂(percolationMeasure L c).prod (percolationMeasure L (c - b))) =
      ∑' v, (futureJoinProb L b c A v).toReal • w v := by
  let μ := (percolationMeasure L c).prod (percolationMeasure L (c - b))
  let E (v : Fin 6 → ℤ) : Set ((Bond → Bool) × (Bond → Bool)) :=
    {q | v ∈ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a}
  let F (v : Fin 6 → ℤ) : ((Bond → Bool) × (Bond → Bool)) → ℂ :=
    (E v).indicator (fun _ => w v)
  have hF (v : Fin 6 → ℤ) : Measurable (F v) :=
    measurable_const.indicator (measurableSet_mem_later A v)
  have hpoint (q : (Bond → Bool) × (Bond → Bool)) :
      (∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a, w z) =
        ∑' v, F v q := by
    rw [tsum_subtype]
    exact tsum_congr fun v => rfl
  have hnorm (q : (Bond → Bool) × (Bond → Bool)) :
      (∑' v, ‖F v q‖ₑ) =
        ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a, ‖w z‖ₑ := by
    calc
      _ = ∑' v, (⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).indicator
          (fun v => ‖w v‖ₑ) v := by
        apply tsum_congr
        intro v
        by_cases hv : v ∈ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        · have hq : q ∈ E v := hv
          simp [F, Set.indicator_of_mem hq, hv]
        · have hq : q ∉ E v := hv
          simp [F, Set.indicator_of_notMem hq, hv]
      _ = _ := (tsum_subtype (⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a)
        (fun v => ‖w v‖ₑ)).symm
  have habs : (∫⁻ q, ∑' v, ‖F v q‖ₑ ∂μ) < ⊤ := by
    simpa only [hnorm] using h
  obtain ⟨hae, hint, heq⟩ := complex_integral_tsum μ F hF habs
  have haes : ∀ᵐ q ∂μ,
      Summable (fun z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a => w z) := by
    filter_upwards [hae] with q hq
    have hsub := hq.subtype (fun v => v ∈ ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a)
    convert hsub using 1
    funext z
    have hz : q ∈ E z := z.property
    simp [F, Set.indicator_of_mem hz]
  refine ⟨haes, ?_, ?_⟩
  · simpa only [hpoint] using hint
  rw [show (∫ q, ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a, w z ∂μ) =
      ∫ q, ∑' v, F v q ∂μ by simp only [hpoint]]
  rw [heq]
  apply tsum_congr
  intro v
  change (∫ q, (E v).indicator (fun _ => w v) q ∂μ) = _
  rw [integral_indicator (measurableSet_mem_later A v), setIntegral_const]
  congr 1
  rw [measureReal_def]
  congr 1
  congr 1
  ext q
  simp

theorem eNorm_hit_smul (p : ℝ≥0∞) (hp : p ≠ ⊤) (z : ℂ) :
    ‖p.toReal • z‖ₑ = p * ‖z‖ₑ := by
  rw [eNorm_smul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hp]

theorem ae_exterior_clusters_finite {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)) :
    ∀ᵐ ω ∂percolationMeasure L β,
      ∀ C : clustersOff A ω, (C : Set (Fin 6 → ℤ)).Finite := by
  filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω C
  obtain ⟨x, hx, hC⟩ := C.property
  rw [hC]
  exact (hω x).subset (cluster_mono (Auxiliary13.closeAt_le A ω) x)

theorem exterior_complex_carrier_pointwise (L : ℕ) (δ : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (w : (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) :
    (∑' v : {v : Fin 6 → ℤ // v ∉ A},
      ‖(ENNReal.ofReal (1 - Real.exp (-((δ : ℝ) *
        (mergeRate L A (cluster (closeAt A ω) v)).toReal)))).toReal • w v‖ₑ) =
      ∑' C : clustersOff A ω,
        ENNReal.ofReal (1 - Real.exp (-((δ : ℝ) *
          (mergeRate L A C).toReal))) *
          (∑' z : (C : Set (Fin 6 → ℤ)), ‖w z‖ₑ) := by
  let hit : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun C =>
    ENNReal.ofReal (1 - Real.exp (-((δ : ℝ) * (mergeRate L A C).toReal)))
  calc
    _ = ∑' v : {v : Fin 6 → ℤ // v ∉ A},
        hit (cluster (closeAt A ω) v) * ‖w v‖ₑ := by
      apply tsum_congr
      intro v
      exact eNorm_hit_smul _ ENNReal.ofReal_ne_top _
    _ = ∑' C : clustersOff A ω, ∑' z : (C : Set (Fin 6 → ℤ)),
          hit C * ‖w z‖ₑ :=
      (Auxiliary49.tsum_clustersOff_vertices A ω
        (fun C z => hit C * ‖w z‖ₑ)).symm
    _ = _ := by
      apply tsum_congr
      intro C
      exact ENNReal.tsum_mul_left

/-- Absolute integrability of the wired mark controls the marked exterior carrier. -/
theorem lintegral_exterior_complex_carrier_lt_top (L : ℕ) (b c : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (w : (Fin 6 → ℤ) → ℂ)
    (h : (∫⁻ q, ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a,
      ‖w z‖ₑ ∂(percolationMeasure L c).prod (percolationMeasure L (c - b))) < ⊤) :
    (∫⁻ ω, ∑' C : clustersOff A ω,
      ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
        (mergeRate L A C).toReal))) *
        (∑' z : (C : Set (Fin 6 → ℤ)), ‖w z‖ₑ)
        ∂percolationMeasure L c) < ⊤ := by
  have heq := lintegral_later_mark_eq_exterior L b c A (fun z => ‖w z‖ₑ)
  rw [heq] at h
  exact (ENNReal.add_lt_top.mp h).2

/-- A summable site mark regroups into summable exterior cluster marks. -/
theorem exterior_complex_partition (A : Finset (Fin 6 → ℤ)) (ω : Bond → Bool)
    (u : Set (Fin 6 → ℤ) → ℝ) (w : (Fin 6 → ℤ) → ℂ)
    (hfinite : ∀ C : clustersOff A ω, (C : Set (Fin 6 → ℤ)).Finite)
    (hsite : Summable (fun v : {v : Fin 6 → ℤ // v ∉ A} =>
      u (cluster (closeAt A ω) v) • w v)) :
    (∀ C : clustersOff A ω, Summable (fun z : (C : Set (Fin 6 → ℤ)) => w z)) ∧
    Summable (fun C : clustersOff A ω => u C •
      (∑' z : (C : Set (Fin 6 → ℤ)), w z)) ∧
    (∑' C : clustersOff A ω, u C •
      (∑' z : (C : Set (Fin 6 → ℤ)), w z)) =
      ∑' v : {v : Fin 6 → ℤ // v ∉ A},
        u (cluster (closeAt A ω) v) • w v := by
  let G : (Σ C : clustersOff A ω, (C : Set (Fin 6 → ℤ))) → ℂ :=
    fun p => u p.1 • w p.2
  have hσ : Summable G := by
    apply (exteriorClusterEquiv A ω).summable_iff.mp
    simpa [G, exteriorClusterEquiv, Function.comp_def] using hsite
  have hinner (C : clustersOff A ω) :
      Summable (fun z : (C : Set (Fin 6 → ℤ)) => G ⟨C, z⟩) := by
    let : Fintype (C : Set (Fin 6 → ℤ)) := (hfinite C).fintype
    exact (hasSum_fintype _).summable
  have hw (C : clustersOff A ω) :
      Summable (fun z : (C : Set (Fin 6 → ℤ)) => w z) := by
    let : Fintype (C : Set (Fin 6 → ℤ)) := (hfinite C).fintype
    exact (hasSum_fintype _).summable
  have hsmul (C : clustersOff A ω) :
      (∑' z : (C : Set (Fin 6 → ℤ)), G ⟨C, z⟩) =
        u C • (∑' z : (C : Set (Fin 6 → ℤ)), w z) := by
    change (∑' z : (C : Set (Fin 6 → ℤ)), u C • w z) = _
    exact tsum_const_smul'' _
  refine ⟨hw, ?_, ?_⟩
  · convert hσ.sigma using 1
    funext C
    exact (hsmul C).symm
  calc
    _ = ∑' C : clustersOff A ω,
          ∑' z : (C : Set (Fin 6 → ℤ)), G ⟨C, z⟩ := by
      apply tsum_congr
      intro C
      exact (hsmul C).symm
    _ = ∑' p, G p := (Summable.tsum_sigma' hinner hσ).symm
    _ = _ := by
      have he := (exteriorClusterEquiv A ω).tsum_eq G
      simpa [G, exteriorClusterEquiv] using he.symm

/-- The exterior complex mark is integrable, and its expectation is the sitewise
outside joining series. -/
theorem integrable_exterior_mark_and_integral {L : ℕ} {b c : ℝ≥0}
    (hβ : (c : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (w : (Fin 6 → ℤ) → ℂ)
    (h : (∫⁻ q, ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a,
      ‖w z‖ₑ ∂(percolationMeasure L c).prod (percolationMeasure L (c - b))) < ⊤) :
    let hit := fun C : Set (Fin 6 → ℤ) =>
      ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
        (mergeRate L A C).toReal)))
    (∀ᵐ ω ∂percolationMeasure L c,
      (∀ C : clustersOff A ω,
        Summable (fun z : (C : Set (Fin 6 → ℤ)) => w z)) ∧
      Summable (fun C : clustersOff A ω =>
        (hit C).toReal • (∑' z : (C : Set (Fin 6 → ℤ)), w z))) ∧
    Integrable (fun ω => ∑' C : clustersOff A ω,
      (hit C).toReal • (∑' z : (C : Set (Fin 6 → ℤ)), w z))
      (percolationMeasure L c) ∧
    (∫ ω, ∑' C : clustersOff A ω,
      (hit C).toReal • (∑' z : (C : Set (Fin 6 → ℤ)), w z)
      ∂percolationMeasure L c) =
      ∑' v : {v : Fin 6 → ℤ // v ∉ A},
        (futureJoinProb L b c A v).toReal • w v := by
  dsimp only
  let μ := percolationMeasure L c
  let hit : Set (Fin 6 → ℤ) → ℝ≥0∞ := fun C =>
    ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
      (mergeRate L A C).toReal)))
  let F (v : {v : Fin 6 → ℤ // v ∉ A}) (ω : Bond → Bool) : ℂ :=
    (hit (cluster (closeAt A ω) v)).toReal • w v
  have hF (v : {v : Fin 6 → ℤ // v ∉ A}) : Measurable (F v) := by
    exact ((measurable_hit_cluster L (c - b) A v.property).ennreal_toReal).smul
      measurable_const
  have hpositive := lintegral_exterior_complex_carrier_lt_top L b c A w h
  have habs : (∫⁻ ω, ∑' v : {v : Fin 6 → ℤ // v ∉ A}, ‖F v ω‖ₑ ∂μ) < ⊤ := by
    calc
      _ = ∫⁻ ω, ∑' C : clustersOff A ω,
          hit C * (∑' z : (C : Set (Fin 6 → ℤ)), ‖w z‖ₑ) ∂μ := by
        apply lintegral_congr
        intro ω
        exact exterior_complex_carrier_pointwise L (c - b) A w ω
      _ < ⊤ := hpositive
  obtain ⟨haesite, hintsite, heqsite⟩ := complex_integral_tsum μ F hF habs
  have haepart : ∀ᵐ ω ∂μ,
      (∀ C : clustersOff A ω,
        Summable (fun z : (C : Set (Fin 6 → ℤ)) => w z)) ∧
      Summable (fun C : clustersOff A ω =>
        (hit C).toReal • (∑' z : (C : Set (Fin 6 → ℤ)), w z)) ∧
      (∑' C : clustersOff A ω,
        (hit C).toReal • (∑' z : (C : Set (Fin 6 → ℤ)), w z)) =
        ∑' v : {v : Fin 6 → ℤ // v ∉ A}, F v ω := by
    filter_upwards [ae_exterior_clusters_finite hβ A, haesite] with ω hω hsite
    exact exterior_complex_partition A ω (fun C => (hit C).toReal) w hω hsite
  refine ⟨haepart.mono (fun ω hω => ⟨hω.1, hω.2.1⟩), ?_, ?_⟩
  · exact hintsite.congr (haepart.mono fun ω hω => hω.2.2.symm)
  rw [integral_congr_ae (haepart.mono fun ω hω => hω.2.2), heqsite]
  apply tsum_congr
  intro v
  change (∫ ω, (hit (cluster (closeAt A ω) v)).toReal • w v ∂μ) = _
  rw [integral_smul_const]
  congr 1
  rw [integral_toReal
    (measurable_hit_cluster L (c - b) A v.property).aemeasurable
    (Filter.Eventually.of_forall fun ω => ENNReal.ofReal_lt_top)]
  exact congrArg ENNReal.toReal
    (futureJoinProb_eq_lintegral_hit L b c A v.property).symm

/-- Absolute integrability makes the sitewise complex joining series summable. -/
theorem summable_futureJoinProb_mark (L : ℕ) (b c : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (w : (Fin 6 → ℤ) → ℂ)
    (h : (∫⁻ q, ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a,
      ‖w z‖ₑ ∂(percolationMeasure L c).prod (percolationMeasure L (c - b))) < ⊤) :
    Summable (fun v => (futureJoinProb L b c A v).toReal • w v) := by
  have hp (v : Fin 6 → ℤ) : futureJoinProb L b c A v ≠ ⊤ := by
    unfold futureJoinProb
    exact measure_ne_top _ _
  have hnorm :
      (∑' v, ‖(futureJoinProb L b c A v).toReal • w v‖ₑ) < ⊤ := by
    calc
      _ = ∑' v, ‖w v‖ₑ * futureJoinProb L b c A v := by
        apply tsum_congr
        intro v
        rw [eNorm_hit_smul _ (hp v)]
        exact mul_comm _ _
      _ = ∫⁻ q, ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a,
            ‖w z‖ₑ ∂(percolationMeasure L c).prod (percolationMeasure L (c - b)) :=
        (lintegral_later_mark_eq_tsum L b c A (fun z => ‖w z‖ₑ)).symm
      _ < ⊤ := h
  exact (tsum_eNorm_ne_top_iff_summable_norm.mp hnorm.ne).of_norm

/-- The complex marked formula at residual intensity, before scalar normalization. -/
theorem complex_exterior_formula {L : ℕ} {b c : ℝ≥0}
    (hβ : (c : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (w : (Fin 6 → ℤ) → ℂ)
    (h : (∫⁻ q, ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a,
      ‖w z‖ₑ ∂(percolationMeasure L c).prod (percolationMeasure L (c - b))) < ⊤) :
    let hit := fun C : Set (Fin 6 → ℤ) =>
      ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
        (mergeRate L A C).toReal)))
    (∀ᵐ q ∂(percolationMeasure L c).prod (percolationMeasure L (c - b)),
      Summable (fun z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a => w z)) ∧
    (∀ᵐ ω ∂percolationMeasure L c,
      (∀ C : clustersOff A ω, Summable (fun z : (C : Set (Fin 6 → ℤ)) => w z)) ∧
        Summable (fun C : clustersOff A ω =>
          (hit C).toReal • (∑' z : (C : Set (Fin 6 → ℤ)), w z))) ∧
    Integrable (fun q => ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a, w z)
      ((percolationMeasure L c).prod (percolationMeasure L (c - b))) ∧
    Integrable (fun ω => ∑' C : clustersOff A ω,
      (hit C).toReal • (∑' z : (C : Set (Fin 6 → ℤ)), w z))
      (percolationMeasure L c) ∧
    (∫ q, ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a, w z
      ∂(percolationMeasure L c).prod (percolationMeasure L (c - b))) =
      (∑ a ∈ A, w a) +
        ∫ ω, ∑' C : clustersOff A ω,
          (hit C).toReal • (∑' z : (C : Set (Fin 6 → ℤ)), w z)
          ∂percolationMeasure L c := by
  dsimp only
  obtain ⟨hseedAE, hseedInt, hseedEq⟩ := integrable_later_mark_and_integral L b c A w h
  obtain ⟨hextAE, hextInt, hextEq⟩ :=
    integrable_exterior_mark_and_integral hβ A w h
  have hsum := summable_futureJoinProb_mark L b c A w h
  have hsplit := hsum.sum_add_tsum_compl (s := A)
  have hseedTerms :
      (∑ a ∈ A, (futureJoinProb L b c A a).toReal • w a) =
        ∑ a ∈ A, w a := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [futureJoinProb_of_mem L b c A ha]
    simp
  have hfull :
      (∫ q, ∑' z : ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a, w z
        ∂(percolationMeasure L c).prod (percolationMeasure L (c - b))) =
        (∑ a ∈ A, w a) +
          ∫ ω, ∑' C : clustersOff A ω,
            (ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
              (mergeRate L A C).toReal)))).toReal •
                (∑' z : (C : Set (Fin 6 → ℤ)), w z)
            ∂percolationMeasure L c := by
    rw [hseedEq, ← hsplit, hseedTerms]
    congr 1
    have hset : (↑A : Set (Fin 6 → ℤ))ᶜ = {v | v ∉ A} := by
      ext v
      simp
    rw [hset]
    exact hextEq.symm
  exact ⟨hseedAE, hextAE, hseedInt, hextInt, hfull⟩

end Auxiliary57

/-- An additive mark is a sum of its site weights. The signed or complex formula is on its absolutely
integrable carrier. -/
theorem future_volume_exterior_formula_of_inputs
    (h_cluster_conditioning_indep :
      ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
        (x : Fin 6 → ℤ) (E : Set (Bond → Bool)), MeasurableSet E →
        percolationMeasure L β
          ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
          percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
            percolationMeasure L β (closeAt A ⁻¹' E))
    (h_chi_bijection :
      ∀ (L : ℕ), 1 ≤ L →
        let I : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L}
        StrictMonoOn (chiReal L) I ∧ chiReal L '' I = Set.Ici 1 ∧
          flowTime L '' I = Set.Ici 0)
    {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0} (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) :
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
        ∑' C : clustersOff A ω, (hit C).toReal • (∑' z : (C : Set Site), w z) ∂percolationMeasure L βt) := by
  let _ := h_cluster_conditioning_indep
  let _ := h_chi_bijection
  dsimp only
  have hs := Auxiliary57.scalar_exterior_formula hL hst hβt A hA
  dsimp only at hs
  refine ⟨hs.1, hs.2.1, hs.2.2, ?_⟩
  intro w hw
  have hm := Auxiliary57.complex_exterior_formula hβt A w hw
  dsimp only at hm
  rw [NNReal.coe_sub hst] at hm
  obtain ⟨hae, hextAE, hint, hextInt, heq⟩ := hm
  refine ⟨hae, hextAE, hint, hextInt, ?_⟩
  exact congrArg (fun z : ℂ =>
    (chiReal L βs / chiReal L βt / (A.card : ℝ)) • z) heq

end Z6

end
