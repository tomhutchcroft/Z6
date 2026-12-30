module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.PathDeficitsLeClosingCycleAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZeroAux

/-!
# Positive closure of path deficits

We sum the endpoint bounds in the exterior of each path. For the phased deficit we use the
characteristic function of the displacement measure.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary574

variable {L : ℕ} {β : ℝ≥0} {n : ℕ} [NeZero n]

/-! ### Expanding the path bracket into a sum over finite tuples -/

noncomputable def mass (L : ℕ) (β : ℝ≥0) (A : Fin n → Shape) :=
  percolationMeasure L β (tupleEvent A) * (rootFactor 0 (A 0) * pathWeight L A)

theorem norm_real (x : ℝ≥0∞) : ‖x.toReal‖ₑ ≤ x := by
  rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

theorem series {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : (Fin n → Shape) → E)
    (hf : ∑' A, mass L β A * ‖f A‖ₑ < ⊤) :
    (∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal⁻¹ •
      F16.pathSum L n f ω (cluster ω 0) ∂percolationMeasure L β) =
        ∑' A, (mass L β A).toReal • f A := by
  let w (A : Fin n → Shape) := rootFactor 0 (A 0) * pathWeight L A
  let g (A : Fin n → Shape) := (tupleEvent A).indicator (fun _ => (w A).toReal • f A)
  calc
    _ = ∫ ω, ∑' A, g A ω ∂percolationMeasure L β := by
      apply integral_congr_ae
      filter_upwards [Auxiliary853.ae_cluster_finset hb] with ω hω
      obtain ⟨K, hK⟩ := hω
      rw [hK, F16.pathSum, finLift_coe, ← tsum_const_smul'']
      let S := {A : Fin n → Shape | shapes A ∈ cycleTuples n ω K}
      refine (tsum_subtype S (fun A => ((K : Set Site).encard : ℝ≥0∞).toReal⁻¹ •
        (pathWeight L A).toReal • f A)).trans ?_
      refine tsum_congr fun A => ?_
      have he : A ∈ S ↔ ω ∈ tupleEvent A ∧ (0 : Site) ∈ A 0 := by
        constructor
        · rintro ⟨h, hi, he⟩
          refine ⟨⟨h, fun i j hij => hi (congrArg (fun B : Shape => (B : Set Site)) hij)⟩, ?_⟩
          change (0 : Site) ∈ shapes A 0
          rw [he, ← hK]
          exact mem_cluster_self ω 0
        · rintro ⟨⟨h, hi⟩, hz⟩
          obtain ⟨x, hx⟩ := h 0
          exact ⟨h, fun i j hij => hi (Finset.coe_injective hij), hx.symm.trans
            (((cluster_eq_of_mem (show (0 : Site) ∈ cluster ω x from hx ▸ hz)).symm).trans hK)⟩
      by_cases ht : A ∈ S
      · have h := he.mp ht
        have ha : A 0 = K := Finset.coe_injective ht.2.2
        rw [Set.indicator_of_mem ht, show g A ω = _ from Set.indicator_of_mem h.1 _]
        simp only [w, rootFactor, Set.indicator_of_mem (show (0 : Site) ∈ (K : Set Site)
          from ha ▸ h.2), ha, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
          ENNReal.toReal_mul, ENNReal.toReal_inv, mul_smul]
      · rw [Set.indicator_of_notMem ht]
        by_cases hu : ω ∈ tupleEvent A
        · have hz : (0 : Site) ∉ A 0 := fun h => ht (he.mpr ⟨hu, h⟩)
          simp [g, hu, w, rootFactor, Set.indicator_apply, hz]
        · simp [g, hu]
    _ = _ := by
      rw [integral_tsum (fun A => (stronglyMeasurable_const.indicator
        (tupleEvent_meas A)).aestronglyMeasurable)]
      · refine tsum_congr fun A => ?_
        rw [integral_indicator_const _ (tupleEvent_meas A), mass]
        simp only [w, ENNReal.toReal_mul, mul_smul, Measure.real]
      · refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum fun A => ?_) hf)
        simp only [eNorm_indicator_eq_indicator_eNorm, lintegral_indicator_const
          (tupleEvent_meas A), eNorm_smul]
        rw [mul_comm, mass, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_left (norm_real (w A)) _) _

/-! ### Summing the endpoint contacts over the closing cluster -/

noncomputable def ends (L : ℕ) (A D : Shape) (u v : Site) : ℝ :=
  attachWeight L A u * attachWeight L D v

theorem ends_nn (L : ℕ) (A D : Shape) (u v : Site) : 0 ≤ ends L A D u v :=
  mul_nonneg (Auxiliary257.attachWeight_nonneg _ _ _) (Auxiliary257.attachWeight_nonneg _ _ _)

noncomputable def exterior (L : ℕ) (β : ℝ≥0) (U : Shape) (F : Shape → ℝ≥0∞)
    (u v : Site) :=
  ∑' B : Shape, q L β U B * (if u ∈ B then if v ∈ B then F B else 0 else 0)

theorem contract (L : ℕ) (β : ℝ≥0) (U A D : Shape) (F : Shape → ℝ≥0∞) :
    (∑' u, ∑' v, ENNReal.ofReal (ends L A D u v) * exterior L β U F u v) =
      ∑' B, q L β U B * (mergeRate L A B * mergeRate L D B * F B) := by
  simp only [ends, ENNReal.ofReal_mul (Auxiliary257.attachWeight_nonneg _ _ _), exterior,
    ← ENNReal.tsum_mul_left, merge_tsum, ← ENNReal.tsum_mul_right]
  simp_rw [tsum_comm (ι := Site) (ι' := Shape)]
  refine tsum_congr fun B => ?_
  conv_rhs => rw [tsum_comm]
  refine tsum_congr fun u => tsum_congr fun v => ?_
  by_cases hu : u ∈ B <;> by_cases hv : v ∈ B <;> simp [hu, hv]
  ring

noncomputable def closing (L : ℕ) (β : ℝ≥0) (F : (Fin n → Shape) → Shape → ℝ≥0∞) :=
  anchored L β (0 : Fin n) (fun A => pathWeight L A *
    ∑' B, q L β (pathUnion A) B * (mergeRate L (A 0) B *
      mergeRate L (A (Fin.rev 0)) B * F A B))

theorem bound (g : (Fin n → Shape) → ℝ≥0∞) (F : (Fin n → Shape) → Shape → ℝ≥0∞)
    (h : ∀ A, g A ≤ ∑' u, ∑' v, ENNReal.ofReal (ends L (A 0) (A (Fin.rev 0)) u v) *
      exterior L β (pathUnion A) (F A) u v) :
    (∑' A, mass L β A * g A) ≤ closing L β F := by
  refine tsum_le_tsum fun A => ?_
  specialize h A
  rw [contract] at h
  refine (mul_le_mul_right h (mass L β A)).trans_eq ?_
  unfold mass
  ring

theorem real_bound (hb : (β : ℝ≥0∞) < criticalIntensity L) (r : ℕ+) (M : (Fin n → Shape) → ℕ)
    (h : ∀ U u v, let t := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
        ((clusterOff U ω u).encard : ℝ≥0∞) ^ (1 + (r : ℕ)) ∂percolationMeasure L β
      0 ≤ offDeficit L β U 1 r u v ∧ offDeficit L β U 1 r u v ≤ t.toReal)
    (hc : closing L β (fun A B => (B.card : ℝ≥0∞) ^ (1 + (r : ℕ)) * M A) < ⊤) :
    rootBracketReal L β (F16.pathSum L n fun A =>
      (M A : ℝ) * pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 1 r) ≤
      (closing L β (fun A B => (B.card : ℝ≥0∞) ^ (1 + (r : ℕ)) * M A)).toReal := by
  let f (A : Fin n → Shape) :=
    (M A : ℝ) * pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 1 r
  have ht : (∑' A, mass L β A * ‖f A‖ₑ) ≤
      closing L β (fun A B => (B.card : ℝ≥0∞) ^ (1 + (r : ℕ)) * M A) := by
    apply bound
    intro A
    dsimp only [f, pathEndDeficit]
    rw [eNorm_mul]
    refine (mul_le_mul_right eNorm_tsum_le_tsum_eNorm _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun u => (mul_le_mul_right eNorm_tsum_le_tsum_eNorm _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun v => ?_
    let U := pathUnion A
    let t := fun S : Set Site => if v ∈ S then (S.encard : ℝ≥0∞) ^ (1 + (r : ℕ)) else 0
    have hh := h U u v
    have hu : ‖offDeficit L β U 1 r u v‖ₑ ≤
        ∑' B, q L β U B * (if u ∈ B then t B else 0) := by
      rw [q_sum hb U u t (by simp [t]), ← ofReal_norm, Real.norm_of_nonneg hh.1]
      refine (ENNReal.ofReal_le_ofReal hh.2).trans (ENNReal.ofReal_toReal_le.trans ?_)
      rw [← lintegral_indicator (Auxiliary257.measurableSet_mem_clusterOff U u v)]
      simp only [t, Set.indicator_apply, Set.mem_ofPred_eq, le_refl]
    change ‖(M A : ℝ)‖ₑ * ‖ends L (A 0) (A (Fin.rev 0)) u v * offDeficit L β U 1 r u v‖ₑ ≤ _
    rw [eNorm_mul, ← ofReal_norm, Real.norm_of_nonneg (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ← ofReal_norm, Real.norm_of_nonneg (ends_nn _ _ _ _ _)]
    refine (mul_le_mul_right (mul_le_mul_right hu _) _).trans_eq ?_
    simp only [exterior, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun B => by
      by_cases hb : u ∈ B <;> by_cases hv : v ∈ B <;>
        simp [t, hb, hv, U, Set.encard_coe_eq_coe_finsetCard]
      ring
  have he := series hb f (ht.trans_lt hc)
  simp only [smul_eq_mul, inv_mul_eq_div] at he
  change rootBracketReal L β (F16.pathSum L n f) ≤ _
  rw [rootBracketReal, he, ← ENNReal.ofReal_le_iff_le_toReal hc.ne]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.norm_eq_abs, ofReal_norm]
  refine eNorm_tsum_le_tsum_eNorm.trans ((tsum_le_tsum fun A => ?_).trans ht)
  rw [eNorm_mul]
  exact mul_le_mul_left (norm_real _) _

/-! ### Characteristic function of the displacement between the volume labels -/

abbrev Space := EuclideanSpace ℝ (Fin 6)

def Rep (μ : Measure Space) (f : Space → ℂ) : Prop :=
  μ univ < ⊤ → ∀ k, charFun μ k = f k

theorem rep_sum {ι : Type} (μ : ι → Measure Space) (f : ι → Space → ℂ)
    (h : ∀ i, Rep (μ i) (f i)) : Rep (Measure.sum μ) (fun k => ∑' i, f i k) := by
  intro hm k
  let : IsFiniteMeasure (Measure.sum μ) := ⟨hm⟩
  rw [charFun_apply, integral_sum_measure]
  · exact tsum_congr fun i => h i ((Measure.le_sum μ i univ).trans_lt hm) k
  · refine (integrable_const (μ := Measure.sum μ) (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun x => ?_)
    simp

theorem rep_scale (c : ℝ≥0∞) {μ : Measure Space} {f : Space → ℂ} (h : Rep μ f) :
    Rep (c • μ) (fun k => c.toReal • f k) := by
  intro hm k
  rw [charFun_apply, integral_smul_measure, ← charFun_apply]
  by_cases hc : c = 0
  · simp [hc]
  have ht : μ univ < ⊤ := by
    by_contra! h'
    rw [smul_apply, smul_eq_mul, top_unique h', ENNReal.mul_top hc] at hm
    exact (lt_irrefl _ hm)
  rw [h ht]

noncomputable def labels (L : ℕ) (β : ℝ≥0) (U : Shape) (u v : Site) : Measure Space :=
  Measure.sum fun z : Site => Measure.sum fun y : Site =>
    ENNReal.ofReal (vertexDeficit L β U u z v y) • Measure.dirac (latticeEuclid (y - z))

noncomputable def endpoints (L : ℕ) (β : ℝ≥0) (A : Fin n → Shape) : Measure Space :=
  Measure.sum fun u : Site => Measure.sum fun v : Site =>
    ENNReal.ofReal (ends L (A 0) (A (Fin.rev 0)) u v) • labels L β (pathUnion A) u v

noncomputable def displacement (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] : Measure Space :=
  Measure.sum fun A : Fin n → Shape => mass L β A • endpoints L β A

theorem rep_endpoints (A : Fin n → Shape)
    (h : ∀ U u z v y, 0 ≤ vertexDeficit L β U u z v y) :
    Rep (endpoints L β A)
      (phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A)) := by
  unfold endpoints phasedPathEndDeficit
  refine rep_sum _ (fun u k => ∑' v, (ends L (A 0) (A (Fin.rev 0)) u v : ℂ) *
    ∑' z, ∑' y, F16.latticePhase k (y - z) *
      (vertexDeficit L β (pathUnion A) u z v y : ℂ)) fun u => ?_
  refine rep_sum _ (fun v k => (ends L (A 0) (A (Fin.rev 0)) u v : ℂ) *
    ∑' z, ∑' y, F16.latticePhase k (y - z) *
      (vertexDeficit L β (pathUnion A) u z v y : ℂ)) fun v => ?_
  have hr : Rep (labels L β (pathUnion A) u v) (fun k => ∑' z, ∑' y,
      F16.latticePhase k (y - z) * (vertexDeficit L β (pathUnion A) u z v y : ℂ)) := by
    refine rep_sum _ (fun z k => ∑' y, F16.latticePhase k (y - z) *
      (vertexDeficit L β (pathUnion A) u z v y : ℂ)) fun z => ?_
    refine rep_sum _ (fun y k => F16.latticePhase k (y - z) *
      (vertexDeficit L β (pathUnion A) u z v y : ℂ)) fun y _ k => ?_
    dsimp only
    rw [charFun_apply, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h _ _ _ _ _),
      Complex.real_smul, real_inner_comm, F16.latticePhase, mul_comm Complex.I, mul_comm]
  simpa only [ENNReal.toReal_ofReal (ends_nn _ _ _ _ _), Complex.real_smul] using
    rep_scale (ENNReal.ofReal (ends L (A 0) (A (Fin.rev 0)) u v)) hr

theorem phase_eq (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (h : ∀ U u z v y, 0 ≤ vertexDeficit L β U u z v y)
    (hm : displacement L β n univ < ⊤) :
    phasedPathDeficit L β n = charFun (displacement L β n) := by
  funext k
  let f (A : Fin n → Shape) := phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A)
  have ht : (∑' A, mass L β A * ‖f A k‖ₑ) < ⊤ := by
    refine lt_of_le_of_lt ?_ hm
    rw [displacement, Measure.sum_apply_of_countable]
    refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
    by_cases ha : endpoints L β A univ < ⊤
    · rw [← ofReal_norm, show f A k = _ from (rep_endpoints A h ha k).symm]
      exact (ENNReal.ofReal_le_ofReal (norm_charFun_le _)).trans ENNReal.ofReal_toReal_le
    · exact le_trans le_top (not_lt.mp ha)
  have he := series hb (fun A => f A k) ht
  simp only [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div] at he
  change rootBracketComplex L β (F16.pathSum L n (fun A => f A k)) = _
  rw [rootBracketComplex, he]
  exact (rep_sum _ (fun A k => (mass L β A).toReal • f A k)
    (fun A => rep_scale _ (rep_endpoints A h)) hm k).symm

/-! ### Common-cluster domination for displacement moments -/

theorem vertex_le (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Shape) (u z v y : Site)
    (hd : vertexDeficit L β U u z v y ≤ (percolationMeasure L β
      {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω u}).toReal) :
    ENNReal.ofReal (vertexDeficit L β U u z v y) ≤
      ∑' B, q L β U B * (if u ∈ B then if v ∈ B then
        (if z ∈ B then if y ∈ B then 1 else 0 else 0) else 0 else 0) := by
  let S := {ω : Cfg | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω u}
  have hm : MeasurableSet S := (Auxiliary257.measurableSet_mem_clusterOff U u z).inter
    ((Auxiliary257.measurableSet_mem_clusterOff U u v).inter (Auxiliary257.measurableSet_mem_clusterOff U u y))
  refine (ENNReal.ofReal_le_ofReal hd).trans (ENNReal.ofReal_toReal_le.trans ?_)
  let t (D : Set Site) : ℝ≥0∞ := if v ∈ D then if z ∈ D then if y ∈ D then 1 else 0 else 0 else 0
  have hq := q_sum hb U u t (by simp [t])
  simp only [t, Finset.mem_coe] at hq
  rw [hq]
  rw [← setLIntegral_one, ← lintegral_indicator hm]
  refine le_of_eq <| lintegral_congr fun ω => ?_
  by_cases hv : v ∈ clusterOff U ω u <;> by_cases hz : z ∈ clusterOff U ω u <;>
    simp [S, Set.indicator_apply, hv, hz]

noncomputable def pairSum (g : Space → ℝ≥0∞) (B : Shape) :=
  ∑ z ∈ B, ∑ y ∈ B, g (latticeEuclid (y - z))

theorem labels_le (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : ∀ U u z v y, vertexDeficit L β U u z v y ≤ (percolationMeasure L β
      {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω u}).toReal)
    (U : Shape) (u v : Site) (g : Space → ℝ≥0∞) :
    (∫⁻ x, g x ∂labels L β U u v) ≤ exterior L β U (pairSum g) u v := by
  simp only [labels, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac]
  refine le_trans (tsum_le_tsum fun z => tsum_le_tsum fun y =>
    mul_le_mul_left (vertex_le hb U u z v y (hd _ _ _ _ _)) _) ?_
  simp only [← ENNReal.tsum_mul_right]
  simp_rw [tsum_comm (ι := Site) (ι' := Shape)]
  refine le_of_eq (tsum_congr fun B => ?_)
  by_cases hu : u ∈ B <;> by_cases hv : v ∈ B <;> simp [hu, hv]
  rw [pairSum, Finset.mul_sum]
  rw [tsum_eq_sum (s := B) (fun z hz => by simp [hz])]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [tsum_eq_sum (s := B) (fun y hy => by simp [hy]), Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => by simp [hz, hy]

theorem moment_le (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : ∀ U u z v y, vertexDeficit L β U u z v y ≤ (percolationMeasure L β
      {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω u}).toReal)
    (g : Space → ℝ≥0∞) :
    (∫⁻ x, g x ∂displacement L β n) ≤ closing L β (fun _ : Fin n → Shape => pairSum g) := by
  simp only [displacement, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
  apply bound
  intro A
  simp only [endpoints, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
  exact tsum_le_tsum fun u => tsum_le_tsum fun v => mul_le_mul_right (labels_le hb hd _ u v g) _

theorem curvature {μ : Measure Space} (hm : μ univ < ⊤)
    (hs : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ) < ⊤) :
    ContDiffAt ℝ 2 (charFun μ) 0 ∧
    -(Laplacian.laplacian (charFun μ) 0).re =
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ).toReal := by
  let : IsFiniteMeasure μ := ⟨hm⟩
  have hp : MemLp id (2 : ℕ) μ := by
    apply (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr
    refine ⟨by fun_prop, ?_⟩
    change (∫⁻ x : Space, ‖‖x‖ ^ 2‖ₑ ∂μ) < ⊤
    simp only [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    exact hs
  refine ⟨(contDiff_charFun hp).contDiffAt, ?_⟩
  have hi (i : Fin 6) : Integrable (fun x : Space => (x i) ^ 2) μ := by
    refine (hp.integrable_norm_pow').mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), id_eq, PiLp.norm_sq_eq_of_L2]
    simpa only [Real.norm_eq_abs, sq_abs] using
      (Finset.single_le_sum (f := fun j : Fin 6 => ‖x j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i))
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 6) ℝ)]
  have he (i : Fin 6) : iteratedFDeriv ℝ 2 (charFun μ) 0
      ![EuclideanSpace.basisFun (Fin 6) ℝ i, EuclideanSpace.basisFun (Fin 6) ℝ i] =
      -((∫ x, (x i) ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [iteratedFDeriv_charFun hp, Complex.I_sq, neg_one_mul, ← integral_complex_ofReal]
    simp [Fin.prod_univ_two, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, sq]
  simp only [he, Complex.re_sum, Complex.neg_re, Complex.ofReal_re, Finset.sum_neg_distrib, neg_neg]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have hsum (x : Space) : (∑ i, (x i) ^ 2) = ‖x‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  simp_rw [hsum]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (by fun_prop : AEStronglyMeasurable (fun x : Space => ‖x‖ ^ 2) μ)

theorem phase_bounds (hb : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) [NeZero n]
    (hn : ∀ U u z v y, 0 ≤ vertexDeficit L β U u z v y)
    (hd : ∀ U u z v y, vertexDeficit L β U u z v y ≤ (percolationMeasure L β
      {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧ y ∈ clusterOff U ω u}).toReal) :
    ContDiffAt ℝ 2 (phasedPathDeficit L β n) 0 ∧
    pathDeficit L β n ≤ (raw L β n (fun B => (B.card : ℝ≥0∞) ^ 2)).toReal ∧
    -(Laplacian.laplacian (phasedPathDeficit L β n) 0).re ≤ (raw L β n spread).toReal := by
  have h2 := raw_finite hb n _ (card_moments hb 2)
  have hx := raw_finite hb n _ (spread_moments hb)
  have h0 (B : Shape) : pairSum (fun _ => 1) B = (B.card : ℝ≥0∞) ^ 2 := by
    simp [pairSum, sq]
  have he (B : Shape) : pairSum (fun x => ENNReal.ofReal (‖x‖ ^ 2)) B = spread B := by
    rw [pairSum, Finset.sum_comm, spread, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun y _ => (ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)).symm
  have hm := moment_le (n := n) hb hd (fun _ => 1)
  have hs := moment_le (n := n) hb hd (fun x => ENNReal.ofReal (‖x‖ ^ 2))
  rw [lintegral_one, funext h0, closing, ← raw_close L β _ (fun z A => by simp)] at hm
  rw [funext he, closing, ← raw_close L β spread spread_move] at hs
  have hmt := hm.trans_lt h2
  obtain ⟨hc, hl⟩ := curvature hmt (hs.trans_lt hx)
  rw [pathDeficit, phase_eq hb hn hmt, hl, charFun_zero, Complex.ofReal_re]
  exact ⟨hc, ENNReal.toReal_mono h2.ne hm, ENNReal.toReal_mono hx.ne hs⟩

/-! ### Returning to the normalized cycle functionals -/

theorem scales (hb : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) :
    let Z := fun A : Shape => normalizedVolume L β A
    let S := closingCycleFunctional L β (n + 1)
    let S₂ := S (fun A => ENNReal.ofReal (Z A ^ 2))
    let S₃ := S (fun A => ENNReal.ofReal (Z A ^ 3))
    let Sξ := S (fun A => ENNReal.ofReal (Z A ^ 2 * shapeSpread L β A))
    S₂ < ⊤ ∧ S₃ < ⊤ ∧ Sξ < ⊤ ∧
    (raw L β n (fun B => (B.card : ℝ≥0∞) ^ 2)).toReal = S₂.toReal ∧
    (raw L β n (fun B => (B.card : ℝ≥0∞) ^ 3)).toReal = zetaReal L β * S₃.toReal ∧
    (raw L β n spread).toReal = xiSqReal L β * Sξ.toReal := by
  intro Z S S₂ S₃ Sξ
  have hz : 0 < zetaReal L β :=
    zero_lt_one.trans_le (one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal]))
  have hZ (A : Shape) : Z A = (A.card : ℝ) / zetaReal L β := by
    simp [Z, normalizedVolume, Set.encard_coe_eq_coe_finsetCard]
  have h₂ := scaled hb n _ (fun A => ENNReal.ofReal (Z A ^ 2)) 1 zero_le_one
    (raw_finite hb n _ (card_moments hb 2)) (by simp) (by
      intro A
      rw [hZ, ← ENNReal.ofReal_mul (sq_nonneg _), inv_one, ENNReal.ofReal_one, one_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
      congr 1
      field_simp)
  have h₃ := scaled hb n _ (fun A => ENNReal.ofReal (Z A ^ 3)) (zetaReal L β) hz.le
    (raw_finite hb n _ (card_moments hb 3)) (fun h => (hz.ne' h).elim) (by
      intro A
      rw [hZ, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp)
  have hx := xiSqReal_nonneg L β
  have hξ := scaled hb n spread (fun A => ENNReal.ofReal (Z A ^ 2 * shapeSpread L β A))
    (xiSqReal L β) hx (raw_finite hb n spread (spread_moments hb)) (raw_zero hb n) (by
      intro A
      by_cases ha : A.card = 0
      · simp [Finset.card_eq_zero.mp ha, hZ, shapeSpread, spread]
      rw [hZ, shapeSpread, spread, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hx)]
      congr 1
      by_cases h : xiSqReal L β = 0
      · simp [h]
      have ha' : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha
      field_simp)
  exact ⟨h₂.1, h₃.1, hξ.1, h₂.2.trans (one_mul _), h₃.2, hξ.2⟩

theorem real_bounds (hb : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) [NeZero n]
    (hd : ∀ (r : ℕ+) U u v, let t := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
        ((clusterOff U ω u).encard : ℝ≥0∞) ^ (1 + (r : ℕ)) ∂percolationMeasure L β
      0 ≤ offDeficit L β U 1 r u v ∧ offDeficit L β U 1 r u v ≤ t.toReal) :
    secondMomentPathDeficit L β n ≤ (raw L β n (fun B => (B.card : ℝ≥0∞) ^ 3)).toReal ∧
    ∀ i : Fin n,
      let C := cycleSum L β (n + 1) (markVector [0, 0, i.succ])
      C < ⊤ ∧ markedPathDeficit L β n i ≤ C.toReal := by
  constructor
  · have he : raw L β n (fun B => (B.card : ℝ≥0∞) ^ 3) =
        closing L β (fun _ : Fin n → Shape => fun B => (B.card : ℝ≥0∞) ^ 3) :=
      raw_close L β _ (fun z A => by simp)
    have hf := raw_finite hb n _ (card_moments hb 3)
    rw [he] at hf ⊢
    have h3 : 1 + ((2 : ℕ+) : ℕ) = 3 := by decide
    simpa only [Nat.cast_one, mul_one, one_mul, secondMomentPathDeficit, h3] using
      real_bound hb 2 (fun _ : Fin n → Shape => 1) (hd 2)
        (by simpa only [Nat.cast_one, mul_one, h3] using hf)
  · intro i C
    obtain ⟨hc, he⟩ := marked_close hb i
    refine ⟨hc, ?_⟩
    change C = _ at he
    rw [he]
    exact real_bound hb 1 (fun A => (A i).card) (hd 1) (he.symm.trans_lt hc)

end Auxiliary574

/-- Closing cluster is position zero, so the old path position i becomes i.succ. The curvature uses
physical frequencies. -/
theorem path_deficits_le_closing_cycle_of_inputs
    (h_exterior_deficits_nonneg_and_domain_order :
      ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (U U' : Finset (Fin 6 → ℤ)) (_hUU' : U ⊆ U'),
      let μ := percolationMeasure L β
      (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ,
        let common := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
          ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ
        offMoment L β U p u < ⊤ ∧ offMoment L β U q v < ⊤ ∧ common < ⊤ ∧
        0 ≤ offDeficit L β U' p q u v ∧
        offDeficit L β U' p q u v ≤ offDeficit L β U p q u v ∧
        offDeficit L β U p q u v ≤ common.toReal) ∧
      ∀ u z v y : Fin 6 → ℤ,
        0 ≤ vertexDeficit L β U' u z v y ∧
        vertexDeficit L β U' u z v y ≤ vertexDeficit L β U u z v y ∧
        vertexDeficit L β U u z v y ≤
          (μ {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧
            y ∈ clusterOff U ω u}).toReal)
    (h_cluster_conditioning_indep :
      ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
        (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (_hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) [NeZero n] :
    let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
    let S := closingCycleFunctional L β (n + 1)
    let S₂ := S (fun A => ENNReal.ofReal (Z A ^ 2))
    let S₃ := S (fun A => ENNReal.ofReal (Z A ^ 3))
    let Sξ := S (fun A => ENNReal.ofReal (Z A ^ 2 * shapeSpread L β A))
    S₂ < ⊤ ∧ S₃ < ⊤ ∧ Sξ < ⊤ ∧
    ContDiffAt ℝ 2 (phasedPathDeficit L β n) 0 ∧
    pathDeficit L β n ≤ S₂.toReal ∧
    secondMomentPathDeficit L β n ≤ zetaReal L β * S₃.toReal ∧
    -(Laplacian.laplacian (phasedPathDeficit L β n) 0).re ≤ xiSqReal L β * Sξ.toReal ∧
    ∀ i : Fin n,
      let C := cycleSum L β (n + 1) (markVector [0, 0, i.succ])
      C < ⊤ ∧ markedPathDeficit L β n i ≤ C.toReal := by
  
  -- independence, so the single-cluster conditioning premise is redundant.
  have _ := h_cluster_conditioning_indep
  have hd (U : Finset (Fin 6 → ℤ)) :=
    h_exterior_deficits_nonneg_and_domain_order L β hβ U U (Finset.Subset.refl U)
  obtain ⟨h₂, h₃, hξ, e₂, e₃, eξ⟩ := Auxiliary574.scales hβ n
  obtain ⟨hc, hm, hs⟩ := Auxiliary574.phase_bounds hβ n
    (fun U u z v y => ((hd U).2 u z v y).1) (fun U u z v y => ((hd U).2 u z v y).2.2)
  obtain ⟨hk, hi⟩ := Auxiliary574.real_bounds hβ n (fun r U u v => by
    have h := ((hd U).1 1 r u v).2.2.2
    exact ⟨h.1, h.2.2⟩)
  exact ⟨h₂, h₃, hξ, hc, hm.trans_eq e₂, hk.trans_eq e₃, hs.trans_eq eξ, hi⟩

end Z6
