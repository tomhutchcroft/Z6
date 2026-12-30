module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux6
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux5
import all Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux6
import all Z6.Proofs.LabelledLatticeIntegrability
import Z6.Foundations.FlowVariables
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux2
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Proofs.MarkedMixedEndPairForcingBound
import all Z6.Proofs.LabelledRhsContinuity
import all Z6.Proofs.LabelledRhsContinuityAux
import all Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Evolution.DeficitPositivityAux
public import Z6.Proofs.PhasedDeficitPathInnerDerivativeAux

/-!
# The merger source limit `(src)` of the labelled clock identity

The raw merger source of the free box `Λ_n` is the box average of the root terms of the translated
windows, with the source contact family of `Aux6` (translation invariance of the percolation law).
The generic root machinery of `Aux5` gives its uniform limit on `[0, β₂]`: the lattice root term
of the lattice source family. Conditioning the source law on the root configuration identifies
that lattice root term with `U₃ · clockPhasedSource`: the source law divides the raw two-cluster
weight by `U₃ > 0`. This is the hypothesis `hsrc` of `box_limits_of_terms`.
-/

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Z6.TreeWitnesses (Site)

public section

namespace Z6
namespace Auxiliary2343

/-! ### Translation invariance of the box source family -/

theorem boxSrcC_shift (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D U : Finset Site) (r b c : Site) :
    boxSrcC L β f (D.image (· + r)) (U.image (· + r)) (b + r) (c + r) =
      boxSrcC L β f D U b c := by
  classical
  have hinj : Function.Injective (fun A : Finset Site => A.image (· + r)) :=
    Finset.image_injective (add_left_injective r)
  unfold boxSrcC
  rw [Finset.powerset_image, Finset.sum_image fun A _ B _ h => hinj h]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.image_erase hinj, Finset.sum_image fun A _ B _ h => hinj h]
  refine Finset.sum_congr rfl fun A' _ => ?_
  have hP : percolationMeasure L β {ω | Auxiliary818.window (D.image (· + r)) ω ∈
      {ω' | ((A.image (· + r) : Finset Site) : Set Site) ∈ clustersOff (U.image (· + r)) ω' ∧
        ((A'.image (· + r) : Finset Site) : Set Site) ∈ clustersOff (U.image (· + r)) ω'}} =
      percolationMeasure L β {ω | Auxiliary818.window D ω ∈
        {ω' | (A : Set Site) ∈ clustersOff U ω' ∧ (A' : Set Site) ∈ clustersOff U ω'}} := by
    have h := measure_window_shift L β D r (fun η =>
      ((A.image (· + r) : Finset Site) : Set Site) ∈ clustersOff (U.image (· + r)) η ∧
        ((A'.image (· + r) : Finset Site) : Set Site) ∈ clustersOff (U.image (· + r)) η)
    simp only [Auxiliary2976.AlternatingCycleLocalPathTestBound.mem_clustersOff_shift] at h
    exact h
  have hW : mergeRate L ((A.image (· + r) : Finset Site) : Set Site)
      ((A'.image (· + r) : Finset Site) : Set Site) = mergeRate L (A : Set Site) (A' : Set Site) := by
    rw [Finset.coe_image, Finset.coe_image, Auxiliary45.mergeRate_shift]
  rw [hP, hW, Auxiliary276.attachWeight_image, Auxiliary276.attachWeight_image,
    Finset.sum_image fun a _ b _ h => add_right_cancel h]
  congr 1
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_image fun a _ b _ h => add_right_cancel h]
  simp only [add_sub_add_right_eq_sub]

/-! ### The box source is a box average of root terms -/

theorem boxSource_eq (L : ℕ) (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ) (n : ℕ) (β : ℝ≥0) :
    boxSource L k φ n β = ((boxSet n).card : ℂ)⁻¹ * ∑ r ∈ boxSet n,
      ∫ ω, rootFunAt r (gPair (boxSrcC L β (fun d => mFourier d (F19.rescaledTorusFrequency 1 k))
        (boxSet n)) φ) (Auxiliary818.window (boxSet n) ω) ∂percolationMeasure L β := by
  rfl

/-- **Box-to-lattice limit of the raw merger source**, uniformly on `[0, β₂]`. -/
theorem boxSource_tendstoUniformlyOn {L : ℕ} {β₂ : ℝ≥0}
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (k : EuclideanSpace ℝ (Fin 6)) {φ : ℕ → ℂ}
    {B : ℝ} (hφ : ∀ N, ‖φ N‖ ≤ B * (N + 1)) :
    TendstoUniformlyOn (fun n (β : ℝ≥0) => boxSource L k φ n β)
      (fun β => ∫ ω, rootFun (gPair (latSrcC L β
        (fun d => mFourier d (F19.rescaledTorusFrequency 1 k))) φ) ω ∂percolationMeasure L β)
      atTop (Set.Iic β₂) := by
  set θ := F19.rescaledTorusFrequency 1 k
  have hf : ∀ d, ‖(fun d => mFourier d θ) d‖ ≤ 1 := fun d => norm_phase_le θ d
  have h := gBox_average_tendsto (fun β D U b c => boxSrcC L β (fun d => mFourier d θ) D U b c)
    (fun β U b c => latSrcC L β (fun d => mFourier d θ) U b c) hβ₂ ENNReal.toReal_nonneg hφ
    (fun β hβ D U b c => norm_boxSrcC_le hf hβ₂ hβ D U b c)
    (fun β hβ U b c => norm_latSrcC_le hf hβ₂ hβ U b c)
    (fun B ε hε => srcC_tendsto_ball hf hβ₂ B ε hε)
    (fun β D U r b c => boxSrcC_shift L β _ D U r b c)
  refine h.congr (Eventually.of_forall fun n t _ => ?_)
  exact (boxSource_eq L k φ n t).symm

/-! ### The lattice identity: the lattice root term is `U₃ · clockPhasedSource` -/

theorem phase_eq_exp' {ξ : ℝ} (hξ : 0 < ξ) (w : EuclideanSpace ℝ (Fin 6)) (x : Fin 6 → ℤ) :
    mFourier x (F19.rescaledTorusFrequency ξ w) =
      Complex.exp (↑⟪ξ⁻¹ • latticeEuclid x, w⟫ * Complex.I) := by
  simp only [mFourier, F19.rescaledTorusFrequency, ContinuousMap.coe_mk,
    fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, latticeEuclid, PiLp.smul_apply, smul_eq_mul]
  push_cast
  have hπ : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hξ' : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  field_simp

theorem phase_eq_exp (k : EuclideanSpace ℝ (Fin 6)) (z : Site) :
    mFourier z (F19.rescaledTorusFrequency 1 k) =
      Complex.exp (Complex.I * (inner ℝ k (latticeEuclid z) : ℝ)) := by
  rw [phase_eq_exp' one_pos, inv_one, one_smul, real_inner_comm, mul_comm]

theorem cycleUnitU_three_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : 0 < cycleUnitU L β 3 := by
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have h1 := chiReal_pos hb
  have h2 := Auxiliary274.flowG_pos hL hβ
  have h3 := flowLambda_pos hL (by exact_mod_cast hβ0) hb
  unfold cycleUnitU
  positivity

/-- The source kernel of a seed and two contacts, tested against the phased clock test. -/
theorem integral_srcKernel {L : ℕ} {β : ℝ≥0} (hU : 0 < cycleUnitU L β 3)
    (k : EuclideanSpace ℝ (Fin 6)) {φ : ℕ → ℂ} {B : ℝ} (hφ : ∀ N, ‖φ N‖ ≤ B)
    (F : Finset Site) (b c : Site) (N : ℕ)
    (hint : Integrable (fun p : ℕ × ℕ × Site =>
        Complex.exp (Complex.I * (inner ℝ k (latticeEuclid p.2.2) : ℝ)) * φ p.1)
      (Measure.sum fun A : Finset Site => Measure.sum fun Bs : {B : Finset Site // B ≠ A} =>
        (percolationMeasure L β {ω | (A : Set Site) ∈ clustersOff F ω ∧
            (Bs.val : Set Site) ∈ clustersOff F ω} *
          ENNReal.ofReal (attachWeight L A b * attachWeight L Bs.val c) *
            mergeRate L (A : Set Site) (Bs.val : Set Site) *
              ENNReal.ofReal (cycleUnitU L β 3)⁻¹) •
          ∑ x' ∈ A, ∑ y' ∈ Bs.val, Measure.dirac (N, F.card + Bs.val.card, y' - x'))) :
    (cycleUnitU L β 3 : ℂ) * ∫ p, Complex.exp (Complex.I * (inner ℝ k (latticeEuclid p.2.2) : ℝ)) *
        φ p.1 ∂(Measure.sum fun A : Finset Site => Measure.sum fun Bs : {B : Finset Site // B ≠ A} =>
        (percolationMeasure L β {ω | (A : Set Site) ∈ clustersOff F ω ∧
            (Bs.val : Set Site) ∈ clustersOff F ω} *
          ENNReal.ofReal (attachWeight L A b * attachWeight L Bs.val c) *
            mergeRate L (A : Set Site) (Bs.val : Set Site) *
              ENNReal.ofReal (cycleUnitU L β 3)⁻¹) •
          ∑ x' ∈ A, ∑ y' ∈ Bs.val, Measure.dirac (N, F.card + Bs.val.card, y' - x')) =
      φ N * latSrcC L β (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) F b c := by
  set g : ℕ × ℕ × Site → ℂ := fun p =>
    Complex.exp (Complex.I * (inner ℝ k (latticeEuclid p.2.2) : ℝ)) * φ p.1 with hgdef
  have hg : ∀ p, ‖g p‖ ≤ B := fun p => by
    simp only [g]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hφ p.1
  have hd (p : ℕ × ℕ × Site) : Integrable g (Measure.dirac p) :=
    (integrable_const B).mono' (measurable_of_countable g).aestronglyMeasurable
      (ae_of_all _ hg)
  set M : Finset Site → Measure (ℕ × ℕ × Site) := fun A =>
    Measure.sum fun Bs : {B : Finset Site // B ≠ A} =>
      (percolationMeasure L β {ω | (A : Set Site) ∈ clustersOff F ω ∧
          (Bs.val : Set Site) ∈ clustersOff F ω} *
        ENNReal.ofReal (attachWeight L A b * attachWeight L Bs.val c) *
          mergeRate L (A : Set Site) (Bs.val : Set Site) *
            ENNReal.ofReal (cycleUnitU L β 3)⁻¹) •
        ∑ x' ∈ A, ∑ y' ∈ Bs.val, Measure.dirac (N, F.card + Bs.val.card, y' - x') with hM
  rw [integral_sum_measure hint, latSrcC, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun A => ?_
  rw [integral_sum_measure (hint.mono_measure (Measure.le_sum M A)), ← tsum_mul_left,
    ← tsum_mul_left]
  refine tsum_congr fun Bs => ?_
  rw [integral_smul_measure, integral_finsetSum_measure fun x' _ =>
    integrable_finsetSum_measure.mpr fun y' _ => hd _]
  have hx (x' : Site) : ∫ a, g a ∂(∑ y' ∈ Bs.val, Measure.dirac (N, F.card + Bs.val.card, y' - x')) =
      ∑ y' ∈ Bs.val, g (N, F.card + Bs.val.card, y' - x') := by
    rw [integral_finsetSum_measure fun y' _ => hd _]
    simp only [integral_dirac]
  simp only [hx]
  simp only [g, ← phase_eq_exp, ← Finset.sum_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (attachWeight_nonneg L A b)
      (attachWeight_nonneg L Bs.val c)), ENNReal.toReal_ofReal (inv_nonneg.mpr hU.le),
    Complex.real_smul]
  have hU' : (cycleUnitU L β 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU.ne'
  push_cast
  field_simp

/-- **The lattice source identity.** The lattice root term of the source family is `U₃ ·
clockPhasedSource`: condition the source law on the root configuration and cancel the
normalization `U₃⁻¹` of `F18.sourceLaw`. -/
theorem latSrcRoot_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : EuclideanSpace ℝ (Fin 6)) {φ : ℕ → ℂ} {B : ℝ}
    (hφ : ∀ N, ‖φ N‖ ≤ B) :
    ∫ ω, rootFun (gPair (latSrcC L β
        (fun d => mFourier d (F19.rescaledTorusFrequency 1 k))) φ) ω ∂percolationMeasure L β =
      (cycleUnitU L β 3 : ℂ) * clockPhasedSource L β φ k := by
  have hU := cycleUnitU_three_pos hL hβ0 hβ
  set θ := F19.rescaledTorusFrequency 1 k
  let g : ℕ × ℕ × Site → ℂ := fun p =>
    Complex.exp (Complex.I * (inner ℝ k (latticeEuclid p.2.2) : ℝ)) * φ p.1
  have hg : ∀ p, ‖g p‖ ≤ B := fun p => by
    simp only [g]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hφ p.1
  have hi := Auxiliary883.source_integrable hβ g hg
  unfold clockPhasedSource
  change _ = _ * ∫ p, g p ∂F18.sourceLaw L β
  rw [F18.sourceLaw, Auxiliary883.seed_eq_comp] at hi ⊢
  have hae := Measure.ae_integrable_of_integrable_comp hi
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [ProbabilityTheory.Kernel.integral_comp hi, ProbabilityTheory.Kernel.const_apply,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, hae] with η hη hint
  obtain ⟨F, hF⟩ := (hη 0).exists_finset_coe
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨0, by
    rw [← Finset.mem_coe, hF]; exact Relation.ReflTransGen.refl⟩
  rw [rootFun_coe _ hF.symm]
  rw [Auxiliary883.seed_apply _ hF.symm] at hint ⊢
  dsimp only at hint ⊢
  have hc0 : (F.card : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hct : (F.card : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hpos.ne')
  rw [integrable_smul_measure hc0 hct, integrable_finsetSum_measure] at hint
  rw [integral_smul_measure, integral_finsetSum_measure fun b hb => hint b hb]
  have hbc (b : Site) (hb : b ∈ F) (c : Site) (hc : c ∈ F) :=
    integral_srcKernel hU k hφ F b c (pivotalDist η b c)
      (integrable_finsetSum_measure.mp (hint b hb) c hc)
  rw [gPair, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Finset.mul_sum,
    Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [integral_finsetSum_measure fun c hc => integrable_finsetSum_measure.mp (hint b hb) c hc,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← hbc b hb c hc]
  push_cast
  ring

/-! ### The limit `(src)` -/

/-- **The limit (src)** on an open window `Ioo c e` of positive intensities inside `[0, β₂]`, `β₂ <
β_c`, in the shape of the hypothesis `hsrc` of `box_limits_of_terms`. -/
theorem box_limit_src {L : ℕ} (hL : 1 ≤ L) {β₂ : ℝ≥0}
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (k : EuclideanSpace ℝ (Fin 6)) (φ : ℕ → ℂ)
    (hφ : BddAbove (Set.range fun N => ‖φ N‖)) {c e : ℝ} (hc : 0 < c)
    (hce : ∀ t ∈ Set.Ioo c e, t.toNNReal ≤ β₂) :
    TendstoUniformlyOn (fun n (t : ℝ) => boxSource L k φ n t.toNNReal)
      (fun t => (cycleUnitU L t.toNNReal 3 : ℂ) * clockPhasedSource L t.toNNReal φ k)
      atTop (Set.Ioo c e) := by
  obtain ⟨B, hB⟩ := hφ
  have hB' : ∀ N, ‖φ N‖ ≤ B := fun N => hB ⟨N, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' 0)
  have hφ1 : ∀ N : ℕ, ‖φ N‖ ≤ B * ((N : ℝ) + 1) := fun N =>
    (hB' N).trans (le_mul_of_one_le_right hB0 (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
  have h := ((boxSource_tendstoUniformlyOn hβ₂ k hφ1).comp Real.toNNReal).mono
    fun t ht => hce t ht
  refine h.congr_right fun t ht => ?_
  have ht0 : 0 < t.toNNReal := Real.toNNReal_pos.mpr (hc.trans ht.1)
  have htc : (t.toNNReal : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast hce t ht) hβ₂
  exact latSrcRoot_eq hL ht0 htc k hB'

/-! ### The attachment term: conditioning on the root cluster -/

open Classical in
theorem append_int {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (x : {x : Site // x ∉ U}) (H : Finset Site → Finset Site → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hH : ∀ A B, ‖H A B‖ ≤ C * Auxiliary545.sz B ^ 1) :
    Integrable (fun ω => finLift (fun A =>
      ∑' B : {B : Set Site // B ∈ clustersOff U ω ∧ B ≠ ↑A},
        ((mergeRate L A B).toReal : ℂ) * finLift (H A) B) (clusterOff U ω x))
      (percolationMeasure L b) ∧
    (∫ ω, finLift (fun A => ∑' B : {B : Set Site // B ∈ clustersOff U ω ∧ B ≠ ↑A},
      ((mergeRate L A B).toReal : ℂ) * finLift (H A) B) (clusterOff U ω x)
      ∂percolationMeasure L b) =
    ∫ ω, finLift (fun A => Auxiliary545.T L b (U ∪ A) A (H A)) (clusterOff U ω x)
      ∂percolationMeasure L b := by
  let μ := percolationMeasure L b
  let S := fun A : Finset Site => {ω : Bond → Bool | clusterOff U ω x = (A : Set Site)}
  have hm A : MeasurableSet (S A) := Auxiliary47.measurable_clusterOff' U x (measurableSet_singleton _)
  have hd : Pairwise (Function.onFun Disjoint S) := fun _ _ h =>
    Set.disjoint_left.mpr fun _ ha hb => h (Finset.coe_inj.mp (Eq.trans (Eq.symm ha) hb))
  have hcov : (⋃ A, S A) =ᵐ[μ] Set.univ := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
    obtain ⟨A, hA⟩ := ((hw x).subset (Auxiliary47.clusterOff_subset_cluster U ω x)).exists_finset_coe
    simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨A, hA.symm⟩
  have hx (A) {ω} (h : ω ∈ S A) : x.val ∈ A := by
    have he : clusterOff U ω x = (A : Set Site) := h
    rw [clusterOff_of_notMem x.property] at he
    exact Finset.mem_coe.mp (he ▸ mem_cluster_self (closeAt U ω) x)
  have hμ A (B : Finset Site) :
      (μ.restrict (S A)).real {ω | (B : Set Site) ∈ clustersOff (U ∪ A) ω} =
        μ.real (S A) * Auxiliary545.p L b (U ∪ A) B := by
    rw [measureReal_def, Measure.restrict_apply (Auxiliary45.measurableSet_mem_clustersOff ..),
      Set.inter_comm]
    by_cases h : x.val ∈ A
    · have he : S A = {ω | (A : Set Site) ∈ clustersOff U ω} :=
        Set.ext fun _ => (Auxiliary93.mem_shape_event h).symm
      rw [he]
      exact (congrArg ENNReal.toReal (Auxiliary884.shape_indep L b U A B)).trans ENNReal.toReal_mul
    · have he : S A = ∅ := Set.eq_empty_of_forall_notMem fun _ hw => h (hx A hw)
      simp [he]
  let G (ω : Bond → Bool) := finLift (fun A =>
    ∑' B : {B : Set Site // B ∈ clustersOff U ω ∧ B ≠ ↑A},
      ((mergeRate L A B).toReal : ℂ) * finLift (H A) B) (clusterOff U ω x)
  let Z (A : Finset Site) := Auxiliary545.T L b (U ∪ A) A (H A)
  let g (A : Finset Site) (ω : Bond → Bool) := ∑' B : clustersOff (U ∪ A) ω,
    ((mergeRate L A B).toReal : ℂ) * finLift (H A) B
  have hg A : G =ᵐ[μ.restrict (S A)] g A := by
    filter_upwards [ae_restrict_mem (hm A)] with ω hw
    have h : clusterOff U ω x = (A : Set Site) := hw
    have he := Auxiliary884.restClusters ((Auxiliary93.mem_shape_event (hx A hw)).mpr h)
    unfold G g
    rw [h, finLift_coe, ← he]
    rfl
  have hi A := Auxiliary884.shapeIntegral hL hb (U ∪ A) A (μ.restrict (S A)) measureReal_nonneg
    (hμ A) hC (hH A)
  have hs : Summable fun A => μ.real (S A) * Auxiliary545.sz A := by
    have hi' := Auxiliary545.lint (f := Auxiliary545.sz) hb (k := 1) zero_le_one (by intro A; simp [Auxiliary545.sz]) U x
    refine (hasSum_integral_iUnion hm hd hi'.integrableOn).summable.congr fun A => ?_
    rw [setIntegral_congr_fun (hm A) (g := fun _ => Auxiliary545.sz A) (by
      intro ω hw; simp only [show clusterOff U ω x = _ from hw, finLift_coe]),
      setIntegral_const, smul_eq_mul]
  have hiG : IntegrableOn G (⋃ A, S A) μ := by
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun A => (hi A).1.congr (hg A).symm) ?_
    refine Summable.of_nonneg_of_le (fun A => integral_nonneg (fun _ => norm_nonneg _))
      (fun A => ?_) (hs.mul_right (C * Auxiliary545.M L b 1))
    exact (integral_congr_ae ((hg A).fun_comp norm)).trans_le ((hi A).2.2.trans_eq (by ring))
  have hZ A : ‖Z A‖ ≤ (C * Auxiliary545.M L b 1) * Auxiliary545.sz A ^ 1 :=
    (Auxiliary545.series hL hb le_rfl (U ∪ A) A hC (hH A)).2.trans_eq (by ring)
  have h₁ := hasSum_integral_iUnion hm hd hiG
  have h₂ := hasSum_integral_iUnion hm hd
    (Auxiliary545.lint hb (mul_nonneg hC (Auxiliary545.mp ..)) hZ U x).integrableOn
  refine ⟨integrableOn_univ.mp (hiG.congr_set_ae hcov.symm), ?_⟩
  rw [setIntegral_congr_set hcov, setIntegral_univ] at h₁ h₂
  refine (h₁.congr_fun (g := fun A => ∫ ω in S A, finLift Z (clusterOff U ω x) ∂μ) ?_).unique h₂
  intro A
  rw [integral_congr_ae (hg A), setIntegral_congr_fun (hm A) (g := fun _ => Z A)
    (by intro ω hw; simp only [show clusterOff U ω x = _ from hw, finLift_coe]),
    setIntegral_const, Complex.real_smul]
  exact (hi A).2.1.symm

/-- Two distinct clusters off `U` are disjoint. -/
theorem disjoint_of_clustersOff {U A C : Finset Site} {η : Bond → Bool}
    (hA : (A : Set Site) ∈ clustersOff U η) (hC : (C : Set Site) ∈ clustersOff U η)
    (hne : C ≠ A) : Disjoint C A := by
  rw [Finset.disjoint_left]
  intro z hzC hzA
  exact hne (Finset.coe_injective (((Auxiliary93.mem_shape_event hzC).mp hC).symm.trans
    ((Auxiliary93.mem_shape_event hzA).mp hA)))

theorem disjoint_U_of_clustersOff {U C : Finset Site} {η : Bond → Bool}
    (hC : (C : Set Site) ∈ clustersOff U η) : Disjoint C U := by
  obtain ⟨y, hy, hCy⟩ := hC
  rw [Finset.disjoint_left]
  intro z hz hzU
  have : z ∈ cluster (closeAt U η) y := by rw [← hCy]; exact_mod_cast hz
  exact Auxiliary257.notMem_of_mem_cluster_closeAt hy this hzU

open Classical in
/-- A finite cluster function at the cluster of `c` off `U`, as a sum over the finite sets. -/
theorem hasSum_finLift_clusterOff (U : Finset Site) (η : Bond → Bool) {c : Site} (hc : c ∉ U)
    (h : Finset Site → ℂ) :
    HasSum (fun C : Finset Site => if c ∈ C ∧ (C : Set Site) ∈ clustersOff U η then h C else 0)
      (finLift h (clusterOff U η c)) := by
  by_cases hfin : (clusterOff U η c).Finite
  · obtain ⟨F, hF⟩ := hfin.exists_finset_coe
    have hcF : c ∈ F := by
      rw [← Finset.mem_coe, hF, clusterOff_of_notMem hc]
      exact mem_cluster_self _ _
    have h1 := hasSum_single (f := fun C : Finset Site =>
      if c ∈ C ∧ (C : Set Site) ∈ clustersOff U η then h C else 0) F fun C hC => by
        refine ite_eq_right fun h' => hC (Finset.coe_injective ?_)
        rw [← (Auxiliary93.mem_shape_event h'.1).mp h'.2, hF]
    rw [ite_eq_left ⟨hcF, (Auxiliary93.mem_shape_event hcF).mpr hF.symm⟩, ← finLift_coe h F] at h1
    rwa [← hF]
  · have h0 : finLift h (clusterOff U η c) = 0 := by simp [finLift, hfin]
    rw [h0]
    convert hasSum_zero with C
    refine ite_eq_right fun h' => hfin ?_
    rw [(Auxiliary93.mem_shape_event h'.1).mp h'.2]
    exact C.finite_toSet

theorem attachWeight_eq_zero_of_notMem {L : ℕ} {A : Finset Site} {c : Site}
    (h : c ∉ A.biUnion (fun a => supBall a L)) : attachWeight L A c = 0 := by
  by_contra hne
  obtain ⟨a, ha, hab⟩ := exists_mem_supBall_of_attachWeight_ne_zero hne
  refine h (Finset.mem_biUnion.mpr ⟨a, ha, mem_supBall.mpr fun i => ?_⟩)
  rw [abs_sub_comm]
  exact mem_supBall.mp hab i

open Classical in
/-- **Site form** of a cluster sum against the merger rates with a cluster `A` off `U`: each
cluster `C ≠ A` is charged through its sites next to `A`. -/
theorem site_form (L : ℕ) (U A : Finset Site) (η : Bond → Bool)
    (hA : (A : Set Site) ∈ clustersOff U η) (Q : Finset Site → Prop) (h : Finset Site → ℂ) :
    ∑' C : Finset Site, (if Q C ∧ (C : Set Site) ∈ clustersOff U η ∧ C ≠ A then
        ((mergeRate L (A : Set Site) (C : Set Site)).toReal : ℂ) * h C else 0) =
      ∑ c ∈ A.biUnion (fun a => supBall a L) \ (U ∪ A), (attachWeight L A c : ℂ) *
        finLift (fun C => if Q C then h C else 0) (clusterOff U η c) := by
  set N := A.biUnion (fun a => supBall a L) \ (U ∪ A)
  set h' : Finset Site → ℂ := fun C => if Q C then h C else 0
  have hN (c : Site) (hc : c ∈ N) : c ∉ U := fun hu =>
    (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ hu)
  have hs (c : Site) (hc : c ∈ N) := (hasSum_finLift_clusterOff U η (hN c hc) h').mul_left
    (attachWeight L A c : ℂ)
  rw [Finset.sum_congr rfl fun c hc => (hs c hc).tsum_eq.symm,
    ← Summable.tsum_finsetSum fun c hc => (hs c hc).summable]
  refine tsum_congr fun C => ?_
  by_cases hCl : (C : Set Site) ∈ clustersOff U η
  · by_cases hCA : C = A
    · subst hCA
      rw [ite_eq_right fun h => h.2.2 rfl]
      refine (Finset.sum_eq_zero fun c hc => ?_).symm
      rw [ite_eq_right fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_right _ h.1), mul_zero]
    · have hdA := disjoint_of_clustersOff hA hCl hCA
      have hdU := disjoint_U_of_clustersOff hCl
      have e1 : ∑ c ∈ N, (attachWeight L A c : ℂ) *
          (if c ∈ C ∧ (C : Set Site) ∈ clustersOff U η then h' C else 0) =
          ∑ c ∈ N ∩ C, (attachWeight L A c : ℂ) * h' C := by
        rw [← Finset.sum_ite_mem]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c ∈ C <;> simp [hc, hCl]
      have e2 : ((mergeRate L (A : Set Site) (C : Set Site)).toReal : ℂ) =
          ∑ c ∈ N ∩ C, (attachWeight L A c : ℂ) := by
        have hw := Auxiliary545.wsum L A C
        simp only [Auxiliary545.w] at hw
        rw [hw, Complex.ofReal_sum]
        symm
        refine Finset.sum_subset Finset.inter_subset_right fun c hcC hc => ?_
        have hcN : c ∉ N := fun h => hc (Finset.mem_inter.mpr ⟨h, hcC⟩)
        have hcUA : c ∉ U ∪ A := by
          rw [Finset.mem_union, not_or]
          exact ⟨Finset.disjoint_left.mp hdU hcC, Finset.disjoint_left.mp hdA hcC⟩
        have : c ∉ A.biUnion (fun a => supBall a L) := fun h => hcN (Finset.mem_sdiff.mpr ⟨h, hcUA⟩)
        rw [attachWeight_eq_zero_of_notMem this, Complex.ofReal_zero]
      rw [e1, ← Finset.sum_mul, ← e2]
      by_cases hQ : Q C
      · rw [ite_eq_left ⟨hQ, hCl, hCA⟩]
        simp [h', hQ]
      · rw [ite_eq_right fun h => hQ h.1]
        simp [h', hQ]
  · rw [ite_eq_right fun h => hCl h.2.1]
    exact (Finset.sum_eq_zero fun c _ => by rw [ite_eq_right fun h => hCl h.2, mul_zero]).symm

/-! ### One-point label sums of the attachment term -/

/-- The lattice one-point label sum `∑_v f(v - w) τ^V(y, v)`. -/
noncomputable def latL (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (V : Finset Site) (y w : Site) : ℂ :=
  ∑' v : Site, f (v - w) * ((twoPointOff L β V y v).toReal : ℂ)

/-- The window one-point label sum. -/
noncomputable def boxL (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D V : Finset Site) (y w : Site) :
    ℂ :=
  ∑ v ∈ D, f (v - w) * ((percolationMeasure L β
    {ω | Auxiliary818.window D ω ∈ {ω | v ∈ clusterOff V ω y}}).toReal : ℂ)

theorem tsum_twoPointOff_le (L : ℕ) (β : ℝ≥0) (V : Finset Site) (y : Site) :
    ∑' v, twoPointOff L β V y v ≤ susceptibility L β := by
  rw [← tsum_measure_mem_cluster L β y]
  exact tsum_le_tsum fun v => measure_mono fun ω (hω : v ∈ clusterOff V ω y) =>
    Auxiliary47.clusterOff_subset_cluster V ω y hω

section labels

variable {L : ℕ} {β₂ : ℝ≥0} {f : Site → ℂ}

theorem tsum_enorm_latL_le (L : ℕ) (β : ℝ≥0) (hf : ∀ d, ‖f d‖ ≤ 1)
    (V : Finset Site) (y w : Site) :
    ∑' v, ‖f (v - w) * ((twoPointOff L β V y v).toReal : ℂ)‖ₑ ≤ susceptibility L β := by
  refine le_trans (tsum_le_tsum fun v => ?_) (tsum_twoPointOff_le L β V y)
  refine (enorm_mul_ofReal_le (hf _) _).trans ?_
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

theorem norm_latL_le (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0} (hβ : β ≤ β₂)
    (hf : ∀ d, ‖f d‖ ≤ 1) (V : Finset Site) (y w : Site) :
    ‖latL L β f V y w‖ ≤ (susceptibility L β₂).toReal :=
  norm_le_toReal_of_enorm_le (susceptibility_lt_top hβ₂).ne (eNorm_tsum_le_tsum_eNorm.trans
    ((tsum_enorm_latL_le L β hf V y w).trans (susceptibility_mono L hβ)))

theorem norm_boxL_le (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) {β : ℝ≥0} (hβ : β ≤ β₂)
    (hf : ∀ d, ‖f d‖ ≤ 1) (D V : Finset Site) (y w : Site) :
    ‖boxL L β f D V y w‖ ≤ (susceptibility L β₂).toReal := by
  refine norm_le_toReal_of_enorm_le (susceptibility_lt_top hβ₂).ne ?_
  calc ‖boxL L β f D V y w‖ₑ ≤ ∑ v ∈ D, ‖f (v - w) * ((percolationMeasure L β
        {ω | Auxiliary818.window D ω ∈ {ω | v ∈ clusterOff V ω y}}).toReal : ℂ)‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑ v ∈ D, twoPointOff L β V y v := Finset.sum_le_sum fun v _ => by
        refine (enorm_mul_ofReal_le (hf _) _).trans ?_
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        refine ENNReal.ofReal_toReal_le.trans (measure_mono fun ω hω => ?_)
        exact clusterOff_window_subset D V ω y hω
    _ ≤ ∑' v, twoPointOff L β V y v := sum_le_tsum D
    _ ≤ susceptibility L β₂ := (tsum_twoPointOff_le L β V y).trans (susceptibility_mono L hβ)

theorem latL_sub {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hf : ∀ d, ‖f d‖ ≤ 1)
    (V V' : Finset Site) (y w : Site) :
    ∑' v, f (v - w) * (((twoPointOff L β V y v).toReal -
      (twoPointOff L β V' y v).toReal : ℝ) : ℂ) = latL L β f V y w - latL L β f V' y w := by
  have s1 := summable_of_tsum_enorm_ne_top (ne_top_of_le_ne_top (susceptibility_lt_top hβ).ne
    (tsum_enorm_latL_le L β hf V y w))
  have s2 := summable_of_tsum_enorm_ne_top (ne_top_of_le_ne_top (susceptibility_lt_top hβ).ne
    (tsum_enorm_latL_le L β hf V' y w))
  rw [latL, latL, ← s1.tsum_sub s2]
  exact tsum_congr fun v => by push_cast; ring

/-- **Window label sums converge**, uniformly on `[0, β₂]`. -/
theorem boxL_tendsto (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L) (hf : ∀ d, ‖f d‖ ≤ 1)
    (V : Finset Site) (y w : Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : Finset Site in atTop, ∀ β ≤ β₂, ‖boxL L β f D V y w - latL L β f V y w‖ ≤ ε := by
  classical
  obtain ⟨R, hR⟩ := uniform_exit hβ₂ 1 (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  filter_upwards [eventually_ge_atTop (supBall y R)] with D hD β hβ
  set μ := percolationMeasure L β
  set E := exitSet y R
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hβ) hβ₂
  set τB : Site → ℝ := fun v =>
    (μ {ω | Auxiliary818.window D ω ∈ {ω | v ∈ clusterOff V ω y}}).toReal
  set τ : Site → ℝ := fun v => (twoPointOff L β V y v).toReal
  have hpt (v : Site) : ENNReal.ofReal |(if v ∈ D then τB v else 0) - τ v| ≤
      μ ({ω | v ∈ cluster ω y} ∩ E) := by
    have hsub : {ω | v ∈ clusterOff V ω y} ⊆
        {ω | Auxiliary818.window D ω ∈ {ω | v ∈ clusterOff V ω y}} ∪
          ({ω | v ∈ cluster ω y} ∩ E) := by
      intro ω (hω : v ∈ clusterOff V ω y)
      by_cases he : ω ∈ E
      · exact Or.inr ⟨Auxiliary47.clusterOff_subset_cluster V ω y hω, he⟩
      · left
        have hs : cluster ω y ⊆ (D : Set Site) :=
          (cluster_subset_supBall he).trans (by exact_mod_cast hD)
        show v ∈ clusterOff V (Auxiliary818.window D ω) y
        rw [clusterOff_window_eq D V ω y hs]
        exact hω
    have hle : τB v ≤ τ v := toReal_measure_mono fun ω hω => clusterOff_window_subset D V ω y hω
    have hge : τ v ≤ τB v + (μ ({ω | v ∈ cluster ω y} ∩ E)).toReal := toReal_measure_le_add hsub
    refine ENNReal.ofReal_le_of_le_toReal ?_
    by_cases hv : v ∈ D
    · rw [ite_eq_left hv, abs_of_nonpos (by linarith)]
      linarith
    · rw [ite_eq_right hv, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
      refine toReal_measure_mono fun ω (hω : v ∈ clusterOff V ω y) => ?_
      refine ⟨Auxiliary47.clusterOff_subset_cluster V ω y hω, ?_⟩
      by_contra he
      apply hv
      have hs : cluster ω y ⊆ (D : Set Site) :=
        (cluster_subset_supBall he).trans (by exact_mod_cast hD)
      exact_mod_cast hs (Auxiliary47.clusterOff_subset_cluster V ω y hω)
  have hsum : ∑' v, μ ({ω | v ∈ cluster ω y} ∩ E) ≤ ENNReal.ofReal ε := by
    have h1 : ∑' v, μ ({ω | v ∈ cluster ω y} ∩ E) = ∑' v, (μ.restrict E) {ω | v ∈ cluster ω y} :=
      tsum_congr fun v => (Measure.restrict_apply (measurableSet_mem_cluster_root y v)).symm
    rw [h1, tsum_measure_mem _ (fun ω => cluster ω y) (measurableSet_mem_cluster_root y)]
    simpa only [pow_one] using hR R le_rfl β hβ y
  set a : Site → ℂ := fun v => if v ∈ D then f (v - w) * (τB v : ℂ) else 0
  set b : Site → ℂ := fun v => f (v - w) * (τ v : ℂ)
  have hb : Summable b := summable_of_tsum_enorm_ne_top (ne_top_of_le_ne_top
    (susceptibility_lt_top hβc).ne (tsum_enorm_latL_le L β hf V y w))
  have ha : Summable a := summable_of_ne_finset_zero (s := D) fun v hv => by simp [a, hv]
  have hbox : boxL L β f D V y w = ∑' v, a v := by
    rw [tsum_eq_sum (s := D) fun v hv => by simp [a, hv]]
    exact Finset.sum_congr rfl fun v hv => by simp [a, hv, τB, μ]
  have hdiff : boxL L β f D V y w - latL L β f V y w = ∑' v, (a v - b v) := by
    rw [hbox, latL, ← ha.tsum_sub hb]
  have hab (v : Site) : a v - b v = f (v - w) * (((if v ∈ D then τB v else 0) - τ v : ℝ) : ℂ) := by
    simp only [a, b]
    split_ifs <;> push_cast <;> ring
  refine norm_le_toReal_of_enorm_le ENNReal.ofReal_ne_top ?_ |>.trans
    (by rw [ENNReal.toReal_ofReal hε.le])
  rw [hdiff]
  refine eNorm_tsum_le_tsum_eNorm.trans ((tsum_le_tsum fun v => ?_).trans hsum)
  rw [hab]
  exact (enorm_mul_ofReal_le (hf _) _).trans (hpt v)

end labels

/-! ### The attachment integrands -/

open Classical in
/-- The free-box attachment integrand at a window configuration `η`. -/
noncomputable def xBoxI (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D U : Finset Site) (x y : Site)
    (η : Bond → Bool) : ℂ :=
  finLift (fun A =>
    ∑ C ∈ D.powerset.filter (fun C : Finset Site =>
        (C : Set Site) ∈ clustersOff U η ∧ (C : Set Site) ≠ (A : Set Site)),
      ((mergeRate L (A : Set Site) (C : Set Site)).toReal : ℂ) *
        ∑ w ∈ C, ∑ y' ∈ D, f (y' - w) *
          (((percolationMeasure L β {ω | Auxiliary818.window D ω ∈ {ω | y' ∈ clusterOff U ω y}}).toReal -
            (percolationMeasure L β
              {ω | Auxiliary818.window D ω ∈ {ω | y' ∈ clusterOff (U ∪ A) ω y}}).toReal : ℝ) : ℂ))
    (clusterOff U η x)

/-- The sites next to `A` off `U ∪ A`. -/
noncomputable def nbr (L : ℕ) (U A : Finset Site) : Finset Site :=
  A.biUnion (fun a => supBall a L) \ (U ∪ A)

theorem sum_attachWeight_le (L : ℕ) (A T : Finset Site) :
    ∑ c ∈ T, attachWeight L A c ≤ A.card := by
  unfold attachWeight
  rw [Finset.sum_comm]
  calc _ ≤ ∑ a ∈ A, (1 : ℝ) := Finset.sum_le_sum fun a _ => sum_interaction_le_one L T a
    _ = A.card := by simp

theorem norm_finLift_le {h : Finset Site → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hh : ∀ C, ‖h C‖ ≤ a * C.card) (K : Set Site) :
    ‖finLift h K‖ ≤ a * (K.encard : ℝ≥0∞).toReal := by
  by_cases hK : K.Finite
  · obtain ⟨F, rfl⟩ := hK.exists_finset_coe
    simpa [finLift_coe, Set.encard_coe_eq_coe_finsetCard] using hh F
  · rw [show finLift h K = 0 by simp [finLift, hK], norm_zero]
    exact mul_nonneg ha ENNReal.toReal_nonneg

theorem mem_clustersOff_self {U : Finset Site} {η : Bond → Bool} {x : Site} (hx : x ∉ U)
    {F : Finset Site} (hF : clusterOff U η x = (F : Set Site)) :
    (F : Set Site) ∈ clustersOff U η :=
  ⟨x, hx, by rw [← hF, clusterOff_of_notMem hx]⟩

open Classical in
theorem xBoxI_site (L : ℕ) (β : ℝ≥0) (f : Site → ℂ) (D U : Finset Site) {x : Site} (y : Site)
    (hx : x ∉ U) (η : Bond → Bool) {F : Finset Site} (hF : clusterOff U η x = (F : Set Site)) :
    xBoxI L β f D U x y η = ∑ c ∈ nbr L U F, (attachWeight L F c : ℂ) *
      finLift (fun C => if C ⊆ D then
        ∑ w ∈ C, (boxL L β f D U y w - boxL L β f D (U ∪ F) y w) else 0) (clusterOff U η c) := by
  rw [xBoxI, hF, finLift_coe, nbr]
  refine Eq.trans ?_ ((site_form L U F η (mem_clustersOff_self hx hF) (fun C => C ⊆ D)
    (fun C => ∑ w ∈ C, (boxL L β f D U y w - boxL L β f D (U ∪ F) y w))).trans
      (Finset.sum_congr rfl fun c _ => by congr 2; funext C; congr))
  rw [Finset.sum_filter, tsum_eq_sum (s := D.powerset) fun C hC => by
    rw [Finset.mem_powerset] at hC
    simp [hC]]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [Finset.mem_powerset] at hC
  simp only [hC, true_and, Finset.coe_inj, ne_eq]
  split_ifs
  · congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [boxL, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    push_cast
    ring
  · rfl

open Classical in
theorem lat_tsum_eq (L : ℕ) (U A : Finset Site) (η : Bond → Bool) (h : Finset Site → ℂ) :
    ∑' C : {C : Set Site // C ∈ clustersOff U η ∧ C ≠ ↑A},
      ((mergeRate L (A : Set Site) C).toReal : ℂ) * finLift h C =
    ∑' C : Finset Site, if True ∧ (C : Set Site) ∈ clustersOff U η ∧ C ≠ A then
      ((mergeRate L (A : Set Site) (C : Set Site)).toReal : ℂ) * h C else 0 := by
  let H := fun B : Set Site => ((mergeRate L (A : Set Site) B).toReal : ℂ) * finLift h B
  let S := {C : Set Site | C ∈ clustersOff U η ∧ C ≠ ↑A}
  refine (tsum_subtype S H).trans ?_
  have eq : S.indicator H = {B : Set Site | B.Finite}.indicator (S.indicator H) := by
    funext B
    by_cases h : B.Finite <;> simp [h, Set.indicator_apply, H, finLift]
  rw [eq, ← tsum_subtype]
  refine (Auxiliary45.finsetFiniteEquiv.tsum_eq (fun B => S.indicator H B.val)).symm.trans ?_
  refine tsum_congr fun B => ?_
  change S.indicator H (B : Set Site) = _
  simp [Set.indicator_apply, S, H, finLift_coe]

theorem xLatI_site {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f : Site → ℂ}
    (hf : ∀ d, ‖f d‖ ≤ 1) (U : Finset Site) (x y : {v : Site // v ∉ U}) (ω : Bond → Bool)
    {F : Finset Site} (hF : clusterOff U ω x = (F : Set Site)) :
    labelledRootAttachment L β U ω x y f = ∑ c ∈ nbr L U F, (attachWeight L F c : ℂ) *
      finLift (fun C => ∑ w ∈ C, (latL L β f U y w - latL L β f (U ∪ F) y w))
        (clusterOff U ω c) := by
  classical
  rw [labelledRootAttachment, hF, finLift_coe, lat_tsum_eq, nbr]
  refine Eq.trans ?_ ((site_form L U F ω (mem_clustersOff_self x.2 hF) (fun _ => True)
    (fun C => ∑ w ∈ C, (latL L β f U y w - latL L β f (U ∪ F) y w))).trans
      (Finset.sum_congr rfl fun c _ => by congr 2; funext C; simp))
  refine tsum_congr fun C => ?_
  simp only [true_and]
  split_ifs
  · congr 1
    exact Finset.sum_congr rfl fun w _ => latL_sub hβ hf U (U ∪ F) y w
  · rfl

theorem norm_xLatI_le {L : ℕ} {β₂ β : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (hβ : β ≤ β₂) {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (U : Finset Site)
    (x y : {v : Site // v ∉ U}) (ω : Bond → Bool) {F : Finset Site}
    (hF : clusterOff U ω x = (F : Set Site)) :
    ‖labelledRootAttachment L β U ω x y f‖ ≤ 2 * (susceptibility L β₂).toReal *
      ∑ c ∈ nbr L U F, attachWeight L F c * ((clusterOff U ω c).encard : ℝ≥0∞).toReal := by
  have hβc : (β : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hβ) hβ₂
  rw [xLatI_site hβc hf U x y ω hF, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (attachWeight_nonneg L F c),
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left (norm_finLift_le (by positivity) (fun C => ?_) _)
    (attachWeight_nonneg L F c)
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ w ∈ C, 2 * (susceptibility L β₂).toReal := Finset.sum_le_sum fun w _ => by
        have h1 := norm_latL_le (f := f) hβ₂ hβ hf U (y : Site) w
        have h2 := norm_latL_le (f := f) hβ₂ hβ hf (U ∪ F) (y : Site) w
        exact (norm_sub_le _ _).trans (by linarith)
    _ = 2 * (susceptibility L β₂).toReal * C.card := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem norm_xBoxI_le {L : ℕ} {β₂ β : ℝ≥0} (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (hβ : β ≤ β₂) {f : Site → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) (D U : Finset Site) {x : Site}
    (y : Site) (hx : x ∉ U) (ω : Bond → Bool) (hfin : ∀ z, (cluster ω z).Finite)
    {F : Finset Site} (hF : clusterOff U ω x = (F : Set Site)) :
    ‖xBoxI L β f D U x y (Auxiliary818.window D ω)‖ ≤ 2 * (susceptibility L β₂).toReal *
      (F.card ^ 2 + ∑ c ∈ nbr L U F, attachWeight L F c *
        ((clusterOff U ω c).encard : ℝ≥0∞).toReal) := by
  classical
  set χ := (susceptibility L β₂).toReal
  have hχ : 0 ≤ χ := ENNReal.toReal_nonneg
  have hsubB : clusterOff U (Auxiliary818.window D ω) x ⊆ (F : Set Site) :=
    hF ▸ clusterOff_window_subset D U ω x
  obtain ⟨FB, hFB⟩ := (F.finite_toSet.subset hsubB).exists_finset_coe
  have hFBF : FB ⊆ F := by rw [← Finset.coe_subset, hFB]; exact hsubB
  have hFmem : (F : Set Site) ∈ clustersOff U ω := mem_clustersOff_self hx hF
  have hencard (c : Site) : ((clusterOff U (Auxiliary818.window D ω) c).encard : ℝ≥0∞).toReal ≤
      ((clusterOff U ω c).encard : ℝ≥0∞).toReal := by
    have hfin' : (clusterOff U ω c).Finite :=
      (hfin c).subset (Auxiliary47.clusterOff_subset_cluster U ω c)
    exact ENNReal.toReal_mono (by simpa using hfin'.encard_lt_top.ne)
      (by exact_mod_cast Set.encard_le_encard (clusterOff_window_subset D U ω c))
  have h1 : ‖xBoxI L β f D U x y (Auxiliary818.window D ω)‖ ≤ ∑ c ∈ nbr L U FB,
      attachWeight L FB c * (2 * χ * ((clusterOff U ω c).encard : ℝ≥0∞).toReal) := by
    rw [xBoxI_site L β f D U y hx _ hFB.symm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (attachWeight_nonneg L FB c)]
    refine mul_le_mul_of_nonneg_left (le_trans (norm_finLift_le (by positivity) (fun C => ?_) _)
      (mul_le_mul_of_nonneg_left (hencard c) (by positivity))) (attachWeight_nonneg L FB c)
    split_ifs
    · refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ w ∈ C, 2 * χ := Finset.sum_le_sum fun w _ => by
            have h1 := norm_boxL_le (f := f) hβ₂ hβ hf D U y w
            have h2 := norm_boxL_le (f := f) hβ₂ hβ hf D (U ∪ FB) y w
            exact (norm_sub_le _ _).trans (by linarith)
        _ = 2 * χ * C.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    · simp only [norm_zero]
      positivity
  refine h1.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not (nbr L U FB) (· ∈ F), mul_add]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ c ∈ (nbr L U FB).filter (· ∈ F), attachWeight L FB c * (2 * χ * F.card) :=
          Finset.sum_le_sum fun c hc => by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (attachWeight_nonneg L FB c)
            rw [(Auxiliary93.mem_shape_event (Finset.mem_filter.mp hc).2).mp hFmem,
              Set.encard_coe_eq_coe_finsetCard]
            simp
      _ = 2 * χ * F.card * ∑ c ∈ (nbr L U FB).filter (· ∈ F), attachWeight L FB c := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      _ ≤ 2 * χ * F.card * F.card := mul_le_mul_of_nonneg_left
          ((sum_attachWeight_le L FB _).trans (by exact_mod_cast Finset.card_le_card hFBF))
          (by positivity)
      _ = _ := by ring
  · rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun c _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun c => 2 * χ * (attachWeight L F c * ((clusterOff U ω c).encard : ℝ≥0∞).toReal))
      (fun c hc => ?_) (fun c _ _ => by
        have := attachWeight_nonneg L F c
        positivity))
    · have hJ : attachWeight L FB c ≤ attachWeight L F c :=
        Finset.sum_le_sum_of_subset_of_nonneg hFBF fun a _ _ => Bridge.interaction_nonneg L _
      have := attachWeight_nonneg L FB c
      calc attachWeight L FB c * (2 * χ * ((clusterOff U ω c).encard : ℝ≥0∞).toReal)
          ≤ attachWeight L F c * (2 * χ * ((clusterOff U ω c).encard : ℝ≥0∞).toReal) :=
            mul_le_mul_of_nonneg_right hJ (by positivity)
        _ = _ := by ring
    · obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
      obtain ⟨hcA, hcU⟩ := Finset.mem_sdiff.mp hc1
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · exact Finset.biUnion_subset_biUnion_of_subset_left _ hFBF hcA
      · simp only [Finset.mem_union, not_or] at hcU ⊢
        exact ⟨hcU.1, hc2⟩

end Auxiliary2343
end Z6
