module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.LastVisitPairDeletionBound
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.ExteriorDeficitByRootExposure
import Z6.Proofs.ExteriorDeficitByRootExposureAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.ClockExteriorDisplacementCapAndTail
import Z6.Proofs.ClockExteriorVolumeTailByBiasedMoment
import Z6.Proofs.ClockExteriorVolumeIncreasingCapSplit
public import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.LabelledClockAttachmentDomainAndInternalSigns
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.TwoPoint
import Z6.Foundations.ClusterConditioning

/-! # Finite rank deficit bounds -/

@[expose] public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6

namespace Auxiliary568
noncomputable section
abbrev S := Fin 6 → ℤ
abbrev F := Finset S
abbrev P (n : ℕ) := Fin n → F
abbrev E := EuclideanSpace ℝ (Fin 6)
abbrev Ω := Bond → Bool
variable {L n : ℕ} {β : ℝ≥0} [NeZero n]

def event (A : P n) : Set Ω :=
  {ω | (fun i => (A i : Set S)) ∈ cycleTuples n ω (cluster ω 0)}

theorem event_meas (A : P n) : MeasurableSet (event A) := by
  have hcl (B : Set S) : MeasurableSet {ω : Ω | B ∈ clusters ω} := by
    rw [show {ω : Ω | B ∈ clusters ω} = ⋃ y, {ω | cluster ω y = B} by ext; simp [clusters]]
    exact MeasurableSet.iUnion fun y => measurableSet_cluster_eq y B
  rw [show event A = (⋂ i, {ω : Ω | (A i : Set S) ∈ clusters ω}) ∩
       ({_ω : Ω | Function.Injective (fun i => (A i : Set S))} ∩
        {ω | cluster ω 0 = (A 0 : Set S)}) by ext; simp [event, cycleTuples, eq_comm]]
  exact (MeasurableSet.iInter fun i => hcl _).inter
    ((MeasurableSet.const _).inter (measurableSet_cluster_eq 0 _))

def d (L : ℕ) (A : P n) := pathWeight L A / (A 0).card
def ρ (L : ℕ) (β : ℝ≥0) (A : P n) := percolationMeasure L β (event A) * d L A
def mass (L : ℕ) (β : ℝ≥0) (f : P n → ℝ≥0∞) := ∑' A, ρ L β A * f A

theorem mass_eq (L : ℕ) (β : ℝ≥0) (f : P n → ℝ≥0∞) :
    rootBracket L β (fun ω K => ∑' A : {A : P n //
      (fun i => (A i : Set S)) ∈ cycleTuples n ω K}, pathWeight L A.val * f A.val) =
      mass L β f := by
  unfold rootBracket mass
  have me (A : P n) : Measurable ((event A).indicator (fun _ => d L A * f A)) :=
    measurable_const.indicator (event_meas A)
  rw [show (∑' A, ρ L β A * f A) = ∫⁻ ω,
      ∑' A, (event A).indicator (fun _ => d L A * f A) ω ∂percolationMeasure L β by
    rw [lintegral_tsum fun i => (me i).aemeasurable]
    exact tsum_congr fun i => by rw [lintegral_indicator_const (event_meas i), ρ, mul_assoc, mul_comm]]
  refine lintegral_congr fun ω => ?_
  change (∑' A : ↑{A : P n | ω ∈ event A}, pathWeight L A.val * f A.val) / _ = _
  rw [tsum_subtype (s := {A : P n | ω ∈ event A}) (fun A => pathWeight L A * f A),
      div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  by_cases h : ω ∈ event A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show A ∈ {A : P n | ω ∈ event A} from h)]
    rw [← h.2.2, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, d, div_eq_mul_inv]
    ac_rfl
  · simp [Set.indicator, h]

theorem positive_eq (L : ℕ) (β : ℝ≥0) (f : P n → ℝ≥0∞) :
    rootBracket L β (fun ω => finLift fun K => ∑' A : {A : P n //
      (fun i => (A i : Set S)) ∈ cycleTuples n ω K}, pathWeight L A.val * f A.val) =
      mass L β f := by
  rw [← mass_eq]
  unfold rootBracket
  refine lintegral_congr fun ω => ?_
  by_cases h : (cluster ω 0).Finite
  · obtain ⟨K, hK⟩ := h.exists_finset_coe
    beta_reduce
    rw [← hK, finLift_coe]
  · simp [finLift, h, Set.Infinite.encard_eq h]

theorem disintegrate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : P n → V) (hf : mass L β (fun A => ‖f A‖ₑ) < ⊤) :
    (∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal⁻¹ • F16.pathSum L n f ω (cluster ω 0)
      ∂percolationMeasure L β) = ∑' A, (ρ L β A).toReal • f A := by
  let g := fun A : P n => (event A).indicator (fun _ => (d L A).toReal • f A)
  have hme (A : P n) : AEStronglyMeasurable (g A) (percolationMeasure L β) :=
    aestronglyMeasurable_const.indicator (event_meas A)
  have hfin : (∑' A, ∫⁻ ω, ‖g A ω‖ₑ ∂percolationMeasure L β) < ⊤ := by
    refine lt_of_le_of_lt (tsum_le_tsum fun A => ?_) hf
    simp only [g, eNorm_indicator_eq_indicator_eNorm, lintegral_indicator_const (event_meas A)]
    simp only [
      ρ, mul_assoc, ← ofReal_norm, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact (mul_le_mul_left ENNReal.ofReal_toReal_le _).trans_eq (by ac_rfl)
  refine Eq.trans ?_ ((integral_tsum hme hfin.ne).trans (tsum_congr fun A => ?_))
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : (cluster ω 0).Finite
    · obtain ⟨K, hK⟩ := h.exists_finset_coe
      simp only [F16.pathSum, ← hK, finLift_coe, ← tsum_const_smul'']
      let R := {A : P n | (fun i => (A i : Set S)) ∈ cycleTuples n ω K}
      change (∑' A : ↑R, ((K : Set S).encard : ℝ≥0∞).toReal⁻¹ • (pathWeight L A.val).toReal • f A.val) = _
      rw [tsum_subtype R (fun A => ((K : Set S).encard : ℝ≥0∞).toReal⁻¹ •
        (pathWeight L A).toReal • f A)]
      refine tsum_congr fun A => ?_
      have he : ω ∈ event A ↔ A ∈ R := by simp only [event, ← hK, R, Set.mem_ofPred_eq]
      by_cases ha : A ∈ R
      · have e := Finset.coe_injective ha.2.2
        simp only [g, Set.indicator_of_mem ha, Set.indicator_of_mem (he.mpr ha), d,
          ENNReal.toReal_div, e, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
          div_eq_inv_mul, mul_smul]
      · simp [g, Set.indicator, ha, he]
    · simp [F16.pathSum, finLift, h, g, show ∀ A : P n, ω ∉ event A from
        fun A ha => h (ha.2.2 ▸ (A 0).finite_toSet)]
  · rw [show g A = _ from rfl, integral_indicator_const _ (event_meas A), ρ,
      ENNReal.toReal_mul, mul_smul]
    rfl

def aw (L : ℕ) (A : P n) (x y : S) :=
  attachWeight L (A 0) x * attachWeight L (A (Fin.rev 0)) y
theorem aw0 (L : ℕ) (A : P n) (x y : S) : 0 ≤ aw L A x y :=
  mul_nonneg (attachWeight_nonneg _ _ _) (attachWeight_nonneg _ _ _)
def D (L : ℕ) (β : ℝ≥0) (A : P n) (q : ℕ+) :=
  pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 1 q
theorem D0 (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : P n) (q : ℕ+) : 0 ≤ D L β A q :=
  tsum_nonneg fun x => tsum_nonneg fun y => mul_nonneg (aw0 L A x y)
    (Auxiliary47.offDeficit_nonneg hb _ 1 q le_rfl q.pos _ _)
theorem D_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : P n) (q : ℕ+) :
    ENNReal.ofReal (D L β A q) = ∑' x, ∑' y, ENNReal.ofReal (aw L A x y) *
      ENNReal.ofReal (offDeficit L β (pathUnion A) 1 q x y) := by
  have h := Summable.mul_of_nonneg (Auxiliary533.summable_aw L (A 0))
    (Auxiliary533.summable_aw L (A (Fin.rev 0))) (attachWeight_nonneg _ _) (attachWeight_nonneg _ _)
  simp_rw [← ENNReal.ofReal_mul (aw0 L A _ _)]
  have h0 (x y : S) := mul_nonneg (aw0 L A x y)
    (Auxiliary47.offDeficit_nonneg hb (pathUnion A) 1 q le_rfl q.pos x y)
  exact Auxiliary533.ofReal_double_tsum _ h0 (Summable.of_nonneg_of_le (fun _ => h0 _ _)
    (fun _ => mul_le_mul_of_nonneg_left (Auxiliary271.offDeficit_le hb _ 1 q le_rfl q.pos _ _)
      (aw0 L A _ _)) (h.mul_right _))

def atom (L : ℕ) (β : ℝ≥0) (A : P n) (x y z w : S) :=
  ENNReal.ofReal (aw L A x y) * ENNReal.ofReal (vertexDeficit L β (pathUnion A) x z y w)
def sp (L : ℕ) (β : ℝ≥0) (f : E → ℝ≥0∞) (A : P n) :=
  ∑' x, ∑' y, ∑' z, ∑' w, atom L β A x y z w * f (latticeEuclid (w - z))
def law (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] : Measure E :=
  Measure.sum fun A : P n => Measure.sum fun x => Measure.sum fun y =>
    Measure.sum fun z => Measure.sum fun w =>
      (ρ L β A * atom L β A x y z w) • Measure.dirac (latticeEuclid (w - z))

theorem law_int (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂law L β n = mass L β (sp L β f : P n → _) := by
  simp only [law, mass, sp, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, ← ENNReal.tsum_mul_left, mul_assoc]

theorem sp_one (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : P n) :
    sp L β (fun _ => 1) A = ENNReal.ofReal (D L β A 1) := by
  rw [D_eq hb]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  obtain ⟨hs, he⟩ := Auxiliary47.offDeficit_one_eq_tsum_vertex hb (pathUnion A) x y
  simp only [atom, mul_one, ENNReal.tsum_mul_left]
  rw [PNat.val_ofNat, he, hs.tsum_prod]
  exact congrArg (ENNReal.ofReal (aw L A x y) * ·)
    (Auxiliary533.ofReal_double_tsum (fun z w => vertexDeficit L β (pathUnion A) x z y w)
      (fun z w => Auxiliary47.vertexDeficit_nonneg L β (pathUnion A) x z y w) hs).symm

def H (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] := mass L β (fun A : P n => ENNReal.ofReal (D L β A 1))

theorem law_univ (hb : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) [NeZero n] :
    law L β n univ = H L β n := by
  simpa only [lintegral_one, H, funext (sp_one (n := n) hb)] using law_int L β n (fun _ => 1)

theorem fourier (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : H L β n < ⊤) : phasedPathDeficit L β n = charFun (law L β n) := by
  let : IsFiniteMeasure (law L β n) := ⟨by rwa [law_univ hb]⟩
  funext k
  let f (A : P n) := phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) k
  have h (A : P n) : ‖f A‖ₑ ≤ ENNReal.ofReal (D L β A 1) := by
    rw [← sp_one hb]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun x =>
      eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun y => ?_))
    rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (attachWeight_nonneg _ _ _) (attachWeight_nonneg _ _ _))]
    simp only [atom, mul_one, ENNReal.tsum_mul_left]
    refine mul_le_mul_right (eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun z =>
      eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun w => ?_))) _
    rw [eNorm_mul, F16.latticePhase, mul_comm Complex.I, ← ofReal_norm,
      Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one, one_mul, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg (Auxiliary47.vertexDeficit_nonneg _ _ _ _ _ _ _)]
  have hh := disintegrate f (lt_of_le_of_lt (tsum_le_tsum fun A => mul_le_mul_right (h A) _) hf)
  simp only [Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul] at hh
  refine hh.trans ?_
  have hi : Integrable (fun x : E => Complex.exp ((inner ℝ x k : ℝ) * Complex.I)) (law L β n) :=
    (integrable_const (1 : ℝ)).mono (by fun_prop) (by simp)
  unfold law at hi
  rw [charFun, law, integral_sum_measure hi]
  refine tsum_congr fun A => ?_
  have ha := hi.mono_measure (Measure.le_sum _ A)
  rw [integral_sum_measure ha]
  unfold f phasedPathEndDeficit
  simp only [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  have hx := ha.mono_measure (Measure.le_sum _ x)
  rw [integral_sum_measure hx]
  refine tsum_congr fun y => ?_
  have hy := hx.mono_measure (Measure.le_sum _ y)
  rw [integral_sum_measure hy]
  refine tsum_congr fun z => ?_
  have hz := hy.mono_measure (Measure.le_sum _ z)
  rw [integral_sum_measure hz]
  refine tsum_congr fun w => ?_
  simp only [integral_smul_measure, integral_dirac, Complex.real_smul, atom, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (aw0 L A x y), ENNReal.toReal_ofReal (Auxiliary47.vertexDeficit_nonneg _ _ _ _ _ _ _),
    Complex.ofReal_mul, F16.latticePhase, real_inner_comm k]
  simp only [aw, Complex.ofReal_mul]
  rw [mul_comm Complex.I]
  ac_rfl

theorem lap {μ : Measure E} [IsFiniteMeasure μ] {C : ℝ} (hc : 0 ≤ C)
    (h : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ) ≤ ENNReal.ofReal C) :
    |(Laplacian.laplacian (charFun μ) 0).re| ≤ 6 * C := by
  have hi : Integrable (fun x : E => ‖x‖ ^ 2) μ :=
    ⟨by fun_prop, by simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)] using h.trans_lt ENNReal.ofReal_lt_top⟩
  have hm : MemLp id (↑(2 : ℕ)) μ := by
    norm_num
    exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hi
  let v := EuclideanSpace.basisFun (Fin 6) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ v]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [show 6 * C = ∑ _ : Fin 6, C by simp]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [iteratedFDeriv_charFun hm, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  apply (norm_integral_le_lintegral_norm _).trans
  apply ENNReal.toReal_le_of_le_ofReal hc
  refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one, ← sq]
  have h' := norm_inner_le_norm (𝕜 := ℝ) x (v i)
  rw [v.norm_eq_one, mul_one] at h'
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h' _

theorem real_path_le (f : P n → ℝ) (hp : ∀ A, 0 ≤ f A) {R : ℝ} (hR : 0 ≤ R)
    (h : mass L β (fun A => ENNReal.ofReal (f A)) ≤ ENNReal.ofReal R) :
    |rootBracketReal L β (F16.pathSum L n f)| ≤ R := by
  have hh := disintegrate (L := L) (β := β) f (by
    simpa only [← ofReal_norm, Real.norm_of_nonneg (hp _)] using h.trans_lt ENNReal.ofReal_lt_top)
  simp only [smul_eq_mul, ← div_eq_inv_mul] at hh
  rw [rootBracketReal, hh, ← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff hR, ofReal_norm]
  refine eNorm_tsum_le_tsum_eNorm.trans ((tsum_le_tsum fun A => ?_).trans h)
  rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    Real.norm_of_nonneg (hp A)]
  exact mul_le_mul_left ENNReal.ofReal_toReal_le _

abbrev Test := F → S → S → ℝ≥0∞
def cov (f : Test) := ∀ (A : F) (b c z : S),
  f (A.image (· + z)) (b + z) (c + z) = f A b c
def row (f : Test) (A : P n) := ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), f (pathUnion A) b c
def rInt (L : ℕ) (β : ℝ≥0) (m : ℕ) (f : Test) :=
  ∫⁻ ω, finLift (fun A => ∑ c ∈ A,
    ENNReal.ofReal (((pivotalDist ω 0 c : ℝ) / clockScale L β) ^ m) * f A 0 c)
      (cluster ω 0) ∂percolationMeasure L β
def Coll (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] := ∀ f : Test, cov f →
  mass L β (row f : P n → _) ≤ ENNReal.ofReal ((flowG L β * chiReal L β) ^ (n-1)) *
    rInt L β (n-1) f

theorem collapse (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ha : 0 < switchingFactor L β) (hk : 0 < clockScale L β)
    (hcol : ∀ f : Test, cov f → mass L β (row f : P n → _) =
      ENNReal.ofReal (switchingFactor L β ^ (n - 1)) * rootBracket L β (fun ω K =>
        finLift (fun A => ∑ b ∈ A, ∑ c ∈ A, ((pivotalDist ω b c).choose (n-1) : ℝ≥0∞) *
          f A b c) K)) : Coll L β n := by
  intro f hc
  rw [hcol f hc]
  let m := n-1
  let g := fun (ω : Ω) (A : F) (b c : S) => ((pivotalDist ω b c).choose m : ℝ≥0∞) * f A b c
  have hm (A : F) (b c : S) : Measurable fun ω => g ω A b c :=
    ((measurable_from_top (f := fun p : ℕ => (p.choose m : ℝ≥0∞))).comp
      (Auxiliary107.pivotalDist_measurable b c)).mul_const _
  have hs (ω : Ω) (A : F) (b c z : S) :
      g (shiftConfig z ω) (A.image (· + z)) (b + z) (c + z) = g ω A b c := by
    simp only [g, Auxiliary533.pivotal_shift, hc A b c z]
  unfold rootBracket rInt
  rw [Auxiliary533.transport L β hm hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  obtain ⟨A, hA⟩ := (Set.encard_ne_top_iff.mp (by exact_mod_cast hω)).exists_finset_coe
  rw [← hA, finLift_coe, finLift_coe, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hscale : switchingFactor L β * clockScale L β = flowG L β * chiReal L β := by
    unfold clockScale; field_simp
  have hchoose : (((pivotalDist ω 0 c).choose m : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal ((pivotalDist ω 0 c : ℝ) ^ m) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ← Nat.cast_pow]
    exact_mod_cast Nat.choose_le_pow (pivotalDist ω 0 c) m
  unfold g
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ((mul_le_mul_right hchoose _).trans_eq ?_) _
  rw [← hscale, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow, div_pow]
  dsimp [m]
  field_simp

def W (ξ : ℝ) (j : ℕ) (x : E) := (1 + ‖x‖ / ξ) ^ (2 * j)
def sw (ξ : ℝ) (j : ℕ) : Test := fun _ b c => ENNReal.ofReal (W ξ j (latticeEuclid (c - b)))
def piv (L : ℕ) (β : ℝ≥0) (m j : ℕ) (ω : Ω) :=
  ∑' c : cluster ω (0 : S), ((pivotalDist ω 0 c : ℝ) / clockScale L β) ^ m *
    W (corrLength L β) j (latticeEuclid c)
theorem rInt_piv (hb : (β : ℝ≥0∞) < criticalIntensity L) (hk : 0 < clockScale L β)
    (m j : ℕ) (hi : Integrable (piv L β m j) (percolationMeasure L β)) :
    rInt L β m (sw (corrLength L β) j) =
      ENNReal.ofReal (∫ ω, piv L β m j ω ∂percolationMeasure L β) := by
  have hx := corrLength_nonneg L β
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => tsum_nonneg fun i => by
    unfold W; positivity)]
  apply lintegral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
  obtain ⟨A, hA⟩ := (Set.encard_ne_top_iff.mp (by exact_mod_cast hω)).exists_finset_coe
  unfold piv
  let g := fun c => ((pivotalDist ω 0 c : ℝ) / clockScale L β) ^ m * W (corrLength L β) j (latticeEuclid c)
  rw [← hA, finLift_coe, show (∑' c : (A : Set S), g c) = ∑ c ∈ A, g c from Finset.tsum_subtype A g,
    ENNReal.ofReal_sum_of_nonneg (by intros; unfold g W; positivity)]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold g
  rw [sw, sub_zero, ENNReal.ofReal_mul (by positivity)]

theorem range_bound {c : ℝ} (_hc : 0 < c) (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (h12 : (1/2 : ℝ) ≤ β)
    (hs : entryS0 L ≤ flowTime L β) (hl : flowLambda L β ≤ c⁻¹ * entryJ L)
    (hj : c⁻¹ * entryJ L ≤ continuumC4 / 216) :
    ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β := by
  obtain ⟨hχ, -, hξ, he⟩ := Auxiliary269.stopped_facts hL hb h12
  have hm : Monotone fun ω : Ω => ((cluster ω 0).encard : ℝ≥0∞) :=
    fun _ _ h => ENat.toENNReal_le.mpr (Set.encard_le_encard (cluster_mono h 0))
  have h2 : susceptibility L β * susceptibility L β ≤ volumeSecondMoment L β := by
    simpa only [susceptibility, volumeSecondMoment, sq] using
      Auxiliary701.harris_lintegral_pair L β hm hm measurable_encard_cluster measurable_encard_cluster
  have hv := ENNReal.toReal_mono (volumeSecondMoment_lt_top hb).ne h2
  rw [ENNReal.toReal_mul, ← chiReal_coe, volumeSecondMoment_toReal_eq hb] at hv
  have hz := le_of_mul_le_mul_left hv hχ
  have hr : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hrχ : (rangeCount L : ℝ) ≤ chiReal L β := by
    apply (Real.log_le_log_iff hr hχ).mp
    refine le_trans ?_ hs
    rw [entryS0_eq]; nlinarith [sq_nonneg (Real.log (rangeCount L))]
  have hrL : (L : ℝ) ^ 6 ≤ rangeCount L := by
    rw [rangeCount_cast]
    have : 0 ≤ (L : ℝ) := by positivity
    ring_nf; linarith [show 0 ≤ (L : ℝ) ^ 5 by positivity, show 0 ≤ (L : ℝ) ^ 3 by positivity,
      show 0 ≤ (L : ℝ) ^ 6 by positivity, sq_nonneg (L : ℝ), show 0 ≤ (L : ℝ) ^ 4 by positivity]
  have hC : 0 < continuumC4 := by unfold continuumC4; positivity
  have ha := (mul_le_mul_iff_right₀ hC).mp (show continuumC4 *
      (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6)) ≤ continuumC4 * (1/216) by
        rw [← he]; simpa [div_eq_mul_inv] using hl.trans hj)
  have hx : 216 * (L : ℝ) ^ 6 ≤ corrLength L β ^ 6 := by
    apply le_of_mul_le_mul_left _ hχ
    have hs' := (div_le_iff₀ (by positivity : 0 < chiReal L β * corrLength L β ^ 6)).mp ha
    nlinarith [pow_le_pow_left₀ hχ.le hz 2, mul_le_mul_of_nonneg_left (hrL.trans hrχ) hχ.le]
  intro z hz'
  have hbz : ∀ i, |z i| ≤ (L : ℤ) := by
    unfold interaction at hz'; split at hz' <;> first | exact ‹_ ∧ _›.2 | linarith
  have hk : ‖latticeEuclid z‖ ^ 2 ≤ 6 * (L : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, show 6 * (L : ℝ) ^ 2 = ∑ _ : Fin 6, (L : ℝ) ^ 2 by simp]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    simp only [latticeEuclid, WithLp.ofLp_toLp, Real.norm_eq_abs]
    exact_mod_cast hbz i
  apply le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hξ.le
  exact le_trans (by convert (pow_le_pow_left₀ (sq_nonneg _) hk 3) using 1 <;> ring) hx

def J (L : ℕ) (b x : S) := ENNReal.ofReal (interaction L (x-b))
theorem expand (L : ℕ) (A : P n) (f : S → S → ℝ≥0∞) :
    (∑' x, ∑' y, ENNReal.ofReal (aw L A x y) * f x y) =
    ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ∑' x, ∑' y, J L b x * J L c y * f x y := by
  simp only [aw, ENNReal.ofReal_mul (attachWeight_nonneg _ _ _)]
  simp only [attachWeight,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _),
    J, Finset.sum_mul, Finset.mul_sum, Auxiliary533.tsum_finsum_comm]
  exact Finset.sum_comm

theorem basic (hL : 1 ≤ L) (A : P n) :
    (∑' x, ∑' y, ENNReal.ofReal (aw L A x y)) = ((A 0).card : ℝ≥0∞) * (A (Fin.rev 0)).card := by
  simpa only [mul_one, J, ENNReal.tsum_mul_left, Auxiliary702.hrow hL, Finset.sum_const,
    nsmul_eq_mul] using expand L A (fun _ _ => 1)

theorem rowD (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : P n) :
    ENNReal.ofReal (D L β A 1) = row (Auxiliary533.psiE L β) A := by
  rw [D_eq hb, expand]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  let U := pathUnion A
  let f (x y : S) := J L b x * J L c y * ENNReal.ofReal (offDeficit L β U 1 1 x y)
  have hr (x : S) : ∑' y : {y : S // y ∉ U}, f x y = ∑' y, f x y := by
    apply tsum_subtype_eq_of_support_subset (s := {y : S | y ∉ U})
    intro y h hy
    exact h (by simp [f, Auxiliary533.offDeficit_zero_of_mem L β (Or.inr hy)])
  have hf : ∑' x : {x : S // x ∉ U}, ∑' y, f x y = ∑' x, ∑' y, f x y := by
    apply tsum_subtype_eq_of_support_subset (s := {x : S | x ∉ U}) (f := fun x => ∑' y, f x y)
    intro x h hx
    exact h (by simp [f, Auxiliary533.offDeficit_zero_of_mem L β (Or.inl hx)])
  change (∑' x, ∑' y, f x y) = _
  rw [← hf]
  refine tsum_congr fun x => (hr x).symm.trans (tsum_congr fun y => ?_)
  simp only [f, J, ENNReal.ofReal_mul (mul_nonneg (Bridge.interaction_nonneg L _)
    (Bridge.interaction_nonneg L _)), ENNReal.ofReal_mul (Bridge.interaction_nonneg L _)]

  rfl

private theorem weight_chain {L : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    (hr : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ ξ)
    (p : ℕ) (b c x y u v : S)
    (hx : 0 < interaction L (x - b)) (hy : 0 < interaction L (y - c)) :
    let a := fun z => ENNReal.ofReal (W ξ p (latticeEuclid z))
    a (v - u) ≤ (a (u - x) * a (v - y)) * (ENNReal.ofReal (4 ^ (2*p)) * a (c - b)) := by
  intro a
  have hadd (r s : S) : a (r + s) ≤ a r * a s := by
    unfold a
    rw [← ENNReal.ofReal_mul (show 0 ≤ W ξ p (latticeEuclid r) by unfold W; positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold W
    rw [← mul_pow, show latticeEuclid (r + s) = latticeEuclid r + latticeEuclid s by
      ext i; simp [latticeEuclid]]
    apply pow_le_pow_left₀ (by positivity)
    have h := div_le_div_of_nonneg_right (norm_add_le (latticeEuclid r) (latticeEuclid s)) hξ.le
    rw [add_div] at h
    nlinarith [show 0 ≤ ‖latticeEuclid r‖ / ξ * (‖latticeEuclid s‖ / ξ) by positivity]
  have hneg (z : S) : a (-z) = a z := by
    simp only [a, W, show latticeEuclid (-z) = -latticeEuclid z by ext i; simp [latticeEuclid],
      norm_neg]
  have hstep (z : S) (hz : 0 < interaction L z) : a z ≤ ENNReal.ofReal (2 ^ (2*p)) := by
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (by positivity)
    linarith [(div_le_one hξ).2 (hr z hz)]
  have hv : a (v - c) ≤ a (v - y) * ENNReal.ofReal (2 ^ (2*p)) := by
    rw [show v - c = v - y + (y - c) by abel]
    exact (hadd _ _).trans (mul_le_mul_right (hstep _ hy) _)
  have hu : a (b - u) ≤ a (u - x) * ENNReal.ofReal (2 ^ (2*p)) := by
    rw [← neg_sub u b, hneg, show u - b = u - x + (x - b) by abel]
    exact (hadd _ _).trans (mul_le_mul_right (hstep _ hx) _)
  rw [show v - u = (v - c) + (b - u) + (c - b) by abel]
  refine (hadd _ _).trans ((mul_le_mul_left ((hadd _ _).trans (mul_le_mul' hv hu)) _).trans_eq ?_)
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, ENNReal.ofReal_mul (by positivity)]
  ac_rfl

private theorem deficit_le (L : ℕ) (β : ℝ≥0) (F : Finset S) (x y u v : S) :
    ENNReal.ofReal (vertexDeficit L β F x u y v) ≤ twoPoint L β (u - x) * twoPoint L β (v - y) := by
  refine le_trans ?_ (mul_le_mul' (Auxiliary227.twoPointOff_le_twoPoint L β F x u)
    (Auxiliary227.twoPointOff_le_twoPoint L β F y v))
  exact ENNReal.ofReal_le_of_le_toReal (sub_le_self _ ENNReal.toReal_nonneg)

private theorem exterior_sum_le (L : ℕ) (β : ℝ≥0) (F : Finset S) (x y : S)
    (a : S → ℝ≥0∞) (B : ℝ≥0∞)
    (hw : ∀ u v, a (v - u) ≤ (a (u - x) * a (v - y)) * B) :
    (∑' q : S × S, ENNReal.ofReal (vertexDeficit L β F x q.1 y q.2) * a (q.2 - q.1)) ≤
      (∑' z, a z * twoPoint L β z) ^ 2 * B := by
  let g (z : S) := a z * twoPoint L β z
  have hsum (r : S) : ∑' u, g (u - r) = ∑' z, g z := (Equiv.subRight r).tsum_eq g
  calc
    _ ≤ ∑' q : S × S, g (q.1 - x) * g (q.2 - y) * B := by
      refine tsum_le_tsum fun q => (mul_le_mul' (deficit_le L β F x y q.1 q.2)
        (hw q.1 q.2)).trans_eq ?_
      unfold g
      ac_rfl
    _ = _ := by
      rw [ENNReal.tsum_mul_right, tsum_prod']
      simp_rw [ENNReal.tsum_mul_left, hsum, ENNReal.tsum_mul_right, hsum, pow_two]
      rfl

theorem sw0 (hb : (β : ℝ≥0∞) < criticalIntensity L) (ξ : ℝ) (j : ℕ) :
    (∑' z, ENNReal.ofReal (W ξ j (latticeEuclid z)) * twoPoint L β z) =
    rInt L β 0 (sw ξ j) := by
  let f := fun z => ENNReal.ofReal (W ξ j (latticeEuclid z))
  have he : (∫⁻ ω, ∑' z : cluster ω 0, f z ∂percolationMeasure L β) =
      ∑' z, f z * twoPoint L β z := by
    simp_rw [tsum_subtype, Set.indicator_apply]
    rw [lintegral_tsum]
    · exact tsum_congr fun z => lintegral_indicator_const
        (Bridge.measurable_cluster (0 : S) (measurableSet_mem z)) (f z)
    · exact fun z => (Measurable.ite (Bridge.measurable_cluster 0 (measurableSet_mem z))
        measurable_const measurable_const).aemeasurable
  refine he.symm.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
  obtain ⟨A, hA⟩ := (Set.encard_ne_top_iff.mp (by exact_mod_cast hω)).exists_finset_coe
  rw [← hA, finLift_coe]
  simp only [sw, pow_zero, ENNReal.ofReal_one, one_mul, sub_zero]
  exact Finset.tsum_subtype A f

theorem sp_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (hr : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β)
    (j : ℕ) (A : P n) :
    sp L β (fun x => ENNReal.ofReal (W (corrLength L β) j x)) A ≤
      (rInt L β 0 (sw (corrLength L β) j)) ^ 2 * ENNReal.ofReal (4 ^ (2*j)) *
        row (sw (corrLength L β) j) A := by
  let a := fun z => ENNReal.ofReal (W (corrLength L β) j (latticeEuclid z))
  unfold sp
  simp only [atom, mul_assoc, ENNReal.tsum_mul_left]
  rw [expand, row, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  let Q := (rInt L β 0 (sw (corrLength L β) j)) ^ 2 * ENNReal.ofReal (4 ^ (2*j)) * a (c-b)
  have he : ∑' x, ∑' y, J L b x * J L c y * Q = Q := by
    simp only [J, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, Auxiliary702.hrow hL, mul_one, one_mul]
  refine le_trans (tsum_le_tsum fun x => tsum_le_tsum fun y => ?_) he.le
  by_cases hx : 0 < interaction L (x-b)
  · by_cases hy : 0 < interaction L (y-c)
    · apply mul_le_mul_right
      have h := exterior_sum_le L β (pathUnion A) x y a _ (weight_chain hξ hr j b c x y · · hx hy)
      rw [tsum_prod', sw0 hb, ← mul_assoc] at h
      exact h
    · simp [J, ENNReal.ofReal_eq_zero.mpr (not_lt.mp hy)]
  · simp [J, ENNReal.ofReal_eq_zero.mpr (not_lt.mp hx)]

theorem mass_mul {f g : P n → ℝ≥0∞} {c : ℝ≥0∞} (L : ℕ) (β : ℝ≥0)
    (h : ∀ A, f A ≤ c * g A) : mass L β f ≤ c * mass L β g := by
  rw [mass, mass, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun A => (mul_le_mul_right (h A) _).trans_eq (mul_left_comm _ _ _)

theorem split_sq {a b H : ℝ} (hH : 0 < H) (h : b ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    a^2 - b^2 ≤ 2*H*(a-b) + (H^p)⁻¹*(a^(p+2)-b^(p+2)) := by
  have hx := pow_le_pow_left₀ hb h (p+2)
  rcases le_total a H with ha | ha
  · nlinarith [mul_nonneg (show 0 ≤ (H^p)⁻¹ by positivity) (sub_nonneg.mpr hx)]
  have ht : a^2-b^2 ≤ (H^p)⁻¹*(a^(p+2)-b^(p+2)) := by
    rw [le_inv_mul_iff₀ (by positivity), pow_add, pow_add]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH.le ha p)
      (sub_nonneg.mpr (pow_le_pow_left₀ hb h 2))
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h p) (sq_nonneg b)]
  exact ht.trans (le_add_of_nonneg_left (by have := sub_nonneg.mpr h; positivity))

theorem cap_def (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : F) (x y : S)
    {H : ℝ} (hH : 0 < H) (p : ℕ) :
    offDeficit L β U 1 2 x y ≤ 2*H*offDeficit L β U 1 1 x y +
      (H^p)⁻¹*offDeficit L β U 1 (p+2) x y := by
  let μ := percolationMeasure L β
  let V (B : F) (ω : Ω) := ((clusterOff B ω y).encard : ℝ≥0∞)
  have me (B : F) (k : ℕ) : Measurable fun ω => V B ω ^ k :=
    (Auxiliary701.measurable_volume B y).pow_const _
  have hr (B : F) (k : ℕ) :
      Integrable (fun ω => (V B ω).toReal ^ k) μ ∧
      (offMoment L β B k y).toReal = ∫ ω, (V B ω).toReal ^ k ∂μ := by
    have hn := (Auxiliary47.offMoment_lt_top hb B k y).ne
    simpa only [ENNReal.toReal_pow, offMoment, V, μ] using And.intro
      (integrable_toReal_of_lintegral_ne_top (me B k).aemeasurable hn)
      (integral_toReal (me B k).aemeasurable (ae_lt_top (me B k) hn)).symm
  let q : ℕ+ := ⟨p+2, by omega⟩
  have hd (C : F) : momentDeletionIncrement L β U C 2 y ≤
      2*H*momentDeletionIncrement L β U C 1 y + (H^p)⁻¹*momentDeletionIncrement L β U C q y := by
    let g := fun k ω => (V U ω).toReal ^ (k : ℕ) - (V (U ∪ C) ω).toReal ^ k
    have hg (k) : Integrable (g k) μ := (hr U k).1.sub (hr (U ∪ C) k).1
    have he (k : ℕ+) : momentDeletionIncrement L β U C k y = ∫ ω, g k ω ∂μ := by
      rw [momentDeletionIncrement, (hr _ _).2, (hr _ _).2, ← integral_sub (hr _ _).1 (hr _ _).1]
    rw [he, he, he, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hg _).const_mul _) ((hg _).const_mul _)]
    refine integral_mono_ae (hg _) (((hg _).const_mul _).add ((hg _).const_mul _)) ?_
    have hn : (∫⁻ ω, V U ω ∂μ) ≠ ⊤ := by simpa [offMoment, V, μ] using (Auxiliary47.offMoment_lt_top hb U 1 y).ne
    filter_upwards [ae_lt_top (Auxiliary701.measurable_volume U y) hn] with ω hω
    have h := ENNReal.toReal_mono hω.ne
      (ENat.toENNReal_le.mpr (Set.encard_le_encard (Auxiliary558.clusterOff_union_subset U C ω y)))
    simpa [g, V, q] using split_sq hH h ENNReal.toReal_nonneg p
  let g (k : ℕ+) (ω : Ω) := finLift (fun C => (C.card : ℝ) *
    momentDeletionIncrement L β U C k y) (clusterOff U ω x)
  have he (k : ℕ+) : Integrable (g k) μ ∧ offDeficit L β U 1 k x y = ∫ ω, g k ω ∂μ :=
    let a := exterior_deficit_by_root_exposure_of_inputs cluster_conditioning_indep L β hb U x y k 0
    ⟨a.2.1, a.2.2.2.2.1⟩
  erw [(he 2).2, (he 1).2, (he q).2, ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((he _).1.const_mul _) ((he _).1.const_mul _)]
  refine integral_mono (he _).1 (((he _).1.const_mul _).add ((he _).1.const_mul _)) fun ω => ?_
  by_cases h : (clusterOff U ω x).Finite
  · obtain ⟨C, hc⟩ := h.exists_finset_coe
    simp only [g, ← hc, finLift_coe]
    exact (mul_le_mul_of_nonneg_left (hd C) (Nat.cast_nonneg C.card)).trans_eq (by ring)
  · simp [g, finLift, h]

def Z (ζ : ℝ) (k : ℕ) : Test := fun A _ _ => ENNReal.ofReal ((A.card : ℝ) / ζ) ^ k
theorem vol (hb : (β : ℝ≥0∞) < criticalIntensity L) (hk : 0 < clockScale L β)
    (hζ : 0 < zetaReal L β) (k m : ℕ) :
    rInt L β m (Z (zetaReal L β) k) ≤ rInt L β (2*m) (sw (corrLength L β) 1) +
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (2*k)) *
        susceptibility L β := by
  let g (ω : Ω) := ((cluster ω 0).encard : ℝ≥0∞) *
    ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) ^ (2*k)
  have mg : Measurable g := measurable_encard_cluster.mul
    (((measurable_encard_cluster.ennreal_toReal.div_const _).ennreal_ofReal).pow_const _)
  rw [volumeBiased, ENNReal.div_mul_cancel (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    (susceptibility_lt_top hb).ne, rInt, rInt, ← lintegral_add_right _ mg]
  apply lintegral_mono_ae
  filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
  obtain ⟨A, hA⟩ := (Set.encard_ne_top_iff.mp (by exact_mod_cast hω)).exists_finset_coe
  unfold g
  rw [← hA, finLift_coe, finLift_coe, Auxiliary703.normalizedVolume_coe, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  let a := (pivotalDist ω 0 c : ℝ) / clockScale L β
  let b := (A.card : ℝ) / zetaReal L β
  have ha : 0 ≤ a := by unfold a; positivity
  have hb' : 0 ≤ b := by unfold b; positivity
  have hw : 1 ≤ sw (corrLength L β) 1 A 0 c := by
    rw [sw, ENNReal.one_le_ofReal]
    exact one_le_pow₀ (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (corrLength_nonneg _ _)))
  refine le_trans ?_ (add_le_add_left (le_mul_of_one_le_right' hw) _)
  change ENNReal.ofReal (a^m) * ENNReal.ofReal b ^ k ≤ ENNReal.ofReal (a^(2*m)) + ENNReal.ofReal b ^ (2*k)
  rw [← ENNReal.ofReal_pow hb', ← ENNReal.ofReal_pow hb', ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul, two_mul, pow_add, pow_add]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a^m-b^k)])

theorem D_le (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : P n) (q : ℕ+) :
    D L β A q ≤ (chiReal L β * (volumeMoment L β q).toReal) *
      ((A 0).card * ((A (Fin.rev 0)).card : ℝ)) := by
  have h0 := ENNReal.toReal_nonneg (a := volumeMoment L β q)
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), D_eq hb, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ← basic hL A, mul_comm, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun y => mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  rw [chiReal_coe, ← volumeMoment_one]
  exact Auxiliary271.offDeficit_le hb _ 1 q le_rfl q.pos _ _

def Kmark (L : ℕ) (β : ℝ≥0) (p : ℕ) (A : P n) :=
  D L β A ⟨p+2, by omega⟩ / zetaReal L β ^ p
def Amark (L : ℕ) (β : ℝ≥0) (p : ℕ) (i : Fin n) (A : P n) :=
  (A i).card * normalizedVolume L β (A i) ^ p * D L β A 1

theorem high (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hζ : 0 < zetaReal L β)
    (p : ℕ) (A : P n) (i : Fin n) {C : ℝ} (hc : 1 ≤ C)
    (hv : (volumeMoment L β (p+2)).toReal ≤ C * (chiReal L β * zetaReal L β ^ (p+1))) :
    ENNReal.ofReal (Kmark L β p A) ≤ ENNReal.ofReal (C * chiReal L β ^ 2 * zetaReal L β) *
      row (Z (zetaReal L β) 0) A ∧
    ENNReal.ofReal (Amark L β p i A) ≤ ENNReal.ofReal (C * chiReal L β ^ 2 * zetaReal L β) *
      row (Z (zetaReal L β) (p+1)) A := by
  let r := ((A 0).card * ((A (Fin.rev 0)).card : ℝ))
  let b := ((pathUnion A).card : ℝ) / zetaReal L β
  have hr : 0 ≤ r := by unfold r; positivity
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hc0 := one_pos.trans_le hc
  have he (k) : row (Z (zetaReal L β) k) A = ENNReal.ofReal (r * b ^ k) := by
    simp only [row, Z, Finset.sum_const, nsmul_eq_mul, r, b, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_pow (by positivity : 0 ≤ ((pathUnion A).card : ℝ) / zetaReal L β),
      ENNReal.ofReal_natCast, mul_assoc]
  simp only [he, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * chiReal L β ^ 2 * zetaReal L β)]
  constructor <;> apply ENNReal.ofReal_le_ofReal
  · rw [Kmark, div_le_iff₀ (by positivity)]
    refine (D_le hL hb A _).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hχ.le) hr).trans_eq ?_)
    unfold r
    ring
  · have hd := D_le hL hb A 1
    rw [PNat.val_ofNat, volumeMoment_one, ← chiReal_coe] at hd
    have hi : ((A i).card : ℝ) ≤ (pathUnion A).card := by
      exact_mod_cast Finset.card_le_card (Finset.subset_biUnion_of_mem A (Finset.mem_univ i))
    rw [Amark, Auxiliary703.normalizedVolume_coe]
    refine le_trans (b := C * ((pathUnion A).card * b ^ p * (chiReal L β * chiReal L β * r))) ?_ ?_
    · refine le_trans ?_ (le_mul_of_one_le_left (by unfold b; positivity) hc)
      unfold b
      gcongr
      · exact D0 hb A 1
    · rw [pow_succ b]; unfold b; field_simp; exact le_rfl

theorem D_cap (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : P n) {R : ℝ} (hr : 0 < R) (p : ℕ) :
    ENNReal.ofReal (D L β A 2) ≤ ENNReal.ofReal (2*R)*ENNReal.ofReal (D L β A 1) +
      ENNReal.ofReal ((R^p)⁻¹)*ENNReal.ofReal (D L β A ⟨p+2, by omega⟩) := by
  let q : ℕ+ := ⟨p+2, by omega⟩
  change _ ≤ _ + _ * ENNReal.ofReal (D L β A q)
  simp only [D_eq hb, PNat.val_ofNat, ← ENNReal.tsum_mul_left]
  rw [← tsum_add]
  refine tsum_le_tsum fun x => ?_
  rw [← tsum_add]
  refine tsum_le_tsum fun y => ?_
  rw [mul_left_comm, mul_left_comm (ENNReal.ofReal ((R^p)⁻¹)), ← mul_add]
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal (cap_def hb _ x y hr p)).trans ENNReal.ofReal_add_le

theorem A_cap (hb : (β : ℝ≥0∞) < criticalIntensity L) (hζ : 0 < zetaReal L β)
    (A : P n) (i : Fin n) {R : ℝ} (hr : 0 < R) (p : ℕ) :
    ENNReal.ofReal ((A i).card * D L β A 1) ≤
      ENNReal.ofReal (2*(R*zetaReal L β))*ENNReal.ofReal (D L β A 1) +
      ENNReal.ofReal ((R^p)⁻¹)*ENNReal.ofReal (Amark L β p i A) := by
  have hd := D0 hb A 1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Amark, Auxiliary703.normalizedVolume_coe, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total ((A i).card : ℝ) (R*zetaReal L β) with h | h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by linarith) hd) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [le_inv_mul_iff₀ (by positivity), ← mul_assoc, mul_comm (R^p)]
  gcongr
  exact (le_div_iff₀ hζ).2 h

theorem mass_cap {f g : P n → ℝ} {R a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hr : 0 ≤ R)
    (h : H L β n ≤ ENNReal.ofReal a)
    (hg : mass L β (fun A => ENNReal.ofReal (g A)) ≤ ENNReal.ofReal b)
    (hf : ∀ A, ENNReal.ofReal (f A) ≤ ENNReal.ofReal c * ENNReal.ofReal (D L β A 1) +
      ENNReal.ofReal R * ENNReal.ofReal (g A)) :
    mass L β (fun A => ENNReal.ofReal (f A)) ≤ ENNReal.ofReal (c*a + R*b) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hc,
    ENNReal.ofReal_mul hr]
  refine le_trans ?_ (add_le_add (mul_le_mul_right h _) (mul_le_mul_right hg _))
  simp only [mass, H, ← ENNReal.tsum_mul_left, ← tsum_add]
  exact tsum_le_tsum fun A => (mul_le_mul_right (hf A) _).trans_eq (by rw [mul_add]; ring)

theorem K_cap (hb : (β : ℝ≥0∞) < criticalIntensity L) (hζ : 0 < zetaReal L β)
    (A : P n) {R : ℝ} (hr : 0 < R) (p : ℕ) :
    ENNReal.ofReal (D L β A 2) ≤
      ENNReal.ofReal (2*(R*zetaReal L β))*ENNReal.ofReal (D L β A 1) +
      ENNReal.ofReal ((R^p)⁻¹)*ENNReal.ofReal (Kmark L β p A) := by
  refine (D_cap hb A (mul_pos hr hζ) p).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  unfold Kmark
  rw [mul_pow, mul_inv, div_eq_mul_inv, mul_assoc ((R^p)⁻¹), mul_comm (zetaReal L β ^ p)⁻¹]

theorem lap_cap {a b R : ℝ} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (ha : 0 ≤ a) (hb' : 0 ≤ b) (hr : 1 ≤ R) (p : ℕ)
    (h : H L β n ≤ ENNReal.ofReal a)
    (hs : mass L β (sp L β (fun x => ENNReal.ofReal (W (corrLength L β) (p+1) x)) : P n → _) ≤
      ENNReal.ofReal b) :
    |(Laplacian.laplacian (phasedPathDeficit L β n) 0).re| ≤
      6 * (corrLength L β ^ 2 * (R*a + (R^p)⁻¹*b)) := by
  have hr' := one_pos.trans_le hr
  have hf := h.trans_lt ENNReal.ofReal_lt_top
  let : IsFiniteMeasure (law L β n) := ⟨by rw [law_univ hb]; exact hf⟩
  rw [fourier hb hf]
  apply lap (by positivity)
  rw [← law_int] at hs
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hr'.le, ENNReal.ofReal_mul (by positivity)]
  rw [← law_univ hb] at h
  refine le_trans ?_ (mul_le_mul_right
    (add_le_add (mul_le_mul_right h _) (mul_le_mul_right hs _)) _)
  rw [← setLIntegral_const, Measure.restrict_univ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left measurable_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  have hw : 0 ≤ W (corrLength L β) (p+1) x := by unfold W; positivity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hr'.le (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_le_iff₀' (by positivity), ← div_pow]
  exact (Auxiliary703.real_ptw _ _ p (by positivity) hr).trans (add_le_add_left (min_le_right _ _) _)

theorem sp_eq (L : ℕ) (β : ℝ≥0) (j : ℕ) (A : P n) :
    (∑' x, ∑' y, ∑' z, ∑' w, ENNReal.ofReal
      (aw L A x y * W (corrLength L β) j (latticeEuclid (w-z)) *
        vertexDeficit L β (pathUnion A) x z y w)) =
    sp L β (fun x => ENNReal.ofReal (W (corrLength L β) j x)) A := by
  have hξ := corrLength_nonneg L β
  refine tsum_congr fun x => tsum_congr fun y => tsum_congr fun z => tsum_congr fun w => ?_
  have hw : 0 ≤ W (corrLength L β) j (latticeEuclid (w-z)) := by unfold W; positivity
  rw [ENNReal.ofReal_mul (mul_nonneg (aw0 L A x y) hw), ENNReal.ofReal_mul (aw0 L A x y), atom]
  exact mul_right_comm _ _ _

end
end Auxiliary568
end Z6
end
