module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.ExteriorDeficitByRootExposureAux
import Z6.Proofs.ExteriorDeficitByRootExposure
import Z6.Proofs.LabelledClockAttachmentDomainAndInternalSigns
import Z6.Proofs.PeelingActualContactPathsAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Positive terms of the phased path generator -/

public section

open Classical MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary580
abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
open Auxiliary558
noncomputable section

abbrev Shape := Finset Site
abbrev Space := EuclideanSpace ℝ (Fin 6)
abbrev Out (U : Shape) := {u : Site // u ∉ U}
abbrev T (n : ℕ) := Fin n → Shape

variable {L n : ℕ} {β : ℝ≥0} {U : Shape}

private theorem mass_fin (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ) :
    Auxiliary151.mass L β m (fun _ => 1) ≠ ⊤ := by
  have hg := Auxiliary243.flowG_pos hL hb
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  induction m with
  | zero =>
    rw [Auxiliary151.mass_zero hb (fun _ => 1), volumeBiased]
    simp only [mul_one]
    exact ENNReal.div_ne_top (susceptibility_lt_top hb).ne (by
      intro h; rw [chiReal_coe, h, ENNReal.toReal_zero] at hx; exact lt_irrefl _ hx)
  | succ m ih =>
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.ofReal_ne_top (r := (flowG L β)⁻¹)) ih) ?_
    rw [← Auxiliary151.mass_const_mul hb]
    refine (Auxiliary151.peel_right hL hb hg hx m (fun _ => 1)).trans (Auxiliary151.mass_mono fun p => ?_)
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Auxiliary45.finLift_attachRate_one_bounds hL hb hg _).2) _

theorem pw (L m : ℕ) (A : T (m+1)) :
    pathWeight L A = ∏ i : Fin m, mergeRate L (A i.castSucc) (A i.succ) := by
  unfold pathWeight
  rw [Fin.rev_zero]
  symm
  refine Finset.prod_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
  · exact fun i _ => Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩
  · exact fun _ _ _ _ h => Fin.castSucc_injective _ h
  · intro i hi
    exact ⟨i.castPred (Finset.mem_erase.mp hi).1, Finset.mem_univ _, by simp⟩
  · intro i _
    rw [show finRotate (m+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]

theorem ecast {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ₑ = ENNReal.ofReal x := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]

theorem ecast_le (x : ℝ≥0∞) : ‖(x.toReal : ℂ)‖ₑ ≤ x :=
  (ecast ENNReal.toReal_nonneg).trans_le ENNReal.ofReal_toReal_le

variable [NeZero n]

def valid (A : T n) : Set Config :=
  {ω | (fun i => (A i : Set Site)) ∈ cycleTuples n ω (cluster ω 0)}

theorem valid_meas (A : T n) : MeasurableSet (valid A) := by
  have h (j : Fin n) : MeasurableSet {ω | (A j : Set Site) ∈ clusters ω} := by
    simp only [clusters, mem_range, ofPred_exists]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _
  unfold valid cycleTuples
  simp only [mem_ofPred_eq]
  simp only [ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter h).inter ((MeasurableSet.const _).inter
    (by simpa only [eq_comm] using measurableSet_cluster_eq 0 (A 0)))

def coef (L : ℕ) (A : T n) (ω : Config) : ℂ :=
  (valid A).indicator (fun _ => ((pathWeight L A).toReal : ℂ) / (A 0).card) ω

theorem coef_meas (L : ℕ) (A : T n) : Measurable (coef L A) :=
  measurable_const.indicator (valid_meas A)

@[expose] def br (L : ℕ) (β : ℝ≥0) (f : T n → ℂ) :=
  rootBracketComplex L β (F16.pathSum L n f)

theorem br_eq (L : ℕ) (β : ℝ≥0) (f : T n → ℂ) :
    br L β f = ∫ ω, ∑' A, coef L A ω * f A ∂percolationMeasure L β := by
  apply integral_congr_ae
  filter_upwards with ω
  let S := {A : T n | ω ∈ valid A}
  have he : ∑' A, coef L A ω * f A = ∑' A : S, coef L A.val ω * f A.val :=
    (tsum_subtype_eq_of_support_subset (s := S) (f := fun A => coef L A ω * f A)
      (fun A ha => by by_contra h; exact ha (by simp [coef, show ω ∉ valid A from h]))).symm
  rw [he]
  by_cases h : (cluster ω 0).Finite
  · obtain ⟨K,hK⟩ := h.exists_finset_coe
    unfold F16.pathSum
    rw [← hK, finLift_coe, tsum_div_const.symm]
    have hs : S = {A : T n | (fun i => (A i : Set Site)) ∈ cycleTuples n ω K} := by
      simp only [S, valid, hK, mem_ofPred_eq]
    rw [hs]
    refine tsum_congr fun A => ?_
    have ha : ω ∈ valid A.val := by exact (show (fun i => (A.val i : Set Site)) ∈ cycleTuples n ω (cluster ω 0) by rw [← hK]; exact A.property)
    have h0 : A.val 0 = K := Finset.coe_inj.mp (ha.2.2.trans hK.symm)
    rw [coef, indicator_of_mem ha, h0, Complex.real_smul, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast, Complex.ofReal_natCast, div_mul_eq_mul_div]
  · rw [F16.pathSum, finLift, dite_eq_right h, zero_div]
    symm
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    intro A
    have ha : ω ∈ valid A.val := A.property
    exact (h (ha.2.2 ▸ (A.val 0).finite_toSet)).elim

private theorem path_fin (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {f : T n → ℂ} {M : ℝ≥0∞} (hm : M ≠ ⊤)
    (hf : ∀ A, ‖f A‖ₑ ≤ (A 0).card * ((A (Fin.rev 0)).card : ℝ≥0∞) * M) :
    ∑' A, ∫⁻ ω, ‖coef L A ω * f A‖ₑ ∂percolationMeasure L β ≠ ⊤ := by
  rw [← lintegral_tsum (f := fun A ω => ‖coef L A ω * f A‖ₑ) fun A => ((coef_meas L A).mul measurable_const).eNorm.aemeasurable]
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    have hg := Auxiliary243.flowG_pos hL hb
    have hx : 0 < chiReal L β := chiReal_pos (by simpa using hb)
    have ht := ENNReal.mul_ne_top (mass_fin hL hb m)
      (ENNReal.ofReal_ne_top (r := cycleUnitT L β m))
    unfold Auxiliary151.mass rootBracket at ht
    rw [ENNReal.div_mul_cancel (by unfold cycleUnitT; positivity) ENNReal.ofReal_ne_top] at ht
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ht hm) ?_
    rw [← lintegral_mul_const' _ _ hm]
    apply lintegral_mono
    intro ω
    let S := {A : T (m+1) | ω ∈ valid A}
    let e : S → cycleTuples (m+1) ω (cluster ω 0) := fun A =>
      ⟨fun i => A.val i, A.property⟩
    have hi : Function.Injective e := fun _ _ h => Subtype.ext (funext fun i =>
      Finset.coe_injective (congrFun (congrArg Subtype.val h) i))
    dsimp only
    rw [← tsum_subtype_eq_of_support_subset (s := S) (f := fun A => ‖coef L A ω * f A‖ₑ)
      (fun A ha => by by_contra h; exact ha (by simp [coef, show ω ∉ valid A from h]))]

    let g (p : cycleTuples (m+1) ω (cluster ω 0)) :=
      ((cluster ω 0).encard : ℝ≥0∞) * ((p.val (Fin.last m)).encard : ℝ≥0∞) *
        (∏ i : Fin m, mergeRate L (p.val i.castSucc) (p.val i.succ)) * 1
    rw [div_eq_mul_inv]
    refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left
      (tsum_comp_le_tsum_of_injective hi g) _) _)
    rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun A => ?_
    have ha : ω ∈ valid A.val := A.property
    have he : cluster ω 0 = (A.val 0 : Set Site) := ha.2.2.symm
    rw [coef, indicator_of_mem ha, div_eq_mul_inv, eNorm_mul, eNorm_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← ENNReal.toReal_natCast,
      ← ENNReal.toReal_inv]
    refine (mul_le_mul' (mul_le_mul' (ecast_le _) (ecast_le _)) (hf _)).trans_eq ?_
    simp only [g, e, he, pw, Fin.rev_zero, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    ring

@[expose] def small (f : T n → ℂ) :=
  ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ A, ‖f A‖ₑ ≤ (A 0).card * ((A (Fin.rev 0)).card : ℝ≥0∞) * M

theorem br_series (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {f : T n → ℂ} (hf : small f) :
    HasSum (fun A => (∫ ω, coef L A ω ∂percolationMeasure L β) * f A) (br L β f) := by
  obtain ⟨M, hm, hf⟩ := hf
  have h := path_fin hL hb hm hf
  rw [br_eq, integral_tsum (f := fun A ω => coef L A ω * f A) (fun A => ((coef_meas L A).mul measurable_const).aestronglyMeasurable) h]
  simp_rw [← integral_mul_const]
  exact (Summable.of_eNorm (ne_top_of_le_ne_top h
    (tsum_le_tsum fun _ => eNorm_integral_le_lintegral_eNorm _))).hasSum

theorem br_split (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {x y d r : T n → ℂ} (hx : small x) (hy : small y) (hd : small d)
    (c : ℂ) (hr : ∀ A, r A = x A + y A - c * d A) :
    br L β r = br L β x + br L β y - c * br L β d := by
  have hs : small r := by
    obtain ⟨X,hX,hx⟩ := hx
    obtain ⟨Y,hY,hy⟩ := hy
    obtain ⟨D,hD,hd⟩ := hd
    refine ⟨X + Y + ‖c‖ₑ * D, by finiteness, fun A => ?_⟩
    rw [hr]
    refine eNorm_sub_le.trans ?_
    rw [eNorm_mul]
    refine (add_le_add ((eNorm_add_le _ _).trans (add_le_add (hx A) (hy A)))
      (mul_le_mul_right (hd A) _)).trans_eq ?_
    ring
  apply (br_series hL hb hs).unique
  have h := ((br_series hL hb hx).add (br_series hL hb hy)).sub
    ((br_series hL hb hd).mul_left c)
  simpa only [hr, mul_sub, mul_add, mul_left_comm c] using h

theorem br_neg (L : ℕ) (β : ℝ≥0) (f : T n → ℂ) :
    br L β (fun A => -f A) = -br L β f := by
  simp only [br_eq, mul_neg, tsum_neg, integral_neg]

theorem att_sum (hL : 1 ≤ L) (A U : Shape) :
    ∑' u : Out U, ENNReal.ofReal (attachWeight L A u) ≤ A.card := by
  refine (tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun x => x ∉ U))
    (fun x => ENNReal.ofReal (attachWeight L A x))).trans_eq ?_
  have hrow (a : Site) : ∑' x : Site, ENNReal.ofReal (interaction L (x - a)) = 1 := by
    refine ((Equiv.subRight a).tsum_eq (fun x => ENNReal.ofReal (interaction L x))).trans ?_
    rw [
      ← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
        (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
      PercLib.Analysis.tsum_boxStep (by decide) hL, ENNReal.ofReal_one]
  simp only [attachWeight,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _),
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), hrow,
    Finset.sum_const, nsmul_eq_mul, mul_one]

@[expose] def pair (L : ℕ) (A B : Shape) {U : Shape} (f : Out U → Out U → ℂ) :=
  ∑' u : Out U, ∑' v : Out U, ((attachWeight L A u * attachWeight L B v : ℝ) : ℂ) * f u v

def cand (L : ℕ) (A U : Shape) := (Auxiliary47.attachCandidates L A).subtype (fun u => u ∉ U)

private theorem az {A : Shape} {u : Out U} (h : u ∉ cand L A U) : attachWeight L A u = 0 :=
  Auxiliary47.attachWeight_zero_of_notMem L A u fun hu => h (Finset.mem_subtype.mpr hu)

theorem pair_fin (L : ℕ) (A B : Shape) (f : Out U → Out U → ℂ) :
    pair L A B f = ∑ u ∈ cand L A U, ∑ v ∈ cand L B U,
      ((attachWeight L A u * attachWeight L B v : ℝ) : ℂ) * f u v := by
  rw [pair, tsum_eq_sum (s := cand L A U)]
  · exact Finset.sum_congr rfl fun u _ => tsum_eq_sum fun v hv => by simp [az hv]
  · intro u hu
    simp [az hu]

theorem pair_labels (L : ℕ) (A B : Shape) (f : Out U → Out U → ℂ) :
    (∑ b ∈ A, ∑ c ∈ B, ∑' u : Out U, ∑' v : Out U, (interaction L (u.val - b) : ℂ) *
      (interaction L (v.val - c) : ℂ) * f u v) = pair L A B f := by
  have hz {C : Shape} {a : Site} (ha : a ∈ C) {u : Out U} (hu : u ∉ cand L C U) :
      interaction L (u.val - a) = 0 :=
    le_antisymm ((Finset.single_le_sum (f := fun a => interaction L (u.val - a))
      (fun _ _ => Bridge.interaction_nonneg L _) ha).trans_eq (az hu))
      (Bridge.interaction_nonneg L _)
  rw [pair_fin]
  simp only [attachWeight, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := cand L B U) (t := A)]
  rw [Finset.sum_comm (s := cand L A U) (t := A)]
  simp_rw [Finset.sum_comm (s := cand L B U) (t := B),
    Finset.sum_comm (s := cand L A U) (t := B)]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => ?_
  rw [tsum_eq_sum (s := cand L A U)]
  · exact Finset.sum_congr rfl fun u _ => tsum_eq_sum fun v hv => by simp [hz hc hv]
  · intro u hu
    simp [hz hb hu]

theorem pair_bound (hL : 1 ≤ L) (A B : Shape)
    {f : Out U → Out U → ℂ} {M : ℝ≥0∞} (hf : ∀ u v, ‖f u v‖ₑ ≤ M) :
    ‖pair L A B f‖ₑ ≤ (A.card : ℝ≥0∞) * B.card * M := by
  refine eNorm_tsum_le_tsum_eNorm.trans (le_trans ?_
    (mul_le_mul_left (mul_le_mul' (att_sum hL A U) (att_sum hL B U)) M))
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun u => eNorm_tsum_le_tsum_eNorm.trans ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun v => ?_
  rw [Complex.ofReal_mul, eNorm_mul, eNorm_mul, ecast (attachWeight_nonneg ..),
    ecast (attachWeight_nonneg ..)]
  exact mul_le_mul_right (hf u v) _

open Auxiliary2966 in
private theorem refl_contact (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (A : Shape) :
    contactOperator L β (fourierMark θ) ((fun z : Site => -z) '' A) =
      conj (contactOperator L β (fourierMark θ) A) := by
  rw [← coe_negate_finset, contactOperator, finLift_coe, finLift_coe,
    Finset.card_map, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj,
    ← (negateCfg_preserving L β).integral_comp']
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  let e : clustersOff A ω → clustersOff (A.map negSite.toEmbedding) (negateCfg ω) :=
    fun B => ⟨(fun z : Site => -z) '' B.val, by
      obtain ⟨x,hx,h⟩ := B.property
      exact ⟨-x, fun h => hx ((Finset.mem_map' negSite.toEmbedding).mp h), by
        rw [h, negate_closeAt, negate_cluster]⟩⟩
  have hi : Function.Bijective e := by
    constructor
    · exact fun _ _ h => Subtype.ext (Set.image_injective.mpr neg_injective (congrArg Subtype.val h))
    · rintro ⟨B,x,hx,rfl⟩
      refine ⟨⟨cluster (closeAt A ω) (-x), -x, ?_, rfl⟩, Subtype.ext ?_⟩
      · simpa [negSite] using hx
      · simp only [e, negate_closeAt, ← negate_cluster, neg_neg]
  rw [Complex.conj_tsum, ← (Equiv.ofBijective e hi).tsum_eq]
  refine tsum_congr fun B => ?_
  simp only [Equiv.ofBijective_apply, e, coe_negate_finset, negate_mass,
    negate_mergeRate, negate_fourierMark, map_mul, Complex.conj_ofReal]

abbrev θ (k : Space) : UnitAddTorus (Fin 6) :=
  fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem ray_even (hb : (β : ℝ≥0∞) < criticalIntensity L) (k : Space) :
    markRayleigh L β (θ (-k)) = markRayleigh L β (θ k) := by
  have hm (z : Site) : mFourier z (θ (-k)) = conj (mFourier z (θ k)) := by
    simp only [mFourier, ContinuousMap.coe_mk, θ, PiLp.neg_apply, neg_div,
      QuotientAddGroup.mk_neg, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [fourier_apply, smul_neg, fourier_neg']
  have hp : phi L β (θ (-k)) = phi L β (θ k) := by
    have h : phiHat L β (θ (-k)) = conj (phiHat L β (θ k)) := by
      simp only [phiHat, Complex.conj_tsum, smul_eq_mul, hm, map_mul, Complex.conj_ofReal]
    rw [phi, h, Complex.conj_re, phi]
  have hf (B : Set Site) : fourierMark (θ (-k)) B = conj (fourierMark (θ k) B) := by
    simp only [fourierMark, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_tsum, hm]
  rw [markRayleigh, markRayleigh, hp, volumeBiasedComplex, volumeBiasedComplex]
  congr 1
  congr 1
  conv_rhs => rw [← (Auxiliary2966.negateCfg_preserving L β).integral_comp']
  apply integral_congr_ae
  filter_upwards [Auxiliary2966.cluster_finite_ae L hb] with ω hω
  obtain ⟨A,hA⟩ := (hω 0).exists_finset_coe
  have hn := Auxiliary2966.negate_cluster ω 0
  rw [neg_zero, ← hA] at hn
  rw [hn, ← hA, Auxiliary2966.negate_fourierMark, refl_contact, hf, Auxiliary2966.negate_mass]
  simp only [contactOperator, finLift_coe, hf, map_mul, map_inv₀, Complex.conj_ofReal,
    ← integral_conj, Complex.conj_tsum]

-- Phase identities as in ExteriorDeficitByRootExposure.
theorem phase_sub (k : Space) (y z : Site) :
    F16.latticePhase k (y - z) = F16.latticePhase (-k) z * F16.latticePhase k y := by
  unfold F16.latticePhase
  rw [← Complex.exp_add]
  have h : latticeEuclid (y - z) = latticeEuclid y - latticeEuclid z := by
    ext i
    simp [latticeEuclid]
  rw [h, inner_sub_right, inner_neg_left]
  congr 1
  push_cast
  ring

theorem phase_neg (k : Space) (z : Site) : F16.latticePhase k (-z) = F16.latticePhase (-k) z := by
  have hz : latticeEuclid 0 = 0 := by ext; simp [latticeEuclid]
  simpa [F16.latticePhase, hz] using phase_sub k 0 z

abbrev vol (L : ℕ) (β : ℝ≥0) (U : Shape) (u v : Site) (k : Space) :=
  ∑' z, ∑' y, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)

theorem vsum (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Shape) (u v : Site) (k : Space) :
    Summable fun p : Site × Site =>
      F16.latticePhase k (p.2 - p.1) * (vertexDeficit L β U u p.1 v p.2 : ℂ) :=
  (exterior_deficit_by_root_exposure_of_inputs @cluster_conditioning_indep L β hb U u v 1 k).2.2.2.1

theorem vol_swap (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Shape) (u v : Site) (k : Space) :
    vol L β U v u (-k) = vol L β U u v k := by
  rw [vol, vol, ← (vsum hb U v u (-k)).tsum_prod,
    ← (vsum hb U u v k).tsum_prod]
  conv_rhs => rw [← (Equiv.prodComm Site Site).tsum_eq]
  refine tsum_congr fun p => ?_
  dsimp only [Equiv.prodComm_apply, Prod.snd_swap, Prod.fst_swap]
  rw [← phase_neg, neg_sub]
  congr 2
  rw [vertexDeficit, vertexDeficit, mul_comm]
  congr 3
  ext ω
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨b,a,(Auxiliary47.clusterOff_ne_iff_not_mem_of_marks U ω u v _ _ b a).mp
      ((Auxiliary47.clusterOff_ne_iff_not_mem_of_marks U ω v u _ _ a b).mpr h).symm⟩
  · rintro ⟨a,b,h⟩
    exact ⟨b,a,(Auxiliary47.clusterOff_ne_iff_not_mem_of_marks U ω v u _ _ b a).mp
      ((Auxiliary47.clusterOff_ne_iff_not_mem_of_marks U ω u v _ _ a b).mpr h).symm⟩

theorem vol_sub (hb : (β : ℝ≥0∞) < criticalIntensity L) (U W : Shape) (u v : Site) (k : Space) :
    (∑' z, ∑' y, F16.latticePhase k (y-z) *
      ((vertexDeficit L β U u z v y - vertexDeficit L β W u z v y : ℝ) : ℂ)) =
      vol L β U u v k - vol L β W u v k := by
  have h := vsum hb U u v k
  have h' := vsum hb W u v k
  rw [vol, vol, ← h.prod.tsum_sub h'.prod]
  refine tsum_congr fun z => ?_
  rw [← (h.prod_factor z).tsum_sub (h'.prod_factor z)]
  simp only [Complex.ofReal_sub, mul_sub]

theorem pair_vol (L : ℕ) (β : ℝ≥0) (A B U W : Shape) (h : U ⊆ W) (k : Space) :
    pair L A B (fun u v : Out U => vol L β W u v k) = phasedPathEndDeficit L β A B W k := by
  have hu (u v : Site) (hx : u ∈ U) : vol L β W u v k = 0 := by
    simp [vol, vertexDeficit, twoPointOff, clusterOff_of_mem (h hx)]
  have hv (u v : Site) (hx : v ∈ U) : vol L β W u v k = 0 := by
    simp [vol, vertexDeficit, twoPointOff, clusterOff_of_mem (h hx)]
  symm
  unfold phasedPathEndDeficit
  rw [← tsum_subtype_eq_of_support_subset (s := {u : Site | u ∉ U}) (by
    intro u h0 hmem
    exact h0 (by simp only [hu u _ hmem,
      mul_zero, tsum_zero]))]
  refine tsum_congr fun u => ?_
  symm
  apply tsum_subtype_eq_of_support_subset (s := {v : Site | v ∉ U}) (f := fun v : Site =>
    ((attachWeight L A u * attachWeight L B v : ℝ) : ℂ) * vol L β W u v k)
  intro v hn hmem
  exact hn (by dsimp only; rw [hv u v hmem, mul_zero])

theorem del_norm (L : ℕ) (β : ℝ≥0) (U C : Shape) (v : Site) (k : Space) :
    ‖phasedDeletionIncrement L β U C v k‖ₑ ≤ susceptibility L β := by
  refine eNorm_tsum_le_tsum_eNorm.trans (le_trans ?_
    (Auxiliary47.offMoment_one_le_susceptibility L β U v))
  rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff]
  refine tsum_le_tsum fun y => ?_
  have h := ENNReal.toReal_mono (Auxiliary730.twoPointOff_ne_top L β U v y)
    (twoPointOff_union_le L β U C v y)
  rw [eNorm_mul, ← ofReal_norm, F16.latticePhase, Complex.norm_exp_I_mul_ofReal,
    ENNReal.ofReal_one, one_mul, ecast (sub_nonneg.mpr h)]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

theorem four_norm (k : Space) (C : Set Site) :
    ‖finLift (fourierVolume k) C‖ₑ ≤ (C.encard : ℝ≥0∞) := by
  by_cases h : C.Finite
  · obtain ⟨A, rfl⟩ := h.exists_finset_coe
    rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    refine (eNorm_sum_le _ _).trans_eq ?_
    simp [← ofReal_norm, F16.latticePhase, Complex.norm_exp_I_mul_ofReal]
  · simp [finLift, h]

theorem vol_norm (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Shape) (u v : Site) (k : Space) :
    ‖vol L β U u v k‖ₑ ≤ susceptibility L β * susceptibility L β := by
  rw [vol, (exterior_deficit_by_root_exposure_of_inputs @cluster_conditioning_indep L β hb
    U u v 1 k).2.2.2.2.2]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_
    (mul_le_mul_left (Auxiliary47.offMoment_one_le_susceptibility L β U u) _))
  rw [offMoment, ← lintegral_mul_const' _ _ (susceptibility_lt_top hb).ne]
  refine lintegral_mono fun ω => ?_
  simp only [pow_one]
  by_cases h : (clusterOff U ω u).Finite
  · obtain ⟨A,he⟩ := h.exists_finset_coe
    have hf := four_norm (-k) A
    rw [finLift_coe] at hf
    rw [← he, finLift_coe, eNorm_mul]
    exact mul_le_mul' hf (del_norm ..)
  · simp [finLift, h]

abbrev μ (L : ℕ) (β : ℝ≥0) := percolationMeasure L β

private theorem decomp (hb : (β : ℝ≥0∞) < criticalIntensity L) (u : Out U)
    (g : Shape → Config → ℂ) (f : Config → ℂ)
    (he : ∀ C : ExteriorSet U, ∀ ω ∈ clusterEvent U u C.val, f ω = g C.val ω)
    (hm : ∀ C, Measurable (g C))
    (hc : ∀ C ω, g C (closeAt (U ∪ C) ω) = g C ω)
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hbnd : ∀ C, ∫⁻ ω, ‖g C ω‖ₑ ∂μ L β ≤ C.card * M) :
    Integrable f (μ L β) ∧ ‖∫ ω, f ω ∂μ L β‖ₑ ≤ susceptibility L β * M ∧
      (∫ ω, f ω ∂μ L β) = ∑' C : ExteriorSet U, (μ L β (clusterEvent U u C.val)).toReal •
        ∫ ω, g C.val ω ∂μ L β := by
  let E (C : ExteriorSet U) := clusterEvent U u C.val
  have hE (C : ExteriorSet U) : MeasurableSet (E C) := measurable_clusterEvent ..
  have hcov : ∀ᵐ ω ∂μ L β, ω ∈ ⋃ C, E C := by
    filter_upwards [Auxiliary57.ae_exterior_clusters_finite hb U] with ω hω
    obtain ⟨C,hC⟩ := (hω ⟨_, u, u.property, rfl⟩).exists_finset_coe
    have hd : Disjoint U C := Finset.disjoint_left.mpr fun y hyU hyC =>
      Auxiliary49.not_mem_of_mem_cluster_closeAt u.property (hC ▸ (show y ∈ (C : Set Site) from hyC)) hyU
    exact mem_iUnion.mpr ⟨⟨C,hd⟩,hC.symm⟩
  have hd : Pairwise (fun C D => Disjoint (E C) (E D)) := by
    intro C D hCD
    exact Set.disjoint_left.mpr fun ω hC hD => hCD (Subtype.ext (Finset.coe_inj.mp
      ((show cluster (closeAt U ω) u = (C.val : Set Site) from hC).symm.trans hD)))
  have hm' : AEStronglyMeasurable f (μ L β) := by
    have hm'' : Measurable fun ω => ∑' C, (E C).indicator (g C.val) ω :=
      Measurable.tsum fun C => (hm C.val).indicator (hE C)
    refine hm''.aestronglyMeasurable.congr ?_
    filter_upwards [hcov] with ω hω
    obtain ⟨C,hC⟩ := mem_iUnion.mp hω
    rw [tsum_eq_single C, indicator_of_mem hC, he C ω hC]
    exact fun D h => indicator_of_notMem (fun hD => Set.disjoint_left.mp (hd h) hD hC) _
  have hnorm : (∫⁻ ω, ‖f ω‖ₑ ∂μ L β) ≤ susceptibility L β * M := by
    refine le_trans ?_ (mul_le_mul_left (Auxiliary49.offMoment_one_le_susceptibility L β U u u.property) M)
    have hcard : (∑' C : ExteriorSet U, μ L β (E C) * C.val.card) = offMoment L β U 1 u := by
      rw [← lintegral_finLift_cluster hb U u (fun C => C.card), offMoment]
      refine lintegral_congr_ae ?_
      filter_upwards [Auxiliary57.ae_exterior_clusters_finite hb U] with ω hω
      obtain ⟨C,hC⟩ := (hω ⟨_, u, u.property, rfl⟩).exists_finset_coe
      change (C : Set Site) = cluster (closeAt U ω) u at hC
      rw [clusterOff_of_notMem u.property, ← hC, finLift_coe, pow_one,
        Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    rw [← hcard, ← ENNReal.tsum_mul_right, lintegral_exterior_partition hb U u]
    refine tsum_le_tsum fun C => ?_
    rw [setLIntegral_congr_fun (hE C) (g := fun ω => ‖g C.val (closeAt (U ∪ C.val) ω)‖ₑ)
      (fun ω hω => by simp only [hc, he C ω hω]), cond_lintegral L β U u C.val C.property
        (fun B _ h => cluster_conditioning_indep L β B u h) (fun ω => ‖g C.val ω‖ₑ)
        (hm _).eNorm, mul_assoc]
    simp_rw [hc]
    exact mul_le_mul_right (hbnd _) _
  have hf : Integrable f (μ L β) :=
    ⟨hm', lt_of_le_of_lt hnorm (ENNReal.mul_lt_top (susceptibility_lt_top hb) hM.lt_top)⟩
  refine ⟨hf,(eNorm_integral_le_lintegral_eNorm _).trans hnorm,?_⟩
  have h := integral_iUnion hE hd (hf.integrableOn (s := ⋃ C, E C))
  rw [Measure.restrict_eq_self_of_ae_mem hcov] at h
  rw [h]
  refine tsum_congr fun C => ?_
  have hmC := measurable_closeAt (U ∪ C.val)
  have hmap := Auxiliary59.map_restrict_of_indep (μ L β) (E C) _ hmC
    (exterior_conditioning L β U C.val u C.property (fun _ h => cluster_conditioning_indep L β _ u h))
  rw [setIntegral_congr_fun (hE C) (g := fun ω => g C.val (closeAt (U ∪ C.val) ω))
    (fun ω hω => by simp only [hc, he C ω hω]),
    ← integral_map hmC.aemeasurable (hm C.val).aestronglyMeasurable, hmap,
    integral_smul_measure, integral_map hmC.aemeasurable (hm C.val).aestronglyMeasurable]
  simp_rw [hc]
  rfl

abbrev row (L : ℕ) (U : Shape) (k : Space) (A : Shape) (ω : Config) :=
  ∑' C : clustersOff (U ∪ A) ω, ((mergeRate L A C.val).toReal : ℂ) *
    finLift (fourierVolume (-k)) C.val

theorem row_bound (hL : 1 ≤ L) (β : ℝ≥0) (U : Shape) (k : Space) (A : Shape) :
    ∫⁻ ω, ‖row L U k A ω‖ₑ ∂μ L β ≤ A.card * susceptibility L β := by
  let W := U ∪ A
  refine le_trans (b := ∫⁻ ω, ∑' x : Out W, ENNReal.ofReal (attachWeight L A x) *
    ((clusterOff W ω x).encard : ℝ≥0∞) ∂μ L β) (lintegral_mono fun ω => ?_) ?_
  · refine eNorm_tsum_le_tsum_eNorm.trans (le_trans (tsum_le_tsum fun C =>
      (eNorm_mul ..).trans_le (mul_le_mul' (ecast_le _) (four_norm _ _))) ?_)
    simp_rw [Auxiliary49.mergeRate_finite_left, ← ENNReal.tsum_mul_right]
    refine (Auxiliary49.tsum_clustersOff_vertices W ω
      (fun C x => ENNReal.ofReal (attachWeight L A x) * (C.encard : ℝ≥0∞))).trans_le ?_
    exact tsum_le_tsum fun x => le_of_eq (by rw [clusterOff_of_notMem x.property])
  · rw [lintegral_tsum (f := fun (x : Out W) ω => ENNReal.ofReal (attachWeight L A x) *
        ((clusterOff W ω x).encard : ℝ≥0∞)) (fun x => (measurable_const.mul
      (Auxiliary49.measurable_off_cluster_card W x)).aemeasurable)]
    refine le_trans ?_ (mul_le_mul_left (att_sum hL A W) _)
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun x => ?_
    rw [lintegral_const_mul _ (Auxiliary49.measurable_off_cluster_card W x)]
    have h := Auxiliary49.offMoment_one_le_susceptibility L β W x x.property
    simp only [offMoment, pow_one] at h
    exact mul_le_mul_right h _

private theorem off_remove (u : Out U) (C : ExteriorSet U) (ω : Config)
    (hω : ω ∈ clusterEvent U u C.val) :
    {B : Set Site | B ∈ clustersOff U ω ∧ B ≠ (C.val : Set Site)} =
      clustersOff (U ∪ C.val) ω := by
  ext B
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hne⟩
    have hn : x ∉ C.val := fun h => hne (by
      rw [← clusterOff_of_notMem hx, pt_in hω C.property h])
    have hw : x ∉ U ∪ C.val := by simp [hx,hn]
    exact ⟨x,hw, by rw [← clusterOff_of_notMem hx, pt_out hω hn, clusterOff_of_notMem hw]⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hu,hc⟩ := not_or.mp (mt Finset.mem_union.mpr hx)
    refine ⟨⟨x,hu,by rw [← clusterOff_of_notMem hu, pt_out hω hc, clusterOff_of_notMem hx]⟩,?_⟩
    exact fun he => hc (show x ∈ (C.val : Set Site) from he ▸ mem_cluster_self _ x)

private theorem att_on (L : ℕ) (β : ℝ≥0) (k : Space) (u v : Out U) (C : ExteriorSet U)
    (ω : Config) (hω : ω ∈ clusterEvent U u C.val) :
    labelledRootAttachment L β U ω u v (F16.latticePhase k) =
      row L U k C.val ω * phasedDeletionIncrement L β U C.val v k := by
  rw [labelledRootAttachment, pt_u u.property hω, finLift_coe, row, ← tsum_mul_right]
  generalize he : phasedDeletionIncrement L β U C.val v k = d
  have hf (B : Set Site) :
      finLift (fun A => ∑ w ∈ A, ∑' y : Site, F16.latticePhase k (y - w) *
        (( (twoPointOff L β U v y).toReal - (twoPointOff L β (U ∪ C.val) v y).toReal : ℝ) : ℂ)) B =
        finLift (fourierVolume (-k)) B * d := by
    by_cases h : B.Finite
    · obtain ⟨A,rfl⟩ := h.exists_finset_coe
      rw [finLift_coe, finLift_coe, fourierVolume, Finset.sum_mul, ← he]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [phasedDeletionIncrement, phase_sub, mul_assoc, tsum_mul_left]
    · simp [finLift,h]
  change (∑' B : {B : Set Site | B ∈ clustersOff U ω ∧ B ≠ (C.val : Set Site)}, _) = _
  let e : {B : Set Site // B ∈ clustersOff U ω ∧ B ≠ (C.val : Set Site)} ≃
      clustersOff (U ∪ C.val) ω := Equiv.subtypeEquivRight (fun B =>
        Set.ext_iff.mp (off_remove u C ω hω) B)
  rw [← e.tsum_eq]
  exact tsum_congr fun B => by rw [hf, mul_assoc]; rfl

abbrev att (L : ℕ) (β : ℝ≥0) (k : Space) (u v : Out U) :=
  ∫ ω, labelledRootAttachment L β U ω u v (F16.latticePhase k) ∂μ L β

abbrev avg (L : ℕ) (β : ℝ≥0) (k : Space) (u v : Out U) (ω : Config) :=
  finLift (fun C => (∫ η, row L U k C η ∂μ L β) * phasedDeletionIncrement L β U C v k)
    (clusterOff U ω u)

theorem att_data (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (k : Space)
    (u v : Out U) :
    Integrable (avg L β k u v) (μ L β) ∧
    ‖att L β k u v‖ₑ ≤ susceptibility L β * (susceptibility L β * susceptibility L β) ∧
    att L β k u v = ∫ ω, avg L β k u v ω ∂μ L β := by
  let g (C : Shape) (ω : Config) := row L U k C ω * phasedDeletionIncrement L β U C v k
  have hm (C : Shape) : Measurable (g C) :=
    (Auxiliary45.measurable_tsum_clustersOff_complex (U ∪ C)
      (fun B => ((mergeRate L C B).toReal : ℂ) * finLift (fourierVolume (-k)) B)
      (fun B h => by simp [finLift,h])).mul measurable_const
  have hc (C : Shape) (ω : Config) : g C (closeAt (U ∪ C) ω) = g C ω := by
    have h : clustersOff (U ∪ C) (closeAt (U ∪ C) ω) = clustersOff (U ∪ C) ω := by
      simp only [clustersOff, closeAt_comp, Finset.union_idempotent]
    unfold g row
    rw [h]
  have ht := (susceptibility_lt_top hb).ne
  have hn (C : Shape) : ∫⁻ ω, ‖g C ω‖ₑ ∂μ L β ≤
      C.card * (susceptibility L β * susceptibility L β) := by
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_left (row_bound hL β U k C) _)
    rw [← lintegral_mul_const' _ _ ht]
    exact lintegral_mono fun ω => (eNorm_mul ..).trans_le
      (mul_le_mul_right (del_norm L β U C v k) _)
  have ha := decomp hb u g (fun ω => labelledRootAttachment L β U ω u v (F16.latticePhase k))
    (att_on L β k u v) hm hc (ENNReal.mul_ne_top ht ht) hn
  have hd := decomp hb u (fun C _ => ∫ ω, g C ω ∂μ L β) (avg L β k u v)
    (fun C ω he => by
      rw [avg, pt_u u.property he, finLift_coe]
      simp only [g, integral_mul_const])
    (fun _ => measurable_const) (fun _ _ => rfl) (ENNReal.mul_ne_top ht ht)
    (fun C => by
      rw [lintegral_const, measure_univ, mul_one]
      exact (eNorm_integral_le_lintegral_eNorm _).trans (hn C))
  exact ⟨hd.1,ha.2.1,ha.2.2.trans (by simpa only [integral_const, probReal_univ,
    one_smul] using hd.2.2.symm)⟩

abbrev gx (L : ℕ) (β : ℝ≥0) := flowG L β * chiReal L β
abbrev resid (L : ℕ) (β : ℝ≥0) (k : Space) (B U : Shape) :=
  (B.card : ℂ) * (markResidual L β (θ (-k)) B -
    (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)) /
      (gx L β * B.card : ℝ))

abbrev rh (L : ℕ) (β : ℝ≥0) (k : Space) (u v : Out U) (ω : Config) :=
  finLift (fun B => resid L β k B U * phasedDeletionIncrement L β U B v k) (clusterOff U ω u)

theorem directed (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hrow : ∀ (B U : Shape), Disjoint B U → B.Nonempty → ∀ k : Space,
      (∫ ω, row L U k B ω ∂μ L β) =
        (gx L β : ℂ) * (markRayleigh L β (θ k) * fourierVolume (-k) B + resid L β k B U))
    (k : Space) (u v : Out U) :
    Integrable (fun ω => (gx L β : ℂ) * rh L β k u v ω) (μ L β) ∧
      (∫ ω, (gx L β : ℂ) * rh L β k u v ω ∂μ L β) =
        att L β k u v - (gx L β : ℂ) * markRayleigh L β (θ k) * vol L β U u v k := by
  let p (ω : Config) := finLift (fun C =>
    fourierVolume (-k) C * phasedDeletionIncrement L β U C v k) (clusterOff U ω u)
  let c := (gx L β : ℂ) * markRayleigh L β (θ k)
  have he : (fun ω => (gx L β : ℂ) * rh L β k u v ω) =
      fun ω => avg L β k u v ω - c * p ω := by
    funext ω
    by_cases h : (clusterOff U ω u).Finite
    · obtain ⟨B,hB⟩ := h.exists_finset_coe
      have hn : B.Nonempty := ⟨u, Finset.mem_coe.mp (hB.symm ▸
        (show u.val ∈ clusterOff U ω u from ⟨u.property,mem_cluster_self _ _⟩))⟩
      have hd : Disjoint B U := Finset.disjoint_left.mpr fun x hx =>
        Auxiliary49.not_mem_of_mem_cluster_closeAt u.property
          (show x ∈ clusterOff U ω u by rw [← hB]; exact hx).2
      dsimp only [rh, avg, p, c]
      rw [← hB, finLift_coe, finLift_coe, finLift_coe, hrow B U hd hn]
      ring
    · simp [avg, rh, p, finLift, h]
  have hx := att_data hL hb k u v
  have hp := exterior_deficit_by_root_exposure_of_inputs @cluster_conditioning_indep L β hb U u v 1 k
  have hi : Integrable (fun ω => c * p ω) (μ L β) := hp.2.2.1.const_mul _
  rw [he, integral_sub hx.1 hi, integral_const_mul, hx.2.2, vol, hp.2.2.2.2.2]
  exact ⟨hx.1.sub hi,rfl⟩

theorem res_pair (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hrow : ∀ (B U : Shape), Disjoint B U → B.Nonempty → ∀ k : Space,
      (∫ ω, row L U k B ω ∂μ L β) =
        (gx L β : ℂ) * (markRayleigh L β (θ k) * fourierVolume (-k) B + resid L β k B U))
    (k : Space) (U A B : Shape) :
    (gx L β : ℂ) * pair L A B (fun u v : Out U =>
      ∫ ω, rh L β k u v ω + rh L β (-k) v u ω ∂μ L β) =
      pair L A B (fun u v : Out U => att L β k u v) +
      pair L A B (fun u v : Out U => att L β (-k) v u) -
      ((2 * gx L β : ℝ) : ℂ) * markRayleigh L β (θ k) * phasedPathEndDeficit L β A B U k := by
  rw [← pair_vol L β A B U U (Finset.Subset.refl _) k]
  simp only [pair_fin, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hx := directed hL hb hrow k u v
  have hy := directed hL hb hrow (-k) v u
  rw [mul_left_comm, ← integral_const_mul]
  simp_rw [mul_add (gx L β : ℂ)]
  rw [integral_add hx.1 hy.1, hx.2, hy.2, ray_even hb, vol_swap hb]
  push_cast
  ring

abbrev ep (L : ℕ) (β : ℝ≥0) (k : Space) (A : T n) :=
  phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) k

abbrev branch (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n]
    (g : (A : T n) → Out (pathUnion A) → Out (pathUnion A) → ℂ) :=
  br L β fun A => pair L (A 0) (A (Fin.rev 0)) (g A)

theorem res_br (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hrow : ∀ (B U : Shape), Disjoint B U → B.Nonempty → ∀ k : Space,
      (∫ ω, row L U k B ω ∂μ L β) =
        (gx L β : ℂ) * (markRayleigh L β (θ k) * fourierVolume (-k) B + resid L β k B U))
    (k : Space) (n : ℕ) [NeZero n] :
    br L β (fun A : T n => (gx L β : ℂ) * pair L (A 0) (A (Fin.rev 0))
      (fun u v : Out (pathUnion A) => ∫ ω, rh L β k u v ω + rh L β (-k) v u ω ∂μ L β)) =
      branch L β n (fun _ u v => att L β k u v) +
      branch L β n (fun _ u v => att L β (-k) v u) -
      ((2 * gx L β : ℝ) : ℂ) * markRayleigh L β (θ k) * phasedPathDeficit L β n k := by
  have ht := (susceptibility_lt_top hb).ne
  refine br_split hL hb (d := ep L β k) ?_ ?_ ?_ _ (fun A =>
    res_pair hL hb hrow k (pathUnion A) (A 0) (A (Fin.rev 0)))
  · exact ⟨_, ENNReal.mul_ne_top ht (ENNReal.mul_ne_top ht ht), fun A =>
      pair_bound hL _ _ fun u v => (att_data hL hb k u v).2.1⟩
  · exact ⟨_, ENNReal.mul_ne_top ht (ENNReal.mul_ne_top ht ht), fun A =>
      pair_bound hL _ _ fun u v => (att_data hL hb (-k) v u).2.1⟩
  · refine ⟨_, ENNReal.mul_ne_top ht ht, fun A => ?_⟩
    rw [ep, ← pair_vol L β _ _ (pathUnion A) _ (Finset.Subset.refl _) k]
    exact pair_bound hL _ _ fun u v => vol_norm hb _ _ _ _

end
end Auxiliary580
end Z6
