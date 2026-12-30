module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
import Z6.Evolution.MarkedAttachmentMeansAux
import all Z6.Proofs.ClockGenuineTwoContactPathIdentityAux
import Z6.Foundations.TwoPoint.Translation
import all Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import all Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import Z6.Foundations.CovarianceSign
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.ClockGeneratorSeedMergerTerms
import Z6.Proofs.LabelledLatticeIntegrability
import Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import Z6.Proofs.ClockFiniteOpenBondExpectationDerivative
import Z6.Assembly.TwoPointDerivPivotal
import Z6.Evolution.SwitchingLemma
import Z6.Evolution.Generator
import Z6.Proofs.PhasedOuterIntegrabilityAux2
import all Z6.Proofs.MixedWindowEarlierRateExceptionAux
import Z6.Proofs.ExteriorDeficitByRootExposure
import Z6.Foundations.ClusterConditioning
import all Z6.Proofs.LabelledRhsContinuity
import all Z6.Proofs.LabelledRhsContinuityAux
import all Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux

/-!
# Scalar clock differentiation and counting separating bonds

Auxiliary for: clk:generator#normalized-remainder

The zero-frequency specialization of the phased deficit gives the derivative for a fixed seed. We
first differentiate the seed law on finitely many bonds, then take the limit using a common
subcritical cluster as a dominating set. The second part of this file counts the clock gaps after
a separating bond is removed.
-/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary633
variable {L : ℕ} {β : ℝ≥0}

open Auxiliary545 Classical Set
noncomputable section

-- Identify the zero-frequency kernel with the scalar deficit.
private theorem fourier_mean (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (x : Site) :
    (∫ ω, finLift (fourierVolume 0) (clusterOff U ω x) ∂percolationMeasure L β) = ((offMoment L β U 1 x).toReal : ℂ) := by
  have hm := ((Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U x)).pow_const 1)
  erw [offMoment, ← integral_toReal hm.aemeasurable (ae_lt_top hm (om hb U x).ne), ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_); by_cases h : (clusterOff U ω x).Finite
  · obtain ⟨F,hF⟩ := h.exists_finset_coe
    simp [← hF, finLift_coe, fourierVolume_zero]
  · simp [finLift,h,Set.Infinite.encard_eq h]
private theorem del_zero (hb : (β : ℝ≥0∞) < criticalIntensity L) (U X : Block) (x : Site) :
    del L β U 0 x X = (momentDeletionIncrement L β U X 1 x : ℂ) := by
  rw [delEq hb, fourier_mean hb, fourier_mean hb, momentDeletionIncrement, Complex.ofReal_sub]
  rfl
private theorem sites_tsum {E : Type} [AddCommMonoid E] [TopologicalSpace E] [T2Space E] (L : ℕ) (U A : Block) (f : Site → E)
    (hf : ∀ x, attachWeight L A x = 0 → f x = 0) : (∑ x ∈ sites L U A, f x) = ∑' x : {x : Site // x ∉ U}, f x := by
  refine Eq.trans ?_ (tsum_subtype {x | x ∉ U} f).symm; rw [sites, Finset.sum_filter]
  symm
  refine (tsum_eq_sum (s := Auxiliary47.attachCandidates L A) (fun x hx => ?_)).trans ?_
  · simp [indicator_apply, hf _ (Auxiliary47.attachWeight_zero_of_notMem _ _ _ hx)]
  simp [indicator_apply]

private theorem F_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (a c : Site) : F L β U {a} {c} (fourierVolume 0) (fourierVolume 0) =
      (clockDeficit L β U 1 1 a c : ℂ) := by
  rw [expose hb U _ _ 0 zero_le_one (fun X => by simpa using vs 0 X)]
  rw [sites_tsum L U {a} _ (fun x hx => by simp [hx])]
  unfold clockDeficit F18.contactSum; rw [Complex.ofReal_tsum]; refine tsum_congr fun x => ?_
  rw [sites_tsum L U {c} _ (fun y hy => by simp [hy]), Complex.ofReal_tsum]
  refine tsum_congr fun y => ?_
  have h := exterior_deficit_by_root_exposure_of_inputs cluster_conditioning_indep L β hb U x y 1 0
  erw [h.2.2.2.2.1]; simp only [attachWeight, Finset.sum_singleton, Complex.ofReal_mul, ← integral_complex_ofReal]; congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_); simp only [I,finLift,del_zero hb,fourierVolume_zero]; split <;> simp
private def dClock (L : ℕ) (β : ℝ≥0) (U : Block) (a c : Site) : ℝ := (dF L β U {a} {c} (fourierVolume 0) (fourierVolume 0)).re
private theorem deficit_derivative (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (a c : Site) :
    HasDerivAt (fun x : ℝ => clockDeficit L x.toNNReal U 1 1 a c) (dClock L β U a c) (β : ℝ) := by
  have h := (deriveF hL hb U {a} {c} (vs 0) (vs 0)).hasDerivAt (Ici_mem_nhds (NNReal.coe_pos.mpr hp))
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h).congr_of_eventuallyEq ?_
  have hv : ∀ᶠ x : ℝ in 𝓝 (β : ℝ), ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.continuous_ofReal.tendsto _).eventually (gt_mem_nhds (by simpa using hb))
  filter_upwards [hv] with x hx; simp [F_eq (show (x.toNNReal : ℝ≥0∞) < criticalIntensity L from hx)]
private theorem dClock_bound (hL : 1 ≤ L) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : β ≤ t) (U : Block) (a c : Site) :
    |dClock L β U a c| ≤ (12 * M L t 1 + 1) * M L t 1 * M L t 2 := by
  refine (Complex.abs_re_le_norm _).trans ?_; simpa [sz] using dF_b hL ht hbt U {a} {c} (vs 0) (vs 0)

open Auxiliary671 Auxiliary629 TreeWitnesses

-- Average an ordered pair of marked sites over the cluster containing the origin.
private def obs (g : Block → Site → Site → ℝ) (φ : ℕ → ℝ) := weighted (fun ω => finLift fun U => ∑ a ∈ U, ∑ c ∈ U, g U a c * φ (pivotalDist ω a c))
private def jump (f : Config → ℝ) (ω : Config) (e : Bond) := if ω e then f ω - f (Function.update ω e false) else 0
private def jumps (f : Config → ℝ) (ω : Config) := ∑' e, jump f ω e
private theorem obs_meas (g : Block → Site → Site → ℝ) (φ : ℕ → ℝ) : Measurable (obs g φ) :=
  weighted_meas _ fun _U => Finset.measurable_fun_sum _ fun a _ =>
    Finset.measurable_fun_sum _ fun c _ => (Auxiliary631.measurable_phi_pivotalDist φ a c).const_mul _
private theorem jumps_meas {f : Config → ℝ} (hf : Measurable f) : Measurable (jumps f) := Measurable.tsum fun e => Measurable.ite (Auxiliary631.ms_open e)
    (hf.sub (hf.comp (Auxiliary631.measurable_update_const e false))) measurable_const
private def extend (S : Finset Bond) (w : S → Bool) (e : Bond) : Bool := if h : e ∈ S then w ⟨e,h⟩ else false
private theorem jumps_ext (f : Config → ℝ) (S : Finset Bond) (w : S → Bool) : jumps f (extend S w) = ∑ e : S, if w e then
      f (extend S w) - f (extend S (Function.update w e false)) else 0 := by
  rw [jumps, tsum_eq_sum (s := S) (fun e he => by simp [jump,extend,he]), ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : Function.update (extend S w) e.val false = extend S (Function.update w e false) := by
    funext d; by_cases hd : d = e.val
    · subst d; simp [extend]
    simp only [Function.update_of_ne hd,extend]; split
    · rw [Function.update_of_ne (by exact fun h => hd (congrArg Subtype.val h))]
    rfl
  simp [jump,h,extend,e.property]
private theorem finite_formula (_hL : 1 ≤ L) (S : Finset Bond) (hs : ∀ e ∈ S, bondRate L e = entryJ L) (f : Config → ℝ) (x : ℝ) (hx : 0 ≤ x) :
    (∫ ω, f (extend S (S.restrict ω)) ∂percolationMeasure L x.toNNReal) = ∑ w : S → Bool, (∏ e : S, if w e then 1 - Real.exp (-(x * entryJ L))
        else Real.exp (-(x * entryJ L))) * f (extend S w) := by
  have he := Auxiliary877.finite_projection_expectation (Function.Embedding.subtype (· ∈ S)) L x hx (fun w => f (extend S w))
  refine he.trans ?_
  simp only [PercLib.Probability.FiniteProfile.expectation, PercLib.Probability.FiniteProfile.weight,
    Function.Embedding.subtype_apply, fun e : S => hs e e.property, neg_mul, sub_sub_cancel]
  exact Finset.sum_congr (by ext; simp) fun _ _ => mul_comm _ _

-- Differentiate the finite law with the mark fixed, then add the derivative of the mark.
private theorem finite_derivative (hL : 1 ≤ L) (hp : 0 < β) (S : Finset Bond) (hs : ∀ e ∈ S, bondRate L e = entryJ L)
    (f df : ℝ → Config → ℝ) (hf : ∀ ω, HasDerivAt (fun x => f x ω) (df β ω) (β : ℝ)) :
    HasDerivAt (fun x : ℝ => ∫ ω, f x (extend S (S.restrict ω)) ∂percolationMeasure L x.toNNReal)
      (∫ ω, (df β + switchingFactor L β • jumps (f β)) (extend S (S.restrict ω)) ∂percolationMeasure L β) (β : ℝ) := by
  let W (x : ℝ) (w : S → Bool) : ℝ :=
    ∏ e : S, if w e then 1 - Real.exp (-(x * entryJ L)) else Real.exp (-(x * entryJ L))
  let a := switchingFactor L β; let V := fun x : ℝ => ∑ w, W x w * f β (extend S w)
  have hV : HasDerivAt V (a * ∑ w, W β w * jumps (f β) (extend S w)) (β : ℝ) := by
    have h := clock_finite_open_bond_expectation_derivative_of_inputs.{0} (fun _ _ _ J hJ F _ h => merger_generator_deriv J hJ F h)
      (fun _ hL _ h₀ hb => switching_lemma_of_inputs (fun _ h _ hx z => twoPoint_deriv_pivotal h hx z) hL h₀ hb)
      hL S hs (fun w => f β (extend S w)) hp
    refine h.congr_deriv ?_; rw [Finset.sum_comm]; simp only [jumps_ext, Finset.mul_sum, a, W]
  have hd (w : S → Bool) : DifferentiableAt ℝ (fun x => W x w) (β : ℝ) := by
    unfold W; apply DifferentiableAt.fun_finsetProd; intro e _; split <;> fun_prop
  have hd' := HasDerivAt.fun_sum (u := Finset.univ) fun w _ =>
    (hd w).hasDerivAt.mul ((hf (extend S w)).sub_const (f β (extend S w)))
  refine ((hV.add hd').congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds (NNReal.coe_pos.mpr hp)] with x hx
    rw [finite_formula hL S hs _ x hx.le]; simp only [V, W, Pi.mul_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  · have he := finite_formula hL S hs (df β + a • jumps (f β)) β β.coe_nonneg
    rw [Real.toNNReal_coe] at he; rw [he,Finset.mul_sum,← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,W]; ring

-- Agreement is needed only on the induced graph of the dominating cluster.
private def Agree (q f g : Config) : Prop := ∀ a ∈ cluster q 0, ∀ c ∈ cluster q 0, ∀ h : a ≠ c,
    f ⟨s(a,c),Sym2.mk_isDiag_iff.not.mpr h⟩ = g ⟨s(a,c),Sym2.mk_isDiag_iff.not.mpr h⟩
private theorem obs_eq {f g q : Config} (hf : f ≤ q) (hg : g ≤ q) (ha : Agree q f g)
    (k : Block → Site → Site → ℝ) (φ : ℕ → ℝ) : obs k φ f = obs k φ g := by
  rw [obs,weighted,weighted,cluster_agree hf hg 0 ha]; by_cases h : (cluster g 0).Finite
  · obtain ⟨F,hF⟩ := h.exists_finset_coe
    rw [← hF,finLift_coe,finLift_coe]; congr 1; refine Finset.sum_congr rfl fun a ha' => Finset.sum_congr rfl fun c _ => ?_
    have hm : a ∈ cluster q 0 := cluster_mono hg _ (hF ▸ (show a ∈ (F : Set Site) from ha'))
    rw [pivotal_agree hf hg a c (by rw [cluster_eq_of_mem hm]; exact ha)]
  simp [finLift,h]
private theorem update_le (f : Config) (e : Bond) : Function.update f e false ≤ f := by
  intro d; by_cases h : d = e <;> simp [h]
private theorem jumps_eq {q f : Config} (hf : f ≤ q) {U : Block} (hu : cluster q 0 = ↑U) (k : Block → Site → Site → ℝ) (φ : ℕ → ℝ) :
    jumps (obs k φ) f = ∑ e ∈ toBonds U.sym2, jump (obs k φ) f e := by
  refine tsum_eq_sum fun e he => ?_
  have ha : Agree q f (Function.update f e false) := by
    intro a ha c hc h
    symm
    apply Function.update_of_ne; intro he'; subst e; rw [hu] at ha hc; exact he (mem_toBonds.mpr (Finset.mk_mem_sym2_iff.mpr ⟨ha,hc⟩))
  simp [jump,obs_eq hf ((update_le f e).trans hf) ha k φ]
private theorem obs_bound {q f : Config} (hf : f ≤ q) {U : Block} (hu : cluster q 0 = ↑U)
    {k : Block → Site → Site → ℝ} {φ : ℕ → ℝ} {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hk : ∀ F a c, |k F a c| ≤ C) (hφ : ∀ n, |φ n| ≤ D) : ‖obs k φ f‖ ≤ sz U * (C * D) := by
  have hsub := cluster_mono hf 0; rw [hu] at hsub; obtain ⟨F,hF⟩ := (U.finite_toSet.subset hsub).exists_finset_coe
  have hp : (0:ℝ) < F.card := by
    exact_mod_cast Finset.card_pos.mpr (show F.Nonempty from ⟨0, by rw [← Finset.mem_coe,hF]; exact mem_cluster_self ..⟩)
  rw [obs,weighted,← hF,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,
    ENNReal.toReal_natCast,norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _a ∈ F, ∑ _c ∈ F, C * D := Finset.sum_le_sum fun a _ => (norm_sum_le ..).trans (Finset.sum_le_sum fun c _ => by
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]; exact mul_le_mul (hk ..) (hφ _) (abs_nonneg _) hc)
    _ = sz F * (C * D) * F.card := by simp [sz]; ring
    _ ≤ _ := by
      have : sz F ≤ sz U := Nat.cast_le.mpr (Finset.card_le_card (by rw [← Finset.coe_subset,hF];exact hsub))
      gcongr
private theorem jumps_bound {q f : Config} (hf : f ≤ q) {U : Block} (hu : cluster q 0 = ↑U)
    {k : Block → Site → Site → ℝ} {φ : ℕ → ℝ} {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hk : ∀ F a c, |k F a c| ≤ C) (hφ : ∀ n, |φ n| ≤ D) : ‖jumps (obs k φ) f‖ ≤ sz U ^ 3 * (2 * C * D) := by
  rw [jumps_eq hf hu]; refine (norm_sum_le ..).trans ?_; have hb := obs_bound hf hu hc hd hk hφ; have hn : 0 ≤ sz U := Nat.cast_nonneg _
  calc
    _ ≤ ∑ _e ∈ toBonds U.sym2, 2 * (sz U * (C * D)) := by
      refine Finset.sum_le_sum fun e _ => ?_; unfold jump; split
      · rw [two_mul]
        exact (norm_sub_le ..).trans (add_le_add hb (obs_bound ((update_le f e).trans hf) hu hc hd hk hφ))
      rw [norm_zero]; positivity
    _ ≤ sz U ^ 2 * (2 * (sz U * (C * D))) := by
      rw [Finset.sum_const, nsmul_eq_mul]; gcongr; rw [toBonds,Finset.card_subtype,sz,← Nat.cast_pow]
      exact Nat.cast_le.mpr ((Finset.card_filter_le ..).trans (by
        rw [Finset.sym2_eq_image,pow_two,← Finset.card_product];exact Finset.card_image_le))
    _ = _ := by ring
private def active (L : ℕ) (S : Finset Bond) := S.filter (fun e => bondRate L e = entryJ L)
private def mask (S : Finset Bond) (ω : Config) := extend S (S.restrict ω)
private theorem projector (S : Finset Bond) : Measurable (mask S) := by
  refine measurable_pi_iff.mpr fun e => ?_; by_cases h : e ∈ S
  · simpa [mask,extend,h,Finset.restrict] using (measurable_pi_apply (X := fun _ : Bond => Bool) e)
  simp only [mask,extend,h,dite_false]; exact measurable_const

private theorem obs_limit {ι : Type} {l : Filter ι} {v : ι → ℝ≥0} {q g : Config} {f : ι → Config}
    (hg : g ≤ q) (hf : ∀ᶠ i in l, f i ≤ q) (ha : ∀ e, ∀ᶠ i in l, f i e = g e)
    (hfin : (cluster q 0).Finite) {k : ℝ≥0 → Block → Site → Site → ℝ}
    (hk : ∀ U a c, Tendsto (fun i => k (v i) U a c) l (𝓝 (k β U a c))) (φ : ℕ → ℝ) :
    Tendsto (fun i => obs (k (v i)) φ (f i)) l (𝓝 (obs (k β) φ g)) := by
  have h : Tendsto (fun i => obs (k (v i)) φ g) l (𝓝 (obs (k β) φ g)) := by
    obtain ⟨U,hu⟩ := (hfin.subset (cluster_mono hg 0)).exists_finset_coe; simp only [obs,weighted,← hu,finLift_coe]
    exact (tendsto_finsetSum _ (fun a _ => tendsto_finsetSum _ (fun c _ =>
      (hk U a c).mul_const _))).div_const _
  refine h.congr' ?_; filter_upwards [hf,eventually_agree hfin ha] with i hi ha'; exact (obs_eq hi hg ha' _ _).symm
private theorem jumps_limit {ι : Type} {l : Filter ι} {v : ι → ℝ≥0} {q g : Config} {f : ι → Config}
    (hg : g ≤ q) (hf : ∀ᶠ i in l, f i ≤ q) (ha : ∀ e, ∀ᶠ i in l, f i e = g e)
    (hfin : (cluster q 0).Finite) {k : ℝ≥0 → Block → Site → Site → ℝ}
    (hk : ∀ U a c, Tendsto (fun i => k (v i) U a c) l (𝓝 (k β U a c))) (φ : ℕ → ℝ) :
    Tendsto (fun i => jumps (obs (k (v i)) φ) (f i)) l (𝓝 (jumps (obs (k β) φ) g)) := by
  obtain ⟨U,hu⟩ := hfin.exists_finset_coe; rw [jumps_eq hg hu.symm]
  refine Tendsto.congr' (f₁ := fun i => ∑ e ∈ toBonds U.sym2, jump (obs (k (v i)) φ) (f i) e)
    (hf.mono fun i hi => (jumps_eq hi hu.symm _ _).symm) (tendsto_finsetSum _ fun e _ => ?_)
  have hl := obs_limit hg hf ha hfin hk φ
  have hr := obs_limit (f := fun i => Function.update (f i) e false) ((update_le g e).trans hg) (hf.mono fun i hi => (update_le _ _).trans hi)
    (fun d => (ha d).mono fun i hi => by by_cases h : d = e <;> simp [h, hi]) hfin hk φ
  by_cases h : g e = true
  · rw [jump, ite_eq_left h]
    exact (hl.sub hr).congr' ((ha e).mono fun i hi => by simp [jump,hi,h])
  simp only [jump, h]; exact tendsto_const_nhds.congr' ((ha e).mono fun i hi => by simp [hi,h])

-- The common threshold coupling stabilizes each bond as the finite set increases.
private theorem cut_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {v : ι → ℝ≥0} {S : ι → Finset Bond} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : β ≤ t)
    (hv : Tendsto v l (𝓝 β)) (hvt : ∀ᶠ i in l, v i ≤ t) (hs : Tendsto S l atTop)
    (F : ℝ≥0 → Config → ℝ) (hm : ∀ b, Measurable (F b)) (C : ℝ) (k : ℕ)
    (hb : ∀ᶠ i in l, ∀ q f : Config, f ≤ q → ∀ U : Block, cluster q 0 = ↑U → ‖F (v i) f‖ ≤ sz U ^ k * C)
    (hc : ∀ q g : Config, ∀ f : ι → Config, g ≤ q → (∀ᶠ i in l, f i ≤ q) → (∀ e, ∀ᶠ i in l, f i e = g e) → (cluster q 0).Finite →
      Tendsto (fun i => F (v i) (f i)) l (𝓝 (F β g))) :
    Tendsto (fun i => ∫ ω, F (v i) (mask (active L (S i)) ω) ∂percolationMeasure L (v i)) l (𝓝 (∫ ω, F β ω ∂percolationMeasure L β)) := by
  have he (b : ℝ≥0) (B : Config → ℝ) (h : Measurable B) :
      (∫ ω, B ω ∂percolationMeasure L b) = ∫ u, B (threshold L b u) ∂clockLaw := by
    rw [← (threshold_law L b).map_eq]; exact integral_map (threshold_law L b).measurable.aemeasurable h.aestronglyMeasurable
  simp_rw [he β _ (hm β),fun i => he (v i) (fun ω => F (v i) (mask (active L (S i)) ω)) ((hm (v i)).comp (projector (active L (S i))))]
  have hq (u : Clocks) : ∀ᶠ i in l,
      mask (active L (S i)) (threshold L (v i) u) ≤ threshold L t u := by
    filter_upwards [hvt] with i hi e; simp only [mask,extend]; split
    · exact threshold_mono L hi u e
    exact Bool.false_le _
  have ha := (threshold_law L t).quasiMeasurePreserving.ae (Auxiliary45.ae_all_clusters_finite ht)
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ((cluster (threshold L t u) 0).encard : ℝ≥0∞).toReal ^ k * C)
  · exact Eventually.of_forall fun i =>
      ((hm _).comp ((projector _).comp (threshold_law L _).measurable)).aestronglyMeasurable
  · filter_upwards [hb,hvt] with i hi hi'
    filter_upwards [ha] with u hu; obtain ⟨U,hU⟩ := (hu 0).exists_finset_coe
    have hle : mask (active L (S i)) (threshold L (v i) u) ≤ threshold L t u := by
      intro e; simp only [mask,extend]; split
      · exact threshold_mono L hi' u e
      exact Bool.false_le _
    simpa [← hU, sz] using hi _ _ hle U hU.symm
  · have h := integrable_toReal_of_lintegral_ne_top (measurable_encard_cluster.pow_const k).aemeasurable (volumeMoment_lt_top ht k).ne
    simpa [Function.comp_def] using ((threshold_law L t).integrable_comp_of_integrable h).mul_const C
  · have hr : ∀ᵐ ω ∂percolationMeasure L β, ∀ e, bondRate L e ≠ entryJ L → ω e = false := by
      rw [ae_all_iff]; intro e; rw [ae_all_iff]; exact Auxiliary631.ae_closed_of_rate_ne e
    filter_upwards [ha, clocks_ne L β, (threshold_law L β).quasiMeasurePreserving.ae hr] with u hu hn hr
    refine hc _ _ _ (threshold_mono L hbt u) (hq u) (fun e => ?_) (hu 0)
    filter_upwards [hs.eventually (eventually_ge_atTop {e}),threshold_stable hv L (hn e)] with i hi hi'
    have he : e ∈ S i := hi (Finset.mem_singleton_self _)
    by_cases h : bondRate L e = entryJ L <;> simp [mask,extend,active,he,h,Finset.restrict,hi',hr e]
private theorem dClock_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {v : ι → ℝ≥0} {t : ℝ≥0} (hL : 1 ≤ L)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : β ≤ t)
    (hv : Tendsto v l (𝓝 β)) (hvt : ∀ᶠ i in l, v i ≤ t) (U : Block) (a c : Site) :
    Tendsto (fun i => dClock L (v i) U a c) l (𝓝 (dClock L β U a c)) := by
  let H := fun b => dF L b U {a} {c} (fourierVolume 0) (fourierVolume 0)
  suffices Tendsto (fun i => H (v i)) l (𝓝 (H β)) from (Complex.continuous_re.tendsto _).comp this
  have h := vdF (l := l ×ˢ (atTop : Filter (Finset Block))) hL ht hbt
    (hv.comp tendsto_fst) (tendsto_fst.eventually hvt) tendsto_snd U {a} {c} (vs 0) (vs 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_; obtain ⟨s,hs,r,hr,hsr⟩ := Filter.mem_prod_iff.mp (Metric.tendsto_nhds.mp h (ε/2) (half_pos hε))
  filter_upwards [hs,hvt] with i hi hi'
  have hi'' := vdF (l := atTop) (v := fun _ : Finset Block => v i) hL ht hi'
    tendsto_const_nhds (Eventually.of_forall fun _ => hi') tendsto_id U {a} {c} (vs 0) (vs 0)
  obtain ⟨X,hX,hX'⟩ := ((Metric.tendsto_nhds.mp hi'' (ε/2) (half_pos hε)).and hr).exists; rw [dist_comm] at hX
  have hY := hsr (show (i,X) ∈ s ×ˢ r from ⟨hi,hX'⟩); exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hX hY).trans_eq (add_halves ε))
private abbrev valK (L : ℕ) (b : ℝ≥0) (U : Block) := clockDeficit L b U 1 1
private def rate (L : ℕ) (φ : ℕ → ℝ) (b : ℝ≥0) := obs (dClock L b) φ + switchingFactor L b • jumps (obs (valK L b) φ)
private theorem obs_deriv (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ) (ω : Config) :
    HasDerivAt (fun x : ℝ => obs (valK L x.toNNReal) φ ω) (obs (dClock L β) φ ω) (β : ℝ) := by
  by_cases h : (cluster ω 0).Finite
  · obtain ⟨U,hu⟩ := h.exists_finset_coe
    simp only [obs,weighted,← hu,finLift_coe]
    exact (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun c _ =>
      (deficit_derivative hL hp hb U a c).mul_const _).div_const _
  simp [obs,weighted,finLift,h,hasDerivAt_const]
private theorem valK_bound (hL : 1 ≤ L) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hbt : β ≤ t) (U : Block) (a c : Site) : |valK L β U a c| ≤ cap L t := by
  rw [abs_of_nonneg (Auxiliary631.clockDeficit_nonneg (subcrit hbt ht) U a c)]; exact Auxiliary671.deficit_bound hL hbt ht U 1 1 a c

private theorem rate_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {v : ι → ℝ≥0} {S : ι → Finset Bond} {t : ℝ≥0}
    (hL : 1 ≤ L) (hp : 0 < β) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : β ≤ t)
    (hv : Tendsto v l (𝓝 β)) (hvt : ∀ᶠ i in l, v i ≤ t) (hs : Tendsto S l atTop)
    {φ : ℕ → ℝ} {D : ℝ} (hφ : ∀ n, |φ n| ≤ D) :
    Tendsto (fun i => ∫ ω, rate L φ (v i) (mask (active L (S i)) ω) ∂percolationMeasure L (v i)) l
      (𝓝 (∫ ω, rate L φ β ω ∂percolationMeasure L β)) := by
  let B := (12 * M L t 1 + 1) * M L t 1 * M L t 2
  have hB : 0 ≤ B := by have := mp L t 1; have := mp L t 2; unfold B; positivity
  have hD := (abs_nonneg _).trans (hφ 0)
  have ha : Tendsto (fun i => switchingFactor L (v i)) l (𝓝 (switchingFactor L β)) :=
    tendsto_const_nhds.div (((((NNReal.continuous_coe.tendsto _).comp hv).mul_const (entryJ L)).rexp).sub_const _)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hp) (entryJ_pos hL)))).ne'
  let A := ‖switchingFactor L β‖ + 1
  refine cut_limit ht hbt hv hvt hs (rate L φ) (fun b => (obs_meas ..).add
    ((jumps_meas (obs_meas ..)).const_smul _)) (B * D + A * (2 * cap L t * D)) 3 ?_ ?_
  · filter_upwards [hvt,ha.norm.eventually (gt_mem_nhds (show ‖switchingFactor L β‖ < A by
      unfold A; linarith))] with i hi hi' q f hf U hu
    have h1 : 1 ≤ sz U := by
      exact_mod_cast Finset.card_pos.mpr (show U.Nonempty from ⟨0, by rw [← Finset.mem_coe,← hu];exact mem_cluster_self ..⟩)
    rw [rate,Pi.add_apply,Pi.smul_apply,mul_add,mul_left_comm _ A]
    refine (norm_add_le ..).trans (add_le_add ((obs_bound hf hu hB hD (dClock_bound hL ht hi) hφ).trans
        (mul_le_mul_of_nonneg_right (le_self_pow₀ h1 (by decide)) (mul_nonneg hB hD))) ?_)
    rw [norm_smul]
    exact mul_le_mul hi'.le (jumps_bound hf hu (cap_nonneg ..) hD (valK_bound hL ht hi) hφ) (norm_nonneg _) ((norm_nonneg _).trans hi'.le)
  · intro q g f hg hf hh hfin
    exact (obs_limit hg hf hh hfin (dClock_limit hL ht hbt hv hvt) φ).add (ha.smul
      (jumps_limit hg hf hh hfin (k := valK L) (v := v) (β := β) (fun U a c =>
        (deficit_continuous ht U 1 1 a c β hbt).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hv,hvt⟩)) φ))
private theorem average (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} {D : ℝ} (hφ : ∀ n, |φ n| ≤ D) :
    (∫ n, φ n ∂clockMuH L β) = ∫ ω, obs (valK L β) φ ω ∂percolationMeasure L β := by
  let K := fun (F : Block) (_ : Finset Bond) (a c : Site) (N : ℕ) =>
    ENNReal.ofReal (valK L β F a c) • Measure.dirac (F,N)
  have he := Auxiliary884.seedIntegral K hb (C := ENNReal.ofReal (cap L β)) ENNReal.ofReal_ne_top
    (fun F _ a c _ => by simpa [K] using Auxiliary629.deficit_bound hb F a c)
    (fun p => (φ p.2 : ℂ)) (measurable_of_countable _) (D := D) (fun p => by simpa using hφ p.2)
    (fun F a c N => ((valK L β F a c * φ N : ℝ) : ℂ)) (fun F E a c N => by
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (Auxiliary631.clockDeficit_nonneg hb ..)]; simp [Complex.real_smul])
  rw [clockMuH,integral_map measurable_snd.aemeasurable (measurable_of_countable _).aestronglyMeasurable]; apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]; refine he.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
  simp only [obs,weighted,finLift]; split <;> simp

-- Pass both the expectations and the derivatives to the lattice.
private theorem scalar_derivative (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    HasDerivAt (fun b : ℝ => ∫ N, φ N ∂clockMuH L b.toNNReal) (∫ ω, rate L φ β ω ∂percolationMeasure L β) (β : ℝ) := by
  obtain ⟨D,hD'⟩ := hφ; have hd (n) : |φ n| ≤ D := hD' (Set.mem_range_self n); obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hbt' : (β : ℝ) < t := by exact_mod_cast hbt
  have h₀ := NNReal.coe_pos.mpr hp; let I := Ioo 0 (t : ℝ)
  have hh (x : ℝ) (hx : x ∈ I) : x.toNNReal ≤ t := by
    simpa using Real.toNNReal_le_toNNReal (show x < (t : ℝ) from hx.2).le
  let B (f : ℝ≥0 → Config → ℝ) (S : Finset Bond) (x : ℝ) :=
    ∫ ω, f x.toNNReal (mask (active L S) ω) ∂percolationMeasure L x.toNNReal
  refine HasDerivWithinAt.hasDerivAt (s := I) ?_ (Ioo_mem_nhds h₀ hbt')
  refine Auxiliary836.derivative_limit (l := atTop) I (convex_Ioo ..) _ ⟨h₀,hbt'⟩ (B (fun b => obs (valK L b) φ)) (B (rate L φ)) _ _ ?_ ?_ ?_
  · intro S x hx
    have hp' := Real.toNNReal_pos.mpr (show 0 < x from hx.1)
    have h := finite_derivative hL hp' (active L S) (fun _ he => (Finset.mem_filter.mp he).2)
      (fun x => obs (valK L x.toNNReal) φ) (fun x => obs (dClock L x.toNNReal) φ)
      (by simpa only [Real.toNNReal_coe] using obs_deriv hL hp' (subcrit (hh x hx) ht) φ)
    rw [Real.coe_toNNReal _ hx.1.le] at h; exact h.hasDerivWithinAt
  · intro x hx
    have hxt := hh x hx; rw [average (subcrit hxt ht) hd]
    refine cut_limit ht hxt (v := fun _ => x.toNNReal) tendsto_const_nhds (Eventually.of_forall fun _ => hxt) tendsto_id (fun b => obs (valK L b) φ)
      (fun _ => obs_meas ..) (cap L t * D) 1 ?_ ?_
    · exact Eventually.of_forall fun _ _ _ hf _ hu => by
        rw [pow_one]; exact obs_bound hf hu (cap_nonneg ..) ((abs_nonneg _).trans (hd 0)) (valK_bound hL ht hxt) hd
    · exact fun _ _ _ hg hf ha hfin => obs_limit hg hf ha hfin
        (v := fun _ => x.toNNReal) (k := valK L) (β := x.toNNReal) (fun _ _ _ => tendsto_const_nhds) φ
  · have hv : Tendsto (fun i : Finset Bond × ℝ => i.2.toNNReal) (atTop ×ˢ 𝓝[I] (β:ℝ)) (𝓝 β) := by
      simpa [Function.comp_def] using (continuous_real_toNNReal.tendsto (β:ℝ)).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
    exact rate_limit hL hp ht (show β < t by exact_mod_cast hbt).le hv
      (tendsto_snd.eventually (Eventually.mono self_mem_nhdsWithin hh)) tendsto_fst hd

-- Center the exterior growth rate. Its two error terms are charged to the first part of rhoH.
private def sig (L : ℕ) (b : ℝ≥0) (U X : Block) := (offAttachMoment L b U X 1).toReal - flowG L b * chiReal L b * X.card
private theorem off_t (hb : (β : ℝ≥0∞) < criticalIntensity L) (U X : Block) :
    T L β (U ∪ X) X (fourierVolume 0) = ((offAttachMoment L β U X 1).toReal : ℂ) := by
  rw [siteT hb _ _ _ (fun x _ => lint hb zero_le_one (k := 1) (fun Y => by simpa using vs 0 Y) _ _), sites_tsum _ _ _ _ (by intro x hx; simp [hx])]
  erw [offAttachMoment, ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (om hb _ _).ne),Complex.ofReal_tsum]
  exact tsum_congr fun x => by simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg ..),fourier_mean hb]
private theorem sig_le (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U X : Block) :
    |sig L β U X| ≤ clockSigmaOne L β U X ∧ clockSigmaOne L β U X ≤ (2 * M L β 1 + |flowG L β * chiReal L β|) * sz X := by
  have h := Auxiliary49.attachMoment_le hL β X 1; have hf := ENNReal.mul_ne_top (ENNReal.natCast_ne_top X.card) (volumeMoment_lt_top hb 1).ne
  have h1 := ENNReal.toReal_mono hf h; rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at h1
  have h2 : (offAttachMoment L β U X 1).toReal ≤ (attachMoment L β X 1).toReal := by
    apply ENNReal.toReal_mono (ne_top_of_le_ne_top hf h)
    let e : {x : Site // x ∉ U ∪ X} → {x : Site // x ∉ X} :=
      fun x => ⟨x, fun hx => x.2 (Finset.mem_union_right _ hx)⟩
    refine le_trans ?_ (tsum_comp_le_tsum_of_injective
      (show Function.Injective e from fun _ _ h => Subtype.ext (congrArg (fun z : {x : Site // x ∉ X} => z.val) h))
      (fun x => ENNReal.ofReal (attachWeight L X x) * offMoment L β X 1 x))
    exact tsum_le_tsum fun x => mul_le_mul' le_rfl (by have H := Auxiliary558.offMoment_union_le L β X U 1 x; rw [Finset.union_comm X] at H;exact H)
  unfold sig clockSigmaOne sz M; dsimp only; have hi := abs_sub ((attachMoment L β X 1).toReal) (flowG L β * chiReal L β * X.card)
  rw [abs_of_nonneg ENNReal.toReal_nonneg,abs_mul _ (X.card : ℝ),abs_of_nonneg (Nat.cast_nonneg X.card : (0:ℝ) ≤ _)] at hi; constructor
  · exact abs_le.mpr ⟨by linarith [neg_le_abs ((attachMoment L β X 1).toReal -
      flowG L β * chiReal L β * X.card)], by linarith [le_abs_self ((attachMoment L β X 1).toReal -
      flowG L β * chiReal L β * X.card)]⟩
  linarith [show 0 ≤ (offAttachMoment L β U X 1).toReal from ENNReal.toReal_nonneg]
private def charge (L : ℕ) (b : ℝ≥0) (U : Block) (f : Block → ℝ) (a c : Site) := F18.contactSum L U a c fun x y => ∫ ω, finLift (fun X => f X *
    momentDeletionIncrement L b U X 1 y) (clusterOff U ω x) ∂percolationMeasure L b
private theorem F_charge (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Block) (a c : Site) (f : Block → ℝ) {D : ℝ} (hd : 0 ≤ D) (hf : ∀ X, |f X| ≤ D * sz X) :
    F L β U {a} {c} (fun X => (f X : ℂ)) (fourierVolume 0) = (charge L β U f a c : ℂ) := by
  rw [expose hb U _ _ 0 hd (fun X => by simpa using hf X)]
  rw [sites_tsum L U {a} _ (fun x hx => by simp [hx])]
  unfold charge F18.contactSum; rw [Complex.ofReal_tsum]; refine tsum_congr fun x => ?_
  rw [sites_tsum L U {c} _ (fun y hy => by simp [hy]), Complex.ofReal_tsum]
  refine tsum_congr fun y => ?_; simp only [attachWeight, Finset.sum_singleton, Complex.ofReal_mul, ← integral_complex_ofReal]; congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_); simp only [I,finLift,del_zero hb]; split <;> simp
private def cost (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) :=
  let f := fun A y => clockSigmaOne L b U A * momentDeletionIncrement L b U A 1 y
  F18.rootErrors L b U a c f f
private theorem expand (L : ℕ) (U : Block) (a c : Site) (f : Site → Site → ℝ) :
    F18.contactSum L U a c f = ∑ x ∈ neighbors L U a, ∑ y ∈ neighbors L U c, interaction L (x.val - a) * interaction L (y.val - c) * f x y := by
  rw [F18.contactSum,tsum_eq_sum (s := neighbors L U a) (by intro x hx; simp [interaction_zero hx])]
  exact Finset.sum_congr rfl fun x _ => tsum_eq_sum fun y hy => by simp [interaction_zero hy]

private theorem cost_bounds (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (a c : Site) :
    let D := 2 * M L β 1 + |flowG L β * chiReal L β|
    let r := charge L β U (sig L β U)
    |r a c + r c a| ≤ cost L β U a c ∧ cost L β U a c ≤ 2 * D * cap L β := by
  intro D r
  have hD : 0 ≤ D := by unfold D; have := mp L β 1; positivity
  let f (s : Block → ℝ) (x y : Site) (ω : Config) :=
    finLift (fun X => s X * momentDeletionIncrement L β U X 1 y) (clusterOff U ω x)
  let z := clockSigmaOne L β U; have hz (X) : 0 ≤ z X := (abs_nonneg _).trans (sig_le hL hb U X).1
  have hm (X y) : 0 ≤ momentDeletionIncrement L β U X 1 y := sub_nonneg.mpr (ENNReal.toReal_mono (om hb U y).ne (Auxiliary558.offMoment_union_le ..))
  have hi (x y) : Integrable (f z x y) (percolationMeasure L β) := by
    have hM := mp L β 1; refine lint hb (C := D * M L β 1) (k := 1) (by positivity) (fun X => ?_) _ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hz X) (hm ..)),pow_one,mul_right_comm]
    exact mul_le_mul (sig_le hL hb U X).2 ((sub_le_self _ ENNReal.toReal_nonneg).trans
      (ENNReal.toReal_mono (volumeMoment_lt_top hb _).ne (offMoment_bound le_rfl U 1 y))) (hm ..)
      (mul_nonneg hD (Nat.cast_nonneg _))
  have he (x y) : ‖∫ ω, f (sig L β U) x y ω ∂percolationMeasure L β‖ ≤
      ∫ ω, f z x y ω ∂percolationMeasure L β := by
    refine norm_integral_le_of_norm_le (hi x y) (ae_of_all _ fun ω => ?_); unfold f finLift; split
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hm ..)]
      exact mul_le_mul_of_nonneg_right (sig_le hL hb ..).1 (hm ..)
    simp
  have hub (x y) : (∫ ω, f z x y ω ∂percolationMeasure L β) ≤ D * cap L β := by
    have ho := exterior_deficit_by_root_exposure_of_inputs cluster_conditioning_indep L β hb U x y 1 0
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Auxiliary631.deficit_le hb U x y) hD); erw [ho.2.2.2.2.1, ← integral_const_mul]
    refine integral_mono (hi x y) (ho.2.1.const_mul _) fun ω => ?_; unfold f finLift; split
    · rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (sig_le hL hb ..).2 (hm ..)
    simp
  have eq (x y) : (∫ ω, f z x y ω + f z y x ω ∂percolationMeasure L β) =
      (∫ ω, f z x y ω ∂percolationMeasure L β) + ∫ ω, f z y x ω ∂percolationMeasure L β :=
    integral_add (hi ..) (hi ..)
  change _ ≤ F18.contactSum L U a c (fun x y => ∫ ω, f z x y ω + f z y x ω ∂percolationMeasure L β) ∧
    F18.contactSum L U a c (fun x y => ∫ ω, f z x y ω + f z y x ω ∂percolationMeasure L β) ≤ _
  simp only [r,charge,expand,eq]; constructor
  · rw [Finset.sum_comm (s := neighbors L U c),← Finset.sum_add_distrib,← Real.norm_eq_abs]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun x _ => ?_); rw [← Finset.sum_add_distrib]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [mul_comm (interaction L (y.val-c)) (interaction L (x.val-a)), ← mul_add,norm_mul,
      Real.norm_of_nonneg (mul_nonneg (Bridge.interaction_nonneg ..) (Bridge.interaction_nonneg ..))]
    exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add (he ..) (he ..)))
      (mul_nonneg (Bridge.interaction_nonneg ..) (Bridge.interaction_nonneg ..))
  · refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (add_le_add (hub ..) (hub ..)) (mul_nonneg (Bridge.interaction_nonneg ..) (Bridge.interaction_nonneg ..))) ?_
    simp_rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul]
    have h := mul_le_of_le_one_left (Finset.sum_nonneg (s := neighbors L U c)
      (fun x _ => Bridge.interaction_nonneg L (x.val-c))) (row_le_one L hL U a)
    exact (mul_le_of_le_one_left (by have := cap_nonneg L β; positivity)
      (h.trans (row_le_one L hL U c))).trans_eq (by ring)
private theorem F_sum (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U A : Block) (c : Site) :
    F L β U A {c} (fourierVolume 0) (fourierVolume 0) = ((∑ a ∈ A, valK L β U a c : ℝ) : ℂ) := by
  have hm := mp L β 1; simp only [Complex.ofReal_sum,valK,← F_eq hb]
  have hs (a : Site) (_ : a ∈ A) := (series hL hb le_rfl U {a} (by unfold sz; positivity)
    (test_b hL hb le_rfl U {c} (vs 0) (vs 0))).1
  refine (HasSum.congr_fun (hasSum_sum hs) ?_).tsum_eq; intro X
  simp only [q,ws L A X,ws L {_} X,wsum L X,Finset.sum_singleton, Complex.ofReal_mul,Complex.ofReal_sum,← Finset.sum_mul,← Finset.mul_sum]
private def app (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) := (T L b U {a} fun X => ((∑ y ∈ X, valK L b (U ∪ X) y c : ℝ) : ℂ)).re
private def src (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) := (Auxiliary884.sourceWeight L (fun _ => 1) b U a c).re

-- Separate the fixed-seed derivative into growth, cycle source, error and the two append terms.
private theorem dClock_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (a c : Site) :
    let r := charge L β U (sig L β U)
    dClock L β U a c = 2 * flowG L β * chiReal L β * valK L β U a c + src L β U c a + (r a c + r c a) + (app L β U a c + app L β U c a) := by
  intro r; let G := flowG L β * chiReal L β; let v := fourierVolume (0 : Space)
  have hadd (X Y : Block) (h : Disjoint X Y) : v (X ∪ Y) = v X + v Y := by
    simp [v,fourierVolume_zero,Finset.card_union_of_disjoint h]
  have hr : remTest L β U (G : ℂ) v = fun X => (sig L β U X : ℂ) := by
    funext X; simp [remTest,v,off_t hb,fourierVolume_zero,sig,G]
  have hm := mp L β 1
  have hs (X) : |sig L β U X| ≤ (2*M L β 1 + |G|)*sz X := (sig_le hL hb U X).1.trans (sig_le hL hb U X).2
  have hc : cyc L β U {c} {a} v v = Auxiliary884.sourceWeight L (fun _ => 1) β U c a := by
    unfold cyc Auxiliary884.sourceWeight; congr 1; funext X; simp only [T,← tsum_mul_left]; refine tsum_congr fun Y => ?_
    simp [Auxiliary884.pairMark,v,fourierVolume_zero];ring
  have hflip : valK L β U c a = valK L β U a c := by
    apply Complex.ofReal_injective; simp only [valK,← F_eq hb];exact flipF hL hb _ _ _ (vs 0) (vs 0)
  unfold dClock dF
  rw [splitGen hL hb U _ _ (G : ℂ) (vs 0) (vs 0) hadd, splitGen hL hb U {c} {a} (G : ℂ) (vs 0) (vs 0) hadd]
  simp only [show fourierVolume 0 = v from rfl]; rw [hr,hc]
  simp only [v,F_charge hb _ _ _ _ (by positivity) hs, F_sum hL hb,Finset.sum_singleton,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re]
  unfold app src r G; rw [hflip]; ring
private theorem src_real (L : ℕ) (b : ℝ≥0) (U : Block) (a c : Site) : (src L b U a c : ℂ) = Auxiliary884.sourceWeight L (fun _ => 1) b U a c := by
  apply Complex.conj_eq_iff_re.mp; simp [Auxiliary884.sourceWeight,T, Auxiliary884.pairMark, Complex.conj_tsum]

private theorem src_avg (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} {D : ℝ} (hφ : ∀ n, |φ n| ≤ D) :
    cycleUnitU L β 3 * clockCycleSource L β φ = ∫ ω, obs (src L β) φ ω ∂percolationMeasure L β := by
  have he := Auxiliary884.rawIntegral hL hb (f := fun _ => 1) (fun _ => by simp) (φ := fun n => (φ n : ℂ)) (D := D) (fun n => by simpa using hφ n)
  have hu : 0 < cycleUnitU L β 3 := by
    unfold cycleUnitU; have := flowLambda_pos hL (NNReal.coe_pos.mpr hp) (by simpa using hb)
    have := Auxiliary243.flowG_pos hL hb; have : 0 < chiReal L β := chiReal_pos (by simpa using hb)
    positivity
  rw [clockCycleSource,Auxiliary884.source_measure,integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hu).le,smul_eq_mul,mul_inv_cancel_left₀ hu.ne']
  apply Complex.ofReal_injective; rw [← integral_complex_ofReal,← integral_complex_ofReal]; simp only [one_mul] at he
  refine he.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)); simp only [obs,weighted,finLift]; split <;> simp [src_real,mul_comm]

private theorem pos_average (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} (hi : Integrable φ (clockMuH L β)) (hp : ∀ n, 0 ≤ φ n) :
    Integrable (obs (valK L β) φ) (percolationMeasure L β) ∧ (∫ n, φ n ∂clockMuH L β) = ∫ ω, obs (valK L β) φ ω ∂percolationMeasure L β := by
  let W := fun F a c => ENNReal.ofReal (valK L β F a c)
  have he : (∫⁻ n, ENNReal.ofReal (φ n) ∂clockMuH L β) =
      ∫⁻ ω, ENNReal.ofReal (obs (valK L β) φ ω) ∂percolationMeasure L β := by
    rw [clockMuH,lintegral_map (measurable_of_countable _) measurable_snd]
    refine (seed_lintegral hb Prod.mk W (fun p => ENNReal.ofReal (φ p.2)) (fun _ => ENNReal.ofReal_ne_top)).trans (lintegral_congr_ae ?_)
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw; obtain ⟨U,hU⟩ := (hw 0).exists_finset_coe
    rw [obs,weighted,← hU,finLift_coe,finLift_coe,ENNReal.ofReal_div_of_pos]
    · simp [seedValue,W, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg
        (fun _ _ => mul_nonneg (Auxiliary631.clockDeficit_nonneg hb ..) (hp _))),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (Auxiliary631.clockDeficit_nonneg hb ..) (hp _)),
        ENNReal.ofReal_mul (Auxiliary631.clockDeficit_nonneg hb ..),valK]
    · have hu : U.Nonempty := ⟨0,by rw [← Finset.mem_coe,hU];exact mem_cluster_self ..⟩
      simpa using hu.card_pos
  have hn (ω : Config) : 0 ≤ obs (valK L β) φ ω := by
    simp only [obs,weighted,finLift]; refine div_nonneg ?_ ENNReal.toReal_nonneg; split
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Auxiliary631.clockDeficit_nonneg hb ..) (hp _)
    exact le_rfl
  have hm := (obs_meas (valK L β) φ).aestronglyMeasurable (μ := percolationMeasure L β); refine ⟨⟨hm,?_⟩,?_⟩
  · simpa only [HasFiniteIntegral,Real.eNorm_of_nonneg (hn _), ← he,Real.eNorm_of_nonneg (hp _)] using hi.2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hi.1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm, he]

-- The clock step can grow linearly even when the original test is bounded.
private theorem signed_average (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} (hi : Integrable φ (clockMuH L β)) :
    Integrable (obs (valK L β) φ) (percolationMeasure L β) ∧ (∫ n, φ n ∂clockMuH L β) = ∫ ω, obs (valK L β) φ ω ∂percolationMeasure L β := by
  have h1 := pos_average hb hi.pos_part (fun _ => le_max_right ..); have h2 := pos_average hb hi.neg.pos_part (fun _ => le_max_right ..)
  have h (x : ℝ) : max x 0 - max (-x) 0 = x := by grind
  have he : obs (valK L β) (fun n => max (φ n) 0) - obs (valK L β) (fun n => max (-φ n) 0)
      = obs (valK L β) φ := by
    ext ω; simp only [Pi.sub_apply,obs,weighted,← sub_div,finLift]; split <;> simp [← Finset.sum_sub_distrib,← mul_sub,h]
  have H := h1.1.sub h2.1; rw [← he]; refine ⟨H,?_⟩; simp only [Pi.sub_apply]
  erw [integral_sub h1.1 h2.1,← h1.2,← h2.2,← integral_sub hi.pos_part hi.neg.pos_part]; simp [h]

-- Re-root the contribution after cutting a single bond and count its position.
open Function Auxiliary631
private def near (A : Block) (e : Bond) := Classical.epsilon (fun u => u ∈ A ∧ u ∈ e.val)
private theorem near_eq {A : Block} {e : Bond} {u v : Site} (h : e.val = s(u,v)) (hu : u ∈ A) (hv : v ∉ A) : near A e = u := by
  have h' : near A e ∈ A ∧ near A e ∈ e.val := Classical.epsilon_spec (p := fun x => x ∈ A ∧ x ∈ e.val) ⟨u,hu,h.symm ▸ Sym2.mem_mk_left ..⟩
  rw [h,Sym2.mem_iff] at h'; exact h'.2.resolve_right fun he => hv (he ▸ h'.1)
private theorem cut_ends {ω : Config} {e : Bond} {b c : Site} (he : e ∈ pivotalBonds ω b c) :
    ∃ u v, e.val = s(u,v) ∧ u ∈ cluster (update ω e false) b ∧ v ∉ cluster (update ω e false) b := by
  obtain ⟨⟨x,y⟩,h⟩ := Quot.exists_rep e.val; have hxy : e.val = s(x,y) := h.symm
  obtain ⟨hor,hc⟩ := (cluster_remove_cases hxy b he.2.1).resolve_left he.2.2
  have hn (hx : x ∈ cluster (update ω e false) b) (hy : y ∈ cluster (update ω e false) b) : False :=
    he.2.2 (hc.elim (fun h => hx.trans h) (fun h => hy.trans h))
  exact hor.elim (fun hx => ⟨x,y,hxy,hx,hn hx⟩) fun hy => ⟨y,x,hxy.trans (Sym2.eq_swap ..),hy,fun hx => hn hx hy⟩

-- The pivotals from the root to the near endpoint are exactly the earlier pivotals on the path.
private theorem gap_set {ω : Config} {b c : Site} (p : (openGraph ω).Walk b c) (hp : p.IsPath)
    {e : Bond} (he : e ∈ pivotalBonds ω b c) {A : Block} (hA : cluster (update ω e false) b = ↑A) (d : Bond) :
    d ∈ pivotalBonds (update ω e false) b (near A e) ↔ d ∈ pivotalBonds ω b c ∧ p.edges.idxOf d.val < p.edges.idxOf e.val := by
  obtain ⟨u,v,h,hu,hv⟩ := cut_ends he; rw [near_eq h (show u ∈ (A : Set Site) from hA ▸ hu) (show v ∉ (A : Set Site) from hA ▸ hv)]
  have key (hd : d ∈ pivotalBonds ω b c) (hne : e ≠ d) := (Auxiliary21.key ω d p hp.isTrail.edges_nodup (SimpleGraph.Reachable.refl _) (Auxiliary21.not_reach hd)).2
      _ (Auxiliary21.mem_edges p he) (fun h => hne (Subtype.ext h))
  have hm : u ∈ e.val := h.symm ▸ Sym2.mem_mk_left ..; have hr := SimpleGraph.reachable_iff_reflTransGen (G := openGraph (update ω d false)) b u
  constructor
  · intro hd
    have hn : e ≠ d := by rintro rfl; simpa using hd.1
    have hs : cluster (update ω d false) b ⊆ cluster (update (update ω e false) d false) b := by
      have ha : ∀ x ∈ e.val, x ∉ cluster (update (update ω e false) d false) b := by
        simp only [h,Sym2.mem_iff]; rintro x (rfl|rfl)
        · exact hd.2.2
        · exact fun hx => hv (cluster_mono (update_le _ _) _ hx)
      have ht := cluster_update_true_subset (Or.inr ha)
      rw [update_comm hn] ; rwa [update_comm hn,update_idem,update_eq_self_iff.mpr (by rw [update_of_ne hn,he.1])] at ht
    have hd' : d ∈ pivotalBonds ω b c := ⟨Bool.le_iff_imp.mp (update_le ω e _) hd.1,he.2.1,
      fun hc => he.2.2 (cluster_mono (update_le _ _) _ (hs hc))⟩
    exact ⟨hd',lt_of_le_of_ne (le_of_not_gt fun hlt => hd.2.2 (hs (hr.mp ((key hd' hn).1 hlt u hm))))
      fun hh => hn (Subtype.ext ((List.idxOf_inj (Auxiliary21.mem_edges p he)).mp hh.symm))⟩
  · rintro ⟨hd,hlt⟩
    have hn : e ≠ d := fun h => by rw [h] at hlt;exact lt_irrefl _ hlt
    exact ⟨(update_of_ne hn.symm _ _).trans hd.1,hu,fun hx => (key hd hn).2 hlt u hm
      (hr.mpr (cluster_mono (update_le_update_iff.mpr ⟨le_rfl,fun j _ => update_le ω e j⟩) _ hx))⟩

-- For a crossing pair subtract the two append contributions at the old distance.
private def gain (φ : ℕ → ℝ) (ω : Config) (e : Bond) (A : Block) (b c : Site) :=
  if c ∈ A then φ (pivotalDist ω b c) else -2 * φ (pivotalDist (update ω e false) b (near A e))
private theorem gap_sum (φ : ℕ → ℝ) {ω : Config} {b c : Site} (hc : c ∈ cluster ω b)
    (A : Bond → Block) (ha : ∀ e, cluster (update ω e false) b = ↑(A e))
    (S : Finset Bond) (hs : ∀ e ∈ S, ω e = true) (ht : ∀ e ∈ pivotalBonds ω b c, e ∈ S) :
    ∑ e ∈ S, (φ (pivotalDist ω b c) - gain φ ω e (A e) b c) = clockGeneratorTest φ (pivotalDist ω b c) := by
  let B := pivotalBonds ω b c; let n := pivotalDist ω b c; let _ := (pivotalBonds_finite hc).fintype
  obtain ⟨p,hp⟩ := ((SimpleGraph.reachable_iff_reflTransGen (G := openGraph ω) b c).2 hc).exists_isPath
  obtain ⟨E,hE⟩ := Auxiliary678.enumerate (n := n) ((Nat.card_eq_fintype_card.symm).trans (Nat.card_coe_set_eq B))
    (fun e : B => p.edges.idxOf e.val.val) (fun e _ h =>
      Subtype.ext (Subtype.ext ((List.idxOf_inj (Auxiliary21.mem_edges p e.property)).mp h)))
  let f (i : Fin n) := (E i).val; have hi : Injective f := Subtype.val_injective.comp E.injective
  have hr (i : Fin n) : pivotalDist (update ω (f i) false) b (near (A (f i)) (f i)) = i := by
    have he : pivotalBonds (update ω (f i) false) b (near (A (f i)) (f i)) = f '' Set.Iio i := by
      ext d; rw [gap_set p hp (E i).property (ha _)]; constructor
      · rintro ⟨hd,hlt⟩
        obtain ⟨j,hj⟩ := E.surjective ⟨d,hd⟩; exact ⟨j,(hE j i).mp (by rw [hj]; exact hlt),congrArg Subtype.val hj⟩
      · rintro ⟨j,hj,rfl⟩;exact ⟨(E j).property,(hE j i).mpr hj⟩
    rw [pivotalDist,he,Set.ncard_image_of_injective _ hi,Set.ncard_Iio,Fin.card_Iio]
  rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (by
    intro e he;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he;exact ht _ (E i).property) (by
      intro e he hn
      have hm : c ∈ A e := by
        by_contra hh
        obtain ⟨i,hi⟩ := E.surjective ⟨e,hs e he,hc,by rw [ha];exact hh⟩
        exact hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩)
      simp [gain,hm]),Finset.sum_image hi.injOn]
  have hn (i : Fin n) : c ∉ A (f i) := fun h => (E i).property.2.2 (by rw [ha]; exact h)
  simp only [gain,ite_eq_right (hn _),hr,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,Fin.sum_univ_eq_sum_range φ,clockGeneratorTest,n]
  ring
private def blk (ω : Config) (x : Site) : Block := if h : (cluster ω x).Finite then h.toFinset else ∅
private theorem blk_eq {ω : Config} {x : Site} (h : (cluster ω x).Finite) : (blk ω x : Set Site) = cluster ω x := by
  simp [blk,h]
private def bonds (ω : Config) (U : Block) := (toBonds U.sym2).filter (fun e => ω e = true)
private def row (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) (e : Bond) (U A : Block) :=
  (∑ b ∈ A, ∑ c ∈ U, valK L β U c b * gain φ ω e A b c) / (A.card : ℝ)
private def addEdge (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) (x : Site) (e : Bond) :=
  if e ∈ bonds ω (blk ω x) then row L β φ ω e (blk ω x) (blk (update ω e false) x) else 0
private theorem blk_shift (z : Site) (ω : Config) (x : Site) : blk (shiftConfig z ω) (x+z) = (blk ω x).image (· + z) := by
  unfold blk;rw [cluster_shiftConfig]; by_cases h : (cluster ω x).Finite
  · rw [dite_eq_left h,dite_eq_left (h.image _),Set.Finite.toFinset_image]
  rw [dite_eq_right h,dite_eq_right (Set.Infinite.image (add_left_injective z).injOn h),Finset.image_empty]

private theorem edge_shift (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (z : Site) (ω : Config) (x : Site) (e : Bond) :
    addEdge L β φ (shiftConfig z ω) (x+z) (bondTranslate z e) = addEdge L β φ ω x e := by
  have hi := add_left_injective z
  have him (u : Site) (A : Block) : u + z ∈ A.image (· + z) ↔ u ∈ A := by simp
  have hm : bondTranslate z e ∈ bonds (shiftConfig z ω) ((blk ω x).image (· + z)) ↔ e ∈ bonds ω (blk ω x) := by
    simp only [bonds,Finset.mem_filter,shiftConfig_apply_bondTranslate,mem_toBonds,Finset.mem_sym2_iff]; refine and_congr ?_ Iff.rfl
    simp only [show (bondTranslate z e).val = Sym2.map (· + z) e.val from rfl,Sym2.mem_map]
    exact ⟨fun h u hu => (him u _).mp (h _ ⟨u,hu,rfl⟩),by rintro h _ ⟨u,hu,rfl⟩;exact Finset.mem_image_of_mem _ (h u hu)⟩
  unfold addEdge;rw [blk_shift,update_shift,blk_shift]; refine if_congr hm ?_ rfl; by_cases hf : (cluster ω x).Finite
  · have hA := blk_eq (hf.subset (cluster_mono (update_le ω e) x))
    simp only [row,Finset.sum_image hi.injOn,Finset.card_image_of_injective _ hi,valK,clockDeficit_translate]; congr 1
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => congrArg (_ * ·) ?_
    have ha : cluster (update ω e false) b = (blk (update ω e false) x : Set Site) :=
      (cluster_eq_of_mem (show b ∈ cluster (update ω e false) x by rw [← hA];exact hb)).trans hA.symm
    simp only [gain,him,Auxiliary678.pivotal_shift,update_shift]; split
    · rfl
    rename_i hn
    have hc' : c ∈ cluster ω b := by
      rw [cluster_eq_of_mem (cluster_mono (update_le ω e) x (show b ∈ cluster (update ω e false) x by rw [← hA];exact hb)),← blk_eq hf];exact hc
    by_cases ho : ω e = true
    · obtain ⟨u,v,he,hu,hv⟩ := cut_ends (show e ∈ pivotalBonds ω b c from ⟨ho,hc',by rw [ha]; exact hn⟩)
      rw [ha] at hu hv
      have h' : (bondTranslate z e).val = s(u+z,v+z) := by change Sym2.map (· + z) e.val = _;rw [he];rfl
      rw [near_eq he hu hv,near_eq h' ((him u _).mpr hu) (mt (him v _).mp hv),Auxiliary678.pivotal_shift]
    have hh : update ω e false = ω := update_eq_self_iff.mpr (Bool.eq_false_iff.mpr ho).symm
    exact (hn (show c ∈ (blk (update ω e false) x : Set Site) by rw [← ha,hh];exact hc')).elim
  simp [row,blk,hf]
private theorem blk_meas (x : Site) : Measurable fun ω => blk ω x := by
  refine Measurable.comp (g := fun A : Set Site => if h : A.Finite then h.toFinset else ∅) ?_ (Bridge.measurable_cluster x)
  apply (measurable_const (a := (∅ : Block))).measurable_of_countable_ne
  exact Set.Countable.ofPred_finite.mono fun s h => by_contra fun hn => h (by simp [show ¬ s.Finite from hn])
private theorem edge_meas (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (x : Site) (e : Bond) : Measurable fun ω => addEdge L β φ ω x e := by
  let g (p : Config × Block × Block) := if e ∈ bonds p.1 p.2.1 then row L β φ p.1 e p.2.1 p.2.2 else 0
  have hg : Measurable g := by
    apply measurable_from_prod_countable_left; rintro ⟨U,A⟩
    have hm : MeasurableSet {ω | e ∈ bonds ω U} := by
      simp only [bonds,Finset.mem_filter]; exact ms_const_and _ (ms_open e)
    refine Measurable.ite hm ?_ measurable_const; change Measurable (fun ω => row L β φ ω e U A); unfold row
    exact (Finset.measurable_fun_sum A fun b _ => Finset.measurable_fun_sum U fun c _ =>
      (show Measurable (fun ω => gain φ ω e A b c) by
        unfold gain; by_cases h : c ∈ A
        · simp only [h,↓reduceIte];exact measurable_phi_pivotalDist _ _ _
        · simp only [h,↓reduceIte];exact ((measurable_phi_pivotalDist φ b (near A e)).comp
            (measurable_update_const e false)).const_mul _).const_mul (valK L β U c b)).div_const (A.card : ℝ)
  exact hg.comp (f := fun ω => (ω,blk ω x,blk (update ω e false) x))
    (measurable_id.prodMk ((blk_meas x).prodMk ((blk_meas x).comp (measurable_update_const e false))))

-- Averaging over a component after deletion counts every site once.
private theorem distribute {ω : Config} {U : Block} (hu : ↑U = cluster ω 0) (e : Bond) (f : Block → Site → ℝ) :
    let A := blk (update ω e false)
    (∑ x ∈ U, (∑ b ∈ A x, f (A x) b) / ((A x).card : ℝ)) = ∑ b ∈ U, f (A b) b := by
  intro A
  have h (x) (hx : x ∈ U) : (A x : Set Site) = cluster (update ω e false) x ∧ A x ⊆ U := by
    have hs := (cluster_mono (update_le ω e) x).trans (cluster_eq_of_mem (show x ∈ cluster ω 0 by rw [← hu];exact hx) |>.trans hu.symm).subset
    have he := blk_eq (U.finite_toSet.subset hs); exact ⟨he,Finset.coe_subset.mp (he.subset.trans hs)⟩
  calc
    _ = ∑ x ∈ U, ∑ b ∈ U, if x ∈ A b then f (A b) b / ((A b).card : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hf : U.filter (fun b => x ∈ A b) = A x := by
        ext b;rw [Finset.mem_filter]; by_cases hb : b ∈ U
        · rw [and_iff_right hb];change x ∈ (A b : Set Site) ↔ b ∈ (A x : Set Site)
          rw [(h b hb).1,(h x hx).1,mem_cluster_comm]
        · simp [hb,show b ∉ A x from fun hm => hb ((h x hx).2 hm)]
      rw [← Finset.sum_filter,hf,Finset.sum_div]; refine Finset.sum_congr rfl fun b hb => ?_
      have he : A b = A x := by unfold A blk; rw [cluster_eq_of_mem (show b ∈ cluster (update ω e false) x by
        rw [← (h x hx).1];exact hb)]
      rw [he]
    _ = _ := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b hb => ?_
      have hn : (A b).Nonempty := ⟨b,by rw [← Finset.mem_coe,(h b hb).1];exact mem_cluster_self ..⟩
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (h b hb).2,Finset.sum_const,nsmul_eq_mul,
        mul_div_cancel₀ _ (by exact_mod_cast hn.card_pos.ne')]
private theorem sym_dist (ω : Config) (b c : Site) : pivotalDist ω b c = pivotalDist ω c b := by
  unfold pivotalDist;congr 1;ext e;simp only [pivotalBonds,Set.mem_ofPred_eq];rw [mem_cluster_comm,mem_cluster_comm (ω := update ω e false)]

-- Summing over the separating bonds removes precisely the clock generator test.
private theorem mean_gain (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) {ω : Config} (hf : (cluster ω 0).Finite) :
    let U := blk ω 0
    (∑ x ∈ U, ∑' e, addEdge L β φ ω x e) / (U.card : ℝ) =
      ((bonds ω U).card : ℝ) * obs (valK L β) φ ω - obs (valK L β) (clockGeneratorTest φ) ω := by
  intro U; have hu : ↑U = cluster ω 0 := blk_eq hf
  have h (b) (hb : b ∈ U) : cluster ω b = ↑U := (cluster_eq_of_mem (show b ∈ cluster ω 0 by rw [← hu];exact hb)).trans hu.symm
  have he (x) (hx : x ∈ U) : (∑' e, addEdge L β φ ω x e) =
      ∑ e ∈ bonds ω U, row L β φ ω e U (blk (update ω e false) x) := by
    have hx' : blk ω x = U := Finset.coe_inj.mp ((blk_eq ((h x hx).symm ▸ U.finite_toSet)).trans (h x hx))
    simp only [addEdge,hx'];rw [tsum_eq_sum (s := bonds ω U) (fun e he => ite_eq_right he)]; exact Finset.sum_congr rfl fun _ he => ite_eq_left he
  rw [Finset.sum_congr rfl he,Finset.sum_comm]; have hd (e) := distribute hu e (fun A b => ∑ c ∈ U, valK L β U c b * gain φ ω e A b c)
  simp only [row,hd,obs,weighted,← hu,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,
    ENNReal.toReal_natCast,← mul_div_assoc,← sub_div]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (f := fun b c => valK L β U b c * φ _),
    Finset.sum_comm (f := fun b c => valK L β U b c * clockGeneratorTest φ _),Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_; rw [Finset.sum_comm,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' : c ∈ cluster ω b := by rw [h b hb];exact hc
  have hs := gap_sum φ hc' (fun e => blk (update ω e false) b)
    (fun e => (blk_eq (((h b hb).symm ▸ U.finite_toSet : (cluster ω b).Finite).subset (cluster_mono (update_le ω e) b))).symm)
    (bonds ω U) (fun _ he => (Finset.mem_filter.mp he).2) (by
      intro e he; obtain ⟨u,v,hed,hu',-⟩ := cut_ends he; have hh := cluster_update_true_merge hed hu' (mem_cluster_self _ v)
      rw [update_idem,update_eq_self_iff.mpr he.1.symm,h b hb] at hh
      exact Finset.mem_filter.mpr ⟨mem_toBonds.mpr (hed.symm ▸ Finset.mk_mem_sym2_iff.mpr
        ⟨show u ∈ (U : Set Site) by rw [hh];exact Or.inl hu',show v ∈ (U : Set Site) by rw [hh];exact Or.inr (mem_cluster_self ..)⟩),he.1⟩)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hs; rw [← Finset.mul_sum,sym_dist ω c b,← hs];ring

-- Transfer signed sums from an identity for nonnegative homogeneous tests.
private theorem transfer {ι : Type} [Countable ι] {μ : Measure Config} {F G : Config → ι → ℝ}
    (hf : ∀ i, Measurable fun ω => F ω i) (hg : ∀ i, Measurable fun ω => G ω i)
    (he : ∀ i (p : ℝ → ℝ≥0∞), Measurable p → (∀ a x, 0 ≤ a → p (a*x) = ENNReal.ofReal a * p x) → (∫⁻ ω, p (F ω i) ∂μ) = ∫⁻ ω, p (G ω i) ∂μ)
    (ht : (∫⁻ ω, ∑' i, ‖G ω i‖ₑ ∂μ) ≠ ⊤) : Integrable (fun ω => ∑' i, F ω i) μ ∧ (∫ ω, ∑' i, F ω i ∂μ) = ∫ ω, ∑' i, G ω i ∂μ := by
  have hn i := he i (‖·‖ₑ) measurable_id.eNorm (by intro a x h; rw [eNorm_mul,Real.eNorm_of_nonneg h])
  rw [lintegral_tsum fun i => (hg i).eNorm.aemeasurable] at ht
  have hh : (∑' i, ∫⁻ ω, ‖F ω i‖ₑ ∂μ) ≠ ⊤ := by simpa only [hn] using ht
  refine ⟨⟨(Measurable.tsum hf).aestronglyMeasurable,?_⟩,?_⟩
  · rw [← lintegral_tsum fun i => (hf i).eNorm.aemeasurable] at hh
    exact (lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm).trans_lt (lt_top_iff_ne_top.mpr hh)
  rw [integral_tsum (fun i => (hf i).aestronglyMeasurable) hh,integral_tsum (fun i => (hg i).aestronglyMeasurable) ht]; refine tsum_congr fun i => ?_
  have fi : Integrable (fun ω => F ω i) μ := ⟨(hf i).aestronglyMeasurable,(le_tsum _ i).trans_lt (lt_top_iff_ne_top.mpr hh)⟩
  have gi : Integrable (fun ω => G ω i) μ := ⟨(hg i).aestronglyMeasurable,(le_tsum _ i).trans_lt (lt_top_iff_ne_top.mpr ht)⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part fi,integral_eq_lintegral_pos_part_sub_lintegral_neg_part gi,
    he i ENNReal.ofReal measurable_id.ennreal_ofReal (fun _ _ h => ENNReal.ofReal_mul h),
    he i (fun t => ENNReal.ofReal (-t)) measurable_id.neg.ennreal_ofReal (by intro a x h;rw [← mul_neg,ENNReal.ofReal_mul h])]

private theorem reroot (hb : (β : ℝ≥0∞) < criticalIntensity L) {Z : Config → Site → ℝ}
    (hm : ∀ x, Measurable fun ω => Z ω x) (hs : ∀ z ω x, Z (shiftConfig z ω) (x+z) = Z ω x)
    (hi : Integrable (fun ω => Z ω 0) (percolationMeasure L β)) :
    let Y := fun ω => (∑ x ∈ blk ω 0, Z ω x) / ((blk ω 0).card : ℝ)
    Integrable Y (percolationMeasure L β) ∧ (∫ ω, Y ω ∂percolationMeasure L β) = ∫ ω, Z ω 0 ∂percolationMeasure L β := by
  intro Y; let W (ω : Config) (x : Site) (v : ℝ) := if x ∈ cluster ω 0 then v / ((cluster ω 0).encard : ℝ≥0∞).toReal else 0
  let F (ω : Config) (x : Site) := W ω x (Z ω x); let G (ω : Config) (x : Site) := W ω (-x) (Z ω 0)
  have m (x y) : Measurable fun ω => W ω x (Z ω y) := Measurable.ite (measurableSet_mem_cluster_at x 0)
    ((hm y).div measurable_encard_cluster.ennreal_toReal) (measurable_const (a := (0:ℝ)))
  have h := transfer (μ := percolationMeasure L β) (F := F) (G := G) (fun x => m x x) (fun x => m (-x) 0)
  have he (ω : Config) (hw : (cluster ω 0).Finite) (f : Site → ℝ) :
      (∑' x, W ω x (f x)) = (∑ x ∈ blk ω 0, f x) / ((blk ω 0).card : ℝ) := by
    simp only [W,← blk_eq hw,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast,Finset.mem_coe]
    rw [tsum_eq_sum (s := blk ω 0) (fun _ hn => ite_eq_right hn),Finset.sum_div]; exact Finset.sum_congr rfl fun _ hx => ite_eq_left hx
  have hn (ω : Config) (hw : (cluster ω 0).Finite) : (blk ω 0).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨0,by rw [← Finset.mem_coe,blk_eq hw];exact mem_cluster_self ..⟩
  obtain ⟨ha,hh⟩ := h (by
    intro x p _ _; rw [← (measurePreserving_shiftConfig L β x).lintegral_comp_emb (shiftConfig x).measurableEmbedding]
    refine lintegral_congr fun ω => ?_; have h0 := cluster_shiftConfig x ω (-x); have hz := hs x ω 0; simp only [neg_add_cancel,zero_add] at h0 hz
    simp only [F,G,W,hz,h0,(add_left_injective x).encard_image]
    have hx : x ∈ (fun y => y + x) '' cluster ω (-x) ↔ -x ∈ cluster ω 0 := by simp [mem_cluster_comm ω 0]
    rw [if_congr hx rfl rfl]; by_cases hh : -x ∈ cluster ω 0
    · rw [cluster_eq_of_mem hh]
    · simp [hh]) (by
      refine ne_of_eq_of_ne (lintegral_congr_ae ?_) hi.2.ne; filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw; unfold G W
      rw [← (Equiv.neg Site).tsum_eq]; simp only [Equiv.neg_apply,neg_neg,apply_ite (fun v : ℝ => ‖v‖ₑ),eNorm_zero]
      rw [sum_cluster (blk_eq (hw 0)).symm,← blk_eq (hw 0)]
      simp only [Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast,Finset.sum_const,nsmul_eq_mul]
      rw [← Real.eNorm_natCast,← eNorm_mul,mul_div_cancel₀ _ (by exact_mod_cast hn ω (hw 0))])
  have hf : (fun ω => ∑' x, F ω x) =ᵐ[percolationMeasure L β] Y := (Auxiliary45.ae_all_clusters_finite hb).mono fun ω hw => he ω (hw 0) (Z ω)
  refine ⟨ha.congr hf,(integral_congr_ae hf.symm).trans (hh.trans (integral_congr_ae ?_))⟩; filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
  rw [← (Equiv.neg Site).tsum_eq]
  simp only [G,Equiv.neg_apply,neg_neg,he ω (hw 0) (fun _ => Z ω 0),Finset.sum_const,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast hn ω (hw 0) : ((blk ω 0).card : ℝ) ≠ 0)]
end
end Auxiliary633
end Z6
