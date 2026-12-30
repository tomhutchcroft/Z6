module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
import all Z6.Proofs.ClockGeneratorNormalizedErrorBoundAux
import Z6.Proofs.EntryEarlyPivotalAndSmallSeedEstimates
import all Z6.Proofs.ClockGeneratorSeedMergerTerms
import all Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import all Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.CovarianceSign
import Z6.Proofs.LabelledLatticeIntegrability
import Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import Z6.Proofs.ClockFiniteOpenBondExpectationDerivative
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.ClockOrderedContactSwitchingAux
import all Z6.Proofs.SwitchingLemmaTsum
import all Z6.Proofs.ClockGenuineTwoContactPathIdentityAux
import Z6.Proofs.TwoStageClusterExplorationTranscriptAux
import Z6.Foundations.Rerooting
import Z6.Assembly.TwoPointDerivPivotal
import Z6.Evolution.SwitchingLemma
import Z6.Evolution.Generator
import Z6.Proofs.PhasedOuterIntegrabilityAux2
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import all Z6.Proofs.MixedWindowEarlierRateExceptionAux
import Z6.Proofs.ExteriorDeficitByRootExposure
import Z6.Foundations.ClusterConditioning
import all Z6.Proofs.LabelledRhsContinuity
import all Z6.Proofs.LabelledRhsContinuityAux
import all Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux

/-!
# Normalization of the tested clock errors

The internal-bond premise bounds one term of the scalar derivative. We derive the rest by
switching the bond deletion sum from the auxiliary module and conditioning on the seed and its
internal configuration. The rank-one premise bounds both scalar and volume errors with the same
exponent. The volume derivative and its integrability statements come from the raw volume premise.
-/

public section

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary633

variable {L : ℕ} {β : ℝ≥0}

theorem step_integrable (hβ : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} (hφ : BddAbove (Set.range fun N => |φ N|)) :
    Integrable (clockGeneratorTest φ) (clockMuH L β) := by
  obtain ⟨D,hD⟩ := hφ; have hb (n : ℕ) : |φ n| ≤ D := hD (Set.mem_range_self n)
  have hi : Integrable (fun n : ℕ => (n : ℝ) * (3 * D)) (clockMuH L β) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩; have hp := (abs_nonneg _).trans (hb 0)
    simp only [HasFiniteIntegral, eNorm_mul, Real.eNorm_natCast, Real.eNorm_of_nonneg (show 0 ≤ 3 * D by positivity)]
    exact lt_top_iff_ne_top.mpr (Auxiliary629.clock_finite hβ (fun _ => ENNReal.ofReal (3 * D)) (M := 3 * D) (fun _ => le_rfl))
  refine hi.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun n => ?_)
  have hs : ‖∑ j ∈ Finset.range n, φ j‖ ≤ (n : ℝ) * D := by
    refine (norm_sum_le ..).trans ?_; simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => hb i)
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_eq_abs (φ n), Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [mul_le_mul_of_nonneg_left (hb n) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem source_integrable (hL : 1 ≤ L) (hp : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} (hφ : BddAbove (Set.range fun N => |φ N|)) :
    Integrable (fun p : ℕ × ℕ × Site => φ p.1) (F18.sourceLaw L β) := by
  have h := labelled_clock_lattice_integral_and_derivative_c1_4 hL hp le_rfl hβ 0
    (by simp) (fun n => (φ n : ℂ)) (by simpa using hφ) β (Set.left_mem_Icc.mpr le_rfl)
  simpa using h.re

-- Compare the nonnegative pair tests before taking real values.
theorem pair_le {f g : Set Site → Set Site → ℝ≥0∞} (h : ∀ A B, f A B ≤ g A B) {d : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) (hg : rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * g A B) / d ≤ ENNReal.ofReal r) :
    (rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) / d).toReal ≤ r := by
  refine ENNReal.toReal_le_of_le_ofReal hr (le_trans ?_ hg); apply ENNReal.div_le_div_right
  refine lintegral_mono fun ω => ENNReal.div_le_div_right ?_ _; exact tsum_le_tsum fun B => mul_le_mul' le_rfl (h _ _)

theorem pair_bounds {Y Z₁ Z₂ Z₃ : Set Site → Set Site → ℝ≥0∞} {d : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) :
    let pair (f : Set Site → Set Site → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) / d
    pair (fun A B => Y A B * (Z₁ A B + Z₂ A B + Z₃ A B)) ≤ ENNReal.ofReal r →
    (pair (fun A B => Y A B * Z₁ A B)).toReal ≤ r ∧ (pair (fun A B => Y A B * (Z₃ A B + Z₂ A B))).toReal ≤ r := by
  intro pair h; constructor
  · exact pair_le (g := fun A B => Y A B * (Z₁ A B + Z₂ A B + Z₃ A B)) (f := fun A B => Y A B * Z₁ A B)
      (fun A B => mul_le_mul' le_rfl (le_trans le_self_add le_self_add)) hr h
  · refine pair_le (g := fun A B => Y A B * (Z₁ A B + Z₂ A B + Z₃ A B)) (f := fun A B => Y A B * (Z₃ A B + Z₂ A B)) (fun A B => ?_) hr h
    apply mul_le_mul' le_rfl; rw [add_comm]; exact add_le_add le_add_self le_rfl

-- The factor of lambda lost in normalizing each pair term is present in the rank-one bound.
theorem normalize {G χ U ζ lam c C D E r s p q x y : ℝ} (hG : 0 < G) (hχ : 0 < χ) (hU : 0 < U) (hz : 0 < ζ) (hl : 0 < lam)
    (hu : U = G ^ 2 * χ ^ 3 * lam) (hC : 0 < C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hr : r / (G * χ * U) + s / (G * χ * U * ζ) ≤ C * lam ^ c)
    (hp : p ≤ C * lam ^ (1 + c)) (hq : q ≤ C * lam ^ (1 + c))
    (hx : x ≤ D * r + E * G ^ 3 * χ ^ 4 * p)
    (hy : y ≤ D * s + E * G ^ 3 * χ ^ 4 * ζ * q) : x / (G * χ * U) + y / (G * χ * U * ζ) ≤ 2 * C * lam ^ c * (D + E) := by
  have he : E * G ^ 3 * χ ^ 4 * (C * lam ^ (1 + c)) = E * (C * lam ^ c) * (G * χ * U) := by
    rw [Real.rpow_add hl, Real.rpow_one, hu]; ring
  have hg := mul_pos (mul_pos hG hχ) hU
  have h₁ : x / (G * χ * U) ≤ D * (r / (G * χ * U)) + E * (C * lam ^ c) := by
    apply (div_le_iff₀ hg).mpr; rw [add_mul, mul_assoc D, div_mul_cancel₀ _ hg.ne', ← he]; exact hx.trans (by gcongr)
  have h₂ : y / (G * χ * U * ζ) ≤ D * (s / (G * χ * U * ζ)) + E * (C * lam ^ c) := by
    apply (div_le_iff₀ (mul_pos hg hz)).mpr
    rw [add_mul, mul_assoc D, div_mul_cancel₀ _ (mul_pos hg hz).ne', ← mul_assoc (E * _) _ ζ, ← he, mul_right_comm _ (C * _) ζ]; exact hy.trans (by gcongr)
  exact (add_le_add h₁ h₂).trans (by
    linarith only [mul_le_mul_of_nonneg_left hr hD, show 0 ≤ D * (C * lam ^ c) by positivity])

open Auxiliary545 Auxiliary629 Classical TreeWitnesses
noncomputable section

-- The two centered growth terms and the same-side merger error form the scalar remainder.
private def err (L : ℕ) (β : ℝ≥0) (U : Block) (a c : Site) := charge L β U (sig L β U) a c + charge L β U (sig L β U) c a - signed L β U a c
private theorem rem_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} (hφ : BddAbove (Set.range fun N => |φ N|)) :
    Integrable (obs (err L β) φ) (percolationMeasure L β) ∧ |∫ ω, obs (err L β) φ ω ∂percolationMeasure L β| ≤ (⨆ N, |φ N|) * clockRhoH L β := by
  let z := weighted (fun _ => finLift (F18.rhoHSeed L β)); let C := 2 * (2 * M L β 1 + |flowG L β * chiReal L β|) * cap L β
  have h (U a c) : |err L β U a c| ≤ cost L β U a c + total L β U a c :=
    (abs_sub ..).trans (add_le_add (cost_bounds hL hb U a c).1 (term_bound hb U a c).1)
  have hi : Integrable z (percolationMeasure L β) := by
    have hi (k : ℕ) := integrable_toReal_of_lintegral_ne_top (measurable_encard_cluster.pow_const k).aemeasurable (volumeMoment_lt_top hb k).ne
    refine (((hi 1).mul_const C).add ((hi 2).mul_const (cap L β))).mono'
      (weighted_meas (fun F _ => F18.rhoHSeed L β F) (fun _ => measurable_const)).aestronglyMeasurable ?_
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw; obtain ⟨U,hU⟩ := (hw 0).exists_finset_coe
    have hu : 0 < (U.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (show U.Nonempty from ⟨0,by rw [← Finset.mem_coe,hU];exact mem_cluster_self ..⟩)
    change ‖z ω‖ ≤ _
    simp only [z,weighted,← hU,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,
      ENNReal.toReal_pow,ENNReal.toReal_natCast,Real.norm_eq_abs,Pi.add_apply]
    have hn : 0 ≤ F18.rhoHSeed L β U := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ =>
      (abs_nonneg _).trans (h U a c)
    rw [abs_of_nonneg (div_nonneg hn hu.le),div_le_iff₀ hu]
    calc
      _ ≤ ∑ _a ∈ U, ∑ _c ∈ U, (C + U.card * cap L β) := Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun c _ => add_le_add (cost_bounds hL hb U a c).2 (term_bound hb U a c).2
      _ = _ := by simp;ring
  have hm := hi.const_mul (⨆ n, |φ n|)
  have hh : ∀ᵐ ω ∂percolationMeasure L β, ‖obs (err L β) φ ω‖ ≤ (⨆ n, |φ n|) * z ω := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw; obtain ⟨U,hU⟩ := (hw 0).exists_finset_coe; dsimp only [z]
    rw [obs,weighted,weighted,← hU,finLift_coe,finLift_coe,Real.norm_eq_abs,abs_div, abs_of_nonneg ENNReal.toReal_nonneg,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg; rw [F18.rhoHSeed,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a _ => ?_); rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun c _ => ?_); rw [abs_mul,mul_comm]
    exact mul_le_mul (le_ciSup hφ _) (h U a c) (abs_nonneg _) ((abs_nonneg _).trans (le_ciSup hφ 0))
  have hc := norm_integral_le_of_norm_le hm hh; rw [integral_const_mul,Real.norm_eq_abs] at hc; exact ⟨hm.mono' (obs_meas ..).aestronglyMeasurable hh, hc⟩

private theorem obs_int (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} (hφ : BddAbove (Set.range fun N => |φ N|))
    {f : Block → Site → Site → ℝ} {C : ℝ} (hc : 0 ≤ C) (hf : ∀ U a c, |f U a c| ≤ C) : Integrable (obs f φ) (percolationMeasure L β) := by
  obtain ⟨D,hD⟩ := hφ; have hd (n) := hD (Set.mem_range_self n)
  refine ((integrable_toReal_of_lintegral_ne_top (measurable_encard_cluster.pow_const 1).aemeasurable
    (volumeMoment_lt_top hb 1).ne).mul_const (C * D)).mono' (obs_meas ..).aestronglyMeasurable ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw; obtain ⟨U,hU⟩ := (hw 0).exists_finset_coe
  simpa [← hU,sz] using obs_bound (le_refl ω) hU.symm hc ((abs_nonneg _).trans (hd 0)) hf hd

open Function Auxiliary631

-- Switch a signed observable supported on open bonds to the corresponding closed-bond sum.
private def opened (L : ℕ) (F : Config → Bond → ℝ) (ω : Config) (e : Bond) := if ω e = false then bondRate L e * F (update ω e true) e else 0
private theorem switch (hL : 1 ≤ L) (hp : 0 < β) {F : Config → Bond → ℝ} (hf : ∀ e, Measurable fun ω => F ω e) (hz : ∀ ω e, ω e = false → F ω e = 0)
    (ht : (∫⁻ ω, ∑' e, ‖F ω e‖ₑ ∂percolationMeasure L β) ≠ ⊤) :
    Integrable (fun ω => ∑' e, opened L F ω e) (percolationMeasure L β) ∧
    (∫ ω, ∑' e, opened L F ω e ∂percolationMeasure L β) = switchingFactor L β * ∫ ω, ∑' e, F ω e ∂percolationMeasure L β := by
  let a := switchingFactor L β; have ha : 0 < a := switchingFactor_pos hL hp; rw [← integral_const_mul];simp_rw [← tsum_mul_left]
  refine transfer (F := opened L F) (G := fun ω e => a * F ω e) (fun e =>
    Measurable.ite ((measurable_pi_apply (X := fun _ : Bond => Bool) e) (measurableSet_singleton false))
      (((hf e).comp (measurable_update_const e true)).const_mul _) measurable_const) (fun e => (hf e).const_mul _) ?_ ?_
  · intro e p hm h
    have pz : p 0 = 0 := by simpa using h 0 0 le_rfl
    by_cases he : bondRate L e = entryJ L
    · have hh := Auxiliary900.switching_rate_identity hL hp {e} (by simpa using he) _ (hm.comp (hf e))
      simp only [Finset.card_singleton,pow_one,Finset.mem_singleton,forall_eq,comp_apply] at hh
      have eq (ω : Config) : (fun d => if d = e then true else ω d) = update ω e true := by
        ext d;by_cases hd : d = e <;> simp [hd]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
      refine (lintegral_congr fun ω => ?_).trans (hh.trans (lintegral_congr fun ω => ?_))
      · unfold opened; rw [eq];split <;> simp [h _ _ (entryJ_pos hL).le,he,pz]
      · rw [h _ _ ha.le];cases hω : ω e <;> simp [hz, hω,pz,a,switchingFactor]
    · refine lintegral_congr_ae ?_
      filter_upwards [ae_closed_of_rate_ne e he] with ω hw; simp [opened,hw,hz _ _ hw,(bondRate_eq_zero_or e).resolve_left he]
  · simp only [eNorm_mul,ENNReal.tsum_mul_left,Real.eNorm_of_nonneg ha.le,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht

-- Subtract the old seed value from the adjusted gain. The clock step is accounted for by mean_gain.
private def flux (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) (e : Bond) :=
  addEdge L β φ ω 0 e - if e ∈ bonds ω (blk ω 0) then obs (valK L β) φ (update ω e false) else 0
private def incoming (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) := ∑' e, opened L (flux L β φ) ω e
private theorem flux_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} (hφ : BddAbove (Set.range fun N => |φ N|)) :
    let μ := percolationMeasure L β
    Integrable (fun ω => ∑' e, addEdge L β φ ω 0 e) μ ∧ (∫⁻ ω, ∑' e, ‖flux L β φ ω e‖ₑ ∂μ) ≠ ⊤ := by
  intro μ; obtain ⟨D,hD⟩ := hφ; have hd (n) : |φ n| ≤ D := hD (Set.mem_range_self n)
  have hd' := (abs_nonneg _).trans (hd 0); let C := cap L β; have hc := cap_nonneg L β
  let H (ω : Config) := ((cluster ω 0).encard : ℝ≥0∞).toReal ^ 3 * (3*C*D)
  have hi : Integrable H μ := by
    simpa only [H,ENNReal.toReal_pow] using (integrable_toReal_of_lintegral_ne_top
      (measurable_encard_cluster.pow_const 3).aemeasurable (volumeMoment_lt_top hb 3).ne).mul_const (3*C*D)
  have he : ∀ᵐ ω ∂μ, ∑' e, (‖addEdge L β φ ω 0 e‖ₑ + ‖flux L β φ ω e‖ₑ) ≤ ‖2 * H ω‖ₑ := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw; let U := blk ω 0; have hu : ↑U = cluster ω 0 := blk_eq (hw 0)
    rw [tsum_eq_sum (s := bonds ω U) (fun e he => by simp [flux,addEdge,show e ∉ bonds ω (blk ω 0) from he])]
    have hj : (bonds ω U).card ≤ U.card ^ 2 := by
      refine (Finset.card_filter_le ..).trans ((Finset.card_le_card_of_injOn Subtype.val
        (fun _ he => mem_toBonds.mp he) Subtype.val_injective.injOn).trans ?_)
      rw [Finset.sym2_eq_image,pow_two,← Finset.card_product];exact Finset.card_image_le
    refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (6*(U.card:ℝ)*C*D)) ?_).trans ?_
    · intro e he;rw [flux];refine (add_le_add le_rfl (eNorm_sub_le ..)).trans ?_
      simp only [addEdge,show e ∈ bonds ω (blk ω 0) from he,↓reduceIte,← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _)
        (norm_nonneg _),← ENNReal.ofReal_add (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have h₁ := obs_bound (update_le ω e) hu.symm hc hd' (valK_bound hL hb le_rfl) hd; let A := blk (update ω e false) 0
      have h₂ : ‖row L β φ ω e U A‖ ≤ U.card * (C * (2*D)) := by
        have hn : A.Nonempty := ⟨0,by rw [← Finset.mem_coe,blk_eq ((hw 0).subset (cluster_mono (update_le ω e) 0))];exact mem_cluster_self ..⟩
        rw [row,norm_div,Real.norm_of_nonneg (Nat.cast_nonneg _),div_le_iff₀ (by exact_mod_cast hn.card_pos)]
        refine (norm_sum_le ..).trans ?_; rw [mul_comm _ (A.card:ℝ),← nsmul_eq_mul,← Finset.sum_const]
        refine Finset.sum_le_sum fun b _ => (norm_sum_le ..).trans ?_; rw [← nsmul_eq_mul,← Finset.sum_const]; refine Finset.sum_le_sum fun c _ => ?_
        rw [norm_mul];refine mul_le_mul (valK_bound hL hb le_rfl _ _ _) ?_ (norm_nonneg _) hc; unfold gain; split
        · exact (hd _).trans (by linarith)
        rw [norm_mul,Real.norm_eq_abs];norm_num;exact hd _
      apply ENNReal.ofReal_le_ofReal;unfold sz at h₁
      exact (add_le_add h₂ (add_le_add h₂ h₁)).trans (by unfold C;linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg U.card) hc) hd'])
    · unfold H;rw [Finset.sum_const,nsmul_eq_mul,← hu,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp only [Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast,← ofReal_norm,Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj) (by unfold C;positivity)).trans_eq (by push_cast;ring)
  have ht := (lintegral_mono_ae he).trans_lt (hi.const_mul 2).2
  exact ⟨⟨(Measurable.tsum (edge_meas L β φ 0)).aestronglyMeasurable,(lintegral_mono fun _ =>
    eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun _ => le_self_add)).trans_lt ht⟩,
    ((lintegral_mono fun _ => tsum_le_tsum fun _ => le_add_self).trans_lt ht).ne⟩

-- After re-rooting, the integrated flux is the difference between the jump sum and the clock step.
private theorem swapped (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    let μ := percolationMeasure L β
    let f := obs (valK L β) φ
    let d := obs (valK L β) (clockGeneratorTest φ)
    Integrable (incoming L β φ) μ ∧ Integrable (jumps f - d) μ ∧ (∫ ω, incoming L β φ ω ∂μ) = switchingFactor L β * ∫ ω, (jumps f - d) ω ∂μ := by
  intro μ f d; obtain ⟨hi,ht⟩ := flux_bound hL hb hφ
  have hm (e) : Measurable fun ω => flux L β φ ω e := by
    have h : MeasurableSet {ω | e ∈ bonds ω (blk ω 0)} := by
      simp only [bonds,Finset.mem_filter]; exact ((blk_meas 0) (Set.to_countable {U : Block | e ∈ toBonds U.sym2} |>.measurableSet)).inter (ms_open e)
    exact (edge_meas L β φ 0 e).sub (Measurable.ite h ((obs_meas ..).comp (measurable_update_const e false)) measurable_const)
  obtain ⟨ho,he⟩ := switch hL hp hm (fun ω e hw => by simp [flux,addEdge,bonds,hw]) ht
  let Z (ω : Config) (x : Site) := ∑' e, addEdge L β φ ω x e
  obtain ⟨hr,hr'⟩ := reroot hb (Z := Z) (fun x => Measurable.tsum (edge_meas L β φ x)) (fun z ω x => by
    unfold Z;rw [← (bondTranslate z).tsum_eq];exact tsum_congr (edge_shift L β φ z ω x)) hi
  let Y := fun ω => (∑ x ∈ blk ω 0, Z ω x) / ((blk ω 0).card : ℝ)
  have hF : (fun ω => ∑' e, flux L β φ ω e) =ᵐ[μ] (fun ω => Z ω 0 - Y ω + (jumps f - d) ω) := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw; let U := blk ω 0; have h : ↑U = cluster ω 0 := blk_eq (hw 0)
    have hj : jumps f ω = ∑ e ∈ bonds ω U, (f ω - f (update ω e false)) := by
      rw [jumps_eq le_rfl h.symm,bonds,Finset.sum_filter];rfl
    rw [tsum_eq_sum (s := bonds ω U) (fun e he => by simp [flux,addEdge,show e ∉ bonds ω (blk ω 0) from he]),
      Pi.sub_apply,hj,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    unfold Z Y; rw [mean_gain L β φ (hw 0),tsum_eq_sum (s := bonds ω U) (fun e he => by simp [addEdge,show e ∉ bonds ω (blk ω 0) from he])]
    simp only [flux,Finset.sum_sub_distrib]; rw [Finset.sum_congr (s₁ := bonds ω U) rfl (fun e he => ite_eq_left (t := f (update ω e false)) (e := 0) he)]
    unfold f d U;ring
  have hf : Integrable (fun ω => ∑' e, flux L β φ ω e) μ := ⟨(Measurable.tsum hm).aestronglyMeasurable,
    (lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm).trans_lt (lt_top_iff_ne_top.mpr ht)⟩
  have hd : Integrable (jumps f - d) μ := ((hf.congr hF).sub (hi.sub hr)).congr (ae_of_all _ fun ω => add_sub_cancel_left _ _)
  refine ⟨ho,hd,he.trans ?_⟩; erw [integral_congr_ae hF,integral_add (hi.sub hr) hd,integral_sub hi hr,hr',sub_self,zero_add]

open Auxiliary218 (mkBond mkBond_val)
private theorem rate_of {u v : Site} {e : Bond} (h : e.val = s(u,v)) : bondRate L e = interaction L (v-u) := by
  rw [bondRate_eq,h];rfl
private theorem no_rate {U : Block} {u v : Site} (hu : u ∈ U) (hv : v ∉ U) (hn : v ∉ sites L U U) : interaction L (v-u) = 0 := by
  have hw := Auxiliary47.attachWeight_zero_of_notMem L U v (fun h => hn (Finset.mem_filter.mpr ⟨h,hv⟩))
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Bridge.interaction_nonneg ..)).mp hw u hu

-- Each exterior bond has a unique orientation from the seed to an exterior site.
private theorem split_edges (L : ℕ) (U : Block) (f : Bond → ℝ) (hz : ∀ e, bondRate L e = 0 ∨ (∀ x ∈ e.val, x ∉ U) → f e = 0) :
    ∑' e, f e = (∑ e ∈ toBonds U.sym2, f e) + ∑ v ∈ sites L U U, ∑ u ∈ U, f (mkBond u v) := by
  let S := sites L U U ×ˢ U; let g (p : Site × Site) := mkBond p.2 p.1
  have hn {v u} (h : (v,u) ∈ S) := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
  have he {v u} (h : (v,u) ∈ S) : (g (v,u)).val = s(u,v) := mkBond_val fun hh => hn h (hh ▸ (Finset.mem_product.mp h).2)
  have hd : Disjoint (toBonds U.sym2) (S.image g) := by
    refine Finset.disjoint_left.mpr fun e hi ho => ?_; obtain ⟨⟨v,u⟩,h,rfl⟩ := Finset.mem_image.mp ho
    exact hn h (Finset.mem_sym2_iff.mp (mem_toBonds.mp hi) v (by rw [he h];exact Sym2.mem_mk_right ..))
  have hj : Set.InjOn g S := by
    rintro ⟨v,u⟩ h ⟨y,x⟩ h' hq
    rcases Sym2.eq_iff.mp ((he h).symm.trans ((congrArg Subtype.val hq).trans (he h'))) with ⟨rfl,rfl⟩|⟨rfl,_⟩
    · rfl
    · exact (hn h' (Finset.mem_product.mp h).2).elim
  rw [tsum_eq_sum (s := toBonds U.sym2 ∪ S.image g),Finset.sum_union hd,Finset.sum_image hj,Finset.sum_product]; intro e he';apply hz
  by_cases h : bondRate L e = 0
  · exact Or.inl h
  refine Or.inr fun u hu hu' => ?_; obtain ⟨v,hv⟩ := Sym2.mem_iff_exists.mp hu
  have hv' : v ∉ U := fun hv' => he' (Finset.mem_union_left _ (mem_toBonds.mpr (by rw [hv];exact Finset.mk_mem_sym2_iff.mpr ⟨hu',hv'⟩)))
  have hm : (v,u) ∈ S := Finset.mem_product.mpr ⟨by_contra fun hn => h ((rate_of hv).trans (no_rate hu' hv' hn)),hu'⟩
  exact he' (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hm,Subtype.ext ((he hm).trans hv.symm)⟩))

private theorem unchanged {ω : Config} {u v b c : Site} {e : Bond} (he : e.val = s(u,v))
    (hu : u ∈ cluster ω b) (hv : v ∉ cluster ω b) (hc : c ∈ cluster ω b) : pivotalDist (update ω e true) b c = pivotalDist ω b c := by
  unfold pivotalDist;congr 1;refine Set.Subset.antisymm (pivotalBonds_antitone (le_update_true ω e) hc) ?_; intro d hd
  refine ⟨Bool.le_iff_imp.mp (le_update_true ω e _) hd.1,cluster_mono (le_update_true ω e) _ hc,fun h => hd.2.2 ?_⟩
  have hne : e ≠ d := by
    rintro rfl; have hh := cluster_update_true_merge he hu (mem_cluster_self ω v)
    rw [update_eq_self_iff.mpr hd.1.symm] at hh;exact hv (hh.symm ▸ Or.inr (mem_cluster_self ..))
  rw [update_comm hne] at h; by_cases h' : u ∈ cluster (update ω d false) b
  · rw [cluster_update_true_merge he h' (mem_cluster_self _ v)] at h
    exact h.resolve_right fun hc' => hv (by rw [← cluster_eq_of_mem hc,cluster_eq_of_mem (cluster_mono (update_le ω d) _ hc')];exact mem_cluster_self ..)
  exact cluster_update_true_subset (Or.inr (by simp only [he,Sym2.mem_iff];rintro _ (rfl|rfl);exact h';exact fun h => hv (cluster_mono (update_le ω d) _ h))) h

-- Record both the change of the same-side deficit and the weight of the appended sites.
private def diffK (L : ℕ) (β : ℝ≥0) (U : Block) (c b : Site) (X : Block) := valK L β U c b - valK L β (U ∪ X) c b
private def extra (L : ℕ) (β : ℝ≥0) (U : Block) (b : Site) (X : Block) := ∑ c ∈ X, valK L β (U ∪ X) c b
private def delta (L : ℕ) (β : ℝ≥0) (U : Block) (t : Site → Site → ℝ) (u : Site) (X : Block) :=
  ∑ b ∈ U, ((∑ c ∈ U, diffK L β U c b X * t c b) + 2 * extra L β U b X * t u b)
private def outer (L : ℕ) (β : ℝ≥0) (U : Block) (t : Site → Site → ℝ) (ω : Config) :=
  ∑ v ∈ sites L U U, ∑ u ∈ U, interaction L (v-u) * finLift (delta L β U t u) (cluster ω v)

-- Internal openings preserve the seed. All other contributions are indexed by a contact and its exterior cluster.
private theorem incoming_eq {ω : Config} {U : Block} (hu : cluster ω 0 = ↑U) (hw : ∀ x, (cluster ω x).Finite) (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) :
    incoming L β φ ω = weighted (intl L β φ) ω - outer L β U (fun c b => φ (pivotalDist ω c b)) (closeAt U ω) / (U.card : ℝ) := by
  have eq (e : Bond) (h : ω e = false) {V : Block} (hv : cluster (update ω e true) 0 = ↑V) (he : e ∈ toBonds V.sym2) :
      opened L (flux L β φ) ω e = bondRate L e * (row L β φ (update ω e true) e V U - obs (valK L β) φ ω) := by
    have hb : blk (update ω e true) 0 = V := by simp [blk,hv]
    have ha : blk ω 0 = U := by simp [blk,hu]
    simp [opened,h,flux,addEdge,hb,bonds,he,show update ω e false = ω from update_eq_self_iff.mpr h.symm,ha]
  have hs (e : Bond) (h : bondRate L e = 0 ∨ (∀ x ∈ e.val, x ∉ U)) : opened L (flux L β φ) ω e = 0 := by
    rcases h with h|h
    · simp [opened,h]
    have he : cluster (update ω e true) 0 = ↑U :=
      (Set.Subset.antisymm (cluster_update_true_subset (Or.inr (by rw [hu];exact h))) (cluster_mono (le_update_true _ _) 0)).trans hu
    have hn : e ∉ toBonds U.sym2 := by
      obtain ⟨⟨u,v⟩,hv⟩ := Quot.exists_rep e.val
      exact fun hm => h u (hv ▸ Sym2.mem_mk_left ..) (Finset.mem_sym2_iff.mp (mem_toBonds.mp hm) _ (hv ▸ Sym2.mem_mk_left ..))
    simp [opened,flux,addEdge,bonds,show blk (update ω e true) 0 = U by simp [blk,he],hn]
  rw [incoming,split_edges L U _ hs,sub_eq_add_neg]; congr 1
  · rw [weighted,hu,intl,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast,Finset.sum_filter,Finset.sum_div]
    refine Finset.sum_congr rfl fun e he => ?_; by_cases h : ω e = false
    · have hh : cluster (update ω e true) 0 = ↑U := (Set.Subset.antisymm
        (cluster_update_true_subset (Or.inl (by rw [hu];exact Finset.mem_sym2_iff.mp (mem_toBonds.mp he)))) (cluster_mono (le_update_true _ _) 0)).trans hu
      rw [eq e h hh he,ite_eq_left h];simp only [row,obs,weighted,hu,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,
        ENNReal.toReal_natCast,← sub_div,← mul_div_assoc]
      rw [Finset.sum_comm];congr 2; simp only [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun b _ => ?_
      simp [gain,valK,hc,sym_dist (update ω e true) b c,mul_sub]
    simp [opened,h]
  rw [outer,Finset.sum_div,← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v hv => ?_; rw [Finset.sum_div,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u hu' => ?_; have hn := (Finset.mem_filter.mp hv).2; let e := mkBond u v
  have he : e.val = s(u,v) := mkBond_val fun h => hn (h ▸ hu')
  have hu₀ : u ∈ cluster ω 0 := by rw [hu];exact hu'
  have hv₀ : v ∉ cluster ω 0 := by rw [hu];exact hn
  have hm := cluster_update_true_merge he hu₀ (mem_cluster_self ω v)
  have h : ω e = false := Bool.eq_false_iff.mpr fun ho => hv₀ (by
    rw [← show update ω e true = ω from update_eq_self_iff.mpr ho.symm,hm];exact Or.inr (mem_cluster_self ..))
  obtain ⟨X,hX⟩ := (hw v).exists_finset_coe
  have hx : v ∈ X := by rw [← Finset.mem_coe,hX];exact mem_cluster_self ..
  have hd : Disjoint U X := Finset.disjoint_left.mpr fun z hz hz' => hv₀ (by
    have hh : z ∈ cluster ω 0 := by rw [hu];exact hz
    rw [← cluster_eq_of_mem hh,cluster_eq_of_mem (show z ∈ cluster ω v by rw [← hX];exact hz')];exact mem_cluster_self ..)
  have ho : cluster (closeAt U ω) v = ↑X := by
    have hh : ω ∈ Auxiliary558.clusterEvent ∅ 0 U := by change cluster (closeAt ∅ ω) 0 = _;rw [Auxiliary678.empty_close,hu]
    simpa only [Auxiliary678.empty_off,Finset.empty_union,clusterOff_of_notMem hn,hX] using (Auxiliary558.pt_out hh hn).symm
  rw [hu,← hX,← Finset.coe_union] at hm
  rw [eq e h hm (mem_toBonds.mpr (by
    rw [he];exact Finset.mk_mem_sym2_iff.mpr ⟨Finset.mem_union_left _ hu',Finset.mem_union_right _ hx⟩)),rate_of he,ho,finLift_coe]
  simp only [obs,weighted,hu,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast,row,
    ← sub_div,← mul_div_assoc,← neg_div,← mul_neg]
  congr 2; rw [Finset.sum_comm (f := fun b c => valK L β U b c * φ _),← Finset.sum_sub_distrib,delta,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_; have hh : cluster ω b = cluster ω 0 := cluster_eq_of_mem (by rw [hu];exact hb)
  rw [Finset.sum_union hd]
  have h1 (c) (hc : c ∈ U) : gain φ (update ω e true) e U b c = φ (pivotalDist ω c b) := by
    rw [gain,ite_eq_left hc,unchanged he (by rw [hh];exact hu₀) (by rw [hh];exact hv₀) (by rw [hh,hu];exact hc),sym_dist]
  have h2 (c) (hc : c ∈ X) : gain φ (update ω e true) e U b c = -2 * φ (pivotalDist ω u b) := by
    rw [gain,ite_eq_right (Finset.disjoint_right.mp hd hc),update_idem,update_eq_self_iff.mpr h.symm,near_eq he hu' hn,sym_dist]
  simp only [Finset.sum_congr rfl (fun c hc => congrArg (valK L β (U ∪ X) c b * ·) (h1 c hc)),
    Finset.sum_congr rfl (fun c hc => congrArg (valK L β (U ∪ X) c b * ·) (h2 c hc)),extra,diffK,sub_mul,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring
private def av (L : ℕ) (β : ℝ≥0) (U : Block) (v : Site) (f : Block → ℝ) := ∫ ω, finLift f (clusterOff U ω v) ∂percolationMeasure L β

-- Compute the same exterior mean by grouping contacts by cluster and by exterior site.
private theorem eval_sites (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {A U : Block} (ha : A ⊆ U)
    {C : ℝ} {k : ℕ} (hc : 0 ≤ C) {f : Block → ℝ} (hf : ∀ X, ‖f X‖ ≤ C * sz X ^ k) :
    let m := ∑ v ∈ sites L U U, attachWeight L A v * av L β U v f
    (T L β U A (fun X => (f X : ℂ))).re = m ∧ (A = U → F18.mergerError L β U f = m) := by
  intro m
  have h : T L β U A (fun X => (f X : ℂ)) = (m : ℂ) := by
    have hh := site_series hb U A f (fun v _ => lint hb hc hf U v)
    have he : (∑' B, q L β U A B • f B) = m := by
      rw [hh.tsum_eq,sites_tsum L U A _ (fun _ hx => by simp [hx])]
      symm;unfold m
      simp only [smul_eq_mul,av]; apply sites_tsum L U U; intro v hv
      have hz : attachWeight L A v = 0 := Finset.sum_eq_zero fun x hx =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Bridge.interaction_nonneg ..)).mp hv _ (ha hx)
      simp [hz]
    simp only [← he,smul_eq_mul,T,Complex.ofReal_tsum,Complex.ofReal_mul]
  refine ⟨by rw [h,Complex.ofReal_re],?_⟩;rintro rfl
  have hh := (Auxiliary884.shapeIntegral hL hb A A (percolationMeasure L β) (r := 1) zero_le_one (fun B => by rw [one_mul];rfl)
    (f := fun X => (f X : ℂ)) hc (by simpa using hf)).2.1
  rw [Complex.ofReal_one,one_mul,h] at hh; apply Complex.ofReal_injective; rw [F18.mergerError,← integral_complex_ofReal,← hh]
  exact integral_congr_ae (ae_of_all _ fun ω => by
    dsimp only;rw [Complex.ofReal_tsum];exact tsum_congr fun B => by simp only [finLift];split <;> simp)

private theorem outer_eq (L : ℕ) (β : ℝ≥0) (U : Block) (t : Site → Site → ℝ) (ω : Config) : outer L β U t (closeAt U ω) =
      ∑ b ∈ U, ∑ c ∈ U, ((∑ v ∈ sites L U U, attachWeight L U v * finLift (diffK L β U c b) (clusterOff U ω v)) +
        2 * ∑ v ∈ sites L U U, attachWeight L {c} v * finLift (extra L β U b) (clusterOff U ω v)) * t c b := by
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]; simp_rw [Finset.sum_comm (s := U) (t := sites L U U)]; unfold outer
  refine Finset.sum_congr rfl fun v hv => ?_; rw [clusterOff_of_notMem (Finset.mem_filter.mp hv).2]; simp only [finLift];split
  · simp only [delta,Finset.mul_sum,mul_add,add_mul,Finset.sum_add_distrib,attachWeight,Finset.sum_singleton]
    rw [Finset.sum_comm,Finset.sum_comm (f := fun u b => interaction L (v-u) * (2 * extra L β U b _ * t u b))]; congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm];simp only [Finset.sum_mul,mul_assoc]
    · exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  simp

private theorem outer_av (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (t : Site → Site → ℝ) :
    (∫ ω, outer L β U t (closeAt U ω) ∂percolationMeasure L β) = ∑ b ∈ U, ∑ c ∈ U, (signed L β U c b + 2 * app L β U c b) * t c b := by
  have hc := cap_nonneg L β
  have h₁ (c b X) : ‖diffK L β U c b X‖ ≤ (cap L β + cap L β) * sz X ^ 0 := by
    rw [pow_zero,mul_one];exact (norm_sub_le ..).trans (add_le_add (valK_bound hL hb le_rfl ..) (valK_bound hL hb le_rfl ..))
  have h₂ (b X) : ‖extra L β U b X‖ ≤ cap L β * sz X ^ 1 := by
    rw [pow_one,mul_comm,sz,← nsmul_eq_mul,← Finset.sum_const]; exact (norm_sum_le ..).trans (Finset.sum_le_sum fun _ _ => valK_bound hL hb le_rfl ..)
  let V := sites L U U; have i₁ c b v := (lint hb (add_nonneg hc hc) (h₁ c b) U v).const_mul (attachWeight L U v)
  have i₂ c b v := (lint hb hc (h₂ b) U v).const_mul (attachWeight L {c} v)
  have i c b := (((integrable_finsetSum V (fun v _ => i₁ c b v)).add ((integrable_finsetSum V (fun v _ => i₂ c b v)).const_mul 2)).mul_const (t c b))
  simp_rw [outer_eq]; erw [integral_finsetSum U (fun b _ => integrable_finsetSum U (fun c _ => i c b))]; refine Finset.sum_congr rfl fun b _ => ?_
  erw [integral_finsetSum U (fun c _ => i c b)]; refine Finset.sum_congr rfl fun c hc' => ?_
  erw [integral_mul_const,integral_add (integrable_finsetSum V (fun v _ => i₁ c b v))
    ((integrable_finsetSum V (fun v _ => i₂ c b v)).const_mul 2),integral_const_mul,
    integral_finsetSum V (fun v _ => i₁ c b v),integral_finsetSum V (fun v _ => i₂ c b v)]
  simp_rw [integral_const_mul]
  exact congrArg (· * t c b) (congrArg₂ (· + ·) ((eval_sites hL hb (le_refl U) (add_nonneg hc hc) (h₁ c b)).2 rfl).symm
    (congrArg (2 * ·) (eval_sites hL hb (Finset.singleton_subset_iff.mpr hc') hc (h₂ b)).1.symm))

-- Fixing the seed and its internal open bonds fixes every clock used by the test.
private def seed (i : Block × Finset Bond) : Set Config := {ω | cluster ω 0 = ↑i.1 ∧ bonds ω i.1 = i.2}
private theorem seed_meas' (i : Block × Finset Bond) : MeasurableSet (seed i) := by
  have h : seed i = {ω | cluster ω 0 = ↑i.1} ∩ ⋂ e : Bond, {ω : Config | (e ∈ toBonds i.1.sym2 ∧ ω e = true) ↔ e ∈ i.2} := by
    ext ω; simp [seed,bonds,Finset.ext_iff]
  rw [h]; refine (measurableSet_cluster_eq ..).inter (MeasurableSet.iInter fun e => ?_)
  by_cases he : e ∈ i.2
  · simpa only [he,iff_true] using ms_const_and (e ∈ toBonds i.1.sym2) (ms_open e)
  simpa only [he,iff_false,Set.compl_ofPred] using (ms_const_and (e ∈ toBonds i.1.sym2) (ms_open e)).compl

-- Only bonds touching the seed determine the conditioning event.
private theorem condition (L : ℕ) (β : ℝ≥0) (i : Block × Finset Bond) (hi : 0 ∈ i.1)
    {g : Config → ℝ} (hg : Measurable g) :
    let μ := percolationMeasure L β
    (∫ ω in seed i, g (closeAt i.1 ω) ∂μ) = μ.real (seed i) * ∫ ω, g (closeAt i.1 ω) ∂μ := by
  intro μ
  have det : Auxiliary150.determined (Auxiliary150.touching i.1) (seed i) := by
    intro ω η ha
    have h : bonds ω i.1 = bonds η i.1 := by
      refine Finset.filter_congr fun e he => ?_
      obtain ⟨⟨u,v⟩,h⟩ := Quot.exists_rep e.val
      have hu : u ∈ e.val := h ▸ Sym2.mem_mk_left ..
      rw [ha e ⟨u,Finset.mem_sym2_iff.mp (mem_toBonds.mp he) _ hu,hu⟩]
    simp only [seed,Set.mem_ofPred_eq,h,Auxiliary59.cluster_eq_of_agree_touching _ _ hi ω η ha]
  have hm : (μ.restrict (seed i)).map (closeAt i.1) = μ (seed i) • μ.map (closeAt i.1) := by
    ext S hS
    rw [Measure.map_apply (measurable_closeAt _) hS,smul_apply,Measure.map_apply (measurable_closeAt _) hS,
      Measure.restrict_apply (hS.preimage (measurable_closeAt _)),Set.inter_comm,smul_eq_mul,show μ = _ from percolationMeasure_eq_bernoulliPi L β]
    apply Auxiliary150.bernoulli_inter _ disjoint_compl_right (seed_meas' i) (hS.preimage (measurable_closeAt _)) det
    intro ω η ha
    have h : closeAt i.1 ω = closeAt i.1 η := by
      funext e;unfold closeAt;split
      · rfl
      exact ha e (by assumption)
    simp only [Set.mem_preimage,h]
  rw [← integral_map (measurable_closeAt _).aemeasurable hg.aestronglyMeasurable,hm,integral_smul_measure,
    integral_map (measurable_closeAt _).aemeasurable hg.aestronglyMeasurable];rfl

private theorem seed_clock {i : Block × Finset Bond} {ω : Config} (hw : ω ∈ seed i) {c : Site} (hc : c ∈ i.1) (b : Site) :
    pivotalDist ω c b = pivotalDist (fun e => decide (e ∈ i.2)) c b := by
  obtain ⟨hu,he⟩ := hw
  refine Auxiliary671.pivotal_agree (q := ω) le_rfl (fun e => ?_) c b ?_
  · rw [← he];simp [bonds,Bool.le_iff_imp]
  rw [cluster_eq_of_mem (show c ∈ cluster ω 0 by rw [hu];exact hc),hu,← he]
  intro x hx y hy hxy
  simp [bonds,mem_toBonds,Finset.mem_coe.mp hx,Finset.mem_coe.mp hy]

-- The conditional exterior average cancels the two append terms and the same-side change.
private theorem zero_mean (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (D : Config → ℝ) (hi : Integrable D (percolationMeasure L β))
    (he : ∀ ω (U : Block), cluster ω 0 = (U : Set Site) → D ω =
      incoming L β φ ω - weighted (intl L β φ) ω +
      (∑ b ∈ U, ∑ c ∈ U, (signed L β U c b + 2 * app L β U c b) * φ (pivotalDist ω c b)) / (U.card : ℝ)) :
    (∫ ω, D ω ∂percolationMeasure L β) = 0 := by
  let μ := percolationMeasure L β
  have hd : Pairwise (Function.onFun Disjoint seed) := by
    rintro ⟨U,E⟩ ⟨V,F⟩ h
    refine Set.disjoint_left.mpr fun ω ⟨hu,he⟩ ⟨hv,hf⟩ => ?_
    have e : U = V := Finset.coe_inj.mp (hu.symm.trans hv)
    subst V;exact h (Prod.ext rfl (he.symm.trans hf))
  have hc : (⋃ i, seed i) =ᵐ[μ] Set.univ := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
    simp only [Set.mem_univ,iff_true,Set.mem_iUnion]
    exact ⟨(blk ω 0,bonds ω (blk ω 0)),(blk_eq (hw 0)).symm,rfl⟩
  have hs := (hasSum_integral_iUnion seed_meas' hd hi.integrableOn).tsum_eq
  rw [setIntegral_congr_set hc,setIntegral_univ] at hs
  rw [← hs];refine Eq.trans (tsum_congr (g := fun _ => (0:ℝ)) ?_) (tsum_zero); intro i
  rcases (seed i).eq_empty_or_nonempty with h|⟨η,hη⟩
  · simp [h]
  let U := i.1
  have hu : 0 ∈ U := by rw [← Finset.mem_coe,← show cluster η 0 = ↑U from hη.1];exact mem_cluster_self ..
  let t (c b : Site) := φ (pivotalDist (fun e => decide (e ∈ i.2)) c b)
  let m := ∑ b ∈ U, ∑ c ∈ U, (signed L β U c b + 2 * app L β U c b) * t c b
  have hm : Measurable (outer L β U t) := Finset.measurable_fun_sum _ fun v _ =>
    Finset.measurable_fun_sum _ fun _ _ => ((Auxiliary52.meas_finLift _).comp (Bridge.measurable_cluster v)).const_mul _
  have hh := condition L β i hu hm
  have ha : (fun ω => m / (U.card : ℝ) - D ω) =ᵐ[μ.restrict (seed i)]
      (fun ω => outer L β U t (closeAt U ω) / (U.card : ℝ)) := by
    filter_upwards [ae_restrict_mem (seed_meas' i),(Auxiliary45.ae_all_clusters_finite hb).filter_mono (ae_restrict_le ..)] with ω hw hf
    have hg : cluster ω 0 = ↑U := hw.1
    rw [he ω U hg,incoming_eq hg hf,outer_eq,outer_eq]
    have ht (c) (hc : c ∈ U) (b) : φ (pivotalDist ω c b) = t c b := congrArg φ (seed_clock hw hc b)
    unfold m
    simp +contextual only [ht];ring
  have h := integral_congr_ae ha
  rw [integral_sub (integrable_const _) hi.integrableOn,integral_const,integral_div,hh,outer_av hL hb] at h
  simp only [Measure.restrict_apply_univ,Measure.real,smul_eq_mul] at h
  exact sub_eq_self.mp (by simpa only [mul_div_assoc,μ,U,m,measureReal_def] using h)

private theorem combine (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ) (ω : Config)
    (U : Block) (hu : cluster ω 0 = ↑U) :
    obs (dClock L β) φ ω = 2 * flowG L β * chiReal L β * obs (valK L β) φ ω +
      obs (src L β) φ ω + obs (err L β) φ ω +
      (∑ b ∈ U, ∑ c ∈ U, (signed L β U c b + 2 * app L β U c b) * φ (pivotalDist ω c b)) / (U.card : ℝ) := by
  have flip (f : Site → Site → ℝ) : (∑ b ∈ U, ∑ c ∈ U, f c b * φ (pivotalDist ω b c)) =
      ∑ b ∈ U, ∑ c ∈ U, f b c * φ (pivotalDist ω b c) := by
    rw [Finset.sum_comm];exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by rw [sym_dist]
  rw [Finset.sum_comm (f := fun b c => (signed L β U c b + 2 * app L β U c b) * φ (pivotalDist ω c b))]
  simp only [obs,weighted,hu,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast,err,
    dClock_eq hL hb,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,flip (src L β U),flip (app L β U)]
  simp only [mul_assoc,← Finset.mul_sum]
  ring

-- Combine the fixed-seed derivative with the switched jump sum before estimating the remainder.
private theorem exchange (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    let a := switchingFactor L β
    let step := obs (valK L β) (clockGeneratorTest φ)
    let R := (2 * flowG L β * chiReal L β) • obs (valK L β) φ + a • step + obs (src L β) φ +
      (obs (err L β) φ + weighted (intl L β φ))
    Integrable R (percolationMeasure L β) → (∫ ω, rate L φ β ω ∂percolationMeasure L β) =
      ∫ ω, R ω ∂percolationMeasure L β := by
  intro a step R hr
  obtain ⟨hin,hj,hs⟩ := swapped hL hp hb φ hφ
  have ht := (signed_average hb (step_integrable hb hφ)).1
  have hd := obs_int hb hφ (by have := mp L β 1;have := mp L β 2;positivity) (dClock_bound hL hb le_rfl)
  let B := obs (dClock L β) φ + a • step
  have hi := hd.add (ht.smul a)
  have hz := zero_mean hL hb φ (B + incoming L β φ - R) ((hi.add hin).sub hr) (by
    intro ω U hu
    simp only [B,R,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,combine hL hb φ ω U hu];ring)
  rw [integral_sub' (hi.add hin) hr,integral_add' hi hin,hs,← integral_const_mul,← integral_add hi (hj.const_mul a)] at hz
  refine (integral_congr_ae ?_).trans (sub_eq_zero.mp hz)
  filter_upwards with ω
  simp only [rate,a,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring

private theorem scalar (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|))
    (hint : Integrable (weighted (Auxiliary631.intl L β φ)) (percolationMeasure L β)) :
    let H (b : ℝ) := ∫ N, φ N ∂clockMuH L b.toNNReal
    let R := derivWithin H (Set.Ici 0) (β : ℝ) - (2 * flowG L β * chiReal L β * H β +
      switchingFactor L β * (∫ N, clockGeneratorTest φ N ∂clockMuH L β) +
      cycleUnitU L β 3 * clockCycleSource L β φ)
    DifferentiableAt ℝ H (β : ℝ) ∧ |R| ≤ (⨆ N, |φ N|) * clockRhoH L β + |rootBracketReal L β (Auxiliary631.intl L β φ)| := by
  intro H R; have hd := scalar_derivative hL hp hb φ hφ; refine ⟨hd.differentiableAt,?_⟩; obtain ⟨hi,he⟩ := rem_bound hL hb hφ
  obtain ⟨hj,hj'⟩ := signed_average hb (step_integrable hb hφ); have ht := obs_int hb hφ (cap_nonneg L β) (valK_bound hL hb le_rfl)
  have hs := obs_int hb hφ (f := src L β) (mul_nonneg (mp L β 1) (mp L β 2)) fun U a c =>
    (Complex.abs_re_le_norm _).trans ((Auxiliary884.sourceReg hL hb (f := fun _ => 1) (by simp) U a c).2 β le_rfl)
  obtain ⟨D,hD⟩ := hφ; have hu (n) : |φ n| ≤ D := hD (Set.mem_range_self n); let G := 2 * flowG L β * chiReal L β; let a := switchingFactor L β
  let P := G • obs (valK L β) φ + a • obs (valK L β) (clockGeneratorTest φ) + obs (src L β) φ; have hP := ((ht.smul G).add (hj.smul a)).add hs
  have hE : (∫ ω, rate L φ β ω ∂percolationMeasure L β) = ∫ ω, (P + (obs (err L β) φ + weighted (Auxiliary631.intl L β φ))) ω ∂percolationMeasure L β :=
    exchange hL hp hb φ ⟨D,hD⟩ (hP.add (hi.add hint))
  have hr : R = (∫ ω, obs (err L β) φ ω ∂percolationMeasure L β) + rootBracketReal L β (Auxiliary631.intl L β φ) := by
    unfold R H; rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg), Real.toNNReal_coe, average hb hu, hj',src_avg hL hp hb hu,hE]
    rw [integral_add' hP (hi.add hint), integral_add' hi hint, integral_add' ((ht.smul G).add (hj.smul a)) hs, integral_add' (ht.smul G) (hj.smul a)]
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]; unfold rootBracketReal weighted G a; ring
  rw [hr]; exact (abs_add_le ..).trans (add_le_add he le_rfl)

end

end Auxiliary633

set_option linter.unusedVariables false in
theorem clock_generator_normalized_error_bound_of_inputs
    (h_clock_rank_one_attachment_and_pair_errors : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let Md (m : ℕ+) (A F : Set Site) :=
          ENNReal.ofReal (finLift (fun A' => finLift (clockPairDeficit L β m A') F) A)
        let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
        let U₂ := cycleUnitU L β 2
        let ζ := zetaReal L β
        0 < G * χ ∧ 0 < U₂ ∧ 0 < ζ ∧
        clockRhoH L β / (G * χ * U₂) + clockRhoM L β / (G * χ * U₂ * ζ) ≤ C * lam ^ c ∧
        pair (fun A F => Y A F * (Md 1 A F + Md 2 A F + (Z A + Z F) * Md 1 A F)) ≤
          ENNReal.ofReal (C * lam ^ (1 + c)))
    (h_clock_generator_internal_bond_bound : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)),
    open Classical in
    let joined (ω : Bond → Bool) (b c : Site) (e : Bond) : Set Bond :=
      {d ∈ pivotalBonds ω b c |
        ∃ u ∈ e.val, ∃ v ∈ e.val,
          u ∈ cluster (Function.update ω d false) b ∧
          v ∉ cluster (Function.update ω d false) b}
    let internal (ω : Bond → Bool) (A : Set Site) := finLift (fun F =>
      ∑ e ∈ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = false),
        bondRate L e * ∑ b ∈ F, ∑ c ∈ F, clockDeficit L β F 1 1 b c *
          (φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c))) A
    let G := flowG L β
    let χ := chiReal L β
    let pair (f : Set Site → Set Site → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (G * χ ^ 2)
    let Y (A B : Set Site) := mergeRate L A B / ENNReal.ofReal (G * χ)
    let Md (A B : Set Site) :=
      ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β 1 F) B) A)
    let p := pair (fun A B => Y A B * Md A B)
    let raw := rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        mergeRate L A B ^ 2 * ENNReal.ofReal ((G * χ) ^ 2) *
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * Md A B)
    (∀ (ω : Bond → Bool) (b c : Site) (e : Bond), c ∈ cluster ω b →
      ω e = false → (∀ u ∈ e.val, u ∈ cluster ω b) →
      pivotalDist ω b c =
        pivotalDist (Function.update ω e true) b c + (joined ω b c e).ncard ∧
      |φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)| ≤
        (clockDiscreteLip φ).toReal * (joined ω b c e).ncard) ∧
    Integrable (fun ω => internal ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) ∧
    clockDiscreteLip φ < ⊤ ∧ raw < ⊤ ∧ p < ⊤ ∧
    (switchingFactor L β)⁻¹ * raw.toReal = clockScale L β * G ^ 3 * χ ^ 4 * p.toReal ∧
    |rootBracketReal L β internal| ≤
      clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * p.toReal)
    (h_clock_generator_raw_volume_equation : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)),
    let H (b : ℝ) := ∫ N, φ N ∂clockMuH L b.toNNReal
    let M (b : ℝ) := ∫ N, φ N ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
    let Mstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂(clockMuZH L b + clockMuK L b)
    let Mrhs (b : ℝ≥0) :=
      3 * flowG L b * chiReal L b * M b + switchingFactor L b * Mstep b +
        flowG L b * (volumeMoment L b 2).toReal * (1 + vRate L b / 3) * H b +
        cycleUnitU L b 3 * zetaReal L b * clockVolumeSource L b φ
    let G := flowG L β
    let χ := chiReal L β
    let ζ := zetaReal L β
    let pair (f : Set Site → Set Site → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (G * χ ^ 2)
    let Y (A B : Set Site) := mergeRate L A B / ENNReal.ofReal (G * χ)
    let Md (j : ℕ+) (A B : Set Site) :=
      ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β j F) B) A)
    let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
    let pairM := pair (fun A B => Y A B * ((Z A + Z B) * Md 1 A B + Md 2 A B))
    Integrable φ (clockMuH L β) ∧
    Integrable φ (clockMuZH L β + clockMuK L β) ∧
    Integrable (clockGeneratorTest φ) (clockMuZH L β + clockMuK L β) ∧
    Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * φ p.1)
      (F18.sourceLaw L β) ∧
    DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
    clockDiscreteLip φ < ⊤ ∧ pairM < ⊤ ∧
    ∃ RM : ℝ,
      HasDerivWithinAt M (Mrhs β + RM) (Set.Ici 0) (β : ℝ) ∧
      |RM| ≤ (⨆ N, |φ N|) * clockRhoM L β +
        clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * ζ * pairM.toReal)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ φ : ℕ → ℝ, BddAbove (Set.range fun N => |φ N|) →
          let H (b : ℝ) := ∫ N, φ N ∂clockMuH L b.toNNReal
          let M (b : ℝ) := ∫ N, φ N ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
          let Hstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂clockMuH L b
          let Mstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂(clockMuZH L b + clockMuK L b)
          let Hrhs (b : ℝ≥0) :=
            2 * flowG L b * chiReal L b * H b + switchingFactor L b * Hstep b +
              cycleUnitU L b 3 * clockCycleSource L b φ
          let Mrhs (b : ℝ≥0) :=
            3 * flowG L b * chiReal L b * M b + switchingFactor L b * Mstep b +
              flowG L b * (volumeMoment L b 2).toReal * (1 + vRate L b / 3) * H b +
              cycleUnitU L b 3 * zetaReal L b * clockVolumeSource L b φ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let U₂ := cycleUnitU L β 2
          let RH := derivWithin H (Set.Ici 0) (β : ℝ) - Hrhs β
          let RM := derivWithin M (Set.Ici 0) (β : ℝ) - Mrhs β
          DifferentiableAt ℝ H (β : ℝ) ∧ DifferentiableAt ℝ M (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          Integrable φ (clockMuH L β) ∧ Integrable (clockGeneratorTest φ) (clockMuH L β) ∧
          Integrable (fun p : ℕ × ℕ × Site => φ p.1) (F18.sourceLaw L β) ∧
          Integrable φ (clockMuZH L β + clockMuK L β) ∧
          Integrable (clockGeneratorTest φ) (clockMuZH L β + clockMuK L β) ∧
          Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * φ p.1)
            (F18.sourceLaw L β) ∧
          0 < G * χ ∧ 0 < U₂ ∧ 0 < ζ ∧ clockDiscreteLip φ < ⊤ ∧
          |RH| / (G * χ * U₂) + |RM| / (G * χ * U₂ * ζ) ≤
            C * flowLambda L β ^ c * ((⨆ N, |φ N|) + clockScale L β * (clockDiscreteLip φ).toReal) := by
  obtain ⟨c, hc, τ₀, hτ₀, hr⟩ := h_clock_rank_one_attachment_and_pair_errors Cb CopAbs δ
    M_B c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨c, hc, τ₀, hτ₀, ?_⟩
  intro τ ht ht' Klook po co mo to' Re ae rr rt rc CI Cweak Cop Cp Cm Cf
    Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv
  obtain ⟨C, hC, L₀, hlarge⟩ := hr τ ht ht' Klook po co mo to' Re ae rr rt rc CI Cweak
    Cop Cp Cm Cf Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv
  refine ⟨2 * C, by positivity, max 1 L₀, ?_⟩
  intro L hL T hentry hstop β hβ ht₀ htT φ hφ H M Hstep Mstep Hrhs Mrhs G χ ζ U₂ RH RM
  obtain ⟨hL, hL₀⟩ := max_le_iff.mp hL
  have hpos := Auxiliary593.pos_of_entry hL ((div_le_self (sq_nonneg (entryR L))
    (by norm_num : (1:ℝ) ≤ 32)).trans ht₀)
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hl := flowLambda_pos hL (NNReal.coe_pos.mpr hpos) hβ'
  have hχ := chiReal_pos hβ'
  obtain ⟨hg, hu, hz, hρ, hp⟩ := hlarge L hL₀ T hentry hstop β hβ ht₀ htT
  have hG : 0 < G := pos_of_mul_pos_left hg hχ.le
  have hn : 0 < clockScale L β := div_pos hg (Auxiliary631.switchingFactor_pos hL hpos)
  obtain ⟨hi, hm, hms, hmv, hv, hlip, -, r, hd, he⟩ :=
    h_clock_generator_raw_volume_equation L hL β hpos hβ φ hφ
  obtain ⟨-, hint, -, -, -, -, hb⟩ := h_clock_generator_internal_bond_bound L hL β hpos hβ φ hφ
  have hRM : RM = r := by
    unfold RM
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)]
    exact add_sub_cancel_left _ _
  have hH : DifferentiableAt ℝ H (β : ℝ) ∧
      |RH| ≤ (⨆ N, |φ N|) * clockRhoH L β + |rootBracketReal L β (Auxiliary631.intl L β φ)| := by
    exact Auxiliary633.scalar hL hpos hβ φ hφ hint
  refine ⟨hH.1, (hd.hasDerivAt (Ici_mem_nhds (NNReal.coe_pos.mpr hpos))).differentiableAt, hv,
    hi, Auxiliary633.step_integrable hβ hφ, Auxiliary633.source_integrable hL hpos hβ hφ,
    hm, hms, hmv, hg, hu, hz, hlip, ?_⟩
  rw [hRM]
  let Y (A B : Set Site) := mergeRate L A B / ENNReal.ofReal (G * χ)
  let Md (j : ℕ+) (A B : Set Site) :=
    ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β j F) B) A)
  let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
  have hpair := Auxiliary633.pair_bounds (L := L) (β := β) (Y := Y) (Z₁ := Md 1) (Z₂ := Md 2)
    (Z₃ := fun A B => (Z A + Z B) * Md 1 A B) (d := ENNReal.ofReal (G * χ ^ 2))
    (r := C * flowLambda L β ^ (1 + c)) (by positivity) hp
  exact Auxiliary633.normalize hG hχ hu hz hl (cycleUnitU_two L β) hC
    ((abs_nonneg _).trans (le_ciSup hφ 0)) (mul_nonneg hn.le ENNReal.toReal_nonneg)
    hρ hpair.1 hpair.2 (hH.2.trans (add_le_add le_rfl hb)) he

end Z6
