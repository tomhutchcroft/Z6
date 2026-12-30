module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
public import Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import all Z6.Proofs.ClockGeneratorNormalizedErrorBoundAux
import all Z6.Proofs.ClockGeneratorNormalizedErrorBound
import all Z6.Proofs.SwitchingLemmaTsum
import Z6.Proofs.ClockOrderedContactSwitchingAlt
import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.Rerooting
import Z6.Combinatorics.PivotalOrder
import Z6.Defs.EntryStanding
import Z6.Proofs.EntryEarlyPivotalAndSmallSeedEstimates
import Z6.Proofs.ClockGeneratorSeedMergerTerms
import Z6.Foundations.TwoPoint.Translation
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.ClockGenuineTwoContactPathIdentityAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux4

/-!
# Appended-gap switching for the fixed-seed exterior derivative

A cluster appended to the seed through a closed contact is switched open. Re-rooting turns the
result into the clock measure of the gap sum.
-/

open MeasureTheory Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

public section

namespace Z6
namespace ClockGeneratorFixedSeedExteriorDerivative

section
noncomputable section
open Auxiliary545 Auxiliary629 Auxiliary633 Auxiliary671 Auxiliary631 Classical Set Function TreeWitnesses
open Auxiliary218 (mkBond mkBond_val)
variable {L : ℕ} {β : ℝ≥0}

private theorem gapA_gap_clock_sum (φ : ℕ → ℝ) {ω : Config} {b c : Site} (hc : c ∈ cluster ω b)
    (A : Bond → Block) (ha : ∀ e, cluster (update ω e false) b = ↑(A e))
    (S : Finset Bond) (hs : ∀ e ∈ S, ω e = true) (ht : ∀ e ∈ pivotalBonds ω b c, e ∈ S) :
    ∑ e ∈ S, (if c ∈ A e then 0 else φ (pivotalDist (update ω e false) b (near (A e) e))) =
      ∑ j ∈ Finset.range (pivotalDist ω b c), φ j := by
  have h1 := gap_sum (fun _ => (1:ℝ)) hc A ha S hs ht
  have h2 := gap_sum φ hc A ha S hs ht
  let X : Bond → ℝ := fun e => if c ∈ A e then 0 else 1
  let Y : Bond → ℝ := fun e => if c ∈ A e then 0 else φ (pivotalDist (update ω e false) b (near (A e) e))
  have e1 (e : Bond) : (1:ℝ) - Auxiliary633.gain (fun _ => 1) ω e (A e) b c = 3 * X e := by
    simp only [Auxiliary633.gain, X]; split <;> ring
  have e2 (e : Bond) : φ (pivotalDist ω b c) - Auxiliary633.gain φ ω e (A e) b c = X e * φ (pivotalDist ω b c) + 2 * Y e := by
    simp only [Auxiliary633.gain, X, Y]; split <;> ring
  simp only [e1, e2, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, clockGeneratorTest,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1 h2
  have hX : ∑ e ∈ S, X e = pivotalDist ω b c := by linarith
  rw [hX] at h2
  change ∑ e ∈ S, Y e = _
  linarith

-- The appended part of a cut: only marks on the far side of the bond, at the gap of the near end.
private def gapA_xgain (φ : ℕ → ℝ) (ω : Config) (e : Bond) (A : Block) (b c : Site) : ℝ :=
  if c ∈ A then 0 else φ (pivotalDist (update ω e false) b (near A e))
private def gapA_row (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) (e : Bond) (U A : Block) : ℝ :=
  (∑ b ∈ A, ∑ c ∈ U, valK L β U c b * gapA_xgain φ ω e A b c) / (A.card : ℝ)
private def gapA_edge (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) (x : Site) (e : Bond) : ℝ :=
  if e ∈ Auxiliary633.bonds ω (blk ω x) then gapA_row L β φ ω e (blk ω x) (blk (update ω e false) x) else 0

private theorem gapA_edge_shift (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (z : Site) (ω : Config) (x : Site) (e : Bond) :
    gapA_edge L β φ (shiftConfig z ω) (x+z) (bondTranslate z e) = gapA_edge L β φ ω x e := by
  have hi := add_left_injective z
  have him (u : Site) (A : Block) : u + z ∈ A.image (· + z) ↔ u ∈ A := by simp
  have hm : bondTranslate z e ∈ Auxiliary633.bonds (shiftConfig z ω) ((blk ω x).image (· + z)) ↔ e ∈ Auxiliary633.bonds ω (blk ω x) := by
    simp only [Auxiliary633.bonds,Finset.mem_filter,shiftConfig_apply_bondTranslate,mem_toBonds,Finset.mem_sym2_iff]; refine and_congr ?_ Iff.rfl
    simp only [show (bondTranslate z e).val = Sym2.map (· + z) e.val from rfl,Sym2.mem_map]
    exact ⟨fun h u hu => (him u _).mp (h _ ⟨u,hu,rfl⟩),by rintro h _ ⟨u,hu,rfl⟩;exact Finset.mem_image_of_mem _ (h u hu)⟩
  unfold gapA_edge;rw [blk_shift,update_shift,blk_shift]; refine if_congr hm ?_ rfl; by_cases hf : (cluster ω x).Finite
  · have hA := blk_eq (hf.subset (cluster_mono (update_le ω e) x))
    simp only [gapA_row,Finset.sum_image hi.injOn,Finset.card_image_of_injective _ hi,valK,clockDeficit_translate]; congr 1
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => congrArg (_ * ·) ?_
    have ha : cluster (update ω e false) b = (blk (update ω e false) x : Set Site) :=
      (cluster_eq_of_mem (show b ∈ cluster (update ω e false) x by rw [← hA];exact hb)).trans hA.symm
    simp only [gapA_xgain,him,update_shift]; split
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
  simp [gapA_row,blk,hf]

private theorem gapA_edge_meas (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (x : Site) (e : Bond) :
    Measurable fun ω => gapA_edge L β φ ω x e := by
  let g (p : Config × Block × Block) := if e ∈ Auxiliary633.bonds p.1 p.2.1 then gapA_row L β φ p.1 e p.2.1 p.2.2 else 0
  have hg : Measurable g := by
    apply measurable_from_prod_countable_left; rintro ⟨U,A⟩
    have hm : MeasurableSet {ω | e ∈ Auxiliary633.bonds ω U} := by
      simp only [Auxiliary633.bonds,Finset.mem_filter]; exact ms_const_and _ (ms_open e)
    refine Measurable.ite hm ?_ measurable_const; change Measurable (fun ω => gapA_row L β φ ω e U A); unfold gapA_row
    exact (Finset.measurable_fun_sum A fun b _ => Finset.measurable_fun_sum U fun c _ =>
      (show Measurable (fun ω => gapA_xgain φ ω e A b c) by
        unfold gapA_xgain; by_cases h : c ∈ A
        · simp only [h,↓reduceIte];exact measurable_const
        · simp only [h,↓reduceIte];exact (measurable_phi_pivotalDist φ b (near A e)).comp
            (measurable_update_const e false)).const_mul (valK L β U c b)).div_const (A.card : ℝ)
  exact hg.comp (f := fun ω => (ω,blk ω x,blk (update ω e false) x))
    (measurable_id.prodMk ((blk_meas x).prodMk ((blk_meas x).comp (measurable_update_const e false))))

-- Re-rooted over the seed, the appended parts give the seed average of the gap sum.
private theorem gapA_mean (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) {ω : Config} (hf : (cluster ω 0).Finite) :
    (∑ x ∈ blk ω 0, ∑' e, gapA_edge L β φ ω x e) / ((blk ω 0).card : ℝ) =
      obs (valK L β) (fun n => ∑ j ∈ Finset.range n, φ j) ω := by
  let U := blk ω 0; have hu : ↑U = cluster ω 0 := blk_eq hf
  have h (b) (hb : b ∈ U) : cluster ω b = ↑U := (cluster_eq_of_mem (show b ∈ cluster ω 0 by rw [← hu];exact hb)).trans hu.symm
  have he (x) (hx : x ∈ U) : (∑' e, gapA_edge L β φ ω x e) =
      ∑ e ∈ Auxiliary633.bonds ω U, gapA_row L β φ ω e U (blk (update ω e false) x) := by
    have hx' : blk ω x = U := Finset.coe_inj.mp ((blk_eq ((h x hx).symm ▸ U.finite_toSet)).trans (h x hx))
    simp only [gapA_edge,hx'];rw [tsum_eq_sum (s := Auxiliary633.bonds ω U) (fun e he => ite_eq_right he)]; exact Finset.sum_congr rfl fun _ he => ite_eq_left he
  change (∑ x ∈ U, _) / (U.card : ℝ) = _
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  have hd (e) := distribute hu e (fun A b => ∑ c ∈ U, valK L β U c b * gapA_xgain φ ω e A b c)
  simp only [gapA_row,hd,obs,weighted,← hu,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,
    ENNReal.toReal_natCast]
  congr 1
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c hc => ?_
  have hc' : c ∈ cluster ω b := by rw [h b hb];exact hc
  have hs := gapA_gap_clock_sum φ hc' (fun e => blk (update ω e false) b)
    (fun e => (blk_eq (((h b hb).symm ▸ U.finite_toSet : (cluster ω b).Finite).subset (cluster_mono (update_le ω e) b))).symm)
    (Auxiliary633.bonds ω U) (fun _ he => (Finset.mem_filter.mp he).2) (by
      intro e he; obtain ⟨u,v,hed,hu',-⟩ := cut_ends he; have hh := cluster_update_true_merge hed hu' (mem_cluster_self _ v)
      rw [update_idem,update_eq_self_iff.mpr he.1.symm,h b hb] at hh
      exact Finset.mem_filter.mpr ⟨mem_toBonds.mpr (hed.symm ▸ Finset.mk_mem_sym2_iff.mpr
        ⟨show u ∈ (U : Set Site) by rw [hh];exact Or.inl hu',show v ∈ (U : Set Site) by rw [hh];exact Or.inr (mem_cluster_self ..)⟩),he.1⟩)
  rw [← Finset.mul_sum]; simp only [gapA_xgain] at hs ⊢; rw [hs, sym_dist ω c b]

-- The open-bond sum is integrable: at most `|K₀|^2` bonds, each row bounded by `|K₀| cap D`.
private theorem gapA_edge_int (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ}
    (hφ : BddAbove (Set.range fun N => |φ N|)) :
    (∫⁻ ω, ∑' e, ‖gapA_edge L β φ ω 0 e‖ₑ ∂percolationMeasure L β) ≠ ⊤ := by
  obtain ⟨D,hD⟩ := hφ; have hd (n) : |φ n| ≤ D := hD (Set.mem_range_self n)
  have hd' := (abs_nonneg _).trans (hd 0); let C := cap L β; have hc := cap_nonneg L β
  let H (ω : Config) := ((cluster ω 0).encard : ℝ≥0∞).toReal ^ 3 * (C*D)
  have hi : Integrable H (percolationMeasure L β) := by
    simpa only [H,ENNReal.toReal_pow] using (integrable_toReal_of_lintegral_ne_top
      (measurable_encard_cluster.pow_const 3).aemeasurable (volumeMoment_lt_top hb 3).ne).mul_const (C*D)
  have he : ∀ᵐ ω ∂percolationMeasure L β, ∑' e, ‖gapA_edge L β φ ω 0 e‖ₑ ≤ ‖H ω‖ₑ := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw; let U := blk ω 0; have hu : ↑U = cluster ω 0 := blk_eq (hw 0)
    rw [tsum_eq_sum (s := Auxiliary633.bonds ω U) (fun e he => by simp [gapA_edge,show e ∉ Auxiliary633.bonds ω (blk ω 0) from he])]
    have hj : (Auxiliary633.bonds ω U).card ≤ U.card ^ 2 := by
      refine (Finset.card_filter_le ..).trans ((Finset.card_le_card_of_injOn Subtype.val
        (fun _ he => mem_toBonds.mp he) Subtype.val_injective.injOn).trans ?_)
      rw [Finset.sym2_eq_image,pow_two,← Finset.card_product];exact Finset.card_image_le
    refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal ((U.card:ℝ)*(C*D))) ?_).trans ?_
    · intro e he
      simp only [gapA_edge,show e ∈ Auxiliary633.bonds ω (blk ω 0) from he,↓reduceIte,← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      let A := blk (update ω e false) 0
      have hn : A.Nonempty := ⟨0,by rw [← Finset.mem_coe,blk_eq ((hw 0).subset (cluster_mono (update_le ω e) 0))];exact mem_cluster_self ..⟩
      change ‖gapA_row L β φ ω e U A‖ ≤ _
      rw [gapA_row,norm_div,Real.norm_of_nonneg (Nat.cast_nonneg _),div_le_iff₀ (by exact_mod_cast hn.card_pos)]
      refine (norm_sum_le ..).trans ?_; rw [mul_comm _ (A.card:ℝ),← nsmul_eq_mul,← Finset.sum_const]
      refine Finset.sum_le_sum fun b _ => (norm_sum_le ..).trans ?_; rw [← nsmul_eq_mul,← Finset.sum_const]; refine Finset.sum_le_sum fun c _ => ?_
      rw [norm_mul];refine mul_le_mul (valK_bound hL hb le_rfl _ _ _) ?_ (norm_nonneg _) hc; unfold gapA_xgain; split
      · simpa using hd'
      exact (Real.norm_eq_abs _).trans_le (hd _)
    · unfold H;rw [Finset.sum_const,nsmul_eq_mul,← hu,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp only [Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast,← ofReal_norm,Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc hd'))).trans_eq (by push_cast;ring)
  exact ((lintegral_mono_ae he).trans_lt hi.2).ne

-- The gap sum grows at most linearly, so it is integrable against the clock measure.
private theorem gapA_gaps_int (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ} (hφ : BddAbove (Set.range fun N => |φ N|)) :
    Integrable (fun n : ℕ => ∑ j ∈ Finset.range n, φ j) (clockMuH L β) := by
  obtain ⟨D,hD⟩ := hφ; have hb' (n : ℕ) : |φ n| ≤ D := hD (Set.mem_range_self n)
  have hp := (abs_nonneg _).trans (hb' 0)
  have hi : Integrable (fun n : ℕ => (n : ℝ) * D) (clockMuH L β) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, eNorm_mul, Real.eNorm_natCast, Real.eNorm_of_nonneg hp]
    exact lt_top_iff_ne_top.mpr (Auxiliary629.clock_finite hb (fun _ => ENNReal.ofReal D) (M := D) (fun _ => le_rfl))
  refine hi.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun n => ?_)
  refine (norm_sum_le ..).trans ?_; simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => hb' i)

-- Switch the open bond, re-root, and count the gaps.
private theorem gapA_switched (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ}
    (hφ : BddAbove (Set.range fun N => |φ N|)) :
    Integrable (fun ω => ∑' e, opened L (fun ω e => gapA_edge L β φ ω 0 e) ω e) (percolationMeasure L β) ∧
    (∫ ω, ∑' e, opened L (fun ω e => gapA_edge L β φ ω 0 e) ω e ∂percolationMeasure L β) =
      switchingFactor L β * ∫ n, (∑ j ∈ Finset.range n, φ j) ∂clockMuH L β := by
  have hm (e) : Measurable fun ω => gapA_edge L β φ ω 0 e := gapA_edge_meas L β φ 0 e
  have ht := gapA_edge_int hL hb hφ
  obtain ⟨ho,he⟩ := switch hL hp (F := fun ω e => gapA_edge L β φ ω 0 e) hm
    (fun ω e hw => by simp [gapA_edge,Auxiliary633.bonds,hw]) ht
  refine ⟨ho,he.trans (congrArg _ ?_)⟩
  let Z (ω : Config) (x : Site) := ∑' e, gapA_edge L β φ ω x e
  have hi : Integrable (fun ω => Z ω 0) (percolationMeasure L β) := ⟨(Measurable.tsum hm).aestronglyMeasurable,
    (lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm).trans_lt (lt_top_iff_ne_top.mpr ht)⟩
  obtain ⟨-,hr'⟩ := reroot hb (Z := Z) (fun x => Measurable.tsum (gapA_edge_meas L β φ x)) (fun z ω x => by
    unfold Z;rw [← (bondTranslate z).tsum_eq];exact tsum_congr (gapA_edge_shift L β φ z ω x)) hi
  change (∫ ω, Z ω 0 ∂percolationMeasure L β) = _
  rw [← hr',(signed_average hb (gapA_gaps_int hb hφ)).2]
  refine integral_congr_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
  exact gapA_mean L β φ (hw 0)

-- The closed side: a contact from the seed and the exterior cluster at its far end.
private def gapA_outer (L : ℕ) (β : ℝ≥0) (U : Block) (t : Site → Site → ℝ) (η : Config) :=
  ∑ b ∈ U, ∑ u ∈ U, ∑ v ∈ sites L U U, attachWeight L {u} v * finLift (extra L β U b) (cluster η v) * t u b

private theorem gapA_opened_eq {ω : Config} {U : Block} (hu : cluster ω 0 = ↑U) (hw : ∀ x, (cluster ω x).Finite)
    (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) :
    (∑' e, opened L (fun ω e => gapA_edge L β φ ω 0 e) ω e) =
      gapA_outer L β U (fun u b => φ (pivotalDist ω u b)) (closeAt U ω) / (U.card : ℝ) := by
  let F : Config → Bond → ℝ := fun ω e => gapA_edge L β φ ω 0 e
  have eq (e : Bond) (h : ω e = false) {V : Block} (hv : cluster (update ω e true) 0 = ↑V) (he : e ∈ toBonds V.sym2) :
      opened L F ω e = bondRate L e * gapA_row L β φ (update ω e true) e V U := by
    have hb : blk (update ω e true) 0 = V := by simp [blk,hv]
    have ha : blk ω 0 = U := by simp [blk,hu]
    simp [opened,h,F,gapA_edge,hb,Auxiliary633.bonds,he,show update ω e false = ω from update_eq_self_iff.mpr h.symm,ha]
  have hs (e : Bond) (h : bondRate L e = 0 ∨ (∀ x ∈ e.val, x ∉ U)) : opened L F ω e = 0 := by
    rcases h with h|h
    · simp [opened,h]
    have he : cluster (update ω e true) 0 = ↑U :=
      (Set.Subset.antisymm (cluster_update_true_subset (Or.inr (by rw [hu];exact h))) (cluster_mono (le_update_true _ _) 0)).trans hu
    have hn : e ∉ toBonds U.sym2 := by
      obtain ⟨⟨u,v⟩,hv⟩ := Quot.exists_rep e.val
      exact fun hm => h u (hv ▸ Sym2.mem_mk_left ..) (Finset.mem_sym2_iff.mp (mem_toBonds.mp hm) _ (hv ▸ Sym2.mem_mk_left ..))
    simp [opened,F,gapA_edge,Auxiliary633.bonds,show blk (update ω e true) 0 = U by simp [blk,he],hn]
  change (∑' e, opened L F ω e) = _
  rw [split_edges L U _ hs]
  have hint : ∑ e ∈ toBonds U.sym2, opened L F ω e = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    by_cases h : ω e = false
    · have hh : cluster (update ω e true) 0 = ↑U := (Set.Subset.antisymm
        (cluster_update_true_subset (Or.inl (by rw [hu];exact Finset.mem_sym2_iff.mp (mem_toBonds.mp he)))) (cluster_mono (le_update_true _ _) 0)).trans hu
      rw [eq e h hh he]; simp +contextual [gapA_row,gapA_xgain]
    · simp [opened,h]
  let t (u b : Site) := φ (pivotalDist ω u b)
  let G (v u b : Site) := attachWeight L {u} v * finLift (extra L β U b) (cluster (closeAt U ω) v) * t u b / (U.card : ℝ)
  have key (v) (hv : v ∈ sites L U U) (u) (hu' : u ∈ U) : opened L F ω (mkBond u v) = ∑ b ∈ U, G v u b := by
    have hn := (Finset.mem_filter.mp hv).2; let e := mkBond u v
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
      rw [he];exact Finset.mk_mem_sym2_iff.mpr ⟨Finset.mem_union_left _ hu',Finset.mem_union_right _ hx⟩)),rate_of he]
    simp only [G,ho,finLift_coe,attachWeight,Finset.sum_singleton,gapA_row,← Finset.sum_div,mul_div_assoc']
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.sum_union hd]
    have h1 (c) (hc : c ∈ U) : gapA_xgain φ (update ω e true) e U b c = 0 := by simp [gapA_xgain,hc]
    have h2 (c) (hc : c ∈ X) : gapA_xgain φ (update ω e true) e U b c = t u b := by
      simp only [gapA_xgain,Finset.disjoint_right.mp hd hc,↓reduceIte]
      rw [update_idem,update_eq_self_iff.mpr h.symm,near_eq he hu' hn,sym_dist]
    have s1 : ∑ c ∈ U, valK L β (U ∪ X) c b * gapA_xgain φ (update ω e true) e U b c = 0 :=
      Finset.sum_eq_zero fun c hc => by rw [h1 c hc,mul_zero]
    have s2 : ∑ c ∈ X, valK L β (U ∪ X) c b * gapA_xgain φ (update ω e true) e U b c =
        (∑ c ∈ X, valK L β (U ∪ X) c b) * t u b := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c hc => by rw [h2 c hc]
    rw [s1,s2]; simp only [extra]; ring
  rw [hint,zero_add,Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun u hu' => key v hv u hu']
  calc _ = ∑ u ∈ U, ∑ v ∈ sites L U U, ∑ b ∈ U, G v u b := Finset.sum_comm
    _ = ∑ u ∈ U, ∑ b ∈ U, ∑ v ∈ sites L U U, G v u b := Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ b ∈ U, ∑ u ∈ U, ∑ v ∈ sites L U U, G v u b := Finset.sum_comm
    _ = _ := by simp only [G,t,gapA_outer,Finset.sum_div]

private theorem gapA_outer_av (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (t : Site → Site → ℝ) :
    (∫ ω, gapA_outer L β U t (closeAt U ω) ∂percolationMeasure L β) = ∑ b ∈ U, ∑ u ∈ U, app L β U u b * t u b := by
  have hc := cap_nonneg L β
  have h₂ (b X) : ‖extra L β U b X‖ ≤ cap L β * sz X ^ 1 := by
    rw [pow_one,mul_comm,sz,← nsmul_eq_mul,← Finset.sum_const]; exact (norm_sum_le ..).trans (Finset.sum_le_sum fun _ _ => valK_bound hL hb le_rfl ..)
  have i₂ (b u v) := ((lint hb hc (h₂ b) U v).const_mul (attachWeight L {u} v)).mul_const (t u b)
  have hr (ω : Config) : gapA_outer L β U t (closeAt U ω) = ∑ b ∈ U, ∑ u ∈ U, ∑ v ∈ sites L U U,
      attachWeight L {u} v * finLift (extra L β U b) (clusterOff U ω v) * t u b := by
    unfold gapA_outer; refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
    rw [clusterOff_of_notMem (Finset.mem_filter.mp hv).2]
  simp_rw [hr]
  rw [integral_finsetSum U (fun b _ => integrable_finsetSum U fun u _ => integrable_finsetSum _ fun v _ => i₂ b u v)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum U (fun u _ => integrable_finsetSum _ fun v _ => i₂ b u v)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [integral_finsetSum _ (fun v _ => i₂ b u v)]
  simp_rw [integral_mul_const,integral_const_mul]
  rw [← Finset.sum_mul]; congr 1
  exact (eval_sites hL hb (Finset.singleton_subset_iff.mpr hu) hc (h₂ b)).1.symm

-- Conditional on the seed and its internal bonds, the exterior average gives the append term.
private theorem gapA_zero_mean (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (D : Config → ℝ) (hi : Integrable D (percolationMeasure L β))
    (he : ∀ ω (U : Block), cluster ω 0 = (U : Set Site) → (∀ x, (cluster ω x).Finite) → D ω =
      gapA_outer L β U (fun u b => φ (pivotalDist ω u b)) (closeAt U ω) / (U.card : ℝ) -
        (∑ b ∈ U, ∑ u ∈ U, app L β U u b * φ (pivotalDist ω u b)) / (U.card : ℝ)) :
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
    exact ⟨(blk ω 0,Auxiliary633.bonds ω (blk ω 0)),(blk_eq (hw 0)).symm,rfl⟩
  have hs := (hasSum_integral_iUnion seed_meas' hd hi.integrableOn).tsum_eq
  rw [setIntegral_congr_set hc,setIntegral_univ] at hs
  rw [← hs];refine Eq.trans (tsum_congr (g := fun _ => (0:ℝ)) ?_) (tsum_zero); intro i
  rcases (seed i).eq_empty_or_nonempty with h|⟨η,hη⟩
  · simp [h]
  let U := i.1
  have hu : 0 ∈ U := by rw [← Finset.mem_coe,← show cluster η 0 = ↑U from hη.1];exact mem_cluster_self ..
  let t (u b : Site) := φ (pivotalDist (fun e => decide (e ∈ i.2)) u b)
  let m := ∑ b ∈ U, ∑ u ∈ U, app L β U u b * t u b
  have hm : Measurable (gapA_outer L β U t) := Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun u _ =>
    Finset.measurable_fun_sum _ fun v _ => (((Auxiliary52.meas_finLift _).comp (Bridge.measurable_cluster v)).const_mul _).mul_const _
  have hh := condition L β i hu hm
  have ha : (fun ω => D ω + m / (U.card : ℝ)) =ᵐ[μ.restrict (seed i)]
      (fun ω => gapA_outer L β U t (closeAt U ω) / (U.card : ℝ)) := by
    filter_upwards [ae_restrict_mem (seed_meas' i),(Auxiliary45.ae_all_clusters_finite hb).filter_mono (ae_restrict_le ..)] with ω hw hf
    have hg : cluster ω 0 = ↑U := hw.1
    rw [he ω U hg hf]
    have ht (c) (hc : c ∈ U) (b) : φ (pivotalDist ω c b) = t c b := congrArg φ (seed_clock hw hc b)
    have h1 : gapA_outer L β U (fun u b => φ (pivotalDist ω u b)) (closeAt U ω) = gapA_outer L β U t (closeAt U ω) := by
      unfold gapA_outer; refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u hu => ?_; simp only [ht u hu]
    have h2 : (∑ b ∈ U, ∑ u ∈ U, app L β U u b * φ (pivotalDist ω u b)) = m := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u hu => ?_; rw [ht u hu]
    rw [h1,h2]; ring
  have h := integral_congr_ae ha
  rw [integral_add hi.integrableOn (integrable_const _),integral_const,integral_div,hh,gapA_outer_av hL hb] at h
  simp only [measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_div_assoc] at h
  change (∫ ω in seed i, D ω ∂percolationMeasure L β) + _ = _ * (m / _) at h
  change (∫ ω in seed i, D ω ∂percolationMeasure L β) = 0
  linarith

private theorem gapA_app_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (U : Block) (a c : Site) :
    |app L β U a c| ≤ cap L β * M L β 1 := by
  have hc := cap_nonneg L β
  have h₂ (X : Block) : ‖((extra L β U c X : ℝ) : ℂ)‖ ≤ cap L β * sz X ^ 1 := by
    rw [Complex.norm_real,pow_one,mul_comm,sz,← nsmul_eq_mul,← Finset.sum_const]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun _ _ => valK_bound hL hb le_rfl ..)
  have h := (series hL hb le_rfl U {a} hc h₂).2
  have hs : sz {a} = 1 := by simp [sz]
  rw [hs,one_mul] at h
  exact (Complex.abs_re_le_norm _).trans h

private theorem gapA_sym (φ : ℕ → ℝ) (g : Block → Site → Site → ℝ) (ω : Config) :
    obs (fun U a c => g U a c + g U c a) φ ω = 2 * obs g φ ω := by
  have flip (S : Block) (f : Site → Site → ℝ) : (∑ a ∈ S, ∑ c ∈ S, f c a * φ (pivotalDist ω a c)) =
      ∑ a ∈ S, ∑ c ∈ S, f a c * φ (pivotalDist ω a c) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by rw [sym_dist]
  simp only [obs,weighted,finLift]; split
  · rename_i h
    rw [mul_div_assoc']; congr 1
    simp only [add_mul,Finset.sum_add_distrib]
    rw [flip h.toFinset (g h.toFinset)]; ring
  · simp

-- For one orientation, the appended term averages to the switching factor times the gap measure.
private theorem gapA_core (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) {φ : ℕ → ℝ}
    (hφ : BddAbove (Set.range fun N => |φ N|)) :
    Integrable (obs (app L β) φ) (percolationMeasure L β) ∧
    (∫ ω, obs (app L β) φ ω ∂percolationMeasure L β) =
      switchingFactor L β * ∫ n, (∑ j ∈ Finset.range n, φ j) ∂clockMuH L β := by
  obtain ⟨ho,he⟩ := gapA_switched hL hp hb hφ
  have hA : Integrable (obs (app L β) φ) (percolationMeasure L β) :=
    obs_int hb hφ (mul_nonneg (cap_nonneg L β) (mp L β 1)) (gapA_app_bound hL hb)
  have hz := gapA_zero_mean hL hb φ
    (fun ω => (∑' e, opened L (fun ω e => gapA_edge L β φ ω 0 e) ω e) - obs (app L β) φ ω) (ho.sub hA) (by
      intro ω U hu hw
      rw [gapA_opened_eq hu hw]
      congr 1
      simp only [obs,weighted,hu,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast]
      rw [Finset.sum_comm])
  rw [integral_sub ho hA,sub_eq_zero] at hz
  exact ⟨hA,hz.symm.trans he⟩

end
end

/-- Fixed seed at `β`: the two appended-cluster terms of the exterior derivative. -/
theorem appended_gap_switching {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    let app (U : Finset Site) (a c : Site) : ℝ :=
      (Auxiliary545.T L β U {a} fun X => ((∑ y ∈ X, clockDeficit L β (U ∪ X) 1 1 y c : ℝ) : ℂ)).re
    let W (ω : Bond → Bool) : ℝ := Auxiliary629.weighted (fun ω' => finLift fun U : Finset Site =>
      ∑ a ∈ U, ∑ c ∈ U, (app U a c + app U c a) * φ (pivotalDist ω' a c)) ω
    Integrable W (percolationMeasure L β) ∧
    ∫ ω, W ω ∂percolationMeasure L β =
      2 * switchingFactor L β * ∫ N, (∑ j ∈ Finset.range N, φ j) ∂clockMuH L β := by
  intro app W
  have hW : W = fun ω => 2 * Auxiliary633.obs (Auxiliary633.app L β) φ ω :=
    funext fun ω => gapA_sym φ (Auxiliary633.app L β) ω
  obtain ⟨hA,hE⟩ := gapA_core hL hβ0 hβ hφ
  rw [hW]
  refine ⟨hA.const_mul 2,?_⟩
  rw [integral_const_mul,hE]; ring

end ClockGeneratorFixedSeedExteriorDerivative
end Z6
