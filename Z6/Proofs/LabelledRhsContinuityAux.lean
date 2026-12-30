module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import all Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux
import all Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import Z6.Proofs.ClockHMassDominatesPairBridgeClosure
import Z6.Proofs.ClockHMassDominatesPairBridgeClosureAux
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Proofs.ExteriorDeficitByRootExposureAux
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.FlowVariables

/-!
# Continuity tools for the labelled clock

Use the monotone coupling on a compact subcritical interval to keep the explored seed and all its
internal bonds fixed near each intensity.
-/

public section
open Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Z6.TreeWitnesses (Site)
namespace Z6
namespace Auxiliary884
open Classical Auxiliary545 Auxiliary671 ProbabilityTheory
noncomputable section

variable {L : ℕ} {b t : ℝ≥0}
private abbrev Ω := Bond → Bool

private def Reg (t : ℝ≥0) (C : ℝ) (f : ℝ≥0 → ℂ) : Prop :=
  ContinuousOn f (Iic t) ∧ ∀ b ≤ t, ‖f b‖ ≤ C

private theorem Reg.sub {f g : ℝ≥0 → ℂ} {C D : ℝ} (hf : Reg t C f) (hg : Reg t D g) :
    Reg t (C+D) (fun b => f b - g b) :=
  ⟨hf.1.sub hg.1, fun b hb => (norm_sub_le ..).trans (add_le_add (hf.2 b hb) (hg.2 b hb))⟩

private theorem regT (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (U A : Block) {f : ℝ≥0 → Block → ℂ} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hf : ∀ B, Reg t (C * sz B ^ k) (fun b => f b B)) :
    Reg t (C * (sz A * M L t k)) (fun b => T L b U A (f b)) := by
  refine ⟨fun b hb => ?_, fun b hb => (series hL ht hb U A hC (fun B => (hf B).2 _ hb)).2⟩
  exact vary (v := id) ht hb (tendsto_id'.2 nhdsWithin_le_nhds) self_mem_nhdsWithin U A hC
    (by filter_upwards [self_mem_nhdsWithin] with i hi B using (hf B).2 i hi) (fun B => (hf B).2 b hb)
    (fun B => (hf B).1 b hb)

private def Agree (q f g : Ω) : Prop :=
  ∀ a ∈ cluster q 0, ∀ c ∈ cluster q 0, ∀ h : a ≠ c,
    f ⟨s(a,c), Sym2.mk_isDiag_iff.not.mpr h⟩ = g ⟨s(a,c), Sym2.mk_isDiag_iff.not.mpr h⟩

private theorem seedCont (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (H : ℝ≥0 → Ω → Block → Site → Site → ℂ)
    (hm : ∀ b F a c, Measurable fun ω => H b ω F a c)
    (hc : ∀ ω F a c, ContinuousOn (fun b => H b ω F a c) (Iic t))
    (he : ∀ (f g q : Ω), f ≤ q → g ≤ q → Agree q f g → ∀ F : Block, cluster g 0 = ↑F →
      ∀ a ∈ F, ∀ c ∈ F, ∀ b, H b f F a c = H b g F a c)
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hb : ∀ b ≤ t, ∀ (ω : Ω) (F : Block), cluster ω 0 = ↑F →
      ∀ a ∈ F, ∀ c ∈ F, ‖H b ω F a c‖ ≤ C * sz F ^ k) :
    ContinuousOn (fun b => rootBracketComplex L b fun ω => finLift fun F =>
      ∑ a ∈ F, ∑ c ∈ F, H b ω F a c) (Iic t) := by
  let J (b : ℝ≥0) (ω : Ω) (F : Block) := ∑ a ∈ F, ∑ c ∈ F, H b ω F a c
  let G (b : ℝ≥0) (ω : Ω) := finLift (J b ω) (cluster ω 0) /
    (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ)
  have hmG (b : ℝ≥0) : Measurable (G b) := by
    unfold G
    refine Measurable.div ?_ (Complex.continuous_ofReal.measurable.comp
      (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).ennreal_toReal)
    have iden : (fun ω => finLift (J b ω) (cluster ω 0)) =
        fun ω => ∑' F : Block, {η | cluster η 0 = (F : Set Site)}.indicator (fun η => J b η F) ω := by
      funext ω
      by_cases h : (cluster ω 0).Finite
      · obtain ⟨F,hF⟩ := h.exists_finset_coe
        rw [tsum_eq_single F]
        · simp [← hF, finLift_coe]
        · intro A hn
          exact indicator_of_notMem (fun hA => hn (Finset.coe_inj.mp (Eq.trans (Eq.symm hA) hF.symm))) _
      · have hn (F : Block) : cluster ω 0 ≠ (F : Set Site) := fun e => h (e ▸ F.finite_toSet)
        simp [finLift,h,hn]
    rw [iden]
    exact Measurable.tsum fun F => (Finset.measurable_fun_sum _ fun a _ =>
      Finset.measurable_fun_sum _ fun c _ => hm b F a c).indicator (measurableSet_cluster_eq 0 _)
  have eq (b : ℝ≥0) : (∫ ω, G b ω ∂percolationMeasure L b) =
      ∫ u, G b (threshold L b u) ∂clockLaw := by
    rw [← (threshold_law L b).map_eq]
    exact integral_map (threshold_law L b).measurable.aemeasurable (hmG b).aestronglyMeasurable
  change ContinuousOn (fun b => ∫ ω, G b ω ∂percolationMeasure L b) _
  simp_rw [eq]
  intro b hbt
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u => C * ((cluster (threshold L t u) 0).encard : ℝ≥0∞).toReal ^ (k+2))
  · exact Eventually.of_forall fun v => ((hmG v).comp (threshold_law L v).measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with v hv
    filter_upwards [(threshold_law L t).quasiMeasurePreserving.ae
      (Auxiliary45.ae_all_clusters_finite ht)] with u hu
    let ω := threshold L v u
    let q := threshold L t u
    have hsub : cluster ω 0 ⊆ cluster q 0 := cluster_mono (threshold_mono L hv u) 0
    obtain ⟨F,hF⟩ := ((hu 0).subset hsub).exists_finset_coe
    have h0 : (1 : ℝ) ≤ sz F := by
      exact_mod_cast Finset.card_pos.mpr (show F.Nonempty from ⟨0,Finset.mem_coe.mp (hF.symm ▸ mem_cluster_self ω 0)⟩)
    have hs : sz F ≤ ((cluster q 0).encard : ℝ≥0∞).toReal := by
      simpa [sz] using ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr (encard_ne_top_iff.mpr (hu 0)))
        (ENat.toENNReal_le.mpr (Set.encard_le_encard (show (F : Set Site) ⊆ cluster q 0 by
          rw [hF]; exact hsub)))
    change ‖G v ω‖ ≤ _
    unfold G
    rw [← hF, finLift_coe, norm_div, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    refine (div_le_self (norm_nonneg _) (by simpa [sz] using h0)).trans ?_
    calc
      ‖J v ω F‖ ≤ ∑ _a ∈ F, ∑ _c ∈ F, C * sz F ^ k :=
        (norm_sum_le ..).trans (Finset.sum_le_sum fun a ha => (norm_sum_le ..).trans
          (Finset.sum_le_sum fun c hc => hb v hv ω F hF.symm a ha c hc))
      _ = C * sz F ^ (k+2) := by simp [sz,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hs _) hC
  · exact ((threshold_law L t).integrable_comp_of_integrable (moment ht 0 (k+2)).1).const_mul _
  · filter_upwards [clocks_ne L b, (threshold_law L t).quasiMeasurePreserving.ae
      (Auxiliary45.ae_all_clusters_finite ht)] with u hn hu
    let g := threshold L b u
    let q := threshold L t u
    have hg : g ≤ q := threshold_mono L hbt u
    obtain ⟨F,hF⟩ := ((hu 0).subset (cluster_mono hg 0)).exists_finset_coe
    have hh : ContinuousOn (fun v => G v g) (Iic t) := by
      simp only [G,← hF,finLift_coe,J]
      exact (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun c _ =>
        hc g F a c).div_const _
    refine (hh b hbt).congr' ?_
    have hv : Tendsto id (𝓝[Iic t] b) (𝓝 b) := tendsto_id'.2 nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, eventually_agree (hu 0)
      (fun e => threshold_stable hv L (hn e))] with v hv ha
    have hf := threshold_mono L (show v ≤ t from hv) u
    have hfg : cluster (threshold L v u) 0 = cluster g 0 := cluster_agree hf hg 0 ha
    simp only [G,hfg,← hF,finLift_coe,J]
    exact congrArg (· / _) (Finset.sum_congr rfl fun a h₁ => Finset.sum_congr rfl fun c h₂ =>
      (he _ _ _ hf hg ha F hF.symm a h₁ c h₂ v).symm)

private theorem seedTest (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (W : ℝ≥0 → Block → Site → Site → ℂ) (φ : ℕ → ℂ)
    {C D : ℝ} {j k : ℕ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hW : ∀ F a c, Reg t (C * sz F ^ j) (fun b => W b F a c))
    (hφ : ∀ N, ‖φ N‖ ≤ D * (N : ℝ) ^ k) :
    ContinuousOn (fun b => rootBracketComplex L b fun ω => finLift fun F =>
      ∑ a ∈ F, ∑ c ∈ F, φ (pivotalDist ω a c) * W b F a c) (Iic t) := by
  apply seedCont ht (fun b ω F a c => φ (pivotalDist ω a c) * W b F a c)
    _ _ _ (k := k+j) (mul_nonneg hD hC)
  · intro b hb ω F hF a ha c hc
    rw [norm_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul ((hφ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (pivotal_le_card hF ha hc)) k) hD))
      ((hW F a c).2 b hb) (norm_nonneg _) (by unfold sz; positivity)
  · exact fun _ _ a c => ((measurable_of_countable φ).comp
      (Auxiliary631.measurable_pivotalDist a c)).mul_const _
  · exact fun _ F a c => continuousOn_const.mul (hW F a c).1
  · intro f g q hf hg ha F hF a hac c _ b
    have h : a ∈ cluster q 0 := cluster_mono hg 0 (hF.symm ▸ hac)
    rw [pivotal_agree hf hg a c (by rw [cluster_eq_of_mem h]; exact ha)]

private def jumpSum (L : ℕ) (φ : ℕ → ℂ) (ω : Ω) (F : Block) (a c : Site) :=
  ∑ e ∈ TreeWitnesses.toBonds F.sym2, if ω e = false then
    (bondRate L e : ℂ) * (φ (pivotalDist (Function.update ω e true) a c) -
      φ (pivotalDist ω a c)) else 0

private theorem jump_eq (L : ℕ) (φ : ℕ → ℂ) (ω : Ω) (F : Block) (a c : Site) :
    (∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F}, (bondRate L e : ℂ) *
      (φ (pivotalDist (Function.update ω e true) a c) - φ (pivotalDist ω a c))) =
    jumpSum L φ ω F a c := by
  refine (tsum_subtype ({e : Bond | ω e = false ∧ ∀ x ∈ e.1, x ∈ F})
    (fun e => (bondRate L e : ℂ) * (φ (pivotalDist (Function.update ω e true) a c) -
      φ (pivotalDist ω a c)))).trans ?_
  rw [tsum_eq_sum (s := TreeWitnesses.toBonds F.sym2)]
  · refine Finset.sum_congr rfl fun e he => ?_
    have hm : ∀ x ∈ e.val, x ∈ F := Finset.mem_sym2_iff.mp (TreeWitnesses.mem_toBonds.mp he)
    simp only [indicator_apply, mem_ofPred_eq]
    split_ifs <;> tauto
  · intro e he
    simp only [indicator_apply,mem_ofPred_eq]
    split
    · rename_i h; exact (he (TreeWitnesses.mem_toBonds.mpr (Finset.mem_sym2_iff.mpr h.2))).elim
    · rfl

private theorem jump_bound (hL : 1 ≤ L) {φ : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hφ : ∀ n, ‖φ n‖ ≤ D) (ω : Ω) (F : Block) (a c : Site) :
    ‖jumpSum L φ ω F a c‖ ≤ (entryJ L * (D+D)) * sz F ^ 2 := by
  have hJ := entryJ_pos hL
  have hn : (TreeWitnesses.toBonds F.sym2).card ≤ F.card ^ 2 := by
    refine (Finset.card_le_card_of_injOn Subtype.val (fun _ he =>
      TreeWitnesses.mem_toBonds.mp he) Subtype.val_injective.injOn).trans ?_
    rw [Finset.card_sym2,Nat.choose_two_right,Nat.add_sub_cancel,add_mul,one_mul,pow_two]
    have := Nat.le_mul_self F.card
    omega
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _e ∈ TreeWitnesses.toBonds F.sym2, entryJ L * (D+D) := by
      refine Finset.sum_le_sum fun e _ => ?_
      split
      · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Auxiliary631.bondRate_nonneg ..)]
        exact mul_le_mul (by rcases Auxiliary631.bondRate_eq_zero_or (L := L) e with h|h <;> simp [h,hJ.le])
          ((norm_sub_le ..).trans (add_le_add (hφ _) (hφ _))) (norm_nonneg _) hJ.le
      · rw [norm_zero]; positivity
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by unfold sz; exact_mod_cast hn) (by positivity)

private theorem jump_agree {f g q : Ω} (hf : f ≤ q) (hg : g ≤ q) (ha : Agree q f g)
    {F : Block} (hF : cluster g 0 = ↑F) {a : Site} (hac : a ∈ F)
    (L : ℕ) (φ : ℕ → ℂ) (c : Site) :
    jumpSum L φ f F a c = jumpSum L φ g F a c := by
  have hs : (F : Set Site) ⊆ cluster q 0 := hF ▸ cluster_mono hg 0
  have hae := cluster_eq_of_mem (hs hac)
  have hu (ω : Ω) (hω : ω ≤ q) (e : Bond) :
      Function.update ω e true ≤ Function.update q e true := by
    intro d
    by_cases h : d = e
    · simp [h]
    · simpa [h] using hω d
  refine Finset.sum_congr rfl fun e he => ?_
  have hm := Finset.mem_sym2_iff.mp (TreeWitnesses.mem_toBonds.mp he)
  have heq : f e = g e := by
    obtain ⟨e,h⟩ := e
    induction e using Sym2.ind with
    | _ z w =>
      exact ha _ (hs (hm z (Sym2.mem_mk_left ..))) _ (hs (hm w (Sym2.mem_mk_right ..)))
        (Sym2.mk_isDiag_iff.not.mp h)
  have hsub : cluster (Function.update q e true) a ⊆ cluster q 0 :=
    (Auxiliary631.cluster_update_true_subset (Or.inl (fun z hz => by rw [hae]; exact hs (hm z hz)))).trans
      hae.subset
  rw [heq,pivotal_agree hf hg a c (by rw [hae]; exact ha),
    pivotal_agree (hu _ hf e) (hu _ hg e) a c]
  intro z hz w hw hzw
  simp only [Function.update_apply,ha _ (hsub hz) _ (hsub hw) hzw]

private theorem internalCont (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (W : ℝ≥0 → Block → Site → Site → ℂ) (φ : ℕ → ℂ)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hW : ∀ F a c, Reg t C (fun b => W b F a c)) (hφ : ∀ n, ‖φ n‖ ≤ D) :
    ContinuousOn (fun b => rootBracketComplex L b fun ω => finLift fun F =>
      ∑ a ∈ F, ∑ c ∈ F, jumpSum L φ ω F a c * W b F a c) (Iic t) := by
  have hJ := entryJ_pos hL
  apply seedCont ht (fun b ω F a c => jumpSum L φ ω F a c * W b F a c) _ _ _
    (k := 2) (C := (entryJ L * (D+D)) * C) (by positivity)
  · intro b hb ω F _ a _ c _
    rw [norm_mul,mul_right_comm _ C]
    exact mul_le_mul (jump_bound hL hD hφ ω F a c) ((hW F a c).2 _ hb)
      (norm_nonneg _) (by unfold sz; positivity)
  · intro b F a c
    have hm := (measurable_of_countable φ).comp (Auxiliary631.measurable_pivotalDist a c)
    exact (Finset.measurable_fun_sum _ fun e _ => Measurable.ite
      (measurableSet_eq_fun (measurable_pi_apply e) measurable_const)
      (((hm.comp (Auxiliary631.measurable_update_const e true)).sub hm).const_mul _) measurable_const).mul_const _
  · exact fun _ F a c => continuousOn_const.mul (hW F a c).1
  · intro f g q hf hg ha F hF a hac c _ b
    rw [jump_agree hf hg ha hF hac]

private theorem eventCont (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (U : Block) (x y : Site) (E : Set Ω) (hm : MeasurableSet E)
    (he : ∀ f g, clusterOff U f x = clusterOff U g x → clusterOff U f y = clusterOff U g y →
      (f ∈ E ↔ g ∈ E)) :
    ContinuousOn (fun b => (percolationMeasure L b E).toReal) (Iic t) := by
  intro b hb
  apply (ENNReal.continuousAt_toReal (measure_ne_top (percolationMeasure L b) E)).tendsto.comp
  change Tendsto (fun v => percolationMeasure L v E) _ _
  simp_rw [← lintegral_indicator_one hm]
  apply varying_lintegral (v := id) ht hb (tendsto_id'.2 nhdsWithin_le_nhds) self_mem_nhdsWithin
    (fun _ => (measurable_const.indicator hm).aemeasurable)
    (measurable_const.indicator hm).aemeasurable (G := fun _ => 1) aemeasurable_const (by simp)
  · exact Eventually.of_forall fun _ f _ _ _ => by simp [indicator_apply]; split <;> simp
  · intro f g q hq hf hg h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [off_stable hf hg h U x (hq x),off_stable hf hg h U y (hq y)] with i hx hy
    simp [indicator_apply, he _ _ hx hy]

private theorem tauCont (ht : (t : ℝ≥0∞) < criticalIntensity L) (U : Block) (x y : Site) :
    ContinuousOn (fun b => (twoPointOff L b U x y).toReal) (Iic t) :=
  eventCont ht U x x _ (Auxiliary47.measurable_clusterOff' U x (measurableSet_mem y))
    fun _ _ h _ => by simp [h]

private theorem vertexCont (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (U : Block) (x y u v : Site) :
    ContinuousOn (fun b => vertexDeficit L b U x u y v) (Iic t) := by
  simp only [vertexDeficit, ENNReal.toReal_mul]
  exact ((tauCont ht U x u).mul (tauCont ht U y v)).sub
    (eventCont ht U x y _ (Auxiliary47.measurable_off_pair U x y u v) fun _ _ h k => by simp [h,k])

private theorem tauMono (L : ℕ) (hb : b ≤ t) (U : Block) (x y : Site) :
    (twoPointOff L b U x y).toReal ≤ (twoPointOff L t U x y).toReal := by
  let E := {ω | y ∈ clusterOff U ω x}
  have hm : MeasurableSet E := Auxiliary47.measurable_clusterOff' U x (measurableSet_mem y)
  apply ENNReal.toReal_mono (measure_ne_top (percolationMeasure L t) E)
  unfold twoPointOff
  rw [← (threshold_law L t).map_eq,← (threshold_law L b).map_eq,
    Measure.map_apply (threshold_law L t).measurable hm,Measure.map_apply (threshold_law L b).measurable hm]
  apply measure_mono
  intro u h
  exact ⟨h.1,cluster_mono (show closeAt U (threshold L b u) ≤ closeAt U (threshold L t u) from
    fun e => by unfold closeAt; split; exact le_rfl; exact threshold_mono L hb u e) _ h.2⟩

private theorem tauSum (ht : (t : ℝ≥0∞) < criticalIntensity L) (U : Block) (x : Site) :
    Summable (fun y => (twoPointOff L t U x y).toReal) ∧
    (∑' y, (twoPointOff L t U x y).toReal) ≤ M L t 1 := by
  have h := offMoment_bound (le_refl t) U 1 x (L := L)
  rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff] at h
  refine ⟨ENNReal.summable_toReal (h.trans_lt (volumeMoment_lt_top ht _)).ne, ?_⟩
  rw [← ENNReal.tsum_toReal_eq (f := twoPointOff L t U x) (fun _ => measure_ne_top _ _)]
  exact ENNReal.toReal_mono (volumeMoment_lt_top ht _).ne h

private theorem regSum {ι : Type} {C : ℝ} {f : ι → ℝ≥0 → ℂ} {d : ι → ℝ}
    (hd : Summable d) (hs : (∑' i, d i) ≤ C) (hf : ∀ i, Reg t (d i) (f i)) :
    Reg t C (fun b => ∑' i, f i b) := by
  refine ⟨continuousOn_tsum (fun i => (hf i).1) hd (fun i => (hf i).2), fun b hb => ?_⟩
  have h i := (hf i).2 b hb
  exact (norm_tsum_le_tsum_norm (hd.of_norm_bounded h).norm).trans
    (((hd.of_norm_bounded h).norm.tsum_le_tsum h hd).trans hs)

private theorem vertexReg (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (U : Block) (x y : Site) {f : Site → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) :
    Reg t (M L t 1 * M L t 1) (fun b => ∑' u : Site, ∑' v : Site,
      f (v-u) * (vertexDeficit L b U x u y v : ℂ)) := by
  have hx := tauSum ht U x
  have hy := tauSum ht U y
  refine regSum (hx.1.mul_right (M L t 1)) (by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hx.2 (mp L t 1)) fun u => ?_
  refine regSum (hy.1.mul_left (twoPointOff L t U x u).toReal) (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hy.2 ENNReal.toReal_nonneg) fun v => ?_
  refine ⟨continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    (vertexCont ht U x y u v)), fun b hb => ?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Auxiliary47.vertexDeficit_nonneg ..)]
  refine (mul_le_of_le_one_left (Auxiliary47.vertexDeficit_nonneg ..) (hf _)).trans ?_
  rw [vertexDeficit,ENNReal.toReal_mul]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans (mul_le_mul (tauMono L hb U x u)
    (tauMono L hb U y v) ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

private theorem contactReg (hL : 1 ≤ L) (U : Block) (a c : Site)
    {f : ℝ≥0 → {x : Site // x ∉ U} → {x : Site // x ∉ U} → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, Reg t C (fun b => f b x y)) :
    Reg t C (fun b => ∑' x : {x : Site // x ∉ U}, ∑' y : {x : Site // x ∉ U},
      (interaction L (x.val-a) : ℂ) * (interaction L (y.val-c) : ℂ) * f b x y) := by
  have eq (b) : (∑' x : {x : Site // x ∉ U}, ∑' y : {x : Site // x ∉ U},
      (interaction L (x.val-a) : ℂ) * (interaction L (y.val-c) : ℂ) * f b x y) =
      ∑ x ∈ neighbors L U a, ∑ y ∈ neighbors L U c,
      (interaction L (x.val-a) : ℂ) * (interaction L (y.val-c) : ℂ) * f b x y := by
    rw [tsum_eq_sum (s := neighbors L U a) (fun _ h => by simp [interaction_zero h])]
    exact Finset.sum_congr rfl fun _ _ => tsum_eq_sum fun _ h => by simp [interaction_zero h]
  simp_rw [eq]
  refine ⟨continuousOn_finsetSum _ fun x _ => continuousOn_finsetSum _ fun y _ =>
    continuousOn_const.mul (hf x y).1, fun b hb => ?_⟩
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ x ∈ neighbors L U a, ∑ y ∈ neighbors L U c,
        interaction L (x.val-a) * interaction L (y.val-c) * C := by
      refine Finset.sum_le_sum fun x _ => (norm_sum_le ..).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (Bridge.interaction_nonneg ..),Real.norm_of_nonneg (Bridge.interaction_nonneg ..)]
      exact mul_le_mul_of_nonneg_left ((hf x y).2 b hb)
        (mul_nonneg (Bridge.interaction_nonneg ..) (Bridge.interaction_nonneg ..))
    _ ≤ C := by
      simp_rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul]
      exact mul_le_of_le_one_left hC ((mul_le_of_le_one_left
        (Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg ..) (row_le_one L hL U a)).trans
          (row_le_one L hL U c))

private def contraction (L : ℕ) (f : Site → ℂ) (b : ℝ≥0) (U : Block) (a c : Site) :=
  ∑' x : {x : Site // x ∉ U}, ∑' y : {x : Site // x ∉ U},
    (interaction L (x.val-a) : ℂ) * (interaction L (y.val-c) : ℂ) *
      ∑' u : Site, ∑' v : Site, f (v-u) * (vertexDeficit L b U x u y v : ℂ)

private theorem contractionReg (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {f : Site → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (U : Block) (a c : Site) :
    Reg t (M L t 1 * M L t 1) (fun b => contraction L f b U a c) :=
  contactReg hL U a c (mul_self_nonneg _) (fun x y => vertexReg ht U x y hf)

private theorem sinkReg (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {f : Site → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (U A : Block) (y z : Site) :
    Reg t (M L t 1 + M L t 1) (fun b => ∑' v : Site, f (v-z) *
      (((twoPointOff L b U y v).toReal - (twoPointOff L b (U ∪ A) y v).toReal : ℝ) : ℂ)) := by
  have h := tauSum ht U y
  have h' := tauSum ht (U ∪ A) y
  refine regSum (h.1.add h'.1) (by rw [h.1.tsum_add h'.1]; exact add_le_add h.2 h'.2) fun v =>
    ⟨continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((tauCont ht U y v).sub (tauCont ht (U ∪ A) y v))), fun b hb => ?_⟩
  rw [norm_mul,Complex.norm_real]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans ((norm_sub_le ..).trans ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact add_le_add (tauMono L hb U y v) (tauMono L hb (U ∪ A) y v)

section Mixing
variable {α : Type} [MeasurableSpace α]
  (K : Finset Site → Finset Bond → Site → Site → ℕ → Measure α)

private def seedKernel : Kernel Ω α where
  toFun ω := Measure.sum fun F : Block =>
    ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ a ∈ F, ∑ c ∈ F,
      Measure.sum fun N => Auxiliary629.atom F E a c N ω • K F E a c N
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.sum_apply _ hs, _root_.sum_apply, smul_apply, smul_eq_mul]
    exact Measurable.tsum fun F => Finset.measurable_fun_sum _ fun E _ =>
      Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun c _ =>
        Measurable.tsum fun N => (Auxiliary629.atom_meas F E a c N).mul_const _

private theorem kernel_eq (ω : Ω) (F : Block) (hF : cluster ω 0 = ↑F) :
    seedKernel K ω = (F.card : ℝ≥0∞)⁻¹ • ∑ a ∈ F, ∑ c ∈ F,
      K F ((TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = true)) a c (pivotalDist ω a c) := by
  ext s hs
  simp only [seedKernel,Kernel.coe_mk,Measure.sum_apply _ hs, _root_.sum_apply,
    smul_apply, smul_eq_mul]
  rw [tsum_eq_single F]
  · rw [Finset.sum_eq_single_of_mem ((TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = true))
      (Finset.mem_powerset.mpr (Finset.filter_subset _ _)),Finset.mul_sum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [tsum_eq_single (pivotalDist ω a c)]
      · simp [Auxiliary629.atom,hF]
      · intro n hn; simp [Auxiliary629.atom, Ne.symm hn]
    · intro E _ hE; simp [Auxiliary629.atom,Ne.symm hE]
  · intro A hn
    have h : cluster ω 0 ≠ (A : Set Site) := fun e => hn (Finset.coe_inj.mp (e.symm.trans hF))
    simp [Auxiliary629.atom,h]

private theorem kernel_mix (L : ℕ) (b : ℝ≥0) :
    F18.seedClockSum L b K = (percolationMeasure L b).bind (seedKernel K) := by
  ext s hs
  rw [Measure.bind_apply hs (seedKernel K).measurable.aemeasurable]
  simp only [seedKernel,Kernel.coe_mk,F18.seedClockSum,Measure.sum_apply _ hs,
    _root_.sum_apply,smul_apply,smul_eq_mul,Auxiliary629.mass_atom]
  have hm F E a c N := ((Auxiliary629.atom_meas F E a c N).mul_const (K F E a c N s)).aemeasurable
    (μ := percolationMeasure L b)
  have hn F E a c : AEMeasurable (fun ω => ∑' N, Auxiliary629.atom F E a c N ω * K F E a c N s)
      (percolationMeasure L b) := AEMeasurable.tsum (hm F E a c)
  have hc F E a := Finset.aemeasurable_fun_sum F fun c _ => hn F E a c
  have ha F E := Finset.aemeasurable_fun_sum F fun a _ => hc F E a
  rw [lintegral_tsum fun F => Finset.aemeasurable_fun_sum _ fun E _ => ha F E]
  refine tsum_congr fun F => ?_
  rw [lintegral_finsetSum' _ (fun E _ => ha F E)]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [lintegral_finsetSum' _ (fun a _ => hc F E a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_finsetSum' _ (fun c _ => hn F E a c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lintegral_tsum (hm F E a c)]
  exact tsum_congr fun N => (lintegral_mul_const'' _ (Auxiliary629.atom_meas F E a c N).aemeasurable).symm

private theorem seedIntegral (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hK : ∀ F E a c N, K F E a c N univ ≤ C)
    (f : α → ℂ) (hm : Measurable f) {D : ℝ} (hf : ∀ x, ‖f x‖ ≤ D)
    (W : Block → Site → Site → ℕ → ℂ)
    (hw : ∀ F E a c N, (∫ p, f p ∂K F E a c N) = W F a c N) :
    (∫ p, f p ∂F18.seedClockSum L b K) =
      rootBracketComplex L b fun ω => finLift fun F =>
        ∑ a ∈ F, ∑ c ∈ F, W F a c (pivotalDist ω a c) := by
  have hfin : IsFiniteMeasure (F18.seedClockSum L b K) := by
    constructor
    rw [kernel_mix, Measure.bind_apply MeasurableSet.univ (seedKernel K).measurable.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ω =>
      ((cluster ω 0).encard : ℝ≥0∞) ^ 2 * C) ?_) ?_
    · filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
      obtain ⟨F,hF⟩ := (hω 0).exists_finset_coe
      have h1 : 1 ≤ (F.card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_pos.mpr (show F.Nonempty from
          ⟨0,Finset.mem_coe.mp (hF.symm ▸ mem_cluster_self ω 0)⟩)
      rw [kernel_eq K ω F hF.symm,smul_apply,smul_eq_mul,← hF]
      refine (mul_le_of_le_one_left' (by simpa using ENNReal.inv_le_inv.mpr h1)).trans ?_
      simp only [_root_.sum_apply]
      refine (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun c _ => hK F _ a c _))).trans ?_
      simp [pow_two,mul_assoc]
    · rw [lintegral_mul_const' _ _ hC]
      exact ENNReal.mul_lt_top (volumeMoment_lt_top hb 2) hC.lt_top
  have hi := Integrable.of_bound (μ := F18.seedClockSum L b K) hm.aestronglyMeasurable D
    (ae_of_all _ hf)
  rw [kernel_mix,Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi,Kernel.const_apply]
  refine integral_congr_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  obtain ⟨F,hF⟩ := (hω 0).exists_finset_coe
  have hiK E a c N : Integrable f (K F E a c N) := by
    have hfinK : IsFiniteMeasure (K F E a c N) := ⟨(hK ..).trans_lt hC.lt_top⟩
    exact Integrable.of_bound hm.aestronglyMeasurable D (ae_of_all _ hf)
  rw [kernel_eq K ω F hF.symm, integral_smul_measure, integral_finsetSum_measure
    (fun a _ => integrable_finsetSum_measure.mpr fun c _ => hiK _ a c _)]
  simp_rw [integral_finsetSum_measure (fun c _ => hiK _ _ c _),hw]
  rw [← hF,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,
    ENNReal.toReal_inv,Complex.real_smul,Complex.ofReal_inv,mul_comm,div_eq_mul_inv]

end Mixing

private theorem norm_le_generatorTest {φ : ℕ → ℂ} {M : ℝ}
    (hφ : ∀ n, ‖φ n‖ ≤ M) (N : ℕ) :
    ‖clockGeneratorTest φ N‖ ≤ 3 * N * M := by
  have hs : ‖∑ j ∈ Finset.range N, φ j‖ ≤ (N : ℝ) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.range N, ‖φ j‖ ≤ ∑ _j ∈ Finset.range N, M :=
        Finset.sum_le_sum fun j _ => hφ j
      _ = _ := by simp
  unfold clockGeneratorTest
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
  calc
    (N : ℝ) * ‖φ N‖ + 2 * ‖∑ j ∈ Finset.range N, φ j‖
        ≤ N * M + 2 * (N * M) :=
      add_le_add (mul_le_mul_of_nonneg_left (hφ N) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hs (by norm_num))
    _ = _ := by ring

private abbrev ClockLabel := (Finset Site × Finset Bond) × ℕ × Site × Site

private theorem exteriorLabels_mass {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site) (b c : Site) :
    F18.exteriorLabels L β F b c univ = ENNReal.ofReal (clockDeficit L β F 1 1 b c) := by
  unfold F18.exteriorLabels
  simp only [Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [Auxiliary710.ofReal_clockDeficit_eq hβ F b c]
  have hcontact (p : Site × Site) :
      ENNReal.ofReal (F18.contactSum L F b c (fun x y => vertexDeficit L β F x p.1 y p.2)) =
      ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ENNReal.ofReal (vertexDeficit L β F x.val p.1 y.val p.2) := by
    let f (x y : {x : Site // x ∉ F}) :=
      interaction L (x.val - b) * interaction L (y.val - c) *
        vertexDeficit L β F x.val p.1 y.val p.2
    have hJ (x y : {x : Site // x ∉ F}) :
        0 ≤ interaction L (x.val - b) * interaction L (y.val - c) :=
      mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)
    have hn (x y) : 0 ≤ f x y := mul_nonneg (hJ x y) (Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _)
    have hx : Summable fun x => ∑' y, f x y :=
      Auxiliary710.summable_of_finite_site (Auxiliary710.interaction_support_finite L b) _ fun x hx => by
        by_contra h
        exact hx (by simp [f, show interaction L (x.val - b) = 0 from not_ne_iff.mp h])
    have hy (x) : Summable (f x) :=
      Auxiliary710.summable_of_finite_site (Auxiliary710.interaction_support_finite L c) _ fun y hy => by
        by_contra h
        exact hy (by simp [f, show interaction L (y.val - c) = 0 from not_ne_iff.mp h])
    change ENNReal.ofReal (∑' x, ∑' y, f x y) = _
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x => tsum_nonneg (hn x)) hx]
    refine tsum_congr fun x => ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (hn x) (hy x)]
    exact tsum_congr fun y => ENNReal.ofReal_mul (hJ x y)
  simp_rw [hcontact]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  obtain ⟨hs, he⟩ := Auxiliary47.offDeficit_one_eq_tsum_vertex hβ F x.val y.val
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ =>
    Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _) hs]
  simpa using congrArg (fun q : ℝ => ENNReal.ofReal
    (interaction L (x.val - b) * interaction L (y.val - c)) * ENNReal.ofReal q) he.symm

private theorem exteriorLabels_phase {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (F : Finset Site) (b c : Site) :
    clockLabelledG L β F b c (fun z => mFourier z θ) =
      ∑' x : {v : Site // v ∉ F}, ∑' y : {v : Site // v ∉ F},
        (interaction L (x.val - b) : ℂ) * (interaction L (y.val - c) : ℂ) *
          ∑' x' : Site, ∑' y' : Site,
            mFourier (y' - x') θ * (vertexDeficit L β F x.val x' y.val y' : ℂ) := by
  let w (p : Site × Site) := mFourier (p.2 - p.1) θ
  let J (a : Site) (x : {v : Site // v ∉ F}) := interaction L (x.val - a)
  let V (x y : {v : Site // v ∉ F}) (p : Site × Site) :=
    vertexDeficit L β F x.val p.1 y.val p.2
  let f (x y : {v : Site // v ∉ F}) (p : Site × Site) := w p * (V x y p : ℂ)
  let t (x y : {v : Site // v ∉ F}) (p : Site × Site) := (J b x : ℂ) * (J c y : ℂ) * f x y p
  have hs (x y) : Summable (f x y) :=
    (Auxiliary47.offDeficit_one_eq_tsum_vertex hβ F x.val y.val).1.of_norm_bounded fun p => by
      rw [show ‖f x y p‖ = ‖w p‖ * (V x y p) by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _)]]
      exact mul_le_of_le_one_left (Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _) (Auxiliary23.norm_mFourier_apply_le _ _)
  have hmass (p : Site × Site) : 0 ≤
      F18.contactSum L F b c (fun x y => vertexDeficit L β F x p.1 y p.2) :=
    tsum_nonneg fun x => tsum_nonneg fun y =>
      mul_nonneg (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))
        (Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _)
  unfold clockLabelledG F18.exteriorLabels
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (hmass _)]
  change (∑' p, (F18.contactSum L F b c (fun x y => vertexDeficit L β F x p.1 y p.2) : ℂ) * w p) = _
  have hterm (p : Site × Site) :
      (F18.contactSum L F b c (fun x y => vertexDeficit L β F x p.1 y p.2) : ℂ) * w p =
        ∑ x ∈ neighbors L F b, ∑ y ∈ neighbors L F c, t x y p := by
    unfold F18.contactSum
    rw [tsum_eq_sum (s := neighbors L F b) (fun x hx => by
      simp [interaction_zero hx])]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [tsum_eq_sum (s := neighbors L F c) (fun y hy => by
      simp [interaction_zero hy])]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by unfold t f J V; ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun x _ => summable_sum fun y _ => (hs x y).mul_left _)]
  rw [tsum_eq_sum (s := neighbors L F b) (fun x hx => by
      simp [interaction_zero hx])]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Summable.tsum_finsetSum (fun y _ => (hs x y).mul_left _),
    tsum_eq_sum (s := neighbors L F c) (fun y hy => by
      simp [interaction_zero hy])]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∑' p, t x y p) = _
  rw [tsum_mul_left, (hs x y).tsum_prod]

private theorem clock_eq (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {φ : ℕ → ℂ} {D : ℝ} (hφ : ∀ n, ‖φ n‖ ≤ D) :
    clockLabelledH L b (fun z => mFourier z θ) φ = labelledPhasedClockH L b θ φ := by
  let K := fun (F : Block) (E : Finset Bond) (a c : Site) (N : ℕ) =>
    (F18.exteriorLabels L b F a c).map (fun p => ((F,E),N,p))
  let f := fun p : ClockLabel => mFourier (p.2.2.2 - p.2.2.1) θ * φ p.2.1
  refine seedIntegral K hb (C := ENNReal.ofReal (M L b 1 * M L b 1)) ENNReal.ofReal_ne_top ?_
    f (measurable_of_countable _) (D := D) ?_
    (fun F a c N => φ N * contraction L (fun z => mFourier z θ) b F a c) ?_
  · intro F E a c N
    rw [show K F E a c N univ = F18.exteriorLabels L b F a c univ from
      Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,exteriorLabels_mass hb]
    exact ENNReal.ofReal_le_ofReal (deficit_bound hL le_rfl hb F 1 1 a c)
  · intro p
    unfold f
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Auxiliary23.norm_mFourier_apply_le ..)).trans (hφ _)
  · intro F E a c N
    unfold K
    rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable f).aestronglyMeasurable]
    change (∫ p : Site × Site, mFourier (p.2-p.1) θ * φ N ∂F18.exteriorLabels L b F a c) = _
    rw [integral_mul_const,mul_comm]
    exact congrArg (φ N * ·) (exteriorLabels_phase hb θ F a c)

private theorem clockStep (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {φ : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D) (hφ : ∀ n, ‖φ n‖ ≤ D) :
    ContinuousOn (fun b => labelledPhasedClockH L b θ (clockGeneratorTest φ)) (Iic t) := by
  apply seedTest ht (contraction L (fun z => mFourier z θ)) (clockGeneratorTest φ)
    (j := 0) (k := 1) (mul_self_nonneg (M L t 1)) (D := 3 * D) (by positivity)
  · simpa only [pow_zero,mul_one] using contractionReg hL ht (Auxiliary23.norm_mFourier_apply_le θ)
  · intro n
    exact (norm_le_generatorTest hφ n).trans_eq (by ring)

private theorem internal (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {f : Site → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {φ : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hφ : ∀ n, ‖φ n‖ ≤ D) :
    ContinuousOn (fun b => labelledInternalOpening L b f φ) (Iic t) := by
  simp only [labelledInternalOpening,jump_eq]
  exact internalCont hL ht (contraction L f) φ (mul_self_nonneg _) hD (contractionReg hL ht hf) hφ

private theorem restClusters {U A : Block} {ω : Ω} (h : (A : Set Site) ∈ clustersOff U ω) :
    {B : Set Site | B ∈ clustersOff U ω ∧ B ≠ ↑A} = clustersOff (U ∪ A) ω := by
  obtain ⟨x,hx,hA⟩ := h
  have he : ω ∈ Auxiliary558.clusterEvent U x A := hA.symm
  have hcl {y : Site} (hy : y ∉ U) (hya : y ∉ A) :
      cluster (closeAt U ω) y = cluster (closeAt (U ∪ A) ω) y := by
    simpa only [clusterOff_of_notMem hy,clusterOff_of_notMem
      (show y ∉ U ∪ A by simp [hy,hya])] using Auxiliary558.pt_out he hya
  ext B
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hn⟩
    have hya : y ∉ A := fun hm => hn ((cluster_eq_of_mem (show y ∈ cluster (closeAt U ω) x
      from hA ▸ (show y ∈ (A : Set Site) from hm))).trans hA.symm)
    exact ⟨y,by simp [hy,hya],hcl hy hya⟩
  · rintro ⟨y,hy,rfl⟩
    simp only [Finset.mem_union,not_or] at hy
    refine ⟨⟨y,hy.1,(hcl hy.1 hy.2).symm⟩,fun H => hy.2 ?_⟩
    exact Finset.mem_coe.mp (H ▸ mem_cluster_self _ _)

private theorem shape_indep (L : ℕ) (b : ℝ≥0) (U A B : Block) :
    percolationMeasure L b {ω | (A : Set Site) ∈ clustersOff U ω ∧
      (B : Set Site) ∈ clustersOff (U ∪ A) ω} =
      Auxiliary93.shapeProb L b U A * Auxiliary93.shapeProb L b (U ∪ A) B := by
  have hn (V : Block) (ω : Ω) : (∅ : Set Site) ∉ clustersOff V ω := by
    rintro ⟨x,_,he⟩
    exact Set.notMem_empty x (he.symm ▸ mem_cluster_self (closeAt V ω) x)
  obtain rfl | ha := A.eq_empty_or_nonempty
  · simp [hn]
  obtain rfl | hb := B.eq_empty_or_nonempty
  · simp [hn]
  rw [Auxiliary93.shapeProb,Auxiliary93.shapeProb,percolationMeasure_eq_bernoulliPi]
  exact Auxiliary150.bernoulli_inter _ (S := Auxiliary150.touching A \ Auxiliary150.touching U)
    (T := Auxiliary150.touching B \ Auxiliary150.touching (U ∪ A))
    (Set.disjoint_left.mpr fun _ h h' => h'.2 (Auxiliary150.touch_mono Finset.subset_union_right h.1))
    (Auxiliary150.atom_measurable U ⟨A,ha⟩) (Auxiliary150.atom_measurable (U ∪ A) ⟨B,hb⟩)
    (Auxiliary150.atom_determined U ⟨A,ha⟩) (Auxiliary150.atom_determined (U ∪ A) ⟨B,hb⟩)

private theorem shape_pair (L : ℕ) (b : ℝ≥0) (U A B : Block) (h : B ≠ A) :
    percolationMeasure L b {ω | (A : Set Site) ∈ clustersOff U ω ∧
      (B : Set Site) ∈ clustersOff U ω} =
      Auxiliary93.shapeProb L b U A * Auxiliary93.shapeProb L b (U ∪ A) B := by
  rw [← shape_indep]
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  refine and_congr_right fun ha => ?_
  rw [← restClusters ha]
  exact (and_iff_left (fun e => h (Finset.coe_inj.mp e))).symm

private theorem shape_sum (L : ℕ) (U A : Block) (ω : Ω) (f : Block → ℂ) :
    (∑' B : clustersOff U ω, ((mergeRate L A B).toReal : ℂ) * finLift f B) =
    ∑' B : Block, {η | (B : Set Site) ∈ clustersOff U η}.indicator
      (fun _ => (w L A B : ℂ) * f B) ω := by
  let H := fun B : Set Site => ((mergeRate L A B).toReal : ℂ) * finLift f B
  let S := clustersOff U ω
  refine (tsum_subtype S H).trans ?_
  have eq : S.indicator H = {B : Set Site | B.Finite}.indicator (S.indicator H) := by
    funext B
    by_cases h : B.Finite <;> simp [h,indicator_apply,H,finLift]
  rw [eq, ← tsum_subtype]
  refine (Auxiliary45.finsetFiniteEquiv.tsum_eq (fun B => S.indicator H B.val)).symm.trans ?_
  refine tsum_congr fun B => ?_
  change S.indicator H (B : Set Site) = _
  simp [indicator_apply,S,H,w,finLift_coe]

end
end Auxiliary884
end Z6
