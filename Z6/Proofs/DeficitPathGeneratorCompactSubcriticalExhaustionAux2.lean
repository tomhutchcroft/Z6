module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.DeficitPathGeneratorCompactSubcriticalExhaustionAux
import Z6.Proofs.TwoStageClusterExplorationTranscript

/-! # Uniform convergence of the thinned deficit path averages -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary843

open PercLib.Probability
open PercLib.Probability.FiniteProfile (weight score deletedWeight weight_split weight_hasDerivAt)

noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def cubeMean (F : Finset ι) (f : Set ι → E) (q : ℝ) : E :=
  ∑ a : F → Bool, weight (fun _ => q) a • f (Subtype.val '' FiniteProfile.toSet a)

private def cubeSlope (F : Finset ι) (f : Set ι → E) (q : ℝ) : E :=
  ∑ a : F → Bool, (∑ e : F, score (fun _ => q) e a) •
    f (Subtype.val '' FiniteProfile.toSet a)

private theorem cube_hasDeriv (F : Finset ι) (f : Set ι → E) (q : ℝ) :
    HasDerivAt (cubeMean F f) (cubeSlope F f q) q := by
  classical
  unfold cubeMean cubeSlope
  refine HasDerivAt.fun_sum fun a _ => ?_
  simpa only [one_mul] using
    (weight_hasDerivAt (fun (_ : F) u => u) (fun _ => 1) q
      (fun _ => hasDerivAt_id q) a).smul_const (f (Subtype.val '' FiniteProfile.toSet a))

private theorem cubeMean_integral [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (F : Finset ι) (f : Set ι → E) (q : unitInterval)
    (hf : ∀ a, f (a ∩ F) = f a) :
    cubeMean F f q = ∫ a, f a ∂prodBernoulli (fun _ : ι => q) := by
  classical
  let g (a : Set F) := f (Subtype.val '' a)
  have hg : Measurable (fun a : Set ι => (Subtype.val ⁻¹' a : Set F)) :=
    measurable_preimage_set _
  calc
    _ = ∑ a : Set F, (prodBernoulli (fun _ : F => q)).real {a} • g a := by
      unfold cubeMean
      apply Fintype.sum_bijective _ FiniteProfile.toSet_bijective
      intro a
      rw [prodBernoulli_real_singleton]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      cases h : a j <;> simp [FiniteProfile.toSet, h]
    _ = ∫ a, g a ∂prodBernoulli (fun _ : F => q) :=
      (integral_fintype (Integrable.of_finite : Integrable g _)).symm
    _ = _ := by
      rw [← prodBernoulli_map_restrict (fun _ : ι => q) F,
        integral_map hg.aemeasurable (Measurable.of_discrete.aestronglyMeasurable)]
      apply integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only [g, Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
      exact hf a

private theorem cubeMean_bound (F : Finset ι) (f : Set ι → E) (q : unitInterval)
    (B : ℝ) (hf : ∀ a, ‖f a‖ ≤ B) :
    ‖cubeMean F f q‖ ≤ B := by
  classical
  let w (a : F → Bool) := weight (fun _ => (q : ℝ)) a
  have hw (a) : 0 ≤ w a := by
    apply Finset.prod_nonneg
    intro e _
    cases a e <;> simp [q.2.1, sub_nonneg.mpr q.2.2]
  calc
    _ ≤ ∑ a : F → Bool, w a * B := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum fun a _ => by
        rw [norm_smul, Real.norm_of_nonneg (hw a)]
        exact mul_le_mul_of_nonneg_left (hf _) (hw a)
    _ = _ := by
      rw [← Finset.sum_mul]
      change (∑ a : F → Bool, weight (fun _ => (q : ℝ)) a) * B = B
      have hs : ∑ a : F → Bool, weight (fun _ => (q : ℝ)) a = 1 := by
        unfold weight
        rw [← Fintype.prod_sum (fun (_ : F) (b : Bool) => if b then (q : ℝ) else 1 - q)]
        simp
      rw [hs, one_mul]

private theorem cubeSlope_bound (F : Finset ι) (f : Set ι → E) (q : unitInterval)
    (B : ℝ) (hf : ∀ a, ‖f a‖ ≤ B) :
    ‖cubeSlope F f q‖ ≤ (F.card : ℝ) * (2 * B) := by
  classical
  let w (e : F) (a : F → Bool) := deletedWeight (fun _ => (q : ℝ)) e a
  have hw (e a) : 0 ≤ w e a := by
    apply Finset.prod_nonneg
    intro j _
    cases a j <;> simp [q.2.1, sub_nonneg.mpr q.2.2]
  have hsum (e : F) : ∑ a, w e a = 2 := by
    let z := Function.update (fun _ : F => (q : ℝ)) e (1 / 2)
    have hs : ∑ a : F → Bool, weight z a = 1 := by
      unfold weight
      rw [← Fintype.prod_sum (fun (j : F) (b : Bool) => if b then z j else 1 - z j)]
      simp
    have he (a : F → Bool) : weight z a = (1 / 2) * w e a := by
      rw [weight_split _ e]
      have hd : deletedWeight z e a = w e a := by
        apply Finset.prod_congr rfl
        intro j hj
        have hne : j ≠ e := ((@Finset.mem_erase _ (Classical.decEq _) j e _).mp hj).1
        simp [z, hne]
      rw [hd]
      have hz : z e = 1 / 2 := by simp [z]
      rw [hz]
      cases a e <;> norm_num
    simp_rw [he, ← Finset.mul_sum] at hs
    change (1/2 : ℝ) * (∑ a : F → Bool, w e a) = 1 at hs
    linarith only [hs]
  unfold cubeSlope
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ e : F, ∑ a : F → Bool, w e a * B := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro e _
      calc
        _ ≤ ∑ a : F → Bool, ‖score (fun _ => (q : ℝ)) e a •
            f (Subtype.val '' FiniteProfile.toSet a)‖ := norm_sum_le _ _
        _ ≤ _ := Finset.sum_le_sum fun a _ => ?_
      rw [norm_smul, score, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw e a)]
      have hsign : |if a e then (1 : ℝ) else -1| = 1 := by cases a e <;> norm_num
      rw [hsign, mul_one]
      exact mul_le_mul_of_nonneg_left (hf _) (hw e a)
    _ = _ := by simp_rw [← Finset.sum_mul, hsum]; simp [mul_assoc]

private theorem integral_cube_hasDeriv {Ω : Type*} [MeasurableSpace Ω] [CompleteSpace E]
    (μ : Measure Ω) (F : Ω → Finset ι) (f : Ω → Set ι → E) (B : Ω → ℝ)
    (hB : Integrable B μ) (hB' : Integrable (fun ω => ((F ω).card : ℝ) * (2 * B ω)) μ)
    (hf : ∀ᵐ ω ∂μ, ∀ a, ‖f ω a‖ ≤ B ω)
    (hm : ∀ q ∈ unitInterval, AEStronglyMeasurable (fun ω => cubeMean (F ω) (f ω) q) μ)
    {q : ℝ} (hq : q ∈ unitInterval) :
    HasDerivWithinAt (fun t => ∫ ω, cubeMean (F ω) (f ω) t ∂μ)
      (∫ ω, cubeSlope (F ω) (f ω) q ∂μ) unitInterval q := by
  let P (t : ℝ) (ω : Ω) := cubeMean (F ω) (f ω) t
  let S := unitInterval \ {q}
  have hi (t) (ht : t ∈ unitInterval) : Integrable (P t) μ :=
    hB.mono' (hm t ht) (hf.mono fun ω h => cubeMean_bound _ _ ⟨t, ht⟩ _ h)
  have hqS : ∀ᶠ t in 𝓝[S] q, t ∈ S := self_mem_nhdsWithin
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hd := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[S] q) (F := fun t ω => slope (fun u => P u ω) q t)
    (f := fun ω => cubeSlope (F ω) (f ω) q)
    (fun ω => ((F ω).card : ℝ) * (2 * B ω)) ?_ ?_ hB' ?_
  · refine hd.congr' (hqS.mono fun t ht => ?_)
    have htI : t ∈ unitInterval := ht.1
    simp only [slope_def_module, integral_smul]
    rw [integral_sub (hi t htI) (hi q hq)]
  · exact hqS.mono fun t ht => ((hm t ht.1).sub (hm q hq)).const_smul _
  · refine hqS.mono fun t ht => hf.mono fun ω hω => ?_
    have hnorm : 0 < ‖t - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht.2)
    calc
      _ = ‖t - q‖⁻¹ * ‖P t ω - P q ω‖ := by
        rw [slope_def_module, norm_smul, norm_inv]
      _ ≤ ‖t - q‖⁻¹ * (((F ω).card : ℝ) * (2 * B ω) * ‖t - q‖) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (norm_nonneg _))
        exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ => (cube_hasDeriv (F ω) (f ω) u).hasDerivWithinAt)
          (fun u hu => cubeSlope_bound _ _ ⟨u, hu⟩ _ hω) hq ht.1
      _ = _ := by field_simp
  · exact ae_of_all _ fun ω => hasDerivWithinAt_iff_tendsto_slope.mp
      (cube_hasDeriv (F ω) (f ω) q).hasDerivWithinAt

open Auxiliary839 (Site Config cube moved edges)

private def tailEvent (r : ℕ) (x : Site) : Set Config :=
  {ω | ¬ cluster ω x ⊆ moved x (cube r)}

private theorem tailEvent_meas (r : ℕ) (x : Site) : MeasurableSet (tailEvent r x) := by
  apply measurableSet_setOfPred.mpr
  refine (Measurable.forall fun z => Measurable.imp ?_ measurable_const).not
  exact (Bridge.measurable_cluster x).mem

private theorem tailEvent_bound (L : ℕ) (c : ℝ≥0) (a C : ℝ)
    (ht : ∀ r : ℕ, percolationMeasure L c {ω | ∃ y ∈ cluster ω 0, (r : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(a * r)))) (r : ℕ) (x : Site) :
    percolationMeasure L c (tailEvent r x) ≤ ENNReal.ofReal (C * Real.exp (-(a * r))) := by
  have hpre : (shiftConfig x) ⁻¹' (tailEvent r x) = tailEvent r 0 := by
    ext ω
    simp only [Set.mem_preimage, tailEvent, Set.mem_ofPred_eq]
    have he := cluster_shiftConfig x ω (0 : Site)
    rw [zero_add] at he
    rw [he]
    rw [← moved_image, moved_subset]
    simp
  rw [← (measurePreserving_shiftConfig L c x).measure_preimage (tailEvent_meas r x).nullMeasurableSet,
    hpre]
  refine (measure_mono ?_).trans (ht r)
  intro ω hω
  have hr : ¬ cluster ω 0 ⊆ (cube r : Set Site) := by
    simpa [tailEvent, moved] using hω
  obtain ⟨y, hy, hfar⟩ := Set.not_subset.mp hr
  have hf : ¬ ∀ i, |y i| ≤ (r : ℤ) := fun h => hfar (cube_mem.mpr h)
  obtain ⟨i, hi⟩ := not_forall.mp hf
  refine ⟨y, hy, ?_⟩
  have hcoord : (r : ℝ) ≤ ‖y i‖ := by
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast le_of_lt (lt_of_not_ge hi)
  exact hcoord.trans (norm_le_pi_norm _ i)

private theorem bad_window_bound (L n r : ℕ) (c : ℝ≥0) (a C : ℝ)
    (ht : ∀ s : ℕ, percolationMeasure L c {ω | ∃ y ∈ cluster ω 0, (s : ℝ) ≤ ‖y‖} ≤
      ENNReal.ofReal (C * Real.exp (-(a * s)))) :
    upper L c {ω | ¬ good L n r ω} ≤
      3 * ((window L n r).card : ℝ≥0∞) * ENNReal.ofReal (C * Real.exp (-(a * r))) := by
  let μ := upper L c
  let Q := window L n r
  let U (x : Site) (j : Fin 3) := (fun ω : Layers => ω j) ⁻¹' tailEvent r x
  have hset : {ω | ¬ good L n r ω} = ⋃ x ∈ Q, ⋃ j, U x j := by
    ext ω
    simp [good, Q, U, tailEvent, not_forall]
  have hb (x : Site) (j : Fin 3) : μ (U x j) ≤ ENNReal.ofReal (C * Real.exp (-(a * r))) := by
    have h := measurePreserving_eval_infinitePi (fun _ : Fin 3 => percolationMeasure L c) j
    rw [show μ (U x j) = _ from h.measure_preimage (tailEvent_meas r x).nullMeasurableSet]
    exact tailEvent_bound L c a C ht r x
  rw [hset]
  calc
    _ ≤ ∑ x ∈ Q, μ (⋃ j, U x j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ Q, ∑ _j : Fin 3, ENNReal.ofReal (C * Real.exp (-(a * r))) := by
      exact Finset.sum_le_sum fun x _ => (measure_iUnion_fintype_le μ _).trans
        (Finset.sum_le_sum fun j _ => hb x j)
    _ = _ := by simp [Q, ← mul_assoc]; ac_rfl

private def seek (L n : ℕ) (ω : Layers) (r : ℕ) : Prop :=
  good L n r ω ∨ (¬ ∃ s, good L n s ω) ∧ r = 0

private theorem exists_seek (L n : ℕ) (ω : Layers) : ∃ r, seek L n ω r := by
  by_cases h : ∃ r, good L n r ω
  · obtain ⟨r, hr⟩ := h
    exact ⟨r, .inl hr⟩
  · exact ⟨0, .inr ⟨h, rfl⟩⟩

def radius (L n : ℕ) (ω : Layers) : ℕ := Nat.find (exists_seek L n ω)

private theorem radius_meas (L n : ℕ) : Measurable (radius L n) := by
  apply measurable_find
  intro k
  exact (good_measurable L n k).union
    ((measurableSet_setOfPred.mpr (Measurable.exists fun s =>
      (measurableSet_setOfPred.mp (good_measurable L n s)))).compl.inter (MeasurableSet.const _))

private theorem good_radius {L n : ℕ} {ω : Layers} (h : ∃ r, good L n r ω) :
    good L n (radius L n ω) ω :=
  (Nat.find_spec (exists_seek L n ω)).resolve_right fun hh => hh.1 h

private theorem radius_bad {L n r : ℕ} {ω : Layers} (h : r < radius L n ω) :
    ¬ good L n r ω := fun hg => Nat.find_min (exists_seek L n ω) h (.inl hg)

private theorem window_growth (L n r p : ℕ) :
    ((window L n r).card : ℝ)^p ≤
      ((2 * (n + 3) * (L+1) + 1 : ℝ)^(6*p)) * ((r : ℝ) + 1)^(6*p) := by
  rw [window, cube_count, Nat.cast_pow, ← pow_mul]
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  nlinarith [show 0 ≤ (2 * (n + 3) * L * r + r : ℝ) by positivity]

private theorem decay_summable (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Summable (fun r : ℕ => ((r : ℝ)+1)^k * Real.exp (-(a*r))) := by
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul k ha).comp_injective
    (Nat.succ_injective)
  convert hs.mul_left (Real.exp a) using 1
  funext r
  simp only [Function.comp_apply, Nat.cast_succ]
  rw [show -a * ((r : ℝ)+1) = -(a*r) - a by ring, Real.exp_sub]
  field_simp

theorem radius_integrable (L n : ℕ) (c : ℝ≥0) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (ht : ∀ r : ℕ, percolationMeasure L c {ω | ∃ y ∈ cluster ω 0, (r : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(a * r)))) :
    (∀ᵐ ω ∂upper L c, good L n (radius L n ω) ω) ∧
    ∀ p : ℕ, Integrable (fun ω => ((window L n (radius L n ω)).card : ℝ)^p) (upper L c) := by
  let μ := upper L c
  let Q := window L n
  let b (r : ℕ) := μ {ω | ¬ good L n r ω}
  have hdec (p : ℕ) : ∑' r : ℕ, ((Q (r+1)).card : ℝ≥0∞)^p * b r ≠ ∞ := by
    let K : ℝ := 2 * (2 * (n + 3) * (L + 1) + 1)
    let g (r : ℕ) : ℝ := (3*C*K^(6*(p+1))) * (((r : ℝ)+1)^(6*(p+1)) * Real.exp (-(a*r)))
    have hg := (decay_summable a ha (6*(p+1))).mul_left (3*C*K^(6*(p+1)))
    have hgn (r) : 0 ≤ g r := by dsimp [g, K]; positivity
    apply ne_top_of_le_ne_top (b := ∑' r, ENNReal.ofReal (g r))
    · rw [← ENNReal.ofReal_tsum_of_nonneg hgn hg]
      exact ENNReal.ofReal_ne_top
    · refine tsum_le_tsum fun r => ?_
      have hsub : (Q r).card ≤ (Q (r+1)).card := Finset.card_le_card <|
        cube_mono (Nat.mul_le_mul_left _ (by omega))
      have hw : ((Q (r+1)).card : ℝ)^(p+1) ≤ (K * ((r : ℝ)+1))^(6*(p+1)) := by
        refine (window_growth L n (r+1) (p+1)).trans ?_
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        rw [Nat.cast_add, Nat.cast_one, show K * ((r : ℝ)+1) =
            (2 * (n+3) * (L+1) + 1) * (2 * ((r : ℝ)+1)) by dsimp [K]; ring]
        exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by positivity)
      calc
        _ ≤ ((Q (r+1)).card : ℝ≥0∞)^p *
            (3 * ((Q (r+1)).card : ℝ≥0∞) * ENNReal.ofReal (C * Real.exp (-(a*r)))) := by
          apply mul_le_mul_right
          refine (bad_window_bound L n r c a C ht).trans ?_
          exact mul_le_mul_left (mul_le_mul_right (by exact_mod_cast hsub) 3) _
        _ = ENNReal.ofReal (3 * ((Q (r+1)).card : ℝ)^(p+1) * (C * Real.exp (-(a*r)))) := by
          have hd : ENNReal.ofReal (3 * ((Q (r+1)).card : ℝ)^(p+1)) =
              3 * ((Q (r+1)).card : ℝ≥0∞)^(p+1) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (Nat.cast_nonneg _)]
            simp
          rw [ENNReal.ofReal_mul (p := 3 * ((Q (r+1)).card : ℝ)^(p+1)) (by positivity), hd, pow_succ]
          ac_rfl
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          calc
            _ = (3 * (C * Real.exp (-(a*r)))) * ((Q (r+1)).card : ℝ)^(p+1) := by ring
            _ ≤ (3 * (C * Real.exp (-(a*r)))) * (K * ((r : ℝ)+1))^(6*(p+1)) :=
              mul_le_mul_of_nonneg_left hw (by positivity)
            _ = _ := by dsimp [g]; rw [mul_pow]; ring
  have hae : ∀ᵐ ω ∂μ, ∃ r, good L n r ω := by
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (by simpa using hdec 0))
    exact fun r => measure_mono fun ω hω hr => hω ⟨r, hr⟩
  refine ⟨hae.mono fun ω => good_radius, fun p => ?_⟩
  let f (r : ℕ) : ℝ := ((Q r).card : ℝ)^p
  have hfm : Measurable f := measurable_of_countable f
  apply Integrable.comp_measurable (g := f) _ (radius_meas L n)
  rw [← lintegral_ofReal_ne_top_iff_integrable hfm.aestronglyMeasurable
    (ae_of_all _ fun r => show 0 ≤ f r by dsimp [f]; positivity), lintegral_countable',
    tsum_eq_zero_add' CompleteLattice.summable]
  apply ENNReal.add_ne_top.mpr
  refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), ?_⟩
  apply ne_top_of_le_ne_top (hdec p)
  refine tsum_le_tsum fun r => ?_
  rw [Measure.map_apply (radius_meas L n) (measurableSet_singleton _)]
  have hsub : (radius L n) ⁻¹' {r+1} ⊆ {ω | ¬ good L n r ω} := by
    intro ω hω
    apply radius_bad (r := r)
    change radius L n ω = r+1 at hω
    omega
  have hf : ENNReal.ofReal (f (r+1)) = ((Q (r+1)).card : ℝ≥0∞)^p := by
    dsimp only [f]
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hf]
  exact mul_le_mul_right (measure_mono hsub) _

private theorem masked_law (L : ℕ) (c t : ℝ≥0) (q : unitInterval)
    (h : Auxiliary839.thresh L c * q = Auxiliary839.thresh L t) :
    MeasurePreserving (fun p : Layers × Set Index => masked p.1 p.2)
      ((upper L c).prod (prodBernoulli fun _ => q)) (upper L t) := by
  let e : Layers ≃ᵐ Set Index :=
    (MeasurableEquiv.curry (Fin 3) Bond Bool).symm.trans (openSetEquiv Index)
  have H (b : ℝ≥0) : MeasurePreserving e (upper L b)
      (prodBernoulli fun i : Index => percolationProfile L b i.2) := by
    refine ⟨e.measurable, ?_⟩
    change ((upper L b).map ((openSetEquiv Index) ∘ (MeasurableEquiv.curry
      (Fin 3) Bond Bool).symm)) = _
    rw [← Measure.map_map (openSetEquiv Index).measurable (MeasurableEquiv.curry _ _ _).symm.measurable]
    have heq := Measure.infinitePi_map_curry_symm
      (X := Bool) (ι := Fin 3) (κ := Bond) (fun _ i =>
        ProbabilityTheory.bernoulliMeasure true false (percolationProfile L b i))
    change (Measure.infinitePi fun _ : Fin 3 => percolationMeasure L b).map
      (MeasurableEquiv.curry (Fin 3) Bond Bool).symm = _ at heq
    rw [heq]
    exact map_openSetEquiv_bernoulliPi _
  have hp : (fun i : Index => percolationProfile L c i.2 * q) =
      (fun i : Index => percolationProfile L t i.2) := by
    funext i
    apply Subtype.ext
    change (1 - Real.exp (-((c : ℝ) * bondRate L i.2))) * q =
      1 - Real.exp (-((t : ℝ) * bondRate L i.2))
    rcases Auxiliary218.bondRate_cases L i.2 with h0 | h1
    · simp [h0]
    · simpa only [h1] using h
  have hI : MeasurePreserving (fun p : Set Index × Set Index => p.1 ∩ p.2)
      ((prodBernoulli fun i : Index => percolationProfile L c i.2).prod (prodBernoulli fun _ => q))
      (prodBernoulli fun i : Index => percolationProfile L t i.2) :=
    ⟨measurable_fst.inter measurable_snd, (prodBernoulli_prod_map_inter _ _).trans (congrArg _ hp)⟩
  convert ((H t).symm e).comp (hI.comp ((H c).prod (MeasurePreserving.id _))) using 1
  funext p j b
  apply Bool.eq_iff_iff.mpr
  rw [← mem_openSetEquiv (masked p.1 p.2 j) b]
  change b ∈ openSetEquiv Bond (Auxiliary839.thin (p.1 j) _) ↔
    e.symm (e p.1 ∩ p.2) j b = true
  have ht (w : Layers) : (j,b) ∈ e w ↔ w j b = true := by
    change (j,b) ∈ openSetEquiv Index (fun i => w i.1 i.2) ↔ _
    rw [mem_openSetEquiv]
  simp only [Auxiliary839.thin, MeasurableEquiv.apply_symm_apply, Set.mem_inter_iff, Set.mem_preimage,
    mem_openSetEquiv, ← ht]

abbrev center (N : ℕ) (x : Site) := (cube N).image (· - x)
abbrev average (f : Finset Site → ℝ → E) (N : ℕ) (q : ℝ) :=
  ((cube N).card : ℝ)⁻¹ • ∑ x ∈ cube N, f (center N x) q
abbrev Faces (L : ℕ) := ∀ R : ℕ,
  Tendsto (fun n : ℕ => (((cube n).filter fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
    ((cube n).card : ℝ)) atTop (𝓝 0)

private theorem mean_limit [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω] (L : ℕ)
    (hface : Faces L) (μ : Measure Ω) (Q : Ω → Finset Site) (hQ : Measurable Q)
    (B : Ω → ℝ) (hB : Integrable B μ) (hBn : ∀ ω, 0 ≤ B ω)
    (p : Set Site → ℝ → Ω → E)
    (hi : ∀ D q, q ∈ unitInterval → Integrable (p D q) μ)
    (hb : ∀ᵐ ω ∂μ, ∀ D q, q ∈ unitInterval → ‖p D q ω‖ ≤ B ω)
    (he : ∀ᵐ ω ∂μ, ∀ (D : Finset Site), Q ω ⊆ D → ∀ q, p D q ω = p univ q ω) :
    TendstoUniformlyOn (average fun D q => ∫ ω, p D q ω ∂μ)
      (fun q => ∫ ω, p univ q ω ∂μ) atTop unitInterval := by
  let bad (D : Finset Site) := {ω | ¬ Q ω ⊆ D}
  have hbad (D) : MeasurableSet (bad D) := hQ (MeasurableSet.of_discrete : MeasurableSet {T | ¬ T ⊆ D})
  let g (D : Finset Site) := ∫ ω, (bad D).indicator (fun ω => 2 * B ω) ω ∂μ
  have hM : ∀ D, |g D - 0| ≤ ∫ ω, 2 * B ω ∂μ := by
    intro D
    simp only [sub_zero]
    change ‖∫ ω, (bad D).indicator (fun ω => 2 * B ω) ω ∂μ‖ ≤ _
    apply norm_integral_le_of_norm_le (hB.const_mul 2)
    exact ae_of_all _ fun ω => by
      rw [Set.indicator_apply]
      split <;> simp [hBn ω, abs_of_nonneg (hBn ω)]
  have hg : Tendsto g atTop (𝓝 0) := by
    have hfor : ∀ᵐ ω ∂μ,
        Tendsto (fun D : Finset Site => (bad D).indicator (fun ω => 2 * B ω) ω) atTop (𝓝 0) :=
      ae_of_all _ fun ω => tendsto_const_nhds.congr' <|
        (eventually_ge_atTop (Q ω)).mono fun D hD => by simp [bad, hD]
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (f := fun _ => (0 : ℝ)) (fun ω => 2 * B ω)
      (Eventually.of_forall fun D => (hB.const_mul _ |>.indicator (hbad D)).aestronglyMeasurable)
      (Eventually.of_forall fun D => ae_of_all _ fun ω => by
        rw [Set.indicator_apply]
        split <;> simp [hBn ω, abs_of_nonneg (hBn ω)])
      (hB.const_mul _) hfor
  have hn := Auxiliary839.box_mean_transfer L g 0 (∫ ω, 2 * B ω ∂μ) hg hM hface
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hn ε hε)] with N hN q hq
  have hd (D : Finset Site) : ‖(∫ ω, p D q ω ∂μ) - ∫ ω, p univ q ω ∂μ‖ ≤ g D := by
    rw [← integral_sub (hi D q hq) (hi univ q hq)]
    apply norm_integral_le_of_norm_le ((hB.const_mul 2).indicator (hbad D))
    filter_upwards [hb, he] with ω hω hω'
    rw [Set.indicator_apply]
    split
    · exact (norm_sub_le _ _).trans (by linarith [hω D q hq, hω univ q hq])
    · rw [hω' D (not_not.mp ‹¬ ω ∈ bad D›) q, sub_self, norm_zero]
  have hcard : ((cube N).card : ℝ)⁻¹ * (cube N).card = 1 := by
    have h : (cube N).Nonempty := ⟨0, cube_mem.mpr fun _ => by change |(0 : ℤ)| ≤ _; positivity⟩
    exact inv_mul_cancel₀ (by exact_mod_cast h.card_ne_zero)
  rw [dist_eq_norm]
  calc
    _ = ‖((cube N).card : ℝ)⁻¹ • ∑ x ∈ cube N,
        ((∫ ω, p (center N x) q ω ∂μ) - ∫ ω, p univ q ω ∂μ)‖ := by
      rw [norm_sub_rev]
      simp only [average, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, hcard, one_smul]
    _ ≤ ((cube N).card : ℝ)⁻¹ * ∑ x ∈ cube N, g (center N x) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ((cube N).card : ℝ)⁻¹)]
      gcongr
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => hd _)
    _ < ε := by
      rw [← div_eq_inv_mul]
      exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hN)

abbrev rootMean {n : ℕ} [NeZero n] (L : ℕ) (m : Mark n E)
    (D : Set Site) (x : Site) (b : ℝ) := ∫ ω, sample L m D ω x ∂upper L b.toNNReal

theorem shiftLayers_law (L : ℕ) (b : ℝ≥0) (z : Site) :
    MeasurePreserving (shiftLayers z) (upper L b) (upper L b) := by
  refine ⟨by apply Measurable.of_eval; intro j; exact
    (shiftConfig z).measurable.comp (measurable_pi_apply j), ?_⟩
  unfold upper shiftLayers
  rw [Measure.infinitePi_map_pi _ (fun _ => (shiftConfig z).measurable)]
  simp_rw [(measurePreserving_shiftConfig L b z).map_eq]

theorem root_center {n : ℕ} [NeZero n] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (L : ℕ) (m : Mark n E)
    (hm : ∀ A, Measurable (fun p : Set Site × Set Site => m A p.1 p.2))
    (hm' : ∀ z A U V, m (pathShift z n A) (moved z U) (moved z V) = m A U V)
    (N : ℕ) (x : Site) (b : ℝ) :
    rootMean L m (cube N) x b = rootMean L m (center N x) 0 b := by
  have hp := shiftLayers_law L b.toNNReal (-x)
  have hD : moved (-x) (cube N : Set Site) = (center N x : Set Site) := by
    rw [moved_image, Finset.coe_image]
    simp only [sub_eq_add_neg]
  have he (ω : Layers) := sample_shift L m hm' (cube N) ω (-x) x
  simp only [hD, add_neg_cancel] at he
  change (∫ ω, sample L m (cube N) ω x ∂upper L b.toNNReal) =
    ∫ ω, sample L m (center N x) ω 0 ∂upper L b.toNNReal
  conv_rhs => rw [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable
    (sample_measurable L m hm _ _).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun ω => (he ω).symm)

private theorem masked_sample_meas {n : ℕ} [NeZero n] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (L : ℕ) (m : Mark n E)
    (hm : ∀ A, Measurable (fun p : Set Site × Set Site => m A p.1 p.2)) (D : Set Site) :
    Measurable (fun p : Layers × Set Index => sample L m D (masked p.1 p.2) 0) := by
  apply (sample_measurable L m hm D 0).comp
  apply Measurable.of_eval
  intro j
  have hf : Measurable (fun p : Layers × Set Index => p.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hg : Measurable (fun p : Layers × Set Index => Prod.mk j ⁻¹' p.2) :=
    (measurable_preimage_set (Prod.mk j : Bond → Index)).comp measurable_snd
  exact Auxiliary839.thin_measurable.comp (hf.prodMk hg)

private theorem profileSum_meas {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : Finset ι) (c : (F → Bool) → ℝ)
    (s : Ω → Set ι → E) (hs : ∀ v, Measurable (fun ω => s ω v)) :
    Measurable (fun ω => ∑ v : F → Bool, c v • s ω (Subtype.val '' FiniteProfile.toSet v)) :=
  Finset.measurable_fun_sum _ fun v _ => (hs (Subtype.val '' FiniteProfile.toSet v)).const_smul (c v)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem measurable_rank {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {r : Ω → ℕ} (hr : Measurable r) (f : ℕ → Ω → E) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun ω => f (r ω) ω) :=
  (measurable_from_prod_countable_left (f := fun p : Ω × ℕ => f p.2 p.1) hf).comp
    (measurable_id.prodMk hr)

private theorem transfer_finish [CompleteSpace E] (r : Set Site → ℝ → E)
    {bMax c : ℝ≥0} (hc : bMax < c) {q w : ℝ → ℝ} (hw : Continuous w)
    (hcurve : MapsTo q (Icc (0 : ℝ) (c : ℝ)) unitInterval)
    (P V : Set Site → ℝ → E)
    (hbEq : ∀ D b, b ∈ Icc (0 : ℝ) (c : ℝ) → r D b = P D (q b))
    (H : TendstoUniformlyOn (average (fun D => P D)) (P univ) atTop unitInterval)
    (H' : TendstoUniformlyOn (average (fun D => V D)) (V univ) atTop unitInterval)
    (hd : ∀ D b, b ∈ Icc (0 : ℝ) (bMax : ℝ) →
      HasDerivWithinAt (r D) (w b • V D (q b)) (Ici 0) b) :
    let f := average (fun D => r D)
    let g := r univ
    let I := Icc (0 : ℝ) (bMax : ℝ)
    (∀ b ∈ I, DifferentiableWithinAt ℝ g (Ici 0) b ∧
      ∀ N, DifferentiableWithinAt ℝ (f N) (Ici 0) b) ∧
    TendstoUniformlyOn f g atTop I ∧
    TendstoUniformlyOn (fun N b => derivWithin (f N) (Ici 0) b)
      (fun b => derivWithin g (Ici 0) b) atTop I := by
  let J := Icc (0 : ℝ) (bMax : ℝ)
  have hmem {b : ℝ} (hb : b ∈ J) : b ∈ Icc (0 : ℝ) (c : ℝ) := ⟨hb.1, hb.2.trans hc.le⟩
  have hda (N : ℕ) (b : ℝ) (hbi : b ∈ J) :
      HasDerivWithinAt (average (fun D => r D) N)
        (w b • average (fun D => V D) N (q b)) (Ici 0) b := by
    have hs := HasDerivWithinAt.fun_sum (u := cube N) (fun x _ => hd (center N x) b hbi)
    have hs' := hs.const_smul ((cube N).card : ℝ)⁻¹
    change HasDerivWithinAt (average (fun D => r D) N) _ _ _ at hs'
    simpa only [average, Finset.smul_sum, smul_comm ((cube N).card : ℝ)⁻¹ (w b)] using hs' 
  refine ⟨fun b hb => ⟨(hd univ b hb).differentiableWithinAt,
    fun N => (hda N b hb).differentiableWithinAt⟩, ?_, ?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp H ε hε] with N hN b hb
    simpa only [average, hbEq _ _ (hmem hb)] using hN (q b) (hcurve (hmem hb))
  · obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (bMax : ℝ))).exists_bound_of_continuousOn
      hw.continuousOn
    let K' := max K 1
    have hpos : 0 < K' := zero_lt_one.trans_le (le_max_right _ _)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp H' (ε / K') (div_pos hε hpos)] with N hN b hb
    rw [(hda N b hb).derivWithin (uniqueDiffOn_Ici (0 : ℝ) b hb.1),
      (hd univ b hb).derivWithin (uniqueDiffOn_Ici (0 : ℝ) b hb.1), dist_eq_norm, ← smul_sub, norm_smul]
    refine (mul_le_mul_of_nonneg_right ((hK b hb).trans (show K ≤ K' from le_max_left K 1)) (norm_nonneg _)).trans_lt ?_
    have hr := hN (q b) (hcurve (hmem hb))
    rw [dist_eq_norm, lt_div_iff₀ hpos] at hr
    simpa only [mul_comm] using hr

private theorem integrate_masked {n : ℕ} [NeZero n] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (L : ℕ) (m : Mark n E)
    (hm : ∀ A, Measurable (fun p : Set Site × Set Site => m A p.1 p.2)) (D : Set Site)
    (c b : ℝ≥0) (t : unitInterval) (hqt : Auxiliary839.thresh L c * t = Auxiliary839.thresh L b)
    (hgood : ∀ᵐ ω ∂upper L c, good L n (radius L n ω) ω)
    {B : Layers → ℝ} (hB : Integrable B (upper L c))
    (hb : ∀ᵐ ω ∂upper L c, ∀ v, ‖sample L m D (masked ω v) 0‖ ≤ B ω) :
    (∫ ω, sample L m D ω 0 ∂upper L b) =
      ∫ ω, cubeMean (Finset.univ ×ˢ edges (window L n (radius L n ω)))
        (fun v => sample L m D (masked ω v) 0) t ∂upper L c := by
  let ν := prodBernoulli fun _ : Index => t
  let s (p : Layers × Set Index) := sample L m D (masked p.1 p.2) 0
  have h := masked_law L c b t hqt
  have hf : MeasurePreserving Prod.fst ((upper L c).prod ν) (upper L c) := measurePreserving_fst
  have hs : Integrable s ((upper L c).prod ν) :=
    (hf.integrable_comp_of_integrable hB).mono' (masked_sample_meas L m hm D).aestronglyMeasurable
      ((hf.quasiMeasurePreserving.ae hb).mono fun p hp => hp p.2)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable
    (sample_measurable L m hm _ _).aestronglyMeasurable]
  change (∫ p, s p ∂(upper L c).prod ν) = _
  rw [integral_prod s hs]
  apply integral_congr_ae
  filter_upwards [hgood] with ω g
  symm
  apply cubeMean_integral
  intro v
  refine sample_congr g m rfl (masked_le ω _) (masked_le ω _) fun j =>
    mask_congr ω (fun k e he => by simp [he]) j

private theorem polynomial_dominators {n : ℕ} [NeZero n] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (L : ℕ) (hL : 1 ≤ L)
    (c : ℝ≥0) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (ht : ∀ r : ℕ, percolationMeasure L c {ω | ∃ y ∈ cluster ω 0, (r : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(a * r))))
    (m : Mark n E)
    (d : ℕ) (hmark : ∀ Q : Finset Site, ∀ A : Path n, (∀ j, A j ⊆ Q) →
      ∀ U V : Set Site, U ⊆ Q → V ⊆ Q → ‖m A U V‖ ≤ (Q.card : ℝ)^d) :

    let μ := upper L c
    let Q r := window L n r
    let ρ := radius L n
    let F (r : ℕ) : Finset Index := Finset.univ ×ˢ edges (Q r)
    let B (ω : Layers) : ℝ := 2 * ((Q (ρ ω)).card : ℝ)^(2*n+4+d)
    let B' (ω : Layers) : ℝ := ((F (ρ ω)).card : ℝ) * (2 * B ω)
    (∀ᵐ ω ∂μ, good L n (ρ ω) ω) ∧ Integrable B μ ∧ Integrable B' μ ∧
      (∀ᵐ ω ∂μ, ∀ D v, ‖sample L m D (masked ω v) 0‖ ≤ B ω) := by
  let μ := upper L c
  let Q r := window L n r
  let ρ := radius L n
  let F (r : ℕ) : Finset Index := Finset.univ ×ˢ edges (Q r)
  let B (ω : Layers) : ℝ := 2 * ((Q (ρ ω)).card : ℝ)^(2*n+4+d)
  let B' (ω : Layers) : ℝ := ((F (ρ ω)).card : ℝ) * (2 * B ω)
  let s D (ω : Layers) v := sample L m D (masked ω v) 0
  obtain ⟨hgood, hpow⟩ := radius_integrable L n c ha hC ht
  have hB : Integrable B μ := (hpow _).const_mul _
  have hB' : Integrable B' μ := by
    refine ((hpow (2*n+4+d+2)).const_mul 12).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact ((measurable_of_countable fun r : ℕ =>
        ((F r).card : ℝ) * (2 * (2 * ((Q r).card : ℝ)^(2*n+4+d)))).comp
          (radius_meas L n)).aestronglyMeasurable
    · have hf : ((F (ρ ω)).card : ℝ) ≤ 3 * ((Q (ρ ω)).card : ℝ)^2 := by
        unfold F
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Auxiliary839.card_edges (Q (ρ ω))) (by positivity)
      rw [Real.norm_of_nonneg (by dsimp [B', B]; positivity)]
      change ((F (ρ ω)).card : ℝ) * (2 * B ω) ≤ 12 * ((Q (ρ ω)).card : ℝ)^(2*n+4+d+2)
      refine (mul_le_mul_of_nonneg_right hf (by dsimp [B]; positivity)).trans_eq ?_
      rw [pow_add]
      dsimp only [B]
      ring
  have hb : ∀ᵐ ω ∂μ, ∀ D v, ‖s D ω v‖ ≤ B ω := hgood.mono fun ω g D v => by
    convert sample_bound g hL m _ (by positivity) (hmark _) D _ (masked_le ω v) using 1
    simp only [B, pow_add]; ring
  exact ⟨hgood, hB, hB', hb⟩

private theorem polynomial_uniform {Ω : Type*} [MeasurableSpace Ω] [CompleteSpace E]
    (L : ℕ) (hface : Faces L) (μ : Measure Ω) (F : Ω → Finset Index)
    (Q : Ω → Finset Site) (hQ : Measurable Q) (B : Ω → ℝ) (hB : Integrable B μ)
    (hB' : Integrable (fun ω => ((F ω).card : ℝ) * (2 * B ω)) μ)
    (hBn : ∀ ω, 0 ≤ B ω) (hB'n : ∀ ω, 0 ≤ ((F ω).card : ℝ) * (2 * B ω))
    (s : Set Site → Ω → Set Index → E) (hb : ∀ᵐ ω ∂μ, ∀ D v, ‖s D ω v‖ ≤ B ω)
    (hmp : ∀ D t, AEStronglyMeasurable (fun ω => cubeMean (F ω) (s D ω) t) μ)
    (hmv : ∀ D t, AEStronglyMeasurable (fun ω => cubeSlope (F ω) (s D ω) t) μ)
    (hlocal : ∀ᵐ ω ∂μ, ∀ (D : Finset Site), Q ω ⊆ D → s D ω = s univ ω) :
    (TendstoUniformlyOn (average fun D t => ∫ ω, cubeMean (F ω) (s D ω) t ∂μ)
      (fun t => ∫ ω, cubeMean (F ω) (s univ ω) t ∂μ) atTop unitInterval) ∧
    (TendstoUniformlyOn (average fun D t => ∫ ω, cubeSlope (F ω) (s D ω) t ∂μ)
      (fun t => ∫ ω, cubeSlope (F ω) (s univ ω) t ∂μ) atTop unitInterval) := by
  have hpb := hb.mono fun ω h D t ht => cubeMean_bound (F ω) (s D ω) ⟨t,ht⟩ (B ω) (h D)
  have hvb := hb.mono fun ω h D t ht => cubeSlope_bound (F ω) (s D ω) ⟨t,ht⟩ (B ω) (h D)
  refine ⟨mean_limit L hface μ Q hQ B hB hBn (fun D t ω => cubeMean (F ω) (s D ω) t)
    (fun D t ht => hB.mono' (hmp D t) (hpb.mono fun ω h => h D t ht))
    hpb (hlocal.mono fun _ h D hD t => by rw [h D hD]), ?_⟩
  exact mean_limit L hface μ Q hQ _ hB' hB'n (fun D t ω => cubeSlope (F ω) (s D ω) t)
    (fun D t ht => hB'.mono' (hmv D t) (hvb.mono fun ω h => h D t ht))
    hvb (hlocal.mono fun _ h D hD t => by rw [h D hD])

private theorem rooted_polynomials {n : ℕ} [NeZero n] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (L : ℕ) (hL : 1 ≤ L) (hface : Faces L)
    (c : ℝ≥0) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (ht : ∀ r : ℕ, percolationMeasure L c {ω | ∃ y ∈ cluster ω 0, (r : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(a * r))))
    (m : Mark n E) (hm : ∀ A, Measurable (fun p : Set Site × Set Site => m A p.1 p.2))
    (d : ℕ) (hmark : ∀ Q : Finset Site, ∀ A : Path n, (∀ j, A j ⊆ Q) →
      ∀ U V : Set Site, U ⊆ Q → V ⊆ Q → ‖m A U V‖ ≤ (Q.card : ℝ)^d) :

    ∃ P V : Set Site → ℝ → E,
      (∀ D (b : ℝ≥0) (t : unitInterval), Auxiliary839.thresh L c * t = Auxiliary839.thresh L b →
        (∫ ω, sample L m D ω 0 ∂upper L b) = P D t) ∧
      (∀ D t, t ∈ unitInterval → HasDerivWithinAt (P D) (V D t) unitInterval t) ∧
      TendstoUniformlyOn (average (fun D => P D)) (P univ) atTop unitInterval ∧
      TendstoUniformlyOn (average (fun D => V D)) (V univ) atTop unitInterval := by
  let μ := upper L c
  let Q r := window L n r
  let ρ := radius L n
  let F (r : ℕ) : Finset Index := Finset.univ ×ˢ edges (Q r)
  let B (ω : Layers) : ℝ := 2 * ((Q (ρ ω)).card : ℝ)^(2*n+4+d)
  let B' (ω : Layers) : ℝ := ((F (ρ ω)).card : ℝ) * (2 * B ω)
  let s D (ω : Layers) v := sample L m D (masked ω v) 0
  let P D q (ω : Layers) := cubeMean (F (ρ ω)) (s D ω) q
  let V D q (ω : Layers) := cubeSlope (F (ρ ω)) (s D ω) q
  obtain ⟨hgood, hB, hB', hb⟩ := polynomial_dominators L hL c ha hC ht m d hmark
  have hms (D : Set Site) (v : Set Index) : Measurable (fun ω : Layers => s D ω v) := by
    let g (ω : Layers) : Layers × Set Index := (ω, v)
    have hg : Measurable g := measurable_id.prodMk measurable_const
    change Measurable ((fun p : Layers × Set Index => sample L m D (masked p.1 p.2) 0) ∘ g)
    exact (masked_sample_meas L m hm D).comp hg
  have hmp (D : Set Site) (t : ℝ) : Measurable (P D t) := by
    apply measurable_rank (radius_meas L n) (fun j ω => cubeMean (F j) (s D ω) t)
    intro j
    exact profileSum_meas (F j) (weight (fun _ => t)) (s D) (hms D)
  have hmv (D : Set Site) (t : ℝ) : Measurable (V D t) := by
    apply measurable_rank (radius_meas L n) (fun j ω => cubeSlope (F j) (s D ω) t)
    intro j
    exact profileSum_meas (F j) (fun v => ∑ e : F j, score (fun _ => t) e v) (s D) (hms D)
  obtain ⟨H, H'⟩ := polynomial_uniform L hface μ (F ∘ ρ) (Q ∘ ρ)
    ((measurable_of_countable Q).comp (radius_meas L n)) B hB hB'
    (fun ω => by dsimp [B]; positivity) (fun ω => by dsimp [B',B]; positivity)
    s hb (fun D t => (hmp D t).aestronglyMeasurable) (fun D t => (hmv D t).aestronglyMeasurable)
    (hgood.mono fun ω g D hD => funext fun v => by
      have hh : (window L n (radius L n ω) : Set Site) ⊆ D := hD
      exact sample_congr g m ((Set.inter_eq_right.mpr hh).trans (Set.univ_inter _).symm)
        (masked_le ω v) (masked_le ω v) fun _ => rfl)
  refine ⟨fun D t => ∫ ω, P D t ω ∂μ, fun D t => ∫ ω, V D t ω ∂μ, ?_, ?_, H, H'⟩
  · intro D b t hqt
    exact integrate_masked L m hm D c b t hqt hgood hB (hb.mono fun ω h => h D)

  · exact fun D t ht => integral_cube_hasDeriv μ (F ∘ ρ) (s D) B hB hB'
      (hb.mono fun ω hh => hh D) (fun q _ => (hmp D q).aestronglyMeasurable) ht

theorem transfer {n : ℕ} [NeZero n] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (L : ℕ) (hL : 1 ≤ L) (hface : Faces L)
    {bMax c : ℝ≥0} (hc : bMax < c) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (ht : ∀ r : ℕ, percolationMeasure L c {ω | ∃ y ∈ cluster ω 0, (r : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(a * r))))
    (m : Mark n E) (hm : ∀ A, Measurable (fun p : Set Site × Set Site => m A p.1 p.2))
    (d : ℕ) (hmark : ∀ Q : Finset Site, ∀ A : Path n, (∀ j, A j ⊆ Q) →
      ∀ U V : Set Site, U ⊆ Q → V ⊆ Q → ‖m A U V‖ ≤ (Q.card : ℝ)^d) :
    let f := average (fun D => rootMean L m D 0)
    let g := rootMean L m univ 0
    let I := Icc (0 : ℝ) (bMax : ℝ)
    (∀ b ∈ I, DifferentiableWithinAt ℝ g (Ici 0) b ∧
      ∀ N, DifferentiableWithinAt ℝ (f N) (Ici 0) b) ∧
    TendstoUniformlyOn f g atTop I ∧
    TendstoUniformlyOn (fun N b => derivWithin (f N) (Ici 0) b)
      (fun b => derivWithin g (Ici 0) b) atTop I := by
  have hc₀ : (0 : ℝ) < c := (show 0 ≤ (bMax : ℝ) from bMax.coe_nonneg).trans_lt hc
  obtain ⟨q,w,hq,hw,hcurve⟩ := Auxiliary839.parameter_curve hL 0 c (by simpa using hc₀)
  simp only [NNReal.coe_zero, tsub_zero] at hcurve
  obtain ⟨P,V,hP,hV,hlim,hdlim⟩ := rooted_polynomials L hL hface c ha hC ht m hm d hmark
  have hbEq (D : Set Site) (b : ℝ) (hb : b ∈ Icc 0 (c : ℝ)) :
      rootMean L m D 0 b = P D (q b) := hP D b.toNNReal ⟨q b, (hcurve b hb).1⟩ (hcurve b hb).2
  refine transfer_finish (fun D => rootMean L m D 0) hc hw (fun b hb => (hcurve b hb).1)
    P V hbEq hlim hdlim fun D b hb => ?_
  have hc' : (bMax : ℝ) < c := hc
  have hs : b ∈ Icc (0 : ℝ) (c : ℝ) := ⟨hb.1, hb.2.trans hc'.le⟩
  have hh := (hV D _ (hcurve b hs).1).scomp b (hq b).hasDerivWithinAt (fun x hx => (hcurve x hx).1)
  apply (hh.congr (hbEq D) (hbEq D b hs)).congr_set
  filter_upwards [gt_mem_nhds (hb.2.trans_lt hc')] with x hx
  simp only [Set.mem_Icc, Set.mem_Ici, and_iff_left hx.le]

end

end Auxiliary843

end Z6
