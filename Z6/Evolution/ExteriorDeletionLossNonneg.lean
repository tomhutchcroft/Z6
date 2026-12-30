module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import PercLib.Models.NormalizedSmallIntensity
import PercLib.Percolation.Bond.SubcriticalAnalyticity
import Z6.Bridge.Sharpness
import Z6.Foundations.TreeGraphBounds

/-!
# Exterior deletion losses

sec:foundations
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem offMoment_le_volumeMoment (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (k : ℕ) (x : Fin 6 → ℤ) (hx : x ∉ A) :
    offMoment L β A k x ≤ volumeMoment L β k := by
  simp only [offMoment, clusterOff_of_notMem hx]
  calc
    _ ≤ ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      apply pow_le_pow_left'
      apply ENat.toENNReal_le.mpr
      apply encard_le_encard
      intro y hy
      apply (isUpperSet_connection x y) (a := closeAt A ω) (b := ω) _ hy
      intro e
      classical
      simp only [closeAt]
      split_ifs <;> simp
    _ = _ := by
      have h := lintegral_cluster_add L β 0 x (fun s => (s.encard : ℝ≥0∞) ^ k)
      simpa only [zero_add, (add_left_injective x).encard_image, volumeMoment] using h

private theorem weight_sum {L : ℕ} (hL : 1 ≤ L) (A : Finset (Fin 6 → ℤ)) :
    ∑' x, ENNReal.ofReal (attachWeight L A x) = A.card := by
  have hrow (a : Fin 6 → ℤ) :
      ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L (x - a)) = 1 := by
    calc
      _ = ∑' x : Fin 6 → ℤ, ENNReal.ofReal (interaction L x) :=
        (Equiv.subRight a).tsum_eq _
      _ = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
          (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
        simp
  simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Bridge.interaction_nonneg L _),
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
        hrow, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem mergeRate_lt_top (L : ℕ) (A : Finset (Fin 6 → ℤ))
    (C : Set (Fin 6 → ℤ)) : mergeRate L A C < ⊤ := by
  have hs (a : A) : Summable (fun b : C => interaction L ((b : Fin 6 → ℤ) - a)) := by
    have hfull : Summable (fun b : Fin 6 → ℤ => interaction L (b - a)) :=
      (Equiv.subRight (a : Fin 6 → ℤ)).summable_iff.mpr (Bridge.summable_interaction L)
    exact ((summable_subtype_and_compl (s := C) (f := fun b : Fin 6 → ℤ =>
      interaction L (b - a))).mpr hfull).1
  unfold mergeRate
  rw [tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro a _
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun b : C => Bridge.interaction_nonneg L _) (hs a)]
  exact ENNReal.ofReal_lt_top

private theorem flow_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : 0 < flowG L β := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  rw [flowG]
  apply div_pos _ (sq_pos_of_pos hχ)
  by_cases hp : 0 < β
  · rw [derivWithin_of_mem_nhds (Ici_mem_nhds (show 0 < (β : ℝ) from hp))]
    open PercLib.Percolation.Bond in
    have hdiag : ∀ x, Bridge.boxKernel L s(x, x) = 0 := by
      intro x
      simp [Bridge.boxKernel_mk, interaction]
    open PercLib.Percolation.Bond in
    have hnonzero : Bridge.boxKernel L ≠ 0 := by
      intro hz
      have he := congrArg (fun k => k s((0 : Fin 6 → ℤ), Pi.single 0 1)) hz
      rw [Bridge.boxKernel_mk, sub_zero] at he
      exact (Real.toNNReal_pos.mpr (Foundations.interaction_single_pos hL)).ne' he
    have hder := (PercLib.Percolation.Bond.strictMonoOn_and_deriv_pos_toReal_chi_of_transitive
        (Bridge.boxKernel L) hdiag hnonzero (Bridge.boxKernel_transitive L)
        (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ)).2
    have hd := hder (β : ℝ) (by
      refine ⟨hp, ?_⟩
      simpa only [Real.toNNReal_coe, ← Bridge.criticalIntensity_eq_rootCriticalIntensity] using hβ)
    have heq : chiReal L = fun b : ℝ => (PercLib.Percolation.Bond.chi
        (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) 0).toReal := by
      funext b
      rw [chiReal, Bridge.susceptibility_eq_chi]
    rwa [heq]
  have hz : β = 0 := le_antisymm (not_lt.mp hp) bot_le
  subst β
  change 0 < derivWithin (chiReal L) (Ici 0) 0
  open PercLib.Percolation.Bond in
  have hrow : ∀ v : Fin 6 → ℤ,
      rowSum (fun e => (Bridge.boxKernel L e : ℝ≥0∞)) v = 1 := by
    intro v
    classical
    rw [rowSum_def]
    have hs : Summable (fun w : Fin 6 → ℤ => interaction L (w - v)) :=
      (Equiv.subRight v).summable_iff.mpr (Bridge.summable_interaction L)
    calc
      (∑' w : Fin 6 → ℤ, if w = v then 0 else (Bridge.boxKernel L s(v, w) : ℝ≥0∞))
          = ∑' w : Fin 6 → ℤ, ENNReal.ofReal (interaction L (w - v)) :=
            tsum_congr fun w => by
              split_ifs with h
              · subst w
                simp [interaction]
              · simp [← ENNReal.ofReal_coe_nnreal, Bridge.coe_boxKernel_mk]
      _ = ENNReal.ofReal (∑' w : Fin 6 → ℤ, interaction L (w - v)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun w => Bridge.interaction_nonneg L _) hs).symm
      _ = 1 := by
        have ht : (∑' w : Fin 6 → ℤ, interaction L (w - v)) =
            ∑' w : Fin 6 → ℤ, interaction L w := (Equiv.subRight v).tsum_eq _
        rw [ht, Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
        simp
  have hzero : chiReal L 0 = 1 := by
    simp [chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]
  have hd : HasDerivWithinAt (chiReal L) 1 (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp
    rw [hset]
    have hlo : Tendsto (fun x : ℝ => 1 - x / 2) (𝓝[>] 0) (𝓝 1) := by
      have h : ContinuousAt (fun x : ℝ => 1 - x / 2) 0 := by fun_prop
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have hhi : Tendsto (fun x : ℝ => (1 - x)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have h : ContinuousAt (fun x : ℝ => (1 - x)⁻¹) 0 := by fun_prop (disch := norm_num)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have hb : ∀ᶠ x in 𝓝[>] (0 : ℝ), 1 - x / 2 ≤ slope (chiReal L) 0 x ∧
        slope (chiReal L) 0 x ≤ (1 - x)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
        with x hx hx1
      have hx0 : 0 < x := hx
      obtain ⟨_, h1, h2⟩ := PercLib.Models.NormalizedSmallIntensity.toReal_chi_bounds
        (Bridge.boxKernel L) hrow hx0.le hx1 0
      rw [← Bridge.susceptibility_eq_chi] at h1 h2
      change _ ≤ chiReal L x at h1
      change chiReal L x ≤ _ at h2
      rw [slope_def_field, hzero, sub_zero, le_div_iff₀ hx0, div_le_iff₀ hx0]
      constructor
      · nlinarith
      · have hmul := inv_mul_cancel₀ (sub_ne_zero.mpr hx1.ne')
        nlinarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hb.mono fun _ => And.left)
      (hb.mono fun _ => And.right)
  rw [hd.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))]
  norm_num

private theorem moment_union_le (L : ℕ) (β : ℝ≥0) (A C : Finset (Fin 6 → ℤ))
    (m : ℕ) (x : Fin 6 → ℤ) :
    offMoment L β (A ∪ C) m x ≤ offMoment L β A m x := by
  classical
  apply lintegral_mono
  intro ω
  apply pow_le_pow_left'
  apply ENat.toENNReal_le.mpr
  apply encard_le_encard
  rintro y ⟨hx, hy⟩
  refine ⟨fun h => hx (Finset.mem_union_left _ h), (isUpperSet_connection x y) ?_ hy⟩
  intro e
  by_cases h : ∃ a ∈ A, a ∈ e.1
  · obtain ⟨a, ha, he⟩ := h
    have hu : ∃ a ∈ A ∪ C, a ∈ e.1 := ⟨a, Finset.mem_union_left _ ha, he⟩
    unfold closeAt
    rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
    exact Bool.false_le _
  · simp only [closeAt, h, ite_false]
    split_ifs <;> simp

set_option linter.unusedVariables false in
/-- sec:foundations -/
theorem exterior_deletion_loss_nonneg_of_inputs
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
        (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset (Fin 6 → ℤ)) (hAC : Disjoint A C) (m : ℕ) (hm : 1 ≤ m) :
    let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
    let Lm := ℓ.toReal / normalizer
    let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
    (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
    ℓ < ⊤ ∧
    Summable (fun x => attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
    ℓ.toReal = ∑' x, attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
    0 ≤ ℓ.toReal ∧
    mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
    (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal) := by
  classical
  let f := fun x => ENNReal.ofReal (attachWeight L A x) *
    (offMoment L β A m x - offMoment L β (A ∪ C) m x)
  have hmono := moment_union_le L β A C m
  have hv := volumeMoment_lt_top hβ m
  have hoff (x) : offMoment L β A m x < ⊤ := by
    by_cases hx : x ∈ A
    · simp [offMoment_of_mem L β hx (by omega : m ≠ 0)]
    · exact (offMoment_le_volumeMoment L β A m x hx).trans_lt hv
  have hfin : ∑' x, f x < ⊤ := by
    calc
      _ ≤ ∑' x, ENNReal.ofReal (attachWeight L A x) * volumeMoment L β m := by
        apply tsum_le_tsum
        intro x
        dsimp only [f]
        apply mul_le_mul_right
        apply le_trans (tsub_le_self ..)
        by_cases hx : x ∈ A
        · simp [offMoment_of_mem L β hx (by omega : m ≠ 0)]
        · exact offMoment_le_volumeMoment L β A m x hx
      _ = _ := by rw [ENNReal.tsum_mul_right, weight_sum hL]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hv
  have hpoint (x) : (f x).toReal = attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) := by
    dsimp only [f]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg ..),
      ENNReal.toReal_sub_of_le (hmono x) (hoff x).ne]
  have hs := ENNReal.summable_toReal hfin.ne
  have he := ENNReal.tsum_toReal_eq (fun x => (le_tsum f x : f x ≤ ∑' y, f y).trans_lt hfin |>.ne)
  simp_rw [hpoint] at hs he
  have hG := flow_pos hL hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hm1 : 1 ≤ volumeMoment L β m := by
    calc
      _ = ∫⁻ _ : Bond → Bool, 1 ∂percolationMeasure L β := by simp
      _ ≤ _ := lintegral_mono fun ω => one_le_pow₀ (one_le_encard_cluster ω)
  have hmpos := ENNReal.toReal_pos (zero_lt_one.trans_le hm1).ne' hv.ne
  refine ⟨fun x => ⟨hmono x, hoff x⟩, hfin, hs, he, ENNReal.toReal_nonneg,
    mergeRate_lt_top L A C, div_mul_cancel₀ _ (mul_pos hG hχ).ne', ?_⟩
  intro hA
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hd := mul_pos (mul_pos hG hmpos) hcard
  exact ⟨div_nonneg ENNReal.toReal_nonneg hd.le, div_mul_cancel₀ _ hd.ne'⟩

end Z6
