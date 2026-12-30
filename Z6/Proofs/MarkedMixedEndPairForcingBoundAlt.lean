module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Foundations.EntryParameters
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import PercLib.Models.NormalizedSmallIntensity
import PercLib.Percolation.Bond.SubcriticalAnalyticity
import Z6.Bridge.Sharpness
import Z6.Foundations.TreeGraphBounds

/-!
# Marked mixed end pair forcing bound

The conditional theorem `Z6.marked_mixed_end_pair_forcing_bound_of_inputs` reduces the
finite-cluster, truncated loss form of the bound to the set-level mixed return estimate
`Z6.mixed_pair_return_estimate_of_inputs`.
-/

open Classical
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

namespace Auxiliary2977.MarkedMixedEndPairForcingBound

open Set

theorem closeAt_anti {U V : Finset (Fin 6 → ℤ)} (h : U ⊆ V) (ω : Bond → Bool) :
    closeAt V ω ≤ closeAt U ω := by
  classical
  intro e
  by_cases h2 : ∃ a ∈ U, a ∈ e.1
  · have h1 : ∃ a ∈ V, a ∈ e.1 := by obtain ⟨a, ha, hae⟩ := h2; exact ⟨a, h ha, hae⟩
    simp only [closeAt, h1, h2, ite_true]
    exact le_rfl
  · by_cases h1 : ∃ a ∈ V, a ∈ e.1
    · simp only [closeAt, h1, h2, ite_true, ite_false]
      exact Bool.false_le _
    · simp only [closeAt, h1, h2, ite_false]
      exact le_rfl

theorem clusterOff_mono {U V : Finset (Fin 6 → ℤ)} (h : U ⊆ V) (ω : Bond → Bool)
    (x : Fin 6 → ℤ) : clusterOff V ω x ⊆ clusterOff U ω x := by
  intro y hy
  obtain ⟨hxV, hy⟩ := hy
  exact ⟨fun hx => hxV (h hx), cluster_mono (closeAt_anti h ω) x hy⟩

theorem offMoment_anti {L : ℕ} {β : ℝ≥0} {U V : Finset (Fin 6 → ℤ)} (h : U ⊆ V) (k : ℕ)
    (x : Fin 6 → ℤ) : offMoment L β V k x ≤ offMoment L β U k x := by
  refine lintegral_mono fun ω => ?_
  gcongr
  exact clusterOff_mono h ω x

theorem attachWeight_nonneg (L : ℕ) (A : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :
    0 ≤ attachWeight L A v :=
  Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _

theorem ell_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ) (hm : m ≠ 0) (A C : Finset (Fin 6 → ℤ)) :
    (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)) =
      ENNReal.ofReal (contactLossNum L β m A C) := by
  have hp : ∀ x, offMoment L β A m x ≠ ⊤ := fun x => (Auxiliary47.offMoment_lt_top hβ A m x).ne
  have hq : ∀ x, offMoment L β (A ∪ C) m x ≠ ⊤ := fun x => (Auxiliary47.offMoment_lt_top hβ _ m x).ne
  have hmono : ∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x :=
    fun x => offMoment_anti Finset.subset_union_left m x
  set g : (Fin 6 → ℤ) → ℝ := fun x => attachWeight L A x *
    ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) with hg
  have hgnn : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (attachWeight_nonneg L A x) (by
      rw [sub_nonneg]
      exact ENNReal.toReal_mono (hp x) (hmono x))
  have hpt : ∀ x, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A m x - offMoment L β (A ∪ C) m x) = ENNReal.ofReal (g x) := by
    intro x
    rw [hg]
    simp only
    rw [ENNReal.ofReal_mul (attachWeight_nonneg L A x),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hp x), ENNReal.ofReal_toReal (hq x)]
  have hfin : ∑' x, ENNReal.ofReal (g x) ≠ ⊤ := by
    have hle : ∑' x, ENNReal.ofReal (g x) ≤ attachMoment L β A m := by
      calc ∑' x, ENNReal.ofReal (g x)
          ≤ ∑' x, ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x :=
            tsum_le_tsum fun x => by
              rw [← hpt]
              exact mul_le_mul' le_rfl tsub_le_self
        _ = ∑' x : {x : Fin 6 → ℤ // x ∉ A},
            ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x := by
              symm
              refine tsum_subtype_eq_of_support_subset
                (f := fun x => ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x)
                (s := {x | x ∉ A}) ?_
              intro x hx
              by_contra hxA
              apply hx
              have : x ∈ A := by simpa using hxA
              simp [offMoment_of_mem L β this hm]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (volumeMoment_lt_top hβ m).ne)
      (hle.trans (Auxiliary49.attachMoment_le hL β A m))
  have hs : Summable g := by
    have := ENNReal.summable_toReal hfin
    simpa [ENNReal.toReal_ofReal (hgnn _)] using this
  simp_rw [hpt]
  rw [contactLossNum, ENNReal.ofReal_tsum_of_nonneg hgnn hs]

section Port
open Set

theorem flowG_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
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

end Port

theorem finLift_mono {F F' : Finset (Fin 6 → ℤ) → ℝ≥0∞} (h : ∀ A, F A ≤ F' A)
    (K : Set (Fin 6 → ℤ)) : finLift F K ≤ finLift F' K := by
  unfold finLift
  split_ifs
  · exact h _
  · exact le_rfl

theorem vm_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ)
    (hm : m = 1 ∨ m = 2) :
    (volumeMoment L β m).toReal = chiReal L β * zetaReal L β ^ (m - 1) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  rcases hm with rfl | rfl
  · rw [volumeMoment_one]
    simp [chiReal]
  · rw [volumeMoment_two]
    simp only [zetaReal, chiReal, Real.toNNReal_coe] at hχ ⊢
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    field_simp

theorem loss_fin {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (m : ℕ) (hm : m = 1 ∨ m = 2) (A C : Finset (Fin 6 → ℤ)) :
    (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)) /
      ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A.card) ≤
    ENNReal.ofReal (contactLoss L β m A C) := by
  have hm0 : m ≠ 0 := by rcases hm with rfl | rfl <;> norm_num
  rw [ell_eq hL hβ m hm0]
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hζ : 1 ≤ zetaReal L β := one_le_zetaReal (by simpa using hβ)
  have hvm := vm_eq hβ m hm
  by_cases hA : A.card = 0
  · have hA' : A = ∅ := Finset.card_eq_zero.mp hA
    subst hA'
    simp [contactLossNum, attachWeight]
  · have hc : (0 : ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero hA
    have hpos : 0 < flowG L β * (volumeMoment L β m).toReal * A.card := by
      rw [hvm]; have := pow_pos (zero_lt_one.trans_le hζ) (m - 1); positivity
    rw [← ENNReal.ofReal_div_of_pos hpos]
    refine le_of_eq (congrArg _ ?_)
    unfold contactLoss
    rw [hvm]
    congr 1
    ring

theorem loss_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (m : ℕ) (hm : m = 1 ∨ m = 2) (A C : Set (Fin 6 → ℤ)) :
    finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun C' : Finset (Fin 6 → ℤ) =>
      (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A' x) *
        (offMoment L β A' m x - offMoment L β (A' ∪ C') m x)) /
      ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A ≤
    finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A :=
  finLift_mono (fun A' => finLift_mono (fun C' => loss_fin hL hβ hG m hm A' C') C) A

theorem flowLambda_nonneg (L : ℕ) (β : ℝ) (hχ : 0 < chiReal L β) : 0 ≤ flowLambda L β := by
  unfold flowLambda continuumC4 flowV flowS xiSqReal zetaReal
  have h1 : 0 ≤ (volumeSecondMoment L β.toNNReal).toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ (spatialSecondMoment L β.toNNReal).toReal := ENNReal.toReal_nonneg
  have := Real.pi_pos
  positivity

theorem rootBracket_mono {L : ℕ} {β : ℝ≥0} {F F' : (Bond → Bool) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ ω A, F ω A ≤ F' ω A) : rootBracket L β F ≤ rootBracket L β F' := by
  unfold rootBracket
  exact lintegral_mono fun ω => ENNReal.div_le_div_right (h _ _) _

/-- The shape function with the value `0` on the empty set. -/
noncomputable def shape (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) (A : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  if A = ∅ then 0 else finLift f A

theorem shape_inv (f : Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hf : ∀ (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ),
      finLift f ((fun a : Fin 6 → ℤ => x + a) '' A) = finLift f A)
    (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)) :
    shape f ((· + x) '' A) = shape f A := by
  have himg : (· + x) '' A = (fun a : Fin 6 → ℤ => x + a) '' A := by
    ext y; simp [add_comm]
  unfold shape
  rw [himg]
  by_cases h : A = ∅
  · subst h; simp
  · have h' : (fun a : Fin 6 → ℤ => x + a) '' A ≠ ∅ := by
      rwa [Ne, Set.image_eq_empty]
    rw [ite_eq_right_iff.mpr (fun hh => absurd hh h),
      ite_eq_right_iff.mpr (fun hh => absurd hh h'), hf]

theorem shape_le (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) (c : ℝ≥0∞)
    (hf : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → f A ≤ c) (A : Set (Fin 6 → ℤ)) :
    shape f A ≤ c := by
  unfold shape
  split_ifs with h
  · exact bot_le
  · unfold finLift
    split_ifs with hfin
    · refine hf _ ?_
      rw [Set.Finite.toFinset_nonempty]
      exact Set.nonempty_iff_ne_empty.mpr h
    · exact bot_le

theorem volumeBiased_shape (L : ℕ) (β : ℝ≥0) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun A => shape f A ^ 2) = volumeBiased L β (fun A => finLift f A ^ 2) := by
  have h : ∀ K : Set (Fin 6 → ℤ), (K.encard : ℝ≥0∞) * shape f K ^ 2 =
      (K.encard : ℝ≥0∞) * finLift f K ^ 2 := by
    intro K
    by_cases hK : K = ∅
    · subst hK; simp
    · simp [shape, hK]
  unfold volumeBiased
  simp_rw [h]

end Auxiliary2977.MarkedMixedEndPairForcingBound

theorem marked_mixed_end_pair_forcing_bound_of_inputs
    (h_mixed_pair_return_estimate : ∀ (C₀ : ℝ) (_hC₀ : 0 < C₀) (m i j : ℕ) (_hm : m = 1 ∨ m = 2) (_hij : i + j ≤ 4) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let χ := chiReal L β
          let d := flowLambda L β
          let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                  mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
          let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
            finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
          let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
          ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
            (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
            (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
            volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
            pair (fun A B => Z A ^ i * Z B ^ j * f B * lossAC m A B) ≤
              ENNReal.ofReal (C * d ^ (1 + 1/200 : ℝ)))
    (C_f : ℝ) (hC_f : 0 ≤ C_f) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          ∀ f : Finset Site → ℝ≥0∞,
            (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
            (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
            volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal lam →
            ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) →
              E (fun A C => mark i j A C * finLift f C * loss m A C) ≤
                ENNReal.ofReal (C * lam ^ (1 + (1 / 200 : ℝ))) := by
  classical
  set S : Finset (ℕ × ℕ × ℕ) := (Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 3).filter
    (fun x => (x.1 = 1 ∨ x.1 = 2) ∧ x.2.1 + x.2.2 ≤ 2) with hS
  have hmix := fun (m i j : ℕ) (hm : m = 1 ∨ m = 2) (hij : i + j ≤ 2) =>
    h_mixed_pair_return_estimate (C_f + 1) (by linarith) m i j hm (by omega) Cb CopAbs δ M c₀ K K'
      hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  choose! τ hτpos hτ using hmix
  have hSmem : ∀ x ∈ S, (x.1 = 1 ∨ x.1 = 2) ∧ x.2.1 + x.2.2 ≤ 2 := fun x hx =>
    (Finset.mem_filter.mp hx).2
  have hτS : ∀ x ∈ S, 0 < τ x.1 x.2.1 x.2.2 := fun x hx =>
    hτpos x.1 x.2.1 x.2.2 (hSmem x hx).1 (hSmem x hx).2
  have hsum : 0 ≤ ∑ x ∈ S, 1 / τ x.1 x.2.1 x.2.2 :=
    Finset.sum_nonneg fun x hx => (one_div_pos.mpr (hτS x hx)).le
  refine ⟨1 / (1 + ∑ x ∈ S, 1 / τ x.1 x.2.1 x.2.2), by positivity, ?_⟩
  intro τe hτe hτe0 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  have hle : ∀ x ∈ S, τe ≤ τ x.1 x.2.1 x.2.2 := by
    intro x hx
    have h1 : 1 / τ x.1 x.2.1 x.2.2 ≤ ∑ y ∈ S, 1 / τ y.1 y.2.1 y.2.2 :=
      Finset.single_le_sum (f := fun y : ℕ × ℕ × ℕ => 1 / τ y.1 y.2.1 y.2.2)
        (fun y hy => (one_div_pos.mpr (hτS y hy)).le) hx
    have h2 : 1 / (1 + ∑ x ∈ S, 1 / τ x.1 x.2.1 x.2.2) ≤ τ x.1 x.2.1 x.2.2 := by
      rw [div_le_iff₀ (by positivity)]
      have h3 := hτS x hx
      have h4 : 1 ≤ τ x.1 x.2.1 x.2.2 * (1 / τ x.1 x.2.1 x.2.2) := by
        rw [mul_one_div_cancel h3.ne']
      nlinarith [mul_le_mul_of_nonneg_left h1 h3.le]
    exact hτe0.trans h2
  have hmix2 := fun (m i j : ℕ) (hm : m = 1 ∨ m = 2) (hij : i + j ≤ 2) =>
    hτ m i j hm hij τe hτe (hle (m, i, j) (by
      rw [hS]
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      rcases hm with rfl | rfl <;> omega))
      Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
      rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
      rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  choose! C hCpos L₀ hL₀ using hmix2
  refine ⟨1 + ∑ x ∈ Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 3, |C x.1 x.2.1 x.2.2|,
    ?_, 1 + ∑ x ∈ Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 3, L₀ x.1 x.2.1 x.2.2, ?_⟩
  · have := Finset.sum_nonneg (s := Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 3)
      (f := fun x : ℕ × ℕ × ℕ => |C x.1 x.2.1 x.2.2|) (fun x _ => abs_nonneg _)
    linarith
  intro L hL T hT β hβ h1 h2 Site G χ ζ lam E Z ell loss mark f hfinv hfb hfvb i j hij m hm
  have hmem : (m, i, j) ∈ Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 3 := by
    simp only [Finset.mem_product, Finset.mem_range]
    rcases hm with rfl | rfl <;> omega
  have hCle : C m i j ≤ 1 + ∑ x ∈ Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 3,
      |C x.1 x.2.1 x.2.2| := by
    have := Finset.single_le_sum (s := Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 3)
      (f := fun x : ℕ × ℕ × ℕ => |C x.1 x.2.1 x.2.2|) (fun x _ => abs_nonneg _) hmem
    have h3 := le_abs_self (C m i j)
    simp only at this
    linarith
  have hLle : L₀ m i j ≤ L := by
    have := Finset.single_le_sum (s := Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 3)
      (f := fun x : ℕ × ℕ × ℕ => L₀ x.1 x.2.1 x.2.2) (fun x _ => Nat.zero_le _) hmem
    simp only at this
    omega
  have hL1 : 1 ≤ L := by omega
  have hGpos : 0 < flowG L β := Auxiliary2977.MarkedMixedEndPairForcingBound.flowG_pos hL1 hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hlam : 0 ≤ flowLambda L β := Auxiliary2977.MarkedMixedEndPairForcingBound.flowLambda_nonneg L β hχ
  have hin := hL₀ m i j hm (by omega) L hLle T hT β hβ h1 h2
  have hmain := hin (Auxiliary2977.MarkedMixedEndPairForcingBound.shape f)
    (Auxiliary2977.MarkedMixedEndPairForcingBound.shape_inv f hfinv)
    (fun A => (Auxiliary2977.MarkedMixedEndPairForcingBound.shape_le f _ hfb A).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) hGpos.le)))
    (by rw [Auxiliary2977.MarkedMixedEndPairForcingBound.volumeBiased_shape]; exact hfvb)
  refine le_trans ?_ (hmain.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hCle (Real.rpow_nonneg hlam _))))
  refine ENNReal.div_le_div_right (Auxiliary2977.MarkedMixedEndPairForcingBound.rootBracket_mono
    fun ω A => ?_) _
  refine tsum_le_tsum fun D => ?_
  by_cases hD : (D : Set (Fin 6 → ℤ)) = ∅
  · simp [hD]
  · have hs : Auxiliary2977.MarkedMixedEndPairForcingBound.shape f (D : Set (Fin 6 → ℤ)) = finLift f D := by
      simp [Auxiliary2977.MarkedMixedEndPairForcingBound.shape, hD]
    beta_reduce
    rw [hs]
    gcongr
    · exact (Auxiliary2977.MarkedMixedEndPairForcingBound.loss_le hL1 hβ hGpos m hm A D)

end Z6
