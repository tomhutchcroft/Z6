module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.SquareDiagram
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
import Z6.Proofs.TripleContactPairMoments

/-!
# Large odd rank boundary for the four path deficits

Use positive closure for each numerator. The shape estimate controls the three unmarked terms, and
the scalar cycle law controls the doubled mark. The path positivity result supplies the lower
bounds and positivity of the units.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2490

/-- At all three ranks used in the leading terms, each denominator factor is at least N/2. -/
private theorem cycle_bound {N r : ℕ} (hN : 2701 ≤ N) (hr : N ≤ r + 2) :
    cycleConst r ≤ 48 * (N : ℝ) ^ (-(3 : ℤ)) := by
  have hn : (2701 : ℝ) ≤ N := by exact_mod_cast hN
  have hnr : (N : ℝ) ≤ r + 2 := by exact_mod_cast hr
  have hp : (0 : ℝ) < N / 2 := by linarith
  have h₁ : (N : ℝ) / 2 ≤ r - 1 := by linarith
  have h₂ : (N : ℝ) / 2 ≤ r := by linarith
  have h₃ : (N : ℝ) / 2 ≤ r + 1 := by linarith
  calc
    cycleConst r ≤ 6 / ((N : ℝ) / 2) ^ 3 := by
      apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hp _)
      rw [pow_succ, sq]
      exact mul_le_mul (mul_le_mul h₁ h₂ hp.le (hp.le.trans h₁)) h₃ hp.le
        (mul_nonneg (hp.le.trans h₁) (hp.le.trans h₂))
    _ = 48 * (N : ℝ) ^ (-(3 : ℤ)) := by
      rw [zpow_neg, zpow_ofNat]
      ring

private theorem shape_leading {N : ℕ} (hN : 2701 ≤ N) {B : ℝ} (hB : 0 < B)
    {E : ℝ≥0∞} (hE : E ≤ ENNReal.ofReal B) :
    2 * E.toReal * cycleConst (N + 1 - 3) ≤
      max (2 * B * 48) 144 * (N : ℝ) ^ (-(3 : ℤ)) := by
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
  rw [ENNReal.toReal_ofReal hB.le] at he
  calc
    _ ≤ 2 * E.toReal * (48 * (N : ℝ) ^ (-(3 : ℤ))) :=
      mul_le_mul_of_nonneg_left (cycle_bound hN (by omega)) (by positivity)
    _ ≤ 2 * B * 48 * (N : ℝ) ^ (-(3 : ℤ)) := by
      rw [← mul_assoc]
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private theorem doubled_leading {N : ℕ} (hN : 2701 ≤ N) (B : ℝ) :
    threeMarkConstDoubled (N + 1) ≤
      max (2 * B * 48) 144 * (N : ℝ) ^ (-(3 : ℤ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  unfold threeMarkConstDoubled
  linarith only [cycle_bound (r := N + 1) hN (by omega),
    cycle_bound (r := N + 1 + 1) hN (by omega)]

private theorem cancel_unit {x y U z D : ℝ} (hu : 0 < U) (hz : 0 < z)
    (hx : x ≤ z * y) (hy : y / U ≤ D) : x / (U * z) ≤ D := by
  rw [div_le_iff₀ (mul_pos hu hz)]
  rw [div_le_iff₀ hu] at hy
  exact hx.trans ((mul_le_mul_of_nonneg_left hy hz.le).trans_eq (by ring))

/-- Use the three-mark estimate with two copies of position zero and the shifted path mark. -/
private theorem marked_bound {N L : ℕ} [NeZero N] {β : ℝ≥0} {err : ℝ}
    (hu : 0 < cycleUnitU L β (N + 1)) (hz : 0 < zetaReal L β)
    (hlaw : ∀ (j : Fin (N + 1)), j ≠ 0 → ∀ m : Fin 3 → Fin (N + 1),
      2 ≤ (Finset.univ.image m).card →
      |normalizedCycleSum L (β : ℝ).toNNReal (N + 1) (markVector [0, j]) - cycleConst (N + 1)| +
      |normalizedCycleSum L (β : ℝ).toNNReal (N + 1) (markVector (List.ofFn m)) -
        (if Function.Injective m then threeMarkConstDistinct (N + 1)
          else threeMarkConstDoubled (N + 1))| ≤ err)
    (i : Fin N)
    (hi : markedPathDeficit L β N i ≤
      (cycleSum L β (N + 1) (markVector [0, 0, i.succ])).toReal) :
    normalizedMarkedPathDeficit L β N i ≤ threeMarkConstDoubled (N + 1) + err := by
  let m : Fin 3 → Fin (N + 1) := ![0, 0, i.succ]
  have hm : 2 ≤ (Finset.univ.image m).card := by
    refine Finset.one_lt_card.mpr ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩,
      i.succ, Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩, (Fin.succ_ne_zero i).symm⟩
  have hdup : ¬ Function.Injective m :=
    fun h => zero_ne_one (h (show m 0 = m 1 from rfl))
  have hlist : List.ofFn m = [0, 0, i.succ] := by
    simp [List.ofFn_succ, m]
  have h := (le_add_of_nonneg_left (abs_nonneg _)).trans (hlaw i.succ (Fin.succ_ne_zero i) m hm)
  rw [ite_eq_right hdup, hlist, Real.toNNReal_coe] at h
  rw [add_comm]
  refine le_trans ?_ (sub_le_iff_le_add.mp (abs_le.mp h).2)
  unfold normalizedCycleSum normalizedMarkedPathDeficit
  rw [sum_markVector]
  norm_num
  exact div_le_div_of_nonneg_right hi (mul_pos hu hz).le

end Auxiliary2490

open Auxiliary2490

set_option linter.unusedVariables false in
/-- Conditional on positive closure, the shape bound, the scalar cycle laws and path-family
positivity, in that order. -/
theorem large_odd_rank_path_boundary_bound_of_inputs_v2
    (h_path_deficits_le_closing_cycle :
      ∀ (L : ℕ) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (_ : NeZero n),
      let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
      let S := closingCycleFunctional L β (n + 1)
      let S₂ := S (fun A => ENNReal.ofReal (Z A ^ 2))
      let S₃ := S (fun A => ENNReal.ofReal (Z A ^ 3))
      let Sξ := S (fun A => ENNReal.ofReal (Z A ^ 2 * shapeSpread L β A))
      S₂ < ⊤ ∧ S₃ < ⊤ ∧ Sξ < ⊤ ∧
      ContDiffAt ℝ 2 (phasedPathDeficit L β n) 0 ∧
      pathDeficit L β n ≤ S₂.toReal ∧
      secondMomentPathDeficit L β n ≤ zetaReal L β * S₃.toReal ∧
      -(Laplacian.laplacian (phasedPathDeficit L β n) 0).re ≤ xiSqReal L β * Sξ.toReal ∧
      ∀ i : Fin n,
        let C := cycleSum L β (n + 1) (markVector [0, 0, i.succ])
        C < ⊤ ∧ markedPathDeficit L β n i ≤ C.toReal)
    (h_closing_cycle_with_shape_weight_bound :
      ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ d : ℕ → ℝ, (∀ (R' : ℕ), 2700 ≤ R' → Even R' → 0 < d R') ∧
      ∀ M : ℝ, ∃ Cmom > (0 : ℝ), ∀ (R : ℕ) [NeZero R], 2700 ≤ R → Even R →
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
          ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
              (fun A => Z A ^ 2 * shapeSpread L β A)} : Set ((Finset (Fin 6 → ℤ)) → ℝ)),
            let E := volumeBiased L β (finLift fun A => ENNReal.ofReal (Φ A))
            let S := closingCycleFunctional L β R (fun A => ENNReal.ofReal (Φ A))
            E ≤ ENNReal.ofReal Cmom ∧ S < ⊤ ∧
            S.toReal / cycleUnitU L β R ≤
              2 * E.toReal * cycleConst (R - 3) + C * flowLambda L β ^ d R)
    (h_fixed_rank_scalar_cycle_laws :
      ∀ (r : ℕ) (_ : NeZero r) (hr : 2 ≤ r) (R : ℕ)
        (hR : max r 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ)
      (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
      ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
      ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
          F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
            normalizedCycleSum L b.toNNReal r (markVector [0, i])
          let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
            normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
          let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
            if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
          (∀ (i : Fin r), i ≠ 0 → ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
            |c₂ β r i - cycleConst r| + |c₃ β r m - target r m| ≤ C * lam ^ (c ce)) ∧
          (2700 ≤ r → Even r →
            |c₂ β r 0 - (cycleConst (r - 1) + 2 * cycleConst r)| ≤ C * lam ^ (c ce)))
    (h_path_deficit_families_nonneg_and_reflection :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (n : ℕ) (_ : NeZero n),
      let mass (d : Fin 6 → ℤ) := rootBracket L β fun ω K =>
        ∑' A : {A : Fin n → Finset (Fin 6 → ℤ) //
            (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples n ω K},
          pathWeight L A.val *
            ∑' u : Fin 6 → ℤ, ∑' v : Fin 6 → ℤ, ∑' z : Fin 6 → ℤ,
              ENNReal.ofReal (attachWeight L (A.val 0) u * attachWeight L (A.val (Fin.rev 0)) v *
                vertexDeficit L β (pathUnion A.val) u z v (z + d))
      (∑' d, mass d * ENNReal.ofReal (1 + ‖latticeEuclid d‖ ^ 2)) < ⊤ ∧
      (∀ d e, mass (Function.update d e (-d e)) = mass d) ∧
      (∀ k, phasedPathDeficit L β n k = ∑' d, (mass d).toReal * F16.latticePhase k d) ∧
      ContDiff ℝ 2 (phasedPathDeficit L β n) ∧
      0 ≤ pathDeficit L β n ∧ 0 ≤ secondMomentPathDeficit L β n ∧
      (∀ i, 0 ≤ markedPathDeficit L β n i) ∧
      (0 < β → 0 < cycleUnitU L β (n + 1) ∧ 0 < zetaReal L β ∧ 0 < xiSqReal L β ∧
        0 ≤ normalizedPathDeficit L β n ∧ 0 ≤ normalizedSecondMomentPathDeficit L β n ∧
        0 ≤ spatialPathDeficitCoeff L β n ∧ ∀ i, 0 ≤ normalizedMarkedPathDeficit L β n i))
    (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ d : ℕ → ℝ → ℝ, (∀ (N' : ℕ) (ce : ℝ), 2701 ≤ N' → Odd N' → 0 < ce → 0 < d N' ce) ∧
    ∀ M : ℝ, ∃ CM > (0 : ℝ), ∀ (N : ℕ) [NeZero N], 2701 ≤ N → Odd N →
    ∀ R : ℕ, N + 1 ≤ R → 2700 ≤ R → Even R →
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let D := CM * (N : ℝ) ^ (-(3 : ℤ)) + C * flowLambda L β ^ d N ce
        normalizedPathDeficit L β N ∈ Set.Icc 0 D ∧
        normalizedSecondMomentPathDeficit L β N ∈ Set.Icc 0 D ∧
        spatialPathDeficitCoeff L β N ∈ Set.Icc 0 D ∧
        ∀ i : Fin N, normalizedMarkedPathDeficit L β N i ∈ Set.Icc 0 D := by
  obtain ⟨d, hd, hshape⟩ := h_closing_cycle_with_shape_weight_bound Cb CopAbs δ c₀ K K'
    hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  -- Choose the scalar law with both rank parameters equal to N+1, before M and R.
  have laws := fun (N : ℕ) (hN : 2701 ≤ N) (ho : Odd N) =>
    h_fixed_rank_scalar_cycle_laws (N + 1) inferInstance (by omega) (N + 1)
      (by omega) ho.add_one Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  choose! c hc hscalar using laws
  refine ⟨fun N ce => min (d (N + 1)) (c N ce), ?_, ?_⟩
  · intro N ce hN ho hce
    exact lt_min (hd _ (by omega) ho.add_one) (hc N hN ho ce hce)
  intro M
  obtain ⟨B, hB, hshapeM⟩ := hshape M
  refine ⟨max (2 * B * 48) 144, by positivity, ?_⟩
  intro N instN hN ho R hNR _ _
  obtain ⟨τ₁, hτ₁, hs⟩ := hshapeM (N + 1) (by omega) ho.add_one
  obtain ⟨τ₂, hτ₂, ha⟩ := hscalar N hN ho M
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro τ hτ ht Klook p j m t Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform
    Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv hpo ce Ce hce hCe
  obtain ⟨Cs, hCs, Ls, hs'⟩ := hs τ hτ (le_min_iff.mp ht).1 Klook p j m t
    Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform
    Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv hpo
  obtain ⟨Ca, hCa, La, ha'⟩ := ha τ hτ (le_min_iff.mp ht).2 Klook p j m t
    Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform
    Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv hpo ce Ce hce hCe
  refine ⟨max Cs Ca, by positivity, max (max 1 ⌈c₀⁻¹⌉₊) (max Ls La), ?_⟩
  intro L hL T H hearly β hβ htime hT
  obtain ⟨⟨hL₁, hLc⟩, hLs, hLa⟩ := (and_congr max_le_iff max_le_iff).mp (max_le_iff.mp hL)
  obtain ⟨hl, hl₁⟩ := Auxiliary242.lambda_le_one hL₁ hLc H.1 hβ htime hT
  have hb : 0 < β := by
    have hb' := (Auxiliary269.lambda_le_of_stopped hL₁ H.1 hβ htime hT).1
    exact NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num) hb')
  have hsh := hs' L hLs T H β hβ htime hT
  have hcyc := ha' L hLa T H (fun b hbc hs₀ hs₁ => by
    have he := hearly b hbc hs₀ hs₁
    exact ⟨he.1, fun r _ hr hrN => he.2 r hr (hrN.trans hNR)⟩) β hβ htime hT
  obtain ⟨_, _, _, _, _, _, _, hpos⟩ :=
    h_path_deficit_families_nonneg_and_reflection L hL₁ β hβ N instN
  obtain ⟨hu, hz, hx, hp₀, hk₀, hξ₀, ha₀⟩ := hpos hb
  obtain ⟨_, _, _, _, hp, hk, hξ, hmark⟩ := h_path_deficits_le_closing_cycle L β hβ N instN
  have herrS : Cs * flowLambda L β ^ d (N + 1) ≤
      max Cs Ca * flowLambda L β ^ min (d (N + 1)) (c N ce) :=
    mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_ge hl hl₁ (min_le_left _ _))
      (Real.rpow_nonneg hl.le _) (hCs.le.trans (le_max_left _ _))
  have herrA : Ca * flowLambda L β ^ c N ce ≤
      max Cs Ca * flowLambda L β ^ min (d (N + 1)) (c N ce) :=
    mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_ge hl hl₁ (min_le_right _ _))
      (Real.rpow_nonneg hl.le _) (hCa.le.trans (le_max_right _ _))
  refine ⟨⟨hp₀, ?_⟩, ⟨hk₀, ?_⟩, ⟨hξ₀, ?_⟩, fun i => ⟨ha₀ i, ?_⟩⟩
  · have hs₂ := hsh (fun A => normalizedVolume L β A ^ 2) (Or.inl rfl)
    exact (div_le_div_of_nonneg_right hp hu.le).trans
      (hs₂.2.2.trans (add_le_add (shape_leading hN hB hs₂.1) herrS))
  · have hs₃ := hsh (fun A => normalizedVolume L β A ^ 3) (Or.inr (Or.inl rfl))
    exact cancel_unit hu hz hk
      (hs₃.2.2.trans (add_le_add (shape_leading hN hB hs₃.1) herrS))
  · have hsξ := hsh (fun A => normalizedVolume L β A ^ 2 * shapeSpread L β A)
      (Or.inr (Or.inr rfl))
    exact cancel_unit hu hx hξ
      (hsξ.2.2.trans (add_le_add (shape_leading hN hB hsξ.1) herrS))
  · exact (marked_bound hu hz hcyc.1 i (hmark i).2).trans
      (add_le_add (doubled_leading hN B) herrA)

end Z6
