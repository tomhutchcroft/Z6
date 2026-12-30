module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.IncomingTwoPointPositiveMixture
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.DeletedTwoPointPositiveVariationOfInputsAux

/-!
# Exact positive variation-of-constants decomposition

The clipped source bounds supply the inverse history `B` and `σ ≥ 0`. The deleted two-point
function solves `∂_y τ = σ`, so variation of constants gives the decomposition. The premise
`h_clipped_deleted_source_bounds` is used for `B` and for `σ ≥ 0` (from `0 ≤ b ≤ σ`). On the
window `H_y ≥ H/2`, hence `log E ≤ 4K/H ≤ log 2` once `H` is large, which holds for large `L`.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- Susceptibility coordinates are represented by their continuous inverse on the indicated history,
and a is zero on the source's zero set.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem deleted_two_point_positive_variation_of_inputs
    (h_clipped_deleted_source_bounds : ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
        (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let x := chiReal L β
          let v₀ := flowLambda L β ^ W
          let x₀ := v₀ * x
          ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
            (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
              entryS0 L / 2 ≤ flowTime L (B y)) ∧
            let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
              (twoPointOff L (B y) U u v).toReal
            let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
            let H := fun y => Real.log (1 / flowLambda L (B y))
            let a := fun U u v y => if τ U u v y = 0 then 0
              else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
            let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
            let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
            ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
            let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
            (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
              (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
                ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
            (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
              0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
              b U u v y ≤ major u v y + err U u y v ∧
              σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v))
    (W : ℝ) (hW : 0 < W) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let x := chiReal L β
      let v₀ := flowLambda L β ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
          entryS0 L / 2 ≤ flowTime L (B y)) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        (∀ (U : Finset (Fin 6 → ℤ)) u v,
          IntervalIntegrable (fun y => a U u v y / y) volume x₀ x ∧
          IntervalIntegrable (fun y => E U u v y * b U u v y) volume x₀ x ∧
          τ U u v x = E U u v x₀ * τ U u v x₀ + ∫ y in x₀..x, E U u v y * b U u v y) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x → 1 ≤ E U u v y ∧ E U u v y ≤ 2) := by
  obtain ⟨s, hs, hclip⟩ := h_clipped_deleted_source_bounds W hW 1 one_pos Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨_, _, _, _, Cw, _, _, _, N, hwin⟩ :=
    stopped_scale_window W 1 hW.le one_pos δ M c₀ K K' hc₀ hc₀1
  obtain ⟨N₀, hsmall⟩ := Auxiliary350.small Cw hc₀
  obtain ⟨N₃, hN₃⟩ := Auxiliary269.exists_entryJ_small hc₀ (Real.exp_pos (-(4 * W / Real.log 2)))
  refine ⟨s, hs, ?_⟩
  intro τe he het kl po co mo to' re ae rr rt rc ci cw cop cp cm cf c1 c2 c3 c4 c5 c6 c7 c8
  obtain ⟨A, -, N₂, hsrc⟩ := hclip τe he het kl po co mo to' re ae rr rt rc ci cw cop cp cm cf
    c1 c2 c3 c4 c5 c6 c7 c8
  refine ⟨N + N₀ + N₂ + N₃ + 1, ?_⟩
  intro L hL T hst β hβ hentry hT x v x₀
  have hL1 : 1 ≤ L := by omega
  obtain ⟨B, hxB, hcB, hiB, hsrc'⟩ := hsrc L (by omega) T hst β hβ hentry hT
  obtain ⟨e, -, he2⟩ := hsrc'
  obtain ⟨-, -, hm, hw, -⟩ := (hwin L (by omega) T hst.1).2.1 β hβ hentry hT
  obtain ⟨hhalf, hdj⟩ := Auxiliary269.lambda_le_of_stopped hL1 hst.1 hβ hentry hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  let d := flowLambda L β
  have hx : 0 < x := chiReal_pos hβ'
  have hd : 0 < d := flowLambda_pos hL1 (by linarith only [hhalf]) hβ'
  obtain ⟨hd4, hdc, heps⟩ := hsmall L (by omega) hL1 d hd hdj
  have hdη : d ≤ Real.exp (-(4 * W / Real.log 2)) := hdj.trans (hN₃ L (by omega) hL1)
  have hd1 : d ≤ 1 := by linarith only [hd4]
  have hv : 0 < v := Real.rpow_pos_of_pos hd W
  have hv1 : v ≤ 1 := Real.rpow_le_one hd.le hd1 hW.le
  have hx₀ : 0 < x₀ := mul_pos hv hx
  have hxx : x₀ ≤ x := mul_le_of_le_one_left hx.le hv1
  have hsub (y) (hy : y ∈ Set.Icc x₀ x) : (B y : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hiB y hy).1).trans_lt hβ
  have hpos (y) (hy : y ∈ Set.Icc x₀ x) : 0 < B y := by
    by_contra! hn
    have h0 : B y = 0 := nonpos_iff_eq_zero.mp hn
    have hys := (hiB y hy).2.2
    rw [h0, NNReal.coe_zero, Auxiliary745.flowTime_zero] at hys
    linarith only [hys, Auxiliary269.one_le_entryS0 hL1]
  let Ht := Real.log (1 / d)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hHt : 4 * W / Real.log 2 ≤ Ht := by
    have h := Real.log_le_log hd hdη
    rw [Real.log_exp] at h
    show 4 * W / Real.log 2 ≤ Real.log (1 / d)
    rw [one_div, Real.log_inv]
    linarith
  have hHt0 : 0 < Ht := lt_of_lt_of_le (by positivity) hHt
  have hHy (y) (hy : y ∈ Set.Icc x₀ x) : Ht ≤ 2 * Real.log (1 / flowLambda L (B y)) := by
    obtain ⟨hyβ, hyχ, hys⟩ := hiB y hy
    exact (Auxiliary350.window hst.1 hc₀ (β := β) hx rfl hd hd4 hdc hdj heps hW
      (fun γ hγ h => (hm γ hγ h).2.2.2)
      (fun γ hγ h => ⟨(hw γ hγ h).1, (hw γ hγ h).2.2.1⟩)
      (hsub y hy) hyβ hys (hy.1.trans_eq hyχ.symm)).2.2.2.2
  have hk (y) (hy : y ∈ Set.Icc x₀ x) :
      (Real.log (1 / flowLambda L (B y)) ^ 2)⁻¹ ≤ 4 / Ht ^ 2 := by
    have h1 := hHy y hy
    have h2 : 0 < Ht / 2 := by positivity
    calc _ ≤ ((Ht / 2) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ h2.le (by linarith) 2)
      _ = 4 / Ht ^ 2 := by rw [div_pow, inv_div]; norm_num
  have hlog : Real.log (x / x₀) = W * Ht := by
    have h : x / x₀ = (d ^ W)⁻¹ := by
      show x / (d ^ W * x) = (d ^ W)⁻¹
      field_simp
    rw [h, Real.log_inv, Real.log_rpow hd]
    show -(W * Real.log d) = W * Real.log (1 / d)
    rw [one_div, Real.log_inv]
    ring
  have hkl : 4 / Ht ^ 2 * Real.log (x / x₀) ≤ Real.log 2 := by
    rw [hlog]
    have h : 4 / Ht ^ 2 * (W * Ht) = 4 * W / Ht := by field_simp
    rw [h, div_le_iff₀ hHt0]
    have := (div_le_iff₀ hl2).mp hHt
    linarith
  refine ⟨B, hxB, hcB, hiB, ?_⟩
  intro τ σ H a b E
  have key (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) := Auxiliary2095.duhamel hx₀ hxx
    (g := fun y => (twoPointOff L (B y) U u v).toReal)
    (s := fun y => sigmaOff L (B y) U u v)
    (h := fun y => Real.log (1 / flowLambda L (B y)))
    (Auxiliary2095.comp_continuousOn hL1 hcB hpos hsub U u v)
    (fun y hy => Auxiliary2095.comp_hasDerivAt hL1 (Icc_mem_nhds hy.1 hy.2) hcB
      (fun z hz => (hiB z hz).2.1) (hpos y (Set.Ioo_subset_Icc_self hy))
      (hsub y (Set.Ioo_subset_Icc_self hy)) U u v)
    (fun y hy => (he2 U u v y hy).1.trans (he2 U u v y hy).2.1)
    (fun y _ => ENNReal.toReal_nonneg)
    (Auxiliary2095.H_aemeasurable hcB) hk
  refine ⟨fun U u v => ⟨(key U u v).1, (key U u v).2.1, (key U u v).2.2.1⟩, ?_⟩
  intro U u v y hy
  obtain ⟨h1, h2⟩ := (key U u v).2.2.2 y hy
  refine ⟨h1, h2.trans ?_⟩
  calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hkl
    _ = 2 := Real.exp_log two_pos

end Z6
