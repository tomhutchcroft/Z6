module

public import Mathlib
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
import all Z6.Common.FlowRatesContinuous
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import Z6.Proofs.CycleProfilesOnInitialHistoryAux

/-! # Pendant removal in the marked transform hierarchy -/

public section

open MeasureTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Nat ComplexConjugate

namespace Z6

private theorem pendantProfile_pos (L : ℕ) (b : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    0 < F22.psiAtFrequency L b θ := by
  rw [F22.psiAtFrequency, Auxiliary138.point_profile]
  positivity

private theorem pendantScale_deriv {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb : b ∈ Auxiliary929.subcriticalWindow L) (hG : 0 < flowG L b) :
    HasDerivWithinAt (fun x : ℝ => corrLength L x.toNNReal ^ 2)
      ((flowG L b * chiReal L b) * (1 + uRate L b) * corrLength L b.toNNReal ^ 2)
      (Set.Ici 0) b := by
  let w := flowG L b * chiReal L b
  have hχ := chiReal_pos hb.2
  have hS := flowS_pos hL hb.1 hb.2
  have hw : w ≠ 0 := (mul_pos hG hχ).ne'
  have hu := uniqueDiffOn_Ici (0 : ℝ) b hb.1.le
  have dχ := (Auxiliary929.analytic_chi L b hb).differentiableAt.differentiableWithinAt
    (s := Set.Ici 0) |>.hasDerivWithinAt
  have dS := (Auxiliary929.analytic_flowS L b hb).differentiableAt.differentiableWithinAt
    (s := Set.Ici 0) |>.hasDerivWithinAt
  have eχ : derivWithin (chiReal L) (Set.Ici 0) b = w * chiReal L b := by
    dsimp only [w, flowG]
    field_simp [hχ.ne']
  have eS : derivWithin (flowS L) (Set.Ici 0) b = w * uRate L b * flowS L b := by
    have he : uRate L b = derivWithin (flowS L) (Set.Ici 0) b / flowS L b / w := by
      rw [uRate, timeDeriv_eq _ hb.1.le hb.2, (dS.log hS.ne').derivWithin hu]
    rw [he]
    field_simp [hw, hS.ne']
  -- Use the square of the length so the profile can be differentiated without a square root.
  have hsq (x : ℝ) (hx : x ∈ Auxiliary929.subcriticalWindow L) :
      corrLength L x.toNNReal ^ 2 = flowS L x * chiReal L x := by
    rw [corrLength_sq, Real.coe_toNNReal x hx.1.le, flowS,
      div_mul_cancel₀ _ (chiReal_pos hx.2).ne']
  have heq : (fun x : ℝ => corrLength L x.toNNReal ^ 2) =ᶠ[𝓝[Set.Ici 0] b]
      (fun x => flowS L x * chiReal L x) := by
    filter_upwards [nhdsWithin_le_nhds ((Auxiliary929.isOpen_set L).mem_nhds hb)] with x hx
    exact hsq x hx
  rw [hsq b hb]
  have hd := dS.fun_mul dχ
  rw [eS, eχ] at hd
  have hcoeff : w * uRate L b * flowS L b * chiReal L b +
      flowS L b * (w * chiReal L b) =
      w * (1 + uRate L b) * (flowS L b * chiReal L b) := by ring
  rw [hcoeff] at hd
  exact hd.congr_of_eventuallyEq heq (hsq b hb)

private theorem pendantProfile_log_deriv {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb : b ∈ Auxiliary929.subcriticalWindow L) (hG : 0 < flowG L b)
    (θ : UnitAddTorus (Fin 6)) :
    HasDerivWithinAt (fun x : ℝ => Real.log (F22.psiAtFrequency L x.toNNReal θ))
      ((flowG L b * chiReal L b) * (-(1 + uRate L b) *
        (1 - F22.psiAtFrequency L b.toNNReal θ))) (Set.Ici 0) b := by
  let w := flowG L b * chiReal L b
  let q := fun x : ℝ => torusFreqNorm θ ^ 2 / 12 * corrLength L x.toNNReal ^ 2
  have hψ (x : ℝ) : F22.psiAtFrequency L x.toNNReal θ = (1 + q x)⁻¹ := by
    rw [F22.psiAtFrequency, Auxiliary138.point_profile, mul_pow]
    congr 1
    dsimp [q]
    ring
  have hq : 0 ≤ q b := by dsimp [q]; positivity
  have hden : 0 < 1 + q b := by linarith
  have dq : HasDerivWithinAt q (w * (1 + uRate L b) * q b) (Set.Ici 0) b := by
    convert (pendantScale_deriv hL hb hG).const_mul (torusFreqNorm θ ^ 2 / 12) using 1
    change w * (1 + uRate L b) * q b =
      torusFreqNorm θ ^ 2 / 12 * (w * (1 + uRate L b) * corrLength L b.toNNReal ^ 2)
    dsimp [q]
    ring
  have dinv := (dq.const_add 1).fun_inv hden.ne'
  have hlog := dinv.log (inv_ne_zero hden.ne')
  simp only [hψ]
  convert hlog using 1
  change w * (-(1 + uRate L b) * (1 - (1 + q b)⁻¹)) =
    (-(w * (1 + uRate L b) * q b) / (1 + q b) ^ 2) / (1 + q b)⁻¹
  field_simp [hden.ne']
  ring

private theorem pendantProduct_deriv {ι : Type*} [Fintype ι] {ψ : ℝ → ι → ℝ}
    {b : ℝ} {s : Set ℝ} {r : ι → ℝ}
    (hψ : ∀ x i, 0 < ψ x i)
    (hd : ∀ i, HasDerivWithinAt (fun x => Real.log (ψ x i)) (r i) s b) :
    HasDerivWithinAt (fun x => ∏ i, ψ x i) ((∏ i, ψ b i) * ∑ i, r i) s b := by
  have hexp (x : ℝ) : Real.exp (∑ i, Real.log (ψ x i)) = ∏ i, ψ x i := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => Real.exp_log (hψ x i)
  have hs : HasDerivWithinAt (fun x => ∑ i, Real.log (ψ x i)) (∑ i, r i) s b :=
    HasDerivWithinAt.fun_sum (u := univ) fun i _ => hd i
  have he := hs.exp
  rw [hexp b] at he
  exact he.congr (fun x _ => (hexp x).symm) (hexp b).symm

/-- The pendant factors use the scaled radial profile. The frequencies are fixed for derivatives. The
uniform residual is inside the division by P. -/
theorem pendant_removed_marked_transform_equation_of_inputs
    (h_marked_transform_factorized_equation :
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, 1 ≤ n → ∀ R ≥ (0 : ℝ),
        ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          t₀ ≤ flowTime L β →
          ∀ (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0),
            (∀ i, torusFreqNorm (h i) * corrLength L β ≤ R) →
            let F := fun b : ℝ => markedTransform L b.toNNReal h hh
            let parts := (univ : Finset (Fin (n + 2))).powerset.filter
              (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)
            let sub := fun (I : Finset (Fin (n + 2))) (hI : 1 ≤ I.card) =>
              let g : Fin (I.card - 1 + 1) → UnitAddTorus (Fin 6) :=
                fun i => h ((I.equivFinOfCardEq (Nat.sub_add_cancel hI).symm).symm i)
              markedTransform L β (Fin.cons (-∑ i, g i) g) (by rw [Fin.sum_univ_succ]; simp)
            let forcing := ∑ I : parts,
              have hp := (mem_filter.mp I.property).2
              sub I.1 (le_trans (by decide : 1 ≤ 2) hp.2.1) *
                sub (I.1)ᶜ (le_trans (by decide : 1 ≤ 2) hp.2.2)
            let parallel := (∑ i, F22.psiAtFrequency L β (h i) : ℝ)
            0 < flowG L β ∧ DifferentiableWithinAt ℝ F (Set.Ici 0) (β : ℝ) ∧
            ‖(flowG L β * chiReal L β)⁻¹ • derivWithin F (Set.Ici 0) (β : ℝ) +
              (1 + (n : ℂ) * (2 + (vRate L β : ℂ))) * F β - (parallel • F β + forcing)‖ < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, 1 ≤ n → ∀ R ≥ (0 : ℝ),
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β →
        ∀ (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0),
          (∀ i, torusFreqNorm (h i) * corrLength L β ≤ R) →
          let ψ := fun (b : ℝ) i => F22.psiAtFrequency L b.toNNReal (h i)
          let P := fun b => ∏ i, ψ b i
          let Y := fun b : ℝ => markedTransform L b.toNNReal h hh / (P b : ℂ)
          let parts := (univ : Finset (Fin (n + 2))).powerset.filter
            (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)
          let sub := fun (I : Finset (Fin (n + 2))) (hI : 1 ≤ I.card) =>
            let g : Fin (I.card - 1 + 1) → UnitAddTorus (Fin 6) :=
              fun i => h ((I.equivFinOfCardEq (Nat.sub_add_cancel hI).symm).symm i)
            markedTransform L β (Fin.cons (-∑ i, g i) g) (by rw [Fin.sum_univ_succ]; simp)
          let forcing := ∑ I : parts,
            have hp := (mem_filter.mp I.property).2
            sub I.1 (le_trans (by decide : 1 ≤ 2) hp.2.1) *
              sub (I.1)ᶜ (le_trans (by decide : 1 ≤ 2) hp.2.2)
          let damping := (n : ℝ) - 1 + (n : ℝ) * vRate L β -
            uRate L β * ∑ i, (1 - ψ β i)
          0 < flowG L β ∧ 0 < P β ∧
          (∀ i, DifferentiableWithinAt ℝ (fun b => Real.log (ψ b i)) (Set.Ici 0) (β : ℝ) ∧
            timeDeriv L (fun b => Real.log (ψ b i)) β =
              -(1 + uRate L β) * (1 - ψ β i)) ∧
          DifferentiableWithinAt ℝ Y (Set.Ici 0) (β : ℝ) ∧
          ‖P β • ((flowG L β * chiReal L β)⁻¹ • derivWithin Y (Set.Ici 0) (β : ℝ) +
            damping • Y β) - forcing‖ < ε := by
  obtain ⟨L₀, hfactor⟩ := h_marked_transform_factorized_equation
  refine ⟨max L₀ 1, ?_⟩
  intro L hL n hn R hR ε hε
  obtain ⟨t₀, ht₀⟩ := hfactor L ((le_max_left _ _).trans hL) n hn R hR ε hε
  refine ⟨max t₀ 1, ?_⟩
  intro β hβ ht h hh hfreq ψ P Y parts sub forcing damping
  let b : ℝ := β
  have hbpos : 0 < b := Auxiliary755.pos_of_flowTime_pos β.coe_nonneg
    (zero_lt_one.trans_le ((le_max_right _ _).trans ht))
  have hbsub : b ∈ Auxiliary929.subcriticalWindow L :=
    ⟨hbpos, by simpa only [b, ENNReal.ofReal_coe_nnreal] using hβ⟩
  let F := fun x : ℝ => markedTransform L x.toNNReal h hh
  let w := flowG L b * chiReal L b
  let parallel := ∑ i, ψ b i
  let gap := ∑ i, (1 - ψ b i)
  let rate := -(1 + uRate L b) * gap
  have hparallel : parallel = ∑ i, F22.psiAtFrequency L β (h i) := by
    simp only [parallel, ψ, b, Real.toNNReal_coe]
  have hfactorPoint := ht₀ β hβ ((le_max_left _ _).trans ht) h hh hfreq
  change 0 < flowG L b ∧ DifferentiableWithinAt ℝ F (Set.Ici 0) b ∧
    ‖w⁻¹ • derivWithin F (Set.Ici 0) b +
      (1 + (n : ℂ) * (2 + (vRate L β : ℂ))) * F b -
        ((∑ i, F22.psiAtFrequency L β (h i)) • F b + forcing)‖ < ε at hfactorPoint
  rw [← hparallel] at hfactorPoint
  obtain ⟨hG, hF, hres⟩ := hfactorPoint
  have hw : 0 < w := mul_pos hG (chiReal_pos hbsub.2)
  have hU := uniqueDiffOn_Ici (0 : ℝ) b hbpos.le
  have hψ (x : ℝ) (i : Fin (n + 2)) : 0 < ψ x i :=
    pendantProfile_pos L x.toNNReal (h i)
  have hP (x : ℝ) : 0 < P x := Finset.prod_pos (fun i _ => hψ x i)
  have hdψ (i : Fin (n + 2)) : HasDerivWithinAt (fun x => Real.log (ψ x i))
      (w * (-(1 + uRate L b) * (1 - ψ b i))) (Set.Ici 0) b :=
    pendantProfile_log_deriv ((le_max_right _ _).trans hL) hbsub hG (h i)
  have hdP : HasDerivWithinAt P (P b * (w * rate)) (Set.Ici 0) b := by
    have he : (∑ i, w * (-(1 + uRate L b) * (1 - ψ b i))) = w * rate := by
      simp only [rate, gap, Finset.mul_sum]
    simpa only [he] using (pendantProduct_deriv hψ hdψ)
  have hY : DifferentiableWithinAt ℝ Y (Set.Ici 0) b :=
    hF.div hdP.ofReal_comp.differentiableWithinAt (Complex.ofReal_ne_zero.mpr (hP b).ne')
  refine ⟨hG, hP b, ?_, hY, ?_⟩
  · intro i
    refine ⟨(hdψ i).differentiableWithinAt, ?_⟩
    rw [timeDeriv_eq _ hbpos.le hbsub.2, (hdψ i).derivWithin hU]
    change w * (-(1 + uRate L b) * (1 - ψ b i)) / w = _
    rw [mul_comm, mul_div_cancel_right₀ _ hw.ne']
  have hFY (x : ℝ) : P x • Y x = F x := by
    change P x • (F x / (P x : ℂ)) = F x
    rw [Complex.real_smul, mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hP x).ne')]
  -- Recover the intensity derivative of F by differentiating P times Y.
  have hdF : derivWithin F (Set.Ici 0) b =
      P b • derivWithin Y (Set.Ici 0) b + (P b * (w * rate)) • Y b :=
    ((hdP.fun_smul hY.hasDerivWithinAt).congr (fun x _ => (hFY x).symm) (hFY b).symm)
      |>.derivWithin hU
  have hscaled : w⁻¹ • derivWithin F (Set.Ici 0) b =
      P b • (w⁻¹ • derivWithin Y (Set.Ici 0) b + rate • Y b) := by
    have hcancel : w⁻¹ * (P b * (w * rate)) = P b * rate := by
      rw [mul_left_comm, inv_mul_cancel_left₀ hw.ne']
    simp only [hdF, smul_add, smul_smul, hcancel, mul_comm w⁻¹ (P b)]
  have hcount : gap = (n : ℝ) + 2 - parallel := by
    simp [gap, parallel, Finset.sum_sub_distrib, Fintype.card_fin]
  have hcoeff : damping = rate + (1 + (n : ℝ) * (2 + vRate L b)) - parallel := by
    change (n : ℝ) - 1 + (n : ℝ) * vRate L b - uRate L b * gap = _
    dsimp only [rate]
    rw [hcount]
    ring
  have hcoeffC : ((1 + (n : ℝ) * (2 + vRate L b) : ℝ) : ℂ) =
      1 + (n : ℂ) * (2 + (vRate L β : ℂ)) := by
    push_cast
    rfl
  change ‖P b • (w⁻¹ • derivWithin Y (Set.Ici 0) b + damping • Y b) - forcing‖ < ε
  rw [hscaled, ← hcoeffC, ← hFY b] at hres
  apply lt_of_eq_of_lt _ hres
  congr 1
  rw [hcoeff, sub_smul, add_smul]
  simp only [Complex.real_smul]
  ring

end Z6
