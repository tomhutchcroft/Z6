module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint

/-!
# Intensity asymptotics from the three amplitudes

Conditional on the distance asymptotics and the three positive log-time amplitudes, the
susceptibility, volume and length asymptotics follow by algebra of asymptotic equivalences, using
`χ = e^t` and `t ~ |log ε|`.
-/

public section

open Filter MeasureTheory UnitAddTorus Asymptotics
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace Z6

namespace Auxiliary744

/-- Real powers respect asymptotic equivalence of nonnegative functions. -/
theorem rpow_equiv {α : Type*} {F : Filter α} {u v : α → ℝ} (h : u ~[F] v)
    (hv : ∀ᶠ x in F, 0 ≤ v x) (a : ℝ) :
    (fun x => u x ^ a) ~[F] (fun x => v x ^ a) := by
  obtain ⟨φ, hφ, heq⟩ := isEquivalent_iff_exists_eq_mul.1 h
  have hφpos : ∀ᶠ x in F, 0 < φ x := hφ.eventually (lt_mem_nhds one_pos)
  have hφa : Tendsto (fun x => φ x ^ a) F (𝓝 1) := by
    have := ((Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto).comp hφ
    simpa [Function.comp_def] using this
  refine isEquivalent_iff_exists_eq_mul.2 ⟨fun x => φ x ^ a, hφa, ?_⟩
  filter_upwards [heq, hφpos, hv] with x hx hp hvx
  simp only [Pi.mul_apply, hx]
  exact Real.mul_rpow hp.le hvx

/-- The abstract algebra. -/
theorem core {α : Type*} {F : Filter α} (t ε G V S χ : α → ℝ) (cG cV cS : ℝ)
    (hcG : 0 < cG) (hcV : 0 < cV) (hcS : 0 < cS)
    (hχ : ∀ᶠ x in F, χ x = Real.exp (t x))
    (ht : Tendsto t F atTop) (hεpos : ∀ᶠ x in F, 0 < ε x)
    (hε : ε ~[F] (fun x => Real.exp (-t x) / G x))
    (htε : t ~[F] (fun x => |Real.log (ε x)|))
    (hG : G ~[F] (fun x => cG * t x ^ (-(2 / 7) : ℝ)))
    (hV : V ~[F] (fun x => cV * t x ^ (-(4 / 7) : ℝ)))
    (hS : S ~[F] (fun x => cS * t x ^ (-(1 / 21) : ℝ))) :
    (χ ~[F] (fun x => |Real.log (ε x)| ^ (2 / 7 : ℝ) / (cG * ε x))) ∧
    ((fun x => V x * χ x ^ 2) ~[F] (fun x => cV / (cG ^ 2 * (ε x) ^ 2))) ∧
    ((fun x => Real.sqrt (S x * χ x)) ~[F]
      (fun x => Real.sqrt (cS / cG) * (ε x) ^ (-(1 / 2) : ℝ) *
            |Real.log (ε x)| ^ (5 / 42 : ℝ))) := by
  set ℓ : α → ℝ := fun x => |Real.log (ε x)| with hℓ
  have hℓ0 : ∀ᶠ x in F, 0 ≤ ℓ x := Eventually.of_forall fun x => abs_nonneg _
  have htpos : ∀ᶠ x in F, 0 < t x := ht.eventually_gt_atTop 0
  have hℓtop : Tendsto ℓ F atTop := htε.tendsto_atTop ht
  have hℓpos : ∀ᶠ x in F, 0 < ℓ x := hℓtop.eventually_gt_atTop 0
  have tp : ∀ a : ℝ, (fun x => t x ^ a) ~[F] (fun x => ℓ x ^ a) := fun a =>
    rpow_equiv htε hℓ0 a
  -- the key equivalence for χ
  have hw : ε ~[F] (fun x => Real.exp (-t x) / (cG * t x ^ (-(2 / 7) : ℝ))) :=
    hε.trans (IsEquivalent.div IsEquivalent.refl hG)
  have hwi := hw.inv
  have h1 : χ ~[F] (fun x => (Real.exp (-t x) / (cG * t x ^ (-(2 / 7) : ℝ)))⁻¹ *
      (t x ^ (2 / 7 : ℝ) / cG)) := by
    refine IsEquivalent.congr_right (u := χ) (v := χ) IsEquivalent.refl ?_
    filter_upwards [hχ, htpos] with x hx hp
    have h2 : t x ^ (-(2 / 7) : ℝ) * t x ^ (2 / 7 : ℝ) = 1 := by
      rw [← Real.rpow_add hp]; norm_num
    rw [hx, Real.exp_neg]
    field_simp
    nlinarith [h2]
  have hεne : ∀ᶠ x in F, ε x ≠ 0 := hεpos.mono fun x hx => hx.ne'
  have h3 : χ ~[F] (fun x => ℓ x ^ (2 / 7 : ℝ) / (cG * ε x)) := by
    have h2 : χ ~[F] (fun x => (ε x)⁻¹ * (t x ^ (2 / 7 : ℝ) / cG)) :=
      h1.trans ((hwi.symm).mul IsEquivalent.refl)
    have h2' : (fun x => (ε x)⁻¹ * (t x ^ (2 / 7 : ℝ) / cG)) ~[F]
        (fun x => (ε x)⁻¹ * (ℓ x ^ (2 / 7 : ℝ) / cG)) :=
      IsEquivalent.mul IsEquivalent.refl
        (IsEquivalent.div (tp _) (IsEquivalent.refl (u := fun _ => cG)))
    refine (h2.trans h2').congr_right ?_
    filter_upwards [hεne] with x hx
    field_simp
  have hV' : V ~[F] (fun x => cV * ℓ x ^ (-(4 / 7) : ℝ)) :=
    hV.trans (IsEquivalent.mul (IsEquivalent.refl (u := fun _ => cV)) (tp _))
  have hS' : S ~[F] (fun x => cS * ℓ x ^ (-(1 / 21) : ℝ)) :=
    hS.trans (IsEquivalent.mul (IsEquivalent.refl (u := fun _ => cS)) (tp _))
  refine ⟨h3, ?_, ?_⟩
  · refine ((hV'.mul (h3.pow 2))).congr_right ?_
    filter_upwards [hℓpos, hεpos] with x hl he
    have hab : ℓ x ^ (-(4 / 7) : ℝ) * (ℓ x ^ (2 / 7 : ℝ)) ^ 2 = 1 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hl.le, ← Real.rpow_add hl]; norm_num
    have hne : ℓ x ^ (2 / 7 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hl _).ne'
    simp only [Pi.mul_apply, Pi.pow_apply]
    calc cV * ℓ x ^ (-(4 / 7) : ℝ) * (ℓ x ^ (2 / 7 : ℝ) / (cG * ε x)) ^ 2
        = cV * (ℓ x ^ (-(4 / 7) : ℝ) * (ℓ x ^ (2 / 7 : ℝ)) ^ 2) / (cG ^ 2 * ε x ^ 2) := by
          field_simp
      _ = cV / (cG ^ 2 * ε x ^ 2) := by rw [hab]; ring
  · have h4 : (fun x => S x * χ x) ~[F]
        (fun x => cS / cG * ℓ x ^ (5 / 21 : ℝ) * (ε x)⁻¹) := by
      refine (hS'.mul h3).congr_right ?_
      filter_upwards [hℓpos, hεpos] with x hl he
      have hab : ℓ x ^ (-(1 / 21) : ℝ) * ℓ x ^ (2 / 7 : ℝ) = ℓ x ^ (5 / 21 : ℝ) := by
        rw [← Real.rpow_add hl]; norm_num
      simp only [Pi.mul_apply]
      calc cS * ℓ x ^ (-(1 / 21) : ℝ) * (ℓ x ^ (2 / 7 : ℝ) / (cG * ε x))
          = cS / cG * (ℓ x ^ (-(1 / 21) : ℝ) * ℓ x ^ (2 / 7 : ℝ)) * (ε x)⁻¹ := by
            field_simp
        _ = _ := by rw [hab]
    have h5 : (fun x => Real.sqrt (S x * χ x)) ~[F]
        (fun x => Real.sqrt (cS / cG * ℓ x ^ (5 / 21 : ℝ) * (ε x)⁻¹)) := by
      have := rpow_equiv h4 (by
        filter_upwards [hℓpos, hεpos] with x hl he
        positivity) (1 / 2 : ℝ)
      simpa only [Real.sqrt_eq_rpow] using this
    refine h5.congr_right ?_
    filter_upwards [hℓpos, hεpos] with x hl he
    have hA : 0 ≤ cS / cG := by positivity
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hA, Real.sqrt_inv,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hl.le,
      ← Real.rpow_neg he.le]
    norm_num
    ring

end Auxiliary744

theorem three_amplitude_intensity_asymptotics_of_inputs
    (h_critical_distance_and_log_time_asymptotics :
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
        ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
        let F := 𝓝[<] βc
        let ε (β : ℝ≥0) := (βc : ℝ) - (β : ℝ)
        (∀ᶠ β : ℝ≥0 in F, 0 < flowG L β ∧ DifferentiableAt ℝ (chiReal L) (β : ℝ)) ∧
        (fun β : ℝ≥0 => ε β) ~[F] (fun β => Real.exp (-flowTime L β) / flowG L β) ∧
        (fun β : ℝ≥0 => flowTime L β) ~[F] (fun β => |Real.log (ε β)|))
    (h_three_positive_log_time_amplitudes :
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
        ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
        ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
          let F := 𝓝[<] βc
          (∀ᶠ β : ℝ≥0 in F, DifferentiableAt ℝ (chiReal L) (β : ℝ)) ∧
          Tendsto (fun β : ℝ≥0 => flowTime L β) F atTop ∧
          (fun β : ℝ≥0 => flowG L β) ~[F]
            (fun β => cG * flowTime L β ^ (-(2 / 7) : ℝ)) ∧
          (fun β : ℝ≥0 => flowV L β) ~[F]
            (fun β => cV * flowTime L β ^ (-(4 / 7) : ℝ)) ∧
          (fun β : ℝ≥0 => flowS L β) ~[F]
            (fun β => cS * flowTime L β ^ (-(1 / 21) : ℝ)) ∧
          (fun β : ℝ≥0 => flowLambda L β) ~[F] (fun β => 2 / (21 * flowTime L β)) ∧
          continuumC4 * (cV ^ 2 / cS ^ 3) = 2 / 21) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        let F := 𝓝[<] βc
        let ε (β : ℝ≥0) := (βc : ℝ) - (β : ℝ)
        (∀ᶠ β : ℝ≥0 in F, DifferentiableAt ℝ (chiReal L) (β : ℝ)) ∧
        Tendsto (fun β : ℝ≥0 => flowTime L β) F atTop ∧
        (fun β : ℝ≥0 => flowG L β) ~[F]
          (fun β => cG * flowTime L β ^ (-(2 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowV L β) ~[F]
          (fun β => cV * flowTime L β ^ (-(4 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowS L β) ~[F]
          (fun β => cS * flowTime L β ^ (-(1 / 21) : ℝ)) ∧
        (fun β : ℝ≥0 => chiReal L β) ~[F]
          (fun β => |Real.log (ε β)| ^ (2 / 7 : ℝ) / (cG * ε β)) ∧
        (fun β : ℝ≥0 => zetaReal L β) ~[F] (fun β => cV / (cG ^ 2 * (ε β) ^ 2)) ∧
        (fun β : ℝ≥0 => corrLength L β) ~[F]
          (fun β => Real.sqrt (cS / cG) * (ε β) ^ (-(1 / 2) : ℝ) *
            |Real.log (ε β)| ^ (5 / 42 : ℝ)) := by
  obtain ⟨L₁, hL₁, H1⟩ := h_critical_distance_and_log_time_asymptotics
  obtain ⟨L₂, hL₂, H2⟩ := h_three_positive_log_time_amplitudes
  refine ⟨max L₁ L₂, le_trans hL₁ (le_max_left _ _), fun L hL => ?_⟩
  obtain ⟨βc, hc, hpos, -, hε, htε⟩ := H1 L (le_trans (le_max_left _ _) hL)
  obtain ⟨βc', hc', -, cG, cV, cS, hcG, hcV, hcS, hdiff, htend, hGe, hVe, hSe, -, -⟩ :=
    H2 L (le_trans (le_max_right _ _) hL)
  have hβ : βc' = βc := ENNReal.coe_inj.1 (hc'.symm.trans hc)
  subst hβ
  refine ⟨βc', hc, hpos, cG, cV, cS, hcG, hcV, hcS, hdiff, htend, hGe, hVe, hSe, ?_⟩
  have hεpos : ∀ᶠ β : ℝ≥0 in 𝓝[<] βc', 0 < (βc' : ℝ) - (β : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact sub_pos.2 (NNReal.coe_lt_coe.2 hb)
  have hχ : ∀ᶠ β : ℝ≥0 in 𝓝[<] βc', chiReal L β = Real.exp (flowTime L β) := by
    filter_upwards [htend.eventually_gt_atTop 0] with b hb
    have hne : chiReal L b ≠ 0 := by
      intro h0
      have : flowTime L b = 0 := by simp [flowTime, h0]
      exact absurd this hb.ne'
    have hnn : 0 ≤ chiReal L b := ENNReal.toReal_nonneg
    exact (Real.exp_log (lt_of_le_of_ne hnn (Ne.symm hne))).symm
  obtain ⟨c1, c2, c3⟩ := Auxiliary744.core (F := 𝓝[<] βc') (fun β : ℝ≥0 => flowTime L β)
    (fun β : ℝ≥0 => (βc' : ℝ) - (β : ℝ)) (fun β : ℝ≥0 => flowG L β)
    (fun β : ℝ≥0 => flowV L β) (fun β : ℝ≥0 => flowS L β) (fun β : ℝ≥0 => chiReal L β)
    cG cV cS hcG hcV hcS hχ htend hεpos hε htε hGe hVe hSe
  have hne : ∀ᶠ β : ℝ≥0 in 𝓝[<] βc', chiReal L β ≠ 0 := by
    filter_upwards [hχ] with b hb
    rw [hb]; exact (Real.exp_pos _).ne'
  refine ⟨c1, ?_, ?_⟩
  · refine c2.congr_left ?_
    filter_upwards [hne] with b hb
    simp only [flowV, zetaReal]
    field_simp
  · refine c3.congr_left ?_
    filter_upwards [hne] with b hb
    have : xiSqReal L b = flowS L b * chiReal L b := by
      simp only [flowS]; field_simp
    simp only [corrLength, this]

end Z6
