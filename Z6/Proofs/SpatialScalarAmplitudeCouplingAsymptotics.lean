module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Evolution.ChiDivergence
import Z6.Evolution.FiniteVolumeTreeBound
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Model.CriticalFinite
import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Proofs.SpatialScalarAmplitudeCouplingAsymptoticsAux
import Z6.Proofs.SpatialScalarAmplitudeCouplingAsymptoticsAux2
import Z6.Proofs.SpatialScalarAmplitudeCouplingAsymptoticsAux3

/-!
# Spatial scalar amplitude coupling asymptotics

Conditional on `corrected_log_amplitude_coordinates_converge`. The time integral is the interval
integral of the coupling times the time derivative, so the exponential of its multiple has a time
derivative tending to the limit; the three amplitudes then follow by substitution.
-/

public section

open Filter MeasureTheory UnitAddTorus Asymptotics
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace Z6

namespace Auxiliary743

/-- The time tends to infinity along the subcritical filter. -/
private theorem tendsto_flowTime {L : ℕ} (hL : 1 ≤ L) {βc : ℝ≥0}
    (hcrit : criticalIntensity L = βc) :
    Tendsto (fun β : ℝ≥0 => flowTime L β) (𝓝[<] βc) atTop := by
  have hdiv := (chi_divergence_of_inputs
    (finite_volume_tree_bound_of_inputs
      (fun (Λ : Type) _ _ J hJ f _ hb => merger_generator_deriv J hJ f hb)
      (fun L b A x _ hE => cluster_conditioning_indep L b A x hE)) hL).2.2
  rw [hcrit, ENNReal.coe_toReal] at hdiv
  have hcoe : Tendsto (fun β : ℝ≥0 => (β : ℝ)) (𝓝[<] βc) (𝓝[<] (βc : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((NNReal.continuous_coe.tendsto βc).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact NNReal.coe_lt_coe.2 hb
  exact Real.tendsto_log_atTop.comp (hdiv.comp hcoe)

private theorem tendsto_coe {βc : ℝ≥0} :
    Tendsto (fun β : ℝ≥0 => (β : ℝ)) (𝓝[<] βc) (𝓝[<] (βc : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((NNReal.continuous_coe.tendsto βc).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact NNReal.coe_lt_coe.2 hb

/-- A limit along the subcritical filter of the nonnegative reals gives one along the reals. -/
private theorem tendsto_real_of_nnreal {βc : ℝ≥0} (hc : 0 < βc) {φ : ℝ → ℝ} {l : Filter ℝ}
    (h : Tendsto (fun β : ℝ≥0 => φ (β : ℝ)) (𝓝[<] βc) l) :
    Tendsto φ (𝓝[<] (βc : ℝ)) l := by
  have hmap : Tendsto Real.toNNReal (𝓝[<] (βc : ℝ)) (𝓝[<] βc) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (continuous_real_toNNReal.tendsto (βc : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (βc : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      by_cases hx0 : 0 ≤ x
      · exact (Real.toNNReal_lt_iff_lt_coe hx0).2 hx
      · rw [Real.toNNReal_of_nonpos (not_le.1 hx0).le]
        exact hc
  refine (h.comp hmap).congr' ?_
  have hcr : (0 : ℝ) < βc := NNReal.coe_pos.2 hc
  filter_upwards [Ioo_mem_nhdsLT hcr] with x hx
  simp only [Function.comp_apply, Real.coe_toNNReal _ hx.1.le]

/-- A positive amplitude times the opposite power of the exponential gives a power law. -/
private theorem power_equiv {βc : ℝ≥0} {X ℓ tm : ℝ≥0 → ℝ} {k p a scale : ℝ}
    (hscale : 0 < scale) (ha : 0 < a) (hk : k = -(21 / 2) * p)
    (hH : Tendsto (fun β => Real.exp (21 / 2 * ℓ β) / (scale * tm β)) (𝓝[<] βc) (𝓝 1))
    (htm : ∀ᶠ β in 𝓝[<] βc, 0 < tm β)
    (hX : Tendsto (fun β => X β * Real.exp (k * ℓ β)) (𝓝[<] βc) (𝓝 a)) :
    X ~[𝓝[<] βc] (fun β => (a * scale ^ p) * tm β ^ p) := by
  have hone : Tendsto (fun β => (X β * Real.exp (k * ℓ β)) / a *
      (Real.exp (21 / 2 * ℓ β) / (scale * tm β)) ^ p) (𝓝[<] βc) (𝓝 1) := by
    have h1 := hX.div_const a
    have h2 := hH.rpow_const (Or.inl one_ne_zero) (p := p)
    have := h1.mul h2
    rw [div_self ha.ne', Real.one_rpow, mul_one] at this
    exact this
  refine isEquivalent_of_tendsto_one ?_
  · refine hone.congr' ?_
    filter_upwards [htm] with β hβ
    simp only [Pi.div_apply]
    have hHb : 0 < Real.exp (21 / 2 * ℓ β) := Real.exp_pos _
    have hHk : Real.exp (k * ℓ β) = Real.exp (21 / 2 * ℓ β) ^ (-p) := by
      rw [← Real.exp_mul]
      congr 1
      rw [hk]
      ring
    rw [hHk, Real.div_rpow hHb.le (mul_pos hscale hβ).le, Real.mul_rpow hscale.le hβ.le,
      Real.rpow_neg hHb.le]
    have h1 : 0 < Real.exp (21 / 2 * ℓ β) ^ p := Real.rpow_pos_of_pos hHb p
    have h2 : 0 < scale ^ p := Real.rpow_pos_of_pos hscale p
    have h3 : 0 < tm β ^ p := Real.rpow_pos_of_pos hβ p
    field_simp

end Auxiliary743

theorem spatial_scalar_amplitude_coupling_asymptotics_of_inputs
    (h_corrected_log_amplitude_coordinates_converge :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      let F := 𝓝[<] βc
      let ell (b : ℝ) := F18.weightedTimeIntegral L (entryS0 L) (flowTime L b) (fun _ => 1)
      (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
          volume (β₀ : ℝ) (βt : ℝ)) ∧
      ∃ aG aV aS : ℝ, 0 < aG ∧ 0 < aV ∧ 0 < aS ∧
        Tendsto (fun β : ℝ≥0 => Real.log (flowG L β) + 3 * ell β) F (𝓝 (Real.log aG)) ∧
        Tendsto (fun β : ℝ≥0 => Real.log (flowV L β) + vRate L β + 6 * ell β) F (𝓝 (Real.log aV)) ∧
        Tendsto (fun β : ℝ≥0 => Real.log (flowS L β) + uRate L β + ell β / 2) F (𝓝 (Real.log aS)) ∧
        Tendsto (fun β : ℝ≥0 => flowG L β * Real.exp (3 * ell β)) F (𝓝 aG) ∧
        Tendsto (fun β : ℝ≥0 => flowV L β * Real.exp (6 * ell β)) F (𝓝 aV) ∧
        Tendsto (fun β : ℝ≥0 => flowS L β * Real.exp (ell β / 2)) F (𝓝 aS))
    :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      let F := 𝓝[<] βc
      let ell (b : ℝ) := F18.weightedTimeIntegral L (entryS0 L) (flowTime L b) (fun _ => 1)
      (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
          volume (β₀ : ℝ) (βt : ℝ)) ∧
      ∃ aG aV aS : ℝ, 0 < aG ∧ 0 < aV ∧ 0 < aS ∧
        Tendsto (fun β : ℝ≥0 => flowG L β * Real.exp (3 * ell β)) F (𝓝 aG) ∧
        Tendsto (fun β : ℝ≥0 => flowV L β * Real.exp (6 * ell β)) F (𝓝 aV) ∧
        Tendsto (fun β : ℝ≥0 => flowS L β * Real.exp (ell β / 2)) F (𝓝 aS) ∧
        let K := continuumC4 * (aV ^ 2 / aS ^ 3)
        let H (b : ℝ) := Real.exp ((21 / 2 : ℝ) * ell b)
        let scale := (21 / 2 : ℝ) * K
        let cG := aG * scale ^ (-(2 / 7) : ℝ)
        let cV := aV * scale ^ (-(4 / 7) : ℝ)
        let cS := aS * scale ^ (-(1 / 21) : ℝ)
        0 < K ∧ 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        Tendsto (fun β : ℝ≥0 => flowLambda L β * H β) F (𝓝 K) ∧
        (∀ᶠ β : ℝ≥0 in F,
          DifferentiableWithinAt ℝ H (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          0 < derivWithin (flowTime L) (Set.Ici 0) β) ∧
        Tendsto (fun β : ℝ≥0 => timeDeriv L H β) F (𝓝 scale) ∧
        (fun β : ℝ≥0 => H β) ~[F] (fun β => scale * flowTime L β) ∧
        Tendsto (fun β : ℝ≥0 => flowTime L β * flowLambda L β) F (𝓝 (2 / 21)) ∧
        (fun β : ℝ≥0 => flowG L β) ~[F]
          (fun β => cG * flowTime L β ^ (-(2 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowV L β) ~[F]
          (fun β => cV * flowTime L β ^ (-(4 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowS L β) ~[F]
          (fun β => cS * flowTime L β ^ (-(1 / 21) : ℝ)) ∧
        (fun β : ℝ≥0 => flowLambda L β) ~[F] (fun β => 2 / (21 * flowTime L β)) ∧
        continuumC4 * (cV ^ 2 / cS ^ 3) = 2 / 21 := by
  obtain ⟨L₀, hL₀, h⟩ := h_corrected_log_amplitude_coordinates_converge
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := hL₀.trans hL
  obtain ⟨βc, hcrit, hc, hint, aG, aV, aS, haG, haV, haS, -, -, -, hGlim, hVlim, hSlim⟩ :=
    h L hL
  refine ⟨βc, hcrit, hc, ?_⟩
  intro F ell
  refine ⟨hint, aG, aV, aS, haG, haV, haS, hGlim, hVlim, hSlim, ?_⟩
  intro K H scale cG cV cS
  have hC4 : 0 < continuumC4 := by
    unfold continuumC4
    positivity
  have hK : 0 < K := mul_pos hC4 (div_pos (pow_pos haV 2) (pow_pos haS 3))
  have hsc : 0 < scale := mul_pos (by norm_num) hK
  have hcG : 0 < cG := mul_pos haG (Real.rpow_pos_of_pos hsc _)
  have hcV : 0 < cV := mul_pos haV (Real.rpow_pos_of_pos hsc _)
  have hcS : 0 < cS := mul_pos haS (Real.rpow_pos_of_pos hsc _)
  have htop := Auxiliary743.tendsto_flowTime hL1 hcrit
  have hcarF : ∀ᶠ β : ℝ≥0 in F, ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    filter_upwards [Ioo_mem_nhdsLT hc] with β hβ
    rw [ENNReal.ofReal_coe_nnreal, hcrit]
    exact_mod_cast hβ.2
  have hposF : ∀ᶠ β : ℝ≥0 in F, 0 < β := by
    filter_upwards [Ioo_mem_nhdsLT hc] with β hβ
    exact hβ.1
  -- the limit of the coupling times the exponential
  have hLH : Tendsto (fun β : ℝ≥0 => flowLambda L β * H β) F (𝓝 K) := by
    have h1 := (((hVlim.pow 2).div (hSlim.pow 3) (pow_ne_zero 3 haS.ne')).const_mul continuumC4)
    refine h1.congr' ?_
    filter_upwards [hcarF, hposF] with β hβ hβ0
    have hS0 : flowS L β ≠ 0 := (flowS_pos hL1 (NNReal.coe_pos.2 hβ0) hβ).ne'
    have h6 : Real.exp (6 * ell β) = Real.exp (ell β / 2) ^ 12 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h21 : H β = Real.exp (ell β / 2) ^ 21 := by
      show Real.exp ((21 / 2 : ℝ) * ell β) = _
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hev : Real.exp (ell β / 2) ≠ 0 := (Real.exp_pos _).ne'
    rw [h21]
    show continuumC4 * ((flowV L β * Real.exp (6 * ell β)) ^ 2 /
      (flowS L β * Real.exp (ell β / 2)) ^ 3) = flowLambda L β * _
    rw [h6]
    unfold flowLambda
    field_simp
  -- a range of intensities on which `G > 0` and the time exceeds `s₀`
  have hbig : ∀ᶠ β : ℝ≥0 in F, 0 < flowG L β ∧ entryS0 L < flowTime L β := by
    have h1 : ∀ᶠ β : ℝ≥0 in F, 0 < flowG L β * Real.exp (3 * ell β) :=
      hGlim.eventually (lt_mem_nhds haG)
    filter_upwards [h1, htop.eventually_gt_atTop (entryS0 L)] with β h1 h2
    exact ⟨(mul_pos_iff_of_pos_right (Real.exp_pos _)).1 h1, h2⟩
  obtain ⟨l, hl, hlsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hc).1 hbig
  have hlc : (l : ℝ) < βc := by exact_mod_cast hl
  set β1 : ℝ := ((l : ℝ) + βc) / 2 with hβ1def
  have hlβ1 : (l : ℝ) < β1 := by simp only [hβ1def]; linarith
  have hβ1c : β1 < βc := by simp only [hβ1def]; linarith
  have hβ1pos : 0 < β1 := lt_of_le_of_lt l.coe_nonneg hlβ1
  have hGpos : ∀ x : ℝ, β1 ≤ x → x < βc → 0 < flowG L x ∧ entryS0 L < flowTime L x := by
    intro x hx1 hx2
    have hx0 : 0 ≤ x := hβ1pos.le.trans hx1
    have := hlsub (a := x.toNNReal) ⟨by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hx0]; linarith, by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hx0]; exact hx2⟩
    have h2 : 0 < flowG L ((x.toNNReal : ℝ≥0) : ℝ) ∧ entryS0 L < flowTime L ((x.toNNReal : ℝ≥0) : ℝ) := this
    rwa [Real.coe_toNNReal _ hx0] at h2
  have hcar : ∀ x : ℝ, x < βc → ENNReal.ofReal x < criticalIntensity L :=
    fun x hx => Auxiliary743.carrier_of_lt hcrit hc hx
  have hs1 : entryS0 L < flowTime L β1 := (hGpos β1 le_rfl hβ1c).2
  have hderiv : ∀ b : ℝ, β1 < b → b < βc →
      HasDerivAt ell (flowLambda L b * (flowG L b * chiReal L b)) b := fun b h1 h2 =>
    Auxiliary743.ell_hasDerivAt hL1 hcrit hc hint hβ1pos hβ1c (fun x hx hx' => (hGpos x hx hx').1) hs1
      h1 h2
  have hHder : ∀ b : ℝ, β1 < b → b < βc → HasDerivAt H
      (Real.exp ((21 / 2 : ℝ) * ell b) *
        ((21 / 2 : ℝ) * (flowLambda L b * (flowG L b * chiReal L b)))) b := fun b h1 h2 =>
    ((hderiv b h1 h2).const_mul (21 / 2 : ℝ)).exp
  have hpos : ∀ b : ℝ, β1 < b → b < βc → 0 < flowG L b * chiReal L b := fun b h1 h2 =>
    mul_pos (hGpos b h1.le h2).1 (chiReal_pos (hcar b h2))
  have hφ : ∀ b : ℝ, β1 < b → b < βc →
      Real.exp ((21 / 2 : ℝ) * ell b) *
        ((21 / 2 : ℝ) * (flowLambda L b * (flowG L b * chiReal L b))) /
        (flowG L b * chiReal L b) = (21 / 2 : ℝ) * (flowLambda L b * H b) := by
    intro b h1 h2
    have := (hpos b h1 h2).ne'
    show Real.exp ((21 / 2 : ℝ) * ell b) *
        ((21 / 2 : ℝ) * (flowLambda L b * (flowG L b * chiReal L b))) /
        (flowG L b * chiReal L b) = (21 / 2 : ℝ) * (flowLambda L b * Real.exp ((21 / 2 : ℝ) * ell b))
    rw [div_eq_iff this]
    ring
  have hTD : ∀ β : ℝ≥0, β1 < (β : ℝ) → (β : ℝ) < βc →
      timeDeriv L H β = (21 / 2 : ℝ) * (flowLambda L β * H β) := by
    intro β h1 h2
    have hb0 : (0 : ℝ) < β := hβ1pos.trans h1
    have hnh : Set.Ici (0 : ℝ) ∈ 𝓝 (β : ℝ) := Ici_mem_nhds hb0
    unfold timeDeriv
    rw [derivWithin_of_mem_nhds hnh, derivWithin_of_mem_nhds hnh, (hHder β h1 h2).deriv,
      (Auxiliary743.time_hasDerivAt hb0 (hcar β h2)).deriv]
    exact hφ β h1 h2
  have hbeta : ∀ᶠ β : ℝ≥0 in F, β1 < (β : ℝ) ∧ (β : ℝ) < βc := by
    have := Auxiliary743.tendsto_coe.eventually (Ioo_mem_nhdsLT hβ1c)
    exact this
  have hev : ∀ᶠ β : ℝ≥0 in F,
      DifferentiableWithinAt ℝ H (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
      0 < derivWithin (flowTime L) (Set.Ici 0) β := by
    filter_upwards [hbeta] with β hb
    have hb0 : (0 : ℝ) < β := hβ1pos.trans hb.1
    refine ⟨(hHder β hb.1 hb.2).differentiableAt.differentiableWithinAt,
      (Auxiliary743.time_hasDerivAt hb0 (hcar β hb.2)).differentiableAt.differentiableWithinAt, ?_⟩
    rw [derivWithin_flowTime hb0.le (hcar β hb.2)]
    exact hpos β hb.1 hb.2
  have hTDlim : Tendsto (fun β : ℝ≥0 => timeDeriv L H β) F (𝓝 scale) := by
    have h1 := hLH.const_mul (21 / 2 : ℝ)
    refine h1.congr' ?_
    filter_upwards [hbeta] with β hb
    exact (hTD β hb.1 hb.2).symm
  -- integration of the derivative
  have hreal : Tendsto (fun x : ℝ => H x / flowTime L x) (𝓝[<] (βc : ℝ)) (𝓝 scale) := by
    refine Auxiliary743.tendsto_div_of_deriv (a := β1) (c := (βc : ℝ)) hβ1c
      (h' := fun x => Real.exp ((21 / 2 : ℝ) * ell x) *
        ((21 / 2 : ℝ) * (flowLambda L x * (flowG L x * chiReal L x))))
      (t' := fun x => flowG L x * chiReal L x)
      (fun x hx => hHder x hx.1 hx.2)
      (fun x hx => Auxiliary743.time_hasDerivAt (hβ1pos.trans hx.1) (hcar x hx.2))
      (fun x hx => hpos x hx.1 hx.2)
      (Auxiliary743.tendsto_real_of_nnreal hc htop) ?_
    refine Auxiliary743.tendsto_real_of_nnreal hc ?_
    refine hTDlim.congr' ?_
    filter_upwards [hbeta] with β hb
    rw [hTD β hb.1 hb.2]
    exact (hφ β hb.1 hb.2).symm
  have hratio : Tendsto (fun β : ℝ≥0 => H β / flowTime L β) F (𝓝 scale) :=
    hreal.comp Auxiliary743.tendsto_coe
  have hEq : Tendsto (fun β : ℝ≥0 => H β / (scale * flowTime L β)) F (𝓝 1) := by
    have h1 := hratio.div_const scale
    rw [div_self hsc.ne'] at h1
    refine h1.congr (fun β => ?_)
    rw [div_div, mul_comm]
  have htpos : ∀ᶠ β : ℝ≥0 in F, 0 < flowTime L β := htop.eventually_gt_atTop 0
  have hTL : Tendsto (fun β : ℝ≥0 => flowTime L β * flowLambda L β) F (𝓝 (2 / 21)) := by
    have h1 := (hLH.mul_const scale⁻¹).mul (hEq.inv₀ one_ne_zero)
    have hval : K * scale⁻¹ * (1 : ℝ)⁻¹ = 2 / 21 := by
      have : scale = (21 / 2 : ℝ) * K := rfl
      rw [this]
      field_simp
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [htpos] with β hβ
    have hH : 0 < H β := Real.exp_pos _
    simp only [inv_div]
    field_simp
  refine ⟨hK, hcG, hcV, hcS, hLH, hev, hTDlim, ?_, hTL, ?_, ?_, ?_, ?_, ?_⟩
  · exact isEquivalent_of_tendsto_one hEq
  · exact Auxiliary743.power_equiv (X := fun β : ℝ≥0 => flowG L β) (ℓ := fun β : ℝ≥0 => ell β)
      (tm := fun β : ℝ≥0 => flowTime L β) (k := 3) (p := -(2 / 7)) hsc haG (by norm_num) hEq
      htpos hGlim
  · exact Auxiliary743.power_equiv (X := fun β : ℝ≥0 => flowV L β) (ℓ := fun β : ℝ≥0 => ell β)
      (tm := fun β : ℝ≥0 => flowTime L β) (k := 6) (p := -(4 / 7)) hsc haV (by norm_num) hEq
      htpos hVlim
  · have hS' : Tendsto (fun β : ℝ≥0 => flowS L β * Real.exp ((1 / 2 : ℝ) * ell β)) F (𝓝 aS) := by
      refine hSlim.congr (fun β => ?_)
      congr 2
      ring
    exact Auxiliary743.power_equiv (X := fun β : ℝ≥0 => flowS L β) (ℓ := fun β : ℝ≥0 => ell β)
      (tm := fun β : ℝ≥0 => flowTime L β) (k := 1 / 2) (p := -(1 / 21)) hsc haS (by norm_num)
      hEq htpos hS'
  · refine isEquivalent_of_tendsto_one ?_
    have h1 := hTL.const_mul (21 / 2 : ℝ)
    rw [show (21 / 2 : ℝ) * (2 / 21) = 1 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [htpos] with β hβ
    have hl0 : (0 : ℝ) < 21 * flowTime L β := by positivity
    simp only [Pi.div_apply]
    field_simp
  · have hs : scale ^ (-(1 / 7) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hsc _).ne'
    have e1 : (scale ^ (-(4 / 7) : ℝ)) ^ 2 = scale ^ (-(8 / 7) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsc.le]
      norm_num
    have e2 : (scale ^ (-(1 / 21) : ℝ)) ^ 3 = scale ^ (-(1 / 7) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsc.le]
      norm_num
    have e3 : scale ^ (-(8 / 7) : ℝ) = scale ^ (-(1 / 7) : ℝ) * scale⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hsc]
      norm_num
    have : continuumC4 * (cV ^ 2 / cS ^ 3) =
        (continuumC4 * (aV ^ 2 / aS ^ 3)) / scale := by
      show continuumC4 * ((aV * scale ^ (-(4 / 7) : ℝ)) ^ 2 /
        (aS * scale ^ (-(1 / 21) : ℝ)) ^ 3) = _
      rw [mul_pow, mul_pow, e1, e2, e3]
      have haS3 : aS ^ 3 ≠ 0 := (pow_pos haS 3).ne'
      field_simp
    rw [this]
    show K / ((21 / 2 : ℝ) * K) = 2 / 21
    field_simp

end Z6

end
