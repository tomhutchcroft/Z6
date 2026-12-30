module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Bridge.Law
import Z6.Bridge.Moments
import Z6.Bridge.Critical
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.SubcriticalAnalyticity

/-!
# Evolution of `u = γ_S`

Conditional on the spatial forcing identity (used for the positivity of the denominator, hence `G
≠ 0`); the two foundations inputs are not needed by this route. Then `u = 𝔰₂' χ / (𝔰₂ χ') - 2` and
`g = χ χ'' / χ'^2 - 2` near the point, and the flow equation is calculus.
-/

public section

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary858

private noncomputable def sfun (L : ℕ) (b : ℝ) : ℝ := (spatialSecondMoment L b.toNNReal).toReal

private theorem set_eq (L : ℕ) : {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} =
    {b : ℝ | 0 < b ∧ (b.toNNReal : ℝ≥0∞) < PercLib.Percolation.Bond.rootCriticalIntensity
        (Bridge.boxKernel L) 0} := by
  ext b
  rw [← Bridge.criticalIntensity_eq_rootCriticalIntensity]
  rfl

private theorem isOpen_set (L : ℕ) :
    IsOpen {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} :=
  isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)

private theorem chiR_eq {L : ℕ} {b : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L) :
    chiReal L b = ∫ ω,
      ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ) ^ 1
        ∂PercLib.Percolation.Bond.law
          (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) := by
  rw [chiReal, Bridge.susceptibility_eq_chi]
  simp only [pow_one]
  exact (PercLib.Percolation.Bond.integral_ncard_cluster_eq_toReal_chi _ _
    (by simpa only [← Bridge.susceptibility_eq_chi] using (susceptibility_lt_top hb).ne)).symm

private theorem analytic_mom (L : ℕ) (k : ℕ) :
    AnalyticOnNhd ℝ (fun b : ℝ => ∫ ω,
        ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ) ^ k
          ∂PercLib.Percolation.Bond.law
            (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal))
      {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  rw [set_eq]
  exact PercLib.Percolation.Bond.analyticOnNhd_integral_clusterCard_pow_of_transitive
    (Bridge.boxKernel L) (Bridge.boxKernel_transitive L)
    (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ) k

private theorem an_chi {L : ℕ} {b : ℝ} (h0 : 0 < b) (h : ENNReal.ofReal b < criticalIntensity L) :
    AnalyticAt ℝ (chiReal L) b :=
  ((analytic_mom L 1).congr (isOpen_set L) (fun _ hb => (chiR_eq hb.2).symm)) b ⟨h0, h⟩

private noncomputable def rho (x y : Fin 6 → ℤ) : ℝ≥0 :=
  ‖(WithLp.toLp 2 (fun i : Fin 6 => ((x i : ℝ) - (y i : ℝ))) : EuclideanSpace ℝ (Fin 6))‖₊

private theorem rho_tri (x y z : Fin 6 → ℤ) : rho x z ≤ rho x y + rho y z := by
  unfold rho
  have : (WithLp.toLp 2 (fun i : Fin 6 => ((x i : ℝ) - (z i : ℝ))) : EuclideanSpace ℝ (Fin 6)) =
      WithLp.toLp 2 (fun i : Fin 6 => ((x i : ℝ) - (y i : ℝ))) +
        WithLp.toLp 2 (fun i : Fin 6 => ((y i : ℝ) - (z i : ℝ))) := by
    ext i; simp
  rw [this]
  exact nnNorm_add_le _ _

private theorem rho_sq (x y : Fin 6 → ℤ) :
    ((rho x y : ℝ≥0) : ℝ) ^ 2 = ∑ i, (((x i : ℝ) - (y i : ℝ))) ^ 2 := by
  unfold rho
  rw [coe_nnNorm, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private theorem rho_range (L : ℕ) (x y : Fin 6 → ℤ) (h : ((3 * L : ℕ) : ℝ≥0) < rho x y) :
    Bridge.boxKernel L s(x, y) = 0 := by
  rw [Bridge.boxKernel_mk]
  by_cases hz : y - x ∈ Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))
  · exfalso
    rw [Finset.mem_Icc] at hz
    have hb : ∀ i, (((x i : ℝ) - (y i : ℝ))) ^ 2 ≤ (L : ℝ) ^ 2 := by
      intro i
      have h1 : -(L : ℤ) ≤ y i - x i := by simpa using hz.1 i
      have h2 : y i - x i ≤ (L : ℤ) := by simpa using hz.2 i
      have h1' : -(L : ℝ) ≤ (y i : ℝ) - x i := by exact_mod_cast h1
      have h2' : (y i : ℝ) - x i ≤ (L : ℝ) := by exact_mod_cast h2
      nlinarith
    have hs : ((rho x y : ℝ≥0) : ℝ) ^ 2 ≤ 6 * (L : ℝ) ^ 2 := by
      rw [rho_sq]
      calc ∑ i : Fin 6, (((x i : ℝ) - (y i : ℝ))) ^ 2 ≤ ∑ _i : Fin 6, (L : ℝ) ^ 2 :=
            Finset.sum_le_sum fun i _ => hb i
        _ = 6 * (L : ℝ) ^ 2 := by simp
    have h3 : ((3 * L : ℕ) : ℝ) < (rho x y : ℝ) := by exact_mod_cast h
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    push_cast at h3
    nlinarith
  · rw [Bridge.interaction_eq_zero_of_notMem L _ hz]
    simp

private theorem an_s {L : ℕ} {b : ℝ} (h0 : 0 < b) (h : ENNReal.ofReal b < criticalIntensity L) :
    AnalyticAt ℝ (sfun L) b := by
  have hA := PercLib.Percolation.Bond.analyticOnNhd_tsum_spatial_moment_of_transitive
    (Bridge.boxKernel L) (Bridge.boxKernel_transitive L) (Bridge.boxKernel_summable L)
    rho rho_tri ((3 * L : ℕ) : ℝ≥0) (fun x y hr => rho_range L x y hr) (0 : Fin 6 → ℤ) 2
  rw [← set_eq] at hA
  have hb := hA b ⟨h0, h⟩
  refine hb.congr ?_
  filter_upwards [(isOpen_set L).mem_nhds (⟨h0, h⟩ :
      b ∈ {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L})] with c hc
  symm
  unfold sfun
  rw [Bridge.spatialSecondMoment_eq_spatialMoment,
    PercLib.Percolation.Bond.spatialMoment_eq_tsum,
    ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun x => ?_
    rw [ENNReal.toReal_mul]
    congr 1
    rw [sub_zero, Bridge.sqLength, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => sq_nonneg _),
      rho_sq]
    simp
  · intro x
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ENNReal.ofReal_ne_top
    · unfold PercLib.Percolation.Bond.tau
      exact measure_ne_top _ _

private theorem flowS_fun (L : ℕ) (x : ℝ) : flowS L x = sfun L x / chiReal L x ^ 2 := by
  simp only [flowS, xiSqReal, sfun]
  rw [div_div, sq]

private theorem uRate_eq {L : ℕ} (hL : 1 ≤ L) {b : ℝ} (hb0 : 0 < b)
    (hb : ENNReal.ofReal b < criticalIntensity L) (hc' : deriv (chiReal L) b ≠ 0) :
    uRate L b = deriv (sfun L) b * chiReal L b / (sfun L b * deriv (chiReal L) b) - 2 := by
  have hc := (an_chi hb0 hb).differentiableAt
  have hs := (an_s hb0 hb).differentiableAt
  have hc0 : 0 < chiReal L b := chiReal_pos hb
  have hS : 0 < flowS L b := flowS_pos hL hb0 hb
  have hsp : 0 < sfun L b := by
    have h : sfun L b = flowS L b * chiReal L b ^ 2 := by
      rw [flowS_fun]; field_simp
    rw [h]; positivity
  have hSd : HasDerivAt (flowS L)
      ((deriv (sfun L) b * chiReal L b ^ 2 - sfun L b * (↑(2 : ℕ) * chiReal L b ^ (2 - 1) *
        deriv (chiReal L) b)) / (chiReal L b ^ 2) ^ 2) b := by
    have := hs.hasDerivAt.div (hc.hasDerivAt.pow 2) (pow_ne_zero 2 hc0.ne')
    have e : flowS L = fun x => sfun L x / chiReal L x ^ 2 := funext (flowS_fun L)
    rw [e]; exact this
  have hlog := hSd.log hS.ne'
  have hT : HasDerivAt (flowTime L) (deriv (chiReal L) b / chiReal L b) b :=
    hc.hasDerivAt.log hc0.ne'
  unfold uRate timeDeriv
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hb0), derivWithin_of_mem_nhds (Ici_mem_nhds hb0),
    hlog.deriv, hT.deriv, flowS_fun]
  generalize deriv (chiReal L) b = c' at *
  generalize deriv (sfun L) b = s' at *
  generalize chiReal L b = c at *
  generalize sfun L b = s at *
  simp only [Nat.cast_ofNat]
  field_simp
  ring

end Auxiliary858

/-- Conditional form of `u_flow`: the three inputs are premises. -/
theorem u_flow_of_inputs
    (h_spatial_forcing_definition_identity : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      let denom := flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β
      (∀ᶠ b in 𝓝[Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Ici 0) b) →
      DifferentiableWithinAt ℝ (derivWithin s₂ (Ici 0)) (Ici 0) β →
      spatialSecondMoment L β < ⊤ ∧ susceptibility L β < ⊤ ∧
      0 < denom ∧ 0 < flowS L β ∧
      s₂ β = chiReal L β * corrLength L β ^ 2 ∧
      s₂ β = chiReal L β ^ 2 * flowS L β ∧
      HasDerivWithinAt (flowTime L) (flowG L β * chiReal L β) (Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Ici 0) β ∧
      uRate L β = timeDeriv L (fun b => Real.log (flowS L b)) β ∧
      ∀ F_S : ℝ,
        F_S = derivWithin (derivWithin s₂ (Ici 0)) (Ici 0) β / denom - 6 - 4 * uRate L β ↔
          HasDerivWithinAt (derivWithin s₂ (Ici 0))
            ((F_S + 6 + 4 * uRate L β) * denom) (Ici 0) β)
    (h_box_truncation : ∀ (L : ℕ),
      let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
        open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
      (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
        ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
          ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
            (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
        ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
      (∀ R : ℕ, Tendsto (fun n : ℕ =>
          (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
              fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
            ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
          atTop (𝓝 0)) ∧
      (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
        Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
          atTop (𝓝 0)))
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
        (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
      (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
        susceptibility L β ≤ ENNReal.ofReal C ∧
        (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
        (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
          ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
      (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
              ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
            ∂percolationMeasure L β) atTop (𝓝 0)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
    (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
    DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (uRate L) (Set.Ici 0) β ∧
    timeDeriv L (uRate L) β + (1 + gRate L β + uRate L β) * uRate L β =
      (derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β) -
        2 * gRate L β := by
  intro s₂
  have _ := h_box_truncation
  have _ := h_subcritical_uniform_integrability
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβr : (0 : ℝ) < β := NNReal.coe_pos.2 hβ0
  have hUn : ∀ᶠ b in 𝓝 (β : ℝ), 0 < b ∧ ENNReal.ofReal b < criticalIntensity L :=
    (Auxiliary858.isOpen_set L).mem_nhds ⟨hβr, hβ'⟩
  have hsE : ∀ᶠ b in 𝓝 (β : ℝ), AnalyticAt ℝ s₂ b :=
    hUn.mono fun b hb => Auxiliary858.an_s hb.1 hb.2
  have hs_an : AnalyticAt ℝ s₂ (β : ℝ) := Auxiliary858.an_s hβr hβ'
  have hc_an : AnalyticAt ℝ (chiReal L) (β : ℝ) := Auxiliary858.an_chi hβr hβ'
  have hIci : ∀ f : ℝ → ℝ, derivWithin f (Ici 0) =ᶠ[𝓝 (β : ℝ)] deriv f := by
    intro f
    filter_upwards [Ioi_mem_nhds hβr] with b hb
    exact derivWithin_of_mem_nhds (Ici_mem_nhds hb)
  have hd1 : ∀ᶠ b in 𝓝[Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Ici 0) b :=
    mem_nhdsWithin_of_mem_nhds
      (hsE.mono fun b hb => hb.differentiableAt.differentiableWithinAt)
  have hd2 : DifferentiableWithinAt ℝ (derivWithin s₂ (Ici 0)) (Ici 0) β :=
    ((hs_an.deriv.differentiableAt).congr_of_eventuallyEq (hIci s₂)).differentiableWithinAt
  have hF := h_spatial_forcing_definition_identity L hL β hβ0 hβ hd1 hd2
  obtain ⟨-, -, hden, -⟩ := hF
  have hG : flowG L β ≠ 0 := by
    intro h0
    rw [h0] at hden
    simp at hden
  have hc0 : 0 < chiReal L β := chiReal_pos hβ'
  have hc'ne : deriv (chiReal L) (β : ℝ) ≠ 0 := by
    intro h
    apply hG
    rw [flowG_eq_deriv L hβr, h]
    simp
  have hne : ∀ᶠ b in 𝓝 (β : ℝ), deriv (chiReal L) b ≠ 0 :=
    hc_an.deriv.continuousAt.eventually_ne hc'ne
  have hUe : uRate L =ᶠ[𝓝 (β : ℝ)] fun b => deriv (Auxiliary858.sfun L) b * chiReal L b /
      (Auxiliary858.sfun L b * deriv (chiReal L) b) - 2 := by
    filter_upwards [hUn, hne] with b hb hb'
    exact Auxiliary858.uRate_eq hL hb.1 hb.2 hb'
  have hs1 : HasDerivAt s₂ (deriv s₂ β) (β : ℝ) := hs_an.differentiableAt.hasDerivAt
  have hs1' : HasDerivAt (deriv s₂) (deriv (deriv s₂) β) (β : ℝ) :=
    hs_an.deriv.differentiableAt.hasDerivAt
  have hc1 : HasDerivAt (chiReal L) (deriv (chiReal L) β) (β : ℝ) :=
    hc_an.differentiableAt.hasDerivAt
  have hc1' : HasDerivAt (deriv (chiReal L)) (deriv (deriv (chiReal L)) β) (β : ℝ) :=
    hc_an.deriv.differentiableAt.hasDerivAt
  have hS : 0 < flowS L β := flowS_pos hL hβr hβ'
  have hsp : 0 < s₂ β := by
    have h : s₂ β = flowS L β * chiReal L β ^ 2 := by
      show Auxiliary858.sfun L β = _
      rw [Auxiliary858.flowS_fun]; field_simp
    rw [h]; positivity
  have hU : HasDerivAt (fun b => deriv s₂ b * chiReal L b / (s₂ b * deriv (chiReal L) b) - 2) _
      (β : ℝ) := ((hs1'.mul hc1).div (hs1.mul hc1') (mul_ne_zero hsp.ne' hc'ne)).sub_const 2
  have hT : HasDerivAt (flowTime L) (deriv (chiReal L) β / chiReal L β) (β : ℝ) :=
    hc1.log hc0.ne'
  have hGe : (fun x => Real.log (flowG L x)) =ᶠ[𝓝 (β : ℝ)]
      fun x => Real.log (deriv (chiReal L) x / chiReal L x ^ 2) := by
    filter_upwards [Ioi_mem_nhds hβr] with x hx
    rw [flowG_eq_deriv L hx]
  have hGd := hc1'.div (hc1.pow 2) (pow_ne_zero 2 hc0.ne')
  have hglog : HasDerivAt (fun x => Real.log (deriv (chiReal L) x / chiReal L x ^ 2)) _ (β : ℝ) :=
    hGd.log (div_ne_zero hc'ne (pow_ne_zero 2 hc0.ne'))
  have hgR : gRate L β = deriv (fun x => Real.log (deriv (chiReal L) x / chiReal L x ^ 2)) β /
      (deriv (chiReal L) β / chiReal L β) := by
    unfold gRate timeDeriv
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hβr), derivWithin_of_mem_nhds (Ici_mem_nhds hβr),
      hGe.deriv_eq, hT.deriv]
  rw [hglog.deriv] at hgR
  simp only [Pi.pow_apply, Pi.div_apply, Pi.mul_apply] at hgR hU
  have hu0 : uRate L β = deriv s₂ β * chiReal L β / (s₂ β * deriv (chiReal L) β) - 2 :=
    hUe.eq_of_nhds
  have hu1 : deriv (uRate L) (β : ℝ) = _ := (hUe.deriv_eq).trans hU.deriv
  have hs2 : derivWithin (derivWithin s₂ (Ici 0)) (Ici 0) β = deriv (deriv s₂) β := by
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hβr)]
    exact (hIci s₂).deriv_eq
  have hGv : flowG L β = deriv (chiReal L) β / chiReal L β ^ 2 := flowG_eq_deriv L hβr
  refine ⟨hd1, hd2, (hU.differentiableAt.congr_of_eventuallyEq hUe).differentiableWithinAt, ?_⟩
  have hTd : timeDeriv L (uRate L) β = deriv (uRate L) β / (deriv (chiReal L) β / chiReal L β) := by
    unfold timeDeriv
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hβr), derivWithin_of_mem_nhds (Ici_mem_nhds hβr),
      hT.deriv]
  rw [hTd, hu1, hgR, hs2, hGv, hu0]
  generalize deriv (chiReal L) β = c' at *
  generalize deriv (deriv (chiReal L)) β = c'' at *
  generalize deriv s₂ β = s' at *
  generalize deriv (deriv s₂) β = s'' at *
  generalize chiReal L β = c at *
  generalize s₂ β = s at *
  simp only [Nat.cast_ofNat]
  field_simp
  ring

end Z6
