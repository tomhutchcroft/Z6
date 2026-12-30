module

public import Z6.TwoPoint.Defs
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Parseval for a probability on the lattice
-/

public section
open MeasureTheory UnitAddTorus

namespace Z6.TwoPoint.Inputs

theorem norm_char (x : Pt) (θ : UnitAddTorus (Fin 6)) : ‖mFourier x θ‖ = 1 :=
  norm_mFourier_apply x θ

section Haar

/- Mathlib's Fourier basis uses the Haar probability on each circle; this is the global volume by
`TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle`. -/
attribute [local instance 2000] instMeasureSpaceUnitAddCircle

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem parseval_haar (f : C(UnitAddTorus (Fin 6), ℂ)) :
    HasSum (fun x => ‖mFourierCoeff f x‖ ^ 2)
      (∫ θ, ‖f θ‖ ^ 2 ∂(Measure.pi fun _ : Fin 6 => AddCircle.haarAddCircle)) := by
  have h := hasSum_sq_mFourierCoeff (f.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at h
  convert h using 1
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℂ) volume] with θ hθ
  rw [hθ]

end Haar

/-- Source: `tp:lattice`. -/
theorem parseval (q : Pt → ℝ) (hqs : Summable fun x => |q x|) :
    (∫ θ : UnitAddTorus (Fin 6), ‖∑' x, (q x : ℂ) • mFourier x θ‖ ^ 2) = ∑' x, q x ^ 2 := by
  have hs : Summable fun x : Pt => ‖(q x : ℂ)‖ := by simpa using hqs
  have hc : Continuous fun θ : UnitAddTorus (Fin 6) => ∑' x, (q x : ℂ) • mFourier x θ :=
    continuous_tsum (fun x => (mFourier x).continuous.const_smul (q x : ℂ)) hs fun x θ => by
      rw [norm_smul, norm_char, mul_one]
  have h := parseval_haar ⟨_, hc⟩
  have hcoef (x : Pt) : mFourierCoeff
      (fun θ : UnitAddTorus (Fin 6) => ∑' x, (q x : ℂ) • mFourier x θ) x = q x :=
    TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hs x
  simp only [ContinuousMap.coe_mk, hcoef, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [h.tsum_eq, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]

end Z6.TwoPoint.Inputs
end
