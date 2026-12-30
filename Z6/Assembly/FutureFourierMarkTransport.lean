module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FutureFourierMarkTransport
public import Z6.Proofs.FutureVolumeTerminalDerivative
public import Z6.Assembly.FutureVolumeSemigroupMean
public import Z6.Assembly.PhiTimeDerivativeRayleigh
public import Z6.Assembly.PhiBounds

/-! # Assembly of future Fourier mark transport -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- Time integrals are in the intensity coordinate with Jacobian Gχ. -/
theorem future_fourier_mark_transport
    {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0} (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L) :
  let Site := Fin 6 → ℤ
  let seedLaw := fun (b c : ℝ≥0) =>
    (percolationMeasure L c).prod (percolationMeasure L (c - b))
  let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
    ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
  let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
    (chiReal L b / (chiReal L c * A.card)) •
      ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
  ∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
    let X := fourierMark θ
    let J := fun b : ℝ =>
      (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
        Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
    Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
    (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
      Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
        (seedLaw βs b)) ∧
    IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
    Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
      ∫ b in (βs : ℝ)..(βt : ℝ), J b := by
  exact future_fourier_mark_transport_of_inputs
    @future_volume_terminal_derivative
    @phi_time_derivative_rayleigh
    @future_volume_semigroup_mean
    @phi_bounds
    hL hst hβt

end Z6
