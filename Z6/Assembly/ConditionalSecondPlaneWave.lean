module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec2
public import Z6.Foundations.RootedLaw
public import Z6.Spatial.ConditionalSecondPlaneWave
public import Z6.Foundations.SmallFrequency
public import Z6.Assembly.FutureFourierMarkTransport
public import Z6.Assembly.FutureVolumeTransport
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the plane-wave transport on the window -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Plane-wave transport on the window.** Under SH (absolute constants), at `t` in the stopped
history, `d = λ(t)`, `s = t - 2 log(1/d)`, `h = t - s`, `G = G(s)`, and every frequency with `|k|
ξ(t) ≤ 1` (`k = 2πθ`, `|k| = torusFreqNorm θ`): `φ_l(k) ≥ 11/12` for every `l ∈ [s, t]`, and
`‖𝒫_(s,t) X_k - (φ_t(k)/φ_s(k)) X_k‖₂ ≤ 4 h √(λ(s)/G)` in `L²(P̂_s)`. Here `(𝒫_(s,t) f)(A) =
e^s/(e^t |A|) 𝔼[|A_t| f(A_t) | A_s = A]`, with the later cluster `A_t` of the wired seed under the
explicit conditional law of `futureJoinProb`. -/
theorem conditional_second_plane_wave
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L βt ≤ 1 →
        (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → 11 / 12 ≤ phi L βl θ) ∧
        volumeBiased L βs (finLift fun A =>
            ‖((chiReal L βs / (chiReal L βt * A.card) : ℝ) : ℂ) *
              ∫ q, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞).toReal : ℂ) *
                fourierMark θ (⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a)
                ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs))) -
              ((phi L βt θ / phi L βs θ : ℝ) : ℂ) * fourierMark θ (A : Set (Fin 6 → ℤ))‖ₑ ^ 2) ≤
          ENNReal.ofReal ((4 * (2 * Real.log (1 / flowLambda L βt)) * Real.sqrt (flowLambda L βs / flowG L βs)) ^ 2) := by
  exact conditional_second_plane_wave_of_inputs
    (fun L hL β hβ θ => one_sub_phi_le hL hβ θ)
    (fun L hL βs βt hst hβt => future_fourier_mark_transport hL hst hβt)
    future_volume_transport stopped_scale_window δ M c₀ K K' hc₀ hc₀1

end Z6
