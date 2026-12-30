module

public import Z6.Statements.CriticalIntensity
public import Z6.Statements.VolumeSecondMoment
public import Z6.Statements.SpatialSecondMoment
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Z6.Bridge.Sharpness
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval

/-!
# Flow variables

The scalar flow variables of the paper (introduction, the display after Theorem `main:amplitudes`
and the paragraph "The scalar flow is organized by"), as real functions of the intensity `β` at
fixed range `L`:

* `chiReal L β = χ(β)`, `zetaReal L β = ζ(β) = 𝔼|K|²/χ`, `xiSqReal L β = ξ(β)² = s₂/χ`;
* `flowTime L β = t = log χ`;
* `flowG L β = G = ∂_β χ / χ²`, `flowV L β = V = ζ/χ²`, `flowS L β = S = ξ²/χ`;
* `continuumC4 = C₄ = 9/(2π³)`, `flowLambda L β = λ = C₄ V²/S³`, `flowB L β = B = √V/G`;
* `timeDeriv L f β`, the derivative of `f` in the time `t` (the paper's prime), and `gRate = (log
G)'`, `vRate = (log V)'`, `uRate = (log S)'`.

## Carrier and conventions

In the paper the carrier is `β ∈ [0, β_c)`. Intensity derivatives are one-sided at `β = 0`
(`derivWithin` on `Set.Ici 0`), as the paper's `∂_β` is on `[0, β_c)`; at interior points they are
ordinary derivatives (`flowG_eq_deriv`). For `β < 0` (outside the carrier) the intensity derivatives
are `0` and the moments are those at `0`; for `β ≥ β_c` (outside the carrier) `χ = ∞` and the real
value `χ.toReal` is `0`.

The time derivative is defined through the chain rule, `f' = ∂_β f / ∂_β t`; it is the derivative in
`t` along any local inverse `t ↦ β(t)` (`hasDerivAt_comp_of_leftInverse`), and `∂_β t = G χ` on the
carrier (`derivWithin_flowTime`), which is the paper's `∂_β = G χ ∂_t`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6

/-! ### Real moments -/

/-- The susceptibility `χ(β) = 𝔼_β|K|` as a real number. -/
noncomputable def chiReal (L : ℕ) (β : ℝ) : ℝ := (susceptibility L β.toNNReal).toReal

/-- `ζ(β) = 𝔼_β|K|² / χ(β)`. -/
noncomputable def zetaReal (L : ℕ) (β : ℝ) : ℝ :=
  (volumeSecondMoment L β.toNNReal).toReal / chiReal L β

/-- `ξ(β)² = χ(β)⁻¹ 𝔼_β ∑_(x ∈ K) |x|²`. -/
noncomputable def xiSqReal (L : ℕ) (β : ℝ) : ℝ :=
  (spatialSecondMoment L β.toNNReal).toReal / chiReal L β

/-! ### The flow variables -/

/-- The time `t = log χ`. -/
noncomputable def flowTime (L : ℕ) (β : ℝ) : ℝ := Real.log (chiReal L β)

/-- `G = ∂_β χ / χ²` (one-sided intensity derivative at `β = 0`). -/
noncomputable def flowG (L : ℕ) (β : ℝ) : ℝ :=
  derivWithin (chiReal L) (Ici 0) β / chiReal L β ^ 2

/-- `V = ζ / χ²`. -/
noncomputable def flowV (L : ℕ) (β : ℝ) : ℝ := zetaReal L β / chiReal L β ^ 2

/-- `S = ξ² / χ`. -/
noncomputable def flowS (L : ℕ) (β : ℝ) : ℝ := xiSqReal L β / chiReal L β

/-- The continuum constant `C₄ = 9 / (2π³)`. -/
noncomputable def continuumC4 : ℝ := 9 / (2 * Real.pi ^ 3)

/-- The coupling `λ = C₄ V² / S³`. -/
noncomputable def flowLambda (L : ℕ) (β : ℝ) : ℝ := continuumC4 * (flowV L β ^ 2 / flowS L β ^ 3)

/-- `B = √V / G`. -/
noncomputable def flowB (L : ℕ) (β : ℝ) : ℝ := Real.sqrt (flowV L β) / flowG L β

/-- The derivative in the time `t = log χ` (the paper's prime) of a function of the intensity: `f' =
∂_β f / ∂_β t`, intensity derivatives one-sided at `β = 0`. -/
noncomputable def timeDeriv (L : ℕ) (f : ℝ → ℝ) (β : ℝ) : ℝ :=
  derivWithin f (Ici 0) β / derivWithin (flowTime L) (Ici 0) β

/-- `g = (log G)'`. -/
noncomputable def gRate (L : ℕ) (β : ℝ) : ℝ := timeDeriv L (fun b => Real.log (flowG L b)) β

/-- `v = (log V)'`. -/
noncomputable def vRate (L : ℕ) (β : ℝ) : ℝ := timeDeriv L (fun b => Real.log (flowV L b)) β

/-- `u = (log S)'`. -/
noncomputable def uRate (L : ℕ) (β : ℝ) : ℝ := timeDeriv L (fun b => Real.log (flowS L b)) β

/-! ### Finiteness and positivity on the carrier -/

section Access

open PercLib.Percolation.Bond

/-- Below `β_c` the susceptibility is finite (definition of `β_c` and monotonicity, through
PercLib's sharpness theorem and `Z6.Bridge`). -/
theorem susceptibility_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    susceptibility L β < ⊤ := by
  rw [Bridge.criticalIntensity_eq_rootCriticalIntensity] at hβ
  rw [Bridge.susceptibility_eq_chi]
  exact chi_lt_top_of_lt_rootCriticalIntensity _ (Bridge.boxKernel_transitive L)
    (Bridge.boxKernel_summable L) hβ

/-- `χ ≥ 1`: the cluster contains the origin. -/
theorem one_le_susceptibility (L : ℕ) (β : ℝ≥0) : 1 ≤ susceptibility L β := by
  rw [Bridge.susceptibility_eq_chi]
  exact one_le_chi _ 0

theorem chiReal_coe (L : ℕ) (β : ℝ≥0) : chiReal L β = (susceptibility L β).toReal := by
  simp only [chiReal, Real.toNNReal_coe]

theorem one_le_chiReal {L : ℕ} {β : ℝ} (hβ : ENNReal.ofReal β < criticalIntensity L) :
    1 ≤ chiReal L β := by
  have h := ENNReal.toReal_mono (susceptibility_lt_top hβ).ne (one_le_susceptibility L β.toNNReal)
  rwa [ENNReal.toReal_one] at h

theorem chiReal_pos {L : ℕ} {β : ℝ} (hβ : ENNReal.ofReal β < criticalIntensity L) :
    0 < chiReal L β :=
  zero_lt_one.trans_le (one_le_chiReal hβ)

theorem flowTime_nonneg {L : ℕ} {β : ℝ} (hβ : ENNReal.ofReal β < criticalIntensity L) :
    0 ≤ flowTime L β :=
  Real.log_nonneg (one_le_chiReal hβ)

/-- `e^t = χ`. -/
theorem exp_flowTime {L : ℕ} {β : ℝ} (hβ : ENNReal.ofReal β < criticalIntensity L) :
    Real.exp (flowTime L β) = chiReal L β :=
  Real.exp_log (chiReal_pos hβ)

/-- Near a point of the carrier, `χ > 0` (it lies in the open set `{b : ℝ | ENNReal.ofReal b < criticalIntensity L}`). -/
theorem eventually_chiReal_pos {L : ℕ} {β : ℝ} (hβ : ENNReal.ofReal β < criticalIntensity L) :
    ∀ᶠ b in 𝓝 β, 0 < chiReal L b := by
  filter_upwards [(ENNReal.continuous_ofReal.tendsto β).eventually (gt_mem_nhds hβ)] with b hb
  exact chiReal_pos hb

end Access

theorem flowTime_coe (L : ℕ) (β : ℝ≥0) :
    flowTime L β = Real.log (susceptibility L β).toReal := by
  rw [flowTime, chiReal_coe]

theorem flowG_eq_deriv (L : ℕ) {β : ℝ} (hβ : 0 < β) :
    flowG L β = deriv (chiReal L) β / chiReal L β ^ 2 := by
  rw [flowG, derivWithin_of_mem_nhds (Ici_mem_nhds hβ)]

theorem flowG_coe (L : ℕ) {β : ℝ≥0} (hβ : 0 < β) :
    flowG L β = deriv (fun b : ℝ => (susceptibility L b.toNNReal).toReal) β /
      (susceptibility L β).toReal ^ 2 := by
  rw [flowG_eq_deriv L (NNReal.coe_pos.2 hβ), chiReal_coe]
  rfl

theorem flowV_coe (L : ℕ) (β : ℝ≥0) :
    flowV L β = (volumeSecondMoment L β).toReal / (susceptibility L β).toReal /
      (susceptibility L β).toReal ^ 2 := by
  simp only [flowV, zetaReal, chiReal, Real.toNNReal_coe]

theorem flowS_coe (L : ℕ) (β : ℝ≥0) :
    flowS L β = (spatialSecondMoment L β).toReal / (susceptibility L β).toReal /
      (susceptibility L β).toReal := by
  simp only [flowS, xiSqReal, chiReal, Real.toNNReal_coe]

/-! ### Time derivatives -/

/-- `∂_β t = G χ` on the carrier: the paper's `∂_β = G χ ∂_t`. -/
theorem derivWithin_flowTime {L : ℕ} {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ENNReal.ofReal β < criticalIntensity L) :
    derivWithin (flowTime L) (Ici 0) β = flowG L β * chiReal L β := by
  have hpos := chiReal_pos hβ
  have hU : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) β := uniqueDiffOn_Ici 0 β hβ0
  by_cases hd : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) β
  · change derivWithin (fun y => Real.log (chiReal L y)) (Ici 0) β = _
    rw [((hd.hasDerivWithinAt).log hpos.ne').derivWithin hU, flowG]
    field_simp
  · have hd' : ¬ DifferentiableWithinAt ℝ (flowTime L) (Ici 0) β := by
      intro h
      refine hd ((Real.differentiable_exp.differentiableAt.comp_differentiableWithinAt β h).congr_of_eventuallyEq
        ?_ ?_)
      · filter_upwards [nhdsWithin_le_nhds (eventually_chiReal_pos hβ)] with b hb
        exact (Real.exp_log hb).symm
      · exact (Real.exp_log hpos).symm
    rw [derivWithin_zero_of_not_differentiableWithinAt hd', flowG,
      derivWithin_zero_of_not_differentiableWithinAt hd]
    simp

/-- On the carrier, `f' = ∂_β f / (G χ)`. -/
theorem timeDeriv_eq {L : ℕ} (f : ℝ → ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ENNReal.ofReal β < criticalIntensity L) :
    timeDeriv L f β = derivWithin f (Ici 0) β / (flowG L β * chiReal L β) := by
  rw [timeDeriv, derivWithin_flowTime hβ0 hβ]

/-- **The prime is the derivative in `t`.** If `φ` is a local inverse of `t` near `s` (so
`φ(r)` is the intensity at time `r`), then `timeDeriv L f (φ s)` is the derivative of the
function `r ↦ f(φ r)` of the time at `s`. -/
theorem hasDerivAt_comp_of_leftInverse {L : ℕ} {f φ : ℝ → ℝ} {s φ' : ℝ}
    (hφ : HasDerivAt φ φ' s) (hpos : 0 < φ s) (hinv : ∀ᶠ r in 𝓝 s, flowTime L (φ r) = r)
    (hf : DifferentiableAt ℝ f (φ s)) (ht : DifferentiableAt ℝ (flowTime L) (φ s)) :
    HasDerivAt (f ∘ φ) (timeDeriv L f (φ s)) s := by
  have h1 : HasDerivAt (flowTime L ∘ φ) (deriv (flowTime L) (φ s) * φ') s :=
    ht.hasDerivAt.comp s hφ
  have h2 : HasDerivAt (flowTime L ∘ φ) 1 s := (hasDerivAt_id s).congr_of_eventuallyEq hinv
  have hone : deriv (flowTime L) (φ s) * φ' = 1 := h1.unique h2
  have hb : deriv (flowTime L) (φ s) ≠ 0 := left_ne_zero_of_mul_eq_one hone
  have hnhds : Ici (0 : ℝ) ∈ 𝓝 (φ s) := Ici_mem_nhds hpos
  rw [timeDeriv, derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds]
  convert hf.hasDerivAt.comp s hφ using 1
  field_simp
  rw [mul_assoc, hone, mul_one]

/-! ### Finite moments below `β_c`, from the sharpness tail -/

section Moments

namespace Foundations

/-- The event that the cluster of the origin reaches sup-distance `n`. -/
def reachEvent (n : ℕ) : Set (Bond → Bool) := {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖}

theorem mem_reachEvent_zero (ω : Bond → Bool) : ω ∈ reachEvent 0 :=
  ⟨0, Relation.ReflTransGen.refl, by simp⟩

theorem abs_le_of_norm_lt {y : Fin 6 → ℤ} {m : ℕ} (hy : ‖y‖ < (m : ℝ) + 1) (i : Fin 6) :
    |y i| ≤ (m : ℤ) := by
  have h1 : ‖y i‖ ≤ ‖y‖ := norm_le_pi_norm y i
  rw [Int.norm_eq_abs] at h1
  have h2 : ((|y i| : ℤ) : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h3 : |y i| < (m : ℤ) + 1 := by exact_mod_cast h2
  omega

/-- A set inside the sup-ball of radius `m` has at most `(2m+1)⁶` points. -/
theorem encard_le_of_forall_norm_lt {K : Set (Fin 6 → ℤ)} {m : ℕ}
    (hK : ∀ y ∈ K, ‖y‖ < (m : ℝ) + 1) : K.encard ≤ ((2 * m + 1) ^ 6 : ℕ) := by
  have hsub : K ⊆ (Finset.Icc (fun _ : Fin 6 => -(m : ℤ)) (fun _ => (m : ℤ)) :
      Set (Fin 6 → ℤ)) := by
    intro y hy
    rw [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨fun i => neg_le_of_abs_le (abs_le_of_norm_lt (hK y hy) i),
      fun i => le_of_abs_le (abs_le_of_norm_lt (hK y hy) i)⟩
  calc K.encard ≤ _ := Set.encard_le_encard hsub
    _ = ((Finset.Icc (fun _ : Fin 6 => -(m : ℤ)) (fun _ => (m : ℤ))).card : ℕ∞) :=
        Set.encard_coe_eq_coe_finsetCard _
    _ = ((2 * m + 1) ^ 6 : ℕ) := by
        rw [Pi.card_Icc]
        simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 2
        omega

/-- The pointwise bound behind the moment estimates: a cluster functional bounded by `g m` on
clusters inside the sup-ball of radius `m` is bounded by `∑ₙ g n 1(K reaches n)`. -/
theorem le_tsum_indicator_reachEvent (F : (Bond → Bool) → ℝ≥0∞) (g : ℕ → ℝ≥0∞)
    (hg : ∀ n, 1 ≤ g n) (hF : ∀ ω (m : ℕ), (∀ y ∈ cluster ω 0, ‖y‖ < (m : ℝ) + 1) → F ω ≤ g m)
    (ω : Bond → Bool) : F ω ≤ ∑' n, (reachEvent n).indicator (fun _ => g n) ω := by
  classical
  by_cases hb : ∃ n, ω ∉ reachEvent n
  · obtain ⟨m, hm⟩ : ∃ m, Nat.find hb = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h => (h ▸ Nat.find_spec hb) (mem_reachEvent_zero ω)
    have hmem : ω ∈ reachEvent m := by
      by_contra h
      exact Nat.find_min hb (by omega : m < Nat.find hb) h
    have hall : ∀ y ∈ cluster ω 0, ‖y‖ < (m : ℝ) + 1 := by
      intro y hy
      by_contra h
      refine Nat.find_spec hb ⟨y, hy, ?_⟩
      rw [hm]
      push_cast
      exact not_lt.1 h
    calc F ω ≤ g m := hF ω m hall
      _ = (reachEvent m).indicator (fun _ => g m) ω :=
        (Set.indicator_of_mem hmem (fun _ => g m)).symm
      _ ≤ _ := le_tsum (fun n => (reachEvent n).indicator (fun _ => g n) ω) m
  · simp only [not_exists, not_not] at hb
    have htop : ∑' n, (reachEvent n).indicator (fun _ => g n) ω = ⊤ := by
      refine top_le_iff.1 ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero).symm.le.trans ?_)
      exact tsum_le_tsum fun n => by rw [Set.indicator_of_mem (hb n)]; exact hg n
    rw [htop]
    exact le_top

theorem summable_pow_mul_exp {C c : ℝ} (hc : 0 < c) (p : ℕ) :
    Summable fun n : ℕ => C * (2 * n + 1 : ℝ) ^ p * Real.exp (-(c * n)) := by
  have hs : Summable fun n : ℕ => (n : ℝ) ^ p * Real.exp (-c * n) + (n : ℝ) ^ 0 *
      Real.exp (-c * n) :=
    (Real.summable_pow_mul_exp_neg_nat_mul p hc).add (Real.summable_pow_mul_exp_neg_nat_mul 0 hc)
  refine ((hs.mul_left (|C| * 3 ^ p))).of_norm_bounded fun n => ?_
  have hb : (2 * n + 1 : ℝ) ^ p ≤ 3 ^ p * ((n : ℝ) ^ p + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, mul_zero, zero_add, one_pow]
      nlinarith [one_le_pow₀ (n := p) (by norm_num : (1 : ℝ) ≤ 3), pow_nonneg (le_refl (0 : ℝ)) p]
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      calc (2 * n + 1 : ℝ) ^ p ≤ (3 * n) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
        _ = 3 ^ p * (n : ℝ) ^ p := mul_pow _ _ _
        _ ≤ 3 ^ p * ((n : ℝ) ^ p + 1) := by gcongr; linarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * n + 1) ^ p), neg_mul, pow_zero, one_mul]
  calc |C| * (2 * n + 1 : ℝ) ^ p * Real.exp (-(c * n))
      ≤ |C| * (3 ^ p * ((n : ℝ) ^ p + 1)) * Real.exp (-(c * n)) := by gcongr
    _ = _ := by ring

/-- Below `β_c`, a cluster functional bounded by `C (2m+1)^p` on clusters inside the sup-ball
of radius `m` has finite expectation (sharpness, `Z6.Bridge.sharpness_dct2016`). -/
theorem lintegral_lt_top_of_ball_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : (Bond → Bool) → ℝ≥0∞) {C : ℝ} (hC : 1 ≤ C)
    (p : ℕ) (hF : ∀ ω (m : ℕ), (∀ y ∈ cluster ω 0, ‖y‖ < (m : ℝ) + 1) →
      F ω ≤ ENNReal.ofReal (C * (2 * m + 1) ^ p)) :
    ∫⁻ ω, F ω ∂percolationMeasure L β < ⊤ := by
  have hβ' : (β : ℝ≥0∞) < ⨅ (β' : ℝ≥0) (_ : 0 < percolationMeasure L β'
      {ω | (Z6.cluster ω 0).encard = ⊤}), (β' : ℝ≥0∞) := by
    rwa [Bridge.iInf_percolation_eq_rootCriticalIntensity,
      ← Bridge.criticalIntensity_eq_rootCriticalIntensity]
  obtain ⟨c, hc, htail⟩ := (Bridge.sharpness_dct2016 L β hβ').1
  set g : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (C * (2 * n + 1) ^ p)
  have hg : ∀ n, 1 ≤ g n := fun n => by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le hC
      (one_le_pow₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])))
  have hmeas : ∀ n, MeasurableSet (reachEvent n) := Bridge.measurableSet_reach
  have hsum := summable_pow_mul_exp (C := C) hc p
  calc ∫⁻ ω, F ω ∂percolationMeasure L β
      ≤ ∫⁻ ω, ∑' n, (reachEvent n).indicator (fun _ => g n) ω ∂percolationMeasure L β :=
        lintegral_mono (le_tsum_indicator_reachEvent F g hg hF)
    _ = ∑' n, g n * percolationMeasure L β (reachEvent n) := by
        rw [lintegral_tsum fun n => (measurable_const.indicator (hmeas n)).aemeasurable]
        exact tsum_congr fun n => lintegral_indicator_const (hmeas n) _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * (2 * n + 1) ^ p * Real.exp (-(c * n))) := by
        refine tsum_le_tsum fun n => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
        gcongr
        exact htail n
    _ = ENNReal.ofReal (∑' n : ℕ, C * (2 * n + 1) ^ p * Real.exp (-(c * n))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

end Foundations

open Foundations

/-- Below `β_c` every volume moment `𝔼|K|^k` is finite. -/
theorem lintegral_encard_pow_lt_top {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) :
    ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β < ⊤ := by
  refine lintegral_lt_top_of_ball_bound hβ _ le_rfl (6 * k) fun ω m hm => ?_
  have h := encard_le_of_forall_norm_lt hm
  have h' : ((cluster ω 0).encard : ℝ≥0∞) ≤ (((2 * m + 1) ^ 6 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast ENat.toENNReal_le.2 h
  calc ((cluster ω 0).encard : ℝ≥0∞) ^ k ≤ (((2 * m + 1) ^ 6 : ℕ) : ℝ≥0∞) ^ k := by gcongr
    _ = ENNReal.ofReal (1 * (2 * m + 1) ^ (6 * k)) := by
        rw [one_mul, pow_mul, ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast]
        norm_num

theorem volumeSecondMoment_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeSecondMoment L β < ⊤ :=
  lintegral_encard_pow_lt_top hβ 2

/-- Below `β_c` the spatial second moment is finite. -/
theorem spatialSecondMoment_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    spatialSecondMoment L β < ⊤ := by
  refine lintegral_lt_top_of_ball_bound hβ _ (by norm_num : (1 : ℝ) ≤ 6) 8 fun ω m hm => ?_
  have hpt : ∀ x : cluster ω 0, ENNReal.ofReal (∑ i, (((x : Fin 6 → ℤ) i : ℤ) : ℝ) ^ 2) ≤
      ENNReal.ofReal (6 * (2 * m + 1) ^ 2) := fun x => by
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ i, (((x : Fin 6 → ℤ) i : ℤ) : ℝ) ^ 2 ≤ ∑ _i : Fin 6, ((2 * m + 1 : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := abs_le_of_norm_lt (hm x x.2) i
          have h' : |(((x : Fin 6 → ℤ) i : ℤ) : ℝ)| ≤ 2 * m + 1 := by
            have : ((|(x : Fin 6 → ℤ) i| : ℤ) : ℝ) ≤ (m : ℤ) := by exact_mod_cast h
            push_cast at this
            linarith
          exact sq_le_sq' (abs_le.1 h').1 (abs_le.1 h').2
      _ = 6 * (2 * m + 1) ^ 2 := by simp
  have henc : ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * m + 1) ^ 6) := by
    have h := ENat.toENNReal_le.2 (encard_le_of_forall_norm_lt hm)
    refine h.trans_eq ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    norm_num
  calc ∑' x : cluster ω 0, ENNReal.ofReal (∑ i, (((x : Fin 6 → ℤ) i : ℤ) : ℝ) ^ 2)
      ≤ ∑' _x : cluster ω 0, ENNReal.ofReal (6 * (2 * m + 1) ^ 2) := tsum_le_tsum hpt
    _ = ((cluster ω 0).encard : ℝ≥0∞) * ENNReal.ofReal (6 * (2 * m + 1) ^ 2) :=
        ENNReal.tsum_set_const _ _
    _ ≤ ENNReal.ofReal ((2 * m + 1) ^ 6) * ENNReal.ofReal (6 * (2 * m + 1) ^ 2) := by gcongr
    _ = ENNReal.ofReal (6 * (2 * m + 1) ^ 8) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        ring_nf

end Moments

/-! ### `ζ`, `V`, `S` on the carrier -/

section Positivity

theorem one_le_encard_cluster (ω : Bond → Bool) : (1 : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) := by
  have h : 1 ≤ (cluster ω 0).encard :=
    Set.one_le_encard_iff_nonempty.2 ⟨0, Relation.ReflTransGen.refl⟩
  exact_mod_cast ENat.toENNReal_le.2 h

/-- `χ ≤ 𝔼|K|²`. -/
theorem susceptibility_le_volumeSecondMoment (L : ℕ) (β : ℝ≥0) :
    susceptibility L β ≤ volumeSecondMoment L β :=
  lintegral_mono fun ω => le_self_pow₀ (one_le_encard_cluster ω) two_ne_zero

theorem one_le_zetaReal {L : ℕ} {β : ℝ} (hβ : ENNReal.ofReal β < criticalIntensity L) :
    1 ≤ zetaReal L β := by
  rw [zetaReal, one_le_div (chiReal_pos hβ)]
  exact ENNReal.toReal_mono (volumeSecondMoment_lt_top hβ).ne
    (susceptibility_le_volumeSecondMoment L _)

theorem flowV_pos {L : ℕ} {β : ℝ} (hβ : ENNReal.ofReal β < criticalIntensity L) :
    0 < flowV L β :=
  div_pos (zero_lt_one.trans_le (one_le_zetaReal hβ)) (pow_pos (chiReal_pos hβ) 2)

theorem flowS_nonneg (L : ℕ) (β : ℝ) : 0 ≤ flowS L β := by
  unfold flowS xiSqReal chiReal
  positivity

namespace Foundations

/-- The unit vector `e₁` and the bond joining `0` and `e₁`. -/
def unitBond : Bond :=
  ⟨s(0, Pi.single 0 1), Sym2.mk_isDiag_iff.not.mpr fun h => by
    simpa using congrFun h 0⟩

theorem interaction_single_pos {L : ℕ} (hL : 1 ≤ L) :
    0 < interaction L (Pi.single 0 1) := by
  have hc : (Pi.single 0 1 : Fin 6 → ℤ) ≠ 0 ∧ ∀ i, |(Pi.single 0 1 : Fin 6 → ℤ) i| ≤ (L : ℤ) :=
    ⟨fun h => by simpa using congrFun h 0, fun i => by
      rcases eq_or_ne i 0 with rfl | hi
      · simpa using hL
      · simp [hi]⟩
  unfold interaction
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  have : 1 < (2 * L + 1) ^ 6 := Nat.one_lt_pow (by norm_num) (by omega)
  have h' : 0 < (2 * L + 1) ^ 6 - 1 := by omega
  positivity

/-- For `β > 0` and `L ≥ 1` the bond joining `0` and `e₁` is open with positive probability. -/
theorem percolationMeasure_unitBond_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β) :
    0 < percolationMeasure L β {ω | ω unitBond = true} := by
  have hmeas : MeasurableSet ({true} : Set Bool) := measurableSet_singleton true
  have hpre : {ω : Bond → Bool | ω unitBond = true} = (fun ω => ω unitBond) ⁻¹' {true} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply unitBond) hmeas, percolationMeasure,
    Measure.infinitePi_map_eval, ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ hmeas
      rfl (by simp)]
  have hJ := interaction_single_pos hL
  have hpos : 0 < 1 - Real.exp (-((β : ℝ) * interaction L (Pi.single 0 1 - 0))) := by
    rw [sub_zero, sub_pos, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
    exact mul_pos (NNReal.coe_pos.2 hβ) hJ
  rw [ENNReal.coe_pos, ← NNReal.coe_pos, unitInterval.coe_toNNReal]
  exact hpos

end Foundations

open Foundations

/-- For `β > 0` and `L ≥ 1`, the spatial second moment is positive. -/
theorem spatialSecondMoment_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β) :
    0 < spatialSecondMoment L β := by
  have hmeas : MeasurableSet {ω : Bond → Bool | ω unitBond = true} :=
    measurableSet_eq_fun (measurable_pi_apply unitBond) measurable_const
  refine (percolationMeasure_unitBond_pos hL hβ).trans_le ?_
  rw [← lintegral_indicator_one hmeas]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω unitBond = true
  · rw [Set.indicator_of_mem hω]
    have hmem : (Pi.single 0 1 : Fin 6 → ℤ) ∈ cluster ω 0 :=
      Relation.ReflTransGen.single ⟨fun h => by simpa using congrFun h 0, hω⟩
    refine le_trans ?_ (le_tsum (fun x : cluster ω 0 =>
      ENNReal.ofReal (∑ i, (((x : Fin 6 → ℤ) i : ℤ) : ℝ) ^ 2)) ⟨_, hmem⟩)
    simp [Pi.single_apply]
  · rw [Set.indicator_of_notMem hω]
    exact zero_le

theorem flowS_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ} (hβ0 : 0 < β)
    (hβ : ENNReal.ofReal β < criticalIntensity L) : 0 < flowS L β := by
  have h1 : 0 < (spatialSecondMoment L β.toNNReal).toReal :=
    ENNReal.toReal_pos (spatialSecondMoment_pos hL (Real.toNNReal_pos.2 hβ0)).ne'
      (spatialSecondMoment_lt_top hβ).ne
  exact div_pos (div_pos h1 (chiReal_pos hβ)) (chiReal_pos hβ)

theorem flowLambda_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ} (hβ0 : 0 < β)
    (hβ : ENNReal.ofReal β < criticalIntensity L) : 0 < flowLambda L β := by
  unfold flowLambda continuumC4
  have := flowV_pos hβ
  have := flowS_pos hL hβ0 hβ
  have := Real.pi_pos
  positivity

end Positivity

/-- `χ` is nondecreasing in `β`. -/
theorem susceptibility_mono (L : ℕ) {β β' : ℝ≥0} (h : β ≤ β') :
    susceptibility L β ≤ susceptibility L β' := by
  rw [Bridge.susceptibility_eq_chi, Bridge.susceptibility_eq_chi]
  exact PercLib.Percolation.Bond.chi_mono
    (fun e => PercLib.Percolation.Bond.intensityProfile_mono _ h e) 0

/-- `G ≥ 0` on the carrier (`χ` is nondecreasing). -/
theorem flowG_nonneg {L : ℕ} {β : ℝ} (hβ : ENNReal.ofReal β < criticalIntensity L) :
    0 ≤ flowG L β := by
  set U : Set ℝ := {b | ENNReal.ofReal b < criticalIntensity L}
  have hU : U ∈ 𝓝 β :=
    (ENNReal.continuous_ofReal.tendsto β).eventually (gt_mem_nhds hβ)
  have hmono : MonotoneOn (chiReal L) (Ici 0 ∩ U) := fun a ha b hb hab =>
    ENNReal.toReal_mono (susceptibility_lt_top hb.2).ne
      (susceptibility_mono L (Real.toNNReal_le_toNNReal hab))
  rw [flowG, ← derivWithin_inter hU]
  exact div_nonneg hmono.derivWithin_nonneg (sq_nonneg _)

/-- At `β = 0` the definitions use one-sided intensity derivatives. -/
theorem flow_variables (L : ℕ) {β : ℝ≥0} (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    susceptibility L β < ⊤ ∧ volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
    flowTime L β = Real.log (susceptibility L β).toReal ∧
    flowG L β = deriv (fun b : ℝ => (susceptibility L b.toNNReal).toReal) β /
      (susceptibility L β).toReal ^ 2 ∧
    flowV L β = (volumeSecondMoment L β).toReal / (susceptibility L β).toReal /
      (susceptibility L β).toReal ^ 2 ∧
    flowS L β = (spatialSecondMoment L β).toReal / (susceptibility L β).toReal /
      (susceptibility L β).toReal ∧
    flowLambda L β = 9 / (2 * Real.pi ^ 3) * (flowV L β ^ 2 / flowS L β ^ 3) ∧
    flowB L β = Real.sqrt (flowV L β) / flowG L β ∧
    gRate L β = deriv (fun b => Real.log (flowG L b)) β / (flowG L β * chiReal L β) ∧
    vRate L β = deriv (fun b => Real.log (flowV L b)) β / (flowG L β * chiReal L β) ∧
    uRate L β = deriv (fun b => Real.log (flowS L b)) β / (flowG L β * chiReal L β) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβ0' : (0 : ℝ) < β := NNReal.coe_pos.2 hβ0
  have hn : Ici (0 : ℝ) ∈ 𝓝 (β : ℝ) := Ici_mem_nhds hβ0'
  refine ⟨susceptibility_lt_top hβ, volumeSecondMoment_lt_top hβ, spatialSecondMoment_lt_top hβ,
    flowTime_coe L β, flowG_coe L hβ0, flowV_coe L β, flowS_coe L β, rfl, rfl, ?_, ?_, ?_⟩ <;>
  rw [← derivWithin_of_mem_nhds hn] <;>
  exact timeDeriv_eq _ hβ0'.le hβ'

end Z6

end
