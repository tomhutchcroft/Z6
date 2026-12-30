module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
import all Z6.Proofs.PhasedCycleHighDerivativeMomentBounds
import all Z6.Proofs.PhasedCycleHighDerivativeMomentBoundsAux
public import Z6.Proofs.CycleGeneratorChordBoundAux
import all Z6.Proofs.CycleGeneratorChordBoundAux
import all Z6.Proofs.GenuineGraphLeafSumsAndTruncation
import Z6.Proofs.DecoratedCycleFourMarkCapAndTailAux3
import Z6.Proofs.TwoSeededCycleSwitching
import Z6.Assembly.SwitchingLemma
import Z6.Assembly.ResolvedTwoContactMassAndMarginal
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Assembly.SigmaTransformEqRayleigh
import Z6.Assembly.SpatialMomentFlow
import all Z6.Proofs.SpatialCycleNormalizedCurvatureEquation
import all Z6.Proofs.CycleRayleighRateCurvature
import all Z6.Proofs.NormalizedSpatialPathDeficitEquation
import Z6.Proofs.PhasedCycleLaplacianBeta
import Z6.Combinatorics.PivotalOrder
import all Z6.Proofs.CycleGeneratorChordBound
import Z6.Proofs.CycleGeneratorRootResidualBoundAux
import Z6.Proofs.PairNormalizedContactMomentAux
import Z6.Proofs.JoiningPairVolumeMoment
public import Z6.Proofs.MarkedCycleGeneratorWithRemainderAux

/-! High derivative estimates using local coarse-history moments. -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2713.FixedRankSpatialCycleLawsOnHistory

open Auxiliary1317 Auxiliary367

private theorem aux16_pair_fourth (M c₀ C₃ : ℝ) (hc₀ : 0 < c₀) :
    ∃ H ≥ (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0}, 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 1 / 2 ≤ (β : ℝ) →
      c₀ ≤ flowG L β → flowB L β ≤ M →
      (volumeMoment L β 3).toReal / (chiReal L β * zetaReal L β ^ 2) ≤ C₃ →
      pair L β (fun A B => Y L (s L β) A B ^ 4) ≤ ENNReal.ofReal H ∧
      pair L β (fun A B => 2 * (1 + 3 * Y L (s L β) A B ^ 4)) ≤ ENNReal.ofReal H := by
  obtain ⟨K,hK,hscore⟩ := Auxiliary1205.pair_score 2 (by decide)
  let D := 1 + |C₃|
  let B := 1 + |M|
  let D₄ := K * D * B ^ 4 / c₀
  have hD : 0 < D := by dsimp [D]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hD₄ : 0 ≤ D₄ := by dsimp [D₄]; positivity
  refine ⟨(1+3*D₄)*2, by positivity, ?_⟩
  intro L β hL hb hβ hG hV hvol
  have hg := hc₀.trans_le hG
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hζ := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb))
  have hbnd : flowB L β ≤ B := hV.trans ((le_abs_self _).trans (by dsimp [B]; linarith))
  have hscale : zetaReal L β ≤ (B * (flowG L β * chiReal L β))^2 := by
    unfold flowB flowV at hbnd
    rw [Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le, div_le_iff₀ hg, div_le_iff₀ hχ, mul_assoc] at hbnd
    exact (Real.sqrt_le_iff.mp hbnd).2
  have he (A C : Finset (Fin 6 → ℤ)) : ENNReal.ofReal (Auxiliary1205.Y L β A C) =
      Y L (s L β) A C := by
    unfold Auxiliary1205.Y Y s
    rw [ENNReal.ofReal_div_of_pos (mul_pos hg hχ), ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL A C))]
  have hrate := Auxiliary1205.rate_moment hL hb hg hB hK hD hscale 2 (hscore hL hβ hb)
    (hvol.trans ((le_abs_self _).trans (by dsimp [D]; linarith)))
  simp only [Nat.reduceMul, he] at hrate
  rw [Auxiliary1457.shape_pair_eq hb (fun A C => Y L (s L β) A C ^ 4)] at hrate
  have hχeq : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hrate' : pair L β (fun A C => Y L (s L β) A C ^ 4) ≤ ENNReal.ofReal D₄ := by
    rw [pair_eq]
    refine (ENNReal.div_le_div_right hrate _).trans ?_
    rw [hχeq, ← ENNReal.ofReal_pow hχ.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (K * D * B ^ 4) / flowG L β := by field_simp
      _ ≤ D₄ := div_le_div_of_nonneg_left (by positivity) hc₀ hG
  refine ⟨hrate'.trans (ENNReal.ofReal_le_ofReal (by linarith only [hD₄])), ?_⟩
  simp_rw [mul_comm (2 : ℝ≥0∞), mul_comm (3 : ℝ≥0∞)]
  rw [pair_mul _ (by finiteness), pair_add hb, pair_mul _ (by finiteness)]
  have hN : pair L β (fun _ _ => 1) ≤ 1 := by
    rw [pair_eq]
    exact Auxiliary2963.pair_one_le hL hb
  have hh := mul_le_mul' (add_le_add hN (mul_le_mul' hrate' (le_refl 3))) (le_refl 2)
  refine hh.trans_eq ?_
  rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul hD₄, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

private theorem aux16_switch {L r m : ℕ} [NeZero r] {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ₀ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hr : 2 ≤ r) : Sw L β m r := by
  intro i hi k hk
  have h := two_seeded_cycle_switching_of_inputs
    (fun _ hL _ hβ₀ hb => switching_lemma hL hβ₀ hb)
    resolved_two_contact_mass_and_marginal
    (fun _ _ _ hc => pivotal_path_order hc)
    L hL β hβ₀ hb r hr i hi
    (fun _ A B v y _ _ => charge L β m A B v y)
    (by intros; exact measurable_const) k 0 (Fin.zero_le _) hk
  have hg := Auxiliary243.flowG_pos hL hb
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hn := div_pos (mul_pos hg hχ)
    (Auxiliary529.switchingFactor_pos L β hL (NNReal.coe_pos.mpr hβ₀))
  unfold switchingFactor at hn
  simp only [ENNReal.ofReal_inv_of_pos (pow_pos hn (r-2))] at h
  exact h

/-- The coarse moments are enough for the high directional derivatives of the
phase and of its merge remainder at each point of the history. -/
theorem aux16_pointwise_derivatives (m R : ℕ) (M c₀ : ℝ) (hc₀ : 0 < c₀)
    (Cmom Cpiv : ℕ → ℝ) :
    ∃ C > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0}, 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β : ℝ) →
      c₀ ≤ flowG L β → flowB L β ≤ M → 0 < flowLambda L β → flowLambda L β ≤ 1 →
      (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) →
      (∀ k : ℕ, 1 ≤ k → k ≤ max 3 (R*4+2) →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ Cmom k) →
      (∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ (R*4))
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv (R*4) * zetaReal L β ^ (((R*4 : ℕ) : ℝ) / 2)) *
          susceptibility L β * (1 + volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (R*4+1))) ^ (1/2 : ℝ)) →
      twoPointMoment L β (2*(2*m+1)) + sigmaMoment L β (2*(2*m+1)) ≤
        Cmom (2*m+1) * corrLength L β ^ (2*(2*m+1)) →
      ∀ r [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
      let phase (b : ℝ) (w : EuclideanSpace ℝ (Fin 6)) := phasedCycleSum L b.toNNReal r i w
      let rs := fun (w : EuclideanSpace ℝ (Fin 6)) =>
        markRayleigh L β (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle))
      let err := fun w => derivWithin (fun b => phase b w) (Ici 0) (β : ℝ) -
        ((2 * flowG L β * chiReal L β : ℝ) * rs w * phase β w +
          ((i.val : ℝ) + 1) * phasedCycleSum L β (r+1) i.succ w +
          ((r : ℝ) - i.val + 1) * phasedCycleSum L β (r+1) i.castSucc w)
      ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ * corrLength L β ≤ 1 →
        ContDiffAt ℝ (m : WithTop ℕ∞) (phase β) w ∧
        ContDiffAt ℝ (m : WithTop ℕ∞) err w ∧
        ∀ e : Fin 6,
          let line := fun u : ℝ => w + u • EuclideanSpace.single e (1 : ℝ)
          ‖iteratedDeriv m (phase β ∘ line) 0‖ +
            ‖iteratedDeriv m (err ∘ line) 0‖ / (flowG L β * chiReal L β) ≤
            C * corrLength L β ^ m * cycleUnitU L β r * flowLambda L β ^ (-2 : ℝ) := by
  obtain ⟨H₄,hH,hpair⟩ := aux16_pair_fourth M c₀ (Cmom 3) hc₀
  let V := 1 + |Cmom (R*4+2)|
  let Cs := Cmom (2*m+1)
  let A := 1 + |Cs|
  let B := pivC R M (Cpiv (R*4)) V
  let D := totalC m R A B H₄
  have hv : 0 < V := by unfold V; positivity
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B pivC; positivity
  have hAD : A ≤ D := by unfold D totalC; exact le_add_of_nonneg_right (by unfold fac; positivity)
  have hD := hA.trans_le hAD
  refine ⟨factorC m R D * D / c₀^2, by positivity [factorC_pos m R hD], ?_⟩
  intro L β hL hb hβ hg₀ hBM hd hd1 hj hvol hp hsp
  have hg := hc₀.trans_le hg₀
  have hx : 0 < (β : ℝ) := by linarith
  have hb0 := NNReal.coe_pos.mp hx
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hξ := Auxiliary92.corrLength_pos hL hx hb
  have hmean := (moment_generator hL hb).2.1
  have hσ₀ := Auxiliary103.sigma_nonneg hL hb hg hmean
  have hg1 := Auxiliary103.flowG_le_one hL hb hg hmean
  let p := 2*(2*m+1)
  have h₁ : 0 ≤ twoPointMoment L β p := tsum_nonneg fun z =>
    mul_nonneg (by positivity) (normalizedTwoPoint_nonneg _ _ _)
  have h₂ : 0 ≤ sigmaMoment L β p := tsum_nonneg fun z => mul_nonneg (by positivity) (hσ₀ _)
  have h₃ := hsp.trans (mul_le_mul_of_nonneg_right (le_abs_self Cs) (by positivity))
  have hτ : ∑' z, ENNReal.ofReal (normalizedTwoPoint L β z) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L β)
      (summable_normalizedTwoPoint hb), tsum_normalizedTwoPoint hb, ENNReal.ofReal_one]
  obtain ⟨hμ,hσ,_⟩ := spatial_moment_flow hL hb0 hb p
  have hu := W_bound hξ (abs_nonneg Cs) (m := m) (by unfold p; omega)
    (normalizedTwoPoint_nonneg L β) hτ hμ ((le_add_of_nonneg_right h₂).trans h₃)
  have hu' := W_bound hξ (abs_nonneg Cs) (m := m*4) (by unfold p; omega)
    (normalizedTwoPoint_nonneg L β) hτ hμ ((le_add_of_nonneg_right h₂).trans h₃)
  have hs := W_bound hξ (abs_nonneg Cs) (m := m) (by unfold p; omega)
    hσ₀ (Auxiliary103.sigma_mass hL hb hg hmean) hσ ((le_add_of_nonneg_left h₁).trans h₃)
  have hζ := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb))
  have hVV : Cmom (R*4+2) ≤ V := by unfold V; linarith only [le_abs_self (Cmom (R*4+2))]
  have hz := (Auxiliary1005.zbound hb hζ rfl (R*4)).trans_le (show _ ≤ ENNReal.ofReal V by
    rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hb]
    simp only [show R*4+2-1 = R*4+1 by omega]
    exact ENNReal.ofReal_le_ofReal
      ((hvol (R*4+2) (by omega) (le_max_right _ _)).trans hVV))
  have hsw := Auxiliary529.switchingFactor_pos L β hL hx
  have hn : 0 < clockScale L β := by unfold clockScale; positivity
  have ha : Ready L β m R D := by
    refine ⟨hL,hb,hb0,hg,hg1,hχ,hξ,hd,hd1,hj,hD,?_,?_,hσ₀,?_⟩
    · exact hu.trans (ENNReal.ofReal_le_ofReal hAD)
    · exact hs.trans (ENNReal.ofReal_le_ofReal hAD)
    · intro r inst hr i k hk
      exact combined hA hB hH hb hg hg1 hn hξ hj
        (hpair hL hb hβ hg₀ hBM (hvol 3 (by decide) (le_max_left _ _))).2
        (single_le hL hb hg (by positivity) fun U x _ => cost_off hb hA.le hB hu' U x
          (piv_est hv hb hβ hg hsw hn hBM hp hz U x)) hr i k hk
  have hid : IdRay L β := fun θ => by
    obtain ⟨_,h₁,h₂⟩ := sigma_transform_eq_rayleigh hb θ
    exact h₁.trans h₂
  have hsmall := (mul_le_of_le_one_right hc₀.le (Real.rpow_le_one hd.le hd1 (by norm_num : 0 ≤ (0.287 : ℝ)))).trans hg₀
  intro r inst hr hrR i hi phase rs err w hw
  obtain ⟨he,hh,hdiff⟩ := estimate ha hrR (aux16_switch (m := m) hL hb0 hb hr) hid i hi w hw
  have eq : err = remF L β i := by
    funext x
    dsimp only [err,rs,phase]
    rw [(hdiff x).derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)]
    simp only [Dβ,remF,Q,H,Complex.real_smul,Real.toNNReal_coe,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_natCast]
    unfold Auxiliary543.freq
    ring
  have eq' : phase β = H L β i := by simp [phase,H]
  rw [eq,eq']
  refine ⟨hh.hd, he.hd, fun e => ?_⟩
  intro line
  rw [add_comm]
  exact (add_le_add
    (div_le_div_of_nonneg_right (he.bd e m le_rfl) (mul_pos hg hχ).le)
    (hh.bd e m le_rfl)).trans (finish ha r hc₀ hsmall)

private theorem aux16_rayleigh_curvature {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < (β : ℝ)) :
    (∀ e, ContDiffAt ℝ 2 (Auxiliary565.axis L β e) 0) ∧
      -(∑ e, iteratedDeriv 2 (Auxiliary565.axis L β e) 0) = xiSqReal L β * (1 + uRate L β) := by
  obtain ⟨hσ, hσw, hσmass, hmoment⟩ := moment_data hL hb₀ hb
  have hφ (θ : UnitAddTorus (Fin 6)) : 0 < phi L β θ := by
    have h := phi_bounds_of_inputs (fun _ _ hb φ => fourier_mark_norm hb φ) hL hb θ
    exact h.2.2.1.trans_le h.2.2.2
  have hRayleigh (θ : UnitAddTorus (Fin 6)) :
      (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re =
        (markRayleigh L β θ).re * phi L β θ := by
    have h := sigma_transform_eq_rayleigh hb θ
    rw [h.2.1, h.2.2, Complex.mul_re]
    simp
  let φ (e : Fin 6) (u : ℝ) := phi L β (physicalAxis e u)
  let ω (e : Fin 6) (u : ℝ) := (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (physicalAxis e u)).re
  let r (e : Fin 6) (u : ℝ) := (markRayleigh L β (physicalAxis e u)).re
  have hμw : Summable (fun z => (1 + ‖latticeEuclid z‖ ^ 2) * normalizedTwoPoint L β z) := by
    have h := (ENNReal.summable_toReal (weighted_twoPoint_lt_top hb).ne).div_const (chiReal L β)
    have hw (z : Fin 6 → ℤ) : (momentWeight z).toReal = 1 + ‖latticeEuclid z‖ ^ 2 :=
      ENNReal.toReal_ofReal (by positivity)
    simpa only [ENNReal.toReal_mul, hw, normalizedTwoPoint, mul_div_assoc] using h
  have hμ₂ : (∑' z, ‖latticeEuclid z‖ ^ 2 * normalizedTwoPoint L β z) = xiSqReal L β := by
    rw [xiSqReal, Real.toNNReal_coe, spatial_moment_real]
    simp_rw [normalizedTwoPoint, ← mul_div_assoc]
    rw [tsum_div_const]
  obtain ⟨hω, hω₂⟩ := axis_data (sigmaLaw L β) hσ hσw
  obtain ⟨hφdata, hφ₂⟩ := axis_data (normalizedTwoPoint L β) (normalizedTwoPoint_nonneg L β) hμw
  change (∀ e, ContDiff ℝ 2 (φ e) ∧ φ e 0 = _ ∧ deriv (φ e) 0 = 0) at hφdata
  change (∑ e, iteratedDeriv 2 (φ e) 0) = _ at hφ₂
  change (∀ e, ContDiff ℝ 2 (ω e) ∧ ω e 0 = _ ∧ deriv (ω e) 0 = 0) at hω
  change (∑ e, iteratedDeriv 2 (ω e) 0) = -sigmaMoment L β 2 at hω₂
  have haxis (e : Fin 6) := ratio_curvature (hω e).1 (hφdata e).1
    (r := r e) (fun u => hRayleigh (physicalAxis e u)) (fun u => (hφ (physicalAxis e u)).ne')
    ((hω e).2.1.trans hσmass) ((hφdata e).2.1.trans (tsum_normalizedTwoPoint hb)) (hφdata e).2.2
  refine ⟨fun e => (haxis e).1, ?_⟩
  change -(∑ e, iteratedDeriv 2 (r e) 0) = _
  simp_rw [fun e => (haxis e).2]
  rw [Finset.sum_sub_distrib, hω₂, hφ₂, hμ₂]
  linarith only [hmoment]

/-- The uncentered spatial hierarchy at a positive subcritical intensity. Its source is the
physical-frequency Laplacian of the merge remainder. -/
theorem aux16_spatial_equation {L r : ℕ} [NeZero r] {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hb₀ : 0 < β)
    (hr : 2 ≤ r) (i : Fin r) (hi : i ≠ 0)
    (hh : ContDiffAt ℝ 2 (phasedCycleSum L β r i) 0)
    (hn : ContDiffAt ℝ 2 (phasedCycleSum L β (r+1) i.succ) 0)
    (hk : ContDiffAt ℝ 2 (phasedCycleSum L β (r+1) i.castSucc) 0) :
    let phase (b : ℝ) := phasedCycleSum L b.toNNReal r i
    let E (w : EuclideanSpace ℝ (Fin 6)) :=
      derivWithin (fun b => phase b w) (Ici 0) (β : ℝ) -
        ((2 * flowG L β * chiReal L β : ℝ) * markRayleigh L β
          (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)) * phasedCycleSum L β r i w +
          (((i.val : ℝ) + 1 : ℝ) : ℂ) * phasedCycleSum L β (r+1) i.succ w +
          (((r : ℝ) - i.val + 1 : ℝ) : ℂ) * phasedCycleSum L β (r+1) i.castSucc w)
    ContDiffAt ℝ 2 E 0 →
    let X (n : ℕ) [NeZero n] (j : Fin n) (b : ℝ) := spatialCycleCoeff L b.toNNReal n j
    DifferentiableAt ℝ (X r i) (β : ℝ) ∧
      timeDeriv L (X r i) β +
          ((r : ℝ) + ((r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / flowLambda L β) +
            uRate L β) * spatialCycleCoeff L β r i -
          (((i.val : ℝ) + 1) * spatialCycleCoeff L β (r+1) i.succ +
            ((r : ℝ) - i.val + 1) * spatialCycleCoeff L β (r+1) i.castSucc +
            2 * (1 + uRate L β) * normalizedCycleSum L β r (markVector [0, i])) =
        -(Laplacian.laplacian E 0).re /
          (flowG L β * chiReal L β * cycleUnitU L β r * xiSqReal L β) := by
  intro phase E hE X
  have hx := NNReal.coe_pos.mpr hb₀
  have hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hg := mul_pos (Auxiliary243.flowG_pos hL hb) (chiReal_pos hβ)
  have hu : 0 < cycleUnitU L β r :=
    mul_pos (mul_pos (chiReal_pos hβ) (pow_pos hg _)) (flowLambda_pos hL hx hβ)
  have hξ := Auxiliary92.corrLength_pos hL hx hb
  have hz : 0 < xiSqReal L β := by rw [← corrLength_sq]; exact sq_pos_of_pos hξ
  obtain ⟨hdphase, hlap, _⟩ := phased_cycle_laplacian_beta_of_inputs
    (fun _ hL _ hb => subcritical_uniform_integrability hL hb) box_truncation
    L hL β hb₀ hb r hr i hi
  obtain ⟨ha, hs⟩ := aux16_rayleigh_curvature hL hb hx
  exact Auxiliary2977.SpatialCycleNormalizedCurvatureEquation.point hL hb hx hr i hg hu hz ha hs
    (Auxiliary2977.SpatialCycleNormalizedCurvatureEquation.phase_zero hL hb (Auxiliary2972.cycle_finite hb _) hu) hh hn hk E (fun _ => rfl)
    hdphase hlap hE

-- The pair moment uses the two attachment marginals, with the volume power
-- bounded by the selected local volume moment.
private theorem aux16_pair_volume {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hη : eta1 L β ≤ 1)
    (k : ℕ) {V : ℝ}
    (hvol : (volumeMoment L β (2*k+1)).toReal / (chiReal L β * zetaReal L β ^ (2*k)) ≤ V) :
    let C := (2 * (1 + 1) : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal V ^ (1 / 2 : ℝ)
    pairs L β (fun A B => Z (zetaReal L β) A ^ k + Z (zetaReal L β) B ^ k) ≤ C+C := by
  intro C
  have hG := Auxiliary243.flowG_pos hL hb
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hζ := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb))
  obtain ⟨_, hm, ha, hb', _⟩ := moment_generator hL hb
  let F := fun A => Z (zetaReal L β) A ^ k
  have hv := (Auxiliary84.attachment_marginal_bounds hb hG hL hm).2 F
  have hV : volumeBiased L β (fun A => F A ^ 2) ≤ ENNReal.ofReal V := by
    simp only [F, ← pow_mul, mul_comm k 2, Auxiliary367.Z, Auxiliary367.size]
    rw [Auxiliary253.volumeBiased_Z_eq hb (2*k), Auxiliary2967.volumeBiased_normalizedVolume_pow hb]
    simpa only [Nat.add_sub_cancel] using ENNReal.ofReal_le_ofReal hvol
  have hN := (ENNReal.ofReal_pos.mpr (mul_pos hG (sq_pos_of_pos hχ))).ne'
  change Auxiliary415.pairNum L β (fun A B => F A + F B) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ _
  rw [Auxiliary415.pairNum_add hb (fun A _ => F A) (fun _ B => F B), ENNReal.add_div]
  unfold Auxiliary415.pairNum
  rw [ha F, hb' F (Auxiliary416.Z_shift_inv _ _),
    Auxiliary416.mul_div_cancel_left_ennreal _ hN ENNReal.ofReal_ne_top]
  suffices ∀ x : ℝ≥0∞, x ≤ (2 * (1 + eta1 L β)) ^ (1 / 2 : ℝ) *
      volumeBiased L β (fun A => F A ^ 2) ^ (1 / 2 : ℝ) → x ≤ C from
    add_le_add (this _ hv) (this _ hv)
  intro x hx
  exact hx.trans (mul_le_mul'
    (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (add_le_add le_rfl hη)) (by norm_num))
    (ENNReal.rpow_le_rpow hV (by norm_num)))

private theorem aux16_chord_cutoff {L r : ℕ} [NeZero r] {β : ℝ≥0}
    (hr : 2 ≤ r) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hn : 0 < clockScale L β)
    (b : Bool) {P C D c j : ℝ} (hP : 0 < P) (hC : 0 < C) (hD : 0 < D) (hc : 0 < c)
    (hj : 0 < j) (hj1 : j ≤ 1) (hG : c * j ≤ flowG L β)
    {m : ℕ} (hm : 3 ≤ alpha r * m)
    (hp : pairSq L β ≤ ENNReal.ofReal (P * j ^ (1 + 1/250 : ℝ)))
    (hy : pairs L β (fun A B => Y L (s L β) A B ^ 4) ≤ ENNReal.ofReal D)
    (hz : pairs L β (fun A B => Z (zetaReal L β) A ^ ((r+m)*2) +
      Z (zetaReal L β) B ^ ((r+m)*2)) ≤ ENNReal.ofReal C)
    (hs : singlePow L β ((r+m)*2) ≤ ENNReal.ofReal (C / flowG L β)) :
    moment L β r b < ⊤ ∧
      2 * j⁻¹ * (moment L β r b).toReal ≤ bound r P C D c * j ^ (kappa / 16) := by
  let R := ENNReal.ofReal (j ^ (-alpha r))
  have ha : 0 < alpha r := by unfold alpha kappa; positivity
  have hR : 1 ≤ R :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj1 (neg_nonpos.mpr ha.le))
  have ht : 1 ≤ R ^ m * ENNReal.ofReal (j ^ 3) := by
    unfold R
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.one_le_ofReal, ← Real.rpow_mul_natCast hj.le, ← Real.rpow_natCast, ← Real.rpow_add hj]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj1 (by norm_num; linarith)
  have hRr : R^r = ENNReal.ofReal (j ^ (-(r : ℝ) * alpha r)) := by
    unfold R
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast hj.le,
      show -alpha r * (r : ℝ) = -(r : ℝ) * alpha r by ring]
  obtain ⟨_, hfin, _, _, hbound⟩ := scalar hP hC hD hc hj hj1 hG _ _ hp
    ((estimate hb ((mul_pos hc hj).trans_le hG) hn hr b R _ hR m ht
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).trans (by
        rw [hRr, pair_eq, pair_eq]
        exact mul_le_mul_left (add_le_add (add_le_add le_rfl (mul_le_mul_left
          (add_le_add hz (mul_le_mul_left hy _)) _)) (mul_le_mul_left hs _)) _))
  exact ⟨hfin,hbound⟩

/-- The chord part of the normalized generator uses the coarse third-contact bound and finitely many
moments. -/
theorem aux16_chord_mass (r : ℕ) [NeZero r] (hr : 2 ≤ r)
    (M c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (Cmom Cpiv : ℕ → ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0} {j : ℝ},
      1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L → 1 / 2 ≤ (β : ℝ) →
      0 < j → j ≤ 1 → c₀ ≤ flowG L β → flowB L β ≤ M →
      c₀ * j ≤ flowLambda L β → eta1 L β ≤ 1 →
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ Cmom k) →
      (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2)) *
          susceptibility L β * (1 + volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (q+1))) ^ (1/2 : ℝ)) →
      pairSq L β ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1/250 : ℝ)) →
      ∀ i : Fin r, i ≠ 0 → ∀ (e : Option (Fin r)) (v w : Fin r), v ≠ w →
        Auxiliary155.mass L β 0 (Auxiliary155.chordTerm L (Auxiliary155.seedMarks i e) v w) ≤
          ENNReal.ofReal (flowG L β * chiReal L β * Auxiliary155.seedNorm L β r e *
            (K * j ^ (kappa / 16))) := by
  have ha : 0 < alpha r := by unfold alpha kappa; positivity
  obtain ⟨m,hm⟩ := exists_nat_ge (3 / alpha r)
  have hm' : 3 ≤ alpha r * m := by rw [mul_comm]; exact (div_le_iff₀ ha).mp hm
  let q := (r+m)*2
  have hq : 1 ≤ q := by unfold q; omega
  let J := max 3 (2*q+2)
  let Cp := max 1 (Cpiv q)
  have hCp : 0 < Cp := zero_lt_one.trans_le (le_max_left _ _)
  let V := 1 + |Cmom (q+2)|
  have hV : 0 < V := by unfold V; positivity
  let Cs := (2 * |M|) ^ q * Cp * (1 + V) ^ (1/2 : ℝ)
  have hCs : 0 ≤ Cs := by unfold Cs; positivity
  let S := (2 * (1+1) : ℝ≥0∞) ^ (1/2 : ℝ) * ENNReal.ofReal (Cmom (2*q+1)) ^ (1/2 : ℝ)
  have hs₀ : S ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hS : S+S ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hs₀, hs₀⟩
  let C := (S+S).toReal + Cs + 1
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨D,hD,hrate⟩ := aux16_pair_fourth M c₀ (Cmom 3) hc₀
  let D' := D+1
  have hD' : 0 < D' := by unfold D'; positivity
  refine ⟨J, (by unfold J; omega), c₀⁻¹ * bound r C₀ C D' c₀,
    mul_pos (inv_pos.mpr hc₀) (bound_pos r hC₀ hC hD' hc₀), ?_⟩
  intro L β j hL hb hβ hj hj1 hG hM hl hη hvol hpiv hp i hi e v w hvw
  have hg := hc₀.trans_le hG
  have hd := (mul_pos hc₀ hj).trans_le hl
  have hβR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hb₀ := NNReal.coe_pos.mp (by linarith only [hβ] : 0 < (β : ℝ))
  have hχ := chiReal_pos hβR
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hβR)
  have hn : 0 < clockScale L β := by unfold clockScale; positivity [Auxiliary529.switchingFactor_pos L β hL (NNReal.coe_pos.mpr hb₀)]
  have hvol₁ := hvol (2*q+1) (by omega) (show 2*q+1 ≤ J by unfold J; omega)
  simp only [Nat.add_sub_cancel] at hvol₁
  have hCS : (S+S).toReal ≤ C := by unfold C; linarith only [hCs]
  have hz := (aux16_pair_volume hL hb hη q hvol₁).trans
    ((ENNReal.ofReal_toReal hS).ge.trans (ENNReal.ofReal_le_ofReal hCS))
  have hvol₂ : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (q+1)) ≤ ENNReal.ofReal V := by
    rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hb]
    apply ENNReal.ofReal_le_ofReal
    have h := hvol (q+2) (by omega) (show q+2 ≤ J by unfold J; omega)
    refine h.trans ?_
    unfold V
    linarith only [le_abs_self (Cmom (q+2))]
  have hPiv := Auxiliary1457.pivotal_mark_moment hL hb hβ hg hχ hζ hV hM q hCp hvol₂
    (fun U u => (hpiv q hq (show q ≤ J by unfold J; omega) U u).trans
      (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) le_rfl) le_rfl))
  have hs : singlePow L β q ≤ ENNReal.ofReal (C / flowG L β) := by
    have h : singlePow L β q = Auxiliary366.oneContact L β (fun ω _ _ x v => dist (clockScale L β) ω x v ^ q) := rfl
    rw [h]
    refine hPiv.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hg.le))
    change Cs ≤ C
    unfold C
    linarith only [ENNReal.toReal_nonneg (a := S+S)]
  have hy := (hrate hL hb hβ hG hM (hvol 3 (by decide) (le_max_left _ _))).1
  have hYeq : pair L β (fun A B => Y L (s L β) A B ^ 4) =
      pairs L β (fun A B => Y L (s L β) A B ^ 4) := by rw [pair_eq]; rfl
  have hy' : pairs L β (fun A B => Y L (s L β) A B ^ 4) ≤ ENNReal.ofReal D' :=
    hYeq.symm.le.trans (hy.trans (ENNReal.ofReal_le_ofReal (by unfold D'; linarith)))
  obtain ⟨hmf,hend⟩ := aux16_chord_cutoff hr hb hn e.isSome hC₀ hC hD' hc₀ hj hj1
    ((mul_le_of_le_one_right hc₀.le hj1).trans hG) hm' hp hy' hz hs
  obtain ⟨cut⟩ := cut_exists hi hvw
  have hi' : cut.t ≠ 0 := Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le _) cut.lt)
  have he : raw L β cut.t cut.k e.isSome / ENNReal.ofReal (cycleUnitU L β r) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ * switched L β cut.t cut.k e.isSome := by
    have h := two_seeded_cycle_switching_of_inputs @switching_lemma
      resolved_two_contact_mass_and_marginal @pivotal_path_order L hL β hb₀ hb r hr cut.t hi'
      (fun _ A B _ _ _ _ => wt L (s L β) (zetaReal L β) e.isSome A B)
      (fun _ _ _ _ _ _ => measurable_const) cut.k 0 (Fin.zero_le _) cut.lt
    dsimp only at h
    have hn' := hn
    unfold clockScale switchingFactor at hn'
    simp only [ENNReal.ofReal_inv_of_pos (pow_pos hn' (r-2))] at h
    exact h
  obtain ⟨hcf,hch⟩ := chord_control hb hn hd hg cut e hmf he
  have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  have hnorm : 0 < Auxiliary155.seedNorm L β r e := by unfold Auxiliary155.seedNorm; split <;> positivity
  simp only [Auxiliary155.mass_eq_rootBracket, Auxiliary155.chordTerm, Auxiliary155.markedWeight, Auxiliary155.seedMarks]
  apply Auxiliary155.mass_le_of_div_le hcf (mul_pos (mul_pos hg hχ) hnorm)
  refine hch.trans ?_
  rw [mul_assoc c₀⁻¹]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hend (inv_pos.mpr hc₀).le)
  have hl' := one_div_le_one_div_of_le (mul_pos hc₀ hj) hl
  rw [one_div, one_div, mul_inv] at hl'
  linarith only [mul_le_mul_of_nonneg_right hl' (ENNReal.toReal_nonneg
    (a := moment L β r e.isSome))]

end Z6.Auxiliary2713.FixedRankSpatialCycleLawsOnHistory
