module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Proofs.CycleGeneratorChordBoundAux
public import Z6.Proofs.PhasedCycleMergerEquationAndErrorPartBAux
import Z6.Proofs.FixedRankSpatialCycleLawsOnHistoryV2OfInputsAux
import Z6.Proofs.FixedRankSpatialCycleLawsOnHistoryV2OfInputsAux2
import all Z6.Proofs.PhasedCycleMergerEquationAndErrorAux
import all Z6.Proofs.SpatialCycleNormalizedCurvatureEquation
import Z6.Proofs.PhasedCycleGeneratorRemainder
import all Z6.Proofs.NormalizedScalarPathDeficitEquations
import all Z6.Proofs.GenuineCycleTopRankProfileCurvature
import Z6.Assembly.MomentGenerator

/-! Assemble the phased merge error at a point of the coarse history. -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2713.FixedRankSpatialCycleLawsOnHistory

/-- Interpolation of the local merge error takes place at the history scale and uses a derivative
order independent of the implicit constants. -/
theorem aux16_remainder_order :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ A D : ℝ, 0 < A → 0 < D →
      ∃ B > (0 : ℝ),
        ∀ (F : EuclideanSpace ℝ (Fin 6) → ℂ) (ξ U j : ℝ),
          0 < ξ → 0 < U → 0 < j → j ≤ 1 →
          (∀ k, ‖k‖ * ξ ≤ 1 → ‖F k‖ ≤ A * U * j ^ (Auxiliary2972.κ / 16)) →
          (∀ k, ‖k‖ * ξ ≤ 1 → ContDiffAt ℝ (2 * m : ℕ) F k ∧
            ∀ e : Fin 6, ‖iteratedDeriv (2 * m) (fun u : ℝ =>
              F (k + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤
                D * ξ ^ (2 * m) * U * j ^ (-2 : ℝ)) →
          ContDiffAt ℝ 2 F 0 ∧
            |(Laplacian.laplacian F 0).re| / (U * ξ ^ 2) ≤ B * j ^ (Auxiliary2972.κ / 32) := by
  let c := Auxiliary2972.κ / 32
  have hc : 0 < c := by norm_num [c,Auxiliary2972.κ]
  obtain ⟨m,hm,he⟩ := Auxiliary2977.PhasedCycleGeneratorRemainder.interpolation_order hc
  have hm₂ : 2 ≤ m := by
    by_contra! h
    have hm₁ : m = 1 := by omega
    subst m
    norm_num at he
    linarith
  refine ⟨m,hm₂,fun A D hA hD => ?_⟩
  obtain ⟨B,hB,h⟩ := Auxiliary2977.SpatialCycleNormalizedCurvatureEquation.interpolate hm₂ hc hA hD he
  refine ⟨6*B,by positivity,fun F ξ U j hξ hU hj hj₁ hsmall hhigh => ?_⟩
  have heq : 2 * c = Auxiliary2972.κ / 16 := by dsimp [c]; ring
  have hF := (hhigh 0 (by simp)).1.of_le
    (show (2 : WithTop ℕ∞) ≤ (2*m : ℕ) by exact_mod_cast (by omega : 2 ≤ 2*m))
  refine ⟨hF,?_⟩
  have hbound := Auxiliary2977.SpatialCycleNormalizedCurvatureEquation.norm_laplacian hF hξ hU
    (h F ξ U j hξ hU hj hj₁ (by simpa only [heq] using hsmall) hhigh)
  rw [mul_assoc]
  exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)).trans hbound

/-- All three parts of the phased merge remainder have a power gain at the
history coupling, before spatial derivatives are taken. -/
theorem aux16_local_merge (r : ℕ) [NeZero r] (hr : 2 ≤ r)
    (M c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom Cpiv : ℕ → ℝ) (Cpair : ℝ → ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ C > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0} {j : ℝ},
      1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β : ℝ) →
      0 < j → j ≤ 1 → c₀ * j ≤ flowLambda L β → flowLambda L β ≤ C₀ * j →
      flowLambda L β ≤ 1 → c₀ ≤ flowG L β → flowB L β ≤ M →
      eta1 L β ≤ ENNReal.ofReal (C₀ * j) → eta1 L β ≤ 1 →
      Auxiliary367.pairSq L β ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1/250 : ℝ)) →
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ Cmom k) →
      (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2)) *
          susceptibility L β * (1 + volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (q+1))) ^ (1/2 : ℝ)) →
      (∀ θ, markVariance L β θ ≤ ENNReal.ofReal (C₀*j)) →
      let G := flowG L β
      let χ := chiReal L β
      let P (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set (Fin 6 → ℤ) // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Y (A D : Set (Fin 6 → ℤ)) := mergeRate L A D / ENNReal.ofReal (G * χ)
      let loss (A D : Set (Fin 6 → ℤ)) :=
        finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β 1 A' D')) D) A
      (∀ C_f ≥ (0 : ℝ), ∀ f : Finset (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ),
          finLift f ((fun a => x + a) '' A) = finLift f A) →
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
        P (fun A D => Y A D * (finLift f A + loss A D)) ≤
          ENNReal.ofReal (Cpair C_f * j ^ (1 + Auxiliary2972.κ / 4))) →
      ∀ i : Fin r, i ≠ 0 →
        let phase (b : ℝ) := phasedCycleSum L b.toNNReal r i
        let E (w : EuclideanSpace ℝ (Fin 6)) :=
          derivWithin (fun b => phase b w) (Ici 0) (β : ℝ) -
            ((2 * G * χ : ℝ) * markRayleigh L β
              (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)) * phasedCycleSum L β r i w +
              (((i.val : ℝ) + 1 : ℝ) : ℂ) * phasedCycleSum L β (r+1) i.succ w +
              (((r : ℝ) - i.val + 1 : ℝ) : ℂ) * phasedCycleSum L β (r+1) i.castSucc w)
        ∀ w, ‖w‖ * corrLength L β ≤ 1 →
          DifferentiableAt ℝ (fun b => phase b w) (β : ℝ) ∧
            ‖E w‖ ≤ C * (G * χ * cycleUnitU L β r) * j ^ (Auxiliary2972.κ / 16) := by
  obtain ⟨Jw,hJw,Cw,hCw,hw⟩ := aux16_wave_mass r hr M c₀ C₀ hc₀ hC₀ Cmom Cpiv Cpair
  obtain ⟨Jr,hJr,Cr,hCr,hroot⟩ := aux16_root_residual_mass r hr M c₀ C₀ hc₀ hC₀ Cmom Cpiv Cpair
  obtain ⟨Jc,hJc,Cc,hCc,hchord⟩ := aux16_chord_mass r hr M c₀ C₀ hc₀ hC₀ Cmom Cpiv
  let q := Auxiliary2972.κ / 16
  let B := (Cw + Cr) * C₀ ^ q + Cc
  have hB : 0 < B := by unfold B; positivity
  refine ⟨max Jw (max Jr Jc), by omega, 2 * (4+(r:ℝ)^2) * B, by positivity, ?_⟩
  intro L β j hL hb hβ hj hj1 hlo hhi hl1 hg₀ hBM hη hη' hsq hvol hpiv hvar G χ P Y loss hf i hi phase E w hww
  have hpos : 0 < (β : ℝ) := by linarith
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hg := Auxiliary243.flowG_pos hL hb
  have hl := (mul_pos hc₀ hj).trans_le hlo
  have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  have hw' := hw hL hb hβ hj hlo hl1 hg₀ hBM
    (fun k hk hJ => hvol k hk (hJ.trans (le_max_left _ _)))
    (fun k hk hJ => hpiv k hk (hJ.trans (le_max_left _ _))) hvar hf
  have hr' := hroot hL hb hβ hj hlo hl1 hg₀ hBM
    (fun k hk hJ => hvol k hk (hJ.trans ((le_max_left _ _).trans (le_max_right _ _))))
    (fun k hk hJ => hpiv k hk (hJ.trans ((le_max_left _ _).trans (le_max_right _ _)))) hη hf
  have hc' := hchord hL hb hβ hj hj1 hg₀ hBM hlo hη'
    (fun k hk hJ => hvol k hk (hJ.trans ((le_max_right _ _).trans (le_max_right _ _))))
    (fun k hk hJ => hpiv k hk (hJ.trans ((le_max_right _ _).trans (le_max_right _ _)))) hsq
  have hq : 0 ≤ q := by norm_num [q, Auxiliary2972.κ]
  have hpow : flowLambda L β ^ q ≤ C₀ ^ q * j ^ q := by
    rw [← Real.mul_rpow hC₀.le hj.le]
    exact Real.rpow_le_rpow hl.le hhi hq
  have hjq : 0 ≤ j ^ q := by positivity
  have hW (K : ℝ) (hK : 0 ≤ K) (hC : K * C₀ ^ q ≤ B) :
      K * flowLambda L β ^ q ≤ B * j ^ q :=
    (mul_le_mul_of_nonneg_left hpow hK).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hC hjq)
  have hdata : Auxiliary2972.Control L β r (B * j ^ q) := by
    intro k hk
    refine ⟨fun u hu' => (hw' k hk u hu').trans ?_,
      (hr' k hk).trans ?_, fun a b hab => ?_⟩
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hW Cw hCw.le (by unfold B; nlinarith [mul_nonneg hCr.le (Real.rpow_nonneg hC₀.le q)])) hu.le)
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hW Cr hCr.le (by unfold B; nlinarith [mul_nonneg hCw.le (Real.rpow_nonneg hC₀.le q)])) hu.le)
    · have h := hc' k hk none a b hab
      simp only [Auxiliary155.seedMarks, Auxiliary155.seedNorm, Option.isSome_none, Bool.false_eq_true, ite_false, mul_one] at h
      exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by
          unfold B
          exact le_add_of_nonneg_left (by positivity)) hjq) (by positivity)))
  obtain ⟨v,hv,herr⟩ := Auxiliary2977.PhasedCycleMergerEquationAndError.conclude hL hb
    (mul_pos hg hχ) hdata (by positivity) i hi w hww
  refine ⟨(hv.hasDerivAt (Ici_mem_nhds hpos)).differentiableAt,?_⟩
  have he : E w = v - Auxiliary2977.PhasedCycleMergerEquationAndError.leading L β i w := by
    dsimp only [E, phase]
    rw [hv.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)]
    unfold Auxiliary2977.PhasedCycleMergerEquationAndError.leading
    simp only [Complex.real_smul, G, χ]
    push_cast
    ring
  rw [he]
  exact herr.trans_eq (by dsimp [q, G, χ]; ring)

/-- At zero frequency the same merge error controls the scalar equation. The unit is differentiable at
every positive subcritical intensity. -/
theorem aux16_scalar_equation {L r : ℕ} [NeZero r] {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hx : 0 < (β : ℝ))
    (i : Fin r) :
    let F (b : ℝ) := phasedCycleSum L b.toNNReal r i 0
    let G := flowG L β * chiReal L β
    let E := derivWithin F (Ici 0) (β : ℝ) -
      (((2 * G : ℝ) : ℂ) * markRayleigh L β 0 * F β +
        (((i.val : ℝ) + 1 : ℝ) : ℂ) * phasedCycleSum L β (r+1) i.succ 0 +
        (((r : ℝ) - i.val + 1 : ℝ) : ℂ) * phasedCycleSum L β (r+1) i.castSucc 0)
    DifferentiableAt ℝ F (β : ℝ) →
    let X (n : ℕ) [NeZero n] (k : Fin n) (b : ℝ) :=
      normalizedCycleSum L b.toNNReal n (markVector [0,k])
    let θ := (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / flowLambda L β
    DifferentiableAt ℝ (X r i) (β : ℝ) ∧
      timeDeriv L (X r i) β + ((r : ℝ) - 1 + θ) * X r i β -
        (((i.val : ℝ) + 1) * X (r+1) i.succ β +
          ((r : ℝ) - i.val + 1) * X (r+1) i.castSucc β) =
        E.re / (G * cycleUnitU L β r) := by
  intro F G E hF X θ
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hG : 0 < G := mul_pos (Auxiliary243.flowG_pos hL hb) (chiReal_pos hb')
  have hU (n : ℕ) : 0 < cycleUnitU L β n := by
    unfold cycleUnitU
    exact mul_pos (mul_pos (chiReal_pos hb') (pow_pos hG _)) (flowLambda_pos hL hx hb')
  have hpos : ∀ᶠ b : ℝ in 𝓝 (β : ℝ), 0 < b ∧ ENNReal.ofReal b < criticalIntensity L := by
    exact (lt_mem_nhds hx).and (ENNReal.continuous_ofReal.continuousAt (gt_mem_nhds hb'))
  have hzero {n : ℕ} [NeZero n] {x : ℝ≥0} (hxx : 0 < (x : ℝ))
      (hxb : (x : ℝ≥0∞) < criticalIntensity L) (k : Fin n) :
      (phasedCycleSum L x n k 0).re =
        cycleUnitU L x n * normalizedCycleSum L x n (markVector [0,k]) := by
    apply Auxiliary2977.SpatialCycleNormalizedCurvatureEquation.phase_zero hL hxb (Auxiliary2972.cycle_finite hxb _)
    have hh : ENNReal.ofReal (x : ℝ) < criticalIntensity L := by simpa using hxb
    unfold cycleUnitU
    exact mul_pos (mul_pos (chiReal_pos hh) (pow_pos (mul_pos (Auxiliary243.flowG_pos hL hxb)
      (chiReal_pos hh)) _)) (flowLambda_pos hL hxx hh)
  have hF' : HasDerivAt (fun b => (F b).re) (derivWithin F (Ici 0) (β : ℝ)).re (β : ℝ) := by
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hF.hasDerivAt
  have hR : Auxiliary564.RateAt (β : ℝ) (fun b => cycleUnitU L b.toNNReal r)
      (G * (((r : ℝ) - 1 + θ) + 2)) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
    convert (Auxiliary564.units hL hb hx hG n).1 using 1
    simp only [Nat.cast_succ, θ, G]
    ring
  have hu : 0 < cycleUnitU L (β : ℝ).toNNReal r := by simpa using hU r
  have hquot := Auxiliary564.divide hx hb' hG hR hu hF'
  have hX : (fun b => (F b).re / cycleUnitU L b.toNNReal r) =ᶠ[𝓝 (β : ℝ)] X r i := by
    filter_upwards [hpos] with x ⟨hx₁,hx₂⟩
    have hs : (↑x.toNNReal : ℝ≥0∞) < criticalIntensity L := by
      simpa [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hx₁.le] using hx₂
    have hx' : 0 < (x.toNNReal : ℝ) := by simpa [Real.coe_toNNReal _ hx₁.le] using hx₁
    have hp : 0 < cycleUnitU L x.toNNReal r := by
      have hxs : ENNReal.ofReal (x.toNNReal : ℝ) < criticalIntensity L := by
        simpa only [Real.coe_toNNReal _ hx₁.le] using hx₂
      unfold cycleUnitU
      exact mul_pos (mul_pos (chiReal_pos hxs) (pow_pos (mul_pos (Auxiliary243.flowG_pos hL hs)
        (chiReal_pos hxs)) _)) (flowLambda_pos hL hx' hxs)
    simp only [F, X, hzero hx' hs i, mul_div_cancel_left₀ _ hp.ne']
  refine ⟨hquot.1.congr_of_eventuallyEq hX.symm,?_⟩
  have ht : timeDeriv L (X r i) β =
      timeDeriv L (fun b => (F b).re / cycleUnitU L b.toNNReal r) β := by
    rw [Auxiliary755.timeDeriv_eq_deriv _ hx hb', Auxiliary755.timeDeriv_eq_deriv _ hx hb', hX.deriv_eq]
  rw [ht, ← hX.eq_of_nhds, hquot.2]
  have hm := (moment_generator hL hb).2.1
  have hRay := Auxiliary564.rayleigh hL hb hm
  dsimp only [E]
  rw [hRay, mul_one, Complex.sub_re]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Real.toNNReal_coe, X, F]
  rw [hzero hx hb i, hzero hx hb i.succ, hzero hx hb i.castSucc, cycleUnitU_succ]
  have hg₀ := (Auxiliary243.flowG_pos hL hb).ne'
  have hχ₀ := (chiReal_pos hb').ne'
  have hu₀ := (hU r).ne'
  dsimp [G]
  field_simp [hg₀,hχ₀,hu₀]
  ring

/-- The scalar and spatial hierarchy on the coarse window, with the exact time-dependent damping terms
retained. -/
theorem aux16_local_cycles (r : ℕ) [NeZero r] (hr : 2 ≤ r)
    (M c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom Cpiv : ℕ → ℝ) (Cpair : ℝ → ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ C > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0} {j : ℝ},
      1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β : ℝ) →
      0 < j → j ≤ 1 → c₀ * j ≤ flowLambda L β → flowLambda L β ≤ C₀ * j →
      flowLambda L β ≤ 1 → c₀ ≤ flowG L β → flowB L β ≤ M →
      eta1 L β ≤ ENNReal.ofReal (C₀ * j) → eta1 L β ≤ 1 →
      Auxiliary367.pairSq L β ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1/250 : ℝ)) →
      (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) →
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ Cmom k ∧
        twoPointMoment L β (2*k) + sigmaMoment L β (2*k) ≤ Cmom k * corrLength L β ^ (2*k)) →
      (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2)) *
          susceptibility L β * (1 + volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (q+1))) ^ (1/2 : ℝ)) →
      (∀ θ, markVariance L β θ ≤ ENNReal.ofReal (C₀*j)) →
      let G := flowG L β
      let χ := chiReal L β
      let P (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set (Fin 6 → ℤ) // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Y (A D : Set (Fin 6 → ℤ)) := mergeRate L A D / ENNReal.ofReal (G * χ)
      let loss (A D : Set (Fin 6 → ℤ)) :=
        finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β 1 A' D')) D) A
      (∀ C_f ≥ (0 : ℝ), ∀ f : Finset (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (A : Set (Fin 6 → ℤ)) (x : Fin 6 → ℤ),
          finLift f ((fun a => x + a) '' A) = finLift f A) →
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
        P (fun A D => Y A D * (finLift f A + loss A D)) ≤
          ENNReal.ofReal (Cpair C_f * j ^ (1 + Auxiliary2972.κ / 4))) →
      ∀ i : Fin r, i ≠ 0 →
        let X (n : ℕ) [NeZero n] (k : Fin n) (x : ℝ) :=
          normalizedCycleSum L x.toNNReal n (markVector [0,k])
        let Y (n : ℕ) [NeZero n] (k : Fin n) (x : ℝ) :=
          spatialCycleCoeff L x.toNNReal n k
        let θ := (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / flowLambda L β
        let a := (i.val : ℝ) + 1
        let b := (r : ℝ) - i.val + 1
        (DifferentiableAt ℝ (X r i) (β : ℝ) ∧
          |timeDeriv L (X r i) β + ((r : ℝ) - 1 + θ) * X r i β -
            (a * X (r+1) i.succ β + b * X (r+1) i.castSucc β)| ≤ C * j ^ (Auxiliary2972.κ / 32)) ∧
        (DifferentiableAt ℝ (Y r i) (β : ℝ) ∧
          |timeDeriv L (Y r i) β + ((r : ℝ) + θ + uRate L β) * Y r i β -
            (a * Y (r+1) i.succ β + b * Y (r+1) i.castSucc β + 2 * (1 + uRate L β) * X r i β)| ≤
            C * j ^ (Auxiliary2972.κ / 32)) := by
  obtain ⟨m,hm,H⟩ := aux16_remainder_order
  obtain ⟨J₀,hJ₀,A,hA,hmerge⟩ := aux16_local_merge r hr M c₀ C₀ hc₀ hC₀ Cmom Cpiv Cpair
  obtain ⟨D,hD,hhigh⟩ := aux16_pointwise_derivatives (2*m) (r+1) M c₀ hc₀ Cmom Cpiv
  obtain ⟨B,hB,hinterp⟩ := H A (D * c₀ ^ (-2 : ℝ)) hA (by positivity)
  let J := max J₀ (max 3 (max ((r+1)*4+2) (2*(2*m)+1)))
  refine ⟨J, by unfold J; omega, A+B, by positivity,?_⟩
  intro L β j hL hb hx hj hj₁ hlow hhi hl₁ hg hBM hη hη₁ hsq hsupport hvol hpiv hvar G χ P V loss hf i hi X Y θ a b
  have hb₀ : 0 < (β : ℝ) := by linarith
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hξ := Auxiliary92.corrLength_pos hL hb₀ hb
  have hlam := (mul_pos hc₀ hj).trans_le hlow
  have hG : 0 < G * χ := mul_pos (hc₀.trans_le hg) (chiReal_pos hb')
  have hU : 0 < cycleUnitU L β r := by
    unfold cycleUnitU
    exact mul_pos (mul_pos (chiReal_pos hb') (pow_pos hG _)) hlam
  have hmerge' := hmerge hL hb hx hj hj₁ hlow hhi hl₁ hg hBM hη hη₁ hsq
    (fun k hk hJ => (hvol k hk (hJ.trans (le_max_left _ _))).1)
    (fun k hk hJ => hpiv k hk (hJ.trans (le_max_left _ _))) hvar hf i hi
  have hhigh' := hhigh hL hb hx hg hBM hlam hl₁ hsupport
    (fun k hk hk' => (hvol k hk (by unfold J; omega)).1)
    (hpiv ((r+1)*4) (by omega) (by unfold J; omega))
    (hvol (2*(2*m)+1) (by omega) (by unfold J; omega)).2
  let E (w : EuclideanSpace ℝ (Fin 6)) :=
    derivWithin (fun y => phasedCycleSum L y.toNNReal r i w) (Ici 0) (β : ℝ) -
      ((2 * G * χ : ℝ) * markRayleigh L β
        (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)) * phasedCycleSum L β r i w +
        (((i.val : ℝ) + 1 : ℝ) : ℂ) * phasedCycleSum L β (r+1) i.succ w +
        (((r : ℝ) - i.val + 1 : ℝ) : ℂ) * phasedCycleSum L β (r+1) i.castSucc w)
  have hpow : flowLambda L β ^ (-2 : ℝ) ≤ c₀ ^ (-2 : ℝ) * j ^ (-2 : ℝ) := by
    rw [← Real.mul_rpow hc₀.le hj.le]
    have hneg (x : ℝ) (hx : 0 ≤ x) : x ^ (-2 : ℝ) = (x ^ (2 : ℝ))⁻¹ := Real.rpow_neg hx 2
    rw [hneg _ hlam.le, hneg _ (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hlow (by norm_num))
  have hEeq : E = fun w =>
      derivWithin (fun y => phasedCycleSum L y.toNNReal r i w) (Ici 0) (β : ℝ) -
        ((2 * flowG L β * chiReal L β : ℝ) * markRayleigh L β
          (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)) * phasedCycleSum L β r i w +
          ((i.val : ℝ) + 1) * phasedCycleSum L β (r+1) i.succ w +
          ((r : ℝ) - i.val + 1) * phasedCycleSum L β (r+1) i.castSucc w) := by
    funext w
    dsimp [E, G, χ]
    push_cast
    ring
  have hfreq (w : EuclideanSpace ℝ (Fin 6)) (hw : ‖w‖ * corrLength L β ≤ 1) :
      ContDiffAt ℝ (2*m : ℕ) E w ∧
        ∀ e : Fin 6, ‖iteratedDeriv (2*m) (fun u : ℝ =>
          E (w+u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤
          (D * c₀ ^ (-2 : ℝ)) * corrLength L β ^ (2*m) * (G * χ * cycleUnitU L β r) * j ^ (-2 : ℝ) := by
    obtain ⟨_,hE,hN⟩ := hhigh' r hr (by omega) i hi w hw
    rw [hEeq]
    simp only [Real.toNNReal_coe] at hE hN
    refine ⟨hE,fun e => ?_⟩
    have he := (le_add_of_nonneg_left (norm_nonneg _)).trans (hN e)
    apply (div_le_iff₀ hG).mp at he
    refine he.trans ?_
    convert mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ D * corrLength L β ^ (2*m) * cycleUnitU L β r * (G * χ) by positivity) using 1
    all_goals ring
  have hz : ‖(0 : EuclideanSpace ℝ (Fin 6))‖ * corrLength L β ≤ 1 := by simp
  have hm₂ : (2 : WithTop ℕ∞) ≤ (2*m : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2*m)
  have hsi : i.succ ≠ 0 := Fin.succ_ne_zero _
  have hki : i.castSucc ≠ 0 := fun h => hi (Fin.ext (congrArg (@Fin.val (r+1)) h))
  have ⟨hE,hLap⟩ := hinterp E _ _ j hξ (mul_pos hG hU) hj hj₁
    (fun w hw => (hmerge' w hw).2) hfreq
  have hsp := aux16_spatial_equation hL hb (NNReal.coe_pos.mp hb₀) hr i hi
    (by simpa only [Real.toNNReal_coe] using (hhigh' r hr (by omega) i hi 0 hz).1.of_le hm₂)
    (by simpa only [Real.toNNReal_coe] using (hhigh' (r+1) (by omega) le_rfl i.succ hsi 0 hz).1.of_le hm₂)
    (by simpa only [Real.toNNReal_coe] using (hhigh' (r+1) (by omega) le_rfl i.castSucc hki 0 hz).1.of_le hm₂) hE
  have hs := aux16_scalar_equation hL hb hb₀ i (hmerge' 0 hz).1
  refine ⟨⟨hs.1,?_⟩,⟨hsp.1,?_⟩⟩
  · have he := (hmerge' 0 hz).2
    change ‖E 0‖ ≤ _ at he
    have e0 : (fun e : Fin 6 => (((0 : EuclideanSpace ℝ (Fin 6)) e / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
        (0 : UnitAddTorus (Fin 6)) := by ext e; simp
    rw [hs.2]
    simp only [E, e0] at he
    rw [abs_div, abs_of_pos (mul_pos hG hU)]
    have he' : |(derivWithin (fun b : ℝ => phasedCycleSum L b.toNNReal r i 0) (Ici 0) (β : ℝ) -
        (((2 * (G*χ) : ℝ) : ℂ) * markRayleigh L β 0 * phasedCycleSum L β r i 0 +
          (a : ℂ) * phasedCycleSum L β (r+1) i.succ 0 +
          (b : ℂ) * phasedCycleSum L β (r+1) i.castSucc 0)).re| ≤
        A * (G * χ * cycleUnitU L β r) * j ^ (Auxiliary2972.κ / 16) := by
      apply (Complex.abs_re_le_norm _).trans
      have hh : ((2 * (G*χ) : ℝ) : ℂ) = ((2 * G * χ : ℝ) : ℂ) := by
        congr 1
        ring
      rw [hh]
      exact he
    dsimp only [a,b,G,χ] at he'
    simp only [Real.toNNReal_coe]
    refine (div_le_div_of_nonneg_right he' (mul_pos hG hU).le).trans ?_
    rw [mul_right_comm, mul_div_cancel_right₀ _ (mul_pos hG hU).ne']
    apply mul_le_mul (le_add_of_nonneg_right hB.le) _ (by positivity) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num [Auxiliary2972.κ])
  · dsimp only [Y, θ, a, b, X]
    simp only [Real.toNNReal_coe]
    rw [hsp.2, abs_div, abs_neg, ← corrLength_sq, abs_of_pos (mul_pos (mul_pos hG hU) (sq_pos_of_pos hξ))]
    exact hLap.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity))

/-- A polynomial bound at any positive subcritical point of the coarse history, including an initial
time shifted by a logarithmic lookback. -/
theorem aux16_crude_cycles (R : ℕ) (M c₀ : ℝ) (hc₀ : 0 < c₀)
    (Cmom Cpiv : ℕ → ℝ) :
    ∃ C > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0} {j : ℝ}, 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β : ℝ) →
      c₀ ≤ flowG L β → flowB L β ≤ M → 0 < j → c₀ * j ≤ flowLambda L β →
      flowLambda L β ≤ 1 →
      (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) →
      (∀ k : ℕ, 1 ≤ k → k ≤ max 5 (R*4+2) →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ Cmom k ∧
        twoPointMoment L β (2*k) + sigmaMoment L β (2*k) ≤ Cmom k * corrLength L β ^ (2*k)) →
      (∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ (R*4))
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv (R*4) * zetaReal L β ^ (((R*4 : ℕ) : ℝ)/2)) *
          susceptibility L β * (1 + volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (R*4+1))) ^ (1/2 : ℝ)) →
      ∀ r [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        |normalizedCycleSum L β r (markVector [0,i])| ≤ C * j ^ (-2 : ℝ) ∧
        |spatialCycleCoeff L β r i| ≤ C * j ^ (-2 : ℝ) := by
  obtain ⟨C₀,hC₀,H₀⟩ := aux16_pointwise_derivatives 0 R M c₀ hc₀ Cmom Cpiv
  obtain ⟨C₂,hC₂,H₂⟩ := aux16_pointwise_derivatives 2 R M c₀ hc₀ Cmom Cpiv
  refine ⟨(C₀+6*C₂)*c₀^(-2:ℝ),by positivity,?_⟩
  intro L β j hL hb hb₁ hg hM hj hlo hhi hsupport hvol hpiv r inst hr hrR i hi
  have hx : 0 < (β : ℝ) := by linarith
  have hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hlam : 0 < flowLambda L β := (mul_pos hc₀ hj).trans_le hlo
  have hξ := Auxiliary92.corrLength_pos hL hx hb
  have hU : 0 < cycleUnitU L β r := by
    unfold cycleUnitU
    positivity [Auxiliary243.flowG_pos hL hb,chiReal_pos hβ]
  have hvol' (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ max 3 (R*4+2)) :=
    (hvol k hk (hk'.trans (max_le_max (by decide) le_rfl))).1
  have hz : ‖(0 : EuclideanSpace ℝ (Fin 6))‖ * corrLength L β ≤ 1 := by simp
  have h₀ := H₀ hL hb hb₁ hg hM hlam hhi hsupport hvol' hpiv
    (hvol 1 (by decide) (by omega)).2 r hr hrR i hi 0 hz
  have h₂ := H₂ hL hb hb₁ hg hM hlam hhi hsupport hvol' hpiv
    (hvol 5 (by decide) (le_max_left _ _)).2 r hr hrR i hi 0 hz
  have hn (x : ℝ) (hx : 0 ≤ x) : x ^ (-2 : ℝ) = (x ^ (2 : ℝ))⁻¹ := Real.rpow_neg hx 2
  have hpow : flowLambda L β ^ (-2 : ℝ) ≤ c₀ ^ (-2 : ℝ) * j ^ (-2 : ℝ) := by
    rw [← Real.mul_rpow hc₀.le hj.le, hn _ hlam.le, hn _ (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hlo (by norm_num))
  have hcoef (K : ℝ) (hK : 0 ≤ K) (hle : K ≤ C₀+6*C₂) :
      K * flowLambda L β ^ (-2 : ℝ) ≤ (C₀+6*C₂)*c₀^(-2:ℝ)*j^(-2:ℝ) := by
    rw [mul_assoc]
    exact mul_le_mul hle hpow (by positivity) (by positivity)
  constructor
  · have hp := (le_add_of_nonneg_right
      (div_nonneg (norm_nonneg _) (mul_pos (Auxiliary243.flowG_pos hL hb) (chiReal_pos hβ)).le)).trans
        (h₀.2.2 (0 : Fin 6))
    simp only [iteratedDeriv_zero, Function.comp_apply, zero_smul, add_zero,
      Real.toNNReal_coe, pow_zero, mul_one] at hp
    have he := Auxiliary2977.SpatialCycleNormalizedCurvatureEquation.phase_zero hL hb
      (Auxiliary2972.cycle_finite hb _) hU (i := i)
    have hc := (Complex.abs_re_le_norm _).trans hp
    rw [he, abs_mul, abs_of_pos hU] at hc
    have hc' : |normalizedCycleSum L β r (markVector [0,i])| ≤ C₀ * flowLambda L β ^ (-2 : ℝ) := by
      apply (le_of_mul_le_mul_left _ hU)
      convert hc using 1
      ring
    exact hc'.trans (hcoef C₀ hC₀.le (le_add_of_nonneg_right (by positivity)))
  · have hd : ContDiffAt ℝ 2 (phasedCycleSum L β r i) 0 := by
      simpa only [Real.toNNReal_coe, Nat.cast_ofNat] using h₂.1
    have hn' (e : Fin 6) : ‖iteratedDeriv 2 (fun t : ℝ =>
        phasedCycleSum L β r i (t • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤
          C₂ * corrLength L β ^ 2 * cycleUnitU L β r * flowLambda L β ^ (-2 : ℝ) := by
      have hp := (le_add_of_nonneg_right
        (div_nonneg (norm_nonneg _) (mul_pos (Auxiliary243.flowG_pos hL hb) (chiReal_pos hβ)).le)).trans
          (h₂.2.2 e)
      simpa only [Function.comp_def, zero_add, Real.toNNReal_coe] using hp
    have hsum := (norm_sum_le (Finset.univ : Finset (Fin 6))
      (fun e => iteratedDeriv 2 (fun t : ℝ =>
        phasedCycleSum L β r i (t • EuclideanSpace.single e (1 : ℝ))) 0)).trans
          (Finset.sum_le_sum fun e _ => hn' e)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    change |-(Laplacian.laplacian (phasedCycleSum L β r i) 0).re /
      (cycleUnitU L β r * xiSqReal L β)| ≤ _
    rw [abs_div, abs_neg, ← corrLength_sq, abs_of_pos (mul_pos hU (sq_pos_of_pos hξ))]
    apply le_trans _ (hcoef (6*C₂) (by positivity) (le_add_of_nonneg_left hC₀.le))
    apply (div_le_iff₀ (mul_pos hU (sq_pos_of_pos hξ))).2
    rw [Auxiliary861.laplacian_eq_sum_lines _ 0 hd]
    simp only [zero_add]
    exact (Complex.abs_re_le_norm _).trans (hsum.trans_eq (by ring))

end Z6.Auxiliary2713.FixedRankSpatialCycleLawsOnHistory
