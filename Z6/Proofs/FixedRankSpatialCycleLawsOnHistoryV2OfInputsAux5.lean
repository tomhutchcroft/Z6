module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
public import Z6.Proofs.FixedRankSpatialCycleLawsOnHistoryV2OfInputsAux3
import Z6.Proofs.FixedRankSpatialCycleLawsOnHistoryV2OfInputsAux
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Proofs.ShiftedRunFrequencyTailsAlt
import all Z6.Proofs.ShiftedRunFrequencyTailsAlt

/-! Scalar and spatial descent from a coarse-window boundary comparison. -/

public section

open Classical Filter MeasureTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace Z6.Auxiliary2713.FixedRankSpatialCycleLawsOnHistory

/-- Starting after the lookback, two consecutive logarithmic intervals
absorb the polynomial initial bounds in the scalar and spatial equations. -/
theorem aux16_finish_spatial {L r R : ℕ} [NeZero r] [NeZero R]
    (hL : 1 ≤ L) (hr : 2 ≤ r) (hrR : r ≤ R)
    {a b j c D K : ℝ} (hj : 0 < j) (hj₁ : j < 1)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hD : 1 ≤ D) (hK : 0 ≤ K)
    (hsmall : D*j ≤ 1/4) {βa β : ℝ≥0} :
    let S := fun x : ℝ≥0 => (x : ℝ≥0∞) < criticalIntensity L ∧ flowTime L x ∈ Icc a b
    let X (n : ℕ) [NeZero n] (k : Fin n) (x : ℝ) :=
      normalizedCycleSum L x.toNNReal n (markVector [0,k])
    let Y (n : ℕ) [NeZero n] (k : Fin n) (x : ℝ) := spatialCycleCoeff L x.toNNReal n k
    let θ (n : ℕ) (x : ℝ) := (n : ℝ) * gRate L x + timeDeriv L (flowLambda L) x / flowLambda L x
    S βa → flowTime L βa = a → S β →
    a + (K + 4 * (2+c)) * Real.log (1 / j) ≤ flowTime L β →
    (∀ x : ℝ≥0, S x → 0 < (x : ℝ) ∧ 0 < flowG L x) →
    (∀ n [NeZero n], 2 ≤ n → n ≤ R → ∀ k : Fin n,
      |cycleConst n| ≤ D ∧ |spatialCycleConst n k.val| ≤ D) →
    (∀ x : ℝ≥0, S x → ∀ n, 2 ≤ n → n ≤ R → |θ n x| + |uRate L x| ≤ D*j) →
    (∀ x : ℝ≥0, S x → ∀ n [NeZero n], 2 ≤ n → n ≤ R → ∀ k : Fin n, k ≠ 0 →
      |X n k x| ≤ D * j ^ (-2 : ℝ) ∧ |Y n k x| ≤ D * j ^ (-2 : ℝ)) →
    (∀ x : ℝ≥0, S x → a + K * Real.log (1 / j) ≤ flowTime L x →
      ∀ i : Fin R, i ≠ 0 → |X R i x - cycleConst R| ≤ D * j ^ c ∧
        |Y R i x - spatialCycleConst R i.val| ≤ D * j ^ c) →
    (∀ x : ℝ≥0, S x → ∀ n [NeZero n], 2 ≤ n → n < R → ∀ i : Fin n, i ≠ 0 →
      let A := (i.val : ℝ) + 1
      let B := (n : ℝ) - i.val + 1
      (DifferentiableAt ℝ (X n i) (x : ℝ) ∧
        |timeDeriv L (X n i) x + ((n : ℝ) - 1 + θ n x) * X n i x -
          (A * X (n+1) i.succ x + B * X (n+1) i.castSucc x)| ≤ D * j ^ c) ∧
      (DifferentiableAt ℝ (Y n i) (x : ℝ) ∧
        |timeDeriv L (Y n i) x + ((n : ℝ) + θ n x + uRate L x) * Y n i x -
          (A * Y (n+1) i.succ x + B * Y (n+1) i.castSucc x + 2 * (1+uRate L x) * X n i x)| ≤
          D * j ^ c)) →
    let F := 2 * aux16_gain R 0 * (2*D + D^2)
    let H := 2*D + 3*D^2 + 4*F
    ∀ i : Fin r, i ≠ 0 → |Y r i β - spatialCycleConst r i.val| ≤
      (2 * aux16_gain R r * H) * j ^ c := by
  intro S X Y θ hβa ha hβ hwait hpos hconst hrate hcrude htop hode F H i hi
  let t₁ := a + K * Real.log (1 / j)
  let t₂ := a + (K + 2 * (2+c)) * Real.log (1 / j)
  have hlog : 0 ≤ Real.log (1 / j) := Real.log_nonneg ((le_div_iff₀ hj).2 (by linarith))
  have hat : a ≤ t₁ := le_add_of_nonneg_right (mul_nonneg hK hlog)
  have ht₁₂ : t₁ ≤ t₂ := by
    dsimp [t₁,t₂]
    nlinarith only [mul_nonneg (by positivity : 0 ≤ 2*(2+c)) hlog]
  have ht₂β : t₂ + (2 * (2+c)) * Real.log (1 / j) ≤ flowTime L β := by
    dsimp [t₂]
    linarith only [hwait, show (K + 4*(2+c)) * Real.log (1 / j) =
      (K + 2*(2+c)) * Real.log (1 / j) + (2*(2+c)) * Real.log (1 / j) by ring]
  have ht₂ : t₂ ≤ flowTime L β := (le_add_of_nonneg_right (by positivity)).trans ht₂β
  obtain ⟨β₁,hβ₁,hβ₁t,_⟩ := aux16_move_start hL hβa.1 ha hβ.1 hβ.2.2 hat (ht₁₂.trans ht₂)
  obtain ⟨β₂,hβ₂,hβ₂t,_⟩ := aux16_move_start hL hβa.1 ha hβ.1 hβ.2.2 (hat.trans ht₁₂) ht₂
  let S₁ := fun x : ℝ≥0 => (x : ℝ≥0∞) < criticalIntensity L ∧ flowTime L x ∈ Icc t₁ b
  let S₂ := fun x : ℝ≥0 => (x : ℝ≥0∞) < criticalIntensity L ∧ flowTime L x ∈ Icc t₂ b
  have h₁ (x) (hx : S₁ x) : S x := ⟨hx.1,hat.trans hx.2.1,hx.2.2⟩
  have h₂ (x) (hx : S₂ x) : S₁ x := ⟨hx.1,ht₁₂.trans hx.2.1,hx.2.2⟩
  have hβ₁S : S₁ β₁ := ⟨hβ₁,by rw [hβ₁t]; exact ⟨le_rfl,ht₁₂.trans (ht₂.trans hβ.2.2)⟩⟩
  have hβ₂S : S₂ β₂ := ⟨hβ₂,by rw [hβ₂t]; exact ⟨le_rfl,ht₂.trans hβ.2.2⟩⟩
  have hβ₂' : S₂ β := ⟨hβ.1,ht₂,hβ.2.2⟩
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hjc : j ≤ j ^ c := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hj hj₁.le hc₁
  have hjn : 1 ≤ j ^ (-2 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj₁.le (by norm_num)
  have hbig (u v : ℝ) (hu : |u| ≤ D * j ^ (-2 : ℝ)) (hv : |v| ≤ D) :
      |u-v| ≤ (2*D) * j ^ (-2 : ℝ) := by
    refine ((abs_sub u v).trans (add_le_add hu (hv.trans (le_mul_of_one_le_right hD₀ hjn)))).trans_eq ?_
    ring
  let f (n : ℕ) [NeZero n] (k : Fin n) (x : ℝ) := X n k x - cycleConst n
  let g (n : ℕ) [NeZero n] (k : Fin n) (x : ℝ) := Y n k x - spatialCycleConst n k.val
  let μ (n : ℕ) (x : ℝ) := (n : ℝ) - 1 + θ n x
  let ν (n : ℕ) (x : ℝ) := (n : ℝ) + θ n x + uRate L x
  let A := 2*D+D^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hwait' (x : ℝ≥0) (hx : S₂ x) :
      t₁ + (2 * (2+c)) * Real.log (1 / j) ≤ flowTime L x := by
    convert hx.2.1 using 1
    dsimp [t₁,t₂]
    ring
  have hθ (x : ℝ≥0) (hx : S x) n hn hnR : |θ n x| ≤ D*j :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hrate x hx n hn hnR)
  have hu (x : ℝ≥0) (hx : S x) n hn hnR : |uRate L x| ≤ D*j :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hrate x hx n hn hnR)
  have hscalar (x : ℝ≥0) (hx : S₂ x) (n : ℕ) [NeZero n] (hn : 2 ≤ n) (hnR : n ≤ R)
      (k : Fin n) (hk : k ≠ 0) : |f n k x| ≤ F * j ^ c := by
    refine (aux16_damped_on_history hL hn hnR f μ hj hj₁ (A := 2) (by norm_num) hc hA
      hβ₁S hβ₁t (h₂ x hx) (hwait' x hx) (fun y hy => hpos y (h₁ y hy)) ?_ ?_ ?_ ?_ k hk).trans ?_
    · intro y hy m hm hmR
      have hrate' := (hθ y (h₁ y hy) m hm hmR).trans hsmall
      have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      dsimp only [μ]
      linarith only [hm', (abs_le.mp hrate').1]
    · intro m _ hm hmR e he
      have hh := hbig _ _ (hcrude β₁ (h₁ β₁ hβ₁S) m hm hmR e he).1 (hconst m hm hmR e).1
      exact hh.trans (mul_le_mul_of_nonneg_right (by unfold A; linarith only [sq_nonneg D]) (by positivity))
    · intro y hy e he
      exact (htop y (h₁ y hy) hy.2.1 e he).1.trans
        (mul_le_mul_of_nonneg_right (by unfold A; linarith [sq_nonneg D]) (by positivity))
    · intro y hy m _ hm hmR e he
      obtain ⟨hd,herr⟩ := (hode y (h₁ y hy) m hm hmR e he).1
      refine ⟨hd.sub_const _, (aux16_center_scalar hm e herr).trans ?_⟩
      have he' := mul_le_mul
        ((hθ y (h₁ y hy) m hm hmR.le).trans (mul_le_mul_of_nonneg_left hjc hD₀))
        (hconst m hm hmR.le e).1 (abs_nonneg _) (by positivity)
      unfold A
      nlinarith only [he', mul_nonneg hD₀ (Real.rpow_nonneg hj.le c)]
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hA
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold aux16_gain
      apply pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α := ℝ) R])
      omega
  have hF : 0 ≤ F := by unfold F aux16_gain; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  refine aux16_damped_on_history hL hr hrR g ν hj hj₁ (A := 2) (by norm_num) hc hH
    hβ₂S hβ₂t hβ₂' ht₂β (fun y hy => hpos y (h₁ y (h₂ y hy))) ?_ ?_ ?_ ?_ i hi
  · intro y hy m hm hmR
    have hyS := h₁ y (h₂ y hy)
    have hθ' := ((hθ y hyS m hm hmR).trans hsmall)
    have hu' := ((hu y hyS m hm hmR).trans hsmall)
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [ν]
    linarith only [hm', (abs_le.mp hθ').1, (abs_le.mp hu').1]
  · intro m _ hm hmR e he
    have hh := hbig _ _ (hcrude β₂ (h₁ β₂ (h₂ β₂ hβ₂S)) m hm hmR e he).2 (hconst m hm hmR e).2
    exact hh.trans (mul_le_mul_of_nonneg_right (by unfold H; linarith [sq_nonneg D]) (by positivity))
  · intro y hy e he
    exact (htop y (h₁ y (h₂ y hy)) (ht₁₂.trans hy.2.1) e he).2.trans
      (mul_le_mul_of_nonneg_right (by unfold H; linarith [sq_nonneg D]) (by positivity))
  · intro y hy m _ hm hmR e he
    have hyS := h₁ y (h₂ y hy)
    obtain ⟨hd,herr⟩ := (hode y hyS m hm hmR e he).2
    have hs := hscalar y hy m hm hmR.le e he
    refine ⟨hd.sub_const _, ?_⟩
    dsimp only [g, Y, ν]
    dsimp only [X,Y] at herr
    simp only [Real.toNNReal_coe] at herr
    have hcenter := aux16_center_spatial (β := y) (θ := θ m y) hm e
      (by simpa only [Real.toNNReal_coe] using herr) (by simpa only [f,X,Real.toNNReal_coe] using hs)
    simp only [Real.toNNReal_coe] at hcenter ⊢
    refine hcenter.trans ?_
    have hJ := mul_le_mul_of_nonneg_left hjc hD₀
    have hn := Real.rpow_nonneg hj.le c
    have hrate' := mul_le_mul ((hrate y hyS m hm hmR.le).trans hJ) (hconst m hm hmR.le e).2
      (abs_nonneg _) (by positivity)
    have hu' := (hu y hyS m hm hmR.le).trans hJ
    have hlast := mul_le_mul hu' (hconst m hm hmR.le e).1 (abs_nonneg _) (by positivity)
    have hm' : 2 * (1 + |uRate L y|) ≤ 4 := by linarith only [(hu y hyS m hm hmR.le).trans hsmall]
    have hsource := mul_le_mul_of_nonneg_right hm' (mul_nonneg hF hn)
    unfold H
    nlinarith only [hrate', hlast, hsource, mul_nonneg hD₀ hn]

/-- A top-rank phase comparison gives both boundary estimates used in the descent, with constants
uniform in the coarse window. -/
theorem aux16_boundary_curvature (R : ℕ) [NeZero R] (hR : 2 ≤ R)
    (c : ℝ) (hc : 0 < c) :
    ∀ (M c₀ A : ℝ), 0 < c₀ → 0 < A → ∀ (Cmom Cpiv : ℕ → ℝ),
    ∃ J : ℕ, 1 ≤ J ∧ ∃ C > (0 : ℝ),
    ∀ {L : ℕ} {β : ℝ≥0} {j : ℝ},
      1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β : ℝ) →
      0 < j → j ≤ 1 → c₀*j ≤ flowLambda L β → flowLambda L β ≤ 1 →
      c₀ ≤ flowG L β → flowB L β ≤ M →
      (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) →
      (∀ k, 1 ≤ k → k ≤ J →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k-1)) ≤ Cmom k ∧
        twoPointMoment L β (2*k) + sigmaMoment L β (2*k) ≤ Cmom k * corrLength L β ^ (2*k)) →
      (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
            (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2)) * susceptibility L β *
          (1 + volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (q+1))) ^ (1/2 : ℝ)) →
      let P (i : Fin R) (w : EuclideanSpace ℝ (Fin 6)) :=
        profilePsi w ^ 2 * ∫ p, profilePsi p ^ (R - i.val + 1) *
          profilePsi (p + w) ^ (i.val + 1) ∂omegaMeasure
      (∀ i : Fin R, i ≠ 0 → ∀ w, ‖w‖ ≤ 1 →
        ‖phasedCycleSum L β R i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β R : ℂ) -
          (P i w : ℂ)‖ ≤ A*j^c) →
      ∀ i : Fin R, i ≠ 0 →
        |normalizedCycleSum L β R (markVector [0,i]) - cycleConst R| ≤ C*j^(c/2) ∧
        |spatialCycleCoeff L β R i - spatialCycleConst R i.val| ≤ C*j^(c/2) := by
  obtain ⟨m,hm,H⟩ := aux16_phase_power_curvature R hR c hc
  intro M c₀ A hc₀ hA Cmom Cpiv
  obtain ⟨D,hD,hder⟩ := aux16_pointwise_derivatives (2*m) R M c₀ hc₀ Cmom Cpiv
  obtain ⟨B,hB,htop⟩ := H A (D * c₀ ^ (-2 : ℝ)) hA (by positivity)
  let J := max 3 (max (R*4+2) (2*(2*m)+1))
  refine ⟨J,by unfold J; omega,A+B,by positivity,?_⟩
  intro L β j hL hb hβ hj hj₁ hlo hhi hg hBM hsupport hvol hpiv P hph i hi
  have hx : 0 < (β : ℝ) := by linarith
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hlam := (mul_pos hc₀ hj).trans_le hlo
  have hξ := Auxiliary92.corrLength_pos hL hx hb
  have hU : 0 < cycleUnitU L β R := by
    unfold cycleUnitU
    positivity [Auxiliary243.flowG_pos hL hb,chiReal_pos hb']
  have hs := hder hL hb hβ hg hBM hlam hhi hsupport
    (fun k hk hk' => (hvol k hk (by unfold J; omega)).1)
    (hpiv (R*4) (by omega) (by unfold J; omega))
    (hvol (2*(2*m)+1) (by omega) (by unfold J; omega)).2 R hR le_rfl i hi
  have hpow : flowLambda L β ^ (-2 : ℝ) ≤ c₀ ^ (-2 : ℝ) * j ^ (-2 : ℝ) := by
    rw [← Real.mul_rpow hc₀.le hj.le]
    have hneg (x : ℝ) (hx : 0 ≤ x) : x ^ (-2 : ℝ) = (x ^ (2 : ℝ))⁻¹ := Real.rpow_neg hx 2
    rw [hneg _ hlam.le, hneg _ (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hlo (by norm_num))
  have hball (w : EuclideanSpace ℝ (Fin 6)) (hw : ‖w‖ ≤ 1) :
      ‖(corrLength L β)⁻¹ • w‖ * corrLength L β ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ),
      mul_right_comm, inv_mul_cancel₀ hξ.ne', one_mul]
    exact hw
  constructor
  · have hd := hph i hi 0 (by simp)
    simp only [smul_zero, add_zero, P] at hd
    exact (aux16_phase_scalar hL hb hR hU i hd).trans
      (mul_le_mul (le_add_of_nonneg_right hB.le)
        (Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by linarith)) (by positivity) (by positivity))
  · refine (htop L β j hj hj₁ hξ hU i hi
      (fun w hw => by simpa only [Real.toNNReal_coe] using (hs _ (hball w hw)).1)
      (hph i hi) (fun w hw e => ?_)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity))
    have he := (le_add_of_nonneg_right (div_nonneg (norm_nonneg _)
      (mul_nonneg (Auxiliary243.flowG_pos hL hb).le (chiReal_pos hb').le))).trans
      ((hs _ (hball w hw)).2.2 e)
    simp only [Function.comp_def, Real.toNNReal_coe] at he
    refine he.trans ?_
    convert mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ D * corrLength L β ^ (2*m) * cycleUnitU L β R by positivity) using 1
    ring

end Z6.Auxiliary2713.FixedRankSpatialCycleLawsOnHistory
