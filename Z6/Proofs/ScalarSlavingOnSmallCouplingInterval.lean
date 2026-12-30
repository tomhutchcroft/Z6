module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters

/-! # Scalar slaving on a small coupling interval -/

public section

open Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace Auxiliary736

/-- One-sided decay comparison for a linear scalar ODE with damping at least one half. -/
private theorem decay_one (s₀ T K : ℝ) (ψ a r : ℝ → ℝ) (hK : 0 ≤ K)
    (hψ : ∀ t ∈ Set.Icc s₀ T, HasDerivAt ψ (r t - a t * ψ t) t)
    (ha : ∀ t ∈ Set.Icc s₀ T, 1 / 2 ≤ a t) (hr : ∀ t ∈ Set.Icc s₀ T, |r t| ≤ K) :
    ∀ t ∈ Set.Icc s₀ T, ψ t ≤ |ψ s₀| * Real.exp (-(t - s₀) / 2) + 2 * K := by
  intro t ht
  apply le_of_forall_pos_le_add
  intro η hη
  set K' := K + η / 2 with hK'
  set P := |ψ s₀| with hP
  have hP0 : 0 ≤ P := abs_nonneg _
  have he : ∀ x : ℝ, HasDerivAt (fun x => Real.exp (-(x - s₀) / 2))
      (Real.exp (-(x - s₀) / 2) * (-1 / 2)) x := by
    intro x
    have h := ((((hasDerivAt_id x).sub_const s₀).neg).div_const 2).exp
    exact h.congr_deriv (by simp)
  have hB : ∀ x : ℝ, HasDerivAt
      (fun x => P * Real.exp (-(x - s₀) / 2) + 2 * K' * (1 - Real.exp (-(x - s₀) / 2)))
      (P * (Real.exp (-(x - s₀) / 2) * (-1 / 2)) +
        2 * K' * (0 - Real.exp (-(x - s₀) / 2) * (-1 / 2))) x := by
    intro x
    exact ((he x).const_mul P).add (((hasDerivAt_const x (1 : ℝ)).sub (he x)).const_mul (2 * K'))
  have hmain := image_le_of_deriv_right_lt_deriv_boundary
    (f := ψ) (f' := fun x => r x - a x * ψ x) (a := s₀) (b := T)
    (fun x hx => (hψ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hψ x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (B := fun x => P * Real.exp (-(x - s₀) / 2) + 2 * K' * (1 - Real.exp (-(x - s₀) / 2)))
    (by simp [hP, le_abs_self]) hB
    (by
      intro x hx hxB
      have hx' : x ∈ Set.Icc s₀ T := Set.Ico_subset_Icc_self hx
      have hepos := Real.exp_pos (-(x - s₀) / 2)
      have hele : Real.exp (-(x - s₀) / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith [hx.1]
      have hK'0 : 0 ≤ K' := by positivity
      have hB0 : 0 ≤ P * Real.exp (-(x - s₀) / 2) +
          2 * K' * (1 - Real.exp (-(x - s₀) / 2)) := by
        have : 0 ≤ 1 - Real.exp (-(x - s₀) / 2) := by linarith
        positivity
      have h1 := mul_le_mul_of_nonneg_right (ha x hx') hB0
      have h2 := (abs_le.mp (hr x hx')).2
      change r x - a x * ψ x < _
      rw [hxB]
      linarith [h1, h2, hη, hK'])
  have := hmain ht
  have hele : Real.exp (-(t - s₀) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [ht.1]
  have hepos := Real.exp_pos (-(t - s₀) / 2)
  rw [hK'] at this
  nlinarith [this, hele, hepos]

/-- Two-sided decay. -/
private theorem decay (s₀ T K : ℝ) (φ a r : ℝ → ℝ) (hK : 0 ≤ K)
    (hφ : ∀ t ∈ Set.Icc s₀ T, HasDerivAt φ (r t - a t * φ t) t)
    (ha : ∀ t ∈ Set.Icc s₀ T, 1 / 2 ≤ a t) (hr : ∀ t ∈ Set.Icc s₀ T, |r t| ≤ K) :
    ∀ t ∈ Set.Icc s₀ T, |φ t| ≤ |φ s₀| * Real.exp (-(t - s₀) / 2) + 2 * K := by
  intro t ht
  have h1 := decay_one s₀ T K φ a r hK hφ ha hr t ht
  have h2 := decay_one s₀ T K (fun s => -φ s) a (fun s => -r s) hK
    (fun t ht => by
      have := (hφ t ht).neg
      convert this using 1
      ring)
    ha (fun t ht => by simpa using hr t ht) t ht
  simp only [abs_neg] at h2
  exact abs_le.mpr ⟨by linarith [h2], h1⟩

/-- Component estimate after dividing by `lam`. -/
private theorem comp (s₀ T K : ℝ) (lam d E A R : ℝ → ℝ) (hK : 0 ≤ K) (hsT : s₀ ≤ T)
    (hlam : ∀ t ∈ Set.Icc s₀ T, 0 < lam t ∧ HasDerivAt lam (d t) t)
    (hE : ∀ t ∈ Set.Icc s₀ T, HasDerivAt E (R t - A t * E t) t)
    (hA : ∀ t ∈ Set.Icc s₀ T, 1 / 2 ≤ A t + d t / lam t)
    (hR : ∀ t ∈ Set.Icc s₀ T, |R t| ≤ K * lam t) :
    ∀ t ∈ Set.Icc s₀ T,
      |E t| ≤ |E s₀| / lam s₀ * Real.exp (-(t - s₀) / 2) * lam t + 2 * K * lam t := by
  have hd := decay s₀ T K (fun s => E s / lam s) (fun t => A t + d t / lam t)
    (fun t => R t / lam t) hK
    (fun t ht => by
      have h := (hE t ht).div (hlam t ht).2 (hlam t ht).1.ne'
      convert h using 1
      have := (hlam t ht).1.ne'
      field_simp
      ring)
    hA
    (fun t ht => by
      have hl := (hlam t ht).1
      rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
      exact hR t ht)
  intro t ht
  have hl := (hlam t ht).1
  have hl0 := (hlam s₀ ⟨le_rfl, hsT⟩).1
  have h := hd t ht
  rw [abs_div, abs_of_pos hl] at h
  rw [abs_div, abs_of_pos hl0] at h
  rw [div_le_iff₀ hl] at h
  calc |E t| ≤ _ := h
    _ = _ := by ring

/-- Pointwise algebra for the scalar slaving estimate. -/
private theorem pointwise (C C' ls ε l g v u FV FS : ℝ) (hC : 0 < C) (_hC' : 0 < C')
    (hl : 0 < l) (hlC : l ≤ C' * ls) (hc : C * l ≤ 1 / 4)
    (hsum : |g| + |v| + |u| ≤ C * l) (hd : |(2 * v - 3 * u) * l| ≤ C * l ^ 2)
    (hb : |g + 3 * l| ≤ ε * l) (ha1 : |FV + 15 * l| ≤ ε * l)
    (ha2 : |FS + (13 / 2) * l| ≤ ε * l) :
    3 / 4 ≤ 1 + g + v / 3 ∧ 3 / 4 ≤ 1 + g + u ∧ |2 * v - 3 * u| ≤ C * l ∧
      |FV - 3 * g + 6 * (1 + g + v / 3) * l + 6 * ((2 * v - 3 * u) * l)|
        ≤ (4 * ε + 12 * C * C' * ls) * l ∧
      |FS - 2 * g + (1 + g + u) * (l / 2) + (2 * v - 3 * u) * l / 2|
        ≤ (4 * ε + 12 * C * C' * ls) * l := by
  have gp := abs_nonneg g
  have vp := abs_nonneg v
  have up := abs_nonneg u
  have g1 := neg_abs_le g
  have v1 := neg_abs_le v
  have u1 := neg_abs_le u
  have g2 := le_abs_self g
  have v2 := le_abs_self v
  have u2 := le_abs_self u
  have hdd : |2 * v - 3 * u| ≤ C * l := by
    have h : |2 * v - 3 * u| * l ≤ (C * l) * l := by
      calc |2 * v - 3 * u| * l = |(2 * v - 3 * u) * l| := by
            rw [abs_mul, abs_of_pos hl]
        _ ≤ C * l ^ 2 := hd
        _ = (C * l) * l := by ring
    exact le_of_mul_le_mul_right h hl
  have hgv : |l * (g + v / 3)| ≤ C * l ^ 2 := by
    rw [abs_mul, abs_of_pos hl]
    have : |g + v / 3| ≤ C * l := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left this hl.le]
  have hgu : |l * (g + u)| ≤ C * l ^ 2 := by
    rw [abs_mul, abs_of_pos hl]
    have : |g + u| ≤ C * l := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left this hl.le]
  have hl2 : C * l ^ 2 ≤ C * C' * ls * l := by
    have := mul_le_mul_of_nonneg_left hlC (mul_nonneg hC.le hl.le)
    nlinarith [this]
  have ea := abs_le.mp ha1
  have eb := abs_le.mp hb
  have ea2 := abs_le.mp ha2
  have ed := abs_le.mp hd
  have egv := abs_le.mp hgv
  have egu := abs_le.mp hgu
  refine ⟨by linarith, by linarith, hdd, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith [ea.1, ea.2, eb.1, eb.2, ed.1, ed.2, egv.1, egv.2, hl2]
  · rw [abs_le]
    constructor <;> linarith [ea2.1, ea2.2, eb.1, eb.2, ed.1, ed.2, egu.1, egu.2, hl2]

end Auxiliary736

/-- Conditional form of `scalar_slaving_on_small_coupling_interval`. -/
theorem scalar_slaving_on_small_coupling_interval_of_inputs
    (_h_scalar_evolution : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) β ∧
        timeDeriv L (vRate L) β + (1 + gRate L β + vRate L β / 3) * vRate L β =
          (derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
                (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
              2 / 3 * vRate L β ^ 2) - 3 * gRate L β) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (uRate L) (Set.Ici 0) β ∧
        timeDeriv L (uRate L) β + (1 + gRate L β + uRate L β) * uRate L β =
          (derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
                (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β) -
            2 * gRate L β) ∧
      (DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        timeDeriv L (flowLambda L) β = (2 * vRate L β - 3 * uRate L β) * flowLambda L β))
    (C C' : ℝ) (hC : 0 < C) (hC' : 0 < C') :
    ∃ lam₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ),
    ∀ (s₀ T ε ε₀ : ℝ), s₀ ≤ T → 0 < ε → 0 < ε₀ →
    ∀ (g v u lam F_V F_S : ℝ → ℝ),
      lam s₀ ≤ lam₀ →
      (∀ t ∈ Set.Icc s₀ T,
        0 < lam t ∧ lam t ≤ C' * lam s₀ ∧
        HasDerivAt lam ((2 * v t - 3 * u t) * lam t) t ∧
        HasDerivAt v (F_V t - 3 * g t - (1 + g t + v t / 3) * v t) t ∧
        HasDerivAt u (F_S t - 2 * g t - (1 + g t + u t) * u t) t ∧
        |g t| + |v t| + |u t| ≤ C * lam t ∧
        |(2 * v t - 3 * u t) * lam t| ≤ C * lam t ^ 2 ∧
        |g t + 3 * lam t| ≤ ε * lam t ∧ |F_V t + 15 * lam t| ≤ ε * lam t ∧
        |F_S t + (13 / 2) * lam t| ≤ ε * lam t) →
      |v s₀ + 6 * lam s₀| + |u s₀ + lam s₀ / 2| ≤ ε₀ * lam s₀ →
      ∀ t ∈ Set.Icc s₀ T,
        |v t + 6 * lam t| + |u t + lam t / 2| ≤
          C₁ * (ε + lam s₀) * lam t + 2 * ε₀ * Real.exp (-(t - s₀) / 2) * lam t := by
  refine ⟨1 / (4 * C * C'), by positivity, 16 + 48 * C * C', by positivity, ?_⟩
  intro s₀ T ε ε₀ hsT hε hε₀ g v u lam F_V F_S hls' H h0 t ht
  have hs0 : s₀ ∈ Set.Icc s₀ T := ⟨le_rfl, hsT⟩
  have hlsp : 0 < lam s₀ := (H s₀ hs0).1
  have hq : C * C' * (1 / (4 * C * C')) = 1 / 4 := by field_simp
  set ls := lam s₀ with hls
  set K := 4 * ε + 12 * C * C' * ls with hKdef
  have hK0 : 0 ≤ K := by positivity
  -- pointwise facts
  have hCl : ∀ t ∈ Set.Icc s₀ T, C * lam t ≤ 1 / 4 := by
    intro t ht
    obtain ⟨_, hlC, -⟩ := H t ht
    have h1 : C * lam t ≤ C * (C' * ls) := mul_le_mul_of_nonneg_left hlC hC.le
    have h2 : C * (C' * ls) ≤ C * (C' * (1 / (4 * C * C'))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hls' hC'.le) hC.le
    have h3 : C * (C' * (1 / (4 * C * C'))) = 1 / 4 := by rw [← mul_assoc]; exact hq
    linarith
  have hpt : ∀ t ∈ Set.Icc s₀ T,
      3 / 4 ≤ 1 + g t + v t / 3 ∧ 3 / 4 ≤ 1 + g t + u t ∧
      |2 * v t - 3 * u t| ≤ C * lam t ∧
      |F_V t - 3 * g t + 6 * (1 + g t + v t / 3) * lam t + 6 * ((2 * v t - 3 * u t) * lam t)|
        ≤ K * lam t ∧
      |F_S t - 2 * g t + (1 + g t + u t) * (lam t / 2) + (2 * v t - 3 * u t) * lam t / 2|
        ≤ K * lam t := by
    intro t ht
    obtain ⟨hl, hlC, -, -, -, hsum, hd, hb, ha1, ha2⟩ := H t ht
    exact Auxiliary736.pointwise C C' ls ε (lam t) (g t) (v t) (u t) (F_V t) (F_S t) hC hC' hl hlC
      (hCl t ht) hsum hd hb ha1 ha2
  have hlam : ∀ t ∈ Set.Icc s₀ T, 0 < lam t ∧ HasDerivAt lam ((2 * v t - 3 * u t) * lam t) t :=
    fun t ht => ⟨(H t ht).1, (H t ht).2.2.1⟩
  have hdiv : ∀ t ∈ Set.Icc s₀ T, (2 * v t - 3 * u t) * lam t / lam t = 2 * v t - 3 * u t :=
    fun t ht => mul_div_cancel_right₀ _ (hlam t ht).1.ne'
  have hv := Auxiliary736.comp s₀ T K lam (fun t => (2 * v t - 3 * u t) * lam t)
    (fun s => v s + 6 * lam s) (fun t => 1 + g t + v t / 3)
    (fun t => F_V t - 3 * g t + 6 * (1 + g t + v t / 3) * lam t + 6 * ((2 * v t - 3 * u t) * lam t))
    hK0 hsT hlam
    (fun t ht => by
      have h := (H t ht).2.2.2.1.add ((H t ht).2.2.1.const_mul 6)
      convert h using 1
      ring)
    (fun t ht => by
      simp only [hdiv t ht]
      have := hpt t ht
      have hc := hCl t ht
      have a1 := neg_abs_le (2 * v t - 3 * u t)
      linarith [this.1, this.2.2.1])
    (fun t ht => (hpt t ht).2.2.2.1)
  have hu := Auxiliary736.comp s₀ T K lam (fun t => (2 * v t - 3 * u t) * lam t)
    (fun s => u s + lam s / 2) (fun t => 1 + g t + u t)
    (fun t => F_S t - 2 * g t + (1 + g t + u t) * (lam t / 2) + (2 * v t - 3 * u t) * lam t / 2)
    hK0 hsT hlam
    (fun t ht => by
      have h := (H t ht).2.2.2.2.1.add ((H t ht).2.2.1.div_const 2)
      convert h using 1
      ring)
    (fun t ht => by
      simp only [hdiv t ht]
      have := hpt t ht
      have hc := hCl t ht
      have a1 := neg_abs_le (2 * v t - 3 * u t)
      linarith [this.2.1, this.2.2.1])
    (fun t ht => (hpt t ht).2.2.2.2)
  have h1 := hv t ht
  have h2 := hu t ht
  have hl := (H t ht).1
  have hX : (|v s₀ + 6 * ls| + |u s₀ + ls / 2|) / ls ≤ ε₀ := by
    rw [div_le_iff₀ hlsp]; exact h0
  have hepos := Real.exp_pos (-(t - s₀) / 2)
  have hXe : (|v s₀ + 6 * ls| + |u s₀ + ls / 2|) / ls * Real.exp (-(t - s₀) / 2) * lam t
      ≤ ε₀ * Real.exp (-(t - s₀) / 2) * lam t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX hepos.le) hl.le
  have hKl : 4 * K * lam t ≤ (16 + 48 * C * C') * (ε + ls) * lam t := by
    have : 4 * K = 16 * ε + 48 * C * C' * ls := by rw [hKdef]; ring
    rw [this]
    have h3 : 0 ≤ 16 * ε := by positivity
    have h4 : 0 ≤ C * C' * ls := by positivity
    have h5 : 0 ≤ 16 * C * C' * ε := by positivity
    have h6 : 0 ≤ 16 * C * C' * ls := by positivity
    have h7 : 0 ≤ C * C' * ε := by positivity
    linarith [mul_nonneg h7 hl.le, mul_nonneg h4 hl.le, mul_nonneg hε.le hl.le, mul_nonneg hlsp.le hl.le]
  have e1 : |v s₀ + 6 * ls| / ls * Real.exp (-(t - s₀) / 2) * lam t +
      |u s₀ + ls / 2| / ls * Real.exp (-(t - s₀) / 2) * lam t =
      (|v s₀ + 6 * ls| + |u s₀ + ls / 2|) / ls * Real.exp (-(t - s₀) / 2) * lam t := by ring
  have hmul : 0 ≤ ε₀ * Real.exp (-(t - s₀) / 2) * lam t := by positivity
  have h1' : |v t + 6 * lam t| ≤ |v s₀ + 6 * ls| / ls * Real.exp (-(t - s₀) / 2) * lam t
      + 2 * K * lam t := h1
  have h2' : |u t + lam t / 2| ≤ |u s₀ + ls / 2| / ls * Real.exp (-(t - s₀) / 2) * lam t
      + 2 * K * lam t := h2
  linarith [h1', h2', e1, hXe, hKl, hmul]

end Z6
