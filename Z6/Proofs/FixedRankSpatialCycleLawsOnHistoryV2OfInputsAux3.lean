module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.FixedRankSpatialCycleDescentAux
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import all Z6.Proofs.GenuineCycleTopRankProfileCurvature
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import Z6.Proofs.VolumeBiasedClusterLawsAndMeansTight
import Z6.Proofs.PhasedCycleGeneratorRemainder
import Z6.Proofs.VolumeMarkedFrequencyChange
import Z6.Assembly.PhiBounds
import Z6.Proofs.ScalarCycleTopRankValues
import all Z6.Proofs.SpatialCycleNormalizedCurvatureEquation
import all Z6.Proofs.ScalarTwoMarkCycleNormalizedHierarchy
import Z6.Proofs.PhasedCycleMergerEquationAndErrorPartBAux

/-! Window comparison and Fourier-to-curvature transfer. -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set Asymptotics ProbabilityTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
  DiscreteConvolution RealInnerProductSpace Classical

namespace Z6

namespace Auxiliary2713.FixedRankSpatialCycleLawsOnHistory

private theorem aux16_upper {s t d A B : ℝ} {time f μ : ℝ → ℝ}
    (_hst : s ≤ t) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (htime : ∀ x ∈ Icc s t, 0 < deriv time x)
    (hμ : ∀ x ∈ Icc s t, d ≤ μ x)
    (hi : f s ≤ A + B)
    (hf : ∀ x ∈ Icc s t, DifferentiableAt ℝ f x ∧
      deriv f x / deriv time x + μ x * f x ≤
        d * A + (d - 1 / 2) * (B * Real.exp (-(time x - time s) / 2))) :
    ∀ x ∈ Icc s t, f x ≤ A + B * Real.exp (-(time x - time s) / 2) := by
  let g := fun x => Real.exp (d * time x) *
    (f x - (A + B * Real.exp (-(time x - time s) / 2)))
  have hD (x : ℝ) (hx : x ∈ Icc s t) : DifferentiableAt ℝ g x := by
    have ht := (differentiableAt_of_deriv_ne_zero (htime x hx).ne').hasDerivAt
    exact ((ht.const_mul d).exp.mul ((hf x hx).1.hasDerivAt.sub
      ((((ht.sub_const (time s)).neg).div_const 2).exp.const_mul B |>.const_add A))).differentiableAt
  have hD' (x : ℝ) (hx : x ∈ Icc s t) (hg : 0 < g x) : deriv g x ≤ 0 := by
    obtain ⟨hfx, hf'⟩ := hf x hx
    have hx' := htime x hx
    have ht := (differentiableAt_of_deriv_ne_zero hx'.ne').hasDerivAt
    have hh := (((ht.sub_const (time s)).neg).div_const 2).exp.const_mul B
    have hfx₀ : 0 ≤ f x := by
      have he : 0 < f x - (A + B * Real.exp (-(time x - time s) / 2)) :=
        pos_of_mul_pos_right hg (Real.exp_pos _).le
      exact (add_nonneg hA (mul_nonneg hB (Real.exp_pos _).le)).trans (sub_pos.mp he).le
    have hm := mul_le_mul_of_nonneg_right
      ((add_le_add_right (mul_le_mul_of_nonneg_right (hμ x hx) hfx₀) _).trans hf') hx'.le
    rw [add_mul, div_mul_cancel₀ _ hx'.ne', add_mul] at hm
    have hdg : HasDerivAt g _ x := (ht.const_mul d).exp.mul (hfx.hasDerivAt.sub (hh.const_add A))
    rw [hdg.deriv]
    have hz := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (d * time x)).le (sub_nonpos.mpr hm)
    convert hz using 1
    simp only [Pi.neg_apply]
    ring
  have hs : g s ≤ 0 := by
    simpa [g] using mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (d * time s)).le
      (sub_nonpos.mpr hi)
  intro x hx
  by_contra! h
  have hgx : 0 < g x := mul_pos (Real.exp_pos _) (sub_pos.mpr h)
  let Z := Icc s x ∩ g ⁻¹' Iic 0
  have hZ : IsCompact Z := by
    have hcont : ContinuousOn g (Icc s x) := fun y hy =>
      (hD y ⟨hy.1,hy.2.trans hx.2⟩).continuousAt.continuousWithinAt
    exact isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hne : Z.Nonempty := ⟨s,⟨le_rfl,hx.1⟩,hs⟩
  have hy : sSup Z ∈ Z := hZ.sSup_mem hne
  have hin : Icc (sSup Z) x ⊆ Icc s t := fun u hu => ⟨hy.1.1.trans hu.1,hu.2.trans hx.2⟩
  have hm : AntitoneOn g (Icc (sSup Z) x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun u hu => (hD u (hin hu)).continuousAt.continuousWithinAt
    · exact fun u hu => (hD u (hin (interior_subset hu))).differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      refine hD' u ⟨hy.1.1.trans hu.1.le,hu.2.le.trans hx.2⟩ (lt_of_not_ge fun hn => ?_)
      exact hu.1.not_ge (le_csSup hZ.bddAbove ⟨⟨hy.1.1.trans hu.1.le,hu.2.le⟩,hn⟩)
  exact hgx.not_ge ((hm ⟨le_rfl,hy.1.2⟩ ⟨hy.1.2,le_rfl⟩ hy.1.2).trans hy.2)

private theorem aux16_compare {s t d A B : ℝ} {time f μ : ℝ → ℝ}
    (hst : s ≤ t) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (htime : ∀ x ∈ Icc s t, 0 < deriv time x)
    (hμ : ∀ x ∈ Icc s t, d ≤ μ x)
    (hi : |f s| ≤ A + B)
    (hf : ∀ x ∈ Icc s t, DifferentiableAt ℝ f x ∧
      |deriv f x / deriv time x + μ x * f x| ≤
        d * A + (d - 1 / 2) * (B * Real.exp (-(time x - time s) / 2))) :
    ∀ x ∈ Icc s t, |f x| ≤ A + B * Real.exp (-(time x - time s) / 2) := by
  have hp := aux16_upper hst hA hB htime hμ (abs_le'.mp hi).1
    (fun x hx => ⟨(hf x hx).1, (abs_le'.mp (hf x hx).2).1⟩)
  have hn := aux16_upper (f := -f) hst hA hB htime hμ (abs_le'.mp hi).2 (by
    intro x hx
    obtain ⟨hdiff, hb⟩ := hf x hx
    refine ⟨hdiff.neg, ?_⟩
    rw [hdiff.hasDerivAt.neg.deriv, neg_div, Pi.neg_apply, mul_neg, ← neg_add]
    exact (abs_le'.mp hb).2)
  exact fun x hx => abs_le'.mpr ⟨hp x hx, hn x hx⟩

@[expose] def aux16_gain (R r : ℕ) : ℝ := (4 * ((R : ℝ) + 4)) ^ (R - r)

private theorem aux16_gain_ge (R r : ℕ) : 1 ≤ aux16_gain R r := by
  apply one_le_pow₀
  linarith only [Nat.cast_nonneg (α := ℝ) R]

/-- Downward comparison with polynomial initial control on the given interval. -/
private theorem aux16_history_descent {r R L : ℕ} [NeZero r] [NeZero R]
    (coeff : ∀ (n : ℕ) [NeZero n], Fin n → ℝ → ℝ) (damping : ℕ → ℝ → ℝ)
    {s t ε Q : ℝ} (hr : 2 ≤ r) (hrR : r ≤ R) (hst : s ≤ t) (hε : 0 ≤ ε)
    (hQ : 0 ≤ Q)
    (htime : ∀ x ∈ Icc s t, 0 < deriv (flowTime L) x)
    (hμ : ∀ x ∈ Icc s t, ∀ n, 2 ≤ n → n ≤ R → 3 / 4 ≤ damping n x)
    (htop : ∀ x ∈ Icc s t, ∀ i : Fin R, i ≠ 0 →
      |coeff R i x| ≤ ε)
    (hinit : ∀ (n : ℕ) [NeZero n], 2 ≤ n → n ≤ R → ∀ i : Fin n, i ≠ 0 →
      |coeff n i s| ≤ Q)
    (hode : ∀ x ∈ Icc s t, ∀ (n : ℕ) [NeZero n], 2 ≤ n → n < R →
      ∀ i : Fin n, i ≠ 0 →
      DifferentiableAt ℝ (coeff n i) x ∧
        |deriv (coeff n i) x / deriv (flowTime L) x + damping n x * coeff n i x -
          (((i.val : ℝ) + 1) * coeff (n+1) i.succ x +
            ((n : ℝ) - i.val + 1) * coeff (n+1) i.castSucc x)| ≤ ε) :
    ∀ x ∈ Icc s t, ∀ i : Fin r, i ≠ 0 →
      |coeff r i x| ≤
        aux16_gain R r * (ε + Q * Real.exp (-(flowTime L x - flowTime L s) / 2)) := by
  let all (n : ℕ) := ∀ (_inst : NeZero n), 2 ≤ n → ∀ x ∈ Icc s t, ∀ i : Fin n, i ≠ 0 →
    |coeff n i x| ≤
      aux16_gain R n * (ε + Q * Real.exp (-(flowTime L x - flowTime L s) / 2))
  suffices h : all r from h inferInstance hr
  apply Nat.decreasingInduction (motive := fun n _ => all n) _ _ hrR
  · intro n hn ih inst hn2 x hx i hi
    let f := coeff n i
    let p := aux16_gain R n
    let p' := aux16_gain R (n+1)
    have hp := aux16_gain_ge R n
    have hp' := aux16_gain_ge R (n+1)
    have hp_eq : p = (4 * ((R : ℝ) + 4)) * p' := by
      simp only [p, p', aux16_gain, show R - n = R - (n+1) + 1 by omega, pow_succ']
    have hnR : (n : ℝ) ≤ R := by exact_mod_cast hn.le
    have hsum : 1 + ((n : ℝ) + 2) * p' ≤ ((3 : ℝ)/4 - 1/2) * p := by
      rw [hp_eq]
      calc
        1 + ((n : ℝ) + 2) * p' ≤ ((R : ℝ) + 4) * p' := by
          nlinarith only [hp', hnR, mul_nonneg (sub_nonneg.mpr hnR) (zero_le_one.trans hp')]
        _ = _ := by ring
    change |f x| ≤ p * (ε + Q * Real.exp (-(flowTime L x - flowTime L s) / 2))
    rw [mul_add, ← mul_assoc]
    have hp₀ := zero_le_one.trans hp
    refine aux16_compare (f := f) (d := (3 : ℝ)/4) (A := p * ε) (B := p * Q)
      hst (mul_nonneg hp₀ hε) (mul_nonneg hp₀ hQ) htime
      (fun z hz => hμ z hz n hn2 hn.le) ?_ ?_ x hx
    · exact (hinit n hn2 hn.le i hi).trans
        (le_add_of_nonneg_of_le (mul_nonneg (zero_le_one.trans hp) hε)
          (le_mul_of_one_le_left hQ hp))
    intro z hz
    obtain ⟨hder, herr⟩ := hode z hz n hn2 hn i hi
    let E := ε + Q * Real.exp (-(flowTime L z - flowTime L s) / 2)
    let F := deriv f z / deriv (flowTime L) z + damping n z * f z
    let u := coeff (n+1) i.succ z
    let v := coeff (n+1) i.castSucc z
    let a := (i.val : ℝ) + 1
    let b := (n : ℝ) - i.val + 1
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 ≤ b := by
      dsimp [b]
      linarith only [show (i.val : ℝ) ≤ n by exact_mod_cast i.isLt.le]
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hu : |u| ≤ p' * E := ih inferInstance (by omega) z hz i.succ (Fin.succ_ne_zero i)
    have hv : |v| ≤ p' * E := ih inferInstance (by omega) z hz i.castSucc
      (fun eq => hi (Fin.ext (congrArg (@Fin.val (n+1)) eq)))
    have he : |F - (a * u + b * v)| ≤ ε := herr
    refine ⟨hder, ?_⟩
    change |F| ≤ _
    calc
      |F| ≤ |F - (a*u+b*v)| + |a*u| + |b*v| := by
        calc
          |F| = |(F - (a*u+b*v)) + (a*u+b*v)| := by rw [sub_add_cancel]
          _ ≤ |F - (a*u+b*v)| + |a*u+b*v| := abs_add_le _ _
          _ ≤ _ := by rw [add_assoc]; exact add_le_add le_rfl (abs_add_le _ _)
      _ ≤ ε + (a * (p' * E)) + (b * (p' * E)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        exact add_le_add (add_le_add he (mul_le_mul_of_nonneg_left hu ha))
          (mul_le_mul_of_nonneg_left hv hb)
      _ ≤ (1 + ((n : ℝ) + 2) * p') * E := by
        have hsum' : a + b = (n : ℝ) + 2 := by dsimp [a,b]; ring
        have hεE : ε ≤ E := le_add_of_nonneg_right (by positivity)
        calc
          _ ≤ E + a * (p' * E) + b * (p' * E) :=
            add_le_add (add_le_add hεE le_rfl) le_rfl
          _ = _ := by rw [← hsum']; ring
      _ ≤ ((3 : ℝ)/4 - 1/2) * p * E := mul_le_mul_of_nonneg_right hsum hE
      _ ≤ _ := by dsimp [E]; nlinarith only [mul_nonneg (zero_le_one.trans hp) hε]
  · intro _ _ x hx i hi
    have he := mul_nonneg hQ (Real.exp_pos (-(flowTime L x - flowTime L s) / 2)).le
    simpa [aux16_gain] using (htop x hx i hi).trans (le_add_of_nonneg_right he)

-- The rank constants are fixed before choosing the length of the history.
private theorem aux16_after_wait {j c A D a t : ℝ} (hj : 0 < j)
    (hD : 0 ≤ D) (ht : a + (2 * (A + c)) * Real.log (1 / j) ≤ t) :
    D * (j ^ c + j ^ (-A) * Real.exp (-(t - a) / 2)) ≤ (2 * D) * j ^ c := by
  have he : Real.exp (-(t - a) / 2) ≤ j ^ (A + c) := by
    rw [Real.rpow_def_of_pos hj, Real.exp_le_exp]
    rw [Real.log_div one_ne_zero hj.ne', Real.log_one, zero_sub] at ht
    linarith only [ht, show 2 * (A + c) * -Real.log j =
      -(2 * (Real.log j * (A + c))) by ring]
  have hh := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hj.le (-A))
  rw [← Real.rpow_add hj, neg_add_cancel_left] at hh
  nlinarith only [mul_le_mul_of_nonneg_left hh hD, mul_comm (j ^ (-A)) (Real.exp (-(t - a) / 2))]

/-- Center the scalar hierarchy with its time-dependent damping. -/
theorem aux16_center_scalar {L r : ℕ} [NeZero r] {β : ℝ≥0} (hr : 2 ≤ r)
    (i : Fin r) {θ E : ℝ} :
    let X (n : ℕ) [NeZero n] (k : Fin n) (x : ℝ) :=
      normalizedCycleSum L x.toNNReal n (markVector [0,k])
    let f (n : ℕ) [NeZero n] (k : Fin n) (x : ℝ) := X n k x - cycleConst n
    let a := (i.val : ℝ) + 1
    let b := (r : ℝ) - i.val + 1
    |timeDeriv L (X r i) β + ((r : ℝ) - 1 + θ) * X r i β -
      (a * X (r+1) i.succ β + b * X (r+1) i.castSucc β)| ≤ E →
    |timeDeriv L (f r i) β + ((r : ℝ) - 1 + θ) * f r i β -
      (a * f (r+1) i.succ β + b * f (r+1) i.castSucc β)| ≤ E + |θ| * |cycleConst r| := by
  intro X f a b hE
  let T := timeDeriv L (X r i) β + ((r : ℝ) - 1 + θ) * X r i β -
    (a * X (r+1) i.succ β + b * X (r+1) i.castSucc β)
  have hrec := Auxiliary197.recurrence r hr
  have hsum : a + b = (r : ℝ) + 2 := by dsimp [a,b]; ring
  have eq : timeDeriv L (f r i) β + ((r : ℝ) - 1 + θ) * f r i β -
      (a * f (r+1) i.succ β + b * f (r+1) i.castSucc β) = T - θ * cycleConst r := by
    dsimp only [f, T, timeDeriv]
    rw [derivWithin_sub_const]
    linear_combination -(hrec) + hsum * cycleConst (r+1)
  rw [eq]
  exact (abs_sub _ _).trans (add_le_add hE (by rw [abs_mul]))

/-- Center the spatial hierarchy while retaining the perturbation of the diagonal coefficient. -/
theorem aux16_center_spatial {L r : ℕ} [NeZero r] {β : ℝ≥0} (hr : 2 ≤ r)
    (i : Fin r) {θ E S : ℝ} :
    let X (n : ℕ) [NeZero n] (j : Fin n) (x : ℝ) := spatialCycleCoeff L x.toNNReal n j
    let f (n : ℕ) [NeZero n] (j : Fin n) (x : ℝ) := X n j x - spatialCycleConst n j.val
    let c := normalizedCycleSum L β r (markVector [0,i])
    let a := (i.val : ℝ) + 1
    let b := (r : ℝ) - i.val + 1
    |timeDeriv L (X r i) β + ((r : ℝ) + θ + uRate L β) * X r i β -
        (a * X (r+1) i.succ β + b * X (r+1) i.castSucc β +
          2 * (1 + uRate L β) * c)| ≤ E → |c - cycleConst r| ≤ S →
    |timeDeriv L (f r i) β + ((r : ℝ) + θ + uRate L β) * f r i β -
      (a * f (r+1) i.succ β + b * f (r+1) i.castSucc β)| ≤
      E + (|θ| + |uRate L β|) * |spatialCycleConst r i.val| +
        2 * (1 + |uRate L β|) * S + 2 * |uRate L β| * |cycleConst r| := by
  intro X f c a b hE hS
  let v := uRate L β
  let σ := spatialCycleConst r i.val
  let T := timeDeriv L (X r i) β + ((r : ℝ) + θ + v) * X r i β -
    (a * X (r+1) i.succ β + b * X (r+1) i.castSucc β + 2 * (1 + v) * c)
  have eq : timeDeriv L (f r i) β + ((r : ℝ) + θ + v) * f r i β -
      (a * f (r+1) i.succ β + b * f (r+1) i.castSucc β) =
      (T - (θ + v) * σ) + 2 * (1 + v) * (c - cycleConst r) + 2 * v * cycleConst r := by
    dsimp only [f, T, timeDeriv]
    rw [derivWithin_sub_const]
    have hs := Auxiliary1051.sigma hr i.val
    simp only [Fin.val_succ, Fin.val_castSucc]
    dsimp only [σ, a, b]
    linear_combination -hs
  rw [eq]
  have hs : 0 ≤ S := (abs_nonneg _).trans hS
  have ha : |(θ + v) * σ| ≤ (|θ| + |v|) * |σ| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
  have hb : |2 * (1 + v) * (c - cycleConst r)| ≤ 2 * (1 + |v|) * S := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    have h := abs_add_le (1 : ℝ) v
    rw [abs_one] at h
    exact mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) hS (abs_nonneg _) (by positivity)
  have hd : |2 * v * cycleConst r| = 2 * |v| * |cycleConst r| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add ((abs_sub _ _).trans (add_le_add hE ha)) hb)) hd.le)

/-- Apply the finite-rank comparison with an initial polynomial bound on the actual history. The
remaining transient is a power of the history scale. -/
theorem aux16_damped_on_history {L r R : ℕ} [NeZero r] [NeZero R]
    (hL : 1 ≤ L) (hr : 2 ≤ r) (hrR : r ≤ R)
    (f : ∀ (n : ℕ) [NeZero n], Fin n → ℝ → ℝ) (damping : ℕ → ℝ → ℝ)
    {a b j A c D : ℝ} (hj : 0 < j) (hj1 : j < 1)
    (hA : 0 < A) (hc : 0 < c) (hD : 0 ≤ D)
    {βa β : ℝ≥0} :
    let S := fun x : ℝ≥0 => (x : ℝ≥0∞) < criticalIntensity L ∧ flowTime L x ∈ Icc a b
    S βa → flowTime L βa = a → S β →
    a + (2 * (A + c)) * Real.log (1 / j) ≤ flowTime L β →
    (∀ x : ℝ≥0, S x → 0 < (x : ℝ) ∧ 0 < flowG L x) →
    (∀ x : ℝ≥0, S x → ∀ n, 2 ≤ n → n ≤ R → 3 / 4 ≤ damping n x) →
    (∀ n [NeZero n], 2 ≤ n → n ≤ R → ∀ i : Fin n, i ≠ 0 →
      |f n i βa| ≤ D * j ^ (-A)) →
    (∀ x : ℝ≥0, S x → ∀ i : Fin R, i ≠ 0 →
      |f R i x| ≤ D * j ^ c) →
    (∀ x : ℝ≥0, S x → ∀ n [NeZero n], 2 ≤ n → n < R → ∀ i : Fin n, i ≠ 0 →
      DifferentiableAt ℝ (f n i) x ∧
        |timeDeriv L (f n i) x + damping n x * f n i x -
          (((i.val : ℝ) + 1) * f (n+1) i.succ x +
            ((n : ℝ) - i.val + 1) * f (n+1) i.castSucc x)| ≤ D * j ^ c) →
    ∀ i : Fin r, i ≠ 0 → |f r i β| ≤
      (2 * aux16_gain R r * D) * j ^ c := by
  intro S hβa ha hβ ht hp hμ hinit htop hode i hi
  have hlog : 0 < Real.log (1 / j) :=
    Real.log_pos ((lt_div_iff₀ hj).2 (by simpa using hj1))
  have hwait_nonneg : 0 ≤ 2 * (A + c) * Real.log (1 / j) := by positivity
  have hβab : (βa : ℝ) ≤ (β : ℝ) := Auxiliary774.le_of_flowTime_le hL
    (by simpa using hβa.1) β.coe_nonneg (by rw [ha]; linarith only [ht, hwait_nonneg])
  have hS (x : ℝ) (hx : x ∈ Icc (βa : ℝ) (β : ℝ)) : S x.toNNReal := by
    have hx₀ : 0 ≤ x := βa.coe_nonneg.trans hx.1
    have hβc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ.1
    have hxc := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβc
    constructor
    · simpa [Real.coe_toNNReal x hx₀, ← ENNReal.ofReal_coe_nnreal] using hxc
    · rw [Real.coe_toNNReal x hx₀]
      exact ⟨ha.symm.le.trans (Auxiliary774.flowTime_le_of_le hL βa.coe_nonneg hx.1 hxc),
        (Auxiliary774.flowTime_le_of_le hL hx₀ hx.2 hβc).trans hβ.2.2⟩
  have hspeed (x : ℝ) (hx : x ∈ Icc (βa : ℝ) (β : ℝ)) : 0 < deriv (flowTime L) x := by
    have hx₀ : 0 ≤ x := βa.coe_nonneg.trans hx.1
    obtain ⟨hx',hg⟩ := hp _ (hS x hx)
    rw [Real.coe_toNNReal x hx₀] at hx' hg
    have hxc : ENNReal.ofReal x < criticalIntensity L := by
      simpa [Real.coe_toNNReal x hx₀, ← ENNReal.ofReal_coe_nnreal] using (hS x hx).1
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx'), derivWithin_flowTime hx₀ hxc]
    exact mul_pos hg (chiReal_pos hxc)
  have h := aux16_history_descent (r := r) (R := R) (L := L) f damping hr hrR hβab
    (mul_nonneg hD (Real.rpow_nonneg hj.le c))
    (mul_nonneg hD (Real.rpow_nonneg hj.le (-A))) hspeed
    (fun x hx _ hn hnR => by
      simpa only [Real.coe_toNNReal x (βa.coe_nonneg.trans hx.1)] using hμ _ (hS x hx) _ hn hnR)
    (fun x hx => by
      simpa only [Real.coe_toNNReal x (βa.coe_nonneg.trans hx.1)] using htop _ (hS x hx))
    hinit
    (by
      intro x hx n inst hn hnR e he
      have hx₀ : 0 ≤ x := βa.coe_nonneg.trans hx.1
      have hx' : 0 < x := by simpa [Real.coe_toNNReal x hx₀] using (hp _ (hS x hx)).1
      have hs := hode _ (hS x hx) n hn hnR e he
      simpa only [Real.coe_toNNReal x hx₀, timeDeriv, derivWithin_of_mem_nhds (Ici_mem_nhds hx')]
        using hs) (β : ℝ) ⟨hβab, le_rfl⟩ i hi
  simp only [ha] at h
  refine h.trans ?_
  have hwait := aux16_after_wait hj
    (mul_nonneg (zero_le_one.trans (aux16_gain_ge R r)) hD) ht
  calc
    _ = (aux16_gain R r * D) * (j ^ c + j ^ (-A) * Real.exp (-(flowTime L β - a) / 2)) := by ring
    _ ≤ _ := hwait.trans_eq (by ring)

/-- Quantitative curvature comparison from the phased profile and high directional derivative bounds. -/
private theorem aux16_top_curvature (R : ℕ) [NeZero R] (hR : 2 ≤ R)
    (m : ℕ) (hm : 2 ≤ m) :
    ∀ i : Fin R, ∃ CI > (0 : ℝ), ∃ CP ≥ (0 : ℝ),
    ∀ (L : ℕ) (β : ℝ≥0) (ε K : ℝ), 0 < corrLength L β → 0 < cycleUnitU L β R →
      0 ≤ ε → 0 ≤ K →
      let F := phasedCycleSum L β R i
      let ξ := corrLength L β
      let U := cycleUnitU L β R
      let P := fun w : EuclideanSpace ℝ (Fin 6) =>
        profilePsi w ^ 2 * ∫ p, profilePsi p ^ (R - i.val + 1) *
          profilePsi (p + w) ^ (i.val + 1) ∂omegaMeasure
      (∀ w, ‖w‖ ≤ 1 → ContDiffAt ℝ ((2*m : ℕ) : WithTop ℕ∞) F (ξ⁻¹ • w)) →
      (∀ w, ‖w‖ ≤ 1 → ‖F (ξ⁻¹ • w) / (U : ℂ) - (P w : ℂ)‖ ≤ ε) →
      (∀ w, ‖w‖ ≤ 1 → ∀ e : Fin 6, ‖iteratedDeriv (2*m) (fun u : ℝ =>
        F (ξ⁻¹ • w + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤ K * ξ ^ (2*m) * U) →
      |spatialCycleCoeff L β R i - spatialCycleConst R i.val| ≤
        CI * (ε + ε ^ (1 - 1 / (m : ℝ)) * (K + CP) ^ (1 / (m : ℝ))) := by
  intro i
  have hi := i.isLt
  obtain ⟨hs, CP, hCP, hp⟩ :=
    Auxiliary861.profile_data (R - i.val + 1) (i.val + 1) (by omega) (2*m)
  obtain ⟨CI,hCI⟩ := Auxiliary861.core_curvature hm
  refine ⟨6 * |CI| + 1, by positivity, CP, hCP, ?_⟩
  intro L β ε K hξ hU hε hK F ξ U P hf htrace hjet
  have hb (w : EuclideanSpace ℝ (Fin 6)) (hw : ‖w‖ ≤ 1) :
      w ∈ Metric.closedBall 0 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have he := hCI F P ξ U ε K CP hξ hU hε hK hCP hf
    (fun w hw => hs w (hb w hw)) htrace hjet (fun w hw => (hp w (hb w hw)).2)
  have hc := Auxiliary861.neg_laplacian_profile R i.val hR hi
  change -(Laplacian.laplacian P 0) = _ at hc
  have hz : ξ ^ 2 = xiSqReal L β := Real.sq_sqrt (xiSqReal_nonneg L β)
  have hf' :
      |spatialCycleCoeff L β R i - spatialCycleConst R i.val| =
        |(Laplacian.laplacian F 0).re / (U * ξ ^ 2) - Laplacian.laplacian P 0| := by
    rw [← hc, hz]
    change |-(Laplacian.laplacian F 0).re / (U * xiSqReal L β) -
      -Laplacian.laplacian P 0| = _
    rw [show -(Laplacian.laplacian F 0).re / (U * xiSqReal L β) -
      -Laplacian.laplacian P 0 =
        -((Laplacian.laplacian F 0).re / (U * xiSqReal L β) - Laplacian.laplacian P 0) by rw [neg_div]; ring,
      abs_neg]
  rw [hf']
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith only [le_abs_self CI]

/-- The differentiability order needed for the Laplacian can be chosen from the Fourier error exponent
alone. -/
theorem aux16_phase_power_curvature (R : ℕ) [NeZero R] (hR : 2 ≤ R)
    (c : ℝ) (hc : 0 < c) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ A B : ℝ, 0 < A → 0 < B →
      ∃ C > (0 : ℝ), ∀ (L : ℕ) (β : ℝ≥0) (j : ℝ),
        0 < j → j ≤ 1 → 0 < corrLength L β → 0 < cycleUnitU L β R →
        ∀ i : Fin R, i ≠ 0 →
          let ξ := corrLength L β
          let U := cycleUnitU L β R
          let F := phasedCycleSum L β R i
          let P := fun w : EuclideanSpace ℝ (Fin 6) =>
            profilePsi w ^ 2 * ∫ p, profilePsi p ^ (R - i.val + 1) *
              profilePsi (p + w) ^ (i.val + 1) ∂omegaMeasure
          (∀ w, ‖w‖ ≤ 1 → ContDiffAt ℝ ((2*m : ℕ) : WithTop ℕ∞) F (ξ⁻¹ • w)) →
          (∀ w, ‖w‖ ≤ 1 → ‖F (ξ⁻¹ • w) / (U : ℂ) - (P w : ℂ)‖ ≤ A * j ^ c) →
          (∀ w, ‖w‖ ≤ 1 → ∀ e : Fin 6, ‖iteratedDeriv (2*m) (fun u : ℝ =>
            F (ξ⁻¹ • w + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤
              B * j ^ (-2 : ℝ) * ξ ^ (2*m) * U) →
          |spatialCycleCoeff L β R i - spatialCycleConst R i.val| ≤ C * j ^ (c/2) := by
  have hc2 : 0 < c / 2 := by positivity
  obtain ⟨m, hm, he⟩ := Auxiliary2977.PhasedCycleGeneratorRemainder.interpolation_order hc2
  have hm2 : 2 ≤ m := by
    by_contra! hm'
    have hm1 : m = 1 := by omega
    subst m
    norm_num at he
    linarith only [he, hc]
  let e : ℝ := c * (1 - 1 / (m : ℝ)) - 2 / (m : ℝ)
  have he' : c / 2 ≤ e := by
    dsimp [e]
    convert he using 1
    ring
  choose CI hCI CP hCP H using aux16_top_curvature R hR m hm2
  refine ⟨m, hm2, fun A B hA hB => ?_⟩
  let K (i : Fin R) : ℝ := CI i * (A + A ^ (1 - 1 / (m : ℝ)) * (B + CP i) ^ (1 / (m : ℝ)))
  have hn (i : Fin R) : 0 ≤ K i := by unfold K; positivity [hCI i, hCP i]
  let C := 1 + ∑ i, K i
  have hC : 0 < C := by
    unfold C
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => hn _)
  refine ⟨C,hC,?_⟩
  intro L β j hj hj1 hξ hU i _ ξ U F P hdiff hphase hjet
  have h := H i L β (A * j ^ c) (B * j ^ (-2 : ℝ)) hξ hU (by positivity) (by positivity)
    hdiff hphase hjet
  have hp := Auxiliary861.power_bound hm2 hc hA.le hB.le (hCP i) hj hj1 (rfl : e = _)
  have hK : K i ≤ C := (Finset.single_le_sum (s := Finset.univ) (fun i _ => hn i)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine h.trans ((mul_le_mul_of_nonneg_left hp (hCI i).le).trans ?_)
  rw [← mul_assoc]
  change K i * j ^ e ≤ _
  exact mul_le_mul hK (Real.rpow_le_rpow_of_exponent_ge hj hj1 he') (by positivity) hC.le

/-- The zero-frequency value of the top phased profile gives the scalar boundary value for the
two-mark hierarchy. -/
theorem aux16_phase_scalar {L R : ℕ} [NeZero R] {β : ℝ≥0} {j c C : ℝ}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hR : 2 ≤ R)
    (hU : 0 < cycleUnitU L β R) (i : Fin R) :
    ‖phasedCycleSum L β R i 0 / (cycleUnitU L β R : ℂ) -
      ((profilePsi (0 : EuclideanSpace ℝ (Fin 6)) ^ 2 *
        ∫ p, profilePsi p ^ (R - i.val + 1) * profilePsi p ^ (i.val + 1) ∂omegaMeasure : ℝ) : ℂ)‖ ≤
      C * j ^ c →
    |normalizedCycleSum L β R (markVector [0,i]) - cycleConst R| ≤ C * j ^ c := by
  intro h
  have hpow := (Auxiliary2986.ScalarCycleTopRankValues.power_integral hR).2
  have h0 : profilePsi (0 : EuclideanSpace ℝ (Fin 6)) = 1 := by simp [profilePsi]
  rw [h0, one_pow, one_mul] at h
  simp_rw [← pow_add, show R-i.val+1+(i.val+1) = R+2 by omega] at h
  have hh := (Complex.abs_re_le_norm _).trans h
  have hz := Auxiliary2977.SpatialCycleNormalizedCurvatureEquation.phase_zero hL hβ
    (Auxiliary2972.cycle_finite hβ _) hU (i := i)
  rw [Complex.sub_re, Complex.div_ofReal_re, Complex.ofReal_re, hpow, hz,
    mul_div_cancel_left₀ _ hU.ne'] at hh
  exact hh

/-- Move the initial time inside the history while retaining subcriticality. -/
theorem aux16_move_start {L : ℕ} (hL : 1 ≤ L) {a b t : ℝ} {βa β : ℝ≥0}
    (hβa : (βa : ℝ≥0∞) < criticalIntensity L) (ha : flowTime L βa = a)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hb : flowTime L β ≤ b)
    (hat : a ≤ t) (hbt : t ≤ flowTime L β) :
    ∃ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L ∧ flowTime L βt = t ∧
      flowTime L βt ∈ Icc a b := by
  have hβab : (βa : ℝ) ≤ (β : ℝ) := Auxiliary774.le_of_flowTime_le hL
    (by simpa using hβa) β.coe_nonneg (by rw [ha]; exact hat.trans hbt)
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨u,hu,ht⟩ := Auxiliary774.exists_time hL βa.coe_nonneg hβab hb' (ha.le.trans hat) hbt
  have hu₀ : 0 ≤ u := βa.coe_nonneg.trans hu.1
  have hu' : (↑u.toNNReal : ℝ≥0∞) < criticalIntensity L := by
    simpa only [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hu₀] using
      (ENNReal.ofReal_le_ofReal hu.2).trans_lt hb'
  refine ⟨u.toNNReal,hu',?_,?_⟩
  · simpa only [Real.coe_toNNReal _ hu₀] using ht
  · rw [Real.coe_toNNReal _ hu₀, ht]
    exact ⟨hat,hbt.trans hb⟩

end Auxiliary2713.FixedRankSpatialCycleLawsOnHistory

end Z6
