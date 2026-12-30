module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ClockRadialProfilePushforwardIntegral
import Z6.Proofs.ClockFilteredClosureVolumeVarianceAux

/-!
# Filtered volume-clock variance

The three transferred quadratic coefficients give the variance and its radial model. The stopped
inverse-scale estimate absorbs the finite-scale correction into an error with fixed power, base,
and exponent.
-/

public section
open MeasureTheory ProbabilityTheory UnitAddTorus Filter Classical Set Asymptotics
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped ComplexConjugate Pointwise BigOperators ContDiff Classical
namespace Z6

open Auxiliary692

private lemma aux36_filtered_test {n : ℝ} (hn : 1 ≤ n) (m : ℕ)
    {μ : Measure Auxiliary692.Space} {f : ℝ → Auxiliary692.Space → ℝ}
    (hi : Integrable (f 0) μ)
    (he : ∀ z p, f z p = f 0 p * clockTest n z p.2) :
    let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
    Integrable (fun p => f 0 p * W p.2) μ ∧
    clockFilter m (fun z => ∫ p, f z p ∂μ) = ∫ p, f 0 p * W p.2 ∂μ := by
  have e : (fun z => ∫ p, f z p ∂μ) = fun z => ∫ p, f 0 p * clockTest n z p.2 ∂μ := by
    funext z
    exact integral_congr_ae (ae_of_all _ (he z))
  rw [e]
  exact filter_integral hn m (f 0) hi

private lemma aux36_error_three {s : Finset (ℕ × ℕ)} (d e : ℕ × ℕ → ℝ)
    (h₁ : (2,0) ∈ s) (h₂ : (1,1) ∈ s) (h₃ : (0,2) ∈ s)
    {x y z B : ℝ} (hx : x = 2 * (d (2,0) - d (1,1) + d (0,2)))
    (hy : y + z = 2 * (e (2,0) - e (1,1) + e (0,2)))
    (he : (∑ ij ∈ s, |d ij - e ij|) ≤ B) :
    |x - y| ≤ 6 * B + |z| := by
  have hd (i) (hi : i ∈ s) : |d i - e i| ≤ B :=
    (Finset.single_le_sum (f := fun j => |d j - e j|) (fun _ _ => abs_nonneg _) hi).trans he
  have ha := abs_le.mp (hd _ h₁)
  have hb := abs_le.mp (hd _ h₂)
  have hc := abs_le.mp (hd _ h₃)
  rw [abs_le]
  constructor <;> linarith [le_abs_self z, neg_le_abs z]

private lemma aux36_closure_eq {n : ℝ} (hn : 1 ≤ n) (m : ℕ) (L : ℕ) (β : ℝ≥0) :
    let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
    let V (Z : ℝ) (N : ℕ) := (Z - scaledClock n N) ^ 2 * W N
    let test (ij : ℕ × ℕ) (z Z : ℝ) (N : ℕ) :=
      clockTest n z N * Z ^ ij.1 * scaledClock n N ^ ij.2 /
        ((ij.1.factorial : ℝ) * (ij.2.factorial : ℝ))
    let data (ij : ℕ × ℕ) (z : ℝ) := clockClosure L β (test ij z)
    let d (ij : ℕ × ℕ) := clockFilter m (data ij)
    let ok (ij : ℕ × ℕ) := Integrable (fun p : Finset Site × ℕ =>
      test ij 0 (normalizedVolume L β p.1) p.2) (clockClosureMeasure L β)
    ok (2,0) → ok (1,1) → ok (0,2) →
    Integrable (fun p : Finset Site × ℕ => V (normalizedVolume L β p.1) p.2)
      (clockClosureMeasure L β) ∧
    clockClosure L β V = 2 * (d (2,0) - d (1,1) + d (0,2)) := by
  intro W V test data d ok ha hb hc
  let t (ij : ℕ × ℕ) (z : ℝ) (p : Auxiliary692.Space) := test ij z (normalizedVolume L β p.1) p.2
  let a (ij : ℕ × ℕ) (p : Auxiliary692.Space) := t ij 0 p * W p.2
  have rel (ij) (hi : ok ij) : Integrable (a ij) (clockClosureMeasure L β) ∧
      d ij = ∫ p, a ij p ∂clockClosureMeasure L β := by
    apply aux36_filtered_test hn m (f := t ij) hi
    intro z p
    simp [t, test, clockTest]
    ring
  obtain ⟨ia,ea⟩ := rel _ ha
  obtain ⟨ib,eb⟩ := rel _ hb
  obtain ⟨ic,ec⟩ := rel _ hc
  rw [ea,eb,ec]
  apply integral_combo ia ib ic
  intro p
  norm_num [a, t, test, clockTest, V, Nat.factorial]
  ring

private lemma aux36_radial_eq {n : ℝ} (hn : 0 < n) (m : ℕ)
    (hi : Integrable (mainTerm m) clockRadialMeasure)
    (hj : Integrable (smallTerm n m) clockRadialMeasure)
    (hs : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
      ContDiffAt ℝ m (fun z : ℝ => clockRadialKernel z r ^ k) (1/4) ∧
      clockFilter m (fun z : ℝ => clockRadialKernel z r ^ k) = Q m k r) :
    let coeff (ij : ℕ × ℕ) (r z : ℝ) := (clockFiniteResolvent n z r).coeff
      (Finsupp.single (0 : Fin 2) ij.1 + Finsupp.single (1 : Fin 2) ij.2)
    let model (ij : ℕ × ℕ) (w : EuclideanSpace ℝ (Fin 6)) :=
      let r := profilePsi w
      r ^ 2 * clockMarkWeight 2 r * clockFilter m (coeff ij r)
    let e (ij : ℕ × ℕ) := ∫ w, model ij w ∂omegaMeasure
    let ok (ij : ℕ × ℕ) :=
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ m (coeff ij r) (1/4)) ∧
      Integrable (model ij) omegaMeasure
    ok (2,0) → ok (1,1) → ok (0,2) →
    (∀ r z : ℝ, 1 + z*r ≠ 0 →
      2 * (coeff (2,0) r z - coeff (1,1) r z + coeff (0,2) r z) =
        r * clockRadialKernel z r ^ 2 * (1 + (1 - z/n)/n) +
          2*r^2*(z/n)^2*clockRadialKernel z r ^ 3) →
    (∫ r, mainTerm m r ∂clockRadialMeasure) + (∫ r, smallTerm n m r ∂clockRadialMeasure) =
      2 * (e (2,0) - e (1,1) + e (0,2)) := by
  intro coeff model e ok ha hb hc he
  obtain ⟨hm,hm'⟩ := measurable_terms n m
  have hp := (clock_radial_profile_pushforward_integral
    (fun r => mainTerm m r + smallTerm n m r) (hm.add hm') (hi.add hj)).2
  rw [← integral_add hi hj, ← hp]
  refine (integral_combo ha.2 hb.2 hc.2 ?_).2
  intro w
  have hr : 0 < profilePsi w := by unfold profilePsi; positivity
  have hr' : profilePsi w ≤ 1 := by
    unfold profilePsi
    exact div_le_self zero_le_one (le_add_of_nonneg_right (by positivity))
  have hx : profilePsi w ∈ Set.Icc (0:ℝ) 1 := ⟨hr.le,hr'⟩
  exact model_eq hn hr (hs _ ⟨hr,hr'⟩) _ _ _ (ha.1 _ hx) (hb.1 _ hx) (hc.1 _ hx) (he _)

private lemma aux36_finish {x y z A B D c lam n : ℝ} {m : ℕ} (hc : 0 < c)
    (hA : 0 < A) (hn : n⁻¹ ≤ D * lam ^ c)
    (hy : y ≤ 6*A*clockFilterKernel m 1 / (m : ℝ)^2)
    (hz : |z| ≤ 84*A*8^m/n)
    (he : |x-y| ≤ 6 * (B * 8^m * lam ^ c) + |z|) :
    let E : List ClockErrorTerm :=
      [⟨6*B + 84*A*D, 0, ⟨8,by norm_num⟩, ⟨c,hc⟩⟩]
    |x-y| ≤ clockAdmissibleError E m lam ∧
    x ≤ 84*A*clockFilterKernel m 1 / (m : ℝ)^2 + clockAdmissibleError E m lam := by
  intro E
  have herr : |x-y| ≤ clockAdmissibleError E m lam := by
    apply he.trans
    apply (add_le_add_right hz _).trans
    rw [div_eq_mul_inv]
    apply (add_le_add_right (mul_le_mul_of_nonneg_left hn
      (by positivity : 0 ≤ 84*A*8^m)) _).trans
    simp [E, clockAdmissibleError]
    exact le_of_eq (by ring)
  have hk : 0 ≤ clockFilterKernel m 1 := by rw [clockFilterKernel_one]; positivity
  have hy' : y ≤ 84*A*clockFilterKernel m 1 / (m : ℝ)^2 := hy.trans (by gcongr; norm_num)
  exact ⟨herr, by linarith only [hy', (le_abs_self (x-y)).trans herr]⟩

theorem clock_filtered_closure_volume_variance_of_inputs_v2
    (h_clock_filtered_finite_coefficient_comparison : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ m ≥ 3 * q + 10,
          let n := clockScale L β
          let pairs := ((Finset.range 3) ×ˢ (Finset.range 3)).filter fun ij => ij.1 + ij.2 ≤ 2
          let test (ij : ℕ × ℕ) (z Z : ℝ) (N : ℕ) :=
            clockTest n z N * Z ^ ij.1 * scaledClock n N ^ ij.2 /
              ((ij.1.factorial : ℝ) * (ij.2.factorial : ℝ))
          let data (ij : ℕ × ℕ) (z : ℝ) := clockClosure L β (test ij z)
          let coeff (ij : ℕ × ℕ) (r z : ℝ) := (clockFiniteResolvent n z r).coeff
            (Finsupp.single (0 : Fin 2) ij.1 + Finsupp.single (1 : Fin 2) ij.2)
          let model (ij : ℕ × ℕ) (w : EuclideanSpace ℝ (Fin 6)) :=
            let r := profilePsi w
            r ^ 2 * clockMarkWeight 2 r * clockFilter m (coeff ij r)
          (∀ ij ∈ pairs,
            (∀ z ∈ Set.Icc (0 : ℝ) n, Integrable (fun p : Finset Site × ℕ =>
              test ij z (normalizedVolume L β p.1) p.2) (clockClosureMeasure L β)) ∧
            ContDiffAt ℝ (m : ℕ) (data ij) (1 / 4) ∧
            (∀ r ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m : ℕ) (coeff ij r) (1 / 4)) ∧
            Integrable (model ij) omegaMeasure) ∧
          (∑ ij ∈ pairs, |clockFilter m (data ij) - (∫ w, model ij w ∂omegaMeasure)|) ≤
            C * 8 ^ m * flowLambda L β ^ c)
    (h_clock_finite_resolvent_variance_coefficient : ∀ (n r z : ℝ)
    (hn : n ≠ 0) (hden : 1 + z * r ≠ 0),
    let θ := MvPolynomial.X (R := ℝ) (0 : Fin 2)
    let spec := MvPolynomial.eval₂ (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)
      (fun i : Fin 2 => if i = 0 then θ else -θ)
    let A : MvPowerSeries (Fin 2) ℝ := clockMarkingSeries r
    let g := clockRadialKernel z r
    MvPowerSeries.truncTotal 3 A⁻¹ =
      1 - MvPolynomial.C r * θ - MvPolynomial.C (r / 2) * θ ^ 2 ∧
    spec (MvPowerSeries.truncTotal 3 (A⁻¹ + MvPowerSeries.C r * clockShiftSeries n z)) =
      MvPolynomial.C (1 + r * z) - MvPolynomial.C (r * z / n) * θ -
        MvPolynomial.C (r / 2 * (1 + (1 - z / n) / n)) * θ ^ 2 ∧
    2 * (spec (clockFiniteResolvent n z r)).coeff (Finsupp.single (0 : Fin 2) 2) =
      r * g ^ 2 * (1 + (1 - z / n) / n) + 2 * r ^ 2 * (z / n) ^ 2 * g ^ 3)
    (h_clock_filter_radial_product_identities : ∀ (m : ℕ) (hm : 1 ≤ m),
    ∀ j ≤ m, ∀ (k : ℕ), 1 ≤ k → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      let f (z : ℝ) := (-z) ^ j * clockRadialKernel z r
      let g (z : ℝ) := clockRadialKernel z r ^ k
      ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) g (1 / 4) ∧
      clockFilter m f = (r ^ j)⁻¹ * clockFilterKernel m r ∧
      clockFilter m g =
        ((m + k - 1).choose (k - 1) : ℝ) * clockFilterKernel m r *
          ((1 + r / 4) ^ (k - 1))⁻¹)
    (h_clock_filtered_radial_inverse_power_bound : ∀ (j : ℕ),
    ∃ C > (0 : ℝ), ∀ m ≥ 2 * j + 2,
      let f (r : ℝ) := (r ^ j)⁻¹ * clockFilterKernel m r
      Integrable f clockRadialMeasure ∧
      (∫ r, f r ∂clockRadialMeasure) ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3)
    (h_clock_radial_profile_pushforward_integral : ∀ (𝕜 : Type*) (inst : RCLike 𝕜) (Φ : ℝ → 𝕜)
    (hΦ : Measurable Φ) (hInt : Integrable Φ clockRadialMeasure),
    Integrable (fun w => Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ)) omegaMeasure ∧
    (∫ w, Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ) ∂omegaMeasure) =
      ∫ r, Φ r ∂clockRadialMeasure)
    (h_clock_stopped_scale_consequences : ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A)
    (h_clock_geometric_filter_binomial_mass : ∀ (n : ℝ) (hn : 1 ≤ n) (m N : ℕ) (hm : 1 ≤ m),
    let p : Set.Icc (0 : ℝ) 1 := ⟨(4 * n)⁻¹, by
      constructor
      · exact inv_nonneg.mpr (by linarith)
      · exact inv_le_one_of_one_le₀ (by linarith)⟩
    let f (z : ℝ) := clockTest n z N
    let W := clockFilter m f
    ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧
    W = (N.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (N - m) ∧
    W = (ProbabilityTheory.binomial N p).real {m} ∧
    (N < m → W = 0) ∧ 0 ≤ W ∧ W ≤ 1)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ m ≥ 3 * q + 10,
          let lam := flowLambda L β
          let n := clockScale L β
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
          let V (Z : ℝ) (N : ℕ) := (Z - scaledClock n N) ^ 2 * W N
          let square (r : ℝ) := clockFilter m (fun z : ℝ => clockRadialKernel z r ^ 2)
          let model (r : ℝ) := (1 + 2 * r) * square r
          let correction (r z : ℝ) :=
            let gz := clockRadialKernel z r
            (1 + 2 * r) * (gz ^ 2 * ((1 - z / n) / n) + 2 * r * (z / n) ^ 2 * gz ^ 3)
          let filteredCorrection (r : ℝ) := clockFilter m (correction r)
          1 ≤ n ∧
          Integrable (fun p : Finset Site × ℕ =>
            V (normalizedVolume L β p.1) p.2) (clockClosureMeasure L β) ∧
          Integrable model clockRadialMeasure ∧
          Integrable filteredCorrection clockRadialMeasure ∧
          |∫ r, filteredCorrection r ∂clockRadialMeasure| ≤ C * 8 ^ m / n ∧
          (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ square r ∧
            square r ≤ ((m : ℝ) + 1) * clockFilterKernel m r) ∧
          |clockClosure L β V - (∫ r, model r ∂clockRadialMeasure)| ≤ clockAdmissibleError E m lam ∧
          clockClosure L β V ≤
            C * clockFilterKernel m 1 / (m : ℝ) ^ 2 + clockAdmissibleError E m lam := by
  have _ := h_clock_radial_profile_pushforward_integral
  have _ := h_clock_geometric_filter_binomial_mass
  obtain ⟨c, hc, τe₀, hτe₀, comparison⟩ := h_clock_filtered_finite_coefficient_comparison
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨_, _, _, _, scale⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨D, hD, Ld, hd⟩ := scale c
  obtain ⟨D₁, hD₁, Ls, hs⟩ := scale 1
  obtain ⟨Le, he⟩ := Auxiliary269.exists_entryJ_small hc₀ (show 0 < 1/D₁ by positivity)
  obtain ⟨A, hA, ha⟩ := h_clock_filtered_radial_inverse_power_bound 1
  refine ⟨c, hc, [(0, ⟨8, by norm_num⟩, ⟨c, hc⟩)], τe₀, hτe₀, ?_⟩
  intro τe hτe hτeLe Klook rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst profileOrder hprofile
  obtain ⟨B, hB, Lb, hb⟩ := comparison τe hτe hτeLe
    Klook rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst profileOrder hprofile
  let E : List ClockErrorTerm := [⟨6*B + 84*A*D, 0, ⟨8, by norm_num⟩, ⟨c,hc⟩⟩]
  refine ⟨84*A, by positivity, E, rfl, ?_, ?_, 1+Ld+Ls+Le+Lb, ?_⟩
  · intro a h
    simp only [E, List.mem_singleton] at h
    subst a
    change 0 ≤ 6 * B + 84 * A * D
    positivity
  · intro a h
    simp only [E, List.mem_singleton] at h
    subst a
    rfl
  intro L hL T H S Vstrict loss β hβ ht hu m hm lam n W V square model correction fc
  have hL1 : 1 ≤ L := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨_,_,_,_,_,hn0,hp,_,_,_,_,hinv⟩ := hd L (by omega) T H.1 S β hβ ht hu
  have hin : n⁻¹ ≤ D * lam ^ c :=
    (le_add_of_nonneg_right (inv_nonneg.mpr hp.le)).trans hinv
  have hn : 1 ≤ n := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hinv'⟩ := hs L (by omega) T H.1 S β hβ ht hu
    have hl := (Auxiliary269.lambda_le_of_stopped hL1 H.1 hβ ht hu).2.trans (he L (by omega) hL1)
    rw [Real.rpow_one] at hinv'
    apply (inv_le_one₀ hn0).mp
    exact ((le_add_of_nonneg_right (inv_nonneg.mpr hp.le)).trans hinv').trans
      ((mul_comm _ _).trans_le ((le_div_iff₀ hD₁).mp hl))
  have radial (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) (hk : 1 ≤ k) :
      ContDiffAt ℝ m (fun z : ℝ => clockRadialKernel z r ^ k) (1/4) ∧
      clockFilter m (fun z : ℝ => clockRadialKernel z r ^ k) = Q m k r := by
    obtain ⟨_,h,_,e⟩ := h_clock_filter_radial_product_identities m hm1 0
      (Nat.zero_le _) k hk r hr
    exact ⟨h,e⟩
  have sq (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : square r = Q m 2 r :=
    (radial r ⟨hr.1,hr.2.le⟩ 2 (by decide)).2
  have ae : ∀ᵐ r ∂clockRadialMeasure, r ∈ Set.Ioo (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  have em : model =ᵐ[clockRadialMeasure] mainTerm m := by
    filter_upwards [ae] with r hr
    exact congrArg (fun x => (1+2*r)*x) (sq r hr)
  have ec : fc =ᵐ[clockRadialMeasure] smallTerm n m := by
    filter_upwards [ae] with r hr
    exact correction_filter hn0 hr.1 (radial r ⟨hr.1,hr.2.le⟩)
  have ha' := ha m (by omega)
  simp only [pow_one] at ha'
  obtain ⟨im,ic,bm,bc⟩ := terms_integral hn hm1 hA ha'.1 ha'.2
  rw [integral_congr_ae em, integral_congr_ae ec]
  obtain ⟨ok,cmp⟩ := hb L (by omega) T H S Vstrict loss β hβ ht hu m hm
  have aa := ok (2,0) (by decide)
  have ab := ok (1,1) (by decide)
  have ac := ok (0,2) (by decide)
  have hz : (0:ℝ) ∈ Set.Icc 0 n := ⟨le_rfl,hn0.le⟩
  obtain ⟨iv,ev⟩ := aux36_closure_eq hn m L β (aa.1 0 hz) (ab.1 0 hz) (ac.1 0 hz)
  refine ⟨hn,iv,im.congr em.symm,ic.congr ec.symm,bc,?_,?_⟩
  · intro r hr
    rw [sq r hr]
    exact square_bound hr.1 m
  have eq := aux36_radial_eq hn0 m im ic radial aa.2.2 ab.2.2 ac.2.2 (by
    intro r z hz
    have h := (h_clock_finite_resolvent_variance_coefficient n r z hn0.ne' hz).2.2
    rw [spec_coeff] at h
    exact h)
  exact aux36_finish hc hA hin bm bc
    (aux36_error_three _ _ (by decide) (by decide) (by decide) ev eq cmp)

end Z6
