module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.ClockStoppedHMassBoundAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.LabelledClockLatticeIntegralAndDerivativeOfInputsFviAux4

/-! # Filtered finite coefficients: closure moments and filter helpers -/

public section

open Classical
open Classical Filter MeasureTheory UnitAddTorus Set
open Filter MeasureTheory UnitAddTorus
open Filter MeasureTheory UnitAddTorus Asymptotics
open MeasureTheory
open MeasureTheory ProbabilityTheory UnitAddTorus
open MeasureTheory UnitAddTorus Classical
open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped NNReal ENNReal BigOperators Pointwise
open scoped NNReal ENNReal Topology Classical
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace Auxiliary2574

/-- Cluster moments are translation invariant. -/
theorem lintegral_encard_pow_cluster_eq {L : ℕ} {β : ℝ≥0} (k : ℕ) (x : Site) :
    ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β =
      ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β := by
  have h := lintegral_cluster_add L β 0 x (fun K => ((K.encard : ℝ≥0∞) ^ k))
  simp only [zero_add, (add_left_injective x).encard_image] at h
  exact h

/-- The total interaction mass is finite. -/
theorem tsum_ofReal_interaction_lt_top (L : ℕ) :
    ∑' x : Site, ENNReal.ofReal (interaction L x) < ⊤ := by
  have hs := Auxiliary635.interaction_support_finite L 0
  rw [tsum_eq_sum (s := hs.toFinset) fun x hx => ?_]
  · exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top
  · have h0 : interaction L x = 0 := by simpa using hx
    simp [h0]

/-- The interaction mass seen from any site is the total interaction mass. -/
theorem tsum_subtype_ofReal_interaction_le (L : ℕ) (F : Finset Site) (b : Site) :
    ∑' x : {x : Site // x ∉ F}, ENNReal.ofReal (interaction L (x.val - b)) ≤
      ∑' x : Site, ENNReal.ofReal (interaction L x) := by
  refine (tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun x : Site => ENNReal.ofReal (interaction L (x - b)))).trans (le_of_eq ?_)
  exact (Equiv.subRight b).tsum_eq (fun x => ENNReal.ofReal (interaction L x))

/-- The closing weight of the positive closure is bounded uniformly in the seed and its two contact
sites. -/
theorem closure_weight_le {L : ℕ} {β : ℝ≥0} (F : Finset Site) (b c : Site) :
    (∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
      ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
        ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x}, ((clusterOff F ω x).encard : ℝ≥0∞) ^ 2
          ∂percolationMeasure L β) ≤
      (∑' x : Site, ENNReal.ofReal (interaction L x)) ^ 2 *
        ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β := by
  set M := ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β
  set S := ∑' x : Site, ENNReal.ofReal (interaction L x)
  have hint : ∀ x y : Site, ∫⁻ ω in {ω | y ∈ clusterOff F ω x},
      ((clusterOff F ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β ≤ M := by
    intro x y
    calc _ ≤ ∫⁻ ω, ((clusterOff F ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β :=
          setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β := by
          refine lintegral_mono fun ω => ?_
          gcongr
          exact Auxiliary47.clusterOff_subset_cluster F ω x
      _ = M := lintegral_encard_pow_cluster_eq 2 x
  calc _ ≤ ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b)) *
          ENNReal.ofReal (interaction L (y.val - c)) * M := by
        refine tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
        rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg L _)]
        gcongr
        exact hint _ _
    _ = (∑' x : {x : Site // x ∉ F}, ENNReal.ofReal (interaction L (x.val - b))) *
          (∑' y : {y : Site // y ∉ F}, ENNReal.ofReal (interaction L (y.val - c))) * M := by
        symm
        rw [mul_assoc, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun x => ?_
        rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        ring
    _ ≤ S * S * M := by
        gcongr
        · exact tsum_subtype_ofReal_interaction_le L F b
        · exact tsum_subtype_ofReal_interaction_le L F c
    _ = S ^ 2 * M := by ring

/-- A seed clock mass vanishes when the clock exceeds the seed volume. -/
theorem seedClockMass_eq_zero_of_lt {L : ℕ} {β : ℝ≥0} {F : Finset Site} {E : Finset Bond}
    {b c : Site} {N : ℕ} (hb : b ∈ F) (hN : F.card < N) :
    F18.seedClockMass L β F E b c N = 0 := by
  unfold F18.seedClockMass rootBracket
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.zero_apply]
  unfold finLift
  split_ifs with hK
  · dsimp only
    rw [ite_eq_right_iff.2 ?_]
    · simp
    rintro ⟨hKF, -, hd⟩
    have hc : cluster ω 0 = (F : Set Site) := by
      rw [← hKF, hK.coe_toFinset]
    have := Auxiliary2343.pivotalDist_le_card (c := c) hc hb
    omega
  · simp

/-- Every polynomial moment of seed volume and clock is finite under the positive closure measure
below the critical intensity. -/
theorem closure_lintegral_pow_lt_top {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    ∫⁻ x, (((x.1.card + x.2 + 1 : ℕ) : ℝ≥0∞)) ^ p ∂clockClosureMeasure L β < ⊤ := by
  set M := ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β
  set S := ∑' x : Site, ENNReal.ofReal (interaction L x)
  set u := ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)
  set W := S ^ 2 * M * u
  have hW : W < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.pow_lt_top (tsum_ofReal_interaction_lt_top L)) (lintegral_encard_pow_lt_top hβ 2))
    ENNReal.ofReal_lt_top
  have key : ∀ (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ), b ∈ F →
      F18.seedClockMass L β F E b c N * (((F.card + N + 1 : ℕ) : ℝ≥0∞)) ^ p ≤
        F18.seedClockMass L β F E b c N * (3 ^ p * (F.card : ℝ≥0∞) ^ p) := by
    intro F E b c N hb
    by_cases hN : F.card < N
    · simp [seedClockMass_eq_zero_of_lt hb hN]
    · gcongr
      have h1 : 1 ≤ F.card := Finset.card_pos.2 ⟨b, hb⟩
      have h2 : F.card + N + 1 ≤ 3 * F.card := by omega
      calc (((F.card + N + 1 : ℕ) : ℝ≥0∞)) ^ p ≤ (((3 * F.card : ℕ) : ℝ≥0∞)) ^ p := by
            gcongr
        _ = 3 ^ p * (F.card : ℝ≥0∞) ^ p := by push_cast; ring
  unfold clockClosureMeasure F18.seedClockSum
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]
  have hbound : ∀ F : Finset Site,
      ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F, ∑' N : ℕ,
        F18.seedClockMass L β F E b c N *
          ((∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x}, ((clusterOff F ω x).encard : ℝ≥0∞) ^ 2
                ∂percolationMeasure L β) * u * (((F.card + N + 1 : ℕ) : ℝ≥0∞)) ^ p) ≤
        W * 3 ^ p * (percolationMeasure L β {ω | cluster ω 0 = (F : Set Site)} *
          (F.card : ℝ≥0∞) ^ (p + 1)) := by
    intro F
    calc _ ≤ ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F, ∑' N : ℕ,
          F18.seedClockMass L β F E b c N * (W * 3 ^ p * (F.card : ℝ≥0∞) ^ p) := by
          refine Finset.sum_le_sum fun E _ => Finset.sum_le_sum fun b hb =>
            Finset.sum_le_sum fun c _ => tsum_le_tsum fun N => ?_
          calc _ = (F18.seedClockMass L β F E b c N * (((F.card + N + 1 : ℕ) : ℝ≥0∞)) ^ p) *
                ((∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
                  ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
                    ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x},
                      ((clusterOff F ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β) * u) := by
                ring
            _ ≤ (F18.seedClockMass L β F E b c N * (3 ^ p * (F.card : ℝ≥0∞) ^ p)) *
                (S ^ 2 * M * u) := by
                exact mul_le_mul' (key F E b c N hb)
                  (mul_le_mul' (closure_weight_le F b c) le_rfl)
            _ = _ := by ring
      _ = ∑ b ∈ F, ∑ c ∈ F, (∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑' N : ℕ,
            F18.seedClockMass L β F E b c N) * (W * 3 ^ p * (F.card : ℝ≥0∞) ^ p) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun E _ => ?_
          rw [ENNReal.tsum_mul_right]
      _ = (F.card : ℝ≥0∞) * ((F.card : ℝ≥0∞) *
            (percolationMeasure L β {ω | cluster ω 0 = (F : Set Site)} * ((F.card : ℝ≥0∞))⁻¹ *
              (W * 3 ^ p * (F.card : ℝ≥0∞) ^ p))) := by
          simp only [Auxiliary635.sum_seedClockMass hβ, Auxiliary635.rootBracket_seedInd hβ,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          rcases Nat.eq_zero_or_pos F.card with h0 | hpos
          · simp [h0]
          · have hne : (F.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
            have hnt : (F.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
            have hc : (F.card : ℝ≥0∞) * ((F.card : ℝ≥0∞))⁻¹ = 1 :=
              ENNReal.mul_inv_cancel hne hnt
            calc _ = (F.card : ℝ≥0∞) * ((F.card : ℝ≥0∞) * ((F.card : ℝ≥0∞))⁻¹) *
                  (percolationMeasure L β {ω | cluster ω 0 = (F : Set Site)} *
                    (W * 3 ^ p * (F.card : ℝ≥0∞) ^ p)) := by ring
              _ ≤ _ := by rw [hc]; exact le_of_eq (by ring)
  calc _ ≤ ∑' F : Finset Site, W * 3 ^ p * (percolationMeasure L β
        {ω | cluster ω 0 = (F : Set Site)} * (F.card : ℝ≥0∞) ^ (p + 1)) := by
        refine tsum_le_tsum fun F => (le_of_eq ?_).trans (hbound F)
        refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => tsum_congr fun N => ?_
        ring
    _ = W * 3 ^ p * ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ (p + 1) ∂percolationMeasure L β := by
        rw [ENNReal.tsum_mul_left, lintegral_comp_cluster_eq_tsum hβ
          (fun K => ((K.encard : ℝ≥0∞)) ^ (p + 1))]
        simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hW (ENNReal.pow_lt_top (by simp)))
        (lintegral_encard_pow_lt_top hβ _)

/-- The polynomial weights of seed volume and clock are integrable under the positive
closure measure below the critical intensity. -/
theorem closure_integrable_pow {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) :
    Integrable (fun p : Finset Site × ℕ => (((p.1.card + p.2 + 1 : ℕ) : ℝ)) ^ k)
      (clockClosureMeasure L β) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p => by positivity)).2 ?_
  simp_rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact closure_lintegral_pow_lt_top hβ k

/-- The clock test with volume and clock insertions is integrable under the positive closure measure
for every clock parameter in `[0, 2n]`. -/
theorem closure_integrable_test {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {n z : ℝ} (hn : 0 < n) (hz0 : 0 ≤ z) (hz : z ≤ 2 * n) (i j : ℕ) :
    Integrable (fun p : Finset Site × ℕ => clockTest n z p.2 * normalizedVolume L β p.1 ^ i *
      scaledClock n p.2 ^ j / ((i.factorial : ℝ) * (j.factorial : ℝ)))
      (clockClosureMeasure L β) := by
  set A := |zetaReal L β|⁻¹
  set B := n⁻¹
  refine ((closure_integrable_pow hβ (i + j)).const_mul (A ^ i * B ^ j)).mono'
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  set X : ℝ := ((p.1.card + p.2 + 1 : ℕ) : ℝ)
  have hX : 0 ≤ X := Nat.cast_nonneg _
  have hT : |clockTest n z p.2| ≤ 1 := by
    simp only [clockTest, RCLike.ofReal_real_eq_id, id, abs_pow]
    refine pow_le_one₀ (abs_nonneg _) ?_
    have h1 : 0 ≤ z / n := div_nonneg hz0 hn.le
    have h2 : z / n ≤ 2 := (div_le_iff₀ hn).2 (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have hZ : |normalizedVolume L β (p.1 : Set Site)| ≤ X * A := by
    rw [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, abs_div]
    simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast, Nat.abs_cast]
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (abs_nonneg _))
    simp only [X]
    exact_mod_cast (by omega : p.1.card ≤ p.1.card + p.2 + 1)
  have hS : |scaledClock n p.2| ≤ X * B := by
    rw [scaledClock, abs_div, Nat.abs_cast, abs_of_pos hn, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hn.le)
    simp only [X]
    exact_mod_cast (by omega : p.2 ≤ p.1.card + p.2 + 1)
  have hfac : 1 ≤ (i.factorial : ℝ) * (j.factorial : ℝ) := by
    have h1 : (1 : ℝ) ≤ i.factorial := by exact_mod_cast Nat.factorial_pos i
    have h2 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
    nlinarith
  have hden : (0 : ℝ) < (i.factorial : ℝ) * (j.factorial : ℝ) := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, abs_mul, abs_mul, abs_pow, abs_pow]
  calc |clockTest n z p.2| * |normalizedVolume L β (p.1 : Set Site)| ^ i *
        |scaledClock n p.2| ^ j / ((i.factorial : ℝ) * (j.factorial : ℝ))
      ≤ |clockTest n z p.2| * |normalizedVolume L β (p.1 : Set Site)| ^ i *
        |scaledClock n p.2| ^ j :=
        div_le_self (by positivity) hfac
    _ ≤ 1 * (X * A) ^ i * (X * B) ^ j := by gcongr
    _ = A ^ i * B ^ j * X ^ (i + j) := by ring

/-- The closure test of the comparison is integrable on `[0, n]` once `1 ≤ n`. -/
theorem closure_integrable_test_of_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {n : ℝ} (hn : 1 ≤ n) (ij : ℕ × ℕ) :
    ∀ z ∈ Set.Icc (0 : ℝ) n, Integrable (fun p : Finset Site × ℕ =>
      clockTest n z p.2 * normalizedVolume L β p.1 ^ ij.1 * scaledClock n p.2 ^ ij.2 /
        ((ij.1.factorial : ℝ) * (ij.2.factorial : ℝ))) (clockClosureMeasure L β) := by
  intro z hz
  exact closure_integrable_test hβ (by linarith) hz.1 (by linarith [hz.2]) ij.1 ij.2

/-! ### Analytic helpers -/

/-- The iterated derivative of a polynomial function is the iterated formal derivative. -/
theorem iteratedDeriv_eval (m : ℕ) (p : Polynomial ℝ) :
    iteratedDeriv m (fun z => p.eval z) = fun z => (Polynomial.derivative^[m] p).eval z := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', show deriv (fun z => p.eval z) = fun z => p.derivative.eval z
      from funext fun z => p.deriv, ih, Function.iterate_succ_apply]

/-- Iterated derivatives of a function analytic at a point are analytic there. -/
theorem analyticAt_iteratedDeriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k f) z := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-- Near a real point of analyticity, real iterated derivatives of the real part are the real
parts of the complex iterated derivatives. -/
theorem iteratedDeriv_re_eventuallyEq {f : ℂ → ℂ} {x₀ : ℝ} (hf : AnalyticAt ℂ f (x₀ : ℂ))
    (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => (f x).re) =ᶠ[𝓝 x₀]
      fun x : ℝ => (iteratedDeriv k f (x : ℂ)).re := by
  have hev : ∀ᶠ x : ℝ in 𝓝 x₀, AnalyticAt ℂ f (x : ℂ) :=
    (Complex.continuous_ofReal.tendsto x₀).eventually hf.eventually_analyticAt
  induction k with
  | zero => exact Filter.EventuallyEq.rfl
  | succ k ih =>
    rw [iteratedDeriv_succ]
    refine ih.deriv.trans (hev.mono fun x hx => ?_)
    have hd : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) (x : ℂ)) (x : ℂ) :=
      ((analyticAt_iteratedDeriv hx k).differentiableAt).hasDerivAt
    rw [hd.real_of_complex.deriv, iteratedDeriv_succ]

/-- The real filter of the real part of a function analytic at one quarter is the real part of
its complex filter. -/
theorem clockFilter_re {f : ℂ → ℂ} (hf : AnalyticAt ℂ f (1 / 4 : ℂ)) (m : ℕ) :
    clockFilter m (fun x : ℝ => (f x).re) = (clockFilter m f).re := by
  have hf' : AnalyticAt ℂ f (((1 / 4 : ℝ)) : ℂ) := by
    simpa using hf
  have h := (iteratedDeriv_re_eventuallyEq hf' m).eq_of_nhds
  rw [clockFilter, clockFilter, smul_eq_mul, smul_eq_mul, h]
  have hc : ((-1 / 4 : ℂ) ^ m / (m.factorial : ℂ)) =
      (((-1 / 4 : ℝ) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc, Complex.re_ofReal_mul]
  congr 2
  push_cast
  ring

/-- The real part of a complex function analytic at a real point is smooth there. -/
theorem contDiffAt_re_of_analyticAt {f : ℂ → ℂ} {x₀ : ℝ} (hf : AnalyticAt ℂ f (x₀ : ℂ))
    (n : ℕ) : ContDiffAt ℝ n (fun x : ℝ => (f x).re) x₀ := by
  have h1 : ContDiffAt ℝ n f (x₀ : ℂ) := (hf.contDiffAt (n := n)).restrict_scalars ℝ
  have h2 : ContDiffAt ℝ n (fun x : ℝ => (x : ℂ)) x₀ :=
    Complex.ofRealCLM.contDiff.contDiffAt
  have h3 : ContDiffAt ℝ n (fun x : ℝ => f x) x₀ := h1.comp x₀ h2
  exact Complex.reCLM.contDiff.contDiffAt.comp x₀ h3

/-- Filtering a function that agrees near one quarter with a low-degree polynomial plus the real part
of an analytic error plus a smooth model part. -/
theorem clockFilter_split {m : ℕ} {data model : ℝ → ℝ} {err : ℂ → ℂ} (Q : Polynomial ℝ)
    (hQ : Q.natDegree < m) (herr : AnalyticAt ℂ err (1 / 4 : ℂ))
    (hmodel : ContDiffAt ℝ m model (1 / 4))
    (hdata : data =ᶠ[𝓝 (1 / 4 : ℝ)] fun x => Q.eval x + ((err x).re + model x)) :
    ContDiffAt ℝ m data (1 / 4) ∧
      clockFilter m data = (clockFilter m err).re + clockFilter m model := by
  have herr' : AnalyticAt ℂ err (((1 / 4 : ℝ)) : ℂ) := by
    simpa using herr
  have hre : ContDiffAt ℝ m (fun x : ℝ => (err x).re) (1 / 4) :=
    contDiffAt_re_of_analyticAt herr' m
  have hQc : ContDiffAt ℝ m (fun x : ℝ => Q.eval x) (1 / 4) := by
    have h := (Polynomial.contDiff_aeval (𝕜 := ℝ) Q m).contDiffAt (x := 1 / 4)
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self,
      Polynomial.map_id] at h
    exact h
  refine ⟨(hQc.add (hre.add hmodel)).congr_of_eventuallyEq hdata, ?_⟩
  have e : iteratedDeriv m data (1 / 4) = iteratedDeriv m (fun x : ℝ => Q.eval x) (1 / 4) +
      (iteratedDeriv m (fun x : ℝ => (err x).re) (1 / 4) + iteratedDeriv m model (1 / 4)) := by
    rw [hdata.iteratedDeriv_eq, iteratedDeriv_fun_add hQc (hre.add hmodel),
      iteratedDeriv_fun_add hre hmodel]
  have hQ0 : iteratedDeriv m (fun x : ℝ => Q.eval x) (1 / 4) = 0 := by
    rw [iteratedDeriv_eval, Polynomial.iterate_derivative_eq_zero hQ]
    simp
  rw [← clockFilter_re herr m]
  simp only [clockFilter, smul_eq_mul]
  rw [e, hQ0]
  ring

/-- The complex filter is additive over finite families of functions analytic at one quarter. -/
theorem clockFilter_fun_sum {ι : Type*} (s : Finset ι) {e : ι → ℂ → ℂ}
    (he : ∀ i ∈ s, AnalyticAt ℂ (e i) (1 / 4 : ℂ)) (m : ℕ) :
    clockFilter m (fun z => ∑ i ∈ s, e i z) = ∑ i ∈ s, clockFilter m (e i) := by
  simp only [clockFilter]
  rw [iteratedDeriv_fun_sum fun i hi => (he i hi).contDiffAt, Finset.smul_sum]

/-- Filtering a function that agrees near one quarter with a low-degree polynomial, the real part
of a finite sum of analytic errors with filtered bounds, and a smooth model part. -/
theorem assemble_filter {ι : Type*} (s : Finset ι) {m : ℕ} {data model : ℝ → ℝ}
    {e : ι → ℂ → ℂ} (he : ∀ i ∈ s, AnalyticAt ℂ (e i) (1 / 4 : ℂ)) {X : ℝ}
    (hb : ∀ i ∈ s, ‖clockFilter m (e i)‖ ≤ X) (Q : Polynomial ℝ) (hQ : Q.natDegree < m)
    (hmodel : ContDiffAt ℝ m model (1 / 4))
    (hdata : data =ᶠ[𝓝 (1 / 4 : ℝ)] fun x => Q.eval x + ((∑ i ∈ s, e i x).re + model x)) :
    ContDiffAt ℝ m data (1 / 4) ∧ |clockFilter m data - clockFilter m model| ≤ s.card * X := by
  have herr : AnalyticAt ℂ (fun z => ∑ i ∈ s, e i z) (1 / 4 : ℂ) :=
    Finset.analyticAt_fun_sum s he
  obtain ⟨h1, h2⟩ := clockFilter_split Q hQ herr hmodel hdata
  refine ⟨h1, ?_⟩
  rw [h2, add_sub_cancel_right, clockFilter_fun_sum s he]
  calc |(∑ i ∈ s, clockFilter m (e i)).re| ≤ ‖∑ i ∈ s, clockFilter m (e i)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ∑ i ∈ s, ‖clockFilter m (e i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, X := Finset.sum_le_sum hb
    _ = s.card * X := by rw [Finset.sum_const, nsmul_eq_mul]

end Auxiliary2574

end Z6
