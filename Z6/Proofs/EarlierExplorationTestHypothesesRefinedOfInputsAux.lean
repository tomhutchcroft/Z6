module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.Proofs.EarlierExplorationTestHypothesesAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.AttachmentRateVolumeShellTail
import Z6.Assembly.PhiBounds
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Evolution.DeficitPositivityAux
import Z6.Model.Monotonicity

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2386.EarlierExplorationTestHypothesesRefinedOfInputs
open Auxiliary2976.EarlierExplorationTestHypotheses

theorem aux13_finite_norm {g : Site → ℝ≥0∞} (hg : eLpNorm g 1 Measure.count < ⊤)
    {p : ℝ} (hp : 1 ≤ p) : eLpNorm g (ENNReal.ofReal p) Measure.count < ⊤ := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count] at hg
  simp only [eNorm_eq_self] at hg
  rw [Auxiliary343.eLpNorm_enn_eq _ .of_discrete hp0, lintegral_count]
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  have h (x : Site) : g x ^ p ≤ g x * (∑' y, g y) ^ (p - 1) := by
    calc
      _ = g x * g x ^ (p - 1) := by
        have he := ENNReal.rpow_add_of_nonneg (x := g x) 1 (p - 1) zero_le_one (sub_nonneg.mpr hp)
        simpa only [add_sub_cancel, ENNReal.rpow_one] using he
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (le_tsum g x) (sub_nonneg.mpr hp))
  have hs := tsum_le_tsum h
  rw [ENNReal.tsum_mul_right] at hs
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hg.ne
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) hg.ne)) hs

theorem aux13_real_norm {g : Site → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hg : eLpNorm g (ENNReal.ofReal p) Measure.count < ⊤) :
    eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal p) Measure.count =
      eLpNorm g (ENNReal.ofReal p) Measure.count := by
  refine eLpNorm_congr_eNorm_ae .of_discrete .of_discrete (Eventually.of_forall fun x => ?_)
  have hx : g x < ⊤ := (eNorm_le_eLpNorm_count g x (ENNReal.ofReal_pos.mpr hp).ne').trans_lt hg
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne, eNorm_eq_self]

theorem aux13_phi_sq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {q P H : ℝ} (hq : 3 < q)
    (hP : 0 < P) (hH : 1 ≤ H)
    (hi : Integrable (fun θ => phi L β θ ^ q) (nuMeasure L β))
    (hu : (∫ θ, phi L β θ ^ q ∂nuMeasure L β) ≤ P * (1 + H ^ 4)) :
    eLpNorm (phi L β) (ENNReal.ofReal q) (nuMeasure L β) ^ 2 ≤
      ENNReal.ofReal ((1 + 2 * P) * H ^ 4) := by
  have hq0 : 0 < q := by linarith
  have hq' := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hφ (θ : UnitAddTorus (Fin 6)) := (phi_bounds hL hβ θ).1
  have hm : MemLp (phi L β) (ENNReal.ofReal q) (nuMeasure L β) := by
    apply (integrable_norm_rpow_iff (Auxiliary215.continuous_phi hβ).aestronglyMeasurable hq'
      ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_of_nonneg (hφ _), ENNReal.toReal_ofReal hq0.le] using hi
  let X := ∫ θ, phi L β θ ^ q ∂nuMeasure L β
  have hx : 0 ≤ X := integral_nonneg fun θ => Real.rpow_nonneg (hφ θ) _
  have hh : 1 ≤ H ^ 4 := one_le_pow₀ hH
  have h1 : 1 ≤ (1 + 2 * P) * H ^ 4 := one_le_mul_of_one_le_of_one_le (by linarith) hh
  have h2 : X ≤ (1 + 2 * P) * H ^ 4 := hu.trans (by nlinarith)
  rw [hm.eLpNorm_eq_integral_rpow_norm hq' ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hq0.le, Real.norm_of_nonneg (hφ _)]
  change ENNReal.ofReal (X ^ q⁻¹) ^ 2 ≤ _
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hx _), ← Real.rpow_natCast (X ^ q⁻¹), ← Real.rpow_mul hx]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow hx h2 (by positivity)).trans ?_
  have he : q⁻¹ * (2 : ℕ) ≤ (1 : ℝ) := by
    rw [← div_eq_inv_mul, div_le_iff₀ hq0]
    push_cast
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le h1 he).trans_eq (Real.rpow_one _)

theorem aux13_tree_coefficient {H T P C χ ξ : ℝ} (hH : 1 ≤ H) (hT : 0 < T)
    (hχ : 0 < χ) (hξ : 0 < ξ) (hc : 4 ≤ C) (hc' : T * (1 + 2 * P) ≤ C)
    {φ : ℝ≥0∞} (hφ : φ ≤ ENNReal.ofReal ((1 + 2 * P) * H ^ 4)) :
    ENNReal.ofReal (T * χ ^ 2 / ξ ^ 6) * φ ≤
      ENNReal.ofReal (C * H ^ C * χ ^ 2 / ξ ^ 6) := by
  refine (mul_le_mul' le_rfl hφ).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh : H ^ 4 ≤ H ^ C := by
    rw [← Real.rpow_natCast H]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num; exact hc)
  rw [show T * χ ^ 2 / ξ ^ 6 * ((1 + 2 * P) * H ^ 4) =
    T * (1 + 2 * P) * H ^ 4 * χ ^ 2 / ξ ^ 6 by ring]
  have : 0 < C := by linarith
  gcongr

theorem aux13_test_eq (g : Site → ℝ≥0∞) (C : Set Site) (w : Site) :
    testedSum g C w = ∑' v : Site, {A : Set Site | v ∈ A}.indicator
        (fun _ => g (v - w)) C := by
  rw [testedSum, tsum_subtype C (fun v => g (v - w))]
  exact tsum_congr fun v => by simp [Set.indicator]

theorem aux13_off_mean (L : ℕ) (b : ℝ≥0) (g : Site → ℝ≥0∞) (A : Finset Site)
    (i w : Site) :
    (∫⁻ ω, testedSum g (clusterOff A ω i) w ∂percolationMeasure L b) =
      ∑' v, twoPointOff L b A i v * g (v - w) := by
  have h (v : Site) : MeasurableSet {ω | v ∈ clusterOff A ω i} :=
    Auxiliary47.measurable_clusterOff' A i (measurableSet_mem v)
  have he (ω : Bond → Bool) : testedSum g (clusterOff A ω i) w =
      ∑' v, {ω | v ∈ clusterOff A ω i}.indicator (fun _ => g (v - w)) ω := by
    rw [aux13_test_eq]
    exact tsum_congr fun v => by simp [Set.indicator]
  simp_rw [he]
  rw [lintegral_tsum fun v => (measurable_const.indicator (h v)).aemeasurable]
  exact tsum_congr fun v => by rw [lintegral_indicator (h v), setLIntegral_const, mul_comm]; rfl

private theorem aux13_schur {p : ℝ} (hp : 1 ≤ p) (R : Site → Site → ℝ≥0∞)
    (hR : ∀ x y, R x y = R y x) {B : ℝ≥0∞} (hb : ∀ x, ∑' y, R x y ≤ B)
    (g : Site → ℝ≥0∞) :
    eLpNorm (fun x => ∑' y, R x y * g y) (ENNReal.ofReal p) Measure.count ≤
      B * eLpNorm g (ENNReal.ofReal p) Measure.count := by
  have hp0 : 0 < p := by linarith
  have ha : 0 ≤ 1 / p := by positivity
  have hc : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp0).mpr hp)
  have hrow (x : Site) :
      (∑' y, R x y * g y) ^ p ≤ (∑' y, R x y * g y ^ p) * B ^ (p - 1) := by
    have h := tsum_mul_rpow_three_le (fun y => R x y * g y ^ p) (R x) (R x)
      ha hc (le_refl 0) (by ring)
    simp only [ENNReal.rpow_zero, mul_one] at h
    have he (y : Site) :
        (R x y * g y ^ p) ^ (1 / p) * R x y ^ (1 - 1 / p) = R x y * g y := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
        ENNReal.rpow_one, mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ ha hc,
        add_sub_cancel, ENNReal.rpow_one]
    simp_rw [he] at h
    have hh := ENNReal.rpow_le_rpow (h.trans (mul_le_mul' le_rfl
      (ENNReal.rpow_le_rpow (hb x) hc))) hp0.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, sub_mul, one_mul, one_div_mul_cancel hp0.ne'] at hh
  have hs : (∑' x, (∑' y, R x y * g y) ^ p) ≤ B ^ p * (∑' y, g y ^ p) := by
    refine (tsum_le_tsum hrow).trans ?_
    rw [ENNReal.tsum_mul_right, tsum_comm]
    calc
      _ ≤ (∑' y, B * g y ^ p) * B ^ (p - 1) := by
        refine mul_le_mul' (tsum_le_tsum fun y => ?_) le_rfl
        simp_rw [hR _ y, ENNReal.tsum_mul_right]
        exact mul_le_mul' (hb y) le_rfl
      _ = _ := by
        rw [ENNReal.tsum_mul_left, mul_right_comm]
        conv_lhs => lhs; lhs; rw [← ENNReal.rpow_one B]
        rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hp),
          add_sub_cancel]
  rw [Auxiliary343.eLpNorm_enn_eq _ .of_discrete hp0, Auxiliary343.eLpNorm_enn_eq g .of_discrete hp0,
    lintegral_count, lintegral_count]
  refine (ENNReal.rpow_le_rpow hs ha).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
    ENNReal.rpow_one]

private theorem aux13_test_meas (g : Site → ℝ≥0∞) (w : Site) :
    Measurable fun C => testedSum g C w := by
  simp_rw [aux13_test_eq]
  exact Measurable.tsum fun v => measurable_const.indicator (measurableSet_mem v)

private theorem aux13_test_mono (g : Site → ℝ≥0∞) (w : Site) :
    Monotone fun C => testedSum g C w := by
  classical
  intro C D h
  simp only [aux13_test_eq]
  refine tsum_le_tsum fun v => ?_
  by_cases hv : v ∈ C
  · simp [hv, h hv]
  · simp [hv]

private theorem aux13_test_add (g : Site → ℝ≥0∞) (C : Set Site) (w a : Site) :
    testedSum g ((· + a) '' C) (w + a) = testedSum g C w := by
  unfold testedSum
  rw [← (Equiv.Set.image (· + a) C (add_left_injective a)).tsum_eq]
  exact tsum_congr fun v => congrArg g (add_sub_add_right_eq_sub _ _ _)

private theorem aux13_test_shift (g : Site → ℝ≥0∞) (C : Set Site) (a : Site) :
    testedSum g ((· + a) '' C) 0 = testedSum (fun v => g (v + a)) C 0 := by
  unfold testedSum
  rw [← (Equiv.Set.image (· + a) C (add_left_injective a)).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [sub_zero]
  rfl

-- The marked endpoint of an inner moment can exchange places with its root.
private noncomputable def aux13_marked (L : ℕ) (β : ℝ≥0) (g : Site → ℝ≥0∞) (k : ℕ)
    (x y : Site) : ℝ≥0∞ :=
  ∫⁻ ω, {ω | y ∈ cluster ω x}.indicator
    (fun ω => testedSum g (cluster ω x) 0 ^ k) ω ∂percolationMeasure L β

private theorem aux13_marked_symm (L : ℕ) (β : ℝ≥0) (g : Site → ℝ≥0∞) (k : ℕ) (x y : Site) :
    aux13_marked L β g k x y = aux13_marked L β g k y x := by
  classical
  refine lintegral_congr fun ω => ?_
  by_cases h : y ∈ cluster ω x
  · have h' := (mem_cluster_comm ω x y).mp h
    rw [Set.indicator_of_mem (show ω ∈ {ω | y ∈ cluster ω x} from h),
      Set.indicator_of_mem (show ω ∈ {ω | x ∈ cluster ω y} from h'), cluster_eq_of_mem h]
  · have h' := mt (mem_cluster_comm ω x y).mpr h
    simp [h, h']

private theorem aux13_marked_sum (L : ℕ) (β : ℝ≥0) (g : Site → ℝ≥0∞) (k : ℕ)
    (x : Site) (f : Site → ℝ≥0∞) :
    (∑' y, aux13_marked L β g k x y * f y) =
      ∫⁻ ω, testedSum g (cluster ω x) 0 ^ k * testedSum f (cluster ω x) 0
        ∂percolationMeasure L β := by
  let F (y : Site) := {ω | y ∈ cluster ω x}.indicator
    (fun ω => testedSum g (cluster ω x) 0 ^ k)
  have hm (y : Site) : Measurable (F y) :=
    (((aux13_test_meas g 0).comp (Bridge.measurable_cluster x)).pow_const k).indicator
      (Bridge.measurable_cluster x (measurableSet_mem y))
  change (∑' y, (∫⁻ ω, F y ω ∂percolationMeasure L β) * f y) = _
  simp_rw [← fun y => lintegral_mul_const (μ := percolationMeasure L β) (f y) (hm y)]
  rw [← lintegral_tsum (f := fun y ω => F y ω * f y) fun y =>
    ((hm y).mul measurable_const).aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [aux13_test_eq f, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => by
    by_cases hy : y ∈ cluster ω x <;> simp [F, hy]

private theorem aux13_marked_row {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : Site → ℝ≥0∞) (k : ℕ) (x : Site) :
    (∑' y, aux13_marked L β g k x y) = susceptibility L β *
      ∫⁻ p, testedSum (fun v => g (v + x)) p.1 p.2 ^ k ∂rootedLaw L β := by
  let f := fun v => g (v + x)
  have hinv (C : Set Site) (w a : Site) :
      testedSum f ((· + a) '' C) (w + a) ^ k = testedSum f C w ^ k := by rw [aux13_test_add]
  rw [lintegral_rootedLaw_of_invariant hβ
    (fun p => testedSum f p.1 p.2 ^ k) hinv,
    ENNReal.mul_div_cancel (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
      (susceptibility_lt_top hβ).ne]
  have h := aux13_marked_sum L β g k x (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have he := lintegral_cluster_add L β 0 x (fun C =>
    testedSum g C 0 ^ k * testedSum (fun _ => 1) C 0)
  rw [zero_add] at he
  rw [he]
  refine lintegral_congr fun ω => ?_
  rw [aux13_test_shift, aux13_test_shift, mul_comm]
  simp only [testedSum, ENNReal.tsum_set_one, f]

private theorem aux13_full_moment_norm {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {p : ℝ} (hp : 1 ≤ p) (g : Site → ℝ≥0∞) (k : ℕ) {B : ℝ≥0∞}
    (hb : ∀ x : Site, (∫⁻ z, testedSum (fun v => g (v + x)) z.1 z.2 ^ k
      ∂rootedLaw L β) ≤ B ^ k) :
    eLpNorm (fun i => ∫⁻ ω, testedSum g (cluster ω i) 0 ^ (k + 1) ∂percolationMeasure L β)
        (ENNReal.ofReal p) Measure.count ≤
      susceptibility L β * B ^ k * eLpNorm g (ENNReal.ofReal p) Measure.count := by
  have h := aux13_schur hp (aux13_marked L β g k) (aux13_marked_symm L β g k)
    (fun i => (aux13_marked_row hβ g k i).trans_le (mul_le_mul' le_rfl (hb i))) g
  simpa only [aux13_marked_sum, pow_succ] using h

private theorem aux13_restore {L : ℕ} {β βy : ℝ≥0} (hy : βy ≤ β)
    (g : Site → ℝ≥0∞) (n : ℕ) (C : Finset Site) (i w : Site) :
    (∫⁻ ω, testedSum g (clusterOff C ω i) w ^ n ∂percolationMeasure L βy) ≤
      ∫⁻ ω, testedSum g (cluster ω (i - w)) 0 ^ n ∂percolationMeasure L β := by
  have he (b : ℝ≥0) :
      (∫⁻ ω, testedSum g (cluster ω i) w ^ n ∂percolationMeasure L b) =
      ∫⁻ ω, testedSum (fun v => g (v + (i - w))) (cluster ω 0) 0 ^ n
        ∂percolationMeasure L b := by
    have h := lintegral_cluster_add L b 0 i (fun C => testedSum g C w ^ n)
    rw [zero_add] at h
    rw [h]
    refine lintegral_congr fun ω => ?_
    congr 1
    unfold testedSum
    rw [← (Equiv.Set.image (· + i) (cluster ω 0) (add_left_injective i)).tsum_eq]
    refine tsum_congr fun v => ?_
    change g (v.1 + i - w) = _
    rw [sub_zero, add_sub_assoc]
  have he' := lintegral_cluster_add L β 0 (i - w) (fun C => testedSum g C 0 ^ n)
  simp only [zero_add, aux13_test_shift] at he'
  rw [he']
  refine le_trans (b := ∫⁻ ω, testedSum g (cluster ω i) w ^ n ∂percolationMeasure L βy)
    (lintegral_mono fun ω => pow_le_pow_left' (aux13_test_mono g w
      (Auxiliary47.clusterOff_subset_cluster C ω i)) _) ?_
  rw [he]
  exact lintegral_cluster_mono L hy ((aux13_test_meas _ _).pow_const n)
    fun _ _ h => pow_le_pow_left' (aux13_test_mono _ _ h) _

private theorem aux13_attach_le (L : ℕ) (C : Finset Site) (w : Site) (f : Site → ℝ≥0∞) :
    (∑' i : {i : Site // i ∉ C}, ENNReal.ofReal (attachWeight L C i) * f (i.1 - w)) ≤
      testedSum (fun x => ∑' i, ENNReal.ofReal (interaction L (i - x)) * f i) C w := by
  refine le_trans (b := ∑' i : Site, ENNReal.ofReal (attachWeight L C i) * f (i - w))
    (CompleteLattice.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ => zero_le) (fun _ => le_rfl) CompleteLattice.summable) ?_
  have he (i : Site) : ENNReal.ofReal (attachWeight L C i) =
      ∑' x : (C : Set Site), ENNReal.ofReal (interaction L (i - x.1)) := by
    rw [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg _ _)]
    exact (Finset.tsum_subtype C (fun x => ENNReal.ofReal (interaction L (i - x)))).symm
  simp_rw [he, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine le_of_eq (tsum_congr fun x => ?_)
  dsimp only
  rw [← (Equiv.subRight w).tsum_eq
    (fun i => ENNReal.ofReal (interaction L (i - (x.1 - w))) * f i)]
  simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right]

private theorem aux13_restore_test {L : ℕ} (hL : 1 ≤ L) {β βy : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hy : βy ≤ β)
    {p : ℝ} (hp : 1 ≤ p) (g : Site → ℝ≥0∞) (k : ℕ) {B : ℝ≥0∞}
    (hb : ∀ x : Site, (∫⁻ z, testedSum (fun v => g (v + x)) z.1 z.2 ^ k
      ∂rootedLaw L β) ≤ B ^ k) :
    ∃ f : Site → ℝ≥0∞, eLpNorm f (ENNReal.ofReal p) Measure.count ≤
        susceptibility L β * B ^ k * eLpNorm g (ENNReal.ofReal p) Measure.count ∧
      ∀ (C : Set Site) (w : Site),
        finLift (fun A =>
          ∑' i : {i : Site // i ∉ A}, ENNReal.ofReal (attachWeight L A i) *
            ∫⁻ ω, testedSum g (clusterOff A ω i) w ^ (k + 1)
              ∂percolationMeasure L βy) C ≤ testedSum f C w := by
  let R (x i : Site) := ENNReal.ofReal (interaction L (i - x))
  let F (i : Site) := ∫⁻ ω, testedSum g (cluster ω i) 0 ^ (k + 1) ∂percolationMeasure L β
  have hsym (x i : Site) : R x i = R i x := by
    unfold R
    rw [← neg_sub x i, Bridge.interaction_neg]
  have hrow (x : Site) : ∑' i, R x i ≤ 1 := by
    refine le_of_eq (((Equiv.subRight x).tsum_eq
      (fun i => ENNReal.ofReal (interaction L i))).trans ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]
  refine ⟨fun x => ∑' i, R x i * F i, (aux13_schur hp R hsym hrow F).trans ?_, ?_⟩
  · rw [one_mul]
    exact aux13_full_moment_norm hβ hp g k hb
  intro C w
  by_cases hc : C.Finite
  · lift C to Finset Site using hc
    rw [finLift_coe]
    refine le_trans ?_ (aux13_attach_le L C w F)
    exact tsum_le_tsum fun i => mul_le_mul' le_rfl (aux13_restore hy g (k + 1) C i w)
  · simp [finLift, hc]

private theorem aux13_rooted_power {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {f : Set Site × Site → ℝ≥0∞} {B : ℝ≥0∞} {k : ℕ}
    (h : eLpNorm f (ENNReal.ofReal (k : ℝ)) (rootedLaw L β) ≤ B) :
    ∫⁻ z, f z ^ k ∂rootedLaw L β ≤ B ^ k := by
  let := isProbabilityMeasure_rootedLaw hβ
  by_cases hk : k = 0
  · simp [hk]
  have hk' : 0 < (k : ℝ) := by positivity
  rw [Auxiliary343.eLpNorm_enn_eq f (Auxiliary343.aestronglyMeasurable_rootedLaw _ _ _) hk'] at h
  have he := ENNReal.rpow_le_rpow h hk'.le
  rw [one_div, ENNReal.rpow_inv_rpow hk'.ne'] at he
  simpa only [ENNReal.rpow_natCast] using he

private theorem aux13_shift_norm (g : Site → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (x : Site) :
    eLpNorm (fun v => g (v + x)) (ENNReal.ofReal p) Measure.count =
      eLpNorm g (ENNReal.ofReal p) Measure.count := by
  rw [Auxiliary343.eLpNorm_enn_eq _ .of_discrete hp, Auxiliary343.eLpNorm_enn_eq g .of_discrete hp,
    lintegral_count, lintegral_count]
  exact congrArg (fun z : ℝ≥0∞ => z ^ (1 / p)) ((Equiv.addRight x).tsum_eq (fun v => g v ^ p))

/-- Restoration with an inner bound for the translates of the test and an outer tree bound for the
restored majorant. -/
theorem aux13_restored {L : ℕ} (hL : 1 ≤ L) {β βy : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hy : βy ≤ β)
    {p r m : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hm : 2 * m ≤ r) {n : ℕ} (hn : 1 ≤ n)
    (g : Site → ℝ≥0∞) (hg : eLpNorm g (ENNReal.ofReal p) Measure.count < ⊤)
    {B Bn : ℝ≥0∞} (hB : B ≠ ⊤)
    (hbn : ∀ x : Site, eLpNorm (fun z : Set Site × Site => testedSum (fun v => g (v + x)) z.1 z.2)
      (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ B)
    (tree : ∀ f : Site → ℝ≥0∞, eLpNorm f (ENNReal.ofReal p) Measure.count < ⊤ →
      eLpNorm (fun z : Set Site × Site => testedSum f z.1 z.2)
        (ENNReal.ofReal r) (rootedLaw L β) ≤ Bn * eLpNorm f (ENNReal.ofReal p) Measure.count) :
    (∫⁻ z, finLift (fun C =>
        ∑' i : {i : Site // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
          ∫⁻ ω, testedSum g (clusterOff C ω i) z.2 ^ n
            ∂percolationMeasure L βy) z.1 ∂rootedLaw L β) ≤
      susceptibility L β * B ^ (n - 1) * (Bn * eLpNorm g (ENNReal.ofReal p) Measure.count) ∧
    eLpNorm (fun z : Set Site × Site => explorationRate L βy g z.1 z.2)
      (ENNReal.ofReal (2 * m)) (rootedLaw L β) ≤
      susceptibility L β * (Bn * eLpNorm g (ENNReal.ofReal p) Measure.count) := by
  let := isProbabilityMeasure_rootedLaw hβ
  have aux (k : ℕ) (hk : k ≤ n) :
      eLpNorm (fun z : Set Site × Site => finLift (fun C =>
        ∑' i : {i : Site // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
          ∫⁻ ω, testedSum g (clusterOff C ω i) z.2 ^ (k + 1)
            ∂percolationMeasure L βy) z.1)
        (ENNReal.ofReal r) (rootedLaw L β) ≤
        susceptibility L β * B ^ k * (Bn * eLpNorm g (ENNReal.ofReal p) Measure.count) := by
    have hb (x : Site) : (∫⁻ z, testedSum (fun v => g (v + x)) z.1 z.2 ^ k
        ∂rootedLaw L β) ≤ B ^ k := by
      apply aux13_rooted_power hβ (f := fun z => testedSum (fun v => g (v + x)) z.1 z.2)
      exact (eLpNorm_le_eLpNorm_of_exponent_le
        (ENNReal.ofReal_le_ofReal (by exact_mod_cast hk))).trans (hbn x)
    obtain ⟨f, hf, hle⟩ := aux13_restore_test hL hβ hy hp g k hb
    have hf' := hf.trans_lt (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (susceptibility_lt_top hβ).ne (ENNReal.pow_ne_top hB)) hg.ne).lt_top
    refine le_trans ?_ ((tree f hf').trans ((mul_le_mul' le_rfl hf).trans ?_))
    · exact eLpNorm_mono_eNorm (Auxiliary343.aestronglyMeasurable_rootedLaw _ _ _)
        fun z => hle z.1 z.2
    · exact le_of_eq (by ring)
  refine ⟨?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h := (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal hr)).trans (aux k (Nat.le_succ k))
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm
      (Auxiliary343.aestronglyMeasurable_rootedLaw _ _ _)] at h
    rw [Nat.succ_sub_one]
    exact h
  · have h := (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal hm)).trans (aux 0 (by omega))
    simpa only [pow_zero, mul_one, zero_add, pow_one, aux13_off_mean, explorationRate] using h

theorem aux13_summable {g : Site → ℝ≥0∞} (hg : eLpNorm g 1 Measure.count < ⊤) :
    Summable fun x => (g x).toReal := by
  rw [eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count] at hg
  simp only [eNorm_eq_self] at hg
  exact ENNReal.summable_toReal hg.ne

theorem aux13_shift_summable {g : Site → ℝ≥0∞} (hs : Summable fun x => (g x).toReal)
    (a : Site) : Summable fun x => (g (x + a)).toReal :=
  hs.comp_injective (add_left_injective a)

/-- The Fourier series of a translate of a test is the original one times a character, so
vanishing outside a ball is translation invariant. -/
theorem aux13_shift_fourier (g : Site → ℝ≥0∞) (a : Site) (θ : UnitAddTorus (Fin 6))
    (h : ∑' x : Site, ((g x).toReal : ℂ) • mFourier x θ = 0) :
    ∑' x : Site, ((g (x + a)).toReal : ℂ) • mFourier x θ = 0 := by
  have key : ∑' x : Site, ((g (x + a)).toReal : ℂ) • mFourier x θ =
      mFourier (-a) θ * ∑' y : Site, ((g y).toReal : ℂ) • mFourier y θ := by
    rw [← tsum_mul_left]
    rw [← (Equiv.addRight a).tsum_eq
      (fun y => mFourier (-a) θ * (((g y).toReal : ℂ) • mFourier y θ))]
    refine tsum_congr fun x => ?_
    simp only [Equiv.coe_addRight, smul_eq_mul]
    rw [mul_left_comm, ← mFourier_add, show -a + (x + a) = x by abel]
  rw [key, h, mul_zero]

theorem aux13_scaled_shift {L : ℕ} {β : ℝ≥0} {q : ℝ} (hq : 0 < q) (g : Site → ℝ≥0∞)
    (hg : eLpNorm g (ENNReal.ofReal q) Measure.count < ⊤) (a : Site) :
    scaledNorm L β (ENNReal.ofReal q) (fun x => (g (x + a)).toReal) =
      scaledNorm L β (ENNReal.ofReal q) (fun x => (g x).toReal) := by
  have hg' : eLpNorm (fun v => g (v + a)) (ENNReal.ofReal q) Measure.count < ⊤ := by
    rwa [aux13_shift_norm g hq]
  unfold scaledNorm
  rw [aux13_real_norm hq hg, aux13_real_norm (g := fun v => g (v + a)) hq hg', aux13_shift_norm g hq]

theorem aux13_pairing {L : ℕ} {β : ℝ≥0} (hχ : 0 < chiReal L β)
    (hξ : 0 < corrLength L β) (g : Site → ℝ≥0∞) {N : ℝ≥0∞} (hN : N ≠ ⊤)
    {ΛA Λ F s : ℝ} (hΛA : 1 ≤ ΛA) (hΛ : ΛA ≤ Λ) (hF : 1 ≤ F)
    (hV0 : 0 ≤ flowV L β) (hVs : flowV L β ≤ s)
    (hpair : ENNReal.ofReal (corrLength L β ^ 6) *
      (∑' v, ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal ΛA * N) :
    ENNReal.ofReal (zetaReal L β) * (∑' v, twoPoint L β v * g v) ≤
      ENNReal.ofReal (Λ * chiReal L β *
        (F * s * chiReal L β ^ 2 / corrLength L β ^ 6 * N.toReal)) := by
  let χ := chiReal L β
  let X := corrLength L β ^ 6
  have hx : 0 < X := pow_pos hξ _
  have hχ' : 0 < χ := hχ
  have hl : 0 < ΛA := by linarith
  have hs0 : 0 ≤ s := hV0.trans hVs
  have hζ : zetaReal L β = flowV L β * χ ^ 2 := by
    show zetaReal L β = zetaReal L β / chiReal L β ^ 2 * chiReal L β ^ 2
    have : chiReal L β ≠ 0 := hχ.ne'
    field_simp
  have hζ0 : 0 ≤ zetaReal L β := by rw [hζ]; positivity
  have he (v : Site) : twoPoint L β v * g v =
      ENNReal.ofReal χ * (ENNReal.ofReal (normalizedTwoPoint L β v) * g v) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hχ'.le, normalizedTwoPoint]
    unfold χ
    rw [mul_div_cancel₀ _ hχ.ne', ENNReal.ofReal_toReal (twoPoint_ne_top _ _ _)]
  let I := ∑' v, ENNReal.ofReal (normalizedTwoPoint L β v) * g v
  simp_rw [he, ENNReal.tsum_mul_left]
  have ha : 0 ≤ zetaReal L β * χ / X := div_nonneg (mul_nonneg hζ0 hχ.le) hx.le
  calc
    _ = ENNReal.ofReal (zetaReal L β * χ / X) * (ENNReal.ofReal X * I) := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hζ0, ← ENNReal.ofReal_mul ha,
        div_mul_cancel₀ _ hx.ne']
    _ ≤ ENNReal.ofReal (zetaReal L β * χ / X) * (ENNReal.ofReal ΛA * N) :=
      mul_le_mul' le_rfl hpair
    _ = ENNReal.ofReal (zetaReal L β * χ / X * (ΛA * N.toReal)) := by
      conv_lhs => rhs; rhs; rw [← ENNReal.ofReal_toReal hN]
      rw [← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul ha]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have key : flowV L β * ΛA ≤ Λ * F * s := by
        have h1 : flowV L β * ΛA ≤ s * Λ := mul_le_mul hVs hΛ hl.le hs0
        have h2 : s * Λ ≤ Λ * F * s := by nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ Λ)]
        exact h1.trans h2
      have hN0 : 0 ≤ N.toReal := ENNReal.toReal_nonneg
      have hc : 0 ≤ χ ^ 3 / X * N.toReal := by positivity
      calc zetaReal L β * χ / X * (ΛA * N.toReal)
          = (χ ^ 3 / X * N.toReal) * (flowV L β * ΛA) := by rw [hζ]; ring
        _ ≤ (χ ^ 3 / X * N.toReal) * (Λ * F * s) := mul_le_mul_of_nonneg_left key hc
        _ = Λ * χ * (F * s * χ ^ 2 / X * N.toReal) := by ring

theorem aux13_coef_le {lam H C C₁ s c A : ℝ} (hH : 1 ≤ H) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hA : 0 ≤ A) (hc : 0 < c) (hC₁ : 0 < C₁) (hC : C₁ ≤ C) (hC2 : 2 * C₁ / c ≤ C)
    (hs : 1 / 2 * (c * lam ^ (0.287 : ℝ)) ≤ s) :
    C₁ * H ^ C₁ ≤ lam ^ (-(A + 0.287)) * (C * H ^ C * s) := by
  have hC0 : 0 < C := lt_of_lt_of_le hC₁ hC
  have h1 : H ^ C₁ ≤ H ^ C := Real.rpow_le_rpow_of_exponent_le hH hC
  have h2 : 2 * C₁ ≤ C * c := (div_le_iff₀ hc).mp hC2
  have hl0 : 0 < lam ^ (0.287 : ℝ) := Real.rpow_pos_of_pos hlam _
  have h3 : C₁ * lam ^ (0.287 : ℝ) ≤ C * s := by
    calc C₁ * lam ^ (0.287 : ℝ) ≤ C * (1 / 2 * (c * lam ^ (0.287 : ℝ))) := by nlinarith
      _ ≤ C * s := mul_le_mul_of_nonneg_left hs hC0.le
  have hΛ' : lam ^ (-(A + 0.287)) * lam ^ (0.287 : ℝ) = lam ^ (-A) := by
    rw [← Real.rpow_add hlam]
    congr 1
    ring
  have hone : 1 ≤ lam ^ (-A) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1 (by linarith)
  have hΛ0 : 0 ≤ lam ^ (-(A + 0.287)) := (Real.rpow_pos_of_pos hlam _).le
  have hH0 : 0 < H := by linarith
  have hHC : 0 < H ^ C₁ := Real.rpow_pos_of_pos hH0 _
  have hCs : 0 ≤ C * s := le_trans (by positivity) h3
  calc C₁ * H ^ C₁ ≤ lam ^ (-A) * (C₁ * H ^ C₁) := le_mul_of_one_le_left (by positivity) hone
    _ = lam ^ (-(A + 0.287)) * ((C₁ * lam ^ (0.287 : ℝ)) * H ^ C₁) := by
      rw [← hΛ']
      ring
    _ ≤ lam ^ (-(A + 0.287)) * ((C * s) * H ^ C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h3 h1 hHC.le hCs) hΛ0
    _ = _ := by ring

theorem aux13_final2 {χ Λ Mg : ℝ} (hΛ : 0 ≤ Λ) (hχ : 0 ≤ χ) (hM : 0 ≤ Mg) {n : ℕ}
    (hn : 1 ≤ n) :
    ENNReal.ofReal χ * ENNReal.ofReal Mg ^ (n - 1) * (ENNReal.ofReal Λ * ENNReal.ofReal Mg) =
      ENNReal.ofReal (Λ * χ * Mg ^ n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← ENNReal.ofReal_pow hM, ← ENNReal.ofReal_mul hχ,
    ← ENNReal.ofReal_mul hΛ, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem aux13_final3 {χ Λ Mg : ℝ} (hΛ : 0 ≤ Λ) (hχ : 0 ≤ χ) :
    ENNReal.ofReal χ * (ENNReal.ofReal Λ * ENNReal.ofReal Mg) =
      ENNReal.ofReal (Λ * χ * Mg) := by
  rw [← ENNReal.ofReal_mul hΛ, ← ENNReal.ofReal_mul hχ]
  congr 1
  ring

end Auxiliary2386.EarlierExplorationTestHypothesesRefinedOfInputs
end Z6
