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
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Model.Monotonicity

/-!
# Restoration of the earlier exploration tests

After restoration to terminal intensity, distinguish one tested site in the inner moment. Symmetry
of the resulting kernel and rerooting bound both its row and column sums by the same rooted
moment.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2976.EarlierExplorationTestHypotheses

abbrev Site := Fin 6 → ℤ

private theorem schur {p : ℝ} (hp : 1 ≤ p) (R : Site → Site → ℝ≥0∞)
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

private theorem test_eq (g : Site → ℝ≥0∞) (C : Set Site) (w : Site) :
    testedSum g C w = ∑' v : Site, {A : Set Site | v ∈ A}.indicator
        (fun _ => g (v - w)) C := by
  rw [testedSum, tsum_subtype C (fun v => g (v - w))]
  exact tsum_congr fun v => by simp [Set.indicator]

private theorem test_meas (g : Site → ℝ≥0∞) (w : Site) :
    Measurable fun C => testedSum g C w := by
  simp_rw [test_eq]
  exact Measurable.tsum fun v => measurable_const.indicator (measurableSet_mem v)

private theorem test_mono (g : Site → ℝ≥0∞) (w : Site) :
    Monotone fun C => testedSum g C w := by
  classical
  intro C D h
  simp only [test_eq]
  refine tsum_le_tsum fun v => ?_
  by_cases hv : v ∈ C
  · simp [hv, h hv]
  · simp [hv]

private theorem test_add (g : Site → ℝ≥0∞) (C : Set Site) (w a : Site) :
    testedSum g ((· + a) '' C) (w + a) = testedSum g C w := by
  unfold testedSum
  rw [← (Equiv.Set.image (· + a) C (add_left_injective a)).tsum_eq]
  exact tsum_congr fun v => congrArg g (add_sub_add_right_eq_sub _ _ _)

private theorem test_shift (g : Site → ℝ≥0∞) (C : Set Site) (a : Site) :
    testedSum g ((· + a) '' C) 0 = testedSum (fun v => g (v + a)) C 0 := by
  unfold testedSum
  rw [← (Equiv.Set.image (· + a) C (add_left_injective a)).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [sub_zero]
  rfl

-- The marked endpoint of an inner moment can exchange places with its root.
private noncomputable def marked (L : ℕ) (β : ℝ≥0) (g : Site → ℝ≥0∞) (k : ℕ)
    (x y : Site) : ℝ≥0∞ :=
  ∫⁻ ω, {ω | y ∈ cluster ω x}.indicator
    (fun ω => testedSum g (cluster ω x) 0 ^ k) ω ∂percolationMeasure L β

private theorem marked_symm (L : ℕ) (β : ℝ≥0) (g : Site → ℝ≥0∞) (k : ℕ) (x y : Site) :
    marked L β g k x y = marked L β g k y x := by
  classical
  refine lintegral_congr fun ω => ?_
  by_cases h : y ∈ cluster ω x
  · have h' := (mem_cluster_comm ω x y).mp h
    rw [Set.indicator_of_mem (show ω ∈ {ω | y ∈ cluster ω x} from h),
      Set.indicator_of_mem (show ω ∈ {ω | x ∈ cluster ω y} from h'), cluster_eq_of_mem h]
  · have h' := mt (mem_cluster_comm ω x y).mpr h
    simp [h, h']

private theorem marked_sum (L : ℕ) (β : ℝ≥0) (g : Site → ℝ≥0∞) (k : ℕ)
    (x : Site) (f : Site → ℝ≥0∞) :
    (∑' y, marked L β g k x y * f y) =
      ∫⁻ ω, testedSum g (cluster ω x) 0 ^ k * testedSum f (cluster ω x) 0
        ∂percolationMeasure L β := by
  let F (y : Site) := {ω | y ∈ cluster ω x}.indicator
    (fun ω => testedSum g (cluster ω x) 0 ^ k)
  have hm (y : Site) : Measurable (F y) :=
    (((test_meas g 0).comp (Bridge.measurable_cluster x)).pow_const k).indicator
      (Bridge.measurable_cluster x (measurableSet_mem y))
  change (∑' y, (∫⁻ ω, F y ω ∂percolationMeasure L β) * f y) = _
  simp_rw [← fun y => lintegral_mul_const (μ := percolationMeasure L β) (f y) (hm y)]
  rw [← lintegral_tsum (f := fun y ω => F y ω * f y) fun y =>
    ((hm y).mul measurable_const).aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [test_eq f, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => by
    by_cases hy : y ∈ cluster ω x <;> simp [F, hy]

private theorem marked_row {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : Site → ℝ≥0∞) (k : ℕ) (x : Site) :
    (∑' y, marked L β g k x y) = susceptibility L β *
      ∫⁻ p, testedSum (fun v => g (v + x)) p.1 p.2 ^ k ∂rootedLaw L β := by
  let f := fun v => g (v + x)
  have hinv (C : Set Site) (w a : Site) :
      testedSum f ((· + a) '' C) (w + a) ^ k = testedSum f C w ^ k := by rw [test_add]
  rw [lintegral_rootedLaw_of_invariant hβ
    (fun p => testedSum f p.1 p.2 ^ k) hinv,
    ENNReal.mul_div_cancel (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
      (susceptibility_lt_top hβ).ne]
  have h := marked_sum L β g k x (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have he := lintegral_cluster_add L β 0 x (fun C =>
    testedSum g C 0 ^ k * testedSum (fun _ => 1) C 0)
  rw [zero_add] at he
  rw [he]
  refine lintegral_congr fun ω => ?_
  rw [test_shift, test_shift, mul_comm]
  simp only [testedSum, ENNReal.tsum_set_one, f]

private theorem full_moment_norm {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {p : ℝ} (hp : 1 ≤ p) (g : Site → ℝ≥0∞) (k : ℕ) {B : ℝ≥0∞}
    (hb : ∀ x : Site, (∫⁻ z, testedSum (fun v => g (v + x)) z.1 z.2 ^ k
      ∂rootedLaw L β) ≤ B ^ k) :
    eLpNorm (fun i => ∫⁻ ω, testedSum g (cluster ω i) 0 ^ (k + 1) ∂percolationMeasure L β)
        (ENNReal.ofReal p) Measure.count ≤
      susceptibility L β * B ^ k * eLpNorm g (ENNReal.ofReal p) Measure.count := by
  have h := schur hp (marked L β g k) (marked_symm L β g k)
    (fun i => (marked_row hβ g k i).trans_le (mul_le_mul' le_rfl (hb i))) g
  simpa only [marked_sum, pow_succ] using h

private theorem restore {L : ℕ} {β βy : ℝ≥0} (hy : βy ≤ β)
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
  simp only [zero_add, test_shift] at he'
  rw [he']
  refine le_trans (b := ∫⁻ ω, testedSum g (cluster ω i) w ^ n ∂percolationMeasure L βy)
    (lintegral_mono fun ω => pow_le_pow_left' (test_mono g w
      (Auxiliary47.clusterOff_subset_cluster C ω i)) _) ?_
  rw [he]
  exact lintegral_cluster_mono L hy ((test_meas _ _).pow_const n)
    fun _ _ h => pow_le_pow_left' (test_mono _ _ h) _

private theorem attach_le (L : ℕ) (C : Finset Site) (w : Site) (f : Site → ℝ≥0∞) :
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

private theorem restore_test {L : ℕ} (hL : 1 ≤ L) {β βy : ℝ≥0}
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
  refine ⟨fun x => ∑' i, R x i * F i, (schur hp R hsym hrow F).trans ?_, ?_⟩
  · rw [one_mul]
    exact full_moment_norm hβ hp g k hb
  intro C w
  by_cases hc : C.Finite
  · lift C to Finset Site using hc
    rw [finLift_coe]
    refine le_trans ?_ (attach_le L C w F)
    exact tsum_le_tsum fun i => mul_le_mul' le_rfl (restore hy g (k + 1) C i w)
  · simp [finLift, hc]

private theorem off_mean (L : ℕ) (b : ℝ≥0) (g : Site → ℝ≥0∞) (A : Finset Site)
    (i w : Site) :
    (∫⁻ ω, testedSum g (clusterOff A ω i) w ∂percolationMeasure L b) =
      ∑' v, twoPointOff L b A i v * g (v - w) := by
  have h (v : Site) : MeasurableSet {ω | v ∈ clusterOff A ω i} :=
    Auxiliary47.measurable_clusterOff' A i (measurableSet_mem v)
  have he (ω : Bond → Bool) : testedSum g (clusterOff A ω i) w =
      ∑' v, {ω | v ∈ clusterOff A ω i}.indicator (fun _ => g (v - w)) ω := by
    rw [test_eq]
    exact tsum_congr fun v => by simp [Set.indicator]
  simp_rw [he]
  rw [lintegral_tsum fun v => (measurable_const.indicator (h v)).aemeasurable]
  exact tsum_congr fun v => by rw [lintegral_indicator (h v), setLIntegral_const, mul_comm]; rfl

private theorem rooted_power {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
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

private theorem shift_norm (g : Site → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (x : Site) :
    eLpNorm (fun v => g (v + x)) (ENNReal.ofReal p) Measure.count =
      eLpNorm g (ENNReal.ofReal p) Measure.count := by
  rw [Auxiliary343.eLpNorm_enn_eq _ .of_discrete hp, Auxiliary343.eLpNorm_enn_eq g .of_discrete hp,
    lintegral_count, lintegral_count]
  exact congrArg (fun z : ℝ≥0∞ => z ^ (1 / p)) ((Equiv.addRight x).tsum_eq (fun v => g v ^ p))

/-- Restore the off-cluster tests and estimate their rooted norms. The
terminal tree estimate is used both for translated tests in the row bound
and for the resulting test after convolution with the interaction. -/
theorem restored_bounds {L : ℕ} (hL : 1 ≤ L) {β βy : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hy : βy ≤ β)
    {p r m : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hm : 2 * m ≤ r)
    {n : ℕ} (hn : 1 ≤ n) (hnr : (n : ℝ) ≤ r)
    (g : Site → ℝ≥0∞) (hg : eLpNorm g (ENNReal.ofReal p) Measure.count < ⊤)
    {B M : ℝ≥0∞} (hM : M ≠ ⊤) (hB : B * eLpNorm g (ENNReal.ofReal p) Measure.count ≤ M)
    (tree : ∀ (f : Site → ℝ≥0∞), eLpNorm f (ENNReal.ofReal p) Measure.count < ⊤ →
      eLpNorm (fun z : Set Site × Site => testedSum f z.1 z.2)
        (ENNReal.ofReal r) (rootedLaw L β) ≤ B * eLpNorm f (ENNReal.ofReal p) Measure.count) :
    eLpNorm (fun z : Set Site × Site => testedSum g z.1 z.2)
      (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ M ∧
    (∫⁻ z, finLift (fun C =>
        ∑' i : {i : Site // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
          ∫⁻ ω, testedSum g (clusterOff C ω i) z.2 ^ n
            ∂percolationMeasure L βy) z.1 ∂rootedLaw L β) ≤ susceptibility L β * M ^ n ∧
    eLpNorm (fun z : Set Site × Site => explorationRate L βy g z.1 z.2)
      (ENNReal.ofReal (2 * m)) (rootedLaw L β) ≤ susceptibility L β * M := by
  let := isProbabilityMeasure_rootedLaw hβ
  have hp0 : 0 < p := by linarith
  have aux (k : ℕ) (hk : (k : ℝ) ≤ r) :
      eLpNorm (fun z : Set Site × Site => finLift (fun C =>
        ∑' i : {i : Site // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
          ∫⁻ ω, testedSum g (clusterOff C ω i) z.2 ^ (k + 1)
            ∂percolationMeasure L βy) z.1)
        (ENNReal.ofReal r) (rootedLaw L β) ≤ susceptibility L β * M ^ (k + 1) := by
    have hb (x : Site) : (∫⁻ z, testedSum (fun v => g (v + x)) z.1 z.2 ^ k
        ∂rootedLaw L β) ≤ M ^ k := by
      apply rooted_power hβ (f := fun z => testedSum (fun v => g (v + x)) z.1 z.2)
      refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hk)).trans ?_
      have ht := tree (fun v => g (v + x)) (by rw [shift_norm g hp0]; exact hg)
      rw [shift_norm g hp0] at ht
      exact ht.trans hB
    obtain ⟨f, hf, hle⟩ := restore_test hL hβ hy hp g k hb
    have hf' := hf.trans_lt (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (susceptibility_lt_top hβ).ne (ENNReal.pow_ne_top hM)) hg.ne).lt_top
    refine le_trans ?_ ((tree f hf').trans ((mul_le_mul' le_rfl hf).trans ?_))
    · exact eLpNorm_mono_eNorm (Auxiliary343.aestronglyMeasurable_rootedLaw _ _ _)
        fun z => hle z.1 z.2
    rw [pow_succ, mul_left_comm B, ← mul_assoc (susceptibility L β) (M ^ k)]
    exact mul_le_mul' le_rfl hB
  refine ⟨(eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hnr)).trans
    ((tree g hg).trans hB), ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h := (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal hr)).trans (aux k (by push_cast at hnr; linarith))
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm
      (Auxiliary343.aestronglyMeasurable_rootedLaw _ _ _)] at h
    exact h
  · have h := (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal hm)).trans (aux 0 (by push_cast; linarith))
    simpa only [zero_add, pow_one, off_mean, explorationRate] using h

end Auxiliary2976.EarlierExplorationTestHypotheses
end Z6
