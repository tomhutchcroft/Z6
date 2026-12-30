module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Spatial seed moment bound

The sprinkling bound splits the seed moment into displacements within the seed and a convolution
of the interaction kernel with the later two-point function.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ

private noncomputable def weight (p : ℕ) (x : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (‖latticeEuclid x‖ ^ p)

private noncomputable def step (L : ℕ) (x : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (interaction L x)

private noncomputable def mass (L : ℕ) (b : ℝ≥0) (x : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (normalizedTwoPoint L b x)

private theorem cluster_moment_eq_indicator (p : ℕ) (ω : Bond → Bool) :
    (∑' x : cluster ω 0, weight p x) =
      ∑' x : Site, {η : Bond → Bool | x ∈ cluster η 0}.indicator (fun _ => weight p x) ω := by
  rw [tsum_subtype]
  exact tsum_congr fun _ => rfl

private theorem cluster_moment_eq_tsum (L : ℕ) (b : ℝ≥0) (p : ℕ) :
    (∫⁻ ω, ∑' x : cluster ω 0, weight p x ∂percolationMeasure L b) =
      ∑' x, weight p x * twoPoint L b x := by
  simp_rw [cluster_moment_eq_indicator]
  rw [lintegral_tsum fun x =>
    (measurable_const.indicator (measurableSet_mem_cluster x)).aemeasurable]
  simp_rw [lintegral_indicator_const (measurableSet_mem_cluster _), twoPoint]

private theorem summable_moment {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    Summable (fun x : Site => ‖latticeEuclid x‖ ^ p * normalizedTwoPoint L b x) := by
  let F (ω : Bond → Bool) := ∑' x : cluster ω 0, weight p x
  have hmeas : Measurable F := by
    simp only [F]
    simp_rw [cluster_moment_eq_indicator]
    exact Measurable.tsum fun x => measurable_const.indicator (measurableSet_mem_cluster x)
  have htend := (subcritical_uniform_integrability hL hb).2.2 p
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists
  have htail : (∫⁻ ω in {ω | (N : ℝ≥0∞) ≤ F ω}, F ω ∂percolationMeasure L b) < 1 :=
    lt_of_le_of_lt (le_iSup_of_le b (by
      refine le_iSup_of_le (show b ≤ b from le_rfl) ?_
      rfl)) hN
  have hfin : (∫⁻ ω, F ω ∂percolationMeasure L b) < ⊤ := by
    let S := {ω | (N : ℝ≥0∞) ≤ F ω}
    have hS : MeasurableSet S := measurableSet_le measurable_const hmeas
    have hle : (∫⁻ ω in Sᶜ, F ω ∂percolationMeasure L b) ≤ (N : ℝ≥0∞) := by
      calc
        _ ≤ ∫⁻ _ in Sᶜ, (N : ℝ≥0∞) ∂percolationMeasure L b :=
          setLIntegral_mono' hS.compl fun _ hω => le_of_not_ge hω
        _ ≤ _ := by
          rw [setLIntegral_const]
          exact mul_le_of_le_one_right zero_le prob_le_one
    rw [← lintegral_add_compl F hS]
    exact ENNReal.add_lt_top.2 ⟨htail.trans (by simp), hle.trans_lt (ENNReal.natCast_lt_top N)⟩
  change (∫⁻ ω, ∑' x : cluster ω 0, weight p x ∂percolationMeasure L b) < ⊤ at hfin
  rw [cluster_moment_eq_tsum] at hfin
  have hs := (ENNReal.summable_toReal hfin.ne).div_const (chiReal L b)
  simpa only [weight, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _),
    normalizedTwoPoint, mul_div_assoc] using hs

private theorem tsum_mass {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∑' x, mass L b x = 1 := by
  simp only [mass]
  rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L b)
    (summable_normalizedTwoPoint hb), tsum_normalizedTwoPoint hb, ENNReal.ofReal_one]

private theorem tsum_weight_mass {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    ∑' x, weight p x * mass L b x = ENNReal.ofReal (twoPointMoment L b p) := by
  simp only [weight, mass, ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun x => mul_nonneg (pow_nonneg (norm_nonneg _) _) (normalizedTwoPoint_nonneg L b x))
    (summable_moment hL hb p)).symm

private theorem twoPoint_eq_susceptibility_mul_mass {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    twoPoint L b x = susceptibility L b * mass L b x := by
  have hbr : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hbr
  rw [mass, normalizedTwoPoint, ← ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne,
    ← chiReal_coe, ← ENNReal.ofReal_mul hχ.le]
  have hc : chiReal L b * ((twoPoint L b x).toReal / chiReal L b) =
      (twoPoint L b x).toReal := by field_simp
  rw [hc, ENNReal.ofReal_toReal (twoPoint_ne_top L b x)]

private theorem moment_two_eq_corrLength_sq (L : ℕ) (b : ℝ≥0) :
    twoPointMoment L b 2 = corrLength L b ^ 2 := by
  rw [corrLength_sq, xiSqReal, Real.toNNReal_coe, twoPointMoment]
  have hmoment : spatialSecondMoment L b = ∑' x, weight 2 x * twoPoint L b x := by
    have hnorm (x : Site) : ‖latticeEuclid x‖ ^ 2 = ∑ i, (x i : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [latticeEuclid, Real.norm_eq_abs]
    simpa only [spatialSecondMoment, weight, hnorm] using cluster_moment_eq_tsum L b 2
  rw [hmoment]
  simp only [weight]
  rw [ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (twoPoint_ne_top L b x))]
  simp only [normalizedTwoPoint, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
  simp_rw [← mul_div_assoc]
  rw [tsum_div_const]

private theorem corrLength_pow_le_moment {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {p : ℕ} (hp : 2 ≤ p) :
    corrLength L b ^ p ≤ twoPointMoment L b p := by
  let x (z : Site) := ‖latticeEuclid z‖ ^ 2
  let ν : Measure ℝ := Measure.sum fun z => mass L b z • Measure.dirac (x z)
  have : IsProbabilityMeasure ν := by
    constructor
    simpa only [ν, Measure.sum_apply _ MeasurableSet.univ, smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one] using tsum_mass hb
  let q : ℝ := (p : ℝ) / 2
  have hq : 1 ≤ q := by
    dsimp [q]
    exact (le_div_iff₀ (by norm_num)).2 (by exact_mod_cast hp)
  have hpow (y : ℝ) (hy : 0 ≤ y) : (y ^ (2 : ℕ)) ^ q = y ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy, ← Real.rpow_natCast]
    congr 1
    dsimp [q]
    ring
  have hcast (z : Site) : (mass L b z).toReal = normalizedTwoPoint L b z :=
    ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg L b z)
  have hfinite (z : Site) : mass L b z ≠ ⊤ := ENNReal.ofReal_ne_top
  have hi : Integrable id ν := by
    apply integrable_sum_dirac hfinite
    simpa only [hcast, id_eq, x, Real.norm_of_nonneg (sq_nonneg _),
      mul_comm (normalizedTwoPoint L b _)] using summable_moment hL hb 2
  have hqint : Integrable ((fun y : ℝ => y ^ q) ∘ id) ν := by
    apply integrable_sum_dirac hfinite
    simpa only [hcast, Function.comp_apply, id_eq, x, hpow _ (norm_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), mul_comm (normalizedTwoPoint L b _)]
      using summable_moment hL hb p
  have hpos : ∀ᵐ y ∂ν, id y ∈ Set.Ici (0 : ℝ) := by
    rw [ae_iff]
    change ν (Set.Ici (0 : ℝ))ᶜ = 0
    dsimp only [ν]
    rw [Measure.sum_apply _ measurableSet_Ici.compl]
    simp [smul_apply, Measure.dirac_apply', x]
  have hj := (convexOn_rpow hq).map_integral_le (Real.continuous_rpow_const (zero_le_one.trans hq)).continuousOn
    isClosed_Ici hpos hi hqint
  rw [integral_sum_dirac hfinite, integral_sum_dirac hfinite] at hj
  simp only [hcast, id_eq, x, smul_eq_mul, mul_comm (normalizedTwoPoint L b _),
    hpow _ (norm_nonneg _)] at hj
  change (twoPointMoment L b 2) ^ q ≤ twoPointMoment L b p at hj
  rwa [moment_two_eq_corrLength_sq L b, hpow _ (corrLength_nonneg L b)] at hj

private theorem weight_triangle (p : ℕ) (u a w v : Site) :
    weight p (v - u) ≤ (3 : ℝ≥0∞) ^ p *
      (weight p (v - w) + weight p (w - a) + weight p (a - u)) := by
  let x := ‖latticeEuclid (v - w)‖
  let y := ‖latticeEuclid (w - a)‖
  let z := ‖latticeEuclid (a - u)‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have he : latticeEuclid (v - u) = latticeEuclid (v - w) +
      latticeEuclid (w - a) + latticeEuclid (a - u) := by
    ext i
    simp only [latticeEuclid, PiLp.add_apply, WithLp.ofLp_toLp, Pi.sub_apply, Int.cast_sub]
    ring
  have ht : ‖latticeEuclid (v - u)‖ ≤ x + y + z := by
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hm : x + y + z ≤ 3 * max x (max y z) := by
    have h₁ := le_max_left x (max y z)
    have h₂ := (le_max_left y z).trans (le_max_right x (max y z))
    have h₃ := (le_max_right y z).trans (le_max_right x (max y z))
    linarith
  have hpow : ‖latticeEuclid (v - u)‖ ^ p ≤ 3 ^ p * (x ^ p + y ^ p + z ^ p) := by
    calc
      _ ≤ (3 * max x (max y z)) ^ p := pow_le_pow_left₀ (norm_nonneg _) (ht.trans hm) _
      _ = 3 ^ p * max (x ^ p) (max (y ^ p) (z ^ p)) := by
        rw [mul_pow, max_pow_of_nonneg hx (hy.trans (le_max_left _ _)),
          max_pow_of_nonneg hy hz]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hx' := pow_nonneg hx p
        have hy' := pow_nonneg hy p
        have hz' := pow_nonneg hz p
        exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hc : ENNReal.ofReal (3 ^ p) = (3 : ℝ≥0∞) ^ p := by
    rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (3 : ℝ))]
    norm_num
  simpa only [weight, ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ) ^ p), hc,
    ENNReal.ofReal_add (add_nonneg (pow_nonneg hx _) (pow_nonneg hy _)) (pow_nonneg hz _),
    ENNReal.ofReal_add (pow_nonneg hx _) (pow_nonneg hy _)] using ENNReal.ofReal_le_ofReal hpow

private theorem tsum_step {L : ℕ} (hL : 1 ≤ L) (a : Site) :
    ∑' w, step L (w - a) = 1 := by
  calc
    _ = ∑' w, step L w := (Equiv.subRight a).tsum_eq _
    _ = 1 := by
      simp only [step]
      rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
        (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]

private theorem two_step_moment {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {p : ℕ} (hp : 2 ≤ p)
    (hrange : ∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ corrLength L b) (u a : Site) :
    (∑' w, step L (w - a) * ∑' v, weight p (v - u) * mass L b (v - w)) ≤
      (3 : ℝ≥0∞) ^ p * (weight p (a - u) +
        (ENNReal.ofReal (twoPointMoment L b p) + ENNReal.ofReal (twoPointMoment L b p))) := by
  let k := (3 : ℝ≥0∞) ^ p
  let m := ENNReal.ofReal (twoPointMoment L b p)
  have hv (w : Site) :
      (∑' v, weight p (v - u) * mass L b (v - w)) ≤
        k * (m + weight p (w - a) + weight p (a - u)) := by
    calc
      _ ≤ ∑' v, (k * (weight p (v - w) + weight p (w - a) + weight p (a - u))) *
          mass L b (v - w) :=
        tsum_le_tsum fun v => by
          gcongr
          exact weight_triangle p u a w v
      _ = _ := by
        simp only [mul_assoc, add_mul, ENNReal.tsum_mul_left, tsum_add]
        rw [show (∑' v, weight p (v - w) * mass L b (v - w)) = m by
          exact ((Equiv.subRight w).tsum_eq _).trans (tsum_weight_mass hL hb p)]
        rw [show (∑' v, mass L b (v - w)) = 1 by
          exact ((Equiv.subRight w).tsum_eq _).trans (tsum_mass hb)]
        simp
  calc
    _ ≤ ∑' w, step L (w - a) * (k * (weight p (a - u) + (m + m))) := by
      apply tsum_le_tsum
      intro w
      change step L (w - a) * (∑' v, weight p (v - u) * mass L b (v - w)) ≤ _
      by_cases hJ : 0 < interaction L (w - a)
      · have hr := ENNReal.ofReal_le_ofReal
          ((pow_le_pow_left₀ (norm_nonneg _) (hrange _ hJ) p).trans
            (corrLength_pow_le_moment hL hb hp))
        calc
          _ ≤ step L (w - a) * (k * (m + weight p (w - a) + weight p (a - u))) := by
            gcongr
            exact hv w
          _ ≤ step L (w - a) * (k * (m + m + weight p (a - u))) := by
            gcongr
            exact hr
          _ = _ := by rw [add_comm (m + m)]
      · simp [step, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hJ)]
    _ = _ := by rw [ENNReal.tsum_mul_right, tsum_step hL, one_mul]

private theorem futureJoinProb_le_convolution {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (v : Site)
    (hspr : let term := fun w : Site =>
        (∑ a ∈ A, interaction L (w - a)) * (twoPoint L t (v - w)).toReal
      Summable term ∧ futureJoinProb L s t A v ≤
        (if v ∈ A then 1 else 0) + ENNReal.ofReal (((t : ℝ) - s) * ∑' w, term w)) :
    futureJoinProb L s t A v ≤ (if v ∈ A then 1 else 0) +
      (ENNReal.ofReal ((t : ℝ) - s) * susceptibility L t) *
        ∑ a ∈ A, ∑' w, step L (w - a) * mass L t (v - w) := by
  let term (w : Site) := (∑ a ∈ A, interaction L (w - a)) * (twoPoint L t (v - w)).toReal
  have hterm (w : Site) : 0 ≤ term w :=
    mul_nonneg (Finset.sum_nonneg fun a _ => Bridge.interaction_nonneg L _) ENNReal.toReal_nonneg
  have hd : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hst)
  refine hspr.2.trans (le_of_eq ?_)
  change _ + ENNReal.ofReal (((t : ℝ) - s) * ∑' w, term w) = _
  rw [ENNReal.ofReal_mul hd, ENNReal.ofReal_tsum_of_nonneg hterm hspr.1]
  congr 1
  have he (w : Site) : ENNReal.ofReal (term w) =
      susceptibility L t * ∑ a ∈ A, step L (w - a) * mass L t (v - w) := by
    simp only [term, step]
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun a _ => Bridge.interaction_nonneg L _),
      ENNReal.ofReal_sum_of_nonneg (fun a _ => Bridge.interaction_nonneg L _),
      ENNReal.ofReal_toReal (twoPoint_ne_top L t _),
      twoPoint_eq_susceptibility_mul_mass ht, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl
  simp_rw [he]
  simp only [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), mul_assoc]

private theorem convolution_moment {L : ℕ} (hL : 1 ≤ L) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {p : ℕ} (hp : 2 ≤ p)
    (hrange : ∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ corrLength L t)
    (A : Finset Site) :
    (∑ u ∈ A, ∑' v, weight p (v - u) *
      ∑ a ∈ A, ∑' w, step L (w - a) * mass L t (v - w)) ≤
      (3 : ℝ≥0∞) ^ p *
        ((∑ u ∈ A, ∑ a ∈ A, weight p (a - u)) + (A.card : ℝ≥0∞) ^ 2 *
          (ENNReal.ofReal (twoPointMoment L t p) + ENNReal.ofReal (twoPointMoment L t p))) := by
  let m := ENNReal.ofReal (twoPointMoment L t p)
  let k := (3 : ℝ≥0∞) ^ p
  calc
    _ = ∑ u ∈ A, ∑ a ∈ A, ∑' w, step L (w - a) * ∑' v, weight p (v - u) * mass L t (v - w) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Finset.mul_sum, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_congr fun w => ?_
      exact tsum_congr fun v => by ac_rfl
    _ ≤ ∑ u ∈ A, ∑ a ∈ A, k * (weight p (a - u) + (m + m)) := by
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun a _ =>
        two_step_moment hL ht hp hrange u a
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        pow_two, mul_assoc, m, k, mul_add]

private theorem tsum_weight_indicator (p : ℕ) (A : Finset Site) (u : Site) :
    (∑' v, weight p (v - u) * (if v ∈ A then 1 else 0)) = ∑ v ∈ A, weight p (v - u) := by
  rw [← Finset.tsum_subtype']
  simp only [mul_ite, mul_one, mul_zero]
  rw [tsum_subtype (A : Set Site) (fun v => weight p (v - u))]
  exact tsum_congr fun _ => by simp [Set.indicator_apply]

private theorem seed_le_of_sprinkling {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {p : ℕ} (hp : 2 ≤ p)
    (hrange : ∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ corrLength L t)
    {B : ℝ} (hB : chiReal L s / chiReal L t + chiReal L s * ((t : ℝ) - s) ≤ B)
    (A : Finset Site) (hA : A.Nonempty)
    (hspr : ∀ v : Site, let term := fun w : Site =>
        (∑ a ∈ A, interaction L (w - a)) * (twoPoint L t (v - w)).toReal
      Summable term ∧ futureJoinProb L s t A v ≤
        (if v ∈ A then 1 else 0) + ENNReal.ofReal (((t : ℝ) - s) * ∑' w, term w)) :
    seedSpatialMoment L s t p A ≤ ENNReal.ofReal B * (1 + 2 * (3 : ℝ≥0∞) ^ p) *
      (ENNReal.ofReal (twoPointMoment L t p) +
        (((A.card : ℝ≥0∞) ^ 2)⁻¹ * ∑ u ∈ A, ∑ a ∈ A, weight p (u - a))) := by
  let d := ENNReal.ofReal ((t : ℝ) - s)
  let k := (3 : ℝ≥0∞) ^ p
  let m := ENNReal.ofReal (twoPointMoment L t p)
  let n := (A.card : ℝ≥0∞) ^ 2
  let P := ∑ u ∈ A, ∑ a ∈ A, weight p (a - u)
  let Q (v : Site) := ∑ a ∈ A, ∑' w, step L (w - a) * mass L t (v - w)
  have hP : P = ∑ u ∈ A, ∑ a ∈ A, weight p (u - a) := Finset.sum_comm
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have ht_real : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hχt0 : susceptibility L t ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L t)).ne'
  have hχtT := (susceptibility_lt_top ht).ne
  have hn0 : n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hA.card_ne_zero)
  have hnT : n ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hn : n⁻¹ * n = 1 := ENNReal.inv_mul_cancel hn0 hnT
  have hχ (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
      ENNReal.ofReal (chiReal L b) = susceptibility L b := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hs_nonneg : 0 ≤ chiReal L s := by
    rw [chiReal_coe]
    exact ENNReal.toReal_nonneg
  have hθ : susceptibility L s / susceptibility L t ≤ ENNReal.ofReal B := by
    rw [← hχ s hs, ← hχ t ht, ← ENNReal.ofReal_div_of_pos (chiReal_pos ht_real)]
    apply ENNReal.ofReal_le_ofReal
    have hd : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hst)
    linarith only [hB, mul_nonneg hs_nonneg hd]
  have hΔ : susceptibility L s * d ≤ ENNReal.ofReal B := by
    rw [← hχ s hs, ← ENNReal.ofReal_mul hs_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have hθreal : 0 ≤ chiReal L s / chiReal L t := by simp only [chiReal_coe]; positivity
    linarith only [hB, hθreal]
  have hbound :
      (∑ u ∈ A, ∑' v, weight p (v - u) * futureJoinProb L s t A v) ≤
        P + (d * susceptibility L t) * (k * (P + n * (m + m))) := by
    calc
      _ ≤ ∑ u ∈ A, ∑' v, weight p (v - u) *
          ((if v ∈ A then 1 else 0) + (d * susceptibility L t) * Q v) := by
        refine Finset.sum_le_sum fun u _ => tsum_le_tsum fun v => ?_
        gcongr
        exact futureJoinProb_le_convolution hst ht A v (hspr v)
      _ = P + (d * susceptibility L t) *
          (∑ u ∈ A, ∑' v, weight p (v - u) * Q v) := by
        simp only [mul_add, tsum_add, Finset.sum_add_distrib, tsum_weight_indicator, P,
          mul_left_comm (weight p _) (d * susceptibility L t), ENNReal.tsum_mul_left,
          Finset.mul_sum]
      _ ≤ _ := by
        gcongr
        exact convolution_moment hL ht hp hrange A
  rw [← hP]
  change susceptibility L s / (susceptibility L t * n) * _ ≤ _
  calc
    _ ≤ susceptibility L s / (susceptibility L t * n) *
        (P + (d * susceptibility L t) * (k * (P + n * (m + m)))) := by
      gcongr
      exact hbound
    _ = (susceptibility L s / susceptibility L t) * (n⁻¹ * P) +
        (susceptibility L s * d) * (k * (n⁻¹ * P + (m + m))) := by
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hχt0) (Or.inl hχtT)]
      simp only [div_eq_mul_inv, mul_add]
      have hχt : (susceptibility L t)⁻¹ * susceptibility L t = 1 :=
        ENNReal.inv_mul_cancel hχt0 hχtT
      calc
        _ = susceptibility L s * (susceptibility L t)⁻¹ * (n⁻¹ * P) +
            (susceptibility L s * d) * (k *
              (((susceptibility L t)⁻¹ * susceptibility L t) *
                  (n⁻¹ * P) +
                ((susceptibility L t)⁻¹ * susceptibility L t) * (n⁻¹ * n) * m +
                ((susceptibility L t)⁻¹ * susceptibility L t) * (n⁻¹ * n) * m)) := by
          simp only [mul_add, add_assoc]
          ac_rfl
        _ = _ := by rw [hχt, hn]; simp [mul_add, add_assoc]
    _ ≤ ENNReal.ofReal B * (m + n⁻¹ * P) +
        ENNReal.ofReal B * (k * ((m + n⁻¹ * P) + (m + n⁻¹ * P))) := by
      have h₁ : n⁻¹ * P ≤ m + n⁻¹ * P := le_add_self
      have h₂ : n⁻¹ * P + (m + m) ≤ (m + n⁻¹ * P) + (m + n⁻¹ * P) := calc
        _ ≤ n⁻¹ * P + (m + m) + n⁻¹ * P := le_self_add
        _ = _ := by ac_rfl
      apply add_le_add
      · gcongr ?_ * ?_
      · gcongr ?_ * (k * ?_)
    _ = _ := by
      change _ = ENNReal.ofReal B * (1 + 2 * k) * (m + n⁻¹ * P)
      rw [two_mul]
      simp only [mul_add, add_mul]
      ac_rfl

set_option linter.unusedVariables false in
theorem spatial_seed_bound_of_inputs
    (h_range_le_corrLength_history :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
            (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L βs) ∧
              corrLength L βs ≤ corrLength L βt)
    (h_spatial_reroot :
      ∀ (L : ℕ) (βs βt : ℝ≥0) (hst : βs < βt)
        (hβ : (βt : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          seedSpatialMoment L βs βt 0 A =
            susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞)) *
              ∫⁻ q, ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)
                ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs)))) ∧
        volumeBiased L βs (finLift fun A =>
            ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
              ∑ u ∈ A, ∑ u' ∈ A, ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p)) =
          ENNReal.ofReal (twoPointMoment L βs p) ∧
        volumeBiased L βs (finLift (seedSpatialMoment L βs βt p)) =
          ENNReal.ofReal (twoPointMoment L βt p))
    (h_future_volume_sprinkling :
      ∀ (κ : ℝ) (hκ : κ < 1),
        ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0,
          βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
          (∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
            let Site := Fin 6 → ℤ
            let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
            let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
            (∀ A : Finset Site, A.Nonempty → ∀ v : Site,
              let term := fun w : Site =>
                (∑ a ∈ A, interaction L (w - a)) * (twoPoint L βt (v - w)).toReal
              Summable term ∧
              futureJoinProb L βs βt A v ≤
                (if v ∈ A then 1 else 0) + ENNReal.ofReal (((βt : ℝ) - βs) * ∑' w, term w)) ∧
            (∀ A : Finset Site, A.Nonempty →
              seedSpatialMoment L βs βt 0 A < ⊤ ∧
              D βs βt A ≤ chiReal L βs / chiReal L βt +
                chiReal L βs * ((βt : ℝ) - βs)) ∧
            chiReal L βs / chiReal L βt + chiReal L βs * ((βt : ℝ) - βs) ≤ C / flowG L βs ∧
            Dinf ≤ ENNReal.ofReal (C / flowG L βs))
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
            flowTime L β₀ = entryS0 L →
            ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
              (let Δ := flowTime L βt - entryS0 L
              let lambda₀ := flowLambda L β₀
              let lambdaT := flowLambda L βt
              lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧
                lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
              (let θ₀ := (3 + δ) / (21 / 2 - δ)
              θ₀ < 0.287 ∧
              flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
              c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
          (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
            |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
            (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
              flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
              flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
            (∀ βs : ℝ≥0, βs ≤ βt →
              flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
              let d := flowLambda L βt
              let ε := Cw * d * Real.log (1 / d)
              let h := flowTime L βt - flowTime L βs
              flowLambda L βs ≤ 2 * d ∧
              |flowG L βs / flowG L βt - 1| ≤ ε ∧
              |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
              |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
            (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
              flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
            1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
            c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
            (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
            (let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
            let E := rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                  (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
            lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
            p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
            (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
            let nχ := flowG L β * chiReal L β / aβ
            nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (p : ℕ) (hp : 2 ≤ p)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βs βt : ℝ≥0, βs < βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
      ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
        seedSpatialMoment L βs βt p A ≤
          ENNReal.ofReal (C / flowG L βs) * (ENNReal.ofReal (twoPointMoment L βt p) +
            (((A.card : ℝ≥0∞) ^ 2)⁻¹ * ∑ u ∈ A, ∑ u' ∈ A,
            ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p))) := by
  clear h_spatial_reroot
  obtain ⟨Lr, hR⟩ := h_range_le_corrLength_history δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c, hc, Ct, hCt, _, _, _, _, Lw, hW⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨B, hB, hspr⟩ := h_future_volume_sprinkling (1 / 2) (by norm_num)
  obtain ⟨Ls, hLs⟩ := Filter.eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (200 * Ct + 1))
  refine ⟨B * (1 + 2 * 3 ^ p), 1 + Lr + Lw + Ls, ?_⟩
  intro L hL T hist s t hst ht hstime httime A hA
  have hL1 : 1 ≤ L := by omega
  have hlarge : 100 * Ct < entryS0 L / 2 := by
    have hlog := hLs L (by omega)
    rw [entryS0_eq]
    nlinarith only [hlog, sq_nonneg (Real.log (rangeCount L))]
  have hs := (ENNReal.coe_le_coe.mpr hst.le).trans_lt ht
  have hw := (hW L (by omega) T hist).2.2
  have in_history (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) :
      (b : ℝ≥0∞) < criticalIntensity L ∧
        entryS0 L / 2 ≤ flowTime L b ∧ flowTime L b ≤ T := by
    have hb := (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
    exact ⟨hb, hstime.trans (Auxiliary269.time_mono hsb (susceptibility_lt_top hb).ne),
      (Auxiliary269.time_mono hbt (susceptibility_lt_top ht).ne).trans httime⟩
  have lambda_pos (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (hbs : entryS0 L / 2 ≤ flowTime L b) (hbT : flowTime L b ≤ T) :
      0 < flowLambda L b := by
    have hbpos := (show (0 : ℝ) < 1 / 2 by norm_num).trans_le (hw b hb hbs hbT).1
    exact flowLambda_pos hL1 hbpos (by simpa using hb)
  have hrate (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) : |gRate L b| ≤ 1 / 2 := by
    obtain ⟨hb, hbs, hbT⟩ := in_history b hsb hbt
    have hpos := lambda_pos b hb hbs hbT
    have htime := (le_div_iff₀ hpos).mp (hw b hb hbs hbT).2.2.1
    have hsmall : flowLambda L b < 1 / 100 := by
      by_contra! hn
      have h₁ := mul_lt_mul_of_pos_right (hlarge.trans_le hbs) hpos
      have h₂ := mul_le_mul_of_nonneg_left hn (show 0 ≤ 100 * Ct by positivity)
      linarith
    have hg := (hist.1.2.2.2 (b : ℝ) b.coe_nonneg (by simpa using hb) hbs hbT).1
    obtain ⟨hlo, hhi⟩ := abs_le.mp hg
    have hδ := hist.1.2.1
    have h₁ := (le_div_iff₀ hpos).mp
      (by linarith only [hlo, hδ] : -4 ≤ gRate L b / flowLambda L b)
    have h₂ := (div_le_iff₀ hpos).mp
      (by linarith only [hhi, hδ] : gRate L b / flowLambda L b ≤ 4)
    exact abs_le.mpr ⟨by linarith only [h₁, hsmall], by linarith only [h₂, hsmall]⟩
  have hsT := (in_history s le_rfl hst.le).2.2
  have hG : 0 < flowG L s :=
    (mul_pos hc (Real.rpow_pos_of_pos (lambda_pos s hs hstime hsT) _)).trans_le
      (hw s hs hstime hsT).2.2.2.1
  have hr := hR L (by omega) T hist s t hst.le ht hstime httime
  have hrange (x : Site) (hx : 0 < interaction L x) : ‖latticeEuclid x‖ ≤ corrLength L t :=
    (hr.1 x hx).trans hr.2
  have spr := hspr L hL1 s t hst.le ht hrate
  have hseed := seed_le_of_sprinkling hL1 hst.le ht hp hrange spr.2.2.1 A hA (spr.1 A hA)
  have hc₃ : ENNReal.ofReal ((3 : ℝ) ^ p) = (3 : ℝ≥0∞) ^ p := by
    rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (3 : ℝ))]
    norm_num
  have hc_factor : ENNReal.ofReal (1 + 2 * (3 : ℝ) ^ p) = 1 + 2 * (3 : ℝ≥0∞) ^ p := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), hc₃]
    norm_num
  rw [mul_div_right_comm, ENNReal.ofReal_mul (div_nonneg hB.le hG.le), hc_factor]
  exact hseed

end Z6
