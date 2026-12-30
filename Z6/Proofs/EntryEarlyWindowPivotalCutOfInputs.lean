module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.RootedLaw
import Z6.Foundations.CovarianceSign
import Z6.Foundations.Rerooting
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.AttachmentRateVolumeShellTail
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import PercLib.Models.NormalizedSmallIntensity

/-!
# Early pivotal exponential moment and logarithmic cutoff on the lookback window

At a lookback time the bound on B comes from entry:coarse (G and V close to one), the lower bound
on the intensity from the tree bound chi at most one over one minus beta.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2544

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

private noncomputable def weight (N n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ (n - N)

private theorem weight_pos (N n : ℕ) : 0 < weight N n := by
  unfold weight
  positivity

private theorem weight_sum (N : ℕ) :
    (∑' n : ℕ, ENNReal.ofReal (weight N n)) = ENNReal.ofReal ((N : ℝ) + 2) := by
  rw [← Summable.sum_add_tsum_nat_add' (k := N) (f := fun n => ENNReal.ofReal (weight N n)) CompleteLattice.summable]
  have h : ∀ n ∈ Finset.range N, ENNReal.ofReal (weight N n) = 1 := by
    intro n hn
    simp [weight, Nat.sub_eq_zero_of_le (Finset.mem_range.mp hn).le]
  rw [Finset.sum_congr rfl h]
  simp [weight, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos,
    ENNReal.ofReal_add]
  simpa only [ENNReal.inv_pow] using ENNReal.tsum_geometric_two

private theorem volume_scale {z : ℝ} (hz : 1 ≤ z) :
    ∃ N : ℕ, z ≤ (4 : ℝ) ^ N ∧ (N : ℝ) ≤ Real.log z + 1 := by
  refine ⟨⌈Real.log z⌉₊, ?_, (Nat.ceil_lt_add_one (Real.log_nonneg hz)).le⟩
  calc
    z = Real.exp (Real.log z) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp (⌈Real.log z⌉₊ * (1 : ℝ)) := by
      rw [mul_one]
      exact Real.exp_le_exp.mpr (Nat.le_ceil _)
    _ = Real.exp 1 ^ ⌈Real.log z⌉₊ := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

-- On the shell starting at 4^n, either the normalized volume pays for
-- the exponential or a second copy of the exponential absorbs the weight.
private theorem shell_bound {N n : ℕ} {z x y : ℝ}
    (hz : 0 < z) (hN : z ≤ (4 : ℝ) ^ N) (hx : (4 : ℝ) ^ n ≤ x) (hy : 0 ≤ y) :
    Real.exp (1 / 16 * (y / Real.sqrt x)) ≤ x / z +
      weight N n * Real.exp (y / (4 * Real.sqrt ((4 : ℝ) ^ (n + 1)))) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  let t := 1 / 16 * (y / Real.sqrt x)
  by_cases ht : Real.exp t ≤ x / z
  · exact ht.trans (le_add_of_nonneg_right (mul_nonneg (weight_pos N n).le (Real.exp_pos _).le))
  have hw : (2 : ℝ) ^ (n - N) ≤ Real.exp t := by
    by_cases hn : n ≤ N
    · rw [Nat.sub_eq_zero_of_le hn, pow_zero]
      exact Real.one_le_exp_iff.mpr (by unfold t; positivity)
    apply le_trans _ (le_of_not_ge ht)
    rw [le_div_iff₀ hz]
    calc
      _ ≤ (4 : ℝ) ^ (n - N) * 4 ^ N := by gcongr; norm_num
      _ = 4 ^ n := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ x := hx
  have hs : Real.sqrt ((4 : ℝ) ^ (n + 1)) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hx0.le, pow_succ]; linarith⟩
  have he : t + t ≤ y / (4 * Real.sqrt ((4 : ℝ) ^ (n + 1))) := by
    calc
      t + t = y / (4 * (2 * Real.sqrt x)) := by unfold t; ring
      _ ≤ _ := by gcongr
  apply le_add_of_nonneg_of_le (by positivity)
  calc
    Real.exp t ≤ weight N n * Real.exp (t + t) := by
      rw [Real.exp_add, ← mul_assoc, weight, inv_pow, inv_mul_eq_div]
      exact le_mul_of_one_le_left (Real.exp_pos _).le ((one_le_div (by positivity)).mpr hw)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (weight_pos N n).le

private theorem sum_shells (A : Set Site) (y : Site → ℝ) (hy : ∀ v, 0 ≤ y v)
    {z : ℝ} (hz : 0 < z) {N : ℕ} (hN : z ≤ (4 : ℝ) ^ N) (G : ℕ → ℝ≥0∞)
    (hG : ∀ n, (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) →
      ENNReal.ofReal (weight N n) *
        (∑' v : A, ENNReal.ofReal (Real.exp (y v / (4 * Real.sqrt ((4 : ℝ) ^ (n + 1)))))) ≤
        G n) :
    (∑' v : A, ENNReal.ofReal (Real.exp
      (1 / 16 * (y v / Real.sqrt (A.encard : ℝ≥0∞).toReal)))) ≤
      (A.encard : ℝ≥0∞) ^ 2 / ENNReal.ofReal z + ∑' n, G n := by
  by_cases hA : A.Nonempty
  · have h1 : 1 ≤ (A.encard : ℝ≥0∞) := by
      simpa using ENat.toENNReal_le.mpr (Set.one_le_encard_iff_nonempty.mpr hA)
    by_cases hf : (A.encard : ℝ≥0∞) = ⊤
    · simp [hf, ENNReal.top_div]
    have hx : 1 ≤ (A.encard : ℝ≥0∞).toReal := by simpa using ENNReal.toReal_mono hf h1
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hx (show (1 : ℝ) < 4 by norm_num)
    have hd := (ENNReal.le_ofReal_iff_toReal_le hf (by positivity)).mpr hn'.le
    refine le_trans ?_ (add_le_add_right ((hG n hd).trans (le_tsum G n)) _)
    rw [pow_two, mul_div_assoc, ← ENNReal.tsum_set_const A, ← ENNReal.tsum_mul_left,
      ← tsum_add]
    refine tsum_le_tsum fun v => ?_
    have h := ENNReal.ofReal_le_ofReal (shell_bound hz hN hn (hy v))
    rwa [ENNReal.ofReal_add (by positivity) (mul_nonneg (weight_pos _ _).le (Real.exp_pos _).le),
      ENNReal.ofReal_div_of_pos hz, ENNReal.ofReal_toReal hf,
      ENNReal.ofReal_mul (weight_pos _ _).le] at h
  · simp [Set.not_nonempty_iff_eq_empty.mp hA]

private theorem meas_sum {K : Config → Set Site} (hK : Measurable K)
    {f : Site → Config → ℝ≥0∞} (hf : ∀ v, Measurable (f v)) :
    Measurable (fun ω => ∑' v : K ω, f v ω) := by
  have h (v : Site) : MeasurableSet {ω | v ∈ K ω} := hK (measurableSet_mem v)
  have he : (fun ω => ∑' v : K ω, f v ω) =
      (fun ω => ∑' v, {ω | v ∈ K ω}.indicator (f v) ω) := by
    funext ω
    exact tsum_subtype (K ω) (fun v => f v ω)
  rw [he]
  exact Measurable.tsum fun v => (hf v).indicator (h v)

private theorem global_mass {K : Config → Set Site} (hK : Measurable K)
    {y : Site → Config → ℝ} (hy : ∀ v ω, 0 ≤ y v ω) (hm : ∀ v, Measurable (y v))
    {μ : Measure Config} {χ : ℝ≥0∞} {z : ℝ} (hz : 1 ≤ z)
    (hZ : (∫⁻ ω, ((K ω).encard : ℝ≥0∞) ^ 2 / ENNReal.ofReal z ∂μ) ≤ χ)
    (htr : ∀ R : ℝ, 2 ≤ R →
      (∫⁻ ω in {ω | ((K ω).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ∑' v : K ω, ENNReal.ofReal (Real.exp (y v ω / (4 * Real.sqrt R))) ∂μ) ≤
          ENNReal.ofReal (2 * Real.exp 1) * χ) :
    (∫⁻ ω, ∑' v : K ω, ENNReal.ofReal (Real.exp
      (1 / 16 * (y v ω / Real.sqrt ((K ω).encard : ℝ≥0∞).toReal))) ∂μ) ≤
        ENNReal.ofReal (20 * (1 + Real.log z)) * χ := by
  obtain ⟨N, hN, hlog⟩ := volume_scale hz
  let R (n : ℕ) := (4 : ℝ) ^ (n + 1)
  let E (n : ℕ) := {ω | ((K ω).encard : ℝ≥0∞) ≤ ENNReal.ofReal (R n)}
  let F (n : ℕ) (ω : Config) := ∑' v : K ω,
    ENNReal.ofReal (Real.exp (y v ω / (4 * Real.sqrt (R n))))
  let G (n : ℕ) (ω : Config) := ENNReal.ofReal (weight N n) * (E n).indicator (F n) ω
  have hE (n) : MeasurableSet (E n) :=
    measurableSet_le (Bridge.measurable_coe_encard.comp hK) measurable_const
  have hF (n) : Measurable (F n) :=
    meas_sum hK (f := fun v ω => ENNReal.ofReal (Real.exp (y v ω / (4 * Real.sqrt (R n)))))
      (fun v => ((hm v).div_const _).exp.ennreal_ofReal)
  have hG (n) : Measurable (G n) := measurable_const.mul ((hF n).indicator (hE n))
  have hI (n) : (∫⁻ ω, G n ω ∂μ) ≤
      ENNReal.ofReal (weight N n) * (ENNReal.ofReal (2 * Real.exp 1) * χ) := by
    have hr : 2 ≤ R n := by
      unfold R
      rw [pow_succ]
      linarith [one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := n)]
    unfold G
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator (hE n)]
    exact mul_le_mul_right (htr _ hr) _
  calc
    _ ≤ ∫⁻ ω, ((K ω).encard : ℝ≥0∞) ^ 2 / ENNReal.ofReal z + ∑' n, G n ω ∂μ := by
      refine lintegral_mono fun ω => sum_shells (K ω) (fun v => y v ω) (fun v => hy v ω)
        (zero_lt_one.trans_le hz) hN (fun n => G n ω) ?_
      intro n hn
      unfold G
      rw [Set.indicator_of_mem (show ω ∈ E n from hn)]
    _ ≤ χ + ∑' n, ENNReal.ofReal (weight N n) * (ENNReal.ofReal (2 * Real.exp 1) * χ) := by
      rw [lintegral_add_right _ (Measurable.tsum hG),
        lintegral_tsum (fun n => (hG n).aemeasurable)]
      exact add_le_add hZ (tsum_le_tsum hI)
    _ = ENNReal.ofReal (1 + ((N : ℝ) + 2) * (2 * Real.exp 1)) * χ := by
      rw [ENNReal.tsum_mul_right, weight_sum, ENNReal.ofReal_add (p := 1) (by norm_num) (by positivity),
        ENNReal.ofReal_one, ENNReal.ofReal_mul (p := (N : ℝ) + 2) (by positivity), add_mul, one_mul, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      nlinarith [Real.log_nonneg hz, Real.exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) N]

-- Reserve part of the exponential for the cut and use the remaining
-- part to absorb the factor t before taking the product with sqrt Z.
private theorem cut_scalar {d P t Z : ℝ} (hd : 0 < d) (hZ : 0 ≤ Z)
    (ht : 64 * (P + 1) * Real.log (1 / d) < t) :
    Real.sqrt Z * t ≤ 64 * d ^ (P + 1) * (Z + Real.exp (1 / 16 * t)) := by
  have h1 : t ≤ 64 * d ^ (P + 1) * Real.exp (t / 32) := by
    rw [Real.rpow_def_of_pos hd, mul_assoc, ← Real.exp_add]
    rw [one_div, Real.log_inv] at ht
    have h2 : t / 64 ≤ Real.log d * (P + 1) + t / 32 := by linarith
    linarith [Real.add_one_le_exp (t / 64), Real.exp_le_exp.mpr h2]
  have h2 : Real.sqrt Z * Real.exp (t / 32) ≤ Z + Real.exp (1 / 16 * t) := by
    have he : Real.exp (1 / 16 * t) = Real.exp (t / 32) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [he]
    nlinarith [Real.sq_sqrt hZ, sq_nonneg (Real.sqrt Z - Real.exp (t / 32))]
  calc
    _ ≤ Real.sqrt Z * (64 * d ^ (P + 1) * Real.exp (t / 32)) := by gcongr
    _ = 64 * d ^ (P + 1) * (Real.sqrt Z * Real.exp (t / 32)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

private theorem cut_pointwise (A : Set Site) (t : Site → ℝ)
    {d P z : ℝ} (hd : 0 < d) (hz : 0 < z) (f : Site → ℝ≥0∞)
    (hf : ∀ v, f v ≠ 0 → v ∈ A ∧ 64 * (P + 1) * Real.log (1 / d) < t v ∧
      f v = ENNReal.ofReal (Real.sqrt ((A.encard : ℝ≥0∞).toReal / z) * t v)) :
    (∑' v, f v) ≤ ENNReal.ofReal (64 * d ^ (P + 1)) *
      ((A.encard : ℝ≥0∞) ^ 2 / ENNReal.ofReal z +
        ∑' v : A, ENNReal.ofReal (Real.exp (1 / 16 * t v))) := by
  rw [pow_two, mul_div_assoc, ← ENNReal.tsum_set_const A, ← tsum_add,
    ← ENNReal.tsum_mul_left]
  let g (v : Site) := ENNReal.ofReal (64 * d ^ (P + 1)) *
    ((A.encard : ℝ≥0∞) / ENNReal.ofReal z + ENNReal.ofReal (Real.exp (1 / 16 * t v)))
  rw [tsum_subtype A g]
  refine tsum_le_tsum fun v => ?_
  by_cases hv : f v = 0
  · exact hv.le.trans bot_le
  obtain ⟨hvA, ht, he⟩ := hf v hv
  rw [he, Set.indicator_of_mem hvA]
  have hb := ENNReal.ofReal_le_ofReal
    (cut_scalar hd (show 0 ≤ (A.encard : ℝ≥0∞).toReal / z by positivity) ht)
  rw [ENNReal.ofReal_mul (p := 64 * d ^ (P + 1)) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos hz] at hb
  exact hb.trans (mul_le_mul_right
    (add_le_add_left (ENNReal.div_le_div_right ENNReal.ofReal_toReal_le _) _) _)

private theorem cut_mass {K : Config → Set Site} (hK : Measurable K)
    {t : Site → Config → ℝ} (ht : ∀ v, Measurable (t v))
    {μ : Measure Config} {χ : ℝ≥0∞} {z d P D : ℝ} (hz : 0 < z) (hd : 0 < d)
    (hD : 0 ≤ D)
    (hZ : (∫⁻ ω, ((K ω).encard : ℝ≥0∞) ^ 2 / ENNReal.ofReal z ∂μ) ≤ χ)
    (hglobal : (∫⁻ ω, ∑' v : K ω, ENNReal.ofReal (Real.exp (1 / 16 * t v ω)) ∂μ) ≤
      ENNReal.ofReal D * χ) :
    (∑' v, ∫⁻ ω in {ω | v ∈ K ω ∧ 64 * (P + 1) * Real.log (1 / d) < t v ω},
      ENNReal.ofReal (Real.sqrt (((K ω).encard : ℝ≥0∞).toReal / z) * t v ω) ∂μ) ≤
        ENNReal.ofReal (64 * d ^ (P + 1) * (1 + D)) * χ := by
  let E (v : Site) := {ω | v ∈ K ω ∧ 64 * (P + 1) * Real.log (1 / d) < t v ω}
  let F (v : Site) (ω : Config) :=
    ENNReal.ofReal (Real.sqrt (((K ω).encard : ℝ≥0∞).toReal / z) * t v ω)
  have hE (v) : MeasurableSet (E v) :=
    (show MeasurableSet {ω | v ∈ K ω} from hK (measurableSet_mem v)).inter
      (measurableSet_lt measurable_const (ht v))
  have hm : Measurable fun ω => ((K ω).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp hK
  have hF (v) : Measurable (F v) :=
    (((hm.ennreal_toReal.div_const z).sqrt).mul (ht v)).ennreal_ofReal
  change (∑' v, ∫⁻ ω in E v, F v ω ∂μ) ≤ _
  simp_rw [← lintegral_indicator (hE _)]
  rw [← lintegral_tsum (fun v => ((hF v).indicator (hE v)).aemeasurable)]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (64 * d ^ (P + 1)) *
        (((K ω).encard : ℝ≥0∞) ^ 2 / ENNReal.ofReal z +
          ∑' v : K ω, ENNReal.ofReal (Real.exp (1 / 16 * t v ω))) ∂μ := by
      refine lintegral_mono fun ω => cut_pointwise (K ω) (fun v => t v ω) hd hz
        (fun v => (E v).indicator (F v) ω) ?_
      intro v hv
      have h : ω ∈ E v := by
        by_contra h
        exact hv (Set.indicator_of_notMem h _)
      exact ⟨h.1, h.2, Set.indicator_of_mem h _⟩
    _ ≤ ENNReal.ofReal (64 * d ^ (P + 1)) * (χ + ENNReal.ofReal D * χ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left ((hm.pow_const (2 : ℕ)).div_const _)]
      exact mul_le_mul_right (add_le_add hZ hglobal) _
    _ = _ := by
      rw [ENNReal.ofReal_mul (p := 64 * d ^ (P + 1)) (by positivity),
        ENNReal.ofReal_add zero_le_one hD, ENNReal.ofReal_one, mul_assoc, add_mul, one_mul]

private theorem normalize_cut {b X M d D Ct B P : ℝ} (hb : 1 / 2 ≤ b) (hX : 0 < X)
    (hB : B ≤ M) (hd : 0 < d) (hu : d ≤ 2 * Ct) (hD : 0 ≤ D) (hD' : D ≤ 80 * Ct / d)
    (f : Site → ℝ≥0∞)
    (hf : (∑' v, f v) ≤ ENNReal.ofReal (64 * d ^ (P + 1) * (1 + D)) * ENNReal.ofReal X) :
    (∑' v, ENNReal.ofReal (B / (b * X)) * f v) ≤
      ENNReal.ofReal (128 * (|M| + 1) * (82 * Ct) * d ^ P) := by
  have hb0 : 0 < b := by linarith
  have hB' : B / (b * X) ≤ 2 * (|M| + 1) / X := by
    rw [div_le_div_iff₀ (by positivity) hX]
    have h : B ≤ 2 * (|M| + 1) * b := by
      nlinarith [le_abs_self M, abs_nonneg M]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hX.le
  have hu' : d * (1 + D) ≤ 82 * Ct := by
    linarith [(le_div_iff₀ hd).mp hD']
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hB') hf).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_add_one hd.ne']
  calc
    _ = 128 * (|M| + 1) * (d * (1 + D)) * d ^ P := by field_simp; ring
    _ ≤ _ := by gcongr

-- Squaring the bound from exp(log D / 2) gives the required scale in j = 1 / D.
private theorem time_scale {L : ℕ} (hL : 1 ≤ L) :
    entryJ L ≤ 1 ∧ entryS0 L ≤ 4 / entryJ L := by
  have ht : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL
  rw [entryS0_eq, entryJ, div_inv_eq_mul]
  refine ⟨inv_le_one_of_one_le₀ ht, ?_⟩
  have h := Real.add_one_le_exp (Real.log (rangeCount L) / 2)
  have he : Real.exp (Real.log (rangeCount L) / 2) ^ 2 = rangeCount L := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log (by linarith)]
  nlinarith [Real.log_nonneg ht]

private theorem early_cut {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {M P : ℝ} (hB : flowB L β ≤ M) (hb : 1 / 2 ≤ (β : ℝ)) (hti : flowTime L β ≤ entryS0 L)
    (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ)
    (htr : ∀ R : ℝ, 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v /
              (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) :
    let j := entryJ L
    let H := Real.log (1 / j)
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let pv (v : Fin 6 → ℤ) (ω : Bond → Bool) :=
      (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
        Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
    (susceptibility L β)⁻¹ *
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp (1 / 16 * pv v ω))
          ∂percolationMeasure L β) ≤ ENNReal.ofReal (20 * (1 + Real.log (zetaReal L β))) ∧
    20 * (1 + Real.log (zetaReal L β)) ≤ 320 / j ∧
    (∑' v : Fin 6 → ℤ, ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
      ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ 64 * (P + 1) * H < pv v ω},
        ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
          zetaReal L β) * pv v ω) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (128 * (|M| + 1) * (82 * 4) * j ^ P) := by
  intro j H a pv
  have hj := entryJ_pos hL
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hβ)
  have hx : ENNReal.ofReal (chiReal L β) = susceptibility L β := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hz : 1 ≤ zetaReal L β := one_le_zetaReal (by simpa using hβ)
  have hz0 := zero_lt_one.trans_le hz
  have hK := Auxiliary47.measurable_clusterOff' U u
  have hvol (k : ℕ) (hk : k ≠ 0) : offMoment L β U k u ≤ volumeMoment L β k :=
    Auxiliary271.offMoment_le_vol β U k hk u
  have hZ : (∫⁻ ω, ((clusterOff U ω u).encard : ℝ≥0∞) ^ 2 / ENNReal.ofReal (zetaReal L β)
      ∂percolationMeasure L β) ≤ susceptibility L β := by
    have he := ENNReal.ofReal_pos.mpr hz0
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr he.ne')]
    refine (mul_le_mul_left (hvol 2 (by decide)) _).trans ?_
    have hm := (volumeMoment_lt_top hβ 2).ne
    rw [← ENNReal.ofReal_toReal hm, volumeMoment_two, volumeSecondMoment_toReal_eq hβ,
      ENNReal.ofReal_mul hχ.le, hx, mul_assoc, ENNReal.mul_inv_cancel he.ne' ENNReal.ofReal_ne_top, mul_one]
  have ha : 0 < a := div_pos hj (sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (mul_pos (by linarith) hj)))
  have hm (v : Site) : Measurable (fun ω => (β : ℝ) * a * pivotalDist (closeAt U ω) u v) :=
    measurable_const.mul ((measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp
      ((Auxiliary107.pivotalDist_measurable u v).comp (measurable_closeAt U)))
  have hg := global_mass hK (fun v ω => show 0 ≤ (β : ℝ) * a *
      pivotalDist (closeAt U ω) u v by positivity) hm hz hZ (fun R hR =>
    (htr R hR).trans (mul_le_mul_right (by simpa only [volumeMoment_one] using hvol 1 one_ne_zero) _))
  have hD : 20 * (1 + Real.log (zetaReal L β)) ≤ 320 / entryJ L := by
    have hl := Real.log_le_log hz0 (Auxiliary293.zetaReal_le_sq hβ)
    rw [Real.log_pow, ← flowTime] at hl
    norm_num at hl
    have ht := hti.trans (time_scale hL).2
    have ht' : 1 ≤ 4 / entryJ L := (le_div_iff₀ hj).mpr (by linarith [(time_scale hL).1])
    simp only [div_eq_mul_inv] at ht ht' ⊢
    linarith
  refine ⟨(mul_le_mul_right hg _).trans ?_, hD, ?_⟩
  · rw [mul_left_comm, ENNReal.inv_mul_cancel
      (ne_of_gt (zero_lt_one.trans_le (one_le_susceptibility L β))) (susceptibility_lt_top hβ).ne, mul_one]
  have hme (v) : Measurable (pv v) :=
    (hm v).div (Bridge.measurable_coe_encard.comp hK).ennreal_toReal.sqrt
  have hD0 : 0 ≤ 20 * (1 + Real.log (zetaReal L β)) := by linarith [Real.log_nonneg hz]
  have hc := cut_mass (P := P) hK hme hz0 hj hD0 hZ hg
  rw [← hx] at hc
  exact normalize_cut (Ct := 4) hb hχ hB hj (by linarith [(time_scale hL).1]) hD0
    (by norm_num; exact hD) _ hc

end Auxiliary2544

namespace Auxiliary2544

/-- Below intensity one half, the susceptibility is at most two (chi at most one over
one minus beta, PercLib `toReal_chi_bounds`). -/
private theorem chiReal_le_two {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ) < 1 / 2) :
    chiReal L β ≤ 2 := by
  open PercLib.Percolation.Bond in
  have hrow : ∀ v : Fin 6 → ℤ,
      rowSum (fun e => (Bridge.boxKernel L e : ℝ≥0∞)) v = 1 := by
    intro v
    classical
    rw [rowSum_def]
    have hs : Summable (fun w : Fin 6 → ℤ => interaction L (w - v)) :=
      (Equiv.subRight v).summable_iff.mpr (Bridge.summable_interaction L)
    calc
      (∑' w : Fin 6 → ℤ, if w = v then 0 else (Bridge.boxKernel L s(v, w) : ℝ≥0∞))
          = ∑' w : Fin 6 → ℤ, ENNReal.ofReal (interaction L (w - v)) :=
            tsum_congr fun w => by
              split_ifs with h
              · subst w
                simp [interaction]
              · simp [← ENNReal.ofReal_coe_nnreal, Bridge.coe_boxKernel_mk]
      _ = ENNReal.ofReal (∑' w : Fin 6 → ℤ, interaction L (w - v)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun w => Bridge.interaction_nonneg L _) hs).symm
      _ = 1 := by
        have ht : (∑' w : Fin 6 → ℤ, interaction L (w - v)) =
            ∑' w : Fin 6 → ℤ, interaction L w := (Equiv.subRight v).tsum_eq _
        rw [ht, Bridge.interaction_eq_boxStep,
          PercLib.Analysis.tsum_boxStep (by decide) hL]
        simp
  obtain ⟨_, _, h2⟩ := PercLib.Models.NormalizedSmallIntensity.toReal_chi_bounds
    (Bridge.boxKernel L) hrow β.coe_nonneg (by linarith) 0
  rw [← Bridge.susceptibility_eq_chi] at h2
  change chiReal L β ≤ _ at h2
  refine h2.trans ?_
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- An intensity whose flow time is at least one is at least one half. -/
private theorem half_le_of_time {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ht : 1 ≤ flowTime L β) : 1 / 2 ≤ (β : ℝ) := by
  by_contra h
  rw [not_le] at h
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have h1 : flowTime L β ≤ Real.log 2 := by
    unfold flowTime
    exact Real.log_le_log hχ (chiReal_le_two hL h)
  linarith [Real.log_two_lt_d9]

end Auxiliary2544

set_option linter.unusedVariables false in
/-- The pivotal cut in the early entry window, with earlier results as hypotheses. The coarse-inputs premise is not needed
by this proof. -/
theorem entry_early_window_pivotal_cut_of_inputs
    (h_entry_coarse_inputs_for_early_analytic_estimates :
    ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
    ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A →
    ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
      EntrySigmaFourthMoment Cσ L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let H := Real.log (1 / entryJ L)
        ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
          |flowTime L β - flowTime L γ| ≤ Klook * H →
          let r := chiReal L γ / chiReal L β
          0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
          c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
          |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
          |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let ζ := zetaReal L β
      let lam := flowLambda L β
      Cb * entryR L ≤ flowTime L β - Klook * H ∧
      c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
      |gRate L β| + |vRate L β| + |uRate L β| +
        |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
      lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ order →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
        volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
          ENNReal.ofReal (Cmom k)) ∧
      j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
      (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
      ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
        let r := chiReal L γ / χ
        let scale := (1 - r) / (G * r * χ)
        0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
        |((β : ℝ) - γ) - scale| ≤ C * j * H * scale
    )
    (h_entry_coarse_early_regime_v2 :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)) ∧
    (∃ Kvol Kmom : ℕ → ℝ, ∃ L₁ : ℕ, L₀ ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        (∀ k : ℕ, 1 ≤ k → volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Kvol k) ∧
        (∀ q : ℕ, Summable (fun z => ‖latticeEuclid z‖ ^ (2 * q) * normalizedTwoPoint L β z) ∧
          twoPointMoment L β (2 * q) ≤ Kmom q * corrLength L β ^ (2 * q)))
    )
    (h_uniform_pivotal_tail_bounds :
    (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ∑' v : clusterOff U ω u,
            ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v /
              (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) ∧
    (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let z := volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
            ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
          (1 + z) ^ (1 / 2 : ℝ)) ∧
    (∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let E : (Bond → Bool) → (Fin 6 → ℤ) → Prop := fun ω v =>
        let σ := closeAt U ω
        ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
          ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
            p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
            m ≤ ({e ∈ pivotalBonds σ u v |
              p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
            ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
              ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                ℝ≥0∞) ≤ ENNReal.ofReal R
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
        ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) *
          (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2)
    )
    (P Klook : ℝ) (hP : 0 < P) (hKlook : 0 ≤ Klook) :
    ∃ c C₁ C₂ cut Ccut : ℝ,
    0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < cut ∧ 0 < Ccut ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let j := entryJ L
      let H := Real.log (1 / j)
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let pv (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (ω : Bond → Bool) :=
        (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
          Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (susceptibility L β)⁻¹ *
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp (c * pv U u v ω))
            ∂percolationMeasure L β) ≤ ENNReal.ofReal (C₁ * (1 + Real.log (zetaReal L β))) ∧
        C₁ * (1 + Real.log (zetaReal L β)) ≤ C₂ / j ∧
        (∑' v : Fin 6 → ℤ, ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
          ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * H < pv U u v ω},
            ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
              zetaReal L β) * pv U u v ω) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Ccut * j ^ P) := by
  obtain ⟨Cb, _, _, hCb, _, _, L₀, hL₀, _, hclose, _⟩ := h_entry_coarse_early_regime_v2
  obtain ⟨Lε, _, hLε⟩ := hclose (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_atTop.mp tendsto_log_rangeCount (32 * (Klook + Cb + 2)))
  refine ⟨1 / 16, 20, 320, 64 * (P + 1), 128 * (|(4 : ℝ)| + 1) * (82 * 4),
    by norm_num, by norm_num, by norm_num, by positivity, by positivity,
    max (max Lε N) 1, le_max_right _ _, ?_⟩
  intro L hL β hβ hlo hhi j H a pv U u
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hLN : N ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hLL : Lε ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hh := hN L hLN
  have hH : Real.log (1 / entryJ L) = Real.log (rangeCount L) := by
    rw [entryJ, one_div, inv_inv]
  have h0 : 0 ≤ Real.log (rangeCount L) := by linarith
  rw [hH, entryS0_eq] at hlo
  have hlow : Cb * entryR L + 1 ≤ flowTime L β := by
    rw [entryR_eq]
    nlinarith
  have hCbR : 0 ≤ Cb * entryR L := mul_nonneg hCb.le (zero_le_one.trans (one_le_entryR hL1))
  obtain ⟨hG, hV⟩ : |flowG L β - 1| ≤ 1 / 2 ∧ |flowV L β - 1| ≤ 1 / 2 := by
    have h := hLε L hLL β hβ (by linarith) hhi
    constructor <;> linarith [abs_nonneg (flowG L β - 1), abs_nonneg (flowV L β - 1),
      abs_nonneg (flowS L β / entryQJ L - 1)]
  obtain ⟨hG1, -⟩ := abs_le.mp hG
  obtain ⟨-, hV2⟩ := abs_le.mp hV
  have hB : flowB L β ≤ 4 := by
    unfold flowB
    rw [div_le_iff₀ (by linarith)]
    have hs : Real.sqrt (flowV L β) ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hb : 1 / 2 ≤ (β : ℝ) := Auxiliary2544.half_le_of_time hL1 hβ (by linarith)
  have hb0 : 0 < (β : ℝ) := lt_of_lt_of_le (by norm_num) hb
  exact Auxiliary2544.early_cut (P := P) hL1 hβ hB hb hhi U u
    (h_uniform_pivotal_tail_bounds.1 L hL1 β (by exact_mod_cast hb0) U u)

end Z6
