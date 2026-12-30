module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.TreeGraph
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.CovarianceSign
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Foundations.Rerooting

/-!
# Global pivotal exponential moment and exceptional mass

We sum the truncated estimates with geometric weights above the volume scale. The cost of these
weights is absorbed pointwise by the normalized volume.
-/

public section

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary440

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

private theorem zeta_sq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    zetaReal L β ≤ chiReal L β ^ 2 := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have h : volumeSecondMoment L β ≤ susceptibility L β ^ 3 := by
    simpa [volumeMoment_two, Nat.doubleFactorial] using
      volumeMoment_le_tree L β (k := 2) (by decide)
  have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top (susceptibility_lt_top hβ).ne) h
  rw [volumeSecondMoment_toReal_eq hβ, ENNReal.toReal_pow, ← chiReal_coe] at h'
  apply le_of_mul_le_mul_left _ hχ
  convert h' using 1
  ring

private theorem scale_bounds {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hlo : entryS0 L / 2 ≤ flowTime L β)
    {Ct : ℝ} (ht : flowTime L β ≤ Ct / flowLambda L β) (hd : 0 < flowLambda L β) :
    flowLambda L β ≤ 2 * Ct ∧
    20 * (1 + Real.log (zetaReal L β)) ≤ 80 * Ct / flowLambda L β := by
  have h1 : 1 / 2 ≤ flowTime L β := by
    rw [entryS0] at hlo
    nlinarith [one_le_entryR hL]
  have hz : 1 ≤ zetaReal L β := one_le_zetaReal (by simpa using hβ)
  have hlog := Real.log_le_log (zero_lt_one.trans_le hz) (zeta_sq hβ)
  rw [Real.log_pow, ← flowTime] at hlog
  norm_num at hlog
  constructor
  · linarith [(le_div_iff₀ hd).mp (h1.trans ht)]
  · rw [mul_div_assoc]
    linarith

private theorem off_moments {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u : Site) :
    offMoment L β U 1 u ≤ susceptibility L β ∧
    (∫⁻ ω, ((clusterOff U ω u).encard : ℝ≥0∞) ^ 2 / ENNReal.ofReal (zetaReal L β)
      ∂percolationMeasure L β) ≤ susceptibility L β := by
  have hm (k : ℕ) (hk : k ≠ 0) : offMoment L β U k u ≤ volumeMoment L β k := by
    by_cases hu : u ∈ U
    · rw [offMoment_of_mem L β hu hk]
      exact bot_le
    exact Auxiliary49.offMoment_le_volumeMoment L β U k u hu
  refine ⟨(hm 1 one_ne_zero).trans_eq (volumeMoment_one _ _), ?_⟩
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hz' := (ENNReal.ofReal_pos.mpr hz).ne'
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have he : volumeMoment L β 2 = susceptibility L β * ENNReal.ofReal (zetaReal L β) := by
    rw [volumeMoment_two, ← ENNReal.ofReal_toReal (volumeSecondMoment_lt_top hβ).ne,
      volumeSecondMoment_toReal_eq hβ, ENNReal.ofReal_mul hχ.le, chiReal_coe,
      ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hz')]
  refine (mul_le_mul_left (hm 2 (by decide)) _).trans ?_
  rw [he, mul_assoc, ENNReal.mul_inv_cancel hz' ENNReal.ofReal_ne_top, mul_one]

private theorem off_meas (U : Finset Site) (u : Site) :
    Measurable (fun ω => clusterOff U ω u) := by
  by_cases hu : u ∈ U
  · simp only [clusterOff_of_mem hu]
    exact measurable_const
  simp only [clusterOff_of_notMem hu]
  exact measurable_clusterOff U u

private theorem meas_piv (U : Finset Site) (u v : Site) (b : ℝ) :
    Measurable (fun ω => b * (pivotalDist (closeAt U ω) u v : ℝ)) :=
  measurable_const.mul ((measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp
    ((Auxiliary107.pivotalDist_measurable u v).comp (measurable_closeAt U)))

end Auxiliary440

open Auxiliary440

set_option linter.unusedVariables false in
/-- The exceptional derivative is the positive Russo integral restricted to the indicated event. The
shell constant c is absolute. -/
theorem global_pivotal_exponential_and_cut_of_inputs
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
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
    (h_sigmaOff_eq_pivotal_weight :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)),
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
          (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
            Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
        let e := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
          ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
            zetaReal L β) * pv U u v ω) ∂percolationMeasure L β
        e < ⊤ ∧ sigmaOff L β U u v = flowB L β / ((β : ℝ) * chiReal L β) * e.toReal)
    (h_pivotal_truncated_exponential_bound :
      ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
        ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 2 ≤ R →
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * a * pivotalDist (closeAt U ω) u v /
                (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) :
    ∃ c > (0 : ℝ), ∃ C₁ > (0 : ℝ),
    ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C₂ > (0 : ℝ), ∀ P > (0 : ℝ), ∃ cut > (0 : ℝ), ∃ C₃ > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
    ∀ (U : Finset (Fin 6 → ℤ)) (u : (Fin 6 → ℤ)),
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
      (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
        Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
    (susceptibility L β)⁻¹ *
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp (c * pv U u v ω))
          ∂percolationMeasure L β) ≤ ENNReal.ofReal (C₁ * (1 + Real.log (zetaReal L β))) ∧
    C₁ * (1 + Real.log (zetaReal L β)) ≤ C₂ / flowLambda L β ∧
    (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
        ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * Real.log (1 / flowLambda L β) < pv U u v ω},
          ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
            zetaReal L β) * pv U u v ω) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (C₃ * flowLambda L β ^ P) := by
  -- The target already writes the exceptional mass as a positive integral.
  -- Identifying the full mass with sigmaOff is unnecessary for its restriction.
  clear h_sigmaOff_eq_pivotal_weight
  refine ⟨1 / 16, by norm_num, 20, by norm_num, ?_⟩
  intro δ M c₀ K K' hc₀ hc₀1
  obtain ⟨_, _, Ct, hCt, _, _, _, _, L₀, hwin⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₀1
  refine ⟨80 * Ct, by positivity, ?_⟩
  intro P hP
  refine ⟨64 * (P + 1), by positivity, 128 * (|M| + 1) * (82 * Ct), by positivity,
    max L₀ 1, ?_⟩
  intro L hL T hhist β hβ hlo hhi U u a pv
  obtain ⟨hL₀, hL1⟩ := max_le_iff.mp hL
  obtain ⟨hb, _, ht, _⟩ := (hwin L hL₀ T hhist).2.2 β hβ hlo hhi
  have hb0 : 0 < (β : ℝ) := by linarith
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hd := flowLambda_pos hL1 hb0 hβ'
  have hB : flowB L β ≤ M := (hhist.1.2.2.2 β β.coe_nonneg hβ' hlo hhi).2.2.2.2
  obtain ⟨hu, hD'⟩ := scale_bounds hL1 hβ hlo ht hd
  have hz := one_le_zetaReal hβ'
  have hD : 0 ≤ 20 * (1 + Real.log (zetaReal L β)) :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (Real.log_nonneg hz))
  have ha : 0 < a :=
    div_pos (entryJ_pos hL1) (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos hb0 (entryJ_pos hL1))))
  let y (v : Site) (ω : Config) := (β : ℝ) * a * pivotalDist (closeAt U ω) u v
  have hy (v ω) : 0 ≤ y v ω := by unfold y; positivity
  have hm (v) : Measurable (y v) := meas_piv U u v _
  have hK := off_meas U u
  obtain ⟨h₁, h₂⟩ := off_moments hβ U u
  have hg := global_mass hK hy hm hz h₂ (fun R hR =>
    (h_pivotal_truncated_exponential_bound L hL1 β (by exact_mod_cast hb0) U u R hR).trans
      (mul_le_mul_right h₁ _))
  refine ⟨?_, hD', ?_⟩
  · refine (mul_le_mul_right hg _).trans ?_
    rw [mul_left_comm, ENNReal.inv_mul_cancel
      (zero_lt_one.trans_le (one_le_susceptibility L β)).ne' (susceptibility_lt_top hβ).ne,
      mul_one]
  · have hmK : Measurable fun ω => ((clusterOff U ω u).encard : ℝ≥0∞) :=
      Bridge.measurable_coe_encard.comp hK
    have hpv (v) : Measurable (pv U u v) := (hm v).div hmK.ennreal_toReal.sqrt
    have hcut := cut_mass (P := P) hK hpv (zero_lt_one.trans_le hz) hd hD h₂ hg
    refine normalize_cut hb (chiReal_pos hβ') hB hd hu hD hD' _ ?_
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
    exact hcut

end Z6

end
