module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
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
public import Z6.Assembly.FiniteRankPathDeficitCrudeBoundsOnHistoryAux
import Z6.Proofs.PathAndAttachmentSpatialMomentBounds
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LabelledClockAttachmentDomainAndInternalSigns
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Foundations.TwoPoint
import Z6.Spatial.MarkProfileDerivativeBounds
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Assembly.MomentGenerator
import Z6.Proofs.HigherTripleContactPairMoment
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux

/-! Spatial and pivotal inputs for `loss:descent#crude-bounds#on-history`. -/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6.Auxiliary2696
open Z6.Auxiliary568
open Auxiliary581
noncomputable section
abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
private theorem tsum_cluster_meas (x : Site) (g : Site → Config → ℝ≥0∞)
    (hg : ∀ y, Measurable (g y)) :
    Measurable (fun ω => ∑' y : cluster ω x, g y ω) := by
  have he : (fun ω : Config => ∑' y : cluster ω x, g y ω) =
      fun ω => ∑' y : Site, if y ∈ cluster ω x then g y ω else 0 := by
    funext ω
    exact tsum_subtype (cluster ω x) (fun y => g y ω)
  rw [he]
  exact Measurable.tsum fun y => Measurable.ite
    (Bridge.measurable_cluster x (measurableSet_mem y)) (hg y) measurable_const

private theorem lintegral_cluster_const (L : ℕ) (β : ℝ≥0) (f : Site → ℝ≥0∞) :
    (∫⁻ ω, ∑' x : cluster ω 0, f x ∂percolationMeasure L β) =
      ∑' x, twoPoint L β x * f x := by
  simp_rw [tsum_subtype, Set.indicator_apply]
  rw [lintegral_tsum]
  · refine tsum_congr fun x => ?_
    have hm : MeasurableSet {ω : Config | x ∈ cluster ω 0} :=
      Bridge.measurable_cluster (0 : Site) (measurableSet_mem x)
    exact (lintegral_indicator_const hm (f x)).trans (mul_comm _ _)
  · intro x
    exact (Measurable.ite (Bridge.measurable_cluster 0 (measurableSet_mem x))
      measurable_const measurable_const).aemeasurable

private theorem lintegral_pivotal_weight (L : ℕ) (β : ℝ≥0) (m : ℕ) (w : Site → ℝ)
    {b D E : ℝ} (hb : 0 < b) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hw : ∀ x, 0 ≤ w x)
    (hp : (∫⁻ ω, ∑' x : cluster ω 0,
      ENNReal.ofReal (((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ (2 * m))
      ∂percolationMeasure L β) ≤ ENNReal.ofReal (D * b ^ (2 * m)))
    (hs : (∑' x, twoPoint L β x * ENNReal.ofReal (w x ^ 2)) ≤ ENNReal.ofReal E) :
    let f := fun ω : Config => ∑' x : cluster ω 0,
      ((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ m * w x
    0 < clockScale L β →
      Integrable f (percolationMeasure L β) ∧
      (∫ ω, f ω ∂percolationMeasure L β) ≤ (D + E) * b ^ m ∧
      (∫⁻ ω, ∑' x : cluster ω 0,
        ENNReal.ofReal (((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ m * w x)
        ∂percolationMeasure L β) ≤ ENNReal.ofReal ((D + E) * b ^ m) := by
  dsimp only
  intro hk
  let g := fun (x : Site) (ω : Config) => ((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ m
  have hg (x : Site) (ω : Config) : 0 ≤ g x ω := by dsimp [g]; positivity
  have hmeas (x : Site) : Measurable (g x) :=
    (((measurable_from_top (f := fun v : ℕ => (v : ℝ))).comp
      (Auxiliary107.pivotalDist_measurable 0 x)).div_const _).pow_const _
  let N := fun ω : Config => ∑' x : cluster ω 0, ENNReal.ofReal (g x ω * w x)
  have hN : Measurable N := tsum_cluster_meas 0 _ fun x =>
    ((hmeas x).mul_const (w x)).ennreal_ofReal
  have hb' : 0 < b ^ m := pow_pos hb _
  -- Young’s inequality separates the pivotal and spatial factors at double order.
  have hpt (x : Site) (ω : Config) :
      ENNReal.ofReal (g x ω * w x) ≤
        (ENNReal.ofReal (b ^ m))⁻¹ * ENNReal.ofReal (g x ω ^ 2) +
          ENNReal.ofReal (b ^ m) * ENNReal.ofReal (w x ^ 2) := by
    rw [← ENNReal.ofReal_inv_of_pos hb', ← ENNReal.ofReal_mul (inv_nonneg.mpr hb'.le),
      ← ENNReal.ofReal_mul hb'.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h := sq_nonneg (g x ω - b ^ m * w x)
    have hn := mul_nonneg (hg x ω) (mul_nonneg hb'.le (hw x))
    have he : (b ^ m)⁻¹ * g x ω ^ 2 + b ^ m * w x ^ 2 =
        (g x ω ^ 2 + (b ^ m * w x) ^ 2) / b ^ m := by
      field_simp
    rw [he, le_div_iff₀ hb']
    nlinarith
  have hbound : (∫⁻ ω, N ω ∂percolationMeasure L β) ≤
      ENNReal.ofReal ((D + E) * b ^ m) := by
    calc
      _ ≤ ∫⁻ ω, (∑' x : cluster ω 0,
        ((ENNReal.ofReal (b ^ m))⁻¹ * ENNReal.ofReal (g x ω ^ 2) +
         ENNReal.ofReal (b ^ m) * ENNReal.ofReal (w x ^ 2))) ∂percolationMeasure L β :=
        lintegral_mono fun ω => tsum_le_tsum fun x => hpt x ω
      _ ≤ (ENNReal.ofReal (b ^ m))⁻¹ * ENNReal.ofReal (D * b ^ (2 * m)) +
          ENNReal.ofReal (b ^ m) * ENNReal.ofReal E := by
        simp_rw [tsum_add, ENNReal.tsum_mul_left]
        rw [lintegral_add_left, lintegral_const_mul', lintegral_const_mul',
          lintegral_cluster_const L β (fun x => ENNReal.ofReal (w x ^ 2))]
        · gcongr
          simpa only [g, ← pow_mul, Nat.mul_comm m 2] using hp
        · exact ENNReal.ofReal_ne_top
        · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hb').ne'
        · exact (tsum_cluster_meas 0 _ fun x => ((hmeas x).pow_const 2).ennreal_ofReal).const_mul _
      _ = _ := by
        rw [← ENNReal.ofReal_inv_of_pos hb', ← ENNReal.ofReal_mul (inv_nonneg.mpr hb'.le),
          ← ENNReal.ofReal_mul hb'.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [two_mul, pow_add]
        field_simp
  have hfin := hbound.trans_lt ENNReal.ofReal_lt_top
  have hNae := ae_lt_top hN hfin.ne
  have he (ω : Config) : (∑' x : cluster ω 0, g x ω * w x) = (N ω).toReal :=
    Auxiliary730.tsum_real_eq_toReal _ fun x => mul_nonneg (hg x ω) (hw x)
  change Integrable (fun ω => ∑' x : cluster ω 0, g x ω * w x) _ ∧ _
  have heq : (fun ω => ∑' x : cluster ω 0, g x ω * w x) = fun ω => (N ω).toReal := funext he
  change Integrable (fun ω => ∑' x : cluster ω 0, g x ω * w x) _ ∧
    (∫ ω, (fun ω => ∑' x : cluster ω 0, g x ω * w x) ω ∂percolationMeasure L β) ≤ (D + E) * b ^ m ∧ _
  rw [heq]
  refine ⟨integrable_toReal_of_lintegral_ne_top hN.aemeasurable hfin.ne, ?_, hbound⟩
  rw [integral_toReal hN.aemeasurable hNae]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem scaled_pivotal (L : ℕ) (β : ℝ≥0) (r : ℕ)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hb : (1 / 2 : ℝ) ≤ β)
    (hG : 0 < flowG L β) (ha : 0 < switchingFactor L β) {Cp Cv : ℝ} (hCv : 0 ≤ Cv)
    (hz : volumeBiased L β (fun A =>
      ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (r + 1)) ≤ ENNReal.ofReal Cv)
    (hp : (∫⁻ ω, ∑' x : cluster ω 0,
      ENNReal.ofReal (((β : ℝ) * switchingFactor L β * pivotalDist ω 0 x) ^ r)
      ∂percolationMeasure L β) ≤
      ENNReal.ofReal (Cp * zetaReal L β ^ ((r : ℝ) / 2)) * susceptibility L β *
        (1 + volumeBiased L β (fun A =>
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (r + 1))) ^ (1 / 2 : ℝ)) :
    (∫⁻ ω, ∑' x : cluster ω 0,
      ENNReal.ofReal (((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ r)
      ∂percolationMeasure L β) ≤
      ENNReal.ofReal ((max Cp 0 * (1 + Cv) * 2 ^ r) * chiReal L β * flowB L β ^ r) := by
  let χ := chiReal L β
  let g := flowG L β * χ
  let ζ := zetaReal L β
  have hζ : 0 < ζ := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hg : 0 < g := mul_pos hG hχ
  have hβ0 : (0 : ℝ) < β := by linarith
  let Q := ((β : ℝ) * g)⁻¹
  have hQ : 0 < Q := inv_pos.mpr (mul_pos hβ0 hg)
  have h2 : Q * Real.sqrt ζ ≤ 2 * flowB L β := by
    have hsb : Real.sqrt ζ / g = flowB L β := by
      unfold flowB flowV
      change Real.sqrt ζ / (flowG L β * χ) = Real.sqrt (ζ / χ ^ 2) / flowG L β
      rw [Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le]
      field_simp
    have he : Q * Real.sqrt ζ = (β : ℝ)⁻¹ * (Real.sqrt ζ / g) := by
      unfold Q
      field_simp
    rw [he, ← hsb]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hβinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hb
    simpa using hβinv
  have hratio (d : ℕ) : (d : ℝ) / clockScale L β =
      Q * ((β : ℝ) * switchingFactor L β * (d : ℝ)) := by
    unfold Q clockScale g χ
    field_simp
  have hpow : ζ ^ ((r : ℝ) / 2) = (Real.sqrt ζ) ^ r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hζ.le]
    congr 1
    ring
  have hS : susceptibility L β = ENNReal.ofReal χ := by
    rw [show χ = (susceptibility L β).toReal from chiReal_coe L β,
      ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hZ : (1 + volumeBiased L β (fun A =>
      ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ (r + 1))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (1 + Cv) := by
    rw [ENNReal.ofReal_add zero_le_one hCv, ENNReal.ofReal_one]
    calc
      _ ≤ (1 + ENNReal.ofReal Cv) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (add_le_add le_rfl hz) (by norm_num)
      _ ≤ (1 + ENNReal.ofReal Cv) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le le_self_add (by norm_num)
      _ = _ := ENNReal.rpow_one _
  calc
    _ = ENNReal.ofReal (Q ^ r) * ∫⁻ ω, ∑' x : cluster ω 0,
        ENNReal.ofReal (((β : ℝ) * switchingFactor L β * pivotalDist ω 0 x) ^ r)
        ∂percolationMeasure L β := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [hratio, mul_pow, ENNReal.ofReal_mul (pow_nonneg hQ.le _)]
    _ ≤ ENNReal.ofReal (Q ^ r) *
        (ENNReal.ofReal (max Cp 0 * (Real.sqrt ζ) ^ r) * ENNReal.ofReal χ *
          ENNReal.ofReal (1 + Cv)) := by
      refine mul_le_mul' le_rfl (hp.trans ?_)
      rw [hS, hpow]
      apply mul_le_mul' _ hZ
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) le_rfl
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        _ = max Cp 0 * (1 + Cv) * χ * (Q * Real.sqrt ζ) ^ r := by rw [mul_pow]; ring
        _ ≤ max Cp 0 * (1 + Cv) * χ * (2 * flowB L β) ^ r := by gcongr
        _ = _ := by rw [mul_pow]; ring

private theorem twoPoint_weighted_mass (L : ℕ) (β : ℝ≥0) (w : Site → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hs : Summable (fun x => (twoPoint L β x).toReal * w x)) {R : ℝ}
    (h : (∑' x, (twoPoint L β x).toReal * w x) ≤ R) :
    (∑' x, twoPoint L β x * ENNReal.ofReal (w x)) ≤ ENNReal.ofReal R := by
  have he (x : Site) : twoPoint L β x * ENNReal.ofReal (w x) =
      ENNReal.ofReal ((twoPoint L β x).toReal * w x) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (twoPoint_ne_top L β x)]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg ENNReal.toReal_nonneg (hw x)) hs]
  exact ENNReal.ofReal_le_ofReal h

private theorem one_add_pow_bound (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := by
  calc
    _ ≤ 2 ^ (k - 1) * (1 ^ k + x ^ k) := add_pow_le zero_le_one hx k
    _ ≤ 2 ^ k * (1 + x ^ k) := by
      rw [one_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le k 1)

def spatialWeightConstant (Cmom : ℕ → ℝ) (a : ℕ) : ℝ :=
  2 ^ (4 * a) * (1 + max (Cmom (2 * a)) 0)

def pivotalSpatialConstant (Cmom Cpiv : ℕ → ℝ) (m a : ℕ) : ℝ :=
  (max (Cpiv (2 * m)) 0 * (1 + max (Cmom (2 * m + 2)) 0) * 2 ^ (2 * m) + 1) +
    spatialWeightConstant Cmom a

private theorem spatial_weight (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hξ : 0 < corrLength L β) (Cmom : ℕ → ℝ) (a : ℕ) (_ha : 1 ≤ a)
    (hsp : twoPointMoment L β (2 * (2 * a)) + sigmaMoment L β (2 * (2 * a)) ≤
      Cmom (2 * a) * corrLength L β ^ (2 * (2 * a))) :
    Summable (fun z => (twoPoint L β z).toReal *
      (1 + ‖latticeEuclid z‖ / corrLength L β) ^ (4 * a)) ∧
      (∑' z, (twoPoint L β z).toReal *
        (1 + ‖latticeEuclid z‖ / corrLength L β) ^ (4 * a)) ≤
        spatialWeightConstant Cmom a * chiReal L β := by
  let ξ := corrLength L β
  let f := fun z : Site => normalizedTwoPoint L β z
  let g := fun z : Site => ‖latticeEuclid z‖ ^ (4 * a) / ξ ^ (4 * a)
  let w := fun z : Site => (1 + ‖latticeEuclid z‖ / ξ) ^ (4 * a)
  let D := (2 : ℝ) ^ (4 * a) * (1 + max (Cmom (2 * a)) 0)
  have hf : Summable f := summable_normalizedTwoPoint hb
  have hfn (z : Site) : 0 ≤ f z := normalizedTwoPoint_nonneg L β z
  have hbase : Summable (fun z => ‖latticeEuclid z‖ ^ (4 * a) * f z) := by
    have h := ENNReal.summable_toReal (Auxiliary103.twoPoint_weighted hL hb (4 * a)).ne
    simpa only [Auxiliary103.radial, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _),
      ENNReal.toReal_ofReal (hfn _), f] using h
  have hg : Summable (fun z => g z * f z) := by
    simpa only [g, div_mul_eq_mul_div] using hbase.div_const (ξ ^ (4 * a))
  have hm1 : 0 ≤ twoPointMoment L β (4 * a) :=
    tsum_nonneg fun z => mul_nonneg (by positivity) (hfn z)
  have hm2 : 0 ≤ sigmaMoment L β (4 * a) := by
    apply tsum_nonneg
    intro z
    exact mul_nonneg (by positivity)
      (Auxiliary103.sigma_nonneg hL hb hG (moment_generator hL hb).2.1 z)
  have ht : twoPointMoment L β (4 * a) / ξ ^ (4 * a) ≤ max (Cmom (2 * a)) 0 := by
    rw [div_le_iff₀ (pow_pos hξ _)]
    calc
      _ ≤ twoPointMoment L β (4 * a) + sigmaMoment L β (4 * a) := le_add_of_nonneg_right hm2
      _ ≤ Cmom (2 * a) * ξ ^ (4 * a) := by simpa only [show 2 * (2 * a) = 4 * a by omega] using hsp
      _ ≤ max (Cmom (2 * a)) 0 * ξ ^ (4 * a) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hpoint (z : Site) : f z * w z ≤ (2 : ℝ) ^ (4 * a) * (f z + g z * f z) := by
    have hx : 0 ≤ ‖latticeEuclid z‖ / ξ := div_nonneg (norm_nonneg _) hξ.le
    have hw := one_add_pow_bound _ hx (4 * a)
    have hgf : 0 ≤ g z * f z := mul_nonneg (div_nonneg (by positivity) (by positivity)) (hfn z)
    have he : (1 + ‖latticeEuclid z‖ / ξ) ^ (4 * a) ≤
        2 ^ (4 * a) * (1 + g z) := by
      simpa only [g, div_pow] using hw
    calc
      f z * w z = w z * f z := mul_comm _ _
      _ ≤ (2 ^ (4 * a) * (1 + g z)) * f z :=
        mul_le_mul_of_nonneg_right he (hfn z)
      _ = _ := by ring
  have hsum : Summable (fun z => f z * w z) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (hfn z) (by unfold w; positivity)) hpoint
      ((hf.add hg).mul_left _)
  have hbound : (∑' z, f z * w z) ≤ (2 : ℝ) ^ (4 * a) * (1 + max (Cmom (2 * a)) 0) := by
    calc
      _ ≤ ∑' z, (2 : ℝ) ^ (4 * a) * (f z + g z * f z) := hsum.tsum_le_tsum hpoint ((hf.add hg).mul_left _)
      _ = (2 : ℝ) ^ (4 * a) * (1 + ∑' z, g z * f z) := by
        rw [tsum_mul_left, hf.tsum_add hg, tsum_normalizedTwoPoint hb]
      _ ≤ _ := by
        gcongr
        have heq : (∑' z, g z * f z) = twoPointMoment L β (4 * a) / ξ ^ (4 * a) := by
          unfold g twoPointMoment
          rw [← tsum_div_const]
          apply tsum_congr
          intro z
          rw [div_mul_eq_mul_div]
        rw [heq]
        exact ht
  have he (z : Site) : (twoPoint L β z).toReal * w z = chiReal L β * (f z * w z) := by
    dsimp only [f]
    rw [normalizedTwoPoint]
    have hχ0 := (chiReal_pos (β := (β : ℝ)) (by simpa using hb)).ne'
    field_simp
  change (Summable fun z => (twoPoint L β z).toReal * w z) ∧
    (∑' z, (twoPoint L β z).toReal * w z) ≤ spatialWeightConstant Cmom a * chiReal L β
  simp_rw [he]
  refine ⟨hsum.mul_left _, ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hbound
    (chiReal_pos (β := (β : ℝ)) (by simpa using hb)).le).trans_eq (by
    unfold spatialWeightConstant
    rw [mul_comm])

theorem pivotalSpatialConstant_nonneg (Cmom Cpiv : ℕ → ℝ) (m a : ℕ) :
    0 ≤ pivotalSpatialConstant Cmom Cpiv m a := by
  unfold pivotalSpatialConstant spatialWeightConstant
  positivity

/-- Combine the history's even pivotal and spatial moments at one fixed order. -/
theorem pivotal_spatial_bound (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hhalf : 1 / 2 ≤ (β : ℝ))
    (hG : 0 < flowG L β) (hξ : 0 < corrLength L β) (hB : 0 < flowB L β)
    (hk : 0 < clockScale L β) (Cmom Cpiv : ℕ → ℝ) (m a : ℕ) (ha : 1 ≤ a)
    (hvol : (volumeMoment L β (2 * m + 2)).toReal /
      (chiReal L β * zetaReal L β ^ (2 * m + 1)) ≤ Cmom (2 * m + 2))
    (hpiv : 0 < m → ∀ (U : Finset Site) (u : Site),
      (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
        (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ (2 * m))
        ∂percolationMeasure L β) ≤
      ENNReal.ofReal (Cpiv (2 * m) * zetaReal L β ^ (((2 * m : ℕ) : ℝ) / 2)) *
        susceptibility L β * (1 + volumeBiased L β (fun A =>
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (2 * m + 1))) ^ (1 / 2 : ℝ))
    (hsp : twoPointMoment L β (2 * (2 * a)) + sigmaMoment L β (2 * (2 * a)) ≤
      Cmom (2 * a) * corrLength L β ^ (2 * (2 * a))) :
    Pm L β m a ≤ ENNReal.ofReal (pivotalSpatialConstant Cmom Cpiv m a *
      chiReal L β * flowB L β ^ m) := by
  let χ := chiReal L β
  let B := flowB L β
  let Cp := max (Cpiv (2 * m)) 0 * (1 + max (Cmom (2 * m + 2)) 0) * 2 ^ (2 * m) + 1
  let w := fun z : Site => (1 + ‖latticeEuclid z‖ / corrLength L β) ^ (2 * a)
  let C2 := spatialWeightConstant Cmom a
  have hC2 : 0 < C2 := by unfold C2 spatialWeightConstant; positivity
  obtain ⟨hwSumm, hwMass⟩ := spatial_weight L hL β hb hG hξ Cmom a ha hsp
  have hww (z : Site) : w z ^ 2 = (1 + ‖latticeEuclid z‖ / corrLength L β) ^ (4 * a) := by
    dsimp only [w]
    rw [← pow_mul]
    congr 1
    omega
  have hw2Summ : Summable (fun z => (twoPoint L β z).toReal * w z ^ 2) := by
    simpa only [hww] using hwSumm
  have hw2Mass : (∑' z, (twoPoint L β z).toReal * w z ^ 2) ≤ C2 * chiReal L β := by
    simpa only [hww] using hwMass
  have hχ : 0 < χ := chiReal_pos (by simpa using hb)
  have ha' : 0 < switchingFactor L β := Auxiliary631.switchingFactor_pos hL (by exact_mod_cast (show (0 : ℝ) < β by linarith))
  have hp : (∫⁻ ω, ∑' x : cluster ω 0,
      ENNReal.ofReal (((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ (2 * m))
      ∂percolationMeasure L β) ≤ ENNReal.ofReal (Cp * χ * B ^ (2 * m)) := by
    by_cases hm : m = 0
    · subst m
      simp only [mul_zero, pow_zero, ENNReal.ofReal_one, mul_one]
      rw [lintegral_cluster_const L β (fun _ => 1)]
      simp only [mul_one, tsum_twoPoint]
      rw [← ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 ≤ Cp := by dsimp [Cp]; linarith [show 0 ≤ max (Cpiv 0) 0 *
        (1 + max (Cmom 2) 0) * 2 ^ 0 by positivity]
      rw [← chiReal_coe L β]
      exact le_mul_of_one_le_left hχ.le h1
    · have hclose (ω : Bond → Bool) : closeAt ∅ ω = ω := by ext e; simp [closeAt]
      have hoff (ω : Bond → Bool) : clusterOff ∅ ω 0 = cluster ω 0 :=
        (clusterOff_of_notMem (Finset.notMem_empty _) ω).trans (by rw [hclose])
      have hraw := hpiv (Nat.pos_of_ne_zero hm) ∅ 0
      have hraw' : (∫⁻ ω, ∑' x : cluster ω 0,
          ENNReal.ofReal (((β : ℝ) * switchingFactor L β * pivotalDist ω 0 x) ^ (2 * m))
          ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv (2 * m) * zetaReal L β ^ (((2 * m : ℕ) : ℝ) / 2)) *
            susceptibility L β * (1 + volumeBiased L β (fun A =>
              ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (2 * m + 1))) ^ (1 / 2 : ℝ) := by
        calc
          _ = ∫⁻ ω, ∑' x : clusterOff ∅ ω (0 : Site),
              ENNReal.ofReal (((β : ℝ) * switchingFactor L β * pivotalDist ω 0 x) ^ (2 * m))
              ∂percolationMeasure L β :=
            lintegral_congr fun ω => tsum_congr_set_coe
              (fun x : Site => ENNReal.ofReal (((β : ℝ) * switchingFactor L β *
                pivotalDist ω 0 x) ^ (2 * m))) (hoff ω).symm
          _ ≤ _ := by simpa only [hclose] using hraw
      have hz : volumeBiased L β (fun A =>
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (2 * m + 1)) ≤
          ENNReal.ofReal (max (Cmom (2 * m + 2)) 0) := by
        rw [Auxiliary253.volumeBiased_Z_eq hb, Auxiliary2967.volumeBiased_normalizedVolume_pow hb]
        exact ENNReal.ofReal_le_ofReal (hvol.trans (le_max_left _ _))
      refine (scaled_pivotal L β (2 * m) hb hhalf hG ha' (le_max_right _ _) hz hraw').trans ?_
      apply ENNReal.ofReal_le_ofReal
      dsimp only [Cp]
      have hr : max (Cpiv (2 * m)) 0 * (1 + max (Cmom (2 * m + 2)) 0) * 2 ^ (2 * m) ≤
          max (Cpiv (2 * m)) 0 * (1 + max (Cmom (2 * m + 2)) 0) * 2 ^ (2 * m) + 1 :=
        le_add_of_nonneg_right zero_le_one
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hχ.le)
        (pow_nonneg hB.le _)
  obtain ⟨hint, hrInt, hrMass⟩ := lintegral_pivotal_weight L β m w hB
    (mul_nonneg (by dsimp [Cp]; positivity) hχ.le) (mul_nonneg hC2.le hχ.le)
    (fun z => by dsimp [w]; positivity) hp
    (twoPoint_weighted_mass L β (fun z => w z ^ 2) (fun z => sq_nonneg _) hw2Summ hw2Mass) hk
  rw [Pm_eq]
  change _ ≤ ENNReal.ofReal ((Cp + C2) * χ * B ^ m)
  rw [rInt_piv hb hk m a hint]
  apply ENNReal.ofReal_le_ofReal
  have hR : (Cp * χ + C2 * χ) * B ^ m = (Cp + C2) * χ * B ^ m := by ring
  rw [hR] at hrInt
  exact hrInt

end
end Z6.Auxiliary2696
