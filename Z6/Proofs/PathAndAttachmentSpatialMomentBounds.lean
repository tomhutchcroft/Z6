module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw

import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.PathAndAttachmentSpatialMomentBoundsAux
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LabelledClockAttachmentDomainAndInternalSigns

/-!
# Spatial moments of the path deficit and root attachments

The stopped pivotal and spatial moments control the weighted root sum at double order. Switching
collapses the endpoint kernel, which is then rerooted at its first marked site.
-/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary581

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

private theorem collapsed_kernel (L : ℕ) (β : ℝ≥0) (m : ℕ)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {R : ℝ}
    (ha : 0 < switchingFactor L β) (hk : 0 < clockScale L β)
    (w : Site → ℝ)
    (hR : (∫⁻ ω, ∑' x : cluster ω 0,
      ENNReal.ofReal (((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ m * w x)
      ∂percolationMeasure L β) ≤ ENNReal.ofReal R) :
    ENNReal.ofReal (switchingFactor L β ^ m) *
      rootBracket L β (fun ω K => finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
        ((pivotalDist ω b c).choose m : ℝ≥0∞) * ENNReal.ofReal (w (c - b))) K) ≤
      ENNReal.ofReal ((flowG L β * chiReal L β) ^ m * R) := by
  let f := fun (ω : Config) (_ : Finset Site) (b c : Site) =>
    ((pivotalDist ω b c).choose m : ℝ≥0∞) * ENNReal.ofReal (w (c - b))
  have hm (F : Finset Site) (b c : Site) : Measurable (fun ω => f ω F b c) :=
    ((measurable_from_top (f := fun p : ℕ => (p.choose m : ℝ≥0∞))).comp
      (Auxiliary107.pivotalDist_measurable b c)).mul_const _
  have hc (ω : Config) (F : Finset Site) (b c z : Site) :
      f (shiftConfig z ω) (F.image (· + z)) (b + z) (c + z) = f ω F b c := by
    simp only [f, Auxiliary533.pivotal_shift, add_sub_add_right_eq_sub]
  unfold rootBracket
  rw [Auxiliary533.transport L β hm hc]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hscale : switchingFactor L β * clockScale L β = flowG L β * chiReal L β := by
    unfold clockScale
    field_simp
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((flowG L β * chiReal L β) ^ m) *
      (∑' x : cluster ω 0, ENNReal.ofReal
        (((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ m * w x))
        ∂percolationMeasure L β := by
      apply lintegral_mono_ae
      filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
      obtain ⟨K, hK⟩ := (Set.encard_ne_top_iff.mp (by exact_mod_cast hω)).exists_finset_coe
      let ψ := fun x : Site => ENNReal.ofReal (((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ m * w x)
      rw [← hK, finLift_coe, show (∑' x : (K : Set Site), ψ x) = ∑ x ∈ K, ψ x
        from Finset.tsum_subtype K ψ, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hchoose : (((pivotalDist ω 0 x).choose m : ℕ) : ℝ≥0∞) ≤
          ENNReal.ofReal ((pivotalDist ω 0 x : ℝ) ^ m) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ← Nat.cast_pow]
        exact_mod_cast Nat.choose_le_pow (pivotalDist ω 0 x) m
      simp only [f, sub_zero]
      calc
        _ ≤ ENNReal.ofReal (switchingFactor L β ^ m) *
          (ENNReal.ofReal ((pivotalDist ω 0 x : ℝ) ^ m) * ENNReal.ofReal (w x)) := by gcongr
        _ = _ := by
          unfold ψ
          rw [← hscale, ← ENNReal.ofReal_mul (pow_nonneg (show 0 ≤ (pivotalDist ω 0 x : ℝ) by positivity) _),
            ← ENNReal.ofReal_mul (pow_nonneg ha.le _),
            ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg ha.le hk.le) _)]
          congr 1
          rw [mul_pow, div_pow]
          field_simp
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by rw [← hscale]; positivity)]
      gcongr

private theorem volume_bias_bound (L : ℕ) (β : ℝ≥0) (r : ℕ)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {Cv : ℝ}
    (h : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ r) ≤
      ENNReal.ofReal Cv) :
    volumeBiased L β (fun A =>
      ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ r) ≤ ENNReal.ofReal Cv := by
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  refine le_trans (le_of_eq ?_) h
  unfold volumeBiased
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  rw [normalizedVolume, ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_toReal hω]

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

end Auxiliary581

set_option linter.unusedVariables false in
/-- The spatial test is nonnegative and the root attachments use the deleted path union as their
conditioning set. At rank one this is the seed in the clock generator. -/
theorem path_and_attachment_spatial_moment_bounds_of_inputs
    (h_spatial_weight_and_resolved_contact_pair_moments : ∀ (j p : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let ξ := corrLength L β
            let w := fun x : Site => (1 + ‖latticeEuclid x‖ / ξ) ^ (2 * j)
            let Q (f : (Bond → Bool) → Set Site → Set Site → Site → Site → Site → Site → ℝ≥0∞) :=
              rootBracket L β (fun ω A =>
                ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
                  ∑' (b : A) (x : A) (c : F.val) (y : F.val),
                    ENNReal.ofReal (interaction L (c.val - x.val)) * f ω A F.val b x c y) /
                ENNReal.ofReal (G * χ ^ 2)
            let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
            (∀ x y, w (x + y) ≤ w x * w y) ∧
            (∀ x, 0 < interaction L x → w x ≤ (4 : ℝ) ^ j) ∧
            Summable (fun x => (twoPoint L β x).toReal * w x) ∧
            Summable (fun x => sigmaLaw L β x * w x) ∧
            (∑' x, (twoPoint L β x).toReal * w x) ≤ C * χ ∧
            (∑' x, sigmaLaw L β x * w x) ≤ C ∧
            Q (fun _ A F _ _ _ _ => Y A F ^ 2) ≤ ENNReal.ofReal C ∧
            Q (fun ω _ _ b x _ _ => ENNReal.ofReal (((pivotalDist ω b x : ℝ) / clockScale L β) ^ p)) +
              Q (fun ω _ _ _ _ c y => ENNReal.ofReal (((pivotalDist ω c y : ℝ) / clockScale L β) ^ p)) ≤
                ENNReal.ofReal (C / G) ∧
            Q (fun _ _ _ b x _ _ => ENNReal.ofReal (w (x - b))) +
              Q (fun _ _ _ _ _ c y => ENNReal.ofReal (w (y - c))) ≤ ENNReal.ofReal (C / G))
    (h_path_switching_collapse_identity : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (inst : NeZero n),
        let Site := Fin 6 → ℤ
        let shift (x : Site) (e : Bond) : Bond :=
          ⟨e.val.map (x + ·), fun h => e.property ((Sym2.isDiag_map (Equiv.addLeft x).injective).mp h)⟩
        let exteriorTest {E : Type} [MeasurableSpace E]
            (ψ : Finset Site → Site → Site → (Bond → Bool) → E) :=
          (∀ F b c, Measurable (ψ F b c)) ∧
          (∀ F b c (ω : Bond → Bool) x,
            ψ (F.map (Equiv.addLeft x).toEmbedding) (x + b) (x + c) (ω ∘ shift (-x)) = ψ F b c ω)
        let left (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
            (mark : (Fin n → Finset Site) → ℝ≥0∞) :=
          rootBracket L β (fun ω K =>
            ∑' A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
              let F := pathUnion A.val
              pathWeight L A.val * mark A.val *
                ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω))
        let right (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
            (mark : Finset Site → ℝ≥0∞) :=
          rootBracket L β (fun ω K =>
            finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
              ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * mark F * ψ F b c (closeAt F ω)) K)
        let switch := switchingFactor L β
        (∀ ψ, exteriorTest ψ →
          left ψ (fun _ => 1) = ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun _ => 1) ∧
          ∀ i : Fin n, left ψ (fun A => (A i).card) ≤
            ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun F => F.card)) ∧
        ∀ ψ : Finset Site → Site → Site → (Bond → Bool) → ℂ, exteriorTest ψ →
          let absTest := fun F b c ω => ‖ψ F b c ω‖ₑ
          right absTest (fun _ => 1) < ⊤ →
          let lhs := fun (ω : Bond → Bool) (K : Set Site) =>
            ∑' A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
              let F := pathUnion A.val
              (pathWeight L A.val).toReal *
                ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω)
          let rhs := fun (ω : Bond → Bool) (K : Set Site) =>
            finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
              ((pivotalDist ω b c).choose (n - 1) : ℂ) * ψ F b c (closeAt F ω)) K
          left absTest (fun _ => 1) < ⊤ ∧
          Integrable (fun ω => lhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
            (percolationMeasure L β) ∧
          Integrable (fun ω => rhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
            (percolationMeasure L β) ∧
          rootBracketComplex L β lhs = (switch : ℂ) ^ (n - 1) * rootBracketComplex L β rhs)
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
              (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2))
    (h_phased_path_generator_positive_term_expansion : ∀ (L : ℕ) (hL : 1 ≤ L)
    (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (inst : NeZero n),
            let Site := Fin 6 → ℤ
            let Shape := Finset Site
            let Tuple := Fin n → Shape
            let Test := Site → ℂ
            let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
            let one : LabelWeight := fun _ _ _ _ => 1
            let G := flowG L β
            let χ := chiReal L β
            let U := fun A : Tuple => pathUnion A
            let path := fun (w : LabelWeight)
                (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
              rootBracketComplex L β fun η => finLift fun F =>
                ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
                  ((pathWeight L A.val).toReal : ℂ) *
                  ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                    (w η A.val b c : ℂ) *
                    ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                      (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
            let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
            let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
              markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
            let D := fun (f : Test) (U : Shape) (u v : Site) =>
              ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
            let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
            let X := fun (w : LabelWeight) (f : Test) =>
              path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
            let Y := fun (w : LabelWeight) (f : Test) =>
              path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
                (fun z => f (-z)) ∂percolationMeasure L β
            let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
              D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
                ((mergeRate L (A i) (A j)).toReal : ℂ))
            let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
              ∫ η, ∑' C : clustersOff (U A) η,
                ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
                  ∑' z, ∑' y, f (y - z) *
                    ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
                  C.val ∂percolationMeasure L β
            let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
              X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
                Ch w (phased k) - DD w (phased k)

            (∀ f : Site → ℝ≥0,
              let f' := fun z => (f z : ℂ)
              0 ≤ (H one f').re ∧ 0 ≤ (Ch one f').re ∧ 0 ≤ (DD one f').re ∧
                0 ≤ (X one f').re ∧ 0 ≤ (Y one f').re) ∧
            ∀ k : EuclideanSpace ℝ (Fin 6),
              0 < phi L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle)) →
              let Hβ := fun b : ℝ => phasedPathDeficit L b.toNNReal n k
              H one (phased k) = Hβ β ∧
              DifferentiableWithinAt ℝ Hβ (Set.Ici 0) β ∧
              derivWithin Hβ (Set.Ici 0) β - (2 * G * χ : ℝ) * r k * Hβ β -
                (n + 2 : ℕ) * phasedPathDeficit L β (n + 1) k - phasedCycleSum L β (n + 2) 1 k =
                  E one k)
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
        percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
          percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
            percolationMeasure L β (closeAt A ⁻¹' E))
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
    (n : ℕ) [NeZero n] (j : ℕ) (hj : 1 ≤ j)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let weight := fun z : Site => (((1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j) : ℝ) : ℂ)
        let B := flowB L β

        (H one weight).re ≤ C * χ ^ (n + 2) * G ^ (n - 1) * B ^ (n - 1) ∧
        (X one weight + Y one weight).re ≤ C * χ ^ (n + 3) * G ^ (n - 1) * B ^ (n - 1) ∧
        (n = 1 →
          (labelledAttachmentX L β weight (fun _ => 1) +
            labelledAttachmentY L β weight (fun _ => 1)).re ≤ C * χ ^ 4) ∧
        let integrand := fun η : Bond → Bool => ∑' c : cluster η (0 : Site),
          ((pivotalDist η (0 : Site) c : ℝ) / clockScale L β) ^ (n - 1) * (weight c).re
        Integrable integrand (percolationMeasure L β) ∧
        (G * χ) ^ (n - 1) * (∫ η, integrand η ∂percolationMeasure L β) ≤
          C * χ * (G * χ) ^ (n - 1) * B ^ (n - 1) := by
  
  clear h_phased_path_generator_positive_term_expansion h_cluster_conditioning_indep
  classical
  intro M
  let m := n - 1
  let r := 2 * m
  obtain ⟨Cw, hCw, Lw, hwBounds⟩ :=
    h_spatial_weight_and_resolved_contact_pair_moments j 0 hj δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C2, hC2, L2, h2Bounds⟩ :=
    h_spatial_weight_and_resolved_contact_pair_moments (2 * j) 0 (by omega)
      δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cv, hCv, Lv, hvBounds⟩ :=
    h_stopped_normalized_volume_moments (r + 2) δ M c₀ K K' hc₀ hc₀₁
  clear h_stopped_normalized_volume_moments h_spatial_weight_and_resolved_contact_pair_moments
  obtain ⟨Cp, hpBounds⟩ := h_uniform_pivotal_tail_bounds.2.1 (max 1 r) (le_max_left _ _)
  clear h_uniform_pivotal_tail_bounds
  let Cp' := max Cp 0 * (1 + Cv) * 2 ^ r + 1
  let Cr := Cp' + C2
  let Cd := (4 : ℝ) ^ j
  let Ch := Cw ^ 2 * Cd ^ 2
  let Cx := Cw ^ 3 * Cd ^ 3
  have hCp' : 0 < Cp' := by dsimp [Cp']; positivity
  have hCr : 0 < Cr := by dsimp [Cr]; positivity
  have hCd : 0 < Cd := by dsimp [Cd]; positivity
  have hCh : 0 < Ch := by dsimp [Ch]; positivity
  have hCx : 0 < Cx := by dsimp [Cx]; positivity
  refine ⟨(Ch + 2 * Cx + 1) * Cr, by positivity, max 1 (max Lw (max L2 Lv)), ?_⟩
  intro L hL₀ T hist β hβ hs hT
  have hL : 1 ≤ L := by omega
  have hLw : Lw ≤ L := by omega
  have hL2 : L2 ≤ L := by omega
  have hLv : Lv ≤ L := by omega
  intro Site Shape Tuple Test LabelWeight one G χ ξ U path D H X Y weight B
  have hb := (Auxiliary269.lambda_le_of_stopped hL hist hβ hs hT).1
  have hb0 : 0 < β := by exact_mod_cast (show (0 : ℝ) < β by linarith)
  have hG : 0 < G := Auxiliary282.flowG_pos_stopped hL hist hβ hs hT
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hξ : 0 < ξ := (Auxiliary269.stopped_facts hL hβ hb).2.2.1
  have hB : 0 < B := by
    have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
    change 0 < Real.sqrt (zetaReal L β / χ ^ 2) / G
    exact div_pos (Real.sqrt_pos.mpr (div_pos hζ (pow_pos hχ _))) hG
  have ha := Auxiliary631.switchingFactor_pos hL hb0
  have hk : 0 < clockScale L β := div_pos (mul_pos hG hχ) ha
  let w := fun z : Site => (1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j)
  let W := fun z : Site => ENNReal.ofReal (w z)
  have hw (z : Site) : 0 ≤ w z := by dsimp [w]; positivity
  have hwn (z : Site) : w (-z) = w z := by
    have he : latticeEuclid (-z) = -latticeEuclid z := by
      ext i
      change ((-(z i) : ℤ) : ℝ) = -((z i : ℤ) : ℝ)
      exact Int.cast_neg _
    simp [w, he]
  obtain ⟨hadd, hjBound, hwSumm, -, hwMass, -⟩ := hwBounds L hLw T hist β hβ hs hT
  have hmass := Auxiliary581.twoPoint_weighted_mass L β w hw hwSumm hwMass
  obtain ⟨-, -, h2Summ, -, h2Mass, -⟩ := h2Bounds L hL2 T hist β hβ hs hT
  have hww (z : Site) : w z ^ 2 = (1 + ‖latticeEuclid z‖ / ξ) ^ (2 * (2 * j)) := by
    unfold w
    rw [← pow_mul]
    congr 1
    omega
  have hmass2 : (∑' z, twoPoint L β z * ENNReal.ofReal (w z ^ 2)) ≤ ENNReal.ofReal (C2 * χ) := by
    apply Auxiliary581.twoPoint_weighted_mass L β _ (fun z => sq_nonneg (w z))
    · simpa only [hww] using h2Summ
    · simpa only [hww] using h2Mass
  have hp : (∫⁻ ω, ∑' x : cluster ω 0,
      ENNReal.ofReal (((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ r)
      ∂percolationMeasure L β) ≤ ENNReal.ofReal (Cp' * χ * B ^ r) := by
    by_cases hr : r = 0
    · simp only [hr, pow_zero, ENNReal.ofReal_one, mul_one]
      rw [Auxiliary581.lintegral_cluster_const L β (fun _ => 1)]
      simp only [mul_one, tsum_twoPoint]
      rw [← ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 ≤ Cp' := by dsimp [Cp']; linarith [show 0 ≤ max Cp 0 * (1 + Cv) * 2 ^ r by positivity]
      rw [← chiReal_coe L β]
      exact le_mul_of_one_le_left hχ.le h1
    · have hr' : max 1 r = r := by omega
      have hraw := hpBounds L hL β hb0 ∅ 0 hβ
      have hclose (ω : Bond → Bool) : closeAt ∅ ω = ω := by ext e; simp [closeAt]
      have hoff (ω : Bond → Bool) : clusterOff ∅ ω 0 = cluster ω 0 :=
        (clusterOff_of_notMem (Finset.notMem_empty _) ω).trans (by rw [hclose])
      have hraw' : (∫⁻ ω, ∑' x : cluster ω 0,
        ENNReal.ofReal (((β : ℝ) * switchingFactor L β * pivotalDist ω 0 x) ^ r)
        ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cp * zetaReal L β ^ ((r : ℝ) / 2)) * susceptibility L β *
          (1 + volumeBiased L β (fun A =>
            ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (r + 1))) ^ (1 / 2 : ℝ) := by
        calc
          _ = ∫⁻ ω, ∑' x : clusterOff ∅ ω (0 : Site),
              ENNReal.ofReal (((β : ℝ) * switchingFactor L β * pivotalDist ω 0 x) ^ r)
              ∂percolationMeasure L β :=
            lintegral_congr fun ω => tsum_congr_set_coe
              (fun x : Site => ENNReal.ofReal (((β : ℝ) * switchingFactor L β * pivotalDist ω 0 x) ^ r))
              (hoff ω).symm
          _ ≤ _ := by simpa only [hr', hclose, switchingFactor] using hraw
      obtain ⟨-, hvle, hv⟩ := hvBounds L hLv T hist β hβ hs hT (r + 2) (by omega) le_rfl
      simp only at hvle hv
      rw [show r + 2 - 1 = r + 1 by omega] at hv
      have hz := Auxiliary581.volume_bias_bound L β (r + 1) hβ
        (hv.le.trans (ENNReal.ofReal_le_ofReal hvle))
      refine (Auxiliary581.scaled_pivotal L β r hβ hb hG ha hCv.le hz hraw').trans ?_
      apply ENNReal.ofReal_le_ofReal
      unfold Cp'
      gcongr
      linarith
  clear hpBounds hvBounds hwBounds h2Bounds
  obtain ⟨hint, hrInt, hrMass⟩ :=
    Auxiliary581.lintegral_pivotal_weight L β m w hB (mul_nonneg hCp'.le hχ.le)
      (mul_nonneg hC2.le hχ.le) hw hp hmass2 hk
  have hR : (Cp' * χ + C2 * χ) * B ^ m = Cr * χ * B ^ m := by unfold Cr; ring
  rw [hR] at hrInt hrMass
  let kernel := rootBracket L β (fun ω A =>
    ∑' F : {F : Tuple // (fun i => (F i : Set Site)) ∈ cycleTuples n ω A},
      pathWeight L F.val * ∑ b ∈ F.val 0, ∑ c ∈ F.val (Fin.rev 0), W (c - b))
  -- The exterior test depends only on the difference of the two path endpoints.
  have hkernel : kernel ≤ ENNReal.ofReal ((G * χ) ^ m * (Cr * χ * B ^ m)) := by
    have hcollapse := ((h_path_switching_collapse_identity L hL β hb0 hβ n inferInstance).1
      (fun _ b c _ => W (c - b)) ⟨fun _ _ _ => measurable_const,
        fun F b c ω z => by simp only [add_sub_add_left_eq_sub]⟩).1
    refine (le_of_eq (by simpa only [kernel, mul_one] using hcollapse)).trans ?_
    simpa only [one_mul] using Auxiliary581.collapsed_kernel L β m hβ ha hk w hrMass
  clear h_path_switching_collapse_identity
  have hseed (hn1 : n = 1) : rootBracket L β (fun _ K =>
      finLift (fun F => ∑ b ∈ F, ∑ c ∈ F, W (c - b)) K) ≤ ENNReal.ofReal (Cr * χ) := by
    have hm : m = 0 := by simp [m, hn1]
    have hseedMass := Auxiliary581.collapsed_kernel L β m hβ ha hk w hrMass
    simpa only [hm, pow_zero, Nat.choose_zero_right, Nat.cast_one, ENNReal.ofReal_one,
      one_mul, mul_one, W, G, χ] using hseedMass
  obtain ⟨hH, hXY, hRankOne⟩ := Auxiliary581.exterior_bounds L hL β n G χ B Cw Cd Cr
    hG hχ hB hCw hCd hCr w hw hwn hadd hjBound hmass hkernel hseed
  refine ⟨hH, hXY, hRankOne, ?_⟩
  · intro integrand
    refine ⟨hint, ?_⟩
    refine (mul_le_mul_of_nonneg_left hrInt (by positivity)).trans ?_
    have hC : Cr ≤ (Ch + 2 * Cx + 1) * Cr := by
      exact le_mul_of_one_le_left hCr.le (by linarith)
    calc
      _ = Cr * (χ * (G * χ) ^ m * B ^ m) := by ring
      _ ≤ ((Ch + 2 * Cx + 1) * Cr) * (χ * (G * χ) ^ m * B ^ m) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
      _ = _ := by change _ = (Ch + 2 * Cx + 1) * Cr * χ * (G * χ) ^ m * B ^ m; ring

end Z6
