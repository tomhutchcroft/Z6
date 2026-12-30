module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Future volume pair moment upper bound auxiliaries

Intensity identification and single-seed estimates for the future pair moment bound.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false

namespace Auxiliary64

abbrev Site := Fin 6 → ℤ
abbrev Sample := (Bond → Bool) × (Bond → Bool)

open Auxiliary59

theorem measurable_single (A : Finset Site) :
    Measurable (fun q : Sample => ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a) := by
  classical
  apply Measurable.of_mem
  intro v
  simp only [Set.mem_iUnion, exists_prop]
  apply measurableSet_setOfPred.mp
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter
    (Measurable.setOf ((measurable_set_mem v).comp
      ((Bridge.measurable_cluster a).comp (measurable_seedConfig A))))

theorem eq_of_flowTime_eq {L : ℕ} (hL : 1 ≤ L)
    (hmean : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → volumeBiasedReal L b (finLift (attachRate L b 1)) = 1)
    {a b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (ha : 0 < flowTime L a) (ht : flowTime L a = flowTime L b) : a = b := by
  have bij := Auxiliary2967.chi_bijection_from_mean hL hmean
  have hχa : 0 < chiReal L a :=
    zero_lt_one.trans ((Real.log_pos_iff (by exact ENNReal.toReal_nonneg)).mp ha)
  have hfin : susceptibility L a ≠ ⊤ := by
    intro h
    simp [chiReal_coe, h] at hχa
  have hac : (a : ℝ≥0∞) < criticalIntensity L := by
    by_contra! h
    let y := max 1 (chiReal L a + 1)
    have hym : y ∈ chiReal L '' {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L} :=
      bij.2.1.symm ▸ (le_max_left 1 (chiReal L a + 1))
    obtain ⟨x, hx, hxy⟩ := hym
    have hxa : x.toNNReal ≤ a := ENNReal.coe_le_coe.mp (hx.2.le.trans h)
    have hle : chiReal L x ≤ chiReal L a := by
      simpa only [chiReal, Real.toNNReal_coe] using ENNReal.toReal_mono hfin (susceptibility_mono L hxa)
    exact (lt_of_lt_of_le (lt_add_one (chiReal L a)) (le_max_right 1 _)).not_ge (hxy.ge.trans hle)
  have ha' : ENNReal.ofReal (a : ℝ) < criticalIntensity L := by simpa using hac
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  exact NNReal.coe_injective (bij.1.injOn ⟨a.coe_nonneg, ha'⟩ ⟨b.coe_nonneg, hb'⟩
    (Real.log_injOn_pos hχa (chiReal_pos hb') ht))

theorem mark_zero_eq_seedSpatialMoment (L : ℕ) (b c : ℝ≥0)
    {A : Finset (Fin 6 → ℤ)} (hA : A.Nonempty) :
    susceptibility L b /
        (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ 0) *
      ∫⁻ q : (Bond → Bool) × (Bond → Bool),
        ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞) ^ (0 + 1)
          ∂(percolationMeasure L c).prod (percolationMeasure L (c - b)) =
      seedSpatialMoment L b c 0 A := by
  simpa only [pow_zero, mul_one, zero_add, pow_one, Pi.one_apply, Auxiliary52.posOp, Auxiliary52.seedLaw,
    Auxiliary52.mass, Auxiliary52.later] using Auxiliary52.posOp_one L b c hA

theorem mark_zero_eq_seedSpatialMoment_all (L : ℕ) (b c : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) :
    susceptibility L b /
        (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ 0) *
      ∫⁻ q : (Bond → Bool) × (Bond → Bool),
        ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞) ^ (0 + 1)
          ∂(percolationMeasure L c).prod (percolationMeasure L (c - b)) =
      seedSpatialMoment L b c 0 A := by
  by_cases hA : A.Nonempty
  · exact mark_zero_eq_seedSpatialMoment L b c hA
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simp [seedSpatialMoment]

theorem seed_zero_real_le {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0}
    (hbc : b ≤ c) (hc : (c : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} (hA : A.Nonempty) :
    (seedSpatialMoment L b c 0 A).toReal ≤
      chiReal L b / chiReal L c + chiReal L b * ((c : ℝ) - b) := by
  have hb : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hbc).trans_lt hc
  have hχb : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  have hχc : 0 < chiReal L c := chiReal_pos (by simpa using hc)
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  let X : ℝ≥0∞ := ∑' v : Site, futureJoinProb L b c A v
  have hXle : X ≤ (A.card : ℝ≥0∞) +
      ENNReal.ofReal (((c - b : ℝ≥0) : ℝ)) *
        ((A.card : ℝ≥0∞) * susceptibility L c) := by
    change (∑' v : Site, futureJoinProb L b c A v) ≤ _
    rw [Auxiliary57.tsum_futureJoinProb_eq_card_add_exterior]
    have hext :=
      (Auxiliary57.exterior_total_le_attachMoment L c (c - b) A).trans
        (mul_le_mul_right (Auxiliary49.attachMoment_one_le hL c A) _)
    simpa only [ENNReal.ofReal_coe_nnreal, add_comm] using
      (add_le_add_left hext (A.card : ℝ≥0∞))
  have hXfin : X ≠ ⊤ := by
    have hχ := susceptibility_lt_top hc
    exact (lt_of_le_of_lt hXle (by finiteness)).ne
  have hR : (A.card : ℝ≥0∞) +
      ENNReal.ofReal (((c - b : ℝ≥0) : ℝ)) *
        ((A.card : ℝ≥0∞) * susceptibility L c) ≠ ⊤ := by
    have hχ := susceptibility_lt_top hc
    finiteness
  have hXreal := ENNReal.toReal_mono hR hXle
  have hprod : ENNReal.ofReal (((c - b : ℝ≥0) : ℝ)) *
      ((A.card : ℝ≥0∞) * susceptibility L c) ≠ ⊤ := by
    have hχ := susceptibility_lt_top hc
    finiteness
  rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) hprod,
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hXreal
  simp only [ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (NNReal.coe_nonneg (c - b))] at hXreal
  rw [← chiReal_coe L c, NNReal.coe_sub hbc] at hXreal
  have hD : (seedSpatialMoment L b c 0 A).toReal =
      chiReal L b * X.toReal / (chiReal L c * A.card) := by
    rw [Auxiliary57.seedSpatialMoment_zero_eq_ratio_tsum L b c A hA]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_natCast, chiReal_coe]
    field_simp
    rfl
  rw [hD]
  apply (div_le_iff₀ (mul_pos hχc hn)).2
  have hmul := mul_le_mul_of_nonneg_left hXreal hχb.le
  calc
    chiReal L b * X.toReal ≤ chiReal L b *
        ((A.card : ℝ) + ((c : ℝ) - b) * ((A.card : ℝ) * chiReal L c)) := hmul
    _ = (chiReal L b / chiReal L c + chiReal L b * ((c : ℝ) - b)) *
        (chiReal L c * A.card) := by field_simp

theorem seed_zero_lt_top {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0}
    (hbc : b ≤ c) (hc : (c : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} (hA : A.Nonempty) :
    seedSpatialMoment L b c 0 A < ⊤ := by
  have hb : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hbc).trans_lt hc
  have hsum : (∑' v : Site, futureJoinProb L b c A v) < ⊤ := by
    rw [Auxiliary57.tsum_futureJoinProb_eq_card_add_exterior]
    have h := (Auxiliary57.exterior_total_le_attachMoment L c (c - b) A).trans
      (mul_le_mul_right (Auxiliary49.attachMoment_one_le hL c A) _)
    have hχ := susceptibility_lt_top hc
    have hle : (A.card : ℝ≥0∞) +
        (∫⁻ ω, ∑' C : clustersOff A ω,
          ((C : Set Site).encard : ℝ≥0∞) *
            ENNReal.ofReal (1 - Real.exp (-(((c - b : ℝ≥0) : ℝ) *
              (mergeRate L A C).toReal))) ∂percolationMeasure L c) ≤
        (A.card : ℝ≥0∞) + ((c - b : ℝ≥0) : ℝ≥0∞) *
          ((A.card : ℝ≥0∞) * susceptibility L c) := by
      simpa only [add_comm] using (add_le_add_left h (A.card : ℝ≥0∞))
    exact lt_of_le_of_lt hle (by finiteness)
  have hχb := susceptibility_lt_top hb
  have hχc := susceptibility_lt_top hc
  have hχc0 := (zero_lt_one.trans_le (one_le_susceptibility L c)).ne'
  have hn : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  rw [Auxiliary57.seedSpatialMoment_zero_eq_ratio_tsum L b c A hA]
  finiteness

theorem lintegral_power_square {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ≥0∞) (hX : Measurable X) (i : ℕ) :
    (∫⁻ q, X q ^ (i + 1) ∂μ) ^ 2 ≤
      (∫⁻ q, X q ∂μ) * (∫⁻ q, X q ^ (2 * i + 1) ∂μ) := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    hX.aemeasurable (hX.pow_const (2 * i + 1) |>.aemeasurable)
    (p := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hpoint (q : Ω) : X q ^ (1 / 2 : ℝ) *
      (X q ^ (2 * i + 1)) ^ (1 / 2 : ℝ) = X q ^ (i + 1) := by
    calc
      _ = X q ^ (1 / 2 : ℝ) *
          X q ^ (((2 * i + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by
            rw [← ENNReal.rpow_natCast, ENNReal.rpow_mul]
      _ = X q ^ ((1 / 2 : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by
            exact (ENNReal.rpow_add_of_nonneg (x := X q) (1 / 2)
              (((2 * i + 1 : ℕ) : ℝ) * (1 / 2)) (by norm_num) (by positivity)).symm
      _ = _ := by
            have hexp : (1 / 2 : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) =
                ((i + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [hexp, ENNReal.rpow_natCast]
  simp_rw [hpoint] at h
  have hs := pow_le_pow_left₀ bot_le h 2
  have hpow (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    calc
      _ = (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
            exact (ENNReal.rpow_natCast (x ^ (1 / 2 : ℝ)) 2).symm
      _ = x ^ ((1 / 2 : ℝ) * 2) := by rw [ENNReal.rpow_mul]
      _ = x := by norm_num
  calc
    _ ≤ ((∫⁻ q, X q ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ q, X q ^ (2 * i + 1) ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := hs
    _ = _ := by rw [mul_pow, hpow, hpow]

theorem scaled_power_square (a z m₀ mᵢ m₂ : ℝ≥0∞) (i : ℕ)
    (hm : mᵢ ^ 2 ≤ m₀ * m₂) :
    ((a / z ^ i) * mᵢ) ^ 2 ≤
      (a * m₀) * ((a / z ^ (2 * i)) * m₂) := by
  calc
    _ = (a / z ^ i) ^ 2 * mᵢ ^ 2 := mul_pow _ _ _
    _ ≤ (a / z ^ i) ^ 2 * (m₀ * m₂) := mul_le_mul_right hm _
    _ = _ := by
      have hz : ((z ^ i)⁻¹) ^ 2 = (z ^ (i * 2))⁻¹ := by
        calc
          _ = ((z ^ i)⁻¹) ^ (2 : ℝ) :=
            (ENNReal.rpow_natCast _ 2).symm
          _ = ((z ^ i) ^ (2 : ℝ))⁻¹ := ENNReal.inv_rpow _ _
          _ = ((z ^ i) ^ 2)⁻¹ := congrArg Inv.inv (ENNReal.rpow_natCast _ 2)
          _ = _ := by rw [pow_mul]
      rw [div_eq_mul_inv, mul_pow, hz, Nat.mul_comm 2 i]
      simp only [div_eq_mul_inv, sq]
      ac_rfl

theorem seed_mark_square (L : ℕ) (b c : ℝ≥0)
    (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (i : ℕ) (A : Finset Site) :
    let later := fun (q : Sample) =>
      ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
    let U := fun (k : ℕ) =>
      susceptibility L b /
        (susceptibility L c * (A.card : ℝ≥0∞) *
          ENNReal.ofReal (zetaReal L c) ^ k) *
        ∫⁻ q, ((later q).encard : ℝ≥0∞) ^ (k + 1) ∂
          (percolationMeasure L c).prod (percolationMeasure L (c - b))
    (U i) ^ 2 ≤ U 0 * U (2 * i) := by
  intro later U
  let μ := (percolationMeasure L c).prod (percolationMeasure L (c - b))
  let X : Sample → ℝ≥0∞ := fun q => ((later q).encard : ℝ≥0∞)
  have hX : Measurable X :=
    Bridge.measurable_coe_encard.comp (measurable_single A)
  have hm := lintegral_power_square μ X hX i
  let a : ℝ≥0∞ := susceptibility L b /
    (susceptibility L c * (A.card : ℝ≥0∞))
  let z : ℝ≥0∞ := ENNReal.ofReal (zetaReal L c)
  have hχ : susceptibility L c ≠ ⊤ := (susceptibility_lt_top hc).ne
  have hbase : susceptibility L c * (A.card : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hz (k : ℕ) : z ^ k ≠ ⊤ := by
    have : z ≠ ⊤ := ENNReal.ofReal_ne_top
    finiteness
  have hcoef (k : ℕ) :
      susceptibility L b /
        (susceptibility L c * (A.card : ℝ≥0∞) * z ^ k) = a / z ^ k := by
    dsimp [a]
    simp only [div_eq_mul_inv]
    have hmul : (susceptibility L c * (A.card : ℝ≥0∞) * z ^ k)⁻¹ =
        (susceptibility L c * (A.card : ℝ≥0∞))⁻¹ * (z ^ k)⁻¹ := by
      exact ENNReal.mul_inv (a := susceptibility L c * (A.card : ℝ≥0∞))
        (b := z ^ k) (Or.inr (hz k)) (Or.inl hbase)
    rw [hmul]
    ac_rfl
  change (susceptibility L b /
      (susceptibility L c * (A.card : ℝ≥0∞) * z ^ i) *
      ∫⁻ q, X q ^ (i + 1) ∂μ) ^ 2 ≤
    (susceptibility L b /
      (susceptibility L c * (A.card : ℝ≥0∞) * z ^ 0) *
      ∫⁻ q, X q ^ (0 + 1) ∂μ) *
    (susceptibility L b /
      (susceptibility L c * (A.card : ℝ≥0∞) * z ^ (2 * i)) *
      ∫⁻ q, X q ^ (2 * i + 1) ∂μ)
  rw [hcoef i, hcoef 0, hcoef (2 * i)]
  simpa only [pow_zero, div_one, zero_add, pow_one] using
    scaled_power_square a z (∫⁻ q, X q ∂μ)
      (∫⁻ q, X q ^ (i + 1) ∂μ)
      (∫⁻ q, X q ^ (2 * i + 1) ∂μ) i hm

theorem volumeBiased_mul_le_const (L : ℕ) (b : ℝ≥0)
    (f g : Set Site → ℝ≥0∞) (hf : Measurable f)
    (C : ℝ≥0∞) (hg : ∀ K, g K ≤ C) :
    volumeBiased L b (fun K => g K * f K) ≤ C * volumeBiased L b f := by
  unfold volumeBiased
  have hmf : Measurable fun ω : Bond → Bool =>
      ((cluster ω 0).encard : ℝ≥0∞) * f (cluster ω 0) :=
    (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).mul
      (hf.comp (Bridge.measurable_cluster 0))
  have hpoint (ω : Bond → Bool) :
      ((cluster ω 0).encard : ℝ≥0∞) *
          (g (cluster ω 0) * f (cluster ω 0)) ≤
        C * (((cluster ω 0).encard : ℝ≥0∞) * f (cluster ω 0)) := by
    have hc := mul_le_mul_left (hg (cluster ω 0)) (f (cluster ω 0))
    calc
      _ ≤ ((cluster ω 0).encard : ℝ≥0∞) *
          (C * f (cluster ω 0)) := mul_le_mul_right hc _
      _ = _ := by ac_rfl
  calc
    _ ≤ (∫⁻ ω, C * (((cluster ω 0).encard : ℝ≥0∞) *
          f (cluster ω 0)) ∂percolationMeasure L b) /
          susceptibility L b := by
            simp only [div_eq_mul_inv]
            exact mul_le_mul_left (lintegral_mono hpoint) _
    _ = C * ((∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
          f (cluster ω 0) ∂percolationMeasure L b) /
          susceptibility L b) := by
            rw [lintegral_const_mul C hmf]
            simp only [div_eq_mul_inv]
            ac_rfl

end Auxiliary64

end Z6

end
