module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
import Z6.Assembly.StoppedScaleWindow
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.MarkedAttachmentRowTraceBoundAux
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Three bounds for the mixed-return rows

The spatial estimates use scaled Young inequalities with the two translation majorants. The
earlier-rate estimate uses the same rows.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary2475

theorem mixedRowConvolutionHasSum {f g : (Fin 6 → ℤ) → ℝ}
    (hf : Summable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hg₀ : ∀ x, 0 ≤ g x) {B : ℝ} (hg : ∀ x, g x ≤ B) (x : Fin 6 → ℤ) :
    HasSum (fun y => f y * g (x-y)) (∑' y, f y * g (x-y)) :=
  (Summable.of_nonneg_of_le (fun y => mul_nonneg (hf₀ y) (hg₀ (x-y)))
    (fun y => mul_le_mul_of_nonneg_left (hg (x-y)) (hf₀ y)) (hf.mul_right B)).hasSum

theorem mixedRowYoung {L : ℕ} {β : ℝ≥0}
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hexp : 1 + r.toReal⁻¹ = p.toReal⁻¹ + q.toReal⁻¹)
    {f g : (Fin 6 → ℤ) → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hf : scaledNorm L β p f ≤ ENNReal.ofReal A)
    (hg : scaledNorm L β q g ≤ ENNReal.ofReal B) :
    scaledNorm L β r (fun x => ∑' y, f y * g (x-y)) ≤ ENNReal.ofReal (A * B) := by
  rw [ENNReal.ofReal_mul hA]
  have hinv {s : ℝ≥0∞} (hs : 1 ≤ s) : s⁻¹ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.2 hs)
  have hexp' : 1 + r⁻¹ = p⁻¹ + q⁻¹ := by
    apply (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hinv hr⟩)
      (ENNReal.add_ne_top.mpr ⟨hinv hp, hinv hq⟩)).mp
    rwa [ENNReal.toReal_add ENNReal.one_ne_top (hinv hr),
      ENNReal.toReal_add (hinv hp) (hinv hq), ENNReal.toReal_one, ENNReal.toReal_inv,
      ENNReal.toReal_inv, ENNReal.toReal_inv]
  exact (scaledNorm_convolution_le L β hp hq hr hexp' f g).trans (mul_le_mul' hf hg)

theorem mixedRowIncomingTest {L : ℕ} (hL : 1 ≤ L) {b β : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) {v : ℝ} (hv : 0 ≤ v) (hv₁ : v ≤ 1) :
    let g (x : Fin 6 → ℤ) := v * ∑' y, interaction L y * markedKernel L b (x-y)
    (∀ x, 0 ≤ g x ∧ g x ≤ v) ∧
    scaledNorm L β 1 g = ENNReal.ofReal v ∧
    ((∑' x, ENNReal.ofReal (g x)) + eLpNorm g 2 Measure.count +
      (∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * g x))) ≤ 3 := by
  intro g
  obtain ⟨hqsum, hqmass⟩ := Auxiliary75.marked_mass hb
  have hq₀ (x : Fin 6 → ℤ) : 0 ≤ markedKernel L b x :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hq₁ (x : Fin 6 → ℤ) : markedKernel L b x ≤ 1 :=
    hqmass ▸ hqsum.le_tsum x (fun z _ => hq₀ z)
  have hsum (x : Fin 6 → ℤ) := mixedRowConvolutionHasSum (Bridge.summable_interaction L)
    (Bridge.interaction_nonneg L) hq₀ hq₁ x
  have hg (x : Fin 6 → ℤ) : 0 ≤ g x ∧ g x ≤ v := by
    refine ⟨mul_nonneg hv (tsum_nonneg fun y => mul_nonneg
      (Bridge.interaction_nonneg L y) (hq₀ _)), ?_⟩
    calc
      g x ≤ v * ∑' y, interaction L y := by
        exact mul_le_mul_of_nonneg_left ((hsum x).summable.tsum_le_tsum
          (fun y => mul_le_of_le_one_right (Bridge.interaction_nonneg L y) (hq₁ _))
          (Bridge.summable_interaction L)) hv
      _ = v := by rw [Auxiliary269.tsum_interaction_eq_one hL, mul_one]
  have hgform (x : Fin 6 → ℤ) : ENNReal.ofReal (g x) =
      ENNReal.ofReal v * ∑' y, ENNReal.ofReal (interaction L y) *
        ENNReal.ofReal (markedKernel L b (x-y)) := by
    rw [ENNReal.ofReal_mul hv,
      ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (Bridge.interaction_nonneg L y)
        (hq₀ _)) (hsum x).summable]
    simp only [ENNReal.ofReal_mul (Bridge.interaction_nonneg L _)]
  have hshift (y : Fin 6 → ℤ) :
      (∑' x, ENNReal.ofReal (markedKernel L b (x-y))) = 1 := by
    rw [show (∑' x, ENNReal.ofReal (markedKernel L b (x-y))) =
        ∑' x, ENNReal.ofReal (markedKernel L b x) from (Equiv.subRight y).tsum_eq (fun x => ENNReal.ofReal (markedKernel L b x)),
      ← ENNReal.ofReal_tsum_of_nonneg hq₀ hqsum, hqmass, ENNReal.ofReal_one]
  have hmass : ∑' x, ENNReal.ofReal (g x) = ENNReal.ofReal v := by
    simp_rw [hgform]
    rw [ENNReal.tsum_mul_left, tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, hshift, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one, mul_one]
  have hsquares : eLpNorm g 2 Measure.count ^ 2 = ∑' x, ENNReal.ofReal (g x) ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := Measure.count) (p := (2 : ℝ≥0))
      (by norm_num) (measurable_of_countable g).aestronglyMeasurable
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two, lintegral_count,
      Real.eNorm_eq_ofReal (hg _).1] using h
  have hv' : ENNReal.ofReal v ≤ 1 := ENNReal.ofReal_le_one.mpr hv₁
  have htwo : eLpNorm g 2 Measure.count ≤ 1 := by
    by_contra! h
    have hlt := ENNReal.one_lt_rpow h (by norm_num : (0 : ℝ) < 2)
    rw [ENNReal.rpow_two, hsquares] at hlt
    apply not_lt_of_ge _ hlt
    refine le_trans (tsum_le_tsum fun x => ?_) (hmass.trans_le hv')
    rw [pow_two]
    exact mul_le_of_le_one_right' ((ENNReal.ofReal_le_ofReal (hg x).2).trans hv')
  have hpair : (∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * g x)) ≤ ENNReal.ofReal v := by
    calc
      _ ≤ ∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * v) :=
        tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hg x).2 (normalizedTwoPoint_nonneg L β x))
      _ = ENNReal.ofReal v := by
        simp_rw [ENNReal.ofReal_mul (normalizedTwoPoint_nonneg L β _)]
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L β)
          (summable_normalizedTwoPoint hβ), tsum_normalizedTwoPoint hβ, ENNReal.ofReal_one, one_mul]
  refine ⟨hg, ?_, ?_⟩
  · simp only [scaledNorm, ENNReal.toReal_one, inv_one, sub_self, mul_zero, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
    rw [eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable g).aestronglyMeasurable,
      lintegral_count]
    simpa only [Real.eNorm_eq_ofReal (hg _).1] using hmass
  · rw [hmass, show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num]
    exact add_le_add (add_le_add hv' htwo) (hpair.trans hv')

theorem mixedRowShiftedExponent {d V e q p : ℝ} (hd : 0 < d) (hdV : d ≤ V)
    (hV : V ≤ 1) (he : 0 < e) (hq : 3 < q) (hqe : q - 3 ≤ e) (_hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    V ^ (1 - q / 2 * p) ≤ d ^ (-e) * V ^ (1 - 3 / 2 * p) := by
  have hV₀ := hd.trans_le hdV
  have ht : (q - 3) / 2 * p ≤ e :=
    ((mul_le_of_le_one_right (by linarith : 0 ≤ (q - 3) / 2) hp₁)).trans (by linarith)
  rw [show 1 - q / 2 * p = -((q - 3) / 2 * p) + (1 - 3 / 2 * p) by ring, Real.rpow_add hV₀]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hV₀.le _)
  exact (Real.rpow_le_rpow_of_exponent_ge hV₀ hV (neg_le_neg ht)).trans
    (Real.rpow_le_rpow_of_nonpos hd hdV (by linarith))

theorem mixedRowIncomingExponent {d v e q : ℝ} (hd : 0 < d)
    (hdv : d ^ (48 : ℝ) ≤ v) (hv₁ : v ≤ 1) (hq : 3 < q) (hqe : 48 * (q - 3) ≤ e) :
    v ^ (3 / (q / 2) - 2) ≤ d ^ (-e) := by
  have hz : 0 < d ^ (48 : ℝ) := Real.rpow_pos_of_pos hd _
  have hq₀ : 0 < q / 2 := by linarith
  have hb : 3 / (q / 2) ≤ 2 := (div_le_iff₀ hq₀).2 (by linarith)
  have hε : -(q - 3) ≤ 3 / (q / 2) - 2 := by
    have hg : 0 ≤ (q - 2) * (q - 3) := mul_nonneg (by linarith) (by linarith)
    apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ hq₀).2
    nlinarith only [hg]
  calc
    _ ≤ (d ^ (48 : ℝ)) ^ (3 / (q / 2) - 2) :=
      Real.rpow_le_rpow_of_nonpos hz hdv (by linarith)
    _ ≤ d ^ (-e) := by
      rw [← Real.rpow_mul hd.le]
      have hd₁ : d ≤ 1 := by
        rcases (Real.rpow_le_one_iff_of_pos hd).mp (hdv.trans hv₁) with h | h
        · norm_num at h
        · exact h.1
      exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith)

theorem mixedRowEarlierAbsorb {R : ℝ≥0∞} {C B c d G u e ε : ℝ}
    (hC : 0 < C) (hB : 0 < B) (hc : 0 < c) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hu : d ^ (48 : ℝ) ≤ u) (hG : c * d ^ (0.287 : ℝ) ≤ G)
    (he : 0 ≤ e) (hε : 2 * e ≤ ε)
    (hR : R ≤ ENNReal.ofReal (C * d ^ (-e) * G * u) *
      ENNReal.ofReal (B * d ^ (-e)) + ENNReal.ofReal (C * d ^ (50 : ℝ))) :
    R ≤ ENNReal.ofReal ((C * B + C / c) * d ^ (-ε) * G * u) := by
  have hu₀ := (Real.rpow_pos_of_pos hd (48 : ℝ)).trans_le hu
  have hG₀ := (mul_pos hc (Real.rpow_pos_of_pos hd (0.287 : ℝ))).trans_le hG
  have hmain : d ^ (-e) * d ^ (-e) ≤ d ^ (-ε) := by
    rw [← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith)
  have herr : c * d ^ (50 : ℝ) ≤ G * u := calc
    _ ≤ c * d ^ (0.287 + 48 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)) hc.le
    _ = (c * d ^ (0.287 : ℝ)) * d ^ (48 : ℝ) := by rw [Real.rpow_add hd, mul_assoc]
    _ ≤ _ := mul_le_mul hG hu (Real.rpow_nonneg hd.le _) hG₀.le
  have hdloss : 1 ≤ d ^ (-ε) := by
    rw [← Real.rpow_zero d]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith)
  refine hR.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (C * B) * (d ^ (-e) * d ^ (-e)) * (G * u) + (C / c) * (c * d ^ (50 : ℝ)) := by
      field_simp
    _ ≤ (C * B) * d ^ (-ε) * (G * u) + (C / c) * (G * u) :=
      add_le_add (by gcongr) (by gcongr)
    _ = (C * B * d ^ (-ε) + C / c) * (G * u) := by ring
    _ ≤ _ := by
      rw [mul_assoc ((C * B + C / c) * d ^ (-ε)) G u]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hG₀.le hu₀.le)
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right (div_nonneg hC.le hc.le) hdloss)

theorem mixedRowSpatialAbsorb {R : ℝ≥0∞} {C B d V q p e ε W : ℝ}
    (hC : 0 < C) (hB : 0 < B) (hd : 0 < d) (hdV : d ≤ V) (hV : V ≤ 1)
    (hW : 0 ≤ W) (he : 0 < e) (heε : 4 * e ≤ ε)
    (hq : 3 < q) (hqe : q - 3 ≤ e) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hR : R ≤ ENNReal.ofReal (C * d ^ (-e) * V ^ (1 - q / 2 * p)) *
      ENNReal.ofReal (B * d ^ (-(2 * e)) * W)) :
    R ≤ ENNReal.ofReal (C * B * d ^ (-ε) * V ^ (1 - 3 / 2 * p) * W) := by
  have hd₁ := hdV.trans hV
  have hV₀ := hd.trans_le hdV
  refine hR.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hprod : d ^ (-e) * d ^ (-(2 * e)) * d ^ (-e) ≤ d ^ (-ε) := by
    rw [← Real.rpow_add hd, ← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith)
  calc
    C * d ^ (-e) * V ^ (1 - q / 2 * p) * (B * d ^ (-(2 * e)) * W)
      ≤ C * d ^ (-e) * (d ^ (-e) * V ^ (1 - 3 / 2 * p)) * (B * d ^ (-(2 * e)) * W) := by
        gcongr
        exact mixedRowShiftedExponent hd hdV hV he hq hqe hp hp₁
    _ = C * B * (d ^ (-e) * d ^ (-(2 * e)) * d ^ (-e)) * V ^ (1 - 3 / 2 * p) * W := by ring
    _ ≤ _ := by gcongr

theorem mixedRowSpatialApply {L : ℕ} {β : ℝ≥0} {R : ℝ≥0∞}
    {f g : (Fin 6 → ℤ) → ℝ} {C A B d V q₀ e ε W B₀ : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hB : 0 < B) (hd : 0 < d) (hdV : d ≤ V) (hV₁ : V ≤ 1)
    (hW : 0 ≤ W) (hB₀ : 0 ≤ B₀) (he : 0 < e) (heε : 4 * e ≤ ε)
    (hq₀ : 3 < q₀) (hqe : q₀ - 3 ≤ e)
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hexp : 1 + r.toReal⁻¹ = p.toReal⁻¹ + q.toReal⁻¹)
    (hrinv : r.toReal⁻¹ ≤ 1)
    (hf : scaledNorm L β p f ≤ ENNReal.ofReal (A * d ^ (-(2 * e)) * W))
    (hg : scaledNorm L β q g ≤ ENNReal.ofReal (B * B₀))
    (hR : R ≤ ENNReal.ofReal (C * d ^ (-e) * V ^ (1 - q₀ / 2 * r.toReal⁻¹)) *
      scaledNorm L β r (fun x => ∑' y, f y * g (x-y))) :
    R ≤ ENNReal.ofReal (C * (A * B) * d ^ (-ε) * V ^ (1 - 3 / 2 * r.toReal⁻¹) * (W * B₀)) := by
  have hconv := mixedRowYoung hp hq hr hexp (by positivity) hf hg
  rw [show A * d ^ (-(2 * e)) * W * (B * B₀) =
    A * B * d ^ (-(2 * e)) * (W * B₀) by ring] at hconv
  exact mixedRowSpatialAbsorb hC (mul_pos hA hB) hd hdV hV₁ (mul_nonneg hW hB₀)
    he heε hq₀ hqe (by positivity) hrinv (hR.trans (mul_le_mul' le_rfl hconv))

theorem mixedRowMajorantLoss {d u A e : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hu : 0 < u) (hA : 0 < A) (he : 0 < e)
    (hlog : Real.log (1 / d) ^ 4 ≤ d ^ (-e)) :
    (A * Real.log (1 / d) ^ 4 * d ^ (-e / 8) / u ≤ A * d ^ (-(2 * e)) * u ^ (-1 : ℝ)) ∧
    (A * Real.log (1 / d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u ≤
      A * d ^ (-(2 * e)) * d ^ (7/100 : ℝ) * u ^ (-(1/2) : ℝ)) := by
  have hd' : d ^ (-e) * d ^ (-e / 8) ≤ d ^ (-(2 * e)) := by
    rw [← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith)
  have hd'' : d ^ (-e) ≤ d ^ (-(2 * e)) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith)
  constructor
  · rw [Real.rpow_neg_one, div_eq_mul_inv]
    calc
      A * Real.log (1 / d) ^ 4 * d ^ (-e / 8) * u⁻¹
        ≤ A * (d ^ (-e) * d ^ (-e / 8)) * u⁻¹ := by
          rw [mul_assoc A]
          gcongr
      _ ≤ _ := by gcongr
  · rw [Real.sqrt_eq_rpow, Real.rpow_neg hu.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog.trans hd'') hA.le)
        (Real.rpow_nonneg hd.le _)) (inv_nonneg.mpr (Real.rpow_nonneg hu.le _))

theorem mixedRowSpatialPair {L : ℕ} {β : ℝ≥0}
    {R : Fin 2 → ℝ≥0∞} {f : Fin 2 → (Fin 6 → ℤ) → ℝ} {g : (Fin 6 → ℤ) → ℝ}
    {C A B d V q₀ e ε u v h₁ : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hB : 0 < B) (hd : 0 < d) (hdV : d ≤ V) (hV₁ : V ≤ 1)
    (hu : 0 < u) (hv : 0 ≤ v) (hh₁ : 0 < h₁) (he : 0 < e) (heε : 4 * e ≤ ε)
    (hq₀ : 3 < q₀) (hq₄ : q₀ ≤ 4) (hqe : q₀ - 3 ≤ e)
    (hf₀ : scaledNorm L β 3 (f 0) ≤ ENNReal.ofReal (A * d ^ (-(2 * e)) * u ^ (-1 : ℝ)))
    (hf₁ : scaledNorm L β 2 (f 1) ≤
      ENNReal.ofReal (A * d ^ (-(2 * e)) * (h₁ * u ^ (-(1/2) : ℝ))))
    (hg₃ : scaledNorm L β (ENNReal.ofReal (3/2 : ℝ)) g ≤ ENNReal.ofReal B)
    (hg₁ : scaledNorm L β 1 g ≤ ENNReal.ofReal (B * v))
    (hR : ∀ j r, ENNReal.ofReal (q₀ / 2) ≤ r →
      R j ≤ ENNReal.ofReal (C * d ^ (-e) * V ^ (1 - q₀ / 2 * r.toReal⁻¹)) *
        scaledNorm L β r (fun x => ∑' y, f j y * g (x-y))) :
    ∀ j, let a := twoSourceExponent j
      let h := if j = 0 then 1 else h₁
      R j ≤ ENNReal.ofReal (C * (A * B) * d ^ (-ε) * h * V ^ ((1+a)/2) * u ^ (-a)) ∧
      R j ≤ ENNReal.ofReal (C * (A * B) * d ^ (-ε) * h * V ^ (a/2) * u ^ (-a) * v) := by
  have h₂ : ENNReal.ofReal (q₀ / 2) ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h₃ : ENNReal.ofReal (q₀ / 2) ≤ 3 := h₂.trans (by norm_num)
  have h₆ : ENNReal.ofReal (q₀ / 2) ≤ 6 := h₂.trans (by norm_num)
  have h32 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3/2 : ℝ) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hg₃' : scaledNorm L β (ENNReal.ofReal (3/2 : ℝ)) g ≤ ENNReal.ofReal (B * 1) := by
    simpa only [mul_one] using hg₃
  rw [Fin.forall_fin_two]
  constructor
  · constructor
    · have hr := mixedRowSpatialApply hC hA hB hd hdV hV₁ (Real.rpow_nonneg hu.le (-1 : ℝ))
        zero_le_one he heε hq₀ hqe (p := 3) (r := ⊤) (by norm_num) h32 le_top
        (by norm_num [ENNReal.toReal_ofReal]) (by simp) hf₀ hg₃' (hR 0 ⊤ le_top)
      simpa [twoSourceExponent] using hr
    · have hr := mixedRowSpatialApply hC hA hB hd hdV hV₁ (Real.rpow_nonneg hu.le (-1 : ℝ))
        hv he heε hq₀ hqe (p := 3) (r := 3) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) hf₀ hg₁ (hR 0 3 h₃)
      rw [← mul_assoc] at hr
      convert hr using 2
      norm_num [twoSourceExponent, ENNReal.toReal_ofNat]
  · constructor
    · have hr := mixedRowSpatialApply hC hA hB hd hdV hV₁
        (mul_nonneg hh₁.le (Real.rpow_nonneg hu.le _)) zero_le_one he heε hq₀ hqe
        (p := 2) (r := 6) (by norm_num) h32 (by norm_num)
        (by norm_num [ENNReal.toReal_ofReal]) (by norm_num) hf₁ hg₃' (hR 1 6 h₆)
      convert hr using 2
      norm_num [twoSourceExponent, ENNReal.toReal_ofNat]
      ring
    · have hr := mixedRowSpatialApply hC hA hB hd hdV hV₁
        (mul_nonneg hh₁.le (Real.rpow_nonneg hu.le _)) hv he heε hq₀ hqe
        (p := 2) (r := 2) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) hf₁ hg₁ (hR 1 2 h₂)
      convert hr using 2
      norm_num [twoSourceExponent, ENNReal.toReal_ofNat]
      ring

theorem mixedRowScaleWindow (e δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (he : 0 < e) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ L ≥ N, 1 ≤ L ∧ ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
      let d := flowLambda L β
      0 < d ∧ d ≤ 1 / 3 ∧ d ≤ flowV L β ∧ c * d ^ (0.287 : ℝ) ≤ flowG L β ∧
        Real.log (1 / d) ^ 4 ≤ d ^ (-e) := by
  obtain ⟨c, hc, Ct, hCt, _, _, _, _, N₁, hwindow⟩ :=
    stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, Real.log (1 / d) ^ 4 ≤ d ^ (-e) := by
    have h := tendsto_inv_nhdsGT_zero.eventually (Auxiliary352.log_loss 1 one_pos he)
    filter_upwards [h, self_mem_nhdsWithin] with d hd hd₀
    simpa only [Function.comp_apply, one_mul, one_div, Real.inv_rpow
      (show 0 ≤ d from (show 0 < d from hd₀).le), Real.rpow_neg
      (show 0 ≤ d from (show 0 < d from hd₀).le)] using hd
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, d ≤ 1 / 3 ∧ d ^ (0.213 : ℝ) ≤ c / 2 := by
    have hlim : Tendsto (fun d : ℝ => d ^ (0.213 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (show (0.213 : ℝ) ≠ 0 by norm_num)] using
        (Real.continuousAt_rpow_const 0 (0.213 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h₁ : ∀ᶠ d : ℝ in 𝓝[>] 0, d ≤ 1 / 3 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num))
    exact h₁.and (hlim.eventually (ge_mem_nhds (by positivity)))
  obtain ⟨t, ht, hts⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (hsmall.and hlog)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Auxiliary603.tendsto_entryS0.eventually_gt_atTop (Ct / t))
  refine ⟨c, hc, N₁ + N₂ + 1, fun L hL => ⟨by omega, ?_⟩⟩
  intro T hhist β hβ htime hT
  have ht' : entryS0 L / 2 ≤ flowTime L β := by
    have : 0 ≤ entryS0 L := by unfold entryS0; positivity
    linarith
  obtain ⟨hb, _, hCt', hG, hBV, _⟩ := (hwindow L (by omega) T hhist).2.2 β hβ ht' hT
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  intro d
  have hd : 0 < d := flowLambda_pos (by omega) (by linarith) hb'
  have hd' : d < t := by
    have hs : Ct / t < Ct / d :=
      (hN₂ L (by omega)).trans_le (htime.trans hCt')
    by_contra! hbad
    exact hs.not_ge (div_le_div_of_nonneg_left hCt.le ht hbad)
  obtain ⟨⟨hd₃, hpow⟩, hlogs⟩ := hts ⟨hd, hd'⟩
  refine ⟨hd, hd₃, ?_, hG, hlogs⟩
  have hG₀ : 0 < flowG L β := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hG
  have hroot : d ^ (1/2 : ℝ) ≤ (β : ℝ) * flowG L β := calc
    _ = d ^ (0.213 : ℝ) * d ^ (0.287 : ℝ) := by
      rw [← Real.rpow_add hd]
      norm_num
    _ ≤ (c / 2) * d ^ (0.287 : ℝ) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (1/2 : ℝ) * (c * d ^ (0.287 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul hb hG (by positivity) β.2
  calc
    d = (d ^ (1/2 : ℝ)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num
    _ ≤ ((β : ℝ) * flowG L β) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hd.le _) hroot 2
    _ ≤ flowV L β := by simpa [mul_pow] using hBV

end Z6.Auxiliary2475
