module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux

/-!
# Rare shapes in the last-visit estimate

ana:rare-part
-/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1021

private abbrev Site := Fin 6 → ℤ

private theorem loss_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (A C : Finset Site) :
    ENNReal.ofReal (contactLoss L β 1 A C) ≤
      (∑' v, ENNReal.ofReal (attachWeight L A v) *
        (offMoment L β A 1 v - offMoment L β (A ∪ C) 1 v)) /
        ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A.card) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  simp only [contactLoss, Nat.sub_self, pow_zero, mul_one, volumeMoment_one, ← chiReal_coe]
  refine (ENNReal.ofReal_div_le (by positivity)).trans (ENNReal.div_le_div_right ?_ _)
  unfold contactLossNum
  by_cases hs : Summable fun v => attachWeight L A v *
      ((offMoment L β A 1 v).toReal - (offMoment L β (A ∪ C) 1 v).toReal)
  · have hnn : ∀ v, 0 ≤ attachWeight L A v *
        ((offMoment L β A 1 v).toReal - (offMoment L β (A ∪ C) 1 v).toReal) := fun v =>
      mul_nonneg (Auxiliary227.attachWeight_nonneg L A v) (sub_nonneg.mpr
        (ENNReal.toReal_mono (Auxiliary47.offMoment_lt_top hβ A 1 v).ne
          (Auxiliary227.offMoment_anti Finset.subset_union_left 1 v)))
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hs]
    refine tsum_le_tsum fun v => ?_
    rw [ENNReal.ofReal_mul (Auxiliary227.attachWeight_nonneg L A v),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Auxiliary47.offMoment_lt_top hβ A 1 v).ne,
      ENNReal.ofReal_toReal (Auxiliary47.offMoment_lt_top hβ (A ∪ C) 1 v).ne]
  · rw [tsum_eq_zero_of_not_summable hs]
    simp

private theorem lift_le {f g : Finset Site → ℝ≥0∞} (h : ∀ A, f A ≤ g A) (K : Set Site) :
    finLift f K ≤ finLift g K := by
  unfold finLift
  split
  · exact h _
  · exact le_rfl

private theorem pair_le (L : ℕ) (β : ℝ≥0) (N : ℝ≥0∞) (d ν : ℝ) (hd : 0 < d)
    (u v : Set Site → Set Site → ℝ≥0∞)
    (h : ∀ A B, u A B ≤ ENNReal.ofReal (d ^ ν) * v A B) :
    let pair (F : Set Site → Set Site → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * F A B) / N
    pair v < ⊤ → (pair v).toReal ≤ 3 * d →
      pair u ≤ ENNReal.ofReal (3 * d ^ (1 + ν)) := by
  intro pair hv hvd
  calc
    pair u ≤ ENNReal.ofReal (d ^ ν) * pair v := by
      unfold pair rootBracket
      rw [← mul_div_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine ENNReal.div_le_div_right (lintegral_mono fun ω => ?_) _
      dsimp only
      rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
      refine ENNReal.div_le_div_right (tsum_le_tsum fun B => ?_) _
      rw [mul_left_comm]
      exact mul_le_mul_right (h _ _) _
    _ ≤ ENNReal.ofReal (d ^ ν) * ENNReal.ofReal (3 * d) :=
      mul_le_mul_right ((ENNReal.le_ofReal_iff_toReal_le hv.ne (by positivity)).2 hvd) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add hd, Real.rpow_one]
      congr 1
      ring

-- The range term of the window suffices since D_L ≤ χ at and after entry.
private theorem inv_chi_le {R χ G c Ca d : ℝ} (hR : 0 < R) (hχ : R ≤ χ)
    (hG : 0 < G) (hc : 0 < c) (ha : 0 < Ca) (hdG : c * d ≤ G)
    (hw : (R * G * χ)⁻¹ ≤ Ca * d) :
    χ⁻¹ ≤ Real.sqrt (Ca / c) * G := by
  have hp := hR.trans_le hχ
  have hb : (χ * G * χ)⁻¹ ≤ Ca / c * G := by
    calc
      _ ≤ (R * G * χ)⁻¹ := by gcongr
      _ ≤ Ca * d := hw
      _ = Ca / c * (c * d) := by field_simp
      _ ≤ _ := by gcongr
  have ht := mul_le_mul_of_nonneg_right hb hG.le
  rw [show (χ * G * χ)⁻¹ * G = (χ⁻¹) ^ 2 by field_simp] at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact ht.trans_eq (by ring)

private theorem sup_bound {G C C₀ c d ν : ℝ} (hG : 0 < G) (hc : 0 < c)
    (hC : 0 < C) (hd : 0 < d) (hd1 : d ≤ 1) (hν : 0 < ν)
    (hdG : c * d ≤ G) (hlarge : 3 * C₀ / c ^ 2 ≤ C) :
    C₀ / G * 3 ≤ C * G * d ^ (1 - ν) * d ^ (-3 : ℝ) := by
  rw [mul_assoc (C * G), ← Real.rpow_add hd]
  have hpow : (d ^ 2)⁻¹ ≤ d ^ (1 - ν + -3) := by
    rw [← Real.rpow_two, ← Real.rpow_neg hd.le]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ C * G))
  have h1 : 3 * C₀ ≤ C * c ^ 2 := (div_le_iff₀ (by positivity)).mp hlarge
  have h2 : (c * d) ^ 2 ≤ G ^ 2 := by gcongr
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg d), mul_le_mul_of_nonneg_left h2 hC.le]

private theorem interp {B d m : ℝ} (hB : 0 < B) (hd : 0 < d) (hm : 1 < m) :
    let p := m / (m - 1)
    (ENNReal.ofReal (B * d ^ (-3 : ℝ)) ^ (p - 1) * ENNReal.ofReal B) ^ (1 / p) =
      ENNReal.ofReal (B * d ^ (-3 / m)) := by
  intro p
  have hm' : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hp1 : 1 ≤ p := (le_div_iff₀ hm').mpr (by linarith)
  have hp : 0 < p := by linarith
  have he : (p - 1) * (1 / p) = 1 / m := by
    unfold p
    field_simp
    ring
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hp1),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by positivity), Real.mul_rpow hB.le (by positivity), mul_right_comm,
    show B ^ (p - 1) * B = B ^ p by
      rw [← Real.rpow_add_one hB.ne', sub_add_cancel],
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB.le,
    mul_one_div_cancel hp.ne', Real.rpow_one,
    ← Real.rpow_mul (by positivity : 0 ≤ d ^ (-3 : ℝ)), he,
    ← Real.rpow_mul hd.le, mul_one_div]

-- Young's inequality absorbs the centered attachment rate into its variance.
private theorem exit_real {x y D t a b G β : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (ht : 0 < t) (ht1 : t ≤ 1) (hxt : x * t ≤ y ^ 2)
    (ha : a ≤ b * G) (hb : 0 ≤ b) (hG : 0 < G) (hβ : β ≤ 2) (hD : 0 ≤ D) :
    x * (a + β * G * D) ≤ (b + 4) * G / t * (y ^ 2 + (D - 1) ^ 2) := by
  have hxt' : 0 ≤ x * t := by positivity
  have hsq : (x * t) ^ 2 ≤ y ^ 2 := by
    have hle := (mul_le_of_le_one_right hx ht1).trans hxy
    gcongr
  have hprod : x * t * D ≤ 2 * (y ^ 2 + (D - 1) ^ 2) := by
    nlinarith only [hxt, hsq, sq_nonneg (x * t - (D - 1)), sq_nonneg y, sq_nonneg (D - 1)]
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  have hβD : β * G * D ≤ 2 * G * D := by gcongr
  calc
    _ = x * t * (a + β * G * D) := by ring
    _ ≤ x * t * (b * G + 2 * G * D) := by gcongr
    _ = b * G * (x * t) + 2 * G * (x * t * D) := by ring
    _ ≤ b * G * (y ^ 2 + (D - 1) ^ 2) + 2 * G * (2 * (y ^ 2 + (D - 1) ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hxt.trans (le_add_of_nonneg_right (sq_nonneg _)))
        (by positivity)) (mul_le_mul_of_nonneg_left hprod (by positivity))
    _ = _ := by ring

private theorem exit_point {y : ℝ≥0∞} (hy : y ≠ ⊤)
    {D t a b G β : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (ha : a ≤ b * G)
    (hb : 0 ≤ b) (hG : 0 < G) (hβ : β ≤ 2) (hD : 0 ≤ D) :
    (if ENNReal.ofReal t < y then y else 0) * ENNReal.ofReal (a + β * G * D) ≤
      ENNReal.ofReal ((b + 4) * G / t) * (y ^ 2 + ENNReal.ofReal ((D - 1) ^ 2)) := by
  split
  · rename_i hl
    have hty : t ≤ y.toReal := (ENNReal.ofReal_le_iff_le_toReal hy).mp hl.le
    have hn := ENNReal.toReal_nonneg (a := y)
    have he := exit_real hn le_rfl ht ht1
      (show y.toReal * t ≤ y.toReal ^ 2 by rw [sq]; gcongr) ha hb hG hβ hD
    have hh := ENNReal.ofReal_le_ofReal he
    rw [ENNReal.ofReal_mul hn, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_pow hn,
      ENNReal.ofReal_toReal hy] at hh
    exact hh
  · simp

private theorem avg_pow {s : Finset Site} {e : Site → ℝ≥0∞} {x H U : ℝ≥0∞} {p : ℝ}
    (hp : 1 ≤ p) (hs : ∀ w ∈ s, x * e w ≤ U)
    (hmean : x * ((∑ w ∈ s, e w) / s.card) ≤ H) :
    (s.card : ℝ≥0∞)⁻¹ * (∑ w ∈ s, (x * e w) ^ p) ≤ U ^ (p - 1) * H := by
  calc
    _ ≤ (s.card : ℝ≥0∞)⁻¹ * ∑ w ∈ s, U ^ (p - 1) * (x * e w) := by
      refine mul_le_mul_right (Finset.sum_le_sum fun w hw => ?_) _
      have hp' := sub_nonneg.mpr hp
      have he : (x * e w) ^ p = (x * e w) ^ (p - 1) * (x * e w) := by
        conv_lhs => rw [← sub_add_cancel p 1, ENNReal.rpow_add_of_nonneg _ _ hp' zero_le_one,
          ENNReal.rpow_one]
      rw [he]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (hs w hw) hp') _
    _ = U ^ (p - 1) * (x * ((∑ w ∈ s, e w) / s.card)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul_right hmean _

-- Integrate the finite-shape power estimate. Only nonempty finite shapes
-- contribute, so neither measurability of the shape test nor a bound off
-- the carrier of the rooted law is needed.
private theorem rooted_pow {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F H : Set Site → ℝ≥0∞) (e : Finset Site → Site → ℝ≥0∞)
    {U : ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (hs : ∀ s : Finset Site, s.Nonempty →
      (∀ w ∈ s, F s * e s w ≤ U) ∧ F s * ((∑ w ∈ s, e s w) / s.card) ≤ H s) :
    (∫⁻ z, (F z.1 * finLift (fun s => e s z.2) z.1) ^ p ∂rootedLaw L β) ≤
      U ^ (p - 1) * volumeBiased L β H := by
  rw [lintegral_rootedLaw_eq_volumeBiased hβ, ← volumeBiased_const_mul hβ,
    volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ]
  refine ENNReal.div_le_div_right (tsum_le_tsum fun s => mul_le_mul_right ?_ _) _
  by_cases hne : s.Nonempty
  · refine mul_le_mul_right ?_ _
    dsimp only
    simp only [finLift_coe, Set.encard_coe_eq_coe_finsetCard]
    rw [Finset.tsum_subtype' s (fun w => (F s * e s w) ^ p)]
    exact avg_pow hp (hs s hne).1 (hs s hne).2
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

private theorem mean_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {d G b C ν : ℝ} (hd : 0 < d) (hG : 0 < G) (hb : 0 ≤ b) (hC : 2 * (b + 4) ≤ C)
    (f : Set Site → ℝ≥0∞) (hf : volumeBiased L β (fun s => f s ^ 2) ≤ ENNReal.ofReal d)
    (hv : eta1 L β ≤ ENNReal.ofReal d)
    (hD : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    volumeBiased L β (fun s => ENNReal.ofReal ((b + 4) * G / d ^ ν) *
      (f s ^ 2 + finLift (fun a => ENNReal.ofReal ((attachRate L β 1 a - 1) ^ 2)) s)) ≤
      ENNReal.ofReal (C * G * d ^ (1 - ν)) := by
  rw [eta1, hD] at hv
  rw [volumeBiased_const_mul hβ, Auxiliary415.volumeBiased_add hβ]
  refine (mul_le_mul_right (add_le_add hf hv) _).trans ?_
  rw [← ENNReal.ofReal_add hd.le hd.le, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = 2 * (b + 4) * G * d ^ (1 - ν) := by rw [Real.rpow_sub hd, Real.rpow_one]; ring
    _ ≤ _ := by gcongr

private theorem exit_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ2 : (β : ℝ) ≤ 2) {C₀ C b c d ν m : ℝ}
    (hC₀ : 0 < C₀) (hC : 0 < C) (hb : 0 ≤ b) (hc : 0 < c)
    (hC1 : 2 * (b + 4) ≤ C) (hC2 : 3 * C₀ / c ^ 2 ≤ C)
    (hd : 0 < d) (hd1 : d ≤ 1) (hν : 0 < ν) (hm : 1 < m)
    (hdG : c * d ≤ flowG L β) (ha : (chiReal L β)⁻¹ ≤ b * flowG L β)
    (hv : eta1 L β ≤ ENNReal.ofReal d)
    (hD : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (e : Finset Site → Site → ℝ≥0∞)
    (he : ∀ s : Finset Site, s.Nonempty →
      (∀ w ∈ s, e s w ≤ ENNReal.ofReal ((chiReal L β)⁻¹ + (β : ℝ))) ∧
      (∑ w ∈ s, e s w) / s.card ≤
        ENNReal.ofReal ((chiReal L β)⁻¹ + (β : ℝ) * flowG L β * attachRate L β 1 s))
    (f : Set Site → ℝ≥0∞) (hf : ∀ s, f s ≤ ENNReal.ofReal (C₀ / flowG L β))
    (hf2 : volumeBiased L β (fun s => f s ^ 2) ≤ ENNReal.ofReal d) :
    let F (s : Set Site) := if ENNReal.ofReal (d ^ ν) < f s then f s else 0
    let p := m / (m - 1)
    (∫⁻ z, (F z.1 * finLift (fun s => e s z.2) z.1) ^ p ∂rootedLaw L β) ^ (1 / p) ≤
      ENNReal.ofReal (C * flowG L β * d ^ (1 - ν - 3 / m)) := by
  intro F p
  have hG := (mul_pos hc hd).trans_le hdG
  have hχ : 1 ≤ chiReal L β := one_le_chiReal (by simpa using hβ)
  have hp : 1 ≤ p := (le_div_iff₀ (sub_pos.mpr hm)).mpr (by linarith)
  have hp' : 0 < p := zero_lt_one.trans_le hp
  let B := C * flowG L β * d ^ (1 - ν)
  let U := ENNReal.ofReal (B * d ^ (-3 : ℝ))
  have hB : 0 < B := by unfold B; positivity
  let H (s : Set Site) := ENNReal.ofReal ((b + 4) * flowG L β / d ^ ν) *
    (f s ^ 2 + finLift (fun a => ENNReal.ofReal ((attachRate L β 1 a - 1) ^ 2)) s)
  have hmean : volumeBiased L β H ≤ ENNReal.ofReal B :=
    mean_bound hβ hd hG hb hC1 f hf2 hv hD
  have hs (s : Finset Site) (hne : s.Nonempty) :
      (∀ w ∈ s, F s * e s w ≤ U) ∧ F s * ((∑ w ∈ s, e s w) / s.card) ≤ H s := by
    obtain ⟨hpoint, havg⟩ := he s hne
    constructor
    · intro w hw
      have hF : F s ≤ ENNReal.ofReal (C₀ / flowG L β) := by
        unfold F
        split
        · exact hf _
        · exact zero_le
      have hw3 : e s w ≤ ENNReal.ofReal 3 := by
        refine (hpoint w hw).trans (ENNReal.ofReal_le_ofReal ?_)
        linarith [inv_le_one_of_one_le₀ hχ]
      refine (mul_le_mul' hF hw3).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (sup_bound hG hc hC hd hd1 hν hdG hC2)
    · have hD0 : 0 ≤ attachRate L β 1 s := by
        unfold attachRate
        positivity
      refine (mul_le_mul_right havg (F s)).trans ?_
      unfold H
      rw [finLift_coe]
      exact exit_point ((hf _).trans_lt ENNReal.ofReal_lt_top).ne (by positivity)
        (Real.rpow_le_one hd.le hd1 hν.le) ha hb hG hβ2 hD0
  refine (ENNReal.rpow_le_rpow ((rooted_pow hβ F H e hp hs).trans
    (mul_le_mul_right hmean _)) (by positivity : 0 ≤ 1 / p)).trans ?_
  change (ENNReal.ofReal (B * d ^ (-3 : ℝ)) ^ (p - 1) * ENNReal.ofReal B) ^ (1 / p) ≤ _
  refine (interp hB hd hm).le.trans ?_
  unfold B
  rw [mul_assoc (C * flowG L β), ← Real.rpow_add hd, neg_div, ← sub_eq_add_neg]

end Auxiliary1021

open Auxiliary1021

set_option linter.unusedVariables false in
theorem rare_shape_exit_and_pair_bounds_of_inputs
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (h_last_visit_exit_weight_bounds : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
            let exitWeight (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
              (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
                ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - w)))) *
                  offMoment L β C 1 x) / susceptibility L β
            ∀ C : Finset (Fin 6 → ℤ), C.Nonempty →
              (∀ w ∈ C, exitWeight C w ≤ ENNReal.ofReal ((chiReal L β)⁻¹ + (β : ℝ))) ∧
              (∑ w ∈ C, exitWeight C w) / C.card ≤
                ENNReal.ofReal ((chiReal L β)⁻¹ + (β : ℝ) * flowG L β * attachRate L β 1 C))
    (h_scale_exponent_lower_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
        (hδ : δ ≤ 1e-8),
        ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
            flowTime L βt ≤ T →
            c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (h_pair_first_deletion_mean_identity : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
        (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
        ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let Site := Fin 6 → ℤ
              let G := flowG L β
              let χ := chiReal L β
              let lam := flowLambda L β
              let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
                rootBracket L β (fun ω A =>
                  ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                    (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                  ENNReal.ofReal (G * χ ^ 2)
              let ell (m : ℕ) (A C : Finset Site) :=
                ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
                  (offMoment L β A m x - offMoment L β (A ∪ C) m x)
              let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
                ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
              let e := E (loss 1)
              let q := lossQ L β / (G ^ 2 * χ ^ 3)
              let rhs := (eta1 L β).toReal - (gRate L β + (lossP L β).toReal / (G ^ 2 * χ ^ 3)) / 2
              e < ⊤ ∧ lossP L β < ⊤ ∧
              Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
                ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
              e.toReal = q ∧ q = rhs ∧ rhs ≤ 3 * lam)
    (h_attachment_normalization : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) < ⊤ ∧
        HasDerivWithinAt (chiReal L)
          (rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B)).toReal
          (Set.Ici 0) β ∧
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) =
          clusterAverage L β (finLift fun A => (A.card : ℝ≥0∞) * attachMoment L β A 1) ∧
        volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
        (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  f A) =
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
              volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
        (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  f B) =
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
              volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν m : ℝ, 0 < ν → 1 < m →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        let exitWeight (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
          (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
            ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - w)))) *
              offMoment L β C 1 x) / susceptibility L β
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
          let F (A : Set (Fin 6 → ℤ)) := if ENNReal.ofReal (d ^ ν) < f A then f A else 0
          let p := m / (m - 1)
          pair (fun A B => (f B - F B) * lossAC 1 A B) ≤ ENNReal.ofReal (3 * d ^ (1 + ν)) ∧
          (∫⁻ s, (F s.1 * finLift (fun C => exitWeight C s.2) s.1) ^ p ∂rootedLaw L β) ^
            (1 / p) ≤ ENNReal.ofReal (C * G * d ^ (1 - ν - 3 / m)) := by
  obtain ⟨_, _, Ct, hCt, _, _, Ca, hCa, Nw, hw⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨c, hc, Ns, hs⟩ :=
    h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨Np, hp⟩ := h_pair_first_deletion_mean_identity δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨Nt, ht⟩ := eventually_atTop.1 (tendsto_log_rangeCount.eventually_ge_atTop Ct)
  let b := Real.sqrt (Ca / c)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  let C := max (2 * (b + 4)) (3 * C₀ / c ^ 2)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, fun ν m hν hm => ⟨max 1 (max Nt (max Nw (max Ns Np))), ?_⟩⟩
  intro L hL T H β hβ ht₀ htT G χ d pair lossAC exitWeight f _ hf hf2 F p
  simp only [max_le_iff] at hL
  obtain ⟨hL1, hLt, hLw, hLs, hLp⟩ := hL
  have hlog : Real.log (rangeCount L) ≤ entryS0 L := by
    rw [entryS0_eq]
    nlinarith only [sq_nonneg (Real.log (rangeCount L) + 1 / 2)]
  have htime : Ct ≤ flowTime L β := (ht L hLt).trans (hlog.trans ht₀)
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith only [ht₀, htime, hCt]
  obtain ⟨hβ1, hβ2, htime', _, _, _, hn⟩ := (hw L hLw T H).2.2 β hβ hhalf htT
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hd : 0 < d := flowLambda_pos hL1 (by linarith only [hβ1] : 0 < (β : ℝ)) hsub
  have hd1 : d ≤ 1 := by
    have hh := (le_div_iff₀ hd).mp (htime.trans htime')
    exact le_of_mul_le_mul_left (by simpa using hh : Ct * d ≤ Ct * 1) hCt
  have hdG : c * d ≤ G := by
    refine le_trans ?_ (hs L hLs T H β hβ ht₀ htT)
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    exact (Real.rpow_one d).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith only [hδ]))
  have hG : 0 < G := (mul_pos hc hd).trans_le hdG
  constructor
  · obtain ⟨hfin, _, _, heq, hq, hr⟩ := hp L hLp T H β hβ ht₀ htT
    let v (A B : Set (Fin 6 → ℤ)) := finLift (fun a => finLift (fun b =>
      (∑' x, ENNReal.ofReal (attachWeight L a x) *
        (offMoment L β a 1 x - offMoment L β (a ∪ b) 1 x)) /
      ENNReal.ofReal (G * (volumeMoment L β 1).toReal * a.card)) B) A
    have hval : (pair v).toReal ≤ 3 * d := heq.le.trans (hq.le.trans hr)
    refine pair_le L β (ENNReal.ofReal (G * χ ^ 2)) d ν hd
      (fun A B => (f B - F B) * lossAC 1 A B) v ?_ hfin hval
    intro A B
    have hcut : f B - F B ≤ ENNReal.ofReal (d ^ ν) := by
      unfold F
      split
      · simp
      · rename_i h
        simpa using le_of_not_gt h
    exact mul_le_mul' hcut (lift_le (fun a => lift_le (loss_le hβ hG a) B) A)
  · have hχ : 0 < χ := chiReal_pos hsub
    have hR : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL1
    have hRχ : (rangeCount L : ℝ) ≤ χ :=
      (Real.log_le_log_iff hR hχ).mp (hlog.trans ht₀)
    have hwin : ((rangeCount L : ℝ) * G * χ)⁻¹ ≤ Ca * d := by
      have hj := entryJ_pos hL1
      have hexp : 0 < Real.exp ((β : ℝ) * entryJ L) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by linarith only [hβ1]) hj))
      dsimp only at hn
      rw [Real.rpow_one] at hn
      refine le_trans (le_add_of_nonneg_left ?_) hn
      change 0 ≤ (G * χ / (entryJ L / _))⁻¹
      positivity
    have ha : χ⁻¹ ≤ b * G := inv_chi_le hR hRχ hG hc hCa hdG hwin
    have hv : eta1 L β ≤ ENNReal.ofReal d := by
      have hv' := (H.1.2.2.2 β β.coe_nonneg hsub hhalf htT).2.2.2.1
      rw [Real.toNNReal_coe] at hv'
      exact le_trans (le_trans le_self_add le_self_add) hv'
    exact exit_bound hβ hβ2 hC₀ hC hb hc (le_max_left _ _) (le_max_right _ _)
      hd hd1 hν hm hdG ha hv (h_attachment_normalization L hL1 β hβ).2.2.2.1
      exitWeight (h_last_visit_exit_weight_bounds L hL1 β hβ) f hf hf2

end Z6

end
