module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.FlowVariables
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.LastVisitPairDeletionBound
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.RareShapeReturnReduction
import Z6.Proofs.PairFirstDeletionMeanIdentity
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.LastVisitExitWeightBounds
import Z6.Assembly.GForcingIdentity
import Z6.Assembly.DeficitPositivity
import Z6.Assembly.ExteriorDeletionLossNonneg

/-! # Early-window mixed return: last visit and rare part with `j` -/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2620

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

-- The range term of the window suffices since D_L ≤ χ at and after entry.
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

private theorem splitPair {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f F : Set (Fin 6 → ℤ) → ℝ≥0∞) (hF : ∀ B, F B ≤ f B)
    (loss : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    let pair (g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
            mergeRate L A B * g A B) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    pair (fun A B => f B * loss A B) =
      pair (fun A B => (f B - F B) * loss A B) + pair (fun A B => F B * loss A B) := by
  dsimp only
  rw [← ENNReal.add_div, ← Auxiliary45.rootBracket_pair_add hβ
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B *
      ((f B - F B) * loss A B))
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B *
      (F B * loss A B))]
  congr 1
  apply congrArg (rootBracket L β)
  funext ω A
  refine tsum_congr fun B => ?_
  rw [← mul_add, ← add_mul, tsub_add_cancel_of_le (hF B)]

/-- A pointwise bound by a finite constant multiple passes to the pair average. -/
private theorem pair_le_mul (L : ℕ) (β : ℝ≥0) (N t : ℝ≥0∞) (ht : t ≠ ⊤)
    (u v : Set Site → Set Site → ℝ≥0∞) (h : ∀ A B, u A B ≤ t * v A B) :
    rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * u A B) / N ≤
      t * (rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * v A B) / N) := by
  unfold rootBracket
  rw [← mul_div_assoc, ← lintegral_const_mul' _ _ ht]
  refine ENNReal.div_le_div_right (lintegral_mono fun ω => ?_) _
  dsimp only
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  refine ENNReal.div_le_div_right (tsum_le_tsum fun B => ?_) _
  rw [mul_left_comm]
  gcongr
  exact h _ _

private theorem explorationRate_gFun {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (C : Set Site) (w : Site) :
    explorationRate L β (Auxiliary227.gFun L β) C w = susceptibility L β *
      explorationRate L β (fun x => ∑' z, ENNReal.ofReal (interaction L z) *
        ENNReal.ofReal (normalizedTwoPoint L β (x - z))) C w := by
  have hg : ∀ x, Auxiliary227.gFun L β x = susceptibility L β * ∑' z, ENNReal.ofReal (interaction L z) *
      ENNReal.ofReal (normalizedTwoPoint L β (x - z)) := by
    intro x
    unfold Auxiliary227.gFun
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [Auxiliary230.twoPoint_eq_mul hβ, mul_left_comm]
  unfold explorationRate finLift
  split_ifs with h
  · simp_rw [hg, mul_left_comm _ (susceptibility L β), ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    ring
  · simp

private theorem cancel_left {a x y : ℝ≥0∞} (ha : a ≠ 0) (ht : a ≠ ⊤) (h : a * x ≤ a * y) :
    x ≤ y := by
  calc x = a⁻¹ * (a * x) := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha ht, one_mul]
    _ ≤ a⁻¹ * (a * y) := mul_le_mul_of_nonneg_left h zero_le
    _ = y := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha ht, one_mul]

private theorem rescale {χ G a b : ℝ} (hχ : 0 < χ) (hG : 0 < G) (hab : a = G * b) (X : ℝ≥0∞) :
    ENNReal.ofReal χ * (X * ENNReal.ofReal a) =
      ENNReal.ofReal (G ^ 2 * χ) * (ENNReal.ofReal (b / G) * X) := by
  rw [mul_comm X, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hχ.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [hab]
  field_simp

/-- The closing real inequality of the early unmarked gain: the small part `(K j)^ν Q` and the
rare part through `S³ λ = C₄ V²` and `λ ≤ C j`, against `j^(1+1/200+5·10⁻⁴)`. -/
private theorem close_real {d K Q Cabs Cx R Cc c4 G S V lam : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hK : 0 < K) (hQ0 : 0 ≤ Q) (hQ : Q ≤ Cabs * d) (hCx : 0 < Cx) (hR : 0 < R) (hc4 : 0 < c4)
    (hG : 0 < G) (hS : 0 < S) (hV : 0 < V) (hlamS : S ^ 3 * lam = c4 * V ^ 2)
    (hlam : lam ≤ Cc * d) :
    (K * d) ^ (1 / 155 : ℝ) * Q + Cx * (K * d) ^ (1 - 1 / 155 - 3 / 100000 : ℝ) / (G * S ^ 3) *
        (R * G * V ^ 2 * d ^ (-(247 / 250) : ℝ)) ≤
      (Cabs * K ^ (1 / 155 : ℝ) + Cx * R * Cc / c4 * K ^ (1 - 1 / 155 - 3 / 100000 : ℝ)) *
        d ^ (1 + 1 / 200 + 5 / 10000 : ℝ) := by
  set e : ℝ := 1 + 1 / 200 + 5 / 10000 with he
  set e₁ : ℝ := 1 - 1 / 155 - 3 / 100000 with he₁
  rw [Real.mul_rpow hK.le hd0.le, Real.mul_rpow hK.le hd0.le]
  have hde : 0 ≤ d ^ e := Real.rpow_nonneg hd0.le _
  have hp1 : d ^ (1 / 155 : ℝ) * d ≤ d ^ e := by
    rw [← Real.rpow_add_one hd0.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by rw [he]; norm_num)
  have hp2 : d ^ e₁ * d * d ^ (-(247 / 250) : ℝ) ≤ d ^ e := by
    rw [← Real.rpow_add_one hd0.ne', ← Real.rpow_add hd0]
    exact Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by rw [he, he₁]; norm_num)
  have hS3 : 0 < S ^ 3 := by positivity
  have hVS : V ^ 2 / S ^ 3 ≤ Cc * d / c4 := by
    rw [div_le_div_iff₀ hS3 hc4]
    have : V ^ 2 * c4 = S ^ 3 * lam := by rw [hlamS]; ring
    rw [this, mul_comm (Cc * d)]
    exact mul_le_mul_of_nonneg_left hlam hS3.le
  have hKa : 0 ≤ K ^ (1 / 155 : ℝ) := Real.rpow_nonneg hK.le _
  have hKb : 0 ≤ K ^ e₁ := Real.rpow_nonneg hK.le _
  have hda : 0 ≤ d ^ (1 / 155 : ℝ) := Real.rpow_nonneg hd0.le _
  have hdb : 0 ≤ d ^ e₁ := Real.rpow_nonneg hd0.le _
  have hdc : 0 ≤ d ^ (-(247 / 250) : ℝ) := Real.rpow_nonneg hd0.le _
  have t1 : K ^ (1 / 155 : ℝ) * d ^ (1 / 155 : ℝ) * Q ≤ Cabs * K ^ (1 / 155 : ℝ) * d ^ e := by
    calc K ^ (1 / 155 : ℝ) * d ^ (1 / 155 : ℝ) * Q
        ≤ K ^ (1 / 155 : ℝ) * d ^ (1 / 155 : ℝ) * (Cabs * d) :=
          mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = Cabs * K ^ (1 / 155 : ℝ) * (d ^ (1 / 155 : ℝ) * d) := by ring
      _ ≤ Cabs * K ^ (1 / 155 : ℝ) * d ^ e := by
          have hC : 0 ≤ Cabs := by
            by_contra h; push Not at h
            have : Cabs * d < 0 := mul_neg_of_neg_of_pos h hd0
            linarith
          exact mul_le_mul_of_nonneg_left hp1 (by positivity)
  have t2 : Cx * (K ^ e₁ * d ^ e₁) / (G * S ^ 3) * (R * G * V ^ 2 * d ^ (-(247 / 250) : ℝ)) ≤
      Cx * R * Cc / c4 * K ^ e₁ * d ^ e := by
    have heq : Cx * (K ^ e₁ * d ^ e₁) / (G * S ^ 3) * (R * G * V ^ 2 * d ^ (-(247 / 250) : ℝ)) =
        Cx * R * K ^ e₁ * (V ^ 2 / S ^ 3) * (d ^ e₁ * d ^ (-(247 / 250) : ℝ)) := by
      field_simp
    rw [heq]
    calc Cx * R * K ^ e₁ * (V ^ 2 / S ^ 3) * (d ^ e₁ * d ^ (-(247 / 250) : ℝ))
        ≤ Cx * R * K ^ e₁ * (Cc * d / c4) * (d ^ e₁ * d ^ (-(247 / 250) : ℝ)) := by
          gcongr
      _ = Cx * R * Cc / c4 * K ^ e₁ * (d ^ e₁ * d * d ^ (-(247 / 250) : ℝ)) := by ring
      _ ≤ Cx * R * Cc / c4 * K ^ e₁ * d ^ e := by
          have hCc : 0 ≤ Cc := by
            by_contra h; push Not at h
            have h1 : S ^ 3 * lam ≤ S ^ 3 * (Cc * d) := mul_le_mul_of_nonneg_left hlam hS3.le
            have h2 : S ^ 3 * (Cc * d) < 0 := mul_neg_of_pos_of_neg hS3 (mul_neg_of_neg_of_pos h hd0)
            have h3 : 0 < c4 * V ^ 2 := by positivity
            linarith
          exact mul_le_mul_of_nonneg_left hp2 (by positivity)
  linarith

set_option linter.unusedVariables false in
theorem unmarked_gain_of_rows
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
            |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (h_rows : ∃ R : ℝ, 0 < R ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let g (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) *
        ENNReal.ofReal (normalizedTwoPoint L β (x - z))
      (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ (100000 : ℝ) ∂rootedLaw L β) ^
        (1 / (100000 : ℝ)) ≤
        ENNReal.ofReal (R * flowG L β * flowV L β ^ 2 * entryJ L ^ (-(247 / 250) : ℝ)))
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let G := flowG L β
        let χ := chiReal L β
        let d := entryJ L
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
          pair (fun A B => f B * lossAC 1 A B) ≤
            ENNReal.ofReal (C * d ^ (1 + 1/200 + 5/10000 : ℝ)) := by
  obtain ⟨Cb, c, Cabs, hCb, hc, hCabs, hco⟩ := h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨Cmom, Cc, Cσ, hCc, hCσ, L₂, hL₂1, hL₂⟩ := hco 0 1 1 le_rfl one_pos
  obtain ⟨R, hR, Lr, hrows⟩ := h_rows
  set K : ℝ := max Cabs 1 with hKdef
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := one_pos.trans_le hK1
  set c' : ℝ := c / K with hc'def
  have hc' : 0 < c' := div_pos hc hK0
  set b : ℝ := 1 / c with hbdef
  have hb : 0 ≤ b := by positivity
  set Cx : ℝ := max (2 * (b + 4)) (3 * C₀ / c' ^ 2) with hCxdef
  have hCx : 0 < Cx := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set e₁ : ℝ := 1 - 1 / 155 - 3 / 100000 with he₁
  have hc4 : 0 < continuumC4 := by unfold continuumC4; positivity
  set Cfin : ℝ := Cabs * K ^ (1 / 155 : ℝ) + Cx * R * Cc / continuumC4 * K ^ e₁ with hCfin
  obtain ⟨NK, hNK⟩ := exists_nat_ge K
  refine ⟨Cfin, by positivity, max (max L₂ Lr) (max NK 1), ?_⟩
  intro L hL β hβ hs1 hs2
  dsimp only
  intro f hinv hbd hvb
  have hL1 : 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hLb : L₂ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLr : Lr ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hNKL : NK ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLK : K ≤ (L : ℝ) := hNK.trans (by exact_mod_cast hNKL)
  obtain ⟨-, -, -, -, hγ, hlast⟩ := hL₂ L hLb
  obtain ⟨hCbR, hcG, hcV, -, -, -, -, -, hβ32, -, -, -, -, -, -, heta, -, hloss, -, -, -⟩ :=
    hlast β hβ hs1 hs2
  have hCbR' : Cb * entryR L ≤ flowTime L β := by simpa using hCbR
  obtain ⟨hG, hχ, -, hxi, -, hlm, -, -⟩ :=
    hγ β hβ hCbR' hs2 β hβ hCbR' hs2 (by simp)
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hd0 : 0 < (entryJ L) := entryJ_pos hL1
  have hKd : K * (entryJ L) ≤ 1 := by
    have hr : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL1
    have h2 : (2 * L : ℝ) ≤ rangeCount L := by exact_mod_cast two_mul_le_rangeCount L
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    show K * ((rangeCount L : ℕ) : ℝ)⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_one hr]
    linarith
  have hd1 : (entryJ L) ≤ 1 := le_trans (le_mul_of_one_le_left hd0.le hK1) hKd
  have hd'0 : 0 < K * (entryJ L) := mul_pos hK0 hd0
  have hdd' : (entryJ L) ≤ K * (entryJ L) := le_mul_of_one_le_left hd0.le hK1
  have hdG : c' * (K * (entryJ L)) ≤ (flowG L β) := by
    have : c' * (K * (entryJ L)) = c * (entryJ L) := by rw [hc'def]; field_simp
    rw [this]
    calc c * (entryJ L) ≤ c * 1 := mul_le_mul_of_nonneg_left hd1 hc.le
      _ = c := mul_one c
      _ ≤ (flowG L β) := hcG
  have hχ1 : 1 ≤ (chiReal L β) := one_le_chiReal hβ'
  have ha : (chiReal L β)⁻¹ ≤ b * (flowG L β) := by
    have h1 : (chiReal L β)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hχ1
    have h2 : 1 ≤ b * (flowG L β) := by
      rw [hbdef, one_div, ← div_eq_inv_mul, one_le_div hc]; exact hcG
    linarith
  have hv : eta1 L β ≤ ENNReal.ofReal (K * (entryJ L)) :=
    ((le_add_right (le_add_right le_rfl)).trans heta).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hd0.le))
  have hD := (attachment_normalization hL1 hβ).2.2.2.1
  have hexit := last_visit_exit_weight_bounds hL1 hβ
  have hf2 : volumeBiased L β (fun s => f s ^ 2) ≤ ENNReal.ofReal (K * (entryJ L)) :=
    hvb.trans (ENNReal.ofReal_le_ofReal hdd')
  have hEB := exit_bound hβ (by linarith : (β : ℝ) ≤ 2) hC₀ hCx hb hc' (le_max_left _ _)
    (le_max_right _ _) hd'0 hKd (by norm_num : (0 : ℝ) < 1 / 155)
    (by norm_num : (1 : ℝ) < 100000) hdG ha hv hD _ hexit f hbd hf2
  dsimp only at hEB
  -- the split at the threshold `(K j)^ν`
  obtain ⟨F, hFdef⟩ : ∃ F : Set (Fin 6 → ℤ) → ℝ≥0∞, F = fun A =>
      if ENNReal.ofReal ((K * (entryJ L)) ^ (1 / 155 : ℝ)) < f A then f A else 0 := ⟨_, rfl⟩
  have hF : ∀ A, F A ≤ f A := by
    intro A; rw [hFdef]; dsimp only; split <;> simp
  have hFinv : ∀ (x : Fin 6 → ℤ) A, F ((· + x) '' A) = F A := by
    intro x A; rw [hFdef]; dsimp only; rw [hinv]
  have hsplit := splitPair hβ f F hF
    (fun A C => finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β 1 a c)) C) A)
  dsimp only at hsplit
  rw [hsplit]
  -- the small part: `E_pair L₁ = Q/(G²χ³) ≤ C j`
  have hmean := Auxiliary1018.key_mean hβ (fun C x E hE => cluster_conditioning_indep L β C x hE)
    (deficit_positivity hL1 hβ).1
    (fun A C hAC y => ((exterior_deletion_loss_nonneg hL1 hβ A C hAC 1 le_rfl).1 y).1) hG hχ
    (g_forcing_identity hL1 hβ).2.2.2.1
  have hden : 0 < (flowG L β) ^ 2 * (chiReal L β) ^ 3 := by positivity
  have hQ : lossQ L β / ((flowG L β) ^ 2 * (chiReal L β) ^ 3) ≤ Cabs * (entryJ L) := by
    refine le_trans ?_ hloss
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left ENNReal.toReal_nonneg) hden.le
  have hpt : ∀ A B : Set (Fin 6 → ℤ),
      (f B - F B) * finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β 1 a c)) B) A ≤
      ENNReal.ofReal ((K * (entryJ L)) ^ (1 / 155 : ℝ)) *
        finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun C' : Finset (Fin 6 → ℤ) =>
          (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A' x) *
            (offMoment L β A' 1 x - offMoment L β (A' ∪ C') 1 x)) /
          ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) B) A := by
    intro A B
    have hcut : f B - F B ≤ ENNReal.ofReal ((K * (entryJ L)) ^ (1 / 155 : ℝ)) := by
      rw [hFdef]
      dsimp only
      split
      · simp
      · rename_i h
        simpa using le_of_not_gt h
    exact mul_le_mul' hcut (lift_le (fun a => lift_le (loss_le hβ hG a) B) A)
  have hsmall := pair_le_mul L β (ENNReal.ofReal ((flowG L β) * (chiReal L β) ^ 2)) _ ENNReal.ofReal_ne_top
    (fun A B => (f B - F B) *
      finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β 1 a c)) B) A)
    (fun A B => finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun C' : Finset (Fin 6 → ℤ) =>
          (∑' x : Fin 6 → ℤ, ENNReal.ofReal (attachWeight L A' x) *
            (offMoment L β A' 1 x - offMoment L β (A' ∪ C') 1 x)) /
          ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) B) A) hpt
  rw [hmean] at hsmall
  -- the rare part: last visit and Hoelder
  have hcore := Auxiliary227.core hβ hG F hFinv
  have hsusc : susceptibility L β = ENNReal.ofReal (chiReal L β) := Auxiliary230.susc_eq hβ
  have hsne : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hI : ∫⁻ p, F p.1 * finLift (fun C => (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
        ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - p.2)))) *
          offMoment L β C 1 x) / susceptibility L β) p.1 *
        explorationRate L β (Auxiliary227.gFun L β) p.1 p.2 ∂rootedLaw L β ≤
      susceptibility L β * ((∫⁻ p, (explorationRate L β (fun x => ∑' z,
          ENNReal.ofReal (interaction L z) * ENNReal.ofReal (normalizedTwoPoint L β (x - z)))
          p.1 p.2) ^ (100000 : ℝ) ∂rootedLaw L β) ^ (1 / (100000 : ℝ)) *
        ENNReal.ofReal (Cx * (flowG L β) * (K * (entryJ L)) ^ (1 - 1 / 155 - 3 / 100000 : ℝ))) := by
    calc _ = ∫⁻ p, susceptibility L β * (explorationRate L β (fun x => ∑' z,
          ENNReal.ofReal (interaction L z) * ENNReal.ofReal (normalizedTwoPoint L β (x - z)))
            p.1 p.2 *
            (F p.1 * finLift (fun C => (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
              ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - p.2)))) *
                offMoment L β C 1 x) / susceptibility L β) p.1)) ∂rootedLaw L β := by
          refine lintegral_congr fun p => ?_
          rw [explorationRate_gFun hβ]; ring
      _ = susceptibility L β * ∫⁻ p, (F p.1 * finLift (fun C =>
              (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
              ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - p.2)))) *
                offMoment L β C 1 x) / susceptibility L β) p.1) *
            explorationRate L β (fun x => ∑' z,
          ENNReal.ofReal (interaction L z) * ENNReal.ofReal (normalizedTwoPoint L β (x - z)))
            p.1 p.2 ∂rootedLaw L β := by
          rw [lintegral_const_mul' _ _ hsne]
          congr 1
          refine lintegral_congr fun p => ?_
          ring
      _ ≤ _ := by
          gcongr
          refine (Auxiliary230.holder_bound L β (fun p => explorationRate L β (fun x => ∑' z,
            ENNReal.ofReal (interaction L z) * ENNReal.ofReal (normalizedTwoPoint L β (x - z)))
              p.1 p.2)
            (fun p => F p.1 * finLift (fun C => (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
              ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - p.2)))) *
                offMoment L β C 1 x) / susceptibility L β) p.1)).trans ?_
          gcongr
          rw [hFdef]
          exact hEB
  have hrow := hrows L hLr β hβ hs1 hs2
  dsimp only at hrow
  rw [Auxiliary230.rowNorm_eq hβ, Auxiliary230.cs_eq hβ] at hrow
  have hQ0 : 0 ≤ lossQ L β := (deficit_positivity hL1 hβ).2.2.2.2.2.2.2.2
  have ha0 : ENNReal.ofReal ((flowG L β) ^ 2 * (chiReal L β)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hS : 0 < flowS L β := div_pos hxi hχ
  have hV : 0 < flowV L β := flowV_pos hβ'
  have hlamS : flowS L β ^ 3 * flowLambda L β = continuumC4 * flowV L β ^ 2 := by
    unfold flowLambda; field_simp
  have ht0 : 0 ≤ (K * (entryJ L)) ^ (1 - 1 / 155 - 3 / 100000 : ℝ) := Real.rpow_nonneg hd'0.le _
  have heq : susceptibility L β * ((∫⁻ p, (explorationRate L β (fun x => ∑' z,
          ENNReal.ofReal (interaction L z) * ENNReal.ofReal (normalizedTwoPoint L β (x - z)))
          p.1 p.2) ^ (100000 : ℝ) ∂rootedLaw L β) ^ (1 / (100000 : ℝ)) *
        ENNReal.ofReal (Cx * (flowG L β) * (K * (entryJ L)) ^ (1 - 1 / 155 - 3 / 100000 : ℝ))) =
      ENNReal.ofReal ((flowG L β) ^ 2 * (chiReal L β)) *
        (ENNReal.ofReal (Cx * (K * (entryJ L)) ^ (1 - 1 / 155 - 3 / 100000 : ℝ) / flowG L β) *
          ((∫⁻ p, (explorationRate L β (fun x => ∑' z,
          ENNReal.ofReal (interaction L z) * ENNReal.ofReal (normalizedTwoPoint L β (x - z)))
          p.1 p.2) ^ (100000 : ℝ) ∂rootedLaw L β) ^ (1 / (100000 : ℝ)))) := by
    rw [hsusc]
    exact rescale hχ hG (by ring) _
  have hrare := cancel_left ha0 ENNReal.ofReal_ne_top ((hcore.trans hI).trans_eq heq)
  have hmid := mul_le_mul_of_nonneg_left hrow (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal
    (Cx * (K * (entryJ L)) ^ (1 - 1 / 155 - 3 / 100000 : ℝ) / (flowG L β * flowS L β ^ 3)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hmid
  have hfold : Cx * (K * entryJ L) ^ (1 - 1 / 155 - 3 / 100000 : ℝ) /
      (flowG L β * flowS L β ^ 3) * flowS L β ^ 3 =
      Cx * (K * entryJ L) ^ (1 - 1 / 155 - 3 / 100000 : ℝ) / flowG L β := by
    field_simp
  rw [hfold] at hmid
  have hreal := close_real hd0 hd1 hK0 (div_nonneg hQ0 hden.le) hQ hCx hR hc4 hG hS hV hlamS hlm
  refine (add_le_add (hsmall.trans_eq (ENNReal.ofReal_mul (Real.rpow_nonneg hd'0.le _)).symm)
    (hrare.trans hmid)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hreal.trans_eq (by rw [hCfin]))

end Auxiliary2620

end Z6

end
