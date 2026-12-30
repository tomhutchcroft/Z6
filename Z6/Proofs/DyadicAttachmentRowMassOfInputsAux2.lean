module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.DyadicAttachmentRowMassOfInputsAux
import Z6.Foundations.TwoPoint
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.RootedTestInterpolatedTreeNormAux

/-!
# Case estimates for the dyadic attachment row mass

The row is at most twice the constant-test exploration rate. The four test hypotheses of
the earlier exploration estimate with `g = 1` and `M_g = C ζ`, and the late-block bound
through the first attachment moment.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2098

/-- The row of blocks is at most twice the constant-test exploration rate. -/
theorem row_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {x l z : ℝ}
    {B : ℝ → ℝ≥0}
    (h : ∀ (A : Finset (Fin 6 → ℤ)) (i v : Fin 6 → ℤ),
      ENNReal.ofReal (blockInt L x l z B A i v) ≤ 2 * twoPointOff L (B z) A i v) :
    volumeBiased L β (finLift fun A : Finset (Fin 6 → ℤ) => ∑' v : Fin 6 → ℤ,
      ∑' i : {i : Fin 6 → ℤ // i ∉ A}, ENNReal.ofReal (attachWeight L A i) *
        ENNReal.ofReal (blockInt L x l z B A i v)) ≤
      2 * volumeBiased L β (fun A => explorationRate L (B z) (fun _ => 1) A 0) := by
  rw [← vb_mul hβ]
  refine vb_mono hβ fun A => ?_
  rw [finLift_coe]
  unfold explorationRate
  rw [finLift_coe]
  calc
    _ ≤ ∑' v, ∑' i : {i : Fin 6 → ℤ // i ∉ A}, ENNReal.ofReal (attachWeight L A i) *
        (2 * twoPointOff L (B z) A i v) := by
      gcongr with v j
      exact h A j v
    _ = _ := by
      rw [tsum_comm, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      simp only [mul_one]
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun v => by ring

theorem encvb {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hζ : 0 < zetaReal L β) (k : ℕ) :
    volumeBiased L β (fun A => ((A.encard : ℝ≥0∞)) ^ k) ≤
      ENNReal.ofReal (zetaReal L β) ^ k * volumeBiased L β
        (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) := by
  rw [← vb_mul hβ]
  refine vb_mono hβ fun A => le_of_eq ?_
  rw [enc_eq hζ A, mul_pow]
  rfl

theorem test_one {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hζ : 0 < zetaReal L β) {n : ℕ} (hn : 1 ≤ n) {Cv Cm : ℝ} (hCm1 : 1 ≤ Cm)
    (hCvm : Cv ≤ Cm)
    (hk : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) ≤
      ENNReal.ofReal Cv) :
    eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        testedSum (fun _ => 1) p.1 p.2) (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤
      ENNReal.ofReal (Cm * zetaReal L β) := by
  have hCm0 : 0 < Cm := one_pos.trans_le hCm1
  refine norm_le_of_moment hn ?_
  simp only [testedSum_one]
  rw [rooted_eq hβ (fun A => ((A.encard : ℝ≥0∞)) ^ n)]
  refine (encvb hβ hζ n).trans ?_
  calc
    _ ≤ ENNReal.ofReal (zetaReal L β) ^ n * ENNReal.ofReal Cv := mul_le_mul_of_nonneg_left hk zero_le
    _ ≤ ENNReal.ofReal (zetaReal L β) ^ n * ENNReal.ofReal Cm ^ n := by
      gcongr
      rw [← ENNReal.ofReal_pow hCm0.le]
      exact ENNReal.ofReal_le_ofReal (hCvm.trans (le_self_pow₀ hCm1 (by omega)))
    _ = _ := by
      rw [← mul_pow, ← ENNReal.ofReal_mul hζ.le, mul_comm]

theorem test_two {L : ℕ} (hL1 : 1 ≤ L) {β βy : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβy : βy ≤ β)
    (hζ : 0 < zetaReal L β) (hχ : 0 < chiReal L β) {n : ℕ} (hn : 1 ≤ n) {Cv Cm : ℝ}
    (hCv : 0 < Cv) (hCm1 : 1 ≤ Cm) (hCvm : Cv ≤ Cm)
    (h1 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)) ≤
      ENNReal.ofReal Cv)
    (hmn : volumeMoment L β n < ⊤)
    (hmnr : (volumeMoment L β n).toReal ≤ Cv * (chiReal L β * zetaReal L β ^ (n - 1))) :
    (∫⁻ p, finLift (fun C =>
          ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
            ∫⁻ ω, testedSum (fun _ => 1) (clusterOff C ω i) p.2 ^ n
              ∂percolationMeasure L βy) p.1 ∂rootedLaw L β) ≤
        ENNReal.ofReal (Cm ^ 2 * chiReal L β * (Cm * zetaReal L β) ^ n) := by
  have hCm0 : 0 < Cm := one_pos.trans_le hCm1
  set ζ := zetaReal L β
  set x := chiReal L β
  simp only [testedSum_one]
  rw [rooted_eq hβ (finLift fun C =>
    ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
      ∫⁻ ω, ((clusterOff C ω i).encard : ℝ≥0∞) ^ n ∂percolationMeasure L βy)]
  calc
    _ ≤ volumeBiased L β (fun A => volumeMoment L β n * ((A.encard : ℝ≥0∞))) := by
      refine vb_mono hβ fun A => ?_
      rw [finLift_coe]
      calc
        _ ≤ ∑' i : {i : (Fin 6 → ℤ) // i ∉ A}, ENNReal.ofReal (attachWeight L A i) *
            volumeMoment L β n := by
          gcongr with i
          exact offMoment_pow_le L hβy A i n
        _ ≤ (A.card : ℝ≥0∞) * volumeMoment L β n := by
          rw [ENNReal.tsum_mul_right]
          exact mul_le_mul_of_nonneg_right (attach_sum_le hL1 A) zero_le
        _ = _ := by
          rw [mul_comm]
          simp [Set.encard_coe_eq_coe_finsetCard]
    _ = volumeMoment L β n * volumeBiased L β (fun A => ((A.encard : ℝ≥0∞))) :=
      vb_mul hβ _ _
    _ ≤ ENNReal.ofReal (Cv * (x * ζ ^ (n - 1))) * (ENNReal.ofReal ζ * ENNReal.ofReal Cv) := by
      gcongr
      · rw [← ENNReal.ofReal_toReal hmn.ne]
        exact ENNReal.ofReal_le_ofReal hmnr
      · simpa using (encvb hβ hζ 1).trans (mul_le_mul_of_nonneg_left (by simpa using h1) zero_le)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hpow : ζ ^ (n - 1) * ζ = ζ ^ n := by
        rw [← pow_succ]
        congr 1
        omega
      have hCv2 : Cv * Cv ≤ Cm ^ 2 * Cm ^ n := by
        have h2 : Cv * Cv ≤ Cm * Cm := mul_le_mul hCvm hCvm hCv.le hCm0.le
        have h3 : (1 : ℝ) ≤ Cm ^ n := one_le_pow₀ hCm1
        nlinarith
      calc
        Cv * (x * ζ ^ (n - 1)) * (ζ * Cv) = (Cv * Cv) * (x * (ζ ^ (n - 1) * ζ)) := by ring
        _ = (Cv * Cv) * (x * ζ ^ n) := by rw [hpow]
        _ ≤ (Cm ^ 2 * Cm ^ n) * (x * ζ ^ n) :=
          mul_le_mul_of_nonneg_right hCv2 (by positivity)
        _ = _ := by rw [mul_pow]; ring

theorem rate_le {L : ℕ} (hL1 : 1 ≤ L) {β βy : ℝ≥0} (hβy : βy ≤ β)
    (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :
    explorationRate L βy (fun _ => 1) p.1 p.2 ≤
      susceptibility L β * ((p.1.encard : ℝ≥0∞)) := by
  by_cases hfin : p.1.Finite
  · obtain ⟨A, hA⟩ : ∃ A : Finset (Fin 6 → ℤ), (A : Set (Fin 6 → ℤ)) = p.1 :=
      ⟨hfin.toFinset, hfin.coe_toFinset⟩
    rw [← hA]
    refine (explore_le hL1 βy A p.2).trans ?_
    rw [mul_comm]
    gcongr
    · exact susceptibility_mono L hβy
    · simp [Set.encard_coe_eq_coe_finsetCard]
  · simp [explorationRate, finLift, hfin]

theorem test_three {L : ℕ} (hL1 : 1 ≤ L) {β βy : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβy : βy ≤ β)
    (hζ : 0 < zetaReal L β) (hχ : 0 < chiReal L β) {Cv Cm : ℝ} (hCm1 : 1 ≤ Cm)
    (hCvm : Cv ≤ Cm)
    (h2 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ≤
      ENNReal.ofReal Cv) :
    eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        explorationRate L βy (fun _ => 1) p.1 p.2) (ENNReal.ofReal (2 * 1))
          (rootedLaw L β) ≤ ENNReal.ofReal (Cm ^ 2 * chiReal L β * (Cm * zetaReal L β)) := by
  have hCm0 : 0 < Cm := one_pos.trans_le hCm1
  set ζ := zetaReal L β
  set x := chiReal L β
  have hsusc : susceptibility L β = ENNReal.ofReal x := by
    rw [show x = (susceptibility L β).toReal from chiReal_coe L β,
      ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  rw [show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num]
  refine norm_le_of_moment (by norm_num) ?_
  calc
    _ ≤ ∫⁻ p, (ENNReal.ofReal x * ((p.1.encard : ℝ≥0∞))) ^ 2 ∂rootedLaw L β :=
      lintegral_mono fun p => pow_le_pow_left' (hsusc ▸ rate_le hL1 hβy p) 2
    _ = ENNReal.ofReal x ^ 2 * volumeBiased L β (fun A => ((A.encard : ℝ≥0∞)) ^ 2) := by
      rw [rooted_eq hβ (fun A => (ENNReal.ofReal x * ((A.encard : ℝ≥0∞))) ^ 2),
        ← vb_mul hβ]
      simp only [mul_pow]
    _ ≤ ENNReal.ofReal x ^ 2 * (ENNReal.ofReal ζ ^ 2 * ENNReal.ofReal Cv) := by
      gcongr
      exact (encvb hβ hζ 2).trans (mul_le_mul_of_nonneg_left h2 zero_le)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_pow hχ.le, ← ENNReal.ofReal_pow hζ.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_pow (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h6 : Cv ≤ Cm ^ 6 := hCvm.trans (le_self_pow₀ hCm1 (by norm_num))
      have he : (Cm ^ 2 * x * (Cm * ζ)) ^ 2 = Cm ^ 6 * (x ^ 2 * ζ ^ 2) := by ring
      rw [he]
      have hxz : 0 ≤ x ^ 2 * ζ ^ 2 := by positivity
      nlinarith

theorem test_four {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hζ : 0 < zetaReal L β) (hχ : 0 < chiReal L β) {Cm : ℝ} (hCm1 : 1 ≤ Cm) :
    ENNReal.ofReal (zetaReal L β) *
        (∑' v : (Fin 6 → ℤ), twoPoint L β v * (fun _ => (1 : ℝ≥0∞)) v) ≤
      ENNReal.ofReal (Cm ^ 2 * chiReal L β * (Cm * zetaReal L β)) := by
  have hsusc : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  simp only [mul_one]
  rw [tsum_twoPoint, hsusc, ← ENNReal.ofReal_mul hζ.le]
  apply ENNReal.ofReal_le_ofReal
  have he : Cm ^ 2 * chiReal L β * (Cm * zetaReal L β) =
      Cm ^ 3 * (zetaReal L β * chiReal L β) := by ring
  rw [he]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hCm1)

theorem vb_rate_eq {L : ℕ} {β βy : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L β (fun A => explorationRate L βy (fun _ => 1) A 0) =
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        explorationRate L βy (fun _ => 1) p.1 p.2) (ENNReal.ofReal 1) (rootedLaw L β) := by
  rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm
    (Auxiliary343.aestronglyMeasurable_rootedLaw _ _ _)]
  simp only [eNorm_eq_self]
  rw [← rooted_eq hβ]
  rfl

/-- Late blocks: pointwise bound of the rate by volume, its square and the attachment
variance. -/
theorem late_pt {L : ℕ} (hL1 : 1 ≤ L) {β βy : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβy : βy ≤ β)
    (hG : 0 < flowG L β) (hζ : 0 < zetaReal L β) (hχ : 0 < chiReal L β)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (A : Finset (Fin 6 → ℤ)) :
    explorationRate L βy (fun _ => 1) (A : Set (Fin 6 → ℤ)) 0 ≤
      ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β) *
        (ENNReal.ofReal (normalizedVolume L β A) +
          ENNReal.ofReal (normalizedVolume L β A) ^ 2 +
          finLift (fun A => ENNReal.ofReal ((attachRate L β 1 A -
            volumeBiasedReal L β (finLift (attachRate L β 1))) ^ 2)) A) := by
  set G := flowG L β
  set ζ := zetaReal L β
  set x := chiReal L β
  have hmono : explorationRate L βy (fun _ => 1) (A : Set (Fin 6 → ℤ)) 0 ≤
      attachMoment L β A 1 := by
    rw [attach_eq L β A 0]
    unfold explorationRate
    rw [finLift_coe, finLift_coe]
    gcongr with i v
    exact twoPointOff_mono L hβy A i v
  refine hmono.trans ?_
  rw [finLift_coe, hmean]
  by_cases hA : A = ∅
  · subst hA
    simp [attachMoment, attachWeight]
  have hcard : (0 : ℝ) < A.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
  have hfin : attachMoment L β A 1 ≠ ⊤ := by
    rw [attach_eq L β A 0]
    refine ne_top_of_le_ne_top ?_ (explore_le hL1 β A 0)
    exact ENNReal.mul_ne_top (by simp) (susceptibility_lt_top hβ).ne
  have hχm : (volumeMoment L β 1).toReal = x := by
    rw [volumeMoment_one]
    exact (chiReal_coe L β).symm
  have hnv : normalizedVolume L β A = A.card / ζ := by
    simp [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ζ]
  set D := attachRate L β 1 A with hD
  have hMr : (attachMoment L β A 1).toReal = G * A.card * x * D := by
    rw [hD, attachRate, hχm]
    have hG' : G ≠ 0 := hG.ne'
    field_simp
    show _ = _ * G / G
    rw [mul_div_assoc, div_self hG', mul_one]
  rw [← ENNReal.ofReal_toReal hfin, hMr, hnv]
  have hu0 : 0 ≤ (A.card : ℝ) / ζ := by positivity
  rw [← ENNReal.ofReal_pow hu0, ← ENNReal.ofReal_add hu0 (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set w := (A.card : ℝ) / ζ
  have hcw : (A.card : ℝ) = ζ * w := by simp only [w]; field_simp
  rw [hcw]
  have hkey : w * D ≤ w + w ^ 2 + (D - 1) ^ 2 := by nlinarith [sq_nonneg (w - (D - 1))]
  have hGxζ : 0 ≤ G * x * ζ := by positivity
  calc G * (ζ * w) * x * D = (G * x * ζ) * (w * D) := by ring
    _ ≤ (G * x * ζ) * (w + w ^ 2 + (D - 1) ^ 2) := mul_le_mul_of_nonneg_left hkey hGxζ

theorem late_bound {L : ℕ} (hL1 : 1 ≤ L) {β βy : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβy : βy ≤ β)
    (hG : 0 < flowG L β) (hζ : 0 < zetaReal L β) (hχ : 0 < chiReal L β)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) {Cv d : ℝ}
    (h1 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)) ≤
      ENNReal.ofReal Cv)
    (h2 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ≤
      ENNReal.ofReal Cv)
    (heta : eta1 L β ≤ ENNReal.ofReal d) :
    volumeBiased L β (fun A => explorationRate L βy (fun _ => 1) A 0) ≤
      ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β) *
        (ENNReal.ofReal Cv + ENNReal.ofReal Cv + ENNReal.ofReal d) := by
  calc
    _ ≤ volumeBiased L β (fun A => ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β) *
        (ENNReal.ofReal (normalizedVolume L β A) +
          ENNReal.ofReal (normalizedVolume L β A) ^ 2 +
          finLift (fun A => ENNReal.ofReal ((attachRate L β 1 A -
            volumeBiasedReal L β (finLift (attachRate L β 1))) ^ 2)) A)) :=
      vb_mono hβ (late_pt hL1 hβ hβy hG hζ hχ hmean)
    _ = ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β) * (volumeBiased L β
          (fun A => ENNReal.ofReal (normalizedVolume L β A)) +
        volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) +
        eta1 L β) := by
      rw [vb_mul hβ, vb_add hβ, vb_add hβ]
      rfl
    _ ≤ _ := by gcongr

end Auxiliary2098
end Z6
