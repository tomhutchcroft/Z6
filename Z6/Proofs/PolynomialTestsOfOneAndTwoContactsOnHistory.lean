module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Assembly.BetaLeFlowB
import Z6.Assembly.DeficitPositivity
import Z6.Assembly.FlowGFlowVBounds
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import all Z6.Evolution.StoppedPositiveLossBounds
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.DeletedPivotalScaledShellMomentsAux8
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux2
import Z6.Proofs.OneContactWeightedPolynomialThreshold
import Z6.Proofs.TwoContactPolynomialReductionToOne

/-!
# Polynomial contact tests on a history

The stopped estimates require entry data. Here we use their pointwise ingredients directly. The
high moment costs at most a constant times j^(-K₀), so the order of the split is chosen using K₀
as well as ε.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary2991.PolynomialTestsOfOneAndTwoContactsOnHistory

private abbrev Site := Fin 6 → ℤ

/-- The deleted shell estimate uses a single positive pivotal order when r is positive. -/
private theorem shell (r p : ℕ) (Cv Cp : ℝ) (hCv : 0 < Cv) :
    ∃ Cs : ℝ, ∀ (L : ℕ) (β : ℝ≥0), 1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L →
      (1 / 2 : ℝ) ≤ (β : ℝ) →
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 * r + 2 * p + 2 → volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cv) →
      (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
        (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
            pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
          ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u) →
      (1 ≤ r → ∀ (U : Finset Site) (u : Site),
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
          (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ (2 * r))
          ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cp * zetaReal L β ^ (((2 * r : ℕ) : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A =>
              ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (2 * r + 1))) ^ (1 / 2 : ℝ)) →
      ∀ (S : Finset Site) (u : Site),
        (∫⁻ ω, ∑' y : clusterOff S ω u,
          ENNReal.ofReal ((1 + normalizedVolume L β (clusterOff S ω u)) ^ p *
            (1 + scaledPivotalRatio L β (closeAt S ω) u ⟨y.val, y.property.2⟩) ^ r)
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cs * chiReal L β * (1 + flowTime L β) * flowB L β ^ r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨Cs, hCs⟩ := Auxiliary529.perL_zero p Cv hCv
    refine ⟨Cs, ?_⟩
    intro L β _ hβ _ hm _ _
    have ht : 0 ≤ flowTime L β := flowTime_nonneg (by simpa using hβ :
      ENNReal.ofReal (β : ℝ) < criticalIntensity L)
    exact hCs L β hβ ht (fun k hk hk' => hm k hk (by omega))
  · obtain ⟨Cs, hCs⟩ := Auxiliary529.perL_pos r p hr Cv Cp hCv
    refine ⟨Cs, ?_⟩
    intro L β hL hβ hhalf hm he hp
    have ht : 0 ≤ flowTime L β := flowTime_nonneg (by simpa using hβ :
      ENNReal.ofReal (β : ℝ) < criticalIntensity L)
    obtain ⟨hg, -, -, hv⟩ := flowG_flowV_bounds hL hβ
    exact hCs L β hL hβ hhalf (hhalf.trans (beta_le_flowB hL hβ)) ht hg hv hm he (hp hr)

private theorem rootMoment {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hζ : 0 ≤ zetaReal L β) (n j₁ j₂ : ℕ) (Cv : ℝ) (hCv : 0 < Cv)
    (hm : ∀ k : ℕ, 1 ≤ k → k ≤ n * j₁ + n * j₂ + 2 →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cv ∧
      volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
        ENNReal.ofReal Cv) :
    volumeBiased L β (fun A => ENNReal.ofReal (Auxiliary530.pw L β j₁ j₂ A ^ n)) ≤
      ENNReal.ofReal (2 ^ (n * j₁ + n * j₂ + 2) * (2 * Cv + max Cv 0)) := by
  have hvol (k : ℕ) (hk : k ≤ n * j₁ + n * j₂ + 1) :
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤
        ENNReal.ofReal Cv := by
    rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hβ]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.add_sub_cancel] using
      (hm (k + 1) (by omega) (by omega)).1)
  have hsp (k : ℕ) : Auxiliary530.spreadLift L β k =
      finLift (fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) := by
    simp only [Auxiliary530.spreadLift, shapeSpread, corrLength_sq, div_eq_inv_mul]
  refine Auxiliary530.moment_poly hβ hζ n j₁ j₂ Cv Cv hCv.le
    (by simpa only [pow_zero] using hvol 0 (by omega)) (hvol _ le_rfl)
    ?_
  rw [hsp]
  exact (hm (n * j₁ + n * j₂ + 1) (by omega) (by omega)).2

/-- The root and exterior moments give one factor of the shell count, uniformly in L. -/
private theorem highMoment {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n j₁ j₂ j₃ j₄ : ℕ) (Cv Cs c M R : ℝ) (hCv : 0 < Cv) (hc : 0 < c)
    (hg : c ≤ flowG L β) (hb : flowB L β ≤ M) (ht : 1 + flowTime L β ≤ R)
    (hκ : 0 ≤ clockScale L β)
    (hm : ∀ k : ℕ, 1 ≤ k → k ≤ n * j₁ + n * j₂ + 2 →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cv ∧
      volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
        ENNReal.ofReal Cv)
    (hsh : ∀ (S : Finset Site) (u : Site),
        (∫⁻ ω, ∑' y : clusterOff S ω u,
          ENNReal.ofReal ((1 + normalizedVolume L β (clusterOff S ω u)) ^ (n * j₃) *
            (1 + scaledPivotalRatio L β (closeAt S ω) u ⟨y.val, y.property.2⟩) ^ (n * j₄))
          ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cs * chiReal L β * (1 + flowTime L β) * flowB L β ^ (n * j₄))) :
    rootBracket L β (fun ω A =>
      ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
        (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
          ENNReal.ofReal (interaction L ((c : Site) - b)) * ∑' y : F.val,
            Auxiliary530.gfull L β j₁ j₂ j₃ j₄ ω A F c y ^ n) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤
      ENNReal.ofReal (max Cs 1 * (2 ^ (n * j₁ + n * j₂ + 2) * (2 * Cv + max Cv 0)) *
        c⁻¹ * (max M 1) ^ (n * j₄) * R) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 0 ≤ zetaReal L β := zero_le_one.trans (one_le_zetaReal hβ')
  have ht0 : 0 ≤ flowTime L β := flowTime_nonneg hβ'
  have hG := hc.trans_le hg
  have hB : 0 ≤ flowB L β := β.coe_nonneg.trans (beta_le_flowB hL hβ)
  have hCs : 0 < max Cs 1 := lt_max_of_lt_right one_pos
  have hmom := rootMoment hβ hζ n j₁ j₂ Cv hCv hm
  have hν : ∀ F : Set Site, 0 ≤ 1 + normalizedVolume L β F :=
    fun _ => add_nonneg zero_le_one (div_nonneg ENNReal.toReal_nonneg hζ)
  have hnum := Auxiliary530.one_numerator_le hL hβ (fun A _ hE => cluster_conditioning_indep L β A 0 hE)
    j₁ j₂ j₃ j₄ n (max Cs 1 * chiReal L β * (1 + flowTime L β) * flowB L β ^ (n * j₄))
    (Auxiliary530.pw_nonneg hζ j₁ j₂) hν hκ (fun S u =>
      (hsh S u).trans (ENNReal.ofReal_le_ofReal (by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left Cs 1) hχ.le) (by positivity))
          (pow_nonneg hB _))))
  have hX : (∑' A : Finset Site,
      percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        (((A : Set Site).encard : ℝ≥0∞) *
          ENNReal.ofReal (Auxiliary530.pw L β j₁ j₂ (A : Set Site) ^ n))) =
      susceptibility L β * volumeBiased L β (fun A => ENNReal.ofReal (Auxiliary530.pw L β j₁ j₂ A ^ n)) := by
    rw [volumeBiased_eq_tsum hβ, mul_comm, ENNReal.div_mul_cancel
      (zero_lt_one.trans_le (one_le_susceptibility L β)).ne' (susceptibility_lt_top hβ).ne]
  rw [hX] at hnum
  have hsusc : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hbound := hnum.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hmom))
  refine (Auxiliary530.final_calc hχ hG ht0 (pow_nonneg hB (n * j₄)) hCs.le hsusc hbound le_rfl).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_right_comm _ _ R, mul_right_comm _ c⁻¹ R]
  have hR : 0 ≤ R := (add_nonneg zero_le_one ht0).trans ht
  have hB' := hb.trans (le_max_left M 1)
  have hinv := one_div_le_one_div_of_le hc hg
  rw [one_div, one_div] at hinv
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hinv
    (by positivity) (by positivity)) (pow_le_pow_left₀ hB hB' _) (by positivity) (by positivity)

private theorem firstMoment {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hP : lossP L β < ⊤) {D : ℝ}
    (hl : ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ D) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C *
          (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β))) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ ENNReal.ofReal D := by
  have hQ := (deficit_positivity hL hβ).2.2.2.2.2.2.2.2
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ :
    ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hcontact := (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  rw [pair_loss_bracket_div L β _ hcontact]
  have hproduct : ENNReal.ofReal (flowG L β * chiReal L β) *
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) := by
    rw [← ENNReal.ofReal_mul (mul_pos hG hχ).le]
    congr 1
    ring
  have hp := mul_pos (pow_pos hG 2) (pow_pos hχ 3)
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← ENNReal.mul_inv (Or.inl hcontact)
    (Or.inl ENNReal.ofReal_ne_top), hproduct, ← div_eq_mul_inv, ← ENNReal.ofReal_toReal hP.ne,
    ← ENNReal.ofReal_div_of_pos hp]
  exact ENNReal.ofReal_le_ofReal
    ((div_le_div_of_nonneg_right (le_add_of_nonneg_right hQ) hp.le).trans hl)

private theorem splitEstimate {j ε K₀ C D : ℝ} {s : ℕ}
    (hj : 0 < j) (hj1 : j ≤ 1) (hε : 0 < ε) (hK : 1 ≤ K₀)
    (hs : K₀ + 1 ≤ s * ε) (hC : 0 < C) (hD : 0 < D) :
    ENNReal.ofReal (j ^ (-ε)) * ENNReal.ofReal (C * j) +
        ENNReal.ofReal (j ^ ((s : ℝ) * ε)) * ENNReal.ofReal (1 / 2) * ENNReal.ofReal C +
        ENNReal.ofReal (j ^ ((s : ℝ) * ε)) * ENNReal.ofReal (1 / 2) *
          ENNReal.ofReal (D * j ^ (-K₀)) ≤
      ENNReal.ofReal ((C + C / 2 + D / 2) * j ^ (1 - ε)) := by
  have h1 : j ^ (-ε) * j = j ^ (1 - ε) := by
    rw [show 1 - ε = -ε + 1 by ring, Real.rpow_add hj, Real.rpow_one]
  have h2 : j ^ ((s : ℝ) * ε) ≤ j ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_ge hj hj1 (by linarith)
  have h3 : j ^ ((s : ℝ) * ε) * j ^ (-K₀) ≤ j ^ (1 - ε) := by
    rw [← Real.rpow_add hj]
    exact Real.rpow_le_rpow_of_exponent_ge hj hj1 (by linarith)
  simp only [← ENNReal.ofReal_mul (by positivity : 0 ≤ j ^ (-ε))]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [congrArg (C * ·) h1, mul_le_mul_of_nonneg_left h2 hC.le,
    mul_le_mul_of_nonneg_left h3 hD.le]

/-- Split at j^(-ε). The two square terms use equal AM-GM coefficients. -/
private theorem threshold {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {j ε K₀ C D : ℝ} {s : ℕ}
    (hj : 0 < j) (hj1 : j ≤ 1) (hε : 0 < ε) (hK : 1 ≤ K₀)
    (hs : K₀ + 1 ≤ s * ε) (hC : 0 < C) (hD : 0 < D)
    (g : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :
    let Q (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
          (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
            ENNReal.ofReal (interaction L ((c : Site) - b)) *
              ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β)
    Q (fun _ A F _ _ => Y A F) ≤ ENNReal.ofReal (C * j) →
    Q (fun _ A F _ _ => Y A F ^ 2) ≤ ENNReal.ofReal C →
    Q (fun ω A F c y => g ω A F c y ^ (2 * s + 2)) ≤ ENNReal.ofReal (D * j ^ (-K₀)) →
    Q (fun ω A F c y => Y A F * g ω A F c y) ≤
      ENNReal.ofReal ((C + C / 2 + D / 2) * j ^ (1 - ε)) := by
  intro Q Y hY hY2 hmoment
  let t := ENNReal.ofReal (j ^ (-ε))
  let K := ENNReal.ofReal (j ^ ((s : ℝ) * ε))
  let a := ENNReal.ofReal (1 / 2)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have hab : 4 * a * a = 1 := by
    unfold a
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have ht : t ^ s * K = 1 := by
    unfold t K
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hj.le, ← Real.rpow_add hj,
      show -ε * (s : ℝ) + s * ε = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  have main := Auxiliary531.bound_abstract Q (Auxiliary531.one_mono L β _) (Auxiliary531.one_add L β _ hβ)
    (Auxiliary531.one_scal L β _) Y g (2 * s + 2) t K a a ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (fun _ _ _ _ _ => Auxiliary531.pointwise_bound _ _ _ _ _ _ s ha ENNReal.ofReal_ne_top
      ha ENNReal.ofReal_ne_top hab ht)
    (fun A _ _ x => ((Auxiliary531.meas_mergeRate_cluster L A x).div_const _).const_mul _)
    (fun A _ _ x => (((Auxiliary531.meas_mergeRate_cluster L A x).div_const _).pow_const 2).const_mul _)
  exact main.trans ((add_le_add (add_le_add (mul_le_mul' le_rfl hY) (mul_le_mul' le_rfl hY2))
    (mul_le_mul' le_rfl hmoment)).trans (splitEstimate hj hj1 hε hK hs hC hD))

-- Pointwise part of TwoContactPolynomialReductionToOne, with the entry parameters removed.
private theorem reduction {L : ℕ} {β : ℝ≥0} (j₁ j₂ j₃ j₄ : ℕ)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (hcs : 0 ≤ clockScale L β) :
        let G := flowG L β
        let χ := chiReal L β
        let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
            (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A F v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
                ENNReal.ofReal (interaction L ((c : Site) - b)) *
                  ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let g (ω : Bond → Bool) (A F : Set Site) (c y : Site) :=
          let q := (pivotalDist ω c y : ℝ) /
            (clockScale L β * Real.sqrt (normalizedVolume L β F))
          ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
            (1 + finLift (shapeSpread L β) A) ^ j₂ *
            (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)
        two (fun ω A F _ _ _ y => g ω A F (y 0) (y 1)) ≤
          (2 : ℝ≥0∞) ^ (j₄ + 1) * one (fun ω A F c y => Y A F * g ω A F c y) := by
  intro G χ two one Y g
  have hK : (2 : ℝ≥0∞) ^ j₄ ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hmain := Auxiliary532.core L β G χ hG hχ ((2 : ℝ≥0∞) ^ j₄) hK
    (fun ω A F c y => g ω A F c y) (by
      intro ω A F hF c hc d hd y hy
      obtain ⟨x, rfl⟩ := hF
      have hxc : x ∈ cluster ω c := (mem_cluster_comm ω x c).1 hc
      have hdc : d ∈ cluster ω c := Auxiliary532.cl_trans hxc hd
      have hyc : y ∈ cluster ω c := Auxiliary532.cl_trans hxc hy
      have htri := Auxiliary532.pivotalDist_triangle hdc hyc
      exact Auxiliary532.ofReal_poly_le j₄ (mul_nonneg hcs (Real.sqrt_nonneg _))
        (by exact_mod_cast htri) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [pow_succ]
  exact hmain

end Auxiliary2991.PolynomialTestsOfOneAndTwoContactsOnHistory

open Auxiliary2991.PolynomialTestsOfOneAndTwoContactsOnHistory

-- The pointwise argument uses the estimates underlying the two stopped statements,
-- without an entry or stopped window.
end Z6

end
