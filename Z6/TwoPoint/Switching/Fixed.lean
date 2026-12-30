module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Switching.Side
public import Z6.TwoPoint.Library

/-!
# The small side at one intensity
Source: `tp:small`, `eq:tp-small` and step 4.
-/

public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Switching

theorem le_of_volume_lt {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) {A : Set Pt}
    (hA : A.Finite) {h : ℝ}
    (hh : normalizedVolume L β A < h) :
    (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal (h * zetaReal L β) := by
  rw [normalizedVolume, div_lt_iff₀ (zeta_pos hs)] at hh
  have ht : (A.encard : ℝ≥0∞) ≠ ⊤ := by
    have := Set.encard_ne_top_iff.2 hA
    simpa using this
  rw [← ENNReal.ofReal_toReal ht]
  exact ENNReal.ofReal_le_ofReal hh.le

theorem side_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) (R : ℝ)
    (x : Pt) : side L β R x < ⊤ :=
  (side_le hL hb hs x le_rfl R).trans_lt ENNReal.ofReal_lt_top

/-- One of the two clusters is small. -/
theorem pinnedMean_small_le_side {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β)
    (h : ℝ) (x : Pt) :
    pinnedMean L β x (fun A B => if BothLarge L β h A B then 0 else contact L A B) ≤
      (side L β (h * zetaReal L β) x).toReal + (side L β (h * zetaReal L β) (-x)).toReal := by
  set R := h * zetaReal L β with hR
  have hm1 : Measurable (closedTest L x (smallTest R)) :=
    measurable_closedTest L x _ (measurable_small R)
  have hm2 : Measurable fun ω => closedTest L (-x) (smallTest R) (shiftConfig (-x) ω) :=
    (measurable_closedTest L (-x) _ (measurable_small R)).comp (shiftConfig (-x)).measurable
  have hf1 := (side_lt_top hL hb hs R x).ne
  have hf2 := (side_lt_top hL hb hs R (-x)).ne
  have hf2' := hf2
  rw [side_neg] at hf2'
  have hi1 := integrable_toReal_of_lintegral_ne_top hm1.aemeasurable hf1
  have hi2 := integrable_toReal_of_lintegral_ne_top hm2.aemeasurable hf2'
  have e1 : ∫ ω, (closedTest L x (smallTest R) ω).toReal ∂percolationMeasure L β =
      (side L β R x).toReal := integral_toReal hm1.aemeasurable (ae_lt_top hm1 hf1)
  have e2 : ∫ ω, (closedTest L (-x) (smallTest R) (shiftConfig (-x) ω)).toReal
      ∂percolationMeasure L β = (side L β R (-x)).toReal := by
    rw [side_neg]; exact integral_toReal hm2.aemeasurable (ae_lt_top hm2 hf2')
  rw [← e1, ← e2, ← integral_add hi1 hi2]
  unfold pinnedMean
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) (hi1.add hi2) ?_
  · dsimp only [Pi.zero_apply]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  · filter_upwards [ae_all_clusters_finite hs] with ω hfin
    by_cases heq : cluster ω 0 = cluster ω x
    · rw [ite_eq_left heq]; positivity
    · rw [ite_eq_right heq]
      by_cases hbig : BothLarge L β h (cluster ω 0) (cluster ω x)
      · rw [ite_eq_left hbig]; positivity
      · rw [ite_eq_right hbig, small_eq, closedTest_neg, ite_eq_right heq, ite_eq_right heq]
        rcases not_and_or.1 hbig with h1 | h1
        · have h2 := le_of_volume_lt hs (hfin 0) (not_le.1 h1)
          rw [ite_eq_left h2, mul_one]
          exact le_add_of_nonneg_right ENNReal.toReal_nonneg
        · have h2 := le_of_volume_lt hs (hfin x) (not_le.1 h1)
          rw [ite_eq_left h2, mul_one]
          exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem rarePiece_eq (L : ℕ) (β : ℝ≥0) (h : ℝ) : rarePiece L β h =
    piece L β ⌈nCut L β * h ^ (1/4 : ℝ)⌉₊ (h * zetaReal L β) := rfl

theorem aBond_mul_nCut {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) :
    aBond L β * nCut L β = flowG L β * chiReal L β := by
  rw [nCut, mul_div_cancel₀ _ (aBond_pos hL hb).ne']

/-- Source: `eq:tp-small`. -/
theorem pin_small {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) {h : ℝ}
    (hk : 2 ≤ nCut L β * h ^ (1/4 : ℝ)) (x : Pt) :
    corrLength L β ^ 6 / (flowG L β * chiReal L β ^ 2) *
        pinnedMean L β x (fun A B => if BothLarge L β h A B then 0 else contact L A B) ≤
      2 * h ^ (1/4 : ℝ) * scaledMu L β x + rareTerm L β h x := by
  set η := h ^ (1/4 : ℝ) with hη
  set R := h * zetaReal L β with hR
  have hG := flowG_pos hL hs
  have hc := chi_pos hs
  have hnn : ∀ y, 0 ≤ aBond L β * (nCut L β * η) * tau L β y +
      chiReal L β ^ 2 * tri L β ⌈nCut L β * η⌉₊ R y := fun y =>
    add_nonneg (mul_nonneg (mul_nonneg (aBond_pos hL hb).le (by linarith))
      ENNReal.toReal_nonneg) (mul_nonneg (sq_nonneg _) (tri_nonneg hs _ R y))
  have hside : ∀ y, (side L β R y).toReal ≤ aBond L β * (nCut L β * η) * tau L β y +
      chiReal L β ^ 2 * tri L β ⌈nCut L β * η⌉₊ R y := fun y =>
    ENNReal.toReal_le_of_le_ofReal (hnn y) (side_le hL hb hs y hk R)
  have htau : tau L β (-x) = tau L β x := by unfold tau; rw [twoPoint_neg]
  have h1 := hside x
  have h2 := hside (-x)
  rw [htau, tri_neg] at h2
  have h3 := (pinnedMean_small_le_side hL hb hs h x).trans (add_le_add h1 h2)
  have hpre : 0 ≤ corrLength L β ^ 6 / (flowG L β * chiReal L β ^ 2) :=
    div_nonneg (pow_nonneg (corrLength_nonneg L β) 6) (by positivity)
  refine (mul_le_mul_of_nonneg_left h3 hpre).trans (le_of_eq ?_)
  have hrare : rareTerm L β h x = 2 * (flowG L β)⁻¹ * corrLength L β ^ 6 *
      tri L β ⌈nCut L β * η⌉₊ R x := rfl
  have hm : scaledMu L β x = corrLength L β ^ 6 * (tau L β x / chiReal L β) := rfl
  rw [hrare, hm, ← mul_assoc (aBond L β), aBond_mul_nCut hL hb]
  field_simp
  ring

theorem sum_tri {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hs : Subcritical L β) (k : ℕ) (R : ℝ) :
    ∑' x, ENNReal.ofReal (tri L β k R x) = ENNReal.ofReal (∑' u, piece L β k R u) := by
  have hμ : ∀ y : Pt, ∑' x, ENNReal.ofReal (normalizedTwoPoint L β (x - y)) = 1 := by
    intro y
    refine ((Equiv.subRight y).tsum_eq
      (fun x => ENNReal.ofReal (normalizedTwoPoint L β x))).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L β)
        (summable_normalizedTwoPoint hs), tsum_normalizedTwoPoint hs, ENNReal.ofReal_one]
  simp_rw [ofReal_tri hs]
  rw [tsum_comm]
  have : ∀ w : Pt, ∑' x : Pt, ∑' u : Pt, ENNReal.ofReal (interaction L w) *
      (ENNReal.ofReal (piece L β k R u) * ENNReal.ofReal (normalizedTwoPoint L β (x - w - u))) =
      ENNReal.ofReal (interaction L w) * ∑' u, ENNReal.ofReal (piece L β k R u) := by
    intro w
    rw [tsum_comm, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    simp only [sub_sub]
    rw [hμ, mul_one]
  simp_rw [this]
  rw [ENNReal.tsum_mul_right, tsum_interaction hL, one_mul,
    ENNReal.ofReal_tsum_of_nonneg (piece_nonneg hs k R) (summable_piece hs k R)]

/-- Source: `tp:small`, step 4, first display. -/
theorem biased_small {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) {η : ℝ}
    (hk : 2 ≤ nCut L β * η) (R : ℝ) :
    volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) *
        (if (K.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then 1 else 0)) ≤
      ENNReal.ofReal (η + (flowG L β)⁻¹ * ∑' u, piece L β ⌈nCut L β * η⌉₊ R u) := by
  have hG := flowG_pos hL hs
  have hc := chi_pos hs
  have hp : 0 ≤ ∑' u, piece L β ⌈nCut L β * η⌉₊ R u := tsum_nonneg (piece_nonneg hs _ R)
  have hD : 0 < flowG L β * chiReal L β ^ 2 := by positivity
  have hD0 : ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 hD).ne'
  have hak : 0 ≤ aBond L β * (nCut L β * η) := mul_nonneg (aBond_pos hL hb).le (by linarith)
  rw [← ENNReal.mul_le_mul_iff_right hD0 ENNReal.ofReal_ne_top, ← side_sum hL hs]
  refine (tsum_le_tsum fun x => side_le hL hb hs x hk R).trans ?_
  have hsplit : ∀ x, ENNReal.ofReal (aBond L β * (nCut L β * η) * tau L β x +
      chiReal L β ^ 2 * tri L β ⌈nCut L β * η⌉₊ R x) =
      ENNReal.ofReal (aBond L β * (nCut L β * η)) * twoPoint L β x +
      ENNReal.ofReal (chiReal L β ^ 2) * ENNReal.ofReal (tri L β ⌈nCut L β * η⌉₊ R x) := by
    intro x
    have h1 : 0 ≤ aBond L β * (nCut L β * η) * tau L β x := mul_nonneg hak ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_add h1
      (mul_nonneg (sq_nonneg _) (tri_nonneg hs _ R x)), ENNReal.ofReal_mul hak,
      ENNReal.ofReal_mul (sq_nonneg _), tau, ENNReal.ofReal_toReal (twoPoint_ne_top L β x)]
  have hchi : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hs).ne]
  simp_rw [hsplit]
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_twoPoint, sum_tri hL hs,
    hchi, ← ENNReal.ofReal_mul hak, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg hak hc.le) (mul_nonneg (sq_nonneg _) hp),
    ← ENNReal.ofReal_mul hD.le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← mul_assoc (aBond L β), aBond_mul_nCut hL hb]
  field_simp

/-- The mass below the cutoff, from the second moment of the attachment rate. -/
theorem mass_small {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) {h η lam : ℝ}
    (hk : 2 ≤ nCut L β * η) (hη : 0 < η) (hlam : eta1 L β ≤ ENNReal.ofReal lam)
    (hlam2 : lam ≤ η ^ 2) :
    volumeBiased L β (fun A => if normalizedVolume L β A < h then 1 else 0) ≤
      ENNReal.ofReal (3 * η + (flowG L β)⁻¹ *
        ∑' u, piece L β ⌈nCut L β * η⌉₊ (h * zetaReal L β) u) := by
  set R := h * zetaReal L β with hR
  set D : Set Pt → ℝ := finLift (attachRate L β 1) with hDdef
  have hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 :=
    (moment_generator hL hs).2.1
  have hG := flowG_pos hL hs
  have hp : 0 ≤ (flowG L β)⁻¹ * ∑' u, piece L β ⌈nCut L β * η⌉₊ R u :=
    mul_nonneg (inv_pos.2 hG).le (tsum_nonneg (piece_nonneg hs _ R))
  set F1 : Set Pt → ℝ≥0∞ := fun K => ENNReal.ofReal (D K) *
    (if (K.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then 1 else 0) with hF1
  set F2 : Set Pt → ℝ≥0∞ := finLift fun A =>
    ENNReal.ofReal ((attachRate L β 1 A - volumeBiasedReal L β (finLift (attachRate L β 1))) ^ 2)
    with hF2
  have hpt : ∀ K : Set Pt, K.Finite → (if normalizedVolume L β K < h then (1 : ℝ≥0∞) else 0) ≤
      F1 K + (ENNReal.ofReal η + ENNReal.ofReal η⁻¹ * F2 K) := by
    intro K hK
    split_ifs with hlt
    · have h1 : F1 K = ENNReal.ofReal (D K) := by
        simp only [hF1]; rw [ite_eq_left (le_of_volume_lt hs hK hlt), mul_one]
      have hDK : D K = attachRate L β 1 hK.toFinset := by simp [hDdef, finLift, hK]
      have h2 : F2 K = ENNReal.ofReal ((D K - 1) ^ 2) := by
        rw [hDK]; simp only [hF2, hmean]; simp [finLift, hK]
      have hD0 : 0 ≤ D K := (Auxiliary45.finLift_attachRate_one_bounds hL hs hG K).1
      rw [h1, h2, ← ENNReal.ofReal_mul (inv_pos.2 hη).le,
        ← ENNReal.ofReal_add hη.le (by positivity), ← ENNReal.ofReal_add hD0 (by positivity),
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : 2 * (1 - D K) ≤ η + η⁻¹ * (D K - 1) ^ 2 := by
        have h4 : η + η⁻¹ * (D K - 1) ^ 2 - 2 * (1 - D K) = η⁻¹ * (η - (1 - D K)) ^ 2 := by
          field_simp; ring
        have h5 : 0 ≤ η⁻¹ * (η - (1 - D K)) ^ 2 := by positivity
        linarith
      rcases le_total (D K) 1 with h4 | h4
      · linarith
      · have : 0 ≤ η + η⁻¹ * (D K - 1) ^ 2 := by positivity
        linarith
    · exact zero_le
  have hχ0 : susceptibility L β ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hχt : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hs).ne
  have hmono : volumeBiased L β (fun A => if normalizedVolume L β A < h then 1 else 0) ≤
      volumeBiased L β F1 + (ENNReal.ofReal η + ENNReal.ofReal η⁻¹ * volumeBiased L β F2) := by
    unfold volumeBiased
    have hae1 : AEMeasurable (fun ω => ((cluster ω 0).encard : ℝ≥0∞) * F1 (cluster ω 0))
        (percolationMeasure L β) :=
      aemeasurable_comp_cluster' hs fun K => (K.encard : ℝ≥0∞) * F1 K
    have hae2 : AEMeasurable (fun ω => ((cluster ω 0).encard : ℝ≥0∞) * F2 (cluster ω 0))
        (percolationMeasure L β) :=
      aemeasurable_comp_cluster' hs fun K => (K.encard : ℝ≥0∞) * F2 K
    have hint : ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
        (if normalizedVolume L β (cluster ω 0) < h then 1 else 0) ∂percolationMeasure L β ≤
        ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F1 (cluster ω 0) ∂percolationMeasure L β +
        (susceptibility L β * ENNReal.ofReal η + ENNReal.ofReal η⁻¹ *
          ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F2 (cluster ω 0) ∂percolationMeasure L β) := by
      rw [susceptibility, ← lintegral_mul_const _ measurable_encard_cluster,
        ← lintegral_const_mul'' _ hae2,
        ← lintegral_add_left (measurable_encard_cluster.mul_const _),
        ← lintegral_add_left' hae1]
      refine lintegral_mono_ae ((ae_all_clusters_finite hs).mono fun ω hfin => ?_)
      refine (mul_le_mul_right (hpt _ (hfin 0)) _).trans (le_of_eq ?_)
      ring
    refine (ENNReal.div_le_div_right hint _).trans (le_of_eq ?_)
    have e : susceptibility L β * ENNReal.ofReal η / susceptibility L β = ENNReal.ofReal η := by
      rw [mul_comm, ENNReal.mul_div_cancel_right hχ0 hχt]
    rw [ENNReal.add_div, ENNReal.add_div, e, mul_div_assoc]
  have hF2le : volumeBiased L β F2 ≤ ENNReal.ofReal lam := hlam
  refine hmono.trans ?_
  have hlast : ENNReal.ofReal η⁻¹ * volumeBiased L β F2 ≤ ENNReal.ofReal η := by
    refine (mul_le_mul_right hF2le _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_pos.2 hη).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc η⁻¹ * lam ≤ η⁻¹ * η ^ 2 := mul_le_mul_of_nonneg_left hlam2 (inv_pos.2 hη).le
      _ = η := by field_simp
  refine (add_le_add (biased_small hL hb hs hk R) (add_le_add le_rfl hlast)).trans ?_
  rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Z6.TwoPoint.Switching
end
