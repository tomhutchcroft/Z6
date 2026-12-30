module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Evolution.FutureSeedPairMassErrorAux

/-! # Pair estimates for capped future volume marks -/

public section

open MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

namespace Auxiliary69

open Auxiliary60

private theorem measurable_finite_sum (L : ℕ) (A : Finset Site) (f : Finset Site → ℝ≥0∞) :
    Measurable fun ω => ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ (A : Set Site)},
      (A.card : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * finLift f B := by
  classical
  let term (B : Set Site) := (A.card : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * finLift f B
  let event (B : Finset Site) := {ω | (B : Set Site) ∈ clusters ω ∧ (B : Set Site) ≠ A}
  have hm (B : Finset Site) : MeasurableSet (event B) := by
    change MeasurableSet {ω | (∃ x, cluster ω x = (B : Set Site)) ∧ _}
    simp only [Set.ofPred_and, Set.ofPred_exists]
    exact (MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _).inter (MeasurableSet.const _)
  have heq (ω : Bond → Bool) : (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ (A : Set Site)},
      term B) = ∑' B : Finset Site, (event B).indicator (fun _ => term B) ω := by
    let s : Set (Set Site) := {B | B ∈ clusters ω ∧ B ≠ A}
    change (∑' B : s, term B) = _
    rw [tsum_subtype s term]
    have hinj : Function.Injective ((↑) : Finset Site → Set Site) := Finset.coe_injective
    rw [← hinj.tsum_eq (f := s.indicator term) (by
      intro B hB
      by_contra hn
      have hfin : ¬ B.Finite := fun hf => hn ⟨hf.toFinset, hf.coe_toFinset⟩
      exact hB (by simp [Set.indicator_apply, term, finLift, hfin]))]
    rfl
  change Measurable fun ω => ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ (A : Set Site)}, term B
  simp_rw [heq]
  exact Measurable.tsum fun B => measurable_const.indicator (hm B)

private theorem pair_add (L : ℕ) (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (f g : Finset Site → Finset Site → ℝ≥0∞) :
    pairEval L b (pairLift (fun A B => f A B + g A B)) =
      pairEval L b (pairLift f) + pairEval L b (pairLift g) := by
  classical
  let sumAt (F : Finset Site → Finset Site → ℝ≥0∞) (ω : Bond → Bool) (A : Set Site) :=
    (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * pairLift F A B) /
        (A.encard : ℝ≥0∞)
  have hadd (ω : Bond → Bool) (A : Set Site) :
      sumAt (fun A B => f A B + g A B) ω A = sumAt f ω A + sumAt g ω A := by
    unfold sumAt
    simp only [div_eq_mul_inv]
    rw [← add_mul, ← tsum_add]
    congr 1
    apply tsum_congr
    intro B
    rw [← mul_add]
    congr 1
    by_cases ha : A.Finite <;> by_cases hb' : (B : Set Site).Finite <;>
      simp [pairLift, finLift, ha, hb']
  have hmeas : AEMeasurable (fun ω => sumAt f ω (cluster ω 0)) (percolationMeasure L b) := by
    apply aemeasurable_comp_cluster hb
    intro A
    simpa only [sumAt, pairLift, finLift_coe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe] using
      (measurable_finite_sum L A (f A)).div_const (A.card : ℝ≥0∞)
  unfold pairEval rootBracket
  change (∫⁻ ω, sumAt (fun A B => f A B + g A B) ω (cluster ω 0) ∂_) / _ = _
  simp only [hadd, lintegral_add_left' hmeas, div_eq_mul_inv, add_mul]
  rfl

private theorem pair_mono (L : ℕ) (b : ℝ≥0) (f g : Finset Site → Finset Site → ℝ≥0∞)
    (hfg : ∀ A B, A.Nonempty → B.Nonempty → Disjoint A B → f A B ≤ g A B) :
    pairEval L b (pairLift f) ≤ pairEval L b (pairLift g) := by
  classical
  unfold pairEval rootBracket
  gcongr with ω
  apply tsum_le_tsum
  intro B
  apply mul_le_mul_right
  obtain ⟨⟨x, hx⟩, hne⟩ := B.property
  let A := cluster ω 0
  by_cases hA : A.Finite <;> by_cases hB : (B : Set Site).Finite
  all_goals change pairLift f A B ≤ pairLift g A B
  all_goals simp [pairLift, finLift, hA, hB]
  apply hfg
  · exact ⟨0, hA.mem_toFinset.mpr (mem_cluster_self ω 0)⟩
  · exact ⟨x, hB.mem_toFinset.mpr (hx ▸ mem_cluster_self ω x)⟩
  · refine Finset.disjoint_left.mpr fun y hy hy' => hne ?_
    have ha := hA.mem_toFinset.mp hy
    have hb' := hB.mem_toFinset.mp hy'
    rw [← hx] at hb' ⊢
    exact (cluster_eq_of_mem hb').symm.trans (cluster_eq_of_mem ha)

private theorem pair_scale (L : ℕ) (b : ℝ≥0) (k : ℝ≥0∞) (hk : k ≠ ⊤)
    (f : Finset Auxiliary60.Site → Finset Auxiliary60.Site → ℝ≥0∞) :
    pairEval L b (pairLift (fun A B => k * f A B)) = k * pairEval L b (pairLift f) := by
  have h (A B : Set Auxiliary60.Site) : pairLift (fun A B => k * f A B) A B = k * pairLift f A B := by
    by_cases ha : A.Finite <;> by_cases hb : B.Finite <;> simp [pairLift, finLift, ha, hb]
  unfold pairEval rootBracket
  simp_rw [h, mul_left_comm _ k, ENNReal.tsum_mul_left, div_eq_mul_inv, mul_assoc,
    lintegral_const_mul' k _ hk]
  rw [mul_assoc]

private theorem le_min_add_remainder {u a r : ℝ≥0∞} (hu : u ≤ a + r) :
    u ≤ min u a + r := by
  rcases le_total u a with h | h
  · simp [min_eq_left h]
  · simpa only [min_eq_right h] using hu

private theorem capped_product {u v a b r s : ℝ≥0∞} (hu : u ≤ a + r) (hv : v ≤ b + s) :
    u * v ≤ b * min u a + r * v + u * s := by
  calc
    u * v ≤ (min u a + r) * v := mul_le_mul_left (le_min_add_remainder hu) _
    _ = min u a * v + r * v := add_mul _ _ _
    _ ≤ min u a * (b + s) + r * v := by gcongr
    _ = b * min u a + r * v + min u a * s := by rw [mul_add, mul_comm _ b, add_right_comm]
    _ ≤ _ := by gcongr; exact min_le_left _ _

private theorem capped_one {u v a r : ℝ≥0∞} (hu : u ≤ a + r) :
    u * v ≤ min u a + a * (v - 1) + r * v := by
  calc
    u * v ≤ (min u a + r) * v := mul_le_mul_left (le_min_add_remainder hu) _
    _ = min u a * v + r * v := add_mul _ _ _
    _ ≤ min u a * (1 + (v - 1)) + r * v := by
      gcongr
      rw [add_comm]
      exact le_tsub_add
    _ ≤ _ := by rw [mul_add, mul_one]; gcongr; exact min_le_right _ _

theorem two_mark_estimate (L : ℕ) (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (u v r s : Finset Auxiliary60.Site → ℝ≥0∞) (a c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hu : ∀ A, A.Nonempty → u A ≤ a + r A) (hv : ∀ B, B.Nonempty → v B ≤ c + s B) :
    pairEval L b (pairLift (fun A B => u A * v B)) ≤
      c * pairEval L b (pairLift (fun A _ => min (u A) a)) +
      pairEval L b (pairLift (fun A B => r A * v B)) + pairEval L b (pairLift (fun A B => u A * s B)) := by
  have h := pair_mono L b (fun A B => u A * v B)
    (fun A B => (c * min (u A) a + r A * v B) + u A * s B)
    (fun A B hA hB _ => capped_product (hu A hA) (hv B hB))
  rwa [pair_add L b hb, pair_add L b hb, pair_scale L b c hc] at h

theorem one_mark_estimate (L : ℕ) (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (u v r : Finset Auxiliary60.Site → ℝ≥0∞) (a : ℝ≥0∞) (ha : a ≠ ⊤)
    (hu : ∀ A, A.Nonempty → u A ≤ a + r A) :
    pairEval L b (pairLift (fun A B => u A * v B)) ≤
      pairEval L b (pairLift (fun A _ => min (u A) a)) +
      a * pairEval L b (pairLift (fun _ B => v B - 1)) +
      pairEval L b (pairLift (fun A B => r A * v B)) := by
  have h := pair_mono L b (fun A B => u A * v B)
    (fun A B => min (u A) a + a * (v B - 1) + r A * v B)
    (fun A _ hA _ _ => capped_one (hu A hA))
  rwa [pair_add L b hb, pair_add L b hb, pair_scale L b a ha] at h

private theorem rooted_marginal {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → ℝ≥0∞) :
    ∫⁻ p, f p.1 ∂rootedLaw L b = volumeBiased L b f := by
  rw [lintegral_rootedLaw_eq_volumeBiased hb]
  unfold volumeBiased
  congr 1
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω h => ?_)
  simp only [ENNReal.tsum_set_const, ← mul_assoc, ENNReal.mul_inv_cancel
    (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' h, one_mul]

private theorem support_shapes (L : ℕ) (b : ℝ≥0) :
    ∀ᵐ p ∂rootedLaw L b, ∃ A : Finset Site, A.Nonempty ∧ (A : Set Site) = p.1 := by
  rw [rootedLaw, Measure.ae_sum_iff]
  rintro ⟨A, w⟩
  by_cases h : A.Nonempty
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact ⟨A, h, rfl⟩
  · rw [measure_cluster_eq_and_mem, Set.indicator_of_notMem
      (show w ∉ (A : Set Site) from fun hw => h ⟨w, hw⟩)]
    simp

private theorem measurable_lift {R : Type*} [Zero R] [MeasurableSpace R] (f : Finset Site → R) :
    Measurable (finLift f) := by
  apply (measurable_const (a := (0 : R))).measurable_of_countable_ne
  refine Set.Countable.ofPred_finite.mono fun s hs => ?_
  by_contra hn
  exact hs (by simp [finLift, show ¬ s.Finite from hn])

private theorem integral_norm_prod_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) :
    (∫⁻ p, ‖f p * g p‖ₑ ∂μ) ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have h := eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := μ) (φ := f) (f := g)
    (p := 2) (q := 2) (r := 1) (by norm_num)
  exact (lintegral_eNorm_le_eLpNorm_one (f := f • g)).trans h

theorem rate_norm {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) {k : ℝ} (hk : 0 ≤ k)
    (heta : eta1 L b ≤ ENNReal.ofReal k) :
    eLpNorm (fun p : Set Site × Site => finLift (attachRate L b 1) p.1 - 1) 2 (rootedLaw L b)
      ≤ ENNReal.ofReal (Real.sqrt k) := by
  let r (p : Set Site × Site) := finLift (attachRate L b 1) p.1
  have hr : Measurable r := (measurable_lift _).comp measurable_fst
  have hsq : (∫⁻ p, ‖r p - 1‖ₑ ^ (2 : ℕ) ∂rootedLaw L b) = eta1 L b := by
    rw [eta1, hmean, ← rooted_marginal hb]
    apply lintegral_congr_ae
    filter_upwards [support_shapes L b] with p ⟨A, _, hA⟩
    simp only [r, ← hA, finLift_coe, ← ofReal_norm, Real.norm_eq_abs]
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  change eLpNorm (fun p => r p - 1) _ _ ≤ _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (f := fun p => r p - 1)
    (by norm_num) (by norm_num) ((hr.sub measurable_const).aestronglyMeasurable)]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two, hsq]
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hk (by norm_num)]
  gcongr

private theorem ofReal_rate_le (r : ℝ) : ENNReal.ofReal r ≤ 1 + ‖r - 1‖ₑ := by
  rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (r - 1)])

theorem capped_marginal {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (u : Finset Site → ℝ≥0∞) (a k : ℝ≥0∞)
    (hr : eLpNorm (fun p : Set Site × Site => finLift (attachRate L b 1) p.1 - 1) 2
      (rootedLaw L b) ≤ k) :
    volumeBiased L b (fun K => ENNReal.ofReal (finLift (attachRate L b 1) K) *
      finLift (fun A => min (u A) a) K) ≤ volumeBiased L b (finLift u) + k * a := by
  let μ := rootedLaw L b
  let _ := isProbabilityMeasure_rootedLaw hb
  let e (p : Set Site × Site) := finLift (attachRate L b 1) p.1 - 1
  have hm : Measurable (fun p : Set Site × Site => finLift u p.1) := (measurable_lift _).comp measurable_fst
  have he : Measurable e := ((measurable_lift _).comp measurable_fst).sub measurable_const
  rw [← rooted_marginal hb, ← rooted_marginal hb]
  calc
    _ ≤ ∫⁻ p, finLift u p.1 + ‖e p‖ₑ * a ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [support_shapes L b] with p ⟨A, _, hA⟩
      simp only [← hA, finLift_coe, e]
      calc
        _ ≤ (1 + ‖attachRate L b 1 A - 1‖ₑ) * min (u A) a :=
          mul_le_mul_left (ofReal_rate_le _) _
        _ ≤ _ := by rw [add_mul, one_mul]; gcongr <;> apply_rules [min_le_left, min_le_right]
    _ = (∫⁻ p, finLift u p.1 ∂μ) + (∫⁻ p, ‖e p‖ₑ ∂μ) * a := by
      rw [lintegral_add_left hm, lintegral_mul_const _ he.eNorm]
    _ ≤ _ := by
      gcongr
      exact lintegral_eNorm_le_eLpNorm_one.trans
        ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans hr)

theorem excess_marginal {L : ℕ} {b c : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (k v : ℝ≥0∞)
    (hr : eLpNorm (fun p : Set Site × Site => finLift (attachRate L b 1) p.1 - 1) 2
      (rootedLaw L b) ≤ k)
    (hD : volumeBiased L b (finLift (seedSpatialMoment L b c 0)) = 1)
    (hX : eLpNorm (fun p : Set Site × Site => finLift
      (fun A => (seedSpatialMoment L b c 0 A).toReal - 1) p.1) 2 (rootedLaw L b) ≤ v) :
    volumeBiased L b (fun K => ENNReal.ofReal (finLift (attachRate L b 1) K) *
      finLift (fun A => seedSpatialMoment L b c 0 A - 1) K) ≤ v + k * v := by
  let μ := rootedLaw L b
  let _ := isProbabilityMeasure_rootedLaw hb
  let D := seedSpatialMoment L b c 0
  let X (p : Set Site × Site) := finLift (fun A => (D A).toReal - 1) p.1
  let e (p : Set Site × Site) := finLift (attachRate L b 1) p.1 - 1
  have hmX : Measurable X := (measurable_lift _).comp measurable_fst
  have hDr : (∫⁻ p, finLift D p.1 ∂μ) = 1 := (rooted_marginal hb _).trans hD
  have hDf : ∀ᵐ p ∂μ, finLift D p.1 < ⊤ :=
    ae_lt_top ((measurable_lift _).comp measurable_fst) (by rw [hDr]; simp)
  rw [← rooted_marginal hb]
  calc
    _ ≤ ∫⁻ p, ‖X p‖ₑ + ‖e p * X p‖ₑ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [support_shapes L b, hDf] with p ⟨A, _, hA⟩ hf
      rw [← hA, finLift_coe] at hf
      have hd : D A - 1 ≤ ‖(D A).toReal - 1‖ₑ := by
        rw [← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      simp only [X, e, ← hA, finLift_coe, eNorm_mul]
      calc
        _ ≤ (1 + ‖attachRate L b 1 A - 1‖ₑ) * ‖(D A).toReal - 1‖ₑ :=
          mul_le_mul' (ofReal_rate_le _) hd
        _ = _ := by rw [add_mul, one_mul]
    _ = (∫⁻ p, ‖X p‖ₑ ∂μ) + (∫⁻ p, ‖e p * X p‖ₑ ∂μ) := lintegral_add_left hmX.eNorm _
    _ ≤ _ := add_le_add (lintegral_eNorm_le_eLpNorm_one.trans
      ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans hX))
      ((integral_norm_prod_le μ e X).trans (mul_le_mul' hr hX))

theorem cap_left_le (L : ℕ) (b : ℝ≥0) (f : Finset Site → ℝ≥0∞) :
    pairEval L b (pairLift (fun A _ => f A)) ≤ pairEval L b (fun A _ => finLift f A) := by
  unfold pairEval rootBracket
  gcongr with ω
  apply tsum_le_tsum
  intro B
  apply mul_le_mul_right
  by_cases hA : (cluster ω 0).Finite <;> by_cases hB : (B : Set Site).Finite <;>
    simp [pairLift,finLift,hA,hB]

theorem excess_right_le (L : ℕ) (b : ℝ≥0) (f g : Finset Site → ℝ≥0∞)
    (hfg : ∀ A, A.Nonempty → f A = g A) :
    pairEval L b (pairLift (fun _ B => f B)) ≤ pairEval L b (fun _ B => finLift g B) := by
  unfold pairEval rootBracket
  gcongr with ω
  apply tsum_le_tsum
  intro B
  apply mul_le_mul_right
  obtain ⟨⟨x, hx⟩, _⟩ := B.property
  by_cases hA : (cluster ω 0).Finite <;> by_cases hB : (B : Set Site).Finite <;>
    simp [pairLift,finLift,hA,hB]
  rw [hfg _ ⟨x, hB.mem_toFinset.mpr (hx ▸ mem_cluster_self ω x)⟩]

theorem time_mono {L : ℕ} {a b : ℝ≥0} (hab : a ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : flowTime L a ≤ flowTime L b := by
  have ha : ENNReal.ofReal (a : ℝ) < criticalIntensity L := by
    rw [ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.coe_le_coe.mpr hab).trans_lt hb
  apply Real.log_le_log (chiReal_pos ha)
  simpa only [chiReal_coe] using ENNReal.toReal_mono (susceptibility_lt_top hb).ne
    (susceptibility_mono L hab)

theorem flowG_le_two {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hb₀ : 1 / 2 ≤ (b : ℝ)) (hV : (b : ℝ) ^ 2 * flowG L b ^ 2 ≤ flowV L b) :
    flowG L b ≤ 2 := by
  have hχ := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (b : ℝ) < _)
  have htree := volumeMoment_le_tree L b (k := 2) (by decide)
  change volumeMoment L b 2 ≤ (1 : ℕ) * susceptibility L b ^ 3 at htree
  simp only [Nat.cast_one, one_mul, volumeMoment_two] at htree
  have hm := ENNReal.toReal_mono (ENNReal.pow_ne_top (susceptibility_lt_top hb).ne) htree
  rw [volumeSecondMoment_toReal_eq hb, ENNReal.toReal_pow, ← chiReal_coe] at hm
  have hV₁ : flowV L b ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hχ)).2
    apply le_of_mul_le_mul_left (a := chiReal L b) _ hχ
    simpa only [pow_succ, mul_comm] using hm
  have hbt : (1/2 : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right hbt (sq_nonneg (flowG L b))]

theorem sqrt_integral_le {L : ℕ} {b c : ℝ≥0} (hbc : b ≤ c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (hb : 0 < (b : ℝ)) (a : ℝ)
    (hwindow : ∀ x : ℝ≥0, b ≤ x → x ≤ c → 0 < flowG L x ∧
      (eta1 L x).toReal ≤ a)
    (hJ : IntervalIntegrable (fun x => flowG L x * chiReal L x *
      Real.sqrt (eta1 L x.toNNReal).toReal) volume (b : ℝ) (c : ℝ)) :
    (∫ x in (b : ℝ)..(c : ℝ), flowG L x * chiReal L x *
      Real.sqrt (eta1 L x.toNNReal).toReal) ≤ Real.sqrt a * (flowTime L c - flowTime L b) := by
  have local_est (x : ℝ) (hx : x ∈ Icc (b : ℝ) c) :
      HasDerivAt (flowTime L) (flowG L x * chiReal L x) x ∧
      0 ≤ flowG L x * chiReal L x ∧ (eta1 L x.toNNReal).toReal ≤ a := by
    have hx₀ := hb.trans_le hx.1
    have hx' := Real.coe_toNNReal x hx₀.le
    have hbx : b ≤ x.toNNReal := by exact_mod_cast (show (b : ℝ) ≤ (x.toNNReal : ℝ) by simpa only [hx'] using hx.1)
    have hxc : x.toNNReal ≤ c := by exact_mod_cast (show (x.toNNReal : ℝ) ≤ c by simpa only [hx'] using hx.2)
    obtain ⟨hG, he⟩ := hwindow x.toNNReal hbx hxc
    rw [hx'] at hG
    have hβ := (ENNReal.ofReal_le_ofReal hx.2).trans_lt
      (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (c : ℝ) < criticalIntensity L)
    have hp := mul_pos hG (chiReal_pos hβ)
    have hd := derivWithin_flowTime hx₀.le hβ
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx₀)] at hd
    exact ⟨hd ▸ (differentiableAt_of_deriv_ne_zero (hd.trans_ne hp.ne')).hasDerivAt, hp.le, he⟩
  have hd x hx := ((local_est x hx).1).const_mul (Real.sqrt a)
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (show (b : ℝ) ≤ c from hbc)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (show (b : ℝ) ≤ c from hbc)).mp hJ)
    (fun x hx => by
      obtain ⟨_, hw, he⟩ := local_est x (Ioo_subset_Icc_self hx)
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) hw).trans_eq (mul_comm _ _))
  simpa only [mul_sub] using h

theorem seed_volume_mean {L : ℕ} (b c : ℝ≥0) (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (i : ℕ) :
    let Site := Fin 6 → ℤ
    let law := (percolationMeasure L c).prod (percolationMeasure L (c - b))
    let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
    let Z := ENNReal.ofReal (zetaReal L c) ^ i
    let mark := fun A : Set Site => (A.encard : ℝ≥0∞) ^ i / Z
    let P := fun (A : Finset Site) =>
      susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
        ∫⁻ q, ((later A q).encard : ℝ≥0∞) * mark (later A q) ∂law
    let U := fun (A : Finset Site) =>
      susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * Z) *
        ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂law
    volumeBiased L b (finLift P) = volumeBiased L c mark →
      volumeBiased L b (finLift U) = ENNReal.ofReal
        ((volumeMoment L c (i + 1)).toReal / (chiReal L c * zetaReal L c ^ i)) := by
  intro Site law later Z mark P U htrans
  have hζ := one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (c : ℝ) < criticalIntensity L)
  have hZ : Z ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hZf : Z ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have scale {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ≥0∞) :
      (∫⁻ q, X q * (X q ^ i / Z) ∂μ) = (∫⁻ q, X q ^ (i+1) ∂μ) / Z := by
    simp only [div_eq_mul_inv, ← mul_assoc, ← pow_succ', lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ)]
  have e : P = U := by
    funext A
    dsimp only [P, U, mark]
    rw [scale law (fun q => ((later A q).encard : ℝ≥0∞))]
    simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inr hZf) (Or.inr hZ)]
    ac_rfl
  rw [← e, htrans]
  change (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      (((cluster ω 0).encard : ℝ≥0∞) ^ i / Z) ∂percolationMeasure L c) / _ = _
  rw [scale (percolationMeasure L c) (fun ω => ((cluster ω 0).encard : ℝ≥0∞))]
  change volumeMoment L c (i+1) / Z / susceptibility L c = _
  rw [chiReal_coe, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_mul, ENNReal.ofReal_pow,
    ENNReal.ofReal_toReal (volumeMoment_lt_top hc _).ne, ENNReal.ofReal_toReal (susceptibility_lt_top hc).ne]
  · change volumeMoment L c (i + 1) / Z / susceptibility L c = volumeMoment L c (i + 1) / (susceptibility L c * Z)
    simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inr hZf) (Or.inr hZ)]
    ac_rfl
  all_goals first | positivity |
    exact mul_pos (ENNReal.toReal_pos (by exact (zero_lt_one.trans_le (one_le_susceptibility L c)).ne')
      (susceptibility_lt_top hc).ne) (pow_pos (by linarith) _)

end Auxiliary69

end Z6

end
