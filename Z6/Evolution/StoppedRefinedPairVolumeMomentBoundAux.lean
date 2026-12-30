module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Defs.Sec5
public import Z6.Evolution.FutureSeedPairMassErrorAux
public import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Refined stopped pair volume bounds

base:moments
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary73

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

private theorem clipped_le {x k r : ℝ≥0∞} (hx : x ≤ k + r) : x ≤ min x k + r := by
  rcases le_total x k with h | h
  · simp [min_eq_left h]
  · simpa [min_eq_right h] using hx

private theorem product_split {u v a b r s : ℝ≥0∞} (hu : u ≤ a + r) (hv : v ≤ b + s) :
    u * v ≤ min u a + a * min (v - 1) b + r * v + u * s := by
  have hm : min v b ≤ 1 + min (v - 1) b := by
    rw [← min_add_add_left]
    exact min_le_min (by rw [add_comm]; exact le_tsub_add) (le_add_left le_rfl)
  calc
    u * v ≤ (min u a + r) * v := by gcongr; exact clipped_le hu
    _ = min u a * v + r * v := add_mul _ _ _
    _ ≤ min u a * (min v b + s) + r * v := by gcongr; exact clipped_le hv
    _ = min u a * min v b + r * v + min u a * s := by rw [mul_add]; ac_rfl
    _ ≤ min u a * (1 + min (v - 1) b) + r * v + u * s := by gcongr; exact min_le_left _ _
    _ ≤ _ := by rw [mul_add, mul_one]; gcongr; exact min_le_right _ _

theorem pair_product_split {L : ℕ} {c : ℝ≥0} (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (u v r s : Finset Auxiliary60.Site → ℝ≥0∞) (a b : ℝ≥0∞) (ha : a ≠ ⊤)
    (hu : ∀ A, A.Nonempty → u A ≤ a + r A) (hv : ∀ B, B.Nonempty → v B ≤ b + s B) :
    pairEval L c (pairLift fun A B => u A * v B) ≤
      pairEval L c (pairLift fun A _ => min (u A) a) +
      a * pairEval L c (pairLift fun _ B => min (v B - 1) b) +
      pairEval L c (pairLift fun A B => r A * v B) +
      pairEval L c (pairLift fun A B => u A * s B) := by
  rw [← pair_scale L c a ha, ← pair_add L c hc, ← pair_add L c hc, ← pair_add L c hc]
  exact pair_mono L c _ _ fun A B hA hB _ => product_split (hu A hA) (hv B hB)

private theorem tail_weight_le (x : ℝ) :
    ENNReal.ofReal x * (if 2 < x then 1 else 0) ≤ 2 * ENNReal.ofReal ((x - 1) ^ 2) := by
  split_ifs with hx
  · rw [mul_one, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x - 2)])
  · simp

theorem biased_tail_weight_le {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) :
    volumeBiased L b (fun A => ENNReal.ofReal (finLift (attachRate L b 1) A) *
      finLift (fun F => if 2 < attachRate L b 1 F then 1 else 0) A) ≤ 2 * eta1 L b := by
  rw [eta1, hm, ← volumeBiased_const_mul hb]
  unfold volumeBiased
  gcongr with ω
  classical
  by_cases hf : (cluster ω 0).Finite
  · simpa only [finLift, dite_eq_left hf] using tail_weight_le (attachRate L b 1 hf.toFinset)
  · simp [finLift, hf]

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

noncomputable abbrev seedU (L : ℕ) (b c : ℝ≥0) (i : ℕ) (A : Finset Auxiliary60.Site) :=
  susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
    ∫⁻ q, (Auxiliary52.mass (Auxiliary52.later A q)) ^ (i + 1) ∂Auxiliary52.seedLaw L b c

theorem seed_zero (L : ℕ) (b c : ℝ≥0) (A : Finset Auxiliary60.Site) (hA : A.Nonempty) :
    seedU L b c 0 A = seedSpatialMoment L b c 0 A := by
  rw [← Auxiliary52.posOp_one L b c hA]
  simp [seedU, Auxiliary52.posOp]

private theorem seed_volume_mean {L : ℕ} (b c : ℝ≥0) (hc : (c : ℝ≥0∞) < criticalIntensity L)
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

theorem seedU_mean {L : ℕ} {b c : ℝ≥0} (hst : b ≤ c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (i : ℕ) :
    volumeBiased L b (finLift (seedU L b c i)) = ENNReal.ofReal
      ((volumeMoment L c (i+1)).toReal / (chiReal L c * zetaReal L c ^ i)) := by
  apply seed_volume_mean b c hc i
  exact Auxiliary52.pos_mean L hst hc
    (fun A => (A.encard : ℝ≥0∞) ^ i / ENNReal.ofReal (zetaReal L c) ^ i)
    ((Bridge.measurable_coe_encard.pow_const i).div_const _)

private theorem shift_seed (z : Site) (A : Finset Site) (q r : Bond → Bool) :
    seedConfig (A.map (Equiv.addRight z).toEmbedding) (shiftConfig z q) (shiftConfig z r) =
      shiftConfig z (seedConfig A q r) := by
  classical
  let Az := A.map (Equiv.addRight z).toEmbedding
  have hh (y : Site) : y + z ∈ Az ↔ y ∈ A := by simp [Az]
  ext e
  obtain ⟨e, rfl⟩ := (bondTranslate z).surjective e
  have he (y : Site) : y + z ∈ (bondTranslate z e).1 ↔ y ∈ e.1 := by
    change y + z ∈ e.1.map (· + z) ↔ _
    simp [Sym2.mem_map]
  have h₁ : (∃ a ∈ Az, a ∈ (bondTranslate z e).1) ↔ ∃ a ∈ A, a ∈ e.1 := by
    constructor
    · rintro ⟨v, hv, hv'⟩
      obtain ⟨v, rfl⟩ := (Equiv.addRight z).surjective v
      exact ⟨v, (hh v).mp hv, (he v).mp hv'⟩
    · rintro ⟨v, hv, hv'⟩
      exact ⟨v + z, (hh v).mpr hv, (he v).mpr hv'⟩
  have h₂ : (∀ x ∈ (bondTranslate z e).1, x ∈ Az) ↔ ∀ x ∈ e.1, x ∈ A := by
    constructor
    · intro h v hv
      exact (hh v).mp (h _ ((he v).mpr hv))
    · intro h v hv
      obtain ⟨v, rfl⟩ := (Equiv.addRight z).surjective v
      exact (hh v).mpr (h _ ((he v).mp hv))
  rw [shiftConfig_apply_bondTranslate]
  dsimp only [Az] at h₁ h₂
  simp only [seedConfig, shiftConfig_apply_bondTranslate, h₁, h₂]

private theorem measurable_later (A : Finset Site) : Measurable (Auxiliary52.later A) := by
  classical
  have hm : Measurable (fun q : Auxiliary52.Sample => seedConfig A q.1 q.2) := by
    refine measurable_pi_iff.mpr fun e => ?_
    unfold seedConfig
    split_ifs
    · exact measurable_const
    · exact (measurable_pi_apply e).comp measurable_snd
    · exact (measurable_pi_apply e).comp measurable_fst
  apply Measurable.of_mem
  intro v
  simp only [Auxiliary52.later, Set.mem_iUnion, exists_prop]
  apply measurableSet_setOfPred.mp
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter
    (Measurable.setOf ((measurable_set_mem v).comp ((Bridge.measurable_cluster a).comp hm)))

theorem seedU_shift (L : ℕ) (b c : ℝ≥0) (i : ℕ) (z : Auxiliary60.Site) (A : Finset Auxiliary60.Site) :
    seedU L b c i (A.map (Equiv.addRight z).toEmbedding) = seedU L b c i A := by
  classical
  let Az := A.map (Equiv.addRight z).toEmbedding
  have hm := measurable_later Az
  have he (q : Auxiliary60.Sample) :
      Auxiliary52.later Az (shiftConfig z q.1, shiftConfig z q.2) = (· + z) '' (Auxiliary52.later A q) := by
    ext v
    obtain ⟨v, rfl⟩ := (Equiv.addRight z).surjective v
    change v + z ∈ _ ↔ _
    simp only [Set.mem_image, add_left_inj, exists_eq_right, Auxiliary52.later, Az, shift_seed,
      Set.mem_iUnion, exists_prop, Finset.mem_map, Equiv.toEmbedding_apply,
      show ∀ x : Auxiliary60.Site, Equiv.addRight z x = x + z from fun _ => rfl,
      exists_exists_and_eq_and, add_mem_cluster_shiftConfig_iff]
  dsimp only [seedU]
  rw [Finset.card_map]
  congr 1
  let M := (measurePreserving_shiftConfig L c z).prod (measurePreserving_shiftConfig L (c - b) z)
  let f (q : Auxiliary60.Sample) := (Auxiliary52.mass (Auxiliary52.later Az q)) ^ (i+1)
  have hf : Measurable f := (Bridge.measurable_coe_encard.comp hm).pow_const (i+1)
  change (∫⁻ q, f q ∂(percolationMeasure L c).prod (percolationMeasure L (c-b))) = _
  refine (M.lintegral_comp hf).symm.trans ?_
  apply lintegral_congr
  intro q
  change (Auxiliary52.mass (Auxiliary52.later Az (shiftConfig z q.1, shiftConfig z q.2))) ^ _ = _
  rw [he, Auxiliary52.mass, (add_left_injective z).encard_image]

private theorem biased_ofReal {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (F : Set Auxiliary60.Site → ℝ) (hF : ∀ A, 0 ≤ F A)
    (hi : Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal * F (cluster ω 0))
      (percolationMeasure L b)) :
    volumeBiased L b (fun A => ENNReal.ofReal (F A)) = ENNReal.ofReal (volumeBiasedReal L b F) := by
  have hχ := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal] :
    ENNReal.ofReal (b : ℝ) < criticalIntensity L)
  rw [volumeBiasedReal, ENNReal.ofReal_div_of_pos hχ, chiReal_coe,
    ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => mul_nonneg ENNReal.toReal_nonneg (hF _))]
  unfold volumeBiased
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
  simp [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω]

theorem zero_order_marginal {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1)
    (hv : vRate L b = 3 * vbCov L b (attachRate L b 1)
      (fun A => normalizedVolume L b (A : Set Auxiliary60.Site)))
    (hv₀ : vRate L b ≤ 0) (j : ℕ) (hj : j ≤ 1) :
    volumeBiased L b (fun A => ENNReal.ofReal (finLift (attachRate L b 1) A) *
      ENNReal.ofReal (normalizedVolume L b A) ^ j) ≤ 1 := by
  let D := finLift (attachRate L b 1)
  have hD (A : Set Auxiliary60.Site) : 0 ≤ D A :=
    (Auxiliary49.finLift_attachRate_one_bounds hL hb (Auxiliary49.flowG_pos_of_mean_one hb hmean) A).1
  have hZ (A : Set Auxiliary60.Site) : 0 ≤ normalizedVolume L b A := by
    unfold normalizedVolume
    exact div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (one_le_zetaReal
      (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (b : ℝ) < criticalIntensity L)))
  interval_cases j
  · simp only [pow_zero, mul_one]
    rw [biased_ofReal hb D hD (Auxiliary49.integrable_weight_of_volumeBiasedReal_ne_zero _ (by rw [hmean]; norm_num)),
      hmean, ENNReal.ofReal_one]
  · have hi := Auxiliary49.integrable_weighted_attachRate_one hL hb hmean
    rw [Auxiliary49.vbCov_eq_weighted_mean_sub_one hb _ hmean hi] at hv
    simp only [pow_one, mul_comm (ENNReal.ofReal (finLift _ _)) _, ← ENNReal.ofReal_mul (hZ _)]
    rw [biased_ofReal hb _ (fun A => mul_nonneg (hZ A) (hD A)) hi, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    linarith only [hv, hv₀]

private theorem measurable_lift {R : Type*} [Zero R] [MeasurableSpace R] (f : Finset Site → R) :
    Measurable (finLift f) := by
  apply (measurable_const (a := (0 : R))).measurable_of_countable_ne
  refine Set.Countable.ofPred_finite.mono fun s hs => ?_
  by_contra hn
  exact hs (by simp [finLift, show ¬ s.Finite from hn])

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

theorem capped_excess {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (u : Finset Site → ℝ≥0∞) (a k : ℝ≥0∞)
    (hf : ∀ A, A.Nonempty → u A ≠ ⊤)
    (hmean : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1)
    (hu : eLpNorm (fun p : Set Site × Site => finLift (fun A => (u A).toReal - 1) p.1) 1
      (rootedLaw L b) ≤ k) :
    volumeBiased L b (fun A => ENNReal.ofReal (finLift (attachRate L b 1) A) *
      finLift (fun F => min (u F - 1) a) A) ≤ 2 * k + a * (2 * eta1 L b) := by
  let μ := rootedLaw L b
  let X (p : Set Site × Site) := finLift (fun A => (u A).toReal - 1) p.1
  let Y (p : Set Site × Site) := finLift (fun A =>
    ENNReal.ofReal ((attachRate L b 1 A - 1) ^ 2)) p.1
  have hX : Measurable X := (measurable_lift _).comp measurable_fst
  have hY : Measurable Y := (measurable_lift _).comp measurable_fst
  have hη : (∫⁻ p, Y p ∂μ) = eta1 L b := by rw [eta1, hmean, ← rooted_marginal hb]
  rw [← rooted_marginal hb]
  calc
    _ ≤ ∫⁻ p, 2 * ‖X p‖ₑ + a * (2 * Y p) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [support_shapes L b] with p ⟨F, hF, hp⟩
      simp only [← hp, X, Y, finLift_coe]
      by_cases h : 2 < attachRate L b 1 F
      · have ht := tail_weight_le (attachRate L b 1 F)
        rw [ite_eq_left h, mul_one] at ht
        exact le_add_left ((mul_le_mul' ht (min_le_right _ _)).trans_eq (mul_comm _ _))
      · have hrate : ENNReal.ofReal (attachRate L b 1 F) ≤ 2 := by
          simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (le_of_not_gt h)
        have hu' : u F - 1 ≤ ‖(u F).toReal - 1‖ₑ := by
          rw [← ENNReal.ofReal_toReal (hf F hF), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
            ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
        exact le_add_right (mul_le_mul' hrate ((min_le_left _ _).trans hu'))
    _ = 2 * (∫⁻ p, ‖X p‖ₑ ∂μ) + a * (2 * eta1 L b) := by
      rw [lintegral_add_left (hX.eNorm.const_mul (2 : ℝ≥0∞)), lintegral_const_mul _ hX.eNorm,
        lintegral_const_mul _ (hY.const_mul (2 : ℝ≥0∞)), lintegral_const_mul _ hY, hη]
    _ ≤ _ := by gcongr; exact lintegral_eNorm_le_eLpNorm_one.trans hu

theorem norm_seed_zero (L : ℕ) (b c : ℝ≥0) :
    eLpNorm (fun p : Set Site × Site => finLift (fun A => (seedU L b c 0 A).toReal - 1) p.1)
      1 (rootedLaw L b) =
    eLpNorm (fun p : Set Site × Site => finLift (fun A => (seedSpatialMoment L b c 0 A).toReal - 1) p.1)
      1 (rootedLaw L b) := by
  apply eLpNorm_congr_ae
  filter_upwards [support_shapes L b] with p ⟨A, hA, hp⟩
  simp only [← hp, finLift_coe, seed_zero L b c A hA]

end Z6.Auxiliary73

end
