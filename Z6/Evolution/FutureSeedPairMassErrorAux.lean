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

/-! # Comparison of the two future seed masses -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary60

abbrev Site := Fin 6 → ℤ
abbrev Sample := (Bond → Bool) × (Bond → Bool)

private theorem measurable_seed (A : Finset Site) :
    Measurable (fun q : Sample => seedConfig A q.1 q.2) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  unfold seedConfig
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply e).comp measurable_snd
  · exact (measurable_pi_apply e).comp measurable_fst

theorem measurable_merged (A B : Finset Site) :
    Measurable (fun q : Sample =>
      ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a) := by
  classical
  have hm := (measurable_seed A).comp ((measurable_seed B).prodMk measurable_snd)
  apply Measurable.of_mem
  intro v
  simp only [mem_iUnion, exists_prop]
  apply measurableSet_setOfPred.mp
  simp only [ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter
    (Measurable.setOf ((measurable_set_mem v).comp ((Bridge.measurable_cluster a).comp hm)))

private theorem encard_product_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F H : Ω → Set Site) (hmF : Measurable F) (hmH : Measurable H) :
    (∫⁻ q in {q | F q ≠ H q}, ((F q).encard : ℝ≥0∞) * ((H q).encard : ℝ≥0∞) ∂μ) =
      ∑' (u : Site) (v : Site), μ {q | u ∈ F q ∧ v ∈ H q ∧ F q ≠ H q} := by
  classical
  let U (p : Site × Site) := {q | p.1 ∈ F q ∧ p.2 ∈ H q}
  have hm (p : Site × Site) : MeasurableSet (U p) :=
    (Measurable.setOf ((measurable_set_mem p.1).comp hmF)).inter
      (Measurable.setOf ((measurable_set_mem p.2).comp hmH))
  have hc (A : Set Site) : (A.encard : ℝ≥0∞) = ∑' a, if a ∈ A then 1 else 0 := by
    rw [← ENNReal.tsum_set_one, tsum_subtype A fun _ => (1 : ℝ≥0∞)]
    rfl
  have hp (q : Ω) : ((F q).encard : ℝ≥0∞) * ((H q).encard : ℝ≥0∞) =
      ∑' p, (U p).indicator (fun _ => (1 : ℝ≥0∞)) q := by
    rw [hc, hc, tsum_prod', ← ENNReal.tsum_mul_right]
    congr 1
    funext u
    rw [← ENNReal.tsum_mul_left]
    congr 1
    funext v
    simp only [U, indicator_apply, mem_ofPred_eq]
    split_ifs <;> simp_all
  simp_rw [hp]
  rw [lintegral_tsum (fun p => (measurable_const.indicator (hm p)).aemeasurable),
    tsum_prod']
  congr 1
  funext u
  congr 1
  funext v
  rw [lintegral_indicator (hm _), setLIntegral_one, Measure.restrict_apply (hm _)]
  congr 1
  ext q
  simp [U, and_assoc]

private theorem seed_zero_eq (L : ℕ) (b c : ℝ≥0) (A : Finset Site) (hA : A.Nonempty) :
    seedSpatialMoment L b c 0 A =
      susceptibility L b / (susceptibility L c * A.card) * ∑' u, futureJoinProb L b c A u := by
  have hn : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hχ : susceptibility L c ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L c)).ne'
  simp only [seedSpatialMoment, pow_zero, ENNReal.ofReal_one, one_mul, Finset.sum_const,
    nsmul_eq_mul, pow_two, div_eq_mul_inv]
  rw [ENNReal.mul_inv, ENNReal.mul_inv, ENNReal.mul_inv] <;> try simp [hn, hχ]
  calc _ = susceptibility L b * ((susceptibility L c)⁻¹ * (A.card : ℝ≥0∞)⁻¹) *
        ((A.card : ℝ≥0∞)⁻¹ * A.card) * ∑' u, futureJoinProb L b c A u := by ac_rfl
       _ = _ := by rw [ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), mul_one]

theorem weighted_sum_domination (L : ℕ) (b c : ℝ≥0) (A B : Finset Site)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (μ : Measure Sample) (F H : Sample → Set Site) (hmF : Measurable F) (hmH : Measurable H)
    (s : ℝ≥0∞) (hs : s = susceptibility L b ^ 2 /
      (susceptibility L c ^ 2 * (A.card : ℝ≥0∞) * B.card))
    (hdom : ∀ u v, s * μ {q | u ∈ F q ∧ v ∈ H q ∧ F q ≠ H q} ≤
      s * futureJoinProb L b c A u * futureJoinProb L b c B v) :
    s * (∫⁻ q in {q | F q ≠ H q}, ((F q).encard : ℝ≥0∞) * ((H q).encard : ℝ≥0∞) ∂μ) ≤
      seedSpatialMoment L b c 0 A * seedSpatialMoment L b c 0 B := by
  have hχ : susceptibility L c ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L c)).ne'
  have ha : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hb : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  rw [encard_product_integral _ _ _ hmF hmH, seed_zero_eq L b c A hA, seed_zero_eq L b c B hB]
  calc _ = ∑' u, ∑' v, s * μ {q | u ∈ F q ∧ v ∈ H q ∧ F q ≠ H q} := by
            simp only [ENNReal.tsum_mul_left]
       _ ≤ ∑' u, ∑' v, s * futureJoinProb L b c A u * futureJoinProb L b c B v :=
            tsum_le_tsum fun u => tsum_le_tsum (hdom u)
       _ = _ := by
            simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hs, pow_two, div_eq_mul_inv]
            simp (disch := first | left; positivity | right; positivity | simp [ha, hb, hχ]) only
              [ENNReal.mul_inv]
            ac_rfl

noncomputable abbrev pairEval (L : ℕ) (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) :=
  rootBracket L b (fun ω A =>
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
      ENNReal.ofReal (flowG L b * chiReal L b ^ 2)

noncomputable abbrev pairLift (f : Finset Site → Finset Site → ℝ≥0∞) :=
  fun A B : Set Site => finLift (fun A' => finLift (f A') B) A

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

private theorem join_shift (L : ℕ) (b c : ℝ≥0) (z : Site) (A : Finset Site) (v : Site) :
    futureJoinProb L b c (A.map (Equiv.addRight z).toEmbedding) (v + z) =
      futureJoinProb L b c A v := by
  classical
  let Az := A.map (Equiv.addRight z).toEmbedding
  let ν := (percolationMeasure L c).prod (percolationMeasure L (c - b))
  let S := {q : Sample | ∃ a ∈ Az, v + z ∈ cluster (seedConfig Az q.1 q.2) a}
  have hm : MeasurableSet S := by
    simp only [S, ofPred_exists, ofPred_and]
    exact MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter
      (Measurable.setOf ((measurable_set_mem (v + z)).comp
        ((Bridge.measurable_cluster a).comp (measurable_seed Az))))
  have hpres := (measurePreserving_shiftConfig L c z).prod
    (measurePreserving_shiftConfig L (c - b) z)
  change ν S = _
  rw [← hpres.measure_preimage hm.nullMeasurableSet]
  unfold futureJoinProb
  congr 1
  ext q
  change (∃ a ∈ Az, v + z ∈ cluster
    (seedConfig Az (shiftConfig z q.1) (shiftConfig z q.2)) a) ↔ _
  simp only [Az, shift_seed, Finset.mem_map, Equiv.toEmbedding_apply, show ∀ x : Site, Equiv.addRight z x = x + z from fun _ => rfl,
    exists_exists_and_eq_and, add_mem_cluster_shiftConfig_iff, mem_ofPred_eq]

theorem moment_shift (L : ℕ) (b c : ℝ≥0) (z : Site) (A : Finset Site) :
    seedSpatialMoment L b c 0 (A.map (Equiv.addRight z).toEmbedding) =
      seedSpatialMoment L b c 0 A := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simp
  rw [seed_zero_eq _ _ _ _ ha.map, seed_zero_eq _ _ _ _ ha, Finset.card_map]
  congr 1
  rw [← (Equiv.addRight z).tsum_eq (fun v => futureJoinProb L b c
    (A.map (Equiv.addRight z).toEmbedding) v)]
  exact tsum_congr fun v => join_shift L b c z A v

theorem lift_shift (f : Finset Site → ℝ≥0∞)
    (hf : ∀ z A, f (A.map (Equiv.addRight z).toEmbedding) = f A) (z : Site) (A : Set Site) :
    finLift f ((· + z) '' A) = finLift f A := by
  classical
  by_cases h : A.Finite
  · rw [← h.coe_toFinset]
    change finLift f ((Equiv.addRight z).toEmbedding '' _) = _
    rw [← Finset.coe_map, finLift_coe, finLift_coe, hf]
  · have h' : ¬ ((· + z) '' A).Finite := fun h' =>
      h (h'.of_finite_image (add_left_injective z).injOn)
    simp only [finLift, dite_eq_right h, dite_eq_right h']

private theorem pairEval_mono (L : ℕ) (b : ℝ≥0) {f g : Set Site → Set Site → ℝ≥0∞}
    (h : ∀ A B, f A B ≤ g A B) : pairEval L b f ≤ pairEval L b g := by
  unfold pairEval rootBracket
  gcongr with ω
  exact tsum_le_tsum fun B => mul_le_mul_right (h _ B) _

private theorem twice_mul_le (a b : ℝ≥0∞) : a * b + a * b ≤ a ^ 2 + b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  exact_mod_cast (show a * b + a * b ≤ a ^ 2 + b ^ 2 by
    simpa only [← add_mul, ← two_mul, mul_assoc] using two_mul_le_add_sq a b)

theorem pair_upper (L : ℕ) (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (D : Finset Site → ℝ≥0∞) (N : ℝ≥0∞)
    (h₁ : pairEval L b (fun A _ => finLift (fun A' => D A' ^ 2) A) ≤ N)
    (h₂ : pairEval L b (fun _ B => finLift (fun B' => D B' ^ 2) B) ≤ N) :
    pairEval L b (pairLift (fun A B => D A * D B)) ≤ N := by
  classical
  let f (A B : Finset Site) := D A * D B
  let g (A _B : Finset Site) := D A ^ 2
  let k (_A B : Finset Site) := D B ^ 2
  have hg : pairEval L b (pairLift g) ≤ N := (pairEval_mono L b (g := fun A _ =>
      finLift (fun A' => D A' ^ 2) A) fun A B => by
        by_cases ha : A.Finite <;> by_cases hb' : B.Finite <;>
          simp [pairLift, finLift, ha, hb', g]).trans h₁
  have hk : pairEval L b (pairLift k) ≤ N := (pairEval_mono L b (g := fun _ B =>
      finLift (fun B' => D B' ^ 2) B) fun A B => by
        by_cases ha : A.Finite <;> by_cases hb' : B.Finite <;>
          simp [pairLift, finLift, ha, hb', k]).trans h₂
  have h := pair_mono L b (fun A B => f A B + f A B) (fun A B => g A B + k A B)
    (fun A B _ _ _ => twice_mul_le (D A) (D B))
  rw [pair_add L b hb, pair_add L b hb] at h
  have h' := h.trans (add_le_add hg hk)
  rw [← two_mul, ← two_mul] at h'
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp h'

theorem pair_gap (L : ℕ) (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (upper lower : Finset Site → Finset Site → ℝ≥0∞)
    (h : ∀ A B, A.Nonempty → B.Nonempty → Disjoint A B → lower A B ≤ upper A B) :
    pairEval L b (pairLift (fun A B => upper A B - lower A B)) + pairEval L b (pairLift lower) ≤
      pairEval L b (pairLift upper) := by
  rw [← pair_add L b hb]
  exact pair_mono L b _ _ fun A B ha hb' hd => (tsub_add_cancel_of_le (h A B ha hb' hd)).le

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

private theorem rooted_one {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L b 1 = 1 := by
  let _ := isProbabilityMeasure_rootedLaw hb
  rw [← rooted_marginal hb]
  simp

private theorem rooted_rate_mean {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L b)
    (h : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) :
    (∫⁻ p, ENNReal.ofReal (finLift (attachRate L b 1) p.1) ∂rootedLaw L b) = 1 := by
  have hc : chiReal L b > 0 := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  let rate := finLift (attachRate L b 1)
  have hn (A : Set Site) : 0 ≤ rate A := by
    classical
    simp only [rate, finLift, attachRate]
    split_ifs <;> positivity
  let ψ (ω : Bond → Bool) := ((cluster ω 0).encard : ℝ≥0∞).toReal * rate (cluster ω 0)
  have hi : Integrable ψ (percolationMeasure L b) := by
    by_contra hni
    change (∫ ω, ψ ω ∂_) / chiReal L b = 1 at h
    simp [integral_undef hni] at h
  have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun ω =>
    mul_nonneg ENNReal.toReal_nonneg (hn (cluster ω 0))))
  rw [rooted_marginal hb (fun s => ENNReal.ofReal (rate s)), volumeBiased]
  change (∫ ω, ψ ω ∂_) / chiReal L b = 1 at h
  have hχ := (div_eq_one_iff_eq hc.ne').mp h
  rw [hχ, chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne] at he
  have heq : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ENNReal.ofReal (rate (cluster ω 0))
      ∂percolationMeasure L b) = susceptibility L b := by
    rw [he]
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω hω => ?_)
    simp only [ψ, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω]
  rw [heq]
  exact ENNReal.div_self (zero_lt_one.trans_le (one_le_susceptibility L b)).ne'
    (susceptibility_lt_top hb).ne

private theorem integral_norm_prod_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) :
    (∫⁻ p, ‖f p * g p‖ₑ ∂μ) ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have h := eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := μ) (φ := f) (f := g)
    (p := 2) (q := 2) (r := 1) (by norm_num)
  exact (lintegral_eNorm_le_eLpNorm_one (f := f • g)).trans h

private theorem weighted_square {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r d : Ω → ℝ) (hr : Measurable r) (hd : Measurable d)
    (hr₀ : ∀ p, 0 ≤ r p) (hd₀ : ∀ p, 0 ≤ d p)
    (hr₁ : (∫⁻ p, ENNReal.ofReal (r p) ∂μ) = 1)
    (hd₁ : (∫⁻ p, ENNReal.ofReal (d p) ∂μ) = 1)
    (B U V : ℝ) (hu : 0 ≤ U) (hv : 0 ≤ V) (hb : 0 ≤ B)
    (hr₂ : eLpNorm (fun p => r p - 1) 2 μ ≤ ENNReal.ofReal U)
    (hd₂ : eLpNorm (fun p => d p - 1) 2 μ ≤ ENNReal.ofReal V)
    (hdTop : eLpNorm d ⊤ μ ≤ ENNReal.ofReal B) :
    (∫⁻ p, ENNReal.ofReal (r p) * ENNReal.ofReal (d p) ^ 2 ∂μ) ≤
      ENNReal.ofReal (1 + V ^ 2 + (B + 1) * (U * V)) := by
  let X (p : Ω) := d p - 1
  let e (p : Ω) := r p - 1
  have hmX : Measurable X := hd.sub measurable_const
  have hdB : ∀ᵐ p ∂μ, d p ≤ B := by
    filter_upwards [ae_le_eLpNormEssSup (f := d) (μ := μ)] with p hp
    rw [eLpNorm_exponent_top hd.aestronglyMeasurable] at hdTop
    have hh := hp.trans hdTop
    rwa [← ofReal_norm, Real.norm_of_nonneg (hd₀ p), ENNReal.ofReal_le_ofReal_iff hb] at hh
  have hpoint : ∀ᵐ p ∂μ,
      ENNReal.ofReal (r p) * ENNReal.ofReal (d p) ^ 2 + 2 ≤
      ENNReal.ofReal (r p) + 2 * ENNReal.ofReal (d p) + ‖X p * X p‖ₑ +
        ENNReal.ofReal (B + 1) * ‖e p * X p‖ₑ := by
    filter_upwards [hdB] with p hp
    have h₁ : e p * X p * (d p + 1) ≤ |e p * X p| * (B + 1) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [hd₀ p])).trans
        (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    have h₂ : r p * d p ^ 2 + 2 ≤
        r p + 2 * d p + |X p * X p| + (B + 1) * |e p * X p| := by
      rw [abs_of_nonneg (mul_self_nonneg _)]
      dsimp only [X, e] at h₁ ⊢
      linarith only [h₁]
    have hh := ENNReal.ofReal_le_ofReal h₂
    have := hr₀ p
    have := hd₀ p
    simpa (disch := positivity) only [ENNReal.ofReal_add,
      ENNReal.ofReal_mul, ENNReal.ofReal_pow,
      ENNReal.ofReal_ofNat, ← Real.norm_eq_abs, ofReal_norm] using hh
  let K := ENNReal.ofReal (B + 1)
  have hXX := (integral_norm_prod_le μ X X).trans (mul_le_mul' hd₂ hd₂)
  have heX := (integral_norm_prod_le μ e X).trans (mul_le_mul' hr₂ hd₂)
  let I := ∫⁻ p, ENNReal.ofReal (r p) * ENNReal.ofReal (d p) ^ 2 ∂μ
  have hmain := lintegral_mono_ae hpoint
  have he : Measurable e := hr.sub measurable_const
  have hmXX : Measurable (fun p => ‖X p * X p‖ₑ) := (hmX.mul hmX).eNorm
  have hmeX : Measurable (fun p => ‖e p * X p‖ₑ) := (he.mul hmX).eNorm
  have hmK : Measurable (fun p => K * ‖e p * X p‖ₑ) := measurable_const.mul hmeX
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_add_right _ hmK, lintegral_add_right _ hmXX,
    lintegral_add_left hr.ennreal_ofReal, lintegral_const_mul _ hd.ennreal_ofReal,
    lintegral_const_mul _ hmeX,
    hr₁, hd₁, mul_one] at hmain
  have hfinal : I + 2 ≤
      (1 + (ENNReal.ofReal V) ^ 2 + K * (ENNReal.ofReal U * ENNReal.ofReal V)) + 2 := by
    calc _ ≤ _ := hmain
         _ ≤ 1 + 2 + (ENNReal.ofReal V * ENNReal.ofReal V) +
             K * (ENNReal.ofReal U * ENNReal.ofReal V) := by gcongr
         _ = _ := by rw [pow_two]; ac_rfl
  have hle := (ENNReal.add_le_add_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp hfinal
  simpa (disch := positivity) only [K, I, ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_pow, ENNReal.ofReal_one] using hle

theorem weighted_seed_bound (L : ℕ) (b c : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L b) (hmean : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1)
    (heta : eta1 L b ≤ ENNReal.ofReal (flowLambda L b)) (hlam : 0 ≤ flowLambda L b)
    (B V : ℝ) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hD : volumeBiased L b (finLift (seedSpatialMoment L b c 0)) = 1)
    (hX : eLpNorm (fun p : Set Site × Site => finLift
      (fun A => (seedSpatialMoment L b c 0 A).toReal - 1) p.1) 2 (rootedLaw L b) ≤ ENNReal.ofReal V)
    (hDTop : eLpNorm (fun p : Set Site × Site => finLift
      (fun A => (seedSpatialMoment L b c 0 A).toReal) p.1) ⊤ (rootedLaw L b) ≤ ENNReal.ofReal B) :
    volumeBiased L b (fun A => ENNReal.ofReal (finLift (attachRate L b 1) A) *
        finLift (fun A' => seedSpatialMoment L b c 0 A' ^ 2) A) ≤
      ENNReal.ofReal (1 + V ^ 2 + (B + 1) * (Real.sqrt (flowLambda L b) * V)) := by
  classical
  let μ := rootedLaw L b
  let _ := isProbabilityMeasure_rootedLaw hb
  let D := seedSpatialMoment L b c 0
  let r (p : Set Site × Site) := finLift (attachRate L b 1) p.1
  let d (p : Set Site × Site) := finLift (fun A => (D A).toReal) p.1
  have hr : Measurable r := (measurable_lift _).comp measurable_fst
  have hd : Measurable d := (measurable_lift _).comp measurable_fst
  have hr₀ (p : Set Site × Site) : 0 ≤ r p := by
    simp only [r, finLift, attachRate]
    split_ifs <;> positivity
  have hd₀ (p : Set Site × Site) : 0 ≤ d p := by
    simp only [d, finLift]
    split_ifs <;> positivity
  have hDr : (∫⁻ p, finLift D p.1 ∂μ) = 1 := (rooted_marginal hb _).trans hD
  have hDf : ∀ᵐ p ∂μ, finLift D p.1 < ⊤ :=
    ae_lt_top ((measurable_lift _).comp measurable_fst) (by rw [hDr]; simp)
  have heq : ∀ᵐ p ∂μ, ENNReal.ofReal (d p) = finLift D p.1 := by
    filter_upwards [support_shapes L b, hDf] with p ⟨A, _, hA⟩ hfin
    simpa only [d, ← hA, finLift_coe] using
      ENNReal.ofReal_toReal (show D A ≠ ⊤ by simpa only [← hA, finLift_coe] using hfin.ne)
  have hd₁ := (lintegral_congr_ae heq).trans hDr
  have hX' : eLpNorm (fun p => d p - 1) 2 μ ≤ ENNReal.ofReal V := by
    refine (eLpNorm_congr_ae ?_).trans_le hX
    filter_upwards [support_shapes L b] with p ⟨A, _, hA⟩
    simp only [d, D, ← hA, finLift_coe]
  have hr₂ : eLpNorm (fun p => r p - 1) 2 μ ≤ ENNReal.ofReal (Real.sqrt (flowLambda L b)) := by
    have hsq : (∫⁻ p, ‖r p - 1‖ₑ ^ (2 : ℕ) ∂μ) = eta1 L b := by
      rw [eta1, hmean, ← rooted_marginal hb]
      apply lintegral_congr_ae
      filter_upwards [support_shapes L b] with p ⟨A, _, hA⟩
      simp only [r, ← hA, finLift_coe, ← ofReal_norm, Real.norm_eq_abs]
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (f := fun p => r p - 1)
      (by norm_num) (by norm_num) ((hr.sub measurable_const).aestronglyMeasurable)]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two, hsq]
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hlam (by norm_num)]
    gcongr
  have hw := weighted_square μ r d hr hd hr₀ hd₀ (rooted_rate_mean hb hG hmean)
    hd₁ B (Real.sqrt (flowLambda L b)) V (Real.sqrt_nonneg _) hV hB hr₂ hX' hDTop
  rw [← rooted_marginal hb]
  refine (le_of_eq (lintegral_congr_ae ?_)).trans hw
  filter_upwards [support_shapes L b, heq] with p ⟨A, _, hA⟩ hp
  rw [hp]
  simp only [r, D, ← hA, finLift_coe]

theorem mean_seed_of_transport (L : ℕ) (b c : ℝ≥0)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hc : (c : ℝ≥0∞) < criticalIntensity L)
    (P : Finset Site → ℝ≥0∞) (hP : ∀ A, A.Nonempty → P A = seedSpatialMoment L b c 0 A)
    (htransport : volumeBiased L b (finLift P) = volumeBiased L c 1) :
    volumeBiased L b (finLift (seedSpatialMoment L b c 0)) = 1 := by
  rw [← rooted_one hc, ← htransport, ← rooted_marginal hb, ← rooted_marginal hb]
  apply lintegral_congr_ae
  filter_upwards [support_shapes L b] with p ⟨A, ha, hA⟩
  simp only [← hA, finLift_coe, hP A ha]

theorem normalize_pair_marginal {n a v : ℝ≥0∞} (hn : n ≠ 0) (hn' : n ≠ ⊤)
    (h : a = n * v) : a / n = v := by
  rw [h, mul_comm, ENNReal.mul_div_cancel_right hn hn']

theorem gap_of_bounds {u l x : ℝ≥0∞} {E R H : ℝ} (hR : 0 ≤ R)
    (hupper : u ≤ ENNReal.ofReal (1 + E)) (hlower : l = ENNReal.ofReal R)
    (hgap : x + l ≤ u) (hnum : 1 + E - R ≤ H) :
    u < ⊤ ∧ l < ⊤ ∧ x ≤ ENNReal.ofReal H := by
  refine ⟨hupper.trans_lt ENNReal.ofReal_lt_top, hlower ▸ ENNReal.ofReal_lt_top, ?_⟩
  have hx := hgap.trans hupper
  rw [hlower] at hx
  exact (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hx).trans
    (by rw [← ENNReal.ofReal_sub _ hR]; exact ENNReal.ofReal_le_ofReal hnum)

end Auxiliary60

end Z6
