module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
public import Z6.Evolution.FutureSeedPairMassErrorAux
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Model.Monotonicity

/-!
# Spatial moments at the first exit

Pair integral and scalar window estimates for base:spatial-moments#exit-closure.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary101

open Auxiliary60 (Site pairEval pairLift)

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
  let S := {q : Auxiliary60.Sample | ∃ a ∈ Az, v + z ∈ cluster (seedConfig Az q.1 q.2) a}
  have hm : MeasurableSet S := by
    simp only [S, ofPred_exists, ofPred_and]
    exact MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter
      (Measurable.setOf ((measurable_set_mem (v + z)).comp
        ((Bridge.measurable_cluster a).comp (Auxiliary59.measurable_seedConfig Az))))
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

private theorem spatialMoment_shift (L : ℕ) (b t : ℝ≥0) (p : ℕ) (z : Site) (A : Finset Site) :
    seedSpatialMoment L b t p (A.map (Equiv.addRight z).toEmbedding) =
      seedSpatialMoment L b t p A := by
  classical
  simp only [seedSpatialMoment, Finset.card_map, Finset.sum_map, Equiv.toEmbedding_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  refine ((Equiv.addRight z).tsum_eq (fun v => ENNReal.ofReal
    (‖latticeEuclid (v - (u + z))‖ ^ p) * futureJoinProb L b t
      (A.map (Equiv.addRight z).toEmbedding) v)).symm.trans ?_
  apply tsum_congr
  intro v
  change ENNReal.ofReal (‖latticeEuclid ((v + z) - (u + z))‖ ^ p) * _ = _
  rw [add_sub_add_right_eq_sub]
  exact congrArg (_ * ·) (join_shift L b t z A v)

private theorem pairEval_add {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (F G : Set Site → Set Site → ℝ≥0∞) :
    pairEval L b (fun A B => F A B + G A B) = pairEval L b F + pairEval L b G := by
  unfold pairEval
  simp only [mul_add]
  rw [← ENNReal.add_div]
  congr 1
  exact Auxiliary45.rootBracket_pair_add hb
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * F A B)
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * G A B)

private theorem pairEval_swap {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → Set Site → ℝ≥0∞)
    (hF : ∀ z A B, F ((· + z) '' A) ((· + z) '' B) = F A B)
    (hzero : ∀ A B, ¬A.Finite ∨ ¬B.Finite → F A B = 0) :
    pairEval L b F = pairEval L b (fun A B => F B A) := by
  unfold pairEval
  congr 1
  rw [← Auxiliary45.lintegral_pair_row_eq_rootBracket hb F,
    ← Auxiliary45.lintegral_pair_row_eq_rootBracket hb (fun A B => F B A)]
  have h := Auxiliary45.pair_mass_transport (fun A B => mergeRate L A B * F A B)
    (fun z A B => by rw [Auxiliary45.mergeRate_shift, hF])
    (fun x y => Auxiliary45.measurable_pair_of_zero_infinite
      (fun A B => if A = B then 0 else mergeRate L A B * F A B)
      (fun A B hA => by simp [hzero A B (Or.inl hA)])
      (fun A B hB => by simp [hzero A B (Or.inr hB)]) x y) L b
  simp only [mul_assoc]
  refine h.trans (lintegral_congr fun ω => tsum_congr fun B => ?_)
  rw [Auxiliary45.mergeRate_symm]

-- The integral is linear on finite-cluster functions and preserves their pointwise order.
private theorem pairLift_mono {F G : Finset Site → Finset Site → ℝ≥0∞}
    (h : ∀ A B, F A B ≤ G A B) (A B : Set Site) :
    pairLift F A B ≤ pairLift G A B := by
  classical
  by_cases hA : A.Finite <;> by_cases hB : B.Finite <;> simp [pairLift, finLift, hA, hB, h]

private theorem pairEval_mono {L : ℕ} {s : ℝ≥0} {F G : Set Site → Set Site → ℝ≥0∞}
    (h : ∀ A B, F A B ≤ G A B) : pairEval L s F ≤ pairEval L s G := by
  unfold pairEval rootBracket
  gcongr with ω
  exact tsum_le_tsum fun B => mul_le_mul_right (h _ B) _

theorem pairLift_add {L : ℕ} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (F G : Finset Site → Finset Site → ℝ≥0∞) :
    pairEval L s (pairLift (fun A B => F A B + G A B)) =
      pairEval L s (pairLift F) + pairEval L s (pairLift G) := by
  classical
  convert pairEval_add hs (pairLift F) (pairLift G) using 2
  funext A B
  by_cases hA : A.Finite <;> by_cases hB : B.Finite <;> simp [pairLift, finLift, hA, hB]

theorem pairLift_mul {L : ℕ} {s : ℝ≥0} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (F : Finset Site → Finset Site → ℝ≥0∞) :
    pairEval L s (pairLift (fun A B => c * F A B)) = c * pairEval L s (pairLift F) := by
  classical
  have heq : pairLift (fun A B => c * F A B) = fun A B => c * pairLift F A B := by
    funext A B
    by_cases hA : A.Finite <;> by_cases hB : B.Finite <;> simp [pairLift, finLift, hA, hB]
  unfold pairEval rootBracket
  rw [heq, ← mul_div_assoc, ← lintegral_const_mul' c _ hc]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  exact tsum_congr fun B => by dsimp only; ac_rfl

private theorem pairLift_sum {L : ℕ} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (I : Finset ℕ) (F : ℕ → Finset Site → Finset Site → ℝ≥0∞) :
    pairEval L s (pairLift (fun A B => ∑ j ∈ I, F j A B)) =
      ∑ j ∈ I, pairEval L s (pairLift (F j)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [pairLift, finLift, pairEval, rootBracket, apply_dite]
  | insert j I hj ih =>
      simp only [Finset.sum_insert hj]
      rw [pairLift_add hs, ih]

private theorem pairLift_one_le {L : ℕ} (hL : 1 ≤ L) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) :
    pairEval L s (pairLift (fun _ _ => 1)) ≤ 1 := by
  have hsub : ENNReal.ofReal (s : ℝ) < criticalIntensity L := by simpa using hs
  obtain ⟨hfin, hd, _⟩ := attachment_normalization_of_inputs.{0}
    (fun _ _ _ J hJ f _ hb => merger_generator_deriv J hJ f hb)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL hs
  let R := rootBracket L s (fun ω A =>
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B)
  have hg : flowG L s * chiReal L s ^ 2 = R.toReal := by
    unfold flowG
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 s s.coe_nonneg)]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (chiReal_pos hsub).ne')
  have hmass : pairEval L s (fun _ _ => 1) ≤ 1 := by
    simp only [pairEval, mul_one, hg, ENNReal.ofReal_toReal hfin.ne, R]
    exact ENNReal.div_self_le_one
  refine (pairEval_mono (L := L) (s := s) (G := fun _ _ => 1) ?_).trans hmass
  intro A B
  classical
  by_cases hA : A.Finite <;> by_cases hB : B.Finite <;> simp [pairLift, finLift, hA, hB]

private theorem seed_end_swap {L : ℕ} {s t : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    pairEval L s (pairLift (fun A _ => seedSpatialMoment L s t p A)) =
      pairEval L s (pairLift (fun _ B => seedSpatialMoment L s t p B)) := by
  classical
  let f := seedSpatialMoment L s t p
  let F := pairLift (fun A _ => f A)
  have inv : ∀ z A B, F ((· + z) '' A) ((· + z) '' B) = F A B := by
    intro z A B
    change finLift (fun A' => finLift (fun _ => f A') ((· + z) '' B)) ((· + z) '' A) =
      finLift (fun A' => finLift (fun _ => f A') B) A
    simp only [Auxiliary60.lift_shift (fun _ => f _) (fun _ _ => rfl) z]
    exact Auxiliary60.lift_shift _ (fun w C => by simp only [f, spatialMoment_shift]) z A
  have hz : ∀ A B : Set Site, ¬A.Finite ∨ ¬B.Finite → F A B = 0 := by
    rintro A B (h | h) <;> simp [F, finLift, h]
  refine (pairEval_swap hs F inv hz).trans ?_
  congr 1
  funext A B
  by_cases hA : A.Finite <;> by_cases hB : B.Finite <;> simp [F, f, pairLift, finLift, hA, hB]

theorem moment_nonneg (L : ℕ) (β : ℝ≥0) (p : ℕ) : 0 ≤ twoPointMoment L β p :=
  tsum_nonneg fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _) (normalizedTwoPoint_nonneg L β z)

theorem window_threshold {g Cw CH B : ℝ} (hg : 0 < g) (hB : 0 ≤ B) :
    ∃ η > (0 : ℝ), ∀ d : ℝ, 0 < d → d ≤ η →
      d ≤ 1 / 20 ∧ Cw * d * Real.log (1 / d) ≤ 1 / 32 ∧
        d ^ (0.213 : ℝ) ≤ g / (B + 1) ∧ |CH| / g ^ 2 * d ^ (0.026 : ℝ) + |CH| * d ≤ 1 := by
  have hlog : Tendsto (fun d : ℝ => Cw * d * Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, mul_zero, zero_mul, neg_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul Cw).neg
  have hp (r : ℝ) (hr : 0 < r) : Tendsto (fun d : ℝ => d ^ r) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x ^ r) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ r)) :=
      (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow hr.ne'] using h
  have hbad : Tendsto (fun d : ℝ => |CH| / g ^ 2 * d ^ (0.026 : ℝ) + |CH| * d)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero, id_eq] using
      (((hp 0.026 (by norm_num)).const_mul (|CH| / g ^ 2)).add
        ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul |CH|))
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, d ≤ 1 / 20 ∧ Cw * d * Real.log (1 / d) ≤ 1 / 32 ∧
      d ^ (0.213 : ℝ) ≤ g / (B + 1) ∧ |CH| / g ^ 2 * d ^ (0.026 : ℝ) + |CH| * d ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 20),
      hlog.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)),
      (hp 0.213 (by norm_num)).eventually (gt_mem_nhds (div_pos hg (by positivity : 0 < B + 1))),
      hbad.eventually (gt_mem_nhds zero_lt_one)] with d hd h₁ h₂ h₃
    exact ⟨hd.2.le, h₁.le, h₂.le, h₃.le⟩
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact ⟨η / 2, half_pos hη, fun d hd hdη => hsub ⟨hd, hdη.trans_lt (half_lt_self hη)⟩⟩

private theorem seed_unnormalize {L N j : ℕ} {s t : ℝ≥0} {q D : ℝ}
    (hξ : 0 < corrLength L t) (hj : j ≤ N) (A B : Finset Site)
    (h : seedRadialMoment L s t (2 * j) A * seedRadialMoment L s t (2 * N - 2 * j) B ≤
      ENNReal.ofReal q * (seedRadialMoment L s t (2 * N) A + seedRadialMoment L s t (2 * N) B) +
        ENNReal.ofReal D) :
    seedSpatialMoment L s t (2 * j) A * seedSpatialMoment L s t (2 * N - 2 * j) B ≤
      ENNReal.ofReal q * (seedSpatialMoment L s t (2 * N) A + seedSpatialMoment L s t (2 * N) B) +
        ENNReal.ofReal D * ENNReal.ofReal (corrLength L t ^ (2 * N)) := by
  let ξ := corrLength L t
  let e (p : ℕ) := ENNReal.ofReal (ξ ^ p)
  have he (p : ℕ) : e p ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hξ p)).ne'
  have hx (p : ℕ) (C : Finset Site) :
      seedRadialMoment L s t p C * e p = seedSpatialMoment L s t p C :=
    ENNReal.div_mul_cancel (he p) ENNReal.ofReal_ne_top
  have hp : e (2 * j) * e (2 * N - 2 * j) = e (2 * N) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hξ.le _), ← pow_add]
    congr 2
    omega
  calc
    _ = (seedRadialMoment L s t (2 * j) A * seedRadialMoment L s t (2 * N - 2 * j) B) *
        e (2 * N) := by
          rw [← hp, ← hx (2 * j) A, ← hx (2 * N - 2 * j) B]
          ac_rfl
    _ ≤ _ * e (2 * N) := mul_le_mul_left h _
    _ = _ := by
      rw [add_mul, mul_assoc (ENNReal.ofReal q), add_mul, hx, hx]

theorem mixed_pair_bound {L N : ℕ} {s t : ℝ≥0} {q D E Bnd : ℝ}
    (hL : 1 ≤ L) (hs : (s : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L t)
    (hq : 0 ≤ q) (hD : 0 ≤ D) (hE : 0 ≤ E) (hBnd : 0 ≤ Bnd)
    (hgood : ∀ A B : Finset Site, seedRadialMoment L s t 2 A ≤ 2 →
      seedRadialMoment L s t 2 B ≤ 2 → ∀ j : ℕ, 1 ≤ j → j < N →
      seedRadialMoment L s t (2 * j) A * seedRadialMoment L s t (2 * N - 2 * j) B ≤
      ENNReal.ofReal q * (seedRadialMoment L s t (2 * N) A + seedRadialMoment L s t (2 * N) B) +
        ENNReal.ofReal D)
    (hend : pairEval L s (pairLift (fun A _ => seedSpatialMoment L s t (2 * N) A)) ≤
      ENNReal.ofReal E)
    (hbad : ∑ j ∈ Finset.Icc 1 (N - 1), pairEval L s (pairLift (fun A B =>
      if ¬(seedRadialMoment L s t 2 A ≤ 2 ∧ seedRadialMoment L s t 2 B ≤ 2) then
        seedSpatialMoment L s t (2 * j) A * seedSpatialMoment L s t (2 * N - 2 * j) B else 0)) ≤
          ENNReal.ofReal Bnd) :
    pairEval L s (pairLift (fun A B => ∑ j ∈ Finset.Icc 1 (N - 1),
      seedSpatialMoment L s t (2 * j) A * seedSpatialMoment L s t (2 * N - 2 * j) B)) ≤
        ENNReal.ofReal ((N : ℝ) * (q * (E + E) + D * corrLength L t ^ (2 * N)) + Bnd) := by
  classical
  let I := Finset.Icc 1 (N - 1)
  let F (j : ℕ) (A B : Finset Site) :=
    seedSpatialMoment L s t (2 * j) A * seedSpatialMoment L s t (2 * N - 2 * j) B
  let Bad (j : ℕ) (A B : Finset Site) :=
    if ¬(seedRadialMoment L s t 2 A ≤ 2 ∧ seedRadialMoment L s t 2 B ≤ 2) then F j A B else 0
  let cap := q * (E + E) + D * corrLength L t ^ (2 * N)
  have hDX : 0 ≤ D * corrLength L t ^ (2 * N) := by positivity
  have hcap : 0 ≤ cap := by dsimp only [cap]; positivity
  have hterm (j : ℕ) (hj : j ∈ I) : pairEval L s (pairLift (F j)) ≤
      ENNReal.ofReal cap + pairEval L s (pairLift (Bad j)) := by
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    let FA (A _ : Finset Site) := seedSpatialMoment L s t (2 * N) A
    let FB (_ B : Finset Site) := seedSpatialMoment L s t (2 * N) B
    let c := ENNReal.ofReal D * ENNReal.ofReal (corrLength L t ^ (2 * N))
    have hcb : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    calc
      _ ≤ pairEval L s (pairLift (fun A B =>
          (ENNReal.ofReal q * (FA A B + FB A B) + c * 1) + Bad j A B)) := by
        apply pairEval_mono (pairLift_mono ?_)
        intro A B
        by_cases h : seedRadialMoment L s t 2 A ≤ 2 ∧ seedRadialMoment L s t 2 B ≤ 2
        · have hn : ¬¬(seedRadialMoment L s t 2 A ≤ 2 ∧ seedRadialMoment L s t 2 B ≤ 2) :=
            not_not_intro h
          simpa only [Bad, ite_eq_right hn, add_zero, FA, FB, c, F, mul_one] using
            seed_unnormalize hξ (by omega) A B (hgood A B h.1 h.2 j hj₁ (by omega))
        · simp only [Bad, ite_eq_left h]
          exact le_add_left le_rfl
      _ ≤ _ := by
        rw [pairLift_add hs, pairLift_add hs, pairLift_mul ENNReal.ofReal_ne_top, pairLift_add hs,
          pairLift_mul hcb]
        have hr : pairEval L s (pairLift FB) ≤ ENNReal.ofReal E := by
          rw [← seed_end_swap (t := t) hs (2 * N)]
          exact hend
        have hone := pairLift_one_le hL hs
        rw [show ENNReal.ofReal cap = ENNReal.ofReal q * (ENNReal.ofReal E + ENNReal.ofReal E) +
            c * 1 by
          dsimp only [cap, c]
          rw [mul_one, ENNReal.ofReal_add (mul_nonneg hq (add_nonneg hE hE)) hDX,
            ENNReal.ofReal_mul hq, ENNReal.ofReal_add hE hE, ENNReal.ofReal_mul hD]]
        gcongr
  rw [pairLift_sum hs]
  change ∑ j ∈ I, pairEval L s (pairLift (F j)) ≤ _
  calc
    _ ≤ ∑ j ∈ I, (ENNReal.ofReal cap + pairEval L s (pairLift (Bad j))) :=
      Finset.sum_le_sum hterm
    _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal cap + ENNReal.ofReal Bnd := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      gcongr
      · exact_mod_cast (show I.card ≤ N by rw [Nat.card_Icc]; omega)
    _ = _ := by
      rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hcap) hBnd,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem sqrt_ratio_bound {d G g B : ℝ} (hd : 0 < d) (hg : 0 < g) (hB : 0 ≤ B)
    (hG : g * d ^ (0.287 : ℝ) ≤ G) (hsmall : d ^ (0.213 : ℝ) ≤ g / (B + 1)) :
    B * (Real.sqrt d / G) ≤ 1 := by
  have hGp : 0 < G := (mul_pos hg (Real.rpow_pos_of_pos hd _)).trans_le hG
  have hB₁ : 0 < B + 1 := by positivity
  have hroot : (B + 1) * Real.sqrt d ≤ g * d ^ (0.287 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 0.213 + 0.287 by norm_num, Real.rpow_add hd, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa [mul_comm] using (le_div_iff₀ hB₁).mp hsmall)
      (Real.rpow_nonneg hd.le _)
  rw [← mul_div_assoc, div_le_one hGp]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)).trans
    (hroot.trans hG)

theorem bad_window_bound {d G g CH X : ℝ} (hd : 0 < d) (hg : 0 < g) (hX : 0 ≤ X)
    (hG : g * d ^ (0.287 : ℝ) ≤ G)
    (hsmall : |CH| / g ^ 2 * d ^ (0.026 : ℝ) + |CH| * d ≤ 1) :
    CH * d ^ (3 / 5 : ℝ) * X / G ^ 2 + CH * d * X ≤ X := by
  have hdp : 0 < d ^ (0.287 : ℝ) := Real.rpow_pos_of_pos hd _
  have hGp : 0 < g * d ^ (0.287 : ℝ) := mul_pos hg hdp
  have heq : d ^ (3 / 5 : ℝ) = (d ^ (0.287 : ℝ)) ^ 2 * d ^ (0.026 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
    congr 1
    norm_num
  calc
    _ ≤ (|CH| * d ^ (3 / 5 : ℝ) / (g * d ^ (0.287 : ℝ)) ^ 2 + |CH| * d) * X := by
      rw [add_mul, div_mul_eq_mul_div]
      gcongr <;> exact le_abs_self _
    _ = (|CH| / g ^ 2 * d ^ (0.026 : ℝ) + |CH| * d) * X := by
      rw [heq, mul_pow]
      field_simp
    _ ≤ 1 * X := mul_le_mul_of_nonneg_right hsmall hX
    _ = _ := one_mul _

theorem birth_from_pair_bounds {N : ℕ} {m X P A B D q r σ : ℝ}
    {pure delayed mixed : ℝ≥0∞} (hm : 0 ≤ m) (hX : 0 ≤ X) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hq : 0 ≤ q) (hAq : A * (N : ℝ) * q ≤ 1 / 64)
    (hr : r ≤ 33 / 32)
    (hpure : pure ≤ ENNReal.ofReal (65 / 32 * m + P ^ 2 * X))
    (hdelay : delayed ≤ ENNReal.ofReal (P ^ 2 * X))
    (hmix : mixed ≤ ENNReal.ofReal ((N : ℝ) * (q * ((2 * m + 2 * B * P * X) +
      (2 * m + 2 * B * P * X)) + D * X) + X))
    (hσ : ENNReal.ofReal σ ≤ ENNReal.ofReal r *
      (ENNReal.ofReal (33 / 32) * pure + ENNReal.ofReal A * (delayed + mixed))) :
    σ ≤ 19 / 8 * m +
      (1 + (33 / 32) * ((33 / 32) * P ^ 2 + A * (P ^ 2 + N * (4 * q * B * P + D) + 1))) * X := by
  let U := 65 / 32 * m + P ^ 2 * X
  let E := 2 * m + 2 * B * P * X
  let V := (N : ℝ) * (q * (E + E) + D * X) + X
  let Dtotal := (33 / 32) * P ^ 2 + A * (P ^ 2 + N * (4 * q * B * P + D) + 1)
  let CN := 1 + (33 / 32) * Dtotal
  change σ ≤ 19 / 8 * m + CN * X
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hV : 0 ≤ V := by dsimp only [V, E]; positivity
  have hPX : 0 ≤ P ^ 2 * X := by positivity
  have hCN : 0 ≤ CN := by dsimp only [CN, Dtotal]; positivity
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  refine hσ.trans (le_trans
    (b := ENNReal.ofReal ((33 / 32) * ((33 / 32) * U + A * (P ^ 2 * X + V)))) ?_
    (ENNReal.ofReal_le_ofReal ?_))
  · calc
      _ ≤ ENNReal.ofReal (33 / 32) *
          (ENNReal.ofReal (33 / 32) * ENNReal.ofReal U +
            ENNReal.ofReal A * (ENNReal.ofReal (P ^ 2 * X) + ENNReal.ofReal V)) := by
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hr)
          (add_le_add (mul_le_mul' le_rfl hpure) (mul_le_mul' le_rfl (add_le_add hdelay hmix)))
      _ = ENNReal.ofReal ((33 / 32) * ((33 / 32) * U + A * (P ^ 2 * X + V))) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 33 / 32),
          ENNReal.ofReal_add (mul_nonneg (by norm_num) hU) (mul_nonneg hA (add_nonneg hPX hV)),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 33 / 32),
          ENNReal.ofReal_mul hA, ENNReal.ofReal_add hPX hV]
  · calc
      _ = (33 / 32) * ((33 / 32) * (65 / 32) + 4 * (A * N * q)) * m +
          (33 / 32) * Dtotal * X := by dsimp only [U, V, E, Dtotal]; ring
      _ ≤ 19 / 8 * m + CN * X :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hAq]) hm)
          (mul_le_mul_of_nonneg_right (by dsimp only [CN]; linarith) hX)

theorem entry_intensity {L : ℕ} (hL : 1 ≤ L) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (htβ : 1 / 2 ≤ (t : ℝ))
    (ht₀ : entryS0 L ≤ flowTime L t) :
    ∃ a : ℝ≥0, 1 / 2 ≤ (a : ℝ) ∧ a ≤ t ∧ flowTime L a = entryS0 L := by
  have hc : ContinuousOn (flowTime L) (Icc (1 / 2 : ℝ) (t : ℝ)) := by
    intro x hx
    have hxp : 0 < x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1
    have hxb : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using ht)
    exact ((Auxiliary269.analyticOnNhd_chiReal L x ⟨hxp, hxb⟩).continuousAt.log
      (chiReal_pos hxb).ne').continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc htβ hc
    ⟨(Auxiliary269.flowTime_half_lt hL).le.trans (Auxiliary269.one_le_entryS0 hL), ht₀⟩
  exact ⟨⟨x, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1⟩, hx.1, hx.2, he⟩

theorem moment_derivative {L p : ℕ} {β : ℝ≥0} (hβ₀ : 0 < (β : ℝ))
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hd : DifferentiableAt ℝ (fun x : ℝ => twoPointMoment L x.toNNReal p) β)
    (h : timeDeriv L (fun x : ℝ => twoPointMoment L x.toNNReal p) β +
      twoPointMoment L β p = sigmaMoment L β p) :
    HasDerivAt (fun x : ℝ => twoPointMoment L x.toNNReal p)
      ((sigmaMoment L β p - twoPointMoment L β p) * (flowG L β * chiReal L β)) β := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hv := mul_pos hG (chiReal_pos hβ')
  rw [timeDeriv_eq _ hβ₀.le hβ', derivWithin_of_mem_nhds (Ici_mem_nhds hβ₀)] at h
  have he := (div_eq_iff hv.ne').mp (eq_sub_of_add_eq h)
  exact he ▸ hd.hasDerivAt

theorem exit_slope {N : ℕ} (hN : 12 ≤ N) {u H X v S CN : ℝ}
    (hu : |u| ≤ 1 / 2) (hH : 0 < H) (hX : 0 < X) (hv : 0 < v) (hHC : 4 * CN < H)
    (hS : S ≤ 19 / 8 * ((H / 2) * X ^ N) + CN * X ^ N) :
    (S - (H / 2) * X ^ N) * v < (H / 2) * ((N : ℝ) * X ^ (N - 1) * ((1 + u) * X * v)) := by
  have hn : (12 : ℝ) ≤ N := by exact_mod_cast hN
  have hu' : (1 / 2 : ℝ) ≤ 1 + u := by linarith only [(abs_le.mp hu).1]
  have hw : (1 / 2 : ℝ) ≤ (N : ℝ) * (1 + u) - 11 / 8 := by
    linarith only [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg N), hn]
  have hgap : CN * X ^ N < (H / 4) * X ^ N :=
    mul_lt_mul_of_pos_right (by linarith only [hHC]) (pow_pos hX _)
  have hbound : (H / 4) * X ^ N ≤ (((N : ℝ) * (1 + u) - 11 / 8) * (H / 2)) * X ^ N := by
    have hh := mul_le_mul_of_nonneg_right hw (show 0 ≤ H / 2 by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith only [hh]) (pow_nonneg hX.le _)
  have hh : S - (H / 2) * X ^ N < (N : ℝ) * (1 + u) * ((H / 2) * X ^ N) := by
    linarith only [hS, hgap.trans_le hbound]
  calc
    _ < ((N : ℝ) * (1 + u) * ((H / 2) * X ^ N)) * v :=
      mul_lt_mul_of_pos_right hh hv
    _ = _ := by
      rw [show X ^ N = X ^ (N - 1) * X by
        rw [← pow_succ]; congr 1; omega]
      ring

theorem sigma_lower_order {L n N : ℕ} {t : ℝ≥0} (hn : 1 ≤ n) (hnN : n ≤ N)
    (hξ : 0 < corrLength L t) (hG : 0 ≤ flowG L t)
    (hsum : ∀ p : ℕ, Summable (fun z => ‖latticeEuclid z‖ ^ p * sigmaLaw L t z)) :
    sigmaMoment L t (2 * n) / corrLength L t ^ (2 * n) ≤
      sigmaMoment L t 2 / corrLength L t ^ 2 + sigmaMoment L t (2 * N) / corrLength L t ^ (2 * N) := by
  let ξ := corrLength L t
  let f (p : ℕ) (z : Site) := (‖latticeEuclid z‖ / ξ) ^ p * sigmaLaw L t z
  have hf (p : ℕ) : f p = fun z => (ξ ^ p)⁻¹ * (‖latticeEuclid z‖ ^ p * sigmaLaw L t z) := by
    funext z
    simp only [f, div_eq_mul_inv]
    ring
  have hsf (p : ℕ) : Summable (f p) := by rw [hf]; exact (hsum p).mul_left _
  have htf (p : ℕ) : ∑' z, f p z = sigmaMoment L t p / ξ ^ p := by
    rw [hf, tsum_mul_left, sigmaMoment, div_eq_mul_inv, mul_comm]
  have hweight (z : Site) : 0 ≤ sigmaLaw L t z := by
    have hm : Monotone (fun β : ℝ => (twoPoint L β.toNNReal z).toReal) := by
      intro x y hxy
      apply ENNReal.toReal_mono (twoPoint_ne_top L _ z)
      rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
      apply lintegral_cluster_mono L (Real.toNNReal_le_toNNReal hxy)
        (measurable_one.indicator (measurableSet_mem z))
      intro C C' hCC'
      by_cases hz : z ∈ C
      · simp [hz, hCC' hz]
      · simp [hz]
    exact div_nonneg (hm.monotoneOn _).derivWithin_nonneg (mul_nonneg hG (sq_nonneg _))
  have hb (z : Site) : f (2 * n) z ≤ f 2 z + f (2 * N) z := by
    let r := ‖latticeEuclid z‖ / ξ
    have hr : 0 ≤ r := div_nonneg (norm_nonneg _) hξ.le
    change r ^ (2 * n) * sigmaLaw L t z ≤ r ^ 2 * sigmaLaw L t z + r ^ (2 * N) * sigmaLaw L t z
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hweight z)
    rcases le_total r 1 with h | h
    · exact (pow_le_pow_of_le_one hr h (by omega)).trans (le_add_of_nonneg_right (pow_nonneg hr _))
    · exact (pow_le_pow_right₀ h (by omega)).trans (le_add_of_nonneg_left (pow_nonneg hr _))
  have ht := (hsf (2 * n)).tsum_le_tsum hb ((hsf 2).add (hsf (2 * N)))
  rw [(hsf 2).tsum_add (hsf (2 * N)), htf, htf, htf] at ht
  exact ht

end Auxiliary101

end Z6

end
