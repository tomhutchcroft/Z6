module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.PeelingActualContactPathsAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedRowCrudeSquareBound

/-!
# Peeling bounds for partially admissible paths

Peel from the untested end for the first estimate. For the fully admissible mass, peel from the
tested end and control the increment by the attachment variance.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Classical

namespace Auxiliary151

private def prefixOK (L : ℕ) (β : ℝ≥0) (q : ℝ) {n : ℕ}
    (p : Fin (n + 1) → Set Site) (j : ℕ) : Prop :=
  ∀ i, 0 < i.val → i.val ≤ j → D L β (p i) ≤ q

private theorem prefixOK_ite (L : ℕ) (β : ℝ≥0) (q : ℝ) {n : ℕ}
    (p : Fin (n + 1) → Set Site) (j : ℕ) (a b : ℝ≥0∞) :
    (if prefixOK L β q p j then a else b) =
      (if ∀ i, 0 < i.val → i.val ≤ j → finLift (attachRate L β 1) (p i) ≤ q
        then a else b) := by
  unfold prefixOK D
  split_ifs <;> rfl

private theorem prefixOK_tail (L : ℕ) (β : ℝ≥0) (q : ℝ) {n : ℕ}
    (p : Fin (n + 1 + 1) → Set Site) (j : ℕ) :
    prefixOK L β q p (j + 1) ↔
      D L β (p (Fin.succ 0)) ≤ q ∧ prefixOK L β q (fun i => p i.succ) j := by
  constructor
  · intro h
    exact ⟨h (Fin.succ 0) (by simp) (by simp), fun i hi hij =>
      h i.succ (by simp) (Nat.succ_le_succ hij)⟩
  · rintro ⟨h0, h⟩ i hi hij
    cases i using Fin.cases with
    | zero => simp at hi
    | succ i =>
      by_cases hz : i = 0
      · simpa only [hz] using h0
      · exact h i (Fin.val_pos_iff.mpr (Fin.pos_iff_ne_zero.mpr hz)) (Nat.le_of_succ_le_succ hij)

private theorem partial_bound {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    {q : ℝ} (hq : 0 ≤ q) (f : Set Site → ℝ≥0∞)
    (hf : ∀ (z : Site) A, f ((· + z) '' A) = f A) (n : ℕ) :
    mass L β (n + 1) (fun p => if prefixOK L β q p n then f (p (Fin.last (n + 1))) else 0) ≤
      ENNReal.ofReal (q ^ n) * volumeBiased L β (fun A => ENNReal.ofReal (D L β A) * f A) := by
  induction n with
  | zero =>
    simp only [pow_zero, ENNReal.ofReal_one, one_mul]
    have hstep := peel_left hL hb hG hχ 0 (fun p => f (p 0)) (fun z p => hf z (p 0))
    refine (mass_mono (fun p => ?_)).trans (hstep.trans_eq (mass_zero hb (fun A => ENNReal.ofReal (D L β A) * f A)))
    change (if prefixOK L β q p 0 then f (p (Fin.last 1)) else 0) ≤ f (p (Fin.last 1))
    split_ifs <;> simp
  | succ n ih =>
    let F (p : Fin (n + 1 + 1) → Set Site) :=
      if prefixOK L β q p n then f (p (Fin.last (n + 1))) else 0
    let H (p : Fin (n + 1 + 1) → Set Site) :=
      if D L β (p 0) ≤ q ∧ prefixOK L β q p n then f (p (Fin.last (n + 1))) else 0
    have hH (z : Site) (p : Fin (n + 1 + 1) → Set Site) :
        H (fun i => (· + z) '' p i) = H p := by
      have hp : prefixOK L β q (fun i => (· + z) '' p i) n ↔ prefixOK L β q p n := by
        simp only [prefixOK, D_shift]
      simp only [H, D_shift, hf, hp]
    have hp (p : Fin (n + 1 + 1 + 1) → Set Site) :
        (if prefixOK L β q p (n + 1) then f (p (Fin.last (n + 1 + 1))) else 0) =
          H (fun i => p i.succ) := by
      rw [prefixOK_tail]
      simp only [H, Fin.succ_last]
      split_ifs <;> rfl
    simp_rw [hp]
    calc
      _ ≤ mass L β (n + 1) (fun p => ENNReal.ofReal (D L β (p 0)) * H p) :=
        peel_left hL hb hG hχ (n + 1) H hH
      _ ≤ mass L β (n + 1) (fun p => ENNReal.ofReal q * F p) := by
        refine mass_mono fun p => ?_
        by_cases hp : prefixOK L β q p n
        · by_cases h0 : D L β (p 0) ≤ q
          · simp only [H, F, hp, h0, and_self, ite_true]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h0) _
          · simp [H, h0]
        · simp [H, F, hp]
      _ = ENNReal.ofReal q * mass L β (n + 1) F := mass_const_mul hb _ _
      _ ≤ ENNReal.ofReal (q ^ (n + 1)) *
          volumeBiased L β (fun A => ENNReal.ofReal (D L β A) * f A) := by
        rw [pow_succ', ENNReal.ofReal_mul hq, mul_assoc]
        exact mul_le_mul_right ih _

private noncomputable def excess (L : ℕ) (β : ℝ≥0) (A : Set Site) : ℝ≥0∞ :=
  ENNReal.ofReal (max (D L β A - 1) 0)

private theorem excess_shift (L : ℕ) (β : ℝ≥0) (z : Site) (A : Set Site) :
    excess L β ((· + z) '' A) = excess L β A := by
  simp only [excess, D_shift]

private theorem mean_ofReal {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hm : volumeBiasedReal L β (D L β) = 1) :
    volumeBiased L β (fun A => ENNReal.ofReal (D L β A)) = 1 := by
  have hr := (Auxiliary49.volumeBiasedReal_eq_toReal hb (D L β)
    (fun K => (Auxiliary49.finLift_attachRate_one_bounds hL hb hG K).1)).symm.trans hm
  have ht : volumeBiased L β (fun A => ENNReal.ofReal (D L β A)) ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.toReal_top] at hr
    exact zero_ne_one hr
  rw [← ENNReal.ofReal_toReal ht, hr, ENNReal.ofReal_one]

private theorem excess_bound {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hm : volumeBiasedReal L β (D L β) = 1)
    {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hη : eta1 L β ≤ ENNReal.ofReal (2 * d)) :
    volumeBiased L β (fun A => ENNReal.ofReal (D L β A) * excess L β A) ≤
      ENNReal.ofReal (4 * Real.sqrt d) := by
  let U (A : Set Site) : ℝ≥0∞ := ENNReal.ofReal |D L β A - 1|
  have hvar : volumeBiased L β (fun A => U A ^ 2) = eta1 L β := by
    rw [eta1, hm]
    unfold volumeBiased
    congr 1
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω hω => ?_)
    have hf : (cluster ω 0).Finite := Set.encard_ne_top_iff.mp (by exact_mod_cast hω)
    simp only [U, D, finLift, dite_eq_left hf, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hu : volumeBiased L β U ≤ ENNReal.ofReal (2 * Real.sqrt d) := by
    apply (ENNReal.rpow_le_rpow_iff (show 0 < (2 : ℝ) by norm_num)).mp
    simp only [ENNReal.rpow_two]
    have hh := Auxiliary214.volumeBiased_cs hb U (fun _ => 1)
    simp only [mul_one, one_pow, Auxiliary265.volumeBiased_one hb, hvar] at hh
    refine hh.trans (hη.trans ?_)
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * Real.sqrt d)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.sq_sqrt hd])
  have hs₁ : Real.sqrt d ≤ 1 := by simpa using Real.sqrt_le_sqrt hd₁
  have hds : d ≤ Real.sqrt d := by
    nlinarith [Real.sq_sqrt hd, mul_nonneg (Real.sqrt_nonneg d) (sub_nonneg.mpr hs₁)]
  calc
    _ ≤ volumeBiased L β (fun A => U A + U A ^ 2) := by
      apply Auxiliary416.volumeBiased_mono_pt
      intro A
      have hD := (Auxiliary49.finLift_attachRate_one_bounds hL hb hG A).1
      rw [excess, ← ENNReal.ofReal_mul hD]
      simp only [U]
      rw [← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_add (abs_nonneg _) (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      by_cases hx : 0 ≤ D L β A - 1
      · rw [max_eq_left hx, abs_of_nonneg hx]
        ring_nf
        exact le_rfl
      · rw [max_eq_right (le_of_not_ge hx), mul_zero]
        positivity
    _ = volumeBiased L β U + eta1 L β := by rw [Auxiliary416.volumeBiased_add hb, hvar]
    _ ≤ ENNReal.ofReal (2 * Real.sqrt d) + ENNReal.ofReal (2 * d) := add_le_add hu hη
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * Real.sqrt d) (by positivity : 0 ≤ 2 * d)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hds])

private theorem full_bound {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (hm : volumeBiasedReal L β (D L β) = 1)
    {q d : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hη : eta1 L β ≤ ENNReal.ofReal (2 * d)) (n : ℕ) :
    mass L β (n + 1) (fun p => if prefixOK L β q p (n + 1) then 1 else 0) ≤
      ENNReal.ofReal (1 + 4 * Real.sqrt d * ∑ j ∈ Finset.range n, q ^ j) := by
  induction n with
  | zero =>
    have ht := partial_bound hL hb hG hχ hq (fun _ => 1) (fun _ _ => rfl) 0
    simp only [pow_zero, ENNReal.ofReal_one, mul_one, mean_ofReal hL hb hG hm] at ht
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, ENNReal.ofReal_one]
    refine (mass_mono fun p => ?_).trans ht
    have hp : prefixOK L β q p 0 := fun _ hi hj => (Nat.not_lt_of_ge hj hi).elim
    simp only [hp, ite_true]
    split_ifs <;> simp
  | succ n ih =>
    let F (p : Fin (n + 1 + 1) → Set Site) :=
      if prefixOK L β q p (n + 1) then (1 : ℝ≥0∞) else 0
    let H (p : Fin (n + 1 + 1) → Set Site) :=
      if prefixOK L β q p n then excess L β (p (Fin.last (n + 1))) else 0
    have eh := partial_bound hL hb hG hχ hq (excess L β) (excess_shift L β) n
    calc
      _ ≤ mass L β (n + 1 + 1) (fun p => F (fun i => p i.castSucc)) := by
        refine mass_mono fun p => ?_
        split_ifs with hp
        · have h : prefixOK L β q (fun i => p i.castSucc) (n + 1) :=
            fun i hi hj => hp i.castSucc hi (hj.trans (Nat.le_succ _))
          simp only [F, h, ite_true, le_refl]
        · exact zero_le
      _ ≤ mass L β (n + 1) (fun p => ENNReal.ofReal (D L β (p (Fin.last (n + 1)))) * F p) :=
        peel_right hL hb hG hχ (n + 1) F
      _ ≤ mass L β (n + 1) (fun p => F p + H p) := by
        refine mass_mono fun p => ?_
        by_cases hp : prefixOK L β q p (n + 1)
        · have hp' : prefixOK L β q p n := fun i hi hj => hp i hi (hj.trans (Nat.le_succ _))
          simp only [F, H, hp, hp', ite_true, mul_one, excess]
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (le_max_right _ _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (D L β (p (Fin.last (n + 1))) - 1) 0])
        · simp [F, hp]
      _ = mass L β (n + 1) F + mass L β (n + 1) H := mass_add hb F H
      _ ≤ ENNReal.ofReal (1 + 4 * Real.sqrt d * ∑ j ∈ Finset.range n, q ^ j) +
          ENNReal.ofReal (q ^ n) * ENNReal.ofReal (4 * Real.sqrt d) :=
        add_le_add ih (eh.trans (mul_le_mul_right (excess_bound hL hb hG hm hd hd₁ hη) _))
      _ = _ := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hq _), ← ENNReal.ofReal_add (by positivity) (by positivity),
          Finset.sum_range_succ]
        congr 1
        ring

end Auxiliary151

open Auxiliary151

/-- Eₙ₋₁ in the peeling inequality tests A₁ through Aₙ₋₁, leaving the last shape available for the
test. The two endpoint volume sums are their cardinalities. -/
theorem peeling_actual_contact_paths_of_inputs
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
        (∀ k : ℕ, 1 ≤ k →
          rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                mergeRate L A B *
                  (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                    ((A.encard : ℝ≥0∞) ^ (k + 1) +
                      ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
          HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
            ((rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                mergeRate L A B *
                  (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                    ((A.encard : ℝ≥0∞) ^ (k + 1) +
                      ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
            (Set.Ici 0) β) ∧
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
              volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        vRate L β = 3 * vbCov L β (attachRate L β 1)
          (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Site := Fin 6 → ℤ
    let D (A : Set Site) := finLift (attachRate L βs 1) A
    let mass (n : ℕ) (test : (Fin (n + 1) → Set Site) → ℝ≥0∞) :=
      rootBracket L βs (fun ω A =>
        ∑' p : cycleTuples (n+1) ω A,
          (A.encard : ℝ≥0∞) * ((p.1 (Fin.last n)).encard : ℝ≥0∞) *
            (∏ i : Fin n, mergeRate L (p.1 i.castSucc) (p.1 i.succ)) * test p.1) /
        ENNReal.ofReal (cycleUnitT L βs n)
    let prefixOK {n : ℕ} (p : Fin (n + 1) → Set Site) (j : ℕ) :=
      ∀ i, 0 < i.val → i.val ≤ j → D (p i) ≤ 1 + Real.exp (-h) / 4
    ∀ n : ℕ, 1 ≤ n → ∀ f : Set Site → ℝ≥0∞,
      (∀ (x : Site) A, f ((· + x) '' A) = f A) →
      mass n (fun p => if prefixOK p (n - 1) then f (p (Fin.last n)) else 0) ≤
        ENNReal.ofReal ((1 + Real.exp (-h) / 4) ^ (n - 1)) *
          volumeBiased L βs (fun A => ENNReal.ofReal (D A) * f A) ∧
      mass n (fun p => if prefixOK p n then 1 else 0) ≤ ENNReal.ofReal
        (1 + C * Real.sqrt d * ∑ j ∈ Finset.range (n - 1), (1 + Real.exp (-h) / 4) ^ j) := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, N, hwin⟩ :=
    h_stopped_scale_window (1 / 2) 1 (by norm_num) zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  refine ⟨4, by norm_num, max 1 N, ?_⟩
  intro L hL T history βs β hsb hb htime hT
  dsimp only
  intro hlog
  have hL₁ : 1 ≤ L := le_of_max_le_left hL
  have hs : (βs : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hsb.le).trans_lt hb
  have hm := (h_moment_generator L hL₁ βs hs).2.1
  have hχ : 0 < chiReal L βs := chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hs)
  have hG := Auxiliary49.flowG_pos_of_mean_one hs hm
  have htime_s := Auxiliary269.time_mono hsb.le (susceptibility_lt_top hb).ne
  have hd : 0 < flowLambda L β := flowLambda_pos hL₁
    (by exact_mod_cast ((show 0 ≤ βs from zero_le).trans_lt hsb))
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hb)
  have hd₁ : flowLambda L β ≤ 1 := by
    have hlog₀ : 0 ≤ Real.log (1 / flowLambda L β) := by linarith only [hlog, htime_s]
    have hr := (Real.log_nonneg_iff (one_div_pos.mpr hd)).mp hlog₀
    simpa only [one_mul] using (le_div_iff₀ hd).mp hr
  obtain ⟨_, _, _, hclose, b, _, hb₀, hb₁⟩ :=
    (hwin L (le_of_max_le_right hL) T history).2.1 β hb htime hT
  have hs₀ : entryS0 L / 2 ≤ flowTime L βs := by linarith only [hlog, hb₀, hb₁]
  have hl := (hclose βs hsb.le (by linarith only [hlog])).1
  have heta := (history.1.2.2.2 βs βs.coe_nonneg
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hs) hs₀ (htime_s.trans hT)).2.2.2.1
  rw [Real.toNNReal_coe] at heta
  have heta' : eta1 L βs ≤ ENNReal.ofReal (2 * flowLambda L β) :=
    (le_self_add.trans (le_self_add.trans heta)).trans (ENNReal.ofReal_le_ofReal hl)
  have hq : 0 ≤ 1 + Real.exp (-(flowTime L β - flowTime L βs)) / 4 := by positivity
  intro n hn f hf
  cases n with
  | zero => omega
  | succ n =>
    have hp := partial_bound hL₁ hs hG hχ hq f hf n
    have hf' := full_bound hL₁ hs hG hχ hm hq hd.le hd₁ heta' n
    simp only [mass, prefixOK_ite, D] at hp hf'
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using And.intro hp hf'

end Z6

end
