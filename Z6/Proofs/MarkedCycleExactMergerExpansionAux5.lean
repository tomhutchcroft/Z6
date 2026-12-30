module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.MarkedCycleExactMergerExpansionAux4
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Proofs.TripleGeneratorFreeBoxLimitAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.TreeGraphBounds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.MarkedPairOppositeDeletionProductBound

/-! # Centering the attachment terms and integrating the signed remainder -/
public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

universe u

namespace Z6.Auxiliary1102

private theorem exteriorAttachment_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0)
    (A U : Finset Site) {m : ℕ} (hm : m ≠ 0) :
    exteriorAttachment L β A U m ≤ A.card * volumeMoment L β m := by
  calc
    _ ≤ ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * volumeMoment L β m := by
      apply tsum_le_tsum
      intro x
      apply mul_le_mul_right
      by_cases hx : x ∈ U
      · simp [offMoment_of_mem L β hx hm]
      · exact Auxiliary49.offMoment_le_volumeMoment L β U m x hx
    _ = _ := by rw [ENNReal.tsum_mul_right, Auxiliary243.weight_sum hL A]

private theorem exteriorAttachment_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A U : Finset Site) {m : ℕ} (hm : m ≠ 0) :
    exteriorAttachment L β A U m < ⊤ :=
  (exteriorAttachment_le hL β A U hm).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (volumeMoment_lt_top hβ m))

private theorem exteriorAttachment_self (L : ℕ) (β : ℝ≥0) (A : Finset Site)
    {m : ℕ} (hm : m ≠ 0) :
    exteriorAttachment L β A A m = attachMoment L β A m := by
  classical
  unfold exteriorAttachment attachMoment
  let f (x : Site) := ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x
  let U : Set Site := {x | x ∉ A}
  change (∑' x, f x) = ∑' x : U, f x
  rw [tsum_subtype U f]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ A <;> simp [hx, Set.indicator, U, f, offMoment_of_mem L β, hm]

private theorem volumeMoment_toReal_pos {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ) :
    0 < (volumeMoment L β m).toReal := by
  have h : 1 ≤ volumeMoment L β m := by
    calc
      _ = ∫⁻ _ : Bond → Bool, 1 ∂percolationMeasure L β := by simp
      _ ≤ _ := lintegral_mono fun ω => one_le_pow₀ (one_le_encard_cluster ω)
  exact ENNReal.toReal_pos (zero_lt_one.trans_le h).ne' (volumeMoment_lt_top hβ m).ne

private theorem exteriorAttachment_centered {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A S : Finset Site) (hA : A.Nonempty)
    {m : ℕ} (hm : m = 1 ∨ m = 2)
    (hG : 0 < flowG L β) :
    (exteriorAttachment L β A (A ∪ S) m).toReal =
      (flowG L β * (volumeMoment L β m).toReal * A.card) *
        (contactResidual L β m A S +
          volumeBiasedReal L β (finLift (attachRate L β m))) := by
  have hm0 : m ≠ 0 := by omega
  let w (x : Site) := ENNReal.ofReal (attachWeight L A x)
  let f (U : Finset Site) (x : Site) := w x * offMoment L β U m x
  have hsum (U : Finset Site) : ∑' x, f U x ≠ ⊤ :=
    (exteriorAttachment_lt_top hL hβ A U hm0).ne
  have hf (U : Finset Site) (x : Site) : f U x ≠ ⊤ :=
    ne_top_of_le_ne_top (hsum U) (le_tsum (f U) x)
  have hr (U : Finset Site) (x : Site) : (f U x).toReal =
      attachWeight L A x * (offMoment L β U m x).toReal := by
    dsimp only [f, w]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg L A x)]
  have hdiff : contactLossNum L β m A S =
      (exteriorAttachment L β A A m).toReal -
        (exteriorAttachment L β A (A ∪ S) m).toReal := by
    unfold contactLossNum
    change _ = (∑' x, f A x).toReal - (∑' x, f (A ∪ S) x).toReal
    rw [ENNReal.tsum_toReal_eq (hf A), ENNReal.tsum_toReal_eq (hf (A ∪ S)),
      ← (ENNReal.summable_toReal (hsum A)).tsum_sub
        (ENNReal.summable_toReal (hsum (A ∪ S)))]
    refine tsum_congr fun x => ?_
    rw [hr, hr, mul_sub]
  have hnorm : flowG L β * chiReal L β * zetaReal L β ^ (m - 1) * A.card =
      flowG L β * (volumeMoment L β m).toReal * A.card := by
    rcases hm with rfl | rfl
    · simp [volumeMoment_one, chiReal]
    · rw [volumeMoment_two, volumeSecondMoment_toReal_eq hβ,
        show 2 - 1 = (1 : ℕ) by decide, pow_one]
      ring
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hn : flowG L β * (volumeMoment L β m).toReal * A.card ≠ 0 :=
    (mul_pos (mul_pos hG (volumeMoment_toReal_pos hβ m)) hcard).ne'
  have hcenter : contactResidual L β m A S +
        volumeBiasedReal L β (finLift (attachRate L β m)) =
      attachRate L β m A - contactLoss L β m A S := by
    unfold contactResidual
    ring
  rw [hcenter, contactLoss, hnorm, hdiff,
    attachRate, ← exteriorAttachment_self L β A hm0]
  rw [show flowG L β * ↑A.card * (volumeMoment L β m).toReal =
    flowG L β * (volumeMoment L β m).toReal * A.card by ring]
  rw [← sub_div, sub_sub_cancel, mul_div_cancel₀ _ hn]

private theorem centered_volume_polynomial {k : ℕ} (hk : k ≤ 2)
    {u : ℝ} (hu : 0 < u) (G χ ζ c ρ₁ ρ₂ : ℝ) :
    (k : ℝ) * u ^ (k - 1) * (G * χ * u * (ρ₁ + 1)) +
        (if k = 2 then u ^ (k - 2) * (G * χ * ζ * u * (ρ₂ + c)) else 0) =
      u ^ k * (G * χ * ((k : ℝ) * ρ₁ + if k = 2 then ζ / u * ρ₂ else 0)) +
        (k : ℝ) * G * χ * u ^ k + if k = 2 then G * χ * ζ * c * u else 0 := by
  interval_cases k
  · norm_num
  · norm_num
    ring
  · norm_num
    field_simp
    ring

private theorem reduced_double_marks {r d : ℕ} (m : Fin d → Fin r) (hd : d ≤ 3)
    (j : Fin r) (h : markVector (List.ofFn m) j = 2) :
    reduceMark (markVector (List.ofFn m)) j 1 =
      fun i => if 0 < markVector (List.ofFn m) i then 1 else 0 := by
  let a := markVector (List.ofFn m)
  have hsum : (∑ i, a i) = d := by simp [a, sum_markVector]
  have hj : a j = 2 := h
  funext i
  by_cases hi : i = j
  · subst i
    simp only [reduceMark, Function.update_self, h]
    decide
  · rw [reduceMark, Function.update_of_ne hi]
    have htwo : a i + a j ≤ d := by
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (show ({i, j} : Finset (Fin r)) ⊆ Finset.univ from Finset.subset_univ _) (by omega)
        |>.trans_eq' (by simp [hi])
    change a i = if 0 < a i then 1 else 0
    split_ifs <;> omega

private theorem union_otherClustersUnion {r : ℕ} (A : Fin r → Finset Site) (j : Fin r) :
    A j ∪ otherClustersUnion A j = Finset.univ.biUnion A := by
  classical
  ext x
  simp only [otherClustersUnion, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨i, _, h⟩)
    · exact ⟨j, h⟩
    · exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    by_cases hi : i = j
    · exact Or.inl (hi ▸ h)
    · exact Or.inr ⟨i, hi, h⟩

private theorem markedWeight_factor {r : ℕ} (L : ℕ) (a : Fin r → ℕ)
    (j : Fin r) (A : Fin r → Finset Site) :
    (Auxiliary155.markedWeight L a A).toReal =
      (cycleWeight L (fun i => (A i : Set Site))).toReal *
        (∏ i ∈ Finset.univ.erase j, ((A i).card : ℝ) ^ a i) * ((A j).card : ℝ) ^ a j := by
  rw [Auxiliary155.markedWeight_toReal, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc]

private theorem markedWeight_reduce_factor {r : ℕ} (L : ℕ) (a : Fin r → ℕ)
    (j : Fin r) (k : ℕ) (A : Fin r → Finset Site) :
    (Auxiliary155.markedWeight L (reduceMark a j k) A).toReal =
      (cycleWeight L (fun i => (A i : Set Site))).toReal *
        (∏ i ∈ Finset.univ.erase j, ((A i).card : ℝ) ^ a i) * ((A j).card : ℝ) ^ (a j - k) := by
  rw [markedWeight_factor, reduceMark, Function.update_self]
  congr 2
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem attachment_row_centered {r : ℕ} {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean₁ : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hmean₂ : volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3)
    (a : Fin r → ℕ) (A : Fin r → Finset Site) (j : Fin r) (hn : (A j).Nonempty) (hm : a j ≤ 2) :
    let W := (Auxiliary155.markedWeight L a A).toReal
    let G := flowG L β * chiReal L β
    let S := otherClustersUnion A j
    (a j : ℝ) * (attachmentWeight L β a j 1 A).toReal +
      (if a j = 2 then (attachmentWeight L β a j 2 A).toReal else 0) =
      W * (G * ((a j : ℝ) * contactResidual L β 1 (A j) S +
        if a j = 2 then zetaReal L β / (A j).card * contactResidual L β 2 (A j) S else 0)) +
      (a j : ℝ) * G * W +
      if a j = 2 then G * zetaReal L β * (1 + vRate L β / 3) *
        (Auxiliary155.markedWeight L (reduceMark a j 1) A).toReal else 0 := by
  intro W G S
  have hg := Auxiliary49.flowG_pos_of_mean_one hβ hmean₁
  have h₁ := exteriorAttachment_centered hL hβ (A j) S hn (m := 1) (Or.inl rfl) hg
  have h₂ := exteriorAttachment_centered hL hβ (A j) S hn (m := 2) (Or.inr rfl) hg
  rw [hmean₁, volumeMoment_one] at h₁
  have hχ : (susceptibility L β).toReal = chiReal L β := by simp [chiReal]
  rw [hχ] at h₁
  rw [hmean₂, volumeMoment_two, volumeSecondMoment_toReal_eq hβ] at h₂
  have hc : (0 : ℝ) < (A j).card := by exact_mod_cast hn.card_pos
  have hp := centered_volume_polynomial hm hc (flowG L β) (chiReal L β) (zetaReal L β)
    (1 + vRate L β / 3) (contactResidual L β 1 (A j) S) (contactResidual L β 2 (A j) S)
  have hU : A j ∪ S = Finset.univ.biUnion A := union_otherClustersUnion A j
  simp only [hU] at h₁ h₂
  dsimp only [W, G]
  simp only [attachmentWeight, ENNReal.toReal_mul, h₁, h₂, markedWeight_reduce_factor,
    markedWeight_factor L a j A]
  split_ifs at hp ⊢ with he
  · simp only [he, Nat.reduceSub, pow_one] at hp ⊢
    linear_combination ((cycleWeight L (fun i => (A i : Set Site))).toReal *
      (∏ i ∈ Finset.univ.erase j, ((A i).card : ℝ) ^ a i)) * hp
  · linear_combination ((cycleWeight L (fun i => (A i : Set Site))).toReal *
      (∏ i ∈ Finset.univ.erase j, ((A i).card : ℝ) ^ a i)) * hp

private theorem rootMass_zero {r : ℕ} [NeZero r] (L : ℕ) (β : ℝ≥0) :
    rootMass L β (fun _ : Fin r → Finset Site => 0) = 0 := by simp [rootMass, positiveRootScore]

private theorem rootMass_sum {r : ℕ} [NeZero r] {ι : Type*}
    (L : ℕ) (β : ℝ≥0) (S : Finset ι) (W : ι → (Fin r → Finset Site) → ℝ≥0∞) :
    rootMass L β (fun A => ∑ i ∈ S, W i A) = ∑ i ∈ S, rootMass L β (W i) :=
  integral_positiveRootScore_sum L β S W

private theorem rootMass_mul {r : ℕ} [NeZero r]
    (L : ℕ) (β : ℝ≥0) (c : ℝ≥0∞) (W : (Fin r → Finset Site) → ℝ≥0∞) :
    rootMass L β (fun A => c * W A) = c * rootMass L β W :=
  integral_positiveRootScore_mul L β c W

private theorem rootMass_add {r : ℕ} [NeZero r] (L : ℕ) (β : ℝ≥0)
    (f g : (Fin r → Finset Site) → ℝ≥0∞) :
    rootMass L β (fun A => f A + g A) = rootMass L β f + rootMass L β g := by
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    rootMass_sum L β (Finset.univ : Finset (Fin 2)) (![f,g])

private theorem volume_factor_nonneg {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean₁ : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hmean₂ : volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3) :
    0 ≤ flowG L β * chiReal L β * zetaReal L β * (1 + vRate L β / 3) := by
  have hG := (Auxiliary49.flowG_pos_of_mean_one hβ hmean₁).le
  have hχ : 0 ≤ chiReal L β := ENNReal.toReal_nonneg
  have hζ : 0 ≤ zetaReal L β := div_nonneg ENNReal.toReal_nonneg hχ
  refine mul_nonneg (mul_nonneg (mul_nonneg hG hχ) hζ) ?_
  rw [← hmean₂, volumeBiasedReal]
  apply div_nonneg (integral_nonneg fun ω => mul_nonneg ENNReal.toReal_nonneg ?_) hχ
  unfold finLift
  split_ifs
  · unfold attachRate
    exact div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg hG (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
  · exact le_rfl

private theorem unique_double_mark {r d : ℕ} (m : Fin d → Fin r) (hd : d ≤ 3)
    {i j : Fin r} (hi : markVector (List.ofFn m) i = 2) (hj : markVector (List.ofFn m) j = 2) :
    i = j := by
  classical
  by_contra hij
  let a := markVector (List.ofFn m)
  have hsum : (∑ l, a l) = d := by simp [a, sum_markVector]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := a) (show ({i,j} : Finset (Fin r)) ⊆ Finset.univ from Finset.subset_univ _)
      (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hij, hsum] at hle
  change a i = 2 at hi
  change a j = 2 at hj
  omega

private theorem markedWeight_ne_top {r : ℕ} [NeZero r] {L : ℕ} (hL : 1 ≤ L)
    (a : Fin r → ℕ) (A : Fin r → Finset Site) : Auxiliary155.markedWeight L a A ≠ ⊤ := by
  unfold Auxiliary155.markedWeight cycleWeight
  exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun j _ =>
    ((Auxiliary243.mergeRate_le_card hL _ _).trans_lt (ENNReal.natCast_lt_top _)).ne)
    (ENNReal.prod_ne_top fun j _ => ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))

private theorem attachmentWeight_ne_top {r : ℕ} [NeZero r] {L : ℕ} (hL : 1 ≤ L)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin r → ℕ) (j : Fin r)
    {k : ℕ} (hk : k ≠ 0) (A : Fin r → Finset Site) : attachmentWeight L β a j k A ≠ ⊤ :=
  ENNReal.mul_ne_top (markedWeight_ne_top hL _ _)
    (exteriorAttachment_lt_top hL hβ _ _ hk).ne

private theorem chordWeight_ne_top {r : ℕ} [NeZero r] {L : ℕ} (hL : 1 ≤ L)
    (a : Fin r → ℕ) (i j : Fin r) (A : Fin r → Finset Site) : chordWeight L a i j A ≠ ⊤ :=
  ENNReal.mul_ne_top (markedWeight_ne_top hL _ _)
    ((Auxiliary243.mergeRate_le_card hL (A i) (A j)).trans_lt (ENNReal.natCast_lt_top _)).ne

private theorem signed_remainder_identity {r d : ℕ} [NeZero r] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean₁ : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hmean₂ : volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3)
    (m : Fin d → Fin r) (hd : d ≤ 3)
    (hm : ∀ j, markVector (List.ofFn m) j ≤ 2)
    (hc : ∀ a, rootMass L β (Auxiliary155.markedWeight L a) = cycleSum L β r a)
    (hcycle : ∀ a, cycleSum L β r a ≠ ⊤)
    (hgain : ∀ j k, k = 1 ∨ k = 2 →
      rootMass L β (attachmentWeight L β (markVector (List.ofFn m)) j k) ≠ ⊤)
    (hchord : ∀ i j, rootMass L β (chordWeight L (markVector (List.ofFn m)) i j) ≠ ⊤) :
    let a := markVector (List.ofFn m)
    let F := Auxiliary155.signedTerm L β a
    let G := flowG L β * chiReal L β
    let D := G * zetaReal L β * (1 + vRate L β / 3)
    Integrable (realRootScore F) (percolationMeasure L β) ∧
      (∑ j, ((a j : ℝ) * (rootMass L β (attachmentWeight L β a j 1)).toReal +
        if a j = 2 then (rootMass L β (attachmentWeight L β a j 2)).toReal else 0)) -
      (∑ i, ∑ j, if i < j then (rootMass L β (chordWeight L a i j)).toReal else 0) =
        (d : ℝ) * G * (cycleSum L β r a).toReal +
        (if ∃ j, a j = 2 then D * (cycleSum L β r (fun j => if 0 < a j then 1 else 0)).toReal
          else 0) +
        ∫ ω, realRootScore F ω ∂percolationMeasure L β := by
  classical
  intro a F G D
  have hdG : 0 ≤ (d : ℝ) * G := mul_nonneg (Nat.cast_nonneg _) <|
    mul_nonneg (Auxiliary49.flowG_pos_of_mean_one hβ hmean₁).le ENNReal.toReal_nonneg
  have hD : 0 ≤ D := volume_factor_nonneg hβ hmean₁ hmean₂
  let W (A : Fin r → Finset Site) := Auxiliary155.markedWeight L a A
  let X (j : Fin r) (A : Fin r → Finset Site) := (a j : ℝ≥0∞) *
      attachmentWeight L β a j 1 A + if a j = 2 then attachmentWeight L β a j 2 A else 0
  let Y (i j : Fin r) (A : Fin r → Finset Site) :=
    if i < j then chordWeight L a i j A else 0
  let U (A : Fin r → Finset Site) := ∑ j, X j A
  let Vc (A : Fin r → Finset Site) := ∑ i, ∑ j, Y i j A
  let Vd (A : Fin r → Finset Site) := ENNReal.ofReal ((d : ℝ) * G) * W A
  let Vs (A : Fin r → Finset Site) := if ∃ j, a j = 2 then ENNReal.ofReal D *
    Auxiliary155.markedWeight L (fun j => if 0 < a j then 1 else 0) A else 0
  let V (A : Fin r → Finset Site) := Vc A + Vd A + Vs A
  have hX (j : Fin r) : rootMass L β (X j) = (a j : ℝ≥0∞) *
    rootMass L β (attachmentWeight L β a j 1) +
      if a j = 2 then rootMass L β (attachmentWeight L β a j 2) else 0 := by
    unfold X
    rw [rootMass_add, rootMass_mul]
    by_cases hj : a j = 2 <;> simp [hj, rootMass_zero]
  have hY (i j : Fin r) : rootMass L β (Y i j) =
      if i < j then rootMass L β (chordWeight L a i j) else 0 := by
    by_cases hh : i < j <;> simp [Y, hh, rootMass_zero]
  have hX_fin (j : Fin r) : rootMass L β (X j) ≠ ⊤ := by
    rw [hX]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (hgain j 1 (Or.inl rfl)), ?_⟩
    by_cases hj : a j = 2
    · rw [ite_eq_left hj]
      exact hgain j 2 (Or.inr rfl)
    · rw [ite_eq_right hj]
      exact ENNReal.zero_ne_top
  have hY_fin (i j : Fin r) : rootMass L β (Y i j) ≠ ⊤ := by
    rw [hY]
    by_cases hh : i < j
    · rw [ite_eq_left hh]
      exact hchord i j
    · rw [ite_eq_right hh]
      exact ENNReal.zero_ne_top
  have hU_fin : rootMass L β U ≠ ⊤ := by
    unfold U
    rw [rootMass_sum]
    exact ENNReal.sum_ne_top.mpr fun j _ => hX_fin j
  have hVc_fin : rootMass L β Vc ≠ ⊤ := by
    unfold Vc
    simp only [rootMass_sum]
    exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun j _ => hY_fin i j
  have hVd_fin : rootMass L β Vd ≠ ⊤ := by
    unfold Vd W
    rw [rootMass_mul, hc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hcycle _)
  have hVs_eq : rootMass L β Vs =
      if ∃ j, a j = 2 then ENNReal.ofReal D * cycleSum L β r (fun j => if 0 < a j then 1 else 0)
      else 0 := by
    by_cases hj : ∃ j, a j = 2 <;> simp [Vs, hj, rootMass_mul, hc, rootMass_zero]
  have hVs_fin : rootMass L β Vs ≠ ⊤ := by
    rw [hVs_eq]
    split_ifs
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hcycle _)
    · exact ENNReal.zero_ne_top
  have hV_fin : rootMass L β V ≠ ⊤ := by
    unfold V
    rw [rootMass_add, rootMass_add]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hVc_fin,hVd_fin⟩, hVs_fin⟩
  have hds : (∑ j, (a j : ℝ)) = d := by exact_mod_cast (show (∑ j, a j) = d by simp [a, sum_markVector])
  have hVs_point (A : Fin r → Finset Site) :
      (Vs A).toReal = ∑ j, if a j = 2 then
        D * (Auxiliary155.markedWeight L (reduceMark a j 1) A).toReal else 0 := by
    by_cases he : ∃ j, a j = 2
    · obtain ⟨j,hj⟩ := he
      rw [Finset.sum_eq_single j (fun i _ hij => by
        simp [show a i ≠ 2 from fun hi => hij (unique_double_mark m hd hi hj)])
        (by simp), ite_eq_left hj, reduced_double_marks m hd j hj]
      simp [Vs, show ∃ i, a i = 2 from ⟨j,hj⟩, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD, a]
    · simp [Vs, not_exists.mp he]
  have hpoint (A : Fin r → Finset Site) (hn : ∀ j, (A j).Nonempty) :
      F A = (U A).toReal - (V A).toReal := by
    have hx (j : Fin r) : X j A ≠ ⊤ := by
      unfold X
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (attachmentWeight_ne_top hL hβ a j (by decide : 1 ≠ (0:ℕ)) A), ?_⟩
      by_cases hj : a j = 2 <;> simp [hj, attachmentWeight_ne_top hL hβ]
    have hy (i j : Fin r) : Y i j A ≠ ⊤ := by
      by_cases hh : i < j <;> simp [Y, hh, chordWeight_ne_top hL]
    have hvc : Vc A ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun j _ => hy i j
    have hvd : Vd A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (markedWeight_ne_top hL _ _)
    have hvs : Vs A ≠ ⊤ := by
      unfold Vs
      split_ifs
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (markedWeight_ne_top hL _ _)
      · exact ENNReal.zero_ne_top
    have hxreal (j : Fin r) :
        (X j A).toReal = (a j : ℝ) * (attachmentWeight L β a j 1 A).toReal +
          if a j = 2 then (attachmentWeight L β a j 2 A).toReal else 0 := by
      unfold X
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (attachmentWeight_ne_top hL hβ a j (by decide : 1 ≠ (0:ℕ)) A))
        (by by_cases hj : a j = 2 <;> simp [hj, attachmentWeight_ne_top hL hβ])]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    have hyreal (i j : Fin r) :
        (Y i j A).toReal = (W A).toReal * (if i < j then (mergeRate L (A i) (A j)).toReal else 0) := by
      by_cases h : i < j <;> simp [Y, W, h, chordWeight, ENNReal.toReal_mul]
    unfold U V
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hvc,hvd⟩) hvs,
      ENNReal.toReal_add hvc hvd, ENNReal.toReal_sum (fun j _ => hx j), hVs_point]
    unfold Vc Vd
    simp only [ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr fun j _ => hy i j),
      ENNReal.toReal_sum (fun j _ => hy _ j), hyreal, ← Finset.mul_sum, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hdG, hxreal]
    simp_rw [attachment_row_centered hL hβ hmean₁ hmean₂ a A _ (hn _) (hm _)]
    simp only [F, Auxiliary155.signedTerm, W, G, D, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hds]
    ring
  have he := root_integral_difference hβ F U V hU_fin hV_fin hpoint
  refine ⟨he.1, ?_⟩
  rw [he.2]
  change _ = _ + _ + ((rootMass L β U).toReal - (rootMass L β V).toReal)
  have hU_eval :
      (rootMass L β U).toReal =
        ∑ j, ((a j : ℝ) * (rootMass L β (attachmentWeight L β a j 1)).toReal +
          if a j = 2 then (rootMass L β (attachmentWeight L β a j 2)).toReal else 0) := by
    unfold U
    rw [rootMass_sum, ENNReal.toReal_sum (fun j _ => hX_fin j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hX, ENNReal.toReal_add
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hgain j 1 (Or.inl rfl)))
      (by by_cases hj : a j = 2
          · rw [ite_eq_left hj]
            exact hgain j 2 (Or.inr rfl)
          · rw [ite_eq_right hj]
            exact ENNReal.zero_ne_top)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    rfl
  have hVc_eval :
      (rootMass L β Vc).toReal =
        ∑ i, ∑ j, if i < j then (rootMass L β (chordWeight L a i j)).toReal else 0 := by
    unfold Vc
    simp only [rootMass_sum]
    rw [ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr fun j _ => hY_fin i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_sum (fun j _ => hY_fin i j)]
    simp only [hY, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  have hVd_eval : (rootMass L β Vd).toReal = (d : ℝ) * G * (cycleSum L β r a).toReal := by
    simp only [Vd, W, rootMass_mul, hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hdG]
  have hVs_eval : (rootMass L β Vs).toReal =
      if ∃ j, a j = 2 then D * (cycleSum L β r (fun j => if 0 < a j then 1 else 0)).toReal
      else 0 := by
    rw [hVs_eq]
    simp only [apply_ite ENNReal.toReal, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD, ENNReal.toReal_zero]
  unfold V
  rw [rootMass_add, rootMass_add, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hVc_fin,hVd_fin⟩) hVs_fin,
    ENNReal.toReal_add hVc_fin hVd_fin, hU_eval, hVc_eval, hVd_eval, hVs_eval]
  ring

@[expose] def GeneralExpansion (L : ℕ) (β : ℝ≥0) (r d : ℕ) [NeZero r]
    (m : Fin d → Fin r) : Prop :=
  let a := markVector (List.ofFn m)
  (cycleSum L β r a) < ⊤ ∧ Integrable (realRootScore (Auxiliary155.signedTerm L β a))
    (percolationMeasure L β) ∧
  HasDerivWithinAt (fun b : ℝ => (cycleSum L b.toNNReal r a).toReal)
    ((d : ℝ) * flowG L β * chiReal L β * (cycleSum L β r a).toReal +
      (∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
        (cycleSum L β (r + 1) (markVector (List.ofFn (splitPosition m j S)))).toReal) +
      (if ∃ j, a j = 2 then
        flowG L β * chiReal L β * zetaReal L β * (1 + vRate L β / 3) *
          (cycleSum L β r (fun j => if 0 < a j then 1 else 0)).toReal
        else 0) +
      ∫ ω, realRootScore (Auxiliary155.signedTerm L β a) ω ∂percolationMeasure L β) (Ici 0) β

private theorem generalExpansion_of_unnormalized {r d : ℕ} [NeZero r] {L : ℕ} (hL : 1 ≤ L)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean₁ : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hmean₂ : volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3)
    (m : Fin d → Fin r) (hd : d ≤ 3)
    (hm : ∀ j, markVector (List.ofFn m) j ≤ 2)
    (hc : ∀ a, rootMass L β (Auxiliary155.markedWeight L a) = cycleSum L β r a)
    (hcycle : ∀ a, cycleSum L β r a ≠ ⊤)
    (hgain : ∀ j k, k = 1 ∨ k = 2 →
      rootMass L β (attachmentWeight L β (markVector (List.ofFn m)) j k) ≠ ⊤)
    (hchord : ∀ i j, rootMass L β (chordWeight L (markVector (List.ofFn m)) i j) ≠ ⊤)
    (hraw :
      let a := markVector (List.ofFn m)
      HasDerivWithinAt (fun b : ℝ => (cycleSum L b.toNNReal r a).toReal)
        ((∑ j : Fin r, ∑ S ∈ (Finset.univ.filter (fun v => m v = j)).powerset,
            (cycleSum L β (r+1) (markVector (List.ofFn (splitPosition m j S)))).toReal) +
          ((∑ j, ((a j : ℝ) * (rootMass L β (attachmentWeight L β a j 1)).toReal +
            if a j = 2 then (rootMass L β (attachmentWeight L β a j 2)).toReal else 0)) -
          (∑ i, ∑ j, if i < j then (rootMass L β (chordWeight L a i j)).toReal else 0)))
        (Ici 0) β) :
    GeneralExpansion L β r d m := by
  have hE := signed_remainder_identity hL hβ hmean₁ hmean₂ m hd hm hc hcycle hgain hchord
  unfold GeneralExpansion
  refine ⟨(hcycle _).lt_top, hE.1, ?_⟩
  refine hraw.congr_deriv ?_
  dsimp only at hE ⊢
  rw [hE.2]
  ring

theorem marked_lattice_expansion {r d : ℕ} [NeZero r] {L : ℕ} (hL : 1 ≤ L)
    (hr : 2 ≤ r) {β β₂ : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hb : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (hlt : β < β₂) (htr : TruncationEstimates L β₂)
    (hLaw : ∀ n, BoxGeneratorLaw L (Equiv.ulift.{u} : ULift.{u} (sites n) ≃ sites n))
    (hmean₁ : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hmean₂ : volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3)
    (m : Fin d → Fin r) (hd : d ≤ 3) (hm : ∀ j, markVector (List.ofFn m) j ≤ 2) :
    GeneralExpansion L β r d m := by
  classical
  let a := markVector (List.ofFn m)
  have hcycle (a' : Fin r → ℕ) : cycleSum L β r a' ≠ ⊤ := by
    rw [cycleSum_eq_rooted hβ]
    exact ((ConnectedScore.exhaustion htr (cycleTerm hL a')).1 β hlt.le).ne
  have hgain (j : Fin r) (k : ℕ) (hk : k = 1 ∨ k = 2) :
      rootMass L β (attachmentWeight L β a j k) ≠ ⊤ := by
    rw [rootMass_attachment hβ a j k (by omega)]
    exact ((ConnectedScore.exhaustion htr (attachmentTerm hL (reduceMark a j k) j k)).1 β hlt.le).ne
  have hchord (i j : Fin r) : rootMass L β (chordWeight L a i j) ≠ ⊤ := by
    rw [rootMass_chord]
    exact ((ConnectedScore.exhaustion htr (chordTerm hL a i j)).1 β hlt.le).ne
  have hgen := uncentered_marked_derivative hL hr htr hLaw m hm β hlt
  dsimp only at hgen
  rw [lattice_flux_evaluate hL m β] at hgen
  exact generalExpansion_of_unnormalized hL hβ hmean₁ hmean₂ m hd hm
    (rootMass_cycle hβ) hcycle hgain hchord (derivative_cycle_of_lattice hβ hb hlt m hgen)

end Z6.Auxiliary1102
