module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.HigherTripleContactPairMoment
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning

/-!
# Rate moment of the joining pair

The pair rate moment of real order `q ≥ 0` follows from the integer moment `j = max 1 ⌈q⌉` of
`pair_normalized_contact_moment` through the pointwise bound `y ^ q ≤ 1 + y ^ j`, with the total
mass `pair 1 ≤ 1` supplied by the attachment normalization.
-/

public section

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2963

/-- The numerator of the pair bracket. -/
noncomputable def pairNum (L : ℕ) (β : ℝ≥0)
    (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        mergeRate L A C * F A C)

theorem pairNum_mono {L : ℕ} {β : ℝ≥0} {F F' : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ A C, F A C ≤ F' A C) : pairNum L β F ≤ pairNum L β F' := by
  unfold pairNum rootBracket
  refine lintegral_mono fun ω => ENNReal.div_le_div_right ?_ _
  exact tsum_le_tsum fun C => mul_le_mul_right (h _ _) _

theorem pairNum_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairNum L β (fun A C => F A C + G A C) = pairNum L β F + pairNum L β G := by
  unfold pairNum
  have := Auxiliary45.rootBracket_pair_add (L := L) (β := β) hβ
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * F A B)
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * G A B)
  simp only [mul_add]
  exact this

theorem rpow_le_one_add_pow (y : ℝ≥0∞) (q : ℝ) (hq : 0 ≤ q) (j : ℕ) (hj : q ≤ j) :
    y ^ q ≤ 1 + y ^ j := by
  by_cases hy : y ≤ 1
  · exact (ENNReal.rpow_le_one hy hq).trans le_self_add
  · have h1 : 1 ≤ y := (not_le.mp hy).le
    have := ENNReal.rpow_le_rpow_of_exponent_le h1 hj
    rw [ENNReal.rpow_natCast] at this
    exact this.trans le_add_self

theorem pair_one_le {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Auxiliary2963.pairNum L β (fun _ _ => 1) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ 1 := by
  obtain ⟨hfin, hd, -⟩ := attachment_normalization_of_inputs.{0}
    (fun _ _ _ J hJ f _ hβ => merger_generator_deriv J hJ f hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL1 hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  set R := rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) with hR
  have hpn : Auxiliary2963.pairNum L β (fun _ _ => 1) = R := by
    unfold Auxiliary2963.pairNum
    simp only [mul_one, hR]
  have hG : flowG L β * chiReal L β ^ 2 = R.toReal := by
    unfold flowG
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 β β.coe_nonneg)]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hχ.ne')
  rw [hpn, hG, ENNReal.ofReal_toReal hfin.ne]
  exact ENNReal.div_self_le_one

end Auxiliary2963

theorem joining_pair_rate_moment_of_inputs
    (h_pair_normalized_contact_moment :
      ∀ (j : ℕ) (_ : 1 ≤ j) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀)
        (_ : c₀ ≤ 1),
        ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                    mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
            let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
            let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
            let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
            pair (fun A C => Y A C ^ j) ≤
              ENNReal.ofReal (C₁ * flowB L β ^ j) *
                (1 + eta1 L β) ^ (1 / 2 : ℝ) * (1 + z (2 * j + 1)) ^ (1 / 2 : ℝ))
    (h_stopped_normalized_volume_moments :
      ∀ (n : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            let z := fun (b : ℝ≥0) k =>
              (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
            ∀ k : ℕ, 1 ≤ k → k ≤ n →
              volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
              volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
                ENNReal.ofReal (z βt k))
    (q : ℝ) (hq : 0 ≤ q)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal C := by
  set J : ℕ := max 1 ⌈q⌉₊ with hJdef
  have hJ1 : 1 ≤ J := le_max_left _ _
  have hqJ : q ≤ (J : ℝ) := (Nat.le_ceil q).trans (by exact_mod_cast le_max_right _ _)
  obtain ⟨C₁, L₁, hL₁⟩ := h_pair_normalized_contact_moment J hJ1 δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C₃, hC₃, L₃, hL₃⟩ := h_stopped_normalized_volume_moments (2 * J + 1) δ M c₀ K K' hc₀ hc₀₁
  set E : ℝ≥0∞ := ENNReal.ofReal (|C₁| * M ^ J) * (1 + 1) ^ (1 / 2 : ℝ) *
    (1 + ENNReal.ofReal C₃) ^ (1 / 2 : ℝ) with hE
  have hEtop : E ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.one_ne_top⟩)
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
  set CJ : ℝ := E.toReal with hCJ
  have hCJ0 : 0 ≤ CJ := ENNReal.toReal_nonneg
  have hEeq : E = ENNReal.ofReal CJ := (ENNReal.ofReal_toReal hEtop).symm
  refine ⟨1 + CJ, by linarith, max (max (max L₁ L₃) ⌈c₀⁻¹⌉₊) 1, ?_⟩
  intro L hL T H β hβ hs hT
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL₁' : L₁ ≤ L := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL₃' : L₃ ≤ L := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  obtain ⟨hd0, hd1⟩ := Auxiliary242.lambda_le_one hL1 hLc H hβ hs hT
  have hG := Auxiliary243.flowG_pos hL1 hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hs1 := Auxiliary269.one_le_entryS0 hL1
  obtain ⟨_, _, _, hpb⟩ := H.1
  obtain ⟨_, _, _, heta, hB⟩ := hpb (β : ℝ) β.coe_nonneg hβ' (by linarith) hT
  have heta1 : eta1 L β ≤ ENNReal.ofReal (flowLambda L β) := by
    simpa only [Real.toNNReal_coe] using (le_trans (le_add_right (le_add_right le_rfl)) heta)
  have heta2 : eta1 L β ≤ 1 := heta1.trans (ENNReal.ofReal_le_one.mpr hd1)
  have hB0 : 0 ≤ flowB L β := by
    unfold flowB; exact div_nonneg (Real.sqrt_nonneg _) hG.le
  have h1 := hL₁ L hL₁' T H β hβ hs hT
  have h3 := hL₃ L hL₃' T H β hβ hs hT (2 * J + 1) (by omega) le_rfl
  obtain ⟨_, hz, hvb⟩ := h3
  have hZ := Auxiliary253.volumeBiased_Z_eq hβ (2 * J + 1 - 1)
  have hzle : volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^
      (2 * J + 1 - 1)) ≤ ENNReal.ofReal C₃ := by
    rw [hZ]
    simp only at hvb
    rw [hvb]
    exact ENNReal.ofReal_le_ofReal hz
  have hNJ : Auxiliary2963.pairNum L β (fun A B => (mergeRate L A B / ENNReal.ofReal (flowG L β * chiReal L β)) ^ J) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ ENNReal.ofReal CJ := by
    refine le_trans h1 ?_
    rw [← hEeq, hE]
    refine mul_le_mul' (mul_le_mul' ?_ ?_) ?_
    · refine ENNReal.ofReal_le_ofReal ?_
      calc C₁ * flowB L β ^ J ≤ |C₁| * flowB L β ^ J :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hB0 _)
        _ ≤ |C₁| * M ^ J := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hB J) (abs_nonneg _)
    · exact ENNReal.rpow_le_rpow (add_le_add le_rfl heta2) (by norm_num)
    · exact ENNReal.rpow_le_rpow (add_le_add le_rfl hzle) (by norm_num)
  have h0 := Auxiliary2963.pair_one_le hL1 hβ
  show Auxiliary2963.pairNum L β (fun A B => (mergeRate L A B /
    ENNReal.ofReal (flowG L β * chiReal L β)) ^ q) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ _
  calc _ ≤ Auxiliary2963.pairNum L β (fun A B => 1 + (mergeRate L A B /
        ENNReal.ofReal (flowG L β * chiReal L β)) ^ J) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) :=
        ENNReal.div_le_div_right
          (Auxiliary2963.pairNum_mono fun A B => Auxiliary2963.rpow_le_one_add_pow _ q hq J hqJ) _
    _ = Auxiliary2963.pairNum L β (fun _ _ => 1) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) +
        Auxiliary2963.pairNum L β (fun A B => (mergeRate L A B /
          ENNReal.ofReal (flowG L β * chiReal L β)) ^ J) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
        rw [Auxiliary2963.pairNum_add hβ, ENNReal.add_div]
    _ ≤ 1 + ENNReal.ofReal CJ := add_le_add h0 hNJ
    _ = _ := by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hCJ0]

end Z6

end
