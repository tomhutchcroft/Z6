module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Proofs.TripleContactPairMoments

/-!
# Higher moments of the triple-contact pair term

For `j > 2` the pair moment is interpolated (pointwise `y^j ≤ r^(j-2) y^2 + r⁻¹^(J-j) y^J`) between
the second moment (`triple_contact_exponent_gains`) and a high bounded moment
(`pair_normalized_contact_moment`, with `B ≤ M`, `η₁ ≤ λ ≤ 1` and the bounded normalized volume
moments). The paper uses Hölder; the pointwise form needs only monotonicity and additivity of the
pair bracket.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary253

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

theorem pairNum_const_mul {L : ℕ} {β : ℝ≥0} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairNum L β (fun A C => c * F A C) = c * pairNum L β F := by
  unfold pairNum rootBracket
  rw [← lintegral_const_mul' c _ hc]
  refine lintegral_congr fun ω => ?_
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun C => ?_
  ring

theorem pt_ineq (y r s : ℝ≥0∞) (hrs : r * s = 1) (j J : ℕ) (hj : 2 ≤ j) (hJ : j ≤ J) :
    y ^ j ≤ r ^ (j - 2) * y ^ 2 + s ^ (J - j) * y ^ J := by
  by_cases hy : y ≤ r
  · calc y ^ j = y ^ (j - 2) * y ^ 2 := by
          rw [← pow_add]; congr 1; omega
      _ ≤ r ^ (j - 2) * y ^ 2 := by gcongr
      _ ≤ _ := le_self_add
  · have hy' := (not_le.mp hy).le
    have : y ^ j ≤ s ^ (J - j) * y ^ J := by
      calc y ^ j = (r * s) ^ (J - j) * y ^ j := by rw [hrs, one_pow, one_mul]
        _ = s ^ (J - j) * (r ^ (J - j) * y ^ j) := by rw [mul_pow]; ring
        _ ≤ s ^ (J - j) * (y ^ (J - j) * y ^ j) := by gcongr
        _ = s ^ (J - j) * y ^ J := by
          rw [← pow_add]; congr 2; omega
    exact this.trans le_add_self

theorem pair_interp {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (j J : ℕ) (hj : 2 ≤ j) (hJ : j ≤ J) (D g N2 NJ : ℝ≥0∞) (a : ℝ) (ha : 0 < a)
    (h2 : pairNum L β (fun A B => (mergeRate L A B / g) ^ 2) / D ≤ N2)
    (hJb : pairNum L β (fun A B => (mergeRate L A B / g) ^ J) / D ≤ NJ) :
    pairNum L β (fun A B => (mergeRate L A B / g) ^ j) / D ≤
      ENNReal.ofReal a⁻¹ ^ (j - 2) * N2 + ENNReal.ofReal a ^ (J - j) * NJ := by
  have hrs : ENNReal.ofReal a⁻¹ * ENNReal.ofReal a = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one]
  have hr : ENNReal.ofReal a⁻¹ ^ (j - 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hs : ENNReal.ofReal a ^ (J - j) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hpt : ∀ A B : Set (Fin 6 → ℤ), (mergeRate L A B / g) ^ j ≤
      ENNReal.ofReal a⁻¹ ^ (j - 2) * (mergeRate L A B / g) ^ 2 +
        ENNReal.ofReal a ^ (J - j) * (mergeRate L A B / g) ^ J :=
    fun A B => pt_ineq _ _ _ hrs j J hj hJ
  calc pairNum L β (fun A B => (mergeRate L A B / g) ^ j) / D
      ≤ pairNum L β (fun A B => ENNReal.ofReal a⁻¹ ^ (j - 2) * (mergeRate L A B / g) ^ 2 +
        ENNReal.ofReal a ^ (J - j) * (mergeRate L A B / g) ^ J) / D :=
        ENNReal.div_le_div_right (pairNum_mono hpt) D
    _ = ENNReal.ofReal a⁻¹ ^ (j - 2) *
          (pairNum L β (fun A B => (mergeRate L A B / g) ^ 2) / D) +
        ENNReal.ofReal a ^ (J - j) *
          (pairNum L β (fun A B => (mergeRate L A B / g) ^ J) / D) := by
        rw [pairNum_add hβ, pairNum_const_mul hr, pairNum_const_mul hs, ENNReal.add_div,
          mul_div_assoc, mul_div_assoc]
    _ ≤ _ := by gcongr

/-- Convert the `Z`-moment of the target into the normalized volume moment. -/
theorem volumeBiased_Z_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ) :
    volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ m) =
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ m) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  unfold volumeBiased
  congr 1
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
  simp only [normalizedVolume]
  rw [ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_toReal hω]

end Auxiliary253

theorem higher_triple_contact_pair_moment_of_inputs
    (h_triple_contact_exponent_gains :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let d := flowLambda L β
            let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                    mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
            let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
            let κ : ℝ := 11/5000
            let κS : ℝ := 23/1000
            let ι₀ : ℝ := 1/100000
            let ι₁ : ℝ := 1/500
            let ι₂ : ℝ := 3/2000
            let θ := 2/7 + 8*δ
            2*κ - ι₀ = 0.00439 ∧
            κS - 6*κ - 7*ι₀ - ι₁ - 2*ι₂ = 0.00473 ∧
            0.0051 < 1 - 3*θ - 8*κ - 5*κS - 7*ι₀ - ι₁ - 2*ι₂ ∧
            pair (fun A B => Y A B ^ 2) ≤ ENNReal.ofReal (C * d ^ (1 + 1/250 : ℝ)))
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
    (j : ℕ) (hj : 2 < j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        pair (fun A B => Y A B ^ j) ≤ ENNReal.ofReal (C * d ^ (1 + 1/500 : ℝ)) := by
  obtain ⟨C₂, hC₂, L₂, hL₂⟩ := h_triple_contact_exponent_gains δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨n, hn⟩ : ∃ n : ℕ, j = n + 2 := ⟨j - 2, by omega⟩
  have hn1 : 1 ≤ n := by omega
  set J : ℕ := j + 502 * n with hJdef
  obtain ⟨C₁, L₁, hL₁⟩ := h_pair_normalized_contact_moment J (by omega) δ M c₀ K K' hδ hc₀ hc₀₁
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
  refine ⟨C₂ + CJ, by linarith, max (max (max L₂ L₁) (max L₃ ⌈c₀⁻¹⌉₊)) 1, ?_⟩
  intro L hL T H β hβ hs hT
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL₂' : L₂ ≤ L := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL₁' : L₁ ≤ L := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL₃' : L₃ ≤ L := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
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
  have h2 := (hL₂ L hL₂' T H β hβ hs hT).2.2.2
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
  have hNJ : Auxiliary253.pairNum L β (fun A B => (mergeRate L A B / ENNReal.ofReal (flowG L β * chiReal L β)) ^ J) /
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
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hγ : (0 : ℝ) < 1 / (500 * (n : ℝ)) := by positivity
  have ha : 0 < flowLambda L β ^ (1 / (500 * (n : ℝ))) := Real.rpow_pos_of_pos hd0 _
  have hint := Auxiliary253.pair_interp hβ j J (by omega) (by omega)
    (ENNReal.ofReal (flowG L β * chiReal L β ^ 2))
    (ENNReal.ofReal (flowG L β * chiReal L β))
    (ENNReal.ofReal (C₂ * flowLambda L β ^ (1 + 1 / 250 : ℝ))) (ENNReal.ofReal CJ)
    (flowLambda L β ^ (1 / (500 * (n : ℝ)))) ha h2 hNJ
  show Auxiliary253.pairNum L β (fun A B => (mergeRate L A B /
    ENNReal.ofReal (flowG L β * chiReal L β)) ^ j) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ _
  refine hint.trans ?_
  have hj2 : j - 2 = n := by omega
  have hJj : J - j = 502 * n := by omega
  rw [hj2, hJj]
  set d := flowLambda L β with hd
  set a := d ^ (1 / (500 * (n : ℝ))) with hadef
  have ha_pow : a ^ n = d ^ (1 / 500 : ℝ) := by
    rw [hadef, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    congr 1
    field_simp
  have hd5 : 0 < d ^ (1 / 500 : ℝ) := Real.rpow_pos_of_pos hd0 _
  rw [← ENNReal.ofReal_pow (inv_nonneg.mpr ha.le), ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ha.le) _),
    ← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_mul (pow_nonneg ha.le _),
    ← ENNReal.ofReal_add (mul_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _)
      (mul_nonneg hC₂.le (Real.rpow_nonneg hd0.le _))) (mul_nonneg (pow_nonneg ha.le _) hCJ0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : a⁻¹ ^ n * (C₂ * d ^ (1 + 1 / 250 : ℝ)) = C₂ * d ^ (1 + 1 / 500 : ℝ) := by
    rw [inv_pow, ha_pow]
    have : d ^ (1 + 1 / 250 : ℝ) = d ^ (1 + 1 / 500 : ℝ) * d ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add hd0]; norm_num
    rw [this]
    field_simp
  have e2 : a ^ (502 * n) * CJ ≤ CJ * d ^ (1 + 1 / 500 : ℝ) := by
    rw [pow_mul', ha_pow, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hCJ0
    exact Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by norm_num)
  nlinarith [e1, e2]

end Z6

end
