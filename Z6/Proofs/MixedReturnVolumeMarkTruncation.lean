module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec6
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Proofs.HigherTripleContactPairMoment
public import Z6.Proofs.MixedReturnVolumeMarkTruncationAux

/-!
# Volume marks and the second-moment loss of the mixed return

Helpers are reused from `Z6.Proofs.MixedReturnVolumeMarkTruncationAux`. The unmarked-gain input is
not needed: the mark tail and `ρ` are bounded by any power of `λ` through Markov's inequality with
a high volume moment. The `EntryHistory` hypotheses of the other inputs are supplied by the first
conjunct of `EntryStanding`.
-/

public section

open Classical
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary415

theorem mixed_return_volume_mark_truncation_of_inputs
    (_h_unmarked_mixed_return_gain :
      ∀ (C₀ : ℝ) (_ : 0 < C₀) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀)
        (_ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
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
            let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
              finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
            ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
              (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
              (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
              volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
              pair (fun A B => f B * lossAC 1 A B) ≤
                ENNReal.ofReal (C * d ^ (1 + 1/200 + 5/10000 : ℝ)))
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
    (h_deletion_loss_attachment_bounds :
      ∀ (m : ℕ) (_ : m = 1 ∨ m = 2) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8)
        (_ : 0 < c₀) (_ : c₀ ≤ 1),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            ∀ A B : Finset (Fin 6 → ℤ), A.Nonempty → Disjoint A B →
              0 ≤ contactLossNum L β m A B ∧ 0 ≤ contactLoss L β m A B ∧
              contactLoss L β m A B ≤ C * attachRate L β m A ∧
              C * attachRate L β m A ≤ C / G)
    (h_stopped_growth_lower_bound :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1),
        ∃ c > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
            flowTime L β₀ = entryS0 L →
            ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
              let θ₀ := (3 + δ) / (21 / 2 - δ)
              θ₀ < 0.287 ∧
              flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
              c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)
    (C₀ : ℝ) (hC₀ : 0 < C₀) (m i j : ℕ) (hm : m = 1 ∨ m = 2) (hij : i + j ≤ 4) (P : ℝ) (hP : 0 < P)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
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
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let ζ := zetaReal L β
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
          let b := d ^ (-(1/10000) : ℝ)
          let ρ (A : Finset (Fin 6 → ℤ)) :=
            (∑' x, ENNReal.ofReal (attachWeight L A x) *
              ∫⁻ ω in {ω | ENNReal.ofReal (b * ζ) < ((clusterOff A ω x).encard : ℝ≥0∞)},
                ((clusterOff A ω x).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * ζ * A.card)
          (∀ A B : Finset (Fin 6 → ℤ), A.Nonempty → Disjoint A B →
            ρ A < ⊤ ∧ contactLoss L β 2 A B ≤ 2 * b * contactLoss L β 1 A B + (ρ A).toReal) ∧
          (∀ A B : Set (Fin 6 → ℤ), Z A ≤ ENNReal.ofReal b → Z B ≤ ENNReal.ofReal b →
            Z A ^ i * Z B ^ j ≤ ENNReal.ofReal (b ^ 4)) ∧
          pair (fun A B => Z A ^ i * Z B ^ j * f B * finLift ρ A) ≤ ENNReal.ofReal (C * d ^ P) ∧
          pair (fun A B => if Z A > ENNReal.ofReal b ∨ Z B > ENNReal.ofReal b then
            Z A ^ i * Z B ^ j * f B * lossAC m A B else 0) ≤ ENNReal.ofReal (C * d ^ P) := by
  have _ := hP
  set Q : ℕ := ⌈10000 * (P + 1)⌉₊ with hQdef
  have hQ : 10000 * (P + 1) ≤ (Q : ℝ) := Nat.le_ceil _
  obtain ⟨Cz, hCz, Lz, hLz⟩ := h_stopped_normalized_volume_moments (2 * Q + 10) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Cl, hCl, Ll, hLl⟩ := h_deletion_loss_attachment_bounds m hm δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C1, hC1, L1, hL1d⟩ :=
    h_deletion_loss_attachment_bounds 1 (Or.inl rfl) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨cg, hcg, Lg, hLg⟩ := h_stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₀₁
  refine ⟨1, one_pos, ?_⟩
  intro τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨2 * C₀ * Cz ^ 2 * cg⁻¹ ^ 3 + 4 * C₀ * Cl * Cz * cg⁻¹ ^ 3, by positivity,
    max (max (max Lz Ll) (max L1 Lg)) (max ⌈c₀⁻¹⌉₊ 1), ?_⟩
  intro L hL T HS β hβ hs hT
  have H := HS.1
  have hL1 : 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLz' : Lz ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL)
  have hLl' : Ll ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL)
  have hL1' : L1 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL)
  have hLg' : Lg ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL)
  obtain ⟨hd0, hd1⟩ := Auxiliary242.lambda_le_one hL1 hLc H hβ hs hT
  have hG := Auxiliary243.flowG_pos hL1 hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hs0 : 0 ≤ entryS0 L := zero_le_one.trans (Auxiliary269.one_le_entryS0 hL1)
  obtain ⟨β₀, hβ₀, hflow⟩ := exists_start hL1 hs0
  have hglow : cg * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β :=
    (hLg L hLg' T H β₀ hβ₀ hflow β hβ hs hT).2.2
  have hD := attachRate_one_le hC1 hG (hL1d L hL1' T H β hβ hs hT)
  have hvbZ : ∀ k : ℕ, k + 1 ≤ 2 * Q + 10 →
      volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ k) ≤
        ENNReal.ofReal Cz := by
    intro k hk
    obtain ⟨_, hz, hvb⟩ := hLz L hLz' T H β hβ hs hT (k + 1) (by omega) hk
    rw [Auxiliary253.volumeBiased_Z_eq hβ k]
    simp only [Nat.add_sub_cancel] at hvb
    rw [hvb]
    exact ENNReal.ofReal_le_ofReal hz
  have hv1 := (hLz L hLz' T H β hβ hs hT 1 le_rfl (by omega)).1
  have hv2 := (hLz L hLz' T H β hβ hs hT 2 (by norm_num) (by omega)).1
  intro G χ d pair lossAC Z ζ f hfinv hfb hfsq b ρ
  have hb0 : 0 < b := Real.rpow_pos_of_pos hd0 _
  obtain ⟨hvQ, hzQ, -⟩ := hLz L hLz' T H β hβ hs hT (Q + 2) (by omega) (by omega)
  have hden : 0 < chiReal L β * zetaReal L β ^ (Q + 1) := by positivity
  have hZc : (volumeMoment L β (Q + 2)).toReal / (chiReal L β * zetaReal L β ^ (Q + 1)) ≤ Cz :=
    hzQ
  have hV : volumeMoment L β (Q + 2) = ENNReal.ofReal
      ((volumeMoment L β (Q + 2)).toReal / (chiReal L β * zetaReal L β ^ (Q + 1)) *
        (chiReal L β * zetaReal L β ^ (Q + 1))) := by
    rw [div_mul_cancel₀ _ hden.ne', ENNReal.ofReal_toReal hvQ.ne]
  have hbinv : 0 ≤ (b⁻¹) ^ Q := by positivity
  have hρall : ∀ A : Finset Site, ρ A ≤ ENNReal.ofReal (Cz * (b⁻¹) ^ Q / flowG L β) := by
    intro A
    refine (rho_le hL1 β A hb0 Q hG hχ hζ hV).trans (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_right
      (by rw [mul_comm _ ((b⁻¹) ^ Q), mul_comm Cz]; exact mul_le_mul_of_nonneg_left hZc hbinv)
      hG.le
  have hb1 : 1 ≤ b := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd0 hd1 (by norm_num)
  have hbud := budget (flowLambda L β) (flowG L β) cg P Q hd0 hd1 hcg hglow hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B hA hAB
    exact ⟨lt_of_le_of_lt (hρall A) ENNReal.ofReal_lt_top,
      loss_ineq hL1 hβ hv1 hv2 hb0.le A B hA⟩
  · intro A B hA hB
    calc Z A ^ i * Z B ^ j ≤ ENNReal.ofReal b ^ i * ENNReal.ofReal b ^ j := by gcongr
      _ = ENNReal.ofReal (b ^ (i + j)) := by
        rw [pow_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hb0.le,
          ENNReal.ofReal_pow hb0.le]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb1 hij)
  · set ρm := ENNReal.ofReal (Cz * (b⁻¹) ^ Q / flowG L β) with hρm
    set c3 := ρm * ENNReal.ofReal (C₀ / flowG L β) with hc3
    have hpt : ∀ A C : Set Site, Z A ^ i * Z C ^ j * f C * finLift ρ A ≤
        c3 * (Z A ^ (2 * i) + Z C ^ (2 * j)) := by
      intro A C
      have hfl : finLift ρ A ≤ ρm := by
        unfold finLift
        split_ifs with hA
        · exact hρall _
        · exact zero_le
      have h1 : Z A ^ i * Z C ^ j ≤ Z A ^ (2 * i) + Z C ^ (2 * j) := by
        have := mul_le_sq_add_sq (Z A ^ i) (Z C ^ j)
        rwa [← pow_mul, ← pow_mul, mul_comm i 2, mul_comm j 2] at this
      calc _ ≤ (Z A ^ (2 * i) + Z C ^ (2 * j)) * ENNReal.ofReal (C₀ / flowG L β) * ρm :=
            mul_le_mul' (mul_le_mul' h1 (hfb C)) hfl
        _ = _ := by rw [hc3]; ring
    have hc3top : c3 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    show pairNum L β (fun A B => Z A ^ i * Z B ^ j * f B * finLift ρ A) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ _
    refine (ENNReal.div_le_div_right (pairNum_mono_on
      (F' := fun A C => c3 * (Z A ^ (2 * i) + Z C ^ (2 * j)))
      fun ω C _ _ => hpt _ _) _).trans ?_
    refine (pair_sum_le hL1 hβ hD (fun A => Z A ^ (2 * i)) (fun C => Z C ^ (2 * j))
      (fun z K => Z_shift_inv _ _ z K) hc3top (hvbZ _ (by omega)) (hvbZ _ (by omega))).trans ?_
    rw [hc3, hρm, ofReal_prod3 (by positivity) (by positivity) (by positivity) hCz.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Cz * (b⁻¹) ^ Q / flowG L β * (C₀ / flowG L β) *
        ((flowG L β)⁻¹ * (Cz + Cz)) = 2 * C₀ * Cz ^ 2 * ((b⁻¹) ^ Q * ((flowG L β)⁻¹) ^ 3) := by
      field_simp
      ring
    have hbud' : (b⁻¹) ^ Q * ((flowG L β)⁻¹) ^ 3 ≤ cg⁻¹ ^ 3 * flowLambda L β ^ P := hbud
    have hdP : 0 ≤ flowLambda L β ^ P := Real.rpow_nonneg hd0.le _
    rw [e]
    calc _ ≤ 2 * C₀ * Cz ^ 2 * (cg⁻¹ ^ 3 * flowLambda L β ^ P) :=
          mul_le_mul_of_nonneg_left hbud' (by positivity)
      _ ≤ _ := by
          have : 0 ≤ 4 * C₀ * Cl * Cz * cg⁻¹ ^ 3 * flowLambda L β ^ P := by positivity
          nlinarith
  · set c4 := ENNReal.ofReal ((b⁻¹) ^ Q) * ENNReal.ofReal (C₀ / flowG L β) *
      ENNReal.ofReal (Cl / flowG L β) with hc4
    have hdelm := hLl L hLl' T H β hβ hs hT
    have hpt : ∀ ω : Bond → Bool, ∀ C ∈ clusters ω, C ≠ cluster ω 0 →
        (if Z (cluster ω 0) > ENNReal.ofReal b ∨ Z C > ENNReal.ofReal b then
          Z (cluster ω 0) ^ i * Z C ^ j * f C * lossAC m (cluster ω 0) C else 0) ≤
        c4 * (((Z (cluster ω 0)) ^ (2 * (i + Q)) + (Z (cluster ω 0)) ^ (2 * i)) +
          ((Z C) ^ (2 * j) + (Z C) ^ (2 * (j + Q)))) := by
      intro ω C hC hne
      split_ifs with hcond
      · have hloss : lossAC m (cluster ω 0) C ≤ ENNReal.ofReal (Cl / flowG L β) :=
          loss_pt hdelm ⟨0, mem_cluster_self ω 0⟩ (disjoint_of_clusters hC hne)
        have hmk := markov_pt (Z (cluster ω 0)) (Z C) i j Q hb0 hcond
        calc _ ≤ (ENNReal.ofReal ((b⁻¹) ^ Q) *
              (((Z (cluster ω 0)) ^ (2 * (i + Q)) + (Z (cluster ω 0)) ^ (2 * i)) +
                ((Z C) ^ (2 * j) + (Z C) ^ (2 * (j + Q))))) *
              ENNReal.ofReal (C₀ / flowG L β) * ENNReal.ofReal (Cl / flowG L β) :=
              mul_le_mul' (mul_le_mul' hmk (hfb C)) hloss
          _ = _ := by rw [hc4]; ring
      · exact zero_le
    have hc4top : c4 ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    have hvsum : ∀ a k : ℕ, a + 1 ≤ 2 * Q + 10 → k + 1 ≤ 2 * Q + 10 →
        volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ a +
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ k) ≤
        ENNReal.ofReal Cz + ENNReal.ofReal Cz := by
      intro a k ha hk
      rw [volumeBiased_add hβ]
      exact add_le_add (hvbZ a ha) (hvbZ k hk)
    show pairNum L β (fun A B => if Z A > ENNReal.ofReal b ∨ Z B > ENNReal.ofReal b then
        Z A ^ i * Z B ^ j * f B * lossAC m A B else 0) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ _
    refine (ENNReal.div_le_div_right (pairNum_mono_on
      (F' := fun A C => c4 * (((Z A) ^ (2 * (i + Q)) + (Z A) ^ (2 * i)) +
          ((Z C) ^ (2 * j) + (Z C) ^ (2 * (j + Q))))) hpt) _).trans ?_
    refine (pair_sum_le hL1 hβ hD
      (fun A => (Z A) ^ (2 * (i + Q)) + (Z A) ^ (2 * i))
      (fun C => (Z C) ^ (2 * j) + (Z C) ^ (2 * (j + Q)))
      (fun z K => congrArg₂ (· + ·) (Z_shift_inv (zetaReal L β) _ z K)
        (Z_shift_inv (zetaReal L β) _ z K)) hc4top
      (hvsum _ _ (by omega) (by omega)) (hvsum _ _ (by omega) (by omega))).trans ?_
    rw [hc4, ofReal_prod4 (by positivity) (by positivity) (by positivity) (by positivity)
      hCz.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (b⁻¹) ^ Q * (C₀ / flowG L β) * (Cl / flowG L β) *
        ((flowG L β)⁻¹ * ((Cz + Cz) + (Cz + Cz))) =
        4 * C₀ * Cl * Cz * ((b⁻¹) ^ Q * ((flowG L β)⁻¹) ^ 3) := by
      field_simp
      ring
    have hbud' : (b⁻¹) ^ Q * ((flowG L β)⁻¹) ^ 3 ≤ cg⁻¹ ^ 3 * flowLambda L β ^ P := hbud
    have hdP : 0 ≤ flowLambda L β ^ P := Real.rpow_nonneg hd0.le _
    rw [e]
    calc _ ≤ 4 * C₀ * Cl * Cz * (cg⁻¹ ^ 3 * flowLambda L β ^ P) :=
          mul_le_mul_of_nonneg_left hbud' (by positivity)
      _ ≤ _ := by
          have : 0 ≤ 2 * C₀ * Cz ^ 2 * cg⁻¹ ^ 3 * flowLambda L β ^ P := by positivity
          nlinarith

end Z6

end
