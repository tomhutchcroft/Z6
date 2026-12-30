module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.HigherTripleContactPairMoment

/-!
# Volume moment of the joining pair

For `k = ⌈q⌉` the pair moment of `Z_A^q` is bounded by `Z^q ≤ 1 + Z^k`, the marginal identity `E_p
φ(A) = Ê[D₁ φ]` of the attachment normalization, and `D₁ φ ≤ D₁² + φ²` with `Ê D₁² ≤ 2 + η₁`
(pointwise `D² ≤ (D - 1)² + 2 D`). The same holds for the `B` marginal.
-/

public section

open Classical
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary416

abbrev Site := Fin 6 → ℤ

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

theorem mul_div_cancel_left_ennreal {a : ℝ≥0∞} (X : ℝ≥0∞) (h0 : a ≠ 0) (ht : a ≠ ⊤) :
    a * X / a = X := by
  rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel h0 ht, one_mul]

theorem volumeBiased_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun A => F A + G A) = volumeBiased L β F + volumeBiased L β G := by
  rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ,
    ← ENNReal.add_div, ← tsum_add]
  congr 1
  exact tsum_congr fun _ => by ring

theorem volumeBiased_mono_pt {L : ℕ} {β : ℝ≥0} {F F' : Set Site → ℝ≥0∞}
    (h : ∀ K, F K ≤ F' K) : volumeBiased L β F ≤ volumeBiased L β F' := by
  unfold volumeBiased
  gcongr with ω
  exact h _

theorem mul_le_sq_add_sq (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · calc x * y ≤ y * y := mul_le_mul_left h _
      _ = y ^ 2 := (sq y).symm
      _ ≤ _ := le_add_self
  · calc x * y ≤ x * x := mul_le_mul_right h _
      _ = x ^ 2 := (sq x).symm
      _ ≤ _ := le_self_add

theorem rpow_le_one_add_pow (y : ℝ≥0∞) (q : ℝ) (hq : 0 ≤ q) (j : ℕ) (hj : q ≤ j) :
    y ^ q ≤ 1 + y ^ j := by
  by_cases hy : y ≤ 1
  · exact (ENNReal.rpow_le_one hy hq).trans le_self_add
  · have h1 : 1 ≤ y := (not_le.mp hy).le
    have := ENNReal.rpow_le_rpow_of_exponent_le h1 hj
    rw [ENNReal.rpow_natCast] at this
    exact this.trans le_add_self

/-- Pointwise `D² ≤ (D - 1)² + 2 D`. -/
theorem sq_le_err_add {a : ℝ} :
    ENNReal.ofReal a ^ 2 ≤ ENNReal.ofReal ((a - 1) ^ 2) + 2 * ENNReal.ofReal a := by
  rcases le_total a 0 with ha | ha
  · rw [ENNReal.ofReal_of_nonpos ha]
    simp
  · rw [← ENNReal.ofReal_pow ha, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

theorem Z_shift_inv (ζ : ℝ) (k : ℕ) (z : Site) (K : Set Site) :
    (((((· + z) '' K).encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ k) =
      (((K.encard : ℝ≥0∞) / ENNReal.ofReal ζ) ^ k) := by
  rw [(add_left_injective z).encard_image]

end Auxiliary416

open Auxiliary416

theorem joining_pair_volume_moment_of_inputs
    (h_attachment_row_marginal_and_loss_bounds :
      ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
          (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
            attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
          (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
            volumeBiased L β (attachmentRow L β f) = pair f) ∧
          ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
            attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧
              contactLoss L β m A B ≤ C / G)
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
    (h_attachment_normalization :
      ∀ (L : ℕ) (_ : 1 ≤ L) (β : ℝ≥0) (_ : (β : ℝ≥0∞) < criticalIntensity L),
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) < ⊤ ∧
        HasDerivWithinAt (chiReal L)
          (rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A B)).toReal
          (Set.Ici 0) β ∧
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) =
          clusterAverage L β (finLift fun A => (A.card : ℝ≥0∞) * attachMoment L β A 1) ∧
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
              volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)))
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
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal C := by
  have _ := h_attachment_row_marginal_and_loss_bounds
  set k : ℕ := ⌈q⌉₊ with hk
  have hqk : q ≤ (k : ℝ) := Nat.le_ceil q
  obtain ⟨Cz, hCz, Lz, hLz⟩ := h_stopped_normalized_volume_moments (2 * k + 1) δ M c₀ K K' hc₀ hc₀₁
  refine ⟨8 + 2 * Cz, by positivity, max (max Lz ⌈c₀⁻¹⌉₊) 1, ?_⟩
  intro L hL T H β hβ hs hT G χ pair Z
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hLz' : Lz ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  obtain ⟨hd0, hd1⟩ := Auxiliary242.lambda_le_one hL1 hLc H hβ hs hT
  have hG := Auxiliary243.flowG_pos hL1 hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  have hs1 := Auxiliary269.one_le_entryS0 hL1
  obtain ⟨_, _, _, hpb⟩ := H.1
  obtain ⟨_, _, _, heta, hB⟩ := hpb (β : ℝ) β.coe_nonneg hβ' (by linarith) hT
  have heta1 : eta1 L β ≤ ENNReal.ofReal (flowLambda L β) := by
    simpa only [Real.toNNReal_coe] using (le_trans (le_add_right (le_add_right le_rfl)) heta)
  have heta2 : eta1 L β ≤ 1 := heta1.trans (ENNReal.ofReal_le_one.mpr hd1)
  obtain ⟨hfin, hder, -, hmean, hl, hr⟩ := h_attachment_normalization L hL1 β hβ
  have hn0 : ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos hG (pow_pos hχ 2))).ne'
  have hleft : ∀ φ : Set Site → ℝ≥0∞, Auxiliary416.pairNum L β (fun A _ => φ A) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * φ K) := by
    intro φ
    rw [show Auxiliary416.pairNum L β (fun A _ => φ A) = _ from hl φ,
      Auxiliary416.mul_div_cancel_left_ennreal _ hn0 ENNReal.ofReal_ne_top]
  have hright : ∀ φ : Set Site → ℝ≥0∞, (∀ (z : Site) (K : Set Site), φ ((· + z) '' K) = φ K) →
      Auxiliary416.pairNum L β (fun _ B => φ B) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * φ K) := by
    intro φ hφ
    rw [show Auxiliary416.pairNum L β (fun _ B => φ B) = _ from hr φ hφ,
      Auxiliary416.mul_div_cancel_left_ennreal _ hn0 ENNReal.ofReal_ne_top]
  -- total mass of the pair law
  have hone : Auxiliary416.pairNum L β (fun _ _ => 1) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ 1 := by
    set R := rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) with hR
    have hpn : Auxiliary416.pairNum L β (fun _ _ => 1) = R := by
      unfold Auxiliary416.pairNum
      simp only [mul_one, hR]
    have hGe : flowG L β * chiReal L β ^ 2 = R.toReal := by
      unfold flowG
      rw [hder.derivWithin (uniqueDiffOn_Ici 0 β β.coe_nonneg)]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hχ.ne')
    rw [hpn, hGe, ENNReal.ofReal_toReal hfin.ne]
    exact ENNReal.div_self_le_one
  -- the mean of `D₁` and the second moment
  have hvbD : volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K)) ≤ 1 := by
    have := hleft (fun _ => 1)
    simp only [mul_one] at this
    rw [← this]
    exact hone
  have hDsq : volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) ^ 2) ≤
      1 + 2 * 1 := by
    have hpt : ∀ K : Set Site, ENNReal.ofReal (finLift (attachRate L β 1) K) ^ 2 ≤
        finLift (fun A => ENNReal.ofReal ((attachRate L β 1 A - 1) ^ 2)) K +
          2 * ENNReal.ofReal (finLift (attachRate L β 1) K) := by
      intro K
      by_cases hK : K.Finite
      · simp only [finLift, hK, dite_true]
        exact Auxiliary416.sq_le_err_add
      · simp [finLift, hK]
    calc _ ≤ volumeBiased L β (fun K => finLift (fun A => ENNReal.ofReal
          ((attachRate L β 1 A - 1) ^ 2)) K +
          2 * ENNReal.ofReal (finLift (attachRate L β 1) K)) :=
          Auxiliary416.volumeBiased_mono_pt hpt
      _ = eta1 L β + 2 * volumeBiased L β (fun K =>
          ENNReal.ofReal (finLift (attachRate L β 1) K)) := by
          rw [Auxiliary416.volumeBiased_add hβ, volumeBiased_const_mul hβ, eta1, hmean]
      _ ≤ _ := add_le_add heta2 (mul_le_mul_right hvbD _)
  have hvbZ : volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^
      (2 * k)) ≤ ENNReal.ofReal Cz := by
    obtain ⟨_, hz, hvb⟩ := hLz L hLz' T H β hβ hs hT (2 * k + 1) (by omega) le_rfl
    rw [Auxiliary253.volumeBiased_Z_eq hβ (2 * k)]
    simp only [Nat.add_sub_cancel] at hvb
    rw [hvb]
    exact ENNReal.ofReal_le_ofReal hz
  have hZk : ∀ K : Set Site, ((Z K) ^ k) ^ 2 = (Z K) ^ (2 * k) := fun K => by
    rw [← pow_mul, mul_comm]
  have hmarg : ∀ φ : Set Site → ℝ≥0∞,
      volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * φ K) ≤
        1 + 2 * 1 + volumeBiased L β (fun K => φ K ^ 2) := by
    intro φ
    calc _ ≤ volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) ^ 2 +
          φ K ^ 2) := Auxiliary416.volumeBiased_mono_pt fun K => Auxiliary416.mul_le_sq_add_sq _ _
      _ = _ := Auxiliary416.volumeBiased_add hβ _ _
      _ ≤ _ := add_le_add hDsq le_rfl
  have hA : Auxiliary416.pairNum L β (fun A _ => (Z A) ^ k) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ 1 + 2 * 1 + ENNReal.ofReal Cz := by
    rw [hleft (fun A => (Z A) ^ k)]
    refine (hmarg (fun A => (Z A) ^ k)).trans (add_le_add le_rfl ?_)
    simp only [hZk]
    exact hvbZ
  have hBm : Auxiliary416.pairNum L β (fun _ B => (Z B) ^ k) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ 1 + 2 * 1 + ENNReal.ofReal Cz := by
    rw [hright (fun A => (Z A) ^ k) (fun z K => Auxiliary416.Z_shift_inv (zetaReal L β) k z K)]
    refine (hmarg (fun A => (Z A) ^ k)).trans (add_le_add le_rfl ?_)
    simp only [hZk]
    exact hvbZ
  show Auxiliary416.pairNum L β (fun A B => Z A ^ q + Z B ^ q) /
    ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ _
  have hsum : Auxiliary416.pairNum L β (fun A B => (1 + Z A ^ k) + (1 + Z B ^ k)) =
      (Auxiliary416.pairNum L β (fun _ _ => 1) + Auxiliary416.pairNum L β (fun A _ => Z A ^ k)) +
        (Auxiliary416.pairNum L β (fun _ _ => 1) + Auxiliary416.pairNum L β (fun _ B => Z B ^ k)) :=
    (Auxiliary416.pairNum_add hβ (fun A _ => 1 + Z A ^ k) (fun _ B => 1 + Z B ^ k)).trans
      (congrArg₂ _ (Auxiliary416.pairNum_add hβ (fun _ _ => 1) (fun A _ => Z A ^ k))
        (Auxiliary416.pairNum_add hβ (fun _ _ => 1) (fun _ B => Z B ^ k)))
  refine (ENNReal.div_le_div_right (Auxiliary416.pairNum_mono (F' := fun A B => (1 + Z A ^ k) +
    (1 + Z B ^ k)) fun A B => add_le_add
      (Auxiliary416.rpow_le_one_add_pow _ q hq k hqk) (Auxiliary416.rpow_le_one_add_pow _ q hq k hqk)) _).trans ?_
  rw [hsum, ENNReal.add_div, ENNReal.add_div, ENNReal.add_div]
  calc _ ≤ (1 + (1 + 2 * 1 + ENNReal.ofReal Cz)) + (1 + (1 + 2 * 1 + ENNReal.ofReal Cz)) :=
        add_le_add (add_le_add hone hA) (add_le_add hone hBm)
    _ = ENNReal.ofReal (8 + 2 * Cz) := by
        rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp
        ring

end Z6

end
