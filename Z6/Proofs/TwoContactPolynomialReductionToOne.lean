module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
import Z6.Foundations.Brackets
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Two-contact polynomial reduction to one contact -/

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

public section

namespace Z6.Auxiliary532

theorem cl_trans {ω : Bond → Bool} {x y z : Fin 6 → ℤ} (h1 : y ∈ cluster ω x)
    (h2 : z ∈ cluster ω y) : z ∈ cluster ω x :=
  Relation.ReflTransGen.trans h1 h2

theorem pivotalDist_triangle {ω : Bond → Bool} {c₁ c₂ y : Fin 6 → ℤ}
    (hc : c₂ ∈ cluster ω c₁) (hy : y ∈ cluster ω c₁) :
    pivotalDist ω c₁ c₂ ≤ pivotalDist ω c₁ y + pivotalDist ω c₂ y := by
  have hc1 : c₁ ∈ cluster ω c₂ := (mem_cluster_comm ω c₁ c₂).1 hc
  have hy2 : y ∈ cluster ω c₂ := cl_trans hc1 hy
  have hsub : pivotalBonds ω c₁ c₂ ⊆ pivotalBonds ω c₁ y ∪ pivotalBonds ω c₂ y := by
    rintro e ⟨he, -, hnot⟩
    by_contra hne
    simp only [mem_union, not_or] at hne
    obtain ⟨h1, h2⟩ := hne
    have h1' : y ∈ cluster (Function.update ω e false) c₁ := by
      by_contra h
      exact h1 ⟨he, hy, h⟩
    have h2' : y ∈ cluster (Function.update ω e false) c₂ := by
      by_contra h
      exact h2 ⟨he, hy2, h⟩
    exact hnot (cl_trans h1' ((mem_cluster_comm _ c₂ y).1 h2'))
  unfold pivotalDist
  calc (pivotalBonds ω c₁ c₂).ncard ≤ (pivotalBonds ω c₁ y ∪ pivotalBonds ω c₂ y).ncard :=
        Set.ncard_le_ncard hsub ((pivotalBonds_finite hy).union (pivotalBonds_finite hy2))
    _ ≤ _ := Set.ncard_union_le _ _

theorem poly_tri {q q₁ q₂ : ℝ} (j : ℕ) (h0 : 0 ≤ q) (h1 : 0 ≤ q₁) (h2 : 0 ≤ q₂)
    (hq : q ≤ q₁ + q₂) : (1 + q) ^ j ≤ 2 ^ j * ((1 + q₁) ^ j + (1 + q₂) ^ j) := by
  have hm1 : 1 ≤ max (1 + q₁) (1 + q₂) := le_trans (by linarith) (le_max_left _ _)
  have hma := le_max_left (1 + q₁) (1 + q₂)
  have hmb := le_max_right (1 + q₁) (1 + q₂)
  have h3 : 1 + q ≤ 2 * max (1 + q₁) (1 + q₂) := by linarith
  calc (1 + q) ^ j ≤ (2 * max (1 + q₁) (1 + q₂)) ^ j := pow_le_pow_left₀ (by linarith) h3 j
    _ = 2 ^ j * (max (1 + q₁) (1 + q₂)) ^ j := mul_pow _ _ _
    _ ≤ 2 ^ j * ((1 + q₁) ^ j + (1 + q₂) ^ j) := by
        gcongr
        have p1 : 0 ≤ (1 + q₁) ^ j := pow_nonneg (by linarith) j
        have p2 : 0 ≤ (1 + q₂) ^ j := pow_nonneg (by linarith) j
        rcases max_choice (1 + q₁) (1 + q₂) with h | h <;> rw [h] <;> linarith

theorem ofReal_poly_le {P D D₁ D₂ den : ℝ} (j : ℕ) (hden : 0 ≤ den) (hD : D ≤ D₁ + D₂)
    (h0 : 0 ≤ D) (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂) :
    ENNReal.ofReal (P * (1 + D / den) ^ j) ≤
      2 ^ j * (ENNReal.ofReal (P * (1 + D₁ / den) ^ j) +
        ENNReal.ofReal (P * (1 + D₂ / den) ^ j)) := by
  have q0 : 0 ≤ D / den := div_nonneg h0 hden
  have q1 : 0 ≤ D₁ / den := div_nonneg h1 hden
  have q2 : 0 ≤ D₂ / den := div_nonneg h2 hden
  have hq : D / den ≤ D₁ / den + D₂ / den := by rw [← add_div]; exact div_le_div_of_nonneg_right hD hden
  by_cases hP : 0 ≤ P
  · have key := poly_tri j q0 q1 q2 hq
    have hmul : P * (1 + D / den) ^ j ≤ 2 ^ j * (P * (1 + D₁ / den) ^ j + P * (1 + D₂ / den) ^ j) := by
      calc P * (1 + D / den) ^ j ≤ P * (2 ^ j * ((1 + D₁ / den) ^ j + (1 + D₂ / den) ^ j)) :=
            mul_le_mul_of_nonneg_left key hP
        _ = _ := by ring
    calc ENNReal.ofReal (P * (1 + D / den) ^ j)
        ≤ ENNReal.ofReal (2 ^ j * (P * (1 + D₁ / den) ^ j + P * (1 + D₂ / den) ^ j)) :=
          ENNReal.ofReal_le_ofReal hmul
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add
          (mul_nonneg hP (pow_nonneg (by linarith) j)) (mul_nonneg hP (pow_nonneg (by linarith) j))]
        simp
  · have : P * (1 + D / den) ^ j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.mp hP).le (pow_nonneg (by linarith) j)
    rw [ENNReal.ofReal_of_nonpos this]
    exact zero_le

/-- The row sum of the interaction over `A`. -/
@[expose] noncomputable def mf (L : ℕ) (A : Set (Fin 6 → ℤ)) (y : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' a : A, ENNReal.ofReal (interaction L (y - a))

theorem mergeRate_eq (L : ℕ) (A F : Set (Fin 6 → ℤ)) : mergeRate L A F = ∑' b : F, mf L A b := by
  unfold mergeRate mf
  exact tsum_comm

theorem sum_x (L : ℕ) (A : Set (Fin 6 → ℤ)) (y : Fin 2 → Fin 6 → ℤ) (c : ℝ≥0∞) :
    ∑' x : Fin 2 → A, (∏ j, ENNReal.ofReal (interaction L (y j - (x j).val))) * c =
      mf L A (y 0) * mf L A (y 1) * c := by
  rw [← ((finTwoArrowEquiv A).symm.tsum_eq _)]
  calc ∑' p : A × A, (∏ j, ENNReal.ofReal (interaction L
        (y j - ((finTwoArrowEquiv A).symm p j).val))) * c
      = ∑' p : A × A, (fun a b : A => ENNReal.ofReal (interaction L (y 0 - a.val)) *
          ENNReal.ofReal (interaction L (y 1 - b.val)) * c) p.1 p.2 :=
        tsum_congr fun p => by simp [finTwoArrowEquiv, Fin.prod_univ_two]
    _ = ∑' a : A, ∑' b : A, ENNReal.ofReal (interaction L (y 0 - a.val)) *
          ENNReal.ofReal (interaction L (y 1 - b.val)) * c := by
        exact Summable.tsum_prod' CompleteLattice.summable (fun _ => CompleteLattice.summable)
    _ = mf L A (y 0) * mf L A (y 1) * c := by
        simp only [mf, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

theorem two_inner (L : ℕ) (A F : Set (Fin 6 → ℤ)) (h : (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' (_ : A) (_ : F) (x : Fin 2 → A) (y : Fin 2 → F),
      (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * h (y 0).val (y 1).val =
    (A.encard : ℝ≥0∞) * ((F.encard : ℝ≥0∞) *
      ∑' c : F, ∑' d : F, mf L A c * mf L A d * h c d) := by
  have step : ∑' (x : Fin 2 → A) (y : Fin 2 → F),
      (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * h (y 0).val (y 1).val =
      ∑' c : F, ∑' d : F, mf L A c * mf L A d * h c d := by
    calc ∑' (x : Fin 2 → A) (y : Fin 2 → F),
          (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * h (y 0).val (y 1).val
        = ∑' (y : Fin 2 → F) (x : Fin 2 → A),
          (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * h (y 0).val (y 1).val :=
          tsum_comm
      _ = ∑' y : Fin 2 → F, mf L A (y 0).val * mf L A (y 1).val * h (y 0).val (y 1).val :=
          tsum_congr fun y => sum_x L A (fun j => (y j).val) _
      _ = ∑' p : F × F, (fun c d : F => mf L A c * mf L A d * h c d) p.1 p.2 := by
          rw [← ((finTwoArrowEquiv F).symm.tsum_eq _)]
          exact tsum_congr fun p => by simp [finTwoArrowEquiv]
      _ = _ := Summable.tsum_prod' CompleteLattice.summable (fun _ => CompleteLattice.summable)
  simp only [step, ENNReal.tsum_set_const, ENNReal.tsum_mul_left]
  rw [mul_left_comm]

theorem one_inner (L : ℕ) (A F : Set (Fin 6 → ℤ)) (Y : ℝ≥0∞) (g : (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' b : A, ∑' c : F, ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
        ∑' y : F, Y * g c y = Y * ∑' c : F, mf L A c * ∑' y : F, g c y := by
  calc ∑' b : A, ∑' c : F, ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
        ∑' y : F, Y * g c y
      = ∑' c : F, ∑' b : A, ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
        ∑' y : F, Y * g c y := tsum_comm
    _ = ∑' c : F, mf L A c * (Y * ∑' y : F, g c y) := by
        refine tsum_congr fun c => ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        rfl
    _ = _ := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun c => ?_
        ring

theorem key (L : ℕ) (A F : Set (Fin 6 → ℤ)) (K : ℝ≥0∞) (h : (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hh : ∀ c ∈ F, ∀ d ∈ F, ∀ y ∈ F, h c d ≤ K * (h c y + h d y)) :
    (F.encard : ℝ≥0∞) * ∑' c : F, ∑' d : F, mf L A c * mf L A d * h c d ≤
      K * 2 * (mergeRate L A F * ∑' c : F, mf L A c * ∑' y : F, h c y) := by
  have hpt : ∀ c d : F, (F.encard : ℝ≥0∞) * h c d ≤
      K * (∑' y : F, h c y + ∑' y : F, h d y) := by
    intro c d
    rw [← ENNReal.tsum_set_const, ← tsum_add, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun y => hh c c.2 d d.2 y y.2
  calc (F.encard : ℝ≥0∞) * ∑' c : F, ∑' d : F, mf L A c * mf L A d * h c d
      = ∑' c : F, ∑' d : F, mf L A c * mf L A d * ((F.encard : ℝ≥0∞) * h c d) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun c => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun d => ?_
        ring
    _ ≤ ∑' c : F, ∑' d : F, mf L A c * mf L A d *
          (K * (∑' y : F, h c y + ∑' y : F, h d y)) :=
        tsum_le_tsum fun c => tsum_le_tsum fun d => mul_le_mul' le_rfl (hpt c d)
    _ = K * (∑' c : F, ∑' d : F, mf L A c * mf L A d * ∑' y : F, h c y +
          ∑' c : F, ∑' d : F, mf L A c * mf L A d * ∑' y : F, h d y) := by
        rw [← tsum_add, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun c => ?_
        rw [← tsum_add, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun d => ?_
        ring
    _ = K * (mergeRate L A F * ∑' c : F, mf L A c * ∑' y : F, h c y +
          mergeRate L A F * ∑' c : F, mf L A c * ∑' y : F, h c y) := by
        have t1 : ∀ S : F → ℝ≥0∞, ∑' c : F, ∑' d : F, mf L A c * mf L A d * S c =
            (∑' b : F, mf L A b) * ∑' c : F, mf L A c * S c := by
          intro S
          have : ∀ c : F, ∑' d : F, mf L A c * mf L A d * S c =
              (mf L A c * S c) * ∑' d : F, mf L A d := fun c => by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun d => by ring
          rw [tsum_congr this, ENNReal.tsum_mul_right, mul_comm]
        rw [mergeRate_eq]
        congr 2
        · exact t1 _
        · rw [tsum_comm]
          rw [← t1 (fun d => ∑' y : F, h d y)]
          exact tsum_congr fun d => tsum_congr fun c => by ring
    _ = _ := by ring

theorem pointwise (L : ℕ) (r K : ℝ≥0∞) (hr0 : r ≠ 0) (hrT : r ≠ ⊤) (ω : Bond → Bool)
    (A : Set (Fin 6 → ℤ))
    (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hg : ∀ F ∈ clusters ω, ∀ c ∈ F, ∀ d ∈ F, ∀ y ∈ F,
      g ω A F c d ≤ K * (g ω A F c y + g ω A F d y)) :
    (∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
      ∑' (_ : A) (_ : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
        (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
          g ω A F.val (y 0).val (y 1).val) ≤
    K * 2 * (r * ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
        ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
          ∑' y : F.val, (mergeRate L A F.val / r) * g ω A F.val c y) := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun F => ?_
  rw [two_inner L A F.val (g ω A F.val), one_inner]
  have hY : r * (mergeRate L A F.val / r) = mergeRate L A F.val := ENNReal.mul_div_cancel hr0 hrT
  calc (A.encard : ℝ≥0∞) * ((F.val.encard : ℝ≥0∞) *
        ∑' c : F.val, ∑' d : F.val, mf L A c * mf L A d * g ω A F.val c d)
      ≤ (A.encard : ℝ≥0∞) * (K * 2 * (mergeRate L A F.val *
          ∑' c : F.val, mf L A c * ∑' y : F.val, g ω A F.val c y)) :=
        mul_le_mul' le_rfl (key L A F.val K (g ω A F.val)
          (fun c hc d hd y hy => hg F.val F.2.1 c hc d hd y hy))
    _ = (A.encard : ℝ≥0∞) * (K * 2 * ((r * (mergeRate L A F.val / r)) *
          ∑' c : F.val, mf L A c * ∑' y : F.val, g ω A F.val c y)) := by rw [hY]
    _ = _ := by ring

theorem rb_mono (L : ℕ) (β : ℝ≥0) {F F' : (Bond → Bool) → Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ ω A, F ω A ≤ F' ω A) : rootBracket L β F ≤ rootBracket L β F' :=
  lintegral_mono fun _ => ENNReal.div_le_div_right (h _ _) _

theorem rb_const_mul (L : ℕ) (β : ℝ≥0) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    rootBracket L β (fun ω A => c * F ω A) = c * rootBracket L β F := by
  unfold rootBracket
  simp_rw [mul_div_assoc]
  exact lintegral_const_mul' c _ hc

theorem core (L : ℕ) (β : ℝ≥0) (G χ : ℝ) (hG : 0 < G) (hχ : 0 < χ) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hg : ∀ (ω : Bond → Bool) (A : Set (Fin 6 → ℤ)), ∀ F ∈ clusters ω, ∀ c ∈ F, ∀ d ∈ F,
      ∀ y ∈ F, g ω A F c d ≤ K * (g ω A F c y + g ω A F d y)) :
    rootBracket L β (fun ω A =>
        ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
          ∑' (_ : A) (_ : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
              g ω A F.val (y 0).val (y 1).val) / ENNReal.ofReal (G ^ 2 * χ ^ 3) ≤
    K * 2 * (rootBracket L β (fun ω A =>
        ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
          (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
            ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
              ∑' y : F.val, (mergeRate L A F.val / ENNReal.ofReal (G * χ)) * g ω A F.val c y) /
        ENNReal.ofReal (G * χ ^ 2)) := by
  have hr0 : ENNReal.ofReal (G * χ) ≠ 0 := (ENNReal.ofReal_pos.2 (mul_pos hG hχ)).ne'
  have hs0 : ENNReal.ofReal (G * χ ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos hG (pow_pos hχ 2))).ne'
  have hden : ENNReal.ofReal (G ^ 2 * χ ^ 3) =
      ENNReal.ofReal (G * χ ^ 2) * ENNReal.ofReal (G * χ) := by
    rw [← ENNReal.ofReal_mul (mul_pos hG (pow_pos hχ 2)).le]
    congr 1
    ring
  rw [hden]
  refine ENNReal.div_le_of_le_mul ?_
  have h1 := rb_mono L β (fun ω A => pointwise L (ENNReal.ofReal (G * χ)) K hr0 ENNReal.ofReal_ne_top
    ω A g (fun F hF c hc d hd y hy => hg ω A F hF c hc d hd y hy))
  simp only [← mul_assoc] at h1
  rw [rb_const_mul L β _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (by simp))
    ENNReal.ofReal_ne_top)] at h1
  refine h1.trans (le_of_eq ?_)
  have hc : ∀ R : ℝ≥0∞, R / ENNReal.ofReal (G * χ ^ 2) *
      (ENNReal.ofReal (G * χ ^ 2) * ENNReal.ofReal (G * χ)) = ENNReal.ofReal (G * χ) * R :=
    fun R => by
      rw [← mul_assoc, ENNReal.div_mul_cancel hs0 ENNReal.ofReal_ne_top]
      ring
  rw [mul_assoc (K * 2) (_ / _) (_ * _), hc]
  ring

end Z6.Auxiliary532

namespace Z6

set_option linter.unusedVariables false in
theorem two_contact_polynomial_reduction_to_one_of_inputs
    (h_one_contact_weighted_polynomial_threshold :
      ∀ (ε : ℝ) (hε : 0 < ε) (j₁ j₂ j₃ j₄ : ℕ) (s : ℕ) (hs : 4 / ε ≤ (s : ℝ))
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
        (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let lam := flowLambda L β
            let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
              rootBracket L β (fun ω A =>
                ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
                  (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
                    ENNReal.ofReal (interaction L ((c : Site) - b)) *
                      ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
            let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
            let g (ω : Bond → Bool) (A F : Set Site) (c y : Site) :=
              let q := (pivotalDist ω c y : ℝ) /
                (clockScale L β * Real.sqrt (normalizedVolume L β F))
              ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
                (1 + finLift (shapeSpread L β) A) ^ j₂ *
                (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)
            one (fun ω A F c y => Y A F * g ω A F c y) ≤
              ENNReal.ofReal (6 * lam ^ (1 - ε / 2) + C * lam ^ ((s : ℝ) * ε / 2 - 1)) ∧
            ENNReal.ofReal (6 * lam ^ (1 - ε / 2) + C * lam ^ ((s : ℝ) * ε / 2 - 1)) ≤
              ENNReal.ofReal ((6 + C) * lam ^ (1 - ε / 2)))
    (h_resolved_two_contact_mass_and_marginal :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let contacts := fun
                    (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                      (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) →
                      (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
                  rootBracket L β (fun ω A =>
                    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                      ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                        (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                          f ω A C v w (fun j => x j) (fun j => y j)) /
                    ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
            let pair := fun (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
            let mass := contacts (fun _ _ _ _ _ _ _ => 1)
            mass = lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ∧
              mass ≤ ENNReal.ofReal (6 * flowLambda L β) ∧
              ∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
                contacts (fun _ A C _ _ _ _ => f A C) = pair (fun A C =>
                  mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) * f A C))
    (j₁ j₂ j₃ j₄ : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
            (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A F v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
                ENNReal.ofReal (interaction L ((c : Site) - b)) *
                  ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let g (ω : Bond → Bool) (A F : Set Site) (c y : Site) :=
          let q := (pivotalDist ω c y : ℝ) /
            (clockScale L β * Real.sqrt (normalizedVolume L β F))
          ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
            (1 + finLift (shapeSpread L β) A) ^ j₂ *
            (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)
        (∀ (ω : Bond → Bool) (c₁ c₂ y : Site), c₂ ∈ cluster ω c₁ → y ∈ cluster ω c₁ →
          pivotalDist ω c₁ c₂ ≤ pivotalDist ω c₁ y + pivotalDist ω c₂ y) ∧
        two (fun ω A F _ _ _ y => g ω A F (y 0) (y 1)) ≤
          (2 : ℝ≥0∞) ^ (j₄ + 1) * one (fun ω A F c y => Y A F * g ω A F c y) := by
  refine ⟨1, fun L hL T _ β hβ _ _ => ?_⟩
  intro Site G χ lam two one Y g
  refine ⟨fun ω c₁ c₂ y h1 h2 => Auxiliary532.pivotalDist_triangle h1 h2, ?_⟩
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hβ
  have hG : 0 < G := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < χ := chiReal_pos hβ'
  have hcs : 0 ≤ clockScale L β := by
    unfold clockScale switchingFactor
    exact div_nonneg (mul_nonneg hG.le hχ.le) (div_nonneg (entryJ_pos hL).le
      (sub_nonneg.2 (Real.one_le_exp (mul_nonneg β.coe_nonneg (entryJ_pos hL).le))))
  have hK : (2 : ℝ≥0∞) ^ j₄ ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hmain := Auxiliary532.core L β G χ hG hχ ((2 : ℝ≥0∞) ^ j₄) hK
    (fun ω A F c y => g ω A F c y) (by
      intro ω A F hF c hc d hd y hy
      obtain ⟨x, rfl⟩ := hF
      have hxc : x ∈ cluster ω c := (mem_cluster_comm ω x c).1 hc
      have hdc : d ∈ cluster ω c := Auxiliary532.cl_trans hxc hd
      have hyc : y ∈ cluster ω c := Auxiliary532.cl_trans hxc hy
      have htri := Auxiliary532.pivotalDist_triangle hdc hyc
      exact Auxiliary532.ofReal_poly_le j₄ (mul_nonneg hcs (Real.sqrt_nonneg _))
        (by exact_mod_cast htri) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [pow_succ]
  exact hmain

end Z6
