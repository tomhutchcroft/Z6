module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry

/-!
# Second attachment variance deletion inequality

The conditional form takes the second attachment variance evolution as a hypothesis and packages
its four finiteness statements into finiteness of the remainder.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem second_attachment_variance_deletion_inequality_of_inputs
    (h_second_attachment_variance_evolution : ∀ {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
    let Z := normalizedVolume L β
    let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    let cross₁ := fun A => n₂ A * n₁ A
    let quad := fun A => n₂ A * Tn₂ A
    let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
    ContDiffOn ℝ 1 eta {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} ∧
    eta2 L β < ⊤ ∧ near < ⊤ ∧ far < ⊤ ∧ far₁ < ⊤ ∧ sq < ⊤ ∧
    (∀ f ∈ ({cross₁, quad, cross₂} : Set (Set Site → ℝ)),
      Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal * f (cluster ω 0))
        (percolationMeasure L β)) ∧
    timeDeriv L eta β + (3 + 2 * gRate L β + 2 * vRate L β) * eta β ≤
      2 * (1 + vRate L β / 3) * volumeBiasedReal L β cross₁ +
        3 * volumeBiasedReal L β quad + 4 * volumeBiasedReal L β cross₂ +
        2 * near.toReal + 4 * far.toReal + 4 * far₁.toReal + 2 * sq.toReal)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let n₂ := finLift (centredD2 L β)
          let Z := normalizedVolume L β
          let near₂ := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) * Y A C)
          let far₂ := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
          let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
          let sq₂ := E (fun A C => ratio A C * loss 2 A C ^ 2)
          let rem₂ := 2 * near₂ + 4 * far₂ + 4 * far₁ + 2 * sq₂
          let n₁ := finLift (fun A => attachRate L β 1 A - 1)
          let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
          let cross₁ := fun A => n₂ A * n₁ A
          let quad := fun A => n₂ A * Tn₂ A
          let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
          let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
          ContDiffOn ℝ 1 eta {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} ∧
          eta2 L β < ⊤ ∧ rem₂ < ⊤ ∧
          (∀ f ∈ ({cross₁, quad, cross₂} : Set (Set Site → ℝ)),
            Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal * f (cluster ω 0))
              (percolationMeasure L β)) ∧
          timeDeriv L eta β + (3 + 2 * gRate L β + 2 * vRate L β) * eta β ≤
            2 * (1 + vRate L β / 3) * volumeBiasedReal L β cross₁ +
              3 * volumeBiasedReal L β quad + 4 * volumeBiasedReal L β cross₂ + rem₂.toReal := by
  refine ⟨1, fun L hL T _ β hβ _ _ => ?_⟩
  intro Site G χ E Y ratio ell loss n₂ Z near₂ far₂ far₁ sq₂ rem₂ n₁ Tn₂ cross₁ quad cross₂ eta
  obtain ⟨h1, h2, hn, hf, hf1, hs, h5, h6⟩ := h_second_attachment_variance_evolution hL hβ
  have a1 : (2 : ℝ≥0∞) * near₂ < ⊤ := ENNReal.mul_lt_top (by simp) hn
  have a2 : (4 : ℝ≥0∞) * far₂ < ⊤ := ENNReal.mul_lt_top (by simp) hf
  have a3 : (4 : ℝ≥0∞) * far₁ < ⊤ := ENNReal.mul_lt_top (by simp) hf1
  have a4 : (2 : ℝ≥0∞) * sq₂ < ⊤ := ENNReal.mul_lt_top (by simp) hs
  have b1 := ENNReal.add_lt_top.2 ⟨a1, a2⟩
  have b2 := ENNReal.add_lt_top.2 ⟨b1, a3⟩
  have hrem : rem₂ < ⊤ := ENNReal.add_lt_top.2 ⟨b2, a4⟩
  have hr : rem₂.toReal = 2 * near₂.toReal + 4 * far₂.toReal + 4 * far₁.toReal
      + 2 * sq₂.toReal := by
    show (2 * near₂ + 4 * far₂ + 4 * far₁ + 2 * sq₂).toReal = _
    rw [ENNReal.toReal_add b2.ne a4.ne, ENNReal.toReal_add b1.ne a3.ne,
      ENNReal.toReal_add a1.ne a2.ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp
  refine ⟨h1, h2, hrem, h5, ?_⟩
  rw [hr, ← add_assoc, ← add_assoc, ← add_assoc]
  exact h6

end Z6
