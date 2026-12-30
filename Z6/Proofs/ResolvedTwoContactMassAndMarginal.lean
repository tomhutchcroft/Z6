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
public import Z6.Defs.Entry
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Mass and cluster marginal of the two-contact measure

Each of the two ordered contacts contributes one merger rate. The moment generator gives
positivity of G through the mean attachment rate. The stopped scale window supplies finiteness of
P and the bound on its normalized value.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

private theorem sum_two_labels {α : Type} (g : Fin 2 → α → ℝ≥0∞) :
    (∑' u : Fin 2 → α, ∏ j, g j (u j)) = (∑' a, g 0 a) * (∑' b, g 1 b) := by
  rw [← (finTwoArrowEquiv α).symm.tsum_eq, tsum_prod']
  simp only [Fin.prod_univ_two]
  change (∑' a, ∑' b, g 0 a * g 1 b) = _
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private theorem sum_contact_labels (L : ℕ) (A C : Set (Fin 6 → ℤ)) (z : ℝ≥0∞) :
    (∑' (_v : A) (_w : C) (x : Fin 2 → A) (y : Fin 2 → C),
      (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * z) =
    (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C ^ 2 * z := by
  let J (a : A) (b : C) := ENNReal.ofReal (interaction L (b.val - a.val))
  have hy (x : Fin 2 → A) :
      (∑' y : Fin 2 → C, ∏ j, J (x j) (y j)) =
        ∏ j, ∑' b : C, J (x j) b := by
    rw [sum_two_labels (fun j b => J (x j) b), Fin.prod_univ_two]
  have hx : (∑' x : Fin 2 → A, ∏ j, ∑' b : C, J (x j) b) = mergeRate L A C ^ 2 := by
    rw [sum_two_labels (fun _ a => ∑' b : C, J a b), pow_two]
    rfl
  rw [ENNReal.tsum_set_const, ENNReal.tsum_set_const]
  change (A.encard : ℝ≥0∞) * ((C.encard : ℝ≥0∞) *
    (∑' (x : Fin 2 → A) (y : Fin 2 → C), (∏ j, J (x j) (y j)) * z)) = _
  simp only [ENNReal.tsum_mul_right, hy, hx, mul_assoc]

-- F need not be measurable. The finite multiplier suffices for this identity.
private theorem bracket_mul_const (L : ℕ) (β : ℝ≥0)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → ℝ≥0∞) (r : ℝ≥0∞) (hr : r ≠ ⊤) :
    rootBracket L β F * r = rootBracket L β (fun ω A => F ω A * r) := by
  unfold rootBracket
  rw [← lintegral_mul_const' r _ hr]
  apply lintegral_congr
  intro ω
  simp only [div_eq_mul_inv]
  exact mul_right_comm _ _ _

private theorem contact_marginal {L : ℕ} {β : ℝ≥0}
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C ^ 2 * f A C) /
      ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) =
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C *
          (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) * f A C)) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
  have hD : ENNReal.ofReal (flowG L β * chiReal L β) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  have hsplit : ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) =
      ENNReal.ofReal (flowG L β * chiReal L β) *
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
    rw [← ENNReal.ofReal_mul (mul_pos hG hχ).le]
    congr 1
    ring
  rw [hsplit, div_eq_mul_inv, ENNReal.mul_inv (.inl hD) (.inl ENNReal.ofReal_ne_top),
    ← mul_assoc, bracket_mul_const _ _ _ _ (ENNReal.inv_ne_top.mpr hD), div_eq_mul_inv]
  refine congrArg (· * _) (congrArg (rootBracket L β) ?_)
  funext ω A
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun C => ?_
  rw [div_eq_mul_inv, pow_two]
  ac_rfl

set_option linter.unusedVariables false in
/-- Both contact labels are ordered independently, including the diagonal. -/
theorem resolved_two_contact_mass_and_marginal_of_inputs
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let contacts := fun
                (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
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
              mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) * f A C) := by
  obtain ⟨_, _, _, _, _, _, _, _, L₀, hwin⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₁
  refine ⟨max L₀ 1, ?_⟩
  intro L hL T hhist β hβ ht hT contacts pair mass
  obtain ⟨hL₀, hL₁⟩ := max_le_iff.mp hL
  have hG := Auxiliary49.flowG_pos_of_mean_one hβ (h_moment_generator L hL₁ β hβ).2.1
  have hχ : 0 < chiReal L β := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hhalf : entryS0 L / 2 ≤ flowTime L β :=
    (half_le_self (show 0 ≤ entryS0 L from sq_nonneg _)).trans ht
  obtain ⟨_, _, _, _, _, ⟨hP, _, _, hp₂, _⟩, _⟩ :=
    (hwin L hL₀ T hhist).2.2 β hβ hhalf hT
  have hmass : mass = lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) := by
    simp only [mass, contacts, sum_contact_labels]
    simp only [mul_one, lossP]
  refine ⟨hmass, ?_, ?_⟩
  · have hd : 0 < flowG L β ^ 2 * chiReal L β ^ 3 := by positivity
    rw [hmass, ← ENNReal.ofReal_toReal hP.ne, ← ENNReal.ofReal_div_of_pos hd]
    exact ENNReal.ofReal_le_ofReal hp₂
  · intro f
    simp only [contacts, pair, sum_contact_labels]
    exact contact_marginal hG hχ f

end Z6

end
