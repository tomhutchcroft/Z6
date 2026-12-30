module

public import Mathlib
public import Z6.Proofs.CycleShortPivotalCutCountOfInputsAux2
public import Z6.Proofs.CycleShortPivotalCutCountOfInputsAux3

/-!
# Marginals of the joint law

The measure of `exists_joint_measure` has the pair marginal and the single-shape marginal.
-/

@[expose] public section

open MeasureTheory Filter Classical
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2117

theorem joint_pair_marginal {L : ℕ} {β : ℝ≥0} {nχ ζ gc : ℝ} {d : ℝ≥0∞}
    {μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞))}
    (hμ : ∀ F : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) → ℝ≥0∞, Measurable F →
      ∫⁻ p, F p ∂μ = rootBracket L β (fun ω A => shellSum L nχ ζ gc F ω A) / d)
    (F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞)
    (hF : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2)) :
    ∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ =
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
            F ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ)
              (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal ζ)
              (mergeRate L A C / ENNReal.ofReal gc)) / d := by
  have hm : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) =>
      F p.1 p.2.1 p.2.2.1) :=
    hF.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  rw [hμ _ hm]
  congr 2
  funext ω A
  unfold shellSum marks
  refine tsum_congr fun C => ?_
  simp only
  simp_rw [tsum_const_subtype]
  simp_rw [ENNReal.tsum_mul_right]
  unfold mergeRate
  ring

theorem joint_single_marginal {L : ℕ} {β : ℝ≥0} {nχ ζ gc : ℝ} {d : ℝ≥0∞}
    {μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞))}
    (hμ : ∀ F : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) → ℝ≥0∞, Measurable F →
      ∫⁻ p, F p ∂μ = rootBracket L β (fun ω A => shellSum L nχ ζ gc F ω A) / d)
    (i : Fin 1) (F : ℝ≥0∞ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ p, F (p.2.2.2 i) ∂μ =
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) *
            ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
              ENNReal.ofReal (interaction L (x.1 - u.1)) *
                ∑' v : (B : Set (Fin 6 → ℤ)),
                  F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) / d := by
  have hm : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) => F (p.2.2.2 i)) :=
    hF.comp ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp
      measurable_snd)))
  rw [hμ _ hm]
  rfl

/-- The two-contact bracket of the target, with an arbitrary normalisation. -/
noncomputable def contactsOf (L : ℕ) (β : ℝ≥0) (D : ℝ≥0∞)
    (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) →
      (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
        (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
          f ω A C v w (fun j => x j) (fun j => y j)) / D

theorem shell_term_eq (L : ℕ) (nχ ζ gc : ℝ) (hgc : 0 < gc) (A C : Set (Fin 6 → ℤ))
    (ω : Bond → Bool)
    (Φ : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) → ℝ≥0∞) :
    (A.encard : ℝ≥0∞) * (mergeRate L A C *
      ∑' y : C, rowSum L A y.1 * ∑' w : C, Φ (marks L nχ ζ gc ω A C y.1 w.1)) =
    ENNReal.ofReal gc * ((A.encard : ℝ≥0∞) * ∑' u : A, ∑' x : C,
      ENNReal.ofReal (interaction L (x.1 - u.1)) *
        ∑' v : C, (marks L nχ ζ gc ω A C x.1 v.1).2.2.1 *
          Φ (marks L nχ ζ gc ω A C x.1 v.1)) := by
  have hY : ENNReal.ofReal gc * (mergeRate L A C / ENNReal.ofReal gc) = mergeRate L A C :=
    ENNReal.mul_div_cancel (by simpa using hgc) ENNReal.ofReal_ne_top
  have h1 : ∀ x : C, ∑' v : C, (marks L nχ ζ gc ω A C x.1 v.1).2.2.1 *
      Φ (marks L nχ ζ gc ω A C x.1 v.1) =
      (mergeRate L A C / ENNReal.ofReal gc) * ∑' w : C, Φ (marks L nχ ζ gc ω A C x.1 w.1) := by
    intro x
    rw [← ENNReal.tsum_mul_left]
    rfl
  simp_rw [h1]
  have h2 : ∑' y : C, rowSum L A y.1 * ∑' w : C, Φ (marks L nχ ζ gc ω A C y.1 w.1) =
      ∑' u : A, ∑' x : C, ENNReal.ofReal (interaction L (x.1 - u.1)) *
        ∑' w : C, Φ (marks L nχ ζ gc ω A C x.1 w.1) := by
    unfold rowSum
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
  rw [h2]
  simp_rw [← mul_assoc, mul_comm _ (mergeRate L A C / ENNReal.ofReal gc)]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  have key : ∀ (a m c s : ℝ≥0∞), c * (m / c) = m → a * (m * s) = c * (a * (m / c * s)) := by
    intro a m c s h
    calc a * (m * s) = a * ((c * (m / c)) * s) := by rw [h]
      _ = _ := by ring
  exact key _ _ _ _ hY

/-- The pair marginal and the single-shape marginal of a joint law. -/
def Marginals (L : ℕ) (β : ℝ≥0) (G χ ζ nχ : ℝ)
    (μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞))) : Prop :=
  (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
    Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
    ∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ =
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C *
            F ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ)
              (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal ζ)
              (mergeRate L A C / ENNReal.ofReal (G * χ))) /
        ENNReal.ofReal (G * χ ^ 2)) ∧
  (∀ (i : Fin 1) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
    ∫⁻ p, F (p.2.2.2 i) ∂μ =
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) *
            ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
              ENNReal.ofReal (interaction L (x.1 - u.1)) *
                ∑' v : (B : Set (Fin 6 → ℤ)),
                  F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
        ENNReal.ofReal (G * χ ^ 2))

theorem contacts_tail {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G χ ζ nχ : ℝ) (hG : 0 < G) (hχ : 0 < χ)
    (Φ : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) → ℝ≥0∞) (hΦ : Measurable Φ)
    (cap : ℝ≥0∞) (hcap : cap ≠ ⊤)
    (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) →
      ℝ≥0∞)
    (hg : ∀ᵐ ω ∂percolationMeasure L β, ∀ C ∈ clusters ω, C ≠ cluster ω 0 →
      ∀ y0 ∈ C, ∀ y1 ∈ C, ∀ w ∈ C,
        g ω (cluster ω 0) C y0 y1 ≤ cap + Φ (marks L nχ ζ (G * χ) ω (cluster ω 0) C y0 w) +
          Φ (marks L nχ ζ (G * χ) ω (cluster ω 0) C y1 w)) :
    ∃ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞)),
      Marginals L β G χ ζ nχ μ ∧
      contactsOf L β (ENNReal.ofReal (G ^ 2 * χ ^ 3))
          (fun ω A C _ _ _ y => g ω A C (y 0) (y 1)) ≤
        cap * contactsOf L β (ENNReal.ofReal (G ^ 2 * χ ^ 3))
          (fun _ _ _ _ _ _ _ => 1) + 2 * ∫⁻ p, p.2.2.1 * Φ p ∂μ := by
  obtain ⟨μ, hμ⟩ := exists_joint_measure hβ nχ ζ (G * χ) (ENNReal.ofReal (G * χ ^ 2))
  have hμ1 := fun F hF => (hμ F hF).1
  refine ⟨μ, ⟨fun F hF => joint_pair_marginal hμ1 F hF,
    fun i F hF => joint_single_marginal hμ1 i F hF⟩, ?_⟩
  have hgc : 0 < G * χ := mul_pos hG hχ
  have hFm : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) => p.2.2.1 * Φ p) :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).mul hΦ
  obtain ⟨hint, T, hTm, hTae⟩ := hμ _ hFm
  have hD : ENNReal.ofReal (G ^ 2 * χ ^ 3) =
      ENNReal.ofReal (G * χ) * ENNReal.ofReal (G * χ ^ 2) := by
    rw [← ENNReal.ofReal_mul hgc.le]
    congr 1
    ring
  have hc0 : ENNReal.ofReal (G * χ) ≠ 0 := by simpa using hgc
  have hpt : ∀ᵐ ω ∂percolationMeasure L β,
      (∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
        ∑' (v : cluster ω 0) (w : C.val) (x : Fin 2 → cluster ω 0) (y : Fin 2 → C.val),
          (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
            g ω (cluster ω 0) C (y 0).val (y 1).val) ≤
      cap * (∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
        ∑' (v : cluster ω 0) (w : C.val) (x : Fin 2 → cluster ω 0) (y : Fin 2 → C.val),
          (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * (1 : ℝ≥0∞)) +
      2 * (ENNReal.ofReal (G * χ) *
        shellSum L nχ ζ (G * χ) (fun p => p.2.2.1 * Φ p) ω (cluster ω 0)) := by
    filter_upwards [hg] with ω hω
    calc _ ≤ ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
          (cap * (∑' (v : cluster ω 0) (w : C.val) (x : Fin 2 → cluster ω 0) (y : Fin 2 → C.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * (1 : ℝ≥0∞)) +
          2 * (ENNReal.ofReal (G * χ) * ((cluster ω 0).encard * ∑' u : cluster ω 0,
            ∑' x : (C : Set (Fin 6 → ℤ)), ENNReal.ofReal (interaction L (x.1 - u.1)) *
              ∑' v : (C : Set (Fin 6 → ℤ)),
                (marks L nχ ζ (G * χ) ω (cluster ω 0) C x.1 v.1).2.2.1 *
                  Φ (marks L nχ ζ (G * χ) ω (cluster ω 0) C x.1 v.1)))) := by
          refine tsum_le_tsum fun C => ?_
          refine (contact_bound L (cluster ω 0) C.1 (g ω (cluster ω 0) C.1)
            (fun y w => Φ (marks L nχ ζ (G * χ) ω (cluster ω 0) C.1 y w)) cap
            (fun y0 hy0 y1 hy1 w hw => hω C.1 C.2.1 C.2.2 y0 hy0 y1 hy1 w hw)).trans ?_
          rw [← shell_term_eq L nχ ζ (G * χ) hgc (cluster ω 0) C.1 ω Φ]
      _ = _ := by
          unfold shellSum
          rw [tsum_add]
          simp only [ENNReal.tsum_mul_left]
  have hTint : ∫⁻ ω, shellSum L nχ ζ (G * χ) (fun p => p.2.2.1 * Φ p) ω (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β = ∫⁻ ω, T ω ∂percolationMeasure L β :=
    lintegral_congr_ae hTae
  rw [hint]
  unfold contactsOf rootBracket
  set Ig : (Bond → Bool) → ℝ≥0∞ := fun ω =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
      ∑' (v : cluster ω 0) (w : C.val) (x : Fin 2 → cluster ω 0) (y : Fin 2 → C.val),
        (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
          g ω (cluster ω 0) C (y 0).val (y 1).val with hIg
  set I1 : (Bond → Bool) → ℝ≥0∞ := fun ω =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ cluster ω 0},
      ∑' (v : cluster ω 0) (w : C.val) (x : Fin 2 → cluster ω 0) (y : Fin 2 → C.val),
        (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * (1 : ℝ≥0∞) with hI1
  set S : (Bond → Bool) → ℝ≥0∞ := fun ω =>
    shellSum L nχ ζ (G * χ) (fun p => p.2.2.1 * Φ p) ω (cluster ω 0) with hS
  have hmain : (∫⁻ ω, Ig ω / ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β) ≤
      cap * (∫⁻ ω, I1 ω / ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β) +
      (2 * ENNReal.ofReal (G * χ)) * ∫⁻ ω, T ω ∂percolationMeasure L β := by
    calc (∫⁻ ω, Ig ω / ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β)
        ≤ ∫⁻ ω, (cap * (I1 ω / ((cluster ω 0).encard : ℝ≥0∞)) +
            (2 * ENNReal.ofReal (G * χ)) * T ω) ∂percolationMeasure L β := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt, hTae] with ω h1 h2
          calc Ig ω / ((cluster ω 0).encard : ℝ≥0∞)
              ≤ (cap * I1 ω + 2 * (ENNReal.ofReal (G * χ) * S ω)) /
                  ((cluster ω 0).encard : ℝ≥0∞) := ENNReal.div_le_div_right h1 _
            _ = cap * (I1 ω / ((cluster ω 0).encard : ℝ≥0∞)) +
                (2 * ENNReal.ofReal (G * χ)) * (S ω / ((cluster ω 0).encard : ℝ≥0∞)) := by
                rw [ENNReal.add_div, mul_div_assoc, ← mul_assoc, mul_div_assoc]
            _ = _ := by rw [← h2]
      _ = _ := by
          rw [lintegral_add_right _ (hTm.const_mul _), lintegral_const_mul' _ _ hcap,
            lintegral_const_mul _ hTm]
  rw [hD]
  refine (ENNReal.div_le_div_right hmain _).trans ?_
  have e2 : ∀ Y : ℝ≥0∞, (2 * ENNReal.ofReal (G * χ) * Y) /
      (ENNReal.ofReal (G * χ) * ENNReal.ofReal (G * χ ^ 2)) =
      2 * (Y / ENNReal.ofReal (G * χ ^ 2)) := by
    intro Y
    rw [mul_assoc, mul_div_assoc, ENNReal.mul_div_mul_left _ _ hc0 ENNReal.ofReal_ne_top]
  rw [ENNReal.add_div, mul_div_assoc, e2]
  exact add_le_add le_rfl (mul_le_mul_right (ENNReal.div_le_div_right (le_of_eq hTint.symm) _) _)

end Auxiliary2117
end Z6

end
