module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Proofs.MixedContactMassIncrementAux
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.MomentGenerator
import Z6.Proofs.NormalizedAttachmentPairRowTailAux2
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux

/-!
# Pair-weighted attachment contact bound

The second contact moment controls small rows. On large rows, the row event bound controls the
capped rate, and a fourth moment bounds the exceptional rate using an additional cutoff.
Translation-invariant mass transport exchanges the two endpoints for the mixed product.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem pair_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F H : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    Auxiliary1014.pairE L β (fun A C => F A C + H A C) = Auxiliary1014.pairE L β F + Auxiliary1014.pairE L β H := by
  unfold Auxiliary1014.pairE
  rw [← ENNReal.add_div]
  congr 1
  simp only [mul_add]
  exact Auxiliary45.rootBracket_pair_add hβ
    (fun A C => (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * F A C)
    (fun A C => (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * H A C)

private theorem pair_swap {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hF : ∀ (z : Fin 6 → ℤ) A C, F ((· + z) '' A) ((· + z) '' C) = F A C) :
    Auxiliary1014.pairE L β F = Auxiliary1014.pairE L β (fun A C => F C A) := by
  let W (A C : Set (Fin 6 → ℤ)) :=
    (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * F A C
  have hW (z : Fin 6 → ℤ) (A C : Set (Fin 6 → ℤ)) :
      W ((· + z) '' A) ((· + z) '' C) = W A C := by
    simp only [W, (add_left_injective z).encard_image, Auxiliary45.mergeRate_shift, hF]
  have h := Auxiliary538.pair_mt hβ (fun _ => W) (fun z _ A C => hW z A C)
    (fun _ _ => measurable_const)
  unfold Auxiliary1014.pairE rootBracket
  refine congrArg (fun x : ℝ≥0∞ => x / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)) (h.trans ?_)
  refine lintegral_congr fun ω => congrArg (fun x : ℝ≥0∞ => x / _) (tsum_congr fun C => ?_)
  simp only [W, Auxiliary45.mergeRate_symm L C.1 (cluster ω 0)]
  rw [mul_comm (C.1.encard : ℝ≥0∞) _]

private theorem attachRate_translate (L : ℕ) (β : ℝ≥0) (m : ℕ)
    (A : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    attachRate L β m (A.image (· + z)) = attachRate L β m A := by
  have hm (x : Fin 6 → ℤ) : x + z ∈ A.image (· + z) ↔ x ∈ A := by simp
  let e := (Equiv.addRight z).subtypeEquiv (p := fun x => x ∉ A)
    (q := fun x => x ∉ A.image (· + z)) (fun x => (not_congr (hm x)).symm)
  have h : attachMoment L β (A.image (· + z)) m = attachMoment L β A m := by
    unfold attachMoment
    rw [← e.tsum_eq]
    refine tsum_congr fun x => ?_
    change ENNReal.ofReal (attachWeight L (A.image (· + z)) ((x : Fin 6 → ℤ) + z)) *
      offMoment L β (A.image (· + z)) m ((x : Fin 6 → ℤ) + z) = _
    rw [Auxiliary276.attachWeight_image, Auxiliary276.offMoment_image]
  simp only [attachRate, h, Finset.card_image_of_injective _ (add_left_injective z)]

-- The two exceptional terms split the large product further at x = t.
private theorem row_cut {x w a b t v cap : ℝ≥0∞} (hw : w ≤ cap) (hvt : v * t = 1) :
    (x * w) ^ 2 ≤ a ^ 2 * x ^ 2 + b ^ 2 * (if a < w then 1 else 0) +
      (cap * t) ^ 2 * (if b < x * w then 1 else 0) + (cap * v) ^ 2 * x ^ 4 := by
  by_cases ha : a < w
  · rw [ite_eq_left ha, mul_one]
    by_cases hb : b < x * w
    · rw [ite_eq_left hb, mul_one]
      by_cases ht : x ≤ t
      · have h : x * w ≤ cap * t := by
          rw [mul_comm x w]
          exact mul_le_mul' hw ht
        exact (pow_le_pow_left' h 2).trans (le_add_self.trans le_self_add)
      · have hv : 1 ≤ v * x :=
          hvt ▸ mul_le_mul_right (le_of_not_ge ht) v
        calc
          (x * w) ^ 2 ≤ (x * cap) ^ 2 := pow_le_pow_left' (mul_le_mul_right hw x) 2
          _ = (x * cap * 1) ^ 2 := by rw [mul_one]
          _ ≤ (x * cap * (v * x)) ^ 2 := pow_le_pow_left' (mul_le_mul_right hv _) 2
          _ = (cap * v) ^ 2 * x ^ 4 := by ring
          _ ≤ _ := le_add_self
    · exact (pow_le_pow_left' (le_of_not_gt hb) 2).trans
        (le_add_self.trans (le_self_add.trans le_self_add))
  · have h : x * w ≤ a * x := by
      rw [mul_comm a x]
      exact mul_le_mul_right (le_of_not_gt ha) _
    rw [← mul_pow]
    exact (pow_le_pow_left' h 2).trans (le_self_add.trans (le_self_add.trans le_self_add))

private theorem square_rpow {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B) (p : ℝ) :
    ENNReal.ofReal (B * d ^ p) ^ 2 = ENNReal.ofReal (B ^ 2 * d ^ (2 * p)) := by
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow, mul_comm (2 : ℝ), Real.rpow_mul hd.le,
    Real.rpow_two]

private theorem scale_bound {x : ℝ≥0∞} {d B C p q e : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : x ≤ ENNReal.ofReal (C * d ^ q)) (he : e ≤ p + q) :
    ENNReal.ofReal (B * d ^ p) * x ≤ ENNReal.ofReal ((B * C) * d ^ e) := by
  refine (mul_le_mul_right hx _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),
    show B * d ^ p * (C * d ^ q) = (B * C) * (d ^ p * d ^ q) by ring,
    ← Real.rpow_add hd]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hd hd₁ he) (mul_nonneg hB hC))

set_option linter.unusedVariables false in
theorem pair_weighted_attachment_contact_bound_of_inputs
    (h_triple_contact_pair_moments : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ j → ∃ Cj : ℝ, 0 < Cj ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
        pair (fun A B => Y A B ^ 2) ≤ ENNReal.ofReal (C * d ^ (1 + 1/250 : ℝ)) ∧
        pair (fun A B => Y A B ^ j) ≤ ENNReal.ofReal (Cj * d ^ (1 + 1/500 : ℝ)))
    (h_large_attachment_row_event_bounds : ∀
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let D (m : ℕ) := finLift (attachRate L β m)
          let Dstar := fun A => 1 + D 1 A + D 2 A
          let s : ℝ := (1 / 250 : ℝ) / 4
          let mean := volumeBiased L β (fun A => ENNReal.ofReal (Dstar A))
          let F := fun A => lam ^ (-s) < Dstar A
          let pv := volumeBiased L β (fun A => if F A then 1 else 0)
          let pp := E (fun A _ => if F A then 1 else 0)
          mean ≤ 4 ∧
          volumeBiased L β (fun A => ENNReal.ofReal ((Dstar A - mean.toReal) ^ 2)) ≤
            ENNReal.ofReal (2 * lam) ∧
          pv ≤ ENNReal.ofReal (C * lam ^ (1 + 2 * s)) ∧
          pp ≤ pv + (eta1 L β * pv) ^ (1 / 2 : ℝ) ∧
          pv + (eta1 L β * pv) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * lam ^ (1 + s)))
    (h_normalized_attachment_pair_row_tail : ∀ (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let D (m : ℕ) := finLift (attachRate L β m)
          let Dstar := fun A => 1 + D 1 A + D 2 A
          E (fun A C => if ENNReal.ofReal (lam ^ (-γ)) < Y A C * ENNReal.ofReal (Dstar A)
              then 1 else 0) ≤ ENNReal.ofReal (C * lam ^ P))
    (h_joining_pair_moments_and_power_tails : ∀ (q : ℝ) (hq : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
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
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let single (F : ℝ≥0∞ → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) *
                ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                  ENNReal.ofReal (interaction L (x.1 - u.1)) *
                    ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
              ENNReal.ofReal (G * χ ^ 2)
        pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
        pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
        single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
        (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
          (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
            Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
            (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
          (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
            (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
          let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
            1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
          (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
            Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)))
    (h_attachment_row_marginal_and_loss_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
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
          attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let D (m : ℕ) := finLift (attachRate L β m)
          let Dstar := fun A => 1 + D 1 A + D 2 A
          let κ : ℝ := (1 / 250 : ℝ) / 8
          E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
              E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
            ENNReal.ofReal (C * lam ^ (1 + κ)) := by
  obtain ⟨C₂, hC₂, h₂⟩ := h_triple_contact_pair_moments δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨_, _, L₂, h₂⟩ := h₂ 2 le_rfl
  obtain ⟨CF, hCF, LF, hF⟩ := h_large_attachment_row_event_bounds δ M c₀ K K' hc₀ hc₀₁ hδ
  let s : ℝ := (1 / 250 : ℝ) / 4
  let γ : ℝ := s / 4
  obtain ⟨CH, hCH, LH, hH⟩ :=
    h_normalized_attachment_pair_row_tail γ 8 (by norm_num [γ, s]) (by norm_num) δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨C₄, hC₄, h₄⟩ :=
    h_joining_pair_moments_and_power_tails 4 (by norm_num) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨_, _, L₄, h₄⟩ := h₄ 1 1 0 0 one_pos one_pos le_rfl le_rfl 0
  obtain ⟨_, _, hrow⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨Lrow, hrow⟩ := hrow δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨c, hc, Lg, hg⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₀₁
  let B : ℝ := 1 + 2 * c⁻¹
  let Csum : ℝ := C₂ + CF + B ^ 2 * CH + B ^ 2 * C₄
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hCsum : 0 < Csum := by dsimp [Csum]; positivity
  refine ⟨3 * Csum, by positivity,
    max (max (max 1 ⌈c₀⁻¹⌉₊) Lg) (max (max L₂ LF) (max LH (max L₄ Lrow))), ?_⟩
  intro L hL T H β hβ hs hT
  simp only [max_le_iff] at hL
  obtain ⟨⟨⟨hL₁, hLc⟩, hLg⟩, ⟨⟨hL₂, hLF⟩, ⟨hLH, ⟨hL₄, hLrow⟩⟩⟩⟩ := hL
  let lam := flowLambda L β
  let G := flowG L β
  let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * chiReal L β)
  let Dstar (A : Set (Fin 6 → ℤ)) := 1 + finLift (attachRate L β 1) A + finLift (attachRate L β 2) A
  let E := Auxiliary1014.pairE L β
  let e : ℝ := 1 + (1 / 250 : ℝ) / 8
  let W := fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)
  change E W + E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
    ENNReal.ofReal (3 * Csum * lam ^ e)
  have hlam_bounds : 0 < lam ∧ lam ≤ 1 := Auxiliary242.lambda_le_one hL₁ hLc H hβ hs hT
  obtain ⟨hlam, hlam₁⟩ := hlam_bounds
  obtain ⟨β₀, hβ₀, hstart⟩ := Auxiliary415.exists_start hL₁ (by unfold entryS0; positivity : 0 ≤ entryS0 L)
  have hg' := (hg L hLg T H β₀ hβ₀ hstart β hβ hs hT).2.2
  have hGlow : c * lam ≤ G := by
    refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans hg'
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (by norm_num : (0.287 : ℝ) ≤ 1))
  have hG : 0 < G := (mul_pos hc hlam).trans_le hGlow
  have hinv : G⁻¹ ≤ c⁻¹ * lam⁻¹ := by
    calc
      G⁻¹ ≤ (c * lam)⁻¹ := (inv_le_inv₀ hG (mul_pos hc hlam)).2 hGlow
      _ = c⁻¹ * lam⁻¹ := (Commute.all c lam).mul_inv
  have hcap (A : Set (Fin 6 → ℤ)) : Dstar A ≤ B * lam ^ (-1 : ℝ) := by
    have hrow' := (hrow L hLrow T H β hβ hs hT).2.2
    have hD (m : ℕ) (hm : m = 1 ∨ m = 2) : finLift (attachRate L β m) A ≤ G⁻¹ :=
      Auxiliary1014.finLift_attachRate_le L β m hG
        (fun a b ha hab hm' => (hrow' a b m ha hab hm').1) hm A
    rw [Real.rpow_neg hlam.le, Real.rpow_one]
    dsimp [Dstar, B]
    rw [add_mul, one_mul, mul_assoc]
    linarith [hD 1 (Or.inl rfl), hD 2 (Or.inr rfl), (one_le_inv₀ hlam).2 hlam₁]
  have hDnonneg (A : Set (Fin 6 → ℤ)) : 0 ≤ Dstar A := by
    have hn (m : ℕ) : 0 ≤ finLift (attachRate L β m) A := by
      unfold finLift
      split_ifs
      · exact Auxiliary818.attachRate_nonneg hβ m _
      · exact le_rfl
    dsimp [Dstar]
    positivity [hn 1, hn 2]
  let a := ENNReal.ofReal (lam ^ (-s))
  let b := ENNReal.ofReal (lam ^ (-γ))
  let t := ENNReal.ofReal (lam ^ (-2 : ℝ))
  let v := ENNReal.ofReal (lam ^ (2 : ℝ))
  let cap := ENNReal.ofReal (B * lam ^ (-1 : ℝ))
  let F (A _ : Set (Fin 6 → ℤ)) : ℝ≥0∞ := if lam ^ (-s) < Dstar A then 1 else 0
  let Q (A C : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
    if b < Y A C * ENNReal.ofReal (Dstar A) then 1 else 0
  have hvt : v * t = 1 := by
    dsimp only [v, t]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _), ← Real.rpow_add hlam]
    norm_num
  have hF_eq (A C : Set (Fin 6 → ℤ)) :
      F A C = if a < ENNReal.ofReal (Dstar A) then 1 else 0 := by
    simp only [F, a, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.rpow_nonneg hlam.le _)]
  have hW : E W ≤ E (fun A C => a ^ 2 * Y A C ^ 2) + E (fun A C => b ^ 2 * F A C) +
      E (fun A C => (cap * t) ^ 2 * Q A C) + E (fun A C => (cap * v) ^ 2 * Y A C ^ 4) := by
    dsimp only [E]
    simp only [← pair_add hβ]
    apply Auxiliary1014.pairE_mono
    intro A C
    dsimp only [W]
    rw [ENNReal.ofReal_pow (hDnonneg A), ← mul_pow, hF_eq A C]
    exact row_cut (ENNReal.ofReal_le_ofReal (hcap A)) hvt
  have h₂' : E (fun A C => Y A C ^ 2) ≤ ENNReal.ofReal (C₂ * lam ^ (1 + 1/250 : ℝ)) :=
    (h₂ L hL₂ T H β hβ hs hT).1
  have hF' : E F ≤ ENNReal.ofReal (CF * lam ^ (1 + s)) :=
    (hF L hLF T H β hβ hs hT).2.2.2.1.trans (hF L hLF T H β hβ hs hT).2.2.2.2
  have hH' : E Q ≤ ENNReal.ofReal (CH * lam ^ (8 : ℝ)) := hH L hLH T H β hβ hs hT
  have h₄' : E (fun A C => Y A C ^ 4) ≤ ENNReal.ofReal (C₄ * lam ^ (0 : ℝ)) := by
    have hmoment : E (fun A C => Y A C ^ (4 : ℝ)) ≤ ENNReal.ofReal C₄ :=
      (h₄ L hL₄ T H β hβ hs hT).2.1
    simpa only [ENNReal.rpow_ofNat, Real.rpow_zero, mul_one] using hmoment
  have ha_sq : a ^ 2 = ENNReal.ofReal (1 * lam ^ (2 * -s)) := by
    simpa only [one_pow, one_mul] using (square_rpow hlam (by norm_num : (0 : ℝ) ≤ 1) (-s))
  have hb_sq : b ^ 2 = ENNReal.ofReal (1 * lam ^ (2 * -γ)) := by
    simpa only [one_pow, one_mul] using (square_rpow hlam (by norm_num : (0 : ℝ) ≤ 1) (-γ))
  have hcapT : (cap * t) ^ 2 = ENNReal.ofReal (B ^ 2 * lam ^ (-6 : ℝ)) := by
    dsimp only [cap, t]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add hlam, square_rpow hlam hB]
    norm_num
  have hcapV : (cap * v) ^ 2 = ENNReal.ofReal (B ^ 2 * lam ^ (2 : ℝ)) := by
    dsimp only [cap, v]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add hlam, square_rpow hlam hB]
    norm_num [Real.rpow_two]
  -- The two exceptional contributions both have exponent two.
  have hW' : E W ≤ ENNReal.ofReal (Csum * lam ^ e) := by
    refine hW.trans ?_
    dsimp only [E]
    rw [ha_sq, hb_sq, hcapT, hcapV]
    simp only [Auxiliary1014.pairE_const_mul _ _ _ ENNReal.ofReal_ne_top]
    have hsmall := scale_bound hlam hlam₁ (by norm_num : (0 : ℝ) ≤ 1) hC₂.le h₂'
      (show e ≤ 2 * -s + (1 + 1/250) by norm_num [e, s])
    have hmid := scale_bound hlam hlam₁ (by norm_num : (0 : ℝ) ≤ 1) hCF.le hF'
      (show e ≤ 2 * -γ + (1 + s) by norm_num [e, γ, s])
    have htail := scale_bound hlam hlam₁ (sq_nonneg B) hCH.le hH'
      (show e ≤ -6 + 8 by norm_num [e])
    have hfour := scale_bound hlam hlam₁ (sq_nonneg B) hC₄.le h₄'
      (show e ≤ 2 + 0 by norm_num [e])
    refine (add_le_add (add_le_add (add_le_add hsmall hmid) htail) hfour).trans_eq ?_
    dsimp only [Csum]
    simp only [one_mul]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hswap : E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar C ^ 2)) = E W := by
    have hshift (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)) :
        Dstar ((· + z) '' A) = Dstar A := by
      dsimp only [Dstar]
      rw [Auxiliary149.finLift_translate _ (attachRate_translate L β 1),
        Auxiliary149.finLift_translate _ (attachRate_translate L β 2)]
    have hcov (z : Fin 6 → ℤ) (A C : Set (Fin 6 → ℤ)) :
        W ((· + z) '' A) ((· + z) '' C) = W A C := by
      simp only [W, Y, Auxiliary45.mergeRate_shift, hshift]
    have heq (A C : Set (Fin 6 → ℤ)) :
        W C A = Y A C ^ 2 * ENNReal.ofReal (Dstar C ^ 2) := by
      simp only [W, Y, Auxiliary45.mergeRate_symm L C A]
    simpa only [E, heq] using (pair_swap hβ W hcov).symm
  have hcross : E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤ E W + E W := by
    calc
      _ ≤ E (fun A C => W A C + Y A C ^ 2 * ENNReal.ofReal (Dstar C ^ 2)) := by
        apply Auxiliary1014.pairE_mono
        intro A C
        dsimp only [W]
        rw [← mul_add, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by
          nlinarith only [sq_nonneg (Dstar A - Dstar C), sq_nonneg (Dstar A), sq_nonneg (Dstar C)])) _
      _ = _ := by rw [show E _ = E W + E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar C ^ 2))
                      from pair_add hβ _ _, hswap]
  exact add_le_add hW' (hcross.trans (add_le_add hW' hW')) |>.trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring)

end Z6
