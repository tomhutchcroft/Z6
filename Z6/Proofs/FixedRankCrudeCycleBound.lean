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
public import Z6.Proofs.FixedRankCrudeCycleBoundAux
import Z6.Assembly.GhostHittingScoreDerivativeBound
import Z6.Assembly.GhostPivotalFactorialRecursion
import Z6.Assembly.MomentGenerator
import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.GhostPivotalFactorialBound
import Z6.Proofs.JoiningPairMomentsAndPowerTails
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.PairNormalizedContactMomentAux
import Z6.Proofs.PivotalTruncatedExponentialBound
import Z6.Proofs.PivotalVolumeMomentBound
import Z6.Proofs.SelectingContactPivotalVolumeTail
import all Z6.Proofs.SmallClosingClusterShellsAux

/-!
# Fixed rank crude cycle bound

cyc:crude-bound
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary372

noncomputable def scale (L : ℕ) (β : ℝ≥0) :=
  flowG L β * chiReal L β / (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))

noncomputable def rate (L : ℕ) (β : ℝ≥0) :=
  Y L (ENNReal.ofReal (flowG L β * chiReal L β))

noncomputable def vol (L : ℕ) (β : ℝ≥0) := Z (ENNReal.ofReal (zetaReal L β))

end Auxiliary372

section
set_option linter.unusedVariables false
variable
    (h_two_seeded_cycle_switching : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) (_ : NeZero r) (hr : 2 ≤ r) (i : Fin r) (hi : i ≠ 0)
    (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
      (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞)
    (hg : ∀ A H v w x y, Measurable (fun ω => g ω A H v w x y)),
    ∀ k a : Fin r, a ≤ k → k < i →
    let Site := Fin 6 → ℤ
    let last := Fin.rev (0 : Fin r)
    let cycle :=
      (∫⁻ ω, ∑' q : {q : Fin r → Set Site //
          (∀ j, q j ∈ clusters ω) ∧ Function.Injective q},
        let A := ⋃ j : {j : Fin r // j ≤ k}, q.val j.val
        let H := ⋃ j : {j : Fin r // k < j}, q.val j.val
        if 0 ∈ A then
          (∑' (v : q.val a) (w : q.val i)
              (u : (j : Fin r) → q.val j) (z : (j : Fin r) → q.val (finRotate r j)),
            let opened (e : Bond) :=
              if ∃ j, j ≠ k ∧ j ≠ last ∧ e.val = s((u j).val, (z j).val) then true else ω e
            let x (j : Fin 2) : Site := if j = 0 then u k else z last
            let y (j : Fin 2) : Site := if j = 0 then z k else u last
            (∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) *
              g opened A H v w x y) / (A.encard : ℝ≥0∞)
        else 0 ∂percolationMeasure L β) / ENNReal.ofReal (cycleUnitU L β r)
    let contacts := fun
        (f : (Bond → Bool) → Set Site → Set Site →
          Site → Site → (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A},
          ∑' (v : A) (w : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
              f ω A H v w (fun j => x j) (fun j => y j)) /
        ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
    let nχ := flowG L β * chiReal L β /
      (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
    let count (ω : Bond → Bool) (p q m : Site) :=
      ((pivotalBonds ω p q) ∩ pivotalBonds ω p m).ncard
    cycle = (ENNReal.ofReal (flowLambda L β))⁻¹ * contacts (fun ω A H v w x y =>
      ENNReal.ofReal (nχ ^ (r - 2))⁻¹ *
        ((count ω (x 1) (x 0) v).choose a.val : ℝ≥0∞) *
        ((count ω (x 0) (x 1) v).choose (k.val - a.val) : ℝ≥0∞) *
        ((count ω (y 0) (y 1) w).choose (i.val - k.val - 1) : ℝ≥0∞) *
        ((count ω (y 1) (y 0) w).choose (r - i.val - 1) : ℝ≥0∞) *
        g ω A H v w x y))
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
    (h_pivotal_pair_all_power_tail : ∀ (n : ℕ) (q P ν aY aG : ℝ) (hq : 0 < q) (hP : 0 < P) (hν : 0 < ν)
    (haY : 0 ≤ aY) (haG : 0 ≤ aG) (hInsert : aY = 0 ∨ aG = 0)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / a
          let marked (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
            rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
              (A'.card : ℝ≥0∞) * ∫⁻ ω,
                ∑' C : clustersOff A' ω, ∑' x : (C : Set Site),
                  ENNReal.ofReal (attachWeight L A' x) *
                    ∑' v : (C : Set Site), f (closeAt A' ω) A C x v
                ∂percolationMeasure L β) A) / ENNReal.ofReal (G * χ ^ 2)
          let ShapeMarks := ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞
          ∀ μ : Measure (ShapeMarks × (Fin n → ℝ≥0∞)),
            (∀ f : ShapeMarks → ℝ≥0∞, Measurable f →
              (∫⁻ p, f p.1 ∂μ) = E (fun A C => f (Z A, Z C, Y A C))) →
            (∀ k : Fin n, ∀ f : ℝ≥0∞ → ℝ≥0∞, Measurable f →
              (∫⁻ p, f (p.2 k) ∂μ) =
                marked (fun ω _ _ x v => f (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ)))) →
            (∫⁻ p, let Xi := 1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ k, p.2 k
                    if ENNReal.ofReal (lam ^ (-ν)) < Xi then
                      Xi ^ q * p.1.2.2 ^ aY * ENNReal.ofReal (G⁻¹ ^ aG)
                    else 0 ∂μ) ≤ ENNReal.ofReal (C * lam ^ P))
    (h_resolved_two_contact_mass_and_marginal : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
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
              mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) * f A C))

namespace Auxiliary372

include h_two_seeded_cycle_switching in
theorem switched
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hGpos : 0 < flowG L β) {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    {i : Fin r} (hi : i ≠ 0) (z : ℝ≥0∞) :
    raw L β i z / ENNReal.ofReal (cycleUnitU L β r) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ * M2 L β (cost i (scale L β) z) := by
  have h := h_two_seeded_cycle_switching L hL β hβ₀ hβ r inferInstance hr i hi
    (fun _ A B _ _ _ _ => test z A B) (fun _ _ _ _ _ _ => measurable_const)
    0 0 le_rfl (Fin.pos_iff_ne_zero.mpr hi)
  dsimp only at h
  simp only [Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  have hG : 0 < flowG L β := by exact hGpos
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hJ := entryJ_pos hL
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hβ₀) hJ))
  have hn : 0 < scale L β := by unfold scale; positivity
  unfold scale at hn
  simp only [ENNReal.ofReal_inv_of_pos (pow_pos hn (r-2))] at h
  exact h

include h_resolved_two_contact_mass_and_marginal in
theorem mass
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → pair L β (rate L β) ≤ ENNReal.ofReal (6 * flowLambda L β) := by
  obtain ⟨N,hN⟩ := h_resolved_two_contact_mass_and_marginal δ M c₀ K K' hc₀ hc₁
  refine ⟨N, ?_⟩
  intro L hL T H β hβ hs ht
  obtain ⟨_,h,he⟩ := hN L hL T H β hβ hs ht
  specialize he (fun _ _ => 1)
  rw [pair_eq]
  simp only [mul_one] at h he
  exact he.symm.trans_le h

def Moments (L : ℕ) (β : ℝ≥0) (q : ℕ) (C : ℝ) :=
  pair L β (fun A B => vol L β A ^ q + vol L β B ^ q) ≤ ENNReal.ofReal C ∧
  pair L β (fun A B => rate L β A B ^ q) ≤ ENNReal.ofReal C ∧
  E L β (fun ω _ _ x w => dist (scale L β) ω x w ^ q) ≤ ENNReal.ofReal (C / flowG L β)

include h_joining_pair_moments_and_power_tails in
theorem moments
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) (q : ℕ) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → Moments L β q C := by
  obtain ⟨C,hC,h⟩ := h_joining_pair_moments_and_power_tails q (by positivity)
    δ M c₀ K K' hδ hc₀ hc₁
  obtain ⟨_,_,N,hN⟩ := h 1 1 0 0 one_pos one_pos le_rfl le_rfl 0
  refine ⟨C,hC,N,?_⟩
  intro L hL T H β hβ hs ht
  obtain ⟨hZ,hY,hP,_⟩ := hN L hL T H β hβ hs ht
  simp only [ENNReal.rpow_natCast] at hZ hY hP
  unfold Moments
  rw [pair_eq, pair_eq]
  exact ⟨hZ,hY,hP⟩

theorem scale_pos {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hb : 0 < β)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) : 0 < scale L β := by
  have hJ := entryJ_pos hL
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hb) hJ))
  unfold scale
  positivity

/-- The two orders used in the proof are the second rate moment and a high
integer moment of the normalized volumes and the pivotal distance.
The latter order depends on rank and tolerance only. -/
theorem from_estimates
    (r : ℕ) [NeZero r] (ν : ℝ) (hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (sw : ∀ {L : ℕ}, 1 ≤ L → ∀ {β : ℝ≥0}, 0 < β →
      (β : ℝ≥0∞) < criticalIntensity L → 0 < flowG L β →
      ∀ {i : Fin r}, i ≠ 0 → ∀ z : ℝ≥0∞,
        raw L β i z / ENNReal.ofReal (cycleUnitU L β r) =
          (ENNReal.ofReal (flowLambda L β))⁻¹ * M2 L β (cost i (scale L β) z))
    (ma : ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → pair L β (rate L β) ≤ ENNReal.ofReal (6 * flowLambda L β))
    (mo : ∀ q : ℕ, 1 ≤ q → ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → Moments L β q C) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        ∀ (i : Fin r) (a : Fin r → ℕ), i ≠ 0 → (∑ j, a j) = 3 →
          (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
          cycleSum L β r (markVector [0, i]) < ⊤ ∧ cycleSum L β r a < ⊤ ∧
          normalizedCycleSum L β r (markVector [0, i]) + normalizedCycleSum L β r a ≤
            C * flowLambda L β ^ (-ν) := by
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hdv := div_pos hν hr
  obtain ⟨m,hm⟩ := exists_nat_ge (2 / (ν / r))
  have hm' : 2 ≤ ν / r * m := by rw [mul_comm]; exact (div_le_iff₀ hdv).mp hm
  obtain ⟨C,hC,N,hN⟩ := mo ((r+m)*2) (by have := NeZero.pos r; omega)
  obtain ⟨D,hD,P,hP⟩ := mo 2 (by decide)
  obtain ⟨c,hc,Q,hQ⟩ := stopped δ M c₀ K K' hc₀ hc₁
  obtain ⟨R,hR⟩ := ma
  let B := 6+C+4*D+2*C/c
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B+B, by positivity, max (max N P) (max Q R), ?_⟩
  intro L hL T H β hβ hs ht i a hi ha hmks
  obtain ⟨h1,hb,hd,hd',hg⟩ := hQ L (by omega) T H β hβ hs ht
  have hG := (mul_pos hc hd).trans_le hg
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  have hn := scale_pos h1 hb hG hχ
  have hmass := hR L (by omega) T H β hβ hs ht
  obtain ⟨hvol,_,hpiv⟩ := hN L (by omega) T H β hβ hs ht
  have hrate := (hP L (by omega) T H β hβ hs ht).2.1
  rw [add_mul]
  exact result hβ hu (by positivity) (fun _ hj =>
    raw_bound hβ hν hc hC hD hd hd' hg hn hm' hj _ (sw h1 hb hβ hG hj _)
      hvol hpiv hmass hrate) i a hi ha hmks
/-- The deleted-law pivotal moment bound, expressed using the normalized distance. -/
private theorem selecting_moment
    (q : ℕ) (hq : 1 ≤ q) (M V : ℝ) (hV : 0 < V) :
    ∃ D > (0 : ℝ), ∀ {L : ℕ}, 1 ≤ L → ∀ {β : ℝ≥0},
      (β : ℝ≥0∞) < criticalIntensity L → 1 / 2 ≤ (β : ℝ) → flowB L β ≤ M →
      volumeBiased L β (fun A => vol L β A ^ (q + 1)) ≤ ENNReal.ofReal V →
      E L β (fun ω _ _ x v => dist (scale L β) ω x v ^ q) ≤
        ENNReal.ofReal (D / flowG L β) := by
  have hexp := pivotal_truncated_exponential_bound_of_inputs
    (@ghost_pivotal_factorial_bound_of_inputs @ghost_pivotal_factorial_recursion
      @ghost_hitting_score_derivative_bound) @pivotal_path_order
  obtain ⟨C, hpiv⟩ := pivotal_volume_moment_bound_of_inputs hexp q hq
  let D := 1 + (2 * |M|) ^ q * |C| * (1 + V) ^ (1 / 2 : ℝ)
  refine ⟨D, by positivity, ?_⟩
  intro L hL β hβ hb hB hvol
  have hb0 : 0 < (β : ℝ) := by linarith
  have hG := Auxiliary226.flow_pos hL hβ
  have hχ := Auxiliary214.chiReal_pos' hβ
  have hζ := Auxiliary214.zetaReal_pos' hβ
  let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
  have ha : 0 < a := div_pos (entryJ_pos hL)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb0 (entryJ_pos hL))))
  have hn : 0 < scale L β := scale_pos hL (NNReal.coe_pos.mp hb0) hG hχ
  have hab : (β : ℝ) * a * scale L β = (β : ℝ) * flowG L β * chiReal L β := by
    unfold scale
    change (β : ℝ) * a * (flowG L β * chiReal L β / a) = _
    field_simp
  have hvol' : (1 + volumeBiased L β (fun A => vol L β A ^ (q + 1))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((1 + V) ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_add zero_le_one hV.le, ENNReal.ofReal_one]
    exact ENNReal.rpow_le_rpow (add_le_add le_rfl hvol) (by norm_num)
  have hs : ((β : ℝ) * flowG L β * chiReal L β)⁻¹ ^ q *
      (C * zetaReal L β ^ ((q : ℝ) / 2)) ≤ (2 * |M|) ^ q * |C| := by
    let b := ((β : ℝ) * flowG L β * chiReal L β)⁻¹ ^ q
    let z := zetaReal L β ^ ((q : ℝ) / 2)
    calc
      b * (C * z) = (b * z) * C := by ring
      _ ≤ (b * z) * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Auxiliary1005.real_bound (m := q) hζ hG hχ hb hB) (abs_nonneg C)
  have hrows (A : Finset Site) (x : Site) (_ : x ∉ A) :
      (∫⁻ ω, ∑' v : clusterOff A ω x,
        ENNReal.ofReal ((pivotalDist (closeAt A ω) x v : ℝ) / scale L β) ^ (q : ℝ)
          ∂percolationMeasure L β) ≤ susceptibility L β * ENNReal.ofReal D := by
    simp only [ENNReal.rpow_natCast]
    rw [Auxiliary1005.red3 L β A x a (scale L β) hn ha (by positivity) q, hab]
    let b := ((β : ℝ) * flowG L β * chiReal L β)⁻¹ ^ q
    have ht := hpiv L hL β (NNReal.coe_pos.mp hb0) A x hβ
    change _ ≤ ENNReal.ofReal (C * zetaReal L β ^ ((q : ℝ) / 2)) *
      susceptibility L β * (1 + volumeBiased L β (fun A => vol L β A ^ (q + 1))) ^ (1 / 2 : ℝ) at ht
    calc
      _ ≤ ENNReal.ofReal b *
          (ENNReal.ofReal (C * zetaReal L β ^ ((q : ℝ) / 2)) *
            susceptibility L β * ENNReal.ofReal ((1 + V) ^ (1 / 2 : ℝ))) :=
        mul_le_mul' le_rfl (ht.trans (mul_le_mul' le_rfl hvol'))
      _ ≤ susceptibility L β * ENNReal.ofReal D := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by unfold b; positivity)]
        refine (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hs) le_rfl) le_rfl).trans ?_
        rw [mul_assoc, mul_comm (susceptibility L β), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), mul_comm]
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by unfold D; linarith))
  have hmarked := Auxiliary1005.key L hL β hβ (scale L β) q D hrows
  simp only [E, rows, oneRow, dist, J, size]
  rw [Auxiliary1197.single_eq_marked hβ (scale L β) (fun d => d ^ q)]
  simp only [ENNReal.rpow_natCast] at hmarked
  refine (ENNReal.div_le_div_right hmarked _).trans_eq ?_
  rw [← ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne, ← chiReal_coe,
    ← ENNReal.ofReal_mul hχ.le, ← ENNReal.ofReal_mul hχ.le,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

private theorem full_history_moments
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → Moments L β q C := by
  obtain ⟨V,hV,N,hN⟩ := Auxiliary1297.vol (2 * q + 1) δ M c₀ K K' hc₀ hc₁
  obtain ⟨B,R,hR⟩ := Auxiliary1297.rate q hq δ M c₀ K K' hc₀ hc₁
  obtain ⟨D,hD,hD'⟩ := selecting_moment q hq M V hV
  let U : ℝ≥0∞ := (2 * (1 + 1) : ℝ≥0∞) ^ (1 / 2 : ℝ) * (ENNReal.ofReal V) ^ (1 / 2 : ℝ)
  let W : ℝ≥0∞ := ENNReal.ofReal (|B| * M ^ q) * (1 + 1) ^ (1 / 2 : ℝ) *
    (1 + ENNReal.ofReal V) ^ (1 / 2 : ℝ)
  have hU : U + U ≠ ⊤ := by unfold U; finiteness
  have hW : W ≠ ⊤ := by unfold W; finiteness
  have hWreal : 0 ≤ W.toReal := ENNReal.toReal_nonneg
  let C := (U + U).toReal + W.toReal + D
  refine ⟨C, by positivity, N + R + ⌈c₀⁻¹⌉₊ + 1, ?_⟩
  intro L hL T H β hβ hs ht
  have hL₁ : 1 ≤ L := by omega
  have hG := Auxiliary226.flow_pos hL₁ hβ
  have hχ := Auxiliary214.chiReal_pos' hβ
  have hζ := Auxiliary214.zetaReal_pos' hβ
  have hb := (Auxiliary269.lambda_le_of_stopped hL₁ H hβ hs ht).1
  have hd := (Auxiliary242.lambda_le_one hL₁ (by omega) H hβ hs ht).2
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by
    have := Auxiliary269.one_le_entryS0 hL₁
    linarith
  obtain ⟨_,_,_,heta,hBM⟩ := H.1.2.2.2 β β.coe_nonneg (by simpa) hhalf ht
  have heta₁ : eta1 L β ≤ 1 := by
    rw [Real.toNNReal_coe] at heta
    exact (le_add_right (le_add_right le_rfl)).trans (heta.trans (ENNReal.ofReal_le_one.mpr hd))
  have hv := hN L (by omega) T H β hβ hs ht
  have hvb (k : ℕ) (hk : k ≤ 2 * q + 1) :
      volumeBiased L β (fun A => vol L β A ^ k) ≤ ENNReal.ofReal V := by
    cases k with
    | zero => simpa using hv 0 (by omega)
    | succ k =>
      exact (Auxiliary1005.zbound hβ hζ rfl k).le.trans (hv (k + 1) (by omega))
  obtain ⟨_,hm,hl,hr,_⟩ := moment_generator hL₁ hβ
  have hnorm := (ENNReal.ofReal_pos.mpr (mul_pos hG (pow_pos hχ 2))).ne'
  have hM (f : Shape → ℝ≥0∞) (hf : volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal V) :
      volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A) * f A) ≤ U := by
    refine ((Auxiliary84.attachment_marginal_bounds hβ hG hL₁ hm).2 f).trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (add_le_add le_rfl heta₁)) (by norm_num))
      (ENNReal.rpow_le_rpow hf (by norm_num))
  let f := fun A => vol L β A ^ q
  have hf : volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal V := by
    simp only [f, ← pow_mul]
    exact hvb (q * 2) (by omega)
  have hleft : pair L β (fun A _ => f A) ≤ U := by
    rw [pair_eq, hl f, Auxiliary416.mul_div_cancel_left_ennreal _ hnorm ENNReal.ofReal_ne_top]
    exact hM f hf
  have hright : pair L β (fun _ A => f A) ≤ U := by
    rw [pair_eq, hr f (Auxiliary416.Z_shift_inv (zetaReal L β) q),
      Auxiliary416.mul_div_cancel_left_ennreal _ hnorm ENNReal.ofReal_ne_top]
    exact hM f hf
  refine ⟨?_, ?_, ?_⟩
  · rw [pair_add hβ]
    exact (add_le_add hleft hright).trans (by
      rw [← ENNReal.ofReal_toReal hU]
      exact ENNReal.ofReal_le_ofReal (by unfold C; linarith))
  · have hWle : W ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal hW]
      exact ENNReal.ofReal_le_ofReal (by unfold C; linarith [ENNReal.toReal_nonneg (a := U + U)])
    rw [pair_eq]
    refine ((hR L (by omega) T H β hβ hs ht).trans ?_).trans hWle
    have hB₀ : 0 ≤ flowB L β := by unfold flowB; positivity
    have hcoeff : B * flowB L β ^ q ≤ |B| * M ^ q :=
      (mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg hB₀ _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB₀ hBM _) (abs_nonneg _))
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff)
      (ENNReal.rpow_le_rpow (add_le_add le_rfl heta₁) (by norm_num)))
      (ENNReal.rpow_le_rpow (add_le_add le_rfl (hvb (2 * q) (by omega))) (by norm_num))
  · exact (hD' hL₁ hβ hb hBM (hvb (q + 1) (by omega))).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (by unfold C; linarith [ENNReal.toReal_nonneg (a := U + U)]) hG.le))

end Auxiliary372

set_option linter.unusedSectionVars false in
include h_two_seeded_cycle_switching
    h_joining_pair_moments_and_power_tails
    h_pivotal_pair_all_power_tail
    h_resolved_two_contact_mass_and_marginal in
/-- The two contact mass and the singleton-cut switching identity control the bounded region. High
marginal moments control the remaining contribution. -/
theorem fixed_rank_crude_cycle_bound_of_inputs
    (r : ℕ) [NeZero r] (hr : 2 ≤ r) (ν : ℝ) (hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        ∀ (i : Fin r) (a : Fin r → ℕ), i ≠ 0 → (∑ j, a j) = 3 →
          (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
          cycleSum L β r (markVector [0, i]) < ⊤ ∧ cycleSum L β r a < ⊤ ∧
          normalizedCycleSum L β r (markVector [0, i]) + normalizedCycleSum L β r a ≤
            C * flowLambda L β ^ (-ν) := by
  apply Auxiliary372.from_estimates r ν hν δ M c₀ K K' hc₀ hc₁
  · exact fun {_} hL {_} hβ₀ hβ hG {_} hi z =>
      Auxiliary372.switched h_two_seeded_cycle_switching hL hβ₀ hβ hG hr hi z
  · exact Auxiliary372.mass h_resolved_two_contact_mass_and_marginal δ M c₀ K K' hc₀ hc₁
  · by_cases hδ : δ ≤ 1e-8
    · exact fun q _ => Auxiliary372.moments h_joining_pair_moments_and_power_tails δ M c₀ K K' hc₀ hc₁ hδ q
    · exact Auxiliary372.full_history_moments δ M c₀ K K' hc₀ hc₁

end
end Z6
