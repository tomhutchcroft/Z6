module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.CycleShortPivotalCutCountOfInputsAux4
import Z6.Proofs.CycleShortPivotalCutCountOfInputsAux6
import Z6.Proofs.CycleShortPivotalCutCountOfInputs
import all Z6.Proofs.ResolvedTwoContactMassAndMarginal

/-!
# Short pieces of a pivotal cut on a history window

History version of the short-piece estimate of cyc:small-genuine#short-cut-count. The scale `lam`
is a free parameter comparable to j; the small-piece threshold `b` is free.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2709

/-- The two-contact mass is the normalized loss `P`. -/
theorem contacts_one_le {L : ℕ} {β : ℝ≥0} {lam : ℝ} (hG : 0 < flowG L β)
    (hχ : 0 < chiReal L β) (hP : lossP L β < ⊤)
    (hloss : (lossP L β).toReal / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ 6 * lam) :
    Auxiliary2117.contactsOf L β (ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3))
      (fun _ _ _ _ _ _ _ => 1) ≤ ENNReal.ofReal (6 * lam) := by
  have hmass : Auxiliary2117.contactsOf L β (ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3))
      (fun _ _ _ _ _ _ _ => 1) =
      lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) := by
    simp only [Auxiliary2117.contactsOf, sum_contact_labels]
    simp only [mul_one, lossP]
  have hd : 0 < flowG L β ^ 2 * chiReal L β ^ 3 := by positivity
  rw [hmass, ← ENNReal.ofReal_toReal hP.ne, ← ENNReal.ofReal_div_of_pos hd]
  exact ENNReal.ofReal_le_ofReal hloss

/-- Short pieces of a pivotal cut, at a free scale `lam` and a free threshold `b`. -/
theorem short_mass {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβh : 1 / 2 ≤ (β : ℝ))
    {r : ℕ} (hr : 3 ≤ r) {γ lam b Ct : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hCt : 0 < Ct) (hG : 0 < flowG L β)
    (hinv : (flowG L β * chiReal L β /
      (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)))⁻¹ ≤ lam ^ (γ / 8))
    (hP : lossP L β < ⊤)
    (hloss : (lossP L β).toReal / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ 6 * lam) (k : ℕ)
    (htail : ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞)),
      Auxiliary2117.Marginals L β (flowG L β) (chiReal L β) (zetaReal L β)
        (flowG L β * chiReal L β / (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))) μ →
      ∫⁻ p in {p | ENNReal.ofReal (lam ^
          (-(((k : ℝ) + 1) * γ / 32 / ((2 * (r - 3) + k + 1 : ℕ) : ℝ)))) <
          1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i},
        (1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i) ^ (((2 * (r - 3) + k + 1 : ℕ) : ℝ)) *
          p.2.2.1 ^ (1 : ℝ) * ENNReal.ofReal (flowG L β ^ (-(0 : ℝ))) ∂μ ≤
        ENNReal.ofReal (Ct * lam ^ (1 : ℝ))) :
    let contacts := fun
            (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
              (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A C v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
    let nχ := flowG L β * chiReal L β /
          (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
    let m := ⌊nχ * lam ^ (γ / 8)⌋₊
    let choices := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (k : ℕ) =>
      {b : Finset Bond | b.card = k ∧ (b : Set Bond) ⊆ pivotalBonds ω u v}
    let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
      cluster (fun e => if e ∈ b then false else ω e) x
    let length := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (S : Set (Fin 6 → ℤ)) =>
      {e ∈ pivotalBonds ω u v | ∀ x ∈ e.1, x ∈ S}.ncard
    let count := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) =>
      {c ∈ choices ω u v (r - 2) | ∃ x ∈ cluster ω u,
        normalizedVolume L β (piece ω c x) < b ∧
          length ω u v (piece ω c x) < 4 * m + 8}.ncard
    let mass := fun (k : ℕ) => contacts (fun ω A H _ _ _ y =>
      (count ω (y 0) (y 1) : ℝ≥0∞) *
        ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β H) ^ k)) /
      ENNReal.ofReal (lam * nχ ^ (r - 2))
    mass k ≤ ENNReal.ofReal (8 * ((r : ℝ) - 1) * (1 + 1) ^ (r - 2) * (6 + 2 * Ct) *
      lam ^ (γ / 8 - ((k : ℝ) + 1) * γ / 32)) := by
  intro contacts nχ m choices piece length count mass
  have hχ : 0 < chiReal L β := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hJ : 0 < entryJ L := entryJ_pos hL
  have hβpos : (0 : ℝ) < β := by linarith
  have ha : 0 < entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1) := by
    have h1 : 0 < (β : ℝ) * entryJ L := mul_pos hβpos hJ
    have h2 := Real.add_one_lt_exp h1.ne'
    exact div_pos hJ (by linarith)
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hnv0 : ∀ A : Set (Fin 6 → ℤ), 0 ≤ normalizedVolume L β A := fun A =>
    div_nonneg ENNReal.toReal_nonneg hζ.le
  have hnv : ∀ A : Set (Fin 6 → ℤ), A.Finite →
      ENNReal.ofReal (normalizedVolume L β A) =
        (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) := by
    intro A hA
    unfold normalizedVolume
    rw [ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_toReal]
    exact_mod_cast (Set.encard_ne_top_iff.mpr hA)
  have hcount : ∀ ω u v, v ∈ cluster ω u →
      (count ω u v : ℝ) ≤ 8 * ((r : ℝ) - 1) * ((m : ℝ) + 1) *
        (1 + (pivotalDist ω u v : ℝ)) ^ (r - 3) := by
    intro ω u v hv
    exact Auxiliary2117.count_bound r hr m hv (fun c x =>
      normalizedVolume L β (cluster (fun e => if e ∈ c then false else ω e) x) < b)
  have hs : (0 : ℝ) < ((2 * (r - 3) + k + 1 : ℕ) : ℝ) := by positivity
  exact Auxiliary2117.mass_core hβ (flowG L β) (chiReal L β) (zetaReal L β)
    (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) lam γ
    (((k : ℝ) + 1) * γ / 32 / ((2 * (r - 3) + k + 1 : ℕ) : ℝ)) 1 (8 * ((r : ℝ) - 1)) Ct r k hr
    hG hχ hζ ha hlam hlam1 hγ one_pos (by positivity) hCt (by positivity)
    (by field_simp) (by simpa using hinv) (normalizedVolume L β) hnv0 hnv count hcount
    (contacts_one_le hG hχ hP hloss) htail

end Auxiliary2709
end Z6

end
