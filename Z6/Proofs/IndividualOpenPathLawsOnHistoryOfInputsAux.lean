module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Statements.IsISELaw
public import Z6.Proofs.OddFirstPathSharedBoundaryBoundOnHistoryOfInputsAux
public import Z6.Proofs.OddFirstPathSubpathBoundOnHistoryOfInputsAux
import all Z6.Proofs.IndividualOpenPathLaws

/-!
# Final assembly of the individual open-path laws on a history window

This file holds the last step of the proof: from

* the coefficient bounds `CoefQ`,
* the upper bound of each marked path `UpQ`,
* the deletion loss `LossQ`,

The cutoff exponent of the history statement is `Γ log j / log lam`, so `lam` to it is `j ^ Γ`.
-/

@[expose] public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2762
noncomputable section

/-- The cutoff exponent `Γ_n` of the statement. -/
abbrev gam (n : ℕ) : ℝ := 1 / (1000 * ((n : ℝ) + 1))

/-- The error exponent `c_n` of the statement. -/
abbrev expo (n : ℕ) : ℝ := min (gam n / 32) (2e-5 / 4)

/-- The coefficient bounds at a window point, with `j` in place of `lam`. -/
abbrev CoefQ (n : ℕ) (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  let g := ContactGraph.path n false
  let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
  let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
  let marks : Option (Fin g.n) → Fin g.n → ℕ :=
    fun jp => jp.elim baseMarks (fun i => markVector [root, Fin.last n, i])
  let mass := fun jp => exposureG L β g root (marks jp) (fun _ _ _ _ => 1)
  |mass none - 1| ≤ C * j ^ (1 / (2 * ((n : ℝ) + 1))) ∧
  |(∑ jp : Fin g.n, mass (some jp)) - ((n : ℝ) + 1)| ≤ C * j ^ (1 / (6 * ((n : ℝ) + 1)))

/-- The upper bound of each marked path at a window point. -/
abbrev UpQ (n : ℕ) (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  let g := ContactGraph.path n false
  let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
  let mass := fun jp : Fin g.n =>
    exposureG L β g root (markVector [root, Fin.last n, jp]) (fun _ _ _ _ => 1)
  ∀ jp : Fin g.n, mass jp ≤ 1 + C * j ^ expo n

/-- The deletion loss at a window point. -/
abbrev LossQ (n : ℕ) (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  ∀ oddStart : Bool,
  let g := ContactGraph.path n oddStart
  let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
  let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
  let marks : Option (Fin g.n) → Fin g.n → ℕ :=
    fun jp => jp.elim baseMarks (fun i => markVector [root, Fin.last n, i])
  let loss := fun jp => exposureIe L β g root (marks jp) (fun _ _ _ _ => 1) -
      exposureIall L β g root (marks jp) (fun _ _ _ _ => 1)
  ∀ jp : Option (Fin g.n), (∀ i, jp = some i → g.odd i = true) →
    0 ≤ loss jp ∧ loss jp ≤ C * j ^ expo n

abbrev SmallQ (r n : ℕ) [NeZero r] (γ : ℝ) (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
        rootBracket L β (fun ω K =>
          ∑' q : cycleTuples r ω K, cycleWeight L q.val *
            (∏ jp, ((q.val jp).encard : ℝ≥0∞) ^ a jp) * test q.val) /
          ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ jp, a jp : ℕ) : ℤ) - 2))
  let path := fun (n : ℕ) (a : Fin (n + 1) → ℕ)
          (test : (Fin (n + 1) → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
        ENNReal.ofReal (exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) a
          (fun _ A _ _ => test (fun jp => A jp)))
  let rawPath := fun (a : Fin (n + 1) → ℕ) =>
    exposureSum L β (ContactGraph.path n false) (0 : Fin (n + 1))
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
  let small {m : ℕ} (q : Fin m → Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
    if ∃ i, normalizedVolume L β (q i) < j ^ γ then 1 else 0
  let bound (d : ℕ) := ENNReal.ofReal (C * j ^ (γ / (if d = 2 then 16 else 32)))
  (∀ a : Fin r → ℕ, let d := ∑ jp, a jp
    (d = 2 ∨ d = 3) → (∃ jp k, jp ≠ k ∧ 0 < a jp ∧ 0 < a k) →
      cycle a small ≤ bound d) ∧
  (∀ a : Fin (n + 1) → ℕ, let d := ∑ jp, a jp
    (d = 2 ∨ d = 3) → 0 < a 0 → 0 < a (Fin.last n) →
    rawPath a < ⊤ ∧ path n a small ≤ bound d)

abbrev TgtQ (n : ℕ) (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  let lam := flowLambda L β
  ∀ oddStart : Bool,
  let g := ContactGraph.path n oddStart
  let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
  let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
  let marks : Option (Fin g.n) → Fin g.n → ℕ :=
    fun jp => jp.elim baseMarks (fun i => markVector [root, Fin.last n, i])
  let Γ : ℝ := 1 / (1000 * ((n : ℝ) + 1))
  let c := min (Γ / 32) (2e-5 / 4)
  let cut := Γ * Real.log j / Real.log lam
  let mass := fun jp => exposureG L β g root (marks jp) (fun _ _ _ _ => 1)
  let cutoffMass := fun jp =>
    exposureG L β g root (marks jp) (withCutoff L β g (marks jp) cut (fun _ _ _ _ => 1))
  let loss := fun jp => exposureIe L β g root (marks jp) (fun _ _ _ _ => 1) -
      exposureIall L β g root (marks jp) (fun _ _ _ _ => 1)
  (∀ jp : Fin g.n, |mass none - 1| + |mass (some jp) - 1| ≤ C * j ^ c ∧
    |cutoffMass none - 1| + |cutoffMass (some jp) - 1| ≤ C * j ^ c) ∧
  (∀ jp : Option (Fin g.n), (∀ i, jp = some i → g.odd i = true) →
    0 ≤ loss jp ∧ loss jp ≤ C * j ^ c)

theorem lam_pow_cut {l j Γ : ℝ} (hl : 0 < l) (hl1 : l < 1) (hj : 0 < j) :
    l ^ (Γ * Real.log j / Real.log l) = j ^ Γ := by
  have h0 : Real.log l ≠ 0 := (Real.log_neg hl hl1).ne
  rw [Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hj]
  congr 1
  field_simp

theorem expo_le_gam (n : ℕ) : expo n ≤ gam n / 32 := min_le_left _ _

theorem gam_pos (n : ℕ) : 0 < gam n := by unfold gam; positivity

theorem gam_le_one (n : ℕ) : gam n ≤ 1 := by
  unfold gam
  rw [div_le_one (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem expo_le_coef (n : ℕ) (k : ℝ) (hk : 0 < k) (hk' : k ≤ 1000) :
    expo n ≤ 1 / (k * ((n : ℝ) + 1)) := by
  refine (expo_le_gam n).trans ?_
  unfold gam
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- A power of `j < 1` with a larger exponent is smaller. -/
theorem pow_le_expo {j e : ℝ} (n : ℕ) (hj : 0 < j) (hj1 : j < 1) (he : expo n ≤ e) :
    j ^ e ≤ j ^ expo n :=
  Real.rpow_le_rpow_of_exponent_ge hj hj1.le he

theorem abs_split {P Q S A B : ℝ} (h : P = Q + S) (hP : |P - 1| ≤ A) (hS : 0 ≤ S)
    (hSB : S ≤ B) : |Q - 1| ≤ A + B := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hP
  rw [abs_le]
  constructor <;> linarith

/-- The pointwise assembly, at one window point with `lam`, `G` positive and `lam, j < 1`. -/
theorem point (n : ℕ) (hn : 2 ≤ n) {L : ℕ} {j : ℝ} {β : ℝ≥0} {C₁ C₂ C₃ C₄ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄)
    (hj : 0 < j) (hj1 : j < 1) (hl : 0 < flowLambda L β) (hl1 : flowLambda L β < 1)
    (hG : 0 < flowG L β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hcoef : CoefQ n C₁ L j β) (hup : UpQ n C₂ L j β) (hloss : LossQ n C₃ L j β)
    (hsmall : SmallQ 3 n (gam n) C₄ L j β) :
    TgtQ n (2 * C₁ + ((n : ℝ) + 1) * C₂ + C₃ + 2 * C₄) L j β := by
  classical
  intro oddStart
  let Γ : ℝ := gam n
  let c : ℝ := expo n
  let cut : ℝ := Γ * Real.log j / Real.log (flowLambda L β)
  have hlamcut : flowLambda L β ^ cut = j ^ Γ := lam_pow_cut hl hl1 hj
  let p := j ^ c
  have hp : 0 ≤ p := Real.rpow_nonneg hj.le _
  have hcoefPow : j ^ (1 / (2 * ((n : ℝ) + 1))) ≤ p :=
    pow_le_expo n hj hj1 (expo_le_coef n 2 (by norm_num) (by norm_num))
  have hcoefPow6 : j ^ (1 / (6 * ((n : ℝ) + 1))) ≤ p :=
    pow_le_expo n hj hj1 (expo_le_coef n 6 (by norm_num) (by norm_num))
  have hsmallPow16 : j ^ (Γ / 16) ≤ p :=
    pow_le_expo n hj hj1 ((expo_le_gam n).trans (by
      have := gam_pos n
      change gam n / 32 ≤ gam n / 16
      linarith))
  have hsmallPow32 : j ^ (Γ / 32) ≤ p := pow_le_expo n hj hj1 (expo_le_gam n)
  let root : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let g := ContactGraph.path n false
  obtain ⟨hcoef1, hcoef2⟩ := hcoef
  have hunit (a : Fin (n + 1) → ℕ) : 0 < exposureUnit L β g a := by
    have hχ := Auxiliary214.chiReal_pos' hβ
    have hζ := Auxiliary214.zetaReal_pos' hβ
    change 0 < cycleUnitT L β n * zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2)
    unfold cycleUnitT
    positivity
  -- The small-piece part of a two- or three-marked path, in the powers of `j`.
  have hsplitPart (a : Fin (n + 1) → ℕ) (hd : (∑ i, a i = 2) ∨ (∑ i, a i = 3))
      (hfirst : 0 < a 0) (hlast : 0 < a (Fin.last n)) :
      exposureG L β g root a (fun _ _ _ _ => 1) =
        exposureG L β g root a (withCutoff L β g a cut (fun _ _ _ _ => 1)) +
          exposureG L β g root a (fun _ A _ _ =>
            if ∃ i, normalizedVolume L β (A i) < j ^ Γ then 1 else 0) ∧
      0 ≤ exposureG L β g root a (fun _ A _ _ =>
            if ∃ i, normalizedVolume L β (A i) < j ^ Γ then 1 else 0) ∧
      exposureG L β g root a (fun _ A _ _ =>
            if ∃ i, normalizedVolume L β (A i) < j ^ Γ then 1 else 0) ≤
        C₄ * j ^ (Γ / (if (∑ i, a i) = 2 then 16 else 32)) := by
    obtain ⟨hfinite, hsmallENN⟩ := hsmall.2 a hd hfirst hlast
    have hsplit := aux23_genuine_path_cutoff_split L n β a cut hfinite
    simp only [hlamcut] at hsplit
    have hnn : 0 ≤ exposureG L β g root a (fun _ A _ _ =>
        if ∃ i, normalizedVolume L β (A i) < j ^ Γ then 1 else 0) :=
      div_nonneg ENNReal.toReal_nonneg (hunit a).le
    refine ⟨hsplit, hnn, ?_⟩
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmallENN
    rw [ENNReal.toReal_ofReal (mul_nonneg hC₄.le (Real.rpow_nonneg hj.le _))] at hreal
    exact le_trans (ENNReal.toReal_ofReal hnn).symm.le hreal
  have hdeg2 : ∑ i, markVector [root, Fin.last n] i = 2 := by simp [sum_markVector]
  have hdeg3 (jp : Fin (n + 1)) : ∑ i, markVector [root, Fin.last n, jp] i = 3 := by
    simp [sum_markVector]
  have hfirst2 : 0 < markVector [root, Fin.last n] 0 := by simp [root, markVector]
  have hlast2 : 0 < markVector [root, Fin.last n] (Fin.last n) := by simp [root, markVector]
  have hfirst3 (jp : Fin (n + 1)) : 0 < markVector [root, Fin.last n, jp] 0 := by
    simp [root, markVector]
  have hlast3 (jp : Fin (n + 1)) : 0 < markVector [root, Fin.last n, jp] (Fin.last n) := by
    simp [root, markVector]
  let plain := exposureG L β g root (markVector [root, Fin.last n]) (fun _ _ _ _ => 1)
  let mk := fun jp : Fin (n + 1) =>
    exposureG L β g root (markVector [root, Fin.last n, jp]) (fun _ _ _ _ => 1)
  have hplain : |plain - 1| ≤ C₁ * p := hcoef1.trans (mul_le_mul_of_nonneg_left hcoefPow hC₁.le)
  have hsum : |(∑ jp, mk jp) - ((n : ℝ) + 1)| ≤ C₁ * p :=
    hcoef2.trans (mul_le_mul_of_nonneg_left hcoefPow6 hC₁.le)
  have hupP (jp : Fin (n + 1)) : mk jp ≤ 1 + C₂ * p := hup jp
  have hmarked (jp : Fin (n + 1)) : |mk jp - 1| ≤ (C₁ + n * C₂) * p := by
    have hrest : ∑ k ∈ Finset.univ.erase jp, mk k ≤ n * (1 + C₂ * p) := by
      have h := Finset.sum_le_card_nsmul (Finset.univ.erase jp) mk (1 + C₂ * p)
        (fun k _ => hupP k)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      simpa using h
    have hsplit : mk jp + ∑ k ∈ Finset.univ.erase jp, mk k = ∑ k, mk k :=
      Finset.add_sum_erase _ _ (Finset.mem_univ jp)
    obtain ⟨hlo, -⟩ := abs_le.mp hsum
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h1 : C₂ * p ≤ n * (C₂ * p) := le_mul_of_one_le_left (mul_nonneg hC₂.le hp) hn1
    have h2 : 0 ≤ C₁ * p := mul_nonneg hC₁.le hp
    have hexp : (C₁ + n * C₂) * p = C₁ * p + n * (C₂ * p) := by ring
    have hexp' : (n : ℝ) * (1 + C₂ * p) = n + n * (C₂ * p) := by ring
    rw [abs_le, hexp]
    rw [hexp'] at hrest
    constructor
    · linarith only [hsplit, hlo, hrest]
    · linarith only [hupP jp, h1, h2]
  obtain ⟨hsp2, hsn2, hsb2⟩ := hsplitPart _ (Or.inl hdeg2) hfirst2 hlast2
  rw [hdeg2, ite_eq_left rfl] at hsb2
  have hcutPlain : |exposureG L β g root (markVector [root, Fin.last n])
      (withCutoff L β g (markVector [root, Fin.last n]) cut (fun _ _ _ _ => 1)) - 1| ≤
      (C₁ + C₄) * p := by
    have hs := hsb2.trans (mul_le_mul_of_nonneg_left hsmallPow16 hC₄.le)
    rw [add_mul]
    exact abs_split hsp2 hplain hsn2 hs
  have hcutMarked (jp : Fin (n + 1)) : |exposureG L β g root (markVector [root, Fin.last n, jp])
      (withCutoff L β g (markVector [root, Fin.last n, jp]) cut (fun _ _ _ _ => 1)) - 1| ≤
      (C₁ + n * C₂ + C₄) * p := by
    obtain ⟨hsp, hsn, hsb⟩ := hsplitPart _ (Or.inr (hdeg3 jp)) (hfirst3 jp) (hlast3 jp)
    rw [hdeg3, ite_eq_right (by norm_num)] at hsb
    have hs := hsb.trans (mul_le_mul_of_nonneg_left hsmallPow32 hC₄.le)
    rw [add_mul]
    exact abs_split hsp (hmarked jp) hsn hs
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨?_, ?_⟩
  · intro jp
    -- The genuine law and the cutoff use the contacts and ignore the colouring.
    change (|plain - 1| + |mk jp - 1| ≤ _ * p) ∧
      (|exposureG L β g root (markVector [root, Fin.last n])
        (withCutoff L β g (markVector [root, Fin.last n]) cut (fun _ _ _ _ => 1)) - 1| +
        |exposureG L β g root (markVector [root, Fin.last n, jp])
        (withCutoff L β g (markVector [root, Fin.last n, jp]) cut (fun _ _ _ _ => 1)) - 1| ≤
        _ * p)
    constructor
    · calc
        _ ≤ C₁ * p + (C₁ + n * C₂) * p := add_le_add hplain (hmarked jp)
        _ ≤ _ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by nlinarith) hp
    · calc
        _ ≤ (C₁ + C₄) * p + (C₁ + n * C₂ + C₄) * p := add_le_add hcutPlain (hcutMarked jp)
        _ ≤ _ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by nlinarith) hp
  · intro jp hjp
    obtain ⟨hnonneg, hbound⟩ := hloss oddStart jp hjp
    exact ⟨hnonneg, hbound.trans (mul_le_mul_of_nonneg_right (by nlinarith) hp)⟩

/-- The four ingredient families, indexed by `Bool × Bool`. -/
abbrev parts (n : ℕ) : Bool × Bool → ℝ → ℕ → ℝ → ℝ≥0 → Prop
  | (false, false) => CoefQ n
  | (false, true) => UpQ n
  | (true, false) => LossQ n
  | (true, true) => SmallQ 3 n (gam n)

/-- The final assembly on the window: the four ingredient families give the target family. -/
theorem assemble (n : ℕ) (hn : 2 ≤ n) {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ}
    {Cpiv : ℕ → ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hcoef : Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (CoefQ n))
    (hup : Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (UpQ n))
    (hloss : Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (LossQ n))
    (hsmall : Auxiliary2721.Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (SmallQ 3 n (gam n))) :
    Auxiliary2721.Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (TgtQ n) := by
  apply Auxiliary2721.fam'_to_fam
  intro M
  have hall : ∀ i, Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (parts n i) := by
    rintro ⟨_ | _, _ | _⟩
    exacts [hcoef, hup, hloss, Auxiliary2721.fam_to_fam' hsmall]
  obtain ⟨J, hJ, K₁, hK₁, j₀, hj₀, hj₀1, Cf, hCf, H⟩ := Auxiliary2721.fam_uniform (parts n) hall M
  have hC1 : 0 < 1 / (C₀ + 1) := by positivity
  refine ⟨J, hJ, K₁, hK₁, 2 * Cf (false, false) + ((n : ℝ) + 1) * Cf (false, true) +
    Cf (true, false) + 2 * Cf (true, true), by
      have := hCf (false, false); have := hCf (false, true)
      have := hCf (true, false); have := hCf (true, true)
      positivity,
    min j₀ (1 / (C₀ + 1)), ⟨lt_min hj₀ hC1, (min_le_left _ _).trans_lt hj₀1⟩, ?_⟩
  intro L a b j β hL hjj ctx
  obtain ⟨hj, hj1, hl, hl1, hG, hβ⟩ :=
    Auxiliary2747.good_of_ctx hc₀ hC₀ (hjj.trans_le (min_le_right _ _)) ctx
  have h := H L a b j β hL (hjj.trans_le (min_le_left _ _)) ctx
  exact point n hn (hCf _) (hCf _) (hCf _) (hCf _) hj hj1 hl hl1 hG hβ
    (h (false, false)) (h (false, true)) (h (true, false)) (h (true, true))

end
end Auxiliary2762
end Z6
