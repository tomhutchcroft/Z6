module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.CycleShortPivotalCutCountOfInputsAux
import Z6.Proofs.CycleShortPivotalCutCountOfInputsAux4
import Z6.Proofs.CycleShortPivotalCutCountOfInputsAux6
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.ResolvedTwoContactMassAndMarginal
import Z6.Foundations.Rerooting

/-!
# Short pieces in a pivotal cut (conditional form)

cyc:small-genuine
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2117

theorem count_bound (r : ℕ) (hr : 3 ≤ r) (m : ℕ) {ω : Bond → Bool} {u v : Fin 6 → ℤ}
    (hv : v ∈ cluster ω u) (W : Finset Bond → (Fin 6 → ℤ) → Prop) :
    ((Set.ncard {b ∈ {b : Finset Bond | b.card = r - 2 ∧ (b : Set Bond) ⊆ pivotalBonds ω u v} |
        ∃ x ∈ cluster ω u, W b x ∧
          {e ∈ pivotalBonds ω u v | ∀ y ∈ e.1,
            y ∈ cluster (fun e => if e ∈ b then false else ω e) x}.ncard < 4 * m + 8} : ℕ) : ℝ) ≤
      8 * ((r : ℝ) - 1) * ((m : ℝ) + 1) * (1 + (pivotalDist ω u v : ℝ)) ^ (r - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
  have e1 : k + 3 - 2 = k + 1 := by omega
  have e2 : k + 3 - 3 = k := by omega
  rw [e1, e2]
  have h := cut_count_le hv k (4 * m + 8) W
  have h' : ((Set.ncard {b ∈ {b : Finset Bond | b.card = k + 1 ∧
        (b : Set Bond) ⊆ pivotalBonds ω u v} |
      ∃ x ∈ cluster ω u, W b x ∧
        {e ∈ pivotalBonds ω u v | ∀ y ∈ e.1,
          y ∈ cluster (fun e => if e ∈ b then false else ω e) x}.ncard < 4 * m + 8} : ℕ) : ℝ) ≤
      ((pivotalDist ω u v ^ k * ((k + 2) * (4 * m + 8)) : ℕ) : ℝ) := by
    exact_mod_cast h
  refine h'.trans ?_
  push_cast
  have hN : (0 : ℝ) ≤ (pivotalDist ω u v : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  calc (pivotalDist ω u v : ℝ) ^ k * (((k : ℝ) + 2) * (4 * (m : ℝ) + 8))
      ≤ (1 + (pivotalDist ω u v : ℝ)) ^ k * (((k : ℝ) + 2) * (8 * ((m : ℝ) + 1))) := by
        gcongr
        · linarith
        · linarith
    _ = _ := by ring

end Auxiliary2117

open Auxiliary2117

set_option linter.unusedVariables false in
/-- After closing a cut set, the length of a piece counts the remaining contact-to-contact pivotals
whose endpoints both belong to the piece. A possible extra normalized mark is bounded by the sum
of the two collapsed volumes.
δ ≤ 10⁻⁸, the Sec. 5 standing hypothesis, as its inputs carry it. -/
theorem cycle_short_pivotal_cut_count_of_inputs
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
     (r : ℕ) (hr : 3 ≤ r) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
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
        let nχ := flowG L β * chiReal L β /
              (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        let lam := flowLambda L β
        let m := ⌊nχ * lam ^ (γ / 8)⌋₊
        let choices := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (k : ℕ) =>
          {b : Finset Bond | b.card = k ∧ (b : Set Bond) ⊆ pivotalBonds ω u v}
        let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
          cluster (fun e => if e ∈ b then false else ω e) x
        let length := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) (S : Set (Fin 6 → ℤ)) =>
          {e ∈ pivotalBonds ω u v | ∀ x ∈ e.1, x ∈ S}.ncard
        let count := fun (ω : Bond → Bool) (u v : Fin 6 → ℤ) =>
          {b ∈ choices ω u v (r - 2) | ∃ x ∈ cluster ω u,
            normalizedVolume L β (piece ω b x) < lam ^ γ ∧
              length ω u v (piece ω b x) < 4 * m + 8}.ncard
        let mass := fun (k : ℕ) => contacts (fun ω A H _ _ _ y =>
          (count ω (y 0) (y 1) : ℝ≥0∞) *
            ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β H) ^ k)) /
          ENNReal.ofReal (lam * nχ ^ (r - 2))
        (∀ ω u v, v ∈ cluster ω u →
          (count ω u v : ℝ) ≤ C * (m + 1) * (1 + (pivotalDist ω u v : ℝ)) ^ (r - 3)) ∧
        mass 0 ≤ ENNReal.ofReal (C * lam ^ (3 * γ / 32)) ∧
        mass 1 ≤ ENNReal.ofReal (C * lam ^ (γ / 16))  := by
  have hr2 : r - 2 = (r - 3) + 1 := by omega
  -- the tail input at the two orders of the volume mark
  have hk : ∀ k : ℕ, ∃ Ct : ℝ, 0 < Ct ∧ ∃ Lk : ℕ, ∀ L : ℕ, Lk ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞)),
          Auxiliary2117.Marginals L β (flowG L β) (chiReal L β) (zetaReal L β)
            (flowG L β * chiReal L β / (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))) μ →
          ∫⁻ p in {p | ENNReal.ofReal (flowLambda L β ^
              (-(((k : ℝ) + 1) * γ / 32 / ((2 * (r - 3) + k + 1 : ℕ) : ℝ)))) <
              1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i},
            (1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i) ^ (((2 * (r - 3) + k + 1 : ℕ) : ℝ)) *
              p.2.2.1 ^ (1 : ℝ) * ENNReal.ofReal (flowG L β ^ (-(0 : ℝ))) ∂μ ≤
            ENNReal.ofReal (Ct * flowLambda L β ^ (1 : ℝ)) := by
    intro k
    have hs : (0 : ℝ) < ((2 * (r - 3) + k + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨Cq, -, H⟩ := h_joining_pair_moments_and_power_tails
      (((2 * (r - 3) + k + 1 : ℕ) : ℝ)) hs.le δ M c₀ K K' hδ hc₀ hc₁
    obtain ⟨Ct, hCt, Lk, HT⟩ := H 1 (((k : ℝ) + 1) * γ / 32 / ((2 * (r - 3) + k + 1 : ℕ) : ℝ))
      1 0 one_pos (by positivity) zero_le_one le_rfl 1
    refine ⟨Ct, hCt, Lk, fun L hL T hist β hβ hs' hT μ hμ => ?_⟩
    have h4 := HT L hL T hist β hβ hs' hT
    obtain ⟨-, -, -, h4⟩ := h4
    exact h4 hs μ hμ.1 hμ.2
  choose Ctf hCtf Lkf Hkf using hk
  obtain ⟨cw, hcw, Ctw, hCtw, Cw, hCw, Ca, hCa, Lw, Hw⟩ :=
    stopped_scale_window 0 (γ / 8) le_rfl (by positivity) δ M c₀ K K' hc₀ hc₁
  obtain ⟨Lm, Hm⟩ := resolved_two_contact_mass_and_marginal δ M c₀ K K' hc₀ hc₁
  obtain ⟨L1, hL1⟩ := Auxiliary269.exists_entryJ_small hc₀ (zero_lt_one' ℝ)
  set C1 : ℝ := 8 * ((r : ℝ) - 1) with hC1
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hC1pos : 0 < C1 := by positivity
  set C2 : ℕ → ℝ := fun k => C1 * (1 + Ca) ^ (r - 2) * (6 + 2 * Ctf k) with hC2
  have hC2pos : ∀ k, 0 < C2 k := fun k => by have := hCtf k; positivity
  refine ⟨max C1 (max (C2 0) (C2 1)), lt_max_of_lt_left hC1pos,
    max (max (max Lw Lm) (max L1 1)) (max (Lkf 0) (Lkf 1)), ?_⟩
  intro L hL T hist β hβ hs hT
  have hLw : Lw ≤ L := by
    have := le_max_left (max (max Lw Lm) (max L1 1)) (max (Lkf 0) (Lkf 1))
    have := le_max_left (max Lw Lm) (max L1 1)
    have := le_max_left Lw Lm
    omega
  have hLm : Lm ≤ L := by
    have := le_max_left (max (max Lw Lm) (max L1 1)) (max (Lkf 0) (Lkf 1))
    have := le_max_left (max Lw Lm) (max L1 1)
    have := le_max_right Lw Lm
    omega
  have hLL1 : L1 ≤ L := by
    have := le_max_left (max (max Lw Lm) (max L1 1)) (max (Lkf 0) (Lkf 1))
    have := le_max_right (max Lw Lm) (max L1 1)
    have := le_max_left L1 1
    omega
  have hL1' : 1 ≤ L := by
    have := le_max_left (max (max Lw Lm) (max L1 1)) (max (Lkf 0) (Lkf 1))
    have := le_max_right (max Lw Lm) (max L1 1)
    have := le_max_right L1 1
    omega
  have hLk : ∀ k : ℕ, k ≤ 1 → Lkf k ≤ L := by
    intro k hk1
    have h5 := le_max_right (max (max Lw Lm) (max L1 1)) (max (Lkf 0) (Lkf 1))
    interval_cases k
    · have := le_max_left (Lkf 0) (Lkf 1)
      omega
    · have := le_max_right (Lkf 0) (Lkf 1)
      omega
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  obtain ⟨hb12, hlamle⟩ := Auxiliary269.lambda_le_of_stopped hL1' hist hβ hs hT
  obtain ⟨hχ, hlam, -, -⟩ := Auxiliary269.stopped_facts hL1' hβ hb12
  have hG : 0 < flowG L β := Auxiliary282.flowG_pos_stopped hL1' hist hβ hs hT
  have hlam1 : flowLambda L β ≤ 1 := hlamle.trans (hL1 L hLL1 hL1')
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hJ : 0 < entryJ L := entryJ_pos hL1'
  have hβpos : (0 : ℝ) < β := by linarith
  have ha : 0 < entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1) := by
    have h1 : 0 < (β : ℝ) * entryJ L := mul_pos hβpos hJ
    have h2 := Real.add_one_lt_exp h1.ne'
    exact div_pos hJ (by linarith)
  have hwin := (Hw L hLw T hist).2.2 β hβ (le_trans (by linarith [Auxiliary269.one_le_entryS0 hL1'])
    hs) hT
  obtain ⟨-, -, -, -, -, -, hnχ⟩ := hwin
  have hCa' : (flowG L β * chiReal L β / (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)))⁻¹ ≤
      Ca * flowLambda L β ^ (γ / 8) :=
    le_trans (le_add_of_nonneg_right (by positivity)) hnχ
  have hmass : contactsOf L β (ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3))
      (fun _ _ _ _ _ _ _ => 1) ≤ ENNReal.ofReal (6 * flowLambda L β) :=
    (Hm L hLm T hist β hβ hs hT).2.1
  have hnv0 : ∀ A : Set (Fin 6 → ℤ), 0 ≤ normalizedVolume L β A := fun A =>
    div_nonneg ENNReal.toReal_nonneg hζ.le
  have hnv : ∀ A : Set (Fin 6 → ℤ), A.Finite →
      ENNReal.ofReal (normalizedVolume L β A) =
        (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) := by
    intro A hA
    unfold normalizedVolume
    rw [ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_toReal]
    exact_mod_cast (Set.encard_ne_top_iff.mpr hA)
  intro contacts nχ lam m choices piece length count mass
  have hcount : ∀ ω u v, v ∈ cluster ω u →
      (count ω u v : ℝ) ≤ C1 * ((m : ℝ) + 1) * (1 + (pivotalDist ω u v : ℝ)) ^ (r - 3) := by
    intro ω u v hv
    exact count_bound r hr m hv (fun b x =>
      normalizedVolume L β (cluster (fun e => if e ∈ b then false else ω e) x) < lam ^ γ)
  have key : ∀ k : ℕ, k ≤ 1 →
      contactsOf L β (ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3))
        (fun ω A C _ _ _ y => (count ω (y 0) (y 1) : ℝ≥0∞) *
          ENNReal.ofReal ((normalizedVolume L β A + normalizedVolume L β C) ^ k)) /
        ENNReal.ofReal (lam * nχ ^ (r - 2)) ≤
      ENNReal.ofReal (max C1 (max (C2 0) (C2 1)) * lam ^ (γ / 8 - ((k : ℝ) + 1) * γ / 32)) := by
    intro k hk1
    have hCk : C2 k ≤ max C1 (max (C2 0) (C2 1)) := by
      interval_cases k
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    refine (mass_core hβ (flowG L β) (chiReal L β) (zetaReal L β)
      (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)) lam γ
      (((k : ℝ) + 1) * γ / 32 / ((2 * (r - 3) + k + 1 : ℕ) : ℝ)) Ca C1 (Ctf k) r k hr
      hG hχ hζ ha hlam hlam1 hγ hCa hC1pos (hCtf k) (by positivity)
      (by field_simp) hCa' (normalizedVolume L β) hnv0 hnv count hcount hmass
      (fun μ hμ => Hkf k L (hLk k hk1) T hist β hβ hs hT μ hμ)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ lam ^ (γ / 8 - ((k : ℝ) + 1) * γ / 32) := Real.rpow_nonneg hlam.le _
    exact mul_le_mul_of_nonneg_right hCk this
  refine ⟨?_, ?_, ?_⟩
  · intro ω u v hv
    refine (hcount ω u v hv).trans ?_
    have hN : (0 : ℝ) ≤ ((m : ℝ) + 1) * (1 + (pivotalDist ω u v : ℝ)) ^ (r - 3) := by positivity
    calc C1 * ((m : ℝ) + 1) * (1 + (pivotalDist ω u v : ℝ)) ^ (r - 3)
        = C1 * (((m : ℝ) + 1) * (1 + (pivotalDist ω u v : ℝ)) ^ (r - 3)) := by ring
      _ ≤ max C1 (max (C2 0) (C2 1)) * (((m : ℝ) + 1) * (1 + (pivotalDist ω u v : ℝ)) ^ (r - 3)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hN
      _ = _ := by ring
  · have h0 := key 0 (by norm_num)
    have e0 : γ / 8 - (((0 : ℕ) : ℝ) + 1) * γ / 32 = 3 * γ / 32 := by push_cast; ring
    rw [e0] at h0
    exact h0
  · have h1 := key 1 (le_refl 1)
    have e1 : γ / 8 - (((1 : ℕ) : ℝ) + 1) * γ / 32 = γ / 16 := by push_cast; ring
    rw [e1] at h1
    exact h1

end Z6

end
