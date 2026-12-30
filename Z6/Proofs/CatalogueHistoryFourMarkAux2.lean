module

public import Mathlib
public import Z6.Proofs.CatalogueHistoryFourMarkAux
public import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux
public import Z6.Proofs.GenuineParityIdentificationMass
import all Z6.Proofs.GenuineParityIdentificationMass
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Proofs.DecoratedCycleFourMarkCapAndTailAux

/-! # Four-mark reduction at one point of a coarse history -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2839

open Auxiliary1457 Auxiliary457 in
/-- The four-mark errors at one point from the three-mark errors of the reduced vector and
the cap-and-tail data. -/
theorem four_point {L k : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hk : 0 < k)
    {u c D W B : ℝ} (hB : 0 < B) (hl : 0 < flowLambda L β)
    (mk b : Fin (ContactGraph.cycle k).n → ℕ) (j : Fin (ContactGraph.cycle k).n)
    (hmk : ∑ i, mk i = 4) (hbs : ∑ i, b i = 3) (hbj : b j < 2)
    (hadd : ∀ i, mk i = b i + if i = j then 1 else 0)
    (h3 : Three L β (ContactGraph.cycle k) ⟨0, by change 0 < 2 * k; omega⟩ b u
      (D * flowLambda L β ^ (c + c)))
    (htail : ∀ m : ℕ, m ≤ 1 → Auxiliary366.contactBracket L β
      (tailTest L β (2 * k) (flowLambda L β ^ (-c)) m) ≤
        ENNReal.ofReal (B * flowLambda L β ^ (1 + c)))
    (hodd : exposureJo L β (ContactGraph.cycle k) ⟨0, by change 0 < 2 * k; omega⟩
      (insertMark b j)
      (withCutoff L β (ContactGraph.cycle k) (insertMark b j) u fun _ A _ _ =>
        if flowLambda L β ^ (-c) < normalizedVolume L β (A j) then 1 else 0) ≤
        W * flowLambda L β ^ c)
    (hid : ∀ (πe : Finpartition ((ContactGraph.cycle k).parityClass false))
      (πo : Finpartition ((ContactGraph.cycle k).parityClass true)),
      partitionIdentifies πe ∨ partitionIdentifies πo →
      exposureG L β (Auxiliary167.quotGraph (ContactGraph.cycle k) (Auxiliary167.qmap πe πo))
        (Auxiliary167.qmap πe πo ⟨0, by change 0 < 2 * k; omega⟩)
        (Auxiliary167.marks (ContactGraph.cycle k) (Auxiliary167.qmap πe πo) (insertMark b j))
        (withCutoff L β (Auxiliary167.quotGraph (ContactGraph.cycle k) (Auxiliary167.qmap πe πo))
          (Auxiliary167.marks (ContactGraph.cycle k) (Auxiliary167.qmap πe πo) (insertMark b j)) u
          fun _ A _ _ =>
          if flowLambda L β ^ (-c) < normalizedVolume L β (A (Auxiliary167.qmap πe πo j)) then 1 else 0) ≤
        W * flowLambda L β ^ (1 + c)) :
    Three L β (ContactGraph.cycle k) ⟨0, by change 0 < 2 * k; omega⟩ mk u
      ((D + max (max B W) 1 * max (max B W) 1 + max (max B W) 1 +
        (parts (ContactGraph.cycle k)).card * max (max B W) 1) * flowLambda L β ^ c) := by
  let C := max (max B W) 1
  let g := ContactGraph.cycle k
  let r : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
  let lam := flowLambda L β
  let Z := normalizedVolume L β
  have hC1 : 1 ≤ C := le_max_right _ _
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hWC : W ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 0 < C := one_pos.trans_le hC1
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hcpos : 0 ≤ lam ^ (-c) := Real.rpow_nonneg hl.le _
  have hu := Auxiliary164.exposureUnit_nonneg hβ g b
  have hz := zero_lt_one.trans_le (one_le_zetaReal hsub)
  let tail (d : ℕ) := Auxiliary366.contactBracket L β (tailTest L β (2 * k) (lam ^ (-c)) (d - 1))
  have ht (d : ℕ) (hd₁ : 1 ≤ d) (hd₂ : d ≤ 2) :
      tail d < ⊤ ∧ lam⁻¹ * (tail d).toReal ≤ C * lam ^ c := by
    have h := htail (d - 1) (by omega)
    refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    refine (mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hl.le)).trans ?_
    rw [mul_left_comm, Real.rpow_add hl, Real.rpow_one, ← mul_assoc lam⁻¹ lam,
      inv_mul_cancel₀ hl.ne', one_mul]
    exact mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg hl.le _)
  refine Auxiliary457.four (g := g) (r := r) (D := D) (c := c) (γ := u) (C := C)
    hβ hl hC mk hmk b j hbs hbj hadd h3 tail ht ?_
  intro _ _ F hF capped large
  let f (A : Fin g.n → Finset (Fin 6 → ℤ)) := cutoffWeight L β g u A *
    if lam ^ (-c) < Z (A j) then (1 : ℝ≥0∞) else 0
  have hf (A) : f A ≤ 1 := mul_le_one' (Auxiliary164.cutoffWeight_le_one L β g u A) (by split <;> simp)
  have hle (e A l v) : withCutoff L β g b u large e A l v ≤ ENNReal.ofReal (Z (A j)) * f A := by
    change cutoffWeight L β g u A * large e A l v ≤ _
    unfold large f
    split_ifs <;> simp only [mul_one, mul_zero, zero_le]
    rw [mul_comm (ENNReal.ofReal (Z (A j))) (cutoffWeight L β g u A)]
    exact mul_le_mul_right (mul_le_of_le_one_right' (hF e A l v)) _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact exposure_cap _ _ hcpos hu (common_finite hβ g rfl r b Function.Injective F hF)
      (cap_point F j _)
  · exact exposure_cap _ _ hcpos hu (Auxiliary164.jo_finite hβ g (.inl ⟨k, rfl⟩) r b F hF)
      (cap_point F j _)
  · have hbig := large_hist hL hβ₀ hβ hk c r b hbs j hbj F hF
      ((ht (b j + 1) (by omega) (by omega)).1)
    refine hbig.trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hC1
  · refine (normalized_insert_le (Auxiliary164.joLaw g) (Auxiliary164.joEta g) b j hz hu
      (withCutoff L β g b u large) f hle
      (Auxiliary164.jo_finite hβ g (.inl ⟨k, rfl⟩) r (insertMark b j) _ (fun _ A _ _ => hf A))).trans ?_
    exact hodd.trans (mul_le_mul_of_nonneg_right hWC (Real.rpow_nonneg hl.le _))
  intro πe πo hπ tested
  refine ⟨?_, ?_⟩
  · exact exposure_cap _ _ hcpos hu
      (common_finite hβ g rfl r b _ _ (Auxiliary164.withCutoff_le_one L β g b u F hF))
      (cutoff_cap_point F j u _)
  · let q := Auxiliary167.qmap πe πo
    let S (A : Fin g.n → Finset (Fin 6 → ℤ)) := ∀ i j, A i = A j ↔ Auxiliary167.Rel πe πo i j
    have Hbound := normalized_insert_le
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ S A)
      (fun ω _ _ => ω none) b j hz hu (withCutoff L β g b u large) f hle
      (common_finite hβ g rfl r (insertMark b j) S _ (fun _ A _ _ => hf A))
    change (exposureSum L β g r (fun ω A =>
      (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ S A)
      (fun ω _ _ => ω none) b (withCutoff L β g b u large)).toReal /
        exposureUnit L β g b ≤ C * lam ^ c
    refine Hbound.trans ?_
    have hs : ∀ i j, q i = q j ↔ Auxiliary167.Rel πe πo i j := Auxiliary167.qmap_eq_iff πe πo
    simp_rw [S, ← hs]
    let qg := Auxiliary167.quotGraph g q
    let f' (A : Fin qg.n → Finset (Fin 6 → ℤ)) := cutoffWeight L β qg u A *
      if lam ^ (-c) < Z (A (q j)) then (1 : ℝ≥0∞) else 0
    rw [quotient_shape_raw q (Auxiliary167.qmap_surj πe πo) r (insertMark b j) f f']
    · have hu' : exposureUnit L β g (insertMark b j) =
          exposureUnit L β qg (Auxiliary167.marks g q (insertMark b j)) * lam := by
        unfold exposureUnit
        have he : (∑ i : Fin qg.n, Auxiliary167.marks g q (insertMark b j) i) =
            ∑ i : Fin g.n, insertMark b j i :=
          Finset.sum_fiberwise Finset.univ _ _
        have hs' := congrArg (fun d : ℕ => (d : ℤ) - 2) he
        change cycleUnitU L β (2 * k) * zetaReal L β ^
            (((∑ i : Fin g.n, insertMark b j i : ℕ) : ℤ) - 2) =
          cycleUnitT L β (2 * k) * zetaReal L β ^
            (((∑ i : Fin qg.n, Auxiliary167.marks g q (insertMark b j) i : ℕ) : ℤ) - 2) * lam
        rw [hs']
        unfold cycleUnitU cycleUnitT
        dsimp only [lam]
        ring
      rw [hu', ← div_div]
      change exposureG L β qg (q r) (Auxiliary167.marks g q (insertMark b j)) _ / lam ≤ _
      refine (div_le_div_of_nonneg_right (hid πe πo hπ) hl.le).trans ?_
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hl,
        show 1 + c + -1 = c by ring]
      exact mul_le_mul_of_nonneg_right hWC (Real.rpow_nonneg hl.le _)
    · intro A
      unfold f f'
      rw [quotient_cutoff q (Auxiliary167.qmap_surj πe πo)]
      rfl

end Auxiliary2839

end Z6
