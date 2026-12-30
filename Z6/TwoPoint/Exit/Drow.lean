module

public import Z6.TwoPoint.Exit.Shapes
public import Z6.TwoPoint.Library
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# The row `D_-` and its positive error
`Drow` is a Bochner integral. It is evaluated here, so no junk value enters the criterion.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Exit
open Auxiliary93

theorem expMean_nonneg (i : Fin 6) (b : ℝ) (B : Shape) : 0 ≤ expMean i b B :=
  div_nonneg (tsum_nonneg fun u => (expWeight_pos i b u).le) ENNReal.toReal_nonneg

theorem ofReal_expMean (i : Fin 6) (b : ℝ) (A : Finset Pt) :
    ENNReal.ofReal (expMean i b (A : Set Pt)) = xS i b A := by
  rw [← xS_toReal, ENNReal.ofReal_toReal (xS_ne_top i b A)]

variable {L : ℕ} {β : ℝ≥0}

/-- One contact term of the row, zero on infinite sets. -/
def contactTerm (L : ℕ) (i : Fin 6) (b : ℝ) (C : Finset Pt) (B : Shape) : ℝ≥0∞ :=
  if B.Finite then (B.encard : ℝ≥0∞) * mergeRate L C B * ENNReal.ofReal (expMean i b B) else 0

theorem contactTerm_ne_top (hL : 1 ≤ L) (i : Fin 6) (b : ℝ) (C : Finset Pt) (B : Shape) :
    contactTerm L i b C B ≠ ⊤ := by
  unfold contactTerm
  split_ifs with h
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ENNReal.ofReal_ne_top
    · simpa using h
    · exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL C B)
  · exact ENNReal.zero_ne_top

theorem contactTerm_toReal (i : Fin 6) (b : ℝ) (C : Finset Pt) (B : Shape) :
    ((B.encard : ℝ≥0∞).toReal : ℂ) * ((mergeRate L C B).toReal : ℂ) * (expMean i b B : ℂ) =
      ((contactTerm L i b C B).toReal : ℂ) := by
  unfold contactTerm
  split_ifs with h
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (expMean_nonneg i b B)]
    push_cast
    ring
  · rw [Set.Infinite.encard_eq h]
    simp

theorem contact_lintegral (i : Fin 6) (b : ℝ) (C : Finset Pt) :
    AEMeasurable (fun ω => ∑' B : clustersOff C ω, contactTerm L i b C B.1)
      (percolationMeasure L β) ∧
    ∫⁻ ω, ∑' B : clustersOff C ω, contactTerm L i b C B.1 ∂percolationMeasure L β =
      row L β i b C := by
  have h (ω : Config) : (∑' B : clustersOff C ω, contactTerm L i b C B.1) =
      ∑' B : Finset Pt, if (B : Set Pt) ∈ clustersOff C ω then
        contactTerm L i b C (B : Set Pt) else 0 := by
    rw [Auxiliary45.tsum_clustersOff_eq_finset C ω (contactTerm L i b C)
      fun B hB => ite_eq_right hB]
    exact tsum_congr fun B => by rw [Set.indicator_apply]
  simp_rw [h]
  constructor
  · refine (Measurable.tsum fun B => ?_).aemeasurable
    exact Measurable.ite (Auxiliary45.measurableSet_mem_clustersOff C B) measurable_const
      measurable_const
  · rw [shape_lintegral L β C fun B => contactTerm L i b C (B : Set Pt), row]
    refine tsum_congr fun B => ?_
    rw [contactTerm, ite_eq_left B.finite_toSet, ofReal_expMean, edge]
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    ring

theorem jE_ne_top (L : ℕ) (i : Fin 6) (b : ℝ) : jE L i b ≠ ⊤ := by
  rw [jE_eq]
  exact ENNReal.ofReal_ne_top

theorem row_ne_top (i : Fin 6) (b : ℝ) (hT : tE L β i b ≠ ⊤) (C : Finset Pt) :
    row L β i b C ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (sS_ne_top i b C)
    (jE_ne_top L i b)) hT) (row_le L β i b C)

/-- The value of the row at a finite set. -/
theorem Drow_eq (hL : 1 ≤ L) (i : Fin 6) (b : ℝ) (hT : tE L β i b ≠ ⊤) (C : Finset Pt) :
    Drow L β i b (C : Set Pt) =
      (flowG L β * chiReal L β * C.card)⁻¹ * (row L β i b C).toReal := by
  obtain ⟨hm, hI⟩ := contact_lintegral (L := L) (β := β) i b C
  have hfin := row_ne_top i b hT C
  rw [Drow, contactOperator, finLift_coe]
  simp_rw [contactTerm_toReal, ← Complex.ofReal_tsum,
    ← ENNReal.tsum_toReal_eq fun B : clustersOff C _ => contactTerm_ne_top hL i b C B.1]
  rw [integral_complex_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
    integral_toReal hm (ae_lt_top' hm (hI ▸ hfin)), hI]

/-- The positive row error. -/
def errE (L : ℕ) (β : ℝ≥0) (i : Fin 6) (b g : ℝ) (C : Finset Pt) : ℝ≥0∞ :=
  ENNReal.ofReal (max (Drow L β i (-b) (C : Set Pt) - g * expMean i (-b) (C : Set Pt)) 0)

theorem scale_pos (hL : 1 ≤ L) (hs : Subcritical L β) : 0 < flowG L β * chiReal L β :=
  mul_pos (flowG_pos hL hs) (chiReal_pos (by rw [ENNReal.ofReal_coe_nnreal]; exact hs))

theorem row_err (hL : 1 ≤ L) (hs : Subcritical L β) (i : Fin 6) (b : ℝ) {g : ℝ} (hg : 0 ≤ g)
    (hT : tE L β i (-b) ≠ ⊤) (C : Finset Pt) :
    row L β i (-b) C ≤ ENNReal.ofReal (flowG L β * chiReal L β) *
      (C.card * (ENNReal.ofReal g * xS i (-b) C + errE L β i b g C)) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · refine (row_le L β i (-b) ∅).trans ?_
    simp [sS]
  have hc : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hG := scale_pos hL hs
  have hX := expMean_nonneg i (-b) (C : Set Pt)
  have hD := Drow_eq hL i (-b) hT C
  rw [← ENNReal.ofReal_toReal (row_ne_top i (-b) hT C), ← ofReal_expMean, errE,
    ← ENNReal.ofReal_mul hg, ← ENNReal.ofReal_add (mul_nonneg hg hX) (le_max_right _ _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul hG.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (row L β i (-b) C).toReal = flowG L β * chiReal L β *
      (C.card * Drow L β i (-b) (C : Set Pt)) := by
    rw [hD]
    generalize flowG L β * chiReal L β = k at hG ⊢
    have h2 := hG.ne'
    have h3 := hc.ne'
    field_simp
  rw [h1]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc.le) hG.le
  linarith [le_max_left (Drow L β i (-b) (C : Set Pt) - g * expMean i (-b) (C : Set Pt)) 0]

theorem errE_le (hL : 1 ≤ L) (hs : Subcritical L β) (i : Fin 6) (b : ℝ) {g : ℝ} (hg : 0 ≤ g)
    (hT : tE L β i (-b) ≠ ⊤) (C : Finset Pt) :
    errE L β i b g C ≤ ENNReal.ofReal (flowG L β * chiReal L β)⁻¹ *
      (jE L i (-b) * tE L β i (-b)) * xS i (-b) C := by
  have hG := scale_pos hL hs
  have hX := expMean_nonneg i (-b) (C : Set Pt)
  have hD := Drow_eq hL i (-b) hT C
  have h0 : 0 ≤ Drow L β i (-b) (C : Set Pt) := by
    rw [hD]
    exact mul_nonneg (inv_nonneg.2 (mul_nonneg hG.le (Nat.cast_nonneg _))) ENNReal.toReal_nonneg
  have h1 : errE L β i b g C ≤ ENNReal.ofReal (Drow L β i (-b) (C : Set Pt)) :=
    ENNReal.ofReal_le_ofReal (max_le (sub_le_self _ (mul_nonneg hg hX)) h0)
  refine h1.trans ?_
  rw [hD, mul_inv, mul_assoc, ENNReal.ofReal_mul (inv_nonneg.2 hG.le),
    ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _)),
    ENNReal.ofReal_toReal (row_ne_top i (-b) hT C)]
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  have hc : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  rw [ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast, mul_assoc]
  refine mul_le_mul_right ?_ _
  calc _ ≤ (C.card : ℝ≥0∞)⁻¹ * (sS i (-b) C * jE L i (-b) * tE L β i (-b)) :=
        mul_le_mul_right (row_le L β i (-b) C) _
    _ = _ := by rw [xS, div_eq_mul_inv]; ring

/-- `χ η` as a sum over shapes. -/
theorem err_mass (hs : Subcritical L β) (i : Fin 6) (b g : ℝ) :
    (∑' C, rootedMass L β C * (xS i b C * errE L β i b g C)) =
      susceptibility L β * positiveError L β i b g := by
  have hχ0 : susceptibility L β ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  rw [positiveError, volumeBiased, ENNReal.mul_div_cancel hχ0 (susceptibility_lt_top hs).ne,
    root_mass_lintegral hs fun K => ENNReal.ofReal
      (expMean i b K * max (Drow L β i (-b) K - g * expMean i (-b) K) 0)]
  exact tsum_congr fun C => by rw [ENNReal.ofReal_mul (expMean_nonneg i b _), ofReal_expMean, errE]

theorem err_mass_ne_top (hL : 1 ≤ L) (hs : Subcritical L β) (i : Fin 6) (b : ℝ) {g : ℝ} (hg : 0 ≤ g)
    (hT : tE L β i b ≠ ⊤) :
    (∑' C, rootedMass L β C * (xS i b C * errE L β i b g C)) ≠ ⊤ := by
  have hT' : tE L β i (-b) ≠ ⊤ := by rwa [tE_neg]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (flowG L β * chiReal L β)⁻¹ *
    (jE L i (-b) * tE L β i (-b)) * tE L β i b) ?_ ?_
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (jE_ne_top L i (-b)) hT')) hT
  · generalize hk : ENNReal.ofReal (flowG L β * chiReal L β)⁻¹ *
      (jE L i (-b) * tE L β i (-b)) = k
    rw [← mass_XX hs i b, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun C => ?_
    rw [← hk]
    calc _ ≤ rootedMass L β C * (xS i b C * (ENNReal.ofReal (flowG L β * chiReal L β)⁻¹ *
          (jE L i (-b) * tE L β i (-b)) * xS i (-b) C)) := by
          gcongr
          exact errE_le hL hs i b hg hT' C
      _ = _ := by ring

/-- The earlier tilted total. -/
theorem tE_eq (hs : Subcritical L β) (i : Fin 6) (b : ℝ) (hM : Summable (tilted L β i b)) :
    tE L β i b = ENNReal.ofReal (chiReal L β * ∑' x, tilted L β i b x) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by rw [ENNReal.ofReal_coe_nnreal]; exact hs)
  rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg _ (hM.mul_left _), tE]
  · refine tsum_congr fun y => ?_
    rw [tilted, normalizedTwoPoint, wE, ← ENNReal.ofReal_toReal (twoPoint_ne_top L β y),
      ← ENNReal.ofReal_mul (expWeight_pos i b y).le, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1
    field_simp
  · exact fun y =>
      mul_nonneg hχ.le (mul_nonneg (normalizedTwoPoint_nonneg L β y) (expWeight_pos i b y).le)

end Z6.TwoPoint.Exit
end
