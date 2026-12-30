module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux4
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux6
import Z6.Assembly.FlowGFlowVBounds

/-!
# The Hilbert-Schmidt conjunct from the plain mean of the transported difference

Squaring one factor bounds `‖diff k‖²_HS` by the mean `∑ w w diff₀ G D_1(C)`. Absorbing the rate
fluctuation bounds that mean by `2 (G T + G² η₁)`, with `T = ∑ w w diff₀`. Then `η₁ ≤ d` and `G ≥
c d^0.287` show that a bound `T ≤ C' e^(4h) (G^(3/2) √d + G² ε)` gives the target bound `G⁴ C
e^(4h) (√(d/G³) + ε/G)`.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary2341

/-- `G⁴ √(d/G³) = G² √G √d`. -/
theorem pow_four_mul_sqrt {G d : ℝ} (hG : 0 < G) (_hd : 0 ≤ d) :
    G ^ 4 * Real.sqrt (d / G ^ 3) = G ^ 2 * Real.sqrt G * Real.sqrt d := by
  have hsG : Real.sqrt (G ^ 3) = G * Real.sqrt G := by
    rw [show G ^ 3 = G ^ 2 * G by ring, Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG.le]
  have hpos : 0 < Real.sqrt G := Real.sqrt_pos.mpr hG
  rw [Real.sqrt_div' d (pow_nonneg hG.le 3), hsG]
  have h2 : Real.sqrt G * Real.sqrt G = G := Real.mul_self_sqrt hG.le
  have hne : G * Real.sqrt G ≠ 0 := (mul_pos hG hpos).ne'
  rw [mul_div_assoc', div_eq_iff hne]
  have e : G ^ 2 * Real.sqrt G * Real.sqrt d * (G * Real.sqrt G) =
      G ^ 3 * Real.sqrt d * (Real.sqrt G * Real.sqrt G) := by ring
  rw [e, h2]; ring

/-- The scalar comparison closing the Hilbert-Schmidt bound. -/
theorem hs_scalar {G d ε h c Cst : ℝ} (hG : 0 < G) (hd : 0 < d) (hd1 : d ≤ 1)
    (hc : 0 < c) (hcG : c * d ^ (0.287 : ℝ) ≤ G) (hε : 0 ≤ ε) (hh : 0 ≤ h) (_hC : 0 ≤ Cst) :
    2 * (G * (Cst * Real.exp (4 * h) * (G * Real.sqrt G * Real.sqrt d + G ^ 2 * ε)) +
        G ^ 2 * d) ≤
      G ^ 4 * (2 * Cst + 2 / Real.sqrt c) * Real.exp (4 * h) *
        (Real.sqrt (d / G ^ 3) + ε / G) := by
  have he : 1 ≤ Real.exp (4 * h) := Real.one_le_exp (by linarith)
  have hdG : c * d ≤ G := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hcG
    calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
      _ ≤ d ^ (0.287 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsG : 0 ≤ Real.sqrt G := Real.sqrt_nonneg G
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have hdd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd.le
  have hGG : Real.sqrt G * Real.sqrt G = G := Real.mul_self_sqrt hG.le
  have hcc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
  -- `√c √d ≤ √G`
  have hroot : Real.sqrt c * Real.sqrt d ≤ Real.sqrt G := by
    rw [← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt hdG
  -- `G² d ≤ G² √G √d / √c`
  have hfl : G ^ 2 * d ≤ G ^ 2 * Real.sqrt G * Real.sqrt d / Real.sqrt c := by
    rw [le_div_iff₀ hsc]
    have this : d * Real.sqrt c ≤ Real.sqrt G * Real.sqrt d := by
      calc d * Real.sqrt c = (Real.sqrt d * Real.sqrt d) * Real.sqrt c := by rw [hdd]
        _ = Real.sqrt d * (Real.sqrt c * Real.sqrt d) := by ring
        _ ≤ Real.sqrt d * Real.sqrt G := mul_le_mul_of_nonneg_left hroot hsd
        _ = Real.sqrt G * Real.sqrt d := mul_comm _ _
    calc G ^ 2 * d * Real.sqrt c = G ^ 2 * (d * Real.sqrt c) := by ring
      _ ≤ G ^ 2 * (Real.sqrt G * Real.sqrt d) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = G ^ 2 * Real.sqrt G * Real.sqrt d := by ring
  have hε' : G ^ 4 * (ε / G) = G ^ 3 * ε := by field_simp
  have key : G ^ 4 * (2 * Cst + 2 / Real.sqrt c) * Real.exp (4 * h) *
      (Real.sqrt (d / G ^ 3) + ε / G) =
      (2 * Cst + 2 / Real.sqrt c) * Real.exp (4 * h) *
        (G ^ 2 * Real.sqrt G * Real.sqrt d + G ^ 3 * ε) := by
    rw [← pow_four_mul_sqrt hG hd.le, ← hε']; ring
  rw [key]
  have hA : 0 ≤ G ^ 2 * Real.sqrt G * Real.sqrt d := by positivity
  have hB : 0 ≤ G ^ 3 * ε := by positivity
  have hfl' : G ^ 2 * d ≤ (1 / Real.sqrt c) * Real.exp (4 * h) *
      (G ^ 2 * Real.sqrt G * Real.sqrt d) := by
    calc G ^ 2 * d ≤ (1 / Real.sqrt c) * (G ^ 2 * Real.sqrt G * Real.sqrt d) := by
          rw [one_div_mul_eq_div]; exact hfl
      _ ≤ (1 / Real.sqrt c) * Real.exp (4 * h) * (G ^ 2 * Real.sqrt G * Real.sqrt d) := by
          rw [mul_assoc (1 / Real.sqrt c)]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hA he) (by positivity)
  have hexp : 0 ≤ Real.exp (4 * h) := (Real.exp_pos _).le
  have h1 : G * (Cst * Real.exp (4 * h) * (G * Real.sqrt G * Real.sqrt d + G ^ 2 * ε)) =
      Cst * Real.exp (4 * h) * (G ^ 2 * Real.sqrt G * Real.sqrt d + G ^ 3 * ε) := by ring
  rw [h1]
  have h2 : 0 ≤ (1 / Real.sqrt c) * Real.exp (4 * h) * (G ^ 3 * ε) := by positivity
  have hsplit : (2 * Cst + 2 / Real.sqrt c) * Real.exp (4 * h) *
      (G ^ 2 * Real.sqrt G * Real.sqrt d + G ^ 3 * ε) =
      2 * (Cst * Real.exp (4 * h) * (G ^ 2 * Real.sqrt G * Real.sqrt d + G ^ 3 * ε)) +
      2 * ((1 / Real.sqrt c) * Real.exp (4 * h) * (G ^ 2 * Real.sqrt G * Real.sqrt d)) +
      2 * ((1 / Real.sqrt c) * Real.exp (4 * h) * (G ^ 3 * ε)) := by ring
  rw [hsplit]
  linarith [hfl', h2]

set_option linter.unusedVariables false in
/-- The Hilbert-Schmidt conjunct from a bound on the plain mean `T = ∑ w w diff₀`. -/
theorem hsSq_of_mean_bound {L : ℕ} (hL : 1 ≤ L) {βs β : ℝ≥0} (hst : βs < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {d h c Cst : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hc : 0 < c) (hcG : c * d ^ (0.287 : ℝ) ≤ flowG L β) (hh : 0 ≤ h) (hC : 0 ≤ Cst)
    (hη : eta1 L β ≤ ENNReal.ofReal d) :
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
    let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
    let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
    let coeff (s t : ℝ≥0) (A D : Shape) :=
      D.1.card / (A.1.card : ℝ) *
      ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
      ((percolationMeasure L t) {ω | occurs A ω}).toReal
    let back (s t : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff s t A D : ℂ) * f D
    let hsSq (s t : ℝ≥0) (J : Shape → Shape → ℂ) := ∑' A, ∑' B,
      ENNReal.ofReal (w s A * w t B) * ‖J A B‖ₑ ^ 2
    let diff k A C := back βs β (fun E => mixed β k E C) A - mixed β k A C
    let G := flowG L β
    let ε := (boundaryMass L β).toReal
    (∑' A, ∑' C, ENNReal.ofReal (w β A * w β C * (diff 0 A C).re)) ≤
      ENNReal.ofReal (Cst * Real.exp (4 * h) * (G * Real.sqrt G * Real.sqrt d + G ^ 2 * ε)) →
    ∀ k, hsSq β β (diff k) ≤ ENNReal.ofReal (G ^ 4 * (2 * Cst + 2 / Real.sqrt c) *
      Real.exp (4 * h) * (Real.sqrt (d / G ^ 3) + ε / G)) := by
  intro Site Shape shift term mixed anchor hanchor w law present occurs coeff back hsSq diff G ε
    hT k
  have hG := (flowG_flowV_bounds hL hβ).1
  have h1 := hsSq_diff_le_mean hL hst hβ anchor hanchor k
  have h2 := mean_le_GT_eta hL hst hβ anchor hanchor
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hη)
  have hε : 0 ≤ ε := ENNReal.toReal_nonneg
  refine h1.trans (h2.trans ?_)
  calc 2 * (ENNReal.ofReal G * ∑' A, ∑' C, ENNReal.ofReal (w β A * w β C * (diff 0 A C).re) +
        ENNReal.ofReal (G ^ 2) * eta1 L β)
      ≤ 2 * (ENNReal.ofReal G * ENNReal.ofReal
          (Cst * Real.exp (4 * h) * (G * Real.sqrt G * Real.sqrt d + G ^ 2 * ε)) +
        ENNReal.ofReal (G ^ 2) * ENNReal.ofReal d) := by gcongr
    _ = ENNReal.ofReal (2 * (G * (Cst * Real.exp (4 * h) *
          (G * Real.sqrt G * Real.sqrt d + G ^ 2 * ε)) + G ^ 2 * d)) := by
        rw [← ENNReal.ofReal_mul hG.le, ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp only [ENNReal.ofReal_ofNat]
        rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hs_scalar hG hd hd1 hc hcG hε hh hC)

end Z6.Auxiliary2341
