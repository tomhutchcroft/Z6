module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryDyadicPositivePiecesAux
public import Z6.Proofs.EntryDyadicPositivePiecesAux4
public import Z6.Proofs.EntryDyadicPositivePiecesAux7
import Z6.Foundations.EntryParameters

/-! # The bounds of a piece -/

@[expose] public section

open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

namespace Auxiliary523

/-- The constant of the pieces. -/
noncomputable def Cconst (a : ℕ) (ν κ : ℝ≥0) (C₀ Cm : ℝ) : ℝ :=
  2 * ((1 + 3 * (ν : ℝ) + 16 * κ) + ((1 + 3 * (ν : ℝ)) + 2 * κ * C₀) +
    ((1 + 3 * (ν : ℝ)) * (16 ^ (a + 3) * 6) + 64 * κ * Cm)) + 1

/-- The piece at the scale `n`. -/
noncomputable def piece (L a S : ℕ) (ν κ : ℝ≥0) (n : ℕ) (Bk : (Fin 6 → ℤ) → ℝ≥0∞)
    (z : Fin 6 → ℤ) : ℝ≥0∞ :=
  (if n = 0 then Xinit L a ν z else 0) + ENNReal.ofReal ((κ : ℝ) / ((2 : ℝ) ^ n) ^ S) * Bk z

theorem mom_add_le (p : ℕ) (f g : (Fin 6 → ℤ) → ℝ≥0∞) : mom p (fun z => f z + g z) = mom p f + mom p g := by
  unfold mom
  simp_rw [mul_add]
  exact tsum_add

theorem piece_bounds {L : ℕ} (hL : 1 ≤ L) {a r S : ℕ} (hrS : r + S = 4) (ν κ : ℝ≥0) {C₀ Cm : ℝ}
    (hC₀ : 0 < C₀) (hCm : 0 ≤ Cm) (n : ℕ) (Bk : (Fin 6 → ℤ) → ℝ≥0∞) {χ : ℝ}
    (hχ1 : 1 ≤ χ) (hχ2 : χ ≤ 2 * (2 : ℝ) ^ n) (hm : ∑' z, Bk z = ENNReal.ofReal (χ ^ 4))
    (hs : (⨆ z, Bk z) ≤ ENNReal.ofReal (C₀ * entryJ L * χ))
    (hq' : mom 2 Bk ≤ ENNReal.ofReal (Cm * entryQJ L ^ 2 * χ ^ 6)) :
    let Y : ℝ := (2 : ℝ) ^ n
    let C := Cconst a ν κ C₀ Cm
    (∑' z, piece L a S ν κ n Bk z ≤ ENNReal.ofReal (C * Y ^ r)) ∧
    ((⨆ z, piece L a S ν κ n Bk z) ≤ ENNReal.ofReal (C * entryJ L * Y ^ r / Y ^ 3)) ∧
    ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * piece L a S ν κ n Bk z) ≤
        ENNReal.ofReal (C * Y ^ r * (entryQJ L * Y) ^ m') := by
  intro Y C
  have hY : 1 ≤ Y := one_le_pow₀ (by norm_num)
  have hY0 : 0 < Y := by linarith
  have hq0 := entryQJ_nonneg L
  have hj0 := entryJ_pos hL
  have hqpos : 0 < entryQJ L := lt_of_lt_of_le (by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith) (sq_le_entryQJ hL)
  have hν0 : (0 : ℝ) ≤ ν := ν.coe_nonneg
  have hκ0 : (0 : ℝ) ≤ κ := κ.coe_nonneg
  obtain ⟨hB1, hB2, hB3⟩ := Bpiece (Bk := Bk) (C₀ := C₀) (j := entryJ L) (q := entryQJ L)
    (κ := κ) (Cm := Cm) (r := r) (S := S) hrS hκ0 hC₀.le hj0.le hq0 hCm hY hχ1 hχ2 hm hs hq'
  obtain ⟨hX1, hX2, hX3⟩ := Xinit_bounds hL a ν
  have hpref : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal ((1 + 3 * (ν : ℝ)) * x) =
      (1 + 3 * (ν : ℝ≥0∞)) * ENNReal.ofReal x := by
    intro x hx
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by norm_num) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]
    simp
  have hCpos : 0 < C := by
    have h1 : 0 ≤ (1 + 3 * (ν : ℝ) + 16 * κ) := by positivity
    have h2 : 0 ≤ ((1 + 3 * (ν : ℝ)) + 2 * κ * C₀) := by positivity
    have h3 : 0 ≤ ((1 + 3 * (ν : ℝ)) * (16 ^ (a + 3) * 6) + 64 * κ * Cm) := by positivity
    unfold C Cconst; linarith
  have hCm1 : 1 + 3 * (ν : ℝ) + 16 * κ ≤ C / 2 := by
    unfold C Cconst
    have h2 : 0 ≤ ((1 + 3 * (ν : ℝ)) + 2 * κ * C₀) := by positivity
    have h3 : 0 ≤ ((1 + 3 * (ν : ℝ)) * (16 ^ (a + 3) * 6) + 64 * κ * Cm) := by positivity
    linarith
  have hCs1 : (1 + 3 * (ν : ℝ)) + 2 * κ * C₀ ≤ C / 2 := by
    unfold C Cconst
    have h1 : 0 ≤ (1 + 3 * (ν : ℝ) + 16 * κ) := by positivity
    have h3 : 0 ≤ ((1 + 3 * (ν : ℝ)) * (16 ^ (a + 3) * 6) + 64 * κ * Cm) := by positivity
    linarith
  have hCq1 : (1 + 3 * (ν : ℝ)) * (16 ^ (a + 3) * 6) + 64 * κ * Cm ≤ C / 2 := by
    unfold C Cconst
    have h1 : 0 ≤ (1 + 3 * (ν : ℝ) + 16 * κ) := by positivity
    have h2 : 0 ≤ ((1 + 3 * (ν : ℝ)) + 2 * κ * C₀) := by positivity
    linarith
  have hYr : 1 ≤ Y ^ r := one_le_pow₀ hY
  -- the initial piece
  have hXm : ∑' z, (if n = 0 then Xinit L a ν z else 0) ≤
      ENNReal.ofReal ((1 + 3 * (ν : ℝ)) * Y ^ r) := by
    by_cases hn : n = 0
    · subst hn
      have : Y ^ r = 1 := by simp [Y]
      rw [this, mul_one]
      simp only [ite_true]
      refine hX1.trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_coe_nnreal]; simp
    · simp [hn]
  have hXs : (⨆ z, (if n = 0 then Xinit L a ν z else 0)) ≤
      ENNReal.ofReal ((1 + 3 * (ν : ℝ)) * entryJ L * Y ^ r / Y ^ 3) := by
    by_cases hn : n = 0
    · subst hn
      have : Y = 1 := by simp [Y]
      rw [this]
      simp only [ite_true, one_pow, mul_one, div_one]
      refine hX2.trans (le_of_eq ?_)
      exact (hpref _ hj0.le).symm
    · simp [hn]
  have hXq : mom 2 (fun z => if n = 0 then Xinit L a ν z else 0) ≤
      ENNReal.ofReal ((1 + 3 * (ν : ℝ)) * (16 ^ (a + 3) * 6) * Y ^ r * (entryQJ L * Y) ^ 2) := by
    by_cases hn : n = 0
    · subst hn
      have : Y = 1 := by simp [Y]
      rw [this]
      simp only [ite_true, one_pow, mul_one]
      refine hX3.trans (le_of_eq ?_)
      rw [← hpref _ (by positivity)]
      congr 1; ring
    · simp [hn, mom]
  have hmass : ∑' z, piece L a S ν κ n Bk z ≤ ENNReal.ofReal (C / 2 * Y ^ r) := by
    unfold piece
    rw [tsum_add]
    refine (add_le_add hXm hB1).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_right hCm1 (by linarith : (0 : ℝ) ≤ Y ^ r)]
  have hmom2 : mom 2 (piece L a S ν κ n Bk) ≤
      ENNReal.ofReal (C / 2 * Y ^ r * (entryQJ L * Y) ^ 2) := by
    unfold piece
    rw [mom_add_le]
    refine (add_le_add hXq hB3).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : (0 : ℝ) ≤ Y ^ r * (entryQJ L * Y) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hCq1 h0]
  refine ⟨hmass.trans (ENNReal.ofReal_le_ofReal (by nlinarith)), ?_, ?_⟩
  · unfold piece
    refine iSup_le fun z => ?_
    refine (add_le_add ((le_iSup (fun z => if n = 0 then Xinit L a ν z else 0) z).trans hXs)
      ((le_iSup (fun z => ENNReal.ofReal ((κ : ℝ) / ((2 : ℝ) ^ n) ^ S) * Bk z) z).trans hB2)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hY3 : 0 < Y ^ 3 := by positivity
    have e : (1 + 3 * (ν : ℝ)) * entryJ L * Y ^ r / Y ^ 3 + 2 * κ * C₀ * entryJ L * Y ^ r / Y ^ 3 =
        ((1 + 3 * (ν : ℝ)) + 2 * κ * C₀) * entryJ L * Y ^ r / Y ^ 3 := by ring
    rw [e]
    gcongr
    linarith
  · intro m' hm1 hm2
    interval_cases m'
    · have hl := mom_one_le (piece L a S ν κ n Bk) (mul_pos hqpos hY0)
      refine hl.trans ?_
      have e1 : mom 1 (piece L a S ν κ n Bk) = ∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * 1)) *
          piece L a S ν κ n Bk z := rfl
      refine (add_le_add (mul_le_mul_right hmass _) (mul_le_mul_right hmom2 _)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hqY : 0 < entryQJ L * Y := mul_pos hqpos hY0
      have e : entryQJ L * Y * (C / 2 * Y ^ r) + (entryQJ L * Y)⁻¹ *
          (C / 2 * Y ^ r * (entryQJ L * Y) ^ 2) = C * Y ^ r * (entryQJ L * Y) := by
        field_simp; ring
      rw [e, pow_one]
    · refine hmom2.trans (ENNReal.ofReal_le_ofReal ?_)
      have h0 : (0 : ℝ) ≤ Y ^ r * (entryQJ L * Y) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : C / 2 ≤ C) h0]

end Auxiliary523

end Z6

end
