module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryDyadicPositivePiecesAux
public import Z6.Proofs.EntryDyadicPositivePiecesAux4
import Z6.Foundations.EntryParameters

/-! # Bounds for the pieces -/

@[expose] public section

open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

namespace Auxiliary523

/-- Interpolation: the second moment from the mass and the fourth moment. -/
theorem mom_one_le (f : (Fin 6 → ℤ) → ℝ≥0∞) {l : ℝ} (hl : 0 < l) :
    mom 1 f ≤ ENNReal.ofReal l * ∑' z, f z + ENNReal.ofReal l⁻¹ * mom 2 f := by
  have hpt : ∀ z, wt 1 z * f z ≤ ENNReal.ofReal l * f z + ENNReal.ofReal l⁻¹ * (wt 2 z * f z) := by
    intro z
    have hw : wt 1 z ≤ ENNReal.ofReal l + ENNReal.ofReal l⁻¹ * wt 2 z := by
      unfold wt
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hl.le (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : ‖latticeEuclid z‖ ^ (2 * 2) = (‖latticeEuclid z‖ ^ 2) ^ 2 := by ring
      rw [this, mul_one, ← sub_nonneg]
      have e : l + l⁻¹ * (‖latticeEuclid z‖ ^ 2) ^ 2 - ‖latticeEuclid z‖ ^ 2 =
          l⁻¹ * ((‖latticeEuclid z‖ ^ 2 - l) ^ 2 + l * ‖latticeEuclid z‖ ^ 2) := by
        field_simp; ring
      rw [e]
      positivity
    calc wt 1 z * f z ≤ (ENNReal.ofReal l + ENNReal.ofReal l⁻¹ * wt 2 z) * f z :=
          mul_le_mul_left hw _
      _ = _ := by ring
  calc mom 1 f ≤ ∑' z, (ENNReal.ofReal l * f z + ENNReal.ofReal l⁻¹ * (wt 2 z * f z)) :=
        tsum_le_tsum hpt
    _ = _ := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]; rfl

theorem cp_JE_bounds {L : ℕ} (hL : 1 ≤ L) (k : ℕ) (hk : 1 ≤ k) :
    ∑' z, cp (JE L) k z = 1 ∧ (⨆ z, cp (JE L) k z) ≤ ENNReal.ofReal (entryJ L) ∧
      mom 2 (cp (JE L) k) ≤ ENNReal.ofReal (16 ^ k * (6 * entryQJ L ^ 2)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hmass : ∑' z, cp (JE L) k' z = 1 := by rw [tsum_cp, tsum_JE hL, one_pow]
  have hq2 : 0 ≤ entryQJ L ^ 2 := by positivity
  refine ⟨by rw [tsum_cp, tsum_JE hL, one_pow], ?_, ?_⟩
  · have e : cp (JE L) (k' + 1) = cp (JE L) k' ⋆ᵣ₊ JE L := by
      have h := cp_add (JE L) k' 1
      rw [cp_one] at h
      exact h.symm
    rw [e]
    refine iSup_le fun z => (iSup_conv_le _ _ z).trans ?_
    rw [hmass, one_mul]
    exact iSup_JE_le L
  · have := mom_cp_le (JE L) k'
    rw [tsum_JE hL, one_pow, mul_one, ofReal_16_pow] at this
    refine this.trans ?_
    calc ENNReal.ofReal (16 ^ (k' + 1)) * mom 2 (JE L) ≤
          ENNReal.ofReal (16 ^ (k' + 1)) * ENNReal.ofReal (6 * entryQJ L ^ 2) :=
          mul_le_mul_right (mom_JE hL) _
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- The initial piece. -/
noncomputable def Xinit (L a : ℕ) (ν : ℝ≥0) (z : Fin 6 → ℤ) : ℝ≥0∞ :=
  (if a = 0 then 0 else cp (JE L) a z) + ν * ∑ s ∈ Finset.Icc 1 3, cp (JE L) (a + s) z

theorem Xinit_bounds {L : ℕ} (hL : 1 ≤ L) (a : ℕ) (ν : ℝ≥0) :
    (∑' z, Xinit L a ν z ≤ 1 + 3 * (ν : ℝ≥0∞)) ∧
    ((⨆ z, Xinit L a ν z) ≤ (1 + 3 * (ν : ℝ≥0∞)) * ENNReal.ofReal (entryJ L)) ∧
    mom 2 (Xinit L a ν) ≤
      (1 + 3 * (ν : ℝ≥0∞)) * ENNReal.ofReal (16 ^ (a + 3) * (6 * entryQJ L ^ 2)) := by
  have hb : ∀ s ∈ Finset.Icc 1 3, _ := fun s hs =>
    cp_JE_bounds hL (a + s) (by have := (Finset.mem_Icc.1 hs).1; omega)
  have hq2 : 0 ≤ entryQJ L ^ 2 := by positivity
  have hj0 := entryJ_pos hL
  have hνc : ENNReal.ofReal (ν : ℝ) = ν := ENNReal.ofReal_coe_nnreal
  have hZm : ∑' z, ∑ s ∈ Finset.Icc 1 3, cp (JE L) (a + s) z = 3 := by
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      Finset.sum_congr rfl (fun s hs => (hb s hs).1)]
    simp
  have hZs : (⨆ z, ∑ s ∈ Finset.Icc 1 3, cp (JE L) (a + s) z) ≤ 3 * ENNReal.ofReal (entryJ L) := by
    refine iSup_le fun z => (Finset.sum_le_sum fun s hs => (le_iSup _ z).trans (hb s hs).2.1).trans ?_
    simp
  have hZq : mom 2 (fun z => ∑ s ∈ Finset.Icc 1 3, cp (JE L) (a + s) z) ≤
      3 * ENNReal.ofReal (16 ^ (a + 3) * (6 * entryQJ L ^ 2)) := by
    unfold mom
    simp_rw [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine (Finset.sum_le_sum fun s hs => (hb s hs).2.2).trans ?_
    refine (Finset.sum_le_sum fun s hs => ENNReal.ofReal_le_ofReal (by
      have : (16 : ℝ) ^ (a + s) ≤ 16 ^ (a + 3) :=
        pow_le_pow_right₀ (by norm_num) (by have := (Finset.mem_Icc.1 hs).2; omega)
      exact mul_le_mul_of_nonneg_right this (by positivity))).trans ?_
    simp
  have hf0 : (∑' z, (if a = 0 then 0 else cp (JE L) a z) ≤ 1) ∧
      ((⨆ z, (if a = 0 then 0 else cp (JE L) a z)) ≤ ENNReal.ofReal (entryJ L)) ∧
      mom 2 (fun z => if a = 0 then 0 else cp (JE L) a z) ≤
        ENNReal.ofReal (16 ^ (a + 3) * (6 * entryQJ L ^ 2)) := by
    by_cases ha : a = 0
    · simp [ha, mom]
    · simp only [ha, ite_false]
      obtain ⟨h1, h2, h3⟩ := cp_JE_bounds hL a (by omega)
      refine ⟨h1.le, h2, h3.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · unfold Xinit
    rw [tsum_add, ENNReal.tsum_mul_left, hZm]
    calc _ ≤ 1 + (ν : ℝ≥0∞) * 3 := add_le_add hf0.1 le_rfl
      _ = _ := by ring
  · unfold Xinit
    refine iSup_le fun z => ?_
    calc _ ≤ ENNReal.ofReal (entryJ L) + (ν : ℝ≥0∞) * (3 * ENNReal.ofReal (entryJ L)) :=
          add_le_add ((le_iSup (fun z => if a = 0 then (0 : ℝ≥0∞) else cp (JE L) a z) z).trans
            hf0.2.1) (mul_le_mul_right ((le_iSup (fun z =>
              ∑ s ∈ Finset.Icc 1 3, cp (JE L) (a + s) z) z).trans hZs) _)
      _ = _ := by ring
  · unfold Xinit mom
    simp_rw [mul_add]
    rw [tsum_add]
    have e : ∀ z, wt 2 z * ((ν : ℝ≥0∞) * ∑ s ∈ Finset.Icc 1 3, cp (JE L) (a + s) z) =
        (ν : ℝ≥0∞) * (wt 2 z * ∑ s ∈ Finset.Icc 1 3, cp (JE L) (a + s) z) := fun z => by ring
    simp_rw [e]
    rw [ENNReal.tsum_mul_left]
    calc _ ≤ ENNReal.ofReal (16 ^ (a + 3) * (6 * entryQJ L ^ 2)) + (ν : ℝ≥0∞) *
          (3 * ENNReal.ofReal (16 ^ (a + 3) * (6 * entryQJ L ^ 2))) :=
          add_le_add hf0.2.2 (mul_le_mul_right hZq _)
      _ = _ := by ring

/-- Bounds of a scaled four-fold kernel at a dyadic scale. -/
theorem Bpiece {Bk : (Fin 6 → ℤ) → ℝ≥0∞} {χ Y C₀ j q κ Cm : ℝ} {r S : ℕ} (hrS : r + S = 4)
    (hκ : 0 ≤ κ) (hC₀ : 0 ≤ C₀) (hj : 0 ≤ j) (hq : 0 ≤ q) (hCm : 0 ≤ Cm) (hY : 1 ≤ Y)
    (hχ1 : 1 ≤ χ) (hχ2 : χ ≤ 2 * Y) (hm : ∑' z, Bk z = ENNReal.ofReal (χ ^ 4))
    (hs : (⨆ z, Bk z) ≤ ENNReal.ofReal (C₀ * j * χ))
    (hq' : mom 2 Bk ≤ ENNReal.ofReal (Cm * q ^ 2 * χ ^ 6)) :
    (∑' z, ENNReal.ofReal (κ / Y ^ S) * Bk z ≤ ENNReal.ofReal (16 * κ * Y ^ r)) ∧
    ((⨆ z, ENNReal.ofReal (κ / Y ^ S) * Bk z) ≤
      ENNReal.ofReal (2 * κ * C₀ * j * Y ^ r / Y ^ 3)) ∧
    mom 2 (fun z => ENNReal.ofReal (κ / Y ^ S) * Bk z) ≤
      ENNReal.ofReal (64 * κ * Cm * Y ^ r * (q * Y) ^ 2) := by
  have hY0 : 0 < Y := by linarith
  have _hq := hq
  have hA : 0 < Y ^ S := by positivity
  have hY4 : Y ^ 4 = Y ^ S * Y ^ r := by rw [← pow_add]; congr 1; omega
  have hχ0 : 0 ≤ χ := by linarith
  have hw : 0 ≤ κ / Y ^ S := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [ENNReal.tsum_mul_left, hm, ← ENNReal.ofReal_mul hw]
    refine ENNReal.ofReal_le_ofReal ?_
    calc κ / Y ^ S * χ ^ 4 ≤ κ / Y ^ S * (2 * Y) ^ 4 := by gcongr
      _ = 16 * κ * Y ^ r := by
        rw [mul_pow, hY4]; field_simp; norm_num
  · have h1 : (⨆ z, ENNReal.ofReal (κ / Y ^ S) * Bk z) ≤
        ENNReal.ofReal (κ / Y ^ S) * ENNReal.ofReal (C₀ * j * χ) :=
      iSup_le fun z => mul_le_mul_right ((le_iSup Bk z).trans hs) _
    refine h1.trans ?_
    rw [← ENNReal.ofReal_mul hw]
    refine ENNReal.ofReal_le_ofReal ?_
    calc κ / Y ^ S * (C₀ * j * χ) ≤ κ / Y ^ S * (C₀ * j * (2 * Y)) := by gcongr
      _ = 2 * κ * C₀ * j * Y ^ r / Y ^ 3 := by
        rw [div_mul_eq_mul_div, div_eq_div_iff hA.ne' (by positivity)]
        calc κ * (C₀ * j * (2 * Y)) * Y ^ 3 = 2 * κ * C₀ * j * Y ^ 4 := by ring
          _ = _ := by rw [hY4]; ring
  · have e : ∀ z, wt 2 z * (ENNReal.ofReal (κ / Y ^ S) * Bk z) =
        ENNReal.ofReal (κ / Y ^ S) * (wt 2 z * Bk z) := fun z => by ring
    unfold mom
    simp_rw [e]
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right hq' _).trans ?_
    rw [← ENNReal.ofReal_mul hw]
    refine ENNReal.ofReal_le_ofReal ?_
    have hY6 : Y ^ 6 = Y ^ 2 * (Y ^ S * Y ^ r) := by rw [← hY4]; ring
    calc κ / Y ^ S * (Cm * q ^ 2 * χ ^ 6) ≤ κ / Y ^ S * (Cm * q ^ 2 * (2 * Y) ^ 6) := by gcongr
      _ = _ := by
        rw [mul_pow, hY6]; field_simp; norm_num

end Auxiliary523

end Z6

end
