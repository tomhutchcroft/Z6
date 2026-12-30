module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Proofs.NormalizedAttachmentPairRowTailAux
public import Z6.Proofs.NormalizedAttachmentPairRowTailAux2

/-! # Normalized attachment pair row tail -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

set_option linter.unusedVariables false

namespace Z6

namespace Auxiliary1014

theorem shell_real (u w yr z : ℝ) (hu : 0 ≤ u) (hw : 1 ≤ w) (hz : 0 < z) (hy0 : 0 ≤ yr)
    (hy1 : yr ≤ u) (hy2 : yr ≤ u * Real.sqrt z) :
    yr * (3 + 2 * (w * z ^ (-(1 / 2 : ℝ)))) ≤ 5 * u * w := by
  have hr : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  have hzr : z ^ (-(1 / 2 : ℝ)) = (Real.sqrt z)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hz.le]
    norm_num
  rw [hzr]
  set r := Real.sqrt z
  by_cases h1 : 1 ≤ r
  · have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    calc yr * (3 + 2 * (w * r⁻¹)) ≤ u * (3 + 2 * (w * 1)) := by
          gcongr
      _ ≤ 5 * u * w := by nlinarith
  · have h1' : r < 1 := lt_of_not_ge h1
    calc yr * (3 + 2 * (w * r⁻¹)) ≤ (u * r) * (3 + 2 * (w * r⁻¹)) := by
          gcongr
      _ = 3 * u * r + 2 * u * w := by field_simp
      _ ≤ 5 * u * w := by nlinarith [mul_nonneg hu hr.le]

theorem exists_shell (a x : ℝ) (ha : 0 < a) (N : ℕ) (h1 : a < x) (h2 : x ≤ a * 2 ^ N) :
    ∃ k < N, a * 2 ^ k < x ∧ x ≤ a * 2 ^ (k + 1) := by
  induction N with
  | zero => simp at h2; linarith
  | succ n ih =>
    by_cases h : x ≤ a * 2 ^ n
    · obtain ⟨k, hk, hk'⟩ := ih h
      exact ⟨k, by omega, hk'⟩
    · exact ⟨n, by omega, lt_of_not_ge h, h2⟩

theorem det (lam ε γ c G : ℝ) (N : ℕ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hε : 0 < ε)
    (hεγ : 5 * ε ≤ γ) (hc : 0 < c) (hG : 0 < G) (hGc : c * lam ^ (0.287 : ℝ) ≤ G)
    (hN : lam⁻¹ ≤ lam ^ 2 * 2 ^ N)
    (hs1 : 5 ≤ lam ^ (-(5 * ε / 2))) (hs2 : 1 + 2 / c ≤ lam ^ (-γ))
    (m : Mk)
    (n0 : ¬ ENNReal.ofReal (lam ^ (-1 : ℝ)) < 1 + m.1 + m.2.1 + m.2.2.1)
    (n1 : ¬ ENNReal.ofReal (lam ^ (-(ε / 2))) < 1 + m.1 + m.2.1 + m.2.2.1)
    (n2 : ¬ (m.1 ≤ ENNReal.ofReal (lam ^ 2) ∧ ENNReal.ofReal (lam ^ (1 / 2 : ℝ)) < m.2.2.1))
    (n3 : ∀ k < N, ¬ (m.1 ≤ ENNReal.ofReal (2 * (lam ^ 2 * 2 ^ k)) ∧
      ENNReal.ofReal (lam ^ (-(ε / 2)) * Real.sqrt (lam ^ 2 * 2 ^ k)) < m.2.2.1))
    (n4 : ∀ k < N, ∀ i : ℕ, (i = 1 ∨ i = 2) →
      ¬ (ENNReal.ofReal (lam ^ 2 * 2 ^ k) < m.1 ∧
        m.1 ≤ ENNReal.ofReal (2 * (lam ^ 2 * 2 ^ k)) ∧
        1 + lam ^ (-2 * ε) * (lam ^ 2 * 2 ^ k) ^ (-(1 / 2 : ℝ)) <
          (if i = 1 then m.2.2.2.1 else m.2.2.2.2)))
    (n5 : ¬ ((G⁻¹ < m.2.2.2.1) ∨ (G⁻¹ < m.2.2.2.2))) :
    ¬ (ENNReal.ofReal (lam ^ (-γ)) < m.2.2.1 * ENNReal.ofReal (1 + m.2.2.2.1 + m.2.2.2.2)) := by
  intro hbad
  refine absurd hbad (not_lt.2 ?_)
  have hzA : m.1 ≤ ENNReal.ofReal (lam ^ (-1 : ℝ)) :=
    le_trans (le_add_self.trans (le_self_add.trans le_self_add)) (not_lt.1 n0)
  have hy1 : m.2.2.1 ≤ ENNReal.ofReal (lam ^ (-(ε / 2))) :=
    le_trans le_add_self (not_lt.1 n1)
  have hd1 : m.2.2.2.1 ≤ G⁻¹ := by
    by_contra h; exact n5 (Or.inl (lt_of_not_ge h))
  have hd2 : m.2.2.2.2 ≤ G⁻¹ := by
    by_contra h; exact n5 (Or.inr (lt_of_not_ge h))
  have hytop : m.2.2.1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy1
  have hyeq : m.2.2.1 = ENNReal.ofReal m.2.2.1.toReal := (ENNReal.ofReal_toReal hytop).symm
  have hyr0 : 0 ≤ m.2.2.1.toReal := ENNReal.toReal_nonneg
  have hyr1 : m.2.2.1.toReal ≤ lam ^ (-(ε / 2)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hy1
  have hGi : 0 < G⁻¹ := inv_pos.2 hG
  by_cases hA : m.1 ≤ ENNReal.ofReal (lam ^ 2)
  · have hyA : m.2.2.1 ≤ ENNReal.ofReal (lam ^ (1 / 2 : ℝ)) := not_lt.1 fun h => n2 ⟨hA, h⟩
    have h12 : lam ^ (1 / 2 : ℝ) ≤ lam ^ (0.287 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by norm_num)
    have h13 : lam ^ (0.287 : ℝ) ≤ G / c := (le_div_iff₀ hc).2 (by linarith)
    have h14 : lam ^ (1 / 2 : ℝ) * G⁻¹ ≤ c⁻¹ := by
      calc lam ^ (1 / 2 : ℝ) * G⁻¹ ≤ (G / c) * G⁻¹ := by gcongr; exact h12.trans h13
        _ = c⁻¹ := by field_simp
    have h15 : lam ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hlam.le hlam1 (by norm_num)
    calc m.2.2.1 * ENNReal.ofReal (1 + m.2.2.2.1 + m.2.2.2.2)
        ≤ ENNReal.ofReal (lam ^ (1 / 2 : ℝ)) * ENNReal.ofReal (1 + G⁻¹ + G⁻¹) := by
          gcongr
      _ = ENNReal.ofReal (lam ^ (1 / 2 : ℝ) * (1 + G⁻¹ + G⁻¹)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (lam ^ (-γ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : lam ^ (1 / 2 : ℝ) * (1 + G⁻¹ + G⁻¹) = lam ^ (1 / 2 : ℝ) +
              2 * (lam ^ (1 / 2 : ℝ) * G⁻¹) := by ring
          rw [this]
          have : 2 / c = 2 * c⁻¹ := by ring
          nlinarith
  · have hA' : ENNReal.ofReal (lam ^ 2) < m.1 := lt_of_not_ge hA
    have hztop : m.1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hzA
    have hzeq : m.1 = ENNReal.ofReal m.1.toReal := (ENNReal.ofReal_toReal hztop).symm
    have hx0 : 0 ≤ m.1.toReal := ENNReal.toReal_nonneg
    have hx1 : lam ^ 2 < m.1.toReal := by
      rw [hzeq] at hA'
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 hA').1
    have hx2 : m.1.toReal ≤ lam⁻¹ := by
      have := ENNReal.toReal_le_of_le_ofReal (by positivity) hzA
      rwa [Real.rpow_neg_one] at this
    obtain ⟨k, hk, hk1, hk2⟩ := exists_shell (lam ^ 2) m.1.toReal (by positivity) N hx1
      (hx2.trans hN)
    set z := lam ^ 2 * 2 ^ k with hz
    have hz0 : 0 < z := by positivity
    have hzx : z < m.1.toReal := hk1
    have h2z : m.1.toReal ≤ 2 * z := by rw [hz]; calc m.1.toReal ≤ _ := hk2
                                                      _ = _ := by ring
    have hfirst : ENNReal.ofReal z < m.1 := by
      rw [hzeq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hzx
    have hsec : m.1 ≤ ENNReal.ofReal (2 * z) := by
      rw [hzeq]; exact ENNReal.ofReal_le_ofReal h2z
    have hdi : ∀ i : ℕ, (i = 1 ∨ i = 2) →
        (if i = 1 then m.2.2.2.1 else m.2.2.2.2) ≤ 1 + lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) :=
      fun i hi => not_lt.1 fun h => n4 k hk i hi ⟨hfirst, hsec, h⟩
    have hd1' : m.2.2.2.1 ≤ 1 + lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) := by
      simpa using hdi 1 (Or.inl rfl)
    have hd2' : m.2.2.2.2 ≤ 1 + lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) := by
      simpa using hdi 2 (Or.inr rfl)
    have hy2 : m.2.2.1 ≤ ENNReal.ofReal (lam ^ (-(ε / 2)) * Real.sqrt z) :=
      not_lt.1 fun h => n3 k hk ⟨hsec, h⟩
    have hyr2 : m.2.2.1.toReal ≤ lam ^ (-(ε / 2)) * Real.sqrt z :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hy2
    have hw : 1 ≤ lam ^ (-2 * ε) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1 (by linarith)
    have huw : lam ^ (-(ε / 2)) * lam ^ (-2 * ε) = lam ^ (-(5 * ε / 2)) := by
      rw [← Real.rpow_add hlam]; congr 1; ring
    have hfin : 5 * lam ^ (-(ε / 2)) * lam ^ (-2 * ε) ≤ lam ^ (-γ) := by
      have e1 : 5 * lam ^ (-(ε / 2)) * lam ^ (-2 * ε) = 5 * lam ^ (-(5 * ε / 2)) := by
        rw [mul_assoc, huw]
      have e2 : lam ^ (-(5 * ε / 2)) * lam ^ (-(5 * ε / 2)) = lam ^ (-(5 * ε)) := by
        rw [← Real.rpow_add hlam]; congr 1; ring
      have e3 : lam ^ (-(5 * ε)) ≤ lam ^ (-γ) :=
        Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by linarith)
      rw [e1]
      calc 5 * lam ^ (-(5 * ε / 2)) ≤ lam ^ (-(5 * ε / 2)) * lam ^ (-(5 * ε / 2)) := by
            gcongr
        _ = _ := e2
        _ ≤ _ := e3
    have hR := shell_real (lam ^ (-(ε / 2))) (lam ^ (-2 * ε)) m.2.2.1.toReal z (by positivity) hw
      hz0 hyr0 hyr1 hyr2
    calc m.2.2.1 * ENNReal.ofReal (1 + m.2.2.2.1 + m.2.2.2.2)
        = ENNReal.ofReal (m.2.2.1.toReal * (1 + m.2.2.2.1 + m.2.2.2.2)) := by
          rw [ENNReal.ofReal_mul hyr0, ← hyeq]
      _ ≤ ENNReal.ofReal (m.2.2.1.toReal * (3 + 2 * (lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ))))) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hyr0)
          linarith
      _ ≤ ENNReal.ofReal (5 * lam ^ (-(ε / 2)) * lam ^ (-2 * ε)) := ENNReal.ofReal_le_ofReal hR
      _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

theorem assembly (μ : Measure Mk) (lam ε γ c G a1 a2 b h : ℝ) (N : ℕ) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) (hε : 0 < ε)
    (hεγ : 5 * ε ≤ γ) (hc : 0 < c) (hG : 0 < G) (hGc : c * lam ^ (0.287 : ℝ) ≤ G)
    (hN : lam⁻¹ ≤ lam ^ 2 * 2 ^ N)
    (hs1 : 5 ≤ lam ^ (-(5 * ε / 2))) (hs2 : 1 + 2 / c ≤ lam ^ (-γ))
    (hT1 : μ {m : Mk | ENNReal.ofReal (lam ^ (-1 : ℝ)) < 1 + m.1 + m.2.1 + m.2.2.1} ≤
      ENNReal.ofReal a1)
    (hT2 : μ {m : Mk | ENNReal.ofReal (lam ^ (-(ε / 2))) < 1 + m.1 + m.2.1 + m.2.2.1} ≤
      ENNReal.ofReal a2)
    (hE2 : μ {m : Mk | m.1 ≤ ENNReal.ofReal (lam ^ 2) ∧
      ENNReal.ofReal (lam ^ (1 / 2 : ℝ)) < m.2.2.1} ≤ ENNReal.ofReal b)
    (hS : ∀ k < N, μ {m : Mk | m.1 ≤ ENNReal.ofReal (2 * (lam ^ 2 * 2 ^ k)) ∧
      ENNReal.ofReal (lam ^ (-(ε / 2)) * Real.sqrt (lam ^ 2 * 2 ^ k)) < m.2.2.1} ≤
        ENNReal.ofReal b)
    (hH : ∀ k < N, ∀ i : ℕ, (i = 1 ∨ i = 2) →
      μ {m : Mk | ENNReal.ofReal (lam ^ 2 * 2 ^ k) < m.1 ∧
        m.1 ≤ ENNReal.ofReal (2 * (lam ^ 2 * 2 ^ k)) ∧
        1 + lam ^ (-2 * ε) * (lam ^ 2 * 2 ^ k) ^ (-(1 / 2 : ℝ)) <
          (if i = 1 then m.2.2.2.1 else m.2.2.2.2)} ≤ ENNReal.ofReal h)
    (hD : μ {m : Mk | G⁻¹ < m.2.2.2.1 ∨ G⁻¹ < m.2.2.2.2} = 0) :
    μ {m : Mk | ENNReal.ofReal (lam ^ (-γ)) <
        m.2.2.1 * ENNReal.ofReal (1 + m.2.2.2.1 + m.2.2.2.2)} ≤
      ENNReal.ofReal a1 + ENNReal.ofReal a2 + ENNReal.ofReal b +
        N * (ENNReal.ofReal b + ENNReal.ofReal h + ENNReal.ofReal h) := by
  set A0 := {m : Mk | ENNReal.ofReal (lam ^ (-1 : ℝ)) < 1 + m.1 + m.2.1 + m.2.2.1}
  set A1 := {m : Mk | ENNReal.ofReal (lam ^ (-(ε / 2))) < 1 + m.1 + m.2.1 + m.2.2.1}
  set A2 := {m : Mk | m.1 ≤ ENNReal.ofReal (lam ^ 2) ∧
      ENNReal.ofReal (lam ^ (1 / 2 : ℝ)) < m.2.2.1}
  set Sk : ℕ → Set Mk := fun k => {m : Mk | m.1 ≤ ENNReal.ofReal (2 * (lam ^ 2 * 2 ^ k)) ∧
      ENNReal.ofReal (lam ^ (-(ε / 2)) * Real.sqrt (lam ^ 2 * 2 ^ k)) < m.2.2.1}
  set Hk : ℕ → ℕ → Set Mk := fun k i => {m : Mk | ENNReal.ofReal (lam ^ 2 * 2 ^ k) < m.1 ∧
        m.1 ≤ ENNReal.ofReal (2 * (lam ^ 2 * 2 ^ k)) ∧
        1 + lam ^ (-2 * ε) * (lam ^ 2 * 2 ^ k) ^ (-(1 / 2 : ℝ)) <
          (if i = 1 then m.2.2.2.1 else m.2.2.2.2)}
  set D0 := {m : Mk | G⁻¹ < m.2.2.2.1 ∨ G⁻¹ < m.2.2.2.2}
  have hsub : {m : Mk | ENNReal.ofReal (lam ^ (-γ)) <
        m.2.2.1 * ENNReal.ofReal (1 + m.2.2.2.1 + m.2.2.2.2)} ⊆
      A0 ∪ A1 ∪ A2 ∪ (⋃ k ∈ Finset.range N, (Sk k ∪ Hk k 1 ∪ Hk k 2)) ∪ D0 := by
    intro m hm
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, not_or, not_exists] at hnot
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h5⟩ := hnot
    refine det lam ε γ c G N hlam hlam1 hε hεγ hc hG hGc hN hs1 hs2 m h0 h1 h2
      (fun k hk => (h3 k hk).1.1) ?_ h5 hm
    intro k hk i hi
    rcases hi with rfl | rfl
    · exact (h3 k hk).1.2
    · exact (h3 k hk).2
  calc μ _ ≤ μ (A0 ∪ A1 ∪ A2 ∪ (⋃ k ∈ Finset.range N, (Sk k ∪ Hk k 1 ∪ Hk k 2)) ∪ D0) :=
        measure_mono hsub
    _ ≤ μ (A0 ∪ A1 ∪ A2 ∪ (⋃ k ∈ Finset.range N, (Sk k ∪ Hk k 1 ∪ Hk k 2))) + μ D0 :=
        measure_union_le _ _
    _ ≤ μ (A0 ∪ A1 ∪ A2) + μ (⋃ k ∈ Finset.range N, (Sk k ∪ Hk k 1 ∪ Hk k 2)) + μ D0 := by
        gcongr; exact measure_union_le _ _
    _ ≤ (μ A0 + μ A1 + μ A2) + (∑ k ∈ Finset.range N, μ (Sk k ∪ Hk k 1 ∪ Hk k 2)) + μ D0 := by
        gcongr
        · exact (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
        · exact measure_biUnion_finset_le _ _
    _ ≤ _ := by
        have hA : μ A0 + μ A1 + μ A2 ≤ ENNReal.ofReal a1 + ENNReal.ofReal a2 +
            ENNReal.ofReal b := by gcongr
        have hU : ∑ k ∈ Finset.range N, μ (Sk k ∪ Hk k 1 ∪ Hk k 2) ≤
            N * (ENNReal.ofReal b + ENNReal.ofReal h + ENNReal.ofReal h) := by
          calc ∑ k ∈ Finset.range N, μ (Sk k ∪ Hk k 1 ∪ Hk k 2)
              ≤ ∑ k ∈ Finset.range N, (ENNReal.ofReal b + ENNReal.ofReal h + ENNReal.ofReal h) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have h0 := hS k (Finset.mem_range.1 hk)
                have h1 := hH k (Finset.mem_range.1 hk) 1 (Or.inl rfl)
                have h2 := hH k (Finset.mem_range.1 hk) 2 (Or.inr rfl)
                calc μ (Sk k ∪ Hk k 1 ∪ Hk k 2) ≤ μ (Sk k ∪ Hk k 1) + μ (Hk k 2) :=
                      measure_union_le _ _
                  _ ≤ (μ (Sk k) + μ (Hk k 1)) + μ (Hk k 2) := by
                      gcongr; exact measure_union_le _ _
                  _ ≤ _ := by gcongr
            _ = _ := by simp [mul_add]
        rw [hD, add_zero]
        exact add_le_add hA hU

theorem exists_small (a K : ℝ) (ha : 0 < a) :
    ∃ l0 : ℝ, 0 < l0 ∧ l0 ≤ 1 ∧ ∀ x : ℝ, 0 < x → x ≤ l0 → K ≤ x ^ (-a) := by
  set B := max K 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB0 : 0 < B := by linarith
  refine ⟨B ^ (-(1 / a)), by positivity, ?_, fun x hx hxl => ?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos hB1 (by
      have : 0 < 1 / a := by positivity
      linarith)
  · have h1 : (B ^ (-(1 / a))) ^ (-a) ≤ x ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos hx hxl (by linarith)
    have h2 : (B ^ (-(1 / a))) ^ (-a) = B := by
      rw [← Real.rpow_mul hB0.le]
      have : -(1 / a) * -a = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [h2] at h1
    exact (le_max_left K 1).trans h1

theorem exists_N (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ N : ℕ, lam⁻¹ ≤ lam ^ 2 * 2 ^ N ∧ (∀ k < N, lam ^ 2 * 2 ^ k < lam⁻¹) ∧
      (N : ℝ) ≤ 2 * (lam⁻¹) ^ 3 := by
  have hex : ∃ n : ℕ, lam⁻¹ ≤ lam ^ 2 * 2 ^ n := by
    refine ⟨⌈(lam⁻¹) ^ 3⌉₊, ?_⟩
    have h1 : (lam⁻¹) ^ 3 ≤ (⌈(lam⁻¹) ^ 3⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(lam⁻¹) ^ 3⌉₊ : ℝ) < 2 ^ ⌈(lam⁻¹) ^ 3⌉₊ := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : lam⁻¹ = lam ^ 2 * (lam⁻¹) ^ 3 := by field_simp
    calc lam⁻¹ = lam ^ 2 * (lam⁻¹) ^ 3 := h3
      _ ≤ lam ^ 2 * 2 ^ ⌈(lam⁻¹) ^ 3⌉₊ := by gcongr; exact h1.trans h2.le
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk => lt_of_not_ge (Nat.find_min hex hk), ?_⟩
  have hle : Nat.find hex ≤ ⌈(lam⁻¹) ^ 3⌉₊ := by
    apply Nat.find_min'
    have h1 : (lam⁻¹) ^ 3 ≤ (⌈(lam⁻¹) ^ 3⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(lam⁻¹) ^ 3⌉₊ : ℝ) < 2 ^ ⌈(lam⁻¹) ^ 3⌉₊ := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : lam⁻¹ = lam ^ 2 * (lam⁻¹) ^ 3 := by field_simp
    calc lam⁻¹ = lam ^ 2 * (lam⁻¹) ^ 3 := h3
      _ ≤ lam ^ 2 * 2 ^ ⌈(lam⁻¹) ^ 3⌉₊ := by gcongr; exact h1.trans h2.le
  have h1 : (1 : ℝ) ≤ (lam⁻¹) ^ 3 := one_le_pow₀ (one_le_inv₀ hlam |>.2 hlam1)
  have h2 : (⌈(lam⁻¹) ^ 3⌉₊ : ℝ) ≤ (lam⁻¹) ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  calc (Nat.find hex : ℝ) ≤ (⌈(lam⁻¹) ^ 3⌉₊ : ℝ) := by exact_mod_cast hle
    _ ≤ _ := by linarith

theorem entryS0_tendsto : Tendsto entryS0 atTop atTop := by
  refine tendsto_atTop_mono (fun L => ?_) tendsto_log_rangeCount
  rw [entryS0_eq]
  nlinarith [sq_nonneg (Real.log (rangeCount L) + 1 / 2)]

theorem final_real (lam P Ca Cb Kb Kh a1 a2 b h : ℝ) (N : ℕ) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hb0 : 0 ≤ b) (hh0 : 0 ≤ h) (hKb : 0 ≤ Kb) (hKh : 0 ≤ Kh) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (h1 : a1 ≤ Ca * lam ^ (P + 3)) (h2 : a2 ≤ Cb * lam ^ (P + 3))
    (h3 : b ≤ Kb * lam ^ (P + 3)) (h4 : h ≤ Kh * lam ^ (P + 3))
    (hN : (N : ℝ) ≤ 2 * (lam⁻¹) ^ 3) :
    a1 + a2 + b + N * (b + h + h) ≤ ((Ca + Cb + Kb) + 2 * (Kb + 2 * Kh)) * lam ^ P := by
  have hp : lam ^ (P + 3) = lam ^ P * lam ^ 3 := by
    rw [Real.rpow_add hlam]
    norm_num
  have hP0 : 0 ≤ lam ^ P := by positivity
  have hl3 : lam ^ 3 ≤ 1 := pow_le_one₀ hlam.le hlam1
  have hinv : (lam⁻¹) ^ 3 * lam ^ 3 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hlam.ne']; simp
  have hX : b + h + h ≤ (Kb + 2 * Kh) * lam ^ (P + 3) := by linarith
  have hX0 : 0 ≤ b + h + h := by linarith
  calc a1 + a2 + b + N * (b + h + h)
      ≤ (Ca + Cb + Kb) * lam ^ (P + 3) + (2 * (lam⁻¹) ^ 3) * ((Kb + 2 * Kh) * lam ^ (P + 3)) := by
        have : (N : ℝ) * (b + h + h) ≤ (2 * (lam⁻¹) ^ 3) * ((Kb + 2 * Kh) * lam ^ (P + 3)) :=
          mul_le_mul hN hX hX0 (by positivity)
        linarith
    _ = (Ca + Cb + Kb) * lam ^ P * lam ^ 3 + 2 * (Kb + 2 * Kh) * lam ^ P * ((lam⁻¹) ^ 3 * lam ^ 3) := by
        rw [hp]; ring
    _ ≤ (Ca + Cb + Kb) * lam ^ P * 1 + 2 * (Kb + 2 * Kh) * lam ^ P * 1 := by
        rw [hinv]
        gcongr
    _ = _ := by ring

theorem eta_rpow (e : ℝ≥0∞) (lam : ℝ) (hlam1 : lam ≤ 1) (he : e ≤ ENNReal.ofReal lam) :
    (1 + e) ^ (1 / 2 : ℝ) ≤ 2 := by
  have h1 : 1 + e ≤ 2 := by
    calc 1 + e ≤ 1 + ENNReal.ofReal lam := by gcongr
      _ ≤ 1 + 1 := by gcongr; exact ENNReal.ofReal_le_one.2 hlam1
      _ = 2 := by norm_num
  calc (1 + e) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
    _ ≤ 2 ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := ENNReal.rpow_one 2

theorem core (L : ℕ) (β : ℝ≥0) (γ P ε M c Ca Cb C₁ Cs : ℝ) (j : ℕ) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 10) (h5ε : 5 * ε ≤ γ) (hjε : P + 3 ≤ ε * (j : ℝ) / 2) (hc : 0 < c) (hCa : 0 < Ca) (hCb : 0 < Cb)
    (hCs : 0 < Cs) (hlam : 0 < flowLambda L β) (hlam1 : flowLambda L β ≤ 1)
    (hs1 : 5 ≤ flowLambda L β ^ (-(5 * ε / 2))) (hs2 : 1 + 2 / c ≤ flowLambda L β ^ (-γ))
    (hG : 0 < flowG L β) (hGc : c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β)
    (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β)
    (hB : zetaReal L β ≤ M ^ 2 * (flowG L β * chiReal L β) ^ 2)
    (hη : eta1 L β ≤ ENNReal.ofReal (flowLambda L β))
    (hT1 : pairMeasure L β {m : Mk | ENNReal.ofReal (flowLambda L β ^ (-1 : ℝ)) <
      1 + m.1 + m.2.1 + m.2.2.1} ≤ ENNReal.ofReal (Ca * flowLambda L β ^ (P + 3)))
    (hT2 : pairMeasure L β {m : Mk | ENNReal.ofReal (flowLambda L β ^ (-(ε / 2))) <
      1 + m.1 + m.2.1 + m.2.2.1} ≤ ENNReal.ofReal (Cb * flowLambda L β ^ (P + 3)))
    (HC' : ∀ R : ℝ, 0 ≤ R → pairE L β (fun A C =>
      if (min A.encard C.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then mergeRate L A C ^ j else 0) ≤
        ENNReal.ofReal (C₁ * R ^ ((j : ℝ) / 2)) * (1 + eta1 L β) ^ (1 / 2 : ℝ))
    (HS : ∀ i : ℕ, (i = 1 ∨ i = 2) → ∀ z : ℝ, flowLambda L β ^ 2 ≤ z → z ≤ (flowLambda L β)⁻¹ →
      pairMeasure L β {mk : Mk | ENNReal.ofReal z < mk.1 ∧ mk.1 ≤ ENNReal.ofReal (2 * z) ∧
        1 + flowLambda L β ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) <
          (if i = 1 then mk.2.2.2.1 else mk.2.2.2.2)} ≤
        ENNReal.ofReal (Cs * flowLambda L β ^ (P + 3 + 1)) * ENNReal.ofReal ((flowG L β)⁻¹))
    (hD : pairMeasure L β {mk : Mk | (flowG L β)⁻¹ < mk.2.2.2.1 ∨ (flowG L β)⁻¹ < mk.2.2.2.2} =
      0) :
    pairE L β (fun A C => if ENNReal.ofReal (flowLambda L β ^ (-γ)) <
      mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) *
        ENNReal.ofReal (1 + finLift (attachRate L β 1) A + finLift (attachRate L β 2) A)
      then 1 else 0) ≤
      ENNReal.ofReal (((Ca + Cb + 2 * max C₁ 0 * (2 * M ^ 2) ^ ((j : ℝ) / 2)) +
        2 * ((2 * max C₁ 0 * (2 * M ^ 2) ^ ((j : ℝ) / 2)) + 2 * (Cs / c)) + 1) *
          flowLambda L β ^ P) := by
  set lam := flowLambda L β with hlam_def
  set G := flowG L β with hG_def
  set C₁' := max C₁ 0 with hC₁'
  set Kb := 2 * C₁' * (2 * M ^ 2) ^ ((j : ℝ) / 2) with hKb
  set Kh := Cs / c with hKh
  obtain ⟨N, hN1, hN2, hN3⟩ := Auxiliary1014.exists_N lam hlam hlam1
  have hη' := Auxiliary1014.eta_rpow (eta1 L β) lam hlam1 hη
  have hpair : ∀ R : ℝ, 0 ≤ R → pairE L β (fun A C =>
      if (min A.encard C.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then mergeRate L A C ^ j else 0) ≤
      ENNReal.ofReal (C₁' * R ^ ((j : ℝ) / 2)) * (1 + eta1 L β) ^ (1 / 2 : ℝ) := by
    intro R hR
    refine (HC' R hR).trans ?_
    gcongr
    exact le_max_left _ _
  have hGχ : 0 < G * chiReal L β := mul_pos hG hχ
  have hq0 : 0 ≤ 2 * M ^ 2 * lam ^ ε := by positivity
  have hlamε : lam ≤ lam ^ ε := by
    calc lam = lam ^ (1 : ℝ) := (Real.rpow_one lam).symm
      _ ≤ lam ^ ε := Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by linarith)
  have hE2 := Auxiliary1014.small_marks L β j C₁' M (le_max_right _ _) hpair hG hχ hζ hB hη'
    (lam ^ 2) (lam ^ (1 / 2 : ℝ)) (2 * M ^ 2 * lam ^ ε) (by positivity) (by positivity) (by
      have e : (lam ^ (1 / 2 : ℝ)) ^ 2 = lam := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; norm_num
      rw [e]
      have : lam ^ 2 * M ^ 2 = (lam * lam) * M ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg M, mul_nonneg hlam.le (sq_nonneg M)])
  have hS : ∀ k < N, pairMeasure L β {m : Mk | m.1 ≤ ENNReal.ofReal (2 * (lam ^ 2 * 2 ^ k)) ∧
      ENNReal.ofReal (lam ^ (-(ε / 2)) * Real.sqrt (lam ^ 2 * 2 ^ k)) < m.2.2.1} ≤
        ENNReal.ofReal (2 * C₁' * (2 * M ^ 2 * lam ^ ε) ^ ((j : ℝ) / 2)) := by
    intro k hk
    have hz0 : 0 < lam ^ 2 * 2 ^ k := by positivity
    refine Auxiliary1014.small_marks L β j C₁' M (le_max_right _ _) hpair hG hχ hζ hB hη'
      (2 * (lam ^ 2 * 2 ^ k)) (lam ^ (-(ε / 2)) * Real.sqrt (lam ^ 2 * 2 ^ k))
      (2 * M ^ 2 * lam ^ ε) (by positivity) (mul_pos (by positivity) (Real.sqrt_pos.2 hz0)) ?_
    have e1 : (lam ^ (-(ε / 2))) ^ 2 = lam ^ (-ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; congr 1; push_cast; ring
    have e2 : lam ^ (-ε) * lam ^ ε = 1 := by
      rw [← Real.rpow_add hlam]; simp
    rw [mul_pow, e1, Real.sq_sqrt hz0.le]
    refine le_of_eq ?_
    calc 2 * (lam ^ 2 * 2 ^ k) * M ^ 2 = 2 * M ^ 2 * (lam ^ 2 * 2 ^ k) * (lam ^ (-ε) * lam ^ ε) := by
          rw [e2]; ring
      _ = 2 * M ^ 2 * lam ^ ε * (lam ^ (-ε) * (lam ^ 2 * 2 ^ k)) := by ring
  have hH : ∀ k < N, ∀ i : ℕ, (i = 1 ∨ i = 2) →
      pairMeasure L β {m : Mk | ENNReal.ofReal (lam ^ 2 * 2 ^ k) < m.1 ∧
        m.1 ≤ ENNReal.ofReal (2 * (lam ^ 2 * 2 ^ k)) ∧
        1 + lam ^ (-2 * ε) * (lam ^ 2 * 2 ^ k) ^ (-(1 / 2 : ℝ)) <
          (if i = 1 then m.2.2.2.1 else m.2.2.2.2)} ≤
        ENNReal.ofReal (Cs * lam ^ (P + 3 + 1) * G⁻¹) := by
    intro k hk i hi
    have hz2 : lam ^ 2 * 2 ^ k ≤ lam⁻¹ := (hN2 k hk).le
    have hz1 : lam ^ 2 ≤ lam ^ 2 * 2 ^ k :=
      le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by norm_num))
    calc _ ≤ ENNReal.ofReal (Cs * lam ^ (P + 3 + 1)) * ENNReal.ofReal G⁻¹ :=
          HS i hi _ hz1 hz2
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have hass := Auxiliary1014.assembly (pairMeasure L β) lam ε γ c G (Ca * lam ^ (P + 3))
    (Cb * lam ^ (P + 3)) (2 * C₁' * (2 * M ^ 2 * lam ^ ε) ^ ((j : ℝ) / 2))
    (Cs * lam ^ (P + 3 + 1) * G⁻¹) N hlam hlam1 hε h5ε hc hG hGc hN1 hs1 hs2 hT1 hT2 hE2 hS hH hD
  have hBad : MeasurableSet {m : Mk | ENNReal.ofReal (lam ^ (-γ)) <
      m.2.2.1 * ENNReal.ofReal (1 + m.2.2.2.1 + m.2.2.2.2)} :=
    measurableSet_lt measurable_const
      (Measurable.mul (by fun_prop) (Measurable.ennreal_ofReal (by fun_prop)))
  have hEq := pairMeasure_apply L β _ hBad
  have hb0 : 0 ≤ 2 * C₁' * (2 * M ^ 2 * lam ^ ε) ^ ((j : ℝ) / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (by positivity)
  have hh0 : 0 ≤ Cs * lam ^ (P + 3 + 1) * G⁻¹ := by positivity
  have hC₁'0 : 0 ≤ C₁' := le_max_right _ _
  have h3 : 2 * C₁' * (2 * M ^ 2 * lam ^ ε) ^ ((j : ℝ) / 2) ≤ Kb * lam ^ (P + 3) := by
    have e : (2 * M ^ 2 * lam ^ ε) ^ ((j : ℝ) / 2) =
        (2 * M ^ 2) ^ ((j : ℝ) / 2) * lam ^ (ε * ((j : ℝ) / 2)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hlam.le]
    have hle : lam ^ (ε * ((j : ℝ) / 2)) ≤ lam ^ (P + 3) :=
      Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by linarith [hjε])
    rw [e]
    calc 2 * C₁' * ((2 * M ^ 2) ^ ((j : ℝ) / 2) * lam ^ (ε * ((j : ℝ) / 2)))
        ≤ 2 * C₁' * ((2 * M ^ 2) ^ ((j : ℝ) / 2) * lam ^ (P + 3)) := by gcongr
      _ = Kb * lam ^ (P + 3) := by rw [hKb]; ring
  have h4 : Cs * lam ^ (P + 3 + 1) * G⁻¹ ≤ Kh * lam ^ (P + 3) := by
    have h12 : lam ≤ lam ^ (0.287 : ℝ) := by
      calc lam = lam ^ (1 : ℝ) := (Real.rpow_one lam).symm
        _ ≤ lam ^ (0.287 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by norm_num)
    have h13 : lam ≤ G / c := h12.trans ((le_div_iff₀ hc).2 (by linarith))
    have h14 : lam * G⁻¹ ≤ c⁻¹ := by
      calc lam * G⁻¹ ≤ (G / c) * G⁻¹ := by gcongr
        _ = c⁻¹ := by field_simp
    have e : lam ^ (P + 3 + 1) = lam ^ (P + 3) * lam := by
      rw [Real.rpow_add hlam, Real.rpow_one]
    calc Cs * lam ^ (P + 3 + 1) * G⁻¹ = Cs * lam ^ (P + 3) * (lam * G⁻¹) := by rw [e]; ring
      _ ≤ Cs * lam ^ (P + 3) * c⁻¹ := by gcongr
      _ = Kh * lam ^ (P + 3) := by rw [hKh]; ring
  have hfin := Auxiliary1014.final_real lam P (Ca) (Cb) Kb Kh (Ca * lam ^ (P + 3)) (Cb * lam ^ (P + 3))
    (2 * C₁' * (2 * M ^ 2 * lam ^ ε) ^ ((j : ℝ) / 2)) (Cs * lam ^ (P + 3 + 1) * G⁻¹) N hlam hlam1
    hb0 hh0 (by positivity) (by positivity) hCa.le hCb.le le_rfl le_rfl h3 h4 hN3
  have hKb0 : 0 ≤ Kb := by positivity
  have hconv : ENNReal.ofReal (Ca * lam ^ (P + 3)) + ENNReal.ofReal (Cb * lam ^ (P + 3)) +
      ENNReal.ofReal (2 * C₁' * (2 * M ^ 2 * lam ^ ε) ^ ((j : ℝ) / 2)) +
      (N : ℝ≥0∞) * (ENNReal.ofReal (2 * C₁' * (2 * M ^ 2 * lam ^ ε) ^ ((j : ℝ) / 2)) +
        ENNReal.ofReal (Cs * lam ^ (P + 3 + 1) * G⁻¹) +
        ENNReal.ofReal (Cs * lam ^ (P + 3 + 1) * G⁻¹)) =
      ENNReal.ofReal (Ca * lam ^ (P + 3) + Cb * lam ^ (P + 3) +
        2 * C₁' * (2 * M ^ 2 * lam ^ ε) ^ ((j : ℝ) / 2) +
        N * (2 * C₁' * (2 * M ^ 2 * lam ^ ε) ^ ((j : ℝ) / 2) + Cs * lam ^ (P + 3 + 1) * G⁻¹ +
          Cs * lam ^ (P + 3 + 1) * G⁻¹)) := by
    have ha1 : 0 ≤ Ca * lam ^ (P + 3) := by positivity
    have ha2 : 0 ≤ Cb * lam ^ (P + 3) := by positivity
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) hb0, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_add (add_nonneg hb0 hh0) hh0,
      ENNReal.ofReal_add hb0 hh0, ENNReal.ofReal_natCast]
  have hite : (fun A C => ({m : Mk | ENNReal.ofReal (lam ^ (-γ)) <
      m.2.2.1 * ENNReal.ofReal (1 + m.2.2.2.1 + m.2.2.2.2)}).indicator (1 : Mk → ℝ≥0∞)
        (Auxiliary1014.phi L β A C)) = fun A C => if ENNReal.ofReal (lam ^ (-γ)) <
      mergeRate L A C / ENNReal.ofReal (G * chiReal L β) *
        ENNReal.ofReal (1 + finLift (attachRate L β 1) A + finLift (attachRate L β 2) A)
      then 1 else 0 := by
    funext A C
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Auxiliary1014.phi, Pi.one_apply]
    rfl
  rw [← hite, ← hEq]
  calc _ ≤ _ := hass
    _ = _ := hconv
    _ ≤ ENNReal.ofReal (((Ca + Cb + Kb) + 2 * (Kb + 2 * Kh)) * lam ^ P) :=
        ENNReal.ofReal_le_ofReal hfin
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ lam ^ P := by positivity
        nlinarith

end Auxiliary1014

open Auxiliary1014 in
theorem normalized_attachment_pair_row_tail_of_inputs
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
    (h_pair_small_cluster_contact_moment : ∀ (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
        ∀ R : ℝ, 0 ≤ R →
          pair (fun A C => if (min A.encard C.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then
            mergeRate L A C ^ j else 0) ≤
            ENNReal.ofReal (C₁ * R ^ ((j : ℝ) / 2)) * (1 + eta1 L β) ^ (1 / 2 : ℝ))
    (h_attachment_rate_volume_shell_tail : ∀ (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (P : ℝ) (hP : 0 < P)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let D (m : ℕ) := finLift (attachRate L β m)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            volumeBiased L β (fun A => if ENNReal.ofReal z < Z A ∧
                Z A ≤ ENNReal.ofReal (2 * z) ∧
                1 + lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) < D m A then 1 else 0) ≤
              ENNReal.ofReal (C * lam ^ P))
    (h_attachment_row_marginal_and_loss_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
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
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P)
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
          E (fun A C => if ENNReal.ofReal (lam ^ (-γ)) < Y A C * ENNReal.ofReal (Dstar A)
              then 1 else 0) ≤ ENNReal.ofReal (C * lam ^ P) := by
  have hγ' : 0 < min γ (1 / 2) := lt_min hγ (by norm_num)
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = min γ (1 / 2) / 5 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε_def]; positivity
  have hε1 : ε ≤ 1 / 10 := by
    rw [hε_def]; have := min_le_right γ (1 / 2); linarith
  have h5ε : 5 * ε ≤ γ := by
    rw [hε_def]; have := min_le_left γ (1 / 2); linarith
  obtain ⟨j, hj_def⟩ : ∃ j : ℕ, j = ⌈2 * (P + 3) / ε⌉₊ + 1 := ⟨_, rfl⟩
  have hj : 1 ≤ j := by omega
  have hjε : P + 3 ≤ ε * (j : ℝ) / 2 := by
    have h0 : 2 * (P + 3) / ε ≤ (⌈2 * (P + 3) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hjr : (j : ℝ) = (⌈2 * (P + 3) / ε⌉₊ : ℝ) + 1 := by rw [hj_def]; push_cast; ring
    rw [div_le_iff₀ hε] at h0
    rw [hjr]; nlinarith
  obtain ⟨c, hc, Ct, hCt, Lw, hLw1, HW⟩ :=
    Auxiliary1014.window_facts h_stopped_scale_window δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Ca, hCa, La, HA⟩ := Auxiliary1014.tail_Xi h_pivotal_pair_all_power_tail δ M c₀ K K' hc₀ hc₀₁ hδ
    1 (P + 3) one_pos (by positivity)
  obtain ⟨Cb, hCb, Lb, HB⟩ := Auxiliary1014.tail_Xi h_pivotal_pair_all_power_tail δ M c₀ K K' hc₀ hc₀₁ hδ
    (ε / 2) (P + 3) (by positivity) (by positivity)
  obtain ⟨C₁, Lc, HC⟩ := h_pair_small_cluster_contact_moment j hj δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cs, hCs, Ls, HS⟩ := Auxiliary1014.shell_marks h_attachment_rate_volume_shell_tail
    h_attachment_row_marginal_and_loss_bounds δ M c₀ K K' hc₀ hc₀₁ hδ ε hε hε1 (P + 3 + 1)
    (by positivity)
  obtain ⟨Ld, HD⟩ := Auxiliary1014.marks_D_null h_attachment_row_marginal_and_loss_bounds δ M c₀ K K' hc₀
    hc₀₁ hδ
  obtain ⟨l1, hl1, hl11, Hl1⟩ := Auxiliary1014.exists_small (5 * ε / 2) 5 (by positivity)
  obtain ⟨l2, hl2, hl21, Hl2⟩ := Auxiliary1014.exists_small γ (1 + 2 / c) hγ
  have hl0 : 0 < min l1 l2 := lt_min hl1 hl2
  obtain ⟨Le, HE⟩ : ∃ Le : ℕ, ∀ L : ℕ, Le ≤ L → Ct / min l1 l2 ≤ entryS0 L :=
    eventually_atTop.1 (Auxiliary1014.entryS0_tendsto.eventually_ge_atTop _)
  set C₁' := max C₁ 0 with hC₁'
  set Kb := 2 * C₁' * (2 * M ^ 2) ^ ((j : ℝ) / 2) with hKb
  set Kh := Cs / c with hKh
  refine ⟨(Ca + Cb + Kb) + 2 * (Kb + 2 * Kh) + 1, ?_, max (max (max (max (max (max Lw La) Lb) Lc) Ls) Ld) Le,
    fun L hL T hEH β hβ h1 h2 => ?_⟩
  · have : 0 ≤ Kb := by positivity
    have : 0 < Kh := by positivity
    positivity
  simp only [max_le_iff] at hL
  obtain ⟨⟨⟨⟨⟨⟨hLw', hLa⟩, hLb⟩, hLc⟩, hLs⟩, hLd⟩, hLe⟩ := hL
  have hL1 : 1 ≤ L := hLw1.trans hLw'
  suffices key : pairE L β (fun A C => if ENNReal.ofReal (flowLambda L β ^ (-γ)) <
      mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) *
        ENNReal.ofReal (1 + finLift (attachRate L β 1) A + finLift (attachRate L β 2) A)
      then 1 else 0) ≤
      ENNReal.ofReal (((Ca + Cb + Kb) + 2 * (Kb + 2 * Kh) + 1) * flowLambda L β ^ P) from key
  obtain ⟨hM2, hlam, hs0lam, hG, hGc, hχ, hζ, hB, hη⟩ := HW L hLw' T hEH β hβ h1 h2
  set lam := flowLambda L β with hlam_def
  set G := flowG L β with hG_def
  have hs0 : 0 < entryS0 L := by
    have := one_le_entryR hL1
    unfold entryS0; positivity
  have hlam_le : lam ≤ min l1 l2 := by
    have h0 := HE L hLe
    have h3 : 0 < Ct / min l1 l2 := by positivity
    by_contra hcon
    have hcon := lt_of_not_ge hcon
    have : Ct < entryS0 L * lam :=
      calc Ct = (Ct / min l1 l2) * min l1 l2 := by field_simp
        _ < (Ct / min l1 l2) * lam := mul_lt_mul_of_pos_left hcon h3
        _ ≤ entryS0 L * lam := mul_le_mul_of_nonneg_right h0 hlam.le
    linarith
  have hlam1 : lam ≤ 1 := hlam_le.trans ((min_le_left _ _).trans hl11)
  have hs1 := Hl1 lam hlam (hlam_le.trans (min_le_left _ _))
  have hs2 := Hl2 lam hlam (hlam_le.trans (min_le_right _ _))
  exact Auxiliary1014.core L β γ P ε M c Ca Cb C₁ Cs j hε hε1 h5ε hjε hc hCa hCb hCs hlam hlam1 hs1 hs2 hG hGc
    hχ hζ hB hη (HA L hLa T hEH β hβ h1 h2) (HB L hLb T hEH β hβ h1 h2)
    (HC L hLc T hEH β hβ h1 h2)
    (fun i hi z hz1 hz2 => HS L hLs T hEH β hβ h1 h2 i hi z hz1 hz2) (HD L hLd T hEH β hβ h1 h2 hG)

end Z6
