module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryDyadicKernelNormsAux

/-!
# Dyadic kernel norms for `K_r = J * (τ convolved r times)`

Conditional on `entry_dyadic_positive_pieces`.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

theorem entry_dyadic_kernel_norms_of_inputs
    (h_entry_dyadic_positive_pieces : ∀ (c C₀ : ℝ), 0 < c → 0 < C₀ →
    ∀ (a r : ℕ), 1 ≤ r → r ≤ 3 →
    ∃ C : ℝ, 0 < C ∧
    ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let χ := chiReal L β
    let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
      | 0 => atom
      | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
    (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
      1 ≤ chiReal L γ → chiReal L γ ≤ χ →
      c ≤ flowG L γ ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
      twoPointMoment L γ 4 ≤ C₀ * (entryQJ L * chiReal L γ) ^ 2 ∧
      (let τγ := twoPoint L γ
       let τγ2 := τγ ⋆ᵣ₊ τγ
       (⨆ z, (J ⋆ᵣ₊ (τγ2 ⋆ᵣ₊ τγ2)) z) ≤
         ENNReal.ofReal (C₀ * entryJ L * chiReal L γ))) →
    (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
        (if a = 0 then atom z else 0) +
          ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
      ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
        let Y := (2 : ℝ) ^ n
        (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Y ^ r) ∧
        (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * entryJ L * Y ^ r / Y ^ 3) ∧
        ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
            ENNReal.ofReal (C * Y ^ r * (entryQJ L * Y) ^ m')))
    (c C₀ : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀) :
    ∃ Cnorm : ℝ, 0 < Cnorm ∧
    ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let χ := chiReal L β
    (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
      1 ≤ chiReal L γ → chiReal L γ ≤ χ →
      c ≤ flowG L γ ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
      twoPointMoment L γ 4 ≤ C₀ * (entryQJ L * chiReal L γ) ^ 2 ∧
      (let τγ := twoPoint L γ
       let τγ2 := τγ ⋆ᵣ₊ τγ
       (⨆ z, (J ⋆ᵣ₊ (τγ2 ⋆ᵣ₊ τγ2)) z) ≤
         ENNReal.ofReal (C₀ * entryJ L * chiReal L γ))) →
    let K1 := J ⋆ᵣ₊ τ
    let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
    let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
    (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (Cnorm * entryJ L) ∧
    (⨆ z, K3 z) ≤ ENNReal.ofReal (Cnorm * entryJ L * (1 + Real.log χ)) ∧
    (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (Cnorm * (entryJ L * χ) ^ (3 / 4 : ℝ)) ∧
    (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ) ∧
    (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * entryJ L ^ 2 * χ ^ 2) := by
  obtain ⟨C1, hC1, H1⟩ := h_entry_dyadic_positive_pieces c C₀ hc hC₀ 1 1 le_rfl (by norm_num)
  obtain ⟨C2, hC2, H2⟩ := h_entry_dyadic_positive_pieces c C₀ hc hC₀ 1 2 (by norm_num) (by norm_num)
  obtain ⟨C3, hC3, H3⟩ := h_entry_dyadic_positive_pieces c C₀ hc hC₀ 1 3 (by norm_num) le_rfl
  obtain ⟨q1, hq1, hq13⟩ := Auxiliary525.exists_root 3 (by norm_num) ((2 : ℝ) ^ 1) (by norm_num)
  obtain ⟨q2, hq2, hq23⟩ := Auxiliary525.exists_root 3 (by norm_num) ((2 : ℝ) ^ 2) (by norm_num)
  obtain ⟨q4, hq4, hq44⟩ := Auxiliary525.exists_root 4 (by norm_num) (8 : ℝ) (by norm_num)
  set Cp : ℝ := C1 + C2 + C3 with hCp
  have hCp0 : 0 < Cp := by positivity
  have hq1' : 0 < q1 - 1 := by linarith
  have hq2' : 0 < q2 - 1 := by linarith
  have hq4' : 0 < q4 - 1 := by linarith
  have hq40 : 0 < q4 := by linarith
  set D1 : ℝ := Cp ^ 3 * 2 ^ 1 / (q1 - 1) ^ 3 with hD1
  set D2 : ℝ := Cp ^ 3 * 2 ^ 2 / (q2 - 1) ^ 3 with hD2
  set D4 : ℝ := Cp * q4 / (q4 - 1) with hD4
  have hD1p : 0 < D1 := by positivity
  have hD2p : 0 < D2 := by positivity
  have hD4p : 0 < D4 := by positivity
  refine ⟨4 * Cp + 2 * Cp + D4 + D1 + D2, by positivity, ?_⟩
  intro L hL β hβ J τ χ hγ K1 K2 K3
  have hj : 0 < entryJ L := entryJ_pos hL
  obtain ⟨P1, hP1a, hP1b⟩ := H1 L hL β hβ hγ
  obtain ⟨P2, hP2a, hP2b⟩ := H2 L hL β hβ hγ
  obtain ⟨P3, hP3a, hP3b⟩ := H3 L hL β hβ hγ
  obtain ⟨M, hS, hM⟩ := Auxiliary525.exists_M χ
  have hK1 : ∀ z, K1 z ≤ ∑ n ∈ Finset.range M, P1 n z := by
    intro z
    refine (hP1a z).trans (le_of_eq ?_)
    simp only [one_ne_zero, ↓reduceIte, zero_add]
    exact Auxiliary525.tsum_sub_range (fun n => P1 n z) M (fun n => (2 : ℝ) ^ n ≤ χ) hS
  have hK2 : ∀ z, K2 z ≤ ∑ n ∈ Finset.range M, P2 n z := by
    intro z
    refine (hP2a z).trans (le_of_eq ?_)
    simp only [one_ne_zero, ↓reduceIte, zero_add]
    exact Auxiliary525.tsum_sub_range (fun n => P2 n z) M (fun n => (2 : ℝ) ^ n ≤ χ) hS
  have hK3 : ∀ z, K3 z ≤ ∑ n ∈ Finset.range M, P3 n z := by
    intro z
    refine (hP3a z).trans (le_of_eq ?_)
    simp only [one_ne_zero, ↓reduceIte, zero_add]
    exact Auxiliary525.tsum_sub_range (fun n => P3 n z) M (fun n => (2 : ℝ) ^ n ≤ χ) hS
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0
    have hz1 : ∀ z, K1 z = 0 := fun z => by simpa using hK1 z
    have hz2 : ∀ z, K2 z = 0 := fun z => by simpa using hK2 z
    have hz3 : ∀ z, K3 z = 0 := fun z => by simpa using hK3 z
    simp [hz1, hz2, hz3]
  obtain ⟨h2M, hχ1, hMlog⟩ := hM hMpos
  have hlog : 0 ≤ Real.log χ := Real.log_nonneg hχ1
  have hχ0 : 0 < χ := by linarith
  have hm1 : ∀ n < M, ∑' z, P1 n z ≤ ENNReal.ofReal (Cp * ((2 : ℝ) ^ n) ^ 1) := by
    intro n hn
    obtain ⟨a, -, -⟩ := hP1b n ((hS n).mpr hn)
    exact a.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith))
  have hs1 : ∀ n < M, ⨆ z, P1 n z ≤
      ENNReal.ofReal (Cp * entryJ L * ((2 : ℝ) ^ n) ^ 1 / ((2 : ℝ) ^ n) ^ 3) := by
    intro n hn
    obtain ⟨-, b, -⟩ := hP1b n ((hS n).mpr hn)
    exact b.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith))
  have hm2 : ∀ n < M, ∑' z, P2 n z ≤ ENNReal.ofReal (Cp * ((2 : ℝ) ^ n) ^ 2) := by
    intro n hn
    obtain ⟨a, -, -⟩ := hP2b n ((hS n).mpr hn)
    exact a.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith))
  have hs2 : ∀ n < M, ⨆ z, P2 n z ≤
      ENNReal.ofReal (Cp * entryJ L * ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ n) ^ 3) := by
    intro n hn
    obtain ⟨-, b, -⟩ := hP2b n ((hS n).mpr hn)
    exact b.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith))
  have hm3 : ∀ n < M, ∑' z, P3 n z ≤ ENNReal.ofReal (Cp * ((2 : ℝ) ^ n) ^ 3) := by
    intro n hn
    obtain ⟨a, -, -⟩ := hP3b n ((hS n).mpr hn)
    exact a.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith))
  have hs3 : ∀ n < M, ⨆ z, P3 n z ≤
      ENNReal.ofReal (Cp * entryJ L * ((2 : ℝ) ^ n) ^ 3 / ((2 : ℝ) ^ n) ^ 3) := by
    intro n hn
    obtain ⟨-, b, -⟩ := hP3b n ((hS n).mpr hn)
    exact b.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith))
  have hs3' : ∀ n < M, ⨆ z, P3 n z ≤ ENNReal.ofReal (Cp * entryJ L) := by
    intro n hn
    refine (hs3 n hn).trans (le_of_eq ?_)
    congr 1
    exact mul_div_cancel_right₀ _ (by positivity)
  -- sup bounds for K1, K2
  have hsup : ∀ (K : (Fin 6 → ℤ) → ℝ≥0∞) (P : ℕ → (Fin 6 → ℤ) → ℝ≥0∞) (r : ℕ), r ≤ 2 →
      (∀ z, K z ≤ ∑ n ∈ Finset.range M, P n z) →
      (∀ n < M, ⨆ z, P n z ≤
        ENNReal.ofReal (Cp * entryJ L * ((2 : ℝ) ^ n) ^ r / ((2 : ℝ) ^ n) ^ 3)) →
      ⨆ z, K z ≤ ENNReal.ofReal (2 * Cp * entryJ L) := by
    intro K P r hr hK hs
    have h := Auxiliary525.sup_bound K P M (fun n => Cp * entryJ L * (1 / 2 : ℝ) ^ n)
      (fun n => by positivity) hK (fun n hn => (hs n hn).trans (ENNReal.ofReal_le_ofReal (by
        calc Cp * entryJ L * ((2 : ℝ) ^ n) ^ r / ((2 : ℝ) ^ n) ^ 3
            = Cp * entryJ L * (((2 : ℝ) ^ n) ^ r / ((2 : ℝ) ^ n) ^ 3) := by ring
          _ ≤ _ := by gcongr; exact Auxiliary525.ratio_le n r hr)))
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Finset.mul_sum]
    have := sum_geometric_two_le M
    calc Cp * entryJ L * ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i ≤ Cp * entryJ L * 2 := by gcongr
      _ = _ := by ring
  have hK1s := hsup K1 P1 1 (by norm_num) hK1 hs1
  have hK2s := hsup K2 P2 2 le_rfl hK2 hs2
  have hK3s := Auxiliary525.sup_bound K3 P3 M (fun _ => Cp * entryJ L) (fun _ => by positivity) hK3 hs3'
  have h4 := Auxiliary525.l4_bound K3 P3 M Cp (entryJ L) q4 hCp0 hj hq4 hq44 hK3 hm3 hs3'
  have h5 := Auxiliary525.triple_bound K1 K3 P1 P3 M 1 (by norm_num) Cp (entryJ L) q1 hCp0 hj hq1
    hq13 hK1 hK3 hm1 hs1 hm3 hs3
  have h6 := Auxiliary525.triple_bound K2 K3 P2 P3 M 2 (by norm_num) Cp (entryJ L) q2 hCp0 hj hq2
    hq23 hK2 hK3 hm2 hs2 hm3 hs3
  have g1 := Auxiliary525.geo_final q1 hq1 1 M hq13 hMpos χ h2M
  have g2 := Auxiliary525.geo_final q2 hq2 2 M hq23 hMpos χ h2M
  have g4 := Auxiliary525.geo4_final q4 hq4 hq44 M hMpos χ h2M
  have hE : 0 ≤ D4 + D1 + D2 := by positivity
  have hX1 : 0 < entryJ L ^ (3 / 4 : ℝ) * χ ^ (3 / 4 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hj _) (Real.rpow_pos_of_pos hχ0 _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (add_le_add hK1s hK2s).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_nonneg hE hj.le
    have := mul_pos hCp0 hj
    linarith
  · refine hK3s.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h0 : 0 ≤ Cp * entryJ L := by positivity
    have h1 := mul_le_mul_of_nonneg_right hMlog h0
    have h2 := mul_nonneg h0 hlog
    have h3 := mul_nonneg hE (mul_nonneg hj.le (add_nonneg zero_le_one hlog))
    linarith
  · refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.mul_rpow hj.le hχ0.le]
    calc Cp * entryJ L ^ (3 / 4 : ℝ) * (q4 ^ M / (q4 - 1))
        ≤ Cp * entryJ L ^ (3 / 4 : ℝ) * (q4 * χ ^ (3 / 4 : ℝ) / (q4 - 1)) := by gcongr
      _ = D4 * (entryJ L ^ (3 / 4 : ℝ) * χ ^ (3 / 4 : ℝ)) := by rw [hD4]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX1.le
        linarith
  · refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
    calc Cp ^ 3 * entryJ L ^ 2 * (q1 ^ M / (q1 - 1)) ^ 3
        ≤ Cp ^ 3 * entryJ L ^ 2 * (2 ^ 1 * χ ^ 1 / (q1 - 1) ^ 3) := by gcongr
      _ = D1 * entryJ L ^ 2 * χ := by rw [hD1]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          hχ0.le
        linarith
  · refine h6.trans (ENNReal.ofReal_le_ofReal ?_)
    calc Cp ^ 3 * entryJ L ^ 2 * (q2 ^ M / (q2 - 1)) ^ 3
        ≤ Cp ^ 3 * entryJ L ^ 2 * (2 ^ 2 * χ ^ 2 / (q2 - 1) ^ 3) := by gcongr
      _ = D2 * entryJ L ^ 2 * χ ^ 2 := by rw [hD2]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (by positivity)
        linarith

end Z6

end
