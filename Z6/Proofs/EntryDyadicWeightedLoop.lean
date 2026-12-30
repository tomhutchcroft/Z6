module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8

/-!
# Weighted loop bound from two dyadic decompositions

Conditional on `entry_dyadic_positive_pieces`.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

namespace Auxiliary524

/-- Geometric sums with ratio at least two. -/
theorem geom_le (q : ℝ) (hq : 2 ≤ q) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), q ^ n ≤ 2 * q ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h0 : 0 < q ^ N := by positivity
    have : q ^ (N + 1) = q ^ N * q := pow_succ q N
    nlinarith

/-- The real kernel of one dyadic pair. -/
noncomputable def hh (p u : ℕ) (n k : ℕ) : ℝ :=
  ((2 : ℝ) ^ n) ^ p * (((2 : ℝ) ^ k) ^ u / ((2 : ℝ) ^ k) ^ 3)

theorem hh_nonneg (p u n k : ℕ) : 0 ≤ hh p u n k := by
  unfold hh; positivity

/-- The inner sum over `n ≤ k`. -/
theorem inner_sum (p u : ℕ) (hp : 1 ≤ p) (k : ℕ) :
    ∑ n ∈ Finset.range (k + 1), hh p u n k ≤ 2 * ((2 : ℝ) ^ k) ^ (p + u) / ((2 : ℝ) ^ k) ^ 3 := by
  unfold hh
  rw [← Finset.sum_mul]
  have hq : (2 : ℝ) ≤ 2 ^ p := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  have h1 : ∑ n ∈ Finset.range (k + 1), ((2 : ℝ) ^ n) ^ p ≤ 2 * ((2 : ℝ) ^ k) ^ p := by
    have := geom_le ((2 : ℝ) ^ p) hq k
    simpa [← pow_mul, mul_comm] using this
  have h3 : 0 < ((2 : ℝ) ^ k) ^ 3 := by positivity
  have h2 : 0 ≤ ((2 : ℝ) ^ k) ^ u / ((2 : ℝ) ^ k) ^ 3 := by positivity
  calc _ ≤ (2 * ((2 : ℝ) ^ k) ^ p) * (((2 : ℝ) ^ k) ^ u / ((2 : ℝ) ^ k) ^ 3) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by rw [pow_add]; ring

/-- The triangle sum. -/
theorem tri_sum (p u : ℕ) (hp : 1 ≤ p) (hE : 4 ≤ p + u) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (k + 1), hh p u n k ≤
      4 * ((2 : ℝ) ^ N) ^ (p + u - 3) := by
  have hq : (2 : ℝ) ≤ 2 ^ (p + u - 3) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (p + u - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hk : ∀ k, ∑ n ∈ Finset.range (k + 1), hh p u n k ≤ 2 * ((2 : ℝ) ^ (p + u - 3)) ^ k := by
    intro k
    refine (inner_sum p u hp k).trans (le_of_eq ?_)
    have h3 : 0 < ((2 : ℝ) ^ k) ^ 3 := by positivity
    have : ((2 : ℝ) ^ k) ^ (p + u) = ((2 : ℝ) ^ k) ^ (p + u - 3) * ((2 : ℝ) ^ k) ^ 3 := by
      rw [← pow_add]; congr 1; omega
    have e : ((2 : ℝ) ^ k) ^ (p + u - 3) = ((2 : ℝ) ^ (p + u - 3)) ^ k := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [this, e]
    field_simp
  calc _ ≤ ∑ k ∈ Finset.range (N + 1), 2 * ((2 : ℝ) ^ (p + u - 3)) ^ k :=
        Finset.sum_le_sum fun k _ => hk k
    _ = 2 * ∑ k ∈ Finset.range (N + 1), ((2 : ℝ) ^ (p + u - 3)) ^ k := by rw [Finset.mul_sum]
    _ ≤ 2 * (2 * ((2 : ℝ) ^ (p + u - 3)) ^ N) := by
        gcongr; exact geom_le _ hq N
    _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm N]; ring

theorem sum_ite_le (f : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N) :
    ∑ n ∈ Finset.range (N + 1), (if n ≤ k then f n else 0) = ∑ n ∈ Finset.range (k + 1), f n := by
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_ite_lt_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (N k : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (if n < k then f n else 0) ≤ ∑ n ∈ Finset.range (k + 1), f n := by
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hf i)
  intro n
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The full pair sum over a square. -/
theorem square_sum (p1 u1 p2 u2 : ℕ) (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) (hE1 : 4 ≤ p1 + u1)
    (hE2 : p1 + u1 = p2 + u2) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      (if n ≤ k then hh p1 u1 n k else hh p2 u2 k n) ≤ 8 * ((2 : ℝ) ^ N) ^ (p1 + u1 - 3) := by
  have hg : ∀ n k, (if n ≤ k then hh p1 u1 n k else hh p2 u2 k n) =
      (if n ≤ k then hh p1 u1 n k else 0) + (if k < n then hh p2 u2 k n else 0) := by
    intro n k
    by_cases h : n ≤ k
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h]
  simp_rw [hg, Finset.sum_add_distrib]
  have h1 : ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      (if n ≤ k then hh p1 u1 n k else 0) ≤ 4 * ((2 : ℝ) ^ N) ^ (p1 + u1 - 3) := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) (tri_sum p1 u1 hp1 hE1 N)
    refine Finset.sum_congr rfl fun k hk => ?_
    exact sum_ite_le (fun n => hh p1 u1 n k) N k
      (by simpa [Nat.lt_succ_iff] using hk)
  have h2 : ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      (if k < n then hh p2 u2 k n else 0) ≤ 4 * ((2 : ℝ) ^ N) ^ (p1 + u1 - 3) := by
    rw [hE2]
    refine le_trans ?_ (tri_sum p2 u2 hp2 (by omega) N)
    refine Finset.sum_le_sum fun n hn => ?_
    exact sum_ite_lt_le (fun k => hh p2 u2 k n) (fun k => hh_nonneg _ _ _ _) N n
  linarith

/-- Finite sums over pairs of admissible dyadic indices. -/
theorem finset_pairs (p1 u1 p2 u2 : ℕ) (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) (hE1 : 4 ≤ p1 + u1)
    (hE2 : p1 + u1 = p2 + u2) (x : ℝ) (hx : 0 ≤ x) (F : Finset (ℕ × ℕ))
    (hF : ∀ pr ∈ F, (2 : ℝ) ^ pr.1 ≤ x ∧ (2 : ℝ) ^ pr.2 ≤ x) :
    ∑ pr ∈ F, (if pr.1 ≤ pr.2 then hh p1 u1 pr.1 pr.2 else hh p2 u2 pr.2 pr.1) ≤
      8 * x ^ (p1 + u1 - 3) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty]; positivity
  obtain ⟨pr0, hpr0, hsup⟩ := Finset.exists_mem_eq_sup F hne (fun pr => max pr.1 pr.2)
  set N := F.sup (fun pr => max pr.1 pr.2) with hN
  have hNx : (2 : ℝ) ^ N ≤ x := by
    rw [hsup]
    rcases max_choice pr0.1 pr0.2 with h | h
    · rw [h]; exact (hF pr0 hpr0).1
    · rw [h]; exact (hF pr0 hpr0).2
  have hsub : F ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
    intro pr hpr
    have : max pr.1 pr.2 ≤ N := Finset.le_sup (f := fun pr => max pr.1 pr.2) hpr
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  calc _ ≤ ∑ pr ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (if pr.1 ≤ pr.2 then hh p1 u1 pr.1 pr.2 else hh p2 u2 pr.2 pr.1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun pr _ _ => ?_
        split_ifs <;> exact hh_nonneg _ _ _ _
    _ = ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        (if n ≤ k then hh p1 u1 n k else hh p2 u2 k n) := Finset.sum_product _ _ _
    _ ≤ 8 * ((2 : ℝ) ^ N) ^ (p1 + u1 - 3) := square_sum p1 u1 p2 u2 hp1 hp2 hE1 hE2 N
    _ ≤ 8 * x ^ (p1 + u1 - 3) := by gcongr

/-- Product of two positive decompositions against a weight vanishing on the atoms. -/
theorem core {X : Type*} (S : ℕ → Prop) (w f g A B : X → ℝ≥0∞) (P Q : ℕ → X → ℝ≥0∞)
    (T : ℕ → ℕ → ℝ≥0∞)
    (hf : ∀ z, f z ≤ A z + ∑' n : {n : ℕ // S n}, P n z)
    (hg : ∀ z, g z ≤ B z + ∑' n : {n : ℕ // S n}, Q n z)
    (hA : ∀ z, w z * A z = 0) (hB : ∀ z, w z * B z = 0)
    (hT : ∀ n k, S n → S k → ∑' z, w z * P n z * Q k z ≤ T n k) :
    ∑' z, w z * f z * g z ≤ ∑' n : {n : ℕ // S n}, ∑' k : {n : ℕ // S n}, T n k := by
  have step1 : ∀ z, w z * f z * g z ≤
      ∑' n : {n : ℕ // S n}, ∑' k : {n : ℕ // S n}, w z * P n z * Q k z := by
    intro z
    have e0 : w z * (A z + ∑' n : {n : ℕ // S n}, P n z) = w z * ∑' n : {n : ℕ // S n}, P n z := by
      rw [mul_add, hA z, zero_add]
    have e00 : w z * (∑' n : {n : ℕ // S n}, P n z) * B z = 0 := by
      rw [mul_right_comm, hB z, zero_mul]
    calc w z * f z * g z
        ≤ w z * (A z + ∑' n : {n : ℕ // S n}, P n z) * (B z + ∑' n : {n : ℕ // S n}, Q n z) := by
          gcongr
          · exact hf z
          · exact hg z
      _ = w z * (∑' n : {n : ℕ // S n}, P n z) * (∑' n : {n : ℕ // S n}, Q n z) := by
          rw [e0, mul_add, e00, zero_add]
      _ = _ := by
          have e1 : w z * (∑' n : {n : ℕ // S n}, P n z) = ∑' n : {n : ℕ // S n}, w z * P n z :=
            ENNReal.tsum_mul_left.symm
          rw [e1, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun n => ?_
          rw [← ENNReal.tsum_mul_left]
  calc ∑' z, w z * f z * g z
      ≤ ∑' z, ∑' n : {n : ℕ // S n}, ∑' k : {n : ℕ // S n}, w z * P n z * Q k z :=
        tsum_le_tsum step1
    _ = ∑' n : {n : ℕ // S n}, ∑' k : {n : ℕ // S n}, ∑' z, w z * P n z * Q k z := by
        rw [tsum_comm]
        refine tsum_congr fun n => ?_
        rw [tsum_comm]
    _ ≤ _ := tsum_le_tsum fun n => tsum_le_tsum fun k => hT n k n.2 k.2

theorem entryQJ_nonneg {L : ℕ} (hL : 1 ≤ L) : 0 ≤ entryQJ L := by
  unfold entryQJ
  refine tsum_nonneg fun x => mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) ?_
  rw [interaction_eq_ite]
  split_ifs
  · exact (entryJ_pos hL).le
  · exact le_rfl

end Auxiliary524

theorem entry_dyadic_weighted_loop_of_inputs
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
    (c C₀ : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀)
    (a b r s m : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 3) (hs : 1 ≤ s) (hs' : s ≤ 3)
    (hm : 1 ≤ m) (hm' : m ≤ 2) (horder : 3 < r + s + m) :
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
    (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
      (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
        ENNReal.ofReal (C * entryJ L * entryQJ L ^ m * χ ^ (r + s + m - 3)) := by
  obtain ⟨C1, hC1, H1⟩ := h_entry_dyadic_positive_pieces c C₀ hc hC₀ a r hr hr'
  obtain ⟨C2, hC2, H2⟩ := h_entry_dyadic_positive_pieces c C₀ hc hC₀ b s hs hs'
  refine ⟨8 * C1 * C2, by positivity, ?_⟩
  intro L hL β hβ J τ χ atom convPow hγ
  have h1 := H1 L hL β hβ hγ
  have h2 := H2 L hL β hβ hγ
  obtain ⟨P, hP1, hP2⟩ := h1
  obtain ⟨Q, hQ1, hQ2⟩ := h2
  have hj : 0 < entryJ L := entryJ_pos hL
  have hq : 0 ≤ entryQJ L := Auxiliary524.entryQJ_nonneg hL
  set w : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) with hw
  have hw0 : w 0 = 0 := by
    simp only [hw]
    have : latticeEuclid (0 : Fin 6 → ℤ) = 0 := by
      ext i; simp [latticeEuclid]
    rw [this, norm_zero, zero_pow (by omega), ENNReal.ofReal_zero]
  have hA : ∀ (t : ℕ) (z : Fin 6 → ℤ), w z * (if t = 0 then atom z else 0) = 0 := by
    intro t z
    by_cases hz : z = 0
    · subst hz; rw [hw0, zero_mul]
    · simp [atom, hz]
  set K : ℝ := C1 * C2 * entryJ L * entryQJ L ^ m with hK
  have hK0 : 0 ≤ K := by positivity
  let g : ℕ → ℕ → ℝ := fun n k =>
    if n ≤ k then Auxiliary524.hh (r + m) s n k else Auxiliary524.hh (s + m) r k n
  have hg0 : ∀ n k, 0 ≤ g n k := by
    intro n k; simp only [g]; split_ifs <;> exact Auxiliary524.hh_nonneg _ _ _ _
  have hT : ∀ n k : ℕ, (2 : ℝ) ^ n ≤ χ → (2 : ℝ) ^ k ≤ χ →
      ∑' z, w z * P n z * Q k z ≤ ENNReal.ofReal (K * g n k) := by
    intro n k hn hk
    obtain ⟨hPs, hPi, hPm⟩ := hP2 n hn
    obtain ⟨hQs, hQi, hQm⟩ := hQ2 k hk
    have hPm' := hPm m hm hm'
    have hQm' := hQm m hm hm'
    by_cases hnk : n ≤ k
    · have hgn : g n k = Auxiliary524.hh (r + m) s n k := by simp [g, hnk]
      rw [hgn]
      calc ∑' z, w z * P n z * Q k z ≤ (∑' z, w z * P n z) * ⨆ z, Q k z := by
            rw [← ENNReal.tsum_mul_right]
            exact tsum_le_tsum fun z => mul_le_mul_right (le_iSup (fun z => Q k z) z) _
        _ ≤ ENNReal.ofReal (C1 * ((2 : ℝ) ^ n) ^ r * (entryQJ L * (2 : ℝ) ^ n) ^ m) *
            ENNReal.ofReal (C2 * entryJ L * ((2 : ℝ) ^ k) ^ s / ((2 : ℝ) ^ k) ^ 3) :=
            mul_le_mul' hPm' hQi
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            simp only [hK, Auxiliary524.hh]
            field_simp
            ring
    · have hkn : k < n := not_le.mp hnk
      have hgn : g n k = Auxiliary524.hh (s + m) r k n := by simp [g, hnk]
      rw [hgn]
      calc ∑' z, w z * P n z * Q k z = ∑' z, w z * Q k z * P n z := by
            refine tsum_congr fun z => ?_; rw [mul_right_comm]
        _ ≤ (∑' z, w z * Q k z) * ⨆ z, P n z := by
            rw [← ENNReal.tsum_mul_right]
            exact tsum_le_tsum fun z => mul_le_mul_right (le_iSup (fun z => P n z) z) _
        _ ≤ ENNReal.ofReal (C2 * ((2 : ℝ) ^ k) ^ s * (entryQJ L * (2 : ℝ) ^ k) ^ m) *
            ENNReal.ofReal (C1 * entryJ L * ((2 : ℝ) ^ n) ^ r / ((2 : ℝ) ^ n) ^ 3) :=
            mul_le_mul' hQm' hPi
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            simp only [hK, Auxiliary524.hh]
            field_simp
            ring
  have hcore := Auxiliary524.core (fun n => (2 : ℝ) ^ n ≤ χ) w
    (fun z => (convPow J a ⋆ᵣ₊ convPow τ r) z) (fun z => (convPow J b ⋆ᵣ₊ convPow τ s) z)
    (fun z => if a = 0 then atom z else 0) (fun z => if b = 0 then atom z else 0) P Q
    (fun n k => ENNReal.ofReal (K * g n k)) hP1 hQ1 (hA a) (hA b) hT
  refine hcore.trans ?_
  have hprod : ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, ∑' k : {n : ℕ // (2 : ℝ) ^ n ≤ χ},
      ENNReal.ofReal (K * g n k) =
      ∑' pr : {n : ℕ // (2 : ℝ) ^ n ≤ χ} × {n : ℕ // (2 : ℝ) ^ n ≤ χ},
        ENNReal.ofReal (K * g pr.1 pr.2) :=
    (tsum_prod' (f := fun pr : {n : ℕ // (2 : ℝ) ^ n ≤ χ} × {n : ℕ // (2 : ℝ) ^ n ≤ χ} =>
      ENNReal.ofReal (K * g pr.1 pr.2))).symm
  rw [hprod]
  refine CompleteLattice.summable.tsum_le_of_sum_le fun I => ?_
  by_cases hχ : 0 ≤ χ
  · rw [← ENNReal.ofReal_sum_of_nonneg fun pr _ => mul_nonneg hK0 (hg0 _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hinj : Set.InjOn (fun pr : {n : ℕ // (2 : ℝ) ^ n ≤ χ} × {n : ℕ // (2 : ℝ) ^ n ≤ χ} =>
        ((pr.1 : ℕ), (pr.2 : ℕ))) (I : Set _) := by
      intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext (Subtype.ext hxy.1) (Subtype.ext hxy.2)
    have hfin := Auxiliary524.finset_pairs (r + m) s (s + m) r (by omega) (by omega) (by omega) (by omega)
      χ hχ (I.image fun pr => ((pr.1 : ℕ), (pr.2 : ℕ)))
      (by
        intro pr hpr
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hpr
        exact ⟨y.1.2, y.2.2⟩)
    rw [Finset.sum_image hinj] at hfin
    have hE : r + m + s - 3 = r + s + m - 3 := by omega
    rw [hE] at hfin
    calc ∑ pr ∈ I, K * g pr.1 pr.2 = K * ∑ pr ∈ I, g pr.1 pr.2 := by rw [Finset.mul_sum]
      _ ≤ K * (8 * χ ^ (r + s + m - 3)) := mul_le_mul_of_nonneg_left hfin hK0
      _ = _ := by rw [hK]; ring
  · have : I = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun pr _ => hχ ?_
      exact le_trans (by positivity) pr.1.2
    simp [this]

end Z6
