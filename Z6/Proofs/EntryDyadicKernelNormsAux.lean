module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

namespace Auxiliary525

variable {X : Type*}

theorem tsum_sub_range (g : ℕ → ℝ≥0∞) (M : ℕ) (S : ℕ → Prop) (hS : ∀ n, S n ↔ n < M) :
    ∑' n : {n : ℕ // S n}, g n = ∑ n ∈ Finset.range M, g n := by
  have h : ∀ n, S n ↔ n ∈ Finset.range M := fun n => by simp [hS]
  calc ∑' n : {n : ℕ // S n}, g n = ∑' n : {n : ℕ // n ∈ Finset.range M}, g n :=
        (Equiv.tsum_eq (Equiv.subtypeEquivRight h) (fun x => g x.1))
    _ = _ := Finset.tsum_subtype (Finset.range M) g

theorem exists_M (χ : ℝ) : ∃ M : ℕ, (∀ n : ℕ, (2 : ℝ) ^ n ≤ χ ↔ n < M) ∧
    (0 < M → (2 : ℝ) ^ (M - 1) ≤ χ ∧ 1 ≤ χ ∧ (M : ℝ) ≤ 1 + 2 * Real.log χ) := by
  by_cases h : 1 ≤ χ
  · have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hl0 : 0 < Real.log 2 := by linarith
    have hlχ : 0 ≤ Real.log χ := Real.log_nonneg h
    have hχ0 : 0 < χ := by linarith
    set t : ℝ := Real.log χ / Real.log 2 with ht
    have ht0 : 0 ≤ t := div_nonneg hlχ hl0.le
    have hiff : ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ ↔ n ≤ ⌊t⌋₊ := by
      intro n
      rw [Nat.le_floor_iff ht0, Real.pow_le_iff_le_log (by norm_num) hχ0, ht,
        le_div_iff₀ hl0]
    refine ⟨⌊t⌋₊ + 1, fun n => ?_, fun _ => ?_⟩
    · rw [hiff]; omega
    · refine ⟨?_, h, ?_⟩
      · simpa using (hiff ⌊t⌋₊).2 le_rfl
      · have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
        have h2 : t ≤ 2 * Real.log χ := by
          rw [ht, div_le_iff₀ hl0]; nlinarith
        push_cast; linarith
  · refine ⟨0, fun n => ?_, fun h0 => absurd h0 (lt_irrefl 0)⟩
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    constructor
    · intro h2; exact absurd (lt_of_lt_of_le (not_le.mp h) (by linarith)) (not_lt.mpr h2)
    · intro h2; omega

theorem geom_le_div (q : ℝ) (hq : 1 < q) (M : ℕ) :
    ∑ i ∈ Finset.range M, q ^ i ≤ q ^ M / (q - 1) := by
  rw [geom_sum_eq hq.ne']
  have : 0 < q - 1 := by linarith
  exact div_le_div_of_nonneg_right (by linarith) this.le

/-- Finite Minkowski over the scales. -/
theorem mink_fin (P : ℕ → X → ℝ≥0∞) (s : Finset X) (m : ℕ) :
    (∑ z ∈ s, (∑ n ∈ Finset.range m, P n z) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
      ∑ n ∈ Finset.range m, (∑ z ∈ s, P n z ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    calc _ ≤ (∑ z ∈ s, (∑ n ∈ Finset.range m, P n z) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) +
          (∑ z ∈ s, P m z ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
          ENNReal.Lp_add_le s (fun z => ∑ n ∈ Finset.range m, P n z) (fun z => P m z)
            (by norm_num)
      _ ≤ _ := by gcongr

/-- Minkowski for the counting-measure `L⁴` norm of a finite sum of pieces. -/
theorem mink_tsum (K : X → ℝ≥0∞) (P : ℕ → X → ℝ≥0∞) (M : ℕ)
    (hK : ∀ z, K z ≤ ∑ n ∈ Finset.range M, P n z) :
    (∑' z, K z ^ 4) ^ (1 / 4 : ℝ) ≤
      ∑ n ∈ Finset.range M, (∑' z, P n z ^ 4) ^ (1 / 4 : ℝ) := by
  set R : ℝ≥0∞ := ∑ n ∈ Finset.range M, (∑' z, P n z ^ 4) ^ (1 / 4 : ℝ) with hR
  have h4 : ∀ x : ℝ≥0∞, x ^ (4 : ℝ) = x ^ 4 := fun x => by
    exact_mod_cast ENNReal.rpow_natCast x 4
  have hfin : ∀ s : Finset X, ∑ z ∈ s, K z ^ 4 ≤ R ^ (4 : ℝ) := by
    intro s
    have h1 : ∑ z ∈ s, K z ^ 4 ≤ ∑ z ∈ s, (∑ n ∈ Finset.range M, P n z) ^ (4 : ℝ) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [h4]; gcongr; exact hK z
    have h2 := mink_fin P s M
    have h3 : ∑ n ∈ Finset.range M, (∑ z ∈ s, P n z ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ R := by
      refine Finset.sum_le_sum fun n _ => ?_
      gcongr
      simp only [h4]
      exact sum_le_tsum s
    have h5 := h2.trans h3
    calc ∑ z ∈ s, K z ^ 4 ≤ ∑ z ∈ s, (∑ n ∈ Finset.range M, P n z) ^ (4 : ℝ) := h1
      _ = ((∑ z ∈ s, (∑ n ∈ Finset.range M, P n z) ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ R ^ (4 : ℝ) := by gcongr
  have : ∑' z, K z ^ 4 ≤ R ^ (4 : ℝ) := by
    rw [tsum_eq_iSup_sum]
    exact iSup_le hfin
  calc (∑' z, K z ^ 4) ^ (1 / 4 : ℝ) ≤ (R ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by gcongr
    _ = R := by rw [← ENNReal.rpow_mul]; norm_num

/-- Interpolation between mass and height for one piece. -/
theorem piece4 (P : X → ℝ≥0∞) (m s : ℝ) (hm : ∑' z, P z ≤ ENNReal.ofReal m)
    (hs : ⨆ z, P z ≤ ENNReal.ofReal s) (hs0 : 0 ≤ s) (hm0 : 0 ≤ m) :
    (∑' z, P z ^ 4) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal ((s ^ 3 * m) ^ (1 / 4 : ℝ)) := by
  have h1 : ∑' z, P z ^ 4 ≤ ENNReal.ofReal (s ^ 3 * m) := by
    calc ∑' z, P z ^ 4 ≤ ∑' z, (⨆ w, P w) ^ 3 * P z := by
          refine tsum_le_tsum fun z => ?_
          rw [pow_succ]
          gcongr
          exact le_iSup P z
      _ = (⨆ w, P w) ^ 3 * ∑' z, P z := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal s ^ 3 * ENNReal.ofReal m := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_pow hs0, ← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  gcongr

/-- A bound on a triple of integrals. -/
theorem term_le (A B D : X → ℝ≥0∞) (mA sB sD : ℝ≥0∞) (hA : ∑' z, A z ≤ mA)
    (hB : ⨆ z, B z ≤ sB) (hD : ⨆ z, D z ≤ sD) :
    ∑' z, A z * B z * D z ≤ mA * sB * sD := by
  calc ∑' z, A z * B z * D z ≤ ∑' z, A z * sB * sD := by
        refine tsum_le_tsum fun z => ?_
        gcongr
        · exact (le_iSup B z).trans hB
        · exact (le_iSup D z).trans hD
    _ = (∑' z, A z) * sB * sD := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
    _ ≤ _ := by gcongr

theorem key_real (u v : ℝ) (hv : 0 < v) (hvu : v ≤ u) (r k : ℕ) :
    v ^ (r + k) * u ^ r ≤ v ^ r * u ^ (r + k) := by
  have hu : 0 < u := lt_of_lt_of_le hv hvu
  have : v ^ k ≤ u ^ k := pow_le_pow_left₀ hv.le hvu k
  calc v ^ (r + k) * u ^ r = v ^ r * u ^ r * v ^ k := by rw [pow_add]; ring
    _ ≤ v ^ r * u ^ r * u ^ k := by gcongr
    _ = _ := by rw [pow_add]; ring

theorem triple_sum_mul {R : Type*} [CommSemiring R] (f g h : ℕ → R) (M : ℕ) :
    (∑ a ∈ Finset.range M, f a) * (∑ b ∈ Finset.range M, g b) * (∑ c ∈ Finset.range M, h c) =
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M, f a * g b * h c := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

theorem realB (Cp j u v : ℝ) (r k : ℕ) (hk : r + k = 3) (hCp : 0 < Cp) (hj : 0 < j)
    (hv : 0 < v) (hvu : v ≤ u) :
    Cp * v ^ 3 * (Cp * j * u ^ r / u ^ 3) * (Cp * j) ≤ Cp ^ 3 * j ^ 2 * v ^ r := by
  have hu : 0 < u := lt_of_lt_of_le hv hvu
  have key := key_real u v hv hvu r k
  rw [hk] at key
  have hu3 : 0 < u ^ 3 := by positivity
  calc Cp * v ^ 3 * (Cp * j * u ^ r / u ^ 3) * (Cp * j)
      = Cp ^ 3 * j ^ 2 * (v ^ 3 * u ^ r) / u ^ 3 := by ring
    _ ≤ Cp ^ 3 * j ^ 2 * (v ^ r * u ^ 3) / u ^ 3 := by gcongr
    _ = Cp ^ 3 * j ^ 2 * v ^ r := by field_simp

/-- The ordered three-scale triple sum for `K₁ K₃²` and `K₂ K₃²`. -/
theorem triple_bound (K1 K3 : X → ℝ≥0∞) (P1 P3 : ℕ → X → ℝ≥0∞) (M r : ℕ) (hr3 : r ≤ 3)
    (Cp j q : ℝ) (hCp : 0 < Cp) (hj : 0 < j) (hq : 1 < q) (hq3 : q ^ 3 = 2 ^ r)
    (hK1 : ∀ z, K1 z ≤ ∑ n ∈ Finset.range M, P1 n z)
    (hK3 : ∀ z, K3 z ≤ ∑ n ∈ Finset.range M, P3 n z)
    (hm1 : ∀ n < M, ∑' z, P1 n z ≤ ENNReal.ofReal (Cp * ((2 : ℝ) ^ n) ^ r))
    (hs1 : ∀ n < M, ⨆ z, P1 n z ≤
      ENNReal.ofReal (Cp * j * ((2 : ℝ) ^ n) ^ r / ((2 : ℝ) ^ n) ^ 3))
    (hm3 : ∀ n < M, ∑' z, P3 n z ≤ ENNReal.ofReal (Cp * ((2 : ℝ) ^ n) ^ 3))
    (hs3 : ∀ n < M, ⨆ z, P3 n z ≤
      ENNReal.ofReal (Cp * j * ((2 : ℝ) ^ n) ^ 3 / ((2 : ℝ) ^ n) ^ 3)) :
    ∑' z, K1 z * K3 z ^ 2 ≤ ENNReal.ofReal (Cp ^ 3 * j ^ 2 * (q ^ M / (q - 1)) ^ 3) := by
  obtain ⟨k, hk⟩ : ∃ k, r + k = 3 := ⟨3 - r, by omega⟩
  have hs3' : ∀ n < M, ⨆ z, P3 n z ≤ ENNReal.ofReal (Cp * j) := by
    intro n hn
    refine (hs3 n hn).trans (le_of_eq ?_)
    congr 1
    exact mul_div_cancel_right₀ _ (by positivity)
  have hmin : ∀ m a b c : ℕ, 3 * m ≤ a + b + c → (2 : ℝ) ^ (r * m) ≤ q ^ (a + b + c) := by
    intro m a b c h
    calc (2 : ℝ) ^ (r * m) = (2 ^ r) ^ m := by rw [pow_mul]
      _ = (q ^ 3) ^ m := by rw [hq3]
      _ = q ^ (3 * m) := by rw [← pow_mul]
      _ ≤ q ^ (a + b + c) := pow_le_pow_right₀ hq.le h
  have hpow : ∀ n : ℕ, ((2 : ℝ) ^ n) ^ r = (2 : ℝ) ^ (r * n) := fun n => by
    rw [← pow_mul, mul_comm]
  have hterm : ∀ a < M, ∀ b < M, ∀ c < M, ∑' z, P1 a z * P3 b z * P3 c z ≤
      ENNReal.ofReal (Cp ^ 3 * j ^ 2 * q ^ (a + b + c)) := by
    intro a ha b hb c hc
    have hB : ∀ (b' c' : ℕ), b' < M → c' < M → b' ≤ a → 3 * b' ≤ a + b + c →
        ∑' z, P3 b' z * P1 a z * P3 c' z ≤
          ENNReal.ofReal (Cp ^ 3 * j ^ 2 * q ^ (a + b + c)) := by
      intro b' c' hb' hc' hba h3
      refine (term_le _ _ _ _ _ _ (hm3 b' hb') (hs1 a ha) (hs3' c' hc')).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hv : (0 : ℝ) < 2 ^ b' := by positivity
      have hvu : (2 : ℝ) ^ b' ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) hba
      refine (realB Cp j _ _ r k hk hCp hj hv hvu).trans ?_
      rw [hpow]
      gcongr
      exact hmin b' a b c h3
    by_cases h1 : a ≤ b ∧ a ≤ c
    · refine (term_le _ _ _ _ _ _ (hm1 a ha) (hs3' b hb) (hs3' c hc)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : Cp * ((2 : ℝ) ^ a) ^ r * (Cp * j) * (Cp * j) =
          Cp ^ 3 * j ^ 2 * (2 : ℝ) ^ (r * a) := by rw [hpow]; ring
      rw [e]
      gcongr
      exact hmin a a b c (by omega)
    · by_cases h2 : b ≤ a ∧ b ≤ c
      · calc ∑' z, P1 a z * P3 b z * P3 c z = ∑' z, P3 b z * P1 a z * P3 c z :=
              tsum_congr fun z => by rw [mul_comm (P1 a z)]
          _ ≤ _ := hB b c hb hc h2.1 (by omega)
      · have h3 : c ≤ a ∧ c ≤ b := by omega
        calc ∑' z, P1 a z * P3 b z * P3 c z = ∑' z, P3 c z * P1 a z * P3 b z :=
              tsum_congr fun z => by ring
          _ ≤ _ := hB c b hc hb h3.1 (by omega)
  calc ∑' z, K1 z * K3 z ^ 2
      ≤ ∑' z, ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M,
          P1 a z * P3 b z * P3 c z := by
        refine tsum_le_tsum fun z => ?_
        rw [← triple_sum_mul, pow_two, ← mul_assoc]
        exact mul_le_mul' (mul_le_mul' (hK1 z) (hK3 z)) (hK3 z)
    _ = ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M,
          ∑' z, P1 a z * P3 b z * P3 c z := by
        rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    _ ≤ ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M,
          ENNReal.ofReal (Cp ^ 3 * j ^ 2 * q ^ (a + b + c)) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
          Finset.sum_le_sum fun c hc => hterm a (Finset.mem_range.mp ha) b
            (Finset.mem_range.mp hb) c (Finset.mem_range.mp hc)
    _ = ENNReal.ofReal (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M,
          Cp ^ 3 * j ^ 2 * q ^ (a + b + c)) := by
        have hq0 : 0 < q := by linarith
        rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          Finset.sum_nonneg fun c _ => by positivity]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun b _ =>
          Finset.sum_nonneg fun c _ => by positivity]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun c _ => by positivity]
    _ ≤ _ := by
        have hq0 : 0 < q := by linarith
        refine ENNReal.ofReal_le_ofReal ?_
        have hG := geom_le_div q hq M
        have hG0 : 0 ≤ ∑ i ∈ Finset.range M, q ^ i := Finset.sum_nonneg fun i _ => by positivity
        calc ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M,
              Cp ^ 3 * j ^ 2 * q ^ (a + b + c)
            = Cp ^ 3 * j ^ 2 * ((∑ a ∈ Finset.range M, q ^ a) * (∑ b ∈ Finset.range M, q ^ b) *
                (∑ c ∈ Finset.range M, q ^ c)) := by
              rw [triple_sum_mul (fun a => q ^ a) (fun b => q ^ b) (fun c => q ^ c) M,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [pow_add, pow_add]
          _ ≤ Cp ^ 3 * j ^ 2 * ((q ^ M / (q - 1)) * (q ^ M / (q - 1)) * (q ^ M / (q - 1))) := by
              gcongr
          _ = _ := by ring

theorem sup_bound (K : X → ℝ≥0∞) (P : ℕ → X → ℝ≥0∞) (M : ℕ) (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
    (hK : ∀ z, K z ≤ ∑ n ∈ Finset.range M, P n z)
    (hs : ∀ n < M, ⨆ z, P n z ≤ ENNReal.ofReal (B n)) :
    ⨆ z, K z ≤ ENNReal.ofReal (∑ n ∈ Finset.range M, B n) := by
  refine iSup_le fun z => (hK z).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun n _ => hB n]
  exact Finset.sum_le_sum fun n hn => (le_iSup (fun z => P n z) z).trans
    (hs n (Finset.mem_range.mp hn))

theorem ratio_le (n r : ℕ) (hr : r ≤ 2) :
    ((2 : ℝ) ^ n) ^ r / ((2 : ℝ) ^ n) ^ 3 ≤ (1 / 2 : ℝ) ^ n := by
  have hy : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hy0 : (0 : ℝ) < 2 ^ n := by positivity
  calc ((2 : ℝ) ^ n) ^ r / ((2 : ℝ) ^ n) ^ 3 ≤ ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ n) ^ 3 := by
        gcongr
    _ = (1 / 2 : ℝ) ^ n := by
        rw [one_div, inv_pow]; field_simp

theorem exists_root (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : 1 < x) :
    ∃ q : ℝ, 1 < q ∧ q ^ m = x := by
  refine ⟨x ^ (1 / (m : ℝ)), Real.one_lt_rpow hx (by positivity), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have : (m : ℝ) ≠ 0 := by positivity
  rw [one_div, inv_mul_cancel₀ this, Real.rpow_one]

theorem geo_final (q : ℝ) (hq : 1 < q) (r M : ℕ) (hq3 : q ^ 3 = 2 ^ r) (hM : 0 < M) (χ : ℝ)
    (h2 : (2 : ℝ) ^ (M - 1) ≤ χ) :
    (q ^ M / (q - 1)) ^ 3 ≤ 2 ^ r * χ ^ r / (q - 1) ^ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2
  rw [div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc (q ^ (m + 1)) ^ 3 = (q ^ 3) ^ (m + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ = 2 ^ r * (2 ^ m) ^ r := by rw [hq3, ← pow_mul, ← pow_mul, mul_add, mul_one, pow_add, mul_comm m r]; ring
    _ ≤ 2 ^ r * χ ^ r := by gcongr

theorem geo4_final (q : ℝ) (hq : 1 < q) (hq4 : q ^ 4 = 8) (M : ℕ) (hM : 0 < M) (χ : ℝ)
    (h2 : (2 : ℝ) ^ (M - 1) ≤ χ) :
    q ^ M / (q - 1) ≤ q * χ ^ (3 / 4 : ℝ) / (q - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2
  have hχ : 0 ≤ χ := le_trans (by positivity) h2
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  rw [pow_succ, mul_comm]
  gcongr
  have hq0 : 0 ≤ q ^ m := by positivity
  have hr0 : 0 ≤ χ ^ (3 / 4 : ℝ) := Real.rpow_nonneg hχ _
  rw [← pow_le_pow_iff_left₀ hq0 hr0 (by norm_num : (4 : ℕ) ≠ 0)]
  have e1 : (q ^ m) ^ 4 = (2 ^ m) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul, hq4, ← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : (χ ^ (3 / 4 : ℝ)) ^ 4 = χ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hχ]; norm_num
  rw [e1, e2]
  gcongr

theorem l4_real (Cp j q : ℝ) (m : ℕ) (hCp : 0 < Cp) (hj : 0 < j) (hq : 0 < q) (hq4 : q ^ 4 = 8) :
    ((Cp * j) ^ 3 * (Cp * ((2 : ℝ) ^ m) ^ 3)) ^ (1 / 4 : ℝ) = Cp * j ^ (3 / 4 : ℝ) * q ^ m := by
  have hj4 : (j ^ (3 / 4 : ℝ)) ^ 4 = j ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le]; norm_num
  have e : (Cp * j) ^ 3 * (Cp * ((2 : ℝ) ^ m) ^ 3) = (Cp * j ^ (3 / 4 : ℝ) * q ^ m) ^ 4 := by
    have h8 : ((q ^ m) ^ 4) = ((2 : ℝ) ^ m) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul, hq4, ← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [mul_pow, hj4, h8]; ring
  have hw : 0 ≤ Cp * j ^ (3 / 4 : ℝ) * q ^ m := by positivity
  rw [e, ← Real.rpow_natCast, ← Real.rpow_mul hw]; norm_num

theorem l4_bound (K3 : X → ℝ≥0∞) (P3 : ℕ → X → ℝ≥0∞) (M : ℕ) (Cp j q : ℝ) (hCp : 0 < Cp)
    (hj : 0 < j) (hq : 1 < q) (hq4 : q ^ 4 = 8)
    (hK3 : ∀ z, K3 z ≤ ∑ n ∈ Finset.range M, P3 n z)
    (hm3 : ∀ n < M, ∑' z, P3 n z ≤ ENNReal.ofReal (Cp * ((2 : ℝ) ^ n) ^ 3))
    (hs3 : ∀ n < M, ⨆ z, P3 n z ≤ ENNReal.ofReal (Cp * j)) :
    (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (Cp * j ^ (3 / 4 : ℝ) * (q ^ M / (q - 1))) := by
  have hq0 : 0 < q := by linarith
  refine (mink_tsum K3 P3 M hK3).trans ?_
  calc ∑ n ∈ Finset.range M, (∑' z, P3 n z ^ 4) ^ (1 / 4 : ℝ)
      ≤ ∑ n ∈ Finset.range M, ENNReal.ofReal (Cp * j ^ (3 / 4 : ℝ) * q ^ n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn' := Finset.mem_range.mp hn
        refine (piece4 (P3 n) (Cp * ((2 : ℝ) ^ n) ^ 3) (Cp * j) (hm3 n hn') (hs3 n hn')
          (by positivity) (by positivity)).trans (le_of_eq ?_)
        rw [l4_real Cp j q n hCp hj hq0 hq4]
    _ = ENNReal.ofReal (∑ n ∈ Finset.range M, Cp * j ^ (3 / 4 : ℝ) * q ^ n) :=
        (ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (geom_le_div q hq M) (by positivity)

end Auxiliary525

end Z6

end
