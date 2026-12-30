module

public import Mathlib
public import Z6.Proofs.ClockFilteredFiniteCoefficientComparisonDSAux8

/-! # Filtered finite coefficients: marks, cycle polynomials and real genuine terms -/

@[expose] public section

open Finset Polynomial Filter Topology
open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Topology

namespace Z6

namespace Auxiliary2574

theorem fiber_sum {m K : ℕ} (π : Fin m → Fin K) :
    ∑ l : Fin K, (univ.filter fun s => (π s).val = l.val).card = m := by
  classical
  have := card_eq_sum_card_fiberwise (f := π) (s := univ) (t := univ) (fun _ _ => mem_univ _)
  simp only [card_univ, Fintype.card_fin] at this
  refine Eq.trans ?_ this.symm
  refine sum_congr rfl fun l _ => ?_
  congr 1

theorem marks_sum {m K : ℕ} (hK : 0 < K) (π : Fin m → Fin K) :
    ∑ l : Fin K, ((if l.val = 0 then 2 else 0) +
      (univ.filter fun s => (π s).val = l.val).card) = 2 + m := by
  rw [sum_add_distrib, fiber_sum, Fintype.sum_eq_single (⟨0, hK⟩ : Fin K) fun l hl => by
    have : l.val ≠ 0 := fun h => hl (Fin.ext h)
    simp [this]]
  simp

theorem prod_marks {m K : ℕ} (hK : 0 < K) (π : Fin m → Fin K) (hπ : ∀ s, (π s).val ≠ 0)
    (g : ℕ → ℝ) :
    ∏ l : Fin K, g ((if l.val = 0 then 2 else 0) +
      (univ.filter fun s => (π s).val = l.val).card) =
      g 2 * ∏ l ∈ univ.erase (⟨0, hK⟩ : Fin K), g ((univ.filter fun s => π s = l).card) := by
  classical
  rw [← mul_prod_erase univ _ (mem_univ (⟨0, hK⟩ : Fin K))]
  congr 1
  · have : (univ.filter fun s => (π s).val = 0) = ∅ := by
      ext s; simp [hπ s]
    simp [this]
  · refine prod_congr rfl fun l hl => ?_
    have hl0 : l.val ≠ 0 := fun h => (mem_erase.1 hl).1 (Fin.ext h)
    simp only [hl0, ite_false, zero_add]
    congr 2

theorem prod_marks0 {K : ℕ} (hK : 0 < K) (π : Fin 0 → Fin K) (g : ℕ → ℝ) (hg0 : g 0 = 1) :
    ∏ l ∈ univ.erase (⟨0, hK⟩ : Fin K), g ((univ.filter fun s => π s = l).card) = 1 := by
  refine prod_eq_one fun l _ => ?_
  simp [hg0]

theorem prod_marks1 {K : ℕ} (hK : 0 < K) (π : Fin 1 → Fin K) (hπ : ∀ s, (π s).val ≠ 0)
    (g : ℕ → ℝ) (hg0 : g 0 = 1) :
    ∏ l ∈ univ.erase (⟨0, hK⟩ : Fin K), g ((univ.filter fun s => π s = l).card) = g 1 := by
  classical
  have hmem : π 0 ∈ univ.erase (⟨0, hK⟩ : Fin K) :=
    mem_erase.2 ⟨fun h => hπ 0 (by rw [h]), mem_univ _⟩
  rw [prod_eq_single_of_mem (π 0) hmem fun l _ hl => by
    have : (univ.filter fun s : Fin 1 => π s = l) = ∅ := by
      ext s; fin_cases s; simp [Ne.symm hl]
    rw [this, card_empty, hg0]]
  have : (univ.filter fun s : Fin 1 => π s = π 0) = univ := by
    ext s; fin_cases s; simp
  rw [this, card_univ, Fintype.card_fin]

theorem prod_marks2 {K : ℕ} (hK : 0 < K) (π : Fin 2 → Fin K) (hπ : ∀ s, (π s).val ≠ 0)
    (g : ℕ → ℝ) (hg0 : g 0 = 1) :
    ∏ l ∈ univ.erase (⟨0, hK⟩ : Fin K), g ((univ.filter fun s => π s = l).card) =
      if π 0 = π 1 then g 2 else g 1 * g 1 := by
  classical
  have hm0 : π 0 ∈ univ.erase (⟨0, hK⟩ : Fin K) :=
    mem_erase.2 ⟨fun h => hπ 0 (by rw [h]), mem_univ _⟩
  have hm1 : π 1 ∈ univ.erase (⟨0, hK⟩ : Fin K) :=
    mem_erase.2 ⟨fun h => hπ 1 (by rw [h]), mem_univ _⟩
  split_ifs with h
  · rw [prod_eq_single_of_mem (π 0) hm0 fun l _ hl => by
      have : (univ.filter fun s : Fin 2 => π s = l) = ∅ := by
        ext s; fin_cases s
        · simp [Ne.symm hl]
        · simp [← h, Ne.symm hl]
      simp [this, hg0]]
    have : (univ.filter fun s : Fin 2 => π s = π 0) = univ := by
      ext s; fin_cases s
      · simp
      · simp [h]
    simp [this]
  · rw [← prod_subset (s₁ := {π 0, π 1}) (fun l hl => by
        rcases mem_insert.1 hl with rfl | hl
        · exact hm0
        · rw [mem_singleton.1 hl]; exact hm1) fun l _ hl => by
        have : (univ.filter fun s : Fin 2 => π s = l) = ∅ := by
          ext s; fin_cases s
          · simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            exact fun h' => hl (by rw [← h']; simp)
          · simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            exact fun h' => hl (by rw [← h']; simp)
        simp [this, hg0]]
    rw [prod_pair h]
    have e0 : (univ.filter fun s : Fin 2 => π s = π 0) = {0} := by
      ext s; fin_cases s
      · simp
      · simp [Ne.symm h]
    have e1 : (univ.filter fun s : Fin 2 => π s = π 1) = {1} := by
      ext s; fin_cases s
      · simp [h]
      · simp
    simp [e0, e1]

/-- The complex polynomial of a member. -/
noncomputable def polyP (n : ℝ) (i j : ℕ) {κ : ℕ} (u : Mem κ) : Polynomial ℂ :=
  (Polynomial.C (scal n i j u.1.d) * polyR n u.1.d u.2).map (algebraMap ℝ ℂ)

theorem polyP_eval_real (n : ℝ) (i j : ℕ) {κ : ℕ} (u : Mem κ) (x : ℝ) :
    (polyP n i j u).eval (x : ℂ) = ((scal n i j u.1.d * (polyR n u.1.d u.2).eval x : ℝ) : ℂ) := by
  unfold polyP
  rw [eval_map, show (x : ℂ) = algebraMap ℝ ℂ x from rfl, eval₂_at_apply]
  simp

theorem polyP_eval (n : ℝ) (i j : ℕ) {κ : ℕ} (u : Mem κ) (z : ℂ) :
    (polyP n i j u).eval z = (scal n i j u.1.d : ℂ) *
      ((1 - (n : ℂ)⁻¹ * z) ^ u.1.d * ∏ l, (-z) ^ (u.2.1 l).val) := by
  unfold polyP polyR
  simp [eval_map, eval₂_finsetProd]

theorem polyP_bound (n : ℝ) (hn : 1 ≤ n) (i j : ℕ) {κ : ℕ} (u : Mem κ) (hd : u.1.d ≤ j)
    (hj : j ≤ 2) (z : ℂ) (hz : z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8)) :
    ‖(polyP n i j u).eval z‖ ≤ 4 := by
  rw [polyP_eval]
  have hz' : ‖z‖ ≤ 3 / 8 := by
    have h1 : ‖z - 1 / 4‖ ≤ 1 / 8 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
    have h2 : ‖z‖ ≤ ‖z - 1 / 4‖ + ‖(1 / 4 : ℂ)‖ := by
      have := norm_add_le (z - 1 / 4) (1 / 4 : ℂ); simpa using this
    have h3 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hs := scal_le n hn i j u.1.d hd
  have hs0 := scal_nonneg n hn0.le i j u.1.d
  have hA : ‖1 - (n : ℂ)⁻¹ * z‖ ≤ 11 / 8 := by
    have h1 : ‖(n : ℂ)⁻¹ * z‖ ≤ 3 / 8 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn0]
      have : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
      calc n⁻¹ * ‖z‖ ≤ 1 * (3 / 8) := mul_le_mul this hz' (norm_nonneg _) zero_le_one
        _ = 3 / 8 := one_mul _
    have := norm_sub_le (1 : ℂ) ((n : ℂ)⁻¹ * z)
    rw [norm_one] at this
    linarith
  have hP : ‖∏ l, (-z) ^ (u.2.1 l).val‖ ≤ 1 := by
    rw [norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => ?_
    rw [norm_pow, norm_neg]
    exact pow_le_one₀ (norm_nonneg _) (by linarith)
  have hD : ‖(1 - (n : ℂ)⁻¹ * z) ^ u.1.d‖ ≤ (11 / 8) ^ 2 := by
    rw [norm_pow]
    calc ‖1 - (n : ℂ)⁻¹ * z‖ ^ u.1.d ≤ (11 / 8) ^ u.1.d := pow_le_pow_left₀ (norm_nonneg _) hA _
      _ ≤ (11 / 8) ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
  calc scal n i j u.1.d * (‖(1 - (n : ℂ)⁻¹ * z) ^ u.1.d‖ * ‖∏ l, (-z) ^ (u.2.1 l).val‖)
      ≤ 2 * ((11 / 8) ^ 2 * 1) := by
        gcongr
    _ ≤ 4 := by norm_num

theorem exposureG_zero (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i₀ : Fin g.n) (a : Fin g.n → ℕ) :
    exposureG L β g i₀ a (fun _ _ _ _ => 0) = 0 := by
  unfold exposureG
  rw [exposureSum_zero]
  simp

/-- The genuine term of a nonnegative real test is the real exposure average. -/
theorem genuine_real (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i₀ : Fin g.n) (a : Fin g.n → ℕ)
    (G : (Fin g.n → Bond → Bool) → (Fin g.m → Site × Site) → ℝ) (hG : ∀ η ℓ, 0 ≤ G η ℓ) :
    Complex.mk
      (exposureG L β g i₀ a (fun η _ ℓ _ => ENNReal.ofReal (Complex.re (G η ℓ : ℂ))) -
        exposureG L β g i₀ a (fun η _ ℓ _ => ENNReal.ofReal (-Complex.re (G η ℓ : ℂ))))
      (exposureG L β g i₀ a (fun η _ ℓ _ => ENNReal.ofReal (Complex.im (G η ℓ : ℂ))) -
        exposureG L β g i₀ a (fun η _ ℓ _ => ENNReal.ofReal (-Complex.im (G η ℓ : ℂ)))) =
      ((exposureG L β g i₀ a (fun η _ ℓ _ => ENNReal.ofReal (G η ℓ)) : ℝ) : ℂ) := by
  have h1 : (fun η (_ : Fin g.n → Finset (Fin 6 → ℤ)) ℓ (_ : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) =>
      ENNReal.ofReal (-Complex.re (G η ℓ : ℂ))) = fun _ _ _ _ => 0 := by
    funext η A ℓ v
    rw [Complex.ofReal_re]
    exact ENNReal.ofReal_of_nonpos (neg_nonpos.2 (hG η ℓ))
  have h2 : (fun η (_ : Fin g.n → Finset (Fin 6 → ℤ)) ℓ (_ : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) =>
      ENNReal.ofReal (Complex.im (G η ℓ : ℂ))) = fun _ _ _ _ => 0 := by
    funext η A ℓ v; simp
  have h3 : (fun η (_ : Fin g.n → Finset (Fin 6 → ℤ)) ℓ (_ : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) =>
      ENNReal.ofReal (-Complex.im (G η ℓ : ℂ))) = fun _ _ _ _ => 0 := by
    funext η A ℓ v; simp
  rw [h1, h2, h3, exposureG_zero]
  apply Complex.ext <;> simp

theorem sum_equivFin {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∑ u ∈ s, f u = ∑ j : Fin s.card, f (s.equivFin.symm j).1 := by
  rw [← Finset.sum_coe_sort s f]
  exact (Equiv.sum_comp s.equivFin.symm (fun x : s => f x.1)).symm

/-- The body of the parity reduction for a fixed constant `Cq`. -/
def EvenSpec (q Cq : ℕ) : Prop :=
    ∀ (n : ℝ), 1 ≤ n → ∀ (i j d k : ℕ), i + j ≤ 2 → d ≤ j →
      1 ≤ k → k ≤ i + d + 1 →
      ∃ terms : Finset ((Fin k → Fin (q + 2)) × Finset (Fin k)), terms.card ≤ Cq ∧
        (∀ a ∈ terms,
          let order := fun l => (a.1 l).val
          let rank := 2 + d + ∑ l, order l
          (∀ l ∉ a.2, order l ≤ q) ∧
          (a.2.Nonempty →
            (∀ l ∈ a.2, order l = q ∨ order l = q + 1) ∧
            (a.2.filter fun l => order l = q + 1).card ≤ 1 ∧
            Even rank ∧ q + 2 ≤ rank ∧ rank ≤ 3 * q + 6 ∧ rank + 2 ≤ clockMaxRank q) ∧
          (a.2 = ∅ → d + ∑ l, order l ≤ 3 * q + 5)) ∧
        ∀ (N gap gap' : Fin k → ℕ), (∀ l, gap l ≤ q) → (∀ l, gap' l ≤ q + 1) →
        (let coeff (l : Fin k) (o : ℕ) := (n ^ o)⁻¹ * (N l).choose o
         let remainder (l : Fin k) (o h : ℕ) (z : ℝ) :=
           (n ^ o)⁻¹ * ∑ E ∈ (Finset.range (N l)).powersetCard o,
             clockTest n z (((Finset.range (N l)).filter fun e =>
               e ∉ E ∧ (E.filter fun e' => e' < e).card = h).card)
         let poly (a : (Fin k → Fin (q + 2)) × Finset (Fin k)) (z : ℝ) :=
           (1 - z / n) ^ d * ∏ l, (-z) ^ (a.1 l).val
         (∀ z : ℝ,
           (1 - z / n) ^ d * ∏ l, clockTest n z (N l) =
             ∑ a ∈ terms, poly a z * ∏ l,
               if l ∈ a.2 then
                 remainder l (a.1 l).val (if (a.1 l).val = q then gap l else gap' l) z
               else coeff l (a.1 l).val) ∧
         ∀ a ∈ terms, a.2 = ∅ → ∀ m ≥ 3 * q + 10, clockFilter m (poly a) = 0)

/-- The premise terms chosen per pattern. -/
noncomputable def TgOf {q Cq : ℕ} (hC : EvenSpec q Cq) (n : ℝ) (hn : 1 ≤ n) (j : ℕ)
    (i d k : ℕ) : Finset ((Fin k → Fin (q + 2)) × Finset (Fin k)) :=
  if h : i + j ≤ 2 ∧ d ≤ j ∧ 1 ≤ k ∧ k ≤ i + d + 1 then
    Classical.choose (hC n hn i j d k h.1 h.2.1 h.2.2.1 h.2.2.2) else ∅

theorem TgOf_card {q Cq : ℕ} (hC : EvenSpec q Cq) (n : ℝ) (hn : 1 ≤ n) (j i d k : ℕ) :
    (TgOf hC n hn j i d k).card ≤ Cq := by
  unfold TgOf
  split_ifs with h
  · exact (Classical.choose_spec (hC n hn i j d k h.1 h.2.1 h.2.2.1 h.2.2.2)).1
  · simp

theorem TgOf_mem {q Cq : ℕ} (hC : EvenSpec q Cq) (n : ℝ) (hn : 1 ≤ n) (j i d k : ℕ)
    (a : (Fin k → Fin (q + 2)) × Finset (Fin k)) (ha : a ∈ TgOf hC n hn j i d k) :
    (a.2.Nonempty → (∀ l ∈ a.2, (a.1 l).val = q ∨ (a.1 l).val = q + 1) ∧
      Even (2 + d + osum a) ∧ q + 2 ≤ 2 + d + osum a ∧ 2 + d + osum a ≤ 3 * q + 6) ∧
    (a.2 = ∅ → d + osum a ≤ 3 * q + 5) := by
  unfold TgOf at ha
  split_ifs at ha with h
  · have hs := (Classical.choose_spec (hC n hn i j d k h.1 h.2.1 h.2.2.1 h.2.2.2)).2.1 a ha
    simp only [osum]
    exact ⟨fun hne => ⟨(hs.2.1 hne).1, (hs.2.1 hne).2.2.1, (hs.2.1 hne).2.2.2.1,
      (hs.2.1 hne).2.2.2.2.1⟩, hs.2.2⟩
  · simp at ha

theorem TgOf_prem {q Cq : ℕ} (hC : EvenSpec q Cq) (n : ℝ) (hn : 1 ≤ n) (hq : 7 ≤ q)
    (i j : ℕ) (hij : i + j ≤ 2) : Prem n q (TgOf hC n hn j) i j where
  q7 := hq
  ord c a ha l hl := (TgOf_mem hC n hn j c.i c.d c.k a ha).1 ⟨l, hl⟩ |>.1 l hl
  ide z c hci hcd N := by
    have hh : c.i + j ≤ 2 ∧ c.d ≤ j ∧ 1 ≤ c.k ∧ c.k ≤ c.i + c.d + 1 := by
      unfold Code.k; omega
    have hs := (Classical.choose_spec (hC n hn c.i j c.d c.k hh.1 hh.2.1 hh.2.2.1
      hh.2.2.2)).2.2 N (fun _ => 0) (fun _ => 0) (fun _ => Nat.zero_le _)
      (fun _ => Nat.zero_le _)
    dsimp only at hs
    simp only [ite_self] at hs
    unfold TgOf
    rw [dite_eq_left hh, hs.1 z]
    refine sum_congr rfl fun a _ => ?_
    rw [polyR_eval]
    rfl

/-- The product of the mark weights of a family cycle. -/
theorem marks_weight {κ : ℕ} (c : Code) (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (hcan : Canon c a) (kk : ℕ) (hkk : 2 * kk = c.total (ordOf a) + 2) (r : ℝ) (g : ℕ → ℝ)
    (hg0 : g 0 = 1) (hg1 : g 1 = r) (hg2 : g 2 = clockMarkWeight 2 r) :
    ∏ l : Fin (2 * kk), g ((if l.val = 0 then 2 else 0) +
      (univ.filter fun s => (c.piv (ordOf a) kk hkk s).val = l.val).card) =
      clockMarkWeight 2 r * vmark ⟨c, a⟩ r := by
  have hK : 0 < 2 * kk := by omega
  rw [prod_marks hK _ (fun s => by have := piv_pos c (ordOf a) kk hkk s; omega), hg2]
  congr 1
  cases c
  · exact (prod_marks0 hK _ g hg0).trans (by simp [vmark, Code.i])
  · exact (prod_marks0 hK _ g hg0).trans (by simp [vmark, Code.i])
  · exact (prod_marks0 hK _ g hg0).trans (by simp [vmark, Code.i])
  · exact (prod_marks1 hK _ (fun s => by have := piv_pos _ (ordOf a) kk hkk s; omega) g
      hg0).trans (by simp [vmark, Code.i, hg1])
  · exact (prod_marks1 hK _ (fun s => by have := piv_pos _ (ordOf a) kk hkk s; omega) g
      hg0).trans (by simp [vmark, Code.i, hg1])
  · exact (prod_marks1 hK _ (fun s => by have := piv_pos _ (ordOf a) kk hkk s; omega) g
      hg0).trans (by simp [vmark, Code.i, hg1])
  · refine (prod_marks2 hK (Code.PVV.piv (ordOf a) kk hkk)
      (fun s => Nat.one_le_iff_ne_zero.mp (piv_pos Code.PVV (ordOf a) kk hkk s)) g hg0).trans ?_
    have hiff : Code.PVV.piv (ordOf a) kk hkk (0 : Fin 2) =
        Code.PVV.piv (ordOf a) kk hkk (1 : Fin 2) ↔
        ordOf a 1 = 0 := by
      rw [Fin.ext_iff]
      simp [Code.piv, Code.off, Code.vb, Code.cut, sum_range_succ]
    simp only [vmark, Code.i, true_and]
    by_cases ho : ordOf a 1 = 0
    · rw [itp ho]; exact (itp (hiff.2 ho)).trans hg2
    · rw [itn ho]; refine (itn (fun h => ho (hiff.1 h))).trans ?_; rw [hg1, sq]
  · refine (prod_marks2 hK (Code.PWV.piv (ordOf a) kk hkk)
      (fun s => Nat.one_le_iff_ne_zero.mp (piv_pos Code.PWV (ordOf a) kk hkk s)) g hg0).trans ?_
    have ho : ordOf a 1 ≠ 0 := hcan rfl
    have hne : Code.PWV.piv (ordOf a) kk hkk (0 : Fin 2) ≠
        Code.PWV.piv (ordOf a) kk hkk (1 : Fin 2) := by
      rw [Ne, Fin.ext_iff]
      simp [Code.piv, Code.off, Code.vb, Code.cut, sum_range_succ]
      omega
    simp only [vmark, Code.i, true_and]
    rw [itn ho]; refine (itn hne).trans ?_; rw [hg1, sq]

/-- The marks of a family cycle are at most two. -/
theorem marks_le_two (c : Code) (o : ℕ → ℕ) (kk : ℕ) (hkk : 2 * kk = c.total o + 2) (l : ℕ) :
    (if l = 0 then 2 else 0) + (univ.filter fun s => (c.piv o kk hkk s).val = l).card < 3 := by
  by_cases hl : l = 0
  · have h0 : (univ.filter fun s => (c.piv o kk hkk s).val = l).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro s _ h
      have := piv_pos c o kk hkk s
      omega
    rw [itp hl, h0]; omega
  · rw [itn hl, zero_add]
    have := (card_le_univ (univ.filter fun s => (c.piv o kk hkk s).val = l)).trans
      (show Fintype.card (Fin c.i) ≤ 2 by rw [Fintype.card_fin]; exact Code.i_le c)
    omega

/-- The tested member closure as the genuine exposure average of its decorated cycle. -/
theorem tested_closure_G (hI : IdentStmt) {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : ℝ) (hn : 0 < clockScale L β) (hx0 : 0 ≤ x)
    (hxn : x ≤ clockScale L β) {κ : ℕ} (c : Code) (a : (Fin c.k → Fin κ) × Finset (Fin c.k))
    (h7 : ∀ l ∈ a.2, 7 ≤ (a.1 l).val) (kk : ℕ) (hkk : 2 * kk = c.total (ordOf a) + 2)
    (pos : Fin a.2.card → Fin (2 * kk)) (hpos : ∀ t, (pos t).val = tposN c a t) (i : ℕ)
    (hi : c.i = i) :
    (zetaReal L β)⁻¹ ^ i * (closureSum L β fun F E b c' N =>
        ENNReal.ofReal (hT (clockScale L β) x i ⟨c, a⟩ F E b c' N)).toReal =
      exposureG L β (ContactGraph.cycle kk) ⟨0, show 0 < 2 * kk by omega⟩
        (fun l => (if l.val = 0 then 2 else 0) +
          (univ.filter fun s => (c.piv (ordOf a) kk hkk s).val = l.val).card)
        (fun η _ ℓ _ => ENNReal.ofReal (∏ t, clockTest (clockScale L β) x
          (pivotalDist (η (pos t)) (ℓ ((finRotate (2 * kk)).symm (pos t))).2
            (ℓ (pos t)).1))) := by
  rw [tested_closure hI hL hβ0 hβ x hn hx0 hxn c a h7 kk hkk pos hpos i hi]
  unfold exposureG exposureUnit
  have hsum := marks_sum (show 0 < 2 * kk by omega) (c.piv (ordOf a) kk hkk)
  have hcyc : (ContactGraph.cycle kk).cyclic = true := rfl
  have hm : (ContactGraph.cycle kk).m = 2 * kk := rfl
  rw [hcyc, ite_eq_left rfl,
    show cycleUnitU L β (ContactGraph.cycle kk).m = cycleUnitU L β (2 * kk) from rfl]
  beta_reduce
  have hz : (((∑ l : Fin (ContactGraph.cycle kk).n, ((if l.val = 0 then 2 else 0) +
      (univ.filter fun s => (c.piv (ordOf a) kk hkk s).val = l.val).card) : ℕ) : ℤ) - 2) =
      (i : ℤ) := by
    rw [show (∑ l : Fin (ContactGraph.cycle kk).n, ((if l.val = 0 then 2 else 0) +
      (univ.filter fun s => (c.piv (ordOf a) kk hkk s).val = l.val).card)) = 2 + c.i from hsum,
      hi]
    push_cast; ring
  rw [hz, zpow_natCast, div_eq_mul_inv, mul_inv, inv_pow]
  ring

theorem beta_pos_of_scale {L : ℕ} {β : ℝ≥0} (h : 1 ≤ clockScale L β) : 0 < β := by
  rcases eq_or_ne β 0 with hb | hb
  · subst hb
    simp [clockScale, switchingFactor] at h
    linarith
  · exact pos_iff_ne_zero.2 hb

/-- The bridge for one admissible clock unit. -/
theorem bridge_core (hI : IdentStmt) (q : ℕ) (hq : IsClockCutOrder q) (Cq : ℕ)
    (hC : EvenSpec q Cq) {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hn1 : 1 ≤ clockScale L β) :
    let n := clockScale L β
    let pairs := ((Finset.range 3) ×ˢ (Finset.range 3)).filter fun ij => ij.1 + ij.2 ≤ 2
    let test (ij : ℕ × ℕ) (z Z : ℝ) (N : ℕ) :=
      clockTest n z N * Z ^ ij.1 * scaledClock n N ^ ij.2 /
        ((ij.1.factorial : ℝ) * (ij.2.factorial : ℝ))
    let data (ij : ℕ × ℕ) (z : ℝ) := clockClosure L β (test ij z)
    let coeff (ij : ℕ × ℕ) (r z : ℝ) := (clockFiniteResolvent n z r).coeff
      (Finsupp.single (0 : Fin 2) ij.1 + Finsupp.single (1 : Fin 2) ij.2)
    ∀ ij ∈ pairs,
    ∃ t : ℕ, t ≤ 8 * Cq ∧
    ∃ k : Fin t → ℕ, (∀ j, q + 2 ≤ 2 * k j ∧ 2 * k j ≤ 3 * q + 6) ∧
    ∃ root : (j : Fin t) → Fin (ContactGraph.cycle (k j)).n, (∀ j, (root j).val = 0) ∧
    ∃ (a : (j : Fin t) → Fin (ContactGraph.cycle (k j)).n → ℕ) (ha : ∀ j l, a j l ≤ 2),
    (∀ j, a j (root j) = 2) ∧ (∀ j, (∑ l, a j l) ≤ 4) ∧
    ∃ (d : Fin t → ℕ) (pos : (j : Fin t) → Fin (d j) ↪ Fin (ContactGraph.cycle (k j)).n),
    (∀ j, 1 ≤ d j ∧ d j ≤ 3) ∧
    (∀ j i, (ContactGraph.cycle (k j)).odd (pos j i) = true ∧ a j (pos j i) = 0) ∧
    (∀ j i e l, (ContactGraph.cycle (k j)).ends e = (pos j i, l) ∨
      (ContactGraph.cycle (k j)).ends e = (l, pos j i) → a j l = 0) ∧
    (∀ j i l, i ≠ l → pos j l ≠ finRotate (2 * k j) (finRotate (2 * k j) (pos j i))) ∧
    ∃ P : Fin t → Polynomial ℂ,
      (∀ j z, z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8) → ‖(P j).eval z‖ ≤ 4) ∧
    let g (j : Fin t) := ContactGraph.cycle (k j)
    let N (j : Fin t) (η : Fin (g j).n → Bond → Bool)
        (ℓ : Fin (g j).m → Site × Site) (i : Fin (d j)) :=
      pivotalDist (η (pos j i)) (ℓ ((finRotate (2 * k j)).symm (pos j i))).2 (ℓ (pos j i)).1
    let F (j : Fin t) (z : ℂ) (η : Fin (g j).n → Bond → Bool)
        (ℓ : Fin (g j).m → Site × Site) :=
      ∏ i, clockTest n z (N j η ℓ i)
    let genuine (j : Fin t) (z : ℂ) :=
      let part (p : ℂ → ℝ) :=
        exposureG L β (g j) (root j) (a j) (fun η _ ℓ _ => ENNReal.ofReal (p (F j z η ℓ)))
      Complex.mk (part Complex.re - part (fun u => -u.re))
        (part Complex.im - part (fun u => -u.im))
    let density (j : Fin t) (z : ℂ) (w : EuclideanSpace ℝ (Fin 6)) :=
      let r := profilePsi w
      let W := ∏ l, clockMarkWeight ⟨a j l, Nat.lt_succ_of_le (ha j l)⟩ r
      ((r ^ (2 * k j) * W : ℝ) : ℂ) * clockRadialKernel z r ^ d j
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ 3 * q + 5 ∧
      (data ij =ᶠ[𝓝 (1 / 4 : ℝ)] fun x : ℝ =>
        Q.eval x + (∑ j, (P j).eval (x : ℂ) * genuine j (x : ℂ)).re) ∧
      ∃ Qm : EuclideanSpace ℝ (Fin 6) → Polynomial ℝ,
        (∀ w, (Qm w).natDegree ≤ 3 * q + 5) ∧
        ∀ w, ∀ x ∈ Set.Ioo (3 / 16 : ℝ) (5 / 16),
          profilePsi w ^ 2 * clockMarkWeight 2 (profilePsi w) * coeff ij (profilePsi w) x =
            (Qm w).eval x + (∑ j, (P j).eval (x : ℂ) * density j (x : ℂ) w).re := by
  intro n pairs test data coeff
  rintro ⟨i, j⟩ hij
  have hij2 : i + j ≤ 2 := (Finset.mem_filter.1 hij).2
  have hβ0 : 0 < β := beta_pos_of_scale hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hq7 : 7 ≤ q := by have := hq.2.1; omega
  set Tg := TgOf hC n hn1 j with hTg
  have hP : Prem n q Tg i j := TgOf_prem hC n hn1 hq7 i j hij2
  have hev : ∀ c : Code, ∀ a ∈ Tg c.i c.d c.k, a.2.Nonempty → Even (c.d + osum a) :=
    fun c a ha hne => by
      have := ((TgOf_mem hC n hn1 j c.i c.d c.k a ha).1 hne).2.1
      rw [add_assoc, Nat.even_add] at this
      exact this.1 even_two
  set Fm := Fam Tg i j with hFm
  let u : Fin Fm.card → Mem (q + 2) := fun j' => (Fm.equivFin.symm j').1
  have hFi := fun j' : Fin Fm.card => Fam_i (u := u j') (Fm.equivFin.symm j').2
  let kOf : Fin Fm.card → ℕ := fun j' => ((u j').1.total (ordOf (u j').2) + 2) / 2
  have hkk : ∀ j', 2 * kOf j' = (u j').1.total (ordOf (u j').2) + 2 := fun j' => by
    have := hev _ _ (hFi j').2.2.1 (hFi j').2.2.2.1
    rw [← total_eq] at this
    obtain ⟨m, hm⟩ := this
    simp only [kOf]; omega
  have hrank : ∀ j', q + 2 ≤ 2 * kOf j' ∧ 2 * kOf j' ≤ 3 * q + 6 := fun j' => by
    have := ((TgOf_mem hC n hn1 j _ _ _ _ (hFi j').2.2.1).1 (hFi j').2.2.2.1).2.2
    rw [hkk, total_eq]; omega
  have h7 : ∀ j', ∀ l ∈ (u j').2.2, 7 ≤ ((u j').2.1 l).val :=
    fun j' l hl => hP.ge7 _ _ (hFi j').2.2.1 l hl
  have hms := fun j' => member_side (u j').1 (u j').2 (h7 j') (kOf j') (hkk j')
  dsimp only at hms
  choose pos hpos hodd hends hrot using hms
  have hpiv0 : ∀ j' s, ((u j').1.piv (ordOf (u j').2) (kOf j') (hkk j') s).val ≠ 0 :=
    fun j' s => by have := piv_pos (u j').1 (ordOf (u j').2) (kOf j') (hkk j') s; omega
  have hfib0 : ∀ j', (univ.filter fun s =>
      ((u j').1.piv (ordOf (u j').2) (kOf j') (hkk j') s).val = 0).card = 0 := fun j' => by
    rw [card_eq_zero]; ext s; simp [hpiv0 j' s]
  refine ⟨Fm.card, ?_, kOf, hrank, fun j' => ⟨0, by have := hkk j'; show 0 < 2 * kOf j'; omega⟩,
    fun _ => rfl, fun j' l => (if l.val = 0 then 2 else 0) + (univ.filter fun s =>
      ((u j').1.piv (ordOf (u j').2) (kOf j') (hkk j') s).val = l.val).card, ?_, ?_, ?_,
    fun j' => (u j').2.2.card, pos, ?_, hodd, hends, fun j' t t' h => hrot j' t t' h,
    fun j' => polyP n i j (u j'), fun j' z hz => polyP_bound n hn1 i j (u j') (hFi j').2.1
      (by omega) z hz, ?_⟩
  · -- the family size
    rw [hFm, Fam, card_sigma]
    calc ∑ c ∈ codesUp i j, ((Tg c.i c.d c.k).filter fun a => a.2.Nonempty ∧ Canon c a).card
        ≤ ∑ _c ∈ codesUp i j, Cq := sum_le_sum fun c _ =>
          (card_filter_le _ _).trans (TgOf_card hC n hn1 j _ _ _)
      _ = (codesUp i j).card * Cq := by rw [sum_const, smul_eq_mul]
      _ ≤ 8 * Cq := by
          gcongr
          exact (card_le_univ _).trans (by decide)
  · intro j' l
    beta_reduce
    by_cases hl : l.val = 0
    · have h0 : (univ.filter fun s =>
          ((u j').1.piv (ordOf (u j').2) (kOf j') (hkk j') s).val = l.val).card = 0 := by
        rw [hl]; exact hfib0 j'
      rw [itp hl, h0]
    · rw [itn hl, zero_add]
      exact (card_le_univ _).trans (by rw [Fintype.card_fin]; exact Code.i_le _)
  · intro j'
    beta_reduce
    simp only [↓reduceIte, hfib0, add_zero]
  · intro j'
    beta_reduce
    exact (marks_sum (K := 2 * kOf j') (by have := hkk j'; omega)
      ((u j').1.piv (ordOf (u j').2) (kOf j') (hkk j'))).le.trans
        (by have := Code.i_le (u j').1; omega)
  · intro j'
    refine ⟨(hFi j').2.2.2.1.card_pos, (card_le_univ _).trans ?_⟩
    rw [Fintype.card_fin]
    have := (hFi j').1
    have := (hFi j').2.1
    unfold Code.k; omega
  intro g N F genuine density
  set ζ := zetaReal L β with hζ
  let Q : Polynomial ℝ := ∑ v ∈ Unt Tg i j, Polynomial.C (scal n i j v.1.d * ζ⁻¹ ^ i *
    (closureSum L β fun F E b c N => ENNReal.ofReal (hU n i v F E b c N)).toReal) *
      polyR n v.1.d v.2
  have hUnt : ∀ v ∈ Unt Tg i j, v.1.d + osum v.2 ≤ 3 * q + 5 := fun v hv => by
    simp only [Unt, mem_sigma, mem_filter] at hv
    exact (TgOf_mem hC n hn1 j _ _ _ _ hv.2.1).2 (not_nonempty_iff_eq_empty.1 hv.2.2)
  let Qm : EuclideanSpace ℝ (Fin 6) → Polynomial ℝ := fun w =>
    ∑ v ∈ Unt Tg i j, Polynomial.C (scal n i j v.1.d * (profilePsi w ^ (2 + v.1.d + v.1.i) *
      clockMarkWeight 2 (profilePsi w)) * profilePsi w ^ osum v.2) * polyR n v.1.d v.2 +
    (if i = 2 then ∑ a ∈ (Tg 2 0 3).filter (fun a => ¬ a.2.Nonempty ∧ ordOf a 1 = 0),
      Polynomial.C (1 / 2 * (profilePsi w ^ 3 * clockMarkWeight 2 (profilePsi w)) *
        profilePsi w ^ osum a) * polyR n 0 a else 0)
  refine ⟨Q, ?_, ?_, Qm, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun v hv => ?_
    exact (natDegree_C_mul_le _ _).trans ((polyR_natDegree n _ _).trans (hUnt v hv))
  · refine eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)) fun x hx => ?_
    have hxn : x ≤ n := by linarith [hx.2]
    show clockClosure L β (fun Z N => clockTest n x N * Z ^ i * scaledClock n N ^ j /
      ((i.factorial : ℝ) * (j.factorial : ℝ))) = _
    rw [data_expand hβ n x hn1 hx.1 hxn q Tg i j hij2 hP hev]
    congr 1
    · simp only [Q, eval_finsetSum, eval_mul, eval_C]
      refine sum_congr rfl fun v _ => ?_
      ring
    · rw [sum_equivFin Fm, Complex.re_sum]
      refine sum_congr rfl fun j' _ => ?_
      have hG : ∀ η ℓ, F j' (x : ℂ) η ℓ =
          ((∏ t, clockTest n x (N j' η ℓ t) : ℝ) : ℂ) := by
        intro η ℓ
        simp only [F, clockTest]
        push_cast
        rfl
      have hgen : genuine j' (x : ℂ) = ((exposureG L β (g j') ⟨0, by
          have := hkk j'; show 0 < 2 * kOf j'; omega⟩
          (fun l => (if l.val = 0 then 2 else 0) + (univ.filter fun s =>
            ((u j').1.piv (ordOf (u j').2) (kOf j') (hkk j') s).val = l.val).card)
          (fun η _ ℓ _ => ENNReal.ofReal (∏ t, clockTest n x (N j' η ℓ t))) : ℝ) : ℂ) := by
        simp only [genuine, hG]
        exact genuine_real L β (g j') _ _ (fun η ℓ => ∏ t, clockTest n x (N j' η ℓ t))
          fun η ℓ => prod_nonneg fun t _ => (clockTest_mem n x hn0 hx.1.le hxn _).1
      rw [hgen, polyP_eval_real, ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc,
        tested_closure_G hI hL hβ0 hβ x hn0 hx.1.le hxn (u j').1 (u j').2 (h7 j') (kOf j')
          (hkk j') (fun t => pos j' t) (hpos j') i (hFi j').1]
  · intro w
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_sum_le_of_forall_le _ _ fun v hv => ?_
      exact (natDegree_C_mul_le _ _).trans ((polyR_natDegree n _ _).trans (hUnt v hv))
    · split_ifs
      · refine natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
        refine (natDegree_C_mul_le _ _).trans ((polyR_natDegree n _ _).trans ?_)
        have ha' := mem_filter.1 ha
        have := (TgOf_mem hC n hn1 j 2 0 3 a ha'.1).2 (not_nonempty_iff_eq_empty.1 ha'.2.1)
        omega
      · simp
  · intro w x hx
    set r := profilePsi w with hr
    have hr0 : 0 < r := by rw [hr]; unfold profilePsi; positivity
    have hx0 : 0 < x := by linarith [hx.1]
    have hxn : x ≤ n := by linarith [hx.2]
    have hK : 1 + x * r ≠ 0 := by positivity
    have hco := clockFiniteResolvent_coeff_eq n r x hK i j hij2
    show r ^ 2 * clockMarkWeight 2 r * (clockFiniteResolvent n x r).coeff
      (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) = _
    rw [show (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) = mi i j from rfl,
      hco, model_family n hn1 q Tg i j hij2 hP r x hr0.le hx0 hxn]
    congr 1
    · simp only [Qm, eval_add, eval_finsetSum, eval_mul, eval_C]
      congr 1
      split_ifs
      · simp only [eval_finsetSum, eval_mul, eval_C, hr]
      · simp
    · rw [sum_equivFin Fm, Complex.re_sum]
      refine sum_congr rfl fun j' _ => ?_
      let gw : ℕ → ℝ := fun m => if h : m < 3 then clockMarkWeight ⟨m, h⟩ r else 0
      have hW := marks_weight (u j').1 (u j').2 (hFi j').2.2.2.2 (kOf j') (hkk j') r gw
        (by simp [gw, clockMarkWeight]) (by simp [gw, clockMarkWeight])
        (by simp [gw])
      have hWW : (∏ l : Fin (g j').n, clockMarkWeight ⟨(if l.val = 0 then 2 else 0) +
          (univ.filter fun s => ((u j').1.piv (ordOf (u j').2) (kOf j') (hkk j') s).val =
            l.val).card, marks_le_two (u j').1 (ordOf (u j').2) (kOf j') (hkk j') l.val⟩ r) =
          clockMarkWeight 2 r * vmark (u j') r := by
        rw [← hW]
        refine prod_congr rfl fun l _ => ?_
        simp only [gw]
        rw [dite_eq_left (marks_le_two (u j').1 (ordOf (u j').2) (kOf j') (hkk j') l.val)]
      have hker : clockRadialKernel (x : ℂ) r = (((1 + x * r)⁻¹ : ℝ) : ℂ) := by
        unfold clockRadialKernel; push_cast; rfl
      simp only [density]
      rw [polyP_eval_real, hker, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.ofReal_re, hWW, hkk, total_eq]
      ring

end Auxiliary2574

end Z6
