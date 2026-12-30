module

public import Mathlib
public import Z6.Proofs.ClockClosureCutCyclePointwiseCountAux2
public import Z6.Defs.Sec6
import Z6.Proofs.AlternatingCycleLocalPathTestBoundAux4

/-!
# Labelled seed vertices and volume marks

Summing the vertex labels of a tuple of pieces against a test of their piece pattern gives the sum
over the labelled vertices of the union of the pieces.
-/

public section

open Classical Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6
namespace ClockClosureCutCycleIdentification
noncomputable section

/-- The piece patterns of labelled vertices: a sum over patterns weighted by the volume marks
equals the sum over the labelled vertices of the union of the pieces. -/
theorem b1b_vertex {n i : ℕ} (A : Fin n → Finset Site) (F : Finset Site) (pc : Site → Fin n)
    (h1 : ∀ u ∈ F, u ∈ A (pc u) ∧ (pc u).val ≠ 0)
    (h2 : ∀ l : Fin n, l.val ≠ 0 → ∀ u ∈ A l, u ∈ F ∧ pc u = l)
    (Ψ : (Fin i → Fin n) → ℝ≥0∞) :
    (∑ π : Fin i → Fin n, if ∀ s, (π s).val ≠ 0 then
        Ψ π * ∏ l, ((A l).card : ℝ≥0∞) ^
          ((Finset.univ.filter fun s => (π s).val = l.val).card) else 0) =
      ∑ w : Fin i → F, Ψ (fun s => pc (w s)) := by
  have hc : ∀ l : Fin n, Fintype.card {u : F // pc u = l} =
      if l.val = 0 then 0 else (A l).card := by
    intro l
    split_ifs with hl
    · rw [Fintype.card_eq_zero_iff]
      exact ⟨fun u => (h1 _ u.1.2).2 (by rw [u.2]; exact hl)⟩
    · rw [← Fintype.card_coe (A l)]
      refine Fintype.card_congr
        { toFun := fun u => ⟨u.1.1, by have := (h1 _ u.1.2).1; rwa [u.2] at this⟩
          invFun := fun v => ⟨⟨v.1, (h2 l hl v.1 v.2).1⟩, (h2 l hl v.1 v.2).2⟩
          left_inv := fun u => rfl
          right_inv := fun v => rfl }
  have hw : ∀ π : Fin i → Fin n,
      ((Finset.univ : Finset (Fin i → F)).filter fun w => (fun s => pc (w s)) = π).card =
        ∏ s, (if (π s).val = 0 then 0 else (A (π s)).card) := by
    intro π
    rw [← Fintype.card_subtype]
    have e1 : {w : Fin i → F // (fun s => pc (w s)) = π} ≃ ((s : Fin i) → {u : F // pc u = π s}) :=
      (Equiv.subtypeEquivRight fun w => funext_iff).trans
        (Equiv.subtypePiEquivPi (p := fun s (u : F) => pc u = π s))
    rw [Fintype.card_congr e1, Fintype.card_pi]
    exact Finset.prod_congr rfl fun s _ => hc (π s)
  rw [← Finset.sum_fiberwise' (Finset.univ : Finset (Fin i → F)) (fun w s => pc (w s)) Ψ]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_const, hw, nsmul_eq_mul]
  split_ifs with hπ
  · rw [mul_comm]
    congr 1
    rw [Nat.cast_prod]
    simp only [hπ, ite_false]
    rw [← Finset.prod_fiberwise' (Finset.univ : Finset (Fin i)) π
      (fun l => ((A l).card : ℝ≥0∞))]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_const]
    congr 1
  · push Not at hπ
    obtain ⟨s, hs⟩ := hπ
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), Nat.cast_zero, zero_mul]

theorem b1b_ite_pos {α : Sort*} {c : Prop} [h : Decidable c] (hc : c) (a b : α) :
    ite c a b = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse h' => exact absurd hc h'

theorem b1b_ite_neg {α : Sort*} {c : Prop} [h : Decidable c] (hc : ¬c) (a b : α) :
    ite c a b = b := by
  cases h with
  | isTrue h' => exact absurd h' hc
  | isFalse _ => rfl

theorem b1b_tsum_zero {α : Type*} {f : α → ℝ≥0∞} (h : ∀ x, f x = 0) : ∑' x, f x = 0 := by
  rw [show f = fun _ => 0 from funext h]
  exact tsum_zero

/-- The interior contacts of the cycle of rank `2k`. -/
abbrev b1b_Ins (k : ℕ) := {e : Fin (2 * k) // 0 < e.val ∧ e.val + 1 < 2 * k}

/-- The configuration with the chosen interior bonds closed. -/
@[expose] def b1b_closed {k : ℕ} (cfg : Bond → Bool) (R : b1b_Ins k ↪ Bond) : Bond → Bool :=
  fun e => if e ∈ Set.range R then false else cfg e

/-- The clocks of the pieces of the cycle. -/
@[expose] def b1b_gaps (k : ℕ) (ω : Bond → Bool) (ℓ : Fin (2 * k) → Site × Site)
    (p : Fin (2 * k)) : ℕ :=
  if p.val = 0 then 0 else pivotalDist ω (ℓ ((finRotate (2 * k)).symm p)).2 (ℓ p).1

/-- The seed pieces of a cluster tuple: positions `1, ..., 2k - 1`. -/
@[expose] def b1b_tail {k : ℕ} (hk : 1 ≤ k) (A : Fin (2 * k) → Finset Site) :
    Auxiliary556.Tuple (2 * k - 2 + 1) :=
  fun t => A ⟨t.val + 1, by have := t.isLt; omega⟩

/-- The position of a labelled vertex among the seed pieces. -/
@[expose] def b1b_pc {n : ℕ} (A : Fin n → Finset Site) (d0 : Fin n) (u : Site) : Fin n :=
  if h : ∃ l : Fin n, l.val ≠ 0 ∧ u ∈ A l then Classical.choose h else d0

/-- The support condition of the switched integrand. -/
@[expose] def b1b_PL (L k : ℕ) (hk : 1 ≤ k) (cfg : Bond → Bool) (A : Fin (2 * k) → Finset Site)
    (ℓ : Fin (2 * k) → Site × Site) (R : b1b_Ins k ↪ Bond) : Prop :=
  ((0 : Site) ∈ A ⟨0, by omega⟩ ∧ Function.Injective A) ∧
    (∀ l, (A l : Set Site) ∈ clusters (b1b_closed cfg R)) ∧
    (∀ e : b1b_Ins k, cfg (R e) = true ∧ bondRate L (R e) = entryJ L ∧
      (R e).val = s((ℓ e.val).1, (ℓ e.val).2)) ∧
    (∀ e, (ℓ e).1 ∈ A e ∧ (ℓ e).2 ∈ A (finRotate (2 * k) e))

/-- The value of the switched integrand summed over the vertex labels and patterns. -/
@[expose] def b1b_valL (L k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞) (cfg : Bond → Bool)
    (A : Fin (2 * k) → Finset Site) (ℓ : Fin (2 * k) → Site × Site) (R : b1b_Ins k ↪ Bond) :
    ℝ≥0∞ :=
  (∏ e : Fin (2 * k), if 0 < e.val ∧ e.val + 1 < 2 * k then 1 else
      ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
    (((A ⟨0, by omega⟩).card : ℝ≥0∞) ^ 2 *
      ∑ w : Fin i → pathUnion (b1b_tail hk A),
        Φ (b1b_gaps k (b1b_closed cfg R) ℓ)
          (fun s => b1b_pc A ⟨0, by omega⟩ (w s))) / ((A ⟨0, by omega⟩).card : ℝ≥0∞)

theorem b1b_sum_tsum3 {ι α β γ : Type*} (s : Finset ι) (f : ι → α → β → γ → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a, ∑' b, ∑' c, f i a b c) = ∑' a, ∑' b, ∑' c, ∑ i ∈ s, f i a b c := by
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun a => ?_
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun b => ?_
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]

theorem b1b_vcount {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset Site) (C : Prop) (Y : ℝ≥0∞) :
    (∑' v : (l : Fin n) → Fin (a l) → Site, if C ∧ (∀ l s, v l s ∈ A l) then Y else 0) =
      if C then Y * ∏ l, ((A l).card : ℝ≥0∞) ^ a l else 0 := by
  by_cases hC : C
  · simp only [hC, true_and, ite_true]
    rw [← Auxiliary2976.AlternatingCycleLocalPathTestBound.count_marks a A, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    by_cases h : ∀ l s, v l s ∈ A l
    · simp [h]
    · push Not at h
      obtain ⟨l, s, hs⟩ := h
      have hn : ¬ ∀ l s, v l s ∈ A l := fun h => hs (h l s)
      simp only [hn, ite_false]
      rw [Finset.prod_eq_zero (Finset.mem_univ l)
        (Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])), mul_zero]
  · simp [hC]

theorem b1b_marks {n i : ℕ} (A : Fin n → Finset Site) (π : Fin i → Fin n) (r0 : Fin n)
    (hr0 : r0.val = 0) :
    (∏ l, ((A l).card : ℝ≥0∞) ^ ((if l.val = 0 then 2 else 0) +
      (Finset.univ.filter fun s => (π s).val = l.val).card)) =
      ((A r0).card : ℝ≥0∞) ^ 2 *
        ∏ l, ((A l).card : ℝ≥0∞) ^ ((Finset.univ.filter fun s => (π s).val = l.val).card) := by
  simp_rw [pow_add]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single r0 (fun l _ hl => by
    have : l.val ≠ 0 := fun h => hl (Fin.ext (h.trans hr0.symm))
    simp [this]) (by simp)]
  simp [hr0]

theorem b1b_vcount4 {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset Site) (C1 C2 C3 : Prop)
    (Y : ℝ≥0∞) [inst : ∀ v : (l : Fin n) → Fin (a l) → Site,
      Decidable (C1 ∧ C2 ∧ C3 ∧ (∀ l s, v l s ∈ A l))] [Decidable (C1 ∧ C2 ∧ C3)] :
    (∑' v : (l : Fin n) → Fin (a l) → Site,
        if C1 ∧ C2 ∧ C3 ∧ (∀ l s, v l s ∈ A l) then Y else 0) =
      if C1 ∧ C2 ∧ C3 then Y * ∏ l, ((A l).card : ℝ≥0∞) ^ a l else 0 := by
  have h := b1b_vcount a A (C1 ∧ C2 ∧ C3) Y
  simp only [and_assoc] at h
  convert h

/-- Distinct clusters of one configuration in an injective tuple are disjoint. -/
theorem b1b_same_of {n : ℕ} {A : Fin n → Finset Site} {ω : Bond → Bool}
    (hinj : Function.Injective A) (hcl : ∀ j, (A j : Set Site) ∈ clusters ω) {i j : Fin n}
    {x : Site} (hi : x ∈ A i) (hj : x ∈ A j) : i = j :=
  hinj (Finset.coe_injective ((Auxiliary556.component (hcl i) hi).trans
    (Auxiliary556.component (hcl j) hj).symm))

theorem b1b_tail_mem {k : ℕ} (hk : 1 ≤ k) (A : Fin (2 * k) → Finset Site) {u : Site} :
    u ∈ pathUnion (b1b_tail hk A) ↔ ∃ l : Fin (2 * k), l.val ≠ 0 ∧ u ∈ A l := by
  unfold pathUnion
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨t, -, ht⟩
    exact ⟨_, by simp, ht⟩
  · rintro ⟨l, hl, hu⟩
    refine ⟨⟨l.val - 1, by have := l.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    have : (⟨l.val - 1 + 1, by have := l.isLt; omega⟩ : Fin (2 * k)) = l := Fin.ext (by
      simp only; omega)
    simp only [b1b_tail]
    rw [this]
    exact hu

theorem b1b_pc_spec {k : ℕ} (hk : 1 ≤ k) {A : Fin (2 * k) → Finset Site} {d0 : Fin (2 * k)}
    {u : Site} (hu : u ∈ pathUnion (b1b_tail hk A)) :
    u ∈ A (b1b_pc A d0 u) ∧ (b1b_pc A d0 u).val ≠ 0 := by
  have h := (b1b_tail_mem hk A).mp hu
  have e : b1b_pc A d0 u = Classical.choose h := by
    unfold b1b_pc
    split_ifs
    rfl
  rw [e]
  exact ⟨(Classical.choose_spec h).2, (Classical.choose_spec h).1⟩

theorem b1b_pc_eq {k : ℕ} (hk : 1 ≤ k) {A : Fin (2 * k) → Finset Site} {ω : Bond → Bool}
    (hinj : Function.Injective A) (hcl : ∀ j, (A j : Set Site) ∈ clusters ω) {d0 : Fin (2 * k)}
    {l : Fin (2 * k)} (hl : l.val ≠ 0) {u : Site} (hu : u ∈ A l) : b1b_pc A d0 u = l := by
  have hm : u ∈ pathUnion (b1b_tail hk A) := (b1b_tail_mem hk A).mpr ⟨l, hl, hu⟩
  exact b1b_same_of hinj hcl (b1b_pc_spec hk hm).1 hu

/-- Summing the switched integrand over the vertex labels and the piece patterns. -/
theorem b1b_lhs (L k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞) (cfg : Bond → Bool) :
    (∑ π : Fin i → Fin (2 * k), if ∀ s, (π s).val ≠ 0 then
      ∑' A : Fin (2 * k) → Finset Site,
        if (0 : Site) ∈ A ⟨0, by omega⟩ ∧ Function.Injective A then
          ∑' ℓ : Fin (2 * k) → Site × Site,
            ∑' v : (l : Fin (2 * k)) → Fin ((if l.val = 0 then 2 else 0) +
                (Finset.univ.filter fun s => (π s).val = l.val).card) → Site,
              ∑' R : b1b_Ins k ↪ Bond,
                if (∀ l, (A l : Set Site) ∈ clusters (b1b_closed cfg R)) ∧
                    (∀ e : b1b_Ins k, cfg (R e) = true ∧ bondRate L (R e) = entryJ L ∧
                      (R e).val = s((ℓ e.val).1, (ℓ e.val).2)) ∧
                    (∀ e, (ℓ e).1 ∈ A e ∧ (ℓ e).2 ∈ A (finRotate (2 * k) e)) ∧
                    (∀ l s, v l s ∈ A l) then
                  (∏ e : Fin (2 * k), if 0 < e.val ∧ e.val + 1 < 2 * k then 1 else
                    ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
                    Φ (b1b_gaps k (b1b_closed cfg R) ℓ) π / ((A ⟨0, by omega⟩).card : ℝ≥0∞)
                else 0
        else 0
      else 0) =
    ∑' A : Fin (2 * k) → Finset Site, ∑' ℓ : Fin (2 * k) → Site × Site,
      ∑' R : b1b_Ins k ↪ Bond,
        if b1b_PL L k hk cfg A ℓ R then b1b_valL L k hk i Φ cfg A ℓ R else 0 := by
  calc _ = ∑ π : Fin i → Fin (2 * k), ∑' A : Fin (2 * k) → Finset Site,
        ∑' ℓ : Fin (2 * k) → Site × Site, ∑' R : b1b_Ins k ↪ Bond,
          (if (∀ s, (π s).val ≠ 0) ∧ b1b_PL L k hk cfg A ℓ R then
            (∏ e : Fin (2 * k), if 0 < e.val ∧ e.val + 1 < 2 * k then 1 else
              ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
              Φ (b1b_gaps k (b1b_closed cfg R) ℓ) π / ((A ⟨0, by omega⟩).card : ℝ≥0∞) *
              ∏ l, ((A l).card : ℝ≥0∞) ^ ((if l.val = 0 then 2 else 0) +
                (Finset.univ.filter fun s => (π s).val = l.val).card) else 0) := by
        refine Finset.sum_congr rfl fun π _ => ?_
        by_cases hπ : ∀ s, (π s).val ≠ 0
        · rw [b1b_ite_pos hπ]
          refine tsum_congr fun A => ?_
          by_cases h0 : (0 : Site) ∈ A ⟨0, by omega⟩ ∧ Function.Injective A
          · rw [b1b_ite_pos h0]
            refine tsum_congr fun ℓ => ?_
            rw [tsum_comm]
            refine tsum_congr fun R => ?_
            rw [b1b_vcount4]
            by_cases hC : (∀ l, (A l : Set Site) ∈ clusters (b1b_closed cfg R)) ∧
                (∀ e : b1b_Ins k, cfg (R e) = true ∧ bondRate L (R e) = entryJ L ∧
                  (R e).val = s((ℓ e.val).1, (ℓ e.val).2)) ∧
                (∀ e, (ℓ e).1 ∈ A e ∧ (ℓ e).2 ∈ A (finRotate (2 * k) e))
            · rw [b1b_ite_pos hC, b1b_ite_pos (show _ ∧ b1b_PL L k hk cfg A ℓ R from
                ⟨hπ, h0, hC⟩)]
            · rw [b1b_ite_neg hC, b1b_ite_neg (fun h : _ ∧ b1b_PL L k hk cfg A ℓ R => hC h.2.2)]
          · rw [b1b_ite_neg h0]
            symm
            refine b1b_tsum_zero fun ℓ => b1b_tsum_zero fun R => ?_
            exact b1b_ite_neg (fun h => h0 h.2.1) _ _
        · rw [b1b_ite_neg hπ]
          symm
          exact b1b_tsum_zero fun A => b1b_tsum_zero fun ℓ =>
            b1b_tsum_zero fun R => b1b_ite_neg (fun h => hπ h.1) _ _
    _ = _ := by
        rw [b1b_sum_tsum3]
        refine tsum_congr fun A => tsum_congr fun ℓ => tsum_congr fun R => ?_
        by_cases hP : b1b_PL L k hk cfg A ℓ R
        · simp only [hP, and_true, ite_true]
          obtain ⟨⟨-, hinj⟩, hcl, -, -⟩ := hP
          have h1 : ∀ u ∈ pathUnion (b1b_tail hk A),
              u ∈ A (b1b_pc A ⟨0, by omega⟩ u) ∧ (b1b_pc A ⟨0, by omega⟩ u).val ≠ 0 :=
            fun u hu => b1b_pc_spec hk hu
          have h2 : ∀ l : Fin (2 * k), l.val ≠ 0 → ∀ u ∈ A l,
              u ∈ pathUnion (b1b_tail hk A) ∧ b1b_pc A ⟨0, by omega⟩ u = l :=
            fun l hl u hu => ⟨(b1b_tail_mem hk A).mpr ⟨l, hl, hu⟩, b1b_pc_eq hk hinj hcl hl hu⟩
          unfold b1b_valL
          rw [← b1b_vertex A _ _ h1 h2 (Φ (b1b_gaps k (b1b_closed cfg R) ℓ)), Finset.mul_sum, Finset.mul_sum]
          simp only [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [b1b_marks A π ⟨0, by omega⟩ rfl]
          split_ifs
          · ring
          · simp
        · simp [hP]

end
end ClockClosureCutCycleIdentification
end Z6
