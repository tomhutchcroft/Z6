module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.OddFirstPathSharedBoundaryBoundOnHistoryOfInputsAux
public import Z6.Proofs.OddFirstPathSubpathBoundOnHistoryOfInputsAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import all Z6.Proofs.OddFirstPathSubpathBoundV2

/-!
# Iterated pruning on a history window

The window families replace the entry-bundle quantifiers `Along`.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2747
open Auxiliary2721 Auxiliary164 ContactGraph V2.OddFirstPathSubpathBound

/-- The vertex or marks of a tail bound on a path of `m + 2` positions. -/
abbrev MarkSub (m : ℕ) :=
  {x : Fin (m+1+1) × (Fin (m+1+1) → ℕ) // 2 ≤ ∑ i, x.2 i ∧ (∑ i, x.2 i) ≤ 4}

/-- The bad event of the graph truncation on a history window (thresholds j^(-Γ), j^(-3Γ)). -/
abbrev badH {n : ℕ} (L : ℕ) (β : ℝ≥0) (j Γ : ℝ) (A : Fin (n+1) → Finset (Fin 6 → ℤ)) : Prop :=
  (∃ i, j ^ (-Γ) < normalizedVolume L β (A i)) ∨
  (∃ i, j ^ (-3 * Γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
  ∃ jp : Fin n, ENNReal.ofReal (flowG L β * chiReal L β * j ^ (-Γ)) <
    mergeRate L (A jp.castSucc) (A jp.succ)

/-- The tail bound from the graph truncation on a history window. -/
noncomputable def tailQ (Γ P : ℝ) {n : ℕ} (r : Fin (n+1)) (a : Fin (n+1) → ℕ)
    (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  ∀ b : Bool,
    exposureJo L β (path n b) r a (withCutoff L β (path n b) a (cutH L β j Γ)
      fun _ A _ _ => if badH L β j Γ A then 1 else 0) ≤ C * j ^ P

theorem uncapH {n : ℕ} {L : ℕ} {β : ℝ≥0} {Γ P C j : ℝ} {b : Bool}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {r : Fin (n+1)} {a : Fin (n+1) → ℕ} (ht : tailQ Γ P r a C L j β)
    (F : LabelledTest (path n b) a) (hF : ∀ η A ℓ v, F η A ℓ v ≤ 1)
    (hi : Ex.Internal (g := path n b) (a := a) F) (i : Fin (n+1)) (X : ℝ)
    (hcap : exposureJo L β (path n b) r a (withCutoff L β (path n b) a (cutH L β j Γ)
      fun η A ℓ v => if normalizedVolume L β (A i) ≤ j ^ (-Γ) ∧
        attachRate L β 1 (A i) ≤ j ^ (-3 * Γ) then F η A ℓ v else 0) ≤ X) :
    exposureJo L β (path n b) r a (withCutoff L β (path n b) a (cutH L β j Γ) F) ≤
      X + C * j ^ P := by
  let cap := fun A : Fin (n+1) → Finset (Fin 6 → ℤ) =>
    normalizedVolume L β (A i) ≤ j ^ (-Γ) ∧ attachRate L β 1 (A i) ≤ j ^ (-3 * Γ)
  refine (insertCap (b := b) hβ r a (cutH L β j Γ) F hF hi cap (badH L β j Γ)
    (_dc := fun A => instDecidableAnd)
    (_db := fun A => by dsimp only [badH]; infer_instance) ?_).trans
    (add_le_add (by convert hcap) (by convert ht b))
  intro A h
  by_cases hv : normalizedVolume L β (A i) ≤ j ^ (-Γ)
  · exact Or.inr (Or.inl ⟨i, (lt_of_not_ge fun ha => h ⟨hv, ha⟩).trans_le (le_max_left _ _)⟩)
  · exact Or.inl ⟨i, lt_of_not_ge hv⟩

/-- The pruning bound at a window point. -/
noncomputable def BoundQ (Γ P : ℝ) {n s u : ℕ} (hu : u + s ≤ n) (C : ℝ) (L : ℕ) (j : ℝ)
    (β : ℝ≥0) : Prop :=
  ∀ b, Prune L β (cutH L β j Γ) (path n b) (path s (col u b))
    (shift (show u + (s+1) ≤ n+1 by omega)) (shift hu)
    (j ^ (-5 * Γ * ((n : ℝ) - s))) (C * j ^ P)

/-- One leaf removal, at every window point. -/
theorem step_hist {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ} {Γ : ℝ}
    (h_exch : ∀ (L : ℕ) (β : ℝ≥0)
      (D : Set (Fin 6 → ℤ)) (m : ℕ) (O : Fin m → Finset (Fin 6 → ℤ))
      (r : Fin m → Fin 6 → ℤ) (E : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ)
      (_hr : ∀ i, r i ∈ O i) (_hv : v ∈ E) (_hO : ∀ i, (O i : Set (Fin 6 → ℤ)) ⊆ D)
      (_hE : (E : Set (Fin 6 → ℤ)) ⊆ D) (_hd : Pairwise (fun i j => Disjoint (O i) (O j)))
      (_hOE : ∀ i, Disjoint (O i) E),
      let U := Finset.univ.biUnion O
      let config := fun (S : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (e : Bond) =>
        if ∀ x ∈ e.1, x ∈ S then ω e else false
      let odd := fun S => {ω | ∀ i, cluster (config S ω) (r i) = (O i : Set (Fin 6 → ℤ))}
      let even := fun S => {ω | cluster (config S ω) v = (E : Set (Fin 6 → ℤ))}
      let μ := percolationMeasure L β
      μ (odd D) * μ (even (D \ U)) = μ (odd D ∩ even D) ∧
        μ (odd D ∩ even D) = μ (even D) * μ (odd (D \ E)))
    (hclu : ∀ (m : ℕ) (root : Fin (m+1+1)) (deg : Fin (m+1+1) → ℕ), 2 ≤ ∑ i, deg i →
      (∑ i, deg i) ≤ 4 → ∀ P' : ℝ, 0 < P' →
      Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv
        (CluQ (m+1+1) (m+1) Fin.castSucc Fin.succ root deg Γ P'))
    (m t : ℕ) (hm : 1 ≤ m) (ht : t + m ≤ m + 1) (P : ℝ) :
    FamG K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (BoundQ Γ P ht) := by
  have : Finite (MarkSub m) := finite_marks (m+1)
  have := Fintype.ofFinite (MarkSub m)
  have hQ : 0 < max P 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have htail : ∀ x : MarkSub m, Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv
      (tailQ Γ (max P 1) x.1.1 x.1.2) := by
    intro x
    refine fam_to_fam' ?_
    intro M
    obtain ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, H⟩ := hclu m x.1.1 x.1.2 x.2.1 x.2.2 (max P 1) hQ M
    refine ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, ?_⟩
    intro L hL a b j hab hj hjj h1b blk small βa hβa hf β hβ hwin bb
    exact ((H L hL a b j hab hj hjj h1b blk small βa hβa hf β hβ hwin).2.2.1
      (ContactGraph.path (m+1) bb).odd (path_odd _ bb) (path_degree _)).2
  intro M
  obtain ⟨J, hJ, K₁, hK₁, j₀, hj₀, hj₀1, Cf, hCf, H⟩ := fam_uniform
    (fun (x : MarkSub m) => tailQ Γ (max P 1) x.1.1 x.1.2) htail M
  have hCs : 0 ≤ ∑ i, Cf i := Finset.sum_nonneg fun i _ => (hCf i).le
  refine ⟨J, hJ, K₁, hK₁, (∑ i, Cf i) + 1, by positivity, j₀, ⟨hj₀, hj₀1⟩, ?_⟩
  intro L a b j β hL hjj ctx good bb root av aQ h1 h2 hz ha Φ hΦ hmΦ hmono
  obtain ⟨hj, hj1, hl, hl1, hG, hβ⟩ := good
  have hbad := H L a b j β hL hjj ctx
  let f := shift (show t + (m+1) ≤ m+1+1 by omega)
  dsimp only
  intro hguard
  have hleaf := leaf_hist h_exch hL hβ hG hj hl hl1 m t hm ht Γ bb root av aQ h1 h2 hz ha Φ hΦ
    hmΦ hmono (hguard.elim Or.inl fun hi => Or.inr (Or.inr (Or.inr hi)))
  rw [show (((m+1 : ℕ) : ℝ) - m) = 1 by push_cast; ring, mul_one]
  refine (uncapH (b := bb) hβ (hbad ⟨(f root, av), h1, h2⟩) _ (fun _ _ _ _ => hΦ _ _ _ _)
    (pull_internal (g := ContactGraph.path (m+1) bb) (q := ContactGraph.path m (col t bb))
      (a := av) (aQ := aQ) f (shift ht) ha Φ)
    (if t = 0 then f (Fin.last m) else f 0) _ hleaf).trans ?_
  refine add_le_add le_rfl (mul_le_mul ?_ ?_ (Real.rpow_nonneg hj.le _) (by positivity))
  · exact (Finset.single_le_sum (f := Cf) (fun i _ => (hCf i).le)
      (Finset.mem_univ ⟨(f root, av), h1, h2⟩)).trans (le_add_of_nonneg_right zero_le_one)
  · exact Real.rpow_le_rpow_of_exponent_ge hj hj1.le (le_max_left _ _)

theorem famG_triv {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    {r : ℝ → ℕ → ℝ → ℝ≥0 → Prop}
    (hr : ∀ (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0), Good L j β → 0 < C → r C L j β) :
    FamG K₀ c₀ C₀ Cmom Cpair Csmall Cpiv r :=
  fun _ => ⟨1, le_rfl, 1, one_pos, 1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩,
    fun _ _ _ _ _ _ _ _ hg => hr 1 _ _ _ hg one_pos⟩

/-- Increase the requested error power by 5Γ in the induction hypothesis, so that
the new leaf factor exactly cancels the increase. -/
theorem iterate_hist {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    {Γ : ℝ}
    (step : ∀ m t : ℕ, 1 ≤ m → ∀ (ht : t + m ≤ m + 1) (P : ℝ),
      FamG K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (BoundQ Γ P ht))
    (n s u : ℕ) (hs : 1 ≤ s) (hu : u + s ≤ n) (P : ℝ) :
    FamG K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (BoundQ Γ P hu) := by
  induction n generalizing u P with
  | zero => omega
  | succ m ih =>
    rcases (show s = m + 1 ∨ s ≤ m by omega) with he | hsm
    · subst s
      have hu0 : u = 0 := by omega
      subst u
      refine famG_triv ?_
      intro C L j β hg hC b
      have hj : 0 < j := hg.1
      have hid (k : ℕ) : shift (show 0 + k ≤ k by omega) = id :=
        funext fun i => Fin.ext (Nat.zero_add _)
      have hc0 : col 0 b = b := by cases b <;> rfl
      rw [show -5 * Γ * (((m+1 : ℕ) : ℝ) - ((m+1 : ℕ) : ℝ)) = 0 by ring, Real.rpow_zero]
      cases b <;>
      exact prune_congr (hid _).symm (hid _).symm
        (prune_id _ _ _ _ _ (by have := Real.rpow_pos_of_pos hj P; positivity))
    · obtain ⟨t, v, ht, hv, rfl⟩ :
          ∃ t v, t + m ≤ m + 1 ∧ v + s ≤ m ∧ u = t + v := by
        cases u with
        | zero => exact ⟨0, 0, by omega, by omega, rfl⟩
        | succ k => exact ⟨1, k, by omega, by omega, by omega⟩
      have h₁ := step m t (by omega) ht P
      have h₂ := ih v hv (P + 5 * Γ)
      refine fam'_combine h₂ h₁ ?_
      intro D C L j β hg h₂' h₁' b
      have hj : 0 < j := hg.1
      have ht' : t + (m+1) ≤ m+1+1 := by omega
      have hv' : v + (s+1) ≤ m+1 := by omega
      have h₂'' := h₂' (col t b)
      have h₁'' := h₁' b
      rw [col_add, show -5 * Γ * (((m+1 : ℕ) : ℝ) - s) =
          -5 * Γ * (((m+1 : ℕ) : ℝ) - m) + -5 * Γ * ((m : ℝ) - s) by ring,
        Real.rpow_add hj]
      have ptr := prune_trans h₁'' h₂'' (shift_inj ht') (by
          intro i
          change col (v + i.val) (col t b) = col i.val (col v (col t b))
          exact col_add _ _ _) (Real.rpow_pos_of_pos hj _).le
          (W := (D + C) * j ^ P) (by
        rw [mul_left_comm, ← Real.rpow_add hj, add_mul]
        push_cast
        rw [show -5 * Γ * ((m : ℝ) + 1 - m) + (P + 5 * Γ) = P by ring])
      exact prune_congr (shift_comp ht' hv').symm (shift_comp ht hv).symm ptr

theorem loop_castSucc (n : ℕ) : ∀ j : Fin n, j.castSucc ≠ j.succ := by
  intro k h
  have he : k.val = k.val + 1 := congrArg Fin.val h
  omega

theorem conn_path (n : ℕ) : ∀ i jp : Fin (n + 1), Relation.ReflTransGen
    (fun x y => ∃ k : Fin n, (k.castSucc = x ∧ k.succ = y) ∨ (k.castSucc = y ∧ k.succ = x)) i jp :=
  Auxiliary164.conn_of_hg (ContactGraph.path n false) (.inr ⟨n, false, rfl⟩)

/-- The iterated bound is the window family of the target. -/
theorem fam_of_bound {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) {Γ P : ℝ} {n s u : ℕ} {hu : u + s ≤ n}
    (h : FamG K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (BoundQ Γ P hu)) :
    Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (SubQ n s u hu Γ P) :=
  fam'_to_fam (fam'_drop_good hc₀ hC₀ (Q := SubQ n s u hu Γ P) h)

end Auxiliary2747
end Z6
