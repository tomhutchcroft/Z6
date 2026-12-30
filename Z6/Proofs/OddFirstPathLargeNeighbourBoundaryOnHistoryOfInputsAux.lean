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
public import Z6.Proofs.OddFirstPathLargeNeighbourBoundary
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.FlowVariables

/-! # The large neighbour rate on a history window: window bookkeeping -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2748
open Auxiliary2721 Auxiliary1023
noncomputable section

/-- The cutoff exponent of the history conclusion. -/
abbrev cutH (L : ℕ) (β : ℝ≥0) (j Γ : ℝ) : ℝ := Γ * Real.log j / Real.log (flowLambda L β)

/-- The cycle conclusion of the graph truncation on a history window, for a cycle graph. -/
abbrev CycQ (s : ℕ) (Γ : ℝ) (v : ℕ) (u w : Fin (s+1) → Fin v) (r : Fin v) (a : Fin v → ℕ)
    (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  let g : ContactGraph := ⟨v, s+1, fun jp => (u jp, w jp), fun _ => false, false⟩
  full L β g r a (cutH L β j Γ) < ⊤ ∧
  (full L β g r a (cutH L β j Γ)).toReal / cycleUnitT L β (s+1) ≤
    C * j ^ (1 - 30 * ((s : ℝ) + 1) * Γ)

/-- The window family of the cost of one job. -/
abbrev JobQ (s : ℕ) (Γ : ℝ) (jb : Job s) (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  adjacent jb.1 → cost L β (cutH L β j Γ) jb < ⊤ ∧
    (cost L β (cutH L β j Γ) jb).toReal / cycleUnitT L β (s+1) ≤
      C * j ^ (1 - 30 * ((s : ℝ) + 1) * Γ)

theorem fam'_mono {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    {Q R : ℝ → ℕ → ℝ → ℝ≥0 → Prop} (hQR : ∀ C L j β, Q C L j β → R C L j β)
    (h : Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv Q) : Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv R := by
  intro M
  obtain ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, H⟩ := h M
  exact ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, fun L a b j β hL hjj ctx =>
    hQR _ _ _ _ (H L a b j β hL hjj ctx)⟩

/-- The graph truncation premise, read as a family of cycle bounds. -/
theorem cyc_fam {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ} {s : ℕ}
    {Γ : ℝ}
    (hclu : ∀ (v : ℕ) (u w : Fin (s+1) → Fin v) (root : Fin v) (deg : Fin v → ℕ),
      2 ≤ ∑ i, deg i → (∑ i, deg i) ≤ 4 → (∀ jp, u jp ≠ w jp) →
      (∀ i jp, Relation.ReflTransGen
        (fun x y => ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) i jp) →
      Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (CluQ v (s+1) u w root deg Γ 1))
    (v : ℕ) (u w : Fin (s+1) → Fin v) (r : Fin v)
    (hl : ∀ k, u k ≠ w k)
    (hconn : ∀ i jp, Relation.ReflTransGen
      (fun x y => ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) i jp)
    (a : Fin v → ℕ) (ha : (∑ i, a i) = 2)
    (hon : ∃ jp, Relation.ReflTransGen (fun x y => ∃ k, k ≠ jp ∧
      ((u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x))) (u jp) (w jp)) :
    Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (CycQ s Γ v u w r a) := by
  refine fam'_mono (fun C L j β hb => ?_)
    (fam_to_fam' (hclu v u w r a ha.ge (by omega) hl hconn))
  let g : ContactGraph := ⟨v, s+1, fun jp => (u jp, w jp), fun _ => false, false⟩
  have hu : exposureUnit L β g a = cycleUnitT L β (s+1) := by
    simp [exposureUnit, g, ha]
  constructor
  · exact lt_of_le_of_lt (Auxiliary164.exposure_mono L β g r _ _ a _
      (fun _ _ _ _ => 1) (Auxiliary164.withCutoff_le_one L β g a _ (fun _ _ _ _ => 1)
        fun _ _ _ _ => le_rfl)) hb.1
  · have he := hb.2.2.2.1 hon
    change (full L β g r a (cutH L β j Γ)).toReal / exposureUnit L β g a ≤ _ at he
    rw [hu, Nat.cast_add, Nat.cast_one] at he
    exact he

theorem job_fam {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ} {s : ℕ}
    {Γ : ℝ}
    (hclu : ∀ (v : ℕ) (u w : Fin (s+1) → Fin v) (root : Fin v) (deg : Fin v → ℕ),
      2 ≤ ∑ i, deg i → (∑ i, deg i) ≤ 4 → (∀ jp, u jp ≠ w jp) →
      (∀ i jp, Relation.ReflTransGen
        (fun x y => ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) i jp) →
      Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (CluQ v (s+1) u w root deg Γ 1))
    (jb : Job s) : Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (JobQ s Γ jb) := by
  obtain ⟨d, b⟩ := jb
  by_cases hd : adjacent d
  · have := cyc_fam hclu b.1.val (leftEnd d b) (rightEnd d b) (b.2.val (root d))
      (fun k he => bipartite d hd k (b.2.property.2 _ _ he))
      (connected d b) (marks _ b (labels d)) (degree_two d b) (has_cycle d b hd)
    exact fam'_mono (fun C L j β h _ => h) this
  · intro M
    exact ⟨1, le_rfl, 1, one_pos, 1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩,
      fun _ _ _ _ _ _ _ _ h' => (hd h').elim⟩

/-- The large-neighbour window family. -/
theorem large_fam {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ} {s : ℕ}
    {Γ : ℝ} (hs : 2 ≤ s) (hc₀ : 0 < c₀)
    (hclu : ∀ (v : ℕ) (u w : Fin (s+1) → Fin v) (root : Fin v) (deg : Fin v → ℕ),
      2 ≤ ∑ i, deg i → (∑ i, deg i) ≤ 4 → (∀ jp, u jp ≠ w jp) →
      (∀ i jp, Relation.ReflTransGen
        (fun x y => ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) i jp) →
      Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (CluQ v (s+1) u w root deg Γ 1)) :
    Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (LargeQ s Γ) := by
  refine fam'_to_fam ?_
  intro M
  obtain ⟨J, hJ, K₁, hK₁, j₀, hj₀, hj₀1, Cf, hCf, H⟩ :=
    fam_uniform (fun jb : Job s => JobQ s Γ jb) (fun jb => job_fam hclu jb) M
  have hsum : 0 ≤ ∑ jb, Cf jb := Finset.sum_nonneg fun jb _ => (hCf jb).le
  refine ⟨J, hJ, K₁, hK₁, 1 + ∑ jb, Cf jb, by positivity, j₀, ⟨hj₀, hj₀1⟩, ?_⟩
  intro L a b j β hL hjj ctx
  have hH := H L a b j β hL hjj ctx
  obtain ⟨hab, hj, h1b, blk, small, hβa, hS, hwin⟩ := ctx
  obtain ⟨-, -, hcG, -⟩ := blk β hS
  have hG : 0 < flowG L β := lt_of_lt_of_le hc₀ hcG
  have hβ : (β : ℝ≥0∞) < criticalIntensity L := hS.1
  intro oddStart g root O E E' hO _ _ _ N _ hadj a f
  let d : Data s := (oddStart, N, E, O, E')
  have hd : adjacent d := hadj
  let φ (b : Index (aug d)) : Job s := ⟨d, b⟩
  have hφ : Function.Injective φ := fun x y hxy => eq_of_heq (Sigma.mk.inj hxy).2
  have hb (b) := hH (φ b) hd
  have hbd : (∀ b, cost L β (cutH L β j Γ) (s := s) ⟨d, b⟩ < ⊤) ∧
      (∑ b, (cost L β (cutH L β j Γ) (s := s) ⟨d, b⟩).toReal) / cycleUnitT L β (s+1) ≤
        (1 + ∑ jb, Cf jb) * j ^ (1 - 30 * ((s : ℝ) + 1) * Γ) := by
    refine ⟨fun b => (hb b).1, ?_⟩
    rw [Finset.sum_div]
    refine (Finset.sum_le_sum (fun b _ => (hb b).2)).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hj.le _)
    rw [← Finset.sum_image (f := Cf) (fun x _ y _ he => hφ he)]
    exact (Finset.sum_le_univ_sum_of_nonneg fun jb => (hCf jb).le).trans
      (le_add_of_nonneg_left zero_le_one)
  exact Auxiliary1023.finish hs hβ hG oddStart N E O E' root hO (cutH L β j Γ)
    ((1 + ∑ jb, Cf jb) * j ^ (1 - 30 * ((s : ℝ) + 1) * Γ))
    hbd f (fun _ => ENNReal.ofReal_le_one.mpr (sub_le_self _ (Real.exp_pos _).le))

end
end Auxiliary2748
end Z6
