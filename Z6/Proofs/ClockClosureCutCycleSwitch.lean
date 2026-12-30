module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Sec7
import all Z6.Proofs.ClockTerminalCoefficientCycleTransferAux
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! # Switching of the cut closure -/

public section

open Classical MeasureTheory
open scoped NNReal ENNReal BigOperators
open Z6.TreeWitnesses (Site)

namespace Z6
namespace ClockClosureCutCycleIdentification
noncomputable section

/-- The switched integrand of the terminal-cycle switching, at a fixed configuration. -/
private def opn (L : ℕ) (k : ℕ) (r : Fin (2 * k)) (a : Fin (2 * k) → ℕ)
    (F : LabelledTest (ContactGraph.cycle k) a) (cfg : Bond → Bool) : ℝ≥0∞ :=
  let g := ContactGraph.cycle k
  let interior := {e : Fin g.m // 0 < e.val ∧ e.val + 1 < g.m}
  ∑' A : Fin g.n → Finset Site,
    if (0 : Site) ∈ A r ∧ Function.Injective A then
      ∑' ℓ : Fin g.m → Site × Site,
        ∑' v : (i : Fin g.n) → Fin (a i) → Site,
          ∑' R : interior ↪ Bond,
            let closed (e : Bond) := if e ∈ Set.range R then false else cfg e
            if (∀ l, (A l : Set Site) ∈ clusters closed) ∧
                (∀ e : interior, cfg (R e) = true ∧ bondRate L (R e) = entryJ L ∧
                  (R e).val = s((ℓ e.val).1, (ℓ e.val).2)) ∧
                (∀ e, (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2) ∧
                (∀ l s, v l s ∈ A l) then
              (∏ e : Fin g.m, if 0 < e.val ∧ e.val + 1 < g.m then 1 else
                ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
                F (fun _ => closed) A ℓ v / ((A r).card : ℝ≥0∞)
            else 0
    else 0

private theorem one_switch {L : ℕ} {β : ℝ≥0} {k : ℕ} (hL : 1 ≤ L) (hb : 0 < β)
    (r : Fin (2 * k)) (a : Fin (2 * k) → ℕ) (F : LabelledTest (ContactGraph.cycle k) a)
    (hF : ∀ A ℓ v, Measurable fun ω => F (fun _ => ω) A ℓ v) :
    Measurable (opn L k r a F) ∧
    exposureSum L β (ContactGraph.cycle k) r
      (fun cfg A => (∀ l, (A l : Set Site) ∈ clusters (cfg none)) ∧ Function.Injective A)
      (fun cfg _ _ => cfg none) a F =
      ENNReal.ofReal (switchingFactor L β ^ (2 * k - 2)) *
        ∫⁻ cfg, opn L k r a F cfg ∂percolationMeasure L β := by
  have hh := Z6.Auxiliary722.sum_balance (Z6.Auxiliary722.tuple_balance hL hb r a F hF)
  have hp := measurePreserving_eval (fun _ : Option (Fin (2*k)) => percolationMeasure L β) none
  have hfun : (fun ω => ∑' A : Fin (2 * k) → Finset Site,
      Z6.Auxiliary722.after L r a (fun ω => F (fun _ => ω)) A ω) = opn L k r a F := by
    funext ω
    refine tsum_congr fun A => ?_
    unfold Z6.Auxiliary722.after
    refine Z6.Auxiliary722.compare_if rfl fun _ => ?_
    refine tsum_congr fun ℓ => tsum_congr fun v => tsum_congr fun R => ?_
    refine Z6.Auxiliary722.compare_if rfl fun _ => rfl
  rw [hfun] at hh
  refine ⟨hh.2.1, ?_⟩
  refine Eq.trans ?_ (Eq.trans hh.2.2 rfl)
  rw [← hp.lintegral_comp hh.1]
  refine lintegral_congr fun ω => tsum_congr fun A => ?_
  exact Z6.Auxiliary722.compare_if rfl fun _ => rfl

theorem closure_cut_switch_of_pointwise
    (h_closure_cut_pointwise : ∀ (L k : ℕ) (hk : 1 ≤ k) (i : ℕ)
      (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞) (cfg : Bond → Bool),
      (∀ x : Site, (cluster cfg x).Finite) →
      (∀ e : Bond, cfg e = true → bondRate L e = entryJ L) →
      let g := ContactGraph.cycle k
      let marks (π : Fin i → Fin (2 * k)) : Fin g.n → ℕ := fun l =>
        (if l.val = 0 then 2 else 0) + (Finset.univ.filter fun s => (π s).val = l.val).card
      let cycleGaps (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (p : Fin (2 * k)) :
          ℕ :=
        if p.val = 0 then 0 else
          pivotalDist (η p) (ℓ ((finRotate (2 * k)).symm p)).2 (ℓ p).1
      let r0 : Fin g.n := ⟨0, show 0 < 2 * k by omega⟩
      let Inside := {e : Fin g.m // 0 < e.val ∧ e.val + 1 < g.m}
      let opened (π : Fin i → Fin (2 * k)) : ℝ≥0∞ :=
        ∑' A : Fin g.n → Finset Site,
          if (0 : Site) ∈ A r0 ∧ Function.Injective A then
            ∑' ℓ : Fin g.m → Site × Site,
              ∑' v : (l : Fin g.n) → Fin (marks π l) → Site,
                ∑' R : Inside ↪ Bond,
                  let closed (e : Bond) := if e ∈ Set.range R then false else cfg e
                  if (∀ l, (A l : Set Site) ∈ clusters closed) ∧
                      (∀ e : Inside, cfg (R e) = true ∧ bondRate L (R e) = entryJ L ∧
                        (R e).val = s((ℓ e.val).1, (ℓ e.val).2)) ∧
                      (∀ e, (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2) ∧
                      (∀ l s, v l s ∈ A l) then
                    (∏ e : Fin g.m, if 0 < e.val ∧ e.val + 1 < g.m then 1 else
                      ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1))) *
                      Φ (cycleGaps (fun _ => closed) ℓ) π / ((A r0).card : ℝ≥0∞)
                  else 0
          else 0
      let chainPos (E : Finset Bond) (b c u : Site) : ℕ :=
        (pivotalBonds (fun e => decide (e ∈ E)) b c ∩
          pivotalBonds (fun e => decide (e ∈ E)) b u).ncard
      let seedGaps (N : ℕ) (S : Finset ℕ) (p : Fin (2 * k)) : ℕ :=
        if p.val = 0 then 0 else
          ((Finset.range N).filter fun e =>
            e ∉ S ∧ (S.filter fun e' => e' < e).card + 1 = p.val).card
      let seedPos (S : Finset ℕ) (t : ℕ) : Fin (2 * k) :=
        ⟨((S.filter fun e => e < t).card + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      let G (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) : ℝ≥0∞ :=
        ∑ S ∈ (Finset.range N).powersetCard (2 * k - 2), ∑ v : Fin i → F,
          Φ (seedGaps N S) (fun s => seedPos S (chainPos E b c (v s : Site)))
      let g₁ := ContactGraph.cycle 1
      let _law₁ : (Option (Fin g₁.n) → Bond → Bool) → (Fin g₁.n → Finset Site) → Prop :=
        fun w A => (∀ l, (A l : Set Site) ∈ clusters (w none)) ∧ Function.Injective A
      let a₂ : Fin g₁.n → ℕ := fun l => if l.val = 0 then 2 else 0
      let i0 : Fin g₁.n := ⟨0, show 0 < 2 * 1 by norm_num⟩
      let i1 : Fin g₁.n := ⟨1, show 1 < 2 * 1 by norm_num⟩
      let c0 : Fin g₁.m := ⟨0, show 0 < 2 * 1 by norm_num⟩
      let c1 : Fin g₁.m := ⟨1, show 1 < 2 * 1 by norm_num⟩
      let T : LabelledTest g₁ a₂ := fun η A ℓ _ =>
        G (A i1) ((TreeWitnesses.toBonds (A i1).sym2).filter fun e => η i1 e = true)
          (ℓ c0).2 (ℓ c1).1 (pivotalDist (η i1) (ℓ c0).2 (ℓ c1).1)
      (∑ π : Fin i → Fin (2 * k), if ∀ s, (π s).val ≠ 0 then opened π else 0) =
        ∑' A : Fin g₁.n → Finset Site,
          if ((∀ l, (A l : Set Site) ∈ clusters cfg) ∧ Function.Injective A) ∧
              (0 : Site) ∈ A i0 then
            labelledWeight L g₁ a₂ T (fun _ => cfg) A / ((A i0).card : ℝ≥0∞)
          else 0)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞) :
    let g := ContactGraph.cycle k
    let law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset Site) → Prop :=
      fun w A => (∀ l, (A l : Set Site) ∈ clusters (w none)) ∧ Function.Injective A
    let marks (π : Fin i → Fin (2 * k)) : Fin g.n → ℕ := fun l =>
      (if l.val = 0 then 2 else 0) + (Finset.univ.filter fun s => (π s).val = l.val).card
    let cycleGaps (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (p : Fin (2 * k)) :
        ℕ :=
      if p.val = 0 then 0 else
        pivotalDist (η p) (ℓ ((finRotate (2 * k)).symm p)).2 (ℓ p).1
    let chainPos (E : Finset Bond) (b c u : Site) : ℕ :=
      (pivotalBonds (fun e => decide (e ∈ E)) b c ∩
        pivotalBonds (fun e => decide (e ∈ E)) b u).ncard
    let seedGaps (N : ℕ) (S : Finset ℕ) (p : Fin (2 * k)) : ℕ :=
      if p.val = 0 then 0 else
        ((Finset.range N).filter fun e =>
          e ∉ S ∧ (S.filter fun e' => e' < e).card + 1 = p.val).card
    let seedPos (S : Finset ℕ) (t : ℕ) : Fin (2 * k) :=
      ⟨((S.filter fun e => e < t).card + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
    let G (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) : ℝ≥0∞ :=
      ∑ S ∈ (Finset.range N).powersetCard (2 * k - 2), ∑ v : Fin i → F,
        Φ (seedGaps N S) (fun s => seedPos S (chainPos E b c (v s : Site)))
    let g₁ := ContactGraph.cycle 1
    let law₁ : (Option (Fin g₁.n) → Bond → Bool) → (Fin g₁.n → Finset Site) → Prop :=
      fun w A => (∀ l, (A l : Set Site) ∈ clusters (w none)) ∧ Function.Injective A
    let a₂ : Fin g₁.n → ℕ := fun l => if l.val = 0 then 2 else 0
    let i0 : Fin g₁.n := ⟨0, show 0 < 2 * 1 by norm_num⟩
    let i1 : Fin g₁.n := ⟨1, show 1 < 2 * 1 by norm_num⟩
    let c0 : Fin g₁.m := ⟨0, show 0 < 2 * 1 by norm_num⟩
    let c1 : Fin g₁.m := ⟨1, show 1 < 2 * 1 by norm_num⟩
    let T : LabelledTest g₁ a₂ := fun η A ℓ _ =>
      G (A i1) ((TreeWitnesses.toBonds (A i1).sym2).filter fun e => η i1 e = true)
        (ℓ c0).2 (ℓ c1).1 (pivotalDist (η i1) (ℓ c0).2 (ℓ c1).1)
    (∑ π : Fin i → Fin (2 * k), if ∀ s, (π s).val ≠ 0 then
        exposureSum L β g ⟨0, show 0 < 2 * k by omega⟩ law (fun w _ _ => w none) (marks π)
          (fun η _ ℓ _ => Φ (cycleGaps η ℓ) π) else 0) =
      ENNReal.ofReal (switchingFactor L β ^ (2 * k - 2)) *
        exposureSum L β g₁ i0 law₁ (fun w _ _ => w none) a₂ T := by
  intro g law marks cycleGaps chainPos seedGaps seedPos G g₁ law₁ a₂ i0 i1 c0 c1 T
  have hcg : ∀ (π : Fin i → Fin (2 * k)) (ℓ : Fin g.m → Site × Site),
      Measurable fun ω : Bond → Bool => Φ (cycleGaps (fun _ => ω) ℓ) π := by
    intro π ℓ
    refine (measurable_of_countable (fun N => Φ N π)).comp ?_
    refine measurable_pi_iff.mpr fun p => ?_
    by_cases hp : p.val = 0
    · simp only [cycleGaps, hp, ite_true]
      exact measurable_const
    · simp only [cycleGaps, hp, ite_false]
      exact Auxiliary107.pivotalDist_measurable _ _
  have hone := fun π : Fin i → Fin (2 * k) =>
    one_switch (L := L) (β := β) hL hβ0 (⟨0, show 0 < 2 * k by omega⟩ : Fin g.n) (marks π)
      (fun η _ ℓ _ => Φ (cycleGaps η ℓ) π) (fun _ ℓ _ => hcg π ℓ)
  let f1 : (Bond → Bool) → ℝ≥0∞ := fun cfg => ∑ π : Fin i → Fin (2 * k),
    if ∀ s, (π s).val ≠ 0 then
      opn L k (⟨0, show 0 < 2 * k by omega⟩ : Fin g.n) (marks π)
        (fun η _ ℓ _ => Φ (cycleGaps η ℓ) π) cfg else 0
  have hmeas : ∀ π : Fin i → Fin (2 * k), Measurable fun cfg =>
      if ∀ s, (π s).val ≠ 0 then
        opn L k (⟨0, show 0 < 2 * k by omega⟩ : Fin g.n) (marks π)
          (fun η _ ℓ _ => Φ (cycleGaps η ℓ) π) cfg else 0 :=
    fun π => Measurable.ite (MeasurableSet.const _) (hone π).1 measurable_const
  have hf1 : Measurable f1 := Finset.measurable_sum _ fun π _ => hmeas π
  have hLHS : (∑ π : Fin i → Fin (2 * k), if ∀ s, (π s).val ≠ 0 then
        exposureSum L β g ⟨0, show 0 < 2 * k by omega⟩ law (fun w _ _ => w none) (marks π)
          (fun η _ ℓ _ => Φ (cycleGaps η ℓ) π) else 0) =
      ENNReal.ofReal (switchingFactor L β ^ (2 * k - 2)) *
        ∫⁻ cfg, f1 cfg ∂percolationMeasure L β := by
    show _ = _ * ∫⁻ cfg, ∑ π : Fin i → Fin (2 * k), _ ∂_
    rw [lintegral_finsetSum _ fun π _ => hmeas π, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases h : ∀ s, (π s).val ≠ 0
    · simp only [ite_eq_left h]
      exact (hone π).2
    · simp [h]
  have hae : ∀ᵐ cfg ∂percolationMeasure L β, f1 cfg =
      ∑' A : Fin g₁.n → Finset Site,
        if ((∀ l, (A l : Set Site) ∈ clusters cfg) ∧ Function.Injective A) ∧
            (0 : Site) ∈ A i0 then
          labelledWeight L g₁ a₂ T (fun _ => cfg) A / ((A i0).card : ℝ≥0∞)
        else 0 := by
    have hrate : ∀ᵐ ω ∂percolationMeasure L β, ∀ e, ω e = true → bondRate L e = entryJ L := by
      rw [ae_all_iff]
      intro e
      by_cases he : bondRate L e = entryJ L
      · exact Filter.Eventually.of_forall fun _ _ => he
      · filter_upwards [Auxiliary631.ae_closed_of_rate_ne (β := β) e he] with ω h hw
        exact absurd hw (by simp [h])
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, hrate] with ω h1 h2
    refine Eq.trans ?_ (h_closure_cut_pointwise L k hk i Φ ω h1 h2)
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases h : ∀ s, (π s).val ≠ 0
    · simp only [ite_eq_left h]
      refine tsum_congr fun A => ?_
      refine Z6.Auxiliary722.compare_if rfl fun _ => ?_
      refine tsum_congr fun ℓ => tsum_congr fun v => tsum_congr fun R => ?_
      exact Z6.Auxiliary722.compare_if rfl fun _ => rfl
    · simp only [ite_eq_right h]
  have hp := measurePreserving_eval (fun _ : Option (Fin g₁.n) => percolationMeasure L β) none
  have hexp : exposureSum L β g₁ i0 law₁ (fun w _ _ => w none) a₂ T =
      ∫⁻ cfg, f1 cfg ∂percolationMeasure L β := by
    have h1 : exposureSum L β g₁ i0 law₁ (fun w _ _ => w none) a₂ T =
        ∫⁻ ω, ∑' A : Fin g₁.n → Finset Site,
          if ((∀ l, (A l : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A) ∧
              (0 : Site) ∈ A i0 then
            labelledWeight L g₁ a₂ T (fun _ => ω none) A / ((A i0).card : ℝ≥0∞)
          else 0 ∂Measure.pi fun _ : Option (Fin g₁.n) => percolationMeasure L β := by
      unfold exposureSum
      refine lintegral_congr fun ω => tsum_congr fun A => ?_
      exact Z6.Auxiliary722.compare_if rfl fun _ => rfl
    rw [h1]
    have h2 := hp.quasiMeasurePreserving.ae hae
    exact (lintegral_congr_ae (h2.mono fun ω h => h.symm)).trans (hp.lintegral_comp hf1)
  rw [hLHS, hexp]

end
end ClockClosureCutCycleIdentification
end Z6
