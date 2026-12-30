module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.TwoPointDerivPivotalAux
public import Z6.Proofs.ClockConnectionThinningInequality

/-! # Free-box limit of the thinned connection: truncation lemmas -/

@[expose] public section

open MeasureTheory Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary1019

open Classical in
/-- The observable `1(x in K_0) q^N(0,x)`. -/
noncomputable def sc (x : Site) (q : ℝ) (ω : Bond → Bool) : ℝ :=
  if x ∈ cluster ω 0 then q ^ pivotalDist ω 0 x else 0

theorem measurable_tr (m : ℕ) : Measurable (Auxiliary817.tr m) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h : Auxiliary817.InBox m e
  · simpa only [Auxiliary817.tr, h, ↓reduceIte] using (measurable_pi_apply (X := fun _ : Bond => Bool) e)
  · simp [Auxiliary817.tr, h]

theorem measurable_pivotalDist (u v : Site) :
    Measurable (fun ω : Bond → Bool => pivotalDist ω u v) := by
  have hc : MeasurableSet {ω : Bond → Bool | v ∈ cluster ω u} :=
    (Bridge.measurable_cluster u) (measurableSet_mem v)
  unfold pivotalDist
  apply measurable_ncard.comp
  apply Measurable.of_mem
  intro e
  have hupdate : Measurable (fun ω : Bond → Bool => Function.update ω e false) := by
    fun_prop
  apply measurableSet_setOfPred.1
  exact ((measurable_pi_apply e) (measurableSet_singleton true)).inter
    (hc.inter (hc.preimage hupdate).compl)

theorem measurable_score (x : Site) (q : ℝ) : Measurable (sc x q) := by
  classical
  unfold sc
  exact Measurable.ite (measurableSet_mem_cluster x)
    ((measurable_from_nat (f := fun n : ℕ => q ^ n)).comp (measurable_pivotalDist 0 x))
    measurable_const

theorem abs_score_le {x : Site} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (ω : Bond → Bool) :
    |sc x q ω| ≤ 1 := by
  unfold sc
  split_ifs
  · rw [abs_of_nonneg (pow_nonneg h0 _)]
    exact pow_le_one₀ h0 h1
  · simp

theorem cluster_tr_eq {m : ℕ} {ω : Bond → Bool} {a₀ : Site}
    (h : ∀ u ∈ cluster ω a₀, ∀ i, |u i| ≤ (m : ℤ)) :
    cluster (Auxiliary817.tr m ω) a₀ = cluster ω a₀ := by
  classical
  refine Set.Subset.antisymm (cluster_mono (Auxiliary817.tr_le m ω) a₀) ?_
  intro y hy
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hab hbc ih =>
    obtain ⟨hne, ho⟩ := hbc
    have hb : b ∈ cluster ω a₀ := hab.tail ⟨hne, ho⟩
    have hin : Auxiliary817.InBox m ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
      intro z hz i
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact h _ hab i
      · exact h _ hb i
    refine ih.tail ⟨hne, ?_⟩
    simp only [Auxiliary817.tr, hin, ite_true]
    exact ho

theorem pivotalBonds_tr_eq {m : ℕ} {ω : Bond → Bool}
    (h : ∀ u ∈ cluster ω 0, ∀ i, |u i| ≤ (m : ℤ)) (x : Site) :
    pivotalBonds (Auxiliary817.tr m ω) 0 x = pivotalBonds ω 0 x := by
  classical
  have hc := cluster_tr_eq h
  ext e
  constructor
  · rintro ⟨he, hx, hnot⟩
    have hin : Auxiliary817.InBox m e := by
      by_contra hn
      simp [Auxiliary817.tr, hn] at he
    have hωe : ω e = true := by simpa [Auxiliary817.tr, hin] using he
    refine ⟨hωe, hc ▸ hx, fun hx' => hnot ?_⟩
    have hle : Function.update ω e false ≤ ω := by
      intro b
      by_cases hb : b = e
      · subst hb; simp
      · simp [Function.update_of_ne hb]
    have hsub : ∀ u ∈ cluster (Function.update ω e false) 0, ∀ i, |u i| ≤ (m : ℤ) :=
      fun u hu => h u (cluster_mono hle 0 hu)
    have := cluster_tr_eq hsub
    rw [Auxiliary817.tr_update_of_inBox m ω hin] at this
    rw [this]
    exact hx'
  · rintro ⟨hωe, hx, hnot⟩
    have hin : Auxiliary817.InBox m e := by
      by_contra hn
      apply hnot
      have hle : Auxiliary817.tr m ω ≤ Function.update ω e false := by
        intro b
        by_cases hb : b = e
        · subst hb; simp [Auxiliary817.tr, hn]
        · simpa [Function.update_of_ne hb] using Auxiliary817.tr_le m ω b
      exact cluster_mono hle 0 (hc ▸ hx)
    refine ⟨by simpa [Auxiliary817.tr, hin] using hωe, hc ▸ hx, fun hx' => hnot ?_⟩
    exact cluster_mono (update_false_le_update_false (Auxiliary817.tr_le m ω) e) 0 hx'

theorem score_tr_eq {m : ℕ} {ω : Bond → Bool}
    (h : ∀ u ∈ cluster ω 0, ∀ i, |u i| ≤ (m : ℤ)) (x : Site) (q : ℝ) :
    sc x q (Auxiliary817.tr m ω) = sc x q ω := by
  unfold sc
  rw [cluster_tr_eq h, pivotalDist, pivotalDist, pivotalBonds_tr_eq h]

theorem exists_box_of_finite {ω : Bond → Bool} {a₀ : Site} (hfin : (cluster ω a₀).Finite) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ u ∈ cluster ω a₀, ∀ i, |u i| ≤ (m : ℤ) := by
  classical
  choose N hN using fun y : Site => Auxiliary817.exists_nat_bound y
  refine ⟨∑ y ∈ hfin.toFinset, N y, fun m hm u hu i => ?_⟩
  have h1 : N u ≤ ∑ y ∈ hfin.toFinset, N y :=
    Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (hfin.mem_toFinset.2 hu)
  exact (hN u i).trans (by exact_mod_cast h1.trans hm)

theorem eventually_score_tr {ω : Bond → Bool} (hfin : (cluster ω 0).Finite) (x : Site) (q : ℝ) :
    ∀ᶠ m : ℕ in atTop, sc x q (Auxiliary817.tr m ω) = sc x q ω := by
  obtain ⟨N, hN⟩ := exists_box_of_finite hfin
  filter_upwards [eventually_ge_atTop N] with m hm
  exact score_tr_eq (hN m hm) x q

end Auxiliary1019
end Z6
