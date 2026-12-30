module

public import Z6.Statements.Cluster
public import Mathlib.Data.Set.Card

/-!
# Monotonicity of pivotal tests

For a bond configuration `ω` and two sites `u`, `v` that are connected, a bond is pivotal for the
connection when it is open and closing it disconnects `u` from `v`. Opening bonds can only
decrease the set of pivotal bonds between connected labels, hence a nonnegative test that is
nonincreasing in the pivotal distance (the number of pivotal bonds), extended by zero when some
label pair is disconnected, is increasing under opening bonds. The statements are for all
configurations (the whole bond carrier).
-/

@[expose] public section

namespace Z6

/-- The bonds pivotal for the connection of `u` and `v` in `ω`: open bonds whose closing
disconnects `v` from `u` (and which are only considered when `u` and `v` are connected). -/
def pivotalBonds (ω : Bond → Bool) (u v : Fin 6 → ℤ) : Set Bond :=
  {e | ω e = true ∧ v ∈ cluster ω u ∧ v ∉ cluster (Function.update ω e false) u}

/-- The pivotal distance between `u` and `v`: the number of pivotal bonds. -/
noncomputable def pivotalDist (ω : Bond → Bool) (u v : Fin 6 → ℤ) : ℕ :=
  (pivotalBonds ω u v).ncard

theorem cluster_mono {ω ω' : Bond → Bool} (h : ω ≤ ω') (x : Fin 6 → ℤ) :
    cluster ω x ⊆ cluster ω' x := by
  intro y hy
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail ⟨hab.1, Bool.le_iff_imp.1 (h _) hab.2⟩

theorem update_false_le_update_false {ω ω' : Bond → Bool} (h : ω ≤ ω') (e : Bond) :
    Function.update ω e false ≤ Function.update ω' e false := by
  intro x
  by_cases hx : x = e
  · subst hx
    simp
  · simpa [Function.update_of_ne hx] using h x

theorem pivotalBonds_finite {ω : Bond → Bool} {u v : Fin 6 → ℤ} (h : v ∈ cluster ω u) :
    (pivotalBonds ω u v).Finite := by
  have key : ∀ y, y ∈ cluster ω u → ∃ F : Finset Bond, ∀ e, e ∉ F →
      y ∈ cluster (Function.update ω e false) u := by
    intro y hy
    induction hy with
    | refl => exact ⟨∅, fun e _ => Relation.ReflTransGen.refl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨F, hF⟩ := ih
      obtain ⟨hne, hyz⟩ := hyz
      refine ⟨insert ⟨s(y, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ F, fun e he => ?_⟩
      refine (hF e fun hh => he (Finset.mem_insert_of_mem hh)).tail ⟨hne, ?_⟩
      have hne' : (⟨s(y, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ≠ e :=
        fun hh => he (hh ▸ Finset.mem_insert_self _ _)
      rw [Function.update_of_ne hne']
      exact hyz
  obtain ⟨F, hF⟩ := key v h
  refine F.finite_toSet.subset fun e he => ?_
  by_contra hnot
  exact he.2.2 (hF e hnot)

theorem pivotalBonds_antitone {ω ω' : Bond → Bool} (h : ω ≤ ω') {u v : Fin 6 → ℤ}
    (hc : v ∈ cluster ω u) : pivotalBonds ω' u v ⊆ pivotalBonds ω u v := by
  rintro e ⟨-, -, hnot⟩
  have hω : ω e = true := by
    by_contra hω
    have hω' : ω e = false := by simpa using hω
    refine hnot (cluster_mono (fun x => ?_) u hc)
    by_cases hx : x = e
    · subst hx
      simp [hω']
    · simpa [Function.update_of_ne hx] using h x
  exact ⟨hω, hc, fun hh => hnot (cluster_mono (update_false_le_update_false h e) u hh)⟩

/-- Opening bonds can only decrease the number of pivotal bonds between connected labels. -/
theorem pivotalDist_antitone {ω ω' : Bond → Bool} (h : ω ≤ ω') {u v : Fin 6 → ℤ}
    (hc : v ∈ cluster ω u) : pivotalDist ω' u v ≤ pivotalDist ω u v :=
  Set.ncard_le_ncard (pivotalBonds_antitone h hc) (pivotalBonds_finite hc)

end Z6

end
