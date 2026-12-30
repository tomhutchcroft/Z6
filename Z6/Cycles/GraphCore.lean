module

public import Mathlib

/-!
# Graph core: simple paths between two labels, theta or figure eight

Pure finite graph theory on Mathlib's `SimpleGraph`. A chord, or an ear found through the cycle
through that edge (not a bridge), gives a theta, or a cycle meeting `C` in one vertex.
-/

public section

namespace Z6

open SimpleGraph

namespace Auxiliary16

variable {V : Type*} {G : SimpleGraph V}

theorem support_eq_cons' {a b : V} (p : G.Walk a b) : p.support = a :: p.support.tail := by
  cases p <;> simp

theorem isPath_append_of {a b c : V} {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath)
    (hq : q.IsPath) (h : ∀ x ∈ p.support, x ∈ q.support → x = b) : (p.append q).IsPath := by
  rw [Walk.isPath_def] at *
  rw [Walk.support_append, List.nodup_append]
  refine ⟨hp, ?_, ?_⟩
  · exact hq.sublist (List.tail_sublist _)
  · intro x hx y hy hxy
    subst hxy
    have hxb := h x hx (List.mem_of_mem_tail hy)
    subst hxb
    rw [support_eq_cons' q] at hq
    exact (List.nodup_cons.1 hq).1 hy

theorem first_hit [DecidableEq V] {x y : V} (S : Set V) (w : G.Walk x y) (hy : y ∈ S) :
    ∃ z, z ∈ S ∧ ∃ (r : G.Walk x z) (s : G.Walk z y), w = r.append s ∧
      ∀ v ∈ r.support, v ∈ S → v = z := by
  classical
  induction w with
  | nil => exact ⟨_, hy, Walk.nil, Walk.nil, rfl, by simp⟩
  | @cons a b c h w ih =>
    by_cases hx : a ∈ S
    · exact ⟨a, hx, Walk.nil, Walk.cons h w, rfl, by simp⟩
    · obtain ⟨z, hz, r, s, hrs, hr⟩ := ih hy
      refine ⟨z, hz, Walk.cons h r, s, by simp [hrs], ?_⟩
      intro v hv hvS
      rcases (by simpa using hv : v = a ∨ v ∈ r.support) with rfl | hv
      · exact absurd hvS hx
      · exact hr v hv hvS

end Auxiliary16

/-- **Simple paths between two labels.** In a graph where `b` is connected to the labels, every vertex
of a simple path between two labels `x, y` lies on a simple path from `b` to `x` or on a simple
path from `b` to `y`. -/
theorem simple_path_union {V : Type*} (G : SimpleGraph V) {b x y : V} (hb : G.Reachable b x)
    (p : G.Walk x y) (hp : p.IsPath) :
    ∀ w ∈ p.support,
      (∃ q : G.Walk b x, q.IsPath ∧ w ∈ q.support) ∨
        (∃ q : G.Walk b y, q.IsPath ∧ w ∈ q.support) := by
  classical
  intro w hw
  obtain ⟨q0⟩ := hb
  obtain ⟨z, hz, r, s, -, hr⟩ := Auxiliary16.first_hit {v | v ∈ p.support} q0 p.start_mem_support
  have hzS : z ∈ p.support := hz
  have hr' : ∀ v ∈ r.bypass.support, v ∈ p.support → v = z :=
    fun v hv hvS => hr v (Walk.support_bypass_subset_support _ hv) hvS
  have hrp : r.bypass.IsPath := r.bypass_isPath
  have htu : (p.takeUntil z hzS).IsPath := hp.takeUntil hzS
  have hdu : (p.dropUntil z hzS).IsPath := hp.dropUntil hzS
  have hw' : w ∈ (p.takeUntil z hzS).support ∨ w ∈ (p.dropUntil z hzS).support := by
    have := p.take_spec hzS
    rw [← this, Walk.mem_support_append_iff] at hw
    exact hw
  rcases hw' with h1 | h1
  · left
    refine ⟨r.bypass.append (p.takeUntil z hzS).reverse, ?_, ?_⟩
    · refine Auxiliary16.isPath_append_of hrp htu.reverse ?_
      intro v hv hv2
      exact hr' v hv (Walk.support_takeUntil_subset_support _ _ (by simpa using hv2))
    · rw [Walk.mem_support_append_iff]; right; simpa using h1
  · right
    refine ⟨r.bypass.append (p.dropUntil z hzS), ?_, ?_⟩
    · refine Auxiliary16.isPath_append_of hrp hdu ?_
      intro v hv hv2
      exact hr' v hv (Walk.support_dropUntil_subset_support _ _ hv2)
    · rw [Walk.mem_support_append_iff]; right; exact h1

end Z6
