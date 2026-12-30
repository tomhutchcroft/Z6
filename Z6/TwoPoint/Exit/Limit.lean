module

public import Z6.TwoPoint.Exit.Rows
public import Z6.TwoPoint.Library

/-!
# Absorption and removal of the box
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Exit

/-- Absorption of finite quantities. -/
theorem absorb {T K c g J U N q : ℝ≥0∞} (hT : T ≠ ⊤) (hK : K ≠ ⊤) (hc : c ≠ ⊤) (hg : g ≠ ⊤)
    (hJ : J ≠ ⊤) (hU : U ≠ ⊤) (hN : N ≠ ⊤) (h0 : q ≤ (1 + K * J * U) * T) (hUq : U ≤ q)
    (h : q ≤ T + K * c * (g * q + (1 + K * J * U) * N))
    (hd : 0 < 1 - K.toReal * c.toReal * g.toReal -
      K.toReal * c.toReal * K.toReal * J.toReal * N.toReal) :
    U.toReal ≤ (T.toReal + K.toReal * c.toReal * N.toReal) /
      (1 - K.toReal * c.toReal * g.toReal -
        K.toReal * c.toReal * K.toReal * J.toReal * N.toReal) := by
  have hq : q ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) h0
  lift T to ℝ≥0 using hT
  lift K to ℝ≥0 using hK
  lift c to ℝ≥0 using hc
  lift g to ℝ≥0 using hg
  lift J to ℝ≥0 using hJ
  lift U to ℝ≥0 using hU
  lift N to ℝ≥0 using hN
  lift q to ℝ≥0 using hq
  simp only [ENNReal.coe_toReal] at hd ⊢
  have h1 : (q : ℝ) ≤ T + K * c * (g * q + (1 + K * J * U) * N) := by exact_mod_cast h
  have h2 : (U : ℝ) ≤ q := by exact_mod_cast hUq
  rw [le_div_iff₀ hd]
  have h3 : (K * c * K * J * N : ℝ) * U ≤ K * c * K * J * N * q :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 := mul_le_mul_of_nonneg_right h2 hd.le
  nlinarith

theorem box_mono {R R' : ℕ} (h : R ≤ R') (y : Pt) (ω : Config) :
    boxConfig R y ω ≤ boxConfig R' y ω := by
  intro e
  simp only [boxConfig]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (fun x hx i => (h1 x hx i).trans (by exact_mod_cast h)) h2
  · exact Bool.false_le _
  · exact le_rfl

/-- Every connection has a finite witness, hence lies in some box about `y`. -/
theorem box_exhaust (y : Pt) (ω : Config) {z : Pt} (hz : z ∈ cluster ω 0) :
    ∃ R, z ∈ cluster (boxConfig R y ω) 0 := by
  induction hz with
  | refl => exact ⟨0, mem_cluster_self _ _⟩
  | @tail a c _ hac ih =>
    obtain ⟨R, hR⟩ := ih
    obtain ⟨hne, ho⟩ := hac
    let S := ∑ i, ((a i - y i).natAbs + (c i - y i).natAbs)
    have hS (i : Fin 6) : (a i - y i).natAbs + (c i - y i).natAbs ≤ S :=
      Finset.single_le_sum (f := fun i => (a i - y i).natAbs + (c i - y i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    refine ⟨R + S, Relation.ReflTransGen.tail
      (cluster_mono (box_mono (Nat.le_add_right R S) y ω) 0 hR) ⟨hne, ?_⟩⟩
    simp only [boxConfig]
    rw [ite_eq_left]
    · exact ho
    · intro x hx i
      have := hS i
      rw [Int.abs_eq_natAbs]
      rcases Sym2.mem_iff.1 hx with rfl | rfl <;> exact Int.ofNat_le.2 (by omega)

theorem pE_tendsto (L : ℕ) (γ : ℝ≥0) (y : Pt) :
    Tendsto (fun R => pE L γ R ∅ 0 y) atTop (𝓝 (twoPoint L γ y)) := by
  have hm : Monotone fun R : ℕ => {ω : Config | y ∈ clusterOff ∅ (boxConfig R y ω) 0} := by
    intro R R' h ω hω
    refine ⟨hω.1, cluster_mono (fun e => ?_) 0 hω.2⟩
    rw [closeAt_empty, closeAt_empty]
    exact box_mono h y ω e
  have h := tendsto_measure_iUnion_atTop (μ := percolationMeasure L γ) hm
  have he : (⋃ R : ℕ, {ω : Config | y ∈ clusterOff ∅ (boxConfig R y ω) 0}) =
      {ω | y ∈ cluster ω 0} := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨R, hR⟩
      have h2 := hR.2
      rw [closeAt_empty] at h2
      refine cluster_mono (fun e => ?_) 0 h2
      simp only [boxConfig]
      split_ifs <;> simp
    · intro hy
      obtain ⟨R, hR⟩ := box_exhaust y ω hy
      exact ⟨R, Finset.notMem_empty _, by rwa [closeAt_empty]⟩
  rw [he] at h
  exact h

/-- Remove the box. -/
theorem box_limit (L : ℕ) (γ : ℝ≥0) (i : Fin 6) (b : ℝ) (M : ℝ≥0∞)
    (h : ∀ R, uE L γ R i b ∅ 0 ≤ M) : (∑' y, wE i b y * twoPoint L γ y) ≤ M := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_of_tendsto (tendsto_finsetSum s fun y _ =>
    ENNReal.Tendsto.const_mul (pE_tendsto L γ y) (Or.inr (wE_ne_top i b y)))
    (Eventually.of_forall fun R => ?_)
  exact (sum_le_tsum s).trans (h R)

end Z6.TwoPoint.Exit
end
