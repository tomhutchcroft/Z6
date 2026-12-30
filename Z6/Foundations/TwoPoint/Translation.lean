module

public import Z6.Statements.PercolationMeasure
public import Z6.Statements.Cluster

/-!
# Translation invariance of the percolation measure

Translation by `a ∈ ℤ⁶` acts on bonds (`bondTranslate`) and on configurations (`shiftConfig a ω`,
the configuration `ω` moved by `a`). This is used for the symmetry `τ(-x) = τ(x)` of the two-point
function and for the mass-transport form of the rooted law.

Connectivity is symmetric (`mem_cluster_comm`) and clusters are blocks of a partition
(`cluster_eq_of_mem`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

/-- Translation of bonds by `a`: `⟨x, y⟩ ↦ ⟨x + a, y + a⟩`. -/
def bondTranslate (a : Fin 6 → ℤ) : Bond ≃ Bond where
  toFun e := ⟨e.1.map (· + a), (Sym2.isDiag_map (add_left_injective a)).not.mpr e.2⟩
  invFun e := ⟨e.1.map (· + -a), (Sym2.isDiag_map (add_left_injective (-a))).not.mpr e.2⟩
  left_inv e := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y => simp
  right_inv e := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y => simp

theorem bondTranslate_mk (a x y : Fin 6 → ℤ) (h : ¬ (s(x, y) : Sym2 (Fin 6 → ℤ)).IsDiag) :
    bondTranslate a ⟨s(x, y), h⟩ =
      ⟨s(x + a, y + a), (Sym2.isDiag_map (add_left_injective a)).not.mpr h⟩ :=
  rfl

/-- The configuration `ω` moved by `a`: the bond `⟨x + a, y + a⟩` has the state of `⟨x, y⟩`. -/
noncomputable def shiftConfig (a : Fin 6 → ℤ) : (Bond → Bool) ≃ᵐ (Bond → Bool) :=
  MeasurableEquiv.piCongrLeft (fun _ => Bool) (bondTranslate a)

theorem shiftConfig_apply_bondTranslate (a : Fin 6 → ℤ) (ω : Bond → Bool) (e : Bond) :
    shiftConfig a ω (bondTranslate a e) = ω e :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bool) (bondTranslate a) ω e

/-- An independent product of laws on bonds that is invariant under `bondTranslate a` is
invariant under `shiftConfig a`. -/
theorem infinitePi_map_shiftConfig (μ : Bond → Measure Bool) [∀ e, IsProbabilityMeasure (μ e)]
    (a : Fin 6 → ℤ) (hμ : ∀ e, μ (bondTranslate a e) = μ e) :
    (Measure.infinitePi μ).map (shiftConfig a) = Measure.infinitePi μ := by
  have h : (fun e => μ (bondTranslate a e)) = μ := funext hμ
  nth_rw 1 [← h]
  exact Measure.infinitePi_map_piCongrLeft μ (bondTranslate a)

/-- **Translation invariance.** The percolation measure is invariant under every translation. -/
theorem map_shiftConfig_percolationMeasure (L : ℕ) (β : ℝ≥0) (a : Fin 6 → ℤ) :
    (percolationMeasure L β).map (shiftConfig a) = percolationMeasure L β := by
  unfold percolationMeasure
  refine infinitePi_map_shiftConfig _ a fun e => ?_
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [bondTranslate_mk, Sym2.lift_mk, add_sub_add_right_eq_sub]

theorem measurePreserving_shiftConfig (L : ℕ) (β : ℝ≥0) (a : Fin 6 → ℤ) :
    MeasurePreserving (shiftConfig a) (percolationMeasure L β) (percolationMeasure L β) :=
  ⟨(shiftConfig a).measurable, map_shiftConfig_percolationMeasure L β a⟩

/-- The open-bond adjacency relation whose reflexive-transitive closure defines `cluster`. -/
theorem shiftConfig_adj_iff (a : Fin 6 → ℤ) (ω : Bond → Bool) (u v : Fin 6 → ℤ) :
    (∃ h : u + a ≠ v + a,
        shiftConfig a ω ⟨s(u + a, v + a), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) ↔
      ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true := by
  constructor
  · rintro ⟨h, h'⟩
    have hne : u ≠ v := fun huv => h (by rw [huv])
    refine ⟨hne, ?_⟩
    rw [← shiftConfig_apply_bondTranslate a ω, bondTranslate_mk]
    exact h'
  · rintro ⟨h, h'⟩
    refine ⟨fun huv => h (add_right_cancel huv), ?_⟩
    have := shiftConfig_apply_bondTranslate a ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩
    rw [bondTranslate_mk] at this
    rw [this]
    exact h'

/-- Membership in a moved cluster. -/
theorem add_mem_cluster_shiftConfig_iff (a : Fin 6 → ℤ) (ω : Bond → Bool) (x y : Fin 6 → ℤ) :
    y + a ∈ cluster (shiftConfig a ω) (x + a) ↔ y ∈ cluster ω x := by
  simp only [cluster, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h' : Relation.ReflTransGen (fun u v : Fin 6 → ℤ =>
        ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) ((x + a) - a)
        ((y + a) - a) := Relation.ReflTransGen.lift (fun z : Fin 6 → ℤ => z - a) (fun u v huv => by
      have huv' : ∃ h : (u - a) + a ≠ (v - a) + a, shiftConfig a ω
          ⟨s((u - a) + a, (v - a) + a), Sym2.mk_isDiag_iff.not.mpr h⟩ = true := by
        simpa only [sub_add_cancel] using huv
      exact (shiftConfig_adj_iff a ω _ _).1 huv') _ _ h
    simpa only [add_sub_cancel_right] using h'
  · intro h
    exact Relation.ReflTransGen.lift (fun z : Fin 6 → ℤ => z + a)
      (fun u v huv => (shiftConfig_adj_iff a ω u v).2 huv) _ _ h

/-- **Clusters are carried along translations.** -/
theorem cluster_shiftConfig (a : Fin 6 → ℤ) (ω : Bond → Bool) (x : Fin 6 → ℤ) :
    cluster (shiftConfig a ω) (x + a) = (· + a) '' cluster ω x := by
  ext z
  constructor
  · intro hz
    refine ⟨z - a, ?_, sub_add_cancel z a⟩
    rw [← add_mem_cluster_shiftConfig_iff a ω, sub_add_cancel]
    exact hz
  · rintro ⟨y, hy, rfl⟩
    exact (add_mem_cluster_shiftConfig_iff a ω x y).2 hy

/-- **Translation covariance of cluster functionals.** For every functional `Φ` of a set of
sites (no measurability needed), `𝔼 Φ(K_(x+a)) = 𝔼 Φ(K_x + a)`. -/
theorem lintegral_cluster_add (L : ℕ) (β : ℝ≥0) (x a : Fin 6 → ℤ)
    (Φ : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ ω, Φ (cluster ω (x + a)) ∂percolationMeasure L β =
      ∫⁻ ω, Φ ((· + a) '' cluster ω x) ∂percolationMeasure L β := by
  rw [← (measurePreserving_shiftConfig L β a).lintegral_comp_emb
    (shiftConfig a).measurableEmbedding]
  simp only [cluster_shiftConfig]

/-- Open connectivity is symmetric. -/
theorem mem_cluster_comm (ω : Bond → Bool) (x y : Fin 6 → ℤ) :
    y ∈ cluster ω x ↔ x ∈ cluster ω y := by
  have hsymm : Std.Symm (fun a b : Fin 6 → ℤ =>
      ∃ h : a ≠ b, ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) := by
    refine ⟨?_⟩
    rintro a b ⟨h, h'⟩
    refine ⟨h.symm, ?_⟩
    have he : (⟨s(b, a), Sym2.mk_isDiag_iff.not.mpr h.symm⟩ : Bond) =
        ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ := Subtype.ext Sym2.eq_swap
    rw [he]
    exact h'
  simp only [cluster, Set.mem_ofPred_eq]
  exact ⟨fun h => Std.Symm.symm _ _ h, fun h => Std.Symm.symm _ _ h⟩

theorem mem_cluster_self (ω : Bond → Bool) (x : Fin 6 → ℤ) : x ∈ cluster ω x :=
  Relation.ReflTransGen.refl

/-- Clusters are the blocks of a partition. -/
theorem cluster_eq_of_mem {ω : Bond → Bool} {x y : Fin 6 → ℤ} (h : y ∈ cluster ω x) :
    cluster ω y = cluster ω x := by
  have hyx : x ∈ cluster ω y := (mem_cluster_comm ω x y).1 h
  ext z
  simp only [cluster, Set.mem_ofPred_eq] at h hyx ⊢
  exact ⟨fun hz => h.trans hz, fun hz => hyx.trans hz⟩

end Z6

end
