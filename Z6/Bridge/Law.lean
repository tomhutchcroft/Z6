module

public import Z6.Statements.PercolationMeasure
public import Z6.Statements.Cluster
public import PercLib.Percolation.Bond.Intensity.Defs
public import PercLib.Analysis.SpreadOutWalk.Defs
import PercLib.Percolation.Bond.Susceptibility
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-! This file provides

* `boxKernel L : Sym2 (Fin 6 → ℤ) → ℝ≥0`, the pair intensity `s(x, y) ↦ J_L(y - x)`, and
`interaction_eq_boxStep`: our `interaction` is PercLib's `boxStep 6`;
* the measurable maps `toBondConfig : Config → (Bond → Bool)` and `ofBondConfig : (Bond → Bool) →
Config` with `toBondConfig ∘ ofBondConfig = id`;
* `percolationMeasure_eq_map` (the law): `percolationMeasure L β` is the push-forward of PercLib's
`law (intensityProfile (boxKernel L) β)` under `toBondConfig`;
* `cluster_toBondConfig`, `cluster_eq_ofBondConfig` (the clusters agree);
* `lintegral_cluster_eq` (integral transfer for any measurable functional of the cluster). -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Z6.Bridge

open PercLib.Percolation.Bond

/-! ### The interaction and the box kernel -/

theorem interaction_nonneg (L : ℕ) (x : Fin 6 → ℤ) : 0 ≤ interaction L x := by
  unfold interaction
  split_ifs <;> positivity

theorem interaction_neg (L : ℕ) (x : Fin 6 → ℤ) : interaction L (-x) = interaction L x := by
  simp only [interaction, ne_eq, neg_eq_zero, Pi.neg_apply, abs_neg]

/-- Our interaction is PercLib's uniform box step in dimension six. -/
theorem interaction_eq_boxStep (L : ℕ) : interaction L = PercLib.Analysis.boxStep 6 L := by
  classical
  funext x
  rw [PercLib.Analysis.boxStep_apply]
  unfold interaction
  split_ifs <;> rfl

/-- The box kernel on unordered pairs: `boxKernel L s(x, y) = J_L(y - x)`. -/
@[expose] noncomputable def boxKernel (L : ℕ) : Sym2 (Fin 6 → ℤ) → ℝ≥0 :=
  Sym2.lift ⟨fun x y => (interaction L (y - x)).toNNReal, fun x y => by
    change (interaction L (y - x)).toNNReal = (interaction L (x - y)).toNNReal
    rw [← neg_sub x y, interaction_neg]⟩

theorem boxKernel_mk (L : ℕ) (x y : Fin 6 → ℤ) :
    boxKernel L s(x, y) = (interaction L (y - x)).toNNReal := rfl

theorem coe_boxKernel_mk (L : ℕ) (x y : Fin 6 → ℤ) :
    (boxKernel L s(x, y) : ℝ) = interaction L (y - x) := by
  rw [boxKernel_mk, Real.coe_toNNReal _ (interaction_nonneg L _)]

/-! ### Configurations -/

open Classical in
/-- PercLib configuration (set of open pairs) to our configuration (open indicator of each
non-diagonal bond). -/
@[expose] noncomputable def toBondConfig (ω : Config (Fin 6 → ℤ)) : Bond → Bool :=
  fun e => decide (e.1 ∈ ω)

/-- Our configuration to a PercLib configuration: the set of open non-diagonal pairs. -/
@[expose] def ofBondConfig (ω : Bond → Bool) : Config (Fin 6 → ℤ) :=
  {e | ∃ h : ¬ e.IsDiag, ω ⟨e, h⟩ = true}

theorem toBondConfig_apply (ω : Config (Fin 6 → ℤ)) (e : Bond) :
    toBondConfig ω e = true ↔ e.1 ∈ ω := by
  simp [toBondConfig]

theorem mem_ofBondConfig (ω : Bond → Bool) (e : Sym2 (Fin 6 → ℤ)) :
    e ∈ ofBondConfig ω ↔ ∃ h : ¬ e.IsDiag, ω ⟨e, h⟩ = true := Iff.rfl

theorem toBondConfig_ofBondConfig (ω : Bond → Bool) : toBondConfig (ofBondConfig ω) = ω := by
  funext e
  rcases e with ⟨e, he⟩
  cases hω : ω ⟨e, he⟩
  · rw [Bool.eq_false_iff]
    intro h
    obtain ⟨h', h''⟩ := (toBondConfig_apply _ _).1 h
    rw [hω] at h''
    exact Bool.false_ne_true h''
  · exact (toBondConfig_apply _ _).2 ⟨he, hω⟩

theorem measurable_toBondConfig : Measurable toBondConfig := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  exact (measurable_from_top (f := fun P : Prop => decide P)).comp (measurable_set_mem e.1)

theorem measurable_ofBondConfig : Measurable ofBondConfig := by
  refine Measurable.of_mem fun e => ?_
  by_cases he : e.IsDiag
  · have : (fun ω : Bond → Bool => e ∈ ofBondConfig ω) = fun _ => False := by
      funext ω
      simp only [mem_ofBondConfig, eq_iff_iff, iff_false, not_exists]
      exact fun h => absurd he h
    rw [this]
    exact measurable_const
  · have : (fun ω : Bond → Bool => e ∈ ofBondConfig ω) = fun ω => ω ⟨e, he⟩ = true := by
      funext ω
      simp only [mem_ofBondConfig, eq_iff_iff]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨he, h⟩⟩
    rw [this]
    exact (measurable_from_top (f := fun b : Bool => b = true)).comp
      (measurable_pi_apply (⟨e, he⟩ : Bond))

/-! ### The law -/

/-- **The law.** Our percolation measure is the push-forward of PercLib's bond law for the
profile `intensityProfile (boxKernel L) β` under `toBondConfig`. -/
theorem percolationMeasure_eq_map (L : ℕ) (β : ℝ≥0) :
    percolationMeasure L β =
      (law (intensityProfile (boxKernel L) β)).map toBondConfig := by
  classical
  set q := intensityProfile (boxKernel L) β
  have hlaw : law q = (Measure.infinitePi fun i : Sym2 (Fin 6 → ℤ) =>
      bernoulliMeasure True False (q i)).map (fun P : Sym2 (Fin 6 → ℤ) → Prop => {i | P i}) :=
    PercLib.Probability.prodBernoulli_eq_map q
  have hrestr : (Measure.infinitePi fun i : Sym2 (Fin 6 → ℤ) =>
      bernoulliMeasure True False (q i)).map (fun P (e : Bond) => P e.1) =
      Measure.infinitePi fun e : Bond => bernoulliMeasure True False (q e.1) :=
    Measure.infinitePi_map_restrict' (fun i => bernoulliMeasure True False (q i))
      (I := {e : Sym2 (Fin 6 → ℤ) | ¬ e.IsDiag})
  have hdec : (Measure.infinitePi fun e : Bond => bernoulliMeasure True False (q e.1)).map
      (fun x e => decide (x e)) =
      Measure.infinitePi fun e : Bond => bernoulliMeasure true false (q e.1) := by
    rw [Measure.infinitePi_map_pi (fun e : Bond => bernoulliMeasure True False (q e.1))
      (f := fun _ (P : Prop) => decide P) (fun _ => measurable_from_top)]
    congr 1
    funext e
    rw [map_bernoulliMeasure' _ _ measurable_from_top]
    simp
  have hcomp : toBondConfig ∘ (fun P : Sym2 (Fin 6 → ℤ) → Prop => {i | P i}) =
      (fun (x : Bond → Prop) e => decide (x e)) ∘ (fun P (e : Bond) => P e.1) := by
    funext P e
    simp [toBondConfig]
  have hF : Measurable fun (x : Bond → Prop) (e : Bond) => decide (x e) :=
    measurable_pi_iff.mpr fun e =>
      (measurable_from_top (f := fun P : Prop => decide P)).comp (measurable_pi_apply e)
  have hG : Measurable fun (P : Sym2 (Fin 6 → ℤ) → Prop) (e : Bond) => P e.1 :=
    measurable_pi_iff.mpr fun e => measurable_pi_apply e.1
  rw [hlaw, Measure.map_map measurable_toBondConfig measurable_setOfPred, hcomp,
    ← Measure.map_map hF hG, hrestr, hdec]
  unfold percolationMeasure
  congr 1
  funext e
  congr 1
  apply Subtype.ext
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    simp only [q, intensityProfile, Sym2.lift_mk, coe_boxKernel_mk, neg_mul]

/-! ### Clusters -/

/-- The cluster of `x` in `toBondConfig ω` is PercLib's cluster of `x` in `ω`. -/
theorem cluster_toBondConfig (ω : Config (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    Z6.cluster (toBondConfig ω) x = PercLib.Percolation.Bond.cluster ω x := by
  ext y
  simp only [Z6.cluster, PercLib.Percolation.Bond.cluster, Set.mem_ofPred_eq,
    SimpleGraph.reachable_iff_reflTransGen]
  have hadj : (fun a b => ∃ h : a ≠ b,
      toBondConfig ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true) = (openGraph ω).Adj := by
    funext a b
    rw [openGraph_adj_iff, eq_iff_iff]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨(toBondConfig_apply _ _).1 h', h⟩
    · rintro ⟨h', h⟩
      exact ⟨h, (toBondConfig_apply _ _).2 h'⟩
  rw [hadj]

/-- The cluster of `x` in our configuration `ω` is PercLib's cluster in `ofBondConfig ω`. -/
theorem cluster_eq_ofBondConfig (ω : Bond → Bool) (x : Fin 6 → ℤ) :
    Z6.cluster ω x = PercLib.Percolation.Bond.cluster (ofBondConfig ω) x := by
  rw [← cluster_toBondConfig, toBondConfig_ofBondConfig]

theorem measurable_cluster (x : Fin 6 → ℤ) :
    Measurable fun ω : Bond → Bool => Z6.cluster ω x := by
  simp_rw [cluster_eq_ofBondConfig]
  exact (PercLib.Percolation.Bond.measurable_cluster x).comp measurable_ofBondConfig

/-- **Integral transfer.** For every measurable functional `Φ` of the cluster, the expectation
under our measure is the expectation of the PercLib cluster under PercLib's law. -/
theorem lintegral_cluster_eq (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ)
    {Φ : Set (Fin 6 → ℤ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (Z6.cluster ω x) ∂percolationMeasure L β =
      ∫⁻ ω, Φ (PercLib.Percolation.Bond.cluster ω x)
        ∂law (intensityProfile (boxKernel L) β) := by
  rw [percolationMeasure_eq_map, lintegral_map (f := fun ω => Φ (Z6.cluster ω x))
    (hΦ.comp (measurable_cluster x)) measurable_toBondConfig]
  simp_rw [cluster_toBondConfig]

end Z6.Bridge

end
