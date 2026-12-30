module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw
public import Z6.Foundations.TreeGraphBounds
public import Z6.Concentration.TreeConsumersAux
import Z6.Bridge.Law

/-! `Z6.rooted_moment_tree_bound` and `Z6.four_point_tree_bound`, derived from `Z6.tree_graph_bounds`. -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

universe u

namespace Z6

/-- **Tree-graph inequality for the rooted tested `n`-th moment.** For `g ≥ 0` and `H_g(C, w) = ∑_(v ∈
C) g(v - w)`, below `β_c`, the rooted moment `Ẽ H_g^n` is at most `χ⁻¹` times the sum, over the
free volume vertex `x` and the tested vertices `v₁, …, v_n` (weighted by `∏ g(vᵢ)`), of the rooted
tree-graph bound of `tree_graph_bounds` with root `0` and the `n + 1` marks `x, v₁, …, v_n`: trees
on `n + 2` vertices. -/
theorem rooted_moment_tree_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : (Fin 6 → ℤ) → ℝ≥0∞) (n : ℕ) :
    ∫⁻ p, (∑' v : p.1, g ((v : Fin 6 → ℤ) - p.2)) ^ n ∂rootedLaw L β ≤
      (susceptibility L β)⁻¹ *
        ∑' (x : Fin 6 → ℤ) (v : Fin n → Fin 6 → ℤ), (∏ i, g (v i)) *
          ∑' H : ↥(binaryHierarchies (n + 1)),
            ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ //
                ∀ i, zH ⟨{i}, TreeGraph.sing_mem H i⟩ = (Fin.cons x v : Fin (n + 1) → Fin 6 → ℤ) i},
              ∏ A : ↥H.1, twoPoint L β (zH.1 A - (TreeGraph.parOf H.1 A).elim 0 zH.1) := by
  classical
  have hinv : ∀ (A : Set (Fin 6 → ℤ)) (w x : Fin 6 → ℤ),
      ∑' v : ((· + x) '' A : Set (Fin 6 → ℤ)), g ((v : Fin 6 → ℤ) - (w + x)) =
        ∑' v : A, g ((v : Fin 6 → ℤ) - w) := by
    intro A w x
    rw [tsum_subtype ((· + x) '' A) fun v => g (v - (w + x)),
      tsum_subtype A fun v => g (v - w), ← (Equiv.addRight x).tsum_eq]
    refine tsum_congr fun v => ?_
    have hm : (v + x ∈ (· + x) '' A) ↔ v ∈ A := by simp
    simp only [Set.indicator_apply, Equiv.coe_addRight, hm, add_sub_add_right_eq_sub]
  rw [lintegral_rootedLaw_of_invariant hβ (fun p => (∑' v : p.1, g ((v : Fin 6 → ℤ) - p.2)) ^ n)
    fun A w x => by simp only [hinv], div_eq_mul_inv, mul_comm]
  gcongr
  simp only [sub_zero]
  calc ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * (∑' v : cluster ω 0, g (v : Fin 6 → ℤ)) ^ n
        ∂percolationMeasure L β
      = ∑' (x : Fin 6 → ℤ) (v : Fin n → Fin 6 → ℤ), ∫⁻ ω, (∏ i, g (v i)) *
          (if ∀ i : Fin (n + 1), (Fin.cons x v : Fin (n + 1) → Fin 6 → ℤ) i ∈ cluster ω 0
            then 1 else 0) ∂percolationMeasure L β := by
        simp_rw [Auxiliary18.encard_mul_pow_tsum]
        have hm : ∀ (x : Fin 6 → ℤ) (v : Fin n → Fin 6 → ℤ), Measurable fun ω : Bond → Bool =>
            (∏ i, g (v i)) *
              (if ∀ i : Fin (n + 1), (Fin.cons x v : Fin (n + 1) → Fin 6 → ℤ) i ∈ cluster ω 0
                then (1 : ℝ≥0∞) else 0) := fun x v =>
          measurable_const.mul (Measurable.ite (Auxiliary18.measurableSet_all_mem _) measurable_const
            measurable_const)
        rw [lintegral_tsum fun x => (Measurable.tsum fun v => hm x v).aemeasurable]
        refine tsum_congr fun x => ?_
        rw [lintegral_tsum fun v => (hm x v).aemeasurable]
    _ ≤ ∑' (x : Fin 6 → ℤ) (v : Fin n → Fin 6 → ℤ), (∏ i, g (v i)) *
          ∑' H : ↥(binaryHierarchies (n + 1)),
            ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ //
                ∀ i, zH ⟨{i}, TreeGraph.sing_mem H i⟩ =
                  (Fin.cons x v : Fin (n + 1) → Fin 6 → ℤ) i},
              ∏ A : ↥H.1, twoPoint L β (zH.1 A - (TreeGraph.parOf H.1 A).elim 0 zH.1) := by
        refine tsum_le_tsum fun x => tsum_le_tsum fun v => ?_
        rw [lintegral_const_mul _ (Measurable.ite (Auxiliary18.measurableSet_all_mem _) measurable_const
            measurable_const)]
        refine mul_le_mul_right ?_ _
        have h := (tree_graph_bounds L β ∅).1 (k := n + 1) (by omega) 0
          (Fin.cons x v : Fin (n + 1) → Fin 6 → ℤ)
        simp only [Auxiliary18.closeAt_empty] at h
        refine le_trans (le_of_eq ?_) h
        rw [← lintegral_indicator_one (Auxiliary18.measurableSet_all_mem _)]
        refine lintegral_congr fun ω => ?_
        simp [Set.indicator_apply]

/-- **Four-point tree-graph bound for the tested pair energy.** For a real even kernel `g` with finite
`ℓ²` norm, `a > 0`, and `g^>` the part of `|g|` above height `a ξ⁻⁶`, with `E_h(A) = |A|⁻¹ ∑_(x,y
∈ A) h(x - y)`: `Ê[(ξ⁶ E_(g^>)/ζ)²] ≤ 3 V⁻² (∫ |ĝ^>| φ² dν)²`. It is the four-point case (`k = 3`,
three shapes) of `tree_graph_bounds`, summed with the middle edge bounded by `χ`. -/
theorem four_point_tree_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : (Fin 6 → ℤ) → ℝ) (hg_even : ∀ x, g (-x) = g x) (hg2 : Summable fun x => g x ^ 2)
    {a : ℝ} (ha : 0 < a) (gt : (Fin 6 → ℤ) → ℝ)
    (hgt : ∀ x, gt x = if a / corrLength L β ^ 6 < |g x| then |g x| else 0) :
    volumeBiased L β (fun A => ENNReal.ofReal
        ((corrLength L β ^ 6 *
            ((((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, gt ((x : Fin 6 → ℤ) - y))) /
          zetaReal L β) ^ 2)) ≤
      3 * ENNReal.ofReal ((flowV L β ^ 2)⁻¹) *
        (∫⁻ θ, ‖∑' x, (gt x : ℂ) • mFourier x θ‖ₑ * ENNReal.ofReal (phi L β θ ^ 2)
          ∂nuMeasure L β) ^ 2 := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχpos := chiReal_pos hβ'
  by_cases h0 : corrLength L β = 0
  · have hF0 : (fun A : Set (Fin 6 → ℤ) => ENNReal.ofReal
        ((corrLength L β ^ 6 *
            ((((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, gt ((x : Fin 6 → ℤ) - y))) /
          zetaReal L β) ^ 2)) = fun _ => 0 := by
      funext A; simp [h0]
    rw [hF0]
    simp [volumeBiased]
  have hξpos : 0 < corrLength L β := lt_of_le_of_ne (corrLength_nonneg L β) (Ne.symm h0)
  have hc0 : 0 < a / corrLength L β ^ 6 := by positivity
  have hT := Auxiliary18.finite_big hg2 hc0
  have hgt0 : ∀ x, 0 ≤ gt x := fun x => by
    rw [hgt]; split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  have hev : ∀ x, gt (-x) = gt x := fun x => by simp only [hgt, hg_even]
  have hS : ∀ x ∉ hT.toFinset, gt x = 0 := fun x hx => by
    rw [hgt]
    have : ¬ a / corrLength L β ^ 6 < |g x| := by simpa using hx
    simp [this]
  rw [show (fun A : Set (Fin 6 → ℤ) => ENNReal.ofReal
        ((corrLength L β ^ 6 *
            ((((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, gt ((x : Fin 6 → ℤ) - y))) /
          zetaReal L β) ^ 2)) = fun A : Set (Fin 6 → ℤ) => ENNReal.ofReal
        ((corrLength L β ^ 6 / zetaReal L β * ((((A.encard : ℝ≥0∞).toReal)⁻¹ *
          ∑' x : A, ∑' y : A, gt ((x : Fin 6 → ℤ) - y)))) ^ 2) from by
      funext A; rw [mul_div_right_comm]]
  rw [Auxiliary18.vb_eq_rooted hβ hgt0]
  refine (Auxiliary18.rooted_bound hβ hgt0 hev hT.toFinset hS _).trans ?_
  simp only [nuMeasure, lintegral_smul_measure, smul_eq_mul]
  have hconst : ENNReal.ofReal ((corrLength L β ^ 6 / zetaReal L β) ^ 2) *
      ENNReal.ofReal (chiReal L β ^ 2) * ENNReal.ofReal (chiReal L β ^ 2) =
      ENNReal.ofReal ((flowV L β ^ 2)⁻¹) * ENNReal.ofReal (corrLength L β ^ 6) *
        ENNReal.ofReal (corrLength L β ^ 6) := by
    have hξ6 : 0 ≤ corrLength L β ^ 6 := by positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold flowV
    by_cases hζ : zetaReal L β = 0
    · simp [hζ]
    · field_simp
  calc _ = 3 * (ENNReal.ofReal ((corrLength L β ^ 6 / zetaReal L β) ^ 2) *
        ENNReal.ofReal (chiReal L β ^ 2) * ENNReal.ofReal (chiReal L β ^ 2)) *
        (∫⁻ θ : UnitAddTorus (Fin 6), ‖∑' x, (gt x : ℂ) * mFourier x θ‖ₑ *
          ENNReal.ofReal (phi L β θ ^ 2)) *
        (∫⁻ θ : UnitAddTorus (Fin 6), ‖∑' x, (gt x : ℂ) * mFourier x θ‖ₑ *
          ENNReal.ofReal (phi L β θ ^ 2)) := by ring
    _ ≤ _ := le_of_eq (by rw [hconst]; ring)

end Z6
