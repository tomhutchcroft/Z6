module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
public import Z6.Proofs.OddFirstDistinctGraphComparisonC21Aux

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-!
# The fixed-label comparison for the odd-root odd-first exposure

For fixed labels, the cell sum of the odd-first law is at most the cell sum of the
same-configuration law: group the tuples by their odd data, apply Harris to the even factors and
the independence of the odd clusters and the configuration off them.
-/

public section

namespace Z6
namespace Auxiliary2412

/-- Tuples of shapes with internal open bonds. -/
abbrev Tup (g : ContactGraph) : Type := Fin g.n → Finset Site × Finset Bond

/-- The odd part of one coordinate. -/
def opi (g : ContactGraph) (i : Fin g.n) (x : Finset Site × Finset Bond) :
    Finset Site × Finset Bond :=
  if g.odd i then x else (∅, ∅)

/-- The odd part of a tuple. -/
def op (g : ContactGraph) (t : Tup g) : Tup g := fun i => opi g i (t i)

/-- The union of the odd shapes of `t0`. -/
def U0 (g : ContactGraph) (t0 : Tup g) : Finset Site := g.oddUnion fun i => (t0 i).1

/-- The odd-cluster event of `t0`. -/
def J0 (g : ContactGraph) (t0 : Tup g) : Set Config :=
  Auxiliary164.Ex.joint g Set.univ (fun i => (t0 i).1) (fun i => (t0 i).2)

/-- The even weights. -/
noncomputable def psiE (g : ContactGraph) (Ψ : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞)
    (t0 : Tup g) (i : Fin g.n) (x : Finset Site × Finset Bond) : ℝ≥0∞ :=
  (if ((∅, ∅) : Finset Site × Finset Bond) = t0 i then 1 else 0) * Ψ i x.1 x.2

/-- The one-position factors. -/
noncomputable def Yf (g : ContactGraph) (Ψ : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞)
    (t0 : Tup g) (i : Fin g.n) (ω : Config) : ℝ≥0∞ :=
  if g.odd i then Ψ i (t0 i).1 (t0 i).2 else
    ∑' x, psiE g Ψ t0 i x *
      (Auxiliary164.Ex.cell (Set.univ \ (U0 g t0 : Set Site)) x.1 x.2).indicator 1 ω

theorem Yf_meas (g : ContactGraph) (Ψ : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞)
    (t0 : Tup g) (i : Fin g.n) : Measurable (Yf g Ψ t0 i) := by
  unfold Yf
  split_ifs
  · exact measurable_const
  · exact Measurable.tsum fun x =>
      (measurable_one.indicator (Auxiliary164.Ex.meas_cell _ _ _)).const_mul _

theorem op_odd {g : ContactGraph} {t t0 : Tup g} (h : op g t = t0) {i : Fin g.n}
    (hi : g.odd i = true) : t i = t0 i := by
  have := congrFun h i
  simpa [op, opi, hi] using this

theorem op_one {g : ContactGraph} {t t0 : Tup g} (h : op g t = t0) (i : Fin g.n) :
    (if opi g i (t i) = t0 i then (1 : ℝ≥0∞) else 0) = 1 :=
  ite_eq_left (congrFun h i)

theorem op_zero {g : ContactGraph} {t t0 : Tup g} (h : op g t ≠ t0) :
    ∏ i, (if opi g i (t i) = t0 i then (1 : ℝ≥0∞) else 0) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, opi g i (t i) ≠ t0 i := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem op_U {g : ContactGraph} {t t0 : Tup g} (h : op g t = t0) :
    g.oddUnion (fun i => (t i).1) = U0 g t0 :=
  oddUnion_congr fun i hi => by rw [op_odd h hi]

theorem op_J {g : ContactGraph} {t t0 : Tup g} (h : op g t = t0) :
    Auxiliary164.Ex.joint g Set.univ (fun i => (t i).1) (fun i => (t i).2) = J0 g t0 :=
  joint_congr _ fun i hi => by rw [op_odd h hi]; exact ⟨rfl, rfl⟩

/-- The left sum at fixed odd data. -/
theorem L_sum (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n)
    (hroot : g.odd root = true) (Ψ : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞)
    (Rt : Finset Site → ℝ≥0∞) (t0 : Tup g) :
    ∑' t : Tup g, (if op g t = t0 then
      Rt (t root).1 * (∏ i, Ψ i (t i).1 (t i).2) *
        (percolationMeasure L β (Auxiliary164.Ex.joint g Set.univ (fun i => (t i).1) (fun i => (t i).2)) *
          ∏ i, (if g.odd i = false then percolationMeasure L β (Auxiliary164.Ex.cell
            (Set.univ \ (g.oddUnion (fun i => (t i).1) : Set Site)) (t i).1 (t i).2) else 1))
        else 0) =
      Rt (t0 root).1 * percolationMeasure L β (J0 g t0) *
        ∏ i, ∫⁻ ω, Yf g Ψ t0 i ω ∂percolationMeasure L β := by
  set μ := percolationMeasure L β with hμ
  let h : Fin g.n → Finset Site × Finset Bond → ℝ≥0∞ := fun i x =>
    (if opi g i x = t0 i then 1 else 0) *
      (if g.odd i then Ψ i (t0 i).1 (t0 i).2 else
        Ψ i x.1 x.2 * μ (Auxiliary164.Ex.cell (Set.univ \ (U0 g t0 : Set Site)) x.1 x.2))
  have hLt : ∀ t : Tup g,
      (if op g t = t0 then Rt (t root).1 * (∏ i, Ψ i (t i).1 (t i).2) *
        (μ (Auxiliary164.Ex.joint g Set.univ (fun i => (t i).1) (fun i => (t i).2)) *
          ∏ i, (if g.odd i = false then μ (Auxiliary164.Ex.cell
            (Set.univ \ (g.oddUnion (fun i => (t i).1) : Set Site)) (t i).1 (t i).2) else 1))
        else 0) = Rt (t0 root).1 * μ (J0 g t0) * ∏ i, h i (t i) := by
    intro t
    by_cases hop : op g t = t0
    · rw [ite_eq_left hop, op_odd hop hroot, op_J hop, op_U hop]
      have : ∀ i, h i (t i) = Ψ i (t i).1 (t i).2 *
          (if g.odd i = false then μ (Auxiliary164.Ex.cell (Set.univ \ (U0 g t0 : Set Site))
            (t i).1 (t i).2) else 1) := by
        intro i
        simp only [h]
        rw [op_one hop i, one_mul]
        cases hi : g.odd i
        · simp
        · simp [op_odd hop hi]
      rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_mul_distrib]
      ring
    · rw [ite_eq_right hop]
      have : ∏ i, h i (t i) = (∏ i, (if opi g i (t i) = t0 i then (1 : ℝ≥0∞) else 0)) *
          ∏ i, (if g.odd i then Ψ i (t0 i).1 (t0 i).2 else Ψ i (t i).1 (t i).2 *
            μ (Auxiliary164.Ex.cell (Set.univ \ (U0 g t0 : Set Site)) (t i).1 (t i).2)) :=
        Finset.prod_mul_distrib
      rw [this, op_zero hop]
      simp
  have hsumx : ∀ i, ∑' x, h i x = ∫⁻ ω, Yf g Ψ t0 i ω ∂μ := by
    intro i
    cases hi : g.odd i
    · simp only [h, Yf, hi, Bool.false_eq_true, ↓reduceIte, opi]
      rw [lintegral_tsum fun x => ((measurable_one.indicator
        (Auxiliary164.Ex.meas_cell _ _ _)).const_mul (psiE g Ψ t0 i x)).aemeasurable]
      refine tsum_congr fun x => ?_
      rw [lintegral_const_mul _ (measurable_one.indicator (Auxiliary164.Ex.meas_cell _ _ _)),
        lintegral_indicator_one (Auxiliary164.Ex.meas_cell _ _ _)]
      simp only [psiE]
      ring
    · simp only [h, Yf, hi, ↓reduceIte, opi, lintegral_const, measure_univ, mul_one]
      rw [tsum_eq_single (t0 i)]
      · simp
      · intro x hx
        simp [hx]
  simp only [hLt]
  rw [ENNReal.tsum_mul_left, tsum_pi_prod g.n h]
  simp only [hsumx]

/-- The right sum at fixed odd data. -/
theorem R_sum (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (root : Fin g.n)
    (hroot : g.odd root = true) (Ψ : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞)
    (Rt : Finset Site → ℝ≥0∞) (t0 : Tup g) :
    ∑' t : Tup g, (if op g t = t0 then
      Rt (t root).1 * (∏ i, Ψ i (t i).1 (t i).2) *
        percolationMeasure L β {ω | ω ∈ Auxiliary164.Ex.joint g Set.univ (fun i => (t i).1)
          (fun i => (t i).2) ∧ ∀ i, g.odd i = false → ω ∈ Auxiliary164.Ex.cell
            (Set.univ \ (g.oddUnion (fun i => (t i).1) : Set Site)) (t i).1 (t i).2}
        else 0) =
      Rt (t0 root).1 * ∫⁻ ω, (J0 g t0).indicator 1 ω * ∏ i, Yf g Ψ t0 i ω
        ∂percolationMeasure L β := by
  set μ := percolationMeasure L β with hμ
  set E0 : Set Site := Set.univ \ (U0 g t0 : Set Site) with hE0
  let k : Fin g.n → Finset Site × Finset Bond → Config → ℝ≥0∞ := fun i x ω =>
    (if opi g i x = t0 i then 1 else 0) *
      (if g.odd i then Ψ i (t0 i).1 (t0 i).2 else
        Ψ i x.1 x.2 * (Auxiliary164.Ex.cell E0 x.1 x.2).indicator 1 ω)
  have hkm : ∀ i x, Measurable (k i x) := by
    intro i x
    show Measurable fun ω => _ * _
    refine Measurable.const_mul ?_ _
    by_cases hi : g.odd i = true
    · simp only [hi, ↓reduceIte]
      exact measurable_const
    · simp only [hi]
      exact (measurable_one.indicator (Auxiliary164.Ex.meas_cell _ _ _)).const_mul _
  have hJm : MeasurableSet (J0 g t0) := meas_joint g Set.univ _ _
  have hRt : ∀ t : Tup g,
      (if op g t = t0 then Rt (t root).1 * (∏ i, Ψ i (t i).1 (t i).2) *
        μ {ω | ω ∈ Auxiliary164.Ex.joint g Set.univ (fun i => (t i).1) (fun i => (t i).2) ∧
          ∀ i, g.odd i = false → ω ∈ Auxiliary164.Ex.cell
            (Set.univ \ (g.oddUnion (fun i => (t i).1) : Set Site)) (t i).1 (t i).2}
        else 0) = Rt (t0 root).1 * ∫⁻ ω, (J0 g t0).indicator 1 ω * ∏ i, k i (t i) ω ∂μ := by
    intro t
    by_cases hop : op g t = t0
    · rw [ite_eq_left hop, op_odd hop hroot, op_J hop, op_U hop, mul_assoc]
      congr 1
      let S : Set Config := {ω | ω ∈ J0 g t0 ∧ ∀ i, g.odd i = false →
        ω ∈ Auxiliary164.Ex.cell E0 (t i).1 (t i).2}
      have hSm : MeasurableSet S := by
        have : S = J0 g t0 ∩ ⋂ i, ⋂ (_ : g.odd i = false), Auxiliary164.Ex.cell E0 (t i).1 (t i).2 := by
          ext ω
          simp [S]
        rw [this]
        exact hJm.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
          Auxiliary164.Ex.meas_cell _ _ _)
      have hpt : ∀ ω, (J0 g t0).indicator 1 ω * ∏ i, k i (t i) ω =
          (∏ i, Ψ i (t i).1 (t i).2) * S.indicator 1 ω := by
        intro ω
        have hk : ∀ i, k i (t i) ω = Ψ i (t i).1 (t i).2 *
            (if g.odd i then 1 else (Auxiliary164.Ex.cell E0 (t i).1 (t i).2).indicator 1 ω) := by
          intro i
          simp only [k]
          rw [op_one hop i, one_mul]
          cases hi : g.odd i
          · simp
          · simp [op_odd hop hi]
        rw [Finset.prod_congr rfl fun i _ => hk i, Finset.prod_mul_distrib, mul_left_comm]
        congr 1
        by_cases hS : ω ∈ S
        · rw [Set.indicator_of_mem hS, Set.indicator_of_mem hS.1]
          simp only [Pi.one_apply, one_mul]
          refine Finset.prod_eq_one fun i _ => ?_
          cases hi : g.odd i
          · simp [Set.indicator_of_mem (hS.2 i hi)]
          · simp
        · rw [Set.indicator_of_notMem hS]
          by_cases hJ0 : ω ∈ J0 g t0
          · rw [Set.indicator_of_mem hJ0, Pi.one_apply, one_mul]
            obtain ⟨i, hi⟩ := not_forall.1 fun h => hS ⟨hJ0, h⟩
            obtain ⟨hi, hc⟩ := not_imp.1 hi
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hc])
          · rw [Set.indicator_of_notMem hJ0, zero_mul]
      rw [lintegral_congr hpt, lintegral_const_mul _ (measurable_one.indicator hSm),
        lintegral_indicator_one hSm]
    · rw [ite_eq_right hop]
      have hpt : ∀ ω, (J0 g t0).indicator 1 ω * ∏ i, k i (t i) ω = 0 := by
        intro ω
        have : ∏ i, k i (t i) ω = (∏ i, (if opi g i (t i) = t0 i then (1 : ℝ≥0∞) else 0)) *
            ∏ i, (if g.odd i then Ψ i (t0 i).1 (t0 i).2 else Ψ i (t i).1 (t i).2 *
              (Auxiliary164.Ex.cell E0 (t i).1 (t i).2).indicator 1 ω) := Finset.prod_mul_distrib
        rw [this, op_zero hop]
        simp
      rw [lintegral_congr hpt]
      simp
  have hsumk : ∀ i ω, ∑' x, k i x ω = Yf g Ψ t0 i ω := by
    intro i ω
    cases hi : g.odd i
    · simp only [k, Yf, hi, Bool.false_eq_true, ↓reduceIte, opi]
      refine tsum_congr fun x => ?_
      simp only [psiE]
      ring
    · simp only [k, Yf, hi, ↓reduceIte, opi]
      rw [tsum_eq_single (t0 i)]
      · simp
      · intro x hx
        simp [hx]
  have hint : ∀ t : Tup g, AEMeasurable (fun ω => (J0 g t0).indicator 1 ω * ∏ i, k i (t i) ω) μ :=
    fun t => ((measurable_one.indicator hJm).mul
      (Finset.measurable_prod _ fun i _ => hkm i (t i))).aemeasurable
  calc _ = ∑' t : Tup g, Rt (t0 root).1 *
        ∫⁻ ω, (J0 g t0).indicator 1 ω * ∏ i, k i (t i) ω ∂μ := tsum_congr hRt
    _ = Rt (t0 root).1 * ∑' t : Tup g,
        ∫⁻ ω, (J0 g t0).indicator 1 ω * ∏ i, k i (t i) ω ∂μ := ENNReal.tsum_mul_left
    _ = Rt (t0 root).1 * ∫⁻ ω, ∑' t : Tup g, (J0 g t0).indicator 1 ω * ∏ i, k i (t i) ω ∂μ := by
        rw [lintegral_tsum hint]
    _ = _ := by
        congr 1
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.tsum_mul_left, tsum_pi_prod g.n (fun i x => k i x ω)]
        simp only [hsumk]

/-- The comparison at fixed odd data. -/
theorem per_t0 (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (Ψ : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞)
    (r : Fin g.n → Site)
    (hmono : ∀ i, g.odd i = false → ∀ a a' b b', a ⊆ a' → b ⊆ b' → Ψ i a b ≤ Ψ i a' b')
    (hpin : ∀ i, g.odd i = false → ∀ a b, Ψ i a b ≠ 0 → r i ∈ a) (C : ℝ≥0∞) (t0 : Tup g) :
    C * percolationMeasure L β (J0 g t0) * ∏ i, ∫⁻ ω, Yf g Ψ t0 i ω ∂percolationMeasure L β ≤
      C * ∫⁻ ω, (J0 g t0).indicator 1 ω * ∏ i, Yf g Ψ t0 i ω ∂percolationMeasure L β := by
  have hJm : MeasurableSet (J0 g t0) := meas_joint g Set.univ _ _
  have hI : ∫⁻ ω, (J0 g t0).indicator 1 ω * ∏ i, Yf g Ψ t0 i ω ∂percolationMeasure L β =
      percolationMeasure L β (J0 g t0) *
        ∫⁻ ω, ∏ i, Yf g Ψ t0 i ω ∂percolationMeasure L β := by
    have hinv : ∀ ω, ∏ i, Yf g Ψ t0 i (closeAt (U0 g t0) ω) = ∏ i, Yf g Ψ t0 i ω := by
      intro ω
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Yf]
      split_ifs
      · rfl
      · refine tsum_congr fun x => ?_
        simp only [Set.indicator_apply, cell_closeAt, Pi.one_apply]
    have := indep_lintegral L β (U0 g t0) hJm (joint_det _ _)
      (Y := fun ω => ∏ i, Yf g Ψ t0 i ω) (Finset.measurable_prod _ fun i _ => Yf_meas g Ψ t0 i)
    simp only [hinv] at this
    exact this
  have hH : ∏ i, ∫⁻ ω, Yf g Ψ t0 i ω ∂percolationMeasure L β ≤
      ∫⁻ ω, ∏ i, Yf g Ψ t0 i ω ∂percolationMeasure L β := by
    refine harris_core L β hβ g.odd (U0 g t0) (fun i => Ψ i (t0 i).1 (t0 i).2)
      (psiE g Ψ t0) r ?_ ?_
    · intro i hi x y h1 h2
      exact mul_le_mul_right (hmono i hi _ _ _ _ h1 h2) _
    · intro i hi x hx
      exact hpin i hi x.1 x.2 (right_ne_zero_of_mul hx)
  rw [hI, ← mul_assoc]
  exact mul_le_mul_right hH _

/-- For fixed labels, the odd-first cell sum is at most the same-configuration one. -/
theorem main_labels (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (root : Fin g.n) (hroot : g.odd root = true)
    (Ψ : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞) (Rt : Finset Site → ℝ≥0∞)
    (r : Fin g.n → Site)
    (hmono : ∀ i, g.odd i = false → ∀ a a' b b', a ⊆ a' → b ⊆ b' → Ψ i a b ≤ Ψ i a' b')
    (hpin : ∀ i, g.odd i = false → ∀ a b, Ψ i a b ≠ 0 → r i ∈ a) :
    ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g, Rt (A root) * (∏ i, Ψ i (A i) (B i)) *
      (percolationMeasure L β (Auxiliary164.Ex.joint g Set.univ A B) *
        ∏ i, (if g.odd i = false then percolationMeasure L β
          (Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)) else 1)) ≤
    ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g, Rt (A root) * (∏ i, Ψ i (A i) (B i)) *
      percolationMeasure L β {ω | ω ∈ Auxiliary164.Ex.joint g Set.univ A B ∧ ∀ i, g.odd i = false →
        ω ∈ Auxiliary164.Ex.cell (Set.univ \ (g.oddUnion A : Set Site)) (A i) (B i)} := by
  rw [tsum_tuple, tsum_tuple]
  refine (tsum_group (op g) _).trans_le ((tsum_le_tsum fun t0 => ?_).trans_eq
    (tsum_group (op g) _).symm)
  rw [L_sum L β g root hroot Ψ Rt t0, R_sum L β g root hroot Ψ Rt t0]
  exact per_t0 L β hβ g Ψ r hmono hpin _ t0

end Auxiliary2412
end Z6
