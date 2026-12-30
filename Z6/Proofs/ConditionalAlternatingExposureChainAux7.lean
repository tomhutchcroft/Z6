module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
public import Z6.Proofs.ConditionalAlternatingExposureChainAux6

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-!
# Harris at fixed labels for one parity class

For fixed data of the fixed class, the free positions sampled independently off the union of the
fixed shapes are compared with the free positions of one configuration there (Harris), the fixed
event being independent of the configuration off that union.
-/

@[expose] public section

namespace Z6
namespace Aux8X

/-- Tuples of shapes with internal open bonds. -/
abbrev Tup (g : ContactGraph) : Type := Fin g.n → Finset Site × Finset Bond

variable {g : ContactGraph}

/-- The fixed part of one coordinate. -/
def opi (par : Fin g.n → Bool) (i : Fin g.n) (x : Finset Site × Finset Bond) :
    Finset Site × Finset Bond :=
  if par i then x else (∅, ∅)

/-- The fixed part of a tuple. -/
def op (par : Fin g.n → Bool) (t : Tup g) : Tup g := fun i => opi par i (t i)

/-- The union of the fixed shapes. -/
def Upar (par : Fin g.n → Bool) (A : Fin g.n → Finset Site) : Finset Site :=
  (Finset.univ.filter fun i => par i = true).biUnion A

/-- The union of the fixed shapes of `t0`. -/
def U0 (par : Fin g.n → Bool) (t0 : Tup g) : Finset Site := Upar par fun i => (t0 i).1

/-- The free weights. -/
noncomputable def psiE (Ψ : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞)
    (t0 : Tup g) (i : Fin g.n) (x : Finset Site × Finset Bond) : ℝ≥0∞ :=
  (if ((∅, ∅) : Finset Site × Finset Bond) = t0 i then 1 else 0) * Ψ i x.1 x.2

/-- The one-position factors. -/
noncomputable def Yf (par : Fin g.n → Bool) (Ψ : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞)
    (t0 : Tup g) (i : Fin g.n) (ω : Config) : ℝ≥0∞ :=
  if par i then Ψ i (t0 i).1 (t0 i).2 else
    ∑' x, psiE Ψ t0 i x *
      (Auxiliary164.Ex.cell (Set.univ \ (U0 par t0 : Set Site)) x.1 x.2).indicator 1 ω

theorem Yf_meas (par : Fin g.n → Bool) (Ψ : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞)
    (t0 : Tup g) (i : Fin g.n) : Measurable (Yf par Ψ t0 i) := by
  unfold Yf
  split_ifs
  · exact measurable_const
  · exact Measurable.tsum fun x =>
      (measurable_one.indicator (Auxiliary164.Ex.meas_cell _ _ _)).const_mul _

theorem op_fix {par : Fin g.n → Bool} {t t0 : Tup g} (h : op par t = t0) {i : Fin g.n}
    (hi : par i = true) : t i = t0 i := by
  have := congrFun h i
  simpa [op, opi, hi] using this

theorem op_one {par : Fin g.n → Bool} {t t0 : Tup g} (h : op par t = t0) (i : Fin g.n) :
    (if opi par i (t i) = t0 i then (1 : ℝ≥0∞) else 0) = 1 :=
  ite_eq_left (congrFun h i)

theorem op_zero {par : Fin g.n → Bool} {t t0 : Tup g} (h : op par t ≠ t0) :
    ∏ i, (if opi par i (t i) = t0 i then (1 : ℝ≥0∞) else 0) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, opi par i (t i) ≠ t0 i := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem op_U {par : Fin g.n → Bool} {t t0 : Tup g} (h : op par t = t0) :
    Upar par (fun i => (t i).1) = U0 par t0 :=
  Finset.biUnion_congr rfl fun i hi => by rw [op_fix h (by simpa using hi)]

/-- The left sum at fixed data of the fixed class. -/
theorem L_sum (L : ℕ) (β : ℝ≥0) (par : Fin g.n → Bool)
    (Ψ : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞) (Rt : Tup g → ℝ≥0∞)
    (hRt : ∀ t, Rt t = Rt (op par t)) (J : Tup g → Set Config)
    (hJ : ∀ t, J t = J (op par t)) (t0 : Tup g) :
    ∑' t : Tup g, (if op par t = t0 then
      Rt t * (∏ i, Ψ i (t i).1 (t i).2) *
        (percolationMeasure L β (J t) *
          ∏ i, (if par i = false then percolationMeasure L β (Auxiliary164.Ex.cell
            (Set.univ \ (Upar par (fun i => (t i).1) : Set Site)) (t i).1 (t i).2) else 1))
        else 0) =
      Rt t0 * percolationMeasure L β (J t0) *
        ∏ i, ∫⁻ ω, Yf par Ψ t0 i ω ∂percolationMeasure L β := by
  set μ := percolationMeasure L β with hμ
  let h : Fin g.n → Finset Site × Finset Bond → ℝ≥0∞ := fun i x =>
    (if opi par i x = t0 i then 1 else 0) *
      (if par i then Ψ i (t0 i).1 (t0 i).2 else
        Ψ i x.1 x.2 * μ (Auxiliary164.Ex.cell (Set.univ \ (U0 par t0 : Set Site)) x.1 x.2))
  have hLt : ∀ t : Tup g,
      (if op par t = t0 then Rt t * (∏ i, Ψ i (t i).1 (t i).2) *
        (μ (J t) *
          ∏ i, (if par i = false then μ (Auxiliary164.Ex.cell
            (Set.univ \ (Upar par (fun i => (t i).1) : Set Site)) (t i).1 (t i).2) else 1))
        else 0) = Rt t0 * μ (J t0) * ∏ i, h i (t i) := by
    intro t
    by_cases hop : op par t = t0
    · rw [ite_eq_left hop, hRt t, hJ t, hop, op_U hop]
      have : ∀ i, h i (t i) = Ψ i (t i).1 (t i).2 *
          (if par i = false then μ (Auxiliary164.Ex.cell (Set.univ \ (U0 par t0 : Set Site))
            (t i).1 (t i).2) else 1) := by
        intro i
        simp only [h]
        rw [op_one hop i, one_mul]
        cases hi : par i
        · simp
        · simp [op_fix hop hi]
      rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_mul_distrib]
      ring
    · rw [ite_eq_right hop]
      have : ∏ i, h i (t i) = (∏ i, (if opi par i (t i) = t0 i then (1 : ℝ≥0∞) else 0)) *
          ∏ i, (if par i then Ψ i (t0 i).1 (t0 i).2 else Ψ i (t i).1 (t i).2 *
            μ (Auxiliary164.Ex.cell (Set.univ \ (U0 par t0 : Set Site)) (t i).1 (t i).2)) :=
        Finset.prod_mul_distrib
      rw [this, op_zero hop]
      simp
  have hsumx : ∀ i, ∑' x, h i x = ∫⁻ ω, Yf par Ψ t0 i ω ∂μ := by
    intro i
    cases hi : par i
    · simp only [h, Yf, hi, Bool.false_eq_true, ↓reduceIte, opi]
      rw [lintegral_tsum fun x => ((measurable_one.indicator
        (Auxiliary164.Ex.meas_cell _ _ _)).const_mul (psiE Ψ t0 i x)).aemeasurable]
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

/-- The right sum at fixed data of the fixed class. -/
theorem R_sum (L : ℕ) (β : ℝ≥0) (par : Fin g.n → Bool)
    (Ψ : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞) (Rt : Tup g → ℝ≥0∞)
    (hRt : ∀ t, Rt t = Rt (op par t)) (J : Tup g → Set Config)
    (hJ : ∀ t, J t = J (op par t)) (hJm : ∀ t, MeasurableSet (J t)) (t0 : Tup g) :
    ∑' t : Tup g, (if op par t = t0 then
      Rt t * (∏ i, Ψ i (t i).1 (t i).2) *
        percolationMeasure L β {ω | ω ∈ J t ∧ ∀ i, par i = false → ω ∈ Auxiliary164.Ex.cell
            (Set.univ \ (Upar par (fun i => (t i).1) : Set Site)) (t i).1 (t i).2}
        else 0) =
      Rt t0 * ∫⁻ ω, (J t0).indicator 1 ω * ∏ i, Yf par Ψ t0 i ω
        ∂percolationMeasure L β := by
  set μ := percolationMeasure L β with hμ
  set E0 : Set Site := Set.univ \ (U0 par t0 : Set Site) with hE0
  let k : Fin g.n → Finset Site × Finset Bond → Config → ℝ≥0∞ := fun i x ω =>
    (if opi par i x = t0 i then 1 else 0) *
      (if par i then Ψ i (t0 i).1 (t0 i).2 else
        Ψ i x.1 x.2 * (Auxiliary164.Ex.cell E0 x.1 x.2).indicator 1 ω)
  have hkm : ∀ i x, Measurable (k i x) := by
    intro i x
    show Measurable fun ω => _ * _
    refine Measurable.const_mul ?_ _
    by_cases hi : par i = true
    · simp only [hi, ↓reduceIte]
      exact measurable_const
    · simp only [hi]
      exact (measurable_one.indicator (Auxiliary164.Ex.meas_cell _ _ _)).const_mul _
  have hJ0 : MeasurableSet (J t0) := hJm t0
  have hRt' : ∀ t : Tup g,
      (if op par t = t0 then Rt t * (∏ i, Ψ i (t i).1 (t i).2) *
        μ {ω | ω ∈ J t ∧ ∀ i, par i = false → ω ∈ Auxiliary164.Ex.cell
            (Set.univ \ (Upar par (fun i => (t i).1) : Set Site)) (t i).1 (t i).2}
        else 0) = Rt t0 * ∫⁻ ω, (J t0).indicator 1 ω * ∏ i, k i (t i) ω ∂μ := by
    intro t
    by_cases hop : op par t = t0
    · rw [ite_eq_left hop, hRt t, hJ t, hop, op_U hop, mul_assoc]
      congr 1
      let S : Set Config := {ω | ω ∈ J t0 ∧ ∀ i, par i = false →
        ω ∈ Auxiliary164.Ex.cell E0 (t i).1 (t i).2}
      have hSm : MeasurableSet S := by
        have : S = J t0 ∩ ⋂ i, ⋂ (_ : par i = false), Auxiliary164.Ex.cell E0 (t i).1 (t i).2 := by
          ext ω
          simp [S]
        rw [this]
        exact hJ0.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
          Auxiliary164.Ex.meas_cell _ _ _)
      have hpt : ∀ ω, (J t0).indicator 1 ω * ∏ i, k i (t i) ω =
          (∏ i, Ψ i (t i).1 (t i).2) * S.indicator 1 ω := by
        intro ω
        have hk : ∀ i, k i (t i) ω = Ψ i (t i).1 (t i).2 *
            (if par i then 1 else (Auxiliary164.Ex.cell E0 (t i).1 (t i).2).indicator 1 ω) := by
          intro i
          simp only [k]
          rw [op_one hop i, one_mul]
          cases hi : par i
          · simp
          · simp [op_fix hop hi]
        rw [Finset.prod_congr rfl fun i _ => hk i, Finset.prod_mul_distrib, mul_left_comm]
        congr 1
        by_cases hS : ω ∈ S
        · rw [Set.indicator_of_mem hS, Set.indicator_of_mem hS.1]
          simp only [Pi.one_apply, one_mul]
          refine Finset.prod_eq_one fun i _ => ?_
          cases hi : par i
          · simp [Set.indicator_of_mem (hS.2 i hi)]
          · simp
        · rw [Set.indicator_of_notMem hS]
          by_cases hJ0' : ω ∈ J t0
          · rw [Set.indicator_of_mem hJ0', Pi.one_apply, one_mul]
            obtain ⟨i, hi⟩ := not_forall.1 fun h => hS ⟨hJ0', h⟩
            obtain ⟨hi, hc⟩ := not_imp.1 hi
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hc])
          · rw [Set.indicator_of_notMem hJ0', zero_mul]
      rw [lintegral_congr hpt, lintegral_const_mul _ (measurable_one.indicator hSm),
        lintegral_indicator_one hSm]
    · rw [ite_eq_right hop]
      have hpt : ∀ ω, (J t0).indicator 1 ω * ∏ i, k i (t i) ω = 0 := by
        intro ω
        have : ∏ i, k i (t i) ω = (∏ i, (if opi par i (t i) = t0 i then (1 : ℝ≥0∞) else 0)) *
            ∏ i, (if par i then Ψ i (t0 i).1 (t0 i).2 else Ψ i (t i).1 (t i).2 *
              (Auxiliary164.Ex.cell E0 (t i).1 (t i).2).indicator 1 ω) := Finset.prod_mul_distrib
        rw [this, op_zero hop]
        simp
      rw [lintegral_congr hpt]
      simp
  have hsumk : ∀ i ω, ∑' x, k i x ω = Yf par Ψ t0 i ω := by
    intro i ω
    cases hi : par i
    · simp only [k, Yf, hi, Bool.false_eq_true, ↓reduceIte, opi]
      refine tsum_congr fun x => ?_
      simp only [psiE]
      ring
    · simp only [k, Yf, hi, ↓reduceIte, opi]
      rw [tsum_eq_single (t0 i)]
      · simp
      · intro x hx
        simp [hx]
  have hint : ∀ t : Tup g, AEMeasurable (fun ω => (J t0).indicator 1 ω * ∏ i, k i (t i) ω) μ :=
    fun t => ((measurable_one.indicator hJ0).mul
      (Finset.measurable_prod _ fun i _ => hkm i (t i))).aemeasurable
  calc _ = ∑' t : Tup g, Rt t0 *
        ∫⁻ ω, (J t0).indicator 1 ω * ∏ i, k i (t i) ω ∂μ := tsum_congr hRt'
    _ = Rt t0 * ∑' t : Tup g,
        ∫⁻ ω, (J t0).indicator 1 ω * ∏ i, k i (t i) ω ∂μ := ENNReal.tsum_mul_left
    _ = Rt t0 * ∫⁻ ω, ∑' t : Tup g, (J t0).indicator 1 ω * ∏ i, k i (t i) ω ∂μ := by
        rw [lintegral_tsum hint]
    _ = _ := by
        congr 1
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.tsum_mul_left, tsum_pi_prod g.n (fun i x => k i x ω)]
        simp only [hsumk]

/-- The comparison at fixed data of the fixed class. -/
theorem per_t0 (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (par : Fin g.n → Bool) (Ψ : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞)
    (r : Fin g.n → Site)
    (hmono : ∀ i, par i = false → ∀ a a' b b', a ⊆ a' → b ⊆ b' → Ψ i a b ≤ Ψ i a' b')
    (hpin : ∀ i, par i = false → ∀ a b, Ψ i a b ≠ 0 → r i ∈ a) (C : ℝ≥0∞) (t0 : Tup g)
    (J : Set Config) (hJm : MeasurableSet J)
    (hdet : ∀ ω ω' : Config, (∀ e : Bond, (∃ a ∈ U0 par t0, a ∈ e.1) → ω e = ω' e) →
      (ω ∈ J ↔ ω' ∈ J)) :
    C * percolationMeasure L β J * ∏ i, ∫⁻ ω, Yf par Ψ t0 i ω ∂percolationMeasure L β ≤
      C * ∫⁻ ω, J.indicator 1 ω * ∏ i, Yf par Ψ t0 i ω ∂percolationMeasure L β := by
  have hI : ∫⁻ ω, J.indicator 1 ω * ∏ i, Yf par Ψ t0 i ω ∂percolationMeasure L β =
      percolationMeasure L β J *
        ∫⁻ ω, ∏ i, Yf par Ψ t0 i ω ∂percolationMeasure L β := by
    have hinv : ∀ ω, ∏ i, Yf par Ψ t0 i (closeAt (U0 par t0) ω) = ∏ i, Yf par Ψ t0 i ω := by
      intro ω
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Yf]
      split_ifs
      · rfl
      · refine tsum_congr fun x => ?_
        simp only [Set.indicator_apply, cell_closeAt, Pi.one_apply]
    have := indep_lintegral L β (U0 par t0) hJm hdet
      (Y := fun ω => ∏ i, Yf par Ψ t0 i ω) (Finset.measurable_prod _ fun i _ => Yf_meas par Ψ t0 i)
    simp only [hinv] at this
    exact this
  have hH : ∏ i, ∫⁻ ω, Yf par Ψ t0 i ω ∂percolationMeasure L β ≤
      ∫⁻ ω, ∏ i, Yf par Ψ t0 i ω ∂percolationMeasure L β := by
    refine harris_core L β hβ par (U0 par t0) (fun i => Ψ i (t0 i).1 (t0 i).2)
      (psiE Ψ t0) r ?_ ?_
    · intro i hi x y h1 h2
      exact mul_le_mul_right (hmono i hi _ _ _ _ h1 h2) _
    · intro i hi x hx
      exact hpin i hi x.1 x.2 (right_ne_zero_of_mul hx)
  rw [hI, ← mul_assoc]
  exact mul_le_mul_right hH _

/-- For fixed labels, the cell sum with independent free positions is at most the one with the
free positions in one configuration. -/
theorem main_labels (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (par : Fin g.n → Bool) (Ψ : Fin g.n → Finset Site → Finset Bond → ℝ≥0∞)
    (Rt : Auxiliary164.Ex.Shapes g → ℝ≥0∞)
    (hRt : ∀ A A' : Auxiliary164.Ex.Shapes g, (∀ i, par i = true → A i = A' i) → Rt A = Rt A')
    (J : Auxiliary164.Ex.Shapes g → Auxiliary164.Ex.Marks g → Set Config)
    (hJ : ∀ (A A' : Auxiliary164.Ex.Shapes g) (B B' : Auxiliary164.Ex.Marks g),
      (∀ i, par i = true → A i = A' i ∧ B i = B' i) → J A B = J A' B')
    (hJm : ∀ A B, MeasurableSet (J A B))
    (hdet : ∀ A B (ω ω' : Config), (∀ e : Bond, (∃ a ∈ Upar par A, a ∈ e.1) → ω e = ω' e) →
      (ω ∈ J A B ↔ ω' ∈ J A B))
    (r : Fin g.n → Site)
    (hmono : ∀ i, par i = false → ∀ a a' b b', a ⊆ a' → b ⊆ b' → Ψ i a b ≤ Ψ i a' b')
    (hpin : ∀ i, par i = false → ∀ a b, Ψ i a b ≠ 0 → r i ∈ a) :
    ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g, Rt A * (∏ i, Ψ i (A i) (B i)) *
      (percolationMeasure L β (J A B) *
        ∏ i, (if par i = false then percolationMeasure L β
          (Auxiliary164.Ex.cell (Set.univ \ (Upar par A : Set Site)) (A i) (B i)) else 1)) ≤
    ∑' A : Auxiliary164.Ex.Shapes g, ∑' B : Auxiliary164.Ex.Marks g, Rt A * (∏ i, Ψ i (A i) (B i)) *
      percolationMeasure L β {ω | ω ∈ J A B ∧ ∀ i, par i = false →
        ω ∈ Auxiliary164.Ex.cell (Set.univ \ (Upar par A : Set Site)) (A i) (B i)} := by
  have hRt' : ∀ t : Tup g, Rt (fun i => (t i).1) = Rt (fun i => (op par t i).1) := by
    intro t
    refine hRt _ _ fun i hi => ?_
    simp [op, opi, hi]
  have hJ' : ∀ t : Tup g, J (fun i => (t i).1) (fun i => (t i).2) =
      J (fun i => (op par t i).1) (fun i => (op par t i).2) := by
    intro t
    refine hJ _ _ _ _ fun i hi => ?_
    simp [op, opi, hi]
  rw [tsum_tuple, tsum_tuple]
  refine (tsum_group (op par) _).trans_le ((tsum_le_tsum fun t0 => ?_).trans_eq
    (tsum_group (op par) _).symm)
  rw [L_sum L β par Ψ (fun t => Rt (fun i => (t i).1)) hRt'
      (fun t => J (fun i => (t i).1) (fun i => (t i).2)) hJ' t0,
    R_sum L β par Ψ (fun t => Rt (fun i => (t i).1)) hRt'
      (fun t => J (fun i => (t i).1) (fun i => (t i).2)) hJ' (fun t => hJm _ _) t0]
  exact per_t0 L β hβ par Ψ r hmono hpin _ t0 _ (hJm _ _) (hdet _ _)

end Aux8X
end Z6
