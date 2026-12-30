module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux5
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux6
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux7
import all Z6.Proofs.PathChordAndDomainSpatialMomentBoundsAux
import all Z6.Proofs.PhasedPathRemainderTermDerivativeBoundsAux2
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux
import Z6.Proofs.CollapsedPathDomainChangeTailBoundsAux
import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# Real values of the path series with a positive test

With the seed weight one and the nonnegative spatial weight as test, the path series of a
nonnegative contact functional is the real value of the averaged row budget. This identifies the
extended budgets of the chord and domain terms with the real quantities bounded by the chord and
domain moment input.
-/

public section

open Classical MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace Z6.Auxiliary655

open Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory

private abbrev Site := Fin 6 → ℤ

private theorem cast_tsum {ι : Type*} (a : ι → ℝ≥0∞) (x : ι → ℂ)
    (h : ∀ i, a i ≠ ⊤ → x i = ((a i).toReal : ℂ)) (hs : ∑' i, a i ≠ ⊤) :
    ∑' i, x i = (((∑' i, a i).toReal : ℝ) : ℂ) := by
  have hf (i : ι) : a i ≠ ⊤ := ne_top_of_le_ne_top hs (le_tsum a i)
  rw [ENNReal.tsum_toReal_eq hf, Complex.ofReal_tsum]
  exact tsum_congr fun i => h i (hf i)

private theorem cast_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) (x : ι → ℂ)
    (h : ∀ i ∈ s, a i ≠ ⊤ → x i = ((a i).toReal : ℂ)) (hs : ∑ i ∈ s, a i ≠ ⊤) :
    ∑ i ∈ s, x i = (((∑ i ∈ s, a i).toReal : ℝ) : ℂ) := by
  have hf : ∀ i ∈ s, a i ≠ ⊤ := fun i hi =>
    ne_top_of_le_ne_top hs (Finset.single_le_sum (fun _ _ => zero_le) hi)
  rw [ENNReal.toReal_sum hf, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi (hf i hi)

private theorem cast_mul {a b : ℝ≥0∞} {x y : ℂ} (ha : a ≠ ⊤ → x = (a.toReal : ℂ))
    (hb : b ≠ ⊤ → y = (b.toReal : ℂ)) (hab : a * b ≠ ⊤) :
    x * y = (((a * b).toReal : ℝ) : ℂ) := by
  by_cases h0 : a = 0
  · rw [ha (by simp [h0]), h0]
    simp
  by_cases h1 : b = 0
  · rw [hb (by simp [h1]), h1]
    simp
  have ha' : a ≠ ⊤ := fun h => hab (by rw [h, ENNReal.top_mul h1])
  have hb' : b ≠ ⊤ := fun h => hab (by rw [h, ENNReal.mul_top h0])
  rw [ha ha', hb hb', ENNReal.toReal_mul, Complex.ofReal_mul]

/-- A path row with seed weight one is the real value of the extended row. -/
private theorem row_eq {n L : ℕ} [NeZero n] (A : Auxiliary580.T n)
    (f : Auxiliary580.Out (pathUnion A) → Auxiliary580.Out (pathUnion A) → ℂ)
    (cost : Auxiliary580.T n → Site → Site → ℝ≥0∞)
    (hf : ∀ u v : Auxiliary580.Out (pathUnion A), cost A u.val v.val ≠ ⊤ →
      f u v = ((cost A u.val v.val).toReal : ℂ))
    (hr : Auxiliary1100.row L cost A ≠ ⊤) :
    (∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ((1 : ℝ≥0) : ℂ) *
      ∑' u : Auxiliary580.Out (pathUnion A), ∑' v : Auxiliary580.Out (pathUnion A),
        (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f u v) =
      (((Auxiliary1100.row L cost A).toReal : ℝ) : ℂ) := by
  unfold Auxiliary1100.row
  refine cast_sum _ _ _ (fun b _ hb => ?_) hr
  refine cast_sum _ _ _ (fun c _ hc => ?_) hb
  refine cast_mul (fun _ => by simp) (fun h => ?_) hc
  refine cast_tsum _ _ (fun u hu => ?_) h
  refine cast_tsum _ _ (fun v hv => ?_) hu
  refine cast_mul (fun _ => ?_) (hf u v) hv
  rw [ENNReal.toReal_ofReal (mul_nonneg (Bridge.interaction_nonneg L _)
    (Bridge.interaction_nonneg L _)), Complex.ofReal_mul]

/-- With seed weight one, the path series of a contact functional that is the real value
of a nonnegative cost is the real value of the averaged row budget. -/
private theorem path_one_eq {n L : ℕ} [NeZero n] {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : ∀ A : Auxiliary580.T n, Auxiliary580.Out (pathUnion A) → Auxiliary580.Out (pathUnion A) → ℂ)
    (cost : Auxiliary580.T n → Site → Site → ℝ≥0∞)
    (hf : ∀ A (u v : Auxiliary580.Out (pathUnion A)), cost A u.val v.val ≠ ⊤ →
      f A u v = ((cost A u.val v.val).toReal : ℂ))
    (hT : pathTest L β cost ≠ ⊤) :
    (rootBracketComplex L β fun η => finLift fun F =>
        ∑' A : {A : Auxiliary580.T n // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
          ((pathWeight L A.val).toReal : ℂ) *
          ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ((1 : ℝ≥0) : ℂ) *
            ∑' u : Auxiliary580.Out (pathUnion A.val), ∑' v : Auxiliary580.Out (pathUnion A.val),
              (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) *
                f A.val u v) =
      (((pathTest L β cost).toReal : ℝ) : ℂ) := by
  let a (ω : Auxiliary580.Config) (A : Auxiliary580.T n) :=
    (Auxiliary580.valid A).indicator (fun _ => pathWeight L A / ((A 0).card : ℝ≥0∞)) ω
  let test (ω : Auxiliary580.Config) := ∑' A, a ω A * Auxiliary1100.row L cost A
  have ha (A : Auxiliary580.T n) : Measurable (a · A) :=
    measurable_const.indicator (Auxiliary580.valid_meas A)
  have ht : Measurable test := Measurable.tsum fun A => (ha A).mul_const _
  rw [bracket_eq hβ (fun A _ => ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ((1 : ℝ≥0) : ℂ) *
      ∑' u : Auxiliary580.Out (pathUnion A), ∑' v : Auxiliary580.Out (pathUnion A),
        (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A u v)]
  have hT' : (∫⁻ ω, test ω ∂percolationMeasure L β) ≠ ⊤ := hT
  have hfin := ae_lt_top ht hT'
  have he : ∀ᵐ ω ∂percolationMeasure L β,
      (∑' A, ((a ω A).toReal : ℂ) * ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ((1 : ℝ≥0) : ℂ) *
        ∑' u : Auxiliary580.Out (pathUnion A), ∑' v : Auxiliary580.Out (pathUnion A),
          (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A u v) =
        (((test ω).toReal : ℝ) : ℂ) := by
    filter_upwards [hfin] with ω hω
    refine cast_tsum _ _ (fun A hA => ?_) hω.ne
    exact cast_mul (fun _ => rfl) (row_eq A (f A) cost (hf A)) hA
  change (∫ ω, (∑' A, ((a ω A).toReal : ℂ) * ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ((1 : ℝ≥0) : ℂ) *
        ∑' u : Auxiliary580.Out (pathUnion A), ∑' v : Auxiliary580.Out (pathUnion A),
          (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A u v)
        ∂percolationMeasure L β) = _
  rw [integral_congr_ae he, integral_complex_ofReal, integral_toReal ht.aemeasurable hfin]
  rfl

/-- The chord contact functional with the spatial weight is the real value of the
extended chord cost. -/
private theorem chord_atom {n L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (A : Auxiliary580.T n) (u v : Site)
    (h : aux36_deficit_cost L β m ξ (pathUnion A) u v * Auxiliary1100.chords L A ≠ ⊤) :
    (∑' z, ∑' y, (((1 + ‖latticeEuclid (y - z)‖ / ξ) ^ m : ℝ) : ℂ) *
        (vertexDeficit L β (pathUnion A) u z v y : ℂ)) *
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ((mergeRate L (A i) (A j)).toReal : ℂ)) =
      (((aux36_deficit_cost L β m ξ (pathUnion A) u v * Auxiliary1100.chords L A).toReal : ℝ) : ℂ) := by
  refine cast_mul (fun hd => ?_) (fun hc => ?_) h
  · unfold aux36_deficit_cost at hd ⊢
    refine cast_tsum _ _ (fun z hz => ?_) hd
    refine cast_tsum _ _ (fun y _ => ?_) hz
    have hvd := ((exterior_deficits_nonneg_and_domain_order L β hb (pathUnion A) (pathUnion A)
      Subset.rfl).2 u z v y).1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hvd, aux36_weight,
      ENNReal.toReal_ofReal (by positivity), Complex.ofReal_mul, mul_comm]
  · unfold Auxiliary1100.chords at hc ⊢
    refine cast_sum _ _ _ (fun i _ hi => ?_) hc
    exact cast_sum _ _ _ (fun j _ _ => rfl) hi

/-- The domain contact functional with the spatial weight is the real value of the
extended domain cost. -/
private theorem domain_atom {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (F : Finset Site) (u v : Site)
    (h : aux36_domain_cost L β m ξ F u v ≠ ⊤) :
    (∫ η, ∑' C : clustersOff F η, ((mergeRate L F C.val).toReal : ℂ) * finLift (fun B =>
        ∑' z, ∑' y, (((1 + ‖latticeEuclid (y - z)‖ / ξ) ^ m : ℝ) : ℂ) *
          ((vertexDeficit L β F u z v y - vertexDeficit L β (F ∪ B) u z v y : ℝ) : ℂ)) C.val
        ∂percolationMeasure L β) = (((aux36_domain_cost L β m ξ F u v).toReal : ℝ) : ℂ) := by
  let b (B : Finset Site) := ∑' z, ∑' y, aux36_weight m ξ (y - z) *
    ENNReal.ofReal (Auxiliary582.diff L β F B u z v y)
  let X (η : Bond → Bool) := ∑' C : clustersOff F η, mergeRate L F C.val * finLift b C.val
  have hX : Measurable X :=
    aux36_off_sum_meas F (clustersOff F) (fun C => Auxiliary45.measurableSet_mem_clustersOff F C) b
  have h' : (∫⁻ η, X η ∂percolationMeasure L β) ≠ ⊤ := h
  have hfin := ae_lt_top hX h'
  have he : ∀ᵐ η ∂percolationMeasure L β,
      (∑' C : clustersOff F η, ((mergeRate L F C.val).toReal : ℂ) * finLift (fun B =>
        ∑' z, ∑' y, (((1 + ‖latticeEuclid (y - z)‖ / ξ) ^ m : ℝ) : ℂ) *
          ((vertexDeficit L β F u z v y - vertexDeficit L β (F ∪ B) u z v y : ℝ) : ℂ)) C.val) =
        (((X η).toReal : ℝ) : ℂ) := by
    filter_upwards [hfin] with η hη
    refine cast_tsum _ _ (fun C hC => ?_) hη.ne
    refine cast_mul (fun _ => rfl) (fun hl => ?_) hC
    unfold finLift at hl ⊢
    by_cases hfC : (C.val : Set Site).Finite
    · simp only [hfC, dite_true] at hl ⊢
      refine cast_tsum _ _ (fun z hz => ?_) hl
      refine cast_tsum _ _ (fun y _ => ?_) hz
      rw [ENNReal.toReal_mul, aux36_weight, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (Auxiliary582.diff_nn hb _ _ u z v y), Complex.ofReal_mul]
      rfl
    · simp [hfC]
  rw [integral_congr_ae he, integral_complex_ofReal, integral_toReal hX.aemeasurable hfin]
  rfl

/-- The chord term of the moment input, with seed weight one and the spatial weight as
test, is the real value of the averaged chord budget. -/
private theorem chord_re {n L j : ℕ} [NeZero n] {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    (hT : pathTest L β (fun (A : Auxiliary580.T n) u v => aux36_deficit_cost L β (2 * j) (corrLength L β)
      (pathUnion A) u v * Auxiliary1100.chords L A) ≠ ⊤) :
    (rootBracketComplex L β fun η => finLift fun F =>
        ∑' A : {A : Auxiliary580.T n // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
          ((pathWeight L A.val).toReal : ℂ) *
          ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ((1 : ℝ≥0) : ℂ) *
            ∑' u : Auxiliary580.Out (pathUnion A.val), ∑' v : Auxiliary580.Out (pathUnion A.val),
              (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) *
                ((∑' z, ∑' y,
                  (((1 + ‖latticeEuclid (y - z)‖ / corrLength L β) ^ (2 * j) : ℝ) : ℂ) *
                    (vertexDeficit L β (pathUnion A.val) u.val z v.val y : ℂ)) *
                  (∑ i : Fin n, ∑ l ∈ Finset.univ.filter (fun l => i < l),
                    ((mergeRate L (A.val i) (A.val l)).toReal : ℂ)))).re =
      (pathTest L β (fun (A : Auxiliary580.T n) u v => aux36_deficit_cost L β (2 * j) (corrLength L β)
        (pathUnion A) u v * Auxiliary1100.chords L A)).toReal := by
  rw [path_one_eq hb _ _ (fun A u v hc => chord_atom hb (2 * j) hξ A u.val v.val hc) hT,
    Complex.ofReal_re]

/-- The domain term of the moment input, with seed weight one and the spatial weight as
test, is the real value of the averaged domain budget. -/
private theorem domain_re {n L j : ℕ} [NeZero n] {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    (hT : pathTest L β (fun (A : Auxiliary580.T n) u v =>
      aux36_domain_cost L β (2 * j) (corrLength L β) (pathUnion A) u v) ≠ ⊤) :
    (rootBracketComplex L β fun η => finLift fun F =>
        ∑' A : {A : Auxiliary580.T n // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
          ((pathWeight L A.val).toReal : ℂ) *
          ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ((1 : ℝ≥0) : ℂ) *
            ∑' u : Auxiliary580.Out (pathUnion A.val), ∑' v : Auxiliary580.Out (pathUnion A.val),
              (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) *
                ∫ η, ∑' C : clustersOff (pathUnion A.val) η,
                  ((mergeRate L (pathUnion A.val) C.val).toReal : ℂ) * finLift (fun B =>
                    ∑' z, ∑' y,
                      (((1 + ‖latticeEuclid (y - z)‖ / corrLength L β) ^ (2 * j) : ℝ) : ℂ) *
                      ((vertexDeficit L β (pathUnion A.val) u.val z v.val y -
                        vertexDeficit L β (pathUnion A.val ∪ B) u.val z v.val y : ℝ) : ℂ))
                    C.val ∂percolationMeasure L β).re =
      (pathTest L β (fun (A : Auxiliary580.T n) u v =>
        aux36_domain_cost L β (2 * j) (corrLength L β) (pathUnion A) u v)).toReal := by
  rw [path_one_eq hb _ _ (fun A u v hc => domain_atom hb (2 * j) hξ (pathUnion A) u.val v.val hc)
    hT, Complex.ofReal_re]

end Z6.Auxiliary655
