module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux5
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# Path series with contact-label weights

At rank one the seed-label weight may read the two exterior contact labels, so it sits inside the
exterior label sums. A weight in `[0,1]` only decreases the nonnegative coefficients of the
displacement series, and the path control of the coarse-history module carries over.
-/

public section

open Classical MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace Z6.Auxiliary655

open Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory

private abbrev Site := Fin 6 → ℤ

/-- The configuration average of the path rows of a nonnegative contact cost, before the
row sums are collected into the root bracket. -/
private noncomputable def pathTest {n : ℕ} [NeZero n] (L : ℕ) (β : ℝ≥0)
    (cost : Auxiliary580.T n → Site → Site → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' A : Auxiliary580.T n, (Auxiliary580.valid A).indicator
    (fun _ => pathWeight L A / ((A 0).card : ℝ≥0∞)) ω * Auxiliary1100.row L cost A
    ∂percolationMeasure L β

/-- The root bracket of a path series as a configuration average over all tuples. -/
private theorem bracket_eq {n L : ℕ} [NeZero n] {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : Auxiliary580.T n → Auxiliary580.Config → ℂ) :
    (rootBracketComplex L β fun η => finLift fun F =>
      ∑' A : {A : Auxiliary580.T n // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
        ((pathWeight L A.val).toReal : ℂ) * g A.val η) =
      ∫ ω, ∑' A, (((Auxiliary580.valid A).indicator
        (fun _ => pathWeight L A / ((A 0).card : ℝ≥0∞)) ω).toReal : ℂ) * g A ω
        ∂percolationMeasure L β := by
  let a (ω : Auxiliary580.Config) (A : Auxiliary580.T n) :=
    (Auxiliary580.valid A).indicator (fun _ => pathWeight L A / ((A 0).card : ℝ≥0∞)) ω
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  let S := {A : Auxiliary580.T n | ω ∈ Auxiliary580.valid A}
  have hsum : (∑' A, ((a ω A).toReal : ℂ) * g A ω) =
      ∑' A : S, ((a ω A.val).toReal : ℂ) * g A.val ω := by
    symm
    apply tsum_subtype_eq_of_support_subset (s := S)
      (f := fun A => ((a ω A).toReal : ℂ) * g A ω)
    intro A hne
    by_contra hn
    change ω ∉ Auxiliary580.valid A at hn
    exact hne (by simp [a, indicator_of_notMem hn])
  obtain ⟨K, hK⟩ := (hω 0).exists_finset_coe
  rw [hsum]
  change finLift _ (cluster ω 0) / (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) = _
  rw [← hK, finLift_coe, tsum_div_const.symm]
  have hs : S = {A : Auxiliary580.T n | (fun i => (A i : Set Site)) ∈ cycleTuples n ω K} := by
    simp only [S, Auxiliary580.valid, hK, mem_ofPred_eq]
  rw [hs]
  refine tsum_congr fun A => ?_
  have ha' : ω ∈ Auxiliary580.valid A.val := by
    change (fun i => (A.val i : Set Site)) ∈ cycleTuples n ω (cluster ω 0)
    rw [← hK]
    exact A.property
  have h0 : A.val 0 = K := Finset.coe_inj.mp (ha'.2.2.trans hK.symm)
  dsimp only [a]
  rw [indicator_of_mem ha', h0, ENNReal.toReal_div, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, ENNReal.toReal_natCast, Complex.ofReal_div, Complex.ofReal_natCast,
    div_mul_eq_mul_div]

/-- Path control with a weight that reads the configuration, the tuple, the two seed
labels and the two exterior contact labels, with the averaged row budget. -/
private theorem path_ctrl6T {n L m : ℕ} [NeZero n] {β : ℝ≥0} {ξ : ℝ} (hξ : 0 < ξ)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (w : Auxiliary580.Config → Auxiliary580.T n → Site → Site → Site → Site → ℝ≥0)
    (hw : ∀ ω A b c u v, w ω A b c u v ≤ 1)
    (hm : ∀ A b c u v, Measurable fun ω => w ω A b c u v)
    (f : ∀ A : Auxiliary580.T n, Auxiliary580.Out (pathUnion A) → Auxiliary580.Out (pathUnion A) → Space → ℂ)
    (cost : Auxiliary580.T n → Site → Site → ℝ≥0∞)
    (hf : ∀ A u v, aux36_Form m ξ (fun _ : Unit => f A u v) (fun _ => cost A u v)) :
    Ctrl m ξ (fun k => rootBracketComplex L β fun η => finLift fun F =>
        ∑' A : {A : Auxiliary580.T n // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
          ((pathWeight L A.val).toReal : ℂ) *
          ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
            ∑' u : Auxiliary580.Out (pathUnion A.val), ∑' v : Auxiliary580.Out (pathUnion A.val),
              (w η A.val b c u.val v.val : ℂ) * (interaction L (u.val - b) : ℂ) *
                (interaction L (v.val - c) : ℂ) * f A.val u v k)
      (pathTest L β cost) := by
  let a (ω : Auxiliary580.Config) (A : Auxiliary580.T n) :=
    (Auxiliary580.valid A).indicator (fun _ => pathWeight L A / ((A 0).card : ℝ≥0∞)) ω
  let g (A : Auxiliary580.T n) (ω : Auxiliary580.Config) (k : Space) :=
    ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0),
      ∑' u : Auxiliary580.Out (pathUnion A), ∑' v : Auxiliary580.Out (pathUnion A),
        (w ω A b c u.val v.val : ℂ) * (interaction L (u.val - b) : ℂ) *
          (interaction L (v.val - c) : ℂ) * f A u v k
  have hinner (A : Auxiliary580.T n) (b c : Site) :
      aux36_Form m ξ (fun ω k => ∑' u : Auxiliary580.Out (pathUnion A), ∑' v : Auxiliary580.Out (pathUnion A),
          (w ω A b c u.val v.val : ℂ) * (interaction L (u.val - b) : ℂ) *
            (interaction L (v.val - c) : ℂ) * f A u v k)
        (fun _ => ∑' u : Auxiliary580.Out (pathUnion A), ∑' v : Auxiliary580.Out (pathUnion A),
          ENNReal.ofReal (interaction L (u.val - b) * interaction L (v.val - c)) *
            cost A u v) := by
    apply aux36_Form.tsum hξ
    intro u
    apply aux36_Form.tsum hξ
    intro v
    have hpos := mul_nonneg (Bridge.interaction_nonneg L (u.val - b))
      (Bridge.interaction_nonneg L (v.val - c))
    have h1 := ((hf A u v).of_const (Ω := Auxiliary580.Config)).cast_mul
      (d := fun _ => ENNReal.ofReal (interaction L (u.val - b) * interaction L (v.val - c)))
      measurable_const
    have h2 := h1.cast_mul (d := fun ω => (w ω A b c u.val v.val : ℝ≥0∞))
      (hm A b c u.val v.val).coe_nnreal_ennreal
    have h3 := h2.mono (b := fun _ =>
      ENNReal.ofReal (interaction L (u.val - b) * interaction L (v.val - c)) * cost A u v)
      (fun ω => mul_le_of_le_one_left zero_le
        (ENNReal.coe_le_one_iff.mpr (hw ω A b c u.val v.val)))
    have he (ω : Auxiliary580.Config) (k : Space) :
        ((w ω A b c u.val v.val : ℝ≥0∞).toReal : ℂ) *
          (((ENNReal.ofReal (interaction L (u.val - b) * interaction L (v.val - c))).toReal :
            ℂ) * f A u v k) =
        (w ω A b c u.val v.val : ℂ) * (interaction L (u.val - b) : ℂ) *
          (interaction L (v.val - c) : ℂ) * f A u v k := by
      rw [ENNReal.toReal_ofReal hpos]
      simp only [ENNReal.coe_toReal, Complex.ofReal_mul]
      ring
    simpa only [he] using h3
  have hg (A : Auxiliary580.T n) : aux36_Form m ξ (g A) (fun _ => Auxiliary1100.row L cost A) := by
    have h := aux36_Form.finsetSum hξ (A 0) (fun b _ => aux36_Form.finsetSum hξ (A (Fin.rev 0))
      (fun c _ => hinner A b c))
    refine h.mono fun _ => le_of_eq ?_
    simp only [Auxiliary1100.row, ENNReal.coe_one, one_mul]
  have ha (A : Auxiliary580.T n) : Measurable (a · A) :=
    measurable_const.indicator (Auxiliary580.valid_meas A)
  let test (ω : Auxiliary580.Config) := ∑' A, a ω A * Auxiliary1100.row L cost A
  have ht : Measurable test := Measurable.tsum fun A => (ha A).mul_const _
  have hi := (aux36_Form.tsum hξ fun A => (hg A).cast_mul (ha A)).integral hξ ht
    (μ := percolationMeasure L β)
  have hE (k : Space) :
      (rootBracketComplex L β fun η => finLift fun F =>
        ∑' A : {A : Auxiliary580.T n // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
          ((pathWeight L A.val).toReal : ℂ) * g A.val η k) =
        ∫ ω, ∑' A, ((a ω A).toReal : ℂ) * g A ω k ∂percolationMeasure L β :=
    bracket_eq hβ fun A ω => g A ω k
  convert hi.eval hξ () using 1
  · funext k
    exact hE k
  · rfl

/-- The averaged row budget is at most the path budget. -/
private theorem pathTest_le {n L : ℕ} [NeZero n] {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (cost : Auxiliary580.T n → Site → Site → ℝ≥0∞) : pathTest L β cost ≤ Auxiliary1100.path L β cost := by
  let a (ω : Auxiliary580.Config) (A : Auxiliary580.T n) :=
    (Auxiliary580.valid A).indicator (fun _ => pathWeight L A / ((A 0).card : ℝ≥0∞)) ω
  let test (ω : Auxiliary580.Config) := ∑' A, a ω A * Auxiliary1100.row L cost A
  change (∫⁻ ω, test ω ∂percolationMeasure L β) ≤ Auxiliary1100.path L β cost
  rw [Auxiliary1100.path_eq hβ]
  apply lintegral_mono
  intro ω
  let S := {A : Auxiliary580.T n | ω ∈ Auxiliary580.valid A}
  have he : test ω = ∑' A : S, a ω A.val * Auxiliary1100.row L cost A.val := by
    symm
    apply tsum_subtype_eq_of_support_subset (s := S) (f := fun A => a ω A * Auxiliary1100.row L cost A)
    intro A hne
    by_contra hn
    change ω ∉ Auxiliary580.valid A at hn
    exact hne (by simp [a, indicator_of_notMem hn])
  rw [he]
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro A
  have ha' : ω ∈ Auxiliary580.valid A.val := A.property
  dsimp only [a]
  rw [indicator_of_mem ha']
  have hv : Auxiliary1100.vol ω = ((A.val 0).card : ℝ≥0∞) := by
    unfold Auxiliary1100.vol
    rw [← ha'.2.2, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  rw [hv, div_eq_mul_inv]
  exact le_of_eq (by ac_rfl)

/-- Path control with a weight that reads the configuration, the tuple, the two seed
labels and the two exterior contact labels. -/
private theorem path_ctrl6 {n L m : ℕ} [NeZero n] {β : ℝ≥0} {ξ : ℝ} (hξ : 0 < ξ)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (w : Auxiliary580.Config → Auxiliary580.T n → Site → Site → Site → Site → ℝ≥0)
    (hw : ∀ ω A b c u v, w ω A b c u v ≤ 1)
    (hm : ∀ A b c u v, Measurable fun ω => w ω A b c u v)
    (f : ∀ A : Auxiliary580.T n, Auxiliary580.Out (pathUnion A) → Auxiliary580.Out (pathUnion A) → Space → ℂ)
    (cost : Auxiliary580.T n → Site → Site → ℝ≥0∞)
    (hf : ∀ A u v, aux36_Form m ξ (fun _ : Unit => f A u v) (fun _ => cost A u v)) :
    Ctrl m ξ (fun k => rootBracketComplex L β fun η => finLift fun F =>
        ∑' A : {A : Auxiliary580.T n // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
          ((pathWeight L A.val).toReal : ℂ) *
          ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
            ∑' u : Auxiliary580.Out (pathUnion A.val), ∑' v : Auxiliary580.Out (pathUnion A.val),
              (w η A.val b c u.val v.val : ℂ) * (interaction L (u.val - b) : ℂ) *
                (interaction L (v.val - c) : ℂ) * f A.val u v k)
      (Auxiliary1100.path L β cost) :=
  (path_ctrl6T hξ hβ w hw hm f cost hf).mono (pathTest_le hβ cost)

end Z6.Auxiliary655
