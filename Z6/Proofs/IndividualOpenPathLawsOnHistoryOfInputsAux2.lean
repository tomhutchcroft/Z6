module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Proofs.IndividualOpenPathLawsOnHistoryOfInputsAux
import all Z6.Proofs.GenuineOpenPathSwitchingCounts
import all Z6.Proofs.GenuineOpenPathCoefficientBounds

/-!
# Coefficient extraction on a history window

The switching identities hold at every positive intensity below criticality, so on the window they
need only `1/2 ≤ β` from the history block. The extraction is pointwise: from the thinned
transforms at one window point, with `j` in place of `lam` (family `ThinQ`), it gives `CoefQ`.

The switching step is the body of `genuine_open_path_switching_counts_of_inputs`, whose only use
of the entry history was `0 < β`; the extraction step is the body of
`genuine_open_path_coefficient_bounds_of_inputs` at one point.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2762
noncomputable section

/-- The switching-counts conclusion at one point. -/
abbrev SwQ (n : ℕ) (L : ℕ) (β : ℝ≥0) : Prop :=
  let g := ContactGraph.path n false
  let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
  let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
  let marks : Option (Fin g.n) → Fin g.n → ℕ :=
    fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
  let mass := fun j => exposureG L β g root (marks j) (fun _ _ _ _ => 1)
  let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
  let nχ := flowG L β * chiReal L β / aβ
  let binom := fun (ω : Bond → Bool) =>
    ∑' x : cluster ω 0, (Nat.choose (pivotalDist ω 0 x) n : ℝ≥0∞)
  let wbinom := fun (ω : Bond → Bool) =>
    ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) * binom ω
  let μ := percolationMeasure L β
  (∫⁻ ω, binom ω ∂μ) < ⊤ ∧ (∫⁻ ω, wbinom ω ∂μ) < ⊤ ∧
  mass none = nχ⁻¹ ^ n * (∫⁻ ω, binom ω ∂μ).toReal / chiReal L β ∧
  (∑ j : Fin g.n, mass (some j)) =
    nχ⁻¹ ^ n * (∫⁻ ω, wbinom ω ∂μ).toReal / chiReal L β

set_option linter.unusedVariables false in
abbrev SwitchPrem : Prop :=
  ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let j : ℝ := entryJ L
      let aβ : ℝ := j / (Real.exp (β * j) - 1)
      (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
        ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
          ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
              ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                  else 0) ∂percolationMeasure L β ∧
            ENNReal.ofReal (j ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                  else 0) ∂percolationMeasure L β =
              ENNReal.ofReal (aβ ^ R.card) *
                ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
      (∀ x : Fin 6 → ℤ,
        ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
          (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
            ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
      ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
          chiReal L β = flowG L β * chiReal L β / aβ

/-- The switching identities at a positive intensity. -/
theorem sw_point (h_switching_lemma : SwitchPrem)
    (n : ℕ) {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : SwQ n L β := by
  have hs : Auxiliary159.Switch L β := fun R hR G hG =>
    ((h_switching_lemma L hL β hb hβ).1 R hR G hG).2
  have ha : 0 < Auxiliary159.coeff L β := div_pos (entryJ_pos hL)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hb) (entryJ_pos hL))))
  refine ⟨(Auxiliary159.finite_counts hβ n).1, ?_, Auxiliary159.mass_base hs hβ ha n, Auxiliary159.mass_sum hs hβ ha n⟩
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  rw [Auxiliary159.normalized_counts hβ n]
  exact ENNReal.div_lt_top (Auxiliary159.finite_counts hβ n).2.ne (ENNReal.ofReal_pos.mpr hz).ne'

/-- The thinned transforms at one window point, with `j` in place of `lam`, the derivative order `k`,
and one constant for both the error and the derivative bound. -/
abbrev ThinQ (k : ℕ) (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  let χ := chiReal L β
  let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
  let nχ := flowG L β * χ / aβ
  let w := fun (θ : ℝ) (ω : Bond → Bool) =>
    ∑' x : cluster ω 0, (1 - θ / nχ) ^ pivotalDist ω 0 x
  let wz := fun (θ : ℝ) (ω : Bond → Bool) =>
    normalizedVolume L β (cluster ω 0) * w θ ω
  let g := fun θ => (∫ ω, w θ ω ∂percolationMeasure L β) / χ
  let h := fun θ => (∫ ω, wz θ ω ∂percolationMeasure L β) / χ
  ContDiffOn ℝ (k : ℕ) g (Icc 0 1) ∧ ContDiffOn ℝ (k : ℕ) h (Icc 0 1) ∧
  ∀ θ ∈ Icc (0 : ℝ) 1,
    Integrable (w θ) (percolationMeasure L β) ∧
    Integrable (wz θ) (percolationMeasure L β) ∧
    |g θ - (1 + θ)⁻¹| ≤ C * j ∧
    |h θ - ((1 + θ) ^ 2)⁻¹| ≤ C * j ^ (1 / 3 : ℝ) ∧
    |iteratedDerivWithin k g (Icc 0 1) θ| ≤ C ∧
    |iteratedDerivWithin k h (Icc 0 1) θ| ≤ C

/-- The coefficient extraction at one point, with `j` in place of `lam`. -/
theorem coef_point (n : ℕ) (hn : 2 ≤ n) (heven : Even n) {A B C E : ℝ}
    (h₁ : ∀ (lam : ℝ) (f : ℝ → ℝ) (v v₀ : ℝ), 0 ≤ lam →
      ContDiffOn ℝ (n + 1 : ℕ) f (Icc 0 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, |f x - ((1 + x) ^ 1)⁻¹| ≤ C * lam ^ (1 : ℝ)) →
      (∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin (n+1) f (Icc 0 1) x| ≤ C) →
      |iteratedDerivWithin n f (Icc 0 1) 0| ≤ E →
      iteratedDerivWithin n f (Icc 0 1) 0 = n.factorial * v →
      ((1 : ℕ).ascFactorial n : ℝ) = n.factorial * v₀ →
      |v - v₀| ≤ A * lam ^ ((1 : ℝ) * (1 / ((n : ℝ) + 1)) / 2))
    (h₂ : ∀ (lam : ℝ) (f : ℝ → ℝ) (v v₀ : ℝ), 0 ≤ lam →
      ContDiffOn ℝ (n + 1 : ℕ) f (Icc 0 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, |f x - ((1 + x) ^ 2)⁻¹| ≤ C * lam ^ (1 / 3 : ℝ)) →
      (∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin (n+1) f (Icc 0 1) x| ≤ C) →
      |iteratedDerivWithin n f (Icc 0 1) 0| ≤ E →
      iteratedDerivWithin n f (Icc 0 1) 0 = n.factorial * v →
      ((2 : ℕ).ascFactorial n : ℝ) = n.factorial * v₀ →
      |v - v₀| ≤ B * lam ^ ((1 / 3 : ℝ) * (1 / ((n : ℝ) + 1)) / 2))
    {L : ℕ} {j : ℝ} {β : ℝ≥0} (hj : 0 ≤ j) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hsw : SwQ n L β) (ht : ThinQ (n + 1) C L j β) (hu : ThinQ n E L j β) :
    CoefQ n (max A B) L j β := by
  obtain ⟨hf, hwf, hmass, hsum⟩ := hsw
  obtain ⟨hg, hh', ht'⟩ := ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨_, _, _, _, hg0, hh0⟩ := hu.2.2 0 h0
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hb
  let q := flowG L β * chiReal L β / (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
  have hq : 0 ≤ q := by
    have hj : 0 ≤ entryJ L := by unfold entryJ; positivity
    exact div_nonneg (mul_nonneg (flowG_nonneg hb) hχ.le)
      (div_nonneg hj (sub_nonneg.mpr (Real.one_le_exp (by positivity))))
  have hm : Measurable fun ω => normalizedVolume L β (cluster ω 0) :=
    measurable_encard_cluster.ennreal_toReal.div_const _
  have hw : ∀ ω, 0 ≤ normalizedVolume L β (cluster ω 0) := fun _ =>
    div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (one_le_zetaReal hb))
  simp only [CoefQ]
  dsimp only at hmass hsum ⊢
  rw [hmass, hsum]
  constructor
  · have hd := Auxiliary160.unweighted_deriv hβ heven hq (ht' 0 h0).1 hf
    have he := h₁ _ _ _ 1 hj hg (fun x hx => by
        simpa only [pow_one, Real.rpow_one] using (ht' x hx).2.2.1)
      (fun x hx => (ht' x hx).2.2.2.2.1) hg0 hd (by simp)
    rw [show (1 : ℝ) * (1 / ((n : ℝ) + 1)) / 2 = 1 / (2 * ((n : ℝ) + 1)) by field_simp] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hj _))
  · have hd := Auxiliary160.transform_deriv hβ hm hw heven hq (ht' 0 h0).2.1 hwf
    have he := h₂ _ _ _ ((n : ℝ) + 1) hj hh' (fun x hx => (ht' x hx).2.2.2.1)
      (fun x hx => (ht' x hx).2.2.2.2.2) hh0 hd (Auxiliary160.two_asc n)
    rw [show (1 / 3 : ℝ) * (1 / ((n : ℝ) + 1)) / 2 = 1 / (6 * ((n : ℝ) + 1)) by
      field_simp; norm_num] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hj _))

set_option linter.unusedVariables false in
/-- The coefficient bounds on the window, from the thinned transforms of orders `n` and `n + 1` on the
window and the switching identities. -/
theorem coef_fam (h_switching_lemma : SwitchPrem) (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    (ht : Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (ThinQ (n + 1)))
    (hu : Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (ThinQ n)) :
    Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (CoefQ n) := by
  intro M
  obtain ⟨J, hJ, K₁, hK₁, j₀, hj₀, hj₀1, Cf, hCf, H⟩ := Auxiliary2721.fam_uniform
    (fun b : Bool => match b with
      | true => ThinQ (n + 1)
      | false => ThinQ n)
    (fun b => by cases b; exacts [hu, ht]) M
  have hn' : 1 ≤ n := by omega
  obtain ⟨A, hA, h₁⟩ := Auxiliary160.extract hn' heven 1 (p := 1) zero_lt_one (hCf true) (hCf true)
    (hCf false)
  obtain ⟨B, hB, h₂⟩ := Auxiliary160.extract hn' heven 2 (p := 1 / 3) (by norm_num) (hCf true)
    (hCf true) (hCf false)
  refine ⟨J, hJ, K₁, hK₁, max A B, lt_max_of_lt_left hA, j₀, ⟨hj₀, hj₀1⟩, ?_⟩
  intro L a b j β hL hjj ctx
  have h := H L a b j β hL hjj ctx
  obtain ⟨-, hj, -, blk, -, -, hS, -⟩ := ctx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hβ2, -⟩ := blk β hS
  have hb : 0 < β := NNReal.coe_pos.mp (by linarith)
  exact coef_point n hn heven h₁ h₂ hj.le hS.1 (sw_point h_switching_lemma n hL hb hS.1)
    (h true) (h false)

end
end Auxiliary2762
end Z6
