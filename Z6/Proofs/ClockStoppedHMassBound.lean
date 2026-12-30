module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Bridge.Sharpness
import Z6.Foundations.FlowVariables
import Z6.Proofs.ClockStoppedHMassBoundAux

/-!
# Total H mass on a stopped interval

The exact susceptibility forcing gives `2 λ H(t, 0) ≤ 2 η₁ - g`, because the pair loss `P` is
nonnegative. The provisional scalar bounds make the right side at most `6 λ`. The total H mass is
`Q / U₂`, the loss `Q` divided by the two-cycle unit (helper lemmas in
`ClockStoppedHMassBoundAux`).
-/

public section

open MeasureTheory
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary635

private theorem intensity_pos_of_entry {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb : 0 ≤ b) (hs : entryS0 L ≤ flowTime L b) : 0 < b := by
  by_contra! h
  have hz : b = 0 := le_antisymm h hb
  have ht : flowTime L 0 = 0 := by
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero]
  have hspos : 0 < entryS0 L := by
    rw [entryS0]
    exact pow_pos (zero_lt_one.trans_le (one_le_entryR hL)) _
  exact hspos.not_ge (by simpa only [hz, ht] using hs)

/-- The scalar core: `Q ≤ 3 U₂`. -/
private theorem loss_le_three_unit {δ g η P Q a lam : ℝ} (hδ : δ ≤ 1e-5) (ha : 0 < a)
    (hlam : 0 < lam) (hP : 0 ≤ P) (hηlam : η ≤ lam)
    (hg : g = 2 * η - (P + 2 * Q) / a) (hgb : |g / lam + 3| ≤ δ) :
    Q ≤ 3 * (a * lam) := by
  have h1 : -δ ≤ g / lam + 3 := (abs_le.1 hgb).1
  have h2 : (-3 - δ) * lam ≤ g := by
    have : -3 - δ ≤ g / lam := by linarith
    rwa [le_div_iff₀ hlam] at this
  have h3 : (P + 2 * Q) / a ≤ (5 + δ) * lam := by nlinarith
  have h4 : P + 2 * Q ≤ (5 + δ) * lam * a := by
    rwa [div_le_iff₀ ha] at h3
  nlinarith [mul_pos ha hlam]

end Auxiliary635

/-- A zero clock parameter tests the whole H mass on the full stop. -/
theorem clock_stopped_H_mass_bound_of_inputs
    (h_exact_forcing_identities : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      (DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
        lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        gRate L β = 2 * (eta1 L β).toReal -
          ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3)) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        lossP2 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
            boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
            2 / 3 * vRate L β ^ 2 =
          6 * secondBiasedVar L β (attachRate L β 1) +
            6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
            (3 * (lossP2 L β).toReal +
                6 * clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
                  boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) /
              (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β)) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        Integrable (fun ω => finLift (fun A =>
            ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                ((attachSecondMoment L β A).toReal -
                  flowG L β * chiReal L β * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
            ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) ∧
        derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β =
          (4 * clusterAverageReal L β (finLift fun A =>
                ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                    ((attachSecondMoment L β A).toReal -
                      flowG L β * chiReal L β * clusterInertia A) -
                  ‖attachFirstMoment L β A‖ ^ 2) -
              ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
            (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β)))
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        clockH L β Set.univ < ⊤ ∧ clockHTransform L β (0 : ℝ) ≤ 3 := by
  have _ := hc₀
  have _ := hc₀₁
  refine ⟨1, fun L hL T _hEH hCSB β hβ hs hT => ?_⟩
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβ0 : 0 < β := by
    have := Auxiliary635.intensity_pos_of_entry hL β.2 hs
    exact_mod_cast this
  have hPB := hCSB.1.2.2.2 (β : ℝ) β.2 hβ' hs hT
  have hδ : δ ≤ 1e-5 := hCSB.1.2.1
  have htrans : clockHTransform L β (0 : ℝ) = (clockH L β Set.univ).toReal := by
    simp [clockHTransform, clockTest, Measure.real]
  by_cases hU : 0 < cycleUnitU L β 2
  · obtain ⟨⟨_, _, _, hint, hg⟩, -, -⟩ := h_exact_forcing_identities L hL β hβ0 hβ
    have hQ := Auxiliary635.clockMuH_univ_eq_ofReal_lossQ hβ hint
    obtain ⟨hgb, -, -, heta, -⟩ := hPB
    simp only [Real.toNNReal_coe] at heta
    have hχ : 0 ≤ chiReal L (β : ℝ) := ENNReal.toReal_nonneg
    have ha0 : 0 ≤ flowG L (β : ℝ) ^ 2 * chiReal L (β : ℝ) ^ 3 := by positivity
    have hUeq : cycleUnitU L β 2 =
        (flowG L (β : ℝ) ^ 2 * chiReal L (β : ℝ) ^ 3) * flowLambda L (β : ℝ) := by
      unfold cycleUnitU; ring
    have ha : 0 < flowG L (β : ℝ) ^ 2 * chiReal L (β : ℝ) ^ 3 := by
      refine lt_of_le_of_ne ha0 fun h => ?_
      rw [hUeq, ← h, zero_mul] at hU
      exact lt_irrefl _ hU
    have hlam : 0 < flowLambda L (β : ℝ) := by
      rw [hUeq] at hU
      exact (mul_pos_iff_of_pos_left ha).1 hU
    have hη : (eta1 L β).toReal ≤ flowLambda L (β : ℝ) :=
      ENNReal.toReal_le_of_le_ofReal hlam.le (le_self_add.trans (le_self_add.trans heta))
    have hQle := Auxiliary635.loss_le_three_unit hδ ha hlam ENNReal.toReal_nonneg hη hg hgb
    rw [← hUeq] at hQle
    have hcl : clockH L β Set.univ = ENNReal.ofReal ((cycleUnitU L β 2)⁻¹ * lossQ L β) := by
      unfold clockH
      rw [smul_apply, hQ, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.2 hU.le)]
    refine ⟨?_, ?_⟩
    · rw [hcl]; exact ENNReal.ofReal_lt_top
    · rw [htrans, hcl, ENNReal.toReal_ofReal']
      refine max_le ?_ (by norm_num)
      rw [← div_eq_inv_mul, div_le_iff₀ hU]
      linarith
  · have hc0 : clockH L β = 0 := by
      unfold clockH
      rw [ENNReal.ofReal_of_nonpos (inv_nonpos.2 (not_lt.1 hU)), zero_smul]
    refine ⟨?_, ?_⟩
    · rw [hc0]; simp
    · rw [htrans, hc0]; simp

end Z6

end
