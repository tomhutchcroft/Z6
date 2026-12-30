module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.SquareDiagram
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters

import Z6.Evolution.DeficitPositivity
import Z6.Foundations.FlowVariables
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.GenuineCycleTopRankProfileCurvature
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Proofs.NormalizedSpatialPathDeficitEquationAux
import all Z6.Proofs.RankOnePathDeficitLossIdentities
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.StoppedOneLoopCoefficientsAndForcings
import all Z6.Proofs.StoppedOneLoopLossCoefficientBounds

/-!
# Adjacent untested cycles on the stopped interval

Include rank two in the finite list so that the displacement moment and all the requested profiles
share one power.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2991.StoppedAdjacentUntestedSpatialCycleProfilesAndLoss

private lemma lower {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (h : ∀ i, 0 < f i) :
    ∃ m > (0 : ℝ), ∀ i, m ≤ f i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨f i, h i, fun j => hi j (Finset.mem_univ _)⟩

private lemma enlarge {lam a A p q x : ℝ} (hlam : 0 < lam) (h₁ : lam ≤ 1)
    (ha : 0 < a) (hA : a ≤ A) (hp : p ≤ q) (hx : x ≤ a * lam ^ q) :
    x ≤ A * lam ^ p :=
  hx.trans (mul_le_mul hA (Real.rpow_le_rpow_of_exponent_ge hlam h₁ hp)
    (Real.rpow_nonneg hlam.le _) (ha.le.trans hA))

private lemma small_entry (c₀ : ℝ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, c₀⁻¹ * entryJ L ≤ 1 := by
  have h : Tendsto (fun L => c₀⁻¹ * entryJ L) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := c₀⁻¹)).mul Auxiliary603.tendsto_entryJ
  exact eventually_atTop.mp (h.eventually (ge_mem_nhds zero_lt_one))

private lemma adjacent_lap (R : ℕ) (hR : 2 ≤ R) :
    -Laplacian.laplacian (twoFrequencyCycleProfile R hR) 0 = spatialCycleConst R 1 := by
  have h := Auxiliary861.neg_laplacian_profile R 1 hR (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ R)] at h
  exact h

private lemma adjacent_smooth {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβ₀ : 0 < (β : ℝ))
    (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    ContDiffAt ℝ 2 (phasedCycleSum L β R ⟨1, by omega⟩) 0 := by
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  obtain ⟨a,ha,ha'⟩ := exists_between hβ₀
  have hx : (β : ℝ) ∈ Ioo a (t : ℝ) := ⟨ha', by exact_mod_cast hbt⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hR
  have he : (⟨1, by omega⟩ : Fin (n+2)) = 1 := by
    apply Fin.ext
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
  rw [he]
  exact (Auxiliary565.cycle_smooth hL ha ht hx n).contDiffAt

-- The positive P displacement is dominated by the full displacement.
-- Its Fourier transform is precisely the adjacent rank-two cycle.
private lemma loss_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hP : lossP L β < ⊤) :
    lossPSpatial L β < ⊤ ∧
    (lossPSpatial L β).toReal / (cycleUnitU L β 2 * xiSqReal L β) = spatialCycleCoeff L β 2 1 := by
  have hm : (∑' z, lossPDisp L β z) ≠ ⊤ := (Auxiliary47.lossPDisp_mass hβ).trans_ne hP.ne
  have hn (z) := mul_nonneg (sq_nonneg ‖latticeEuclid z‖)
    (ENNReal.toReal_nonneg (a := lossPDisp L β z))
  have hs : Summable (fun z => ‖latticeEuclid z‖ ^ 2 * (lossPDisp L β z).toReal) :=
    Summable.of_nonneg_of_le hn (fun z => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (Auxiliary47.lossQDisp_nonneg L β z))) (sq_nonneg _)) (displacement_summable hL hβ₀ hβ)
  have hcurv := (fourier_curvature (F := phasedCycleSum L β 2 1)
    (fun _ => ENNReal.toReal_nonneg) (ENNReal.summable_toReal hm) hs
    (fun k => (Auxiliary555.fourier_P hβ k).symm)).2
  have he : lossPSpatial L β =
      ENNReal.ofReal (∑' z, ‖latticeEuclid z‖ ^ 2 * (lossPDisp L β z).toReal) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hn hs]
    refine tsum_congr fun z => ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_toReal (ne_top_of_tsum_ne_top hm z)]
  rw [he, ENNReal.toReal_ofReal (tsum_nonneg hn), ← hcurv]
  exact ⟨ENNReal.ofReal_lt_top, rfl⟩

-- Choose positive arguments even when no early window is supplied.
private noncomputable def positiveArg (x : ℝ) := if 0 < x then x else 1

private lemma arg_pos (x : ℝ) : 0 < positiveArg x := by
  unfold positiveArg
  split <;> first | assumption | exact zero_lt_one

private lemma early {L R : ℕ} (hL : 1 ≤ L) (hR : 2 ≤ R) {B γ c C : ℝ}
    (hf : EntryFixedRank B R (1 / 2) γ c 1 C L) (b : ℝ≥0)
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L / 8 ≤ flowTime L b) (ht : flowTime L b ≤ entryS0 L) :
    F20b.EarlyCycleSystem R (1 / 2) (positiveArg c) 1 (positiveArg C) L b := by
  have he := (hf.2.2.2.2 b hb hs ht).2.1
  -- A nonpositive C would force the rank-two normalized mass to be both zero and one.
  have hC : 0 < C := by
    by_contra! hn
    obtain ⟨_, _, _, _, hsize, herr, _⟩ := (he.2 2 le_rfl hR).2.2.1 1 (by decide)
    have hj := (entryJ_pos hL).le
    have hh := hsize.trans (mul_nonpos_of_nonpos_of_nonneg hn (Real.rpow_nonneg hj _))
    have he' := herr.trans (mul_nonpos_of_nonpos_of_nonneg hn (Real.rpow_nonneg hj _))
    have hz := (abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans hh)).2
    have ho := (abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans he')).1
    rw [show cycleConst 2 = 1 by norm_num [cycleConst]] at ho
    linarith only [hz, ho]
  rwa [positiveArg, ite_eq_left hf.2.1, positiveArg, ite_eq_left hC]

private lemma adjacent_fourier {L : ℕ} {β : ℝ≥0} {R r : ℕ} [NeZero R] [NeZero r]
    (e : R = r) (hr : 2 ≤ r) {a : ℝ}
    (h : ∀ i : Fin R, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
          ‖phasedCycleSum L β R i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β R : ℂ) -
            ((profilePsi w ^ 2 * ∫ p, profilePsi p ^ (R - i.val + 1) *
              profilePsi (p + w) ^ (i.val + 1) ∂omegaMeasure : ℝ) : ℂ)‖ ≤ a)
    (w : EuclideanSpace ℝ (Fin 6)) (hw : ‖w‖ ≤ 1) :
    ‖phasedCycleSum L β r ⟨1, by omega⟩ ((corrLength L β)⁻¹ • w) / (cycleUnitU L β r : ℂ) -
      (twoFrequencyCycleProfile r hr w : ℂ)‖ ≤ a := by
  subst R
  have hh := h ⟨1, by omega⟩ (by simp) w hw
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hh
  exact hh

end Auxiliary2991.StoppedAdjacentUntestedSpatialCycleProfilesAndLoss

open Auxiliary2991.StoppedAdjacentUntestedSpatialCycleProfilesAndLoss

set_option linter.unusedVariables false in
theorem stopped_adjacent_untested_spatial_cycle_profiles_and_loss_of_inputs_v2
    (h_fixed_rank_spatial_cycle_laws :
      ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ (r : ℕ) (_ : NeZero r), 2 ≤ r → ∀ (R : ℕ) (_ : NeZero R), max r 2700 ≤ R → Even R →
    ∃ c₁ : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c₁ ce) ∧
    ∃ c₂ > (0 : ℝ),
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    (∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
      ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ i : Fin r, i ≠ 0 →
          |spatialCycleCoeff L β r i - spatialCycleConst r i.val| ≤ C * flowLambda L β ^ (c₁ ce)) ∧
    (∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let ξ := corrLength L β
        let profile := fun (r : ℕ) (i : ℕ) (w : EuclideanSpace ℝ (Fin 6)) =>
          profilePsi w ^ 2 *
            ∫ p, profilePsi p ^ (r - i + 1) * profilePsi (p + w) ^ (i + 1) ∂omegaMeasure
        ∀ i : Fin R, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
          Integrable (fun p => profilePsi p ^ (R - i.val + 1) *
            profilePsi (p + w) ^ (i.val + 1)) omegaMeasure ∧
          ‖phasedCycleSum L β R i (ξ⁻¹ • w) / (cycleUnitU L β R : ℂ) -
              (profile R i.val w : ℂ)‖ ≤ C * lam ^ c₂))
    (h_continuum_clock_cycle_profile_curvature_and_derivatives :
      ∀ (R : ℕ) (hR : 2 ≤ R),
    let S (z : ℝ) (r : ℝ) := (r ^ (R - 2) + r ^ R) * clockRadialKernel z r
    (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∃ hz : F22.IsRadialClockParameter z,
        let f (w : EuclideanSpace ℝ (Fin 6)) := testedTwoFrequencyCycleProfile R hR w z hz
        Integrable (S z) clockRadialMeasure ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
        -Laplacian.laplacian f 0 = 2 * ∫ r, S z r ∂clockRadialMeasure) ∧
    (∀ j : ℕ, ∃ C > (0 : ℝ), ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∀ hz : F22.IsRadialClockParameter z, ∀ w : EuclideanSpace ℝ (Fin 6),
      ‖iteratedFDeriv ℝ j (fun u => testedTwoFrequencyCycleProfile R hR u z hz) w‖ ≤ C) ∧
    (let f := twoFrequencyCycleProfile 2 (by omega)
     ContDiffAt ℝ 2 f 0 ∧ -Laplacian.laplacian f 0 = 2 * cycleConst 2 + 2 * cycleConst 4 ∧
       -Laplacian.laplacian f 0 = 11 / 5))
    (h_continuation_supplies_spatial_transport_windows :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (q : ℕ) (hq : IsClockCutOrder q) (spatialRanks decoratedHalfRanks : Finset ℕ)
    (hranks : ∀ r ∈ spatialRanks, 2 ≤ r) (hdecorated : ∀ k ∈ decoratedHalfRanks, 2700 ≤ 2 * k),
    let M := 4 * Bbar
    let rankFloor := max (clockMaxRank q)
      (max (spatialRanks.sup id) (decoratedHalfRanks.sup fun k => 2 * k))
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ∈ Set.Ioc (0 : ℝ) γstar, ∃ ce > (0 : ℝ),
    ∃ Cfixed > (0 : ℝ),
    ∃ c cScalar : ℝ, 0 < c ∧ 0 < cScalar ∧
    ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cvol Csp Ccyc Cscalar : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < Ccyc ∧ 0 < Cscalar ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T ≥ entryS0 L,
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
      ClockStoppedBounds L δ M (entryS0 L) T ∧
      ∃ rB : ℝ≥0 → ℝ,
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (entryS0 L) T →
        let lam := flowLambda L β
        0 < lam ∧ flowB L β ≤ M / 2 ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Csp * corrLength L β ^ (2 * k)) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeBiased L β (finLift fun A => ENNReal.ofReal ((shapeSpread L β A) ^ k)) ≤
            ENNReal.ofReal Csp ∧
          ContDiff ℝ ((2 * k : ℕ) : WithTop ℕ∞) (markProfileF L β) ∧
          ∀ j : ℕ, j ≤ 2 * k → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L β) w| ≤ Csp / flowG L β) ∧
        (∀ (p : ℕ) [NeZero p], p ∈ spatialRanks → ∀ i : Fin p, i ≠ 0 →
          |spatialCycleCoeff L β p i - spatialCycleConst p i.val| ≤ Ccyc * lam ^ c) ∧
        (∀ (k : ℕ) (hk : k ∈ decoratedHalfRanks),
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by
            exact Nat.mul_pos two_pos (by have := hdecorated k hk; omega)⟩
          ∀ marks : Fin g.n → ℕ, (∀ i, marks i ≤ 2) →
              2 ≤ ∑ i, marks i → (∑ i, marks i) ≤ 4 →
          let one : LabelledTest g marks := fun _ _ _ _ => 1
          let small : LabelledTest g marks :=
            fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
          exposureG L β g root marks small ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks small ≤ Ccyc * lam ^ c ∧
          identificationError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          boundaryError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          deletionError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks one - Ccyc * lam ^ c ≤ exposureG L β g root marks one) ∧
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
          12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
        let h := clockDiscrepancyH L β
        let d := clockDiscrepancyD L β
        let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
        volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β + 3 * lam + 2 * lam * h| +
          |F_V - 5 * gRate L β + 2 * lam * h + 6 * lam * d| ≤ Cscalar * lam ^ (1 + cScalar) ∧
        0 < flowB L β ∧ DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L Q β = -2 * lam * h - 6 * lam * d + rB β) ∧
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        let rho : ℝ → ℝ := fun b => |rB b.toNNReal| * (flowG L b * chiReal L b)
        IntervalIntegrable rho volume (βs : ℝ) (βt : ℝ) ∧
        (∫ b in (βs : ℝ)..(βt : ℝ), rho b) ≤
          Cscalar * (flowLambda L βs ^ cScalar + flowLambda L βs))
    (h_rank_one_path_deficit_loss_identities :
      ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)),
    let f := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2
    let transform := fun z => (lossRDisp L β z : ℂ) * F16.latticePhase k z
    lossP L β = cycleSum L β 2 (markVector [0, 1]) ∧ lossP L β < ⊤ ∧
    lossQ L β = pathDeficit L β 1 ∧
    lossP2 L β = cycleSum L β 2 (markVector [0, 0, 1]) ∧ lossP2 L β < ⊤ ∧
    Integrable (fun ω => f (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) ∧
    clusterAverageReal L β f = markedPathDeficit L β 1 0 + secondMomentPathDeficit L β 1 ∧
    Summable transform ∧
    (∑' z, transform z) = phasedCycleSum L β 2 1 k + 2 * phasedPathDeficit L β 1 k)
    (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (spatialRanks : Finset ℕ) (hranks : ∀ R ∈ spatialRanks, 2 ≤ R) (Cboundary : ℝ) (rankMax : ℕ)
    (hMax : max 2700 (spatialRanks.sup id) ≤ rankMax) (hEven : Even rankMax)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryFixedRank Cboundary rankMax (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let ratio := (lossPSpatial L β).toReal / (cycleUnitU L β 2 * xiSqReal L β)
        0 < flowLambda L β ∧ 0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧
        lossPSpatial L β < ⊤ ∧ |ratio - 11 / 5| ≤ C * flowLambda L β ^ c ∧
        let ξ := corrLength L β
        0 < ξ ∧ ∀ (R : ℕ) [NeZero R] (hR : R ∈ spatialRanks),
          let i : Fin R := ⟨1, by have h := hranks R hR; omega⟩
          let profile := twoFrequencyCycleProfile R (hranks R hR)
          let test := phasedCycleSum L β R i
          0 < cycleUnitU L β R ∧ ContDiffAt ℝ 2 test 0 ∧ ContDiffAt ℝ 2 profile 0 ∧
          |spatialCycleCoeff L β R i + Laplacian.laplacian profile 0| ≤ C * flowLambda L β ^ c ∧
          (Even R → 2700 ≤ R → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
            ‖test (ξ⁻¹ • w) / (cycleUnitU L β R : ℂ) - (profile w : ℂ)‖ ≤
              C * flowLambda L β ^ c) := by
  intro M_B
  -- Request curvature at every listed rank and at two. The second rank in
  -- the law is the listed rank itself exactly when its Fourier law is needed.
  let I := ↥(insert 2 spatialRanks : Finset ℕ)
  let two : I := ⟨2, Finset.mem_insert_self _ _⟩
  have : Nonempty I := ⟨two⟩
  have hr (i : I) : 2 ≤ i.val := by
    rcases Finset.mem_insert.mp i.property with h | h
    · exact le_of_eq h.symm
    · exact hranks _ h
  have hbig : 2700 ≤ rankMax := (le_max_left _ _).trans hMax
  have hle (i : I) : i.val ≤ rankMax := by
    rcases Finset.mem_insert.mp i.property with h | h
    · exact h.le.trans (le_trans (by decide : 2 ≤ 2700) hbig)
    · exact (Finset.le_sup (f := id) h).trans ((le_max_right _ _).trans hMax)
  let topRank (i : I) := if Even i.val ∧ 2700 ≤ i.val then i.val else rankMax
  have htop (i : I) : max i.val 2700 ≤ topRank i := by
    unfold topRank
    split
    · exact max_le le_rfl (by tauto)
    · exact max_le (hle i) hbig
  have heven (i : I) : Even (topRank i) := by
    unfold topRank
    split
    · tauto
    · exact hEven
  have hn (i : I) : NeZero i.val := ⟨by have := hr i; omega⟩
  have hn' (i : I) : NeZero (topRank i) := ⟨by have := htop i; omega⟩
  have laws := fun i : I => @h_fixed_rank_spatial_cycle_laws Cb CopAbs δ c₀ K K'
    hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth i.val (hn i) (hr i)
    (topRank i) (hn' i) (htop i) (heven i)
  -- Take both minima before choosing the late entry data.
  choose c₁ hc₁ c₂ hc₂ laws' using laws
  choose τ hτ data using fun i => laws' i (max 2 M_B)
  obtain ⟨τ₀, hτ₀, hτle⟩ := lower τ hτ
  refine ⟨τ₀, hτ₀, ?_⟩
  intro τe hτe hτe₀ earlyCut earlyErr Cfixed
  let ce := positiveArg earlyErr
  obtain ⟨c, hc, hcmin⟩ := lower (fun i => min (c₁ i ce) (c₂ i))
    (fun i => lt_min (hc₁ i ce (arg_pos _)) (hc₂ i))
  refine ⟨c, hc, ?_⟩
  intro Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hOrder
  have both := fun i => data i τe hτe (hτe₀.trans (hτle i))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hOrder
  choose A hA N curv using fun i => (both i).1 ce (positiveArg Cfixed) (arg_pos _) (arg_pos _)
  choose D hD N' freq using fun i => (both i).2
  obtain ⟨C, hC⟩ := Finite.exists_le (fun i => max (A i) (D i))
  obtain ⟨N₀, hN₀⟩ := Finite.exists_le (fun i => max (N i) (N' i))
  obtain ⟨Ns, hNs⟩ := small_entry c₀
  refine ⟨C, (hA two).trans_le ((le_max_left _ _).trans (hC two)),
    max 1 (max Ns N₀), le_max_left _ _, ?_⟩
  intro L hL T hSt _hstop hfixed β hβ hs ht
  have hL1 := (le_max_left _ _).trans hL
  have hLN := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hLs := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  -- EntryStanding already contains the stopped history needed here. The
  -- continuation premise supplies such histories in the global application.
  have hsmall := Auxiliary269.lambda_le_of_stopped hL1 hSt.1 hβ hs ht
  have hβ₀ : 0 < (β : ℝ) := lt_of_lt_of_le (by norm_num) hsmall.1
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hlam := flowLambda_pos hL1 hβ₀ hβ'
  have hlam1 := hsmall.2.trans (hNs L hLs)
  have hχ := chiReal_pos hβ'
  have hG := Auxiliary243.flowG_pos hL1 hβ
  have hU (r : ℕ) : 0 < cycleUnitU L β r :=
    mul_pos (mul_pos hχ (pow_pos (mul_pos hG hχ) r)) hlam
  have hξ : 0 < xiSqReal L β := by
    have hS := flowS_pos hL1 hβ₀ hβ'
    rwa [flowS, lt_div_iff₀ hχ, zero_mul] at hS
  -- The entry bound gives λ ≤ 1, so the smallest exponent works for all ranks.
  have hcurv (i : I) :
      letI := hn i
      |spatialCycleCoeff L β i.val ⟨1, by have := hr i; omega⟩ - spatialCycleConst i.val 1| ≤
        C * flowLambda L β ^ c := by
    have hlimit : topRank i ≤ rankMax := by
      unfold topRank
      split
      · exact hle i
      · exact le_rfl
    have hf := Auxiliary572.entryFixedRank_antitone hlimit hfixed
    have ht2 := (show 2 ≤ 2700 by decide).trans ((le_max_right _ _).trans (htop i))
    have hbound := curv i L ((le_max_left _ _).trans ((hN₀ i).trans hLN)) T hSt
      (early hL1 ht2 hf) β hβ hs ht ⟨1, by have := hr i; omega⟩ (by simp)
    exact enlarge hlam hlam1 (hA i) ((le_max_left _ _).trans (hC i))
      ((hcmin i).trans (min_le_left _ _)) hbound
  have hP := (h_rank_one_path_deficit_loss_identities L β hβ 0).2.1
  obtain ⟨hfin, heq⟩ := loss_eq hL1 (NNReal.coe_pos.mp hβ₀) hβ hP
  refine ⟨hlam, hU 2, hξ, hfin, ?_, Real.sqrt_pos.mpr hξ, ?_⟩
  · have hval : spatialCycleConst 2 1 = 11 / 5 :=
      (adjacent_lap 2 le_rfl).symm.trans
        (h_continuum_clock_cycle_profile_curvature_and_derivatives 2 le_rfl).2.2.2.2
    rw [heq, ← hval]
    exact hcurv two
  intro R _ hR
  have hrR := hranks R hR
  let j : I := ⟨R, Finset.mem_insert_of_mem hR⟩
  refine ⟨hU R, adjacent_smooth hL1 hβ hβ₀ R hrR, ?_, ?_, ?_⟩
  · obtain ⟨hz, _, hd, _⟩ :=
      (h_continuum_clock_cycle_profile_curvature_and_derivatives R hrR).1 0
        ⟨le_rfl, by norm_num⟩
    have he : twoFrequencyCycleProfile R hrR = fun w =>
        testedTwoFrequencyCycleProfile R hrR w (0 : ℝ) hz := by
      funext w
      simpa using (testedTwoFrequencyCycleProfile_zero (𝕜 := ℝ) R hrR w).symm
    rw [he]
    exact (hd.of_le (by simp)).contDiffAt
  · have hh : |spatialCycleCoeff L β R ⟨1, by omega⟩ - spatialCycleConst R 1| ≤
        C * flowLambda L β ^ c := hcurv j
    rw [← adjacent_lap R hrR, sub_neg_eq_add] at hh
    exact hh
  · intro hE hGe w hw
    have he : topRank j = R := ite_eq_left (show Even j.val ∧ 2700 ≤ j.val from ⟨hE, hGe⟩)
    have hfreq := freq j L ((le_max_right _ _).trans ((hN₀ j).trans hLN)) T hSt β hβ hs ht
    have := hn' j
    refine enlarge hlam hlam1 (hD j) ((le_max_right _ _).trans (hC j))
      ((hcmin j).trans (min_le_right _ _)) ?_
    exact adjacent_fourier he hrR (fun i hi v hv => (hfreq i hi v hv).2) w hw

end Z6
