module
public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Foundations.RootedLaw
import Z6.Proofs.GenuineCycleTopRankProfileCurvature
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import all Z6.Proofs.GenuineCycleTopRankFourierProfile
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.EntryDyadicPositivePiecesAux
import all Z6.Proofs.StoppedTestedSpatialCycleCurvatureApproximationAux
import all Z6.Proofs.StoppedTestedSpatialCycleCurvatureApproximationAux2

/-!
# Stopped tested spatial cycle curvature for positive profile order

The two-frequency estimate is used at the given profile order.
-/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped ComplexConjugate BigOperators

namespace Z6

namespace Auxiliary2991.StoppedTestedSpatialCycleCurvatureApproximation

open Auxiliary370 (X)

private theorem pairRaw_meas {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Config → Set X → Set X → X → X → X → X → ℝ≥0∞)
    (hf : ∀ A F v x c y, Measurable (fun ω => f ω A F v x c y)) :
    AEMeasurable (fun ω =>
      (∑' F : {F : Set X // F ∈ clusters ω ∧ F ≠ cluster ω 0},
        pairRow L (cluster ω 0) F (f ω (cluster ω 0) F)) /
        ((cluster ω 0).encard : ℝ≥0∞)) (percolationMeasure L β) := by
  let t (ω : Config) (A F : Set X) := if F = A then 0 else
    pairRow L A F (f ω A F) / ((A.encard : ℝ≥0∞) * (F.encard : ℝ≥0∞))
  have ht (x : X) : AEMeasurable (fun ω => t ω (cluster ω 0) (cluster ω x))
      (percolationMeasure L β) := by
    refine Auxiliary538.aemeasurable_comp_cluster_two hb 0 x t fun A F => ?_
    apply Measurable.ite (MeasurableSet.const _) measurable_const
    unfold pairRow
    exact (Measurable.tsum fun v : A => Measurable.tsum fun x : A => Measurable.tsum fun c : F =>
      Measurable.tsum fun y : F => (hf A F v x c y).const_mul (edgeWeight L x c)).div_const _
  have hr : AEMeasurable (fun ω => ∑' x : X, t ω (cluster ω 0) (cluster ω x))
      (percolationMeasure L β) := AEMeasurable.tsum ht
  refine hr.congr ?_
  filter_upwards [Auxiliary538.ae_all_cluster_finite hb] with ω hω
  exact Auxiliary538.tsum_sites_ne ω hω (cluster ω 0)
    (fun F => pairRow L (cluster ω 0) F (f ω (cluster ω 0) F)) _

private theorem pairQ_add {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : Config → Set X → Set X → X → X → X → X → ℝ≥0∞)
    (hf : ∀ A F v x c y, Measurable (fun ω => f ω A F v x c y)) :
    pairQ L β (fun ω A F v x c y => f ω A F v x c y + g ω A F v x c y) =
      pairQ L β f + pairQ L β g := by
  simp only [pairQ, pairRaw, rootBracket, pairRow, mul_add, tsum_add, ENNReal.add_div]
  have h (g₁ : Config → ℝ≥0∞) := lintegral_add_left' (pairRaw_meas hb f hf) g₁
  unfold pairRow at h
  rw [h, ENNReal.add_div]

private theorem product_bound (x y z : ℝ≥0∞) : x * y * z ≤ x ^ 2 + y ^ 4 + z ^ 4 := by
  have hdiv (a : ℝ≥0∞) : a / (2 : ℝ≥0∞) ≤ a := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_right zero_le (by norm_num)
  have sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
    have h := ENNReal.young_inequality a b Real.HolderConjugate.two_two
    simp only [ENNReal.rpow_two, ENNReal.ofReal_ofNat] at h
    exact h.trans (add_le_add (hdiv _) (hdiv _))
  calc
    x * y * z ≤ x ^ 2 + (y * z) ^ 2 := by rw [mul_assoc]; exact sq _ _
    _ ≤ x ^ 2 + (y ^ 4 + z ^ 4) := by
      rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul]
      exact add_le_add_right (sq _ _) _
    _ = _ := by ac_rfl

private theorem displacement_weight {ξ : ℝ} (hξ : 0 < ξ) {j : ℕ} (hj : 2 ≤ j)
    (v x c y : Site) (he : (1 + ‖latticeEuclid (c - x)‖ / ξ) ^ (2 * (4 * j)) ≤ 4 ^ (4 * j)) :
    (‖latticeEuclid (y - v)‖ / ξ) ^ (8 * j) ≤
      3 ^ (8 * j) * ((1 + ‖latticeEuclid (x - v)‖ / ξ) ^ (2 * (4 * j)) +
        (1 + ‖latticeEuclid (y - c)‖ / ξ) ^ (2 * (4 * j))) := by
  have hp : 2 * (4 * j) = 8 * j := by omega
  have hs : ‖latticeEuclid (c - x)‖ / ξ ≤ 1 := by
    have h := (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 1 + ‖latticeEuclid (c - x)‖ / ξ)
      (by norm_num : (0 : ℝ) ≤ 2) (by omega : 2 * (4 * j) ≠ 0)).mp
      (by simpa only [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] using he)
    linarith
  have ht : ‖latticeEuclid (y - v)‖ ≤ ‖latticeEuclid (x - v)‖ +
      ‖latticeEuclid (c - x)‖ + ‖latticeEuclid (y - c)‖ := by
    rw [show y - v = ((x - v) + (c - x)) + (y - c) by abel, Auxiliary523.latticeEuclid_add,
      Auxiliary523.latticeEuclid_add]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  let a := 1 + ‖latticeEuclid (x - v)‖ / ξ
  let b := 1 + ‖latticeEuclid (y - c)‖ / ξ
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hmax : ‖latticeEuclid (y - v)‖ / ξ ≤ 3 * max a b := by
    have h := div_le_div_of_nonneg_right ht hξ.le
    simp only [add_div] at h
    linarith [le_max_left a b, le_max_right a b]
  rw [hp]
  refine (pow_le_pow_left₀ (by positivity) hmax _).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

private theorem stopped_moment {L m d : ℕ} [NeZero m] {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : (d + 1) + 1 = 2 * m) (i : Fin (2 * m)) (hi : i.val = 2 * m - 1)
    (j : ℕ) (hj : 2 ≤ j) (hξ : 0 < corrLength L β) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (hn : 0 < clockScale L β) (hl : 0 < flowLambda L β) (hl₁ : flowLambda L β ≤ 1)
    {g₀ C : ℝ} (hg₀ : 0 < g₀) (hGmin : g₀ * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β)
    (hC : 0 < C)
    (hJ : ∀ x, 0 < interaction L x →
      (1 + ‖latticeEuclid x‖ / corrLength L β) ^ (2 * (4 * j)) ≤ 4 ^ (4 * j))
    (hY : pairQ L β (fun _ A F _ _ _ _ =>
      (mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2) ≤ ENNReal.ofReal C)
    (hP : pairQ L β (fun ω _ _ _ _ c y =>
      ENNReal.ofReal (((pivotalDist ω c y : ℝ) / clockScale L β) ^ (4 * d))) ≤
        ENNReal.ofReal (C / flowG L β))
    (hW : pairQ L β (fun _ _ _ v x c y =>
      ENNReal.ofReal ((1 + ‖latticeEuclid (x - v)‖ / corrLength L β) ^ (2 * (4 * j))) +
        ENNReal.ofReal ((1 + ‖latticeEuclid (y - c)‖ / corrLength L β) ^ (2 * (4 * j)))) ≤
        ENNReal.ofReal (C / flowG L β))
    (t : (Bond → Bool) → Contacts m → ℝ) (ht : ∀ l, Measurable fun ω => t ω l)
    (ht₁ : ∀ ω l, t ω l ≤ 1) (hi₀ : i ≠ 0) :
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * j)) ∂testedMeasure L β t hi₀) ≤
      ENNReal.ofReal ((2 ^ (d + 1) * (C + (1 + 3 ^ (8 * j)) * C / g₀)) *
        flowLambda L β ^ (-2 : ℝ) * corrLength L β ^ (2 * j)) := by
  let ξ := corrLength L β
  let G := flowG L β
  let l := flowLambda L β
  let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * chiReal L β)
  let N (ω : Bond → Bool) (c y : Site) := (pivotalDist ω c y : ℝ) / clockScale L β
  let W (u : Site) := ENNReal.ofReal ((1 + ‖latticeEuclid u‖ / ξ) ^ (2 * (4 * j)))
  let f (x : Space) := ENNReal.ofReal ((‖x‖ / ξ) ^ (2 * j))
  let D : ℝ := 3 ^ (8 * j)
  have hf : Measurable f := by unfold f; fun_prop
  have hb := (testedMeasure_moment L β t ht ht₁ hi₀ f hf).trans
    (spatial_moment_le_pair hL hβ₀ hβ hd i hi (fun x => f (latticeEuclid x)) hG hχ hn hl)
  have hm : pairQ L β (fun ω A F v _ c y => Y A F * ENNReal.ofReal (N ω c y ^ d) *
      f (latticeEuclid (y - v))) ≤ ENNReal.ofReal (C + C / G + D * (C / G)) := by
    refine (pairQ_mono (g := fun ω A F v x c y => Y A F ^ 2 +
      ENNReal.ofReal (N ω c y ^ (4 * d)) + ENNReal.ofReal D * (W (x - v) + W (y - c))) ?_).trans ?_
    · intro ω A F _ v x c y _ _
      by_cases hj' : 0 < interaction L (c - x)
      · apply mul_le_mul_right
        have hN : ENNReal.ofReal (N ω c y ^ d) ^ (4 : ℕ) =
            ENNReal.ofReal (N ω c y ^ (4 * d)) := by
          rw [← ENNReal.ofReal_pow (by unfold N; positivity), ← pow_mul, Nat.mul_comm d 4]
        have hF : f (latticeEuclid (y - v)) ^ (4 : ℕ) ≤
            ENNReal.ofReal D * (W (x - v) + W (y - c)) := by
          unfold f D W
          rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by
            rw [show 2 * j * 4 = 8 * j by omega]
            exact displacement_weight hξ hj v x c y (hJ _ hj'))
        exact (product_bound _ _ _).trans (by rw [hN]; exact add_le_add_right hF _)
      · simp [edgeWeight, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hj')]
    · have hme (c y : Site) : Measurable fun ω => ENNReal.ofReal (N ω c y ^ (4 * d)) :=
        (measurable_of_countable (fun k : ℕ => ENNReal.ofReal (((k : ℝ) / clockScale L β) ^ (4 * d)))).comp
        (Auxiliary107.pivotalDist_measurable c y)
      rw [pairQ_add hβ (fun ω A F _ _ c y => Y A F ^ 2 + ENNReal.ofReal (N ω c y ^ (4 * d)))
        (fun _ _ _ v x c y => ENNReal.ofReal D * (W (x - v) + W (y - c)))
        (fun _ _ _ _ c y => measurable_const.add (hme c y)),
        pairQ_add hβ (fun _ A F _ _ _ _ => Y A F ^ 2)
          (fun ω _ _ _ _ c y => ENNReal.ofReal (N ω c y ^ (4 * d))) (fun _ _ _ _ _ _ => measurable_const),
        pairQ_mul (fun _ _ _ v x c y => W (x - v) + W (y - c)) ENNReal.ofReal_ne_top,
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hC.le (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      exact add_le_add (add_le_add hY hP) (mul_le_mul_right hW _)
  have hscale (x : Space) : ENNReal.ofReal (‖x‖ ^ (2 * j)) =
      ENNReal.ofReal (ξ ^ (2 * j)) * f x := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    exact congrArg ENNReal.ofReal (congrArg (fun r : ℝ => r ^ (2 * j))
      (mul_div_cancel₀ _ hξ.ne').symm)
  simp_rw [hscale, lintegral_const_mul _ hf]
  have hGl : g₀ * l ≤ G := (mul_le_mul_of_nonneg_left
    (by simpa using Real.rpow_le_rpow_of_exponent_ge hl hl₁ (by norm_num : (0.287 : ℝ) ≤ 1))
    hg₀.le).trans hGmin
  have hCG : C / G ≤ C / g₀ * l⁻¹ :=
    (div_le_div_of_nonneg_left hC.le (by positivity) hGl).trans_eq (by field_simp)
  have hCl : C ≤ C * l⁻¹ := le_mul_of_one_le_right hC.le (one_le_inv₀ hl |>.mpr hl₁)
  have hsum : C + C / G + D * (C / G) ≤ (C + (1 + D) * C / g₀) * l⁻¹ := by
    calc
      _ ≤ C * l⁻¹ + C / g₀ * l⁻¹ + D * (C / g₀ * l⁻¹) :=
        add_le_add (add_le_add hCl hCG) (mul_le_mul_of_nonneg_left hCG (by dsimp [D]; positivity))
      _ = _ := by ring
  apply (mul_le_mul_right (hb.trans (mul_le_mul_right
    (hm.trans (ENNReal.ofReal_le_ofReal hsum)) _)) _).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change ξ ^ (2 * j) * (2 ^ (d + 1) / l * ((C + (1 + D) * C / g₀) * l⁻¹)) =
    2 ^ (d + 1) * (C + (1 + D) * C / g₀) * l ^ (-2 : ℝ) * ξ ^ (2 * j)
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hl.le, Real.rpow_natCast,
    ← inv_pow, div_eq_mul_inv, pow_two l⁻¹]
  ring

end Auxiliary2991.StoppedTestedSpatialCycleCurvatureApproximation

open Auxiliary2991.StoppedTestedSpatialCycleCurvatureApproximation

set_option linter.unusedVariables false in
theorem stopped_tested_spatial_cycle_curvature_approximation_of_inputs_v2
    (h_stopped_tested_spatial_cycle_two_frequency_approximation :
      set_option backward.proofsInPublic true in
      ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let R := q + 4
        let g := ContactGraph.cycle (R / 2)
        let i₀ : Fin g.n := ⟨0, by
          change 0 < 2 * (R / 2)
          have hq₀ := hq.2.2
          omega⟩
        let i₁ : Fin g.n := ⟨g.n - 1, by have hi := i₀.isLt; omega⟩
        let pos : Fin g.n := ⟨3, by
          change 3 < 2 * (R / 2)
          have hq₀ := hq.2.2
          omega⟩
        let marks := markVector [i₀, i₁]
        let N (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) :=
          pivotalDist (η pos) (ℓ ((finRotate (2 * (R / 2))).symm pos)).2 (ℓ pos).1
        let F (k : EuclideanSpace ℝ (Fin 6)) (z : ℝ) (part : ℂ → ℝ) : LabelledTest g marks :=
          fun η _ ℓ v => ENNReal.ofReal (part
            ((clockTest (clockScale L β) z (N η ℓ) : ℝ) *
              (∑ s : Fin (marks i₀), ∑ t : Fin (marks i₁),
                F16.latticePhase k (v i₁ t - v i₀ s))))
        let value (k : EuclideanSpace ℝ (Fin 6)) (z : ℝ) (part : ℂ → ℝ) :=
          exposureG L β g i₀ marks (F k z part)
        let genuine (z : ℝ) (k : EuclideanSpace ℝ (Fin 6)) :=
          ((value k z Complex.re - value k z (fun u => -u.re) : ℝ) : ℂ) +
            Complex.I * ((value k z Complex.im - value k z (fun u => -u.im) : ℝ) : ℂ)
        let mass := exposureSum L β g i₀
          (fun cfg A => (∀ i, (A i : Set Site) ∈ clusters (cfg none)) ∧ Function.Injective A)
          (fun cfg _ _ => cfg none) marks (fun _ _ _ _ => 1)
        let ξ := corrLength L β
        0 < ξ ∧ 0 < xiSqReal L β ∧ 0 < flowLambda L β ∧ 1 ≤ clockScale L β ∧
        0 < exposureUnit L β g marks ∧ mass < ⊤ ∧
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), ∃ hz : F22.IsRadialClockParameter z,
        ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
          let w := ξ • k
          let hR : 2 ≤ R := by omega
          ‖genuine z k - (testedTwoFrequencyCycleProfile (𝕜 := ℝ) R hR w z hz : ℂ)‖ ≤
            C * flowLambda L β ^ (2 * c))
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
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
    (h_continuum_clock_cycle_profile_curvature_and_derivatives :
      open scoped ContDiff in
      ∀ (R : ℕ) (hR : 2 ≤ R),
    let S (z : ℝ) (r : ℝ) := (r ^ (R - 2) + r ^ R) * clockRadialKernel z r
    (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∃ hz : F22.IsRadialClockParameter z,
        let f (w : EuclideanSpace ℝ (Fin 6)) := testedTwoFrequencyCycleProfile R hR w z hz
        Integrable (S z) clockRadialMeasure ∧ ContDiff ℝ ∞ f ∧
        -Laplacian.laplacian f 0 = 2 * ∫ r, S z r ∂clockRadialMeasure) ∧
    (∀ j : ℕ, ∃ C > (0 : ℝ), ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∀ hz : F22.IsRadialClockParameter z, ∀ w : EuclideanSpace ℝ (Fin 6),
      ‖iteratedFDeriv ℝ j (fun u => testedTwoFrequencyCycleProfile R hR u z hz) w‖ ≤ C) ∧
    (let f := twoFrequencyCycleProfile 2 (by omega)
     ContDiffAt ℝ 2 f 0 ∧ -Laplacian.laplacian f 0 = 2 * cycleConst 2 + 2 * cycleConst 4 ∧
       -Laplacian.laplacian f 0 = 11 / 5))
    (h_spatial_weight_and_resolved_contact_pair_moments :
      ∀ (j p : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let w := fun x : Site => (1 + ‖latticeEuclid x‖ / ξ) ^ (2 * j)
        let Q (f : (Bond → Bool) → Set Site → Set Site → Site → Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (b : A) (x : A) (c : F.val) (y : F.val),
                ENNReal.ofReal (interaction L (c.val - x.val)) * f ω A F.val b x c y) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        (∀ x y, w (x + y) ≤ w x * w y) ∧
        (∀ x, 0 < interaction L x → w x ≤ (4 : ℝ) ^ j) ∧
        Summable (fun x => (twoPoint L β x).toReal * w x) ∧
        Summable (fun x => sigmaLaw L β x * w x) ∧
        (∑' x, (twoPoint L β x).toReal * w x) ≤ C * χ ∧
        (∑' x, sigmaLaw L β x * w x) ≤ C ∧
        Q (fun _ A F _ _ _ _ => Y A F ^ 2) ≤ ENNReal.ofReal C ∧
        Q (fun ω _ _ b x _ _ => ENNReal.ofReal (((pivotalDist ω b x : ℝ) / clockScale L β) ^ p)) +
          Q (fun ω _ _ _ _ c y => ENNReal.ofReal (((pivotalDist ω c y : ℝ) / clockScale L β) ^ p)) ≤
            ENNReal.ofReal (C / G) ∧
        Q (fun _ _ _ b x _ _ => ENNReal.ofReal (w (x - b))) +
          Q (fun _ _ _ _ _ c y => ENNReal.ofReal (w (y - c))) ≤ ENNReal.ofReal (C / G))
    (h_clock_ordered_contact_switching :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (allowed : Set Bond) (hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
    (x y : Site),
    open Classical in
    let R := Finset.univ.map r
    let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
    let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
      Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
      x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
      ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
    let orderedCut (ω : Bond → Bool) :=
      y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
        StrictMono (fun i => p.edges.idxOf (r i).val)
    let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
    (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
      chain ω A →
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
    (∀ ω : Bond → Bool, orderedCut ω →
      (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
    (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (entryJ L ^ j) *
        (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
          then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ j) *
        (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β)))
    (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    set_option backward.proofsInPublic true in
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let R := q + 4
        let g := ContactGraph.cycle (R / 2)
        let i₀ : Fin g.n := ⟨0, by
          change 0 < 2 * (R / 2)
          have hq₀ := hq.2.2
          omega⟩
        let i₁ : Fin g.n := ⟨g.n - 1, by have hi := i₀.isLt; omega⟩
        let pos : Fin g.n := ⟨3, by
          change 3 < 2 * (R / 2)
          have hq₀ := hq.2.2
          omega⟩
        let marks := markVector [i₀, i₁]
        let N (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) :=
          pivotalDist (η pos) (ℓ ((finRotate (2 * (R / 2))).symm pos)).2 (ℓ pos).1
        let F (k : EuclideanSpace ℝ (Fin 6)) (z : ℝ) (part : ℂ → ℝ) : LabelledTest g marks :=
          fun η _ ℓ v => ENNReal.ofReal (part
            ((clockTest (clockScale L β) z (N η ℓ) : ℝ) *
              (∑ s : Fin (marks i₀), ∑ t : Fin (marks i₁),
                F16.latticePhase k (v i₁ t - v i₀ s))))
        let value (k : EuclideanSpace ℝ (Fin 6)) (z : ℝ) (part : ℂ → ℝ) :=
          exposureG L β g i₀ marks (F k z part)
        let genuine (z : ℝ) (k : EuclideanSpace ℝ (Fin 6)) :=
          ((value k z Complex.re - value k z (fun u => -u.re) : ℝ) : ℂ) +
            Complex.I * ((value k z Complex.im - value k z (fun u => -u.im) : ℝ) : ℂ)
        let mass := exposureSum L β g i₀
          (fun cfg A => (∀ i, (A i : Set Site) ∈ clusters (cfg none)) ∧ Function.Injective A)
          (fun cfg _ _ => cfg none) marks (fun _ _ _ _ => 1)
        let ξ := corrLength L β
        0 < ξ ∧ 0 < xiSqReal L β ∧ 0 < flowLambda L β ∧ 1 ≤ clockScale L β ∧
        0 < exposureUnit L β g marks ∧ mass < ⊤ ∧
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let integrand (r : ℝ) := (r ^ (R - 2) + r ^ R) * clockRadialKernel z r
          let S := 2 * ∫ r, integrand r ∂clockRadialMeasure
          Integrable integrand clockRadialMeasure ∧ ContDiffAt ℝ 2 (genuine z) 0 ∧
          ‖-Laplacian.laplacian (genuine z) 0 / (xiSqReal L β : ℂ) - (S : ℂ)‖ ≤
            C * flowLambda L β ^ c := by
  intro M_B
  obtain ⟨τ₀, hτ₀, hfreq⟩ :=
    h_stopped_tested_spatial_cycle_two_frequency_approximation Cb CopAbs δ c₀ Ce K K' hδ hc₀ hc₀₁
      Cboundary q hq rowLoss rowDecay rowWindow rowPower rowWidth M_B
  refine ⟨τ₀, hτ₀, ?_⟩
  intro τe htau htau₀ earlyCut earlyErr Cfixed
  obtain ⟨c, hc, hf⟩ := hfreq τe htau htau₀ earlyCut earlyErr Cfixed
  obtain ⟨j, hj, he⟩ := interpolation_power c hc
  refine ⟨c, hc, ?_⟩
  intro Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder horder
  obtain ⟨A, hA, Lf, _, hf⟩ := hf Klook rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder horder
  let R := q + 4
  let d := R - 2
  let m := R / 2
  have hR : 2 ≤ R := by dsimp [R]; omega
  have hRE : 2 * m = R := by
    obtain ⟨a, ha⟩ := hq.1
    dsimp [m, R]
    omega
  have hd : (d + 1) + 1 = 2 * m := by dsimp [d]; omega
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨gmin, hgmin, Ct, _, Cw, _, Ca, _, Ls, hs⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  obtain ⟨Dpair, hDpair, Lp, hpair⟩ :=
    h_spatial_weight_and_resolved_contact_pair_moments (4 * j) (4 * d) (by omega)
      δ (max 2 M_B) c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Dp, hDp, hp⟩ := (h_continuum_clock_cycle_profile_curvature_and_derivatives R hR).2.1 (2 * j)
  let D := 2 ^ (d + 1) * (Dpair + (1 + 3 ^ (8 * j)) * Dpair / gmin)
  obtain ⟨C, hC, hcmp⟩ := compare_curvature hj hc he hA
    (show 0 < D by dsimp [D]; positivity) hDp
  have hlim : Tendsto entryJ atTop (𝓝 0) :=
    Auxiliary521.tendsto_entryJ.mono_right nhdsWithin_le_nhds
  obtain ⟨Lj, hLj⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hc₀))
  let L₀ := max (max 1 Lf) (max (max Ls Lp) Lj)
  refine ⟨C, hC, L₀, by dsimp [L₀]; omega, ?_⟩
  intro L hL T hStanding hStop hVar hLoss hRank β hβ hstart hend
  simp only [L₀, max_le_iff] at hL
  obtain ⟨⟨hL₁, hLf⟩, ⟨⟨hLs, hLp⟩, hLj'⟩⟩ := hL
  have hEntry := hStanding.1
  obtain ⟨hβlo, hlamEntry⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hEntry hβ hstart hend
  have hβ₀ : 0 < β := by exact_mod_cast (show (0 : ℝ) < β by linarith)
  have hlam₁ : flowLambda L β ≤ 1 := hlamEntry.trans
    (by rw [inv_mul_eq_div, div_le_one hc₀]; exact (hLj L hLj').le)
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  let i₁ : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  let pos : Fin (2 * m) := ⟨3, by rw [hRE]; have := hq.2.2; dsimp [R]; omega⟩
  have hi : i₁ ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    change 2 * m - 1 = 0 at this
    have := hq.2.2
    dsimp [R, m] at *
    omega
  obtain ⟨hξ, hξsq, hlam, hn, hU, hmass, hphase⟩ :=
    hf L hLf T hStanding hStop hVar hLoss hRank β hβ hstart hend
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by
    linarith [Auxiliary269.one_le_entryS0 hL₁]
  have hGmin := ((hs L hLs T hEntry).2.2 β hβ hhalf hend).2.2.2.1
  have hG : 0 < flowG L β := (mul_pos hgmin (Real.rpow_pos_of_pos hlam _)).trans_le hGmin
  obtain ⟨_, hJ, _, _, _, _, hY, hpiv, hdisp⟩ := hpair L hLp T hEntry β hβ hstart hend
  intro _ _ _ _ _ _ _ _ _ genuine _ ξ
  refine ⟨hξ, hξsq, hlam, hn, hU, hmass, ?_⟩
  intro z hz
  obtain ⟨hz₁, hzPhase⟩ := hphase z hz
  obtain ⟨hz₂, hIntegrable, hCont, hLap⟩ :=
    (h_continuum_clock_cycle_profile_curvature_and_derivatives R hR).1 z hz
  have hzEq : hz₂ = hz₁ := Subsingleton.elim _ _
  subst hz₂
  let t (ω : Bond → Bool) (ell : Contacts m) :=
    clockTest (clockScale L β) z (pivotalDist ω (ell ((finRotate (2 * m)).symm pos)).2 (ell pos).1)
  have ht ell : Measurable fun ω => t ω ell :=
    (measurable_of_countable (clockTest (clockScale L β) z : ℕ → ℝ)).comp
      (Auxiliary107.pivotalDist_measurable _ _)
  have hn₀ : 0 < clockScale L β := zero_lt_one.trans_le hn
  have hbase : 0 ≤ 1 - z / clockScale L β ∧ 1 - z / clockScale L β ≤ 1 :=
    ⟨sub_nonneg.mpr ((div_le_self hz.1 hn).trans (hz.2.trans (by norm_num))),
      sub_le_self _ (div_nonneg hz.1 hn₀.le)⟩
  have ht₀ (ω : Bond → Bool) (ell : Contacts m) : 0 ≤ t ω ell := by
    unfold t clockTest
    exact pow_nonneg hbase.1 _
  have ht₁ (ω : Bond → Bool) (ell : Contacts m) : t ω ell ≤ 1 := by
    unfold t clockTest
    exact pow_le_one₀ hbase.1 hbase.2
  let μ := testedMeasure L β t hi
  have hμ : IsFiniteMeasure μ := by
    constructor
    rw [← lintegral_one]
    refine (testedMeasure_moment L β t ht ht₁ hi _ measurable_const).trans_lt ?_
    rw [← Auxiliary370.raw_eq L β hi]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass
  have hgen : charFun μ = genuine z := by
    funext k
    exact tested_charFun L β t ht ht₀ hi hU k
  let P (w : Space) := testedTwoFrequencyCycleProfile (𝕜 := ℝ) R hR w z hz₁
  have hmoment := stopped_moment hL₁ hβ₀ hβ hd i₁ rfl j hj hξ hG hχ hn₀ hlam hlam₁
    hgmin hGmin hDpair hJ hY (le_add_self.trans hpiv)
      (by exact (pairQ_add hβ
      (fun _ _ _ v x _ _ => ENNReal.ofReal ((1 + ‖latticeEuclid (x - v)‖ / ξ) ^ (2 * (4 * j))))
      (fun _ _ _ _ _ c y => ENNReal.ofReal ((1 + ‖latticeEuclid (y - c)‖ / ξ) ^ (2 * (4 * j))))
      (fun _ _ _ _ _ _ => measurable_const)).le.trans hdisp) t ht ht₁ hi
  obtain ⟨hDiff, hbound⟩ :=
    hcmp μ P ξ (flowLambda L β) hξ hlam hlam₁ hmoment
      (hCont.of_le (WithTop.coe_le_coe.mpr (show ((2 * j : ℕ) : ℕ∞) ≤ ⊤ from le_top))) (hp z hz hz₁)
      (fun k hk => by rw [hgen]; exact hzPhase k hk)
  refine ⟨hIntegrable, hgen ▸ hDiff, ?_⟩
  rw [← hgen, ← corrLength_sq]
  change ‖-Laplacian.laplacian (charFun μ) 0 / ((ξ ^ 2 : ℝ) : ℂ) -
    ((2 * ∫ r, (r ^ (R - 2) + r ^ R) * clockRadialKernel z r ∂clockRadialMeasure : ℝ) : ℂ)‖ ≤ _
  rw [← hLap, Complex.ofReal_neg, sub_neg_eq_add]
  exact hbound

end Z6
