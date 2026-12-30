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
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.DeficitPositivity
import Z6.Proofs.ClockStoppedHMassBoundAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Spatial.AttachmentSquareCurvatureAux
import Z6.Proofs.SpatialMassFirstDerivativeAux
import all Z6.Proofs.SpatialForcingIdentity

/-!
# Stopped spatial forcing in clock coordinates

At zero clock frequency the labelled displacement moment is the second moment of the displacement
deficit. This identifies the discrepancy in the exact forcing. The rank-two estimate and scalar
forcing then bound the error.
-/

public section

open Filter MeasureTheory UnitAddTorus Asymptotics
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace Z6
namespace Auxiliary2991.StoppedSpatialForcingClockDiscrepancyExpansion

open Auxiliary821 (sqDist)
open Auxiliary857 (qMoment qRow)

variable {L : ℕ} {β : ℝ≥0}

private theorem swap {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a :=
  (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm

private theorem contact_atom (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c u v : Site) :
    ENNReal.ofReal (F18.contactSum L F b c fun x y => vertexDeficit L β F x u y v) =
      ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b)) * ENNReal.ofReal (interaction L (y.val - c)) *
          ENNReal.ofReal (vertexDeficit L β F x.val u y.val v) := by
  let f (x y : {x : Site // x ∉ F}) :=
    interaction L (x.val - b) * interaction L (y.val - c) *
      vertexDeficit L β F x.val u y.val v
  have hJ (x y : {x : Site // x ∉ F}) :
      0 ≤ interaction L (x.val - b) * interaction L (y.val - c) :=
    mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _)
  have hn (x y) : 0 ≤ f x y := mul_nonneg (hJ x y) (Auxiliary47.vertexDeficit_nonneg L β F _ _ _ _)
  have hx : Summable fun x => ∑' y, f x y :=
    Auxiliary635.summable_of_finite_site (Auxiliary635.interaction_support_finite L b) _ fun x hx => by
      by_contra h
      exact hx (by simp [f, show interaction L (x.val - b) = 0 from not_ne_iff.mp h])
  have hy (x) : Summable (f x) :=
    Auxiliary635.summable_of_finite_site (Auxiliary635.interaction_support_finite L c) _ fun y hy => by
      by_contra h
      exact hy (by simp [f, show interaction L (y.val - c) = 0 from not_ne_iff.mp h])
  change ENNReal.ofReal (∑' x, ∑' y, f x y) = _
  rw [ENNReal.ofReal_tsum_of_nonneg (fun x => tsum_nonneg (hn x)) hx]
  refine tsum_congr fun x => ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (hn x) (hy x)]
  refine tsum_congr fun y => ?_
  unfold f
  rw [ENNReal.ofReal_mul (hJ x y), ENNReal.ofReal_mul (Bridge.interaction_nonneg L _)]

private theorem contact_pair (L : ℕ) (β : ℝ≥0) (F : Finset Site) (u v : Site) :
    (∑ b ∈ F, ∑ c ∈ F,
        ENNReal.ofReal (F18.contactSum L F b c fun x y => vertexDeficit L β F x u y v)) =
      ∑' x : Auxiliary857.Outside F, ∑' y : Auxiliary857.Outside F,
        Auxiliary857.w L F x.val * Auxiliary857.w L F y.val *
          ENNReal.ofReal (vertexDeficit L β F x.val u y.val v) := by
  simp_rw [contact_atom, swap]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  simp only [Auxiliary857.w, attachWeight, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => Bridge.interaction_nonneg L _), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

private theorem exterior_moment (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site) :
    (∑ b ∈ F, ∑ c ∈ F,
      ∫⁻ p, sqDist (p.2 - p.1) ∂F18.exteriorLabels L β F b c) = qMoment L β F := by
  simp only [F18.exteriorLabels, lintegral_sum_measure, lintegral_smul_measure,
    smul_eq_mul, lintegral_dirac]
  simp_rw [swap, ← Finset.sum_mul, contact_pair]
  rw [Auxiliary857.q_expand hβ, tsum_prod']
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [Auxiliary857.quad (fun u v (x y : Auxiliary857.Outside F) =>
    Auxiliary857.w L F x.val * Auxiliary857.w L F y.val *
      ENNReal.ofReal (vertexDeficit L β F x.val u y.val v) * sqDist (v - u))]
  refine tsum_congr fun x => tsum_congr fun y => tsum_congr fun u => tsum_congr fun v => ?_
  ac_rfl

private abbrev Labels := (Finset Site × Finset Bond) × ℕ × Site × Site

private theorem labelled_moment (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ p : Labels, sqDist (p.2.2.2 - p.2.2.1) ∂clockLabelledMeasure L β) =
      ∑' z, sqDist z * qRow L β z := by
  have hatom (F : Finset Site) (E : Finset Bond) (b c : Site) (N : ℕ) :
      (∫⁻ p : Labels, sqDist (p.2.2.2 - p.2.2.1)
        ∂((F18.exteriorLabels L β F b c).map fun p => ((F, E), N, p))) =
        ∫⁻ p, sqDist (p.2 - p.1) ∂F18.exteriorLabels L β F b c := by
    rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  trans ∑' F, Auxiliary105.bracketAtom L β F * qMoment L β F
  · unfold clockLabelledMeasure F18.seedClockSum
    simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
      smul_eq_mul, hatom, ENNReal.tsum_mul_right]
    refine tsum_congr fun F => ?_
    rw [← exterior_moment hβ, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_mul, Auxiliary635.sum_seedClockMass hβ, Auxiliary635.rootBracket_seedInd hβ,
      Auxiliary105.bracketAtom, div_eq_mul_inv]
  · simp only [qRow, Auxiliary857.average_atoms hβ, qMoment, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _

private theorem sigma_zero (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hint : Integrable (fun p : Labels => ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2)
      (clockLabelledMeasure L β)) :
    clockSigma L β (0 : ℝ) =
      (∑' z, ‖latticeEuclid z‖ ^ 2 * lossQDisp L β z) / (cycleUnitU L β 2 * xiSqReal L β) := by
  have he := labelled_moment hβ
  have hf : (∑' z, sqDist z * qRow L β z) < ⊤ := by
    rw [← he]
    exact hint.lintegral_lt_top
  have hw := (Auxiliary857.weighted_sum _ hf).tsum_eq
  simp_rw [Auxiliary857.q_real hβ] at hw
  simp only [clockSigma, clockLabelledH, clockTest, zero_div, sub_zero, one_pow, mul_one,
    RCLike.ofReal_real_eq_id, id_eq]
  rw [hw, ← he, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => sq_nonneg _) hint.aestronglyMeasurable]
  rfl

private theorem H_zero (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hU : 0 < cycleUnitU L β 2) :
    clockHTransform L β (0 : ℝ) = lossQ L β / cycleUnitU L β 2 := by
  have hm : clockMuH L β Set.univ = clusterAverage L β
      (finLift fun A => ENNReal.ofReal (boundaryDeficit L β A 1 1)) := by
    rw [Auxiliary635.clockMuH_univ hβ, Auxiliary857.average_atoms hβ]
    exact tsum_congr fun A => by
      rw [Auxiliary635.rootBracket_seedInd hβ, Auxiliary105.bracketAtom, div_eq_mul_inv]
  have hr : (clockMuH L β Set.univ).toReal = lossQ L β := by
    let f (K : Set Site) :=
      finLift (fun A => ENNReal.ofReal (boundaryDeficit L β A 1 1)) K / (K.encard : ℝ≥0∞)
    have hf : ∀ᵐ cfg ∂percolationMeasure L β, f (cluster cfg 0) < ⊤ := by
      refine ae_of_all _ fun cfg =>
        ENNReal.div_lt_top ?_ (zero_lt_one.trans_le (one_le_encard_cluster cfg)).ne'
      unfold finLift
      split <;> simp
    rw [hm, clusterAverage, ← integral_toReal (aemeasurable_comp_cluster' hβ f) hf,
      lossQ, clusterAverageReal]
    refine integral_congr_ae (ae_of_all _ fun cfg => ?_)
    simp only [f, ENNReal.toReal_div, finLift]
    split <;> simp [ENNReal.toReal_ofReal (Auxiliary635.boundaryDeficit_nonneg hβ _)]
  have ht : clockHTransform L β (0 : ℝ) = (clockH L β Set.univ).toReal := by
    simp [clockHTransform, clockTest, Measure.real]
  rw [ht, clockH, smul_apply, smul_eq_mul, ENNReal.toReal_mul, hr,
    ENNReal.toReal_ofReal (inv_pos.mpr hU).le, div_eq_inv_mul]

private theorem sigma_center (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hU : 0 < cycleUnitU L β 2)
    (hint : Integrable (fun p : Labels => ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2)
      (clockLabelledMeasure L β)) :
    clockSigma L β (0 : ℝ) = 43 / 20 + 2 * clockDiscrepancyH L β + spatialClockDiscrepancy L β := by
  rw [clockDiscrepancyH, H_zero hβ hU, sigma_zero hβ hint, spatialClockDiscrepancy]
  ring

-- The scalar estimate asks for a positive catalogue constant. At the entry time,
-- the provisional inequality rules out v = 0 and the early cycle estimate bounds |v|.
private theorem fixed_pos {δ M c₀ T B γ c C : ℝ} {K K' : ℕ → ℝ} {R : ℕ}
    (hL : 1 ≤ L) (H : EntryHistory L δ M c₀ K K' T)
    (hF : EntryFixedRank B R (1 / 2) γ c 1 C L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L β)
    (ht : flowTime L β ≤ T) : 0 < C := by
  obtain ⟨b, hb, hle, he⟩ := Auxiliary269.exists_entry_time hL hβ hs
  have hb₀ : 0 ≤ b := by linarith only [hb]
  have hbc : ENNReal.ofReal b < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hle).trans_lt (by simpa using hβ)
  have hs₀ := Auxiliary269.one_le_entryS0 hL
  have hv := (H.1.2.2.2 b hb₀ hbc (by linarith only [hs₀, he]) (he.le.trans (hs.trans ht))).2.1
  have hv₀ : vRate L b ≠ 0 := by
    intro hvz
    rw [hvz, zero_div, zero_add, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at hv
    linarith only [hv, H.1.2.1]
  let b' : ℝ≥0 := ⟨b, hb₀⟩
  have hbc' : (b' : ℝ≥0∞) < criticalIntensity L := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact hbc
  have he' : flowTime L b' = entryS0 L := he
  have hcy := (hF.2.2.2.2 b' hbc' (by linarith only [he', hs₀]) he'.le).2.1
  have hp : 0 < C * entryJ L :=
    lt_of_lt_of_le (add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr hv₀)) hcy.1
  exact pos_of_mul_pos_left hp (entryJ_pos hL).le

private theorem expansion_bound {lam F g h x σ Γ p d rg rv A B D a b e c : ℝ}
    (hl : 0 < lam) (hl₁ : lam ≤ 1) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (ha : c ≤ a) (hb : c ≤ b) (he : c ≤ e)
    (hσ : σ = 43 / 20 + 2 * h + x)
    (hF : F = Γ - lam * p / d - 2 * lam * σ)
    (hΓ : |Γ| ≤ A * lam ^ (1 + a))
    (hp : |p / d - 11 / 5| ≤ B * lam ^ b)
    (hg : g + 3 * lam = -2 * lam * h + rg)
    (hr : |rg| + |rv| ≤ D * lam ^ (1 + e)) :
    |F - (13 / 6) * g - lam * (h / 3 - 2 * x)| ≤
      (A + B + (13 / 6) * D) * lam ^ (1 + c) := by
  have hid : F - (13 / 6) * g - lam * (h / 3 - 2 * x) =
      Γ - lam * (p / d - 11 / 5) - (13 / 6) * rg := by
    rw [hF, hσ, show g = -2 * lam * h + rg - 3 * lam from eq_sub_of_add_eq hg]
    ring
  have h₁ := hΓ.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hl hl₁ (add_le_add_right ha 1)) hA.le)
  have h₂ : |lam * (p / d - 11 / 5)| ≤ B * lam ^ (1 + c) := by
    rw [abs_mul, abs_of_pos hl, Real.rpow_add hl, Real.rpow_one, mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hl hl₁ hb) hB.le)) hl.le
  have h₃ : |13 / 6 * rg| ≤ 13 / 6 * (D * lam ^ (1 + c)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 6)]
    exact mul_le_mul_of_nonneg_left (((le_add_of_nonneg_right (abs_nonneg rv)).trans hr).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hl hl₁ (add_le_add_right he 1)) hD.le)) (by norm_num)
  rw [hid, add_mul, add_mul, mul_assoc (13 / 6 : ℝ)]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃)

end Auxiliary2991.StoppedSpatialForcingClockDiscrepancyExpansion

theorem stopped_spatial_forcing_clock_discrepancy_expansion_of_inputs
    (h_stopped_spatial_clock_exact_forcing :
      ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ c > (0 : ℝ), ∀ M_B : ℝ,
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C > (0 : ℝ),
          ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
          EntryStanding L δ (max 2 M_B) c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          EntryStrictVariance Ce L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
            let F_S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β
            let G := flowG L β
            let χ := chiReal L β
            let Γ (A : Finset Site) :=
              ((attachMoment L β A 1).toReal - G * χ * A.card) *
                ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
                  ‖attachFirstMoment L β A‖ ^ 2
            let Γterm := 4 * clusterAverageReal L β (finLift Γ) / (G ^ 2 * χ ^ 3 * xiSqReal L β)
            spatialSecondMoment L β < ⊤ ∧ 0 < s₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
            (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
            DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
            0 < flowLambda L β ∧ 0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧
            lossPSpatial L β < ⊤ ∧ 0 ≤ (lossPSpatial L β).toReal ∧
            (∀ A : Finset Site, attachMoment L β A 1 < ⊤ ∧ attachSecondMoment L β A < ⊤) ∧
            Integrable (fun cfg : Bond → Bool => finLift Γ (cluster cfg 0) / ((cluster cfg 0).encard : ℝ≥0∞).toReal)
              (percolationMeasure L β) ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2) (clockLabelledMeasure L β) ∧
            F_S = Γterm - flowLambda L β * (lossPSpatial L β).toReal /
              (cycleUnitU L β 2 * xiSqReal L β) - 2 * flowLambda L β * clockSigma L β (0 : ℝ) ∧
            |Γterm| ≤ C * flowLambda L β ^ (1 + c))
    (h_stopped_spatial_clock_source_and_rank_two_moment :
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
            let ratio := (lossPSpatial L β).toReal / (cycleUnitU L β 2 * xiSqReal L β)
            0 < flowLambda L β ∧ 0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧
            lossPSpatial L β < ⊤ ∧ |ratio - 11 / 5| ≤ C * flowLambda L β ^ c ∧
            let sourceProfile (z : ℝ) (r : ℝ) := (r + r ^ 3) * clockRadialKernel z r
            ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
              let test := clockTest (clockScale L β) (z : ℂ)
              Integrable (sourceProfile z) clockRadialMeasure ∧
              Integrable (fun p : ℕ × ℕ × Site => ‖latticeEuclid p.2.2‖ ^ 2 * ‖test p.1‖)
                (F18.sourceLaw L β) ∧
              ContDiffAt ℝ 2 (clockPhasedSource L β test) 0 ∧
              ‖clockSpatialSource L β test - ((2 * ∫ r, sourceProfile z r ∂clockRadialMeasure : ℝ) : ℂ)‖ ≤
                C * flowLambda L β ^ c)
    (h_clock_scalar_forcings_and_corrected_B :
      ∀ (R : ℕ) (hR : 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ) (Cboundary δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
        (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∀ M_B : ℝ,
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (γ : ℝ) (ce : ℝ) (Ce : ℝ), 0 < γ → 0 < ce → 0 < Ce →
        ∃ c > (0 : ℝ),
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        1 ≤ profileOrder →
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧
        ∀ L ≥ L₀, ∀ T : ℝ,
          EntryStanding L δ (max 2 M_B) c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          EntryStrictVariance Cvar L → EntryFixedRank Cboundary R (1 / 2) γ ce 1 Ce L →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          ∃ rg rv rB : ℝ≥0 → ℝ,
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
              let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
                (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
                12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
              let lam := flowLambda L β
              let h := clockDiscrepancyH L β
              let d := clockDiscrepancyD L β
              volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
              0 < lam ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
              (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
              DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
              gRate L β + 3 * lam = -2 * lam * h + rg β ∧
              F_V - 5 * gRate L β = -2 * lam * h - 6 * lam * d + rv β ∧
              |rg β| + |rv β| ≤ C * lam ^ (1 + c) ∧
              let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
              0 < flowB L β ∧ DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
              0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
              DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
              timeDeriv L Q β = F_V - 5 * gRate L β - gRate L β * vRate L β - vRate L β ^ 2 / 3 ∧
              timeDeriv L Q β = -2 * lam * h - 6 * lam * d + rB β ∧
              rB β = rv β - gRate L β * vRate L β - vRate L β ^ 2 / 3) ∧
          (∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
            IntervalIntegrable (fun b : ℝ => |rB b.toNNReal| * (flowG L b * chiReal L b))
              volume (βs : ℝ) (βt : ℝ) ∧
            (∫ b in (βs : ℝ)..(βt : ℝ), |rB b.toNNReal| * (flowG L b * chiReal L b)) ≤
              C * (flowLambda L βs ^ c + flowLambda L βs)))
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
    (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
      ∃ rs : ℝ≥0 → ℝ,
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let F_S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β
        spatialSecondMoment L β < ⊤ ∧ 0 < s₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        let lam := flowLambda L β
        let h := clockDiscrepancyH L β
        let x := spatialClockDiscrepancy L β
        0 < lam ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        F_S - (13 / 6) * gRate L β = lam * (h / 3 - 2 * x) + rs β ∧
        |rs β| ≤ C * lam ^ (1 + c) := by
  -- Continuation supplies the windows in the application. Here the window and
  -- its entry data are already among the hypotheses.
  have _windows := h_continuation_supplies_spatial_transport_windows
  intro M_B
  have hR : 2700 ≤ clockMaxRank q := by
    unfold clockMaxRank
    have := hq.2.1
    omega
  have heven : Even (clockMaxRank q) := by
    exact (hq.1.mul_left 3).add (by decide : Even (8 : ℕ))
  obtain ⟨a, ha, hex⟩ := h_stopped_spatial_clock_exact_forcing Cb CopAbs δ c₀ Ce K K'
    hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₁, hτ₁, h₁⟩ := hex M_B
  obtain ⟨τ₂, hτ₂, h₂⟩ := h_stopped_spatial_clock_source_and_rank_two_moment Cb CopAbs
    δ c₀ Ce K K' hδ hc₀ hc₀₁ Cboundary q hq rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨τ₃, hτ₃, h₃⟩ := h_clock_scalar_forcings_and_corrected_B (clockMaxRank q) hR heven
    Cb CopAbs Cboundary δ c₀ Ce K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth M_B
  refine ⟨min τ₁ (min τ₂ τ₃), lt_min hτ₁ (lt_min hτ₂ hτ₃), ?_⟩
  intro τe hτ hτle earlyCut earlyErr Cfixed
  obtain ⟨ht₁, ht₂₃⟩ := le_min_iff.mp hτle
  obtain ⟨ht₂, ht₃⟩ := le_min_iff.mp ht₂₃
  by_cases hpos : 0 < earlyCut ∧ 0 < earlyErr ∧ 0 < Cfixed
  case neg =>
    refine ⟨1, one_pos, ?_⟩
    intros
    refine ⟨1, one_pos, 1, le_rfl, ?_⟩
    intro L hL T H _ _ _ hF
    refine ⟨fun _ => 0, ?_⟩
    intro β hβ hs ht
    exact (hpos ⟨hF.2.2.1, hF.2.1, Auxiliary2991.StoppedSpatialForcingClockDiscrepancyExpansion.fixed_pos hL H.1 hF hβ hs ht⟩).elim
  obtain ⟨b, hb, hsrc⟩ := h₂ τe hτ ht₂ earlyCut earlyErr Cfixed
  obtain ⟨e, he, hsc⟩ := h₃ τe hτ ht₃ earlyCut earlyErr Cfixed hpos.1 hpos.2.1 hpos.2.2
  refine ⟨min a (min b e), lt_min ha (lt_min hb he), ?_⟩
  intro Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
    rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hOrder
  obtain ⟨A, hA, L₁, hL₁, hExact⟩ := h₁ τe hτ ht₁ Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
    Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨B, hB, L₂, -, hSource⟩ := hsrc Klook rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst profileOrder hOrder
  obtain ⟨D, hD, L₃, -, hScalar⟩ := hsc Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hOrder
  refine ⟨A + B + (13 / 6) * D, by positivity, max L₁ (max L₂ (max L₃ ⌈c₀⁻¹⌉₊)),
    hL₁.trans (le_max_left _ _), ?_⟩
  intro L hL T H hStop hVar hLoss hF
  obtain ⟨hl₁, hl'⟩ := max_le_iff.mp hL
  obtain ⟨hl₂, hl''⟩ := max_le_iff.mp hl'
  obtain ⟨hl₃, hlc⟩ := max_le_iff.mp hl''
  obtain ⟨rg, rv, _, hRates, -⟩ := hScalar L hl₃ T H hVar hF hStop
  let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
  let F (β : ℝ≥0) := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
    (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β
  refine ⟨fun β => F β - (13 / 6) * gRate L β -
    flowLambda L β * (clockDiscrepancyH L β / 3 - 2 * spatialClockDiscrepancy L β), ?_⟩
  intro β hβ hs ht
  obtain ⟨hfin, hS, hG, hχ, hdiff, hdiff', hlog, hlam, hU, -, -, -, -, -, hint, hid, hΓ⟩ :=
    hExact L hl₁ T H hStop hVar β hβ hs ht
  obtain ⟨-, -, -, -, hp, -⟩ := hSource L hl₂ T H hStop hVar hLoss hF β hβ hs ht
  obtain ⟨-, -, -, -, -, hlogG, -, -, hg, -, hr, -⟩ := hRates β hβ hs ht
  have hlam₁ := (Auxiliary242.lambda_le_one (hL₁.trans hl₁) hlc H.1 hβ hs ht).2
  refine ⟨hfin, hS, hG, hχ, hdiff, hdiff', hlog, hlam, hlogG, (add_sub_cancel _ _).symm, ?_⟩
  exact Auxiliary2991.StoppedSpatialForcingClockDiscrepancyExpansion.expansion_bound hlam hlam₁ hA hB hD (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    (Auxiliary2991.StoppedSpatialForcingClockDiscrepancyExpansion.sigma_center hβ hU hint) hid hΓ hp hg hr

end Z6
