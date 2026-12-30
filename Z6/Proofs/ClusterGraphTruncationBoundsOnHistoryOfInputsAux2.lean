module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
public import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux
import Z6.Assembly.MomentGenerator
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux2
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Assembly.ChiBijection
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.GhostPivotalFactorialRecursion
public import Z6.Assembly.ExplorationScore
public import Z6.Assembly.TranscriptScoreMoment
public import Z6.Assembly.ShapeScoreTruncated
public import Z6.Spatial.ShapeScoreUntruncated
public import Z6.Spatial.MarkProfileDerivativeBoundsAux
public import Z6.Evolution.StoppedHistoryAvailability
public import Z6.Evolution.StoppedGrowthLowerBound
public import Z6.Evolution.StoppedReciprocalCoupling
public import Z6.Evolution.MarkedAttachmentMeansAux
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Evolution.FutureVolumeExteriorFormulaAux
public import Z6.Proofs.ShellSeedGrowthLowerBoundAux
public import Z6.Proofs.EarlierClusterAttachmentException
public import Z6.Proofs.PairSmallClusterContactMomentAux
public import Z6.Proofs.ClusterShapeScoreDifference
public import Z6.Proofs.SmallSeedBiasedComparison
public import Z6.Proofs.SmallSeedStoppedLikelihoodBound
public import Z6.Proofs.SmallSeedTiltedQueryBounds
public import Z6.Proofs.GhostHittingFreeBoxLimit
public import Z6.Proofs.GhostHittingScoreDerivativeBound
public import Z6.Proofs.GhostHittingIntensityComparison
public import Z6.Proofs.LargeRatePartOfAttachmentShell
public import Z6.Proofs.CommonBoundaryWeightForm
public import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Proofs.TruncatePairContactLossVolumeMarks
public import Z6.Proofs.LargeContactLowFrequencyCap
public import Z6.Proofs.PairNormalizedContactMomentAux
import Z6.Proofs.OddFirstPathTailAux
import Z6.Proofs.OddFirstPathSumBound
import Z6.Proofs.OddFirstPairSumBound
import all Z6.Proofs.GenuineGraphLeafSumsAndTruncation
import Z6.Proofs.ClusterGraphTruncationBoundsOnHistoryOfInputsAux

/-! # Cluster graph truncation on the history window: genuine and odd-first path tails -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2701

open Auxiliary1205 (graph_bound)

theorem hist_genuine {v s : ℕ} (hs : 0 < s) {u w : Fin s → Fin v} (loopless : ∀ e, u e ≠ w e)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) {γ₀ P M cg : ℝ} (hγ₀ : 0 < γ₀) (_hP : 0 < P)
    (hM : 2 ≤ M) (hcg : 0 < cg) :
    ∃ N : ℕ, ∀ {B : ℝ}, 0 < B → ∃ C > (0 : ℝ),
      ∀ {L : ℕ} {β : ℝ≥0} {γ X X3 : ℝ} (r : Fin v), 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β:ℝ) → (β:ℝ) ≤ 2 → 1 ≤ flowTime L β →
      flowB L β ≤ M →
      (∀ k : ℕ, 1 ≤ k → k ≤ N →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ B) →
      0 < flowLambda L β → flowLambda L β ≤ 1 → 8 * M ≤ flowLambda L β ^ (-γ) →
      γ₀ / 2 ≤ γ → γ ≤ 2 * γ₀ → cg * flowLambda L β ≤ flowG L β →
      flowLambda L β ^ (-γ) = X → flowLambda L β ^ (-3 * γ) = X3 →
      let g : ContactGraph := ⟨v, s, fun j => (u j, w j), fun _ => false, false⟩
      let bad (A : Fin v → Finset (Fin 6 → ℤ)) := (∃ i, X < normalizedVolume L β (A i)) ∨
        (∃ i, X3 < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
        ∃ j, ENNReal.ofReal (flowG L β * chiReal L β * X) < mergeRate L (A (u j)) (A (w j))
      exposureG L β g r a (withCutoff L β g a γ (fun _ A _ _ => if bad A then 1 else 0)) ≤
        C * flowLambda L β ^ P := by
  obtain ⟨p, hp⟩ := exists_nat_ge ((P + (2 * γ₀ + 1) * ((s:ℝ) + 1)) / (γ₀ / 2))
  have hp1 := (div_le_iff₀ (by positivity)).mp hp
  let n := (∑ i, a i) + (s - 1)
  refine ⟨4 * (p + n) + 5, fun {B} hB => ?_⟩
  obtain ⟨W, hW, R, hR, S, hS, hset⟩ := hist_setup p n (by omega) hM hB
  refine ⟨s * W / cg ^ (s + 1), by positivity,
    fun {L β γ X X3} r hL hb hb12 hb2 hft hBf hmom hl hl1 hx hg1' hg2' hglo hX hX3 => ?_⟩
  subst hX hX3
  intro g bad
  let x := flowLambda L β ^ (-γ)
  obtain ⟨-, htail, -⟩ := hset hL hb hb12 hb2 hft hBf hmom hx
  have hg := Auxiliary49.flowG_pos_of_mean_one hb (moment_generator hL hb).2.1
  have hg1 := Auxiliary103.flowG_le_one hL hb hg (moment_generator hL hb).2.1
  have hp' : P + (γ + 1) * ((s:ℝ) + 1) ≤ p * γ := by
    have h2 : (γ + 1) * ((s:ℝ) + 1) ≤ (2 * γ₀ + 1) * ((s:ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : (p:ℝ) * (γ₀ / 2) ≤ p * γ := mul_le_mul_of_nonneg_left hg1' (Nat.cast_nonneg p)
    linarith
  refine (graph_bound hL hb hg hg1 hl (by linarith : 1 ≤ flowLambda L β ^ (-γ)) hs loopless
    connected a hd r (H := W / (flowG L β * x ^ p)) (by positivity) htail).trans ?_
  exact Auxiliary1205.absorb hl hl1 hcg hglo hW hp'

set_option linter.unusedVariables false in

theorem hist_path_tail {v s : ℕ} (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v)
    (loopless : ∀ j, u j ≠ w j)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (hleaf : ∃ i : Fin v, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4) {γ₀ P M cg : ℝ}
    (hγ₀ : 0 < γ₀) (hP : 0 < P) (hM : 2 ≤ M) (hcg : 0 < cg) :
    ∃ N : ℕ, ∀ {B : ℝ}, 0 < B → ∃ C > (0 : ℝ),
      ∀ {L : ℕ} {β : ℝ≥0} {γ X X3 : ℝ}, 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β:ℝ) → (β:ℝ) ≤ 2 → 1 ≤ flowTime L β →
      flowB L β ≤ M →
      (∀ k : ℕ, 1 ≤ k → k ≤ N →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ B) →
      0 < flowLambda L β → flowLambda L β ≤ 1 → 8 * M ≤ flowLambda L β ^ (-γ) →
      γ₀ / 2 ≤ γ → γ ≤ 2 * γ₀ → cg * flowLambda L β ≤ flowG L β →
      flowLambda L β ^ (-γ) = X → flowLambda L β ^ (-3 * γ) = X3 →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, X < Z (A i)) ∨
          (∃ i, X3 < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ j, ENNReal.ofReal (Gχ * X) < mergeRate L (A (u j)) (A (w j))
        let event := fun odd => withCutoff L β (graph odd) a γ
          (fun _ A _ _ => if bad A then 1 else 0)
        let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
        ∀ odd, (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) →
          exposureJo L β (graph odd) root a (event odd) ≤ C * lam ^ P := by
  have h_path_sum := Aux5Split.path_sum_bound
  have h_pair_sum := Aux5Split.pair_sum_bound
  obtain ⟨p, hp⟩ := exists_nat_ge ((P + ((s:ℝ) + 1) + 2 * γ₀ * ((10 + 5 * v : ℕ) : ℝ)) / (γ₀ / 2))
  have hp1 := (div_le_iff₀ (by positivity)).mp hp
  let j := p + 8
  have hj : 1 ≤ j := by omega
  refine ⟨4 * (p + 8) + 5, fun {B} hB => ?_⟩
  obtain ⟨W, hW, R, hR, S, hS, hset⟩ := hist_setup p 8 hj hM hB
  let Bm := max B 1
  let Q1 := B + (S + S) + (R + B)
  let Q2 := Bm + Q1 + W
  have hQ10 : 0 ≤ Q1 := by unfold Q1; positivity
  have hW0 : 0 ≤ W := hW.le
  have hBm : 1 ≤ Bm := le_max_right _ _
  have hQ2 : 0 < Q2 := by unfold Q2; positivity
  refine ⟨((2*v+s : ℕ) : ℝ) * Q2 * Bm^v / cg^(s+1), by have : 0 < 2*v+s := by omega
                                                       positivity,
    fun {L β γ X X3} hL hb hb12 hb2 hft hBf hmom hl hl1 hx hg1' hg2' hglo hX hX3 => ?_⟩
  subst hX hX3
  have hp' : P + ((s:ℝ) + 1) + γ * ((10 + 5 * v : ℕ) : ℝ) ≤ γ * p := by
    have h2 : γ * ((10 + 5 * v : ℕ) : ℝ) ≤ 2 * γ₀ * ((10 + 5 * v : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hg2' (Nat.cast_nonneg _)
    have h3 : (p:ℝ) * (γ₀ / 2) ≤ γ * p := by
      rw [mul_comm γ]; exact mul_le_mul_of_nonneg_left hg1' (Nat.cast_nonneg p)
    linarith
  obtain ⟨hv, htail, -, hexc, -⟩ := hset hL hb hb12 hb2 hft hBf hmom hx
  have hg := Auxiliary49.flowG_pos_of_mean_one hb (moment_generator hL hb).2.1
  have hg1 := Auxiliary103.flowG_le_one hL hb hg (moment_generator hL hb).2.1
  let x := flowLambda L β ^ (-γ)
  have hx1 : 1 ≤ x := by change 1 ≤ flowLambda L β ^ (-γ); linarith
  have hB4 : Auxiliary1205.avg L β (fun A => ENNReal.ofReal (Auxiliary1205.Z L β A) ^ 4) ≤
      susceptibility L β * ENNReal.ofReal Bm :=
    (Auxiliary1205.avg_vol hb (hv 4 (by omega))).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  have hBj : Auxiliary1205.avg L β (fun A => ENNReal.ofReal (Auxiliary1205.Z L β A) ^ (4 + j)) ≤
      susceptibility L β * ENNReal.ofReal Bm :=
    (Auxiliary1205.avg_vol hb (hv (4 + j) (by omega))).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  have hthr : x⁻¹ ≤ flowLambda L β ^ γ := by
    show (flowLambda L β ^ (-γ))⁻¹ ≤ _
    rw [Real.rpow_neg hl.le, inv_inv]
  have hx3 : flowLambda L β ^ (-3 * γ) = (flowLambda L β ^ (-γ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]; congr 1; push_cast; ring
  intro graph lam Gχ Z bad event degree odd hbip hdeg
  have hBm0 : 0 < Bm := zero_lt_one.trans_le hBm
  have hdeg1 (i : Fin v) : 1 ≤ degree i := Auxiliary2113.degree_pos hs u w connected i
  have ha4 (i : Fin v) : a i ≤ 4 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hd'
  have he1 (i : Fin v) : (-1 : ℤ) ≤ ((degree i + a i : ℕ) : ℤ) - 2 := by
    have := hdeg1 i; omega
  have he2 (i : Fin v) : ((degree i + a i : ℕ) : ℤ) - 2 ≤ 4 := by
    have := hdeg i; have := ha4 i; omega
  have hmc : 1 ≤ x ^ 5 * Bm := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx1) hBm
  have hcut (i : Fin v) : volumeBiased L β (finLift fun A => ENNReal.ofReal
      (normalizedVolume L β A ^ (((degree i + a i : ℕ) : ℤ) - 2)) *
        (if flowLambda L β ^ γ ≤ normalizedVolume L β A then 1 else 0)) ≤
      ENNReal.ofReal (x ^ 5 * Bm) :=
    Auxiliary2203.ptl_moment_cut hb hx1 hthr (he1 i) (he2 i) hB4
  obtain ⟨hE1, hE2, hE3⟩ := Auxiliary2203.ptl_E p hx1 hg hg1 hBm0.le hQ10 hW0 (le_refl Q2)
  have hEb0 : 0 ≤ x ^ 10 * Q2 / (flowG L β * x ^ p) := by positivity
  let τ := flowG L β ^ (-(s:ℤ)) * (x ^ 10 * Q2 / (flowG L β * x ^ p)) * (x ^ 5 * Bm) ^ v
  have hτ0 : 0 ≤ τ := by positivity
  have hU0 : 0 ≤ exposureUnit L β (graph odd) a := Auxiliary164.exposureUnit_nonneg hb (graph odd) a
  have hterm : ∀ (Mo Pr : ℝ≥0∞) (E : ℝ), E ≤ x ^ 10 * Q2 / (flowG L β * x ^ p) →
      Mo ≤ ENNReal.ofReal E → Pr ≤ ENNReal.ofReal ((x ^ 5 * Bm) ^ v) →
      ENNReal.ofReal (exposureUnit L β (graph odd) a) *
          ENNReal.ofReal (flowG L β ^ (-(s:ℤ))) * Mo * Pr ≤
        ENNReal.ofReal (exposureUnit L β (graph odd) a) * ENNReal.ofReal τ := by
    intro Mo Pr E hE hMo hPr
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_right ?_ _
    calc ENNReal.ofReal (flowG L β ^ (-(s:ℤ))) * (Mo * Pr)
        ≤ ENNReal.ofReal (flowG L β ^ (-(s:ℤ))) *
            (ENNReal.ofReal (x ^ 10 * Q2 / (flowG L β * x ^ p)) *
              ENNReal.ofReal ((x ^ 5 * Bm) ^ v)) :=
          mul_le_mul_right (mul_le_mul' (hMo.trans (ENNReal.ofReal_le_ofReal hE)) hPr) _
      _ = ENNReal.ofReal τ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          simp only [τ, mul_assoc]
  let ES := fun (F : (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞) =>
    exposureSum L β (graph odd) root (Auxiliary164.joLaw (graph odd)) (Auxiliary164.joEta (graph odd)) a
      (fun _ A _ _ => F A)
  let t1 : Fin v → (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun i A =>
    cutoffWeight L β (graph odd) γ A *
      (if flowLambda L β ^ (-γ) < normalizedVolume L β (A i) then 1 else 0)
  let t2 : Fin v → (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun i A =>
    cutoffWeight L β (graph odd) γ A *
      ((if flowLambda L β ^ γ ≤ normalizedVolume L β (A i) then 1 else 0) *
        (if (flowLambda L β ^ (-γ)) ^ 3 <
          max (attachRate L β 1 (A i)) (attachRate L β 2 (A i)) then 1 else 0))
  let t3 : Fin s → (Fin v → Finset (Fin 6 → ℤ)) → ℝ≥0∞ := fun k A =>
    cutoffWeight L β (graph odd) γ A *
      (if ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)) <
        mergeRate L (A (u k)) (A (w k)) then 1 else 0)
  let X := ENNReal.ofReal (exposureUnit L β (graph odd) a) * ENNReal.ofReal τ
  have h1 (i : Fin v) : ES (t1 i) ≤ X := by
    have h := h_path_sum L hL β hb v s u w root loopless connected a γ odd hbip hdeg hleaf i
      (fun B => if flowLambda L β ^ (-γ) < normalizedVolume L β B then 1 else 0)
      (fun z B => by
        simp only [Auxiliary1205.normalized_finset, Finset.card_image_of_injective _ (add_left_injective z)])
    refine le_trans (le_of_eq (Auxiliary2203.ptl_es_law L β (graph odd) root _ a _).symm) (le_trans h ?_)
    exact hterm _ _ _ hE1 (Auxiliary2203.ptl_moment_big hb hx1 j (he1 i) (he2 i) hBj)
      (Auxiliary2203.ptl_prod_le _ _ hmc hcut)
  have h2 (i : Fin v) : ES (t2 i) ≤ X := by
    have h := h_path_sum L hL β hb v s u w root loopless connected a γ odd hbip hdeg hleaf i
      (fun B => (if flowLambda L β ^ γ ≤ normalizedVolume L β B then 1 else 0) *
        (if (flowLambda L β ^ (-γ)) ^ 3 <
          max (attachRate L β 1 B) (attachRate L β 2 B) then 1 else 0))
      (fun z B => by
        simp only [Auxiliary1205.normalized_finset, Finset.card_image_of_injective _ (add_left_injective z),
          Auxiliary1205.attachRate_translate])
    refine le_trans (le_of_eq (Auxiliary2203.ptl_es_law L β (graph odd) root _ a _).symm) (le_trans h ?_)
    exact hterm _ _ _ hE2 (Auxiliary2203.ptl_moment_attach hb hx1 hthr hBm0.le
      (div_nonneg hQ10 hg.le) j (he1 i) (he2 i) hBj hexc) (Auxiliary2203.ptl_prod_le _ _ hmc hcut)
  have h3 (k : Fin s) : ES (t3 k) ≤ X := by
    have h := h_pair_sum L hL β hb v s u w root loopless connected a γ odd hbip hdeg hleaf k
      (fun W => if ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)) < W
        then 1 else 0)
      (fun W₁ W₂ hW => by
        by_cases hW₁ : ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)) < W₁
        · simp [hW₁, hW₁.trans_le hW]
        · simp [hW₁])
    refine le_trans (le_of_eq (Auxiliary2203.ptl_es_law L β (graph odd) root _ a _).symm) (le_trans h ?_)
    exact hterm _ _ _ ((le_of_eq (mul_div_assoc _ _ _).symm).trans hE3)
      (Auxiliary2203.ptl_pair_term hL hb hg hx1 hthr (by positivity) (he1 (u k)) (he2 (u k))
        (he1 (w k)) (he2 (w k)) htail) (Auxiliary2203.ptl_prod_le _ _ hmc hcut)
  have key : exposureSum L β (graph odd) root (Auxiliary164.joLaw (graph odd)) (Auxiliary164.joEta (graph odd)) a
      (event odd) ≤ ENNReal.ofReal (exposureUnit L β (graph odd) a) *
        ENNReal.ofReal (((2 * v + s : ℕ) : ℝ) * τ) := by
    calc exposureSum L β (graph odd) root (Auxiliary164.joLaw (graph odd)) (Auxiliary164.joEta (graph odd)) a
          (event odd)
        ≤ ES (fun A => (∑ i, t1 i A + ∑ i, t2 i A) + ∑ k, t3 k A) :=
          Auxiliary164.exposure_mono L β (graph odd) root _ _ a _ _
            (fun _ A _ _ => Auxiliary2203.ptl_union u w odd γ hx3 A (b := bad A) id)
      _ = ES (fun A => ∑ i, t1 i A + ∑ i, t2 i A) + ES (fun A => ∑ k, t3 k A) :=
          Auxiliary2203.ptl_es_add L β (graph odd) root a (fun A => ∑ i, t1 i A + ∑ i, t2 i A)
            (fun A => ∑ k, t3 k A)
      _ = (ES (fun A => ∑ i, t1 i A) + ES (fun A => ∑ i, t2 i A)) +
            ES (fun A => ∑ k, t3 k A) := by
          rw [show ES (fun A => ∑ i, t1 i A + ∑ i, t2 i A) =
            ES (fun A => ∑ i, t1 i A) + ES (fun A => ∑ i, t2 i A) from
            Auxiliary2203.ptl_es_add L β (graph odd) root a (fun A => ∑ i, t1 i A) (fun A => ∑ i, t2 i A)]
      _ = (∑ i, ES (t1 i) + ∑ i, ES (t2 i)) + ∑ k, ES (t3 k) := by
          rw [show ES (fun A => ∑ i, t1 i A) = ∑ i, ES (t1 i) from
              Auxiliary2203.ptl_es_sum L β (graph odd) root a Finset.univ t1,
            show ES (fun A => ∑ i, t2 i A) = ∑ i, ES (t2 i) from
              Auxiliary2203.ptl_es_sum L β (graph odd) root a Finset.univ t2,
            show ES (fun A => ∑ k, t3 k A) = ∑ k, ES (t3 k) from
              Auxiliary2203.ptl_es_sum L β (graph odd) root a Finset.univ t3]
      _ ≤ (∑ _i : Fin v, X + ∑ _i : Fin v, X) + ∑ _k : Fin s, X :=
          add_le_add (add_le_add (Finset.sum_le_sum fun i _ => h1 i)
            (Finset.sum_le_sum fun i _ => h2 i)) (Finset.sum_le_sum fun k _ => h3 k)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, X]
          push_cast
          ring
  have hτC : ((2 * v + s : ℕ) : ℝ) * τ ≤
      ((2 * v + s : ℕ) : ℝ) * Q2 * Bm ^ v / cg ^ (s + 1) * lam ^ P := by
    have hab := Auxiliary2203.ptl_absorb (q := 10 + 5 * v) (s := s) hl hl1 hcg hglo hp'
    have hτe : τ = Q2 * Bm ^ v * (x ^ (10 + 5 * v) / (x ^ p * flowG L β ^ (s + 1))) := by
      simp only [τ, zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [hτe]
    calc ((2 * v + s : ℕ) : ℝ) * (Q2 * Bm ^ v * (x ^ (10 + 5 * v) / (x ^ p * flowG L β ^ (s + 1))))
        ≤ ((2 * v + s : ℕ) : ℝ) * (Q2 * Bm ^ v * (flowLambda L β ^ P / cg ^ (s + 1))) := by
          gcongr
      _ = _ := by ring
  show (exposureSum L β (graph odd) root (Auxiliary164.joLaw (graph odd)) (Auxiliary164.joEta (graph odd)) a
      (event odd)).toReal / exposureUnit L β (graph odd) a ≤ _
  rcases hU0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; positivity
  · rw [div_le_iff₀ hpos]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (key.trans_eq (ENNReal.ofReal_mul hU0).symm)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    calc _ ≤ _ := h
      _ ≤ exposureUnit L β (graph odd) a *
          (((2 * v + s : ℕ) : ℝ) * Q2 * Bm ^ v / cg ^ (s + 1) * lam ^ P) := by gcongr
      _ = _ := by ring

end Auxiliary2701
end Z6
