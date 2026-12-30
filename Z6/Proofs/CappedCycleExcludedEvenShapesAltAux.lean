module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.AlternatingVolumeBlockHilbertSchmidt
public import Z6.Proofs.CappedCycleExcludedEvenShapesAux
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ExplorationScore
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Assembly.FutureVolumeExteriorFormula
import Z6.Assembly.FutureVolumeSemigroupMean
import Z6.Assembly.FutureVolumeSprinkling
import Z6.Assembly.FutureWiredSeedTupleDomination
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Assembly.MomentGenerator
import Z6.Assembly.NormalizedVolumeMomentEvolution
import Z6.Assembly.PhiBounds
import Z6.Assembly.PhiTimeDerivativeRayleigh
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.FutureFourierMarkTransport
import Z6.Evolution.FutureSeedMomentRemainderPairs
import Z6.Evolution.FutureSeedPairMassError
import Z6.Evolution.FutureSeedVolumeMomentBound
import Z6.Evolution.FutureVolumeErrorNorms
import Z6.Evolution.FutureVolumePairMomentUpper
import Z6.Evolution.FutureVolumeTransport
import Z6.Evolution.FutureWiredSeedPairComparison
import Z6.Evolution.Generator
import Z6.Evolution.StoppedCrudeVolumeMomentInduction
import Z6.Evolution.StoppedFutureVolumeMarks
import Z6.Evolution.StoppedLowNormalizedVolumeMoments
import Z6.Evolution.StoppedNormalizedVolumeMoments
import Z6.Evolution.StoppedPairVolumeMomentBounds
import Z6.Evolution.StoppedRefinedPairVolumeMomentBound
import Z6.Evolution.StoppedTreeNormalizedVolumeBound
import Z6.Evolution.StoppedVolumeMomentFinalInduction
import Z6.Foundations.UniformIntegrability
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import Z6.Proofs.FutureVolumeTerminalDerivative
import Z6.Proofs.StoppedSingleFutureVolumeMarkEvolution

/-! Use the sharp kernel bound at the opposite endpoint and the second moment of its attachment rate.
This lets us integrate the retained operator power on the whole torus. -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary1449

section Volume
open Auxiliary1207 Auxiliary1283

theorem volume_hs
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
    (a b c : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let G := flowG L β
        let χ := chiReal L β
        let f := fun A : Finset (Fin 6 → ℤ) => (Z A : ℂ) ^ b
        let vb := volumeBiased L β
        let z := fun A => normalizedVolume L β A
        let R := fun A : Sh => attachmentRow L β (fun _ C => ENNReal.ofReal (z C ^ b)) A.val
        let pair := rootBracket L β (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C *
              ENNReal.ofReal (z A ^ (2 * a) * z C ^ (2 * b))) / ENNReal.ofReal (G * χ ^ 2)
        let first := ENNReal.ofReal (G ^ (-(2 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * c))) *
          ∑' A, prob A * ENNReal.ofReal (Z A ^ (2 * a)) * R A ^ 2
        let second := ENNReal.ofReal (G ^ (-(3 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * c))) * pair
        (∀ A C, ‖block 0 f (fun _ => 1) A C‖ₑ ≤ ENNReal.ofReal G⁻¹ * R A) ∧
        ∀ (θ : UnitAddTorus (Fin 6)) (test : ℕ → ℝ≥0), (∀ n, test n ≤ 1) →
          (∀ A C, Summable (term θ f test A C) ∧
            ‖block θ f test A C‖ ≤ ‖block 0 f (fun _ => 1) A C‖) ∧
          (∑' (A : Sh) (C : Sh), prob A * prob C *
            ‖(Z A : ℂ) ^ a * block θ f test A C * (Z C : ℂ) ^ c‖ₑ ^ 2) ≤ first ∧
          first ≤ second ∧ second ≤ ENNReal.ofReal (C₀ * G ^ (-(3 : ℤ))) := by
  let N := 8*a + 8*b + 2*c + 1
  obtain ⟨C, hc, L₁, h₁⟩ := h_stopped_normalized_volume_moments N δ M c₀ K K' hc₀ hc₁
  refine ⟨C * (4 + 2*C), by positivity, max (max L₁ ⌈c₀⁻¹⌉₊) 1, ?_⟩
  intro L hL T H β hb hs ht Sh prob Z term block G χ f vb z R pair first second
  obtain ⟨hL', hL1⟩ := max_le_iff.mp hL
  obtain ⟨hL₁, hLc⟩ := max_le_iff.mp hL'
  have hvol (k : ℕ) (hk : k+1 ≤ N) : volumeBiased L β (V L β k) ≤ ENNReal.ofReal C := by
    obtain ⟨-, h, e⟩ := h₁ L hL₁ T H β hb hs ht (k+1) (by omega) hk
    simp only [Nat.add_sub_cancel] at e h
    unfold V
    simp only [ENNReal.ofReal_pow (vol_nn ..)]
    rw [e]
    exact ENNReal.ofReal_le_ofReal h
  have heta : eta1 L β ≤ 1 := by
    have hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
    have hs₀ := Auxiliary269.one_le_entryS0 hL1
    have h := (H.1.2.2.2 β β.coe_nonneg hβ (by linarith) ht).2.2.2.1
    rw [Real.toNNReal_coe] at h
    exact (le_trans (le_add_right (le_add_right le_rfl)) h).trans
      (ENNReal.ofReal_le_one.mpr (Auxiliary242.lambda_le_one hL1 hLc H hb hs ht).2)
  have hp := pair_bound hL1 hb heta a b hc (hvol _ (by unfold N; omega)) (hvol _ (by unfold N; omega))
  have hsc := scale (Auxiliary243.flowG_pos hL1 hb) hc (hvol (2*c) (by unfold N; omega))
    (row_average hL1 hb a b) hp
  refine ⟨fun A D => (block_bound hL1 hb 0 b (fun _ => 1) (fun _ => le_rfl) A D).2.2, ?_⟩
  intro θ t htest
  have h := block_bound hL1 hb θ b t htest
  refine ⟨fun A D => ⟨(h A D).1, (h A D).2.1⟩, hilbert hL1 hb a b c (block θ f t) ?_, hsc⟩
  intro A D
  exact le_trans (by rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h A D).2.1)
    (h A D).2.2

end Volume

section Exclusion
open Auxiliary1283
open Auxiliary170 (Site Shape)

theorem counted {m : ℕ} (hm : 704 ≤ m) (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0)
    (J : Finset (Fin m)) (hJ : J.card ≤ 3) (hn : (∑ j, (a j + b j)) ≤ 4)
    (ht : ∀ j ∉ J, ∀ k, t j k = 1) :
    (Finset.univ.filter (fun j => 0 < a j)).card +
      (Finset.univ.filter (fun j => 0 < b j)).card ≤ 4 ∧
    2 ≤ (Finset.univ.filter fun j => a j = 0 ∧ b j = 0 ∧ ∀ k, t j k = 1).card := by
  have hc (d : Fin m → ℕ) : (Finset.univ.filter fun j => 0 < d j).card ≤ ∑ j, d j := by
    rw [Finset.card_filter]
    exact Finset.sum_le_sum fun j _ => by split_ifs <;> omega
  constructor
  · rw [Finset.sum_add_distrib] at hn
    exact (Nat.add_le_add (hc a) (hc b)).trans hn
  let P := fun j => a j = 0 ∧ b j = 0 ∧ ∀ k, t j k = 1
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hu : (Finset.univ.filter fun j => ¬P j).card ≤ (∑ j, (a j + b j)) + J.card := by
    rw [show J.card = (Finset.univ.filter fun j => j ∈ J).card by simp,
      Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have aux : j ∉ J → ¬P j → a j ≠ 0 ∨ b j ≠ 0 := by
      intro hj he
      by_contra! e
      exact he ⟨e.1, e.2, ht j hj⟩
    split_ifs <;> first | omega | (have := aux (by assumption) (by assumption); omega)
  change 2 ≤ (Finset.univ.filter P).card
  omega

theorem cut_le {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z) (k : ℕ) :
    ENNReal.ofReal (if k = 0 ∨ z ≤ x then (z : ℂ)^k else 0).re ≤ ENNReal.ofReal x ^ k := by
  split_ifs with h
  · rw [← Complex.ofReal_pow, Complex.ofReal_re, ← ENNReal.ofReal_pow hx.le]
    rcases h with h|h
    · simp [h]
    · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hz h k)
  · simp

theorem op_finite {L : ℕ} {β : ℝ≥0} (θ : UnitAddTorus (Fin 6))
    (h : (⨆ v : clusterHilbert L β θ,
      ⨆ (_ : (volumeBiased L β (fun A => ‖v.val A‖ₑ ^ 2)) ^ (1/2 : ℝ) ≤ 1),
        (volumeBiased L β (fun A => ‖markedBlock L β (fun _ _ _ _ => 1) v.val A‖ₑ ^ 2))
          ^ (1/2 : ℝ)) ≤ 33/32) :
    op L β θ ≠ ⊤ := by
  refine ne_top_of_le_ne_top (show (33/32 : ℝ≥0∞) ≠ ⊤ by finiteness) (le_trans ?_ h)
  refine iSup_le fun v => iSup_le fun hv => le_iSup_of_le v ?_
  exact le_iSup_of_le (ENNReal.rpow_le_one hv (by norm_num)) le_rfl

theorem global_exclusion {m : ℕ} [NeZero m] {L : ℕ} {β : ℝ≥0}
    (hx : 0 < flowLambda L β) {C C' : ℝ} (hC' : m * C ≤ C')
    (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j k, t j k ≤ 1)
    (hs : ∀ p : Fin m, ENNReal.ofReal (flowLambda L β ^ (-1/28800 : ℝ)) ^ (∑ j, (a j + b j)) *
      singleMass L β (goodShape L β) p ≤ ENNReal.ofReal (C * flowLambda L β ^ (1/100 : ℝ))) :
    let cap := flowLambda L β ^ (-1/28800 : ℝ)
    let Z := fun A : Finset Site => normalizedVolume L β A
    let cut := fun (k : Fin m → ℕ) j (A : Finset Site) =>
      ENNReal.ofReal (if k j = 0 ∨ Z A ≤ cap then (Z A : ℂ)^k j else 0).re
    pairMass L β (cut a) (cut b) t -
      pairMass L β (fun j A => if goodShape L β A then cut a j A else 0) (cut b) t ≤
      ENNReal.ofReal (C' * flowLambda L β ^ (1/100 : ℝ)) := by
  intro cap Z cut
  have hb (k : Fin m → ℕ) (j) (A) : cut k j A ≤ ENNReal.ofReal cap ^ k j :=
    cut_le (Real.rpow_pos_of_pos hx _)
      (div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) _
  refine (exclude_all L β t ht _ _ a b _ (hb a) (hb b) _).trans
    ((Finset.sum_le_sum (fun p _ => hs p)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hx.le _))

end Exclusion

section Trace
open Auxiliary170

/-- The trace is the absolutely summable cyclic kernel product and the cutoff discards the upper tails
of marked shapes. -/
theorem aux23_trace_of_inputs
    (h_alternating_volume_block_hilbert_schmidt : ∀ (a b c : ℕ) (r : ℕ) (hr : 18 ≤ r) (he : Even r)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let G := flowG L β
        let χ := chiReal L β
        let f := fun A : Finset (Fin 6 → ℤ) => (Z A : ℂ) ^ b
        let vb := volumeBiased L β
        let z := fun A => normalizedVolume L β A
        let R := fun A : Sh => attachmentRow L β (fun _ C => ENNReal.ofReal (z C ^ b)) A.val
        let pair := rootBracket L β (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C *
              ENNReal.ofReal (z A ^ (2 * a) * z C ^ (2 * b))) / ENNReal.ofReal (G * χ ^ 2)
        let first := ENNReal.ofReal (G ^ (-(2 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * c))) *
          ∑' A, prob A * ENNReal.ofReal (Z A ^ (2 * a)) * R A ^ 2
        let second := ENNReal.ofReal (G ^ (-(3 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * c))) * pair
        (∀ A C, ‖block 0 f (fun _ => 1) A C‖ₑ ≤ ENNReal.ofReal G⁻¹ * R A) ∧
        ∀ (θ : UnitAddTorus (Fin 6)) (test : ℕ → ℝ≥0), (∀ n, test n ≤ 1) →
          (∀ A C, Summable (term θ f test A C) ∧
            ‖block θ f test A C‖ ≤ ‖block 0 f (fun _ => 1) A C‖) ∧
          (∑' (A : Sh) (C : Sh), prob A * prob C *
            ‖(Z A : ℂ) ^ a * block θ f test A C * (Z C : ℂ) ^ c‖ₑ ^ 2) ≤ first ∧
          first ≤ second ∧ second ≤ ENNReal.ofReal (C₀ * G ^ (-(3 : ℤ))))
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (m : ℕ) [NeZero m]
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (Qs : ℕ → ℝ → Prop) (hQs : ∀ L T, Qs L T → EntryHistory L δ M c₀ K K' T)
    (h_global : ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    Qs L T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let hsB (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := volumeBiased L b (finLift fun A =>
      volumeBiased L b (finLift fun C =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A (C.image (· + z))) /
          ((flowG L b ^ 2 * chiReal L b * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
    (∀ k, op β k (B β) ≤ 33 / 32) ∧
    (∫⁻ k, hsB β k ∂nuMeasure L β) ≤ ENNReal.ofReal (C / flowG L β ^ 4))
    :
    ∃ D > (0 : ℝ), ∀ (a b : Fin m → ℕ) (ν P : ℝ), 0 < ν → 0 < P →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, Qs L T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let graph := ContactGraph.cycle m
        let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let half := fun i : Fin (2 * m) => (⟨i.val / 2, by omega⟩ : Fin m)
        let degrees := fun (a b : Fin m → ℕ) (i : Fin (2 * m)) =>
          if graph.odd i then b (half i) else a (half i)
        let ordinaryMass := fun a b (test : Fin m → ℕ → ℝ≥0) =>
          alternatingCycleMeasure L β m (degrees a b) (fun i n => test (half i) n)
        let mass := fun (fe fo : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) =>
          exposureSum L β graph root
            (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
              clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
              else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
            (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) (fun _ => 0)
            (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
              (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
              else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        ∀ test : Fin m → ℕ → ℝ≥0, (∀ j n, test j n ≤ 1) →
          let fe := fun j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ a j)
          let fo := fun j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ b j)
          let H := fun θ j (A C : Sh) => ((Z A : ℂ) ^ a j) *
            block θ (fun E => (Z E : ℂ) ^ b j) (test j) A C
          let cap := flowLambda L β ^ (-ν)
          let cut := fun (k : Fin m → ℕ) j (A : Finset (Fin 6 → ℤ)) => if k j = 0 ∨ Z A ≤ cap
            then ENNReal.ofReal (Z A ^ k j) else 0
          let ordinary := Finset.univ.filter fun j => a j = 0 ∧ b j = 0 ∧ ∀ n, test j n = 1
          (∀ θ j A C, Summable (term θ (fun E => (Z E : ℂ) ^ b j) (test j) A C)) ∧
          (∀ θ, Summable (wordTerm (H θ))) ∧ Integrable (fun θ => tr (H θ)) (nuMeasure L β) ∧
          mass fe fo test < ⊤ ∧
          (ordinaryMass a b test : ℂ) = (∫ θ, tr (H θ) ∂nuMeasure L β) / (continuumC4 : ℂ) ∧
          ((Finset.univ.filter (fun j => 0 < a j)).card +
              (Finset.univ.filter (fun j => 0 < b j)).card ≤ 4 →
            2 ≤ ordinary.card →
            mass fe fo test ≤ ENNReal.ofReal (C * flowLambda L β ^ (-D)) ∧
            mass fe fo test - mass (cut a) (cut b) test ≤ ENNReal.ofReal (C * flowLambda L β ^ P)) := by
  classical
  obtain ⟨_,_,Nm,hmom⟩ := h_stopped_normalized_volume_moments 1 δ M c₀ K K' hc₀ hc₁
  obtain ⟨V,hV,No,ho⟩ := h_global
  obtain ⟨c,hc,_,_,_,_,_,_,Nw,hw⟩ := h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₁
  have hdata : ∀ a b : Fin m → ℕ, ∃ C > (0:ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T,
        Qs L T → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ t : Fin m → ℕ → ℝ≥0,
        (∀ j n, t j n ≤ 1) → Estimates L β a b t C := by
    intro a b
    choose C hC N hN using fun j => h_alternating_volume_block_hilbert_schmidt
      (a j) (b j) 0 18 le_rfl (by decide) δ M c₀ K K' hc₀ hc₁
    let U := ∑ k, C k
    have hU j : C j ≤ U := Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_univ j)
    have hU' := (hC 0).trans_le (hU 0)
    have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
    refine ⟨(U ^ (1/2 : ℝ)) ^ (m-2) * V / continuumC4 * c ^ (-rankExponent m), by positivity,
      max (max Nm (max 1 No)) (max Nw (Finset.univ.sup N)), ?_⟩
    intro L hL T hq β hb ht ht' test htest
    have hT := hQs L T hq
    have hmN : Nm ≤ L := (le_max_left ..).trans ((le_max_left ..).trans hL)
    have haux : max 1 No ≤ L := (le_max_right ..).trans ((le_max_left ..).trans hL)
    have hL1 : 1 ≤ L := (le_max_left ..).trans haux
    have hh j := hN j L ((Finset.le_sup (f := N) (Finset.mem_univ j)).trans ((le_max_right ..).trans
      ((le_max_right ..).trans hL))) T hT β hb ht ht'
    have hglob := (ho L ((le_max_right ..).trans haux) T hq β hb ht ht').2
    have hwin := (hw L ((le_max_left ..).trans ((le_max_right ..).trans hL)) T hT).2.2 β hb
      (show entryS0 L / 2 ≤ flowTime L β by linarith [Auxiliary269.one_le_entryS0 hL1]) ht'
    have hunit : volumeBiased L β (fun _ => 1) = 1 := by
      have e := (hmom L hmN T hT β hb ht ht' 1 le_rfl le_rfl).2.2
      simpa only [Nat.sub_self, pow_zero, volumeMoment_one, ← chiReal_coe, mul_one,
        div_self (chiReal_pos (L := L) (β := (β:ℝ)) (by simpa using hb)).ne', ENNReal.ofReal_one] using e
    let p := prob L β
    let Z := fun A : Finset Site => normalizedVolume L β A
    let H := fun θ j => kernel L β (a j) (b j) (test j) θ
    let R := fun j (A : Shape) => attachmentRow L β
      (fun _ E => ENNReal.ofReal (normalizedVolume L β E ^ b j)) A.val
    let r := fun j (A : Shape) => ENNReal.ofReal (Z A ^ a j) * ENNReal.ofReal (flowG L β)⁻¹ * R j A
    have hZ (A : Shape) : 0 ≤ Z A :=
      div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hr (j : Fin m) : (∑' A, p A * (r j A)^2) < ⊤ := by
      have hbnd := ((hh j).2 0 (test j) (htest j)).2.2
      have h := hbnd.1.trans_lt (hbnd.2.trans_lt ENNReal.ofReal_lt_top)
      have hg := (Auxiliary243.flowG_pos hL1 hb).le
      have heq (A : Shape) : p A * (r j A)^2 =
          ENNReal.ofReal (flowG L β ^ (-(2 : ℤ))) *
            (p A * ENNReal.ofReal (Z A ^ (2 * a j)) * R j A ^ 2) := by
        simp only [r, mul_pow, zpow_neg]
        change _ = ENNReal.ofReal ((flowG L β ^ (2 : ℕ))⁻¹) * _
        rw [← inv_pow]
        rw [mul_comm 2 (a j), pow_mul, ENNReal.ofReal_pow (pow_nonneg (hZ A) _),
          ENNReal.ofReal_pow (inv_nonneg.mpr hg)]
        ring
      simp_rw [heq, ENNReal.tsum_mul_left]
      simpa only [Nat.mul_zero, pow_zero, ENNReal.ofReal_one, hunit, mul_one] using h
    have hbound θ j (A B : Shape) : ‖H θ j A B‖ₑ ≤ r j A := by
      rw [show H θ j A B = _ from rfl, eNorm_mul, norm_volume]
      dsimp only [r]
      rw [mul_assoc]
      refine mul_le_mul_right (le_trans ?_ ((hh j).1 A B)) _
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (((hh j).2 θ (test j) (htest j)).1 A B).2
    have hs θ j (A B : Shape) := (((hh j).2 θ (test j) (htest j)).1 A B).1
    have hcont j (A B : Shape) : Continuous fun θ => H θ j A B := by
      apply continuous_const.mul
      simp only [term, mul_div_assoc]
      apply continuous_block (fun z => markedContactKernel L β
        (fun η E x y => finLift (fun E => (Z E : ℂ) ^ b j) E * (test j (pivotalDist η x y) : ℂ))
        A.val (z +ᵥ B.val) / ((flowG L β ^ 2 * chiReal L β * A.val.card * B.val.card : ℝ) : ℂ))
      simpa only [mul_div_assoc] using hs 0 j A B
    have hprob : ∑' A, p A = 1 := by simpa only [prob_eval hb, mul_one] using hunit
    have hword := continuous_cycle_word hprob hcont r hr hbound
    obtain ⟨hfin,hord,hid⟩ := fixed_trace hL1 hb hwin.1 a b test htest (hs 0) (hword.1 0)
    refine ⟨hs, hword.1, hword.2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      hfin, (congrArg Complex.ofReal hord).trans hid, ?_⟩
    intro i j hij hi hj
    apply mass_power hb a b test i j hij hi hj hU' hV hc (Auxiliary269.stopped_facts hL1 hb hwin.1).2.1
      hwin.2.2.2.1 hglob _ hfin hid
    intro θ k
    obtain ⟨h₁,h₂,h₃⟩ := ((hh k).2 θ (test k) (htest k)).2
    have he := h₁.trans (h₂.trans h₃)
    simp only [pow_zero, mul_one] at he
    exact he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hU k) (zpow_nonneg (Auxiliary243.flowG_pos hL1 hb).le _)))
  let D := 0.287 * rankExponent m
  have hD : 0 < D := by dsimp [D, rankExponent]; positivity
  refine ⟨D, hD, ?_⟩
  intro a b ν P hν hP
  obtain ⟨Q,hQ⟩ := exists_nat_ge ((P+D)/ν)
  let d := degrees a b
  let A := fun i => bump d Q i ∘ even
  let B := fun i => bump d Q i ∘ odd
  obtain ⟨C,hC,N,hN⟩ := hdata a b
  choose V hV N' hN' using fun i => hdata (A i) (B i)
  obtain ⟨Ne,he⟩ := Auxiliary269.exists_entryJ_small hc₀ zero_lt_one
  let U := C + ∑ i, V i
  have hVU : (∑ i, V i) ≤ U := le_add_of_nonneg_left hC.le
  have hCU : C ≤ U := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hV i).le)
  refine ⟨U, hC.trans_le hCU, max (max 1 Ne) (max N (Finset.univ.sup N')), ?_⟩
  intro L hL T hq β hb hs heT Sh pr Z tm bl graph root half' deg ord mass wt tr t ht fe fo H cap cut ords
  have hT := hQs L T hq
  have hL1 : 1 ≤ L := (le_max_left ..).trans ((le_max_left ..).trans hL)
  have hE := hN L ((le_max_left ..).trans ((le_max_right ..).trans hL)) T hq β hb hs heT t ht
  have hE' i := hN' i L ((Finset.le_sup (f := N') (Finset.mem_univ i)).trans
    ((le_max_right ..).trans ((le_max_right ..).trans hL))) T hq β hb hs heT t ht
  have hm (F : ℕ → Finset Site → ℝ≥0∞) :
      mass (fun j => F (a j)) (fun j => F (b j)) t = massOf L β (fun i => F (d i)) t := by
    dsimp only [mass, massOf, raw]
    congr 2
    funext η A ℓ v
    apply Finset.prod_congr rfl
    intro i _
    cases e : (ContactGraph.cycle m).odd i <;> simp [rowTest, d, degrees, half, half', e]
  have hmass : mass fe fo t = volumeMass L β a b t := hm (volumeMark L β)
  have hcut : mass (cut a) (cut b) t = massOf L β (cutMark L β ν d) t :=
    hm (fun n A => if n = 0 ∨ Z A ≤ cap then volumeMark L β n A else 0)
  refine ⟨hE.series, hE.words, hE.integrable, hmass ▸ hE.finite, hE.trace, ?_⟩
  intro _ ho
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp ho
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  rw [hmass, hcut]
  refine ⟨(hE.bound i j hij hi' hj').trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hCU (Real.rpow_nonneg (le_of_lt ?_) _))), ?_⟩
  · exact (Auxiliary269.stopped_facts hL1 hb (Auxiliary269.lambda_le_of_stopped hL1 hT hb hs heT).1).2.1
  let x := flowLambda L β
  have hent := Auxiliary269.lambda_le_of_stopped hL1 hT hb hs heT
  have hx : 0 < x := (Auxiliary269.stopped_facts hL1 hb hent.1).2.1
  have hx1 : x ≤ 1 := hent.2.trans (he L ((le_max_right ..).trans ((le_max_left ..).trans hL)) hL1)
  have hboost p : massOf L β (fun k => volumeMark L β (bump d Q p k)) t ≤ ENNReal.ofReal (V p * x ^ (-D)) := by
    have hg k (hk : a k = 0 ∧ b k = 0 ∧ ∀ n, t k n = 1) :
        A p k = 0 ∧ B p k = 0 ∧ ∀ n, t k n = 1 := by
      simp [A, B, bump, d, degrees_even, degrees_odd, hk]
    have h := (hE' p).bound i j hij (hg _ hi') (hg _ hj')
    simpa only [volumeMass, massOf, A, B, reconstruct, x, D] using h
  apply (mass_tail L β hx d ν Q t).trans
  apply (mul_le_mul_right (Finset.sum_le_sum (fun p _ => hboost p)) _).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (hV p).le (Real.rpow_nonneg hx.le _)),
    ← Finset.sum_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm, ← Real.rpow_add hx]
  refine mul_le_mul hVU (Real.rpow_le_rpow_of_exponent_ge hx hx1 ?_) (Real.rpow_nonneg hx.le _) (hC.trans_le hCU).le
  have := (div_le_iff₀ hν).mp hQ
  linarith [mul_comm ν (Q:ℝ)]

end Trace

end Auxiliary1449

end Z6
