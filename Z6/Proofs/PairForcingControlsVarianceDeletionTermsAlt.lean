module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.TruncatePairContactLossVolumeMarks

/-! # Pair-forcing estimates for the variance deletion terms -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2977.PairForcingControlsVarianceDeletionTerms

private abbrev Site := Fin 6 → ℤ

private theorem attachRate_translate (L : ℕ) (β : ℝ≥0) (m : ℕ) (A : Finset Site) (z : Site) :
    attachRate L β m (A.image (· + z)) = attachRate L β m A := by
  have hm (x : Site) : x + z ∈ A.image (· + z) ↔ x ∈ A := by simp
  let e := (Equiv.addRight z).subtypeEquiv (p := fun x => x ∉ A)
    (q := fun x => x ∉ A.image (· + z)) (fun x => (not_congr (hm x)).symm)
  have h : attachMoment L β (A.image (· + z)) m = attachMoment L β A m := by
    unfold attachMoment
    rw [← e.tsum_eq]
    refine tsum_congr fun x => ?_
    change ENNReal.ofReal (attachWeight L (A.image (· + z)) ((x : Site) + z)) *
      offMoment L β (A.image (· + z)) m ((x : Site) + z) = _
    rw [Auxiliary227.attachWeight_image, Auxiliary227.offMoment_image]
  simp only [attachRate, h, Finset.card_image_of_injective _ (add_left_injective z)]

private theorem mean_mem_Icc {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {d : ℝ}
    (f : Set Site → ℝ) (hf : ∀ A, f A ∈ Set.Icc 0 d) :
    volumeBiasedReal L β f ∈ Set.Icc 0 d := by
  have hχ : 0 < chiReal L β := Auxiliary214.chiReal_pos' hβ
  have hmass : (∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal ∂percolationMeasure L β) =
      chiReal L β := by
    rw [integral_toReal measurable_encard_cluster.aemeasurable
      ((ae_encard_cluster_ne_top hβ).mono fun _ h => h.lt_top), chiReal_coe]
    rfl
  constructor
  · exact div_nonneg (integral_nonneg fun ω => mul_nonneg ENNReal.toReal_nonneg
      (hf (cluster ω 0)).1) hχ.le
  · unfold volumeBiasedReal
    apply (div_le_iff₀ hχ).2
    calc
      _ ≤ ∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal * d ∂percolationMeasure L β :=
        integral_mono_of_nonneg
          (ae_of_all _ fun ω => mul_nonneg ENNReal.toReal_nonneg (hf (cluster ω 0)).1)
          ((Auxiliary49.integrable_root_card hβ).mul_const d)
          (ae_of_all _ fun ω => mul_le_mul_of_nonneg_left (hf (cluster ω 0)).2
            ENNReal.toReal_nonneg)
      _ = _ := by rw [integral_mul_const, hmass, mul_comm]

private theorem volume_mark_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Set Site) :
    ENNReal.ofReal (normalizedVolume L β A) ≤ (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) := by
  by_cases hA : (A.encard : ℝ≥0∞) = ⊤
  · simp [normalizedVolume, hA]
  · rw [normalizedVolume, ENNReal.ofReal_div_of_pos (Auxiliary214.zetaReal_pos' hβ), ENNReal.ofReal_toReal hA]

private theorem finLift_residual_norm {L : ℕ} {β : ℝ≥0}
    (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    finLift (fun F => ‖markResidual L β θ (F : Set Site)‖ₑ) A = ‖markResidual L β θ A‖ₑ := by
  by_cases hA : A.Finite
  · obtain ⟨F, rfl⟩ := hA.exists_finset_coe
    exact finLift_coe _ F
  · simp [finLift, hA, markResidual, contactOperator, fourierMark, Set.Infinite.encard_eq hA]

open scoped Pointwise in
private theorem residual_norm_translate {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (A : Finset Site) (z : Site) :
    ‖markResidual L β θ (A.image (· + z) : Set Site)‖ₑ = ‖markResidual L β θ A‖ₑ := by
  have hshift : z +ᵥ (A : Set Site) = (· + z) '' (A : Set Site) := by
    change ((fun a : Site => z + a) '' (A : Set Site)) = _
    simp only [add_comm z]
  have hX := Auxiliary265.isCovariant_fourierMark θ A A.finite_toSet z
  rw [hshift] at hX
  simp only [Finset.coe_image, markResidual, Auxiliary417.contactOperator_fourierMark_cov hL hβ, hX]
  have hfactor (a r b u : ℂ) : u * a - r * (u * b) = u * (a - r * b) := by ring
  rw [hfactor, ← ofReal_norm, norm_mul, Auxiliary257.norm_mFourier_eq_one, one_mul, ofReal_norm]

private theorem same_end_le (z y f loss : ℝ≥0∞) : z * f * y ≤ z * y * (f + loss) := by
  calc
    z * f * y = z * y * f := by rw [mul_right_comm]
    _ ≤ _ := mul_le_mul_right (show f ≤ f + loss from le_self_add) (z * y)

end Auxiliary2977.PairForcingControlsVarianceDeletionTerms

open Auxiliary2977.PairForcingControlsVarianceDeletionTerms in
theorem pair_forcing_controls_variance_deletion_terms_of_inputs
    (h_positive_pair_forcing_bounds : ∀ (C_f : ℝ) (_hC_f : 0 ≤ C_f) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀)
    (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),

    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let ca := κ / 4
          (∀ f : Finset Site → ℝ≥0∞,
            (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
            (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
            volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal lam →
            ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
              (E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca))) ∧
              (E (fun A C => mark i j A C * finLift f C * loss m A C) ≤
                ENNReal.ofReal (C * lam ^ (1 + (1 / 200 : ℝ)))) ∧
              (E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca))) ∧
              (E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca))) ∧
              (E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca)))) ∧
          (∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) →
            E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤
              ENNReal.ofReal (C * lam ^ (1 + ca)) ∧
            E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤
              ENNReal.ofReal (C * lam ^ (1 + ca))))
    (h_final_fourier_envelopes_and_contraction : ∀ (ς R : ℝ) (_hς : 0 < ς) (_hR : 0 < R) (τ C₀ : ℝ) (_hτ : 0 < τ) (_hC₀ : 0 < C₀) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),

    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        ∀ θ : UnitAddTorus (Fin 6),
        let w := torusFreqNorm θ * corrLength L β
        let q := (markedKernelHat L β θ).re
        let φ := phi L β θ
        (q ≤ C * ((1 + w) ^ (-4 + ς) + d ^ (1 - ς))) ∧
        (φ ≤ C * ((1 + min w (d ^ (-(1/4) : ℝ))) ^ (-2 + ς) + d ^ 2)) ∧
        (w ≤ R * d ^ (-(9/40) : ℝ) →
          q ≤ C * (1 + w) ^ (-4 + ς) ∧ φ ≤ C * (1 + w) ^ (-2 + ς)) ∧
        (d ^ 2 ≤ phi L β θ → ‖markRayleigh L β θ‖ ≤ 1 + δ) ∧
        (phi L β θ < d ^ 2 → markVariance L β θ ≤ ENNReal.ofReal (C * d ^ 2)) ∧
        ∀ N : Set (Fin 6 → ℤ) → ℂ,
          IsCovariant θ N →
          eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => N p.1) ⊤
            (rootedLaw L β) ≤ ENNReal.ofReal (C₀ / flowG L β) →
          clusterInner L β (fourierMark θ) N = 0 →
          let A := volumeBiased L β (fun B => (‖N B‖₊ : ℝ≥0∞) ^ 2)
          A ≤ ENNReal.ofReal d →
          volumeBiased L β (fun B => (‖contactOperator L β N B‖₊ : ℝ≥0∞) ^ 2) ≤
            ENNReal.ofReal τ * A + ENNReal.ofReal (C * d ^ (1 + 1/40 : ℝ)))
    (h_attachment_row_marginal_and_loss_bounds : 

    ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
        (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
          volumeBiased L β (attachmentRow L β f) = pair f) ∧
        ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
          attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (_h_fourier_mark_variance_deletion_inequality : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8),

    ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          ∀ θ : UnitAddTorus (Fin 6),
            let N := markResidual L β θ
            let far := E (fun A C => ‖N C‖ₑ * loss 1 A C)
            let near := E (fun A C => ‖N A‖ₑ * Y A C)
            let sq := E (fun A C => ratio A C * loss 1 A C ^ 2)
            let remK := 4 * far + 2 * near + 2 * sq
            let prodK := fun A => conj (N A) * contactOperator L β N A
            let Q := volumeBiasedComplex L β (fun _ A => prodK A)
            let Avar := fun b : ℝ => (markVariance L b.toNNReal θ).toReal
            let damping := 3 + 2 * gRate L β - 2 * (markRayleigh L β θ).re
            ContDiffOn ℝ 1 Avar {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} ∧
            markVariance L β θ < ⊤ ∧ remK < ⊤ ∧
            Integrable (fun ω =>
              let A := cluster ω 0
              (((A.encard : ℝ≥0∞).toReal : ℂ) * prodK A)) (percolationMeasure L β) ∧
            timeDeriv L Avar β + damping * Avar β ≤ 3 * Q.re + remK.toReal)
    (_h_second_attachment_variance_deletion_inequality : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8),

    ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let n₂ := finLift (centredD2 L β)
          let Z := normalizedVolume L β
          let near₂ := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) * Y A C)
          let far₂ := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
          let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
          let sq₂ := E (fun A C => ratio A C * loss 2 A C ^ 2)
          let rem₂ := 2 * near₂ + 4 * far₂ + 4 * far₁ + 2 * sq₂
          let n₁ := finLift (fun A => attachRate L β 1 A - 1)
          let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
          let cross₁ := fun A => n₂ A * n₁ A
          let quad := fun A => n₂ A * Tn₂ A
          let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
          let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
          ContDiffOn ℝ 1 eta {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} ∧
          eta2 L β < ⊤ ∧ rem₂ < ⊤ ∧
          (∀ f ∈ ({cross₁, quad, cross₂} : Set (Set Site → ℝ)),
            Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal * f (cluster ω 0))
              (percolationMeasure L β)) ∧
          timeDeriv L eta β + (3 + 2 * gRate L β + 2 * vRate L β) * eta β ≤
            2 * (1 + vRate L β / 3) * volumeBiasedReal L β cross₁ +
              3 * volumeBiasedReal L β quad + 4 * volumeBiasedReal L β cross₂ + rem₂.toReal)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :

    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let n₂ := finLift (centredD2 L β)
          let Z := normalizedVolume L β
          let near₂ := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) * Y A C)
          let far₂ := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
          let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
          let sq₂ := E (fun A C => ratio A C * loss 2 A C ^ 2)
          let rem₂ := 2 * near₂ + 4 * far₂ + 4 * far₁ + 2 * sq₂
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          rem₂ ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) ∧
          ∀ θ : UnitAddTorus (Fin 6), lam ^ 2 ≤ phi L β θ →
            let N := markResidual L β θ
            let far := E (fun A C => ‖N C‖ₑ * loss 1 A C)
            let near := E (fun A C => ‖N A‖ₑ * Y A C)
            let sq := E (fun A C => ratio A C * loss 1 A C ^ 2)
            let remK := 4 * far + 2 * near + 2 * sq
            remK ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) := by
  classical
  obtain ⟨τp, hτp, hp0⟩ :=
    h_positive_pair_forcing_bounds 3 (by norm_num) Cb CopAbs δ M c₀ K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τf, hτf, hf0⟩ :=
    h_final_fourier_envelopes_and_contraction 1 1 (by norm_num) (by norm_num) 1 1
      (by norm_num) (by norm_num) Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨_, _, hrow⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨Lr, hr⟩ := hrow δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨min τp τf, lt_min hτp hτf, ?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae
    rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cp, hCp, Lp, hp⟩ := hp0 τe hτe (hτe'.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
    Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨_, _, Lf, hf⟩ := hf0 τe hτe (hτe'.trans (min_le_right _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
    Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨12 * Cp, by positivity, max (max Lp Lf) (max Lr (max 1 ⌈c₀⁻¹⌉₊)), ?_⟩
  intro L hlarge T Hs β hβ hs hT
  have H := Hs.1
  have hL : 1 ≤ L := by omega
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := by omega
  have hLp : Lp ≤ L := by omega
  have hLf : Lf ≤ L := by omega
  have hLr : Lr ≤ L := by omega
  have ⟨hlam, hlam₁⟩ := Auxiliary242.lambda_le_one hL hLc H hβ hs hT
  have hG := Auxiliary282.flowG_pos_stopped hL H hβ hs hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hs' : entryS0 L / 2 ≤ flowTime L β := by linarith [Auxiliary269.one_le_entryS0 hL]
  have hvar := (H.1.2.2.2 β β.coe_nonneg hβ' hs' hT).2.2.2.1
  rw [Real.toNNReal_coe] at hvar
  have hη : eta2 L β ≤ ENNReal.ofReal (flowLambda L β) :=
    calc
      _ ≤ eta1 L β + eta2 L β := le_add_self
      _ ≤ eta1 L β + eta2 L β + ⨆ θ, markVariance L β θ := le_self_add
      _ ≤ _ := hvar
  have hAvar (θ : UnitAddTorus (Fin 6)) : markVariance L β θ ≤
      ENNReal.ofReal (flowLambda L β) :=
    calc
      _ ≤ ⨆ ξ, markVariance L β ξ := le_iSup (markVariance L β) θ
      _ ≤ eta1 L β + eta2 L β + ⨆ ξ, markVariance L β ξ := le_add_self
      _ ≤ _ := hvar
  have hrate (m : ℕ) (hm : m = 1 ∨ m = 2) (A : Finset Site) :
      attachRate L β m A ∈ Set.Icc 0 (flowG L β)⁻¹ := by
    refine ⟨div_nonneg ENNReal.toReal_nonneg (by positivity), ?_⟩
    by_cases hA : A.Nonempty
    · exact ((hr L hLr T H β hβ hs hT).2.2 A ∅ m hA (by simp) hm).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      simpa [attachRate] using inv_nonneg.mpr hG.le
  have hlift_rate (m : ℕ) (hm : m = 1 ∨ m = 2) (A : Set Site) :
      finLift (attachRate L β m) A ∈ Set.Icc 0 (flowG L β)⁻¹ := by
    by_cases hA : A.Finite
    · obtain ⟨F, rfl⟩ := hA.exists_finset_coe
      simpa only [finLift_coe] using hrate m hm F
    · simp [finLift, hA, inv_nonneg.mpr hG.le]
  have hG₁ : flowG L β ≤ 1 := by
    have h := (mean_mem_Icc hβ _
      (hlift_rate 1 (Or.inl rfl))).2
    rw [Auxiliary154.attach_mean hL hβ, ← one_div] at h
    simpa using (le_div_iff₀ hG).mp h
  have hmean₂ := mean_mem_Icc hβ _ (hlift_rate 2 (Or.inr rfl))
  have hcentred (A : Finset Site) : |centredD2 L β A| ≤ 3 / flowG L β := by
    rw [centredD2, abs_le]
    have ⟨ha, ha'⟩ := hrate 2 (Or.inr rfl) A
    have ⟨hm, hm'⟩ := hmean₂
    rw [div_eq_mul_inv]
    constructor <;> linarith [inv_nonneg.mpr hG.le]
  have hbound (θ : UnitAddTorus (Fin 6)) (hθ : flowLambda L β ^ 2 ≤ phi L β θ)
      (A : Set Site) : ‖markResidual L β θ A‖ ≤ 3 / flowG L β := by
    have hray := (hf L hLf T Hs β hβ hs hT θ).2.2.2.1 hθ
    have hmul : ‖markRayleigh L β θ‖ * ‖fourierMark θ A‖ ≤ 2 := calc
      _ ≤ ‖markRayleigh L β θ‖ * 1 :=
        mul_le_mul_of_nonneg_left (Auxiliary265.norm_fourierMark_le θ A) (norm_nonneg _)
      _ ≤ 2 := by rw [mul_one]; linarith
    have hinv : 1 ≤ (flowG L β)⁻¹ := by
      rw [← one_div, le_div_iff₀ hG, one_mul]
      exact hG₁
    calc
      _ ≤ ‖contactOperator L β (fourierMark θ) A‖ + ‖markRayleigh L β θ * fourierMark θ A‖ :=
        norm_sub_le _ _
      _ ≤ (flowG L β)⁻¹ + 2 := by
        rw [norm_mul]
        exact add_le_add (Auxiliary214.norm_contactOperator_fourierMark_le hL hβ θ A) hmul
      _ ≤ _ := by rw [div_eq_mul_inv]; linarith
  have hp := (hp L hLp T Hs β hβ hs hT).1
  intro S G χ lam E Y ratio ell loss n₂ Z near₂ far₂ far₁ sq₂ rem₂ ca
  let b := ENNReal.ofReal (Cp * lam ^ (1 + ca))
  let V (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
  have hmixed : ENNReal.ofReal (Cp * lam ^ (1 + (1 / 200 : ℝ))) ≤ b := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hCp.le
    exact Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (by dsimp [ca]; norm_num)
  have hbudget : (12 : ℝ≥0∞) * b = ENNReal.ofReal (12 * Cp * lam ^ (1 + ca)) := by
    dsimp only [b]
    rw [show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12), mul_assoc]
  have hmono {f g : Set S → Set S → ℝ≥0∞} (h : ∀ A C, f A C ≤ g A C) :
      E f ≤ E g := by
    dsimp only [E, rootBracket]
    refine ENNReal.div_le_div_right (lintegral_mono fun ω =>
      ENNReal.div_le_div_right (tsum_le_tsum fun C => ?_) _) _
    exact mul_le_mul_right (h (cluster ω 0) C.1) _
  let f₂ : Finset Site → ℝ≥0∞ := fun A => ENNReal.ofReal |centredD2 L β A|
  have hf₂ (A : Set Site) : finLift f₂ A = ENNReal.ofReal |n₂ A| := by
    by_cases hA : A.Finite
    · obtain ⟨F, rfl⟩ := hA.exists_finset_coe
      simp only [finLift_coe, n₂, f₂]
    · simp [finLift, hA, n₂]
  have hf₂pow (A : Set Site) :
      finLift f₂ A ^ 2 = finLift (fun F => ENNReal.ofReal (centredD2 L β F ^ 2)) A := by
    by_cases hA : A.Finite
    · obtain ⟨F, rfl⟩ := hA.exists_finset_coe
      simp only [finLift_coe, f₂, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    · simp [finLift, hA]
  have hf₂var : volumeBiased L β (fun A => finLift f₂ A ^ 2) ≤ ENNReal.ofReal lam := by
    simp only [hf₂pow]
    exact hη
  have hpair₂ := hp f₂
    (fun A x => by
      simpa only [add_comm x] using
        (Auxiliary227.finLift_image f₂ (fun F z => by
          simp only [f₂, centredD2, attachRate_translate]) A x))
    (fun A _ => ENNReal.ofReal_le_ofReal (hcentred A)) hf₂var
  have hnear₂ : near₂ ≤ b := by
    have hpnear : E (fun A C => V C * Y A C * (finLift f₂ A + loss 2 A C)) ≤ b := by
      simpa only [pow_zero, pow_one, one_mul] using
        (hpair₂ 0 1 (by norm_num) 2 (Or.inr rfl) 2 (Or.inr rfl)).1
    refine (hmono
      (f := fun A C => ENNReal.ofReal (normalizedVolume L β C * |n₂ A|) * Y A C)
      (g := fun A C => V C * Y A C * (finLift f₂ A + loss 2 A C)) ?_).trans hpnear
    intro A C
    rw [ENNReal.ofReal_mul (Auxiliary214.normalizedVolume_nonneg hβ C), ← hf₂ A]
    exact (mul_le_mul_left (mul_le_mul_left (volume_mark_le hβ C) _) _).trans
      (same_end_le _ _ _ _)
  have hfar₂ : far₂ ≤ b := by
    apply le_trans _ hmixed
    simpa only [pow_zero, one_mul, hf₂] using
      (hpair₂ 0 0 (by norm_num) 2 (Or.inr rfl) 2 (Or.inr rfl)).2.1
  have hfar₁ : far₁ ≤ b := by
    have hpfar : E (fun A C => V A * finLift f₂ C * loss 1 A C) ≤
        ENNReal.ofReal (Cp * lam ^ (1 + (1 / 200 : ℝ))) := by
      simpa only [pow_zero, pow_one, mul_one] using
        (hpair₂ 1 0 (by norm_num) 1 (Or.inl rfl) 1 (Or.inl rfl)).2.1
    refine (hmono
      (f := fun A C => ENNReal.ofReal (normalizedVolume L β A * |n₂ C|) * loss 1 A C)
      (g := fun A C => V A * finLift f₂ C * loss 1 A C) ?_).trans (hpfar.trans hmixed)
    intro A C
    rw [ENNReal.ofReal_mul (Auxiliary214.normalizedVolume_nonneg hβ A), ← hf₂ C]
    exact mul_le_mul_left (mul_le_mul_left (volume_mark_le hβ A) _) _
  have hsq₂ : sq₂ ≤ b := by
    simpa only [pow_zero, one_mul] using
      (hpair₂ 0 0 (by norm_num) 2 (Or.inr rfl) 2 (Or.inr rfl)).2.2.1
  refine ⟨?_, ?_⟩
  · calc
      rem₂ ≤ 2 * b + 4 * b + 4 * b + 2 * b := by
        dsimp only [rem₂]
        gcongr
      _ = 12 * b := by ring
      _ = _ := hbudget
  intro θ hθ N far near sq remK
  let fK : Finset Site → ℝ≥0∞ := fun A => ‖N (A : Set Site)‖ₑ
  have hfK (A : Set Site) : finLift fK A = ‖N A‖ₑ := finLift_residual_norm θ A
  have hfKvar : volumeBiased L β (fun A => finLift fK A ^ 2) ≤ ENNReal.ofReal lam := by
    simp only [hfK]
    exact hAvar θ
  have hpairK := hp fK
    (fun A x => by
      simpa only [add_comm x] using
        (Auxiliary227.finLift_image fK (residual_norm_translate hL hβ θ) A x))
    (fun A _ => by
      change ‖N (A : Set Site)‖ₑ ≤ _
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hbound θ hθ A))
    hfKvar 0 0 (by norm_num) 1 (Or.inl rfl) 1 (Or.inl rfl)
  have hfar : far ≤ b := by
    apply le_trans _ hmixed
    simpa only [pow_zero, one_mul, hfK] using hpairK.2.1
  have hnear : near ≤ b := by
    refine (hmono (f := fun A C => ‖N A‖ₑ * Y A C)
      (g := fun A C => Y A C * (finLift fK A + loss 1 A C)) ?_).trans ?_
    · intro A C
      rw [← hfK A, mul_comm (finLift fK A)]
      exact mul_le_mul_right (show finLift fK A ≤ finLift fK A + loss 1 A C from le_self_add) _
    · simpa only [pow_zero, one_mul] using hpairK.1
  have hsq : sq ≤ b := by
    simpa only [pow_zero, one_mul] using hpairK.2.2.1
  calc
    remK ≤ 4 * b + 2 * b + 2 * b := by
      dsimp only [remK]
      gcongr
    _ = 8 * b := by ring
    _ ≤ 12 * b := mul_le_mul_left (by norm_num : (8 : ℝ≥0∞) ≤ 12) b
    _ = _ := hbudget

end Z6

end
