module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Combinatorics.PivotalOrder
import Z6.Analysis.Interpolation
import Z6.Proofs.GenuineCycleTopRankProfileCurvature
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.EarlierClusterAttachmentException

/-! # Curvature of the genuine cycle top-rank profile (EntryStanding form) -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2987.GenuineCycleTopRankProfileCurvature

private lemma power_bound {m : ℕ} (hm : 2 ≤ m) {c1 C1 Cm KP lam c : ℝ} (hc1 : 0 < c1)
    (hC1 : 0 ≤ C1) (hCm : 0 ≤ Cm) (hKP : 0 ≤ KP) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hc : c = c1 * (1 - 1 / (m : ℝ)) - 2 / (m : ℝ)) :
    C1 * lam ^ c1 + (C1 * lam ^ c1) ^ (1 - 1 / (m : ℝ)) *
        ((Cm * lam ^ (-2 : ℝ)) + KP) ^ (1 / (m : ℝ)) ≤
      (C1 + C1 ^ (1 - 1 / (m : ℝ)) * (Cm + KP) ^ (1 / (m : ℝ))) * lam ^ c := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ0 : 0 < 1 / (m : ℝ) := by positivity
  have hθ1 : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm0]; exact_mod_cast (by omega : 1 ≤ m)
  have hcle : c ≤ c1 := by
    rw [hc]
    have : 0 ≤ c1 * (1 / (m : ℝ)) := by positivity
    have h2 : 0 ≤ 2 / (m : ℝ) := by positivity
    nlinarith [mul_one_div c1 (m : ℝ)]
  have t1 : C1 * lam ^ c1 ≤ C1 * lam ^ c :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam hlam1 hcle) hC1
  have hl2 : 1 ≤ lam ^ (-2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1 (by norm_num)
  have hl2p : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlam _
  have h3 : (Cm * lam ^ (-2 : ℝ)) + KP ≤ (Cm + KP) * lam ^ (-2 : ℝ) := by nlinarith
  have h4 : ((Cm * lam ^ (-2 : ℝ)) + KP) ^ (1 / (m : ℝ)) ≤
      ((Cm + KP) * lam ^ (-2 : ℝ)) ^ (1 / (m : ℝ)) :=
    Real.rpow_le_rpow (by positivity) h3 hθ0.le
  have h5 : ((Cm + KP) * lam ^ (-2 : ℝ)) ^ (1 / (m : ℝ)) =
      (Cm + KP) ^ (1 / (m : ℝ)) * lam ^ (-2 * (1 / (m : ℝ))) := by
    rw [Real.mul_rpow (by positivity) hl2p.le, ← Real.rpow_mul hlam.le]
  have h6 : (C1 * lam ^ c1) ^ (1 - 1 / (m : ℝ)) =
      C1 ^ (1 - 1 / (m : ℝ)) * lam ^ (c1 * (1 - 1 / (m : ℝ))) := by
    rw [Real.mul_rpow hC1 (by positivity), ← Real.rpow_mul hlam.le]
  have h7 : lam ^ (c1 * (1 - 1 / (m : ℝ))) * lam ^ (-2 * (1 / (m : ℝ))) = lam ^ c := by
    rw [← Real.rpow_add hlam, hc]
    congr 1
    ring
  have hA : 0 ≤ C1 ^ (1 - 1 / (m : ℝ)) := Real.rpow_nonneg hC1 _
  have hB : 0 ≤ lam ^ (c1 * (1 - 1 / (m : ℝ))) := (Real.rpow_pos_of_pos hlam _).le
  calc C1 * lam ^ c1 + (C1 * lam ^ c1) ^ (1 - 1 / (m : ℝ)) *
        ((Cm * lam ^ (-2 : ℝ)) + KP) ^ (1 / (m : ℝ))
      ≤ C1 * lam ^ c + (C1 * lam ^ c1) ^ (1 - 1 / (m : ℝ)) *
          ((Cm + KP) ^ (1 / (m : ℝ)) * lam ^ (-2 * (1 / (m : ℝ)))) := by
        rw [← h5]
        gcongr
    _ = (C1 + C1 ^ (1 - 1 / (m : ℝ)) * (Cm + KP) ^ (1 / (m : ℝ))) * lam ^ c := by
        rw [h6, ← h7]
        ring

private lemma regime_bound {m : ℕ} (hm2 : 2 ≤ m) {c1 C1 Cm C0 KP Cint lam c D : ℝ}
    (Hε : ℝ → Prop) (hc1 : 0 < c1) (hC1 : 0 < C1) (hCm : 0 < Cm) (hC0 : 0 < C0)
    (hKP0 : 0 ≤ KP) (hlam : 0 < lam) (hc : c = c1 * (1 - 1 / (m : ℝ)) - 2 / (m : ℝ))
    (hcpos : 0 < c)
    (key : ∀ ε : ℝ, 0 ≤ ε → Hε ε → |D| ≤ 6 * Cint * (ε + ε ^ (1 - 1 / (m : ℝ)) *
      ((Cm * lam ^ (-2 : ℝ)) + KP) ^ (1 / (m : ℝ))))
    (hA : Hε (C1 * lam ^ c1)) (hB : 1 ≤ lam → Hε (C0 + KP)) :
    |D| ≤ (6 * |Cint| * (C1 + C1 ^ (1 - 1 / (m : ℝ)) * (Cm + KP) ^ (1 / (m : ℝ))) +
      6 * |Cint| * ((C0 + KP) + (C0 + KP) ^ (1 - 1 / (m : ℝ)) * (Cm + KP) ^ (1 / (m : ℝ))) + 1) *
      lam ^ c := by
  set θ : ℝ := 1 / (m : ℝ) with hθ
  have hlc : 0 ≤ lam ^ c := (Real.rpow_pos_of_pos hlam _).le
  have hCA : 0 ≤ 6 * |Cint| * (C1 + C1 ^ (1 - θ) * (Cm + KP) ^ θ) := by positivity
  have hCB : 0 ≤ 6 * |Cint| * ((C0 + KP) + (C0 + KP) ^ (1 - θ) * (Cm + KP) ^ θ) := by positivity
  rcases le_total lam 1 with hl1 | hl1
  · have h1 := key (C1 * lam ^ c1) (by positivity) hA
    have pb := power_bound hm2 hc1 hC1.le hCm.le hKP0 hlam hl1 hc
    have hX : 0 ≤ C1 * lam ^ c1 + (C1 * lam ^ c1) ^ (1 - θ) *
        ((Cm * lam ^ (-2 : ℝ)) + KP) ^ θ := by positivity
    calc |D|
        ≤ 6 * Cint * (C1 * lam ^ c1 + (C1 * lam ^ c1) ^ (1 - θ) *
          ((Cm * lam ^ (-2 : ℝ)) + KP) ^ θ) := h1
      _ ≤ 6 * |Cint| * (C1 * lam ^ c1 + (C1 * lam ^ c1) ^ (1 - θ) *
          ((Cm * lam ^ (-2 : ℝ)) + KP) ^ θ) :=
        mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self Cint]) hX
      _ ≤ 6 * |Cint| * ((C1 + C1 ^ (1 - θ) * (Cm + KP) ^ θ) * lam ^ c) := by
        gcongr
      _ = (6 * |Cint| * (C1 + C1 ^ (1 - θ) * (Cm + KP) ^ θ)) * lam ^ c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlc
  · have hl2 : lam ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl1 (by norm_num)
    have h1 := key (C0 + KP) (by positivity) (hB hl1)
    have hl2p : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlam _
    have hK : ((Cm * lam ^ (-2 : ℝ)) + KP) ^ θ ≤ (Cm + KP) ^ θ := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have : Cm * lam ^ (-2 : ℝ) ≤ Cm := by
        calc Cm * lam ^ (-2 : ℝ) ≤ Cm * 1 := mul_le_mul_of_nonneg_left hl2 hCm.le
          _ = Cm := mul_one _
      linarith
    have hX : 0 ≤ (C0 + KP) + (C0 + KP) ^ (1 - θ) * ((Cm * lam ^ (-2 : ℝ)) + KP) ^ θ := by
      positivity
    have hlc1 : 1 ≤ lam ^ c := Real.one_le_rpow hl1 hcpos.le
    calc |D|
        ≤ 6 * Cint * ((C0 + KP) + (C0 + KP) ^ (1 - θ) * ((Cm * lam ^ (-2 : ℝ)) + KP) ^ θ) := h1
      _ ≤ 6 * |Cint| * ((C0 + KP) + (C0 + KP) ^ (1 - θ) * ((Cm * lam ^ (-2 : ℝ)) + KP) ^ θ) :=
        mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self Cint]) hX
      _ ≤ 6 * |Cint| * ((C0 + KP) + (C0 + KP) ^ (1 - θ) * (Cm + KP) ^ θ) := by gcongr
      _ ≤ (6 * |Cint| * ((C0 + KP) + (C0 + KP) ^ (1 - θ) * (Cm + KP) ^ θ)) * lam ^ c := by
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlc

end Auxiliary2987.GenuineCycleTopRankProfileCurvature

open Auxiliary861 Auxiliary2987.GenuineCycleTopRankProfileCurvature

/-- The real Fréchet derivative norm of ψ equals its Euclidean gradient norm. -/
theorem genuine_cycle_top_rank_profile_curvature_of_inputs
    (h_genuine_cycle_top_rank_fourier_profile : ∀ (R : ℕ) (_ : NeZero R) (_hR : 2700 ≤ R)
      (_hReven : Even R) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
      (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c > (0 : ℝ), ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ),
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
                (profile R i.val w : ℂ)‖ ≤ C * lam ^ c)
    (h_phased_cycle_generator_remainder : ∀ (R : ℕ),
      ∃ c > (0 : ℝ), ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ),
      0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
      ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∀ j : ℕ,
      ∃ C Cj : ℝ, 0 < C ∧ 0 < Cj ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let G := flowG L β
          let χ := chiReal L β
          let ξ := corrLength L β
          let θ := fun r : ℕ =>
            (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
          let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
            normalizedCycleSum L b.toNNReal r (markVector [0, i])
          let s₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
            spatialCycleCoeff L b.toNNReal r i
          let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r)
              (w : EuclideanSpace ℝ (Fin 6)) => phasedCycleSum L b.toNNReal r i w
          let rs := fun (w : EuclideanSpace ℝ (Fin 6)) =>
            markRayleigh L β (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle))
          let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
            (2 * G * χ : ℝ) * rs w * phase β r i w +
              ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
              ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
          let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
            derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
          let spatialErr := fun (r : ℕ) [NeZero r] (i : Fin r) =>
            timeDeriv L (fun b => s₂ b r i) β + ((r : ℝ) + θ r + uRate L β) * s₂ β r i -
              (((i.val : ℝ) + 1) * s₂ β (r + 1) i.succ +
                ((r : ℝ) - i.val + 1) * s₂ β (r + 1) i.castSucc +
                2 * (1 + uRate L β) * c₂ β r i)
          let derivative := fun (g : EuclideanSpace ℝ (Fin 6) → ℂ)
              (e : Fin 6) (w : EuclideanSpace ℝ (Fin 6)) =>
            iteratedDeriv (2 * j) (fun u : ℝ => g (w + u • EuclideanSpace.single e (1 : ℝ))) 0
          ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
          DifferentiableAt ℝ (fun b => s₂ b r i) (β : ℝ) ∧
          |spatialErr r i| ≤ C * lam ^ c ∧
          ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ * ξ ≤ 1 →
            HasDerivWithinAt (fun b : ℝ => phase b r i w)
              (main r i w + err r i w) (Ici 0) (β : ℝ) ∧
            ‖err r i w‖ ≤ C * G * χ * cycleUnitU L β r * lam ^ (2 * c) ∧
            ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (err r i) w ∧
            ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (phase β r i) w ∧
            ∀ e : Fin 6,
              ‖derivative (err r i) e w‖ / (G * χ) + ‖derivative (phase β r i) e w‖ ≤
                Cj * ξ ^ (2 * j) * cycleUnitU L β r * lam ^ (-2 : ℝ))
    (R : ℕ) [NeZero R] (hR : 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ) (δ c₀ : ℝ)
    (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let profile := fun (r : ℕ) (i : ℕ) (w : EuclideanSpace ℝ (Fin 6)) =>
          profilePsi w ^ 2 *
            ∫ p, profilePsi p ^ (r - i + 1) * profilePsi (p + w) ^ (i + 1) ∂omegaMeasure
        (∀ p : EuclideanSpace ℝ (Fin 6),
          ‖fderiv ℝ profilePsi p‖ ^ 2 = profilePsi p ^ 3 * (1 - profilePsi p) / 3) ∧
        Integrable (fun p => profilePsi p ^ R * ‖fderiv ℝ profilePsi p‖ ^ 2) omegaMeasure ∧
        (∫ p, profilePsi p ^ R * ‖fderiv ℝ profilePsi p‖ ^ 2 ∂omegaMeasure) = spatialConst (R + 2) ∧
        ∀ i : Fin R, i ≠ 0 →
          -(Laplacian.laplacian (profile R i.val) 0) =
            2 * cycleConst R + ((i.val : ℝ) + 1) * ((R : ℝ) - i.val + 1) *
              (∫ p, profilePsi p ^ R * ‖fderiv ℝ profilePsi p‖ ^ 2 ∂omegaMeasure) ∧
          -(Laplacian.laplacian (profile R i.val) 0) = spatialCycleConst R i.val ∧
          |spatialCycleCoeff L β R i - spatialCycleConst R i.val| ≤ C * lam ^ c := by
  obtain ⟨c1, hc1, H1⟩ := h_genuine_cycle_top_rank_fourier_profile R inferInstance hR hReven
    Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨c2, hc2, H2⟩ := h_phased_cycle_generator_remainder R
  have hR2 : 2 ≤ R := by omega
  obtain ⟨m, hm2, hm⟩ : ∃ m : ℕ, 2 ≤ m ∧ 1 + 2 / c1 < (m : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 + 2 / c1)
    refine ⟨max m 2, le_max_right _ _, lt_of_lt_of_le hm ?_⟩
    exact_mod_cast le_max_left _ _
  obtain ⟨Cint, hCore⟩ := core_curvature hm2
  have hKex : ∀ i : Fin R, ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1,
      |profilePsi w ^ 2 * ∫ p, profilePsi p ^ (R - i.val + 1) * profilePsi (p + w) ^ (i.val + 1)
        ∂omegaMeasure| ≤ K ∧
      ∀ e : Fin 6, |iteratedDeriv (2 * m) (fun u : ℝ => (fun w : EuclideanSpace ℝ (Fin 6) =>
        profilePsi w ^ 2 * ∫ p, profilePsi p ^ (R - i.val + 1) * profilePsi (p + w) ^ (i.val + 1)
          ∂omegaMeasure) (w + u • EuclideanSpace.single e (1 : ℝ))) 0| ≤ K :=
    fun i => (Auxiliary861.profile_data (R - i.val + 1) (i.val + 1) (by have := i.isLt; omega) (2 * m)).2
  choose Kf hKf0 hKf using hKex
  have hsm : ∀ i : Fin R, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1,
      ContDiffAt ℝ ((2 * m : ℕ) : WithTop ℕ∞) (fun w : EuclideanSpace ℝ (Fin 6) =>
        profilePsi w ^ 2 * ∫ p, profilePsi p ^ (R - i.val + 1) * profilePsi (p + w) ^ (i.val + 1)
          ∂omegaMeasure) w :=
    fun i => (Auxiliary861.profile_data (R - i.val + 1) (i.val + 1) (by have := i.isLt; omega) (2 * m)).1
  set KP : ℝ := ∑ i, Kf i with hKP
  have hKP0 : 0 ≤ KP := Finset.sum_nonneg fun i _ => hKf0 i
  have hKPi : ∀ i, Kf i ≤ KP := fun i =>
    Finset.single_le_sum (fun j _ => hKf0 j) (Finset.mem_univ i)
  set c : ℝ := c1 * (1 - 1 / (m : ℝ)) - 2 / (m : ℝ) with hcdef
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hcpos : 0 < c := by
    have h2 : 2 / c1 < (m : ℝ) - 1 := by linarith
    rw [div_lt_iff₀ hc1] at h2
    have : c = (c1 * ((m : ℝ) - 1) - 2) / (m : ℝ) := by
      rw [hcdef]; field_simp
    rw [this]
    exact div_pos (by linarith) hm0
  set θ : ℝ := 1 / (m : ℝ) with hθ
  refine ⟨c, hcpos, fun M => ?_⟩
  obtain ⟨τ1, hτ1, H1'⟩ := H1 M
  obtain ⟨τ2, hτ2, H2'⟩ := H2 δ M c₀ K K' hc₀ hc₀1 hδ Cb CopAbs rowLoss rowDecay rowWindow
    rowPower rowWidth
  refine ⟨min τ1 τ2, lt_min hτ1 hτ2, fun τe hτe hτle Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo => ?_⟩
  obtain ⟨C1, hC1, L1, H1''⟩ := H1' τe hτe (hτle.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst hpo
  have H2'' := H2' τe hτe (hτle.trans (min_le_right _ _)) Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨_, Cm, _, hCm, Lm, Hm⟩ := H2'' m
  obtain ⟨_, C0, _, hC0, L0, H0⟩ := H2'' 0
  set εB : ℝ := C0 + KP with hεB
  have hεB0 : 0 ≤ εB := by positivity
  have hCA : 0 ≤ 6 * |Cint| * (C1 + C1 ^ (1 - θ) * (Cm + KP) ^ θ) := by positivity
  have hCB : 0 ≤ 6 * |Cint| * (εB + εB ^ (1 - θ) * (Cm + KP) ^ θ) := by positivity
  refine ⟨6 * |Cint| * (C1 + C1 ^ (1 - θ) * (Cm + KP) ^ θ) +
    6 * |Cint| * (εB + εB ^ (1 - θ) * (Cm + KP) ^ θ) + 1, by positivity,
    max (max L1 Lm) (max L0 1), ?_⟩
  intro L hL T hist β hβ hs0 hT
  obtain ⟨⟨hL1, hLm⟩, hL0, hLone⟩ : (L1 ≤ L ∧ Lm ≤ L) ∧ L0 ≤ L ∧ 1 ≤ L := by
    simp only [max_le_iff] at hL
    exact ⟨hL.1, hL.2⟩
  intro lam profile
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hβ₀ : 0 < (β : ℝ) := by
    by_contra! h
    have hb : β = 0 := le_antisymm (NNReal.coe_le_coe.mp h) bot_le
    rw [hb, NNReal.coe_zero, flowTime, Auxiliary297.chiReal_zero, Real.log_one] at hs0
    have hr := one_le_entryR hLone
    have hs : 0 < entryR L ^ 2 := by positivity
    exact hs.not_ge hs0
  have hχ := chiReal_pos hβ'
  have hG := Auxiliary243.flowG_pos hLone hβ
  have hlam : 0 < flowLambda L β := flowLambda_pos hLone hβ₀ hβ'
  have hS := flowS_pos hLone hβ₀ hβ'
  have hxi : 0 < xiSqReal L β := by
    have : xiSqReal L β = flowS L β * chiReal L β := by
      unfold flowS; field_simp
    rw [this]; positivity
  have hξ : 0 < corrLength L β := Real.sqrt_pos.2 hxi
  have hξsq : corrLength L β ^ 2 = xiSqReal L β := Real.sq_sqrt hxi.le
  have hU : 0 < cycleUnitU L β R := by unfold cycleUnitU; positivity
  have hintval : (∫ p, profilePsi p ^ R * ‖fderiv ℝ profilePsi p‖ ^ 2 ∂omegaMeasure) =
      spatialConst (R + 2) := by
    rw [(grad_integral (by omega)).2]
    unfold spatialConst
    push_cast
    congr 1
    ring
  refine ⟨fun p => norm_fderiv_psi_sq p, (grad_integral (by omega)).1, hintval, ?_⟩
  intro i hi0
  have hiR : (i : ℕ) < R := i.isLt
  have hneg := neg_laplacian_profile R i hR2 hiR
  refine ⟨?_, hneg, ?_⟩
  · rw [hintval]; exact hneg
  have hH1 := H1'' L hL1 T hist β hβ hs0 hT i hi0
  have hHm := Hm L hLm T hist β hβ hs0 hT R hR2 le_rfl i hi0
  have hH0 := H0 L hL0 T hist β hβ hs0 hT R hR2 le_rfl i hi0
  have hFP : ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
      ‖phasedCycleSum L β R i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β R : ℂ) -
        ((fun w : EuclideanSpace ℝ (Fin 6) => profilePsi w ^ 2 *
          ∫ p, profilePsi p ^ (R - i.val + 1) * profilePsi (p + w) ^ (i.val + 1) ∂omegaMeasure) w : ℂ)‖
        ≤ C1 * flowLambda L β ^ c1 := fun w hw => (hH1 w hw).2
  obtain ⟨_, _, hHm'⟩ := hHm
  have hmain : ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ * corrLength L β ≤ 1 →
      ContDiffAt ℝ ((2 * m : ℕ) : WithTop ℕ∞) (phasedCycleSum L β R i) w ∧
      ∀ e : Fin 6, ‖iteratedDeriv (2 * m) (fun u : ℝ => phasedCycleSum L β R i
        (w + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤
          Cm * corrLength L β ^ (2 * m) * cycleUnitU L β R * flowLambda L β ^ (-2 : ℝ) := by
    intro w hw
    obtain ⟨_, _, _, hc, hd⟩ := hHm' w hw
    refine ⟨by simpa using hc, fun e => ?_⟩
    have h1 := hd e
    simp only [Real.toNNReal_coe] at h1
    have key : ∀ a b X : ℝ, 0 ≤ a → a + b ≤ X → b ≤ X := fun a b X ha h => by linarith
    exact key _ _ _ (div_nonneg (norm_nonneg _) (mul_pos hG hχ).le) h1
  obtain ⟨_, _, hH0'⟩ := hH0
  have hmain0 : ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ * corrLength L β ≤ 1 →
      ‖phasedCycleSum L β R i w‖ ≤ C0 * cycleUnitU L β R * flowLambda L β ^ (-2 : ℝ) := by
    intro w hw
    obtain ⟨_, _, _, _, hd⟩ := hH0' w hw
    have h1 := hd 0
    simp only [Real.toNNReal_coe, mul_zero, pow_zero, mul_one, iteratedDeriv_zero, zero_smul,
      add_zero] at h1
    have key : ∀ a b X : ℝ, 0 ≤ a → a + b ≤ X → b ≤ X := fun a b X ha h => by linarith
    exact key _ _ _ (div_nonneg (norm_nonneg _) (mul_pos hG hχ).le) h1
  set P : EuclideanSpace ℝ (Fin 6) → ℝ := fun w => profilePsi w ^ 2 *
    ∫ p, profilePsi p ^ (R - i.val + 1) * profilePsi (p + w) ^ (i.val + 1) ∂omegaMeasure with hPdef
  have hw' : ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
      ‖(corrLength L β)⁻¹ • w‖ * corrLength L β ≤ 1 := by
    intro w hw
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hξ]
    calc (corrLength L β)⁻¹ * ‖w‖ * corrLength L β = ‖w‖ := by field_simp
      _ ≤ 1 := hw
  have hlam2 : 0 < flowLambda L β ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlam _
  have key : ∀ ε : ℝ, 0 ≤ ε → (∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
      ‖phasedCycleSum L β R i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β R : ℂ) - (P w : ℂ)‖ ≤ ε) →
      |spatialCycleCoeff L β R i - spatialCycleConst R i.val| ≤
        6 * Cint * (ε + ε ^ (1 - θ) * ((Cm * flowLambda L β ^ (-2 : ℝ)) + KP) ^ θ) := by
    intro ε hε hεw
    have hcore := hCore (phasedCycleSum L β R i) P (corrLength L β) (cycleUnitU L β R) ε
      (Cm * flowLambda L β ^ (-2 : ℝ)) KP hξ hU hε (by positivity) hKP0
      (fun w hw => (hmain _ (hw' w hw)).1)
      (fun w hw => hsm i w (mem_closedBall_zero_iff.2 hw))
      hεw
      (fun w hw e => by
        have h := (hmain _ (hw' w hw)).2 e
        exact h.trans (le_of_eq (by ring)))
      (fun w hw e => ((hKf i w (mem_closedBall_zero_iff.2 hw)).2 e).trans (hKPi i))
    have e1 : spatialCycleCoeff L β R i - spatialCycleConst R i.val =
        -((Laplacian.laplacian (phasedCycleSum L β R i) 0).re /
          (cycleUnitU L β R * corrLength L β ^ 2) - Laplacian.laplacian P 0) := by
      rw [← hneg]
      unfold spatialCycleCoeff
      rw [hξsq]
      ring
    rw [e1, abs_neg]
    exact hcore
  have hB : 1 ≤ flowLambda L β → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
      ‖phasedCycleSum L β R i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β R : ℂ) - (P w : ℂ)‖ ≤
        C0 + KP := by
    intro hl1 w hw
    have hl2 : flowLambda L β ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hl1 (by norm_num)
    have h1 := hmain0 _ (hw' w hw)
    have h2 : ‖phasedCycleSum L β R i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β R : ℂ)‖ ≤ C0 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hU, div_le_iff₀ hU]
      calc ‖phasedCycleSum L β R i ((corrLength L β)⁻¹ • w)‖ ≤
          C0 * cycleUnitU L β R * flowLambda L β ^ (-2 : ℝ) := h1
        _ ≤ C0 * cycleUnitU L β R * 1 := by gcongr
        _ = C0 * cycleUnitU L β R := mul_one _
    have h3 : ‖(P w : ℂ)‖ ≤ KP := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact ((hKf i w (mem_closedBall_zero_iff.2 hw)).1).trans (hKPi i)
    exact (norm_sub_le _ _).trans (add_le_add h2 h3)
  exact regime_bound hm2 (Hε := fun ε => ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
    ‖phasedCycleSum L β R i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β R : ℂ) - (P w : ℂ)‖ ≤ ε)
    hc1 hC1 hCm hC0 hKP0 hlam hcdef hcpos key (fun w hw => hFP w hw) hB

end Z6

end
