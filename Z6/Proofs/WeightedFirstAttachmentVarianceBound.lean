module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Weighted first attachment variance

The stopped volume moment and the row bound give the Hölder estimate under the rooted law. The
integrated variance and the scale lower bound then control its two variable factors.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1572

private theorem centered_bound {L : ℕ} {β : ℝ≥0} (hG : 0 < flowG L β)
    (hG1 : flowG L β ≤ 1)
    (hrow : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L β 1 A ≤ (flowG L β)⁻¹)
    (A : Set (Fin 6 → ℤ)) :
    |finLift (fun B => attachRate L β 1 B - 1) A| ≤ (flowG L β)⁻¹ := by
  have hi := (one_le_inv₀ hG).mpr hG1
  unfold finLift
  split
  · rename_i hA
    have hn : 0 ≤ attachRate L β 1 hA.toFinset := by
      unfold attachRate
      positivity
    have hu : attachRate L β 1 hA.toFinset ≤ (flowG L β)⁻¹ := by
      rcases hA.toFinset.eq_empty_or_nonempty with he | he
      · simp [he, attachRate, hG.le]
      · exact hrow _ he
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_zero]
    exact inv_nonneg.mpr hG.le

private theorem biased_holder {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u e : Set (Fin 6 → ℤ) → ℝ≥0∞) (s : ℝ≥0∞) (he : ∀ A, e A ≤ s)
    {p : ℝ} (hp : 1 ≤ p) :
    volumeBiased L β (fun A => u A * e A ^ 2) ≤
      volumeBiased L β (fun A => u A ^ p) ^ (1 / p) * s ^ (2 / p) *
        volumeBiased L β (fun A => e A ^ 2) ^ (1 - 1 / p) := by
  rw [← Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => u A * e A ^ 2),
    ← Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => u A ^ p),
    ← Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => e A ^ 2)]
  exact Auxiliary257.holder_core (rootedLaw L β) (fun x => u x.1) (fun x => e x.1) s
    (Auxiliary257.aemeasurable_rootedLaw L β _) (Auxiliary257.aemeasurable_rootedLaw L β _)
    (Eventually.of_forall fun x => he x.1) p hp

private theorem eta_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    eta1 L β = volumeBiased L β (fun A =>
      ENNReal.ofReal |finLift (fun B => attachRate L β 1 B - 1) A| ^ 2) := by
  rw [eta1, (attachment_normalization hL hβ).2.2.2.1]
  congr 1
  funext A
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  unfold finLift
  split <;> simp

private theorem holder_estimate {p L : ℕ} (hp : 1 ≤ (p : ℝ)) (hL : 1 ≤ L)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {D : ℝ} (hD : 0 < D)
    (hmom : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (2 * p)) ≤
      ENNReal.ofReal D)
    (hrow : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → attachRate L β 1 A ≤ (flowG L β)⁻¹)
    (heta : eta1 L β ≠ ⊤) :
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2 *
      finLift (fun B => attachRate L β 1 B - 1) A ^ 2)) ≤
      ENNReal.ofReal (D ^ (1 / (p : ℝ)) * flowG L β ^ (-(2 / (p : ℝ))) *
        (eta1 L β).toReal ^ (1 - 1 / (p : ℝ))) := by
  obtain ⟨hG, hG1, -⟩ := flowG_flowV_bounds hL hβ
  let u := fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2
  let n := finLift (fun B => attachRate L β 1 B - 1)
  let e := fun A => ENNReal.ofReal |n A|
  have hZ (A) : 0 ≤ normalizedVolume L β A := by
    unfold normalizedVolume zetaReal chiReal
    positivity
  have hprod : (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2 * n A ^ 2)) =
      fun A => u A * e A ^ 2 := by
    funext A
    dsimp only [u, e]
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (hZ A),
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hu : volumeBiased L β (fun A => u A ^ (p : ℝ)) ≤ ENNReal.ofReal D := by
    simpa only [u, ENNReal.rpow_natCast, pow_mul] using hmom
  have he : ∀ A, e A ≤ ENNReal.ofReal (flowG L β)⁻¹ :=
    fun A => ENNReal.ofReal_le_ofReal (centered_bound hG hG1 hrow A)
  have hq : 0 ≤ 1 - 1 / (p : ℝ) :=
    sub_nonneg.mpr (div_le_self zero_le_one hp)
  have hvar : volumeBiased L β (fun A => e A ^ 2) = eta1 L β := (eta_eq hL hβ).symm
  rw [hprod]
  refine (biased_holder hβ u e _ he hp).trans ?_
  rw [hvar]
  refine (mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow hu (by positivity :
    0 ≤ 1 / (p : ℝ))) le_rfl) le_rfl).trans ?_
  rw [ENNReal.ofReal_rpow_of_pos hD, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hG),
    ← Real.rpow_neg_eq_inv_rpow, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg
      ENNReal.toReal_nonneg hq, ENNReal.ofReal_toReal heta]

private theorem scale_estimate {p a θ c C D G x : ℝ} {η : ℝ≥0∞}
    (hp : 1 ≤ p) (hc : 0 < c) (hC : 0 < C) (hD : 0 < D) (hx : 0 < x)
    (hG : c * x ^ θ ≤ G) (hη : η ≤ ENNReal.ofReal (C * x ^ (1 + a))) :
    D * G ^ (-(2 / p)) * η.toReal ^ (1 - 1 / p) ≤
      (D * c ^ (-(2 / p)) * C ^ (1 - 1 / p)) * x ^ (1 + a - (1 + a + 2 * θ) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hG0 : 0 < c * x ^ θ := by positivity
  have hg := Real.rpow_le_rpow_of_nonpos hG0 hG (show -(2 / p) ≤ 0 by
    exact neg_nonpos.mpr (by positivity))
  have hη' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hη
  rw [ENNReal.toReal_ofReal (by positivity)] at hη'
  have hq : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_self zero_le_one hp)
  have hv := Real.rpow_le_rpow ENNReal.toReal_nonneg hη' hq
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hg hD.le) hv (by positivity)
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hc.le (by positivity), Real.mul_rpow hC.le (by positivity),
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le,
    show 1 + a - (1 + a + 2 * θ) / p = θ * -(2 / p) + (1 + a) * (1 - 1 / p) by ring,
    Real.rpow_add hx]
  ring

private theorem exponent_bound {p a θ : ℝ} (ha : 0 < a) (hθ : 0 ≤ θ)
    (hp : 2 * (1 + a + 2 * θ) / a ≤ p) :
    1 ≤ p ∧ 1 + a / 2 ≤ 1 + a - (1 + a + 2 * θ) / p := by
  have h := (div_le_iff₀ ha).mp hp
  have hp1 : 1 ≤ p := le_trans ((le_div_iff₀ ha).mpr (by linarith)) hp
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hdiv : (1 + a + 2 * θ) / p ≤ a / 2 := (div_le_iff₀ hp0).mpr (by linarith)
  exact ⟨hp1, by linarith⟩

end Auxiliary1572

open Auxiliary1572

/-- The implicit constants in the Hölder and scale bounds may differ.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem weighted_first_attachment_variance_bound_of_inputs
    (h_integrated_active_variance_bound : ∀ (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ)
      (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ K₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          EntryStrictVariance Ce L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let lam := flowLambda L β
            let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
            let a (b : ℝ) :=
              ⨆ θ : UnitAddTorus (Fin 6),
                max ((markVariance L b.toNNReal θ).toReal - K₀ * flowLambda L b ^ 2) 0
            (∀ θ : UnitAddTorus (Fin 6), phi L β θ < lam ^ 2 →
              markVariance L β θ ≤ ENNReal.ofReal ((K₀ / 2) * lam ^ 2)) ∧
            a β ≤ C * lam ^ (1 + ca) ∧
            eta1 L β + (⨆ θ : UnitAddTorus (Fin 6), markVariance L β θ) ≤
              ENNReal.ofReal (C * lam ^ (1 + ca)))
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
    (h_scale_exponent_lower_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
      (_hδ : δ ≤ 1e-8),
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
          c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (p : ℕ) (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
    2 * (1 + ca + 2 * (2 / 7 + 8 * δ)) / ca ≤ (p : ℝ) →
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        EntryStrictVariance Ce L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          let θ : ℝ := (2 / 7 + 8 * δ)
          let n₁ := finLift (fun A => attachRate L β 1 A - 1)
          let moment := volumeBiased L β (fun A =>
            ENNReal.ofReal ((normalizedVolume L β A) ^ 2 * n₁ A ^ 2))
          let holder := C₁ * flowG L β ^ (-(2 / (p : ℝ))) *
            (eta1 L β).toReal ^ (1 - 1 / (p : ℝ))
          let power := C₂ * lam ^ (1 + ca - (1 + ca + 2 * θ) / (p : ℝ))
          moment ≤ ENNReal.ofReal holder ∧ holder ≤ power ∧ power ≤ C₂ * lam ^ (1 + ca / 2) := by
  obtain ⟨τe₀, hτ, hall⟩ :=
    h_integrated_active_variance_bound Cb CopAbs δ M c₀ Ce K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτ, ?_⟩
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst ca hp
  obtain ⟨_, _, C, hC, Nv, hv⟩ := hall τe hτe hτe₀ Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨D, hD, Nm, hm⟩ :=
    h_stopped_normalized_volume_moments (2 * p + 1) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨_, _, hr⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨Nr, hr⟩ := hr δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨c, hc, Ng, hg⟩ := h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨Nj, hj⟩ := Auxiliary269.exists_entryJ_small hc₀ zero_lt_one
  let C₁ := D ^ (1 / (p : ℝ))
  let C₂ := C₁ * c ^ (-(2 / (p : ℝ))) * C ^ (1 - 1 / (p : ℝ))
  have hC₁ : 0 < C₁ := Real.rpow_pos_of_pos hD _
  have hC₂ : 0 < C₂ := by unfold C₂; positivity
  refine ⟨C₁, hC₁, C₂, hC₂, Nv + Nm + Nr + Ng + Nj + 1, ?_⟩
  intro L hL₀ T Hs He β hβ hs ht
  have H := Hs.1
  have hL : 1 ≤ L := by omega
  have hd : 0 < δ := H.1.1
  obtain ⟨hp1, hexp⟩ := exponent_bound (show 0 < ca by unfold ca; norm_num)
    (show 0 ≤ 2 / 7 + 8 * δ by positivity) hp
  obtain ⟨hb, hupper⟩ := Auxiliary269.lambda_le_of_stopped hL H hβ hs ht
  have hx : 0 < flowLambda L β :=
    flowLambda_pos hL (by linarith only [hb]) (by simpa using hβ)
  have hx1 := hupper.trans (hj L (by omega) hL)
  have heta : eta1 L β ≤ ENNReal.ofReal (C * flowLambda L β ^ (1 + ca)) :=
    (le_self_add.trans (hv L (by omega) T Hs He β hβ hs ht).2.2)
  refine ⟨holder_estimate hp1 hL hβ hD ?_ ?_ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top heta),
    scale_estimate hp1 hc hC hC₁ hx (hg L (by omega) T H β hβ hs ht) heta,
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 hexp) hC₂.le⟩
  · obtain ⟨_, hz, heq⟩ := hm L (by omega) T H β hβ hs ht (2 * p + 1) (by omega) le_rfl
    exact heq.le.trans (ENNReal.ofReal_le_ofReal hz)
  · intro A hA
    exact ((hr L (by omega) T H β hβ hs ht).2.2 A ∅ 1 hA (by simp) (Or.inl rfl)).1

end Z6
