module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Large attachment-row events

Conditional assembly: Chebyshev for the mean and variance of the attachment rate sum under the
volume-biased law, then the row identity and Cauchy-Schwarz for the pair law. The volume-biased
expectation is rewritten as an integral against a density measure so that Markov and Holder
inequalities apply.
-/

public section

open Classical
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1015

/-- The volume-biased law as a measure on configurations. -/
private noncomputable def muHat (L : ℕ) (β : ℝ≥0) : Measure (Bond → Bool) :=
  (percolationMeasure L β).withDensity fun ω =>
    ((cluster ω 0).encard : ℝ≥0∞) / susceptibility L β

private theorem lintegral_muHat {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ ω, F (cluster ω 0) ∂muHat L β = volumeBiased L β F := by
  have hd : AEMeasurable
      (fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) / susceptibility L β)
      (percolationMeasure L β) :=
    measurable_encard_cluster.aemeasurable.div_const _
  rw [muHat, lintegral_withDensity_eq_lintegral_mul₀ hd (aemeasurable_comp_cluster' hβ F)]
  have hχ : (susceptibility L β)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have h : (fun ω : Bond → Bool => (((cluster ω 0).encard : ℝ≥0∞) / susceptibility L β) *
      F (cluster ω 0)) =
      fun ω => (susceptibility L β)⁻¹ * (((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0)) := by
    funext ω
    rw [ENNReal.div_eq_inv_mul]
    ring
  simp only [Pi.mul_apply]
  rw [h, lintegral_const_mul' _ _ hχ, volumeBiased, ENNReal.div_eq_inv_mul]

private theorem aem_muHat {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    AEMeasurable (fun ω => G (cluster ω 0)) (muHat L β) :=
  (aemeasurable_comp_cluster' hβ G).mono_ac (withDensity_absolutelyContinuous _ _)

private theorem volumeBiased_one' {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L β (fun _ => 1) = 1 := by
  unfold volumeBiased
  simp only [mul_one]
  exact ENNReal.div_self (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    (susceptibility_lt_top hβ).ne

private theorem volumeBiased_lin {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (a b : ℝ≥0∞) (F G : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun K => a * F K + b * G K) =
      a * volumeBiased L β F + b * volumeBiased L β G := by
  rw [← lintegral_muHat hβ F, ← lintegral_muHat hβ G, ← lintegral_muHat hβ]
  rw [lintegral_add_left' (aem_muHat hβ (fun K => a * F K)),
    lintegral_const_mul'' _ (aem_muHat hβ F), lintegral_const_mul'' _ (aem_muHat hβ G)]

private theorem volumeBiased_mono' {L : ℕ} {β : ℝ≥0} {F G : Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ K, F K ≤ G K) : volumeBiased L β F ≤ volumeBiased L β G := by
  unfold volumeBiased
  exact ENNReal.div_le_div_right (lintegral_mono fun ω => mul_le_mul' le_rfl (h _)) _

private theorem volumeBiased_congr {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F F' : Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → F (A : Set (Fin 6 → ℤ)) = F' A) :
    volumeBiased L β F = volumeBiased L β F' := by
  unfold volumeBiased
  congr 1
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
  have hfin : (cluster ω 0).Finite := by
    by_contra hinf
    exact hω (by rw [Set.Infinite.encard_eq hinf]; rfl)
  have := h hfin.toFinset ⟨0, by simpa using mem_cluster_self ω 0⟩
  rw [Set.Finite.coe_toFinset] at this
  simp only [this]

private theorem D_nonneg {L : ℕ} {β : ℝ≥0} (hG : 0 ≤ flowG L β) (m : ℕ)
    (K : Set (Fin 6 → ℤ)) : 0 ≤ finLift (attachRate L β m) K := by
  unfold finLift
  split_ifs
  · exact div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg hG (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
  · exact le_rfl

private theorem vb_ofReal_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F : Set (Fin 6 → ℤ) → ℝ} (hF : ∀ K, 0 ≤ F K) {r : ℝ} (hr : 0 < r)
    (h : volumeBiasedReal L β F = r) :
    volumeBiased L β (fun K => ENNReal.ofReal (F K)) = ENNReal.ofReal r := by
  have h1 := Auxiliary49.volumeBiasedReal_eq_toReal hβ F hF
  rw [h] at h1
  have hne : volumeBiased L β (fun K => ENNReal.ofReal (F K)) ≠ ⊤ := fun ht => by
    rw [ht] at h1
    simp only [ENNReal.toReal_top] at h1
    linarith
  rw [h1, ENNReal.ofReal_toReal hne]

private theorem eta1_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hm1 : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    eta1 L β = volumeBiased L β
      (fun K => ENNReal.ofReal ((finLift (attachRate L β 1) K - 1) ^ 2)) := by
  unfold eta1
  rw [hm1]
  refine volumeBiased_congr hβ fun A _ => ?_
  simp only [finLift_coe]

private theorem eta2_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hm2 : volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3) :
    eta2 L β = volumeBiased L β
      (fun K => ENNReal.ofReal ((finLift (attachRate L β 2) K - (1 + vRate L β / 3)) ^ 2)) := by
  unfold eta2 centredD2
  rw [hm2]
  refine volumeBiased_congr hβ fun A _ => ?_
  simp only [finLift_coe]

private theorem mean_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 ≤ flowG L β)
    (hm1 : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hm2 : volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3)
    (hv : 0 < 1 + vRate L β / 3) :
    volumeBiased L β (fun A => ENNReal.ofReal
      (1 + finLift (attachRate L β 1) A + finLift (attachRate L β 2) A)) =
      2 + ENNReal.ofReal (1 + vRate L β / 3) := by
  have e1 := vb_ofReal_eq hβ (D_nonneg hG 1) one_pos hm1
  have e2 := vb_ofReal_eq hβ (D_nonneg hG 2) hv hm2
  have h0 : (fun A : Set (Fin 6 → ℤ) => ENNReal.ofReal
      (1 + finLift (attachRate L β 1) A + finLift (attachRate L β 2) A)) =
      fun A => 1 * (1 + ENNReal.ofReal (finLift (attachRate L β 1) A)) +
        1 * ENNReal.ofReal (finLift (attachRate L β 2) A) := by
    funext A
    have h1 := D_nonneg hG 1 A
    have h2 := D_nonneg hG 2 A
    rw [ENNReal.ofReal_add (by linarith) h2, ENNReal.ofReal_add zero_le_one h1,
      ENNReal.ofReal_one]
    ring
  have h1' : volumeBiased L β (fun A => 1 + ENNReal.ofReal (finLift (attachRate L β 1) A)) =
      2 := by
    have := volumeBiased_lin hβ 1 1 (fun _ => 1)
      (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A))
    simp only [one_mul] at this
    rw [this, volumeBiased_one' hβ, e1, ENNReal.ofReal_one]
    norm_num
  rw [h0, volumeBiased_lin hβ 1 1 _ _, h1', e2]
  ring

private theorem var_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hm1 : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hm2 : volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3)
    {r : ℝ} (hr : r = 3 + vRate L β / 3) :
    volumeBiased L β (fun A => ENNReal.ofReal
      ((1 + finLift (attachRate L β 1) A + finLift (attachRate L β 2) A - r) ^ 2)) ≤
      2 * eta1 L β + 2 * eta2 L β := by
  rw [eta1_eq hβ hm1, eta2_eq hβ hm2, ← volumeBiased_lin hβ]
  refine volumeBiased_mono' fun A => ?_
  have hle : (1 + finLift (attachRate L β 1) A + finLift (attachRate L β 2) A - r) ^ 2 ≤
      2 * (finLift (attachRate L β 1) A - 1) ^ 2 +
        2 * (finLift (attachRate L β 2) A - (1 + vRate L β / 3)) ^ 2 := by
    rw [hr]
    nlinarith [sq_nonneg ((finLift (attachRate L β 1) A - 1) -
      (finLift (attachRate L β 2) A - (1 + vRate L β / 3)))]
  calc _ ≤ ENNReal.ofReal (2 * (finLift (attachRate L β 1) A - 1) ^ 2 +
        2 * (finLift (attachRate L β 2) A - (1 + vRate L β / 3)) ^ 2) :=
        ENNReal.ofReal_le_ofReal hle
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
      norm_num

private theorem vb_indicator_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (P : Set (Fin 6 → ℤ) → Prop) (G : Set (Fin 6 → ℤ) → ℝ≥0∞) {ε : ℝ≥0∞} (h0 : ε ≠ 0)
    (htop : ε ≠ ⊤) (h : ∀ A, P A → ε ≤ G A) :
    volumeBiased L β (fun A => if P A then 1 else 0) ≤ ε⁻¹ * volumeBiased L β G := by
  have := volumeBiased_lin hβ ε⁻¹ 0 G (fun _ => 0)
  simp only [zero_mul, add_zero] at this
  rw [← this]
  refine volumeBiased_mono' fun A => ?_
  by_cases hA : P A
  · simp only [hA, ite_true]
    calc (1 : ℝ≥0∞) = ε⁻¹ * ε := (ENNReal.inv_mul_cancel h0 htop).symm
      _ ≤ _ := mul_le_mul' le_rfl (h A hA)
  · simp only [hA, ite_false]
    exact zero_le

private theorem vb_cs {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (P : Set (Fin 6 → ℤ) → Prop) (g : Set (Fin 6 → ℤ) → ℝ) :
    volumeBiased L β (fun A => (if P A then 1 else 0) * ENNReal.ofReal |g A|) ≤
      volumeBiased L β (fun A => if P A then 1 else 0) ^ (1 / 2 : ℝ) *
        volumeBiased L β (fun A => ENNReal.ofReal (g A ^ 2)) ^ (1 / 2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (muHat L β) hpq
    (f := fun ω => (if P (cluster ω 0) then (1 : ℝ≥0∞) else 0))
    (g := fun ω => ENNReal.ofReal |g (cluster ω 0)|)
    (aem_muHat hβ (fun A => if P A then 1 else 0))
    (aem_muHat hβ (fun A => ENNReal.ofReal |g A|))
  have e1 : (fun ω => (if P (cluster ω 0) then (1 : ℝ≥0∞) else 0) ^ (2 : ℝ)) =
      fun ω => (if P (cluster ω 0) then (1 : ℝ≥0∞) else 0) := by
    funext ω
    split_ifs
    · simp
    · simp
  have e2 : (fun ω => ENNReal.ofReal |g (cluster ω 0)| ^ (2 : ℝ)) =
      fun ω => ENNReal.ofReal (g (cluster ω 0) ^ 2) := by
    funext ω
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    congr 1
    rw [Real.rpow_two, sq_abs]
  simp only [e1, e2] at key
  rw [lintegral_muHat hβ (fun A => if P A then 1 else 0),
    lintegral_muHat hβ (fun A => ENNReal.ofReal (g A ^ 2))] at key
  have hm : ∫⁻ ω, ((fun ω => (if P (cluster ω 0) then (1 : ℝ≥0∞) else 0)) *
      (fun ω => ENNReal.ofReal |g (cluster ω 0)|)) ω ∂muHat L β =
      volumeBiased L β (fun A => (if P A then 1 else 0) * ENNReal.ofReal |g A|) :=
    lintegral_muHat hβ (fun A => (if P A then 1 else 0) * ENNReal.ofReal |g A|)
  rw [hm] at key
  simpa using key

private theorem row_ite (L : ℕ) (β : ℝ≥0) (P : Set (Fin 6 → ℤ) → Prop)
    (A : Finset (Fin 6 → ℤ)) :
    attachmentRow L β (fun A' _ => if P A' then 1 else 0) (A : Set (Fin 6 → ℤ)) =
      if P (A : Set (Fin 6 → ℤ)) then attachmentRow L β (fun _ _ => 1) A else 0 := by
  rw [attachmentRow_coe, attachmentRow_coe]
  by_cases h : P (A : Set (Fin 6 → ℤ))
  · simp [h]
  · simp [h]

private theorem entry_large (t : ℝ) : ∃ n : ℕ, ∀ L ≥ n, t ≤ entryS0 L := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_log_rangeCount (|t| + 2))
  refine ⟨n, fun L hL => ?_⟩
  have hlog := hn L hL
  rw [entryS0_eq]
  nlinarith [sq_nonneg (Real.log (rangeCount L) - 1), le_abs_self t]

private theorem real_aux1 {l s : ℝ} (hl : 0 < l) :
    ((l ^ (-s) / 2) ^ 2)⁻¹ * (2 * l) = 8 * l ^ (1 + 2 * s) := by
  have h2 : l ^ (2 * s) = (l ^ s) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hl.le, Real.rpow_two]
  have hp : 0 < l ^ s := Real.rpow_pos_of_pos hl s
  rw [Real.rpow_neg hl.le, Real.rpow_add hl, Real.rpow_one, h2]
  field_simp
  ring

private theorem real_aux2 {l s : ℝ} (hl : 0 < l) :
    l * (8 * l ^ (1 + 2 * s)) ≤ (3 * l ^ (1 + s)) ^ 2 := by
  have h : (l ^ (1 + s)) ^ 2 = l * l ^ (1 + 2 * s) := by
    calc (l ^ (1 + s)) ^ 2 = l ^ ((1 + s) * ((2 : ℕ) : ℝ)) := by
          rw [Real.rpow_mul_natCast hl.le]
      _ = l ^ (1 : ℝ) * l ^ (1 + 2 * s) := by
          rw [← Real.rpow_add hl]; congr 1; push_cast; ring
      _ = _ := by rw [Real.rpow_one]
  have hp : 0 ≤ (l ^ (1 + s)) ^ 2 := sq_nonneg _
  nlinarith [h, hp]

end Auxiliary1015

open Auxiliary1015

set_option linter.unusedVariables false in
theorem large_attachment_row_event_bounds_of_inputs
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
    (h_marked_attachment_means : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    secondBiasedMean L β (attachRate L β 1) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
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
          let D (m : ℕ) := finLift (attachRate L β m)
          let Dstar := fun A => 1 + D 1 A + D 2 A
          let s : ℝ := (1 / 250 : ℝ) / 4
          let mean := volumeBiased L β (fun A => ENNReal.ofReal (Dstar A))
          let F := fun A => lam ^ (-s) < Dstar A
          let pv := volumeBiased L β (fun A => if F A then 1 else 0)
          let pp := E (fun A _ => if F A then 1 else 0)
          mean ≤ 4 ∧
          volumeBiased L β (fun A => ENNReal.ofReal ((Dstar A - mean.toReal) ^ 2)) ≤
            ENNReal.ofReal (2 * lam) ∧
          pv ≤ ENNReal.ofReal (C * lam ^ (1 + 2 * s)) ∧
          pp ≤ pv + (eta1 L β * pv) ^ (1 / 2 : ℝ) ∧
          pv + (eta1 L β * pv) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * lam ^ (1 + s))
 := by
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₁, hW⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Cr, hCr, hrow⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨L₂, hrow⟩ := hrow δ M c₀ K K' hδ hc₀ hc₀₁
  have hlam0pos : (0 : ℝ) < (1 / 8 : ℝ) ^ 1000 := by positivity
  have hlam0 : (1 / 8 : ℝ) ^ 1000 ≤ 1 / 8 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L₃, hL₃⟩ := entry_large (Ct / (1 / 8 : ℝ) ^ 1000)
  refine ⟨11, by norm_num, max (max L₁ L₂) (max L₃ 1), ?_⟩
  intro L hL T H β hβ hs1 hs2
  have hL₁ : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL₂ : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL₃' : L₃ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hS0 : 0 ≤ entryS0 L := by rw [entryS0_eq]; positivity
  have hs0 : entryS0 L / 2 ≤ flowTime L β := by linarith
  obtain ⟨hWA, hWB, hWC⟩ := hW L hL₁ T H
  obtain ⟨hb1, hb2, hbt, hbG, -, -, -⟩ := hWC β hβ hs0 hs2
  have hsum := (hWB β hβ hs1 hs2).2.1
  have hlam : 0 < flowLambda L β := flowLambda_pos hL1 (by linarith) hβ'
  have hS3 := hL₃ L hL₃'
  have hE : 0 < entryS0 L := lt_of_lt_of_le (div_pos hCt hlam0pos) hS3
  have hT : flowTime L β * flowLambda L β ≤ Ct := (le_div_iff₀ hlam).1 hbt
  have hCt' : Ct ≤ entryS0 L * (1 / 8 : ℝ) ^ 1000 := (div_le_iff₀ hlam0pos).1 hS3
  have hlamle : flowLambda L β ≤ (1 / 8 : ℝ) ^ 1000 := by
    have h : flowLambda L β * entryS0 L ≤ (1 / 8 : ℝ) ^ 1000 * entryS0 L := by
      calc flowLambda L β * entryS0 L ≤ flowLambda L β * flowTime L β :=
            mul_le_mul_of_nonneg_left hs1 hlam.le
        _ = flowTime L β * flowLambda L β := mul_comm _ _
        _ ≤ Ct := hT
        _ ≤ _ := by rw [mul_comm]; exact hCt'
    exact le_of_mul_le_mul_right h hE
  have hlam1 : flowLambda L β ≤ 1 / 8 := hlamle.trans hlam0
  have hG : 0 < flowG L β :=
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hlam _)) hbG
  have hv : |vRate L β| ≤ 10 * flowLambda L β := by
    have := abs_nonneg (gRate L β)
    have := abs_nonneg (uRate L β)
    linarith
  have hv1 : 0 < 1 + vRate L β / 3 := by
    have := (abs_le.1 hv).1
    linarith
  have hv2 : vRate L β ≤ 3 := by
    have := (abs_le.1 hv).2
    linarith
  obtain ⟨-, hm2, hm1⟩ := h_marked_attachment_means L hL1 β hβ
  obtain ⟨hrow1, hpair, -⟩ := hrow L hL₂ T H β hβ hs1 hs2
  have hη : eta1 L β + eta2 L β ≤ ENNReal.ofReal (flowLambda L β) := by
    have hpb := (H.1.2.2.2 (β : ℝ) β.coe_nonneg hβ' hs0 hs2).2.2.2.1
    simp only [Real.toNNReal_coe] at hpb
    exact le_trans le_self_add hpb
  intro Site G χ lam E D Dstar s mean F pv pp
  have hlam' : 0 < lam := hlam
  have hs_eq : s = 1 / 1000 := by
    show (1 / 250 : ℝ) / 4 = 1 / 1000
    norm_num
  have hs_pos : 0 < s := by rw [hs_eq]; norm_num
  have hmean : mean = 2 + ENNReal.ofReal (1 + vRate L β / 3) :=
    mean_eq hβ hG.le hm1 hm2 hv1
  have hmeanle : mean ≤ 4 := by
    rw [hmean]
    calc (2 : ℝ≥0∞) + ENNReal.ofReal (1 + vRate L β / 3) ≤ 2 + ENNReal.ofReal 2 := by
          gcongr
          linarith
      _ = 4 := by norm_num
  have hmr : mean.toReal = 3 + vRate L β / 3 := by
    rw [hmean, ENNReal.toReal_add (by simp) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hv1.le]
    norm_num
    ring
  have hmr4 : mean.toReal ≤ 4 := by
    have := ENNReal.toReal_mono (by simp) hmeanle
    simpa using this
  have hvar : volumeBiased L β
      (fun A => ENNReal.ofReal ((Dstar A - mean.toReal) ^ 2)) ≤ ENNReal.ofReal (2 * lam) := by
    calc _ ≤ 2 * eta1 L β + 2 * eta2 L β := var_bound hβ hm1 hm2 hmr
      _ = 2 * (eta1 L β + eta2 L β) := by ring
      _ ≤ 2 * ENNReal.ofReal lam := mul_le_mul' le_rfl hη
      _ = ENNReal.ofReal (2 * lam) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp
  have hls : lam ^ s ≤ 1 / 8 := by
    calc lam ^ s ≤ ((1 / 8 : ℝ) ^ 1000) ^ s := Real.rpow_le_rpow hlam.le hlamle hs_pos.le
      _ = 1 / 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have : ((1000 : ℕ) : ℝ) * s = 1 := by rw [hs_eq]; norm_num
        rw [this, Real.rpow_one]
  have ht8 : 8 ≤ lam ^ (-s) := by
    rw [Real.rpow_neg hlam.le, le_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos hlam s)]
    exact hls.trans (by norm_num)
  have htpos : 0 < (lam ^ (-s) / 2) ^ 2 := by
    have : 0 < lam ^ (-s) := by linarith
    positivity
  have hpv : pv ≤ ENNReal.ofReal (8 * lam ^ (1 + 2 * s)) := by
    have hcond : ∀ A, F A → ENNReal.ofReal ((lam ^ (-s) / 2) ^ 2) ≤
        ENNReal.ofReal ((Dstar A - mean.toReal) ^ 2) := by
      intro A hA
      refine ENNReal.ofReal_le_ofReal ?_
      have hA' : lam ^ (-s) < Dstar A := hA
      generalize lam ^ (-s) = t at ht8 hA' ⊢
      generalize Dstar A = X at hA' ⊢
      generalize mean.toReal = r at hmr4 ⊢
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc pv ≤ (ENNReal.ofReal ((lam ^ (-s) / 2) ^ 2))⁻¹ * volumeBiased L β
          (fun A => ENNReal.ofReal ((Dstar A - mean.toReal) ^ 2)) :=
          vb_indicator_le hβ F _ (ENNReal.ofReal_pos.2 htpos).ne' ENNReal.ofReal_ne_top hcond
      _ ≤ (ENNReal.ofReal ((lam ^ (-s) / 2) ^ 2))⁻¹ * ENNReal.ofReal (2 * lam) :=
          mul_le_mul' le_rfl hvar
      _ = ENNReal.ofReal (8 * lam ^ (1 + 2 * s)) := by
          rw [← ENNReal.ofReal_inv_of_pos htpos,
            ← ENNReal.ofReal_mul (inv_nonneg.2 htpos.le), real_aux1 hlam']
  have hpv' : pv ≤ ENNReal.ofReal (11 * lam ^ (1 + 2 * s)) :=
    hpv.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by norm_num)
      (Real.rpow_nonneg hlam.le _)))
  have hpp : pp ≤ pv + (eta1 L β * pv) ^ (1 / 2 : ℝ) := by
    have e1 : pp = volumeBiased L β (fun K => if F K then
        ENNReal.ofReal (finLift (attachRate L β 1) K) else 0) := by
      refine (hpair (fun A _ => if F A then 1 else 0)).symm.trans
        (volumeBiased_congr hβ fun A hA => ?_)
      rw [row_ite L β F A, hrow1 A hA, finLift_coe]
    calc pp = _ := e1
      _ ≤ volumeBiased L β (fun K => 1 * (if F K then 1 else 0) +
          1 * ((if F K then 1 else 0) *
            ENNReal.ofReal |finLift (attachRate L β 1) K - 1|)) := by
        refine volumeBiased_mono' fun K => ?_
        by_cases hK : F K
        · simp only [hK, ite_true, one_mul]
          have h1 : finLift (attachRate L β 1) K ≤ 1 + |finLift (attachRate L β 1) K - 1| := by
            linarith [le_abs_self (finLift (attachRate L β 1) K - 1)]
          calc ENNReal.ofReal (finLift (attachRate L β 1) K)
              ≤ ENNReal.ofReal (1 + |finLift (attachRate L β 1) K - 1|) :=
                ENNReal.ofReal_le_ofReal h1
            _ = _ := by
              rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
        · simp [hK]
      _ = pv + volumeBiased L β (fun K => (if F K then 1 else 0) *
            ENNReal.ofReal |finLift (attachRate L β 1) K - 1|) := by
        rw [volumeBiased_lin hβ]
        simp only [one_mul]
        rfl
      _ ≤ pv + pv ^ (1 / 2 : ℝ) * eta1 L β ^ (1 / 2 : ℝ) := by
        rw [eta1_eq hβ hm1]
        exact add_le_add le_rfl (vb_cs hβ F (fun K => finLift (attachRate L β 1) K - 1))
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        ring
  have hfinal : pv + (eta1 L β * pv) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (11 * lam ^ (1 + s)) := by
    have hη1 : eta1 L β ≤ ENNReal.ofReal lam := le_trans le_self_add hη
    have hsq : (eta1 L β * pv) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (3 * lam ^ (1 + s)) := by
      calc _ ≤ (ENNReal.ofReal lam * ENNReal.ofReal (8 * lam ^ (1 + 2 * s))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow (mul_le_mul' hη1 hpv) (by norm_num)
        _ = ENNReal.ofReal ((lam * (8 * lam ^ (1 + 2 * s))) ^ (1 / 2 : ℝ)) := by
            rw [← ENNReal.ofReal_mul hlam.le,
              ENNReal.ofReal_rpow_of_nonneg
                (mul_nonneg hlam.le (mul_nonneg (by norm_num) (Real.rpow_nonneg hlam.le _)))
                (by norm_num)]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Real.sqrt_eq_rpow]
            exact Real.sqrt_le_iff.2 ⟨mul_nonneg (by norm_num) (Real.rpow_nonneg hlam.le _),
              real_aux2 hlam'⟩
    have hexp : lam ^ (1 + 2 * s) ≤ lam ^ (1 + s) :=
      Real.rpow_le_rpow_of_exponent_ge hlam' (by linarith) (by linarith)
    calc pv + (eta1 L β * pv) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (8 * lam ^ (1 + 2 * s)) + ENNReal.ofReal (3 * lam ^ (1 + s)) :=
          add_le_add hpv hsq
      _ = ENNReal.ofReal (8 * lam ^ (1 + 2 * s) + 3 * lam ^ (1 + s)) :=
          (ENNReal.ofReal_add (mul_nonneg (by norm_num) (Real.rpow_nonneg hlam.le _))
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hlam.le _))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨hmeanle, hvar, hpv', hpp, hfinal⟩
end Z6
end
