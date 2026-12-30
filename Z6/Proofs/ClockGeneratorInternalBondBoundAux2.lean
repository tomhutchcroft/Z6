module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.ClockGeneratorInternalBondBoundAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.TwoPointFourierEnergyFeedbackAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.CovarianceSign
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables
import Z6.Evolution.AttachmentNormalizationAux

/-! # Internal-bond opening bound: auxiliary lemmas 2 -/

public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary631
open TreeWitnesses

theorem term_eq (W a b M c : ℝ≥0∞) (g2 : ℝ≥0∞) (h0 : c ≠ 0) (hT : c ≠ ⊤) :
    W ^ 2 * g2 * a * b * M = g2 * c * (a * b * W * (W / c * M)) := by
  have hc : c * (W / c) = W := ENNReal.mul_div_cancel h0 hT
  calc W ^ 2 * g2 * a * b * M = g2 * (c * (W / c)) * W * a * b * M := by rw [hc]; ring
    _ = _ := by ring

theorem pair_identity {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Md : Set Site → Set Site → ℝ≥0∞) :
    open Classical in
    let G := flowG L β
    let χ := chiReal L β
    let pair (f : Set Site → Set Site → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (G * χ ^ 2)
    let Y (A B : Set Site) := mergeRate L A B / ENNReal.ofReal (G * χ)
    let p := pair (fun A B => Y A B * Md A B)
    let raw := rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        mergeRate L A B ^ 2 * ENNReal.ofReal ((G * χ) ^ 2) *
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * Md A B)
    (raw < ⊤ → p < ⊤) ∧
    (switchingFactor L β)⁻¹ * raw.toReal = clockScale L β * G ^ 3 * χ ^ 4 * p.toReal := by
  intro G χ pair Y p raw
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hG : 0 < G := Auxiliary243.flowG_pos hL hβ
  have hg : 0 < G * χ := mul_pos hG hχ
  have hg2 : 0 < G * χ ^ 2 := mul_pos hG (pow_pos hχ 2)
  set c : ℝ≥0∞ := ENNReal.ofReal (G * χ) with hcdef
  have hc0 : c ≠ 0 := by simpa [hcdef] using hg
  have hcT : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set K : ℝ≥0∞ := ENNReal.ofReal ((G * χ) ^ 2) * c with hK
  have hKT : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcT
  set Q : (Bond → Bool) → Set Site → ℝ≥0∞ := fun ω A =>
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * (Y A B * Md A B) with hQ
  have hraw : raw = K * (p * ENNReal.ofReal (G * χ ^ 2)) := by
    have hp : p * ENNReal.ofReal (G * χ ^ 2) = rootBracket L β Q := by
      show rootBracket L β Q / ENNReal.ofReal (G * χ ^ 2) * ENNReal.ofReal (G * χ ^ 2) = _
      exact ENNReal.div_mul_cancel (by simpa using hg2) ENNReal.ofReal_ne_top
    rw [hp]
    unfold raw rootBracket
    rw [← lintegral_const_mul' _ _ hKT]
    refine lintegral_congr fun ω => ?_
    rw [← mul_div_assoc]
    congr 1
    show _ = K * ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, _
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun B => ?_
    simp only [Y]
    rw [hK, term_eq _ _ _ _ c _ hc0 hcT]
  refine ⟨fun hr => ?_, ?_⟩
  · by_contra hpt
    have hp : p = ⊤ := by simpa using hpt
    have hK0 : K ≠ 0 := by
      rw [hK]
      refine mul_ne_zero ?_ hc0
      exact (ENNReal.ofReal_pos.2 (pow_pos hg 2)).ne'
    have hc20 : ENNReal.ofReal (G * χ ^ 2) ≠ 0 := by simpa using hg2
    rw [hraw, hp, ENNReal.top_mul hc20, ENNReal.mul_top hK0] at hr
    exact absurd hr (lt_irrefl _)
  rw [hraw, hK]
  simp only [ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal (by positivity), hcdef, ENNReal.toReal_ofReal hg.le,
    ENNReal.toReal_ofReal hg2.le]
  have hs : switchingFactor L β ≠ 0 := by
    unfold switchingFactor
    have hJ := entryJ_pos hL
    have hx : 0 < (β : ℝ) * entryJ L := mul_pos (by exact_mod_cast hβ0) hJ
    have := Real.add_one_lt_exp hx.ne'
    exact (div_pos hJ (by linarith)).ne'
  unfold clockScale
  field_simp
  show G * χ * p.toReal = p.toReal * G * χ
  ring

section MdBound

theorem summable_attachWeight' (L : ℕ) (A : Finset (Fin 6 → ℤ)) :
    Summable (attachWeight L A) := by
  unfold attachWeight
  exact summable_sum fun a _ => (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)

theorem tsum_attachWeight_le' (L : ℕ) (A : Finset (Fin 6 → ℤ)) :
    ∑' x, attachWeight L A x ≤ A.card := by
  unfold attachWeight
  have : ∀ a : Fin 6 → ℤ, ∑' x : Fin 6 → ℤ, interaction L (x - a) ≤ 1 := fun a => by
    exact ((Equiv.subRight a).tsum_eq (interaction L)).le.trans (Auxiliary336.tsum_interaction_le_one' L)
  have hsw := Summable.tsum_finsetSum (s := A) (f := fun a (x : Fin 6 → ℤ) => interaction L (x - a))
    fun a _ => (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)
  rw [hsw]
  calc _ ≤ ∑ _a ∈ A, (1 : ℝ) := Finset.sum_le_sum fun a _ => this a
    _ = _ := by simp

theorem tsum_le_of_le {ι : Type*} (f g : ι → ℝ) (hg0 : ∀ i, 0 ≤ g i) (hg : Summable g)
    (h : ∀ i, f i ≤ g i) : ∑' i, f i ≤ ∑' i, g i := by
  by_cases hf : Summable f
  · exact hf.tsum_le_tsum h hg
  · rw [tsum_eq_zero_of_not_summable hf]
    exact tsum_nonneg hg0

theorem offMoment_one_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    (offMoment L β U 1 x).toReal ≤ chiReal L β := by
  have : (volumeMoment L β 1).toReal = chiReal L β := by
    rw [volumeMoment_one, chiReal_coe]
  rw [← this]
  by_cases hx : x ∈ U
  · simp [offMoment_of_mem L β hx one_ne_zero]
  · exact ENNReal.toReal_mono (volumeMoment_lt_top hβ 1).ne
      (Auxiliary49.offMoment_le_volumeMoment L β U 1 x hx)

theorem pairDeficit_one_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A B : Finset Site) :
    clockPairDeficit L β 1 A B ≤ (flowG L β ^ 2)⁻¹ := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL hβ
  set χ := chiReal L β
  set G := flowG L β
  unfold clockPairDeficit
  simp only [PNat.one_coe, Nat.sub_self, pow_zero, mul_one]
  rcases Nat.eq_zero_or_pos A.card with h0 | hA
  · simp [h0]; positivity
  rcases Nat.eq_zero_or_pos B.card with h1 | hB
  · simp [h1]; positivity
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA
  have hBc : (0 : ℝ) < B.card := by exact_mod_cast hB
  have hq : ∀ x y, offDeficit L β (A ∪ B) 1 1 x y ≤ χ * χ := by
    intro x y
    unfold offDeficit
    have h1 := offMoment_one_le hβ (A ∪ B) x
    have h2 := offMoment_one_le hβ (A ∪ B) y
    have h3 : 0 ≤ (∫⁻ ω in {ω | clusterOff (A ∪ B) ω x ≠ clusterOff (A ∪ B) ω y},
      ((clusterOff (A ∪ B) ω x).encard : ℝ≥0∞) ^ 1 * ((clusterOff (A ∪ B) ω y).encard : ℝ≥0∞) ^ 1
        ∂percolationMeasure L β).toReal := ENNReal.toReal_nonneg
    have := mul_le_mul h1 h2 ENNReal.toReal_nonneg hχ.le
    linarith
  have hS : (∑' x : Fin 6 → ℤ, ∑' y : Fin 6 → ℤ, attachWeight L A x * attachWeight L B y *
        offDeficit L β (A ∪ B) 1 1 x y) ≤ (χ * χ) * ((A.card : ℝ) * B.card) := by
    have hw := summable_attachWeight' L
    have hin : ∀ x, (∑' y, attachWeight L A x * attachWeight L B y * offDeficit L β (A ∪ B) 1 1 x y)
        ≤ attachWeight L A x * (χ * χ) * ∑' y, attachWeight L B y := by
      intro x
      calc _ ≤ ∑' y, attachWeight L A x * (χ * χ) * attachWeight L B y :=
            tsum_le_of_le _ _ (fun y => mul_nonneg (mul_nonneg (attachWeight_nonneg L A x)
              (mul_self_nonneg χ)) (attachWeight_nonneg L B y))
              ((hw B).mul_left _) (fun y => by
                have := mul_le_mul_of_nonneg_left (hq x y)
                  (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L B y))
                nlinarith)
        _ = _ := by rw [tsum_mul_left]
    calc _ ≤ ∑' x, attachWeight L A x * (χ * χ) * ∑' y, attachWeight L B y :=
          tsum_le_of_le _ _ (fun x => mul_nonneg (mul_nonneg (attachWeight_nonneg L A x)
            (mul_self_nonneg χ)) (tsum_nonneg (attachWeight_nonneg L B)))
            ((((hw A).mul_right _).mul_right _)) hin
      _ = (χ * χ) * ((∑' x, attachWeight L A x) * ∑' y, attachWeight L B y) := by
          rw [tsum_mul_right, tsum_mul_right]; ring
      _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul (tsum_attachWeight_le' L A)
            (tsum_attachWeight_le' L B) (tsum_nonneg (attachWeight_nonneg L B)) hAc.le)
            (mul_self_nonneg χ)
  have hD : 0 < (G * χ) ^ 2 * A.card * B.card := by positivity
  calc _ ≤ ((χ * χ) * ((A.card : ℝ) * B.card)) / ((G * χ) ^ 2 * A.card * B.card) :=
        div_le_div_of_nonneg_right hS hD.le
    _ = _ := by field_simp

end MdBound

section RawFinite

theorem tsum_ofReal_interaction_le_one (L : ℕ) :
    ∑' y : Fin 6 → ℤ, ENNReal.ofReal (interaction L y) ≤ 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => Bridge.interaction_nonneg L y)
    (Bridge.summable_interaction L)]
  simpa using Auxiliary336.tsum_interaction_le_one' L

theorem mergeRate_le_encard (L : ℕ) (A B : Set Site) : mergeRate L A B ≤ (A.encard : ℝ≥0∞) := by
  unfold mergeRate
  calc _ ≤ ∑' _a : A, (1 : ℝ≥0∞) := by
        refine tsum_le_tsum fun a => ?_
        calc _ ≤ ∑' y : Fin 6 → ℤ, ENNReal.ofReal (interaction L (y - (a : Fin 6 → ℤ))) :=
              tsum_comp_le_tsum_of_injective (f := fun b : B => (b : Fin 6 → ℤ))
                Subtype.val_injective (fun y => ENNReal.ofReal (interaction L (y - (a : Fin 6 → ℤ))))
          _ = ∑' y : Fin 6 → ℤ, ENNReal.ofReal (interaction L y) :=
              (Equiv.subRight (a : Fin 6 → ℤ)).tsum_eq (fun y => ENNReal.ofReal (interaction L y))
          _ ≤ 1 := tsum_ofReal_interaction_le_one L
    _ = _ := by rw [ENNReal.tsum_set_const, mul_one]

theorem sq_mul_le_sub (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    a ^ 2 * b ≤ (a + b) ^ (2 + 1) - (a ^ (2 + 1) + b ^ (2 + 1)) := by
  have h : (a + b) ^ (2 + 1) = (a ^ (2 + 1) + b ^ (2 + 1)) + (3 * (a ^ 2 * b) + 3 * (a * b ^ 2)) := by
    ring
  rw [h, ENNReal.add_sub_cancel_left (ENNReal.add_ne_top.2
    ⟨ENNReal.pow_ne_top ha, ENNReal.pow_ne_top hb⟩)]
  calc a ^ 2 * b ≤ 3 * (a ^ 2 * b) := by
        calc a ^ 2 * b = 1 * (a ^ 2 * b) := by rw [one_mul]
          _ ≤ _ := by gcongr; norm_num
    _ ≤ _ := le_self_add

theorem encard_ne_top_of_finite {S : Set Site} (h : S.Finite) : (S.encard : ℝ≥0∞) ≠ ⊤ := by
  have := h.encard_lt_top
  intro ht
  have : S.encard = ⊤ := by simpa using ht
  exact absurd this h.encard_lt_top.ne

theorem raw_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Md : Set Site → Set Site → ℝ≥0∞) (M c2 : ℝ≥0∞) (hM : M ≠ ⊤) (hc2 : c2 ≠ ⊤)
    (hMd : ∀ A B, Md A B ≤ M)
    (hfin : rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        mergeRate L A B * (((A.encard : ℝ≥0∞) + ((B : Set Site).encard : ℝ≥0∞)) ^ (2 + 1) -
          ((A.encard : ℝ≥0∞) ^ (2 + 1) + ((B : Set Site).encard : ℝ≥0∞) ^ (2 + 1)))) < ⊤) :
    rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        mergeRate L A B ^ 2 * c2 *
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * Md A B) < ⊤ := by
  have hK : c2 * M ≠ ⊤ := ENNReal.mul_ne_top hc2 hM
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hK.lt_top hfin)
  rw [rootBracket, rootBracket, ← lintegral_const_mul' _ _ hK]
  refine lintegral_mono_ae ?_
  filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun B => ?_
  have hA := encard_ne_top_of_finite (hω 0)
  have hB : ((B : Set Site).encard : ℝ≥0∞) ≠ ⊤ := by
    obtain ⟨y, hy⟩ := B.2.1
    have := encard_ne_top_of_finite (hω y)
    rwa [hy] at this
  have hW : (mergeRate L (cluster ω 0) (B : Set Site)) ≤ ((cluster ω 0).encard : ℝ≥0∞) := mergeRate_le_encard L (cluster ω 0) B
  have h1 := sq_mul_le_sub ((cluster ω 0).encard : ℝ≥0∞) ((B : Set Site).encard : ℝ≥0∞) hA hB
  calc (mergeRate L (cluster ω 0) (B : Set Site)) ^ 2 * c2 * ((cluster ω 0).encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * Md (cluster ω 0) (B : Set Site)
      = c2 * ((mergeRate L (cluster ω 0) (B : Set Site)) * (mergeRate L (cluster ω 0) (B : Set Site)) * ((cluster ω 0).encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞)) * Md (cluster ω 0) (B : Set Site) := by ring
    _ ≤ c2 * ((mergeRate L (cluster ω 0) (B : Set Site)) * ((cluster ω 0).encard : ℝ≥0∞) * ((cluster ω 0).encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞)) * M := by
        gcongr
        exact hMd (cluster ω 0) (B : Set Site)
    _ = c2 * M * ((mergeRate L (cluster ω 0) (B : Set Site)) * (((cluster ω 0).encard : ℝ≥0∞) ^ 2 * ((B : Set Site).encard : ℝ≥0∞))) := by ring
    _ ≤ _ := by gcongr

end RawFinite

end Auxiliary631
end Z6
