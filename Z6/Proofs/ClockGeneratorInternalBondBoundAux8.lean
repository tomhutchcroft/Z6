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
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Foundations.FlowVariables
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.CovarianceSign
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux2
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux4
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux6
public import Z6.Proofs.ClockGeneratorInternalBondBoundAux7

/-!
# Internal-bond opening bound: auxiliary lemmas 8

Measurability of the internal-bond functional of the root cluster.
-/

@[expose] public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Filter Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary631
open TreeWitnesses

theorem measurable_pivotalDist (b c : Site) :
    Measurable fun ω : Bond → Bool => pivotalDist ω b c := by
  set E : (Bond → Bool) → ℝ≥0∞ := fun ω => ∑' e : Bond, (if e ∈ pivotalBonds ω b c then 1 else 0)
    with hE
  have hEm : Measurable E := Measurable.tsum fun e =>
    Measurable.ite (ms_pivotal b c e) measurable_const measurable_const
  have hEq : ∀ ω, (pivotalDist ω b c : ℝ) = (E ω).toReal := by
    intro ω
    have h1 : E ω = (pivotalBonds ω b c).encard := by
      rw [hE]
      simp only
      have : ∀ e : Bond, (if e ∈ pivotalBonds ω b c then (1 : ℝ≥0∞) else 0) =
          (pivotalBonds ω b c).indicator (fun _ => (1 : ℝ≥0∞)) e := fun e => by
        simp [Set.indicator_apply]
      rw [tsum_congr this, ← tsum_subtype (pivotalBonds ω b c) (fun _ => (1 : ℝ≥0∞)),
        ENNReal.tsum_set_const, mul_one]
    rw [h1]
    unfold pivotalDist
    by_cases hf : (pivotalBonds ω b c).Finite
    · rw [← hf.cast_ncard_eq]
      simp
    · rw [Set.Infinite.ncard hf, Set.Infinite.encard_eq hf]
      simp
  have : (fun ω : Bond → Bool => pivotalDist ω b c) = fun ω => ⌊(E ω).toReal⌋₊ := by
    funext ω
    rw [← hEq ω, Nat.floor_natCast]
  rw [this]
  exact (hEm.ennreal_toReal).nat_floor

theorem measurable_phi_pivotalDist (φ : ℕ → ℝ) (b c : Site) :
    Measurable fun ω : Bond → Bool => φ (pivotalDist ω b c) :=
  (measurable_from_top (f := φ)).comp (measurable_pivotalDist b c)

/-- The finite-set form of the internal-bond functional. -/
noncomputable def Sfun (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (F : Finset Site) (ω : Bond → Bool) : ℝ :=
  ∑ e ∈ (TreeWitnesses.toBonds F.sym2), if ω e = false then
      bondRate L e * ∑ b ∈ F, ∑ c ∈ F, clockDeficit L β F 1 1 b c *
        (φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)) else 0

theorem intl_eq (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Bond → Bool) (K : Set Site) :
    intl L β φ ω K = finLift (fun F => Sfun L β φ F ω) K := by
  unfold intl Sfun
  congr 1
  funext F
  rw [Finset.sum_filter]

theorem measurable_Sfun (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (F : Finset Site) :
    Measurable fun ω => Sfun L β φ F ω := by
  unfold Sfun
  refine Finset.measurable_sum _ fun e _ => Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_eq_fun (measurable_pi_apply e) measurable_const
  · refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun c _ => ?_
    exact Measurable.const_mul (((measurable_phi_pivotalDist φ b c).comp
      (measurable_update_const e true)).sub (measurable_phi_pivotalDist φ b c)) _

theorem measurable_finLift_cluster (T : Finset Site → (Bond → Bool) → ℝ≥0∞)
    (hT : ∀ F, Measurable (T F)) :
    Measurable fun ω => finLift (fun F => T F ω) (cluster ω 0) := by
  have h : (fun ω => finLift (fun F => T F ω) (cluster ω 0)) =
      fun ω => ∑' F : Finset Site, if cluster ω 0 = (F : Set Site) then T F ω else 0 := by
    funext ω
    by_cases hK : (cluster ω 0).Finite
    · rw [tsum_eq_single hK.toFinset]
      · simp [finLift, hK]
      · intro A hA
        have : cluster ω 0 ≠ (A : Set Site) := fun h => hA (by
          rw [← Finset.coe_inj, hK.coe_toFinset, h])
        simp [this]
    · have : ∀ A : Finset Site, cluster ω 0 ≠ (A : Set Site) := fun A h => hK (h ▸ A.finite_toSet)
      simp [finLift, hK, this]
  rw [h]
  exact Measurable.tsum fun F => Measurable.ite (measurableSet_cluster_eq 0 _) (hT F)
    measurable_const

theorem measurable_intl_cluster (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) :
    Measurable fun ω : Bond → Bool => intl L β φ ω (cluster ω 0) := by
  have hp := measurable_finLift_cluster (fun F ω => ENNReal.ofReal (Sfun L β φ F ω))
    (fun F => (measurable_Sfun L β φ F).ennreal_ofReal)
  have hn := measurable_finLift_cluster (fun F ω => ENNReal.ofReal (- Sfun L β φ F ω))
    (fun F => (measurable_Sfun L β φ F).neg.ennreal_ofReal)
  have : (fun ω : Bond → Bool => intl L β φ ω (cluster ω 0)) = fun ω =>
      (finLift (fun F => ENNReal.ofReal (Sfun L β φ F ω)) (cluster ω 0)).toReal -
        (finLift (fun F => ENNReal.ofReal (- Sfun L β φ F ω)) (cluster ω 0)).toReal := by
    funext ω
    rw [intl_eq]
    by_cases hK : (cluster ω 0).Finite
    · simp only [finLift, hK, dite_true]
      rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
      rcases le_total 0 (Sfun L β φ hK.toFinset ω) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · simp [finLift, hK]
  rw [this]
  exact hp.ennreal_toReal.sub hn.ennreal_toReal

theorem aestronglyMeasurable_integrand (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) :
    AEStronglyMeasurable (fun ω : Bond → Bool =>
      intl L β φ ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) :=
  ((measurable_intl_cluster L β φ).div measurable_encard_cluster.ennreal_toReal).aestronglyMeasurable

theorem lintegral_enorm_le (hS : SwitchInput) {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ)
    (hφ : BddAbove (Set.range fun N => |φ N|)) :
    ∫⁻ ω, ‖intl L β φ ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal‖ₑ
        ∂percolationMeasure L β ≤
      clockDiscreteLip φ * ((ENNReal.ofReal (switchingFactor L β))⁻¹ *
        rootBracket L β (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B ^ 2 * ENNReal.ofReal ((flowG L β * chiReal L β) ^ 2) *
              (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) *
              ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β 1 F) B.val) A))) := by
  calc ∫⁻ ω, ‖intl L β φ ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal‖ₑ
          ∂percolationMeasure L β
      ≤ ∫⁻ ω, clockDiscreteLip φ * ((∑' b, if b ∈ cluster ω 0 then Zf L β ω b else 0) /
          ((cluster ω 0).encard : ℝ≥0∞)) ∂percolationMeasure L β := by
        refine lintegral_mono_ae ?_
        filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
        exact enorm_integrand_le hβ φ hφ ω (hω 0)
    _ = clockDiscreteLip φ * ∫⁻ ω, (∑' b, if b ∈ cluster ω 0 then Zf L β ω b else 0) /
          ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β :=
        lintegral_const_mul' _ _ (lip_lt_top φ hφ).ne
    _ = clockDiscreteLip φ * ∫⁻ ω, Zf L β ω 0 ∂percolationMeasure L β := by
        rw [reroot_sum hβ (Zf L β) (measurable_Zf L β) (fun a ω b => Zf_shift L β a ω b)]
    _ ≤ clockDiscreteLip φ * ((ENNReal.ofReal (switchingFactor L β))⁻¹ *
          ∫⁻ ω, Zp L β ω 0 ∂percolationMeasure L β) := by
        gcongr
        exact lintegral_Zf_le hS hL hβ0 hβ
    _ = _ := by
        congr 2
        rw [← reroot_sum hβ (Zp L β) (measurable_Zp L β) (fun a ω b => Zp_shift L β a ω b)]
        unfold rootBracket
        refine lintegral_congr_ae ?_
        filter_upwards [Auxiliary2965.ae_finite_clusters hβ] with ω hω
        rw [Zp_sum_eq hβ hL ω hω]

theorem finLift2_le {L : ℕ} {β : ℝ≥0} (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ A B : Finset Site, clockPairDeficit L β 1 A B ≤ b) (A B : Set Site) :
    finLift (fun F => finLift (clockPairDeficit L β 1 F) B) A ≤ b := by
  by_cases hA : A.Finite
  · simp only [finLift, hA, dite_true]
    by_cases hB : B.Finite
    · simp only [hB, dite_true]; exact h _ _
    · simp only [hB, dite_false]; exact hb
  · simp only [finLift, hA, dite_false]; exact hb

end Auxiliary631
end Z6
