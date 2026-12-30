module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.Brackets
public import Z6.Proofs.FirstTwoEndDeficitPairMeanAux3
public import Z6.Proofs.FirstTwoEndDeficitPairMeanAux4
import Z6.Foundations.TwoPoint.Translation
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # First two-end deficit: bracket-level identities (auxiliary) -/

@[expose] public section

open MeasureTheory Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary533

theorem pivotal_shift (z : Site) (ω : Bond → Bool) (x y : Site) :
    pivotalDist (shiftConfig z ω) (x+z) (y+z) = pivotalDist ω x y := by
  classical
  have hup (e : Bond) :
      Function.update (shiftConfig z ω) (bondTranslate z e) false =
        shiftConfig z (Function.update ω e false) := by
    funext e'
    obtain ⟨a, rfl⟩ := (bondTranslate z).surjective e'
    by_cases h : a = e <;> simp [h, shiftConfig_apply_bondTranslate]
  have heq : pivotalBonds (shiftConfig z ω) (x+z) (y+z) =
      (bondTranslate z) '' pivotalBonds ω x y := by
    ext e
    obtain ⟨a, rfl⟩ := (bondTranslate z).surjective e
    simp only [Set.mem_image_equiv, Equiv.symm_apply_apply, pivotalBonds, Set.mem_ofPred_eq,
      shiftConfig_apply_bondTranslate, hup, add_mem_cluster_shiftConfig_iff]
  rw [pivotalDist, heq, Set.ncard_image_of_injective _ (bondTranslate z).injective, pivotalDist]

theorem end_zero {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A B U : Finset Site) :
    phasedPathEndDeficit L β A B U 0 = (pathEndDeficit L β A B U 1 1 : ℂ) := by
  simp only [phasedPathEndDeficit, pathEndDeficit, F16.latticePhase, inner_zero_left,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_tsum,
    Complex.ofReal_mul, PNat.val_ofNat]
  refine tsum_congr fun u => tsum_congr fun v => ?_
  obtain ⟨hs, he⟩ := Auxiliary47.offDeficit_one_eq_tsum_vertex hb U u v
  rw [he, hs.tsum_prod]
  simp only [Complex.ofReal_tsum]

theorem mergeRate_ne_top (L : ℕ) (A B : Finset Site) :
    mergeRate L (A : Set Site) (B : Set Site) ≠ ⊤ := by
  unfold mergeRate
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.mpr fun a _ => ?_
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun b _ => ENNReal.ofReal_ne_top

theorem leftInt_eq_tsum (L : ℕ) (β : ℝ≥0) (ω : Bond → Bool) (K : Set Site) :
    leftInt L β ω K = ∑' B : Fin 2 → Finset Site,
      if (fun j => (B j : Set Site)) ∈ cycleTuples 2 ω K then
        pathWeight L B * 1 * ∑ b ∈ B 0, ∑ c ∈ B (Fin.rev 0), psiE L β (pathUnion B) b c
      else 0 := by
  unfold leftInt
  exact (tsum_subtype {B : Fin 2 → Finset Site | (fun j => (B j : Set Site)) ∈ cycleTuples 2 ω K}
    (fun B => pathWeight L B * 1 *
      ∑ b ∈ B 0, ∑ c ∈ B (Fin.rev 0), psiE L β (pathUnion B) b c)).trans
    (tsum_congr fun B => by simp [Set.indicator])

theorem measurableSet_tuple (K : Set Site) (B : Fin 2 → Finset Site) :
    MeasurableSet {ω : Bond → Bool | (fun j => (B j : Set Site)) ∈ cycleTuples 2 ω K} := by
  have hcl : ∀ S : Set Site, MeasurableSet {ω : Bond → Bool | S ∈ clusters ω} := fun S => by
    have : {ω : Bond → Bool | S ∈ clusters ω} = ⋃ y, {ω | cluster ω y = S} := by
      ext ω; simp [clusters]
    rw [this]
    exact MeasurableSet.iUnion fun y => measurableSet_cluster_eq y S
  have : {ω : Bond → Bool | (fun j => (B j : Set Site)) ∈ cycleTuples 2 ω K} =
      {_ω : Bond → Bool | Function.Injective (fun j => (B j : Set Site)) ∧ (B 0 : Set Site) = K} ∩
        ⋂ j, {ω | (B j : Set Site) ∈ clusters ω} := by
    ext ω
    simp only [cycleTuples, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [this]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun j => hcl _)

theorem leftInt_measurable (L : ℕ) (β : ℝ≥0) (K : Set Site) :
    Measurable fun ω => leftInt L β ω K := by
  simp_rw [leftInt_eq_tsum]
  exact Measurable.tsum fun B => Measurable.ite (measurableSet_tuple K B) measurable_const
    measurable_const

theorem pair_rootBracket {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    rootBracket L β (fun ω A => ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F *
        ENNReal.ofReal (finLift (fun A' => finLift (fun F' => clockPairDeficit L β 1 A' F')
          F.val) A)) =
    rootBracket L β (fun ω K => leftInt L β ω K) *
      (ENNReal.ofReal ((flowG L β * chiReal L β) ^ 2))⁻¹ := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hD : (ENNReal.ofReal ((flowG L β * chiReal L β) ^ 2))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  unfold rootBracket
  rw [← lintegral_mul_const' _ _ hD]
  refine lintegral_congr fun ω => ?_
  beta_reduce
  rw [pair_integrand hL hβ ω, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

theorem pathSum_two {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ω : Bond → Bool) :
    F16.pathSum L 2 (fun A => phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 0)
      ω (cluster ω 0) = (((leftInt L β ω (cluster ω 0)).toReal : ℝ) : ℂ) := by
  by_cases hK : (cluster ω 0).Finite
  · obtain ⟨K0, hK0⟩ := hK.exists_finset_coe
    have hK0' : cluster ω 0 = (K0 : Set Site) := hK0.symm
    rw [hK0']
    unfold F16.pathSum leftInt
    rw [finLift_coe]
    have hfin : ∀ A : {A : Fin 2 → Finset Site //
        (fun j => (A j : Set Site)) ∈ cycleTuples 2 ω (K0 : Set Site)},
        pathWeight L A.val * 1 *
          ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), psiE L β (pathUnion A.val) b c ≠ ⊤ := by
      intro A
      rw [pathUnion_two, rev_zero_two, pathWeight_two, sum_psi hβ, mul_one]
      exact ENNReal.mul_ne_top (mergeRate_ne_top L _ _) ENNReal.ofReal_ne_top
    rw [ENNReal.tsum_toReal_eq hfin, Complex.ofReal_tsum]
    refine tsum_congr fun A => ?_
    beta_reduce
    rw [end_zero hβ, Complex.real_smul]
    have hS : 0 ≤ pathEndDeficit L β (A.val 0) (A.val 1) (A.val 0 ∪ A.val 1) 1 1 :=
      tsum_nonneg fun x => tsum_nonneg fun y =>
        mul_nonneg (mul_nonneg (attachWeight_nonneg L _ x) (attachWeight_nonneg L _ y))
          (Auxiliary47.offDeficit_nonneg hβ _ 1 1 le_rfl le_rfl _ _)
    rw [pathUnion_two, rev_zero_two, pathWeight_two, sum_psi hβ, mul_one, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by exact hS)]
    exact (Complex.ofReal_mul _ _).symm
  · have hE : IsEmpty {A : Fin 2 → Finset Site //
        (fun j => (A j : Set Site)) ∈ cycleTuples 2 ω (cluster ω 0)} :=
      ⟨fun A => hK (by rw [← A.2.2.2]; exact (A.1 0).finite_toSet)⟩
    simp [F16.pathSum, finLift, hK, leftInt]

theorem pathDeficit_two_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hfin : rootBracket L β (fun ω K => leftInt L β ω K) ≠ ⊤) :
    pathDeficit L β 2 = (rootBracket L β (fun ω K => leftInt L β ω K)).toReal := by
  have h1 : ∀ ω, F16.pathSum L 2 (fun A => phasedPathEndDeficit L β (A 0) (A (Fin.rev 0))
      (pathUnion A) 0) ω (cluster ω 0) / (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) =
      (((leftInt L β ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞)).toReal : ℝ) : ℂ) := by
    intro ω
    rw [pathSum_two hβ ω, ENNReal.toReal_div, Complex.ofReal_div]
  have hae : AEMeasurable (fun ω => leftInt L β ω (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞)) (percolationMeasure L β) := by
    refine aemeasurable_comp_cluster (F := fun ω A => leftInt L β ω A / (A.encard : ℝ≥0∞)) hβ
      fun A => ?_
    simp only [div_eq_mul_inv]
    exact (leftInt_measurable L β _).mul_const _
  unfold pathDeficit phasedPathDeficit rootBracketComplex
  simp_rw [h1]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  unfold rootBracket at hfin ⊢
  exact integral_toReal hae (ae_lt_top' hae hfin)

/-- The rooted moment numerator of the rank-one removal measure with pivotal exponent one. -/
noncomputable def Hnum (L : ℕ) (β : ℝ≥0) (c0 : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, finLift (fun A => ∑ c ∈ A,
    ENNReal.ofReal ((pivotalDist ω 0 c : ℝ) / c0) ^ (1 : ℝ) *
      ∑' (i : {i : Site // i ∉ A}) (j : {j : Site // j ∉ A}),
        ENNReal.ofReal (interaction L i * interaction L ((j : Site) - c) *
          offDeficit L β A 1 1 i j)) (cluster ω 0) ∂percolationMeasure L β

theorem right_eq (L : ℕ) (β : ℝ≥0) {c0 : ℝ} (hc0 : 0 < c0) :
    rootBracket L β (fun ω K => finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
      ((pivotalDist ω b c).choose (2 - 1) : ℝ≥0∞) * 1 * psiE L β F b c) K) =
    ENNReal.ofReal c0 * Hnum L β c0 := by
  unfold rootBracket Hnum
  have hmeas : ∀ (F : Finset Site) (b c : Site), Measurable fun ω : Bond → Bool =>
      ((pivotalDist ω b c).choose (2 - 1) : ℝ≥0∞) * 1 * psiE L β F b c := fun F b c =>
    (((measurable_from_top (f := fun n : ℕ => ((n.choose (2 - 1) : ℕ) : ℝ≥0∞))).comp
      (Auxiliary107.pivotalDist_measurable b c)).mul measurable_const).mul measurable_const
  have hcov : ∀ (ω : Bond → Bool) (F : Finset Site) (b c z : Site),
      ((pivotalDist (shiftConfig z ω) (b + z) (c + z)).choose (2 - 1) : ℝ≥0∞) * 1 *
        psiE L β (F.image (· + z)) (b + z) (c + z) =
      ((pivotalDist ω b c).choose (2 - 1) : ℝ≥0∞) * 1 * psiE L β F b c := by
    intro ω F b c z
    rw [pivotal_shift, psiE_image]
  rw [transport L β (f := fun ω F b c => ((pivotalDist ω b c).choose (2 - 1) : ℝ≥0∞) * 1 *
    psiE L β F b c) hmeas hcov]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  by_cases hK : (cluster ω 0).Finite
  · obtain ⟨K0, hK0⟩ := hK.exists_finset_coe
    rw [← hK0, finLift_coe, finLift_coe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hpd : ((pivotalDist ω 0 c : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal c0 * ENNReal.ofReal ((pivotalDist ω 0 c : ℝ) / c0) := by
      rw [← ENNReal.ofReal_mul hc0.le, mul_div_cancel₀ _ hc0.ne', ENNReal.ofReal_natCast]
    unfold psiE
    simp only [sub_zero, ENNReal.rpow_one]
    norm_num
    rw [hpd, mul_assoc]
  · simp [finLift, hK]

end Auxiliary533
end Z6

end
