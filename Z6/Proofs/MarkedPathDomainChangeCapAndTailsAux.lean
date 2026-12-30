module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
public import Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
import all Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux2
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux3
public import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.MarkedMixedEndPairForcingBound
import all Z6.Proofs.RankOnePathDeficitLossIdentities
import Z6.Proofs.PathSwitchingCollapseIdentityAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Assembly.TwoRootAttachmentDeficitDeletionIdentity
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.ClockSeedHLePositiveClosure
import Z6.Proofs.ClockStoppedHMassBoundAux
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux
import Z6.Proofs.ClockExteriorVolumeIncreasingCapSplit
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.FlowVariables

/-! # Estimates for the marked path domain change -/

@[expose] public section
open Classical
open Classical MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Classical
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary1301
noncomputable section
open Auxiliary93 Auxiliary538 Auxiliary541
abbrev S := Finset Pt
abbrev Test := Set Pt → Set Pt → ℝ≥0∞
variable {L n : ℕ} {β : ℝ≥0}

open ENNReal

def loss (L : ℕ) (β : ℝ≥0) (F : S) (b c : Pt) (C : S) :=
  clockDeficit L β F 1 1 b c - clockDeficit L β (F ∪ C) 1 1 b c
def inc (L : ℕ) (β : ℝ≥0) (F C : S) (x y : Pt) :=
  offDeficit L β F (1 : ℕ+) (1 : ℕ+) x y - offDeficit L β (F ∪ C) (1 : ℕ+) (1 : ℕ+) x y
def Ordered (L : ℕ) (β : ℝ≥0) := ∀ F C x y, 0 ≤ inc L β F C x y

theorem loss_eq (L : ℕ) (β : ℝ≥0) (F : S) (b c : Pt) (C : S) :
    loss L β F b c C = F18.contactSum L F b c (inc L β F C) := by
  rw [loss, Auxiliary1100.clock_eq, clockDeficit]
  let f := offDeficit L β F (1 : ℕ+) (1 : ℕ+)
  let g := offDeficit L β (F ∪ C) (1 : ℕ+) (1 : ℕ+)
  have he := Auxiliary701.contactSum_add L F b c (inc L β F C) g f
    (by intros; exact (sub_add_cancel ..).symm)
  change F18.contactSum L F b c f - F18.contactSum L F b c g = _
  rw [he, add_sub_cancel_right]

theorem loss_nn (ho : Ordered L β) (F : S) (b c : Pt) (C : S) : 0 ≤ loss L β F b c C := by
  rw [loss_eq]
  exact Auxiliary701.contactSum_nonneg _ _ _ _ _ fun x y _ _ => ho F C x y

theorem discrete (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : S) (g : Set Pt → ℝ≥0∞) :
    (∫⁻ ω, ∑' C : clustersOff F ω, g C ∂percolationMeasure L β) =
      ∑' C : S, shapeProb L β F C * g C := by
  rw [← shape_lintegral L β F (fun C => g C)]
  refine lintegral_congr_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  let G (A : Set Pt) := if A.Finite then g A else 0
  refine (tsum_congr (g := fun C : clustersOff F ω => G C) (fun C =>
    (ite_eq_left (Auxiliary214.finite_of_mem_clustersOff hω C)).symm)).trans ?_
  rw [Auxiliary45.tsum_clustersOff_eq_finset F ω G (fun _ h => ite_eq_right h)]
  simp only [Set.indicator_apply, G, Finset.finite_toSet, ite_true]

def phi (L : ℕ) (β : ℝ≥0) (p : S → Prop) (F : S) (b c : Pt) :=
  ∫⁻ η, ∑' B : clustersOff F η, mergeRate L F B.val * finLift (fun C =>
    if p C then ENNReal.ofReal ((C.card : ℝ) * loss L β F b c C) else 0) B.val
    ∂percolationMeasure L β

theorem phi_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (p : S → Prop) (F : S) (b c : Pt) :
    phi L β p F b c = ∑' C, edge L β F C *
      (if p C then ENNReal.ofReal (loss L β F b c C) else 0) := by
  rw [phi, discrete hb F (fun A => mergeRate L F A * finLift _ A)]
  apply tsum_congr
  intro C
  rw [finLift_coe, edge]
  split
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]; ac_rfl
  · simp

theorem phi_shift (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : S) (b c z : Pt) :
    phi L β (fun _ => True) (F.map (Equiv.addLeft z).toEmbedding) (z+b) (z+c) =
      phi L β (fun _ => True) F b c := by
  have he : F.map (Equiv.addLeft z).toEmbedding = F.image (· + z) := by
    rw [Finset.map_eq_image]; simp [add_comm z]
  rw [he, add_comm z b, add_comm z c, phi_eq hb, phi_eq hb, ← (Auxiliary93.translate z).tsum_eq]
  exact tsum_congr fun C => by
    simp only [Auxiliary93.translate_apply, edge_shift, loss, ← Finset.image_union,
      Auxiliary631.clockDeficit_translate, ite_true]

theorem loss_le (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : S) (b c : Pt) (C : S) :
    ENNReal.ofReal (loss L β F b c C) ≤ Hm L β 2 F b c := by
  rw [Hm_eq]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ (Auxiliary635.clockDeficit_nonneg hb _ _ _))).trans
    (Auxiliary716.ofReal_clockDeficit_le hb F b c)

theorem chi_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    susceptibility L β = ENNReal.ofReal (chiReal L β) := by
  rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]

theorem phi_le (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : S) (b c : Pt) :
    phi L β (fun _ => True) F b c ≤ F.card * ENNReal.ofReal (chiReal L β) * Hm L β 2 F b c := by
  rw [phi_eq hb, ← chi_eq hb]
  refine le_trans ?_ (mul_le_mul_left (edge_row_le hL β F) _)
  rw [← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun C => mul_le_mul_right (by rw [ite_eq_left trivial]; exact loss_le hb F b c C) _

abbrev Seed := Ω → Pt → Pt → Prop

def good (L : ℕ) (β : ℝ≥0) (α : ℝ) : Seed :=
  fun ω b c => (pivotalDist ω b c : ℝ) ≤ flowLambda L β ^ (-α) * clockScale L β

def small (L : ℕ) (β : ℝ≥0) (γ : ℝ) (A : S) : Prop :=
  (A.card : ℝ) ≤ flowLambda L β ^ (-γ) * zetaReal L β

def collapse (L : ℕ) (β : ℝ≥0) (n : ℕ) (seed : Seed) (exterior : S → Prop) :=
  rootBracket L β fun ω => finLift fun F =>
    ∑ b ∈ F, ∑ c ∈ F,
      if seed ω b c then ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
        ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * phi L β exterior F b c
      else 0

abbrev pair := Auxiliary1304.pair

def Y (L : ℕ) (β : ℝ≥0) (A C : Set Pt) :=
  mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)

def Z (L : ℕ) (β : ℝ≥0) (A : Set Pt) : ℝ≥0∞ :=
  (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)

def pairTest (L : ℕ) (β : ℝ≥0) : Test := fun A C =>
  Y L β A C * finLift (fun F => finLift (fun B => ENNReal.ofReal (contactLoss L β 1 F B)) C) A

abbrev pathTest (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (ω : Ω) (F : Set Pt) :=
  ∑' A : {A : Fin n → S // (fun j => (A j : Set Pt)) ∈ cycleTuples n ω F},
    pathWeight L A.val *
      ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), phi L β (fun _ => True) (pathUnion A.val) b c

def actual (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (i : Fin n) :=
  rootBracket L β fun ω => finLift fun F =>
    ∑' A : {A : Fin n → S // (fun j => (A j : Set Pt)) ∈ cycleTuples n ω F},
      let U := pathUnion A.val
      pathWeight L A.val *
        ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
          ∫⁻ η, ∑' B : clustersOff U η, mergeRate L (A.val i) B.val *
            finLift (fun C => ENNReal.ofReal ((C.card : ℝ) * loss L β U b c C)) B.val
            ∂percolationMeasure L β

theorem actual_le_path (hb : (β : ℝ≥0∞) < criticalIntensity L)
    [NeZero n] (i : Fin n) : actual L β n i ≤ rootBracket L β (pathTest L β n) := by
  unfold actual rootBracket
  apply lintegral_mono_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  obtain ⟨F, hF⟩ := (hω 0).exists_finset_coe
  rw [← hF, finLift_coe]
  refine ENNReal.div_le_div_right (tsum_le_tsum fun A => mul_le_mul_right
    (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
      lintegral_mono fun η => tsum_le_tsum fun B => ?_) _) _
  simp only [ite_true]
  have hi : (A.val i : Set Pt) ⊆ (pathUnion A.val : Set Pt) := Auxiliary556.included A.val i
  apply mul_le_mul_left
  unfold mergeRate
  exact tsum_mono_subtype (fun a : Pt => ∑' b : B.val, ENNReal.ofReal (interaction L (b.val - a))) hi

theorem collapse_all (p : S → Prop) :
    collapse L β n (fun _ _ _ => True) p = ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
      rootBracket L β (fun ω => finLift fun F => ∑ b ∈ F, ∑ c ∈ F,
        ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * phi L β p F b c) := by
  unfold collapse rootBracket
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  rw [← mul_div_assoc]
  congr 1
  simp only [finLift]
  split <;> simp [Finset.mul_sum, mul_assoc]

private def density (L : ℕ) (β : ℝ≥0) (n : ℕ) (seed : Seed) (p : S → Prop)
    (F : S) (ω : Ω) :=
  (∑ b ∈ F, ∑ c ∈ F, if seed ω b c then
    ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
      ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * phi L β p F b c else 0) / F.card

private theorem collapse_density (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (seed : Seed) (p : S → Prop) :
    collapse L β n seed p =
      ∫⁻ ω, ∑' F : S, {η : Ω | cluster η 0 = (F : Set Pt)}.indicator
        (density L β n seed p F) ω ∂percolationMeasure L β := by
  let Ψ (ω : Ω) (A : Set Pt) := (finLift (fun F =>
    ∑ b ∈ F, ∑ c ∈ F, if seed ω b c then ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
      ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * phi L β p F b c else 0) A) /
      (A.encard : ℝ≥0∞)
  exact lintegral_congr_ae (Auxiliary538.ae_eq_tsum_indicator_of_finite hb Ψ (density L β n seed p)
    (fun ω F _ _ => by simp [Ψ, density, finLift_coe]))

private theorem good_meas (α : ℝ) (b c : Pt) :
    MeasurableSet {ω : Ω | good L β α ω b c} :=
  (Set.to_countable {d : ℕ | (d : ℝ) ≤ flowLambda L β ^ (-α) * clockScale L β}).measurableSet.preimage
    (Auxiliary107.pivotalDist_measurable b c)

private theorem density_meas (seed : Seed) (hs : ∀ b c, MeasurableSet {ω | seed ω b c})
    (p : S → Prop) (F : S) : Measurable (density L β n seed p F) := by
  unfold density
  refine (Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun c _ => ?_).div_const _
  exact Measurable.ite (hs b c) ((measurable_const.mul
    ((measurable_of_countable (fun k : ℕ => (k.choose (n - 1) : ℝ≥0∞))).comp
      (Auxiliary107.pivotalDist_measurable b c))).mul_const _) measurable_const

private theorem phi_add (hb : (β : ℝ≥0∞) < criticalIntensity L) (p : S → Prop)
    (F : S) (b c : Pt) :
    phi L β (fun _ => True) F b c = phi L β p F b c + phi L β (fun A => ¬ p A) F b c := by
  rw [phi_eq hb, phi_eq hb, phi_eq hb, ← tsum_add]
  exact tsum_congr fun C => by by_cases h : p C <;> simp [h]

theorem collapse_split (hb : (β : ℝ≥0∞) < criticalIntensity L) (α : ℝ) (p : S → Prop) :
    collapse L β n (fun _ _ _ => True) (fun _ => True) =
      collapse L β n (good L β α) p +
        collapse L β n (good L β α) (fun A => ¬ p A) +
        collapse L β n (fun ω b c => ¬ good L β α ω b c) (fun _ => True) := by
  simp only [collapse_density hb]
  have hm (p : S → Prop) : Measurable fun ω => ∑' F : S,
      {η : Ω | cluster η 0 = (F : Set Pt)}.indicator (density L β n (good L β α) p F) ω :=
    Measurable.tsum fun F => (density_meas _ (good_meas α) p F).indicator (measurableSet_cluster_eq 0 _)
  have hm' : Measurable fun ω => (∑' F : S, {η : Ω | cluster η 0 = (F : Set Pt)}.indicator
      (density L β n (good L β α) p F) ω) + ∑' F : S,
      {η : Ω | cluster η 0 = (F : Set Pt)}.indicator
        (density L β n (good L β α) (fun A => ¬ p A) F) ω := (hm p).add (hm _)
  rw [← lintegral_add_left (hm p), ← lintegral_add_left hm']
  refine lintegral_congr fun ω => ?_
  rw [← tsum_add, ← tsum_add]
  refine tsum_congr fun F => ?_
  by_cases h : cluster ω 0 = (F : Set Pt)
  · simp only [Set.indicator_of_mem (show ω ∈ {η : Ω | cluster η 0 = (F : Set Pt)} from h),
      density, ← ENNReal.add_div, ← Finset.sum_add_distrib]
    refine congrArg (· / (F.card : ℝ≥0∞)) (Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_)
    by_cases hs : good L β α ω b c
    · simp only [hs, ite_true, not_true_eq_false, ite_false, add_zero]
      rw [phi_add hb p, mul_add]
    · simp [hs]
  · simp [h]

theorem collapse_cap (p : S → Prop) (α : ℝ) :
    collapse L β n (good L β α) p = Auxiliary1304.cap L β n α (phi L β p) := by
  unfold collapse Auxiliary1304.cap
  congr 1
  funext ω A
  congr 1
  funext F
  simp only [Finset.mul_sum, good]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
    by_cases h : (pivotalDist ω b c : ℝ) ≤ flowLambda L β ^ (-α) * clockScale L β
    · simp [h, mul_assoc]
    · simp [h]

private noncomputable def tailSum (L : ℕ) (β : ℝ≥0) (α : ℝ) (j : ℕ)
    (f : S → Pt → Pt → ℝ≥0∞) :=
  rootBracket L β (fun ω => finLift fun F =>
    ENNReal.ofReal (switchingFactor L β ^ j) * ∑ b ∈ F, ∑ c ∈ F,
      if flowLambda L β ^ (-α) * clockScale L β < (pivotalDist ω b c : ℝ) then
        ((pivotalDist ω b c).choose j : ℝ≥0∞) * f F b c else 0)

private theorem collapse_tail (α : ℝ) :
    collapse L β n (fun ω b c => ¬ good L β α ω b c) (fun _ => True) =
      tailSum L β α (n-1) (phi L β (fun _ => True)) := by
  unfold collapse tailSum
  congr 1
  funext ω A
  congr 1
  funext F
  simp only [Finset.mul_sum, good, not_le]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
    by_cases h : flowLambda L β ^ (-α) * clockScale L β < (pivotalDist ω b c : ℝ)
    · simp [h, mul_assoc]
    · simp [h]

private noncomputable def cutoff (L : ℕ) (β : ℝ≥0) (α : ℝ) (j m d : ℕ) :=
  if flowLambda L β ^ (-α) * clockScale L β < (d : ℝ) then
    ENNReal.ofReal (1 + (m : ℝ) / zetaReal L β) *
      (ENNReal.ofReal (switchingFactor L β ^ j) * (d.choose j : ℝ≥0∞))
  else 0

private noncomputable def scale (L : ℕ) (β : ℝ≥0) (α : ℝ) (s j : ℕ) :=
  (flowG L β * chiReal L β) ^ j * flowLambda L β ^ (((s + 2 : ℕ) : ℝ) * α)

noncomputable def poly (L : ℕ) (β : ℝ≥0) (s j : ℕ) (ω : Ω) (A F : Set Pt)
    (b c : Pt) := Auxiliary530.gfull L β 2 0 (s+j+1) (s+j+2) ω A F b c

noncomputable def contacts (L : ℕ) (β : ℝ≥0) (s j : ℕ) (ω : Ω) (A F : Set Pt) :=
  ∑' (_ : A) (_ : F) (x : Fin 2 → A) (y : Fin 2 → F),
    (∏ i, ENNReal.ofReal (interaction L ((y i).val - (x i).val))) *
      poly L β s j ω A F (y 0) (y 1)

noncomputable def pivotalRaw (L : ℕ) (β : ℝ≥0) (s j : ℕ) :=
  rootBracket L β (fun ω A => ∑' F : {F : Set Pt // F ∈ clusters ω ∧ F ≠ A},
    contacts L β s j ω A F)

private theorem cutoff_le (hg : 0 < flowG L β) (hc : 0 < chiReal L β)
    (hz : 0 < zetaReal L β) (hl : 0 < flowLambda L β) (ha : 0 < switchingFactor L β)
    (α : ℝ) (s j : ℕ) (ω : Ω) {A F : Set Pt} (hA : A.Finite) (hF : F.Finite)
    (hne : F.Nonempty) (b c : Pt) :
    W (zetaReal L β) A * (ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β F) *
      finLift (fun S => test (cutoff L β α j) ω S b c) F) ≤
        ENNReal.ofReal (scale L β α s j) * poly L β s j ω A F b c := by
  obtain ⟨U,rfl⟩ := hF.exists_finset_coe
  have hV : normalizedVolume L β U = (U.card : ℝ) / zetaReal L β := by
    simp [normalizedVolume]
  have hn : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.coe_nonempty.mp hne)
  have hu : 0 < normalizedVolume L β U := hV.symm ▸ div_pos hn hz
  have hN : 0 < clockScale L β := div_pos (mul_pos hg hc) ha
  have hZ : 0 ≤ normalizedVolume L β A := div_nonneg ENNReal.toReal_nonneg hz.le
  have hw : W (zetaReal L β) A = ENNReal.ofReal (1 + normalizedVolume L β A) := by
    rw [W, ENNReal.ofReal_add zero_le_one hZ, ENNReal.ofReal_one, normalizedVolume,
      ENNReal.ofReal_div_of_pos hz, ENNReal.ofReal_toReal (by exact_mod_cast hA.encard_lt_top.ne),
      div_eq_mul_inv]
  let d := pivotalDist ω b c
  rw [finLift_coe, test, cutoff]
  split
  next ht =>
    have hB := mul_pos hg hc
    have he : switchingFactor L β = flowG L β * chiReal L β / clockScale L β := by
      unfold clockScale; field_simp
    have h := scalar_tail hl hu hZ (Nat.cast_nonneg d) hB hN s j (α := α) ht
    rw [← he] at h
    have hd : (d.choose j : ℝ≥0∞) ≤ ENNReal.ofReal ((d : ℝ) ^ j) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
      exact_mod_cast Nat.choose_le_pow d j
    rw [hw, ← hV]
    refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hd _) _) _) _).trans ?_
    unfold scale poly Auxiliary530.gfull
    simp only [pow_zero, mul_one]
    rw [← ENNReal.ofReal_mul (pow_nonneg ha.le j),
      ← ENNReal.ofReal_mul (show 0 ≤ 1 + normalizedVolume L β U by positivity),
      ← ENNReal.ofReal_mul (div_nonneg hZ hu.le),
      ← ENNReal.ofReal_mul (show 0 ≤ 1 + normalizedVolume L β A by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h
  · simp

private theorem contacts_le (hg : 0 < flowG L β) (hc : 0 < chiReal L β)
    (hz : 0 < zetaReal L β) (hl : 0 < flowLambda L β) (ha : 0 < switchingFactor L β)
    (α : ℝ) (s j : ℕ) (ω : Ω) {A F : Set Pt} (hA : A.Finite) (ha' : A.Nonempty)
    (hF : F.Finite) (hne : F.Nonempty) :
    weighted L β (cutoff L β α j) ω A F ≤ ENNReal.ofReal (scale L β α s j) *
      contacts L β s j ω A F := by
  rw [weighted, ← term_eq L β hz _ _ ω A hA ha' F hF hne, contacts]
  simp only [← ENNReal.tsum_mul_left, id_eq]
  refine tsum_le_tsum fun _ => tsum_le_tsum fun _ => tsum_le_tsum fun _ => tsum_le_tsum fun y => ?_
  rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (scale ..))]
  exact mul_le_mul_right (cutoff_le hg hc hz hl ha α s j ω hA hF hne (y 0) (y 1)) _

private noncomputable def master (L : ℕ) (β : ℝ≥0) (α : ℝ) (j : ℕ) :=
  rootBracket L β (fun ω => finLift fun F =>
    ∑ b ∈ F, ∑ c ∈ F, test (cutoff L β α j) ω F b c * hwgt L β F b c)

private theorem master_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hc : 0 < chiReal L β) (hz : 0 < zetaReal L β)
    (hl : 0 < flowLambda L β) (ha : 0 < switchingFactor L β) (α : ℝ) (s j : ℕ) :
    master L β α j ≤ ENNReal.ofReal (scale L β α s j) * pivotalRaw L β s j := by
  rw [master, transport hβ, pivotalRaw, rootBracket, rootBracket,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_all_cluster_finite hβ] with ω hω
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  refine ENNReal.div_le_div_right (tsum_le_tsum fun F => ?_) _
  obtain ⟨x,hx⟩ := F.property.1
  exact contacts_le hg hc hz hl ha α s j ω (hω 0) ⟨0, mem_cluster_self ..⟩ (hx ▸ hω x)
    ⟨x, hx ▸ mem_cluster_self ω x⟩

private theorem tail_le (L : ℕ) (β : ℝ≥0) (α : ℝ) (j : ℕ) (a : ℝ)
    (f : Finset Pt → Pt → Pt → ℝ≥0∞)
    (hf : ∀ (F : Finset Pt) (b c : Pt), f F b c ≤ ENNReal.ofReal a *
      (ENNReal.ofReal (1 + (F.card : ℝ) / zetaReal L β) * hwgt L β F b c)) :
    tailSum L β α j f ≤ ENNReal.ofReal a * master L β α j := by
  rw [tailSum, master, rootBracket, rootBracket,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  unfold finLift
  split
  · simp only [Finset.mul_sum, test, cutoff]
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    split
    · exact (mul_le_mul_right (mul_le_mul_right (hf _ b c) _) _).trans (le_of_eq (by ac_rfl))
    · simp
  · simp

private theorem pivotal_normalize {G χ l D P C r α : ℝ} (hg : 0 < G) (hc : 0 < χ)
    (hl : 0 < l) (hd : 0 < D) (hp : 0 < P) (hC : D * P ≤ C) (hr : 0 < r)
    (n : ℕ) [NeZero n] (s : ℕ) :
    ENNReal.ofReal (D * χ * r) *
      (ENNReal.ofReal ((G * χ) ^ (n - 1) * l ^ (((s+2 : ℕ) : ℝ) * α)) *
      (ENNReal.ofReal (P * l ^ (1 - (1 / 2 : ℝ))) * ENNReal.ofReal (G ^ 2 * χ ^ 3))) ≤
    ENNReal.ofReal (C * (G ^ (n + 2) * χ ^ (n + 3)) * G⁻¹ *
      l ^ (((s+2 : ℕ) : ℝ) * α + (1 / 2 : ℝ)) * r) := by
  rw [← ENNReal.ofReal_mul (show 0 ≤ P * l ^ (1 - (1/2 : ℝ)) by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ (G * χ) ^ (n - 1) * l ^ (((s+2 : ℕ) : ℝ) * α) by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (b := D * P * (G ^ (n + 2) * χ ^ (n + 3)) * G⁻¹ *
      l ^ (((s+2 : ℕ) : ℝ) * α + (1 / 2 : ℝ)) * r) (le_of_eq ?_) (by gcongr)
  rw [Real.rpow_add hl, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show n + 2 = (n-1) + 3 by have := NeZero.pos n; omega,
    show n + 3 = (n-1) + 4 by have := NeZero.pos n; omega, pow_add, pow_add, mul_pow]
  field_simp

private noncomputable def targetBound (L : ℕ) (β : ℝ≥0) (n s : ℕ) (α C : ℝ) :=
  C * (flowG L β ^ (n+2) * chiReal L β ^ (n+3)) * (flowG L β)⁻¹ *
    flowLambda L β ^ (((s+2 : ℕ) : ℝ) * α + (1/2 : ℝ))

private theorem bound_all (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hc : 0 < chiReal L β) (hz : 0 < zetaReal L β)
    (hl : 0 < flowLambda L β) (ha : 0 < switchingFactor L β)
    (n : ℕ) [NeZero n] (α : ℝ) (s : ℕ) {D P C : ℝ}
    (hd : 0 < D) (hp : 0 < P) (hC : D * P ≤ C)
    (hpoly : pivotalRaw L β s (n-1) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ≤
      ENNReal.ofReal (P * flowLambda L β ^ (1 - (1 / 2 : ℝ))))
    (r : ℝ) (hr : 0 < r) (f : Finset Pt → Pt → Pt → ℝ≥0∞)
    (hf : ∀ (F : Finset Pt) (b c : Pt), f F b c ≤ ENNReal.ofReal (D * chiReal L β * r) *
      (ENNReal.ofReal (1 + (F.card : ℝ) / zetaReal L β) * hwgt L β F b c)) :
    tailSum L β α (n-1) f ≤ ENNReal.ofReal (targetBound L β n s α C * r) := by
  have hraw := (ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).mp hpoly
  exact (tail_le L β α (n-1) _ f hf).trans
    ((mul_le_mul_right ((master_le hβ hg hc hz hl ha α s (n-1)).trans
      (mul_le_mul_right hraw _)) _).trans (pivotal_normalize hg hc hl hd hp hC hr n s))

theorem switch_le (α : ℝ) (ha : 0 < switchingFactor L β) :
    Auxiliary1304.Switch L β n α := by
  intro ω b c _ hp
  have he : switchingFactor L β * clockScale L β = flowG L β * chiReal L β := by
    unfold clockScale
    rw [mul_comm, div_mul_cancel₀ _ ha.ne']
  have h : switchingFactor L β * (pivotalDist ω b c : ℝ) ≤
      flowG L β * chiReal L β * flowLambda L β ^ (-α) := by
    refine (mul_le_mul_of_nonneg_left hp ha.le).trans_eq ?_
    rw [mul_left_comm, he, mul_comm]
  refine (mul_le_mul_of_nonneg_left (show ((pivotalDist ω b c).choose (n-1) : ℝ) ≤
    (pivotalDist ω b c : ℝ) ^ (n-1) by exact_mod_cast Nat.choose_le_pow ..)
      (pow_nonneg ha.le _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h _

private theorem phi_sum (hb : (β : ℝ≥0∞) < criticalIntensity L) (p : S → Prop) (F : S) :
    (∑ b ∈ F, ∑ c ∈ F, phi L β p F b c) =
      ∑' B, edge L β F B * if p B then ∑ b ∈ F, ∑ c ∈ F, ENNReal.ofReal (loss L β F b c B) else 0 := by
  simp only [phi_eq hb, ← Auxiliary271.tsum_fsum]
  refine tsum_congr fun B => ?_
  by_cases h : p B <;> simp [h, Finset.mul_sum]

private theorem off_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : S) (f : S → ℝ≥0∞) :
    Auxiliary1100.off L β F f = ∑' B : S, shapeProb L β F B * mergeRate L F B * f B := by
  rw [Auxiliary1100.off, discrete hb F (fun A => mergeRate L F A * finLift f A)]
  exact tsum_congr fun B => by rw [finLift_coe, mul_assoc]

private theorem row_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : S) (f : Test) :
    Auxiliary1304.row L β f F = ∑' B, edge L β F B * f F B := by
  rw [Auxiliary1304.row, discrete hb F (fun A => (A.encard : ℝ≥0∞) * mergeRate L F A * f F A)]
  exact tsum_congr fun B => by
    simp only [edge, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, mul_assoc]

private def weightedLoss (L : ℕ) (β : ℝ≥0) (F C : S) :=
  ∑' x, ∑' y, attachWeight L F x * attachWeight L F y * inc L β F C x y

private theorem weighted_nn (ho : Ordered L β) (F C : S) : 0 ≤ weightedLoss L β F C := by
  exact tsum_nonneg fun x => tsum_nonneg fun y => mul_nonneg
    (mul_nonneg (attachWeight_nonneg ..) (attachWeight_nonneg ..)) (ho F C x y)

private theorem weighted_le (ho : Ordered L β) (F C : S) :
    (∑ b ∈ F, ∑ c ∈ F, ENNReal.ofReal (loss L β F b c C)) ≤
      ENNReal.ofReal (weightedLoss L β F C) := by
  have hn (x y : Pt) : 0 ≤ attachWeight L F x * attachWeight L F y * inc L β F C x y :=
    mul_nonneg (mul_nonneg (attachWeight_nonneg ..) (attachWeight_nonneg ..)) (ho F C x y)
  refine le_trans (b := Auxiliary1100.contracted L F (fun x y => ENNReal.ofReal (inc L β F C x y))) ?_ (le_of_eq ?_)
  · refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    rw [loss_eq, ← Real.eNorm_of_nonneg (Auxiliary701.contactSum_nonneg L F b c _ fun x y _ _ => ho F C x y)]
    exact Auxiliary1100.ct_le F b c _ _ fun x y => le_of_eq (Real.eNorm_of_nonneg (ho F C x y))
  · rw [Auxiliary1100.contract, weightedLoss]
    have hs := (Auxiliary271.B_facts L β F 1 1 C).2
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x => tsum_nonneg (hn x)) hs.2]
    simp_rw [ENNReal.ofReal_tsum_of_nonneg (hn _) (hs.1 _),
      ENNReal.ofReal_mul (mul_nonneg (attachWeight_nonneg ..) (attachWeight_nonneg ..)),
      ENNReal.ofReal_mul (attachWeight_nonneg ..)]
    have hz (x y : Pt) (h : x ∈ F ∨ y ∈ F) : inc L β F C x y = 0 := by
      unfold inc
      simp only [show ((1 : ℕ+) : ℕ) = 1 from rfl,
        Auxiliary555.offDeficit_eq_zero one_ne_zero one_ne_zero h,
        Auxiliary555.offDeficit_eq_zero one_ne_zero one_ne_zero
          (h.imp (Finset.mem_union_left _) (Finset.mem_union_left _)), sub_zero]
    have hy (x : Pt) : (∑' y : Auxiliary1100.Out F, Auxiliary1100.J L F x * Auxiliary1100.J L F y *
        ENNReal.ofReal (inc L β F C x y)) =
        ∑' y, Auxiliary1100.J L F x * Auxiliary1100.J L F y * ENNReal.ofReal (inc L β F C x y) :=
      tsum_subtype_eq_of_support_subset (s := {y | y ∉ F}) (f := fun y : Pt =>
        Auxiliary1100.J L F x * Auxiliary1100.J L F y * ENNReal.ofReal (inc L β F C x y))
        (fun y hy hy' => hy (by simp [hz x y (.inr hy')]))
    simp_rw [hy]
    exact tsum_subtype_eq_of_support_subset (s := {x | x ∉ F}) (f := fun x : Pt =>
      ∑' y : Pt, Auxiliary1100.J L F x * Auxiliary1100.J L F y * ENNReal.ofReal (inc L β F C x y))
      (fun x hx hx' => hx (by simp [fun y => hz x y (.inl hx')]))

private theorem integrated_loss (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (ho : Ordered L β) (F : S) :
    Auxiliary1100.off L β F (fun B => ENNReal.ofReal (weightedLoss L β F B)) ≤
      Auxiliary1100.off L β F (fun B => 2 * mergeRate L F B * B.card *
        ENNReal.ofReal (contactLossNum L β 1 F B)) := by
  obtain ⟨hs, _, hi, hd, _, he⟩ :=
    two_root_attachment_deficit_deletion_identity hL hb F 1 1 le_rfl le_rfl
  let f (ω : Ω) := ∑' C : clustersOff F ω, (mergeRate L F C).toReal * finLift (weightedLoss L β F) C
  have hn : ∀ (ω : Ω) (C : clustersOff F ω), 0 ≤
      (mergeRate L F C).toReal * finLift (weightedLoss L β F) C :=
    fun ω C => mul_nonneg ENNReal.toReal_nonneg (by
      unfold finLift
      split
      · exact weighted_nn ho _ _
      · exact le_rfl)
  have hI : Auxiliary1100.off L β F (fun B => ENNReal.ofReal (weightedLoss L β F B)) =
      ENNReal.ofReal (∫ ω, f ω ∂percolationMeasure L β) := by
    rw [ofReal_integral_eq_lintegral_ofReal (show Integrable f _ from hi) (ae_of_all _ fun ω => tsum_nonneg (hn ω))]
    apply lintegral_congr_ae
    filter_upwards [hs, Auxiliary45.ae_all_clusters_finite hb] with ω hs' hf
    simp only [f]
    rw [ENNReal.ofReal_tsum_of_nonneg (hn ω) hs']
    refine tsum_congr fun C => ?_
    obtain ⟨B, hB⟩ := (Auxiliary214.finite_of_mem_clustersOff hf C).exists_finset_coe
    rw [← hB, finLift_coe, finLift_coe, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((Auxiliary243.mergeRate_le_card hL F B).trans_lt (ENNReal.natCast_lt_top _)).ne]
  rw [hI]
  refine (ENNReal.ofReal_le_ofReal (show (∫ ω, f ω ∂percolationMeasure L β) ≤ _ from
    he.trans_le (sub_le_self _ ENNReal.toReal_nonneg))).trans_eq ?_
  rw [ENNReal.ofReal_toReal hd.ne]
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hf
  refine tsum_congr fun C => ?_
  obtain ⟨B, hB⟩ := (Auxiliary214.finite_of_mem_clustersOff hf C).exists_finset_coe
  simp only [← hB, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, pow_one,
    Auxiliary274.ell_eq hL hb 1 one_ne_zero]
  ring

theorem cap_estimate (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (ho : Ordered L β) (hg : 0 < flowG L β * chiReal L β)
    (γ : ℝ) :
    Auxiliary1304.Estimate L β 2 (flowLambda L β ^ (-γ) * zetaReal L β)
      (phi L β (small L β γ)) (pairTest L β) := by
  intro F hF
  let z := flowLambda L β ^ (-γ) * zetaReal L β
  have hw : 0 < flowG L β * chiReal L β * F.card := mul_pos hg (by exact_mod_cast hF.card_pos)
  rw [phi_sum hb, row_eq hb]
  refine le_trans (b := ENNReal.ofReal z * Auxiliary1100.off L β F
    (fun B => ENNReal.ofReal (weightedLoss L β F B))) ?_ ?_
  · rw [off_eq hb, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun B => ?_
    by_cases h : small L β γ B
    · rw [ite_eq_left h, edge]
      have hc : (B.card : ℝ≥0∞) ≤ ENNReal.ofReal z := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal h
      exact (mul_le_mul' (mul_le_mul_right (mul_le_mul_left hc _) _) (weighted_le ho F B)).trans_eq
        (by ac_rfl)
    · simp [h]
  refine (mul_le_mul_right (integrated_loss hL hb ho F) _).trans_eq ?_
  rw [off_eq hb]
  simp only [← ENNReal.tsum_mul_left, edge]
  refine tsum_congr fun B => ?_
  have hnum : ENNReal.ofReal (contactLossNum L β 1 F B) =
      ENNReal.ofReal (flowG L β * chiReal L β) * F.card * ENNReal.ofReal (contactLoss L β 1 F B) := by
    rw [contactLoss, show (1 : ℕ) - 1 = 0 by decide, pow_zero, mul_one, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_mul hw.le, mul_div_cancel₀ _ hw.ne']
  rw [hnum, pairTest, finLift_coe, finLift_coe, Y, Auxiliary1304.gx,
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hg.le]
  rw [sq]
  generalize hm : ENNReal.ofReal (flowG L β * chiReal L β) = u
  have h0 : u ≠ 0 := hm ▸ (ENNReal.ofReal_pos.mpr hg).ne'
  have ht : u ≠ ⊤ := hm ▸ ENNReal.ofReal_ne_top
  calc
    _ = 2 * ENNReal.ofReal z * u * F.card * shapeProb L β F B * B.card *
        mergeRate L F B * ENNReal.ofReal (contactLoss L β 1 F B) * mergeRate L F B := by ring
    _ = 2 * ENNReal.ofReal z * u * F.card * shapeProb L β F B * B.card *
        mergeRate L F B * ENNReal.ofReal (contactLoss L β 1 F B) *
          ((mergeRate L F B / u) * u) := by rw [ENNReal.div_mul_cancel h0 ht]
    _ = _ := by unfold z; ring

private theorem sum_Hm (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β * chiReal L β) (hz : 0 < zetaReal L β) (F : S) :
    (∑ b ∈ F, ∑ c ∈ F, Hm L β 2 F b c) =
      ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β) *
        Auxiliary1304.row L β (fun A B => Y L β A B * Z L β B) F := by
  have hs (B : Set Pt) : (∑ b ∈ F, jmass L B b) = mergeRate L F B := by
    rw [mergeRate, tsum_fintype]
    change _ = ∑ b ∈ F.attach, ∑' x : B, ENNReal.ofReal (interaction L (x.val - b.val))
    rw [Finset.sum_attach F (fun b : Pt => ∑' x : B, ENNReal.ofReal (interaction L (x.val - b)))]
    exact Finset.sum_congr rfl fun b _ => tsum_congr fun x => by
      rw [← Bridge.interaction_neg L (b - x.val), neg_sub]
  have hh (b c : Pt) : Hm L β 2 F b c =
      ∑' B : S, shapeProb L β F B * (((B : Set Pt).encard : ℝ≥0∞)^2 * jmass L B b * jmass L B c) :=
    discrete hb F (fun B => (B.encard : ℝ≥0∞)^2 * jmass L B b * jmass L B c)
  simp only [hh, ← Auxiliary271.tsum_fsum, row_eq hb, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun B => ?_
  let a := ENNReal.ofReal (flowG L β * chiReal L β)
  let z := ENNReal.ofReal (zetaReal L β)
  let w := mergeRate L F B
  let b := (B.card : ℝ≥0∞)
  have he : (∑ x ∈ F, ∑ y ∈ F, shapeProb L β F B * (b ^ 2 * jmass L B x * jmass L B y)) =
      shapeProb L β F B * b ^ 2 * (∑ x ∈ F, jmass L B x) * (∑ y ∈ F, jmass L B y) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [Y, Z, edge, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  rw [he, hs, ENNReal.ofReal_mul hg.le]
  change _ = (a * z) * (shapeProb L β F B * (b * w) * ((w / a) * (b / z)))
  calc
    _ = shapeProb L β F B * b ^ 2 * w ^ 2 := by ring
    _ = shapeProb L β F B * b * w * ((w / a) * a) * ((b / z) * z) := by
      rw [ENNReal.div_mul_cancel (by positivity : a ≠ 0) ENNReal.ofReal_ne_top,
        ENNReal.div_mul_cancel (by positivity : z ≠ 0) ENNReal.ofReal_ne_top]
      ring
    _ = _ := by ring

def markTest (L : ℕ) (β : ℝ≥0) (r : ℕ) : Test :=
  fun A B => Z L β B ^ r + (Y L β A B ^ (4 : ℕ) + Z L β B ^ (4 : ℕ))

private theorem mark_weight {l ζ γ p : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1)
    (hz : 0 < ζ) (r : ℕ) (hr : 2 * p ≤ r * γ) (B : S) :
    (if ¬ (B.card : ℝ) ≤ l ^ (-γ) * ζ then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (l ^ p) ^ 2 * ((B.card : ℝ≥0∞) / ENNReal.ofReal ζ) ^ r := by
  split
  · rename_i h
    have hB : l ^ (-γ) ≤ (B.card : ℝ) / ζ := (le_div_iff₀ hz).mpr (le_of_not_ge h)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hz,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.rpow_mul_natCast hl.le p 2]
    calc
      1 = l ^ ((r : ℝ) * γ) * (l ^ (-γ)) ^ r := by
        rw [← Real.rpow_mul_natCast hl.le, show -γ * (r : ℝ) = -(r * γ) by ring,
          ← Real.rpow_add hl, add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hl hl₁ (by simpa [mul_comm] using hr))
        (pow_le_pow_left₀ (by positivity) hB r) (by positivity) (by positivity)
  · exact zero_le

private theorem weighted_product {ι : Type*} (w f g u v : ι → ℝ≥0∞)
    {k : ℝ≥0∞} (hk : k ≠ 0) (hkt : k ≠ ⊤)
    (hf : ∀ i, f i ^ 2 ≤ k ^ 2 * u i) (hg : ∀ i, g i ^ 2 ≤ v i) :
    (∑' i, w i * f i) * (∑' i, w i * g i) ≤
      k * (∑' i, w i) * (∑' i, w i * (u i + v i)) := by
  let A := ∑' i, w i * f i
  let B := ∑' i, w i * g i
  let W := ∑' i, w i
  have ha : A ^ 2 ≤ W * (k ^ 2 * ∑' i, w i * u i) := by
    refine (weighted_schwarz w f).trans (mul_le_mul_right ?_ _)
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i => (mul_le_mul_right (hf i) _).trans_eq (by ac_rfl)
  have hb : B ^ 2 ≤ W * ∑' i, w i * v i :=
    (weighted_schwarz w g).trans (mul_le_mul_right (tsum_le_tsum fun i => mul_le_mul_right (hg i) _) _)
  have hb' : (k * B) ^ 2 ≤ k ^ 2 * (W * ∑' i, w i * v i) := by
    rw [mul_pow]
    exact mul_le_mul_right hb _
  have h := (norm_prod_le A (k * B)).trans (add_le_add ha hb')
  have he : W * (k ^ 2 * ∑' i, w i * u i) + k ^ 2 * (W * ∑' i, w i * v i) =
      (k * (W * ∑' i, w i * (u i + v i))) * k := by
    simp only [mul_add, tsum_add]
    ring
  rw [he, ← mul_assoc A, mul_right_comm A] at h
  have hh := (ENNReal.div_le_iff hk hkt).mpr h
  simpa only [ENNReal.mul_div_cancel_right hk hkt, ← mul_assoc] using hh

theorem mark_estimate (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hc : 0 < chiReal L β)
    (hz : 0 < zetaReal L β) (hl : 0 < flowLambda L β) (hl₁ : flowLambda L β ≤ 1)
    (γ p : ℝ) (r : ℕ) (hr : 2 * p ≤ r * γ) :
    Auxiliary1304.Estimate L β (ENNReal.ofReal (flowLambda L β ^ p / flowG L β)) (zetaReal L β)
      (phi L β (fun B => ¬ small L β γ B)) (markTest L β r) := by
  intro F _
  let w := edge L β F
  let f (B : S) := if ¬ small L β γ B then (1 : ℝ≥0∞) else 0
  let g (B : S) := Y L β F B * Z L β B
  let k := ENNReal.ofReal (flowLambda L β ^ p)
  have hw := edge_row_le hL β F
  rw [chi_eq hb] at hw
  have hrow : (∑' B, w B * f B) * (∑' B, w B * g B) ≤
      k * (F.card * ENNReal.ofReal (chiReal L β)) * Auxiliary1304.row L β (markTest L β r) F := by
    rw [row_eq hb]
    refine (weighted_product w f g (fun B => Z L β B ^ r)
      (fun B => Y L β F B ^ (4 : ℕ) + Z L β B ^ (4 : ℕ)) (by positivity) ENNReal.ofReal_ne_top
      (fun B => ?_) (fun B => ?_)).trans (mul_le_mul_left (mul_le_mul_right hw _) _)
    · have h := mark_weight hl hl₁ hz r hr B
      have hf : f B ^ 2 = f B := by by_cases hb' : ¬ small L β γ B <;> simp [f, hb']
      rw [hf]
      rw [show Z L β B = (B.card : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β) by
        simp [Z, Set.encard_coe_eq_coe_finsetCard]]
      exact h
    · unfold g
      rw [mul_pow]
      simpa only [← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using
        norm_prod_le (Y L β F B ^ (2 : ℕ)) (Z L β B ^ (2 : ℕ))
  have hp (b c : Pt) : phi L β (fun B => ¬ small L β γ B) F b c ≤
      (∑' B, w B * f B) * Hm L β 2 F b c := by
    rw [phi_eq hb, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun B => ?_
    by_cases h : ¬ small L β γ B
    · simpa [f, w, h] using mul_le_mul_right (loss_le hb F b c B) (w B)
    · simp [f, h]
  refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hp b c).trans ?_
  simp only [← Finset.mul_sum, sum_Hm hb (mul_pos hg hc) hz, row_eq hb]
  change (∑' B, w B * f B) *
      (ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β) * ∑' B, w B * g B) ≤ _
  rw [mul_left_comm]
  change ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β) *
      ((∑' B, w B * f B) * ∑' B, w B * g B) ≤ _
  rw [← row_eq hb F (markTest L β r)]
  refine (mul_le_mul_right hrow _).trans_eq ?_
  have hnorm : flowG L β * chiReal L β * zetaReal L β *
      (flowLambda L β ^ p * chiReal L β) =
      (flowLambda L β ^ p / flowG L β) * ((flowG L β * chiReal L β) ^ 2 * zetaReal L β) := by
    field_simp
  unfold k Auxiliary1304.gx
  calc
    _ = ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β) *
        (ENNReal.ofReal (flowLambda L β ^ p) * ENNReal.ofReal (chiReal L β)) *
        F.card * Auxiliary1304.row L β (markTest L β r) F := by ac_rfl
    _ = ENNReal.ofReal (flowG L β * chiReal L β * zetaReal L β *
        (flowLambda L β ^ p * chiReal L β)) * F.card * Auxiliary1304.row L β (markTest L β r) F := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ flowLambda L β ^ p),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ flowG L β * chiReal L β * zetaReal L β)]
    _ = _ := by rw [hnorm, ENNReal.ofReal_mul (by positivity)]

theorem pivotal_estimate (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hc : 0 < chiReal L β) (hz : 0 < zetaReal L β)
    (hl : 0 < flowLambda L β) (ha : 0 < switchingFactor L β)
    (n : ℕ) [NeZero n] (α : ℝ) (s : ℕ) {P : ℝ} (hP : 0 < P)
    (hp : pivotalRaw L β s (n-1) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ≤
      ENNReal.ofReal (P * flowLambda L β ^ (1 - (1 / 2 : ℝ)))) :
    collapse L β n (fun ω b c => ¬ good L β α ω b c) (fun _ => True) ≤
      ENNReal.ofReal (P * (flowG L β ^ (n+2) * chiReal L β ^ (n+3)) * (flowG L β)⁻¹ *
        flowLambda L β ^ (((s+2 : ℕ) : ℝ) * α + (1/2 : ℝ)) * zetaReal L β) := by
  rw [collapse_tail]
  refine bound_all hb hg hc hz hl ha n α s (D := 1) (C := P) zero_lt_one hP
    (by rw [one_mul]) hp (zetaReal L β) hz _ ?_
  intro F b c
  refine (phi_le hL hb F b c).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul' ?_ (le_self_add : Hm L β 2 F b c ≤ hwgt L β F b c)
  rw [one_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show chiReal L β * zetaReal L β * (1 + (F.card : ℝ) / zetaReal L β) =
    chiReal L β * (zetaReal L β + F.card) by field_simp]
  nlinarith only [mul_pos hc hz]

end

end Z6.Auxiliary1301
