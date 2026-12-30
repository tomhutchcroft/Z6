module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
public import Z6.Evolution.FourierResidualEstimatesAux
public import Z6.Common.PairBracket
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Evolution.MarkedAttachmentMeansAux
public import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Evolution.FutureVolumeExteriorFormula
public import Z6.Evolution.FutureVolumeExteriorFormulaAux

/-!
# Ordered mergers in the centred second moment
Disintegrate over finite shapes, then exchange the two clusters by translation.
-/

@[expose] public section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace Z6
namespace Auxiliary917
noncomputable section
open Auxiliary93 (Site Config rootProb rootProb_eq shapeProb)
abbrev Block := Finset Site
abbrev Pair := Block × Block
abbrev a (A : Block) := (A.card : ℝ)
abbrev S (L : ℕ) (β : ℝ≥0) (m : ℕ) (A : Block) := (attachMoment L β A m).toReal
abbrev br (L : ℕ) (β : ℝ≥0) (f : Block → ℝ) := clusterAverageReal L β (finLift f)
abbrev T (L : ℕ) (β : ℝ≥0) (A : Block) (f : Block → ℝ) :=
  ∫ ω, ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C ∂percolationMeasure L β

def r (L : ℕ) (β : ℝ≥0) (A : Block) := rootProb L β A / (A.card : ℝ≥0∞)
def w (L : ℕ) (β : ℝ≥0) (A C : Block) := shapeProb L β A C * mergeRate L A C
def ρ (L : ℕ) (β : ℝ≥0) : Measure Block :=
  Measure.sum fun A => r L β A • Measure.dirac A
def row (L : ℕ) (β : ℝ≥0) (A : Block) : Measure Pair :=
  Measure.sum fun C => w L β A C • Measure.dirac (A,C)
def ν (L : ℕ) (β : ℝ≥0) : Measure Pair :=
  Measure.sum fun A => r L β A • row L β A

variable {L : ℕ} {β : ℝ≥0}

theorem r_ne (L : ℕ) (β : ℝ≥0) (A : Block) : r L β A ≠ ⊤ := by
  rcases A.eq_empty_or_nonempty with rfl|h
  · rw [r, rootProb, rootProb_eq]; simp
  exact ENNReal.div_ne_top (measure_ne_top _ _) (by exact_mod_cast (Finset.card_pos.mpr h).ne')

theorem w_ne (L : ℕ) (β : ℝ≥0) (A C : Block) : w L β A C ≠ ⊤ :=
  ENNReal.mul_ne_top (measure_ne_top _ _) (Auxiliary57.mergeRate_lt_top L A C).ne

theorem br_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Block → ℝ) :
    br L β f = ∫ A, f A ∂ρ L β := by
  have he : (percolationMeasure L β).map (fun ω => cluster ω 0) =
      Measure.sum fun A : Block => rootProb L β A • Measure.dirac (A : Set Site) := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg (Bridge.measurable_cluster 0), lintegral_comp_cluster_eq_tsum hβ]
    simp only [lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, rootProb]
  let F (K : Set Site) := finLift f K / (K.encard : ℝ≥0∞).toReal
  have hm : Measurable F := (Auxiliary875.measurable_lift_set f).div Bridge.measurable_coe_encard.ennreal_toReal
  change (∫ ω, F (cluster ω 0) ∂percolationMeasure L β) = _
  rw [← integral_map (Bridge.measurable_cluster 0).aemeasurable hm.aestronglyMeasurable, he,
    integral_sum_dirac (fun A => show rootProb L β A ≠ ⊤ from measure_ne_top _ _), ρ,
    integral_sum_dirac (r_ne L β)]
  refine tsum_congr fun A => ?_
  simp only [F, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    smul_eq_mul, r, ENNReal.toReal_div]
  ring

theorem row_lint (L : ℕ) (β : ℝ≥0) (A : Block) (f : Block → ℝ≥0∞) :
    (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * finLift f C ∂percolationMeasure L β) =
      ∑' C, w L β A C * f C := by
  classical
  simp_rw [Auxiliary875.off_finite_sum A _ (fun B => mergeRate L A B * finLift f B)
    (fun B h => by simp [finLift,h])]
  simpa only [Set.indicator_apply, finLift_coe, w, mul_assoc] using
    Auxiliary93.shape_lintegral L β A (fun C => mergeRate L A C * f C)

theorem pair_lint (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Pair → ℝ≥0∞) :
    (∫⁻ p, f p ∂ν L β) = rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
        finLift (fun B => finLift (fun D => f (B,D)) C) A) := by
  let P (A C : Set Site) := mergeRate L A C *
      finLift (fun B => finLift (fun D => f (B,D)) C) A * (A.encard : ℝ≥0∞)⁻¹
  have hm (A : Block) : Measurable (fun ω => ∑' C : clustersOff A ω, P A C) :=
    Auxiliary875.measurable_off_sum A _ (by intro C h; simp [P, finLift,h])
  unfold rootBracket
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine Eq.trans ?_ (Auxiliary875.exterior_condition hβ P hm).symm
  simp only [ν, row, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  refine tsum_congr fun A => ?_
  simp only [P, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    div_eq_mul_inv, ENNReal.tsum_mul_right, r, rootProb]
  rw [lintegral_mul_const _ (Auxiliary875.measurable_off_sum A (fun C => mergeRate L A C * finLift (fun D => f (A,D)) C) (by intro C h; simp [finLift,h])),
    row_lint]
  ac_rfl

theorem ae_pair (L : ℕ) (β : ℝ≥0) :
    ∀ᵐ p ∂ν L β, p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 := by
  refine Measure.ae_sum_iff.mpr fun A => ?_
  by_cases ha : A.Nonempty
  case neg =>
    have hz : r L β A = 0 := by
      rw [r, rootProb, rootProb_eq, Finset.not_nonempty_iff_eq_empty.mp ha]; simp
    simp [hz]
  refine Measure.ae_smul_measure (Measure.ae_sum_iff.mpr fun C => ?_) _
  by_cases hc : C.Nonempty ∧ Disjoint C A
  · exact Measure.ae_smul_measure (ae_dirac_iff (Set.to_countable _).measurableSet |>.mpr
      ⟨ha,hc.1,hc.2.symm⟩) _
  have hz : shapeProb L β A C = 0 := by
    by_cases h : C.Nonempty
    · exact Auxiliary93.shapeProb_eq_zero (fun hd => hc ⟨h,hd⟩)
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Auxiliary93.shapeProb_empty]
  simp [w,hz]

theorem row_integral (A : Block) (f : Pair → ℝ) (hi : Integrable f (row L β A)) :
    (∫ p, f p ∂row L β A) = T L β A (fun C => f (A,C)) := by
  classical
  let I := fun C : Block => {ω : Config | (C : Set Site) ∈ clustersOff A ω}
  have hm C : MeasurableSet (I C) := Auxiliary875.off_event_meas A C
  let g := fun C : Block => I C |>.indicator (fun _ => (mergeRate L A C).toReal * f (A,C))
  have hs : (∑' C, ∫⁻ ω, ‖g C ω‖ₑ ∂percolationMeasure L β) ≠ ⊤ := by
    have hh : (∫⁻ p, ‖f p‖ₑ ∂row L β A) ≠ ⊤ := hi.2.ne
    simp only [row, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul,
      lintegral_dirac] at hh
    refine ne_top_of_le_ne_top hh (tsum_le_tsum fun C => ?_)
    simp only [g, eNorm_indicator_eq_indicator_eNorm]
    rw [lintegral_indicator_const (hm C), eNorm_mul,
      Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Auxiliary57.mergeRate_lt_top L A C).ne]
    exact le_of_eq (by unfold w shapeProb I; ac_rfl)
  rw [row, integral_sum_dirac (w_ne L β A)]
  trans ∫ ω, ∑' C, g C ω ∂percolationMeasure L β
  · rw [integral_tsum (fun C => (measurable_const.indicator (hm C)).aestronglyMeasurable) hs]
    refine tsum_congr fun C => ?_
    rw [integral_indicator_const _ (hm C), w, ENNReal.toReal_mul, measureReal_def]
    exact mul_assoc _ _ _
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  dsimp only
  rw [Auxiliary875.off_finite_sum A ω (fun B => (mergeRate L A B).toReal * finLift (fun C => f (A,C)) B) (fun B h => by simp [finLift,h])]
  simp only [g, I, Set.indicator_apply, Set.mem_ofPred_eq, finLift_coe]

theorem pair_integral (f : Pair → ℝ) (hi : Integrable f (ν L β)) :
    Integrable (fun A => T L β A (fun C => f (A,C))) (ρ L β) ∧
    (∫ p, f p ∂ν L β) = ∫ A, T L β A (fun C => f (A,C)) ∂ρ L β := by
  have he (A : Block) (ha : r L β A ≠ 0) := row_integral A f
    ((integrable_smul_measure ha (r_ne L β A)).mp
      ((integrable_sum_measure_iff.mp hi).1 A))
  constructor
  · refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    have hh : (∫⁻ p, ‖f p‖ₑ ∂ν L β) < ⊤ := hi.2
    unfold HasFiniteIntegral
    simp only [ν, ρ, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul] at hh ⊢
    refine lt_of_le_of_lt (tsum_le_tsum fun A => ?_) hh
    by_cases ha : r L β A = 0
    · simp [ha]
    rw [← he A ha]
    exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
  rw [ν, integral_sum_measure hi, ρ, integral_sum_dirac (r_ne L β)]
  refine tsum_congr fun A => ?_
  rw [integral_smul_measure]
  by_cases ha : r L β A = 0
  · simp [ha]
  rw [he A ha]

theorem swap_lint (hL : 1 ≤ L) (β : ℝ≥0) (f : Pair → ℝ≥0∞)
    (hs : ∀ A C z, f (A.image (· + z), C.image (· + z)) = f (A,C)) :
    (∫⁻ p, f p ∂ν L β) = ∫⁻ p, f p.swap ∂ν L β := by
  let H (A C : Block) := shapeProb L β ∅ A * shapeProb L β A C * mergeRate L A C *
    f (A,C) / A.card / C.card
  have hh := Auxiliary93.reroot_pair_ennreal H (by
    intro A C z
    have hz := Auxiliary93.shapeProb_shift L β ∅ A z
    rw [Finset.image_empty] at hz
    simp only [H, hz, Auxiliary93.shapeProb_shift, Finset.coe_image, Auxiliary45.mergeRate_shift, hs,
      Finset.card_image_of_injective _ (add_left_injective z)])
  simp only [ν,row,lintegral_sum_measure,lintegral_smul_measure,lintegral_dirac,smul_eq_mul,
    ← ENNReal.tsum_mul_left, Prod.swap_prod_mk]
  refine Eq.trans ?_ (hh.trans ?_)
  · refine tsum_congr fun A => tsum_congr fun C => ?_
    rw [r, rootProb, rootProb_eq, w]
    by_cases ha : 0 ∈ A
    case neg => simp [ha]
    rcases C.eq_empty_or_nonempty with rfl|hc
    · simp [ha]
    simp only [H, ha, ite_true]
    rw [ENNReal.mul_div_cancel (by
      exact_mod_cast (Finset.card_pos.mpr hc).ne') (by simp)]
    simp only [div_eq_mul_inv]
    ac_rfl
  · refine tsum_congr fun C => tsum_congr fun A => ?_
    rw [r, rootProb, rootProb_eq, w]
    by_cases hc : 0 ∈ C
    case neg => simp [hc]
    rcases A.eq_empty_or_nonempty with rfl|ha
    · simp [hc]
    simp only [H, hc, ite_true]
    have hd (x y z : ℝ≥0∞) : x / y / z = x / z / y := by
      simp only [div_eq_mul_inv]; ac_rfl
    rw [hd, ENNReal.mul_div_cancel (by
      exact_mod_cast (Finset.card_pos.mpr ha).ne') (by simp), Auxiliary93.pair_prob_swap hL,
      Auxiliary45.mergeRate_symm L (A : Set Site) C]
    simp only [div_eq_mul_inv]
    ac_rfl

theorem swap_integral (hL : 1 ≤ L) (f : Pair → ℝ) (hi : Integrable f (ν L β))
    (hs : ∀ A C z, f (A.image (· + z), C.image (· + z)) = f (A,C)) :
    Integrable (fun p => f p.swap) (ν L β) ∧
    (∫ p, f p ∂ν L β) = ∫ p, f p.swap ∂ν L β := by
  have he (g : ℝ → ℝ≥0∞) := swap_lint hL β (fun p => g (f p))
    (fun A C z => congrArg g (hs A C z))
  have ht : Integrable (fun p => f p.swap) (ν L β) :=
    ⟨(measurable_of_countable _).aestronglyMeasurable,
      (he (‖·‖ₑ)).symm.trans_lt hi.2⟩
  exact ⟨ht, by rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part ht, he ENNReal.ofReal,
    he (fun x => ENNReal.ofReal (-x))]⟩

theorem T_mul (L : ℕ) (β : ℝ≥0) (A : Block) (b : ℝ) (f : Block → ℝ) :
    T L β A (fun C => b * f C) = b * T L β A f := by
  have he (C : Set Site) : finLift (fun D => b * f D) C = b * finLift f C := by
    by_cases hc : C.Finite <;> simp [finLift,hc]
  simp only [T, he, mul_left_comm _ b, tsum_mul_left, integral_const_mul]

theorem weighted (e : Block → ℝ) (f : Block → Block → ℝ)
    (hi : Integrable (fun p => e p.1 * f p.1 p.2) (ν L β)) :
    Integrable (fun A => e A * T L β A (f A)) (ρ L β) ∧
    (∫ p, e p.1 * f p.1 p.2 ∂ν L β) = ∫ A, e A * T L β A (f A) ∂ρ L β := by
  simpa only [T_mul] using pair_integral _ hi

theorem T_pow (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Block)
    (m : ℕ) (hm : m = 1 ∨ m = 2) :
    T L β A (fun C => a C ^ m) = S L β m A := by
  let F (ω : Config) := ∑' C : clustersOff A ω,
    (C.val.encard : ℝ≥0∞) ^ m * mergeRate L A C
  have he : (∫⁻ ω, F ω ∂percolationMeasure L β) = attachMoment L β A m := by
    rcases hm with rfl|rfl
    · simpa only [F,pow_one] using Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment L β A
    exact Auxiliary49.lintegral_pair_sum_off_eq_attachMoment L β A
  have hmF : Measurable F := by
    rcases hm with rfl|rfl
    · simpa only [F,pow_one] using Auxiliary57.measurable_exterior_first_rate L A
    exact Auxiliary49.measurable_pair_sum_off L A
  have ht := ae_lt_top' (μ := percolationMeasure L β) hmF.aemeasurable
    (he.trans_ne (Auxiliary867.attachMoment_lt_top hβ A m).ne)
  unfold S T
  rw [← he, ← integral_toReal hmF.aemeasurable ht]
  refine integral_congr_ae ?_
  filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with ω hω
  have hc (C : clustersOff A ω) : (C.val.encard : ℝ≥0∞) ≠ ⊤ :=
    ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr (hω C))
  dsimp only [F]
  rw [ENNReal.tsum_toReal_eq (fun C => ENNReal.mul_ne_top (ENNReal.pow_ne_top (hc C))
    (Auxiliary57.mergeRate_lt_top L A C).ne)]
  refine tsum_congr fun C => ?_
  obtain ⟨D,hD⟩ := (hω C).exists_finset_coe
  rw [← hD, finLift_coe, ENNReal.toReal_mul, ENNReal.toReal_pow, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, ENNReal.toReal_natCast, mul_comm]

abbrev size (p : Pair) := a p.1 * a p.2

theorem size_one {p : Pair} (h : p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2) :
    1 ≤ size p ∧ a p.1 ≤ size p ∧ a p.2 ≤ size p := by
  have ha : 1 ≤ a p.1 := by exact_mod_cast Finset.card_pos.mpr h.1
  have hc : 1 ≤ a p.2 := by exact_mod_cast Finset.card_pos.mpr h.2.1
  exact ⟨one_le_mul_of_one_le_of_one_le ha hc,
    le_mul_of_one_le_right (by unfold a; positivity) hc,
    le_mul_of_one_le_left (by unfold a; positivity) ha⟩

theorem size_mom (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) :
    Integrable (fun p => size p ^ k) (ν L β) := by
  let v := fun A : Set Site => (A.encard : ℝ≥0∞)
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [pair_lint hβ]
  apply lt_of_le_of_lt _ ((Common.PairBracket.pairBracket_pow_first hβ k
    (fun A => v A ^ k)).trans_lt ?_)
  · apply lintegral_mono
    intro ω
    apply ENNReal.div_le_div_right
    refine tsum_le_tsum fun C => ?_
    by_cases ha : (cluster ω 0).Finite
    case neg => simp [finLift,ha]
    by_cases hc : C.val.Finite
    case neg => simp [finLift,hc]
    obtain ⟨A,hA⟩ := ha.exists_finset_coe
    obtain ⟨B,hB⟩ := hc.exists_finset_coe
    have h1 : 1 ≤ (A.card : ℝ≥0∞) := Auxiliary875.card_ge_one
      (Finset.coe_nonempty.mp (hA ▸ (show (cluster ω 0).Nonempty from ⟨0,mem_cluster_self _ _⟩)))
    dsimp only [v]
    simp only [← hB, ← hA, finLift_coe]
    simp only [size,a,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,
      Real.eNorm_eq_ofReal (by positivity : 0 ≤ ((A.card : ℝ) * B.card) ^ k),
      ENNReal.ofReal_pow (by positivity : 0 ≤ (A.card : ℝ) * B.card),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [mul_pow]
    calc
      _ = 1 * (B.card : ℝ≥0∞) ^ k * mergeRate L A B * (A.card : ℝ≥0∞) ^ k := by
        rw [one_mul]; ac_rfl
      _ ≤ _ := by gcongr
  · refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ω =>
      (volumeMoment L β k) * (v (cluster ω 0)) ^ (k+1)) ?_) ?_
    · filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
      obtain ⟨A,hA⟩ := (hω 0).exists_finset_coe
      simp only [v, ← hA, finLift_coe, Set.encard_coe_eq_coe_finsetCard,
        ENat.toENNReal_coe, pow_succ]
      simpa only [mul_comm,mul_assoc,mul_left_comm] using
        mul_le_mul_left (Auxiliary49.attachMoment_le hL β A k) ((A.card : ℝ≥0∞) ^ k)
    rw [lintegral_const_mul _ (measurable_encard_cluster.pow_const _)]
    exact ENNReal.mul_lt_top (volumeMoment_lt_top hβ k) (volumeMoment_lt_top hβ _)

def Good (L : ℕ) (β : ℝ≥0) (f : Pair → ℝ) : Prop :=
  ∃ (K : ℝ) (n : ℕ), 0 ≤ K ∧ ∀ᵐ p ∂ν L β, ‖f p‖ ≤ K * size p ^ n

namespace Good
variable {f g : Pair → ℝ}

theorem int (hf : Good L β f) (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable f (ν L β) := by
  obtain ⟨K,n,_,h⟩ := hf
  exact ((size_mom hL hβ n).const_mul K).mono' (measurable_of_countable _).aestronglyMeasurable h

theorem mul (hf : Good L β f) (hg : Good L β g) : Good L β (fun p => f p * g p) := by
  obtain ⟨K,n,hK,h⟩ := hf
  obtain ⟨D,m,hD,h'⟩ := hg
  refine ⟨K*D,n+m,mul_nonneg hK hD,?_⟩
  filter_upwards [h,h'] with p hp hp'
  rw [norm_mul, pow_add, mul_mul_mul_comm K]
  exact mul_le_mul hp hp' (norm_nonneg _) ((norm_nonneg _).trans hp)

theorem add (hf : Good L β f) (hg : Good L β g) : Good L β (fun p => f p + g p) := by
  obtain ⟨K,n,hK,h⟩ := hf
  obtain ⟨D,m,hD,h'⟩ := hg
  refine ⟨K+D,n+m,add_nonneg hK hD,?_⟩
  filter_upwards [h,h',ae_pair L β] with p hp hp' h0
  have h1 := (size_one h0).1
  rw [add_mul]
  refine (norm_add_le ..).trans (add_le_add (hp.trans ?_) (hp'.trans ?_)) <;>
    gcongr <;> omega

theorem sub (hf : Good L β f) (hg : Good L β g) : Good L β (fun p => f p - g p) := by
  simp only [sub_eq_add_neg]
  apply hf.add
  simpa only [Good,norm_neg] using hg

theorem const (L : ℕ) (β : ℝ≥0) (c : ℝ) : Good L β (fun _ => c) :=
  ⟨‖c‖,0,norm_nonneg _,Eventually.of_forall (by simp)⟩

theorem sq (hf : Good L β f) : Good L β (fun p => f p ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem mono (hg : Good L β g) (h : ∀ᵐ p ∂ν L β, ‖f p‖ ≤ ‖g p‖) : Good L β f := by
  obtain ⟨K,n,hK,hg'⟩ := hg
  exact ⟨K,n,hK,by filter_upwards [h,hg'] with p hp hp' using hp.trans hp'⟩

end Good

abbrev others (ω : Config) := {C : Set Site // C ∈ clusters ω ∧ C ≠ cluster ω 0}

def posRow (L : ℕ) (g : Set Site → Set Site → ℝ) (ω : Config) : ℝ≥0∞ :=
  ∑' C : others ω, mergeRate L (cluster ω 0) C * ENNReal.ofReal (g (cluster ω 0) C)

def rooted (g : Set Site → Set Site → ℝ) (p : Pair) := a p.1 * g p.1 p.2

theorem pos_row_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : Set Site → Set Site → ℝ) :
    (∫⁻ p, ENNReal.ofReal (rooted g p) ∂ν L β) =
      ∫⁻ ω, posRow L g ω ∂percolationMeasure L β := by
  rw [pair_lint hβ,rootBracket]
  refine lintegral_congr_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  obtain ⟨A,hA⟩ := (hω 0).exists_finset_coe
  have hp : 0 < A.card := Finset.card_pos.mpr ⟨0,Finset.mem_coe.mp (hA.symm ▸ mem_cluster_self ω 0)⟩
  dsimp only [posRow]
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun C => ?_
  have hc : C.val.Finite := by obtain ⟨x,hx⟩ := C.property.1; rw [← hx]; exact hω x
  obtain ⟨B,hB⟩ := hc.exists_finset_coe
  simp only [← hB, ← hA, finLift_coe, rooted, a, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  rw [mul_left_comm, mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel
    (by exact_mod_cast hp.ne') (by simp), one_mul]

theorem pos_row_int (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : Set Site → Set Site → ℝ)
    (hi : Integrable (rooted g) (ν L β)) :
    Integrable (fun ω => (posRow L g ω).toReal) (percolationMeasure L β) ∧
    (∀ᵐ ω ∂percolationMeasure L β, posRow L g ω < ⊤) ∧
    (∫ ω, (posRow L g ω).toReal ∂percolationMeasure L β) =
      (∫⁻ p, ENNReal.ofReal (rooted g p) ∂ν L β).toReal := by
  have hm : AEMeasurable (posRow L g) (percolationMeasure L β) :=
    Auxiliary45.aemeasurable_pair_row hβ (fun A B => mergeRate L A B * ENNReal.ofReal (g A B))
  have ht := (pos_row_eq hβ g).symm.trans_lt
    ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi.2)
  have he := ae_lt_top' hm ht.ne
  exact ⟨integrable_toReal_of_lintegral_ne_top hm ht.ne, he,
    by rw [pos_row_eq hβ g, integral_toReal hm he]⟩

theorem flux_int (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : Set Site → Set Site → ℝ)
    (hi : Integrable (rooted g) (ν L β)) :
    (∫ ω, ∑' C : others ω, (mergeRate L (cluster ω 0) C).toReal * g (cluster ω 0) C
      ∂percolationMeasure L β) = ∫ p, rooted g p ∂ν L β := by
  let n := fun A C => -g A C
  have hn : rooted n = fun p => -rooted g p := by funext p; simp [rooted,n]
  obtain ⟨ip,hp,ep⟩ := pos_row_int hβ g hi
  obtain ⟨im,hm,em⟩ := pos_row_int hβ n (hn.symm ▸ hi.neg)
  rw [hn] at em
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, ← ep, ← em, ← integral_sub ip im]
  apply integral_congr_ae
  filter_upwards [hp,hm] with ω h₁ h₂
  let R (k : Set Site → Set Site → ℝ) (C : others ω) :=
    mergeRate L (cluster ω 0) C * ENNReal.ofReal (k (cluster ω 0) C)
  have hs (k) (hk : posRow L k ω < ⊤) : Summable (fun C => (R k C).toReal) :=
    ENNReal.summable_toReal hk.ne
  have he (k) (hk : posRow L k ω < ⊤) : (posRow L k ω).toReal = ∑' C, (R k C).toReal :=
    ENNReal.tsum_toReal_eq (fun C => ne_top_of_le_ne_top hk.ne (le_tsum (R k) C))
  rw [he _ h₁, he _ h₂, ← (hs _ h₁).tsum_sub (hs _ h₂)]
  refine tsum_congr fun C => ?_
  simp only [R, n, ENNReal.toReal_mul, ← mul_sub, ENNReal.toReal_ofReal']
  congr 1
  grind

abbrev loss (L : ℕ) (β : ℝ≥0) (m : ℕ) (A C : Block) :=
  (∑' x, ENNReal.ofReal (attachWeight L A x) *
    (offMoment L β A m x - offMoment L β (A ∪ C) m x)).toReal

def residual (L : ℕ) (β : ℝ≥0) (m : ℕ) (d : ℝ) (A : Block) := S L β m A - d * a A

theorem all_sites (L : ℕ) (β : ℝ≥0) (m : ℕ) (hm : m ≠ 0) (A : Block) :
    attachMoment L β A m = ∑' x, ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x := by
  unfold attachMoment
  refine (tsum_subtype {x : Site | x ∉ A}
    (fun x => ENNReal.ofReal (attachWeight L A x) * offMoment L β A m x)).trans ?_
  refine tsum_congr fun x => ?_
  by_cases h : x ∈ A
  · simp [h, offMoment_of_mem L β h hm]
  simp [h]

theorem residual_shift (L : ℕ) (β : ℝ≥0) (d : ℝ) (A : Block) (z : Site) :
    residual L β 2 d (A.image (· + z)) = residual L β 2 d A := by
  simp only [residual, a, S, Finset.card_image_of_injective _ (add_left_injective z),
    all_sites L β 2 (by decide)]
  rw [← (Equiv.addRight z).tsum_eq]
  simp only [Equiv.coe_addRight, Auxiliary227.attachWeight_image, Auxiliary227.offMoment_image]

theorem loss_shift (L : ℕ) (β : ℝ≥0) (A C : Block) (z : Site) :
    loss L β 2 (A.image (· + z)) (C.image (· + z)) = loss L β 2 A C := by
  unfold loss
  rw [← (Equiv.addRight z).tsum_eq]
  simp only [Equiv.coe_addRight, Auxiliary227.attachWeight_image, ← Finset.image_union, Auxiliary227.offMoment_image]

theorem merger (hβ : (β : ℝ≥0∞) < criticalIntensity L) (d : ℝ) (A C : Block)
    (hd : Disjoint A C) :
    residual L β 2 d (A ∪ C) = residual L β 2 d A + residual L β 2 d C -
      (loss L β 2 A C + loss L β 2 C A) := by
  let D (A C : Block) := ∑' x, ENNReal.ofReal (attachWeight L A x) *
    (offMoment L β A 2 x - offMoment L β (A ∪ C) 2 x)
  have hf (A C : Block) : D A C ≠ ⊤ := by
    apply ne_top_of_le_ne_top (Auxiliary867.attachMoment_lt_top hβ A 2).ne
    rw [all_sites L β 2 (by decide)]
    exact tsum_le_tsum fun _ => mul_le_mul_right tsub_le_self _
  have he : attachMoment L β (A ∪ C) 2 + (D A C + D C A) =
      attachMoment L β A 2 + attachMoment L β C 2 := by
    simp only [D, all_sites L β 2 (by decide), ← tsum_add]
    refine tsum_congr fun x => ?_
    have hw : attachWeight L (A ∪ C) x = attachWeight L A x + attachWeight L C x :=
      Finset.sum_union hd
    rw [hw, ENNReal.ofReal_add (attachWeight_nonneg ..) (attachWeight_nonneg ..), add_mul,
      add_add_add_comm, ← mul_add, ← mul_add, add_tsub_cancel_of_le
        (Auxiliary227.offMoment_anti Finset.subset_union_left 2 x), Finset.union_comm C A,
      add_tsub_cancel_of_le (Auxiliary227.offMoment_anti Finset.subset_union_right 2 x)]
  have hr := congrArg ENNReal.toReal he
  simp only [ENNReal.toReal_add (Auxiliary867.attachMoment_lt_top hβ (A ∪ C) 2).ne
    (ENNReal.add_ne_top.mpr ⟨hf A C, hf C A⟩), ENNReal.toReal_add (hf A C) (hf C A),
    ENNReal.toReal_add (Auxiliary867.attachMoment_lt_top hβ A 2).ne
      (Auxiliary867.attachMoment_lt_top hβ C 2).ne] at hr
  simp only [residual, a, Finset.card_union_of_disjoint hd, Nat.cast_add]
  change S L β (2) (A ∪ C) + (loss L β 2 A C + loss L β 2 C A) =
    S L β 2 A + S L β 2 C at hr
  linarith

theorem good_card (q : Pair → Block) (hq : ∀ᵐ p ∂ν L β, a (q p) ≤ size p) :
    Good L β (fun p => a (q p)) := by
  refine ⟨1,1,zero_le_one,?_⟩
  simpa only [one_mul,pow_one,a,Real.norm_natCast] using hq

theorem card₁ (L : ℕ) (β : ℝ≥0) : Good L β (fun p => a p.1) :=
  good_card Prod.fst ((ae_pair L β).mono fun _ h => (size_one h).2.1)

theorem card₂ (L : ℕ) (β : ℝ≥0) : Good L β (fun p => a p.2) :=
  good_card Prod.snd ((ae_pair L β).mono fun _ h => (size_one h).2.2)

theorem good_S (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ) (q : Pair → Block) (hq : Good L β (fun p => a (q p))) :
    Good L β (fun p => S L β m (q p)) := by
  apply (hq.mul (Good.const L β (volumeMoment L β m).toReal)).mono
  refine Eventually.of_forall fun p => ?_
  simp only [S,a,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact le_trans (by simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (volumeMoment_lt_top hβ m).ne) (Auxiliary49.attachMoment_le hL β (q p) m)) (le_abs_self _)

theorem good_loss (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ) (hm : m ≠ 0) (q u : Pair → Block) (hq : Good L β (fun p => a (q p))) :
    Good L β (fun p => loss L β m (q p) (u p)) := by
  apply (good_S hL hβ m q hq).mono
  refine Eventually.of_forall fun p => ?_
  simp only [loss,S,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_mono (Auxiliary867.attachMoment_lt_top hβ (q p) m).ne
  rw [all_sites L β m hm]
  exact tsum_le_tsum fun _ => mul_le_mul_right tsub_le_self _

theorem good_e (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ) (d : ℝ) (q : Pair → Block) (hq : Good L β (fun p => a (q p))) :
    Good L β (fun p => residual L β m d (q p)) :=
  (good_S hL hβ m q hq).sub ((Good.const L β d).mul hq)

abbrev score (f : Block → ℝ) (K : Set Site) := finLift f K / (K.encard : ℝ≥0∞).toReal
abbrev delta (f : Block → ℝ) (A C : Set Site) :=
  score (fun B => f B ^ 2) (A ∪ C) - score (fun B => f B ^ 2) A

theorem delta_eq (e : Block → ℝ) (A C : Block) :
    rooted (delta e) (A,C) = a A * (e (A ∪ C) ^ 2 / a (A ∪ C) - e A ^ 2 / a A) := by
  simp only [rooted, delta, score, ← Finset.coe_union, finLift_coe, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, ENNReal.toReal_natCast, a]

theorem good_delta (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (d : ℝ) :
    Good L β (rooted (delta (residual L β 2 d))) := by
  let e := residual L β 2 d
  have hu : Good L β (fun p => a (p.1 ∪ p.2)) := by
    apply ((card₁ L β).add (card₂ L β)).mono
    filter_upwards [ae_pair L β] with p hp
    simp only [a,Finset.card_union_of_disjoint hp.2.2, Nat.cast_add]
    exact le_rfl
  have hd (q : Pair → Block) (hq : Good L β (fun p => a (q p))) :
      Good L β (fun p => e (q p) ^ 2 / a (q p)) := by
    apply ((good_e hL hβ 2 d q hq).sq).mono
    refine Eventually.of_forall fun p => ?_
    rcases (q p).eq_empty_or_nonempty with h|h
    · simp [a,h,sq_nonneg]
    rw [norm_div, a, Real.norm_natCast]
    exact div_le_self (norm_nonneg _) (by exact_mod_cast Finset.card_pos.mpr h)
  have he : rooted (delta e) = fun p =>
      a p.1 * (e (p.1 ∪ p.2) ^ 2 / a (p.1 ∪ p.2) - e p.1 ^ 2 / a p.1) :=
    funext fun p => delta_eq e p.1 p.2
  rw [he]
  exact (card₁ L β).mul ((hd (fun p => p.1 ∪ p.2) hu).sub (hd Prod.fst (card₁ L β)))

abbrev D (L : ℕ) (β : ℝ≥0) (p : Pair) := loss L β 2 p.1 p.2 + loss L β 2 p.2 p.1

theorem merger_flux (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (d : ℝ) :
    let e := residual L β 2 d
    (∫ ω, ∑' C : others ω, (mergeRate L (cluster ω 0) C).toReal * delta e (cluster ω 0) C
      ∂percolationMeasure L β) =
      (∫ p, e p.1 * e p.2 ∂ν L β) - 2 * (∫ p, e p.1 * D L β p ∂ν L β) +
      (∫ p, D L β p ^ 2 ∂ν L β) / 2 := by
  intro e
  have he := good_e hL hβ 2 d Prod.fst (card₁ L β)
  have hc := good_e hL hβ 2 d Prod.snd (card₂ L β)
  have hd : Good L β (D L β) :=
    (good_loss hL hβ 2 (by decide) Prod.fst Prod.snd (card₁ L β)).add
      (good_loss hL hβ 2 (by decide) Prod.snd Prod.fst (card₂ L β))
  have hi := (good_delta hL hβ d).int hL hβ
  have hj := (he.mul hd).int hL hβ
  have hk := (he.mul hc).int hL hβ
  have ht := hd.sq.int hL hβ
  let f := fun p => rooted (delta e) p + 2 * (e p.1 * D L β p)
  have hfi : Integrable f (ν L β) := hi.add (hj.const_mul 2)
  obtain ⟨hsi,hs⟩ := swap_integral hL f hfi (by
    intro A C z
    simp only [f,delta_eq, D,loss_shift, ← Finset.image_union, e, residual_shift,
      a, Finset.card_image_of_injective _ (add_left_injective z)])
  have hsum : (∫ p, f p + f p.swap ∂ν L β) =
      ∫ p, 2 * (e p.1 * e p.2) + D L β p ^ 2 ∂ν L β := by
    refine integral_congr_ae ?_
    filter_upwards [ae_pair L β] with p hp
    obtain ⟨A,C⟩ := p
    have hA : a A ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hp.1).ne'
    have hC : a C ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hp.2.1).ne'
    have hu : a (A ∪ C) = a A + a C := by
      simp [a,Finset.card_union_of_disjoint (show Disjoint A C from hp.2.2)]
    have hU : a A + a C ≠ 0 := by unfold a at *; positivity
    have hm : e (A ∪ C) = e A + e C - (loss L β 2 A C + loss L β 2 C A) :=
      merger hβ d A C hp.2.2
    simp only [f, Prod.swap_prod_mk,delta_eq, Finset.union_comm C A, hu, hm, D]
    field_simp
    ring
  rw [integral_add hfi hsi, ← hs, integral_add (hk.const_mul 2) ht,
    integral_const_mul] at hsum
  have hv : (∫ p, f p ∂ν L β) = (∫ p, rooted (delta e) p ∂ν L β) +
      2 * ∫ p, e p.1 * D L β p ∂ν L β := by
    unfold f
    rw [integral_add hi (hj.const_mul 2), integral_const_mul]
  rw [flux_int hβ _ hi]
  linarith

end
end Auxiliary917
end Z6
