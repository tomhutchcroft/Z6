module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Marked pair forcing for the two-root deletion deficit

Condition on the root cluster to identify the two diagonal deletion terms with pair contact
losses.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2977.MarkedPairDeficitDeletionForcing

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

variable {L : ℕ} {β : ℝ≥0}

private noncomputable def exteriorMean (L : ℕ) (β : ℝ≥0)
    (A : Finset Site) (F : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' C : clustersOff A ω, F C ∂percolationMeasure L β

/-- Averaging an exterior sum over the root cluster replaces the exterior law by the full
configuration law, with the root cluster omitted from the sum. -/
private theorem lintegral_exteriorMean (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (H : Set Site → Set Site → ℝ≥0∞) (hH : ∀ A C, ¬C.Finite → H A C = 0) :
    (∫⁻ ω, finLift (fun A => exteriorMean L β A (H A)) (cluster ω 0)
      ∂percolationMeasure L β) =
    ∫⁻ ω, ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ cluster ω 0},
      H (cluster ω 0) C ∂percolationMeasure L β := by
  classical
  let Q (A : Finset Site) (ω : Config) := ∑' C : clustersOff A ω, H A C
  have hQ (A : Finset Site) : Measurable (Q A) :=
    Auxiliary45.measurable_tsum_clustersOff A (H A) (hH A)
  have hroot : (fun ω => ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ cluster ω 0},
      H (cluster ω 0) C) =ᵐ[percolationMeasure L β] fun ω =>
      ∑' A : Finset Site, {η : Config | cluster η 0 = (A : Set Site)}.indicator (Q A) ω := by
    refine (ae_eq_tsum_indicator_cluster hβ (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, H A C)).trans ?_
    refine Eventually.of_forall fun ω => tsum_congr fun A => ?_
    by_cases h : cluster ω 0 = (A : Set Site)
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ite_true, Q]
      rw [Auxiliary45.clustersOff_eq_of_root_cluster_eq ω A h]
      rfl
    · simp [Set.indicator, h]
  rw [lintegral_comp_cluster_eq_tsum hβ, lintegral_congr_ae hroot,
    lintegral_tsum fun A => ((hQ A).indicator (measurableSet_cluster_eq 0 _)).aemeasurable]
  refine tsum_congr fun A => ?_
  have hclose (ω : Config) : Q A (closeAt A ω) = Q A ω := by
    dsimp only [Q]
    rw [Auxiliary45.clustersOff_closeAt]
  have hi := Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β A 0
    (fun _ hE => cluster_conditioning_indep L β A 0 hE) (Q A) (hQ A)
  simp_rw [hclose] at hi
  rw [finLift_coe, show exteriorMean L β A (H A) = ∫⁻ ω, Q A ω ∂percolationMeasure L β
    from rfl, mul_comm, ← hi]
  exact lintegral_congr fun ω => by
    by_cases hc : cluster ω 0 = (A : Set Site) <;> simp [Set.indicator, hc]

private theorem ae_root_finset (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, ∃ A : Finset Site, A.Nonempty ∧ cluster ω 0 = ↑A := by
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  have h := hω 0
  exact ⟨h.toFinset, ⟨0, h.mem_toFinset.mpr (mem_cluster_self ω 0)⟩, h.coe_toFinset.symm⟩

private theorem exteriorMean_add (A : Finset Site) (F H : Set Site → ℝ≥0∞)
    (hF : ∀ C, ¬C.Finite → F C = 0) :
    exteriorMean L β A (fun C => F C + H C) =
      exteriorMean L β A F + exteriorMean L β A H := by
  unfold exteriorMean
  simp_rw [tsum_add]
  exact lintegral_add_left (Auxiliary45.measurable_tsum_clustersOff A F hF) _

private theorem exteriorMean_mul (A : Finset Site) (a : ℝ≥0∞) (F : Set Site → ℝ≥0∞)
    (ha : a ≠ ⊤) :
    exteriorMean L β A (fun C => a * F C) = a * exteriorMean L β A F := by
  unfold exteriorMean
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' _ _ ha

private noncomputable def ell (L : ℕ) (β : ℝ≥0) (m : ℕ) (A C : Finset Site) :=
  ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
    (offMoment L β A m x - offMoment L β (A ∪ C) m x)

private noncomputable def diagTerm (L : ℕ) (β : ℝ≥0) (n m : ℕ)
    (A : Finset Site) (C : Set Site) : ℝ≥0∞ :=
  mergeRate L A C ^ 2 * ((C.encard : ℝ≥0∞) ^ n * finLift (ell L β m A) C)

private noncomputable def prodTerm (L : ℕ) (β : ℝ≥0) (s p : ℕ)
    (A : Finset Site) (C : Set Site) : ℝ≥0∞ :=
  mergeRate L A C * finLift (ell L β s A) C * finLift (ell L β p A) C

private theorem diagTerm_infinite (n m : ℕ) (A : Finset Site) (C : Set Site)
    (hc : ¬C.Finite) : diagTerm L β n m A C = 0 := by
  simp [diagTerm, finLift, hc]

private noncomputable def weight (ζ D : ℝ) (i : ℕ) (A : Finset Site) : ℝ≥0∞ :=
  ((A.card : ℝ≥0∞) / ENNReal.ofReal ζ) ^ i / (A.card : ℝ≥0∞) / ENNReal.ofReal D

private theorem weight_ne_top {ζ D : ℝ} (hζ : 0 < ζ) (hD : 0 < D)
    (i : ℕ) (A : Finset Site) (hA : A.Nonempty) : weight ζ D i A ≠ ⊤ := by
  have ha : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_ne_zero
  exact ENNReal.div_lt_top (ENNReal.div_lt_top
    (ENNReal.pow_ne_top (ENNReal.div_lt_top (ENNReal.natCast_ne_top _)
      (ENNReal.ofReal_pos.mpr hζ).ne').ne) ha).ne (ENNReal.ofReal_pos.mpr hD).ne' |>.ne

private noncomputable def volMark (L : ℕ) (β : ℝ≥0) (A : Set Site) : ℝ≥0∞ :=
  (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)

private noncomputable def loss (L : ℕ) (β : ℝ≥0) (m : ℕ) (A C : Set Site) : ℝ≥0∞ :=
  finLift (fun A' => finLift (fun C' => ell L β m A' C' /
    ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A

private noncomputable def contactTest (L : ℕ) (β : ℝ≥0) (i j m : ℕ)
    (A C : Set Site) : ℝ≥0∞ :=
  volMark L β A ^ i * volMark L β C ^ j *
    (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)) * loss L β m A C

private noncomputable def contact (L : ℕ) (β : ℝ≥0) (i j m : ℕ) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
        contactTest L β i j m A C) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

private noncomputable def normalizer (L : ℕ) (β : ℝ≥0) (n m : ℕ) : ℝ :=
  flowG L β ^ 3 * chiReal L β ^ 4 * zetaReal L β ^ (n + m - 2)

private theorem normalized_term (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β)
    (i n m : ℕ) (hn : n = 1 ∨ n = 2) (hm : m = 1 ∨ m = 2)
    (A C : Finset Site) (hA : A.Nonempty)
    (he : ell L β m A C ≠ ⊤) (hW : mergeRate L A C ≠ ⊤) :
    ((C.card : ℝ≥0∞) * mergeRate L A C * contactTest L β i (n - 1) m A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      weight (zetaReal L β) (normalizer L β n m) i A * diagTerm L β n m A C := by
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hv : 0 < (volumeMoment L β m).toReal := by
    rw [Auxiliary282.volumeMoment_toReal_eq hβ m hm]
    positivity
  have hd : 0 < normalizer L β n m := by unfold normalizer; positivity
  have hPairDen := (ENNReal.ofReal_pos.mpr (show 0 < flowG L β * chiReal L β ^ 2
    by positivity)).ne'
  have hRate := (ENNReal.div_lt_top hW (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne').ne
  have hLoss := (ENNReal.div_lt_top he (ENNReal.ofReal_pos.mpr (show 0 < flowG L β *
    (volumeMoment L β m).toReal * A.card by positivity)).ne').ne
  have hMark {k : ℕ} : ((k : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ≠ ⊤ :=
    (ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (ENNReal.ofReal_pos.mpr hζ).ne').ne
  have hMarks := ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := i) (hMark (k := A.card)))
    (ENNReal.pow_ne_top (n := n - 1) (hMark (k := C.card)))
  unfold contactTest volMark loss diagTerm
  simp only [finLift_coe, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  apply (ENNReal.toReal_eq_toReal_iff' _ _).mp
  · unfold weight normalizer
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (show 0 ≤ flowG L β * chiReal L β ^ 2 by positivity),
      ENNReal.toReal_ofReal (show 0 ≤ flowG L β * chiReal L β by positivity),
      ENNReal.toReal_ofReal (show 0 ≤ flowG L β * (volumeMoment L β m).toReal * A.card
        by positivity), ENNReal.toReal_ofReal hζ.le,
      ENNReal.toReal_ofReal (show 0 ≤ flowG L β ^ 3 * chiReal L β ^ 4 *
        zetaReal L β ^ (n + m - 2) by positivity)]
    rw [Auxiliary282.volumeMoment_toReal_eq hβ m hm]
    rcases hn with rfl | rfl <;> rcases hm with rfl | rfl <;>
      norm_num <;> field_simp
  · exact (ENNReal.div_lt_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hW)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hMarks hRate) hLoss)) hPairDen).ne
  · exact ENNReal.mul_ne_top (weight_ne_top hζ hd i A hA)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hW)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) he))

private theorem contact_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β)
    (i n m : ℕ) (hn : n = 1 ∨ n = 2) (hm : m = 1 ∨ m = 2)
    (hfinite : ∀ A C : Finset Site, Disjoint A C →
      ell L β m A C ≠ ⊤ ∧ mergeRate L A C ≠ ⊤) :
    contact L β i (n - 1) m =
      ∫⁻ ω, finLift (fun A => weight (zetaReal L β) (normalizer L β n m) i A *
        exteriorMean L β A (diagTerm L β n m A)) (cluster ω 0) ∂percolationMeasure L β := by
  let d := ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
  let H (A C : Set Site) := (C.encard : ℝ≥0∞) * mergeRate L A C *
    contactTest L β i (n - 1) m A C / d
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  calc
    contact L β i (n - 1) m =
        ∫⁻ ω, ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ cluster ω 0},
          H (cluster ω 0) C ∂percolationMeasure L β := by
      unfold contact
      rw [← Auxiliary45.lintegral_pair_row_eq_rootBracket hβ]
      simp only [H, ENNReal.div_eq_inv_mul]
      rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hd)]
      simp_rw [ENNReal.tsum_mul_left]
    _ = ∫⁻ ω, finLift (fun A => exteriorMean L β A (H A)) (cluster ω 0)
        ∂percolationMeasure L β := by
      refine (lintegral_exteriorMean hβ H fun A C hc => ?_).symm
      simp [H, contactTest, loss, finLift, hc]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_root_finset hβ] with ω hω
      obtain ⟨A, hA, hroot⟩ := hω
      rw [hroot, finLift_coe, finLift_coe, ← exteriorMean_mul _ _ _
        (weight_ne_top hζ (by unfold normalizer; positivity) i A hA)]
      unfold exteriorMean
      apply lintegral_congr_ae
      filter_upwards [Auxiliary57.ae_exterior_clusters_finite hβ A] with η hη
      refine tsum_congr fun C => ?_
      have hdj : Disjoint (C : Set Site) (A : Set Site) :=
        Auxiliary57.clustersOff_disjoint_seed A η C.property
      have hf := hη C
      have heq : (hf.toFinset : Set Site) = (C : Set Site) := hf.coe_toFinset
      obtain ⟨he, hW⟩ := hfinite A hf.toFinset
        (Finset.disjoint_coe.mp (by rw [heq]; exact hdj.symm))
      rw [← heq]
      simpa only [H, d, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using
        normalized_term hβ hG hχ hζ i n m hn hm A hf.toFinset hA he hW

private theorem ell_bound (hL : 1 ≤ L) (A : Finset Site) (m : ℕ) (hm : 1 ≤ m)
    (C : Set Site) : finLift (ell L β m A) C ≤ A.card * volumeMoment L β m := by
  unfold finLift
  split
  · unfold ell
    calc
      _ ≤ ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * volumeMoment L β m :=
        tsum_le_tsum fun x => mul_le_mul_right
          (tsub_le_self.trans (Auxiliary271.offMoment_le_vol β A m (by omega) x)) _
      _ = _ := by rw [ENNReal.tsum_mul_right, Auxiliary243.weight_sum hL]
  · exact zero_le

private theorem prodMean_bound (hL : 1 ≤ L) (s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p)
    (A : Finset Site) :
    exteriorMean L β A (prodTerm L β s p A) ≤
      (A.card : ℝ≥0∞) ^ 3 * (volumeMoment L β s * volumeMoment L β p) := by
  unfold exteriorMean
  calc
    _ ≤ ∫⁻ ω, (∑' C : clustersOff A ω, mergeRate L A C) *
        ((A.card * volumeMoment L β s) * (A.card * volumeMoment L β p))
        ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum fun C => by
        rw [prodTerm, mul_assoc]
        exact mul_le_mul_right (mul_le_mul' (ell_bound hL A s hs C) (ell_bound hL A p hp C)) _
    _ ≤ ∫⁻ _ : Config, (A.card : ℝ≥0∞) ^ 3 * (volumeMoment L β s * volumeMoment L β p)
        ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      dsimp only
      have hW : ∑' C : clustersOff A ω, mergeRate L A C ≤ (A.card : ℝ≥0∞) := by
        calc
          _ = ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) := by
            simpa using Auxiliary270.cluster_weight_eq_site L A ω (fun _ => 1)
          _ ≤ ∑' x : Site, ENNReal.ofReal (attachWeight L A x) :=
            tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun x : Site => x ∉ A))
              (fun x : Site => ENNReal.ofReal (attachWeight L A x))
          _ = _ := Auxiliary243.weight_sum hL A
      refine (mul_le_mul_left hW ((A.card * volumeMoment L β s) *
        (A.card * volumeMoment L β p))).trans_eq ?_
      ring
    _ = _ := by simp

private theorem weighted_prod_finite (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (i s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) {ζ D : ℝ} (hζ : 1 ≤ ζ) (hD : 0 < D) :
    (∫⁻ ω, finLift (fun A => weight ζ D i A * exteriorMean L β A (prodTerm L β s p A))
      (cluster ω 0) ∂percolationMeasure L β) < ⊤ := by
  let b := (volumeMoment L β s * volumeMoment L β p) / ENNReal.ofReal D
  have hb : b ≠ ⊤ := (ENNReal.div_lt_top (ENNReal.mul_ne_top
    (volumeMoment_lt_top hβ s).ne (volumeMoment_lt_top hβ p).ne)
    (ENNReal.ofReal_pos.mpr hD).ne').ne
  calc
    _ ≤ ∫⁻ ω, b * ((cluster ω 0).encard : ℝ≥0∞) ^ (i + 3) ∂percolationMeasure L β := by
      apply lintegral_mono_ae
      filter_upwards [ae_root_finset hβ] with ω hω
      obtain ⟨A, hA, hroot⟩ := hω
      have ha : 1 ≤ (A.card : ℝ≥0∞) := by exact_mod_cast hA.card_pos
      have hz : 1 ≤ ENNReal.ofReal ζ := by simpa using ENNReal.ofReal_le_ofReal hζ
      have hdiv (a d : ℝ≥0∞) (hd : 1 ≤ d) : a / d ≤ a :=
        (ENNReal.div_le_div_left hd a).trans_eq (div_one _)
      have hw : weight ζ D i A ≤ (A.card : ℝ≥0∞) ^ i / ENNReal.ofReal D := by
        unfold weight
        exact ENNReal.div_le_div_right
          ((hdiv _ _ ha).trans (pow_le_pow_left' (hdiv _ _ hz) i)) _
      rw [hroot, finLift_coe, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      exact (mul_le_mul' hw (prodMean_bound hL s p hs hp A)).trans_eq (by
        simp only [b, pow_add, div_eq_mul_inv]
        ring)
    _ = b * volumeMoment L β (i + 3) := lintegral_const_mul' _ _ hb
    _ < ⊤ := ENNReal.mul_lt_top hb.lt_top (volumeMoment_lt_top hβ _)

end Auxiliary2977.MarkedPairDeficitDeletionForcing
open Auxiliary2977.MarkedPairDeficitDeletionForcing

/-- In the signed deficit identity the outside A mark can be kept (j = 0 in the contact bounds). -/
theorem marked_pair_deficit_deletion_forcing_of_inputs
    (h_two_root_attachment_deficit_deletion_identity : ∀
    (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset (Fin 6 → ℤ)) (s p : ℕ) (_hs : 1 ≤ s) (_hp : 1 ≤ p),
      let Site := Fin 6 → ℤ
      let j := attachWeight L A
      let ell (m : ℕ) (C : Finset Site) :=
        ∑' x : Site, ENNReal.ofReal (j x) *
          (offMoment L β A m x - offMoment L β (A ∪ C) m x)
      let B (C : Finset Site) :=
        ∑' u : Site, ∑' v : Site, j u * j v *
          (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v)
      let lhs := fun ω => ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift B C
      let diag := ∫⁻ ω, ∑' C : clustersOff A ω,
        let c := ((C : Set Site).encard : ℝ≥0∞)
        mergeRate L A C ^ 2 * (c ^ s * finLift (ell p) C + c ^ p * finLift (ell s) C)
        ∂percolationMeasure L β
      let prodLoss := ∫⁻ ω, ∑' C : clustersOff A ω,
        mergeRate L A C * finLift (ell s) C * finLift (ell p) C ∂percolationMeasure L β
      (∀ᵐ ω ∂percolationMeasure L β, Summable (fun C : clustersOff A ω =>
        (mergeRate L A C).toReal * finLift B C)) ∧
      (∀ C : Finset Site,
        (∀ u : Site, Summable (fun v : Site => j u * j v *
          (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v))) ∧
        Summable (fun u : Site => ∑' v : Site, j u * j v *
          (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v))) ∧
      Integrable lhs (percolationMeasure L β) ∧ diag < ⊤ ∧ prodLoss < ⊤ ∧
      (∫ ω, lhs ω ∂percolationMeasure L β) = diag.toReal - prodLoss.toReal)
    (h_fixed_volume_mark_pair_contact_loss_bound : ∀ (i j : ℕ) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let ca := κ / 4
          ∀ m : ℕ, (m = 1 ∨ m = 2) →
            E (fun A C => mark i j A C * Y A C * loss m A C) ≤
                  ENNReal.ofReal (C * lam ^ (1 + ca)))
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset (Fin 6 → ℤ)) (_hAC : Disjoint A C) (m : ℕ) (_hm : 1 ≤ m),
      let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)
      let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
      let Lm := ℓ.toReal / normalizer
      let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
      (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
      ℓ < ⊤ ∧
      Summable (fun x => attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
      ℓ.toReal = ∑' x, attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
      0 ≤ ℓ.toReal ∧
      mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
      (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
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
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let ca := κ / 4
          ∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) →
            let B (A C : Finset Site) :=
              ∑' u : Site, ∑' v : Site, attachWeight L A u * attachWeight L A v *
                (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v)
            let exterior (A : Finset Site) (ω : Bond → Bool) :=
              ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift (B A) C
            let outer := finLift (fun A =>
              (Z (A : Set Site)).toReal ^ i * ∫ ω, exterior A ω ∂percolationMeasure L β)
            let signed := clusterAverageReal L β outer / (G ^ 3 * χ ^ 4 * ζ ^ (s + p - 2))
            E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤
              ENNReal.ofReal (C * lam ^ (1 + ca)) ∧
            E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤
              ENNReal.ofReal (C * lam ^ (1 + ca)) ∧
            (∀ A : Finset Site,
              (∀ᵐ ω ∂percolationMeasure L β, Summable (fun C : clustersOff A ω =>
                (mergeRate L A C).toReal * finLift (B A) C)) ∧
              Integrable (exterior A) (percolationMeasure L β)) ∧
            Integrable (fun ω => outer (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
              (percolationMeasure L β) ∧
            signed ≤ (E (fun A C => mark i (s - 1) A C * Y A C * loss p A C)).toReal +
                (E (fun A C => mark i (p - 1) A C * Y A C * loss s A C)).toReal ∧
            signed ≤ 2 * C * lam ^ (1 + ca) := by
  classical
  choose t ht hτ using fun q : Fin 4 × Fin 4 =>
    h_fixed_volume_mark_pair_contact_loss_bound q.1 q.2 Cb CopAbs δ M c₀ K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨Finset.univ.inf' Finset.univ_nonempty t,
    (Finset.lt_inf'_iff _).2 fun q _ => ht q, ?_⟩
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  choose c hc l hl using fun q : Fin 4 × Fin 4 =>
    hτ q τe hτe (hτle.trans (Finset.inf'_le t (Finset.mem_univ q))) Klook profileOrder
      rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
      Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  let C := Finset.univ.sup' Finset.univ_nonempty c
  let L₀ := max 1 (Finset.univ.sup l)
  have hcC (q : Fin 4 × Fin 4) : c q ≤ C := Finset.le_sup' c (Finset.mem_univ q)
  refine ⟨C, (hc (0, 0)).trans_le (hcC (0, 0)), L₀, ?_⟩
  intro L hL T hstand β hβ hS hT Site G χ ζ lam E Y Z ell loss mark κ ca i j hij s p hs hp
    B exterior outer signed
  have hist := hstand.1
  have hL1 : 1 ≤ L := (le_max_left 1 (Finset.univ.sup l)).trans hL
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hb := (Auxiliary269.lambda_le_of_stopped hL1 hist hβ hS hT).1
  have hlam : 0 < lam := flowLambda_pos hL1 (by linarith) hβ'
  have hG : 0 < G := Auxiliary282.flowG_pos_stopped hL1 hist hβ hS hT
  have hχ : 0 < χ := chiReal_pos hβ'
  have hζ₁ : 1 ≤ ζ := one_le_zetaReal hβ'
  have hζ : 0 < ζ := zero_lt_one.trans_le hζ₁
  have hpow : 0 ≤ lam ^ (1 + ca) := Real.rpow_nonneg hlam.le _
  have hC : 0 < C := (hc (0, 0)).trans_le (hcC (0, 0))
  have hcontact (a b m : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) (hm : m = 1 ∨ m = 2) :
      contact L β a b m ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) := by
    let q : Fin 4 × Fin 4 := (⟨a, by omega⟩, ⟨b, by omega⟩)
    have hLq : l q ≤ L := (Finset.le_sup (Finset.mem_univ q)).trans
      ((le_max_right 1 (Finset.univ.sup l)).trans hL)
    exact (hl q L hLq T hstand β hβ hS hT m hm).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hcC q) hpow))
  have hs₁ : 1 ≤ s := by omega
  have hp₁ : 1 ≤ p := by omega
  let d (n m : ℕ) (A : Finset Site) := exteriorMean L β A (diagTerm L β n m A)
  let q (A : Finset Site) := exteriorMean L β A (prodTerm L β s p A)
  let D := normalizer L β s p
  have hD : 0 < D := by change 0 < G ^ 3 * χ ^ 4 * ζ ^ (s + p - 2); positivity
  let W (A : Finset Site) := weight ζ D i A
  let f (ω : Config) := outer (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal
  let F (g : Finset Site → ℝ≥0∞) (ω : Config) :=
    finLift (fun A => W A * g A) (cluster ω 0)
  have hdiag (A : Finset Site) : exteriorMean L β A
      (fun C => mergeRate L A C ^ 2 * ((C.encard : ℝ≥0∞) ^ s * finLift (Auxiliary2977.MarkedPairDeficitDeletionForcing.ell L β p A) C +
        (C.encard : ℝ≥0∞) ^ p * finLift (Auxiliary2977.MarkedPairDeficitDeletionForcing.ell L β s A) C)) = d s p A + d p s A := by
    simp only [mul_add]
    exact exteriorMean_add A _ _ (diagTerm_infinite s p A)
  have hlocal (A : Finset Site) :
      ((∀ᵐ ω ∂percolationMeasure L β, Summable (fun C : clustersOff A ω =>
        (mergeRate L A C).toReal * finLift (B A) C)) ∧
        Integrable (exterior A) (percolationMeasure L β)) ∧
      d s p A + d p s A < ⊤ ∧
      (∫ ω, exterior A ω ∂percolationMeasure L β) =
        (d s p A + d p s A).toReal - (q A).toReal := by
    let X := exteriorMean L β A
      (fun C => mergeRate L A C ^ 2 * ((C.encard : ℝ≥0∞) ^ s * finLift (Auxiliary2977.MarkedPairDeficitDeletionForcing.ell L β p A) C +
        (C.encard : ℝ≥0∞) ^ p * finLift (Auxiliary2977.MarkedPairDeficitDeletionForcing.ell L β s A) C))
    have h := h_two_root_attachment_deficit_deletion_identity L hL1 β hβ A s p hs₁ hp₁
    obtain ⟨hSum, -, hInt, hFin, -, hEq⟩ := h
    change X < ⊤ at hFin
    change (∫ ω, exterior A ω ∂percolationMeasure L β) = X.toReal - (q A).toReal at hEq
    have hx : X = d s p A + d p s A := hdiag A
    rw [hx] at hFin hEq
    exact ⟨⟨hSum, hInt⟩, hFin, hEq⟩
  have hfinite (m : ℕ) (hm : 1 ≤ m) (A C : Finset Site) (hAC : Disjoint A C) :
      Auxiliary2977.MarkedPairDeficitDeletionForcing.ell L β m A C ≠ ⊤ ∧ mergeRate L A C ≠ ⊤ := by
    have h := h_exterior_deletion_loss_nonneg L hL1 β hβ A C hAC m hm
    exact ⟨h.2.1.ne, h.2.2.2.2.2.1.ne⟩
  have hd₁ : contact L β i (s - 1) p =
      ∫⁻ ω, F (d s p) ω ∂percolationMeasure L β :=
    contact_eq hβ hG hχ hζ i s p hs hp (hfinite p hp₁)
  have hd₂ : contact L β i (p - 1) s =
      ∫⁻ ω, F (d p s) ω ∂percolationMeasure L β := by
    simpa only [F, W, d, D, normalizer, Nat.add_comm p s] using
      contact_eq hβ hG hχ hζ i p s hp hs (hfinite s hs₁)
  have hct₁ := hcontact i (s - 1) p (by omega) (by omega) hp
  have hct₂ := hcontact i (p - 1) s (by omega) (by omega) hs
  have hreal (g : Finset Site → ℝ≥0∞)
      (hg : (∫⁻ ω, F g ω ∂percolationMeasure L β) ≠ ⊤) :
      Integrable (fun ω => (F g ω).toReal) (percolationMeasure L β) ∧
      (∫ ω, (F g ω).toReal ∂percolationMeasure L β) =
        (∫⁻ ω, F g ω ∂percolationMeasure L β).toReal := by
    have hmeas : AEMeasurable (F g) (percolationMeasure L β) :=
      aemeasurable_comp_cluster' hβ _
    exact ⟨integrable_toReal_of_lintegral_ne_top hmeas hg,
      integral_toReal hmeas (ae_lt_top' hmeas hg)⟩
  obtain ⟨hInt₁, hIntEq₁⟩ := hreal (d s p) (hd₁ ▸ (hct₁.trans_lt ENNReal.ofReal_lt_top).ne)
  obtain ⟨hInt₂, hIntEq₂⟩ := hreal (d p s) (hd₂ ▸ (hct₂.trans_lt ENNReal.ofReal_lt_top).ne)
  obtain ⟨hIntq, _⟩ := hreal q (weighted_prod_finite hL1 hβ i s p hs₁ hp₁ hζ₁ hD).ne
  have hpoint : (fun ω => f ω / D) =ᵐ[percolationMeasure L β]
      fun ω => (F (d s p) ω).toReal + (F (d p s) ω).toReal - (F q ω).toReal := by
    filter_upwards [ae_root_finset hβ] with ω hω
    obtain ⟨A, hA, hroot⟩ := hω
    have hrow := hlocal A
    have h₁ : d s p A ≠ ⊤ := ((self_le_add_right _ _).trans_lt hrow.2.1).ne
    have h₂ : d p s A ≠ ⊤ := ((self_le_add_left _ _).trans_lt hrow.2.1).ne
    have hw : (W A).toReal = (Z (A : Set Site)).toReal ^ i / A.card / D := by
      simp [W, weight, Z, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofReal hD.le]
    simp only [f, F, outer, hroot, finLift_coe, ENNReal.toReal_mul, hw,
      encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
      hrow.2.2, ENNReal.toReal_add h₁ h₂]
    ring
  have hInt : Integrable (fun ω => f ω / D) (percolationMeasure L β) :=
    ((hInt₁.add hInt₂).sub hIntq).congr hpoint.symm
  have hSigned : signed ≤ (contact L β i (s - 1) p).toReal + (contact L β i (p - 1) s).toReal := by
    change (∫ ω, f ω ∂percolationMeasure L β) / D ≤ _
    have hsub := integral_sub (hInt₁.add hInt₂) hIntq
    simp only [Pi.add_apply] at hsub
    rw [← integral_div, integral_congr_ae hpoint, hsub, integral_add hInt₁ hInt₂,
      hIntEq₁, hIntEq₂, ← hd₁, ← hd₂]
    exact sub_le_self _ (integral_nonneg fun _ => ENNReal.toReal_nonneg)
  refine ⟨hcontact i (j + s - 1) p (by omega) (by omega) hp,
    hcontact i (j + p - 1) s (by omega) (by omega) hs,
    fun A => (hlocal A).1, ?_, hSigned, ?_⟩
  · change Integrable f (percolationMeasure L β)
    exact (hInt.const_mul D).congr (Eventually.of_forall fun ω => by
      change D * (f ω / D) = f ω
      rw [mul_div_cancel₀ _ hD.ne'])
  · have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hct₁
    have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hct₂
    rw [ENNReal.toReal_ofReal (mul_nonneg hC.le hpow)] at h₁ h₂
    exact hSigned.trans (by linarith)

end Z6

end
