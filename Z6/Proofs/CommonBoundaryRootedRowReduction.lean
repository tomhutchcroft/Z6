module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Foundations.TreeGraphBounds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.EntryTwoRootDeficitBounds
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Bridge.Critical
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.CommonBoundaryRootedRowReductionAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Assembly.BetaLeFlowB

/-! # Rooted row bound for the common boundary -/

public section

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

private theorem closeAt_mono_fixed (U : Finset Site) : Monotone (closeAt U) := by
  intro ω η h e
  unfold closeAt
  split_ifs
  · exact le_rfl
  · exact h e

private theorem twoPointOff_event (L : ℕ) (β : ℝ≥0) (U : Finset Site) (a x : Site) :
    percolationMeasure L β {ω | x ∈ clusterOff U ω a} = twoPointOff L β U a x := by
  rfl

private theorem mixed_three (L : ℕ) (β : ℝ≥0) (U : Finset Site) (a b c : Site) :
    percolationMeasure L β {ω | b ∈ clusterOff U ω a ∧ c ∈ clusterOff U ω a} ≤
      ∑' z, twoPointOff L β U a z * twoPoint L β (z - b) * twoPoint L β (z - c) := by
  classical
  by_cases ha : a ∈ U
  · simp [clusterOff_of_mem ha]
  let E (z : Site) (i : Fin 3) : Set Config :=
    ![{ω | z ∈ clusterOff U ω a}, {ω | b ∈ cluster ω z}, {ω | c ∈ cluster ω z}] i
  have hE (z : Site) (i : Fin 3) : IsUpperSet (E z i) := by
    fin_cases i
    · intro ω η h hω
      exact ⟨ha, isUpperSet_connection a z (closeAt_mono_fixed U h) hω.2⟩
    · exact isUpperSet_connection z b
    · exact isUpperSet_connection z c
  have hsub : {ω | b ∈ clusterOff U ω a ∧ c ∈ clusterOff U ω a} ⊆
      ⋃ z, DisjointFamily (E z) Finset.univ := by
    intro ω hω
    have hh : ∀ i : Fin 2, (![b,c] : Fin 2 → Site) i ∈ cluster (closeAt U ω) a := by
      intro i
      fin_cases i
      · exact hω.1.2
      · exact hω.2.2
    obtain ⟨H, hH, z, t, F, hz, ht, hp, hF, hd⟩ := tree_witnesses (by norm_num) hh
    have hshape : H = {{0}, {1}, Finset.univ} := Auxiliary13.shape_two ⟨H, hH⟩
    let arms : Fin 3 → Finset (Fin 2) := ![Finset.univ,{0},{1}]
    have hm (i : Fin 3) : arms i ∈ H := by
      rw [hshape]
      fin_cases i <;> simp [arms]
    have hi : Function.Injective arms := by decide
    have hparent (i : Fin 2) : t {i} = z Finset.univ := by
      apply hp _ (TreeGraph.sing_mem ⟨H, hH⟩ i) _ (TreeGraph.univ_mem ⟨H, hH⟩)
      · fin_cases i <;> decide
      · intro C hC ⟨h₁, h₂⟩
        have hc₁ := Finset.card_lt_card h₁
        have hc₂ := Finset.card_lt_card h₂
        simp at hc₁ hc₂
        omega
    refine Set.mem_iUnion.mpr ⟨z Finset.univ, F ∘ arms, ?_, ?_⟩
    · intro i _ j _ hij
      exact hd _ (hm i) _ (hm j) (fun h => hij (hi h))
    · intro i _
      obtain ⟨hopen, hforce⟩ := hF (arms i) (hm i)
      refine ⟨fun e he => Bool.le_iff_imp.mp (Auxiliary13.closeAt_le U ω e) (hopen e he), ?_⟩
      intro η hη
      fin_cases i
      · have hkeep : ∀ e ∈ F (arms 0), closeAt U η e = true := by
          intro e he
          have ho := hopen e he
          by_cases H : ∃ u ∈ U, u ∈ e.1
          · simp [closeAt, H] at ho
          · simpa [closeAt, H] using hη e he
        exact ⟨ha, by simpa [arms, ht] using hforce (closeAt U η) hkeep⟩
      · simpa [E, arms, hparent 0, hz 0] using hforce η hη
      · simpa [E, arms, hparent 1, hz 1] using hforce η hη
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  refine tsum_le_tsum fun z => (percolationMeasure_disjointFamily_le L β (hE z) Finset.univ).trans_eq ?_
  simp [Fin.prod_univ_three, E, twoPointOff_event, Auxiliary13.percolationMeasure_mem_cluster,
    Auxiliary13.twoPoint_sub_comm L β b z, Auxiliary13.twoPoint_sub_comm L β c z, mul_assoc]

private theorem cluster_three_weight (L : ℕ) (β : ℝ≥0) (U : Finset Site) (a b c : Site) :
    (∑' C : Finset Site, if a ∈ C ∧ b ∈ C ∧ c ∈ C then Auxiliary93.shapeProb L β U C else 0) ≤
      percolationMeasure L β {ω | b ∈ clusterOff U ω a ∧ c ∈ clusterOff U ω a} := by
  classical
  let E : Set Config := {ω | b ∈ clusterOff U ω a ∧ c ∈ clusterOff U ω a}
  have hm : MeasurableSet E := (Auxiliary257.measurableSet_mem_clusterOff _ _ _).inter
    (Auxiliary257.measurableSet_mem_clusterOff _ _ _)
  rw [← show (∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂percolationMeasure L β) =
    percolationMeasure L β E by rw [lintegral_indicator_const hm, one_mul]]
  rw [show (∑' C : Finset Site, if a ∈ C ∧ b ∈ C ∧ c ∈ C then Auxiliary93.shapeProb L β U C else 0) =
      ∑' C : Finset Site, Auxiliary93.shapeProb L β U C * (if a ∈ C ∧ b ∈ C ∧ c ∈ C then 1 else 0) by
        exact tsum_congr fun C => by split_ifs <;> simp,
    ← Auxiliary93.shape_lintegral]
  apply lintegral_mono
  intro ω
  dsimp only
  by_cases he : ∃ C : Finset Site, (C : Set Site) ∈ clustersOff U ω ∧ a ∈ C ∧ b ∈ C ∧ c ∈ C
  · obtain ⟨C, hC, ha, hb, hc⟩ := he
    have hCa := (Auxiliary93.mem_shape_event ha).mp hC
    have hE : ω ∈ E := ⟨hCa.symm ▸ (show b ∈ (C : Set Site) from hb),
      hCa.symm ▸ (show c ∈ (C : Set Site) from hc)⟩
    rw [tsum_eq_single C]
    · simp [hC, ha, hb, hc, Set.indicator_of_mem hE]
    · intro D hD
      by_cases hd : (D : Set Site) ∈ clustersOff U ω ∧ a ∈ D ∧ b ∈ D ∧ c ∈ D
      · have hDa := (Auxiliary93.mem_shape_event hd.2.1).mp hd.1
        exact (hD (Finset.coe_injective (hDa.symm.trans hCa))).elim
      · by_cases hd' : (D : Set Site) ∈ clustersOff U ω
        · have hm : ¬(a ∈ D ∧ b ∈ D ∧ c ∈ D) := fun h => hd ⟨hd', h⟩
          rw [ite_eq_left hd', ite_eq_right hm]
        · simp [hd']
  · have H (C : Finset Site) : (if (C : Set Site) ∈ clustersOff U ω then
        if a ∈ C ∧ b ∈ C ∧ c ∈ C then (1 : ℝ≥0∞) else 0 else 0) = 0 := by
      by_cases hC : (C : Set Site) ∈ clustersOff U ω
      · have hm : ¬(a ∈ C ∧ b ∈ C ∧ c ∈ C) := fun h => he ⟨C, hC, h⟩
        rw [ite_eq_left hC, ite_eq_right hm]
      · simp [hC]
    simp only [H, tsum_zero, zero_le]

private theorem tsum_indicator_eq_sum (C : Finset Site) (g : Site → ℝ≥0∞) :
    (∑' x, if x ∈ C then g x else 0) = ∑ x ∈ C, g x := by
  classical
  rw [tsum_eq_sum (s := C)]
  · exact Finset.sum_congr rfl fun x hx => ite_eq_left hx
  · intro x hx
    simp [hx]

private theorem tsum_triple_prod (f g k : Site → ℝ≥0∞) :
    (∑' p : Site × Site × Site, f p.1 * g p.2.1 * k p.2.2) =
      (∑' a, f a) * (∑' b, g b) * ∑' c, k c := by
  simp only [tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private theorem middle_weight_le (L : ℕ) (β : ℝ≥0) (U : Finset Site)
    (f g k : Site → ℝ≥0∞) :
    (∑' C : Finset Site, Auxiliary93.shapeProb L β U C *
        (∑ a ∈ C, f a) * (∑ b ∈ C, g b) * (∑ c ∈ C, k c)) ≤
      ∑' z, (∑' a, f a * twoPointOff L β U a z) *
        (∑' b, g b * twoPoint L β (z - b)) * ∑' c, k c * twoPoint L β (z - c) := by
  classical
  calc
    _ = ∑' C : Finset Site, ∑' p : Site × Site × Site,
        (if p.1 ∈ C ∧ p.2.1 ∈ C ∧ p.2.2 ∈ C then Auxiliary93.shapeProb L β U C else 0) *
          (f p.1 * g p.2.1 * k p.2.2) := by
      refine tsum_congr fun C => ?_
      conv_rhs =>
        congr
        ext p
        rw [show (if p.1 ∈ C ∧ p.2.1 ∈ C ∧ p.2.2 ∈ C then Auxiliary93.shapeProb L β U C else 0) *
            (f p.1 * g p.2.1 * k p.2.2) =
              Auxiliary93.shapeProb L β U C * ((if p.1 ∈ C then f p.1 else 0) *
                (if p.2.1 ∈ C then g p.2.1 else 0) * (if p.2.2 ∈ C then k p.2.2 else 0)) by
          by_cases ha : p.1 ∈ C <;> by_cases hb : p.2.1 ∈ C <;> by_cases hc : p.2.2 ∈ C <;>
            simp [ha, hb, hc]]
      rw [ENNReal.tsum_mul_left, tsum_triple_prod
        (fun a => if a ∈ C then f a else 0) (fun b => if b ∈ C then g b else 0)
        (fun c => if c ∈ C then k c else 0)]
      simp only [tsum_indicator_eq_sum, mul_assoc]
    _ ≤ ∑' p : Site × Site × Site, ∑' z, (f p.1 * twoPointOff L β U p.1 z) *
          (g p.2.1 * twoPoint L β (z - p.2.1)) * (k p.2.2 * twoPoint L β (z - p.2.2)) := by
      rw [tsum_comm]
      refine tsum_le_tsum fun p => ?_
      rw [ENNReal.tsum_mul_right]
      refine (mul_le_mul_left ((cluster_three_weight L β U p.1 p.2.1 p.2.2).trans
        (mixed_three L β U p.1 p.2.1 p.2.2)) _).trans_eq ?_
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr fun z => by ac_rfl
    _ = _ := by
      rw [tsum_comm]
      exact tsum_congr fun z => tsum_triple_prod (fun a => f a * twoPointOff L β U a z)
        (fun b => g b * twoPoint L β (z - b)) (fun c => k c * twoPoint L β (z - c))

private theorem cancel_moment_weight {X B : ℝ≥0∞} (hfin : X < ⊤)
    (hX : X ≤ B * X ^ (99/100 : ℝ)) : X ^ (1/100 : ℝ) ≤ B := by
  by_cases hn : X = 0
  · simp [hn]
  have hc₀ := (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hn)
    (by norm_num : (0 : ℝ) ≤ 99/100)).ne'
  have hcT := (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 99/100) hfin.ne).ne
  refine (ENNReal.mul_le_mul_iff_left hc₀ hcT).mp ?_
  rwa [← ENNReal.rpow_add _ _ hn hfin.ne,
    show (1/100 + 99/100 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

open scoped Pointwise in
private theorem overlap_moment_from_tests {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (R : Set Site × Site → ℝ≥0∞) (D : ℝ≥0∞)
    (htest : ∀ f : Set Site → ℝ≥0∞, (∀ (A : Set Site) (z : Site), f (z +ᵥ A) = f A) →
      volumeBiased L β (fun A => boundaryOverlapWeight L β A * f A) ≤
        D * ∫⁻ p, f p.1 * R p ∂rootedLaw L β) :
    (volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ))) ^ (1/100 : ℝ) ≤
      D * (∫⁻ p, R p ^ (100 : ℝ) ∂rootedLaw L β) ^ (1/100 : ℝ) := by
  let μ := rootedLaw L β
  let κ := boundaryOverlapWeight L β
  let B := D * (∫⁻ p, R p ^ (100 : ℝ) ∂μ) ^ (1/100 : ℝ)
  let k (n : ℕ) (A : Set Site) : ℝ≥0∞ := min (κ A) n
  let X (n : ℕ) := ∫⁻ p : Set Site × Site, k n p.1 ^ (100 : ℕ) ∂μ
  have hcap (n : ℕ) : X n ^ (1/100 : ℝ) ≤ B := by
    have hfin : X n < ⊤ := by
      let _ := isProbabilityMeasure_rootedLaw hβ
      have hle : X n ≤ ∫⁻ _ : Set Site × Site, (n : ℝ≥0∞) ^ (100 : ℕ) ∂rootedLaw L β := by
        apply lintegral_mono
        intro p
        exact pow_le_pow_left' (min_le_right (κ p.1) _) _
      rw [lintegral_const, measure_univ, mul_one] at hle
      exact hle.trans_lt (ENNReal.pow_lt_top (ENNReal.natCast_lt_top n))
    let f (A : Set Site) := k n A ^ (99 : ℕ)
    have hf (A : Set Site) (z : Site) : f (z +ᵥ A) = f A := by
      have hκ : κ (z +ᵥ A) = κ A := by
        dsimp only [κ, boundaryOverlapWeight]
        rw [translationClass_vadd]
      simp only [f, k, hκ]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
      (p := 100) (q := 100 / 99) (by norm_num [Real.holderConjugate_iff])
      (Auxiliary257.aemeasurable_rootedLaw L β R)
      (Auxiliary257.aemeasurable_rootedLaw L β (fun p => f p.1))
    have hpow (A : Set Site) : f A ^ (100 / 99 : ℝ) = k n A ^ (100 : ℕ) := by
      change (k n A ^ (99 : ℕ)) ^ (100 / 99 : ℝ) = _
      rw [← ENNReal.rpow_natCast _ 99, ← ENNReal.rpow_mul,
        show ((99 : ℕ) : ℝ) * (100 / 99) = (100 : ℕ) by norm_num, ENNReal.rpow_natCast]
    have hholder : (∫⁻ p, f p.1 * R p ∂μ) ≤
        (∫⁻ p, R p ^ (100 : ℝ) ∂μ) ^ (1/100 : ℝ) * X n ^ (99/100 : ℝ) := by
      simp only [Pi.mul_apply, hpow, show (1 / (100 / 99) : ℝ) = 99/100 by norm_num] at hH
      simp_rw [mul_comm (f _)]
      exact hH
    have hX : X n ≤ B * X n ^ (99/100 : ℝ) := by
      calc
        X n = volumeBiased L β (fun A => k n A ^ (100 : ℕ)) :=
          Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => k n A ^ (100 : ℕ))
        _ ≤ volumeBiased L β (fun A => κ A * f A) := by
          unfold volumeBiased
          apply ENNReal.div_le_div_right
          apply lintegral_mono
          intro ω
          apply mul_le_mul_right
          change k n (cluster ω 0) ^ (100 : ℕ) ≤ κ (cluster ω 0) * k n (cluster ω 0) ^ (99 : ℕ)
          rw [show (100 : ℕ) = 99 + 1 by decide, pow_succ']
          exact mul_le_mul_left (min_le_left (κ _) _) _
        _ ≤ D * (∫⁻ p, f p.1 * R p ∂μ) := htest f hf
        _ ≤ _ := by
          dsimp only [B]
          rw [mul_assoc]
          exact mul_le_mul_right hholder _
    exact cancel_moment_weight hfin hX
  have hm (p : Set Site × Site) : (⨆ n : ℕ, k n p.1 ^ (100 : ℕ)) = κ p.1 ^ (100 : ℕ) := by
    simp_rw [← ENNReal.rpow_natCast]
    rw [← ENNReal.iSup_rpow_of_pos (by norm_num : 0 < ((100 : ℕ) : ℝ))]
    congr 1
    change (⨆ n : ℕ, κ p.1 ⊓ (n : ℝ≥0∞)) = κ p.1
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hmono : Monotone (fun (n : ℕ) (p : Set Site × Site) => k n p.1 ^ (100 : ℕ)) :=
    fun _ _ h p => pow_le_pow_left' (min_le_min_left (κ p.1) (by exact_mod_cast h)) _
  rw [← Auxiliary257.lintegral_fst_rootedLaw hβ]
  change (∫⁻ p, κ p.1 ^ (100 : ℕ) ∂μ) ^ (1/100 : ℝ) ≤ B
  simp_rw [← hm]
  rw [lintegral_iSup' (fun n => Auxiliary257.aemeasurable_rootedLaw L β _) (ae_of_all _ fun p _ _ h => hmono h p),
    ENNReal.iSup_rpow_of_pos (by norm_num : (0 : ℝ) < 1/100)]
  exact iSup_le hcap

private noncomputable def j (L : ℕ) (x : Site) : ℝ≥0∞ := ENNReal.ofReal (interaction L x)

private noncomputable def incoming (L : ℕ) (β : ℝ≥0) (x : Site) : ℝ≥0∞ :=
  ∑' z, j L z * ENNReal.ofReal (normalizedTwoPoint L β (x - z))

private noncomputable def testKernel (L : ℕ) (β : ℝ≥0) (x : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (corrLength L β ^ 6) * incoming L β x *
    ∑' z, incoming L β z * ENNReal.ofReal (markedKernel L β (x - z))

private theorem j_mass {L : ℕ} (hL : 1 ≤ L) : ∑' x, j L x = 1 := by
  rw [show (∑' x, j L x) = ∑' x, ENNReal.ofReal (interaction L x) from rfl,
    ← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L) (Bridge.summable_interaction L),
    Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]

private theorem incoming_mass {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : ∑' x, incoming L β x = 1 := by
  unfold incoming
  rw [tsum_comm]
  have ht : ∑' x, ENNReal.ofReal (normalizedTwoPoint L β x) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L β)
      (summable_normalizedTwoPoint hβ), tsum_normalizedTwoPoint hβ, ENNReal.ofReal_one]
  have htr (z : Site) : (∑' x, ENNReal.ofReal (normalizedTwoPoint L β (x - z))) = 1 :=
    ((Equiv.subRight z).tsum_eq (fun x => ENNReal.ofReal (normalizedTwoPoint L β x))).trans ht
  simp only [ENNReal.tsum_mul_left, htr, mul_one]
  exact j_mass hL

private theorem testKernel_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    testKernel L β x ≤ ENNReal.ofReal (corrLength L β ^ 6) := by
  have hq (y : Site) : ENNReal.ofReal (markedKernel L β y) ≤ 1 := by
    have hM := ENNReal.toReal_mono (volumeSecondMoment_lt_top hβ).ne
      ((Auxiliary474.marked_le_chi L β y).trans (susceptibility_le_volumeSecondMoment L β))
    have hz : 0 < (volumeSecondMoment L β).toReal :=
      ENNReal.toReal_pos ((zero_lt_one.trans_le (one_le_susceptibility L β)).trans_le
        (susceptibility_le_volumeSecondMoment L β)).ne' (volumeSecondMoment_lt_top hβ).ne
    exact ENNReal.ofReal_le_one.mpr ((div_le_one₀ hz).mpr hM)
  unfold testKernel
  calc
    _ ≤ ENNReal.ofReal (corrLength L β ^ 6) * 1 * 1 := by
      gcongr
      · exact (le_tsum (incoming L β) x).trans_eq (incoming_mass hL hβ)
      · refine (tsum_le_tsum fun z => mul_le_mul_right (hq (x-z)) _).trans_eq ?_
        simp only [mul_one, incoming_mass hL hβ]
    _ = _ := by rw [mul_one, mul_one]

private theorem attach_total {L : ℕ} (hL : 1 ≤ L) (A : Finset Site) : ∑' a : Site, ENNReal.ofReal (attachWeight L A a) = A.card := by
  classical
  have hJ (v : Site) : (∑' a, j L (a - v)) = 1 := ((Equiv.subRight v).tsum_eq _).trans (j_mass hL)
  simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg _ _)]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  change (∑ v ∈ A, ∑' a, j L (a - v)) = _
  simp only [hJ, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem rate_pointwise_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Set Site) (w : Site) :
    let X := ENNReal.ofReal (corrLength L β ^ 6)
    let χ := susceptibility L β
    explorationRateNorm L β β (testKernel L β) A w ≤
      (X / χ ^ 3 * (χ * X)) * (A.encard : ℝ≥0∞) := by
  classical
  let X := ENNReal.ofReal (corrLength L β ^ 6)
  let χ := susceptibility L β
  by_cases ha : A.Finite
  · obtain ⟨A, rfl⟩ := ha.exists_finset_coe
    unfold explorationRateNorm explorationRate
    rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    change X / χ ^ 3 * _ ≤ (X / χ ^ 3 * (χ * X)) * A.card
    rw [mul_assoc]
    apply mul_le_mul_right
    calc
      _ ≤ ∑' a : {a : Site // a ∉ A}, ENNReal.ofReal (attachWeight L A a) * (χ * X) := by
        refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
        change _ ≤ susceptibility L β * X
        rw [← tsum_twoPoint L β, ← ENNReal.tsum_mul_right]
        refine (tsum_le_tsum fun b => ?_).trans_eq
          ((Equiv.subRight (a : Site)).tsum_eq (fun z => twoPoint L β z * X))
        exact mul_le_mul' (Auxiliary227.twoPointOff_le_twoPoint L β A a b) (testKernel_le hL hβ _)
      _ ≤ (∑' a : Site, ENNReal.ofReal (attachWeight L A a) * (χ * X)) := by
        change (∑' a : ↥({a : Site | a ∉ A} : Set Site),
          ENNReal.ofReal (attachWeight L A a) * (χ * X)) ≤ _
        rw [tsum_subtype {a : Site | a ∉ A} (fun a => ENNReal.ofReal (attachWeight L A a) * (χ * X))]
        refine tsum_le_tsum fun a => ?_
        by_cases ha' : a ∈ A <;> simp [Set.indicator, ha']
      _ = (χ * X) * A.card := by rw [ENNReal.tsum_mul_right, attach_total hL A, mul_comm]
  · simp [explorationRateNorm, explorationRate, finLift, ha]

private theorem rate_moment_finite {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ p, (explorationRateNorm L β β (testKernel L β) p.1 p.2) ^ (100 : ℝ)
      ∂rootedLaw L β) ^ (1/100 : ℝ) < ⊤ := by
  classical
  let X := ENNReal.ofReal (corrLength L β ^ 6)
  let χ := susceptibility L β
  let D := X / χ ^ 3 * (χ * X)
  have hD : D < ⊤ := by
    have hχ : χ ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    exact ENNReal.mul_lt_top (ENNReal.div_lt_top ENNReal.ofReal_ne_top
      (pow_ne_zero _ hχ)) (ENNReal.mul_lt_top (susceptibility_lt_top hβ) ENNReal.ofReal_lt_top)
  have hle :
      (∫⁻ p, (explorationRateNorm L β β (testKernel L β) p.1 p.2) ^ (100 : ℝ)
        ∂rootedLaw L β) ≤
        ∫⁻ p : Set Site × Site, (D * (p.1.encard : ℝ≥0∞)) ^ (100 : ℝ) ∂rootedLaw L β := by
    apply lintegral_mono
    intro p
    exact ENNReal.rpow_le_rpow (rate_pointwise_le hL hβ p.1 p.2) (by norm_num)
  apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
  apply ne_top_of_le_ne_top _ hle
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 100)]
  rw [lintegral_const_mul'' _ (Auxiliary257.aemeasurable_rootedLaw L β _),
    Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => (A.encard : ℝ≥0∞) ^ (100 : ℝ))]
  refine ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hD.ne).ne ?_
  unfold volumeBiased
  have hc : (fun ω : Config => ((cluster ω 0).encard : ℝ≥0∞) *
      ((cluster ω 0).encard : ℝ≥0∞) ^ (100 : ℝ)) =
        fun ω => ((cluster ω 0).encard : ℝ≥0∞) ^ (101 : ℕ) := by
    funext ω
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← pow_succ', show (100 + 1 : ℕ) = 101 by decide]
  rw [hc, ← volumeMoment]
  exact (ENNReal.div_lt_top (volumeMoment_lt_top hβ 101).ne
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne').ne

private noncomputable def rawIncoming (L : ℕ) (β : ℝ≥0) (x : Site) : ℝ≥0∞ :=
  ∑' v, j L v * twoPoint L β (x - v)

private noncomputable def rawTest (L : ℕ) (β : ℝ≥0) (x : Site) : ℝ≥0∞ :=
  rawIncoming L β x * ∑' v, rawIncoming L β v * volumeMarkedTwoPoint L β (x - v)

private theorem attach_finset (L : ℕ) (C : Finset Site) (w : Site) :
    Auxiliary259.attach L C w = ∑ c ∈ C, j L (w - c) := by
  unfold Auxiliary259.attach attachWeight j
  exact ENNReal.ofReal_sum_of_nonneg (fun c _ => Bridge.interaction_nonneg L (w - c))

private theorem incoming_arm (L : ℕ) (β : ℝ≥0) (z w : Site) :
    (∑' c, j L (w - c) * twoPoint L β (z - c)) = rawIncoming L β (z - w) := by
  unfold rawIncoming
  refine (tsum_congr fun c => ?_).trans
    ((Equiv.subRight w).tsum_eq fun v => j L v * twoPoint L β (z - w - v))
  simp only [Equiv.subRight_apply, show z - w - (c - w) = z - c by abel, j]
  rw [← neg_sub c w, Bridge.interaction_neg]

private theorem distal_arm (L : ℕ) (β : ℝ≥0) (z w : Site) :
    (∑' c, (∑' v, j L (v - c) * volumeMarkedTwoPoint L β (v - w)) *
        twoPoint L β (z - c)) =
      ∑' v, rawIncoming L β v * volumeMarkedTwoPoint L β (z - w - v) := by
  calc
    _ = ∑' v, (∑' c, j L (v - c) * twoPoint L β (z - c)) *
        volumeMarkedTwoPoint L β (v - w) := by
      simp only [← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      exact tsum_congr fun v => tsum_congr fun c => by ac_rfl
    _ = _ := by
      simp_rw [incoming_arm]
      refine (tsum_congr fun v => ?_).trans ((Equiv.subLeft z).tsum_eq
        fun u => rawIncoming L β u * volumeMarkedTwoPoint L β (z - w - u))
      simp only [Equiv.subLeft_apply, show z - w - (z - v) = v - w by abel]

private theorem middleRow_le_exploration (L : ℕ) (β : ℝ≥0) (A : Finset Site) (w : Site) :
    Auxiliary259.middleRow L β A w ≤ explorationRate L β (rawTest L β) A w := by
  classical
  have hm (C : Finset Site) : mergeRate L A C = ∑ a ∈ C, Auxiliary259.attach L A a := by
    rw [Auxiliary49.mergeRate_finite_left]
    change (∑' a : (C : Set Site), Auxiliary259.attach L A a) = _
    rw [tsum_fintype]
    exact Finset.sum_finset_coe (Auxiliary259.attach L A) C
  have ha (C : Finset Site) : Auxiliary259.markedArm L β C w =
      ∑ c ∈ C, ∑' v, j L (v - c) * volumeMarkedTwoPoint L β (v - w) := by
    simp only [Auxiliary259.markedArm, attach_finset, Finset.sum_mul,
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  have hout (z : Site) : (∑' a, Auxiliary259.attach L A a * twoPointOff L β A a z) =
      ∑' a : {a : Site // a ∉ A}, Auxiliary259.attach L A a * twoPointOff L β A a z := by
    change _ = (∑' a : ↥({a : Site | a ∉ A} : Set Site), Auxiliary259.attach L A a * twoPointOff L β A a z)
    rw [tsum_subtype {a : Site | a ∉ A} (fun a => Auxiliary259.attach L A a * twoPointOff L β A a z)]
    refine tsum_congr fun a => ?_
    by_cases h : a ∈ A
    · simp [Set.indicator, h, twoPointOff, clusterOff_of_mem h]
    · simp [Set.indicator, h]
  unfold Auxiliary259.middleRow
  simp only [hm, attach_finset L _ w, ha]
  refine (middle_weight_le L β A (Auxiliary259.attach L A) (fun b => j L (w-b))
    (fun c => ∑' v, j L (v-c) * volumeMarkedTwoPoint L β (v-w))).trans_eq ?_
  simp_rw [incoming_arm, distal_arm, hout]
  unfold explorationRate
  rw [finLift_coe]
  calc
    _ = ∑' z, ∑' a : {a : Site // a ∉ A}, Auxiliary259.attach L A a * twoPointOff L β A a z *
        rawTest L β (z - w) := by
      refine tsum_congr fun z => ?_
      rw [mul_assoc]
      change (∑' a : {a : Site // a ∉ A}, _) * rawTest L β (z - w) = _
      rw [ENNReal.tsum_mul_right]
    _ = _ := by
      rw [tsum_comm]
      refine tsum_congr fun a => ?_
      simp only [Auxiliary259.attach, mul_assoc, ENNReal.tsum_mul_left]

private theorem rawTest_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (x : Site) :
    rawTest L β x = (susceptibility L β ^ 2 * volumeMoment L β 2 /
      ENNReal.ofReal (corrLength L β ^ 6)) * testKernel L β x := by
  let χ := susceptibility L β
  let m₂ := volumeMoment L β 2
  let X := ENNReal.ofReal (corrLength L β ^ 6)
  have hχ₀ : χ ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hχT : χ ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hm₀ : m₂ ≠ 0 := ((zero_lt_one.trans_le (one_le_susceptibility L β)).trans_le
    (susceptibility_le_volumeSecondMoment L β)).ne'
  have hmT : m₂ ≠ ⊤ := (volumeMoment_lt_top hβ 2).ne
  have hτ (v : Site) : χ * ENNReal.ofReal (normalizedTwoPoint L β v) = twoPoint L β v := by
    unfold normalizedTwoPoint
    rw [chiReal_coe]
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hχ₀ hχT),
      ENNReal.ofReal_toReal hχT,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (twoPoint_le_one L β v)),
      ENNReal.mul_div_cancel hχ₀ hχT]
  have hq (v : Site) : m₂ * ENNReal.ofReal (markedKernel L β v) = volumeMarkedTwoPoint L β v := by
    unfold markedKernel
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hm₀ hmT), ENNReal.ofReal_toReal hmT,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hχT (Auxiliary474.marked_le_chi L β v)),
      ENNReal.mul_div_cancel hm₀ hmT]
  have hI (v : Site) : rawIncoming L β v = χ * incoming L β v := by
    unfold rawIncoming incoming
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => by rw [mul_left_comm, hτ]
  have hX : X ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hξ _)).ne'
  calc
    _ = (χ ^ 2 * m₂) *
        (incoming L β x * ∑' z, incoming L β z * ENNReal.ofReal (markedKernel L β (x-z))) := by
      unfold rawTest
      simp_rw [hI, ← hq]
      simp only [pow_two, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun z => by ac_rfl
    _ = _ := by
      unfold testKernel
      change _ = χ ^ 2 * m₂ / X * (X * incoming L β x * _)
      rw [mul_assoc X, ← mul_assoc (χ ^ 2 * m₂ / X) X,
        ENNReal.div_mul_cancel hX ENNReal.ofReal_ne_top]

private theorem middleRow_normalized {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    (A : Set Site) (w : Site) :
    finLift (fun A => Auxiliary259.middleRow L β A w) A ≤
      (susceptibility L β ^ 2 * volumeMoment L β 2 / ENNReal.ofReal (corrLength L β ^ 6) *
        (susceptibility L β ^ 3 / ENNReal.ofReal (corrLength L β ^ 6))) *
        explorationRateNorm L β β (testKernel L β) A w := by
  classical
  let χ := susceptibility L β
  let X := ENNReal.ofReal (corrLength L β ^ 6)
  let b := χ ^ 2 * volumeMoment L β 2 / X
  by_cases hf : A.Finite
  · obtain ⟨A, rfl⟩ := hf.exists_finset_coe
    rw [finLift_coe]
    refine (middleRow_le_exploration L β A w).trans_eq ?_
    have hb : explorationRate L β (rawTest L β) A w =
        b * explorationRate L β (testKernel L β) A w := by
      unfold explorationRate
      simp only [finLift_coe]
      simp_rw [rawTest_eq hβ hξ, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun a => tsum_congr fun z => by unfold b χ X; ac_rfl
    rw [hb]
    have hχ₀ : χ ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    have hχT : χ < ⊤ := susceptibility_lt_top hβ
    have hX₀ : X ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hξ _)).ne'
    have he : χ ^ 3 / X * (X / χ ^ 3) = 1 := by
      rw [ENNReal.div_mul_div_cancel hX₀ ENNReal.ofReal_ne_top,
        ENNReal.div_self (pow_ne_zero _ hχ₀) (ENNReal.pow_lt_top hχT).ne]
    change b * explorationRate L β (testKernel L β) A w =
      b * (χ ^ 3 / X) * (X / χ ^ 3 * explorationRate L β (testKernel L β) A w)
    rw [← mul_assoc, mul_assoc b, he, mul_one]
  · simp [finLift, hf]

private theorem factor_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hξ : 0 < corrLength L β) {N : ℝ} (hN : (β : ℝ) ≤ N) :
    ((β : ℝ≥0∞) * susceptibility L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)) *
        (susceptibility L β ^ 2 * volumeMoment L β 2 / ENNReal.ofReal (corrLength L β ^ 6) *
          (susceptibility L β ^ 3 / ENNReal.ofReal (corrLength L β ^ 6))) ≤
      ENNReal.ofReal ((N / continuumC4 ^ 2) * flowLambda L β ^ 2 /
        (flowG L β ^ 2 * flowV L β ^ 3)) := by
  let χ := chiReal L β
  let m₂ := (volumeMoment L β 2).toReal
  let ξ := corrLength L β
  let G := flowG L β
  let V := flowV L β
  let d := flowLambda L β
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < χ := chiReal_pos hβ'
  have hV : 0 < V := flowV_pos hβ'
  have hC : 0 < continuumC4 := by unfold continuumC4; positivity
  have hχE : ENNReal.ofReal χ = susceptibility L β := by
    rw [show χ = chiReal L β from rfl, chiReal_coe,
      ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hmE : ENNReal.ofReal m₂ = volumeMoment L β 2 :=
    ENNReal.ofReal_toReal (volumeMoment_lt_top hβ 2).ne
  have hm : m₂ = V * χ ^ 3 := by
    dsimp only [m₂, V, χ]
    rw [volumeMoment_two, volumeSecondMoment_toReal_eq hβ, flowV]
    field_simp
  have hd : d = continuumC4 * (V ^ 2 / (ξ ^ 2 / χ) ^ 3) := by
    dsimp only [d, V, ξ, χ]
    rw [flowLambda, corrLength_sq]
    rfl
  have ha : 0 < G ^ 2 * χ ^ 3 := mul_pos (pow_pos hG _) (pow_pos hχ _)
  have hξ6 : 0 < ξ ^ 6 := pow_pos hξ _
  have hB : 0 ≤ (β : ℝ) * χ / (G ^ 2 * χ ^ 3) :=
    div_nonneg (mul_nonneg β.coe_nonneg hχ.le) ha.le
  have hD : 0 ≤ χ ^ 2 * m₂ / ξ ^ 6 :=
    div_nonneg (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) hξ6.le
  calc
    _ = ENNReal.ofReal (((β : ℝ) * χ / (G ^ 2 * χ ^ 3)) *
          (χ ^ 2 * m₂ / ξ ^ 6 * (χ ^ 3 / ξ ^ 6))) := by
      rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hD, ENNReal.ofReal_div_of_pos ha,
        ENNReal.ofReal_div_of_pos hξ6, ENNReal.ofReal_div_of_pos hξ6,
        ENNReal.ofReal_mul β.coe_nonneg, ENNReal.ofReal_mul (sq_nonneg χ),
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow hχ.le, ENNReal.ofReal_pow hχ.le, hχE, hmE]
    _ = ENNReal.ofReal (((β : ℝ) / continuumC4 ^ 2) * d ^ 2 / (G ^ 2 * V ^ 3)) := by
      congr 1
      rw [hm, hd]
      field_simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

private theorem rooted_moment_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hξ : 0 < corrLength L β)
    {N : ℝ} (hN : (β : ℝ) ≤ N) :
    (volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ))) ^ (1/100 : ℝ) ≤
      ENNReal.ofReal ((N / continuumC4 ^ 2) * flowLambda L β ^ 2 / (flowG L β ^ 2 * flowV L β ^ 3)) *
        (∫⁻ p, (explorationRateNorm L β β (testKernel L β) p.1 p.2) ^ (100 : ℝ)
          ∂rootedLaw L β) ^ (1/100 : ℝ) := by
  let R (p : Set Site × Site) := explorationRateNorm L β β (testKernel L β) p.1 p.2
  let D := ENNReal.ofReal ((N / continuumC4 ^ 2) * flowLambda L β ^ 2 / (flowG L β ^ 2 * flowV L β ^ 3))
  refine overlap_moment_from_tests hβ R D ?_
  intro f hf
  let a := (β : ℝ≥0∞) * susceptibility L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
  let b := susceptibility L β ^ 2 * volumeMoment L β 2 / ENNReal.ofReal (corrLength L β ^ 6) *
    (susceptibility L β ^ 3 / ENNReal.ofReal (corrLength L β ^ 6))
  refine (Auxiliary259.boundary_test_le hL hβ f hf).trans ?_
  calc
    _ ≤ a * ∫⁻ p, f p.1 * (b * R p) ∂rootedLaw L β := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro p
      exact mul_le_mul_right (middleRow_normalized hβ hξ p.1 p.2) (f p.1)
    _ = (a * b) * ∫⁻ p, f p.1 * R p ∂rootedLaw L β := by
      have hmul (p : Set Site × Site) : f p.1 * (b * R p) = b * (f p.1 * R p) := mul_left_comm _ _ _
      simp_rw [hmul]
      rw [lintegral_const_mul'' b (Auxiliary257.aemeasurable_rootedLaw L β _)]
      exact (mul_assoc a b _).symm
    _ ≤ _ := mul_le_mul_left (factor_le hβ hG hξ hN) _

set_option linter.unusedVariables false in
theorem common_boundary_rooted_row_reduction (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let V := flowV L β
        let d := flowLambda L β
        let κ := boundaryOverlapWeight L β
        let rowNorm (g : (Fin 6 → ℤ) → ℝ≥0∞) (m : ℝ) :=
          (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m)
        let Jμ (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) *
          ENNReal.ofReal (normalizedTwoPoint L β (x - z))
        let Φ (x : Fin 6 → ℤ) := ENNReal.ofReal (corrLength L β ^ 6) * Jμ x *
          ∑' z, Jμ z * ENNReal.ofReal (markedKernel L β (x - z))
        rowNorm Φ 100 < ⊤ ∧
        volumeBiased L β (fun A => κ A ^ (100 : ℕ)) ^ (1/100 : ℝ) ≤
          ENNReal.ofReal (C * d ^ 2 / (G ^ 2 * V ^ 3)) * rowNorm Φ 100 := by
  have hC : 0 < continuumC4 := by unfold continuumC4; positivity
  let C := max M 1 / continuumC4 ^ 2
  refine ⟨C, div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (pow_pos hC _), 1, ?_⟩
  intro L hL T H β hβ hs hT
  have hG := Auxiliary282.flowG_pos_stopped hL H hβ hs hT
  have hb : 0 < (β : ℝ) := by linarith [(Auxiliary269.lambda_le_of_stopped hL H hβ hs hT).1]
  have hξ := Auxiliary92.corrLength_pos hL hb hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hstart : entryS0 L / 2 ≤ flowTime L β := by linarith [Auxiliary269.one_le_entryS0 hL]
  have hBM : flowB L β ≤ M := (H.1.2.2.2 (β : ℝ) β.coe_nonneg hβ' hstart hT).2.2.2.2
  have hN : (β : ℝ) ≤ max M 1 := ((beta_le_flowB hL hβ).trans hBM).trans (le_max_left M 1)
  exact ⟨rate_moment_finite hL hβ, rooted_moment_bound hL hβ hG hξ hN⟩

end Z6

end
