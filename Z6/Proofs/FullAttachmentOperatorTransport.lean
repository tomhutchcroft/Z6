module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.FullAttachmentOperatorTransportAux
import all Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedMixedEndPairForcingBound
import all Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning

/-! # Full attachment operator transport -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary121

open Set
open Auxiliary77 (Site Shape shift rep weight sqIntegrable operate)

private theorem tsum_finite_sets (f : Set Site → ℝ≥0∞)
    (hf : ∀ B, ¬ B.Finite → f B = 0) :
    (∑' B : Set Site, f B) = ∑' B : Finset Site, f B := by
  classical
  calc
    _ = ∑' B : {B : Set Site | B.Finite}, f B.1 := by
      rw [tsum_subtype]
      exact tsum_congr fun B => by by_cases hB : B.Finite <;> simp [Set.indicator, *]
    _ = _ := (Auxiliary45.finsetFiniteEquiv.tsum_eq (fun B => f B.1)).symm

private theorem boundary_expansion {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    boundaryMass L b = ∑' A : Finset Site, ∑' B : Finset Site, ∑' C : Finset Site,
      Auxiliary257.cM L b (A, B, C) * overlapFactor L b (A, B, C) := by
  rw [boundaryMass, Auxiliary257.lintegral_boundaryMeasure, tsum_prod']
  apply tsum_congr
  intro A
  rw [tsum_prod', tsum_finite_sets]
  · exact tsum_congr fun B => tsum_finite_sets _ fun C hC => by
      have h0 : percolationMeasure L b {ω | C ∈ clustersOff A ω} = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp (Auxiliary45.ae_all_clusters_finite hb))
        intro ω hω hw
        obtain ⟨x, hx, rfl⟩ := hω
        exact hC ((hw x).subset (fun _ hy => isUpperSet_connection _ _ (Auxiliary13.closeAt_le A ω) hy))
      simp [Auxiliary257.cM, h0]
  · intro B hB
    have h0 : percolationMeasure L b {ω | B ∈ clustersOff A ω} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp (Auxiliary45.ae_all_clusters_finite hb))
      intro ω hω hw
      obtain ⟨x, hx, rfl⟩ := hω
      exact hB ((hw x).subset (fun _ hy => isUpperSet_connection _ _ (Auxiliary13.closeAt_le A ω) hy))
    simp [Auxiliary257.cM, h0]

private theorem boundary_mass_le {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    boundaryMass L b ≤ ENNReal.ofReal (flowG L b)⁻¹ ^ 2 := by
  have hG := Auxiliary243.flowG_pos hL hb
  have hχ := chiReal_pos (L := L) (by simpa using hb : ENNReal.ofReal (b : ℝ) < _)
  let χ := susceptibility L b
  have hχe : ENNReal.ofReal (chiReal L b) = χ := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  let a := ENNReal.ofReal (flowG L b)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hG).ne'
  have hx : χ ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L b)).ne'
  have ht : χ ≠ ⊤ := (susceptibility_lt_top hb).ne
  have hd : ENNReal.ofReal (flowG L b ^ 2 * chiReal L b ^ 3) = a ^ 2 * χ ^ 3 := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hG.le,
      ENNReal.ofReal_pow hχ.le, hχe]
  let row (A B : Finset Site) := percolationMeasure L b {ω | (B : Set Site) ∈ clustersOff A ω} *
    ((B.card : ℝ≥0∞) * mergeRate L A B)
  let p (A : Finset Site) := percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)}
  have hc (A : Finset Site) : ∑' B, row A B ≤ (A.card : ℝ≥0∞) * χ :=
    (finite_exterior_row hb A).trans_le (Auxiliary45.attachMoment_one_le hL b A)
  rw [boundary_expansion hb]
  calc
    _ ≤ ∑' A : Finset Site, ∑' B : Finset Site, ∑' C : Finset Site,
        (p A / (A.card : ℝ≥0∞) * row A B * row A C) / (a ^ 2 * χ ^ 3) := by
      refine tsum_le_tsum fun A => tsum_le_tsum fun B => tsum_le_tsum fun C => ?_
      rw [show (p A / (A.card : ℝ≥0∞) * row A B * row A C) / (a ^ 2 * χ ^ 3) =
        Auxiliary257.cM L b (A, B, C) by simp only [Auxiliary257.cM, row, p, hd,
          Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]]
      exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr
        (sub_le_self _ (Real.exp_pos _).le))
    _ ≤ ∑' A, p A * (A.card : ℝ≥0∞) * χ ^ 2 / (a ^ 2 * χ ^ 3) := by
      apply tsum_le_tsum
      intro A
      let n : ℝ≥0∞ := A.card
      let R := ∑' B, row A B
      have hA : R ≤ n * χ := hc A
      simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right, mul_assoc (p A), ENNReal.tsum_mul_left, ← mul_assoc (p A)]
      change p A * n⁻¹ * R * R * (a ^ 2 * χ ^ 3)⁻¹ ≤ _
      by_cases hz : n = 0
      · have hR : R = 0 := le_antisymm (by simpa [hz] using hA) bot_le
        simp [hR]
      · refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hA) hA) le_rfl).trans_eq ?_
        have hcan := ENNReal.inv_mul_cancel hz (ENNReal.natCast_ne_top A.card)
        calc
          _ = (n⁻¹ * n) * (p A * n * χ ^ 2 * (a ^ 2 * χ ^ 3)⁻¹) := by simp only [pow_two]; ac_rfl
          _ = _ := by rw [hcan, one_mul]
    _ = ENNReal.ofReal (flowG L b)⁻¹ ^ 2 := by
      simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right]
      have hsum : (∑' A, p A * (A.card : ℝ≥0∞)) = χ := by
        simpa only [p, χ, susceptibility, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using
          (lintegral_comp_cluster_eq_tsum hb (fun C => (C.encard : ℝ≥0∞))).symm
      rw [hsum, ← pow_succ', ENNReal.mul_inv (Or.inl (pow_ne_zero _ ha))
        (Or.inr (pow_ne_zero _ hx)), ENNReal.inv_pow, ← ENNReal.ofReal_inv_of_pos hG]
      have hc := ENNReal.mul_inv_cancel (pow_ne_zero 3 hx) (ENNReal.pow_ne_top ht)
      rw [show (2 + 1 : ℕ) = 3 by decide, mul_left_comm, hc, mul_one]

private theorem flowG_uniform_pos {L : ℕ} {t : ℝ≥0} (hL : 1 ≤ L)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    ∃ g > (0 : ℝ), ∀ b : ℝ≥0, b ≤ t → g ≤ flowG L b := by
  classical
  let x : Site := Pi.single 0 1
  have hx : x ≠ 0 := by intro h; simpa [x] using congrFun h 0
  let R := ∑' y : Site, (Bridge.boxKernel L s(0, y) : ℝ)
  let j := interaction L x
  have hj : 0 < j := Foundations.interaction_single_pos hL
  have hR : 0 ≤ R := tsum_nonneg fun _ => NNReal.coe_nonneg _
  have hχt := chiReal_pos (L := L) (by simpa using ht : ENNReal.ofReal (t : ℝ) < _)
  refine ⟨Real.exp (-(t : ℝ) * R) * j / chiReal L t ^ 2,
    div_pos (mul_pos (Real.exp_pos _) hj) (sq_pos_of_pos hχt), ?_⟩
  intro b hbt
  have hb := (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
  have hχ := chiReal_pos (L := L) (by simpa using hb : ENNReal.ofReal (b : ℝ) < _)
  have hχle : chiReal L b ≤ chiReal L t := by
    rw [chiReal_coe, chiReal_coe]
    exact ENNReal.toReal_mono (susceptibility_lt_top ht).ne (susceptibility_mono L hbt)
  let A : Finset Site := {0}
  have hA : x ∉ A := by simpa [A] using hx
  have h1 : ENNReal.ofReal j ≤ attachMoment L b A 1 := by
    have hOff : 1 ≤ offMoment L b A 1 x := by
      simp only [offMoment, pow_one, clusterOff_of_notMem hA]
      calc
        1 = ∫⁻ _ : Bond → Bool, 1 ∂percolationMeasure L b := by simp
        _ ≤ _ := lintegral_mono fun ω => by
          rw [← ENat.toENNReal_one, ENat.toENNReal_le, ← Set.encard_singleton x]
          exact Set.encard_le_encard (Set.singleton_subset_iff.mpr (mem_cluster_self _ _))
    have hterm := le_tsum (fun y : {y : Site // y ∉ A} =>
      ENNReal.ofReal (attachWeight L A y) * offMoment L b A 1 y) ⟨x, hA⟩
    exact (by simpa [j, attachWeight, A] using
      (mul_le_mul_right hOff (ENNReal.ofReal j)) :
        ENNReal.ofReal j ≤ ENNReal.ofReal (attachWeight L A x) * offMoment L b A 1 x).trans hterm
  have hp : ENNReal.ofReal (Real.exp (-(t : ℝ) * R)) ≤
      percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)} := by
    open PercLib.Percolation.Bond in
    have he := law_all_closed_exponential (fun y : Site => s(0, y))
      (fun _ _ h => Sym2.congr_right.1 h) (Bridge.boxKernel L) b (Bridge.boxKernel_summable L 0)
    rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig
      (measurableSet_cluster_eq 0 _)]
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans (he.symm.le.trans (measure_mono ?_))
    · exact mul_le_mul_of_nonneg_right (neg_le_neg (NNReal.coe_le_coe.mpr hbt)) hR
    · intro ω hall
      change cluster (Bridge.toBondConfig ω) 0 = (A : Set Site)
      simp only [A, Finset.coe_singleton]
      apply le_antisymm _ (Set.singleton_subset_iff.mpr (mem_cluster_self _ _))
      intro y hy
      change Relation.ReflTransGen _ (0 : Site) y at hy
      induction hy with
      | refl => exact Set.mem_singleton _
      | @tail u v _ huv ih =>
        obtain rfl : u = 0 := ih
        obtain ⟨hne, hop⟩ := huv
        exact (hall v ((Bridge.toBondConfig_apply ω ⟨s(0, v),
          Sym2.mk_isDiag_iff.not.mpr hne⟩).mp hop)).elim
  obtain ⟨hfin, hd, he, _⟩ := attachment_normalization_of_inputs.{0}
    (fun _ _ _ J hJ f _ hβ => merger_generator_deriv J hJ f hβ)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL hb
  have hmass : ENNReal.ofReal (Real.exp (-(t : ℝ) * R) * j) ≤
      clusterAverage L b (finLift fun A => (A.card : ℝ≥0∞) * attachMoment L b A 1) := by
    trans percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)} * attachMoment L b A 1
    · rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul' hp h1
    · rw [clusterAverage, lintegral_comp_cluster_eq_tsum hb
        (fun C => finLift (fun A => (A.card : ℝ≥0∞) * attachMoment L b A 1) C / C.encard)]
      simpa only [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, A,
        Finset.card_singleton, Nat.cast_one, ENat.toENNReal_one, one_mul, div_one] using (le_tsum (fun C : Finset Site =>
        percolationMeasure L b {ω | cluster ω 0 = (C : Set Site)} *
          (finLift (fun D => (D.card : ℝ≥0∞) * attachMoment L b D 1) C /
            ((C : Set Site).encard : ℝ≥0∞))) A)
  rw [← he] at hmass
  rw [flowG, hd.derivWithin (uniqueDiffOn_Ici 0 _ b.coe_nonneg)]
  exact (div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hj.le)
    (sq_pos_of_pos hχ) (pow_le_pow_left₀ hχ.le hχle 2)).trans
    (div_le_div_of_nonneg_right (by
      simpa [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hj.le)] using
        ENNReal.toReal_mono hfin.ne hmass) (sq_nonneg _))

private theorem boundary_clock_integrable {L : ℕ} {s t : ℝ≥0} (hL : 1 ≤ L) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    IntervalIntegrable (fun b : ℝ => Real.exp (-(flowTime L t - flowTime L b) / 2) *
      (boundaryMass L b.toNNReal).toReal * flowG L b * chiReal L b) volume (s : ℝ) t := by
  let E (b : ℝ) := Real.exp (-(flowTime L t - flowTime L b) / 2)
  let F (b : ℝ) := ∑' A : Finset Site, ∑' B : Finset Site, ∑' C : Finset Site,
    Auxiliary257.cM L b.toNNReal (A, B, C) * overlapFactor L b.toNNReal (A, B, C)
  have hm : Measurable F := by
    refine Measurable.tsum fun A => Measurable.tsum fun B => Measurable.tsum fun C => ?_
    have hm₀ : Measurable (fun b : ℝ => ((b.toNNReal : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.measurable.comp measurable_real_toNNReal
    have hmD := ((((meas_G L).comp hm₀).pow_const 2).mul
      (((meas_chi L).comp hm₀).pow_const 3)).ennreal_ofReal
    have hmA := (measurable_probability L (measurableSet_cluster_eq 0 (A : Set Site))).div_const
      (A.card : ℝ≥0∞)
    have hmB := (measurable_probability L (Auxiliary45.measurableSet_mem_clustersOff A B)).mul_const
      (((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B)
    have hmC := (measurable_probability L (Auxiliary45.measurableSet_mem_clustersOff A C)).mul_const
      (((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C)
    unfold Auxiliary257.cM overlapFactor
    exact (((hmA.mul hmB).mul hmC).div hmD).mul
      (measurable_const.sub (hm₀.mul_const _).neg.exp).ennreal_ofReal
  have he : Measurable E := ((measurable_const.sub (meas_chi L).log).neg.div_const _).exp
  have hmeas : Measurable (fun b => E b * (F b).toReal * flowG L b * chiReal L b) :=
    ((he.mul hm.ennreal_toReal).mul (meas_G L)).mul (meas_chi L)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr hst)]
  have hsub (b : ℝ) (hb : b ∈ Ioc (s : ℝ) t) : (b.toNNReal : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hb.2)).trans_lt ht
  refine IntegrableOn.congr_fun (f := fun b => E b * (F b).toReal * flowG L b * chiReal L b)
    ?_ (fun b hb => ?_) measurableSet_Ioc
  · obtain ⟨g, hg, hgb⟩ := flowG_uniform_pos hL ht
    apply Measure.integrableOn_of_bounded (by simp [Real.volume_Ioc]) hmeas.aestronglyMeasurable
      (M := chiReal L t / g)
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun b hb => by
      have hb0 : 0 ≤ b := s.coe_nonneg.trans hb.1.le
      have hco := Real.coe_toNNReal b hb0
      have hGt : 0 < flowG L b := hco ▸ Auxiliary243.flowG_pos hL (hsub b hb)
      have hbg : g ≤ flowG L b :=
        hco ▸ hgb b.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hb.2)
      have hχ := chiReal_pos (by simpa only [ENNReal.ofReal] using hsub b hb :
        ENNReal.ofReal b < criticalIntensity L)
      have hε : (F b).toReal ≤ (flowG L b)⁻¹ ^ 2 := by
        unfold F
        rw [← boundary_expansion (hsub b hb)]
        have hh := hco ▸ boundary_mass_le hL (hsub b hb)
        simpa only [← ENNReal.ofReal_pow (inv_nonneg.mpr hGt.le),
          ENNReal.toReal_ofReal (sq_nonneg _)] using
          ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hh
      have htime := Auxiliary269.flowTime_mono_real hb0 hb.2 (by simpa using ht)
      have hE : E b ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hχle : chiReal L b ≤ chiReal L t := by
        rw [chiReal, chiReal_coe]
        exact ENNReal.toReal_mono (susceptibility_lt_top ht).ne
          (susceptibility_mono L (Real.toNNReal_le_iff_le_coe.mpr hb.2))
      have hnn : 0 ≤ E b * (F b).toReal * flowG L b * chiReal L b :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) hGt.le) hχ.le
      rw [Real.norm_of_nonneg hnn]
      calc
        _ ≤ (flowG L b)⁻¹ ^ 2 * flowG L b * chiReal L b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((mul_le_of_le_one_left ENNReal.toReal_nonneg hE).trans hε) hGt.le) hχ.le
        _ = chiReal L b / flowG L b := by field_simp
        _ ≤ chiReal L t / g := div_le_div₀ (hχ.le.trans hχle) hχle hg hbg
  · beta_reduce
    rw [show F b = boundaryMass L b.toNNReal from (boundary_expansion (hsub b hb)).symm]

end Auxiliary121

open Auxiliary77 (Site Shape shift rep weight operate)
open Auxiliary121 (anchor anchor_covariant mixed squareMass kernelMass)

end Z6
