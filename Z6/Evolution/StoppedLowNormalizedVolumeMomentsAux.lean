module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.MarkedAttachmentMeansAux
public import Z6.Evolution.StoppedCrudeVolumeMomentInductionAux
public import Z6.Evolution.StoppedVolumeMomentFinalInductionAux
import Z6.Evolution.Generator
import Z6.Evolution.FiniteVolumeTreeBound
import Z6.Evolution.ChiDivergence
import Z6.Model.CriticalFinite
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Foundations.CovarianceSign
import Z6.Defs.Sec5
import Z6.Evolution.FutureDistinctSeedMeanMass
public import Z6.Evolution.FutureSeedPairMassErrorAux
public import Z6.Evolution.FutureDistinctSeedMeanMassAux
public import Z6.Evolution.FutureVolumeSemigroupMeanAux

/-!
# Pair-moment estimates and the low-order comparison argument

Conditioning on the root cluster identifies the second attachment marginal. A variance estimate
and a pointwise Young inequality control the mixed terms.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2967

theorem chi_deriv_of_pos {L : ℕ} {x : ℝ} (hg : 0 < flowG L x) (hχ : 0 < chiReal L x) :
    HasDerivWithinAt (chiReal L) (flowG L x * chiReal L x ^ 2) (Ici 0) x := by
  have hd : derivWithin (chiReal L) (Ici 0) x ≠ 0 := fun he => by simp [flowG,he] at hg
  convert (differentiableWithinAt_of_derivWithin_ne_zero hd).hasDerivWithinAt using 1
  unfold flowG; field_simp

theorem chi_pos_at {L : ℕ} {b : ℝ≥0} (hb : Auxiliary71.Sub L b) : 0 < chiReal L b := chiReal_pos (by simpa using hb)
theorem zeta_one_at {L : ℕ} {b : ℝ≥0} (hb : Auxiliary71.Sub L b) : 1 ≤ zetaReal L b := one_le_zetaReal (by simpa using hb)
theorem chi_mono_at {L : ℕ} {a b : ℝ≥0} (hab : a ≤ b) (hb : Auxiliary71.Sub L b) : chiReal L a ≤ chiReal L b := by
  simpa only [chiReal_coe] using ENNReal.toReal_mono (susceptibility_lt_top hb).ne (susceptibility_mono L hab)

theorem entry_volume_moment_le {L : ℕ} {δ M c₀ T : ℝ}
    {K K' : ℕ → ℝ} (H : EntryHistory L δ M c₀ K K' T)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L / 2 ≤ flowTime L β) (ht : flowTime L β ≤ entryS0 L) (k : ℕ) (hk : 1 ≤ k) :
    (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ K' k := by
  exact (H.2 β hβ hs ht).2.2.2.2.2.2.2 k hk

theorem eta2_le_lambda {L : ℕ} {δ M c₀ T : ℝ}
    {K K' : ℕ → ℝ} (H : EntryHistory L δ M c₀ K K' T)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L / 2 ≤ flowTime L β) (ht : flowTime L β ≤ T) : eta2 L β ≤ ENNReal.ofReal (flowLambda L β) := by
  have h := (H.1.2.2.2 (β:ℝ) β.property (by simpa using hβ) hs ht).2.2.2.1
  simpa only [Real.toNNReal_coe] using (le_add_right (le_add_left (le_refl _))).trans h

open Auxiliary74 (z weight moment Site)
open Auxiliary2965 (rate size)
open Auxiliary59 (pairScore)

theorem contact_sum {L : ℕ} {b : ℝ≥0} (hb : Auxiliary71.Sub L b) (f : Set Auxiliary74.Site → Set Auxiliary74.Site → ℝ≥0∞)
    (hm : ∀ x y, Measurable fun ω => f (cluster ω x) (cluster ω y)) (hf : ∀ z A B, f ((·+z) '' A) ((·+z) '' B) = f A B) :
    Auxiliary60.pairEval L b f = (∑' y : Auxiliary74.Site, rate L 0 y *
      ∫⁻ ω, pairScore (cluster ω 0) (cluster ω y) * f (cluster ω 0) (cluster ω y) ∂percolationMeasure L b) /
        ENNReal.ofReal (flowG L b * chiReal L b^2) := by
  classical
  let q (ω : Bond → Bool) (a : Auxiliary74.Site) (A : Set Auxiliary74.Site) :=
    ∑' y : Auxiliary74.Site, if y ∈ A then 0 else rate L a y * (size (cluster ω y) * f A (cluster ω y))
  have hq (ω : Bond → Bool) (a z : Auxiliary74.Site) (A : Set Auxiliary74.Site) : q (shiftConfig z ω) (a+z) ((·+z) '' A) = q ω a A := by
    dsimp only [q]; rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun y => if_congr ((add_left_injective z).mem_set_image) rfl ?_
    change rate L (a+z) (y+z) * (size (cluster (shiftConfig z ω) (y+z)) * _) = _
    simp only [Equiv.coe_addRight] at *
    rw [Auxiliary2965.size_shift,cluster_shiftConfig,hf]; simp [rate]
  have hm' (y : Auxiliary74.Site) : Measurable fun ω => pairScore (cluster ω 0) (cluster ω y) * f (cluster ω 0) (cluster ω y) := (Auxiliary59.measurable_pairScore.comp
    ((Bridge.measurable_cluster 0).prodMk (Bridge.measurable_cluster y))).mul (hm 0 y)
  unfold Auxiliary60.pairEval
  congr 1
  calc
    _ = ∫⁻ ω, ∑' a : Auxiliary74.Site, if a ∈ cluster ω 0 then q ω a (cluster ω 0) else 0 ∂percolationMeasure L b := by
      unfold rootBracket
      apply lintegral_congr_ae
      filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
      let A := cluster ω 0
      have hterm (B : {B : Set Auxiliary74.Site // B ∈ clusters ω ∧ B ≠ A}) : size A * size B.1 * mergeRate L A B * f A B =
          size A * (mergeRate L A B * (size B.1 * f A B)) := by ac_rfl
      change (∑' B : {B : Set Auxiliary74.Site // B ∈ clusters ω ∧ B ≠ A}, size A * size B.1 * mergeRate L A B * f A B) / size A = _
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_left, div_eq_mul_inv, mul_comm (size A), mul_assoc, ENNReal.mul_inv_cancel (zero_lt_one.trans_le
        (one_le_encard_cluster ω)).ne' hω,mul_one]
      dsimp only [A]; rw [Auxiliary59.pair_weighted_as_sites L ω (fun B => size B * f (cluster ω 0) B)]
      simpa only [q, A,Set.indicator_apply] using (tsum_subtype A (fun a => q ω a A))
    _ = _ := by
      rw [Auxiliary2965.reroot_rows L b q (fun x a => Measurable.tsum fun y => measurable_const.ite
        (Auxiliary2965.measurable_mem x y) (((Auxiliary2965.measurable_size y).mul (hm x y)).const_mul _)) hq]
      have hmul (y : Auxiliary74.Site) := lintegral_const_mul' (μ := percolationMeasure L b) (rate L 0 y)
        (fun ω => pairScore (cluster ω 0) (cluster ω y) * f (cluster ω 0) (cluster ω y)) ENNReal.ofReal_ne_top
      simp_rw [← hmul]
      rw [← lintegral_tsum fun y => ((hm' y).const_mul _).aemeasurable]
      refine lintegral_congr fun ω => ?_
      unfold q
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => ?_
      by_cases hy : y ∈ cluster ω 0
      · simp [hy,Auxiliary59.pairScore,cluster_eq_of_mem hy]
      · have hne : cluster ω 0 ≠ cluster ω y := fun h => hy (h.symm ▸ mem_cluster_self ω y)
        simp only [hy,ite_false,Auxiliary59.pairScore,hne,size]; ac_rfl

noncomputable abbrev joined (A B : Finset Auxiliary74.Site) (q : Auxiliary52.Sample) := Auxiliary52.later A (seedConfig B q.1 q.2,q.2)

private theorem atom_growth {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t) (A B : Finset Auxiliary74.Site) (hAB : Disjoint A B) (x y : Auxiliary74.Site) (hx : x ∈ A) (hy : y ∈ B)
    (F : Set Auxiliary74.Site → Set Auxiliary74.Site → ℝ≥0∞) (hm : Measurable fun p : Set Auxiliary74.Site × Set Auxiliary74.Site => F p.1 p.2) :
    let E := {ω | cluster ω x = (A : Set Auxiliary74.Site) ∧ cluster ω y = (B : Set Auxiliary74.Site)}
    let μ := (percolationMeasure L s).prod (percolationMeasure L (t-s))
    (∫⁻ q in E ×ˢ Set.univ, F (cluster (fun e => q.1 e || q.2 e) x) (cluster (fun e => q.1 e || q.2 e) y) ∂μ) =
      percolationMeasure L s E * ∫⁻ q, F (joined A B q) (joined B A q) ∂Auxiliary52.seedLaw L s t := by
  intro E μ
  let f (ω : Bond → Bool) := F (cluster ω x) (cluster ω y)
  have hf : Measurable f := hm.comp ((Bridge.measurable_cluster x).prodMk (Bridge.measurable_cluster y))
  have e := congrArg (fun ρ : Measure (Bond → Bool) => ∫⁻ ω, f ω ∂ρ) (Auxiliary59.conditioned_pair_growth_law L s t hst A B hAB x y hx hy)
  have hmw : Measurable (fun q : Auxiliary52.Sample => Auxiliary59.forcedUnion (Auxiliary59.innerSeedEdges A B) (closeAt (A∪B) q.1) q.2) :=
    (Auxiliary59.measurable_forcedUnion _).comp (((measurable_closeAt _).comp measurable_fst).prodMk measurable_snd)
  have hms : Measurable (fun q : Auxiliary52.Sample => seedConfig A (seedConfig B q.1 q.2) q.2) :=
    (Auxiliary59.measurable_seedConfig A).comp ((Auxiliary59.measurable_seedConfig B).prodMk measurable_snd)
  rw [lintegral_map hf hmw,lintegral_smul_measure,lintegral_map hf hms,smul_eq_mul] at e
  refine Eq.trans ?_ (e.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (((measurableSet_cluster_eq x (A:Set Auxiliary74.Site)).inter
      (measurableSet_cluster_eq y (B:Set Auxiliary74.Site))).prod MeasurableSet.univ)] with q hq
    rw [Auxiliary59.full_cluster_eq_wired q.1 q.2 A B x y x hq.1.1 hq.1.2, Auxiliary59.full_cluster_eq_wired q.1 q.2 A B x y y hq.1.1 hq.1.2]
  · congr 1
    refine lintegral_congr fun q => ?_
    dsimp only [f,joined,Auxiliary52.later]
    rw [Auxiliary59.merged_eq_cluster A B q.1 q.2 hx,Auxiliary59.merged_eq_cluster B A q.1 q.2 hy, ← Auxiliary59.seedConfig_comm A B hAB]

theorem vertex_comparison {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t) (ht : Auxiliary71.Sub L t) (x y : Auxiliary74.Site) (F W : Set Auxiliary74.Site → Set Auxiliary74.Site → ℝ≥0∞)
    (hf : Measurable fun p : Set Auxiliary74.Site × Set Auxiliary74.Site => F p.1 p.2) (hw : Measurable fun ω => W (cluster ω x) (cluster ω y)) (hzero : ∀ A, F A A = 0)
    (hwire : ∀ A B : Finset Auxiliary74.Site, A.Nonempty → B.Nonempty → Disjoint A B → (∫⁻ q, F (joined A B q) (joined B A q) ∂Auxiliary52.seedLaw L s t) ≤ W A B) :
    (∫⁻ ω, F (cluster ω x) (cluster ω y) ∂percolationMeasure L t) ≤ ∫⁻ ω, W (cluster ω x) (cluster ω y) ∂percolationMeasure L s := by
  classical
  let μ := (percolationMeasure L s).prod (percolationMeasure L (t-s))
  let full (q : Auxiliary52.Sample) := F (cluster (fun e => q.1 e || q.2 e) x) (cluster (fun e => q.1 e || q.2 e) y)
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hm : Measurable (fun ω => F (cluster ω x) (cluster ω y)) := hf.comp ((Bridge.measurable_cluster x).prodMk (Bridge.measurable_cluster y))
  let sup (q : Auxiliary52.Sample) (e : Bond) := q.1 e || q.2 e
  have hsmeas : Measurable sup := measurable_pi_iff.mpr fun e => by dsimp [sup]; fun_prop
  have hμ : μ.map sup = percolationMeasure L t := Auxiliary59.superposition_law L s t hst
  have hp : MeasurePreserving Prod.fst μ (percolationMeasure L s) := measurePreserving_fst
  have ha : ∀ᵐ q ∂μ, ∀ z : Auxiliary74.Site, (cluster q.1 z).Finite := ae_of_ae_map measurable_fst.aemeasurable (hp.map_eq ▸ Auxiliary2965.ae_finite_clusters hs)
  have hsum (f : Auxiliary52.Sample → ℝ≥0∞) (hfm : Measurable f) : (∫⁻ q, f q ∂μ) = ∑' A : Finset Auxiliary74.Site, ∑' B : Finset Auxiliary74.Site,
        ∫⁻ q in {ω | cluster ω x = (A:Set Auxiliary74.Site) ∧ cluster ω y = (B:Set Auxiliary74.Site)} ×ˢ Set.univ, f q ∂μ := by
    apply Eq.trans _ (Auxiliary59.pair_cluster_atom_lintegral hs x y (fun _ _ q => f q) (fun _ _ => hfm))
    apply lintegral_congr_ae
    filter_upwards [ha] with q hq
    rw [← (hq x).coe_toFinset,← (hq y).coe_toFinset,finLift_coe,finLift_coe]
  rw [← hμ,lintegral_map hm hsmeas,← hp.lintegral_comp hw]
  change (∫⁻ q, full q ∂μ) ≤ ∫⁻ q, W (cluster q.1 x) (cluster q.1 y) ∂μ
  rw [hsum full (hm.comp hsmeas),hsum (fun q => W (cluster q.1 x) (cluster q.1 y)) (hw.comp measurable_fst)]
  refine tsum_le_tsum fun A => tsum_le_tsum fun B => ?_
  let E := {ω | cluster ω x = (A:Set Auxiliary74.Site) ∧ cluster ω y = (B:Set Auxiliary74.Site)}
  have hmE : MeasurableSet E := (measurableSet_cluster_eq _ _).inter (measurableSet_cluster_eq _ _)
  by_cases h : E.Nonempty
  · obtain ⟨ω,hω⟩ := h
    have hx : x ∈ (A:Set Auxiliary74.Site) := hω.1 ▸ mem_cluster_self ω x
    have hy : y ∈ (B:Set Auxiliary74.Site) := hω.2 ▸ mem_cluster_self ω y
    by_cases he : A = B
    · apply lintegral_mono_ae

      filter_upwards [ae_restrict_mem (hmE.prod MeasurableSet.univ)] with q hq
      have heq : cluster q.1 x = cluster q.1 y := hq.1.1.trans (((congrArg ((↑) : Finset Auxiliary74.Site → Set Auxiliary74.Site) he).trans hq.1.2.symm))
      have hle : q.1 ≤ sup q := fun e => by cases h : q.1 e <;> simp [sup,h]
      have hxy := cluster_mono hle x (heq.symm ▸ mem_cluster_self q.1 y)
      exact ((congrArg (F (cluster (sup q) x)) (cluster_eq_of_mem hxy)).trans (hzero _)).le.trans zero_le
    have hd : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB => he (Finset.coe_inj.mp
      (hω.1.symm.trans (((cluster_eq_of_mem (hω.1.symm ▸ Finset.mem_coe.mpr hzA)).symm.trans (cluster_eq_of_mem (hω.2.symm ▸ Finset.mem_coe.mpr hzB))).trans hω.2)))
    apply (atom_growth hst A B hd x y hx hy F hf).le.trans
    apply (mul_le_mul_right (hwire A B ⟨x,hx⟩ ⟨y,hy⟩ hd) _).trans_eq
    rw [show (∫⁻ q in E ×ˢ Set.univ, W (cluster q.1 x) (cluster q.1 y) ∂μ) = ∫⁻ _q in E ×ˢ Set.univ, W A B ∂μ from lintegral_congr_ae
      ((ae_restrict_mem (hmE.prod MeasurableSet.univ)).mono fun q hq => by dsimp only; rw [hq.1.1,hq.1.2])]
    simp [μ,E,lintegral_const,Measure.restrict_apply,Measure.prod_prod,mul_comm]
  · have he : E = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    change (∫⁻ _ in E ×ˢ _, _ ∂μ) ≤ ∫⁻ _ in E ×ˢ _, _ ∂μ
    simp [he]

private theorem integral_off_rows {L : ℕ} {b : ℝ≥0} (hb : Auxiliary71.Sub L b) (F : Set Site → Set Site → ℝ≥0∞)
    (hm : ∀ A : Finset Site, Measurable fun ω => ∑' B : clustersOff A ω, F A B) : (∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        F (cluster ω 0) B ∂percolationMeasure L b) =
      ∑' A : Finset Site, percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)} * ∫⁻ ω, ∑' B : clustersOff A ω, F A B ∂percolationMeasure L b := by
  classical
  let Q (A : Finset Site) (ω : Bond → Bool) := ∑' B : clustersOff A ω, F A B
  let e (A : Finset Site) := {ω : Bond → Bool | cluster ω 0 = (A : Set Site)}
  have hpoint : (fun ω => ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      F (cluster ω 0) B) =ᵐ[percolationMeasure L b] fun ω => ∑' A : Finset Site, (e A).indicator (Q A) ω := by
    filter_upwards [Auxiliary2965.ae_finite_clusters hb] with ω hf
    rw [tsum_eq_single (hf 0).toFinset]
    · rw [Set.indicator_of_mem (show ω ∈ e (hf 0).toFinset by simp [e])]
      dsimp only [Q]
      rw [Auxiliary49.clustersOff_eq_of_root_cluster_eq ω _ (hf 0).coe_toFinset.symm, (hf 0).coe_toFinset]
      rfl
    · intro A hA
      apply Set.indicator_of_notMem
      intro h
      exact hA (Finset.coe_inj.mp ((show cluster ω 0 = (A : Set Site) from h).symm.trans (hf 0).coe_toFinset.symm))
  rw [lintegral_congr_ae hpoint, lintegral_tsum fun A =>
    ((hm A).indicator (measurableSet_cluster_eq 0 _)).aemeasurable]
  refine tsum_congr fun A => ?_
  have hQA (ω : Bond → Bool) : Q A (closeAt A ω) = Q A ω := by dsimp only [Q]; rw [Auxiliary49.clustersOff_closeAt A ω]
  have h := Auxiliary49.lintegral_closeAt_mul_cluster_indicator L b A 0 (fun E hE => cluster_conditioning_indep L b A 0 hE) (Q A) (hm A)
  simp_rw [hQA] at h
  rw [mul_comm] at h
  apply Eq.trans _ h
  refine lintegral_congr fun ω => ?_
  by_cases hω : cluster ω 0 = (A : Set Site) <;> simp [Set.indicator, hω, Q]

private theorem second_attach_marginal {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b) (i : ℕ) :
    moment L b i 1 = volumeBiased L b (fun A => weight L b i A * ENNReal.ofReal (finLift (attachRate L b 2) A)) := by
  classical
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hb'
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hb')
  let G := ENNReal.ofReal (flowG L b)
  let χ := susceptibility L b
  let ζ := ENNReal.ofReal (zetaReal L b)
  let w := weight L b i
  let m := volumeMoment L b 2
  let mass := fun A : Set Site => (A.encard : ℝ≥0∞)
  let μ := percolationMeasure L b
  have hχ' : ENNReal.ofReal (chiReal L b) = χ := by rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hm : m = χ * ζ := by
    rw [← hχ', ← ENNReal.ofReal_mul hχ.le, ← volumeSecondMoment_toReal_eq hb,
      ENNReal.ofReal_toReal (show volumeSecondMoment L b ≠ ⊤ from (volumeMoment_lt_top hb 2).ne)]
    exact volumeMoment_two L b
  have hden : ENNReal.ofReal (flowG L b * chiReal L b ^ 2) = G * χ ^ 2 := by rw [ENNReal.ofReal_mul hG.le, ENNReal.ofReal_pow hχ.le, hχ']
  have hz : ∀ A : Set Site, mass A * weight L b 1 A = mass A ^ 2 / ζ ∨ mass A = ⊤ := by
    intro A
    by_cases h : mass A = ⊤
    · exact Or.inr h
    left
    simp only [weight, normalizedVolume, pow_one, ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_toReal (show (A.encard : ℝ≥0∞) ≠ ⊤ from h)]
    simp only [mass, ζ, sq, div_eq_mul_inv, mul_assoc]
  have hstrip : rootBracket L b (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mass A * mass B * mergeRate L A B * (w A * weight L b 1 B)) =
        ∫⁻ ω, ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, w (cluster ω 0) / ζ * (mass B ^ 2 * mergeRate L (cluster ω 0) B) ∂μ := by
    unfold rootBracket
    apply lintegral_congr_ae
    filter_upwards [show ∀ᵐ ω ∂μ, ∀ x : Site, mass (cluster ω x) ≠ ⊤ from (Auxiliary2965.ae_finite_clusters hb).mono fun ω hf x => by
        simp [mass, (hf x).encard_eq_coe_toFinset_card]] with ω hω
    let A := cluster ω 0
    have ha : mass A ≠ 0 := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    have hat : mass A ≠ ⊤ := hω 0
    change (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, _) / mass A = _
    simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro B
    have hbt : mass B ≠ ⊤ := by obtain ⟨x, hx⟩ := B.2.1; rw [← hx]; exact hω x
    have hbw := (hz B).resolve_right hbt
    calc
      _ = (mass A * (mass A)⁻¹) * ((mass B * weight L b 1 B) * (w A * mergeRate L A B)) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel ha hat, one_mul, hbw]; simp only [div_eq_mul_inv]; ac_rfl
  have hoff := integral_off_rows hb (fun A B => w A / ζ * (mass B ^ 2 * mergeRate L A B)) (fun A => by
      simp only [ENNReal.tsum_mul_left]
      exact measurable_const.mul (Auxiliary49.measurable_pair_sum_off L A))
  have hfinite (A : Finset Site) : attachMoment L b A 2 ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (volumeMoment_lt_top hb 2).ne)
      (Auxiliary49.attachMoment_le hL b A 2)
  have hrate (A : Finset Site) : (A.card : ℝ≥0∞) * ENNReal.ofReal (attachRate L b 2 A) = attachMoment L b A 2 / (G * m) := by
    by_cases hA : A.card = 0
    · have hu := Auxiliary49.attachMoment_le hL b A 2
      simp only [hA, Nat.cast_zero, zero_mul, le_zero_iff] at hu
      simp [hA, hu]
    have hcard : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA
    have hmpos : 0 < (volumeMoment L b 2).toReal := by
      rw [volumeMoment_two, volumeSecondMoment_toReal_eq hb]
      exact mul_pos hχ hζ
    rw [attachRate, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal (hfinite A), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hG.le, ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (volumeMoment_lt_top hb 2).ne]
    change _ * (attachMoment L b A 2 / (G * _ * m)) = _
    simp only [div_eq_mul_inv]
    rw [show (G * (A.card : ℝ≥0∞) * m) = (G*m) * (A.card : ℝ≥0∞) by ac_rfl, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr hcard)]
    calc
      _ = ((A.card : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) * (attachMoment L b A 2 * (G*m)⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hcard (by simp), one_mul]
  change _ / ENNReal.ofReal _ = _
  have hwf (A : Finset Site) : w A / ζ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.ofReal_pos.mpr hζ).ne'
  have hrow (A : Finset Site) : (∫⁻ ω, ∑' B : clustersOff A ω, w A / ζ * (mass B ^ 2 * mergeRate L A B) ∂percolationMeasure L b) =
        w A / ζ * attachMoment L b A 2 := by
    simp only [ENNReal.tsum_mul_left, lintegral_const_mul' _ _ (hwf A)]
    rw [← Auxiliary49.lintegral_pair_sum_off_eq_attachMoment L b A]
  rw [hstrip, hden, hoff, volumeBiased, lintegral_comp_cluster_eq_tsum hb (fun A => mass A * (w A * ENNReal.ofReal (finLift (attachRate L b 2) A)))]
  simp_rw [hrow]
  simp only [mass, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, finLift_coe, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  rw [mul_left_comm (A.card : ℝ≥0∞), hrate, hm]
  have hgf : G ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcf : χ ≠ ⊤ := (susceptibility_lt_top hb).ne
  have hgp : G ≠ 0 := (ENNReal.ofReal_pos.mpr hG).ne'
  have hcp : χ ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L b)).ne'
  simp only [sq, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hgp) (Or.inl hgf), ENNReal.mul_inv (Or.inl hcp) (Or.inl hcf)]
  dsimp only [χ, ζ, G, w]
  ring

theorem volumeBiased_normalizedVolume_pow {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (j : ℕ) :
    volumeBiased L b (fun A => ENNReal.ofReal (normalizedVolume L b A) ^ j) =
      ENNReal.ofReal ((volumeMoment L b (j + 1)).toReal / (chiReal L b * zetaReal L b ^ j)) := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hζ : 0 < zetaReal L b := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hχ := chiReal_pos hb'
  let Z := ENNReal.ofReal (zetaReal L b) ^ j
  have hZ : Z ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hζ).ne'
  have hint : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ENNReal.ofReal (normalizedVolume L b (cluster ω 0)) ^ j ∂percolationMeasure L b) =
      volumeMoment L b (j + 1) / Z := by
    unfold volumeMoment
    rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ)]
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω hω => ?_)
    simp only [normalizedVolume]
    rw [← ENNReal.ofReal_pow (div_nonneg ENNReal.toReal_nonneg hζ.le), div_pow,
      ENNReal.ofReal_div_of_pos (pow_pos hζ j), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hω, ENNReal.ofReal_pow hζ.le, div_eq_mul_inv, ← mul_assoc, pow_succ']
  rw [volumeBiased, hint, ENNReal.ofReal_div_of_pos (mul_pos hχ (pow_pos hζ j)), ENNReal.ofReal_mul hχ.le, ENNReal.ofReal_pow hζ.le, chiReal_coe,
    ENNReal.ofReal_toReal (volumeMoment_lt_top hb _).ne, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hZf : Z ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  change volumeMoment L b (j + 1) / Z / susceptibility L b = volumeMoment L b (j + 1) / (susceptibility L b * Z)
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr hZf) (Or.inr hZ)]
  ac_rfl

theorem vb_add {L : ℕ} {b : ℝ≥0} (hb : Auxiliary71.Sub L b) (f g : Set Auxiliary74.Site → ℝ≥0∞) :
    volumeBiased L b (fun A => f A + g A) = volumeBiased L b f + volumeBiased L b g := by
  simp only [volumeBiased_eq_tsum hb, mul_add, tsum_add, ENNReal.add_div]

theorem vb_linear_bound {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (f g r : Set Site → ℝ≥0∞) (a c : ℝ≥0∞) (_ha : a ≠ ⊤) (_hc : c ≠ ⊤)
    (h : ∀ A : Finset Site, A.Nonempty → f A ≤ a * g A + c * r A) : volumeBiased L b f ≤ a * volumeBiased L b g + c * volumeBiased L b r := by
  rw [← volumeBiased_const_mul hb,← volumeBiased_const_mul hb,← vb_add hb]
  simp only [volumeBiased_eq_tsum hb]
  apply ENNReal.div_le_div_right
  refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  exact mul_le_mul_right (h A hA) _

theorem vb_one {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) : volumeBiased L b (fun _ => 1) = 1 := by
  have hχ := (zero_lt_one.trans_le (one_le_susceptibility L b)).ne'
  simpa only [volumeBiased, mul_one, susceptibility, ENNReal.div_self hχ (susceptibility_lt_top hb).ne]
    using (ENNReal.div_self hχ (susceptibility_lt_top hb).ne)

private theorem power_from_variance {x μ G : ℝ} (hx : 0 ≤ x) (hμ : μ ≤ 1) (hp : 0 < G) (hX : x ≤ G⁻¹) {p : ℕ} (h2 : 2 ≤ p) (h5 : p ≤ 5) :
    x ^ p ≤ 32 + 4 * G⁻¹ ^ 3 * (x - μ) ^ 2 := by
  rcases le_or_gt x 2 with h | h
  · have hle : x ^ p ≤ 2 ^ 5 := (pow_le_pow_left₀ hx h p).trans (pow_le_pow_right₀ (by norm_num) h5)
    linarith [show 0 ≤ 4 * G⁻¹ ^ 3 * (x - μ) ^ 2 by positivity]
  · have hle : x ^ (p-2) ≤ G⁻¹ ^ 3 := (pow_le_pow_left₀ hx hX _).trans (pow_le_pow_right₀ (by linarith : 1 ≤ G⁻¹) (by omega))
    have hsq : x ^ 2 ≤ 4 * (x - μ) ^ 2 := by
      nlinarith [sq_nonneg (x-μ), mul_nonneg (by linarith : 0 ≤ x - 2*μ) (by linarith : 0 ≤ x + 2*(x-μ))]
    calc
      x ^ p = x ^ (p-2) * x ^ 2 := by rw [← pow_add, Nat.sub_add_cancel h2]
      _ ≤ G⁻¹ ^ 3 * (4 * (x-μ)^2) := mul_le_mul hle hsq (sq_nonneg _) (by positivity)
      _ ≤ _ := by linarith

private theorem weighted_young {x D ε : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D) (hε : 0 < ε) (p : ℕ) : x ^ p * D ≤ ε * x ^ (p+1) + ε⁻¹ ^ p * D ^ (p+1) := by
  rcases le_or_gt D (ε*x) with h | h
  · calc
      _ ≤ x^p * (ε*x) := mul_le_mul_of_nonneg_left h (pow_nonneg hx _)
      _ = ε*x^(p+1) := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h' : x ≤ ε⁻¹ * D := by
      rw [← div_eq_inv_mul, le_div_iff₀ hε]
      linarith only [h]
    calc
      _ ≤ (ε⁻¹ * D)^p * D := by gcongr
      _ = ε⁻¹ ^ p * D^(p+1) := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem mixed_forcing {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b)
    (hRate : ∀ A : Finset Site, A.Nonempty → 0 ≤ attachRate L b 2 A ∧ attachRate L b 2 A ≤ (flowG L b)⁻¹)
    (hMean : volumeBiasedReal L b (finLift (attachRate L b 2)) ≤ 1) (hVar : eta2 L b ≤ ENNReal.ofReal (flowLambda L b))
    {B : ℝ} (hB : (flowG L b)⁻¹ ^ 3 * flowLambda L b ≤ B)
    (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : 1 ≤ p) (hp' : p ≤ 4) : (moment L b p 1).toReal ≤ ε * z L b (p+2) + ε⁻¹ ^ p * (32 + 4*B) := by
  let D := fun A : Set Site => ENNReal.ofReal (finLift (attachRate L b 2) A)
  let Q := 4 * (flowG L b)⁻¹ ^ 3
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hv := vb_linear_bound hb (fun A => D A ^ (p+1)) (fun _ => 1) (finLift fun A => ENNReal.ofReal (centredD2 L b A ^ 2)) 32 (ENNReal.ofReal Q)
    (by norm_num) ENNReal.ofReal_ne_top (by
      intro A hA
      obtain ⟨hx,hM⟩ := hRate A hA
      simp only [D, finLift_coe, mul_one, ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_mul hQ]
      have h := power_from_variance hx hMean hG hM (p := p+1) (by omega) (by omega)
      simpa only [Q, centredD2, ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 32) (by positivity :
        0 ≤ Q * (attachRate L b 2 A - volumeBiasedReal L b (finLift (attachRate L b 2)))^2),
        ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h)
  rw [vb_one hb, mul_one] at hv
  change _ ≤ 32 + ENNReal.ofReal Q * eta2 L b at hv
  have hv' := hv.trans (add_le_add_right (mul_le_mul_right hVar (ENNReal.ofReal Q)) 32)
  have hLambda : 0 ≤ flowLambda L b := by unfold flowLambda continuumC4 flowS xiSqReal chiReal; positivity
  have hv'' : volumeBiased L b (fun A => D A ^ (p+1)) ≤ ENNReal.ofReal (32+4*B) := by
    apply hv'.trans
    rw [← ENNReal.ofReal_mul hQ]
    rw [← ENNReal.ofReal_ofNat (n := 32), ← ENNReal.ofReal_add (by norm_num) (mul_nonneg hQ hLambda)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [Q]
    linarith
  have hζ := (zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb : ENNReal.ofReal (b:ℝ) < criticalIntensity L)))
  have hy := vb_linear_bound hb (fun A => weight L b p A * D A) (weight L b (p+1)) (fun A => D A ^ (p+1)) (ENNReal.ofReal ε) (ENNReal.ofReal (ε⁻¹ ^ p))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (by
      intro A hA
      have hx : 0 ≤ normalizedVolume L b A := div_nonneg ENNReal.toReal_nonneg hζ.le
      have hd := (hRate A hA).1
      have h := weighted_young hx hd hε p
      simpa only [D, weight, finLift_coe, ENNReal.ofReal_add (by positivity : 0 ≤ ε * normalizedVolume L b A ^ (p+1))
          (by positivity : 0 ≤ ε⁻¹ ^ p * attachRate L b 2 A ^ (p+1)),
        ENNReal.ofReal_mul (pow_nonneg hx p), ENNReal.ofReal_mul hε.le, ENNReal.ofReal_mul (by positivity : 0 ≤ ε⁻¹ ^ p),
        ENNReal.ofReal_pow hx, ENNReal.ofReal_pow hd] using ENNReal.ofReal_le_ofReal h)
  have hw : volumeBiased L b (weight L b (p+1)) = ENNReal.ofReal (z L b (p+2)) := volumeBiased_normalizedVolume_pow hb (p+1)
  rw [hw] at hy
  have hB₀ := (mul_nonneg (pow_nonneg (inv_nonneg.mpr hG.le) _) hLambda).trans hB
  have hz := Auxiliary74.z_nonneg hb (p+2)
  apply (ENNReal.toReal_le_of_le_ofReal (by positivity)) 
  rw [second_attach_marginal hL hb hG]
  apply hy.trans
  rw [ENNReal.ofReal_add (mul_nonneg hε.le hz) (by positivity), ENNReal.ofReal_mul hε.le, ENNReal.ofReal_mul (by positivity : 0 ≤ ε⁻¹ ^ p)]
  gcongr

theorem variance_scale {c G d : ℝ} (hc : 0 < c) (hd : 0 < d) (hd1 : d ≤ 1) (hg : c * d ^ (0.287 : ℝ) ≤ G) : G⁻¹ ^ 3 * d ≤ c⁻¹ ^ 3 := by
  have hp := Real.rpow_pos_of_pos hd (0.287 : ℝ)
  have hG := (mul_pos hc hp).trans_le hg
  have hpow : d ≤ (d ^ (0.287 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast (d ^ (0.287 : ℝ)), ← Real.rpow_mul hd.le]
    simpa using Real.rpow_le_rpow_of_exponent_ge hd hd1 (show (0.287 : ℝ) * (3 : ℕ) ≤ 1 by norm_num)
  rw [inv_pow, inv_pow, inv_mul_eq_div, div_le_iff₀ (pow_pos hG _), inv_mul_eq_div, le_div_iff₀ (pow_pos hc _), mul_comm]
  calc
    _ ≤ c ^ 3 * (d ^ (0.287 : ℝ)) ^ 3 := by gcongr
    _ ≤ _ := by rw [← mul_pow]; gcongr

theorem eventually_entry_large (t : ℝ) : ∃ n : ℕ, ∀ L ≥ n, t ≤ entryS0 L / 2 := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_log_rangeCount (|t| + 2))
  refine ⟨n, fun L hL => ?_⟩
  have hlog := hn L hL
  rw [entryS0_eq]
  nlinarith [sq_nonneg (Real.log (rangeCount L) - 1), le_abs_self t]

theorem low_slope {L : ℕ} {b : ℝ≥0} (hb : Auxiliary71.Sub L b) (ev : Auxiliary71.Evolution L)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 6)
    (hv : -(1/16) ≤ vRate L b) (hp : (moment L b (k-1) 0).toReal ≤ (1+1/16)*z L b k + A) (hm : (moment L b (k-2) 1).toReal ≤ (1/4096)*z L b k + B) :
    timeDeriv L (fun x => z L x.toNNReal k) b + z L b k / 4 ≤ 7*A + 768*B := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+2 := ⟨k-2, by omega⟩
  let F (j : ℕ) := (moment L b j (m+1-j)).toReal
  let Z := z L b (m+2)
  have hZ : 0 ≤ Z := Auxiliary74.z_nonneg hb _
  have hp0 : F 0 ≤ (1+1/16)*Z + A := by simpa [F, Auxiliary74.moment_swap hb 0 (m+1), Z] using hp
  have hp1 : F (m+1) ≤ (1+1/16)*Z + A := by simpa [F,Z] using hp
  have hmix (j : ℕ) (hj : j ∈ Finset.range m) : F (j+1) ≤ (1/4096)*Z+B := by
    obtain hj' := Finset.mem_range.mp hj
    have h := Auxiliary74.mixed_le hb j (m-j-1)
    rw [show j+(m-j-1)+1=m by omega, show m-j-1+1=m+1-(j+1) by omega] at h
    have hf := ev.finite b hb (m+2) (by omega) (m+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show m+1-1=m by omega, show m+2-(m+1)=1 by omega] at hf
    exact (ENNReal.toReal_mono hf.ne h).trans hm
  have hsum := Auxiliary74.entryVolumeRank_binomial_forcing_upper m 6 hk' F (by positivity : 0 ≤ (1/4096)*Z+B)
    hp0 hp1 hmix
  have hflow := ev.eqn b hb (m+2) (by omega)
  have hindex : (∑ i ∈ Finset.Icc 1 (m+2), (((m+2+1).choose i : ℕ) : ℝ) * (Auxiliary71.moment L b (i-1) (m+2-i)).toReal) =
      ∑ j ∈ Finset.range (m+2), (((m+3).choose (j+1) : ℕ) : ℝ)*F j := by
    rw [← Finset.Ico_succ_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr (by congr 1)
    intro j _
    simp only [F,Nat.add_sub_cancel,Nat.add_comm 1 j,show m+2-(j+1)=m+1-j by omega]
    rfl
  rw [hindex] at hflow
  have hd := Auxiliary71.damping (by exact_mod_cast hk : (3:ℝ) ≤ ((m+2:ℕ):ℝ)) hv (le_refl (1/16))
  have hdz := mul_le_mul_of_nonneg_right hd hZ
  have hsmall : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hlarge : (m:ℝ) ≤ 4 := by exact_mod_cast (by omega : m ≤ 4)
  have hma := mul_le_mul_of_nonneg_right hlarge hA
  have hmz := mul_le_mul_of_nonneg_right hsmall hZ
  change timeDeriv L (fun x => z L x.toNNReal (m+2)) b + _ * Z = _ at hflow
  change timeDeriv L (fun x => z L x.toNNReal (m+2)) b + Z / 4 ≤ _
  push_cast at hsum hdz hflow
  linarith only [hsum,hflow,hdz,hma,hmz,hZ]

theorem fence {L k : ℕ} {a b : ℝ≥0} {B : ℝ} (hb : Auxiliary71.Sub L b) (ev : Auxiliary71.Evolution L)
    (hk : 1 ≤ k) (ha : z L a k ≤ B) (hG : ∀ x ∈ Icc a b, 0 < flowG L x)
    (hneg : ∀ x ∈ Icc a b, z L x k = B → timeDeriv L (fun u => z L u.toNNReal k) x < 0) : ∀ x ∈ Icc a b, z L x k ≤ B := by
  let f := fun u : ℝ => z L u.toNNReal k
  let S := Icc (a : ℝ) (b : ℝ)
  have hxab (u : ℝ) (hu : u ∈ S) : u.toNNReal ∈ Icc a b := by
    have hu₀ := a.2.trans hu.1
    exact ⟨by exact_mod_cast (show (a : ℝ) ≤ (u.toNNReal : ℝ) by rw [Real.coe_toNNReal _ hu₀]; exact hu.1),
      by exact_mod_cast (show (u.toNNReal : ℝ) ≤ (b : ℝ) by rw [Real.coe_toNNReal _ hu₀]; exact hu.2)⟩
  have hdiff (u : ℝ) (hu : u ∈ S) : DifferentiableWithinAt ℝ f (Ici 0) u := by
    have hx := hxab u hu
    have hd := ev.diff u.toNNReal ((ENNReal.coe_le_coe.mpr hx.2).trans_lt hb) k (by omega)
    rwa [Real.coe_toNNReal _ (a.2.trans hu.1)] at hd
  have hcont : ContinuousOn f S := fun u hu =>
    (hdiff u hu).continuousWithinAt.mono fun _ hy => a.2.trans hy.1
  let df := fun u => derivWithin f (Ici 0) u
  have hright (u : ℝ) (hu : u ∈ Ico (a : ℝ) (b : ℝ)) : HasDerivWithinAt f (df u) (Ici u) u :=
    ((hdiff u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt).mono (Ici_subset_Ici.mpr (a.2.trans hu.1))
  have hstart : f a ≤ B := by simpa only [f, Real.toNNReal_coe] using ha
  have hbounds := image_le_of_deriv_right_lt_deriv_boundary (f := f) (f' := df) (B := fun _ => B) (B' := fun _ => 0) hcont hright hstart
    (fun _ => hasDerivAt_const _ _) (fun u hu heq => by
      have hx := hxab u ⟨hu.1, hu.2.le⟩
      have hs := hneg u.toNNReal hx heq
      have hsub := (ENNReal.coe_le_coe.mpr hx.2).trans_lt hb
      have hcrit : ENNReal.ofReal (u.toNNReal : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
      rw [timeDeriv_eq (β := (u.toNNReal : ℝ)) _ (NNReal.coe_nonneg _) hcrit] at hs
      have hpos := mul_pos (hG _ hx) (chiReal_pos hcrit)
      have := (div_lt_iff₀ hpos).mp hs
      rw [zero_mul] at this
      rwa [Real.coe_toNNReal _ (a.2.trans hu.1)] at this)
  intro x hx
  simpa [f] using hbounds (x := (x : ℝ)) (show (x : ℝ) ∈ S from hx)

private theorem attachMoment_one_mono (L : ℕ) {b c : ℝ≥0} (hbc : b ≤ c) (A : Finset Site) : attachMoment L b A 1 ≤ attachMoment L c A 1 := by
  unfold attachMoment
  refine tsum_le_tsum fun x => ?_
  apply mul_le_mul_right
  simp only [offMoment, clusterOff_of_notMem x.2, pow_one]
  let f (ω : Bond → Bool) := ((cluster (closeAt A ω) x).encard : ℝ≥0∞)
  have hm : Measurable f := Bridge.measurable_coe_encard.comp (measurable_clusterOff A x)
  change (∫⁻ ω, f ω ∂percolationMeasure L b) ≤ _
  change _ ≤ ∫⁻ ω, f ω ∂percolationMeasure L c
  simp only [Bridge.percolationMeasure_eq_map, lintegral_map hm Bridge.measurable_toBondConfig]
  apply PercLib.Probability.lintegral_prodBernoulli_mono _ _ (fun e => PercLib.Percolation.Bond.intensityProfile_mono _ hbc e)
    (hm.comp Bridge.measurable_toBondConfig)
  intro ω η h
  refine ENat.toENNReal_le.2 (Set.encard_le_encard (monotone_clusterOff _ _ ?_))
  intro e
  exact Bool.le_iff_imp.2 fun he => (Bridge.toBondConfig_apply _ _).2 (h ((Bridge.toBondConfig_apply _ _).1 he))

private theorem mergeRate_le_card {L : ℕ} (hL : 1 ≤ L) (A : Finset Site) (C : Set Site) : mergeRate L A C ≤ A.card := by
  have hrow (a : Site) : (∑' x : Site, ENNReal.ofReal (interaction L (x-a))) = 1 := Auxiliary2965.rate_row L a hL
  unfold mergeRate
  rw [tsum_fintype]
  calc _ ≤ ∑ _a : A, (1 : ℝ≥0∞) := Finset.sum_le_sum fun a _ => (tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun x : Site => x ∈ C))
          (fun x : Site => ENNReal.ofReal (interaction L (x - (a : Site))))).trans (hrow a).le
       _ = _ := by simp

private theorem hit_ge {x r u : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hru : r ≤ u) : x / (1+x*u) * r ≤ 1 - Real.exp (-(x*r)) := by
  have hxr := mul_nonneg hx hr
  have hp : 0 < 1+x*r := by linarith
  have hp' : 0 < 1+x*u := by nlinarith [mul_le_mul_of_nonneg_left hru hx]
  have hh : 1 + x*r ≤ Real.exp (x*r) := by linarith [Real.add_one_le_exp (x*r)]
  rw [Real.exp_neg]
  have hle := (one_div_le_one_div_of_le hp hh)
  have h₁ : x*r/(1+x*u) ≤ x*r/(1+x*r) := div_le_div_of_nonneg_left hxr hp (by nlinarith [mul_le_mul_of_nonneg_left hru hx])
  have h₂ : x*r/(1+x*r) = 1 - 1/(1+x*r) := by field_simp; ring
  rw [div_mul_eq_mul_div]
  rw [h₂] at h₁
  simp only [one_div] at hle h₁
  linarith

/-- A finite sprinkling step retains at least the earlier attachment rate with an
explicit correction for repeated boundary hits. -/
theorem seed_step_lower {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0} (hbc : b ≤ c) (hc : Auxiliary71.Sub L c) (A : Finset Site) (hA : A.Nonempty) :
    let θ := chiReal L b / chiReal L c
    let x := (c : ℝ) - b
    θ + θ / A.card * (x / (1 + x*A.card) * (attachMoment L b A 1).toReal) ≤ (seedSpatialMoment L b c 0 A).toReal := by
  intro θ x
  have hx : 0 ≤ x := sub_nonneg.mpr hbc
  have hθ : 0 ≤ θ := div_nonneg (chiReal_pos (by simpa using ((ENNReal.coe_le_coe.mpr hbc).trans_lt hc))).le (chiReal_pos (by simpa using hc)).le
  let w := x / (1+x*A.card)
  have hw : 0 ≤ w := div_nonneg hx (by positivity)
  obtain ⟨hfin, _, he⟩ := Auxiliary57.scalar_exterior_formula hL hbc hc A hA
  rw [he]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hθ (Nat.cast_nonneg _))
  have hlo : ENNReal.ofReal w * attachMoment L b A 1 ≤ ∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
        ENNReal.ofReal (1 - Real.exp (-(x * (mergeRate L A C).toReal))) ∂percolationMeasure L c := calc
    _ ≤ ENNReal.ofReal w * attachMoment L c A 1 := mul_le_mul_right (attachMoment_one_mono L hbc A) _
    _ = ∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) * (ENNReal.ofReal w * mergeRate L A C) ∂percolationMeasure L c := by
      rw [← Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => mul_left_comm _ _ _
    _ ≤ _ := by
      refine lintegral_mono fun ω => tsum_le_tsum fun C => ?_
      apply mul_le_mul_right
      calc _ = ENNReal.ofReal (w * (mergeRate L A (C : Set Site)).toReal) := by
             rw [ENNReal.ofReal_mul hw, ENNReal.ofReal_toReal (Auxiliary57.mergeRate_lt_top L A _).ne]
           _ ≤ _ := ?_
      apply ENNReal.ofReal_le_ofReal
      apply hit_ge hx ENNReal.toReal_nonneg
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top A.card) (mergeRate_le_card hL A (C : Set Site))
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw] using ENNReal.toReal_mono hfin.ne hlo

noncomputable abbrev seedDensity (L : ℕ) (b c : ℝ≥0) := finLift (Auxiliary52.posOp L b c (1 : Set Site → ℝ≥0∞))

noncomputable abbrev seedShortfall (L : ℕ) (b c : ℝ≥0) := volumeBiased L b (fun C => 1 - seedDensity L b c C)

/-- The mean shortfall of the seed density is subadditive along the growth semigroup. -/
theorem shortfall_triangle {L : ℕ} {s b c : ℝ≥0} (hsb : s ≤ b) (hbc : b ≤ c) (hc : Auxiliary71.Sub L c) :
    seedShortfall L s c ≤ seedShortfall L s b + seedShortfall L b c := by
  let e (C : Set Site) := 1 - seedDensity L b c C
  have hm : Measurable e := measurable_const.sub (Auxiliary52.meas_finLift _)
  have he (C : Set Site) : 1 ≤ seedDensity L b c C + e C := by
    rw [add_comm]
    exact le_tsub_add
  have hr (A : Finset Site) (hA : A.Nonempty) : Auxiliary52.posOp L s b 1 A ≤ Auxiliary52.posOp L s c 1 A + Auxiliary52.posOp L s b e A := by
    simpa only [(Auxiliary52.posOp_rules L s b _ (Auxiliary52.meas_finLift _) A).2.2 _ hm, Auxiliary52.pos_comp L hsb hbc hc hA 1 (measurable_const (a := (1:ℝ≥0∞)))] using
      (Auxiliary52.posOp_rules L s b 1 (measurable_const (a := (1:ℝ≥0∞))) A).2.1 (seedDensity L b c + e) he
  have hs := (ENNReal.coe_le_coe.mpr (hsb.trans hbc)).trans_lt hc
  have hb := (ENNReal.coe_le_coe.mpr hbc).trans_lt hc
  have h := vb_linear_bound hs (fun C => 1 - seedDensity L s c C) (fun C => 1 - seedDensity L s b C) (finLift (Auxiliary52.posOp L s b e))
    1 1 (by simp) (by simp) (fun A hA => by
      simp only [one_mul, seedDensity, finLift_coe]
      apply tsub_le_iff_right.mpr
      have aux := (show (1 : ℝ≥0∞) ≤ 1 - Auxiliary52.posOp L s b 1 A + Auxiliary52.posOp L s b 1 A from le_tsub_add).trans (add_le_add_right (hr A hA) _)
      simpa only [add_comm, add_left_comm, add_assoc] using aux)
  simpa only [one_mul, Auxiliary52.pos_mean L hsb hb e hm] using h

theorem defect_scalar {q D r x α N u ε : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hr : r = 1-q) (hx : 0 ≤ x) (hN : 0 ≤ N) (hu : 0 ≤ u) (hε : 0 < ε)
    (hα : r*q^2 ≤ α) (hD : q + α/(1+x*N)*u ≤ D) : 1-D ≤ r * (2*r + x*N + ε + (u-1)^2/ε) := by
  have hr₀ : 0 ≤ r := by linarith
  have hy := mul_nonneg hx hN
  have hy' : 0 < 1+x*N := by linarith
  let F := q^2/(1+x*N)
  have hF : 0 ≤ F := div_nonneg (sq_nonneg _) hy'.le
  have hF₁ : F ≤ 1 := (div_le_one hy').2 (by nlinarith)
  have hlo : 1-F ≤ 2*r+x*N := by
    dsimp only [F]
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ hy']
    nlinarith only [hr, sq_nonneg (1-q), mul_nonneg (show 0 ≤ 2*r by positivity) hy, sq_nonneg (x*N)]
  have hu' : 1-u ≤ ε+(u-1)^2/ε := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hε]
    nlinarith [sq_nonneg (u-1+ε/2)]
  have hplus : 0 ≤ ε+(u-1)^2/ε := by positivity
  have hu'' := mul_le_mul_of_nonneg_left hu' hF
  have hf := mul_le_mul_of_nonneg_right hF₁ hplus
  have hu₀ : 1 - F*u ≤ 2*r+x*N+ε+(u-1)^2/ε := by linarith
  have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hα hy'.le) hu
  have hh : q + r*(F*u) ≤ D := by
    dsimp only [F]
    linarith only [show (r*q^2)/(1+x*N)*u = r*(q^2/(1+x*N)*u) by ring, hmul, hD]
  linarith only [hr,hh,mul_le_mul_of_nonneg_left hu₀ hr₀]

theorem flow_bounds {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : Auxiliary71.Sub L b) (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) :
    0 < flowG L b ∧ flowG L b ≤ 1 ∧ 0 < flowV L b ∧ flowV L b ≤ 1 := by
  have hb' : ENNReal.ofReal (b:ℝ) < criticalIntensity L := by simpa using hb
  have hG := Auxiliary49.flowG_pos_of_mean_one hb hm
  have hχ := chiReal_pos hb'
  refine ⟨hG,?_,flowV_pos hb',?_⟩
  · have hi := Auxiliary49.integrable_weight_of_volumeBiasedReal_ne_zero (finLift (attachRate L b 1)) (by rw [hm]; norm_num)
    have hu := integral_mono hi ((Auxiliary49.integrable_root_card hb).mul_const (flowG L b)⁻¹)
      (fun ω => mul_le_mul_of_nonneg_left (Auxiliary49.finLift_attachRate_one_bounds hL hb hG (cluster ω 0)).2 ENNReal.toReal_nonneg)
    rw [integral_mul_const, integral_toReal measurable_encard_cluster.aemeasurable ((ae_encard_cluster_ne_top hb).mono fun ω h => h.lt_top)] at hu
    change _ ≤ (susceptibility L b).toReal * (flowG L b)⁻¹ at hu
    rw [← chiReal_coe] at hu
    rw [volumeBiasedReal,div_eq_iff hχ.ne',one_mul] at hm
    rw [hm] at hu
    have hv : 1 ≤ (flowG L b)⁻¹ := by nlinarith only [hu,hχ]
    simpa only [one_div, one_mul] using (le_div_iff₀ hG).mp (show 1 ≤ 1 / flowG L b by simpa only [one_div] using hv)
  · have htree := volumeMoment_le_tree L b (k := 2) (by decide)
    change volumeMoment L b 2 ≤ (1 : ℕ) * susceptibility L b ^ 3 at htree
    simp only [Nat.cast_one, one_mul, volumeMoment_two] at htree
    have hh := ENNReal.toReal_mono (ENNReal.pow_ne_top (susceptibility_lt_top hb).ne) htree
    rw [volumeSecondMoment_toReal_eq hb, ENNReal.toReal_pow, ← chiReal_coe] at hh
    exact (div_le_one (sq_pos_of_pos hχ)).mpr ((mul_le_mul_iff_right₀ hχ).mp (by nlinarith only [hh]))

theorem chi_bijection_from_mean {L : ℕ} (hL : 1 ≤ L) (hmean : ∀ b, Auxiliary71.Sub L b → volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) :
    let I := {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L}
    StrictMonoOn (chiReal L) I ∧ chiReal L '' I = Ici 1 ∧ flowTime L '' I = Ici 0 := by
  have divg := chi_divergence_of_inputs (finite_volume_tree_bound_of_inputs (fun (Λ : Type) _ _ J hJ f _ hb => merger_generator_deriv J hJ f hb)
    (fun L b A x _ hE => cluster_conditioning_indep L b A x hE)) hL
  let bc := (criticalIntensity L).toReal
  have hfin := (criticalIntensity_lt_top L hL).ne
  have hzero : chiReal L 0 = 1 := by simp [chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]
  have hbc : 0 < bc := by
    apply ENNReal.toReal_pos _ hfin
    intro he
    have h := divg.2.1
    simp [he,Bridge.susceptibility_eq_chi,PercLib.Percolation.Bond.chi_intensity_zero] at h
  intro I
  have hI : I = Ico 0 bc := by
    ext x
    change 0 ≤ x ∧ _ ↔ 0 ≤ x ∧ _
    exact and_congr_right fun hx => ENNReal.ofReal_lt_iff_lt_toReal hx hfin
  have hd (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt (chiReal L) (flowG L x*chiReal L x^2) I x ∧ 0 < flowG L x*chiReal L x^2 := by
    have hχ := chiReal_pos hx.2
    have hb : Auxiliary71.Sub L x.toNNReal := hx.2
    have hg := Auxiliary49.flowG_pos_of_mean_one hb (hmean _ hb)
    rw [Real.coe_toNNReal _ hx.1] at hg
    exact ⟨(chi_deriv_of_pos hg hχ).mono (fun _ hy => hy.1),mul_pos hg (sq_pos_of_pos hχ)⟩
  have hcont : ContinuousOn (chiReal L) I := fun x hx => (hd x hx).1.continuousWithinAt
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (hI ▸ convex_Ico _ _) hcont (fun x hx => ((hd x (interior_subset hx)).1).mono interior_subset)
    (fun x hx => (hd x (interior_subset hx)).2)
  have hi : chiReal L '' I = Ici 1 := by
    apply Set.Subset.antisymm
    · rintro y ⟨x,hx,rfl⟩
      exact one_le_chiReal hx.2
    intro y hy
    have hpos : ∀ᶠ x : ℝ in 𝓝[<] bc, x ∈ Ioo 0 bc := Ioo_mem_nhdsLT hbc
    obtain ⟨u,hu,huy⟩ := (hpos.and (divg.2.2.eventually_ge_atTop y)).exists
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc hu.1.le (hcont.mono (show Icc 0 u ⊆ I by rw [hI]; exact fun x h => ⟨h.1,h.2.trans_lt hu.2⟩))
      (show y ∈ Icc (chiReal L 0) (chiReal L u) by rw [hzero]; exact ⟨hy,huy⟩)
    exact ⟨x,hI ▸ ⟨hx.1,hx.2.trans_lt hu.2⟩,he⟩
  refine ⟨hmono,hi,Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨x,hx,rfl⟩
    exact Real.log_nonneg (one_le_chiReal hx.2)
  · intro y hy
    have hmem : Real.exp y ∈ chiReal L '' I := hi ▸ Real.one_le_exp hy
    obtain ⟨x,hx,he⟩ := hmem
    exact ⟨x,hx,by change Real.log (chiReal L x) = y; rw [he,Real.log_exp]⟩

private theorem count_random_set {Ω V : Type*} [MeasurableSpace Ω] [Countable V]
    (μ : Measure Ω) (X : Ω → Set V) (hm : ∀ v, MeasurableSet {q | v ∈ X q}) : (∫⁻ q, ((X q).encard : ℝ≥0∞) ∂μ) = ∑' v, μ {q | v ∈ X q} := by
  classical
  have hc (q) : ((X q).encard : ℝ≥0∞) = ∑' v, {q | v ∈ X q}.indicator (fun _ => (1:ℝ≥0∞)) q := by
    rw [← ENNReal.tsum_set_one (X q),tsum_subtype (X q) (fun _ => (1:ℝ≥0∞))]
    refine tsum_congr fun v => ?_
    simp [Set.indicator]
  simp_rw [hc]
  rw [lintegral_tsum fun v => (measurable_const.indicator (hm v)).aemeasurable]
  exact tsum_congr fun v => lintegral_indicator_one (hm v)

universe u

theorem independent_card_powers {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Set Ω) (X Y U V : Ω → Set Site) (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U) (hV : Measurable V) (k l : ℕ)
    (H : ∀ (u : Fin k → Site) (v : Fin l → Site), μ {q | (∀ a, u a ∈ X q) ∧ (∀ b, v b ∈ Y q) ∧ q ∈ D} ≤
        μ {q | ∀ a, u a ∈ U q} * μ {q | ∀ b, v b ∈ V q}) :
    (∫⁻ q in D, ((X q).encard : ℝ≥0∞)^k * ((Y q).encard : ℝ≥0∞)^l ∂μ) ≤ (∫⁻ q, ((U q).encard : ℝ≥0∞)^k ∂μ) * ∫⁻ q, ((V q).encard : ℝ≥0∞)^l ∂μ := by
  classical
  let T (A B : Set Site) := (Set.pi (Set.univ : Set (Fin k)) fun _ => A) ×ˢ (Set.pi (Set.univ : Set (Fin l)) fun _ => B)
  have ht (A B : Set Site) : ((T A B).encard:ℝ≥0∞) = (A.encard:ℝ≥0∞)^k*(B.encard:ℝ≥0∞)^l := by
    simp [T,Set.encard_prod,Set.encard_pi_eq_prod_encard,← ENat.toENNReal_pow]
  have hm {Γ : Type u} [MeasurableSpace Γ] {A B : Γ → Set Site} (ma : Measurable A) (mb : Measurable B)
      (p : (Fin k → Site) × (Fin l → Site)) : MeasurableSet {q | p ∈ T (A q) (B q)} := by
    simp only [T,Set.mem_prod,Set.mem_univ_pi,Set.ofPred_and,Set.ofPred_forall]
    exact (MeasurableSet.iInter fun j => ma (measurableSet_mem (p.1 j))).inter (MeasurableSet.iInter fun j => mb (measurableSet_mem (p.2 j)))
  rw [← lintegral_prod_mul (f := fun q => ((U q).encard:ℝ≥0∞)^k) (g := fun q => ((V q).encard:ℝ≥0∞)^l) ((Bridge.measurable_coe_encard.comp hU).pow_const k).aemeasurable
    ((Bridge.measurable_coe_encard.comp hV).pow_const l).aemeasurable]
  simp_rw [← ht]
  rw [count_random_set (μ.restrict D) (fun q => T (X q) (Y q)) (hm hX hY),
    count_random_set (μ.prod μ) (fun q => T (U q.1) (V q.2)) (hm (hU.comp measurable_fst) (hV.comp measurable_snd))]
  refine tsum_le_tsum fun ⟨u,v⟩ => ?_
  dsimp only
  rw [Measure.restrict_apply (hm hX hY (u,v))]
  rw [show {q : Ω × Ω | (u,v) ∈ T (U q.1) (V q.2)} = {q | ∀ a, u a ∈ U q} ×ˢ {q | ∀ b, v b ∈ V q} by ext q; simp [T],Measure.prod_prod]
  simpa [T,Set.inter_def,and_assoc] using H u v

theorem one_end_coefficients {C S Cv Cw P d G h : ℝ} (hC : 0 ≤ C) (hCS : C ≤ S)
    (hv : 0 ≤ Cv) (hw : 0 ≤ Cw) (hd : 0 < d) (hd₁ : d ≤ 1) (hG : 0 < G) (hG₁ : G ≤ 1) (hh : 0 ≤ h) (hP : P = 1000*(1+Cw+S*(1+Cv)))
    (hsmall : P*(1+h)*Real.sqrt (d/G^3) ≤ 1) : let ε := Real.sqrt (2*d)
    C/G * (ε+2*(3*ε*h)+2*(Cv/G)*ε^2) ≤ 1/64 ∧ Cw*d*(h/70) ≤ 1/64 := by
  intro ε
  let w := Real.sqrt (d/G^3)
  let e := ε/G
  have hS := hC.trans hCS
  have hp : 1000 ≤ P := by rw [hP]; nlinarith [mul_nonneg hS (by linarith : 0 ≤ 1+Cv)]
  have hex : ε^2 = 2*d := Real.sq_sqrt (by positivity)
  have hsq : w^2 = d/G^3 := Real.sq_sqrt (by positivity)
  have hGpow : G^3 ≤ 1 := pow_le_one₀ hG.le hG₁
  have hdw : d ≤ w := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [hsq]
    exact (by nlinarith : d^2 ≤ d).trans ((le_div_iff₀ (pow_pos hG _)).mpr (by simpa using mul_le_mul_of_nonneg_left hGpow hd.le))
  have he : e ≤ 2*w := by
    apply le_of_sq_le_sq _ (by dsimp [w]; positivity)
    dsimp only [e]; rw [div_pow,hex,mul_pow,hsq]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hG₁ hd.le]
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  have he₀ : 0 ≤ e := div_nonneg (Real.sqrt_nonneg _) hG.le
  have h1 : w ≤ 1 := by
    change P*(1+h)*w ≤ 1 at hsmall
    nlinarith only [mul_nonneg (show 0 ≤ P from by linarith) (mul_nonneg hh hw₀), mul_le_mul_of_nonneg_right hp hw₀,hsmall]
  have esq : e^2 ≤ 4*w := by nlinarith only [pow_le_pow_left₀ he₀ he 2, mul_le_mul_of_nonneg_left h1 hw₀]
  have hterm : e+6*e*h+2*Cv*e^2 ≤ (12+8*Cv)*(1+h)*w := by
    nlinarith only [he, mul_le_mul_of_nonneg_right he hh, mul_le_mul_of_nonneg_left esq hv, mul_nonneg hv (mul_nonneg hh hw₀), hw₀]
  have hfac : C*(12+8*Cv)*64 ≤ P := by rw [hP]; nlinarith only [hCS, hC, mul_le_mul_of_nonneg_right hCS hv, mul_nonneg hS hv,hw]
  have hc' := mul_le_mul_of_nonneg_left hterm hC
  have hlast := mul_le_mul_of_nonneg_right hfac (mul_nonneg (by linarith : 0 ≤ 1+h) hw₀)
  have hw' : Cw*64 ≤ P := by rw [hP]; nlinarith [mul_nonneg hS (by linarith : 0 ≤ 1+Cv)]
  have hw'' := mul_le_mul_of_nonneg_right hw' (mul_nonneg (by linarith : 0 ≤ 1+h) hw₀)
  change P*(1+h)*w ≤ 1 at hsmall
  constructor
  · rw [show C/G*(ε+2*(3*ε*h)+2*(Cv/G)*ε^2) = C*(e+6*e*h+2*Cv*e^2) by dsimp only [e]; ring]
    linarith only [hsmall,hlast,hc']
  · nlinarith only [mul_le_mul_of_nonneg_left hdw (mul_nonneg hw hh),hw'', mul_nonneg hw hw₀,mul_nonneg hw (mul_nonneg hh hw₀),hsmall]

end Auxiliary2967

end Z6

end
