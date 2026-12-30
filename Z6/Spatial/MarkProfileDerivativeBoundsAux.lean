module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Evolution.FourierAttachmentFixedSetDerivativeAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Foundations.UniformIntegrability
import Z6.Bridge.Critical

/-!
# Attachment weights and moments for the mark profile

The positive attachment coefficients give a characteristic function for the attachment square. Its
moments are controlled by the joining displacement law.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary103

abbrev Site := Fin 6 → ℤ

private theorem cE_eq_attachMeasure (L : ℕ) (b : ℝ≥0) (A : Finset Site) (z : Site) :
    (∫⁻ ω, mergeRate L A (clusterOff A ω z) ∂percolationMeasure L b) =
      attachMeasure L b A z := by
  classical
  unfold attachMeasure
  have hmeas (x : Site) : MeasurableSet {ω : Bond → Bool | z ∈ clusterOff A ω x} := by
    exact Auxiliary47.measurable_clusterOff' A x (measurableSet_mem z)
  have he (ω : Bond → Bool) : mergeRate L A (clusterOff A ω z) =
      ∑' x : {x : Site // x ∉ A},
        {η : Bond → Bool | z ∈ clusterOff A η x}.indicator
          (fun _ => ENNReal.ofReal (attachWeight L A x)) ω := by
    rw [Auxiliary49.mergeRate_finite_left,
      tsum_subtype (clusterOff A ω z) (fun x => ENNReal.ofReal (attachWeight L A x))]
    change _ = ∑' x : ↥((A : Set Site)ᶜ), _
    rw [tsum_subtype (A : Set Site)ᶜ (fun x =>
      {η : Bond → Bool | z ∈ clusterOff A η x}.indicator
        (fun _ => ENNReal.ofReal (attachWeight L A x)) ω)]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A
    · have hn : x ∉ clusterOff A ω z := by
        by_cases hz : z ∈ A
        · simp [clusterOff_of_mem hz]
        · rw [clusterOff_of_notMem hz]
          exact fun h => Auxiliary49.not_mem_of_mem_cluster_closeAt hz h hx
      simp [Set.indicator_apply, hx, hn]
    · have hs : x ∈ clusterOff A ω z ↔ z ∈ clusterOff A ω x := by
        by_cases hz : z ∈ A
        · rw [clusterOff_of_mem hz, clusterOff_of_notMem hx]
          have h := Auxiliary49.not_mem_of_mem_cluster_closeAt (A := A) (ω := ω) (y := z) hx
          exact ⟨False.elim, fun hz' => (h hz' hz).elim⟩
        · rw [clusterOff_of_notMem hx, clusterOff_of_notMem hz]
          exact mem_cluster_comm _ _ _
      simp [Set.indicator_apply, hx, hs]
  simp_rw [he]
  rw [lintegral_tsum fun (x : {x : Site // x ∉ A}) =>
    (measurable_const.indicator (hmeas x)).aemeasurable]
  exact tsum_congr fun x => by rw [lintegral_indicator_const (hmeas x)]; rfl

private theorem domainMean_single {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (S : Set Site) (x z : Site) :
    Auxiliary78.Domain.domainMean L b (fun y => if y = z then 1 else 0) S x =
      (percolationMeasure L b {ω | z ∈ Auxiliary78.Domain.domainCluster S ω x}).toReal := by
  classical
  have hmeas := Auxiliary78.Domain.measurable_domainCluster S x (measurableSet_mem z)
  unfold Auxiliary78.Domain.domainMean
  change _ = (percolationMeasure L b).real {ω | z ∈ Auxiliary78.Domain.domainCluster S ω x}
  rw [← integral_indicator_one (show MeasurableSet {ω | z ∈ Auxiliary78.Domain.domainCluster S ω x}
    from hmeas)]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  have hfin : (Auxiliary78.Domain.domainCluster S ω x).Finite := by
    by_cases hx : x ∈ S
    · rw [Auxiliary78.Domain.domainCluster, ite_eq_left hx]
      exact (hω x).subset (cluster_mono (Auxiliary78.Domain.cut_le S ω) x)
    · simp [Auxiliary78.Domain.domainCluster, hx]
  simp [Auxiliary78.Domain.liftMark, finLift, hfin, Set.indicator_apply]

private theorem flux_single {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (z : Site) :
    Auxiliary78.Domain.flux L b (fun y => if y = z then 1 else 0) univ A =
      (attachMeasure L b A z).toReal := by
  classical
  rw [Auxiliary78.Domain.flux]
  rw [show (univ : Set Site) \ (A : Set Site) = (A : Set Site)ᶜ by ext x; simp]
  simp only [domainMean_single hb, Auxiliary78.Domain.domain_compl]
  change (∑ a ∈ A, ∑' y, interaction L (y - a) * (twoPointOff L b A y z).toReal) = _
  have hsum (a : Site) :
      Summable fun y => interaction L (y - a) * (twoPointOff L b A y z).toReal := by
    apply Summable.of_nonneg_of_le
      (fun y => mul_nonneg (Bridge.interaction_nonneg L _) ENNReal.toReal_nonneg) _
      (Auxiliary214.summable_J L a)
    intro y
    apply mul_le_of_le_one_right (Bridge.interaction_nonneg L _)
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa [twoPointOff] using
      (prob_le_one (μ := percolationMeasure L b) (s := {ω | z ∈ clusterOff A ω y})))
  rw [← Summable.tsum_finsetSum (fun a _ => hsum a)]
  simp_rw [← Finset.sum_mul]
  unfold attachMeasure
  have hfin (x : {x : Site // x ∉ A}) :
      ENNReal.ofReal (attachWeight L A x) * twoPointOff L b A x z ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.tsum_toReal_eq hfin]
  change _ = ∑' y : ↥((A : Set Site)ᶜ), _
  rw [tsum_subtype ((A : Set Site)ᶜ)
    (fun y => (ENNReal.ofReal (attachWeight L A y) * twoPointOff L b A y z).toReal)]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ A
  · simp [hy, twoPointOff, clusterOff_of_mem hy]
  · simp [hy, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _),
      attachWeight, twoPointOff]

private noncomputable def rootProb (L : ℕ) (b : ℝ≥0) (A : Finset Site) : ℝ≥0∞ :=
  percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)}

private theorem rootProb_empty (L : ℕ) (b : ℝ≥0) : rootProb L b ∅ = 0 := by
  have h : {ω : Bond → Bool | cluster ω 0 = (↑(∅ : Finset Site) : Set Site)} = ∅ := by
    ext ω
    refine iff_false_intro fun hw => ?_
    have hmem := mem_cluster_self ω (0 : Site)
    change cluster ω 0 = (↑(∅ : Finset Site) : Set Site) at hw
    simp [hw] at hmem
  rw [rootProb, h, measure_empty]

private theorem tsum_attachMeasure (L : ℕ) (b : ℝ≥0) (A : Finset Site) :
    (∑' z, attachMeasure L b A z) = attachMoment L b A 1 := by
  unfold attachMeasure attachMoment
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, Auxiliary47.offMoment_one_eq_tsum_twoPointOff]

private theorem attachMeasure_ne_top {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (z : Site) :
    attachMeasure L b A z ≠ ⊤ :=
  ne_top_of_le_ne_top (by
    rw [tsum_attachMeasure]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (susceptibility_lt_top hb).ne) (Auxiliary49.attachMoment_one_le hL b A)) (le_tsum _ z)

private theorem deriv_twoPoint_eq {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b =
      (∑' A, rootProb L b A * attachMeasure L b A z).toReal := by
  classical
  have hd := Auxiliary78.Domain.domain_deriv hL hb univ
    (g := fun y => if y = z then 1 else 0) (fun y => by split_ifs <;> norm_num) 0
  have hlocal : (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) =ᶠ[𝓝[Ici 0] (b : ℝ)]
      (fun c : ℝ => Auxiliary78.Domain.domainMean L c.toNNReal (fun y => if y = z then 1 else 0) univ 0) := by
    have hsub : {c : ℝ | (c.toNNReal : ℝ≥0∞) < criticalIntensity L} ∈ 𝓝 (b : ℝ) := by
      exact (isOpen_lt (ENNReal.continuous_coe.comp continuous_real_toNNReal)
        continuous_const).mem_nhds (by simpa using hb)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hsub] with c hc
    rw [domainMean_single hc]
    have he : Auxiliary78.Domain.cut (univ : Set Site) = id := by
      funext ω e
      simp [Auxiliary78.Domain.cut]
    simp [Auxiliary78.Domain.domainCluster, he, twoPoint]
  have he : Auxiliary78.Domain.cut (univ : Set Site) = id := by
    funext ω e
    simp [Auxiliary78.Domain.cut]
  have hbEq : (twoPoint L b z).toReal =
      Auxiliary78.Domain.domainMean L b (fun y => if y = z then 1 else 0) univ 0 := by
    rw [domainMean_single hb]
    simp [Auxiliary78.Domain.domainCluster, he, twoPoint]
  have hd' := hd.congr_of_eventuallyEq hlocal (by simpa using hbEq)
  rw [hd'.derivWithin (uniqueDiffOn_Ici 0 b b.coe_nonneg)]
  simp only [Auxiliary78.Domain.growth, Auxiliary78.Domain.domainCluster, mem_univ, ite_true, he, id_eq]
  let F : Set Site → ℝ≥0∞ := finLift fun A => attachMeasure L b A z
  have hreal (K : Set Site) : (F K).toReal = finLift (fun A => (attachMeasure L b A z).toReal) K := by
    simp only [F, finLift]
    split_ifs <;> simp
  have hflux : Auxiliary78.Domain.flux L b (fun y => if y = z then 1 else 0) univ = fun A => (attachMeasure L b A z).toReal := funext (fun A => flux_single hb A z)
  rw [hflux]
  simp_rw [← hreal]
  rw [integral_toReal (aemeasurable_comp_cluster' hb F)
    (ae_of_all _ fun ω => by
      unfold F finLift
      split_ifs
      · exact (attachMeasure_ne_top hL hb _ _).lt_top
      · exact ENNReal.zero_lt_top),
    lintegral_comp_cluster_eq_tsum hb]
  simp [F, rootProb, finLift_coe]

private noncomputable def rootWeight (L : ℕ) (b : ℝ≥0) (A : Finset Site) : ℝ≥0∞ :=
  rootProb L b A * A.card / susceptibility L b

private noncomputable def attachmentWeight (L : ℕ) (b : ℝ≥0) (A : Finset Site)
    (z : Site) : ℝ≥0∞ :=
  attachMeasure L b A z / ENNReal.ofReal (flowG L b * chiReal L b * A.card)

private theorem volumeBiased_atoms {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (f : Set Site → ℝ≥0∞) :
    volumeBiased L b f = ∑' A, rootWeight L b A * f A := by
  rw [volumeBiased, lintegral_comp_cluster_eq_tsum hb (fun C => (C.encard : ℝ≥0∞) * f C),
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  simp only [rootWeight, div_eq_mul_inv, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  ac_rfl

private theorem attachment_mass {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hG : 0 < flowG L b) (hχ : 0 < chiReal L b) (A : Finset Site) :
    (∑' z, attachmentWeight L b A z) = ENNReal.ofReal (attachRate L b 1 A) := by
  unfold attachmentWeight
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_attachMeasure, attachRate, volumeMoment_one, ← chiReal_coe,
    ← div_eq_mul_inv]
  have hden : flowG L b * (A.card : ℝ) * chiReal L b =
      flowG L b * chiReal L b * A.card := by ring
  rw [hden]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have hzero : attachMoment L b ∅ 1 = 0 := by simp [attachMoment, attachWeight]
    simp [hzero]
  · rw [ENNReal.ofReal_div_of_pos (by exact mul_pos (mul_pos hG hχ) (by exact_mod_cast hA.card_pos))]
    congr 1
    exact (ENNReal.ofReal_toReal (by
      apply ne_top_of_le_ne_top
      · have : (susceptibility L b) ≠ ⊤ := by
          intro ht
          simp [chiReal_coe, ht] at hχ
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top A.card) this
      · exact Auxiliary49.attachMoment_one_le hL b A)).symm

private theorem attachment_mass_le {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b) (A : Finset Site) :
    (∑' z, attachmentWeight L b A z) ≤ ENNReal.ofReal (flowG L b)⁻¹ := by
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  rw [attachment_mass hL hG hχ]
  exact ENNReal.ofReal_le_ofReal (Auxiliary49.attachRate_one_le_inv_flowG hL hb hG A)

private theorem rootWeight_mass {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : (∑' A, rootWeight L b A) = 1 := by
  simpa only [mul_one] using ((volumeBiased_atoms hb (fun _ => 1)).symm.trans (by
    rw [volumeBiased]
    simp only [mul_one]
    change susceptibility L b / susceptibility L b = 1
    exact ENNReal.div_self (ne_of_gt (zero_lt_one.trans_le (one_le_susceptibility L b)))
      (susceptibility_lt_top hb).ne))

private theorem attachment_mean {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) :
    (∑' A, rootWeight L b A * ∑' z, attachmentWeight L b A z) = 1 := by
  let v := ∑' A, rootWeight L b A * ∑' z, attachmentWeight L b A z
  have hv : v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
    calc
      v ≤ ∑' A, rootWeight L b A * ENNReal.ofReal (flowG L b)⁻¹ :=
        tsum_le_tsum fun A => mul_le_mul_right (attachment_mass_le hL hb hG A) _
      _ = _ := by rw [ENNReal.tsum_mul_right, rootWeight_mass hb, one_mul])
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  rw [Auxiliary49.volumeBiasedReal_eq_toReal hb _ (fun C => (Auxiliary49.finLift_attachRate_one_bounds hL hb hG C).1),
    volumeBiased_atoms hb] at hm
  simp only [finLift_coe, ← attachment_mass hL hG hχ] at hm
  calc
    v = ENNReal.ofReal v.toReal := (ENNReal.ofReal_toReal hv).symm
    _ = 1 := by rw [show v.toReal = 1 from hm, ENNReal.ofReal_one]

private theorem root_attachment {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L b) (A : Finset Site) (z : Site) :
    rootWeight L b A * attachmentWeight L b A z =
      rootProb L b A * attachMeasure L b A z / ENNReal.ofReal (flowG L b * chiReal L b ^ 2) := by
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  have hc : ENNReal.ofReal (chiReal L b) = susceptibility L b := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [rootWeight, rootProb_empty]
  have hcard : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_ne_zero
  rw [rootWeight, attachmentWeight, ENNReal.ofReal_mul (mul_nonneg hG.le hχ.le),
    ENNReal.ofReal_natCast]
  have hden : ENNReal.ofReal (flowG L b * chiReal L b ^ 2) =
      ENNReal.ofReal (flowG L b * chiReal L b) * susceptibility L b := by
    rw [pow_two, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hG.le hχ.le), hc]
  rw [hden]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top A.card)) (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.mul_inv (Or.inr (susceptibility_lt_top hb).ne) (Or.inl ENNReal.ofReal_ne_top)]
  calc
    _ = (A.card : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹ *
        (rootProb L b A * attachMeasure L b A z *
          ((ENNReal.ofReal (flowG L b * chiReal L b))⁻¹ * (susceptibility L b)⁻¹)) := by
      generalize (A.card : ℝ≥0∞) = c
      generalize susceptibility L b = χ
      ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _), one_mul]

private theorem sigma_eq_atoms {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) (z : Site) :
    0 ≤ sigmaLaw L b z ∧
    ENNReal.ofReal (sigmaLaw L b z) = ∑' A, rootWeight L b A * attachmentWeight L b A z := by
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  let u := ∑' A, rootWeight L b A * attachmentWeight L b A z
  have hu : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    calc
      u ≤ _ := tsum_le_tsum fun A => mul_le_mul_right (le_tsum (attachmentWeight L b A) z) _
      _ = (1 : ℝ≥0∞) := attachment_mean hL hb hG hm)
  have he : sigmaLaw L b z = u.toReal := by
    unfold sigmaLaw u
    rw [deriv_twoPoint_eq hL hb]
    simp_rw [root_attachment hb hG, div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (mul_nonneg hG.le (sq_nonneg _))]
  rw [he, ENNReal.ofReal_toReal hu]
  exact ⟨ENNReal.toReal_nonneg, rfl⟩

@[expose] noncomputable def radial (j : ℕ) (z : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (‖latticeEuclid z‖ ^ j)

-- The subcritical tail estimate gives finiteness of the nonnegative spatial-moment sum.
private theorem twoPoint_radial_lt_top {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (j : ℕ) :
    (∑' z, radial j z * twoPoint L b z) < ⊤ := by
  let f (ω : Bond → Bool) := ∑' z : cluster ω 0, radial j z
  let g (z : Site) := {ω : Bond → Bool | z ∈ cluster ω 0}.indicator (fun _ => radial j z)
  have he (ω : Bond → Bool) : f ω = ∑' z, g z ω := by
    dsimp only [f]
    rw [tsum_subtype]
    rfl
  have hg (z : Site) : Measurable (g z) := measurable_const.indicator (measurableSet_mem_cluster z)
  have hf : Measurable f := (funext he) ▸ Measurable.tsum hg
  obtain ⟨N, hN⟩ := ((subcritical_uniform_integrability hL hb).2.2 j |>.eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists
  let S := {ω | (N : ℝ≥0∞) ≤ f ω}
  have hS : MeasurableSet S := measurableSet_le measurable_const hf
  have htail : (∫⁻ ω in S, f ω ∂percolationMeasure L b) < 1 := by
    apply lt_of_le_of_lt (le_iSup_of_le b ?_) hN
    refine le_iSup_of_le (show b ≤ b from le_rfl) ?_
    rfl
  have hsmall : (∫⁻ ω in Sᶜ, f ω ∂percolationMeasure L b) ≤ (N : ℝ≥0∞) := by
    calc
      _ ≤ ∫⁻ _ in Sᶜ, (N : ℝ≥0∞) ∂percolationMeasure L b :=
        setLIntegral_mono' hS.compl fun _ hω => le_of_not_ge hω
      _ ≤ _ := by rw [setLIntegral_const]; exact mul_le_of_le_one_right zero_le prob_le_one
  have hfin : (∫⁻ ω, f ω ∂percolationMeasure L b) < ⊤ := by
    rw [← lintegral_add_compl f hS]
    exact ENNReal.add_lt_top.2 ⟨htail.trans (by simp), hsmall.trans_lt (ENNReal.natCast_lt_top N)⟩
  simp_rw [he] at hfin
  rw [lintegral_tsum fun z => (hg z).aemeasurable] at hfin
  simpa only [g, lintegral_indicator_const (measurableSet_mem_cluster _), twoPoint] using hfin

private theorem lattice_add (x y : Site) :
    latticeEuclid (x + y) = latticeEuclid x + latticeEuclid y := by
  ext i
  simp [latticeEuclid]

private theorem lattice_neg (x : Site) : latticeEuclid (-x) = -latticeEuclid x := by
  ext i
  simp [latticeEuclid]

private theorem radial_add (j : ℕ) (x y : Site) :
    radial j (x + y) ≤ ENNReal.ofReal ((2 : ℝ) ^ j / 2) * (radial j x + radial j y) := by
  have h := (convexOn_pow (𝕜 := ℝ) j).2 (norm_nonneg (latticeEuclid x))
    (norm_nonneg (latticeEuclid y)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at h
  have hs : (1 / 2 : ℝ) * ‖latticeEuclid x‖ + 1 / 2 * ‖latticeEuclid y‖ =
      (‖latticeEuclid x‖ + ‖latticeEuclid y‖) / 2 := by ring
  rw [hs, div_pow] at h
  have hb := (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) j)).1 h
  unfold radial
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    ‖latticeEuclid (x + y)‖ ^ j ≤ (‖latticeEuclid x‖ + ‖latticeEuclid y‖) ^ j := by
      rw [lattice_add]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
    _ ≤ _ := hb.trans_eq (by ring)

private theorem radial_neg (j : ℕ) (z : Site) : radial j (-z) = radial j z := by
  simp [radial, lattice_neg]

private theorem attachMeasure_le {L : ℕ} {b : ℝ≥0} (A : Finset Site) (z : Site) :
    open Classical in
    attachMeasure L b A z ≤
      ∑' a : Site, (if a ∈ A then ∑' y : Site, ENNReal.ofReal (interaction L (y-a)) *
        twoPoint L b (z-y) else 0) := by
  classical
  have ht (x : Site) : twoPointOff L b A x z ≤ twoPoint L b (z-x) := by
    rw [← Auxiliary214.measure_mem_cluster]
    exact measure_mono fun ω h => Auxiliary214.clusterOff_subset A ω x h
  calc
    _ ≤ ∑' x : ↥((A : Set Site)ᶜ), ENNReal.ofReal (attachWeight L A x) * twoPoint L b (z-x) :=
      tsum_le_tsum fun x => mul_le_mul_right (ht x) _
    _ ≤ ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * twoPoint L b (z-x) :=
      tsum_comp_le_tsum_of_injective
        (f := (Subtype.val : ↥((A : Set Site)ᶜ) → Site)) Subtype.val_injective
        (fun x => ENNReal.ofReal (attachWeight L A x) * twoPoint L b (z-x))
    _ = _ := by
      simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Bridge.interaction_nonneg L _), Finset.sum_mul]
      let f (a : Site) := ∑' y : Site, ENNReal.ofReal (interaction L (y-a)) * twoPoint L b (z-y)
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      change (∑ a ∈ A, f a) = _
      rw [← Finset.tsum_subtype A f]
      change (∑' a : (A : Set Site), f a) = _
      rw [tsum_subtype (A : Set Site) f]
      exact tsum_congr fun a => by by_cases ha : a ∈ A <;> simp [ha, f]

private theorem rootProb_mem_sum {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (a : Site) :
    open Classical in
    (∑' A : Finset Site, if a ∈ A then rootProb L b A else 0) = twoPoint L b a := by
  classical
  rw [twoPoint_eq_lintegral, lintegral_comp_cluster_eq_tsum hb]
  exact tsum_congr fun A => by by_cases ha : a ∈ A <;> simp [rootProb, ha]

private theorem joining_upper {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    (∑' A, rootProb L b A * attachMeasure L b A z) ≤
      ∑' a : Site, ∑' d : Site, twoPoint L b a * ENNReal.ofReal (interaction L d) *
        twoPoint L b (z - a - d) := by
  classical
  refine (tsum_le_tsum fun A => mul_le_mul_right (attachMeasure_le A z) _).trans_eq ?_
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  apply tsum_congr
  intro a
  let f (y : Site) := ENNReal.ofReal (interaction L (y-a)) * twoPoint L b (z-y)
  have he (A : Finset Site) : rootProb L b A * (if a ∈ A then ∑' y, f y else 0) =
      (if a ∈ A then rootProb L b A else 0) * ∑' y, f y := by split_ifs <;> simp
  simp_rw [show (fun y : Site => ENNReal.ofReal (interaction L (y - a)) * twoPoint L b (z - y)) = f from rfl,
    he, ENNReal.tsum_mul_right, rootProb_mem_sum hb]
  rw [← ENNReal.tsum_mul_left, ← (Equiv.addLeft a).tsum_eq
    (fun y => twoPoint L b a * f y)]
  refine tsum_congr fun d => ?_
  simp only [Equiv.coe_addLeft, f, add_sub_cancel_left, mul_assoc]
  congr 2
  abel

theorem sigma_radial_lt_top {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) (j : ℕ) :
    (∑' z, radial j z * ENNReal.ofReal (sigmaLaw L b z)) < ⊤ := by
  let T := twoPoint L b
  let J (z : Site) := ENNReal.ofReal (interaction L z)
  let k := ENNReal.ofReal ((2 : ℝ) ^ j / 2)
  let U (z : Site) := 1 + radial j z
  let e := ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
  have ht : (∑' z, U z * T z) < ⊤ := by
    simp only [U, add_mul, one_mul, tsum_add, T, tsum_twoPoint]
    exact ENNReal.add_lt_top.2 ⟨susceptibility_lt_top hb, twoPoint_radial_lt_top hL hb j⟩
  have hj : (∑' z, U z * J z) < ⊤ := by
    let S := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))
    rw [tsum_eq_sum (s := S) (fun z hz => by
      simp [J, Bridge.interaction_eq_zero_of_notMem L z hz])]
    exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.mul_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩) ENNReal.ofReal_lt_top
  have hu (x y : Site) : U (x+y) ≤ (1+k) * (U x * U y) := by
    calc
      _ ≤ 1 + k * (radial j x + radial j y) := add_le_add_right (radial_add j x y) 1
      _ ≤ _ := by
        have he : U x * U y = 1 + (radial j x + radial j y) + radial j x * radial j y := by
          simp only [U, add_mul, mul_add, one_mul, mul_one]
          ac_rfl
        rw [he, add_mul, one_mul]
        apply add_le_add
        · exact le_add_right (le_add_right le_rfl)
        · apply mul_le_mul_right
          calc
            _ ≤ 1 + (radial j x + radial j y) := le_add_left le_rfl
            _ ≤ _ := le_add_right le_rfl
  have hbound (a d v : Site) :
      radial j (a+d+v) ≤ (1+k)^2 * (U a * U d * U v) := by
    calc
      _ ≤ U (a+d+v) := le_add_left le_rfl
      _ ≤ _ := (hu (a+d) v).trans (by
        rw [pow_two]
        calc
          _ ≤ (1+k) * (((1+k) * (U a * U d)) * U v) :=
            mul_le_mul_right (mul_le_mul_left (hu a d) _) _
          _ = _ := by ac_rfl)
  have hsum :
      (∑' z, radial j z * ∑' a : Site, ∑' d : Site, T a * J d * T (z-a-d)) < ⊤ := by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm (f := fun z a => ∑' d : Site, radial j z * (T a * J d * T (z-a-d)))]
    refine lt_of_le_of_lt (tsum_le_tsum (g := fun a : Site => ∑' d : Site, ∑' v : Site,
      (1+k)^2 * ((U a * T a) * (U d * J d) * (U v * T v))) fun a => ?_) ?_
    · rw [tsum_comm]
      refine tsum_le_tsum fun d => ?_
      rw [← (Equiv.addLeft (a+d)).tsum_eq (fun z => radial j z * (T a * J d * T (z-a-d)))]
      refine tsum_le_tsum fun v => ?_
      simp only [Equiv.coe_addLeft, show ∀ v : Site, a+d+v-a-d = v by intro; abel]
      exact (mul_le_mul_left (hbound a d v) (T a * J d * T v)).trans_eq (by ac_rfl)
    · have hv (a d : Site) : (∑' v : Site, (1+k)^2 * ((U a * T a) * (U d * J d) * (U v * T v))) =
          ((1+k)^2 * (U a * T a) * (U d * J d)) * ∑' v, U v * T v := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun _ => by ac_rfl
      have hd (a : Site) : (∑' d : Site, ((1+k)^2 * (U a * T a) * (U d * J d)) *
          ∑' v, U v * T v) =
          ((1+k)^2 * (U a * T a) * ∑' d, U d * J d) * ∑' v, U v * T v := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      simp_rw [hv, hd, ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_mul_left]
      have hk : 1 + k < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.pow_lt_top hk) ht) hj) ht
  have he : 0 < e := ENNReal.ofReal_pos.2 (mul_pos hG
    (sq_pos_of_pos (chiReal_pos (by simpa using hb))))
  calc
    _ ≤ ∑' z, (radial j z * ∑' a : Site, ∑' d : Site, T a * J d * T (z-a-d)) * e⁻¹ := by
      refine tsum_le_tsum fun z => ?_
      rw [(sigma_eq_atoms hL hb hG hm z).2]
      simp_rw [root_attachment hb hG, div_eq_mul_inv, ENNReal.tsum_mul_right]
      rw [← mul_assoc]
      exact mul_le_mul_left (mul_le_mul_right (joining_upper hb z) _) _
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top hsum (ENNReal.inv_lt_top.2 he)

theorem twoPoint_weighted {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (j : ℕ) :
    (∑' z, radial j z * ENNReal.ofReal (normalizedTwoPoint L b z)) < ⊤ := by
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  simp_rw [normalizedTwoPoint, ENNReal.ofReal_div_of_pos hχ,
    ENNReal.ofReal_toReal (twoPoint_ne_top L b _), div_eq_mul_inv, ← mul_assoc,
    ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top (twoPoint_radial_lt_top hL hb j)
    (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hχ))

noncomputable def squareWeight (L : ℕ) (b : ℝ≥0)
    (p : Finset Site × (Site × Site)) : ℝ≥0∞ :=
  rootWeight L b p.1 * (attachmentWeight L b p.1 p.2.1 * attachmentWeight L b p.1 p.2.2)

theorem square_radial_le {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) (j : ℕ) :
    (∑' p, radial j (p.2.1 - p.2.2) * squareWeight L b p) ≤
      ENNReal.ofReal ((2 : ℝ)^j / flowG L b) *
        ∑' z, radial j z * ENNReal.ofReal (sigmaLaw L b z) := by
  let W := rootWeight L b
  let Q := attachmentWeight L b
  let k := ENNReal.ofReal ((2 : ℝ)^j / 2)
  let g := ENNReal.ofReal (flowG L b)⁻¹
  let R := radial j
  have hdiff (z y : Site) : R (z-y) ≤ k * (R z + R y) := by
    simpa [R, k, sub_eq_add_neg, radial_neg] using radial_add j z (-y)
  have hsum :
      (∑' A, W A * ∑' z, R z * Q A z) = ∑' z, R z * ENNReal.ofReal (sigmaLaw L b z) := by
    simp_rw [(fun z => (sigma_eq_atoms hL hb hG hm z).2), ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    exact tsum_congr fun z => tsum_congr fun A => by dsimp only [W, Q]; ac_rfl
  rw [tsum_prod', show (fun (A : Finset Site) =>
    ∑' p : Site × Site, radial j (p.1-p.2) * squareWeight L b (A,p)) =
      (fun A => ∑' z : Site, ∑' y : Site, R (z-y) * (W A * (Q A z * Q A y))) from
    funext (fun _ => tsum_prod')]
  calc
    _ ≤ ∑' A : Finset Site, ∑' z : Site, ∑' y : Site,
        (k * W A) * ((R z * Q A z) * Q A y + Q A z * (R y * Q A y)) := by
      refine tsum_le_tsum fun A => tsum_le_tsum fun z => tsum_le_tsum fun y => ?_
      exact (mul_le_mul_left (hdiff z y) (W A * (Q A z * Q A y))).trans_eq (by
        simp only [add_mul, mul_add]
        ac_rfl)
    _ = ∑' A, (k * W A) * ((∑' z, R z * Q A z) * (∑' y, Q A y) +
          (∑' z, Q A z) * (∑' y, R y * Q A y)) := by
      simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ ∑' A, (k * W A) * ((∑' z, R z * Q A z) * g + g * (∑' z, R z * Q A z)) :=
      tsum_le_tsum fun A => mul_le_mul_right (add_le_add
        (mul_le_mul_right (attachment_mass_le hL hb hG A) _)
        (mul_le_mul_left (attachment_mass_le hL hb hG A) _)) _
    _ = _ := by
      have hs (A : Finset Site) : (k * W A) * ((∑' z, R z * Q A z) * g + g * (∑' z, R z * Q A z)) =
          (k * g * 2) * (W A * ∑' z, R z * Q A z) := by
        rw [mul_add, show (2 : ℝ≥0∞) = 1 + 1 by norm_num, mul_add, add_mul]
        simp only [mul_one]
        ac_rfl
      simp_rw [hs, ENNReal.tsum_mul_left]
      rw [hsum]
      congr 1
      have hk : 0 ≤ (2 : ℝ)^j / 2 := by positivity
      have hg : 0 ≤ (flowG L b)⁻¹ := inv_nonneg.mpr hG.le
      dsimp only [k, g]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul (mul_nonneg hk hg)]
      congr 1
      ring

private theorem contact_series {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    contactOperator L b (fourierMark θ) A =
      ∑' z, (attachmentWeight L b A z).toReal • mFourier z θ := by
  let M (z : Site) (ω : Bond → Bool) := mergeRate L A (clusterOff A ω z)
  have hM (z : Site) : Measurable (M z) := Auxiliary214.measurable_ext L A z
  have hfin (z : Site) (ω : Bond → Bool) : M z ω ≠ ⊤ :=
    (Auxiliary57.mergeRate_lt_top L A _).ne
  have hnorm (z : Site) :
      (∫⁻ ω, ‖((M z ω).toReal : ℂ) * mFourier z θ‖ₑ ∂percolationMeasure L b) ≤
        attachMeasure L b A z := by
    rw [← cE_eq_attachMeasure]
    refine lintegral_mono fun ω => ?_
    rw [eNorm_mul, ← ofReal_norm (x := ((M z ω).toReal : ℂ)), Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin z ω)]
    exact mul_le_of_le_one_right' (by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (Auxiliary23.norm_mFourier_apply_le θ z))
  have hint (z : Site) :
      (∫ ω, ((M z ω).toReal : ℂ) * mFourier z θ ∂percolationMeasure L b) =
        ((attachMeasure L b A z).toReal : ℂ) * mFourier z θ := by
    rw [integral_mul_const, integral_complex_ofReal,
      integral_toReal (hM z).aemeasurable (ae_of_all _ fun ω => (hfin z ω).lt_top),
      cE_eq_attachMeasure]
  have hs : (∑' z, ∫⁻ ω, ‖((M z ω).toReal : ℂ) * mFourier z θ‖ₑ
      ∂percolationMeasure L b) ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [tsum_attachMeasure]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top A.card)
      (susceptibility_lt_top hb).ne) (Auxiliary49.attachMoment_one_le hL b A)) (tsum_le_tsum hnorm)
  rw [Auxiliary214.contactOperator_fourierMark_coe hL hb θ A]
  change _ * (∫ ω, ∑' z, ((M z ω).toReal : ℂ) * mFourier z θ
    ∂percolationMeasure L b) = _
  have hmeas (z : Site) : AEStronglyMeasurable
      (fun ω => ((M z ω).toReal : ℂ) * mFourier z θ) (percolationMeasure L b) :=
    ((Complex.measurable_ofReal.comp (hM z).ennreal_toReal).mul_const _).aestronglyMeasurable
  rw [integral_tsum hmeas hs, ← tsum_mul_left]
  simp_rw [hint]
  refine tsum_congr fun z => ?_
  rw [attachmentWeight, ENNReal.toReal_div, ENNReal.toReal_ofReal (by
      exact mul_nonneg (mul_nonneg (Auxiliary214.flowG_nonneg' hb) ENNReal.toReal_nonneg) (Nat.cast_nonneg _)),
    Complex.real_smul, Complex.ofReal_div, div_eq_mul_inv]
  ring

private theorem fourier_abs_summable {ι : Type*} {h : ι → ℝ≥0∞}
    (hh : (∑' i, h i) ≠ ⊤) (z : ι → Site) (θ : UnitAddTorus (Fin 6)) :
    Summable fun i => ‖(h i).toReal • mFourier (z i) θ‖ := by
  refine (ENNReal.summable_toReal hh).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
  rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary23.norm_mFourier_apply_le θ _)

private theorem row_square_series {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b)
    (A : Finset Site) (θ : UnitAddTorus (Fin 6)) :
    ∑' p : Site × Site, ((attachmentWeight L b A p.1 * attachmentWeight L b A p.2).toReal) •
      mFourier (p.1 - p.2) θ = (‖contactOperator L b (fourierMark θ) A‖ ^ 2 : ℝ) := by
  let f (z : Site) : ℂ := (attachmentWeight L b A z).toReal • mFourier z θ
  have hf : Summable fun z => ‖f z‖ :=
    fourier_abs_summable (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (attachment_mass_le hL hb hG A)) id θ
  have hfc : Summable fun z => ‖conj (f z)‖ := by simpa using hf
  calc
    _ = ∑' p : Site × Site, f p.1 * conj (f p.2) := by
      refine tsum_congr fun p => ?_
      simp only [f, Complex.real_smul, map_mul, Complex.conj_ofReal,
        ENNReal.toReal_mul, Complex.ofReal_mul, sub_eq_add_neg, mFourier_add, mFourier_neg]
      ring
    _ = (∑' z, f z) * conj (∑' z, f z) := by
      rw [RCLike.conj_tsum, tsum_mul_tsum_of_summable_norm hf hfc]
    _ = _ := by
      dsimp only [f]
      rw [← contact_series hL hb θ A, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem square_mass (L : ℕ) (b : ℝ≥0) :
    (∑' p, squareWeight L b p) =
      ∑' A, rootWeight L b A * (∑' z, attachmentWeight L b A z)^2 := by
  rw [tsum_prod']
  refine tsum_congr fun A => ?_
  rw [pow_two, ← ENNReal.tsum_mul_left, tsum_prod']
  simp_rw [squareWeight, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private theorem square_mass_le {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) :
    (∑' p, squareWeight L b p) ≤ ENNReal.ofReal (flowG L b)⁻¹ := by
  let g := ENNReal.ofReal (flowG L b)⁻¹
  rw [square_mass L b]
  calc
    _ ≤ ∑' A, g * (rootWeight L b A * ∑' z, attachmentWeight L b A z) := by
      refine tsum_le_tsum fun A => ?_
      rw [pow_two, ← mul_assoc]
      exact (mul_le_mul_right (attachment_mass_le hL hb hG A)
        (rootWeight L b A * ∑' z, attachmentWeight L b A z)).trans_eq (mul_comm _ _)
    _ = _ := by rw [ENNReal.tsum_mul_left, attachment_mean hL hb hG hm, mul_one]

theorem square_series {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) (θ : UnitAddTorus (Fin 6)) :
    (volumeBiased L b fun K =>
      (‖contactOperator L b (fourierMark θ) K‖₊ : ℝ≥0∞) ^ 2).toReal =
      (∑' p, (squareWeight L b p).toReal • mFourier (p.2.1 - p.2.2) θ).re := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (square_mass_le hL hb hG hm)
  rw [volumeBiased_atoms hb, (fourier_abs_summable hfin (fun p => p.2.1-p.2.2) θ).of_norm.tsum_prod]
  have hc (A : Finset Site) : rootWeight L b A ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum (rootWeight L b) A).trans_eq (rootWeight_mass hb))
  rw [ENNReal.tsum_toReal_eq fun A => ENNReal.mul_ne_top (hc A) (by simp)]
  rw [Complex.re_tsum ((fourier_abs_summable hfin (fun p => p.2.1-p.2.2) θ).of_norm.prod)]
  refine tsum_congr fun A => ?_
  have he (p : Site × Site) : (squareWeight L b (A,p)).toReal • mFourier (p.1-p.2) θ =
      ((rootWeight L b A).toReal : ℂ) *
        ((attachmentWeight L b A p.1 * attachmentWeight L b A p.2).toReal •
          mFourier (p.1-p.2) θ) := by
    rw [squareWeight, ENNReal.toReal_mul, mul_smul, Complex.real_smul]
  simp_rw [he, tsum_mul_left, row_square_series hL hb hG A]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnNorm,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem sigma_nonneg {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) (z : Site) :
    0 ≤ sigmaLaw L b z := (sigma_eq_atoms hL hb hG hm z).1

theorem sigma_mass {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) :
    (∑' z, ENNReal.ofReal (sigmaLaw L b z)) = 1 := by
  simp_rw [(fun z => (sigma_eq_atoms hL hb hG hm z).2)]
  rw [tsum_comm]
  simpa only [ENNReal.tsum_mul_left] using attachment_mean hL hb hG hm

theorem flowG_le_one {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) :
    flowG L b ≤ 1 := by
  have h : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (flowG L b)⁻¹ := by
    rw [← attachment_mean hL hb hG hm]
    refine (tsum_le_tsum fun A => mul_le_mul_right (attachment_mass_le hL hb hG A) _).trans_eq ?_
    rw [ENNReal.tsum_mul_right, rootWeight_mass hb, one_mul]
  have h' : (1 : ℝ) ≤ (flowG L b)⁻¹ := by
    rw [← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr hG.le)).mp h
  have hd : (1 : ℝ) ≤ 1 / flowG L b := by simpa only [one_div] using h'
  simpa only [one_mul] using (le_div_iff₀ hG).mp hd

theorem attachment_square_caps {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1) (θ : UnitAddTorus (Fin 6)) :
    let D := volumeBiased L b (finLift fun A => ENNReal.ofReal (attachRate L b 1 A ^ 2))
    (volumeBiased L b fun C => (‖contactOperator L b (fourierMark θ) C‖₊ : ℝ≥0∞)^2).toReal ≤
      D.toReal ∧ D.toReal ≤ (flowG L b)⁻¹ := by
  have hmass := square_mass_le hL hb hG hm
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  dsimp only
  have hd : volumeBiased L b (finLift fun A => ENNReal.ofReal (attachRate L b 1 A ^ 2)) =
      ∑' p, squareWeight L b p := by
    rw [volumeBiased_atoms hb, square_mass L b]
    refine tsum_congr fun A => ?_
    rw [finLift_coe, attachment_mass hL hG hχ, ENNReal.ofReal_pow
      (by unfold attachRate; positivity)]
  rw [square_series hL hb hG hm θ, hd]
  · refine ⟨?_, ?_⟩
    · let f (p : Finset Site × (Site × Site)) :=
        (squareWeight L b p).toReal • mFourier (p.2.1-p.2.2) θ
      have hs : Summable fun p => ‖f p‖ := fourier_abs_summable hfin _ θ
      refine (Complex.re_le_norm _).trans ((norm_tsum_le_tsum_norm hs).trans ?_)
      rw [ENNReal.tsum_toReal_eq (fun p => ne_top_of_le_ne_top hfin (le_tsum _ p))]
      refine hs.tsum_le_tsum (fun p => ?_) (ENNReal.summable_toReal hfin)
      dsimp only [f]
      rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary23.norm_mFourier_apply_le θ _)
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq
        (ENNReal.toReal_ofReal (inv_nonneg.mpr hG.le))

end Auxiliary103
end Z6
