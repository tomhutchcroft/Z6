module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FutureDistinctSeedMeanMassAux
public import Z6.Evolution.AttachmentNormalizationAux
import Z6.Evolution.MarkedAttachmentMeansAux
/-! # Future distinct seed mean mass -/
public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary59
theorem contact_total_of_moment_marginal {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hfirst : ∀ f : Set Site → ℝ≥0∞, rootBracket L β (fun ω A => ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) * volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) : rootBracket L β (fun ω A => ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B) = ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
  have hG : 0 < flowG L β := Auxiliary49.flowG_pos_of_mean_one hβ hmean
  have hnonneg (K : Set Site) : 0 ≤ finLift (attachRate L β 1) K := by
    unfold finLift
    split_ifs with h
    · unfold attachRate
      positivity
    · exact le_rfl
  have hreal := Auxiliary49.volumeBiasedReal_eq_toReal hβ
    (finLift (attachRate L β 1)) hnonneg
  have hnorm : volumeBiased L β
      (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K)) = 1 := by
    let v := volumeBiased L β
      (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K))
    have hv : v.toReal = 1 := hreal.symm.trans hmean
    have hfin : v ≠ ⊤ := by
      intro htop
      simp [htop] at hv
    calc
      v = ENNReal.ofReal v.toReal := (ENNReal.ofReal_toReal hfin).symm
      _ = 1 := by rw [hv]; norm_num
  simpa only [mul_one, hnorm] using hfirst (fun _ => 1)
theorem lintegral_pair_mass_transport (L : ℕ) (β δ : ℝ≥0)
    (t : Sample → Site → Site → ℝ≥0∞)
    (htm : ∀ x y, Measurable fun q => t q x y)
    (hti : ∀ (q : Sample) (z x y : Site), t (shiftConfig z q.1, shiftConfig z q.2) (z + x) (z + y) = t q x y) : (∫⁻ q, ∑' y : Site, t q 0 y ∂
      (percolationMeasure L β).prod (percolationMeasure L δ)) = ∫⁻ q, ∑' x : Site, t q x 0 ∂
        (percolationMeasure L β).prod (percolationMeasure L δ) := by
  let μ := (percolationMeasure L β).prod (percolationMeasure L δ)
  have hpres (z : Site) : MeasurePreserving
      (fun q : Sample => (shiftConfig z q.1, shiftConfig z q.2)) μ μ := (measurePreserving_shiftConfig L β z).prod
      (measurePreserving_shiftConfig L δ z)
  rw [lintegral_tsum fun y => (htm 0 y).aemeasurable, lintegral_tsum fun x => (htm x 0).aemeasurable, ← (Equiv.neg Site).tsum_eq]
  refine tsum_congr fun x => ?_
  change (∫⁻ q, t q 0 (-x) ∂μ) = ∫⁻ q, t q x 0 ∂μ
  rw [← (hpres (-x)).lintegral_comp (htm 0 (-x))]
  refine lintegral_congr fun q => ?_
  simpa only [neg_add_cancel, add_zero] using hti q (-x) x 0
def fullConfig (q : Sample) : Bond → Bool := fun e => q.1 e || q.2 e
theorem measurable_fullConfig : Measurable fullConfig := by
  refine measurable_pi_iff.mpr fun e => ?_
  unfold fullConfig
  fun_prop
theorem shift_fullConfig (q : Sample) (z : Site) : fullConfig (shiftConfig z q.1, shiftConfig z q.2) = shiftConfig z (fullConfig q) := by
  funext e
  obtain ⟨e', rfl⟩ := (bondTranslate z).surjective e
  simp only [fullConfig, shiftConfig_apply_bondTranslate]
theorem old_cluster_subset_full (q : Sample) (x : Site) : cluster q.1 x ⊆ cluster (fullConfig q) x := by
  apply cluster_mono
  intro e
  cases he : q.1 e <;> simp [fullConfig, he]
theorem pair_cluster_shift (q : Sample) (z x : Site) : cluster (fullConfig (shiftConfig z q.1, shiftConfig z q.2)) (x + z) = (· + z) '' cluster (fullConfig q) x := by
  rw [shift_fullConfig, cluster_shiftConfig]
open Classical in
theorem reroot_cluster_product (L : ℕ) (β δ : ℝ≥0)
    (cfg : Sample → Bond → Bool) (hmCfg : Measurable cfg)
    (hshiftCfg : ∀ (q : Sample) (z : Site), cfg (shiftConfig z q.1, shiftConfig z q.2) = shiftConfig z (cfg q))
    (H : Sample → Site → ℝ≥0∞)
    (hmH : ∀ a, Measurable fun q => H q a)
    (hshiftH : ∀ (q : Sample) (z a : Site), H (shiftConfig z q.1, shiftConfig z q.2) (a + z) = H q a) : (∫⁻ q, ∑' a : Site, if a ∈ cluster (cfg q) 0 then H q a else 0 ∂
      (percolationMeasure L β).prod (percolationMeasure L δ)) = ∫⁻ q, ((cluster (cfg q) 0).encard : ℝ≥0∞) * H q 0 ∂
        (percolationMeasure L β).prod (percolationMeasure L δ) := by
  classical
  let t (q : Sample) (x a : Site) := if a ∈ cluster (cfg q) x then H q a else 0
  have htm (x a : Site) : Measurable fun q => t q x a := by
    dsimp [t]
    have hm : MeasurableSet {q : Sample | a ∈ cluster (cfg q) x} := Measurable.setOf ((measurable_set_mem a).comp
        ((Bridge.measurable_cluster x).comp hmCfg))
    exact (hmH a).ite hm measurable_const
  have hti (q : Sample) (z x a : Site) : t (shiftConfig z q.1, shiftConfig z q.2) (z + x) (z + a) = t q x a := by
    dsimp only [t]
    rw [hshiftCfg q z, add_comm z x, cluster_shiftConfig, add_comm z a]
    have heq : a + z ∈ (· + z) '' cluster (cfg q) x ↔ a ∈ cluster (cfg q) x := by
      simp
    simp only [heq, hshiftH q z a]
  have ht := lintegral_pair_mass_transport L β δ t htm hti
  change (∫⁻ q, ∑' a : Site, if a ∈ cluster (cfg q) 0 then H q a else 0 ∂(percolationMeasure L β).prod (percolationMeasure L δ)) = _ at ht
  rw [ht]
  apply lintegral_congr
  intro q
  simp only [t, mem_cluster_comm (cfg q) _ (0 : Site)]
  rw [← ENNReal.tsum_set_const, tsum_subtype (cluster (cfg q) 0) (fun _ => H q 0)]
  rfl
open Classical in
theorem coarsening_mass_transport (L : ℕ) (β δ : ℝ≥0)
    (H : Sample → Site → ℝ≥0∞)
    (hmH : ∀ a, Measurable fun q => H q a)
    (hshiftH : ∀ (q : Sample) (z a : Site), H (shiftConfig z q.1, shiftConfig z q.2) (a + z) = H q a)
    (hfin : ∀ᵐ q ∂(percolationMeasure L β).prod (percolationMeasure L δ), ((cluster q.1 0).encard : ℝ≥0∞) ≠ ⊤) : (∫⁻ q, ((cluster (fullConfig q) 0).encard : ℝ≥0∞) / ((cluster q.1 0).encard : ℝ≥0∞) *
        (∑' a : Site, if a ∈ cluster q.1 0 then H q a else 0) ∂
      (percolationMeasure L β).prod (percolationMeasure L δ)) = ∫⁻ q, ∑' a : Site, if a ∈ cluster (fullConfig q) 0 then H q a else 0 ∂
          (percolationMeasure L β).prod (percolationMeasure L δ) := by
  classical
  let T : Sample → Site → ℝ≥0∞ := fun q a => ((cluster (fullConfig q) a).encard : ℝ≥0∞) / ((cluster q.1 a).encard : ℝ≥0∞) * H q a
  have hmT (a : Site) : Measurable fun q => T q a := by
    unfold T
    exact ((Bridge.measurable_coe_encard.comp
      ((Bridge.measurable_cluster a).comp measurable_fullConfig)).div
      (Bridge.measurable_coe_encard.comp
        ((Bridge.measurable_cluster a).comp measurable_fst))).mul (hmH a)
  have hshiftT (q : Sample) (z a : Site) : T (shiftConfig z q.1, shiftConfig z q.2) (a + z) = T q a := by
    unfold T
    rw [shift_fullConfig, cluster_shiftConfig, cluster_shiftConfig, (add_left_injective z).encard_image, (add_left_injective z).encard_image, hshiftH q z a]
  have hOld := reroot_cluster_product L β δ (fun q => q.1) measurable_fst
    (fun _ _ => rfl) T hmT hshiftT
  have hFull := reroot_cluster_product L β δ fullConfig measurable_fullConfig
    shift_fullConfig H hmH hshiftH
  have hsum (q : Sample) : (∑' a : Site, if a ∈ cluster q.1 0 then T q a else 0) = ((cluster (fullConfig q) 0).encard : ℝ≥0∞) / ((cluster q.1 0).encard : ℝ≥0∞) * ∑' a : Site, if a ∈ cluster q.1 0 then H q a else 0 := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro a
    by_cases ha : a ∈ cluster q.1 0
    · have ha' : a ∈ cluster (fullConfig q) 0 := old_cluster_subset_full q 0 ha
      simp only [ha, ite_true, T, cluster_eq_of_mem ha, cluster_eq_of_mem ha']
    · simp [ha]
  have hcancel : (∫⁻ q, ((cluster q.1 0).encard : ℝ≥0∞) * T q 0 ∂
        (percolationMeasure L β).prod (percolationMeasure L δ)) = ∫⁻ q, ((cluster (fullConfig q) 0).encard : ℝ≥0∞) * H q 0 ∂
        (percolationMeasure L β).prod (percolationMeasure L δ) := by
    apply lintegral_congr_ae
    filter_upwards [hfin] with q hq
    have hzero : ((cluster q.1 0).encard : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le (one_le_encard_cluster q.1)).ne'
    simp only [T, div_eq_mul_inv]
    calc
      _ = (((cluster q.1 0).encard : ℝ≥0∞) * ((cluster q.1 0).encard : ℝ≥0∞)⁻¹) * (((cluster (fullConfig q) 0).encard : ℝ≥0∞) * H q 0) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hzero hq, one_mul]
  calc
    _ = ∫⁻ q, ∑' a : Site, if a ∈ cluster q.1 0 then T q a else 0 ∂
      (percolationMeasure L β).prod (percolationMeasure L δ) := by
        apply lintegral_congr
        intro q
        exact (hsum q).symm
    _ = ∫⁻ q, ((cluster q.1 0).encard : ℝ≥0∞) * T q 0 ∂
      (percolationMeasure L β).prod (percolationMeasure L δ) := hOld
    _ = ∫⁻ q, ((cluster (fullConfig q) 0).encard : ℝ≥0∞) * H q 0 ∂
      (percolationMeasure L β).prod (percolationMeasure L δ) := hcancel
    _ = _ := hFull.symm
open Classical in
noncomputable def contactH (L : ℕ) (q : Sample) (a : Site) : ℝ≥0∞ := ∑' b : Site, if b ∈ cluster (fullConfig q) a then 0 else
    Auxiliary2965.rate L a b * ((cluster (fullConfig q) b).encard : ℝ≥0∞)
theorem measurable_contactH (L : ℕ) (a : Site) : Measurable fun q : Sample => contactH L q a := by
  classical
  unfold contactH
  apply Measurable.tsum
  intro b
  have hmem : MeasurableSet {q : Sample | b ∈ cluster (fullConfig q) a} := Measurable.setOf ((measurable_set_mem b).comp
      ((Bridge.measurable_cluster a).comp measurable_fullConfig))
  exact measurable_const.ite hmem
    (measurable_const.mul
      (Bridge.measurable_coe_encard.comp
        ((Bridge.measurable_cluster b).comp measurable_fullConfig)))
theorem contactH_shift (L : ℕ) (q : Sample) (z a : Site) : contactH L (shiftConfig z q.1, shiftConfig z q.2) (a + z) = contactH L q a := by
  classical
  unfold contactH
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun b => ?_
  change (if b + z ∈ cluster (fullConfig (shiftConfig z q.1, shiftConfig z q.2)) (a + z)
      then 0 else Auxiliary2965.rate L (a + z) (b + z) * ((cluster (fullConfig (shiftConfig z q.1, shiftConfig z q.2)) (b + z)).encard : ℝ≥0∞)) = _
  rw [pair_cluster_shift q z a, pair_cluster_shift q z b]
  have hmem : b + z ∈ (· + z) '' cluster (fullConfig q) a ↔
      b ∈ cluster (fullConfig q) a := by simp
  simp only [hmem, (add_left_injective z).encard_image, Auxiliary2965.rate, add_sub_add_right_eq_sub]
open Classical in
theorem contact_coarsening {L : ℕ} {βs βt : ℝ≥0}
    (hst : βs ≤ βt) (hβt : (βt : ℝ≥0∞) < criticalIntensity L) : (∫⁻ q, ((cluster (fullConfig q) 0).encard : ℝ≥0∞) / ((cluster q.1 0).encard : ℝ≥0∞) * (∑' a : Site, if a ∈ cluster q.1 0 then contactH L q a else 0) ∂
      (percolationMeasure L βs).prod (percolationMeasure L (βt - βs))) = ∫⁻ q, ∑' a : Site, if a ∈ cluster (fullConfig q) 0 then contactH L q a else 0 ∂
          (percolationMeasure L βs).prod (percolationMeasure L (βt - βs)) := by
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst).trans_lt hβt
  have hfin : ∀ᵐ q ∂(percolationMeasure L βs).prod
      (percolationMeasure L (βt - βs)), ((cluster q.1 0).encard : ℝ≥0∞) ≠ ⊤ := by
    have hf := ae_encard_cluster_ne_top hβs
    have hpres : MeasurePreserving Prod.fst
        ((percolationMeasure L βs).prod (percolationMeasure L (βt - βs)))
        (percolationMeasure L βs) := measurePreserving_fst
    exact ae_of_ae_map measurable_fst.aemeasurable (hpres.map_eq ▸ hf)
  exact coarsening_mass_transport L βs (βt - βs) (contactH L)
    (measurable_contactH L) (contactH_shift L) hfin
open Classical in
theorem contactH_sum_eq_rows (L : ℕ) (q : Sample) : (∑' a : Site, if a ∈ cluster (fullConfig q) 0 then contactH L q a else 0) = ∑' a : Site, ∑' b : Site, Auxiliary2965.pairRow L (fun _ _ => 1) (fullConfig q) 0 a b := by
  classical
  apply tsum_congr
  intro a
  by_cases ha : a ∈ cluster (fullConfig q) 0
  · simp only [ha, ite_true]
    unfold contactH
    rw [cluster_eq_of_mem ha]
    apply tsum_congr
    intro b
    by_cases hb : b ∈ cluster (fullConfig q) 0
    · simp [Auxiliary2965.pairRow, ha, hb]
    · simp [Auxiliary2965.pairRow, ha, hb]
  · simp [ha, Auxiliary2965.pairRow]
open Classical in
theorem contact_coarsening_eq_mergerRows {L : ℕ} {βs βt : ℝ≥0}
    (hst : βs ≤ βt) (hβt : (βt : ℝ≥0∞) < criticalIntensity L) : (∫⁻ q, ((cluster (fullConfig q) 0).encard : ℝ≥0∞) / ((cluster q.1 0).encard : ℝ≥0∞) * (∑' a : Site, if a ∈ cluster q.1 0 then contactH L q a else 0) ∂
      (percolationMeasure L βs).prod (percolationMeasure L (βt - βs))) = Auxiliary2965.mergerRows L βt := by
  classical
  rw [contact_coarsening hst hβt]
  simp_rw [contactH_sum_eq_rows]
  unfold Auxiliary2965.mergerRows
  have hmrow (a b : Site) : Measurable (fun ω : Bond → Bool => Auxiliary2965.pairRow L (fun _ _ => 1) ω 0 a b) := by
    classical
    unfold Auxiliary2965.pairRow
    have ha : MeasurableSet {ω : Bond → Bool | a ∈ cluster ω 0} := Measurable.setOf ((measurable_set_mem a).comp (Bridge.measurable_cluster 0))
    have hb : MeasurableSet {ω : Bond → Bool | b ∈ cluster ω 0} := Measurable.setOf ((measurable_set_mem b).comp (Bridge.measurable_cluster 0))
    exact (measurable_const.mul (Auxiliary2965.measurable_size b) |>.mul measurable_const).ite
      (ha.inter hb.compl) measurable_const
  rw [← superposition_law L βs βt hst]
  change (∫⁻ q, ∑' a : Site, ∑' b : Site, Auxiliary2965.pairRow L (fun _ _ => 1) (fullConfig q) 0 a b ∂
        (percolationMeasure L βs).prod (percolationMeasure L (βt - βs))) = ∫⁻ ω, ∑' a : Site, ∑' b : Site, Auxiliary2965.pairRow L (fun _ _ => 1) ω 0 a b ∂
          ((percolationMeasure L βs).prod (percolationMeasure L (βt - βs))).map fullConfig
  rw [lintegral_map (Measurable.tsum fun a => Measurable.tsum fun b => hmrow a b)
    measurable_fullConfig]
theorem pair_contact_total_eq_rows {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : rootBracket L β (fun ω A => ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B) = Auxiliary2965.mergerRows L β := by
  classical
  unfold rootBracket Auxiliary2965.mergerRows
  apply lintegral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  let c : ℝ≥0∞ := ((cluster ω 0).encard : ℝ≥0∞)
  have hc : c ≠ 0 := (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  have hsum : (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, c * ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1)) = c * ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
          ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) := ENNReal.tsum_mul_left
  calc
    (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, c * ((B.1.encard : ℝ≥0∞)) * mergeRate L (cluster ω 0) B.1) / c = (c * ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) / c := by
          congr 1
          calc
            _ = ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, c * ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) := by
                apply tsum_congr
                intro B
                ac_rfl
            _ = _ := hsum
    _ = ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, (B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1 := by
          calc
            _ = (c * c⁻¹) * (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, (B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) := by
                    rw [div_eq_mul_inv]
                    ac_rfl
            _ = _ := by rw [ENNReal.mul_inv_cancel hc hω, one_mul]
    _ = _ := pair_contact_as_rows L ω
theorem mergerRows_eq_flow {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (hfirst : ∀ f : Set Site → ℝ≥0∞, rootBracket L β (fun ω A => ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) * volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) : Auxiliary2965.mergerRows L β = ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
  rw [← pair_contact_total_eq_rows hβ]
  exact contact_total_of_moment_marginal hβ hmean hfirst
noncomputable def seedScore (L : ℕ) (βs βt : ℝ≥0)
    (A B : Finset Site) : ℝ≥0∞ := ∫⁻ q, pairScore
    (⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a)
    (⋃ b ∈ B, cluster (seedConfig B (seedConfig A q.1 q.2) q.2) b) ∂
      (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
theorem seedScore_eq_restricted (L : ℕ) (βs βt : ℝ≥0)
    (A B : Finset Site) : seedScore L βs βt A B = ∫⁻ q in {q : Sample |
          (⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a) ≠
            (⋃ b ∈ B, cluster (seedConfig B (seedConfig A q.1 q.2) q.2) b)}, ((⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a).encard : ℝ≥0∞) *
          ((⋃ b ∈ B, cluster (seedConfig B (seedConfig A q.1 q.2) q.2) b).encard : ℝ≥0∞) ∂
            (percolationMeasure L βt).prod (percolationMeasure L (βt - βs)) := by
  classical
  rw [← lintegral_indicator (measurable_distinct A B)]
  unfold seedScore
  apply lintegral_congr
  intro q
  simp only [pairScore]
  by_cases h : (⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a) = (⋃ b ∈ B, cluster (seedConfig B (seedConfig A q.1 q.2) q.2) b)
  · simp [h]
  · simp [h]
open Classical in
theorem pair_weighted_as_sites (L : ℕ) (ω : Bond → Bool)
    (F : Set Site → ℝ≥0∞) : (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, mergeRate L (cluster ω 0) B.1 * F B.1) = ∑' a : cluster ω 0, ∑' b : Site,
        if b ∈ cluster ω 0 then 0 else Auxiliary2965.rate L a b * F (cluster ω b) := by
  classical
  let A := cluster ω 0
  let G : Site → Set Site → ℝ≥0∞ := fun b B => (∑' a : A, Auxiliary2965.rate L a b) * F B
  have hB (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}) : mergeRate L A B.1 * F B.1 = ∑' b : B.1, G b B.1 := by
    unfold G mergeRate
    calc
      _ = ∑' a : A, ∑' b : B.1, ENNReal.ofReal (interaction L (b.1 - a.1)) * F B.1 := by
            rw [← ENNReal.tsum_mul_right]
            congr 1
            funext a
            rw [← ENNReal.tsum_mul_right]
      _ = ∑' b : B.1, ∑' a : A, Auxiliary2965.rate L a b * F B.1 := by
            rw [tsum_comm]
      _ = _ := by
        apply tsum_congr
        intro b
        rw [ENNReal.tsum_mul_right]
  calc
    _ = ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, ∑' b : B.1, G b B.1 := by
          apply tsum_congr
          exact hB
    _ = ∑' b : Site, if cluster ω b = A then 0 else G b (cluster ω b) := weighted_cluster_partition ω A G
    _ = ∑' a : A, ∑' b : Site, if b ∈ A then 0 else Auxiliary2965.rate L a b * F (cluster ω b) := by
      rw [tsum_comm]
      apply tsum_congr
      intro b
      have heq : cluster ω b = A ↔ b ∈ A := by
        constructor
        · intro h
          rw [← h]
          exact mem_cluster_self ω b
        · exact cluster_eq_of_mem
      by_cases hb : b ∈ A
      · simp [G, heq.mpr hb, hb]
      · simp only [G, hb, heq.not.mpr hb, ite_false, ENNReal.tsum_mul_right]
theorem measurable_finLift_ennreal (f : Finset Site → ℝ≥0∞) : Measurable (finLift f) := by
  classical
  have hrep (K : Set Site) : finLift f K = ∑' B : Finset Site, if K = (B : Set Site) then f B else 0 := by
    by_cases h : K.Finite
    · let B := h.toFinset
      have hB : K = (B : Set Site) := (h.coe_toFinset).symm
      have hlift : finLift f K = f B := by simp [finLift, h, B]
      rw [hlift]
      have hcoe (C : Finset Site) : (K = (C : Set Site)) ↔ B = C := by
        rw [hB]
        exact Finset.coe_inj
      simp_rw [hcoe]
      simp
    · have hne (B : Finset Site) : K ≠ (B : Set Site) := by
        intro he
        exact h (he ▸ Set.toFinite _)
      have hlift : finLift f K = 0 := by simp [finLift, h]
      rw [hlift]
      simp only [hne, ite_false, tsum_zero]
  have heq : finLift f = fun K => ∑' B : Finset Site, if K = (B : Set Site) then f B else 0 := funext hrep
  rw [heq]
  apply Measurable.tsum
  intro B
  exact measurable_const.ite (measurableSet_singleton (B : Set Site)) measurable_const
theorem pair_finLift_eq_atoms (F : Finset Site → Finset Site → Sample → ℝ≥0∞)
    (x y : Site) (q : Sample) : finLift (fun A => finLift (fun B => F A B q) (cluster q.1 y))
      (cluster q.1 x) = ∑' A : Finset Site, ∑' B : Finset Site, if cluster q.1 x = (A : Set Site) ∧ cluster q.1 y = (B : Set Site)
          then F A B q else 0 := by
  classical
  by_cases hx : (cluster q.1 x).Finite
  · let A := hx.toFinset
    have hA : cluster q.1 x = (A : Set Site) := hx.coe_toFinset.symm
    rw [hA, finLift_coe]
    rw [tsum_eq_single A]
    · simp
      by_cases hy : (cluster q.1 y).Finite
      · let B := hy.toFinset
        have hB : cluster q.1 y = (B : Set Site) := hy.coe_toFinset.symm
        rw [hB, finLift_coe, tsum_eq_single B]
        · simp
        · intro C hC
          have h : B ≠ C := Ne.symm hC
          simp [h]
      · have hne (B : Finset Site) : cluster q.1 y ≠ (B : Set Site) := by
          intro he
          exact hy (he ▸ Set.toFinite _)
        simp [finLift, hy, hne]
    · intro C hC
      have h : A ≠ C := Ne.symm hC
      simp [h]
  · have hne (A : Finset Site) : cluster q.1 x ≠ (A : Set Site) := by
      intro he
      exact hx (he ▸ Set.toFinite _)
    simp [finLift, hx, hne]
theorem measurable_pair_finLift (F : Finset Site → Finset Site → Sample → ℝ≥0∞)
    (hmF : ∀ A B, Measurable (F A B)) (x y : Site) : Measurable (fun q : Sample => finLift (fun A => finLift (fun B => F A B q) (cluster q.1 y))
        (cluster q.1 x)) := by
  classical
  simp_rw [pair_finLift_eq_atoms F x y]
  apply Measurable.tsum
  intro A
  apply Measurable.tsum
  intro B
  have hmA : MeasurableSet {q : Sample | cluster q.1 x = (A : Set Site)} := (measurableSet_cluster_eq x (A : Set Site)).preimage measurable_fst
  have hmB : MeasurableSet {q : Sample | cluster q.1 y = (B : Set Site)} := (measurableSet_cluster_eq y (B : Set Site)).preimage measurable_fst
  exact (hmF A B).ite (hmA.inter hmB) measurable_const
theorem pair_cluster_atom_lintegral {L : ℕ} {β δ : ℝ≥0}
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (x y : Site)
    (F : Finset Site → Finset Site → Sample → ℝ≥0∞)
    (hmF : ∀ A B, Measurable (F A B)) : (∫⁻ q, finLift (fun A => finLift (fun B => F A B q) (cluster q.1 y))
      (cluster q.1 x) ∂(percolationMeasure L β).prod (percolationMeasure L δ)) = ∑' A : Finset Site, ∑' B : Finset Site, ∫⁻ q in ({ω | cluster ω x = (A : Set Site) ∧ cluster ω y = (B : Set Site)} ×ˢ Set.univ),
          F A B q ∂(percolationMeasure L β).prod (percolationMeasure L δ) := by
  classical
  let μ := (percolationMeasure L β).prod (percolationMeasure L δ)
  have hmset (A B : Finset Site) : MeasurableSet
      ({ω | cluster ω x = (A : Set Site) ∧ cluster ω y = (B : Set Site)} ×ˢ
        (Set.univ : Set (Bond → Bool))) := ((measurableSet_cluster_eq x (A : Set Site)).inter
      (measurableSet_cluster_eq y (B : Set Site))).prod MeasurableSet.univ
  have hmAB (A B : Finset Site) : Measurable (fun q : Sample => if cluster q.1 x = (A : Set Site) ∧ cluster q.1 y = (B : Set Site)
        then F A B q else 0) := by
    exact (hmF A B).ite
      (((measurableSet_cluster_eq x (A : Set Site)).preimage measurable_fst).inter
        ((measurableSet_cluster_eq y (B : Set Site)).preimage measurable_fst))
      measurable_const
  simp_rw [pair_finLift_eq_atoms F x y]
  rw [lintegral_tsum (fun A => (Measurable.tsum fun B => hmAB A B).aemeasurable)]
  apply tsum_congr
  intro A
  rw [lintegral_tsum (fun B => (hmAB A B).aemeasurable)]
  apply tsum_congr
  intro B
  have heq : (fun q : Sample => if cluster q.1 x = (A : Set Site) ∧ cluster q.1 y = (B : Set Site)
        then F A B q else 0) = Set.indicator
        ({ω | cluster ω x = (A : Set Site) ∧ cluster ω y = (B : Set Site)} ×ˢ Set.univ)
        (F A B) := by
    funext q
    simp [Set.indicator, Set.mem_prod]
  rw [heq, lintegral_indicator (hmset A B)]
theorem atom_score_transfer (L : ℕ) (βs βt : ℝ≥0) (hst : βs ≤ βt)
    (A B : Finset Site) (b : Site) (hbA : b ∉ A) (c : ℝ≥0∞) (hc : c ≠ ⊤) : let P : Set (Bond → Bool) := {ω | cluster ω 0 = (A : Set Site) ∧ cluster ω b = (B : Set Site)}
    let μ := (percolationMeasure L βs).prod (percolationMeasure L (βt - βs))
    (∫⁻ q in P ×ˢ Set.univ, c * pairScore (cluster (fullConfig q) 0) (cluster (fullConfig q) b) ∂μ) = ∫⁻ _q in P ×ˢ Set.univ, c * seedScore L βs βt A B ∂μ := by
  classical
  intro P μ
  by_cases hP : P.Nonempty
  · obtain ⟨ω, hω⟩ := hP
    have h0A : 0 ∈ A := by
      rw [← Finset.mem_coe, ← hω.1]
      exact mem_cluster_self ω 0
    have hbB : b ∈ B := by
      rw [← Finset.mem_coe, ← hω.2]
      exact mem_cluster_self ω b
    have hAB : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro z hzA hzB
      have hz0 : z ∈ cluster ω 0 := hω.1.symm ▸ (Finset.mem_coe.mpr hzA)
      have hzb : z ∈ cluster ω b := hω.2.symm ▸ (Finset.mem_coe.mpr hzB)
      have heq : cluster ω 0 = cluster ω b := (cluster_eq_of_mem hz0).symm.trans (cluster_eq_of_mem hzb)
      exact hbA (Finset.mem_coe.mp (hω.1 ▸ (heq ▸ mem_cluster_self ω b)))
    have hscore := conditioned_pair_score L βs βt hst A B hAB 0 b h0A hbB
    change (∫⁻ q in P ×ˢ Set.univ, pairScore (cluster (fullConfig q) 0) (cluster (fullConfig q) b) ∂μ) = percolationMeasure L βs P * seedScore L βs βt A B at hscore
    rw [lintegral_const_mul' c _ hc]
    rw [lintegral_const_mul' c _ hc]
    rw [hscore]
    have hmP : MeasurableSet P := (measurableSet_cluster_eq 0 (A : Set Site)).inter
        (measurableSet_cluster_eq b (B : Set Site))
    rw [lintegral_const (μ := μ.restrict (P ×ˢ Set.univ))]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.prod_prod, measure_univ, mul_one]
    ac_rfl
  · have he : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hP
    simp [he]
noncomputable def atomWeight (L : ℕ) (a b : Site) (A : Finset Site) : ℝ≥0∞ := if a ∈ A ∧ b ∉ A then Auxiliary2965.rate L a b / (A.card : ℝ≥0∞) else 0
theorem atomWeight_ne_top (L : ℕ) (a b : Site) (A : Finset Site) : atomWeight L a b A ≠ ⊤ := by
  classical
  unfold atomWeight
  by_cases h : a ∈ A ∧ b ∉ A
  · simp only [h]
    apply ENNReal.div_ne_top ENNReal.ofReal_ne_top
    exact_mod_cast (Finset.card_pos.mpr ⟨a, h.1⟩).ne'
  · simp [h]
theorem pair_kernel_transfer {L : ℕ} {βs βt : ℝ≥0}
    (hst : βs ≤ βt) (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    (a b : Site) : let δ := βt - βs
    let μ := (percolationMeasure L βs).prod (percolationMeasure L δ)
    (∫⁻ q, finLift (fun A => finLift (fun _B => atomWeight L a b A * pairScore
          (cluster (fullConfig q) 0) (cluster (fullConfig q) b)) (cluster q.1 b))
        (cluster q.1 0) ∂μ) = ∫⁻ q, finLift (fun A => finLift (fun B => atomWeight L a b A * seedScore L βs βt A B) (cluster q.1 b))
        (cluster q.1 0) ∂μ := by
  intro δ μ
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst).trans_lt hβt
  have hmScore : Measurable fun q : Sample => pairScore (cluster (fullConfig q) 0) (cluster (fullConfig q) b) := measurable_pairScore.comp
      (((Bridge.measurable_cluster 0).comp measurable_fullConfig).prodMk
        ((Bridge.measurable_cluster b).comp measurable_fullConfig))
  have hleft := pair_cluster_atom_lintegral (δ := δ) hβs 0 b
    (fun A _ q => atomWeight L a b A * pairScore (cluster (fullConfig q) 0) (cluster (fullConfig q) b))
    (fun A _ => measurable_const.mul hmScore)
  have hright := pair_cluster_atom_lintegral (δ := δ) hβs 0 b
    (fun A B _ => atomWeight L a b A * seedScore L βs βt A B)
    (fun _ _ => measurable_const)
  rw [hleft, hright]
  apply tsum_congr
  intro A
  apply tsum_congr
  intro B
  by_cases h : a ∈ A ∧ b ∉ A
  · exact atom_score_transfer L βs βt hst A B b h.2
      (atomWeight L a b A) (atomWeight_ne_top L a b A)
  · simp [atomWeight, h]
theorem pair_kernel_transfer_sum {L : ℕ} {βs βt : ℝ≥0}
    (hst : βs ≤ βt) (hβt : (βt : ℝ≥0∞) < criticalIntensity L) : let μ := (percolationMeasure L βs).prod (percolationMeasure L (βt - βs))
    (∫⁻ q, ∑' a : Site, ∑' b : Site, finLift (fun A => finLift (fun _B => atomWeight L a b A * pairScore (cluster (fullConfig q) 0) (cluster (fullConfig q) b))
        (cluster q.1 b)) (cluster q.1 0) ∂μ) = ∫⁻ q, ∑' a : Site, ∑' b : Site, finLift (fun A => finLift (fun B => atomWeight L a b A * seedScore L βs βt A B) (cluster q.1 b)) (cluster q.1 0) ∂μ := by
  intro μ
  have hmScore (b : Site) : Measurable fun q : Sample => pairScore (cluster (fullConfig q) 0) (cluster (fullConfig q) b) := measurable_pairScore.comp
      (((Bridge.measurable_cluster 0).comp measurable_fullConfig).prodMk
        ((Bridge.measurable_cluster b).comp measurable_fullConfig))
  have hmLeft (a b : Site) : Measurable fun q : Sample => finLift (fun A => finLift (fun _B => atomWeight L a b A * pairScore (cluster (fullConfig q) 0) (cluster (fullConfig q) b))
        (cluster q.1 b)) (cluster q.1 0) := measurable_pair_finLift _ (fun A _ => measurable_const.mul (hmScore b)) 0 b
  have hmRight (a b : Site) : Measurable fun q : Sample => finLift (fun A => finLift (fun B => atomWeight L a b A * seedScore L βs βt A B) (cluster q.1 b)) (cluster q.1 0) :=
    measurable_pair_finLift _ (fun _ _ => measurable_const) 0 b
  rw [lintegral_tsum (fun a => (Measurable.tsum fun b => hmLeft a b).aemeasurable), lintegral_tsum (fun a => (Measurable.tsum fun b => hmRight a b).aemeasurable)]
  apply tsum_congr
  intro a
  rw [lintegral_tsum (fun b => (hmLeft a b).aemeasurable), lintegral_tsum (fun b => (hmRight a b).aemeasurable)]
  exact tsum_congr fun b => pair_kernel_transfer hst hβt a b
theorem sum_atomWeight (L : ℕ) (A : Finset Site) (F : Site → ℝ≥0∞) : (∑' a : Site, ∑' b : Site, atomWeight L a b A * F b) = (∑' a : (A : Set Site), ∑' b : Site, if b ∈ A then 0 else Auxiliary2965.rate L a b * F b) /
        (A.card : ℝ≥0∞) := by
  classical
  calc
    _ = ∑' a : (A : Set Site), ∑' b : Site, if b ∈ A then 0 else (Auxiliary2965.rate L a b / (A.card : ℝ≥0∞)) * F b := by
      rw [tsum_subtype (A : Set Site) (fun a => ∑' b : Site, if b ∈ A then 0 else (Auxiliary2965.rate L a b / (A.card : ℝ≥0∞)) * F b)]
      apply tsum_congr
      intro a
      by_cases ha : a ∈ A
      · rw [Set.indicator_of_mem ha]
        apply tsum_congr
        intro b
        by_cases hb : b ∈ A <;> simp [atomWeight, ha, hb]
      · simp [ha, atomWeight]
    _ = (∑' a : (A : Set Site), ∑' b : Site, if b ∈ A then 0 else Auxiliary2965.rate L a b * F b) / (A.card : ℝ≥0∞) := by
      simp only [div_eq_mul_inv]
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro a
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro b
      by_cases hb : b ∈ A
      · simp [hb]
      · simp only [hb, ite_false]
        ac_rfl
open Classical in
theorem pairScore_full (q : Sample) (b : Site) : pairScore (cluster (fullConfig q) 0) (cluster (fullConfig q) b) = if b ∈ cluster (fullConfig q) 0 then 0 else
        ((cluster (fullConfig q) 0).encard : ℝ≥0∞) * ((cluster (fullConfig q) b).encard : ℝ≥0∞) := by
  classical
  by_cases hb : b ∈ cluster (fullConfig q) 0
  · have heq := cluster_eq_of_mem hb
    simp [pairScore, hb, heq]
  · have hne : cluster (fullConfig q) 0 ≠ cluster (fullConfig q) b := by
      intro heq
      exact hb (heq ▸ mem_cluster_self (fullConfig q) b)
    simp [pairScore, hb, hne]
open Classical in
theorem sum_seed_score_eq_contact (L : ℕ) (q : Sample) (A : Finset Site)
    (hA : cluster q.1 0 = (A : Set Site)) : (∑' a : (A : Set Site), ∑' b : Site, if b ∈ A then 0 else Auxiliary2965.rate L a b * pairScore (cluster (fullConfig q) 0) (cluster (fullConfig q) b)) =
      ((cluster (fullConfig q) 0).encard : ℝ≥0∞) * ∑' a : Site, if a ∈ cluster q.1 0 then contactH L q a else 0 := by
  classical
  rw [hA]
  change (∑' a : (A : Set Site), ∑' b : Site, if b ∈ A then 0 else Auxiliary2965.rate L a b * pairScore (cluster (fullConfig q) 0) (cluster (fullConfig q) b)) = ((cluster (fullConfig q) 0).encard : ℝ≥0∞) *
        ∑' a : Site, Set.indicator (A : Set Site) (contactH L q) a
  rw [← tsum_subtype (A : Set Site) (contactH L q)]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  have ha : (a : Site) ∈ A := a.2
  have ha' : (a : Site) ∈ cluster (fullConfig q) 0 := old_cluster_subset_full q 0 (hA.symm ▸ (Finset.mem_coe.mpr ha))
  unfold contactH
  rw [cluster_eq_of_mem ha']
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  rw [pairScore_full]
  by_cases hb : b ∈ cluster (fullConfig q) 0
  · simp [hb]
  · have hbA : b ∉ A := by
      intro hbA
      exact hb (old_cluster_subset_full q 0
        (hA.symm ▸ (Finset.mem_coe.mpr hbA)))
    simp only [hbA, hb, ite_false]
    ac_rfl
theorem sum_seedScore_shape (L : ℕ) (βs βt : ℝ≥0) (ω : Bond → Bool)
    (A : Finset Site) (hA : cluster ω 0 = (A : Set Site))
    (hfinite : ∀ b : Site, (cluster ω b).Finite) : (∑' a : Site, ∑' b : Site, finLift (fun A' => finLift (fun B => atomWeight L a b A' * seedScore L βs βt A' B) (cluster ω b)) (cluster ω 0)) =
      (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, mergeRate L (cluster ω 0) B.1 * finLift (seedScore L βs βt A) B.1) / (A.card : ℝ≥0∞) := by
  classical
  have hpoint (a b : Site) : finLift (fun A' => finLift (fun B => atomWeight L a b A' * seedScore L βs βt A' B) (cluster ω b)) (cluster ω 0) = atomWeight L a b A * finLift (seedScore L βs βt A) (cluster ω b) := by
    rw [hA, finLift_coe]
    let B := (hfinite b).toFinset
    have hB : cluster ω b = (B : Set Site) := (hfinite b).coe_toFinset.symm
    rw [hB, finLift_coe, finLift_coe]
  simp_rw [hpoint]
  rw [sum_atomWeight]
  congr 1
  have hh := (pair_weighted_as_sites L ω (finLift (seedScore L βs βt A))).symm
  rw [hA] at hh
  rw [hA]
  simpa only [Finset.mem_coe] using hh
open Classical in
theorem sum_fullScore_shape (L : ℕ) (q : Sample) (A : Finset Site)
    (hA : cluster q.1 0 = (A : Set Site))
    (hfinite : ∀ b : Site, (cluster q.1 b).Finite) : (∑' a : Site, ∑' b : Site, finLift (fun A' => finLift (fun _B => atomWeight L a b A' * pairScore (cluster (fullConfig q) 0) (cluster (fullConfig q) b))
        (cluster q.1 b)) (cluster q.1 0)) = ((cluster (fullConfig q) 0).encard : ℝ≥0∞) / (A.card : ℝ≥0∞) * ∑' a : Site, if a ∈ cluster q.1 0 then contactH L q a else 0 := by
  classical
  have hpoint (a b : Site) : finLift (fun A' => finLift (fun _B => atomWeight L a b A' * pairScore (cluster (fullConfig q) 0) (cluster (fullConfig q) b))
        (cluster q.1 b)) (cluster q.1 0) = atomWeight L a b A * pairScore
          (cluster (fullConfig q) 0) (cluster (fullConfig q) b) := by
    rw [hA, finLift_coe]
    let B := (hfinite b).toFinset
    have hB : cluster q.1 b = (B : Set Site) := (hfinite b).coe_toFinset.symm
    rw [hB, finLift_coe]
  simp_rw [hpoint]
  rw [sum_atomWeight, sum_seed_score_eq_contact L q A hA]
  simp only [div_eq_mul_inv]
  ac_rfl
open Classical in
theorem pair_seed_contact_transport {L : ℕ} {βs βt : ℝ≥0}
    (hst : βs ≤ βt) (hβt : (βt : ℝ≥0∞) < criticalIntensity L) : rootBracket L βs (fun ω A => ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B.1 *
          finLift (fun A' => finLift (seedScore L βs βt A')) A B.1) = Auxiliary2965.mergerRows L βt := by
  classical
  let μs := percolationMeasure L βs
  let μ := μs.prod (percolationMeasure L (βt - βs))
  let QR : Sample → ℝ≥0∞ := fun q => ∑' a : Site, ∑' b : Site, finLift (fun A => finLift (fun B => atomWeight L a b A * seedScore L βs βt A B) (cluster q.1 b)) (cluster q.1 0)
  let QL : Sample → ℝ≥0∞ := fun q => ∑' a : Site, ∑' b : Site, finLift (fun A => finLift (fun _B => atomWeight L a b A * pairScore (cluster (fullConfig q) 0) (cluster (fullConfig q) b))
      (cluster q.1 b)) (cluster q.1 0)
  let K : (Bond → Bool) → ℝ≥0∞ := fun ω => (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, mergeRate L (cluster ω 0) B.1 * finLift (fun A' => finLift (seedScore L βs βt A')) (cluster ω 0) B.1) /
      ((cluster ω 0).encard : ℝ≥0∞)
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst).trans_lt hβt
  have hfin := Auxiliary2965.ae_finite_clusters hβs
  have hpres : MeasurePreserving Prod.fst μ μs := measurePreserving_fst
  have hfin' : ∀ᵐ ω ∂μ.map Prod.fst, ∀ b : Site, (cluster ω b).Finite := by
    rw [hpres.map_eq]
    exact hfin
  have hfinprod : ∀ᵐ q ∂μ, ∀ b : Site, (cluster q.1 b).Finite := ae_of_ae_map measurable_fst.aemeasurable hfin'
  have hQRm : Measurable QR := by
    apply Measurable.tsum
    intro a
    apply Measurable.tsum
    intro b
    exact measurable_pair_finLift _ (fun _ _ => measurable_const) 0 b
  have hKae : K =ᵐ[μs] fun ω => QR (ω, fun _ => false) := by
    filter_upwards [hfin] with ω hω
    let A := (hω 0).toFinset
    have hA : cluster ω 0 = (A : Set Site) := (hω 0).coe_toFinset.symm
    have hshape := sum_seedScore_shape L βs βt ω A hA hω
    change QR (ω, fun _ => false) = _ at hshape
    rw [hA] at hshape
    dsimp only [K]
    rw [hA, finLift_coe]
    simpa only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      using hshape.symm
  have hKm : AEMeasurable K μs := (hQRm.comp (measurable_id.prodMk measurable_const)).aemeasurable.congr hKae.symm
  have hright : (∫⁻ q, QR q ∂μ) = ∫⁻ ω, K ω ∂μs := by
    rw [← hpres.lintegral_comp' hKm]
    have hKmap : ∀ᵐ ω ∂μ.map Prod.fst, K ω = QR (ω, fun _ => false) := by
      rw [hpres.map_eq]
      exact hKae
    have hKprod := ae_of_ae_map measurable_fst.aemeasurable hKmap
    exact lintegral_congr_ae (hKprod.mono fun q h => by simpa [QR] using h.symm)
  have hleft : (∫⁻ q, QL q ∂μ) = Auxiliary2965.mergerRows L βt := by
    have hshape : QL =ᵐ[μ] fun q => ((cluster (fullConfig q) 0).encard : ℝ≥0∞) / ((cluster q.1 0).encard : ℝ≥0∞) * ∑' a : Site, if a ∈ cluster q.1 0 then contactH L q a else 0 := by
      filter_upwards [hfinprod] with q hq
      let A := (hq 0).toFinset
      have hA : cluster q.1 0 = (A : Set Site) := (hq 0).coe_toFinset.symm
      have hs := sum_fullScore_shape L q A hA hq
      change QL q = _ at hs
      simpa only [hA, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
        using hs
    rw [lintegral_congr_ae hshape]
    exact contact_coarsening_eq_mergerRows hst hβt
  have hkernel := pair_kernel_transfer_sum hst hβt
  change (∫⁻ q, QL q ∂μ) = ∫⁻ q, QR q ∂μ at hkernel
  calc
    _ = ∫⁻ ω, K ω ∂μs := rfl
    _ = ∫⁻ q, QR q ∂μ := hright.symm
    _ = ∫⁻ q, QL q ∂μ := hkernel.symm
    _ = _ := hleft
private theorem cancel_seed_cards (a b x y w f : ℝ≥0∞)
    (ha0 : a ≠ 0) (hat : a ≠ ⊤) (hb0 : b ≠ 0) (hbt : b ≠ ⊤) : a * b * w * (x / (y * a * b) * f) = (x / y) * (w * f) := by
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have habt : a * b ≠ ⊤ := ENNReal.mul_ne_top hat hbt
  calc
    _ = (x * (a * b)) / (y * (a * b)) * (w * f) := by
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = _ := by rw [ENNReal.mul_div_mul_right x y hab0 habt]
open Classical in
theorem normalized_seed_bracket {L : ℕ} {βs βt : ℝ≥0}
    (hβs : (βs : ℝ≥0∞) < criticalIntensity L) : let c := susceptibility L βs ^ 2 / susceptibility L βt ^ 2
    rootBracket L βs (fun ω A => ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 * finLift (fun A' => finLift (fun B' => susceptibility L βs ^ 2 /
              (susceptibility L βt ^ 2 * (A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞)) * seedScore L βs βt A' B') B.1) A) = c * rootBracket L βs (fun ω A => ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B.1 *
            finLift (fun A' => finLift (seedScore L βs βt A')) A B.1) := by
  classical
  intro c
  have hχt0 : susceptibility L βt ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L βt)).ne'
  have hc : c ≠ ⊤ := ENNReal.div_lt_top
    (ENNReal.pow_ne_top (susceptibility_lt_top hβs).ne)
    (pow_ne_zero _ hχt0) |>.ne
  have hfin := Auxiliary2965.ae_finite_clusters hβs
  have hpoint (ω : Bond → Bool) (hω : ∀ b : Site, (cluster ω b).Finite) : (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, ((cluster ω 0).encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1 *
          finLift (fun A' => finLift (fun B' => susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞)) * seedScore L βs βt A' B') B.1) (cluster ω 0)) =
      c * (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, mergeRate L (cluster ω 0) B.1 * finLift (fun A' => finLift (seedScore L βs βt A')) (cluster ω 0) B.1) := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro B
    obtain ⟨b, hb⟩ := B.2.1
    let A' := (hω 0).toFinset
    let B' := (hω b).toFinset
    have hA : cluster ω 0 = (A' : Set Site) := (hω 0).coe_toFinset.symm
    have hB : B.1 = (B' : Set Site) := hb.symm.trans (hω b).coe_toFinset.symm
    have ha0 : (A'.card : ℝ≥0∞) ≠ 0 := by
      have : (0 : Site) ∈ A' := by
        simpa only [hA, Finset.mem_coe] using mem_cluster_self ω 0
      simp [Finset.card_ne_zero.mpr ⟨0, this⟩]
    have hb0 : (B'.card : ℝ≥0∞) ≠ 0 := by
      have : b ∈ B' := by
        simpa only [hb, hB, Finset.mem_coe] using mem_cluster_self ω b
      simp [Finset.card_ne_zero.mpr ⟨b, this⟩]
    simp only [hA, hB, finLift_coe]
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    exact cancel_seed_cards _ _ _ _ _ _ ha0 (by simp) hb0 (by simp)
  unfold rootBracket
  calc
    _ = ∫⁻ ω, c * ((∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, mergeRate L (cluster ω 0) B.1 * finLift (fun A' => finLift (seedScore L βs βt A'))
            (cluster ω 0) B.1) / ((cluster ω 0).encard : ℝ≥0∞)) ∂
          percolationMeasure L βs := by
            apply lintegral_congr_ae
            filter_upwards [hfin] with ω hω
            rw [hpoint ω hω, mul_div_assoc]
    _ = _ := lintegral_const_mul' c _ hc
end Auxiliary59
open Auxiliary59
/-- The conditional law wires both seeds, puts later percolation off their union, and uses common
residual clocks on every exterior bond incident to either seed. -/
theorem future_distinct_seed_mean_mass_of_inputs
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L), (∀ k : ℕ, 1 ≤ k → rootBracket L β (fun ω A => ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
                  (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                    ((A.encard : ℝ≥0∞) ^ (k + 1) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧ HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
            ((rootBracket L β (fun ω A => ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B * (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                    ((A.encard : ℝ≥0∞) ^ (k + 1) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
            (Set.Ici 0) β) ∧ volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧ (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, rootBracket L β (fun ω A => ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B * f A) = ENNReal.ofReal (flowG L β * chiReal L β ^ 2) * volumeBiased L β (fun K =>
                ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧ (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞, (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) → rootBracket L β (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B * f B) = ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
              volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧ vRate L β = 3 * vbCov L β (attachRate L β 1)
          (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    {L : ℕ} (hL : 1 ≤ L) {βs βt : ℝ≥0} (hst : βs ≤ βt)
    (hβt : (βt : ℝ≥0∞) < criticalIntensity L) : let Site := Fin 6 → ℤ
  let seedLaw := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
  let merged := fun (A B : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) => ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
  let scale := fun (A B : Finset Site) => susceptibility L βs ^ 2 / (susceptibility L βt ^ 2 * (A.card : ℝ≥0∞) * (B.card : ℝ≥0∞))
  let E := fun (f : Set Site → Set Site → ℝ≥0∞) => rootBracket L βs (fun ω A => ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
      ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)
  let pairFin := fun (f : Finset Site → Finset Site → ℝ≥0∞) => E (fun A B => finLift (fun A' => finLift (f A') B) A)
  let lower := fun A B => scale A B * ∫⁻ q in {q | merged A B q ≠ merged B A q}, ((merged A B q).encard : ℝ≥0∞) * ((merged B A q).encard : ℝ≥0∞) ∂seedLaw
  pairFin lower = ENNReal.ofReal (flowG L βt / flowG L βs) := by
  classical
  have hβs : (βs : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst).trans_lt hβt
  have hmt := h_moment_generator L hL βt hβt
  have hms := h_moment_generator L hL βs hβs
  have hGs : 0 < flowG L βs := Auxiliary49.flowG_pos_of_mean_one hβs hms.2.1
  have hGt : 0 < flowG L βt := Auxiliary49.flowG_pos_of_mean_one hβt hmt.2.1
  have hχs : 0 < chiReal L βs := chiReal_pos (by simpa using hβs)
  have hχt : 0 < chiReal L βt := chiReal_pos (by simpa using hβt)
  have hχsE : ENNReal.ofReal (chiReal L βs) = susceptibility L βs := by rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβs).ne]
  have hχtE : ENNReal.ofReal (chiReal L βt) = susceptibility L βt := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβt).ne]
  have hflow (β : ℝ≥0) (hG : 0 ≤ flowG L β) (hχ : 0 ≤ chiReal L β) : ENNReal.ofReal (flowG L β * chiReal L β ^ 2) = ENNReal.ofReal (flowG L β) * ENNReal.ofReal (chiReal L β) ^ 2 := by
    rw [ENNReal.ofReal_mul hG, ENNReal.ofReal_pow hχ]
  have hnorm := Auxiliary59.normalized_seed_bracket (L := L) (βs := βs) (βt := βt) hβs
  have htransport := Auxiliary59.pair_seed_contact_transport hst hβt
  have hmerger := Auxiliary59.mergerRows_eq_flow hβt hmt.2.1 hmt.2.2.1
  dsimp only
  simp_rw [← Auxiliary59.seedScore_eq_restricted]
  rw [hnorm, htransport, hmerger, hflow βt hGt.le hχt.le, hflow βs hGs.le hχs.le, hχsE, hχtE]
  rw [ENNReal.ofReal_div_of_pos hGs]
  have hχs0 : susceptibility L βs ^ 2 ≠ 0 := by
    rw [← hχsE]
    exact pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hχs)
  have hχsT : susceptibility L βs ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (susceptibility_lt_top hβs).ne
  have hχt0 : susceptibility L βt ^ 2 ≠ 0 := by
    rw [← hχtE]
    exact pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hχt)
  have hχtT : susceptibility L βt ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (susceptibility_lt_top hβt).ne
  -- Cancel the susceptibility factors in the two clocks.
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hGs))
    (Or.inl ENNReal.ofReal_ne_top)]
  have hcancels : susceptibility L βs ^ 2 * (susceptibility L βs ^ 2)⁻¹ = 1 := ENNReal.mul_inv_cancel hχs0 hχsT
  have hcancelt : susceptibility L βt ^ 2 * (susceptibility L βt ^ 2)⁻¹ = 1 := ENNReal.mul_inv_cancel hχt0 hχtT
  calc
    _ = (susceptibility L βs ^ 2 * (susceptibility L βs ^ 2)⁻¹) * (susceptibility L βt ^ 2 * (susceptibility L βt ^ 2)⁻¹) * (ENNReal.ofReal (flowG L βt) * (ENNReal.ofReal (flowG L βs))⁻¹) := by ac_rfl
    _ = _ := by rw [hcancels, hcancelt]; simp
end Z6
end
