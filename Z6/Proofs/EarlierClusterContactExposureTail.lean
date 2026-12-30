module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Proofs.EarlierClusterContactExposureTailAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.Generator
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.FlowVariables

/-!
# Earlier cluster contact exposure tail

The retained endpoint is rerooted under the two-layer law. The exposure estimate is then converted
to the normalized tail through the stopped intensity window.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary244

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool
private abbrev Sample := Config × Config
private abbrev late (q : Sample) : Config := fun e => q.1 e || q.2 e
private noncomputable abbrev mass (A : Set Site) : ℝ≥0∞ := A.encard
private noncomputable abbrev μ := percolationMeasure
private noncomputable abbrev rate := Auxiliary2965.rate

private noncomputable def retain (L : ℕ) (F : Set Site → ℝ≥0∞) (R : ℝ)
    (q : Sample) (u v : Site) : ℝ≥0∞ :=
  if v ∉ cluster (late q) u ∧ ENNReal.ofReal R < mergeRate L (cluster q.1 u) (cluster (late q) v)
    then rate L u v * mass (cluster (late q) v) * F (cluster q.1 u) else 0

private noncomputable def transport (L : ℕ) (F : Set Site → ℝ≥0∞) (R : ℝ)
    (q : Sample) (x u : Site) : ℝ≥0∞ :=
  if u ∈ cluster (late q) x then ∑' v, retain L F R q u v else 0

private theorem selected_rows (L : ℕ) (F : Set Site → ℝ≥0∞) (R : ℝ) (q : Sample) :
    (∑' B : {B : Set Site // B ∈ clusters (late q) ∧ B ≠ cluster (late q) 0},
      mass B.val * ∑' u : cluster (late q) 0, ∑' v : B.val,
        rate L u v * (if ENNReal.ofReal R < mergeRate L (cluster q.1 u) B.val
          then F (cluster q.1 u) else 0)) =
      ∑' u, transport L F R q 0 u := by
  let A := cluster (late q) 0
  let atom (u v : Site) (B : Set Site) := rate L u v *
    (if ENNReal.ofReal R < mergeRate L (cluster q.1 u) B then F (cluster q.1 u) else 0)
  let g (v : Site) (B : Set Site) := ∑' u : A, mass B * atom u v B
  calc
    _ = ∑' B : {B : Set Site // B ∈ clusters (late q) ∧ B ≠ A}, ∑' v : B.val, g v B.val := by
      apply tsum_congr
      intro B
      simp only [g, atom, ← ENNReal.tsum_mul_left]
      exact tsum_comm
    _ = ∑' v : Site, if cluster (late q) v = A then 0 else g v (cluster (late q) v) :=
      Auxiliary59.weighted_cluster_partition (late q) A g
    _ = ∑' u : A, ∑' v, retain L F R q u v := by
      rw [tsum_comm]
      apply tsum_congr
      intro v
      have he : cluster (late q) v = A ↔ v ∈ A :=
        ⟨fun h => h ▸ mem_cluster_self _ _, cluster_eq_of_mem⟩
      by_cases hv : v ∈ A
      · rw [ite_eq_left (he.mpr hv)]
        symm
        refine tsum_eq_zero_iff.mpr fun u => ?_
        have hmem : v ∈ cluster (late q) u := (cluster_eq_of_mem u.property).symm ▸ hv
        simp only [retain, hmem, not_true_eq_false, false_and, ite_false]
      · rw [ite_eq_right (he.not.mpr hv)]
        apply tsum_congr
        intro u
        have huu : cluster (late q) u = A := cluster_eq_of_mem u.property
        simp only [atom, retain, huu, hv, not_false_eq_true, true_and]
        split_ifs
        · ac_rfl
        · simp only [mul_zero]
    _ = _ := by
      rw [tsum_subtype A (fun u => ∑' v, retain L F R q u v)]
      rfl

private theorem measurable_late : Measurable (late : Sample → Config) := by
  apply measurable_pi_iff.mpr
  intro e
  change Measurable (fun q : Sample => q.1 e || q.2 e)
  fun_prop

private theorem retain_measurable {L : ℕ} {b₀ s : ℝ≥0}
    (hb₀ : (b₀ : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℝ≥0∞)
    (R : ℝ) (u v : Site) :
    AEMeasurable (fun q : Sample => retain L F R q u v) ((μ L b₀).prod (μ L s)) := by
  let Q := (μ L b₀).prod (μ L s)
  let φ (C : Option (Finset Site)) := C.elim 0 (fun A => F (A : Set Site))
  let f (q : Sample) := φ (Auxiliary45.finiteCluster u q.1)
  have hf : Measurable f :=
    (measurable_of_countable φ).comp ((Auxiliary45.measurable_finiteCluster u).comp measurable_fst)
  have hfin : ∀ᵐ q : Sample ∂Q, (cluster q.1 u).Finite :=
    (measurePreserving_fst (μ := μ L b₀) (ν := μ L s)).quasiMeasurePreserving.ae
      ((Auxiliary2965.ae_finite_clusters hb₀).mono fun _ h => h u)
  let g (q : Sample) :=
    if v ∉ cluster (late q) u ∧ ENNReal.ofReal R < mergeRate L (cluster q.1 u) (cluster (late q) v)
      then rate L u v * mass (cluster (late q) v) * f q else 0
  have hg : Measurable g := by
    apply ((measurable_const.mul ((Auxiliary2965.measurable_size v).comp measurable_late)).mul hf).ite
      _ measurable_const
    have hj : Measurable fun q : Sample => mergeRate L (cluster q.1 u) (cluster (late q) v) :=
      (Auxiliary282.measurable_mergeRate L).comp
        (((Bridge.measurable_cluster u).comp measurable_fst).prodMk
          ((Bridge.measurable_cluster v).comp measurable_late))
    exact ((Auxiliary2965.measurable_mem u v).preimage measurable_late).compl.inter
      (measurableSet_lt measurable_const hj)
  refine hg.aemeasurable.congr ?_
  filter_upwards [hfin] with q hq
  have hF : f q = F (cluster q.1 u) := by simp [f, φ, Auxiliary45.finiteCluster, hq]
  simp only [retain, g, hF]

private theorem transport_measurable {L : ℕ} {b₀ s : ℝ≥0}
    (hb₀ : (b₀ : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℝ≥0∞)
    (R : ℝ) (x u : Site) :
    AEMeasurable (fun q : Sample => transport L F R q x u) ((μ L b₀).prod (μ L s)) :=
  (AEMeasurable.tsum fun v => retain_measurable (s := s) hb₀ F R u v).indicator
    ((Auxiliary2965.measurable_mem x u).preimage measurable_late)

private theorem shift_late (z : Site) (q : Sample) :
    late (Prod.map (shiftConfig z) (shiftConfig z) q) = shiftConfig z (late q) := by
  funext e
  obtain ⟨b, rfl⟩ := (bondTranslate z).surjective e
  simp only [late, Prod.map_fst, Prod.map_snd, shiftConfig_apply_bondTranslate]

private theorem transport_shift (L : ℕ) (F : Set Site → ℝ≥0∞)
    (hF : ∀ z A, F ((· + z) '' A) = F A) (R : ℝ) (q : Sample) (z x u : Site) :
    transport L F R (Prod.map (shiftConfig z) (shiftConfig z) q) (x + z) (u + z) =
      transport L F R q x u := by
  unfold transport
  rw [shift_late, add_mem_cluster_shiftConfig_iff]
  split_ifs
  · rw [← (Equiv.addRight z).tsum_eq]
    apply tsum_congr
    intro v
    change retain L F R _ (u + z) (v + z) = _
    simp only [retain, shift_late, Prod.map_fst, add_mem_cluster_shiftConfig_iff]
    rw [cluster_shiftConfig, cluster_shiftConfig, Auxiliary45.mergeRate_shift, hF]
    simp only [rate, Auxiliary2965.rate, add_sub_add_right_eq_sub, mass,
      (add_left_injective z).encard_image]
  · rfl

private theorem reroot (L : ℕ) {b₀ s : ℝ≥0} (hb₀ : (b₀ : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℝ≥0∞) (hF : ∀ z A, F ((· + z) '' A) = F A) (R : ℝ) :
    (∫⁻ q, ∑' u, transport L F R q 0 u ∂(μ L b₀).prod (μ L s)) =
      ∫⁻ q, ∑' v, mass (cluster (late q) 0) * retain L F R q 0 v ∂(μ L b₀).prod (μ L s) := by
  let Q := (μ L b₀).prod (μ L s)
  calc
    _ = ∫⁻ q, ∑' x, transport L F R q x 0 ∂Q := by
      rw [lintegral_tsum fun u => transport_measurable hb₀ F R 0 u,
        lintegral_tsum fun x => transport_measurable hb₀ F R x 0, ← (Equiv.neg Site).tsum_eq]
      refine tsum_congr fun x => ?_
      change (∫⁻ q, transport L F R q 0 (-x) ∂Q) = ∫⁻ q, transport L F R q x 0 ∂Q
      have hs := (measurePreserving_shiftConfig L b₀ (-x)).prod
        (measurePreserving_shiftConfig L s (-x))
      rw [← hs.lintegral_comp' (transport_measurable hb₀ F R 0 (-x))]
      refine lintegral_congr fun q => ?_
      simpa only [add_neg_cancel, zero_add] using transport_shift L F hF R q (-x) x 0
    _ = _ := by
      apply lintegral_congr
      intro q
      rw [ENNReal.tsum_mul_left]
      change (∑' x, transport L F R q x 0) =
        (cluster (late q) 0).encard.toENNReal * ∑' v, retain L F R q 0 v
      rw [← ENNReal.tsum_set_const,
        tsum_subtype (cluster (late q) 0) (fun _ => ∑' v, retain L F R q 0 v)]
      exact tsum_congr fun x => by
        simp only [transport, Set.indicator_apply, mem_cluster_comm (late q) x 0]

private theorem exposure_tail {L : ℕ} (hL : 1 ≤ L) {b₀ b : ℝ≥0} (hb₀b : b₀ ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℝ≥0∞)
    (hF : ∀ z A, F ((· + z) '' A) = F A) (R : ℝ) (hR : 0 < R) :
    (∫⁻ q, let A := cluster (late q) 0
      ∑' B : {B : Set Site // B ∈ clusters (late q) ∧ B ≠ A},
        mass B.val * ∑' u : A, ∑' v : B.val,
          rate L u v * (if ENNReal.ofReal R < mergeRate L (cluster q.1 u) B.val
            then F (cluster q.1 u) else 0)
      ∂(μ L b₀).prod (μ L (b - b₀))) /
      ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤
      ENNReal.ofReal ((1 + ((b : ℝ) - b₀) * chiReal L b) / (flowG L b * chiReal L b) *
        Real.exp (-((b : ℝ) - b₀) * R)) *
        ∫⁻ ω, mass (cluster ω 0) * F (cluster ω 0) ∂μ L b₀ := by
  dsimp only
  let s := b - b₀
  let Q := (μ L b₀).prod (μ L s)
  let χ := susceptibility L b
  let C := ENNReal.ofReal (Real.exp (-((s : ℝ) * R))) * (1 + (s : ℝ≥0∞) * χ) * χ *
    (∫⁻ ω, mass (cluster ω 0) * F (cluster ω 0) ∂μ L b₀)
  have hb₀ : (b₀ : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hb₀b).trans_lt hb
  have hbound : (∫⁻ q, ∑' v, mass (cluster (late q) 0) * retain L F R q 0 v ∂Q) ≤ C := by
    have hm (v : Site) : AEMeasurable (fun q : Sample =>
        mass (cluster (late q) 0) * retain L F R q 0 v) Q :=
      ((Auxiliary2965.measurable_size 0).comp measurable_late).aemeasurable.mul
        (retain_measurable (s := s) hb₀ F R 0 v)
    rw [lintegral_tsum hm]
    calc
      _ ≤ ∑' v : Site, rate L 0 v * C := by
        apply tsum_le_tsum
        intro v
        let g (q : Sample) := if v ∉ cluster (late q) 0 ∧
          ENNReal.ofReal R < mergeRate L (cluster q.1 0) (cluster (late q) v) then
            mass (cluster (late q) 0) * mass (cluster (late q) v) * F (cluster q.1 0) else 0
        have heq (q : Sample) :
            mass (cluster (late q) 0) * retain L F R q 0 v = rate L 0 v * g q := by
          simp only [retain, g]
          split_ifs <;> simp [mul_assoc, mul_left_comm, mul_comm]
        simp_rw [heq]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (rooted_contact_bound hL hb₀b hb R hR F v) _
      _ = C := by rw [ENNReal.tsum_mul_right, Auxiliary2965.rate_row L 0 hL, one_mul]
  simp_rw [selected_rows L F R]
  rw [reroot L hb₀ F hF R]
  refine (ENNReal.div_le_div_right hbound _).trans ?_
  have hG := Auxiliary243.flowG_pos hL hb
  have hz := chiReal_pos (by simpa using hb : ENNReal.ofReal (b : ℝ) < criticalIntensity L)
  have hχ : χ = ENNReal.ofReal (chiReal L b) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hs : (s : ℝ) = (b : ℝ) - b₀ := NNReal.coe_sub hb₀b
  have hK : ENNReal.ofReal (Real.exp (-((s : ℝ) * R))) * (1 + (s : ℝ≥0∞) * χ) * χ =
      ENNReal.ofReal (Real.exp (-((s : ℝ) * R)) * (1 + (s : ℝ) * chiReal L b) * chiReal L b) := by
    rw [hχ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_add zero_le_one (mul_nonneg s.coe_nonneg hz.le),
      ENNReal.ofReal_mul s.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  dsimp only [C]
  rw [hK]
  rw [show ∀ a x b : ℝ≥0∞, a * x / b = (a / b) * x from
    fun a x b => by simp only [div_eq_mul_inv]; ac_rfl,
    ← ENNReal.ofReal_div_of_pos (mul_pos hG (sq_pos_of_pos hz)), hs]
  field_simp
  exact le_rfl

private noncomputable abbrev lookbackExponent : ℝ := 2 * (11 / 5000)

private theorem flowG_upper {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : flowG L b ≤ 1 := by
  have h := attachment_normalization_of_inputs.{0}
    (fun _ _ _ J hJ f _ ht => merger_generator_deriv J hJ f ht)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL hb
  exact (Auxiliary2967.flow_bounds hL hb h.2.2.2.1).2.1

private theorem chi_derivative {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 < x)
    (hsub : ENNReal.ofReal x < criticalIntensity L) :
    HasDerivAt (chiReal L) (flowG L x * chiReal L x ^ 2) x ∧
      0 < flowG L x * chiReal L x ^ 2 := by
  have hG := Auxiliary243.flowG_pos hL hsub
  rw [Real.coe_toNNReal x hx.le] at hG
  have hp := mul_pos hG (sq_pos_of_pos (chiReal_pos hsub))
  have he : deriv (chiReal L) x = flowG L x * chiReal L x ^ 2 := by
    rw [flowG, derivWithin_of_mem_nhds (Ici_mem_nhds hx),
      div_mul_cancel₀ _ (pow_ne_zero _ (chiReal_pos hsub).ne')]
  exact ⟨he ▸ (differentiableAt_of_deriv_ne_zero (he.trans_ne hp.ne')).hasDerivAt, hp⟩

private theorem reciprocal_step {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T : ℝ}
    {K K' : ℕ → ℝ} (H : EntryHistory L δ M c₀ K K' T)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : ENNReal.ofReal b < criticalIntensity L)
    (hs : entryS0 L / 2 ≤ flowTime L a) (ht : flowTime L b ≤ T) :
    (flowLambda L b)⁻¹ ≤ (flowLambda L a)⁻¹ + 11 * (flowTime L b - flowTime L a) := by
  let f (x : ℝ) := (flowLambda L x)⁻¹ - 11 * flowTime L x
  have hδ := H.1.2.1
  have hder (x : ℝ) (hx : x ∈ Icc a b) : ∃ d ≤ 0, HasDerivAt f d x := by
    have hx0 := ha.trans_le hx.1
    have hxc := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
    have hsx := hs.trans (Auxiliary269.flowTime_mono_real ha.le hx.1 hxc)
    have hxt := (Auxiliary269.flowTime_mono_real hx0.le hx.2 hb).trans ht
    have hrate := abs_le.mp ((H.1.2.2.2 x hx0.le hxc hsx hxt).2.2.1)
    let lam := flowLambda L x
    let c := flowG L x * chiReal L x
    let m := deriv (flowLambda L) x
    have hlam : 0 < lam := flowLambda_pos hL hx0 hxc
    have hG := Auxiliary243.flowG_pos hL hxc
    rw [Real.coe_toNNReal x hx0.le] at hG
    have hc : 0 < c := mul_pos hG (chiReal_pos hxc)
    rw [timeDeriv_eq _ hx0.le hxc, derivWithin_of_mem_nhds (Ici_mem_nhds hx0)] at hrate
    change -(δ) ≤ m / c / lam ^ 2 + 21 / 2 ∧ m / c / lam ^ 2 + 21 / 2 ≤ δ at hrate
    have hm : m ≠ 0 := by
      intro hm
      rw [hm, zero_div, zero_div] at hrate
      linarith only [hrate.2, hδ]
    have hm' : HasDerivAt (flowLambda L) m x := (differentiableAt_of_deriv_ne_zero hm).hasDerivAt
    have hc' : HasDerivAt (flowTime L) c x := by
      have he := derivWithin_flowTime hx0.le hxc
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx0)] at he
      change deriv (flowTime L) x = c at he
      exact he ▸ (differentiableAt_of_deriv_ne_zero (he.trans_ne hc.ne')).hasDerivAt
    refine ⟨-m / lam ^ 2 - 11 * c, ?_, (hm'.fun_inv hlam.ne').sub (hc'.const_mul 11)⟩
    have hr : -m / lam ^ 2 / c ≤ 11 := by
      have he : -m / lam ^ 2 / c = -(m / c / lam ^ 2) := by ring
      rw [he]
      linarith only [hrate.1, hδ]
    linarith only [(div_le_iff₀ hc).mp hr]
  have hmon : AntitoneOn f (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => let ⟨_, _, h⟩ := hder x hx; h.continuousAt.continuousWithinAt)
      (fun x hx => let ⟨_, _, h⟩ := hder x (interior_subset hx); h.differentiableAt.differentiableWithinAt)
      (fun x hx => by obtain ⟨_, hn, h⟩ := hder x (interior_subset hx); rwa [h.deriv])
  have hm := hmon ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [f] at hm
  linarith

private theorem entry_threshold {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ N : ℕ, ∀ L ≥ N, 1 ≤ L →
      let B := (rangeCount L : ℝ) / c₀
      4 ≤ B ∧ lookbackExponent * Real.log B ≤ entryS0 L / 2 ∧
        2 < entryS0 L ∧ c₀⁻¹ * entryJ L ≤ 1 / 4 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (max (4 / c₀) (-Real.log c₀)))
  refine ⟨N, fun L hL hL₁ => ?_⟩
  dsimp only
  let m := Real.log (rangeCount L)
  have hm₄' : 4 / c₀ ≤ m := (le_max_left _ _).trans (hN L hL)
  have hm₄ : 4 ≤ m := ((le_div_iff₀ hc₀).mpr (by linarith only [hc₀₁])).trans hm₄'
  have hmc : -Real.log c₀ ≤ m := (le_max_right _ _).trans (hN L hL)
  have hr : 0 < (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL₁
  have hB : (rangeCount L : ℝ) ≤ rangeCount L / c₀ :=
    (le_div_iff₀ hc₀).mpr (mul_le_of_le_one_right hr.le hc₀₁)
  have hmB : 4 ≤ (rangeCount L : ℝ) := by
    have h := Real.add_one_le_exp m
    rw [Real.exp_log hr] at h
    linarith only [h, hm₄]
  refine ⟨hmB.trans hB, ?_, ?_, ?_⟩
  · rw [Real.log_div hr.ne' hc₀.ne', entryS0_eq]
    change lookbackExponent * (m - Real.log c₀) ≤ (1 + m) ^ 2 / 2
    have hm : lookbackExponent * (m - Real.log c₀) ≤ m := by
      change (2 * (11 / 5000 : ℝ)) * (m - Real.log c₀) ≤ m
      linarith only [hmc, hm₄]
    exact hm.trans (by nlinarith only [sq_nonneg m])
  · rw [entryS0_eq]
    change 2 < (1 + m) ^ 2
    nlinarith only [hm₄, sq_nonneg m]
  · have h := Real.add_one_le_exp m
    rw [Real.exp_log hr] at h
    have hD : 4 / c₀ ≤ (rangeCount L : ℝ) := by linarith only [h, hm₄']
    have hCD : 4 ≤ c₀ * (rangeCount L : ℝ) := by
      simpa only [mul_comm] using (div_le_iff₀ hc₀).mp hD
    rw [entryJ, ← mul_inv, one_div]
    exact (inv_le_inv₀ (mul_pos hc₀ hr) (by norm_num : (0 : ℝ) < 4)).mpr hCD

private theorem lookback_window {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T : ℝ}
    {K K' : ℕ → ℝ} (hc₀ : 0 < c₀) (H : EntryHistory L δ M c₀ K K' T)
    (hB : 4 ≤ (rangeCount L : ℝ) / c₀)
    (hlog : lookbackExponent * Real.log ((rangeCount L : ℝ) / c₀) ≤ entryS0 L / 2)
    (hentry : 2 < entryS0 L) (hJ : c₀⁻¹ * entryJ L ≤ 1 / 4) {β βy : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ht : entryS0 L ≤ flowTime L β)
    (hT : flowTime L β ≤ T)
    (hy : chiReal L βy = chiReal L β * flowLambda L β ^ lookbackExponent) :
    entryS0 L / 2 ≤ flowTime L βy ∧
      (∀ b : ℝ≥0, βy ≤ b → b ≤ β → flowLambda L b ^ (1 : ℝ) ≤ chiReal L βy / chiReal L b) ∧
      StrictMonoOn (chiReal L) (Icc (βy : ℝ) (β : ℝ)) := by
  let d := flowLambda L β
  let B := (rangeCount L : ℝ) / c₀
  have hB0 : 0 < B := (by norm_num : (0 : ℝ) < 4).trans_le hB
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hbpos, hdhi⟩ := Auxiliary269.lambda_le_of_stopped hL H hβ ht hT
  have hd : 0 < d := flowLambda_pos hL (by linarith only [hbpos]) hβ'
  have hdsmall : d ≤ 1 / 4 := hdhi.trans hJ
  obtain ⟨b₀, hb₀pos, hb₀β, hb₀t⟩ := Auxiliary269.exists_entry_time hL hβ ht
  have hb₀' : ENNReal.ofReal b₀ < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hb₀β).trans_lt hβ'
  have hb₀coe : (b₀.toNNReal : ℝ) = b₀ := Real.coe_toNNReal _ (by linarith only [hb₀pos])
  have hb₀half : entryS0 L / 2 ≤ flowTime L b₀ := by linarith only [hb₀t, hentry]
  have hlower := (H.2 b₀.toNNReal hb₀' (by rwa [hb₀coe]) (by rw [hb₀coe, hb₀t])).2.1
  rw [hb₀coe] at hlower
  have hb₀inv : (flowLambda L b₀)⁻¹ ≤ B := by
    have h := (inv_le_inv₀ (flowLambda_pos hL (by linarith only [hb₀pos]) hb₀')
      (mul_pos hc₀ (entryJ_pos hL))).mpr hlower
    simpa only [B, entryJ, mul_inv, inv_inv, div_eq_mul_inv, mul_comm] using h
  have hrec := reciprocal_step hL H (by linarith only [hb₀pos]) hb₀β hβ' hb₀half hT
  rw [hb₀t] at hrec
  let w := flowTime L β - entryS0 L
  have hw : 0 ≤ w := sub_nonneg.mpr ht
  have hup : d⁻¹ ≤ B + 11 * w := by linarith only [hrec, hb₀inv]
  have hlook : lookbackExponent * Real.log d⁻¹ ≤ flowTime L β - entryS0 L / 2 := by
    have hp : 0 < 1 + 11 * w / B := by positivity
    have he : B + 11 * w = B * (1 + 11 * w / B) := by field_simp
    have hh := Real.log_le_log (inv_pos.mpr hd) hup
    rw [he, Real.log_mul hB0.ne' hp.ne'] at hh
    have hh' := Real.log_le_sub_one_of_pos hp
    have hw' : lookbackExponent * (11 * w / B) ≤ w := by
      rw [← mul_div_assoc, div_le_iff₀ hB0]
      have := mul_le_mul_of_nonneg_right (show lookbackExponent * 11 ≤ B from
        (by norm_num [lookbackExponent] : lookbackExponent * 11 ≤ 4).trans hB) hw
      linarith only [this]
    have hk : 0 ≤ lookbackExponent := by norm_num [lookbackExponent]
    dsimp only [w] at hw'
    linarith only [mul_le_mul_of_nonneg_left hh hk, mul_le_mul_of_nonneg_left hh' hk, hw', hlog]
  have hgap : flowTime L β - flowTime L βy = lookbackExponent * Real.log d⁻¹ := by
    change Real.log (chiReal L β) - Real.log (chiReal L βy) = _
    rw [hy, Real.log_mul (chiReal_pos hβ').ne' (Real.rpow_pos_of_pos hd _).ne',
      Real.log_rpow hd, Real.log_inv]
    ring
  have hyhalf : entryS0 L / 2 ≤ flowTime L βy := by linarith only [hgap, hlook]
  have hypos : 0 < (βy : ℝ) := by
    by_contra! h
    have hc := (ENNReal.ofReal_le_ofReal hbpos).trans_lt hβ'
    have hn := Auxiliary269.flowTime_mono_real βy.coe_nonneg (h.trans (by norm_num : (0 : ℝ) ≤ 1 / 2)) hc
    linarith only [hn, Auxiliary269.flowTime_half_lt hL, hyhalf, hentry]
  refine ⟨hyhalf, ?_, ?_⟩
  · intro b hyb hbβ
    have hb : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hbβ).trans_lt hβ
    have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
    have hbpos := hypos.trans_le (NNReal.coe_le_coe.mpr hyb)
    have hbhalf := hyhalf.trans (Auxiliary269.time_mono hyb (susceptibility_lt_top hb).ne)
    have hd' := flowLambda_pos hL hbpos hb'
    have hrec := reciprocal_step hL H hbpos (NNReal.coe_le_coe.mpr hbβ) hβ' hbhalf hT
    have hgapb := Auxiliary269.time_mono hyb (susceptibility_lt_top hb).ne
    have hlog' := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
    have hcoeff : 11 * lookbackExponent ≤ 1 / 2 := by norm_num [lookbackExponent]
    have he : (2 * d)⁻¹ ≤ (flowLambda L b)⁻¹ := by
      rw [mul_inv]
      change (2 : ℝ)⁻¹ * d⁻¹ ≤ _
      have hd1 := mul_le_mul_of_nonneg_right hcoeff (inv_pos.mpr hd).le
      norm_num at hd1 ⊢
      linarith only [hrec, hgapb, hgap, hd1,
        mul_le_mul_of_nonneg_left hlog' (show 0 ≤ 11 * lookbackExponent by norm_num [lookbackExponent])]
    have hsmall := (inv_le_inv₀ (mul_pos (by norm_num) hd) hd').mp he
    have hroot₁ : Real.sqrt d ≤ 1 / 2 :=
      (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num; exact hdsmall⟩
    have hroot₂ : 2 * d ≤ Real.sqrt d := by
      nlinarith only [mul_le_mul_of_nonneg_right hroot₁ (Real.sqrt_nonneg d), Real.sq_sqrt hd.le]
    have hroot₃ : Real.sqrt d ≤ d ^ lookbackExponent := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hd (hdsmall.trans (by norm_num))
        (by norm_num [lookbackExponent])
    have hχ : chiReal L b ≤ chiReal L β := by
      simp only [chiReal_coe]
      exact ENNReal.toReal_mono (susceptibility_lt_top hβ).ne (susceptibility_mono L hbβ)
    rw [Real.rpow_one, hy]
    refine hsmall.trans (hroot₂.trans (hroot₃.trans ((le_div_iff₀ (chiReal_pos hb')).mpr ?_)))
    change d ^ lookbackExponent * chiReal L b ≤ chiReal L β * d ^ lookbackExponent
    rw [mul_comm (chiReal L β)]
    exact mul_le_mul_of_nonneg_left hχ (Real.rpow_nonneg hd.le lookbackExponent)
  · have hh (b : ℝ) (hb : b ∈ Icc (βy : ℝ) (β : ℝ)) :=
      chi_derivative hL (hypos.trans_le hb.1) ((ENNReal.ofReal_le_ofReal hb.2).trans_lt hβ')
    exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun b hb => (hh b hb).1.continuousAt.continuousWithinAt)
      (fun b hb => by rw [(hh b (interior_subset hb)).1.deriv]; exact (hh b (interior_subset hb)).2)

private theorem normalized_factor_bound {D G y z a : ℝ} (hG : 0 < G)
    (hG₁ : G ≤ 1) (hy : 0 < y) (hyz : y ≤ z) (ha : 0 < a)
    (hlow : (z / y - 1) / 2 ≤ D * G * z) (hup : D ≤ 1 / (G * y)) :
    ((1 + D * z) / (G * z) * Real.exp (-D * (a * G * z))) * y ≤
      2 * G⁻¹ ^ 2 * Real.exp (-(a / 2) * (z / y - 1)) := by
  have hz := hy.trans_le hyz
  have hGinv : 1 ≤ G⁻¹ := by
    simpa only [inv_one] using (inv_le_inv₀ zero_lt_one hG).mpr hG₁
  have hDy : D * y ≤ G⁻¹ := by
    apply (le_div_iff₀ hy).mp
    rwa [div_eq_mul_inv, ← mul_inv, ← one_div]
  have hpre : (1 + D * z) / (G * z) * y ≤ 2 * G⁻¹ ^ 2 := by
    calc
      _ = (y / z) * G⁻¹ + (D * y) * G⁻¹ := by field_simp
      _ ≤ 1 * G⁻¹ + G⁻¹ * G⁻¹ := add_le_add
        (mul_le_mul_of_nonneg_right (div_le_one hz |>.mpr hyz) (inv_nonneg.mpr hG.le))
        (mul_le_mul_of_nonneg_right hDy (inv_nonneg.mpr hG.le))
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hGinv (inv_nonneg.mpr hG.le)]
  have hExp : Real.exp (-D * (a * G * z)) ≤ Real.exp (-(a / 2) * (z / y - 1)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlow ha.le]
  rw [mul_right_comm]
  exact mul_le_mul hpre hExp (Real.exp_pos _).le (by positivity : 0 ≤ 2 * G⁻¹ ^ 2)

end Auxiliary244

open Auxiliary244

set_option linter.unusedVariables false in
/-- The retained endpoints are summed before observing the earlier cluster at u. F is a shape test, so
it is invariant under translation. -/
theorem earlier_cluster_contact_exposure_tail_of_inputs
    (h_separated_triple_contact_initial_value : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let d := flowLambda L β
            let κ : ℝ := 11/5000
            let ι₀ : ℝ := 1/100000
            let κM := 4 * κ + 3 * ι₀
            let x := chiReal L β
            let y := x * d ^ (2 * κ)
            let M₀ := zetaReal L β * d ^ κM
            ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
              let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
              let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
              let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
                ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
                  if Function.Injective (fun i => cluster ω (u i)) ∧
                      Function.Injective (fun i => cluster ω (v i)) then
                    ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
              let count (b : ℝ≥0) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
                (∫⁻ p, let A := cluster (late p) 0
                       (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                         F p.1 A B) / (A.encard : ℝ≥0∞) ∂joint b) /
                  ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
              let cap (a : ℝ) := ENNReal.ofReal (M₀ * (1 - Real.exp (-a / M₀)))
              let h (b : ℝ≥0) := count b (fun ω A B =>
                cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * triples ω A B)
              let separated (b : ℝ≥0) := count b (fun ω A B =>
                (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * triples ω A B)
              let total (b : ℝ≥0) := count b (fun _ A B =>
                (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B) ^ 3)
              let ns (b : ℝ≥0) := total b - separated b
              (∀ A : Finset (Fin 6 → ℤ),
                let marks := Measure.pi (fun _ : A => ProbabilityTheory.poissonMeasure (M₀⁻¹.toNNReal))
                cap A.card = ENNReal.ofReal M₀ * marks {n | ∃ i : A, 0 < n i}) ∧
              h βy = 0 ∧ ∀ b ∈ Set.Icc βy β, separated b ≤ total b ∧ ns b + separated b = total b ∧ total b < ⊤)
    (h_beta_difference_on_common_boundary_window : ∀ (A : ℝ) (hA : 0 < A)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let x := chiReal L β
            let d := flowLambda L β
            ∀ (r : ℝ), d ^ A ≤ r → 0 < r → r < 1 →
            ∀ βr : ℝ≥0, (βr : ℝ≥0∞) < criticalIntensity L →
              entryS0 L / 2 ≤ flowTime L βr → chiReal L βr = r * x →
              (1 - r) / (2 * G * r * x) ≤ (β : ℝ) - (βr : ℝ) ∧
                (β : ℝ) - (βr : ℝ) ≤ 1 / (G * r * x))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          ∀ b ∈ Set.Icc βy β,
            let z := chiReal L b
            let Gz := flowG L b
            let Δ := (b : ℝ) - βy
            let selected (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
              (∫⁻ p, let A := cluster (late p) 0
                     ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                       ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                         ∑' u : A, ∑' v : (B : Set (Fin 6 → ℤ)),
                           ENNReal.ofReal (interaction L (v.1 - u.1)) * F (cluster p.1 u) B
                ∂joint b) / ENNReal.ofReal (Gz * z ^ 2)
            (∀ (F : Set (Fin 6 → ℤ) → ℝ≥0∞), (∀ (x : Fin 6 → ℤ) A, F ((· + x) '' A) = F A) →
              ∀ R : ℝ, 0 < R →
                selected (fun C B => if ENNReal.ofReal R < mergeRate L C B then F C else 0) ≤
                  ENNReal.ofReal ((1 + Δ*z) / (Gz*z) * Real.exp (-Δ*R)) *
                    ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0) ∂percolationMeasure L βy) ∧
            ∀ a : ℝ, 0 < a →
              selected (fun C B => if ENNReal.ofReal (a*Gz*z) < mergeRate L C B then 1 else 0) ≤
                ENNReal.ofReal (2 * Gz⁻¹ ^ 2 * Real.exp (-(a/2) * (z/y-1))) := by
  obtain ⟨Nsetup, _⟩ := h_separated_triple_contact_initial_value δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Nwin, hwin⟩ :=
    h_beta_difference_on_common_boundary_window 1 zero_lt_one δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Nentry, hentry⟩ := entry_threshold hc₀ hc₀₁
  refine ⟨max (max Nsetup Nwin) (max Nentry 1), ?_⟩
  intro L hL T H β hβ ht hT d κ x y βy hyβ hy joint late b hb z Gz Δ selected
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨hB, hlog, hS, hJ⟩ := hentry L (by omega) hL₁
  obtain ⟨hyhalf, hratio, hstrict⟩ := lookback_window hL₁ hc₀ H hB hlog hS hJ hβ ht hT hy
  have hb' : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ
  have hy' : (βy : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hyβ).trans_lt hβ
  have hb0 := hyhalf.trans (Auxiliary269.time_mono hb.1 (susceptibility_lt_top hb').ne)
  have hbT := (Auxiliary269.time_mono hb.2 (susceptibility_lt_top hβ).ne).trans hT
  have hfirst (F : Set (Fin 6 → ℤ) → ℝ≥0∞)
      (hF : ∀ (u : Fin 6 → ℤ) A, F ((· + u) '' A) = F A) (R : ℝ) (hR : 0 < R) :
      selected (fun C B => if ENNReal.ofReal R < mergeRate L C B then F C else 0) ≤
        ENNReal.ofReal ((1 + Δ * z) / (Gz * z) * Real.exp (-Δ * R)) *
          ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0) ∂percolationMeasure L βy :=
    exposure_tail hL₁ hb.1 hb' F hF R hR
  refine ⟨hfirst, ?_⟩
  intro a ha
  have hy0 : 0 < y := hy ▸ chiReal_pos (by simpa using hy' :
    ENNReal.ofReal (βy : ℝ) < criticalIntensity L)
  have hz0 : 0 < z := chiReal_pos (by simpa using hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L)
  have hG0 : 0 < Gz := Auxiliary243.flowG_pos hL₁ hb'
  have hGy : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
        (1 : ℝ≥0∞) ∂percolationMeasure L βy) = ENNReal.ofReal y := by
    simp only [mul_one]
    change susceptibility L βy = _
    rw [← hy, chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hy').ne]
  have hyz : y ≤ z := by
    rw [← hy]
    simpa only [z, chiReal_coe] using
      ENNReal.toReal_mono (susceptibility_lt_top hb').ne (susceptibility_mono L hb.1)
  have hwindow : (z / y - 1) / 2 ≤ Δ * Gz * z ∧ Δ ≤ 1 / (Gz * y) := by
    by_cases hyz' : y < z
    · have hr := hratio b hb.1 hb.2
      rw [hy] at hr
      have hh := hwin L (by omega) T H b hb' hb0 hbT (y / z) hr
        (div_pos hy0 hz0) ((div_lt_one hz0).mpr hyz') βy hy' hyhalf
        (by rw [hy, div_mul_cancel₀ _ hz0.ne'])
      have hlow : (z / y - 1) / 2 =
          ((1 - y / z) / (2 * Gz * (y / z) * z)) * (Gz * z) := by
        field_simp
      change (1 - y / z) / (2 * Gz * (y / z) * z) ≤ Δ ∧ Δ ≤ 1 / (Gz * (y / z) * z) at hh
      refine ⟨?_, ?_⟩
      · calc
          _ = ((1 - y / z) / (2 * Gz * (y / z) * z)) * (Gz * z) := hlow
          _ ≤ Δ * (Gz * z) := mul_le_mul_of_nonneg_right hh.1 (mul_pos hG0 hz0).le
          _ = _ := (mul_assoc _ _ _).symm
      · have hden : Gz * (y / z) * z = Gz * y := by rw [mul_assoc, div_mul_cancel₀ _ hz0.ne']
        simpa only [hden] using hh.2
    · have he : y = z := hyz.antisymm (le_of_not_gt hyz')
      have hbe : βy = b := by
        apply NNReal.eq
        exact hstrict.injOn ⟨le_rfl, NNReal.coe_le_coe.mpr hyβ⟩
          ⟨NNReal.coe_le_coe.mpr hb.1, NNReal.coe_le_coe.mpr hb.2⟩ (hy.trans he)
      have hΔ0 : Δ = 0 := sub_eq_zero.mpr (congrArg (fun n : ℝ≥0 => (n : ℝ)) hbe.symm)
      rw [hΔ0, he, div_self hz0.ne']
      simp only [sub_self, zero_div, zero_mul, le_refl, true_and]
      positivity
  have h := hfirst (fun _ => (1 : ℝ≥0∞)) (fun _ _ => rfl) (a * Gz * z)
    (mul_pos (mul_pos ha hG0) hz0)
  rw [hGy, ← ENNReal.ofReal_mul' hy0.le] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (normalized_factor_bound hG0
    (flowG_upper hL₁ hb') hy0 hyz ha hwindow.1 hwindow.2))

end Z6

end
