module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.External.SpectralMeasureSupport
public import Z6.Foundations.EntryParameters
import Z6.Assembly.DeficitPositivity
import all Z6.Evolution.MarkResidualAndKernelIdentities
import all Z6.Proofs.EntryCoarseVolumeVarianceTerms
import all Z6.Proofs.EntryWalkLoopBounds
import all Z6.Proofs.LambdaFlow
import all Z6.Proofs.UFlow
import Z6.Proofs.TwoPointDerivPivotalAux
import Z6.Bridge.Critical
import Z6.Bridge.Law
import Z6.Foundations.TwoPoint

/-!
# The coarse bootstrap at the walk endpoint

entry:coarse
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary513

/-- Separate the starting point from all exits by a short interval of intensities.
At a bad endpoint, a slightly smaller intensity would already have exited. -/
private theorem firstExit {d : ℝ≥0∞} {e : ℝ≥0} {s : ℝ} {t : ℝ≥0 → ℝ} {good : ℝ≥0 → Prop}
    (he : (e : ℝ≥0∞) < d) (hs : t e < s)
    (hm : StrictMonoOn t {b : ℝ≥0 | (b : ℝ≥0∞) < d})
    (hi : ∀ᶠ b in 𝓝 e, good b)
    (hc : ∀ b : ℝ≥0, (b : ℝ≥0∞) < d → e < b → ¬ good b → ∀ᶠ x in 𝓝 b, ¬ good x) :
    let X := {r | t e ≤ r ∧ r ≤ s ∧ ∃ b : ℝ≥0, (b : ℝ≥0∞) < d ∧ t b = r ∧ ¬ good b}
    let T := sInf (insert s X)
    t e < T ∧ T ≤ s ∧
      ∀ b : ℝ≥0, (b : ℝ≥0∞) < d → t e ≤ t b → t b ≤ T → good b := by
  intro X T
  have hsub : ∀ᶠ b : ℝ≥0 in 𝓝 e, (b : ℝ≥0∞) < d :=
    (ENNReal.continuous_coe.tendsto e).eventually (gt_mem_nhds he)
  obtain ⟨y, hy, hI⟩ := exists_Ico_subset_of_mem_nhds (hi.and hsub) (exists_gt e)
  obtain ⟨z, hz, hzy⟩ := exists_between hy
  have hz' : (z : ℝ≥0∞) < d := (hI ⟨hz.le, hzy⟩).2
  have hl : min s (t z) ∈ lowerBounds (insert s X) := by
    rintro r (rfl | ⟨hr, -, b, hb, rfl, hbad⟩)
    · exact min_le_left _ _
    have heb := (hm.le_iff_le he hb).mp hr
    have hzb : z ≤ b := le_of_not_gt fun h => hbad (hI ⟨heb, h.trans hzy⟩).1
    exact (min_le_right _ _).trans (hm.monotoneOn hz' hb hzb)
  have hTs : T ≤ s := csInf_le ⟨_, hl⟩ (mem_insert _ _)
  refine ⟨(lt_min hs (hm he hz' hz)).trans_le
    (le_csInf (insert_nonempty _ _) hl), hTs, ?_⟩
  intro b hb ht hbT
  by_contra hbad
  have heb := (hm.le_iff_le he hb).mp ht
  have heb' := heb.lt_of_ne (fun h => hbad (h ▸ hi.self_of_nhds))
  obtain ⟨a, ha, hI'⟩ := exists_Ioc_subset_of_mem_nhds' (hc b hb heb' hbad) heb'
  obtain ⟨x, hx, hxb⟩ := exists_between ha.2
  have hx' : (x : ℝ≥0∞) < d := (ENNReal.coe_lt_coe.mpr hxb).trans hb
  have hxt := (hm hx' hb hxb).trans_le hbT
  exact hxt.not_ge (csInf_le ⟨_, hl⟩ (mem_insert_of_mem _
    ⟨hm.monotoneOn he hx' (ha.1.trans hx.le), hxt.le.trans hTs,
      x, hx', rfl, hI' ⟨hx, hxb.le⟩⟩))

private abbrev Site := Fin 6 → ℤ
private abbrev Kernel := Site → ℝ≥0∞

private theorem sup_finite {f : Kernel} (hf : ∑' z, f z ≠ ⊤) : (⨆ z, f z) ≠ ⊤ :=
  ne_top_of_le_ne_top hf (iSup_le fun z => le_tsum f z)

/-- The change of the maximum of ordered kernels costs at most their mass difference. -/
private theorem sup_distance {f g : Kernel} (h : f ≤ g) (hg : ∑' z, g z ≠ ⊤) :
    dist (⨆ z, f z).toReal (⨆ z, g z).toReal ≤
      dist (∑' z, f z).toReal (∑' z, g z).toReal := by
  let d := ∑' z, (g z - f z)
  have he : (∑' z, f z) + d = ∑' z, g z := by
    unfold d
    rw [← tsum_add]
    exact tsum_congr fun z => add_tsub_cancel_of_le (h z)
  have hf := ENNReal.add_ne_top.mp (he ▸ hg : (∑' z, f z) + d ≠ ⊤)
  have hle : (⨆ z, g z) ≤ (⨆ z, f z) + d := by
    refine iSup_le fun z => ?_
    calc g z = f z + (g z - f z) := (add_tsub_cancel_of_le (h z)).symm
      _ ≤ _ := add_le_add (le_iSup f z) (le_tsum (fun y => g y - f y) z)
  have h₁ := ENNReal.toReal_mono (sup_finite hg) (iSup_mono h)
  have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨sup_finite hf.1, hf.2⟩) hle
  rw [ENNReal.toReal_add (sup_finite hf.1) hf.2] at h₂
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h₁),
    ← he, ENNReal.toReal_add hf.1 hf.2]
  exact le_trans (by linarith : _ ≤ -((∑' z, f z).toReal -
    ((∑' z, f z).toReal + d.toReal))) (neg_le_abs _)

private theorem sup_continuous {K : ℝ≥0 → Kernel} {b : ℝ≥0}
    (hm : Monotone K) (hf : ∀ᶠ x in 𝓝 b, (∑' z, K x z) ≠ ⊤)
    (hc : ContinuousAt (fun x => (∑' z, K x z).toReal) b) :
    ContinuousAt (fun x => ⨆ z, K x z) b := by
  have ht : ContinuousAt (fun x => (⨆ z, K x z).toReal) b := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_iff_dist_tendsto_zero.mp hc)
    filter_upwards [hf] with x hx
    rcases le_total x b with h | h
    · exact sup_distance (hm h) hf.self_of_nhds
    · rw [dist_comm, dist_comm (α := ℝ) (∑' z, K x z).toReal]
      exact sup_distance (hm h) hx
  refine (ENNReal.continuous_ofReal.continuousAt.comp ht).congr ?_
  filter_upwards [hf] with x hx
  exact ENNReal.ofReal_toReal (sup_finite hx)

private theorem decay (n : ℕ) :
    Tendsto (fun L => entryJ L * Real.log (rangeCount L) ^ n) atTop (𝓝 0) := by
  refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    tendsto_log_rangeCount).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hr : 0 < (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL
  simp only [Function.comp_apply, Real.exp_neg, Real.exp_log hr, entryJ, mul_comm]

private theorem small_parameters :
    Tendsto entryJ atTop (𝓝 0) ∧
    Tendsto (fun L => entryJ L * entryR L ^ 2) atTop (𝓝 0) := by
  have h : Tendsto entryJ atTop (𝓝 0) := by simpa using decay 0
  refine ⟨h, ?_⟩
  have ht := (h.add ((decay 1).const_mul 2)).add (decay 2)
  rw [mul_zero, add_zero, add_zero] at ht
  refine ht.congr fun L => ?_
  rw [entryR_eq]
  ring

private theorem conv_mass (f g : Kernel) :
    ∑' z, (f ⋆ᵣ₊ g) z = (∑' z, f z) * ∑' z, g z := by
  simp only [Auxiliary516.conv_eq_tsum]
  rw [tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left]
  exact congrArg (f y * ·) ((Equiv.addLeft (-y)).tsum_eq g)

private theorem interaction_mass {L : ℕ} (hL : 1 ≤ L) :
    ∑' z, ENNReal.ofReal (interaction L z) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L) (Bridge.summable_interaction L),
    Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) hL, ENNReal.ofReal_one]

private theorem conv_mono {f g F G : Kernel} (hf : f ≤ F) (hg : g ≤ G) :
    f ⋆ᵣ₊ g ≤ F ⋆ᵣ₊ G := by
  intro z
  rw [Auxiliary516.conv_eq_tsum, Auxiliary516.conv_eq_tsum]
  exact tsum_le_tsum fun y => mul_le_mul' (hf y) (hg _)

private noncomputable def fourth (L : ℕ) (b : ℝ≥0) : Kernel :=
  let τ2 := twoPoint L b ⋆ᵣ₊ twoPoint L b
  (fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)

private theorem square_le {L : ℕ} (hL : 1 ≤ L) (b : ℝ≥0) :
    interactionSquareDiagram L b ≤ ⨆ z, fourth L b z := by
  let J := fun z => ENNReal.ofReal (interaction L z)
  unfold interactionSquareDiagram
  rw [Auxiliary516.conv_assoc]
  change (J ⋆ᵣ₊ fourth L b) 0 ≤ _
  rw [Auxiliary516.conv_eq_tsum]
  calc
    _ ≤ ∑' z, J z * (⨆ y, fourth L b y) :=
      tsum_le_tsum fun z => mul_le_mul_right (le_iSup (fourth L b) _) _
    _ = _ := by rw [ENNReal.tsum_mul_right, show ∑' z, J z = 1 from interaction_mass hL, one_mul]

private theorem fourth_cont {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hc : ContinuousAt (fun x : ℝ≥0 => chiReal L x) b) :
    ContinuousAt (fun x => ⨆ z, fourth L x z) b := by
  have hmass (x : ℝ≥0) : ∑' z, fourth L x z = susceptibility L x ^ 4 := by
    simp only [fourth, conv_mass, interaction_mass hL, one_mul, tsum_twoPoint]
    ring
  refine sup_continuous (K := fourth L) ?_ ?_ ?_
  · intro a c hac
    have hτ : twoPoint L a ≤ twoPoint L c := Auxiliary817.twoPoint_mono_intensity L hac
    have h₂ := conv_mono hτ hτ
    exact conv_mono le_rfl (conv_mono h₂ h₂)
  · filter_upwards [(ENNReal.continuous_coe.tendsto b).eventually (gt_mem_nhds hb)] with x hx
    rw [hmass]
    exact ENNReal.pow_ne_top (susceptibility_lt_top hx).ne
  · simp only [hmass, ENNReal.toReal_pow, ← chiReal_coe]
    exact hc.pow 4

private theorem normalized_scalar {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {C : ℝ} (hC : 0 < C)
    (hG : 1 / 2 ≤ flowG L b)
    (hk : (⨆ z, fourth L b z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L b))
    (hl : (lossP L b).toReal + 2 * lossQ L b ≤
      (3 * susceptibility L b ^ 2 * interactionSquareDiagram L b).toReal) :
    ((lossP L b).toReal + 2 * lossQ L b) / (flowG L b ^ 2 * chiReal L b ^ 3) ≤
      12 * C * entryJ L := by
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  have hj := entryJ_pos hL
  have hs := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ C * entryJ L * chiReal L b)
    ((square_le hL b).trans hk)
  have hg : 0 < flowG L b := by linarith
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ← chiReal_coe] at hl
  norm_num only [ENNReal.toReal_ofNat] at hl
  rw [div_le_iff₀ (by positivity)]
  refine hl.trans ?_
  calc
    _ ≤ 3 * chiReal L b ^ 2 * (C * entryJ L * chiReal L b) := by gcongr
    _ = 12 * C * entryJ L * ((1 / 2 : ℝ) ^ 2 * chiReal L b ^ 3) := by ring
    _ ≤ _ := by gcongr

private theorem variance_bound {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hsmall : entryJ L * entryR L ^ 2 ≤ 1)
    {H K : ℝ≥0∞}
    (hH : H ≤ ENNReal.ofReal (C * entryJ L * entryR L))
    (hk : K ≤ ENNReal.ofReal (C * entryJ L * chiReal L b))
    (hv : markVariance L b 0 + eta2 L b ≤
      ENNReal.ofReal (D * (H + 2 * (K / susceptibility L b)).toReal ^ 2)) :
    (eta1 L b).toReal ≤ D * (3 * C) ^ 2 * entryJ L := by
  have hj := entryJ_pos hL
  have hr := one_le_entryR hL
  have hr' := zero_lt_one.trans_le hr
  have hU : K / susceptibility L b ≤ ENNReal.ofReal (C * entryJ L) := by
    have ht := (susceptibility_lt_top hb).ne
    rw [ENNReal.div_le_iff (zero_lt_one.trans_le (one_le_susceptibility L b)).ne' ht]
    rw [ENNReal.ofReal_mul (by positivity), chiReal_coe, ENNReal.ofReal_toReal ht] at hk
    exact hk
  have hE : (H + 2 * (K / susceptibility L b)).toReal ≤ 3 * C * entryJ L * entryR L := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    calc
      _ ≤ ENNReal.ofReal (C * entryJ L * entryR L) + 2 * ENNReal.ofReal (C * entryJ L) :=
        add_le_add hH (mul_le_mul_right hU _)
      _ = ENNReal.ofReal (C * entryJ L * entryR L + 2 * (C * entryJ L)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ C * entryJ L by positivity)])
  rw [Auxiliary75.variance_zero hL hb (Auxiliary479.hmean_of hL hb)] at hv
  refine (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hD.le (sq_nonneg _))
    ((le_add_of_nonneg_right zero_le).trans hv)).trans ?_
  calc
    _ ≤ D * (3 * C * entryJ L * entryR L) ^ 2 := by gcongr
    _ = D * (3 * C) ^ 2 * entryJ L * (entryJ L * entryR L ^ 2) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall

private theorem flow_cont {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb₀ : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b) :
    ContinuousAt (fun x : ℝ≥0 => chiReal L x) b ∧
    ContinuousAt (fun x : ℝ≥0 =>
      |flowG L x - 1| + |flowV L x - 1| + |flowS L x / entryQJ L - 1|) b ∧
    ContinuousAt (fun x : ℝ≥0 => |gRate L x| + |vRate L x| + |uRate L x|) b := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hp := NNReal.coe_pos.mpr hb₀
  have hχ := chiReal_pos hb'
  have ac := Auxiliary858.an_chi hp hb'
  have ag : AnalyticAt ℝ (flowG L) (b : ℝ) := by
    refine (ac.deriv.fun_div (ac.fun_pow 2) (pow_ne_zero _ hχ.ne')).congr ?_
    filter_upwards [lt_mem_nhds hp] with x hx
    exact (flowG_eq_deriv L hx).symm
  have av : AnalyticAt ℝ (flowV L) (b : ℝ) := by
    have am := ((Auxiliary823.analytic_mom L 2).congr (Auxiliary823.isOpen_set L)
      (fun _ h => (Auxiliary823.m2R_eq h.2).symm)) _ ⟨hp, hb'⟩
    exact (am.fun_div ac hχ.ne').fun_div (ac.fun_pow 2) (pow_ne_zero _ hχ.ne')
  have as' : AnalyticAt ℝ (flowS L) (b : ℝ) :=
    ((Auxiliary858.an_s hp hb').fun_div ac hχ.ne').fun_div ac hχ.ne'
  have rate (f : ℝ → ℝ) (af : AnalyticAt ℝ f (b : ℝ)) (hf : 0 < f b) :
      ContinuousAt (timeDeriv L (fun x => Real.log (f x))) (b : ℝ) := by
    refine (((af.log hf).deriv.continuousAt).div (ag.continuousAt.mul ac.continuousAt)
      (mul_pos hG hχ).ne').congr ?_
    filter_upwards [(Auxiliary823.isOpen_set L).mem_nhds (x := (b : ℝ)) ⟨hp, hb'⟩] with x hx
    rw [timeDeriv_eq _ hx.1.le hx.2, derivWithin_of_mem_nhds (Ici_mem_nhds hx.1)]
    rfl
  have co := NNReal.continuous_coe.continuousAt (x := b)
  refine ⟨ac.continuousAt.comp co, ?_, ?_⟩
  · exact ((((ag.continuousAt.sub continuousAt_const).abs.add
      (av.continuousAt.sub continuousAt_const).abs).add
      ((as'.continuousAt.div_const _).sub continuousAt_const).abs)).comp co
  · exact ((((rate _ ag hG).abs.add (rate _ av (flowV_pos hb')).abs).add
      (rate _ as' (flowS_pos hL hp hb')).abs)).comp co

private theorem stopped {L : ℕ} (hL : 1 ≤ L) {e : ℝ≥0} (he₀ : 0 < e)
    (he : (e : ℝ≥0∞) < criticalIntensity L) (hs : flowTime L e < entryS0 L)
    (hm : StrictMonoOn (chiReal L) {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L})
    (hG : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → 0 < flowG L b)
    {ε C : ℝ}
    (hi₁ : |flowG L e - 1| + |flowV L e - 1| + |flowS L e / entryQJ L - 1| < ε)
    (hi₂ : |gRate L e| + |vRate L e| + |uRate L e| < ε)
    (hi₃ : (⨆ z, fourth L e z) < ENNReal.ofReal (C * entryJ L * chiReal L e)) :
    let f := fun b : ℝ≥0 => |flowG L b - 1| + |flowV L b - 1| + |flowS L b / entryQJ L - 1|
    let g := fun b : ℝ≥0 => |gRate L b| + |vRate L b| + |uRate L b|
    let k := fun b => ⨆ z, fourth L b z
    let r := fun b : ℝ≥0 => ENNReal.ofReal (C * entryJ L * chiReal L b)
    let good := fun b => f b ≤ ε ∧ g b ≤ ε ∧ k b ≤ r b
    let X := {t | flowTime L e ≤ t ∧ t ≤ entryS0 L ∧
      ∃ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L ∧ flowTime L b = t ∧ ¬ good b}
    let T := sInf (insert (entryS0 L) X)
    0 < flowTime L e ∧ flowTime L e < T ∧ T ≤ entryS0 L ∧
      ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        flowTime L e ≤ flowTime L b → flowTime L b ≤ T → good b := by
  intro f g k r good X T
  have hmono : StrictMonoOn (fun b : ℝ≥0 => flowTime L b)
      {b : ℝ≥0 | (b : ℝ≥0∞) < criticalIntensity L} := by
    intro a ha b hb hab
    have ha' : ENNReal.ofReal (a : ℝ) < criticalIntensity L := by
      rw [ENNReal.ofReal_coe_nnreal]; exact ha
    have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
      rw [ENNReal.ofReal_coe_nnreal]; exact hb
    exact Real.log_lt_log (chiReal_pos ha') (hm ⟨a.2, ha'⟩ ⟨b.2, hb'⟩ hab)
  have hcont (b : ℝ≥0) (hb₀ : 0 < b) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
      ContinuousAt f b ∧ ContinuousAt g b ∧ ContinuousAt k b ∧ ContinuousAt r b := by
    obtain ⟨hc, hf, hg⟩ := flow_cont hL hb₀ hb (hG b hb)
    exact ⟨hf, hg, fourth_cont hL hb hc,
      ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hc)⟩
  have hzero : ((0 : ℝ≥0) : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_lt_coe.mpr he₀).trans he
  have ht := (flowTime_nonneg (L := L) (β := ((0 : ℝ≥0) : ℝ))
    (by rwa [ENNReal.ofReal_coe_nnreal])).trans_lt (hmono hzero he he₀)
  refine ⟨ht, firstExit (good := good) he hs hmono ?_ ?_⟩
  · obtain ⟨hf, hg, hk, hr⟩ := hcont e he₀ he
    filter_upwards [hf.eventually (gt_mem_nhds hi₁), hg.eventually (gt_mem_nhds hi₂),
      hk.eventually_lt hr hi₃] with b ha hb hc
    exact ⟨ha.le, hb.le, hc.le⟩
  · intro b hb heb hbad
    obtain ⟨hf, hg, hk, hr⟩ := hcont b (he₀.trans heb) hb
    by_cases h₁ : f b ≤ ε
    · by_cases h₂ : g b ≤ ε
      · have h₃ : r b < k b := lt_of_not_ge fun h => hbad ⟨h₁, h₂, h⟩
        filter_upwards [hr.eventually_lt hk h₃] with x hx
        exact fun h => hx.not_ge h.2.2
      · filter_upwards [hg.eventually (lt_mem_nhds (lt_of_not_ge h₂))] with x hx
        exact fun h => hx.not_ge h.2.1
    · filter_upwards [hf.eventually (lt_mem_nhds (lt_of_not_ge h₁))] with x hx
      exact fun h => hx.not_ge h.1

private theorem entry_log {L : ℕ} (hL : 1 ≤ L) (hj : entryJ L < 1) {C : ℝ}
    (hC : 0 < C) (hlarge : Real.log C < Real.log (rangeCount L)) :
    let e := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
    0 < e ∧ 1 + Real.log ((1 - (e : ℝ))⁻¹) ≤ entryR L ∧
      (chiReal L e ≤ C * (1 - (e : ℝ))⁻¹ → 0 < chiReal L e → flowTime L e < entryS0 L) := by
  intro e
  have hp := entryJ_pos hL
  have hpow := Real.rpow_lt_one hp.le hj (by norm_num : (0 : ℝ) < 1 / 100)
  have he : 0 < e := Real.toNNReal_pos.mpr (sub_pos.mpr hpow)
  have hgap : 1 - (e : ℝ) = entryJ L ^ (1 / 100 : ℝ) := by
    unfold e
    rw [Real.coe_toNNReal _ (sub_pos.mpr hpow).le]
    ring
  have hlog : Real.log ((1 - (e : ℝ))⁻¹) = 1 / 100 * Real.log (rangeCount L) := by
    rw [hgap, Real.log_inv, Real.log_rpow hp, entryJ, Real.log_inv]
    ring
  have hr := one_le_entryR hL
  rw [entryR_eq] at hr
  refine ⟨he, ?_, ?_⟩
  · rw [hlog, entryR_eq]
    linarith
  · intro hχ hχ₀
    have hn : 0 < 1 - (e : ℝ) := hgap.symm ▸ Real.rpow_pos_of_pos hp _
    refine (Real.log_le_log hχ₀ hχ).trans_lt ?_
    rw [Real.log_mul hC.ne' (inv_ne_zero hn.ne'), hlog, entryS0_eq]
    nlinarith [sq_nonneg (Real.log (rangeCount L))]

end Auxiliary513

open Auxiliary513

/-- The first exit time is the infimum of the violating times with s₀ adjoined. Choose the small
tolerance and square threshold before L. -/
theorem entry_coarse_bootstrap_setup_of_inputs
    (h_entry_initial_walk_comparison :
    ∃ C c radius : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < radius ∧
    let βe (L : ℕ) := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
    (∀ L : ℕ, 1 ≤ L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let Jpow (n : ℕ) := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
      let Jhat (θ : UnitAddTorus (Fin 6)) := ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d θ := 1 - (Jhat θ).re
      (∀ n : ℕ, 1 ≤ n → (⨆ z, Jpow n z) ≤
        ENNReal.ofReal (C * entryJ L / (n : ℝ) ^ 3)) ∧
      Integrable (fun θ => ‖Jhat θ‖) volume ∧
      (∫ θ, ‖Jhat θ‖) ≤ C * entryJ L * entryR L ^ 6 ∧
      (∀ θ, torusFreqNorm θ ≤ radius / L →
        c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d θ ∧
        d θ ≤ C * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) ∧
      (∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ d θ) ∧
      (∀ β : ℝ≥0, β ≤ βe L →
        let χ := chiReal L β
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
        DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
        C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
        1 - flowG L β ≤ C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2) ∧
      0 < entryQJ L ∧ 0 < flowG L (βe L) ∧ 0 < flowV L (βe L) ∧ 0 < flowS L (βe L) ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe L) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe L) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe L)) ∧
    Tendsto (fun L : ℕ => flowG L (βe L)) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => flowV L (βe L)) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => flowS L (βe L) / entryQJ L) atTop (𝓝 1) ∧
    Tendsto (fun L : ℕ => |vRate L (βe L)| + |uRate L (βe L)|) atTop (𝓝 0))
    (h_entry_deletion_spectrum_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z
      let U := (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / susceptibility L β
      let G := flowG L β
      let err := (H + 2 * U).toReal
      let n₂ := finLift (centredD2 L β)
      H + 2 * U < ⊤ ∧ 0 < G ∧ eta2 L β < ⊤ ∧
      (volumeBiased L β fun A => ‖contactOperator L β (fun B => (n₂ B : ℂ)) A‖ₑ ^ 2) ^
        (1 / 2 : ℝ) ≤ ENNReal.ofReal (err / G * Real.sqrt (eta2 L β).toReal) ∧
      ∀ θ : UnitAddTorus (Fin 6),
        let Jhat := ∑' z, (interaction L z : ℂ) * mFourier z θ
        let X := fourierMark θ
        let N := markResidual L β θ
        let A := markVariance L β θ
        0 < phi L β θ ∧ A < ⊤ ∧
        Integrable (fun p => conj (X p.1) * contactOperator L β X p.1) (rootedLaw L β) ∧
        Integrable (fun p => conj (N p.1) * contactOperator L β N p.1) (rootedLaw L β) ∧
        ‖markRayleigh L β θ - Jhat * (phi L β θ / G : ℝ)‖ ≤ err / G ∧
        ‖clusterInner L β N (contactOperator L β N)‖ ≤ err * A.toReal / G ∧
        (1 / 2 ≤ G → 1 / 2 ≤ flowV L β → A + eta2 L β ≤ ENNReal.ofReal (C * err ^ 2)))
    (h_g_forcing_identity : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
    lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
    Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
    gRate L β = 2 * (eta1 L β).toReal -
      ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3))
    (h_entry_positive_tree_contractions : ∀ (c₀ C₀ : ℝ) (_hc₀ : 0 < c₀) (_hC₀ : 0 < C₀),
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let τ3 := τ ⋆ᵣ₊ τ2
      let K2 := J ⋆ᵣ₊ τ2
      let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let χ := chiReal L β
      let G := flowG L β
      let ξ2 := xiSqReal L β
      let D₂ := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2
      let q₂ := clusterAverageReal L β D₂
      let scalarLoss := (lossP L β).toReal + 2 * lossQ L β
      let volumeLoss := 3 * (lossP2 L β).toReal + 6 * q₂
      let wR := fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z
      lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧
      Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
      Integrable (fun ω => D₂ (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      interactionSquareDiagram L β < ⊤ ∧ ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0 < ⊤ ∧
      scalarLoss ≤ (3 * susceptibility L β ^ 2 * interactionSquareDiagram L β).toReal ∧
      volumeLoss ≤ (9 * susceptibility L β ^ 4 * interactionSquareDiagram L β +
        24 * susceptibility L β ^ 3 * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ3)) 0).toReal ∧
      (let upper := τ2 ⋆ᵣ₊ (fun z => K2 z ^ 2 + 2 * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z)
      ∀ z, upper z < ⊤ ∧ lossPDisp L β z < ⊤ ∧
        0 ≤ lossRDisp L β z ∧ lossRDisp L β z ≤ (upper z).toReal) ∧
      (
      c₀ ≤ G → c₀ ≤ flowV L β →
      c₀ * entryQJ L * χ ≤ ξ2 → ξ2 ≤ C₀ * entryQJ L * χ →
      (⨆ z, K4 z) ≤ ENNReal.ofReal (C₀ * entryJ L * χ) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * K2 z ^ 2) ≤
        ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z) ≤
        ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
      0 < ξ2 ∧ Summable wR ∧
      scalarLoss / (G ^ 2 * χ ^ 3) +
        volumeLoss / (G ^ 2 * χ ^ 3 * zetaReal L β) +
        (∑' z, wR z) / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * entryJ L))
    (h_entry_walk_initial_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      ∀ β : ℝ≥0, β ≤ βe →
        let χ := chiReal L β
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
        let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let logBound := C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))
        (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
        DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
        1 - (β : ℝ) ≤ χ⁻¹ ∧ χ⁻¹ ≤ 1 - (β : ℝ) + C * entryJ L ∧
        C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
        0 ≤ 1 - flowG L β ∧ K3 0 < ⊤ ∧ 1 - flowG L β ≤ (K3 0).toReal ∧
        (⨆ z, K3 z) ≤ ENNReal.ofReal logBound ∧
        (⨆ z, K4 z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2)
    (h_chi_bijection : ∀ (L : ℕ) (_hL : 1 ≤ L),
    let I : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L}
    StrictMonoOn (chiReal L) I ∧ chiReal L '' I = Set.Ici 1 ∧ flowTime L '' I = Set.Ici 0) :
    ∃ εmax Cg Cmin : ℝ, 0 < εmax ∧ εmax ≤ 1 / 2 ∧ 0 < Cg ∧ 0 < Cmin ∧
    ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ εmax →
    ∀ Cstar : ℝ, Cmin ≤ Cstar →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      let exits : Set ℝ := { t | te ≤ t ∧ t ≤ entryS0 L ∧
        ∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = t ∧ ¬ good β }
      let T := sInf (insert (entryS0 L) exits)
      (βe : ℝ≥0∞) < criticalIntensity L ∧ 0 < te ∧ te < T ∧ T ≤ entryS0 L ∧
      0 < entryQJ L ∧ 0 < flowG L βe ∧ 0 < flowV L βe ∧ 0 < flowS L βe ∧
      stop₁ βe < ε₀ ∧ stop₂ βe < ε₀ ∧
      stop₃ βe < ENNReal.ofReal (Cstar * entryJ L * chiReal L βe) ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe : ℝ) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) (βe : ℝ) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe : ℝ) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe : ℝ) ∧
      |gRate L βe| ≤ Cg * entryJ L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L β → flowTime L β ≤ T → good β) := by
  obtain ⟨_, _, _, _, _, _, hwalk, hG, hV, hS, hVU⟩ := h_entry_initial_walk_comparison
  obtain ⟨D, hD, hspec⟩ := h_entry_deletion_spectrum_bounds
  obtain ⟨_, _, htree⟩ := h_entry_positive_tree_contractions 1 1 one_pos one_pos
  obtain ⟨C, hC₁, hinit⟩ := h_entry_walk_initial_bounds
  have hC := zero_lt_one.trans_le hC₁
  let Cg := 2 * (D * (3 * C) ^ 2) + 12 * C
  have hCg : 0 < Cg := by unfold Cg; positivity
  refine ⟨1 / 2, Cg, C + 1, by norm_num, le_rfl, hCg, by positivity, ?_⟩
  intro ε hε _ Cstar hstar
  let e (L : ℕ) := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
  have ht₁ : Tendsto (fun L : ℕ =>
      |flowG L (e L) - 1| + |flowV L (e L) - 1| + |flowS L (e L) / entryQJ L - 1|)
      atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, add_zero] using
      (((hG.sub_const 1).abs.add (hV.sub_const 1).abs).add (hS.sub_const 1).abs)
  obtain ⟨hj, hsmall⟩ := small_parameters
  have ht₂ : Tendsto (fun L => Cg * entryJ L + (|vRate L (e L)| + |uRate L (e L)|))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hj.const_mul Cg).add hVU
  have ha := (eventually_ge_atTop (1 : ℕ)).and <|
    (ht₁.eventually (gt_mem_nhds hε)).and <|
    (ht₂.eventually (gt_mem_nhds hε)).and <|
    (hG.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).and <|
    (hV.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).and <|
    (hj.eventually (gt_mem_nhds zero_lt_one)).and <|
    (hsmall.eventually (gt_mem_nhds zero_lt_one)).and
      (tendsto_log_rangeCount.eventually_gt_atTop (Real.log C))
  obtain ⟨L₀, h₀⟩ := eventually_atTop.1 ha
  refine ⟨L₀, (h₀ L₀ le_rfl).1, ?_⟩
  intro L hL₀
  obtain ⟨hL, hi₁, hi₂', hg, hv, hj₁, hsmall', hlarge⟩ := h₀ L hL₀
  obtain ⟨-, -, -, -, -, -, hQ, hG₀, hV₀, hS₀, hdt, hdv, hds⟩ := hwalk L hL
  obtain ⟨hb, -, -, -, -, -, hχ, -, -, -, hH, hk, -, -⟩ := hinit L hL (e L) le_rfl
  have hχ₀ : 0 < chiReal L (e L) := chiReal_pos (by simpa using hb)
  obtain ⟨he, hlog, hs⟩ := entry_log hL hj₁ hC hlarge
  have hj₀ := entryJ_pos hL
  have hi₃ : (⨆ z, fourth L (e L) z) < ENNReal.ofReal (Cstar * entryJ L * chiReal L (e L)) := by
    have hlt : C < Cstar := by linarith only [hstar]
    have hpos := hC.trans hlt
    exact hk.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hj₀) hχ₀))
  obtain ⟨hdg, -, -, -, hforce⟩ := h_g_forcing_identity L hL (e L) hb
  have hrate : |gRate L (e L)| ≤ Cg * entryJ L := by
    obtain ⟨-, -, -, -, -, -, hvar⟩ := (hspec L hL (e L) hb).2.2.2.2 0
    have htri := hH.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hlog (mul_pos hC hj₀).le))
    have heta := variance_bound hL hb hC hD hsmall'.le htri hk (hvar hg.le hv.le)
    have hl := (htree L hL (e L) hb).2.2.2.2.2.2.1
    have hnorm := normalized_scalar hL hb hC hg.le hk hl
    have hq := (deficit_positivity hL hb).2.2.2.2.2.2.2.2
    rw [hforce]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    unfold Cg
    linarith only [heta, hnorm]
  have hi₂ : |gRate L (e L)| + |vRate L (e L)| + |uRate L (e L)| < ε := by
    rw [add_assoc]
    exact lt_of_le_of_lt (add_le_add_left hrate _) hi₂'
  obtain ⟨ht, htT, hTs, hall⟩ := stopped hL he hb (hs hχ hχ₀) (h_chi_bijection L hL).1
    (fun b h => (hspec L hL b h).2.1) hi₁ hi₂ hi₃
  exact ⟨hb, ht, htT, hTs, hQ, hG₀, hV₀, hS₀, hi₁, hi₂, hi₃,
    hdt, hdg.log hG₀.ne', hdv, hds, hrate, hall⟩

end Z6

end
