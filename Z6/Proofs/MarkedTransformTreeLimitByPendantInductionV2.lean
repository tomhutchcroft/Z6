module

public import Mathlib
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import all Z6.Common.FlowRatesContinuous
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import Z6.Proofs.MarkedTransformTreeLimitByPendantInductionAux
import Z6.Proofs.CycleProfilesOnInitialHistoryAux

/-! # Marked transform tree limit by pendant induction -/

public section
open MeasureTheory ProbabilityTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology Classical Nat ComplexConjugate
namespace Z6
open Auxiliary1353

private abbrev Subcritical (L : ℕ) (b : ℝ≥0) := (b : ℝ≥0∞) < criticalIntensity L
private noncomputable def late (L : ℕ) : Filter ℝ≥0 :=
  Filter.comap (fun b : ℝ≥0 => flowTime L b) atTop ⊓ 𝓟 {b | Subcritical L b}

private theorem late_iff {L : ℕ} {p : ℝ≥0 → Prop} :
    (∀ᶠ b in late L, p b) ↔ ∃ T : ℝ, ∀ b : ℝ≥0,
        Subcritical L b → T ≤ flowTime L b → p b := by
  rw [late, eventually_inf_principal, eventually_comap, eventually_atTop]
  exact ⟨fun ⟨T, hT⟩ => ⟨T, fun b hb ht => hT _ ht b rfl hb⟩,
    fun ⟨T, hT⟩ => ⟨T, fun t ht b hbt hb => hT b hb (hbt ▸ ht)⟩⟩
private theorem late_carrier (L : ℕ) : ∀ᶠ b in late L, Subcritical L b :=
  late_iff.2 ⟨0, fun _ hb _ => hb⟩
private theorem late_time (L : ℕ) (T : ℝ) : ∀ᶠ (b : ℝ≥0) in late L, T ≤ flowTime L b :=
  late_iff.2 ⟨T, fun _ _ ht => ht⟩

private theorem late_window {L : ℕ} {p : ℝ≥0 → Prop} {H : ℝ}
    (hp : ∀ᶠ b in late L, p b) :
    ∀ᶠ t in late L, ∀ b : ℝ≥0, b ≤ t → flowTime L t - H ≤ flowTime L b → p b := by
  obtain ⟨T, hT⟩ := late_iff.1 hp
  refine late_iff.2 ⟨T + H, fun t ht hTt b hbt hTb => ?_⟩
  exact hT b ((ENNReal.coe_le_coe.2 hbt).trans_lt ht) (by linarith)

private noncomputable abbrev clockRate (L : ℕ) (b : ℝ) := flowG L b * chiReal L b
private theorem clock_deriv {L : ℕ} {b : ℝ} (hb : b ∈ Auxiliary929.subcriticalWindow L) :
    HasDerivAt (flowTime L) (clockRate L b) b := by
  change HasDerivAt (flowTime L) (flowG L b * chiReal L b) b
  rw [← Auxiliary755.deriv_flowTime hb.1 hb.2]
  exact (Auxiliary755.differentiableAt_flowTime hb.1 hb.2).hasDerivAt
private theorem clockRate_pos {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb : b ∈ Auxiliary929.subcriticalWindow L) : 0 < clockRate L b :=
  mul_pos (Auxiliary929.flowG_pos_real hL hb) (chiReal_pos hb.2)
private theorem xiSq_pos {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb : b ∈ Auxiliary929.subcriticalWindow L) : 0 < xiSqReal L b :=
  (div_pos_iff_of_pos_right (chiReal_pos hb.2)).1 (flowS_pos hL hb.1 hb.2)

private theorem xiSq_deriv {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb : b ∈ Auxiliary929.subcriticalWindow L) :
    HasDerivAt (xiSqReal L) (clockRate L b * (1 + uRate L b) * xiSqReal L b) b := by
  have hχ := chiReal_pos hb.2
  have hS := flowS_pos hL hb.1 hb.2
  have hq := (clockRate_pos hL hb).ne'
  have dχ := (Auxiliary929.analytic_chi L b hb).differentiableAt.hasDerivAt
  have dS := (Auxiliary929.analytic_flowS L b hb).differentiableAt.hasDerivAt
  have eχ : deriv (chiReal L) b = clockRate L b * chiReal L b := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hb.1)]
    unfold clockRate flowG
    field_simp [hχ.ne']
  have eS : deriv (flowS L) b = clockRate L b * uRate L b * flowS L b := by
    rw [uRate, Auxiliary755.timeDeriv_eq_deriv _ hb.1 hb.2, (dS.log hS.ne').deriv]
    field_simp [hq, hS.ne', (Auxiliary929.flowG_pos_real hL hb).ne']
  have heq (x : ℝ) (hx : x ∈ Auxiliary929.subcriticalWindow L) :
      xiSqReal L x = flowS L x * chiReal L x := by
    rw [flowS, div_mul_cancel₀ _ (chiReal_pos hx.2).ne']
  have hd := dS.fun_mul dχ
  rw [heq b hb]
  refine (hd.congr_deriv (by rw [eS, eχ]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [(Auxiliary929.isOpen_set L).mem_nhds hb] with x hx
  exact heq x hx

private theorem win_of_time {L : ℕ} {b : ℝ≥0} (hb : Subcritical L b) (ht : 1 ≤ flowTime L b) :
    (b : ℝ) ∈ Auxiliary929.subcriticalWindow L :=
  ⟨Auxiliary755.pos_of_flowTime_pos b.coe_nonneg (by linarith), by simpa using hb⟩

private abbrev Rates (L : ℕ) := ∀ η > (0 : ℝ),
  ∀ᶠ (b : ℝ≥0) in late L, |uRate L b| + |vRate L b| < η
private abbrev Windows (L : ℕ) := ∀ H ≥ (0 : ℝ),
  ∀ᶠ t in late L, ∃ s : ℝ≥0, s ≤ t ∧ flowTime L s = flowTime L t - H

private theorem carrier_interval {L : ℕ} {s t : ℝ} (hs : 0 < s)
    (ht : ENNReal.ofReal t < criticalIntensity L) :
    Set.Icc s t ⊆ Auxiliary929.subcriticalWindow L :=
  fun _ hx => ⟨hs.trans_le hx.1, Auxiliary755.carrier_mono hx.2 ht⟩

private theorem log_scale_growth {L : ℕ} (hL : 1 ≤ L) {s t : ℝ} (hst : s ≤ t)
    (hs : 0 < s) (ht : ENNReal.ofReal t < criticalIntensity L)
    (hu : ∀ b ∈ Set.Icc s t, |uRate L b| < 1 / 2) :
    (flowTime L t - flowTime L s) / 2 ≤ Real.log (xiSqReal L t) - Real.log (xiSqReal L s) := by
  let f := fun x => Real.log (xiSqReal L x) - flowTime L x / 2
  have hd (x : ℝ) (hx : x ∈ Set.Icc s t) :
      HasDerivAt f (clockRate L x * (1 / 2 + uRate L x)) x := by
    have h := carrier_interval hs ht hx
    refine (((xiSq_deriv hL h).log (xiSq_pos hL h).ne').sub
      ((clock_deriv h).div_const 2)).congr_deriv ?_
    field_simp [(xiSq_pos hL h).ne']
    ring
  have hm : MonotoneOn f (Set.Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact mul_nonneg (clockRate_pos hL (carrier_interval hs ht hx')).le
      (by linarith [(abs_lt.1 (hu x hx')).1])
  have he := hm ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  dsimp [f] at he
  linarith

private theorem scale_late {L : ℕ} (hL : 1 ≤ L) (hrates : Rates L) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ b in late L, K ≤ corrLength L b := by
  obtain ⟨T, hT⟩ := late_iff.1 ((hrates (1 / 2) (by norm_num)).and (late_time L 1))
  by_cases hex : ∃ s : ℝ≥0, Subcritical L s ∧ T ≤ flowTime L s
  · obtain ⟨s, hs, hTs⟩ := hex
    have hs' := win_of_time hs (hT s hs hTs).2
    let d := max 0 (Real.log (K ^ 2) - Real.log (xiSqReal L s)) + 1
    refine late_iff.2 ⟨flowTime L s + 2 * d, fun t ht htime => ?_⟩
    have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
    have h0 : 0 < d := by dsimp [d]; linarith [le_max_left 0 (Real.log (K ^ 2) - Real.log (xiSqReal L s))]
    have hst : s ≤ t := by
      by_contra! hst
      have := Auxiliary755.flowTime_mono t.coe_nonneg (show (t : ℝ) ≤ s from hst.le) hs'.2
      linarith
    have hg := log_scale_growth hL (show (s : ℝ) ≤ t from hst) hs'.1 ht' (by
      intro x hx
      lift x to ℝ≥0 using hs'.1.le.trans hx.1
      have hxc := Auxiliary755.carrier_mono hx.2 ht'
      have hTx := hTs.trans (Auxiliary755.flowTime_mono s.coe_nonneg hx.1 hxc)
      have hh := (hT x (by simpa using hxc) hTx).1
      linarith [abs_nonneg (vRate L x)])
    have hlog : Real.log (K ^ 2) ≤ Real.log (xiSqReal L t) := by
      dsimp [d] at htime
      linarith [le_max_right 0 (Real.log (K ^ 2) - Real.log (xiSqReal L s))]
    have htc : (t : ℝ) ∈ Auxiliary929.subcriticalWindow L := ⟨hs'.1.trans_le hst, ht'⟩
    have hsq := (Real.log_le_log_iff (pow_pos hK _) (xiSq_pos hL htc)).1 hlog
    unfold corrLength
    exact (Real.le_sqrt hK.le (xiSq_pos hL htc).le).2 hsq
  · refine late_iff.2 ⟨T, fun b hb hTb => (hex ⟨b, hb, hTb⟩).elim⟩

private noncomputable def ψ {n : ℕ} (L : ℕ) (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (b : ℝ) (i : Fin (n + 2)) := F22.psiAtFrequency L b.toNNReal (h i)
private noncomputable def pendant {n : ℕ} (L : ℕ) (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (b : ℝ) := ∏ i, ψ L h b i
private noncomputable def quot {n : ℕ} (L : ℕ) (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (hh : ∑ i, h i = 0) (b : ℝ) :=
  markedTransform L b.toNNReal h hh / (pendant L h b : ℂ)
private noncomputable def damping {n : ℕ} (L : ℕ) (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (b : ℝ) := (n : ℝ) - 1 + (n : ℝ) * vRate L b - uRate L b * ∑ i, (1 - ψ L h b i)
private theorem ψ_range {n : ℕ} (L : ℕ) (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (b : ℝ) (i : Fin (n + 2)) : 0 < ψ L h b i ∧ ψ L h b i ≤ 1 :=
  profile_range _

private theorem damping_error {n : ℕ} (L : ℕ) (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (b : ℝ) :
    |damping L h b - ((n : ℝ) - 1)| ≤ (n + 2 : ℝ) * (|uRate L b| + |vRate L b|) := by
  let S := ∑ i, (1 - ψ L h b i)
  have hS : 0 ≤ S := sum_nonneg fun i _ => sub_nonneg.2 (ψ_range L h b i).2
  have hS' : S ≤ (n + 2 : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin (n + 2), (1 : ℝ) := sum_le_sum fun i _ => by linarith [(ψ_range L h b i).1]
      _ = _ := by simp
  change |(n : ℝ) - 1 + (n : ℝ) * vRate L b - uRate L b * S - ((n : ℝ) - 1)| ≤ _
  rw [show (n : ℝ) - 1 + (n : ℝ) * vRate L b - uRate L b * S - ((n : ℝ) - 1) =
    (n : ℝ) * vRate L b - uRate L b * S by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg hS, mul_add]
  nlinarith [mul_le_mul_of_nonneg_left hS' (abs_nonneg (uRate L b)),
    mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (abs_nonneg (vRate L b))]

private theorem pendant_bounds {n : ℕ} (L : ℕ) (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (b : ℝ) {R : ℝ} (_hR : 0 ≤ R)
    (hf : ∀ i, torusFreqNorm (h i) * corrLength L b.toNNReal ≤ R) :
    (1 + R ^ 2 / 12)⁻¹ ^ (n + 2) ≤ pendant L h b ∧ pendant L h b ≤ 1 := by
  refine ⟨?_, prod_le_one₀ (fun i _ => (ψ_range L h b i).1.le)
    fun i _ => (ψ_range L h b i).2⟩
  calc
    _ = ∏ _i : Fin (n + 2), (1 + R ^ 2 / 12)⁻¹ := by simp
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      rw [ψ, F22.psiAtFrequency, Auxiliary138.point_profile]
      apply inv_anti₀ (by positivity)
      have h0 : 0 ≤ torusFreqNorm (h i) * corrLength L b.toNNReal := by
        unfold torusFreqNorm corrLength
        positivity
      have hsq := pow_le_pow_left₀ h0 (hf i) 2
      linarith

private theorem quot_bound {n L : ℕ} {h : Fin (n + 2) → UnitAddTorus (Fin 6)}
    {hh : ∑ i, h i = 0} {b : ℝ≥0} (hb : Subcritical L b) {p C : ℝ}
    (hp : 0 < p) (hbP : p ≤ pendant L h b)
    (hC : ‖markedTransform L b (n := n) 0 (by simp)‖ ≤ C) : ‖quot L h hh b‖ ≤ C / p := by
  rw [quot, Real.toNNReal_coe, norm_div, Complex.norm_real, Real.norm_of_nonneg (hp.le.trans hbP)]
  exact (div_le_div_of_nonneg_right ((norm_transform_le_zero hb h hh).trans hC)
    (hp.le.trans hbP)).trans (div_le_div_of_nonneg_left ((norm_nonneg _).trans hC) hp hbP)

private theorem damping_cont {n L : ℕ} (hL : 1 ≤ L) (h : Fin (n + 2) → UnitAddTorus (Fin 6)) :
    ContinuousOn (damping L h) (Auxiliary929.subcriticalWindow L) := by
  have hV := Auxiliary929.continuousOn_timeDeriv hL ((Auxiliary929.analytic_flowV L).log fun _ h => flowV_pos h.2)
  have hU := Auxiliary929.continuousOn_timeDeriv hL ((Auxiliary929.analytic_flowS L).log fun _ h => flowS_pos hL h.1 h.2)
  have hc (i : Fin (n + 2)) : ContinuousOn (fun b => ψ L h b i) (Auxiliary929.subcriticalWindow L) := by
    simp only [ψ, F22.psiAtFrequency, Auxiliary138.point_profile]
    have hn : ContinuousOn (fun b : ℝ => corrLength L b.toNNReal) (Auxiliary929.subcriticalWindow L) := by
      have hx : ContinuousOn (xiSqReal L) (Auxiliary929.subcriticalWindow L) :=
        fun b hb => (xiSq_deriv hL hb).continuousAt.continuousWithinAt
      refine hx.sqrt.congr ?_
      intro b hb
      simp [corrLength, Real.coe_toNNReal b hb.1.le]
    exact (continuousOn_const.add (((continuousOn_const.mul hn).pow 2).div_const 12)).inv₀
      fun _ _ => (show 0 < 1 + _ ^ 2 / (12 : ℝ) by positivity).ne'
  exact (continuousOn_const.add (continuousOn_const.mul hV)).sub
    (hU.mul (continuousOn_finsetSum _ fun i _ => continuousOn_const.sub (hc i)))

private theorem scale_le {L : ℕ} (hL : 1 ≤ L) (hrates : Rates L) (H : ℝ) :
    ∀ᶠ t in late L, ∀ s : ℝ≥0, s ≤ t → flowTime L s = flowTime L t - H →
      ∀ b : ℝ≥0, s ≤ b → b ≤ t → (b : ℝ) ∈ Auxiliary929.subcriticalWindow L ∧
        corrLength L b ≤ corrLength L t := by
  filter_upwards [late_carrier L,
    late_window ((hrates (1 / 2) (by norm_num)).and (late_time L 1)) (H := H)] with t ht hl s hst htime b hsb hbt
  have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hs0 := hl s hst htime.ge
  have hs' := win_of_time ((ENNReal.coe_le_coe.2 hst).trans_lt ht) hs0.2
  have h := carrier_interval hs'.1 ht'
  have hb' := h (show (b : ℝ) ∈ Set.Icc (s : ℝ) (t : ℝ) from ⟨hsb, hbt⟩)
  have htt := h (show (t : ℝ) ∈ Set.Icc (s : ℝ) (t : ℝ) from ⟨hst, le_rfl⟩)
  have hm := log_scale_growth hL (show (b : ℝ) ≤ t from hbt) hb'.1 ht' (by
    intro x hx
    lift x to ℝ≥0 using hb'.1.le.trans hx.1
    have hsc : flowTime L s ≤ flowTime L x := Auxiliary755.flowTime_mono s.coe_nonneg
      ((show (s : ℝ) ≤ b from hsb).trans hx.1) (Auxiliary755.carrier_mono hx.2 ht')
    have hxT := (hl x hx.2 (htime.ge.trans hsc)).1
    linarith [abs_nonneg (vRate L x)])
  have hclock := Auxiliary755.flowTime_mono b.coe_nonneg hbt ht'
  refine ⟨hb', Real.sqrt_le_sqrt ?_⟩
  exact (Real.log_le_log_iff (xiSq_pos hL hb') (xiSq_pos hL htt)).1
    (sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr hclock) (by norm_num : (0 : ℝ) ≤ 2)).trans hm))

private noncomputable def sideTransform {n : ℕ} (L : ℕ) (b : ℝ≥0)
    (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (I : Finset (Fin (n + 2))) (hI : 1 ≤ I.card) : ℂ :=
  markedTransform L b (subTuple I hI h) (subTuple_sum I hI h)

private noncomputable def pairTransform {n : ℕ} (L : ℕ) (b : ℝ≥0)
    (h : Fin (n + 2) → UnitAddTorus (Fin 6)) : ℂ :=
  ∑ I : ↥(parts n),
    have hi := (mem_filter.1 I.2).2
    sideTransform L b h I.1 (le_trans (by decide : 1 ≤ 2) hi.2.1) *
      sideTransform L b h I.1ᶜ (le_trans (by decide : 1 ≤ 2) hi.2.2)

private abbrev Equation (L : ℕ) := ∀ n : ℕ, 1 ≤ n → ∀ R ≥ (0 : ℝ), ∀ ε > (0 : ℝ),
  ∀ᶠ b in late L, ∀ (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0),
    (∀ i, torusFreqNorm (h i) * corrLength L b ≤ R) →
    DifferentiableWithinAt ℝ (quot L h hh) (Set.Ici 0) (b : ℝ) ∧
    ‖pendant L h b • ((clockRate L b)⁻¹ • derivWithin (quot L h hh) (Set.Ici 0) b +
      damping L h b • quot L h hh b) - pairTransform L b h‖ < ε

private abbrev Limit (L n : ℕ) := ∀ R ≥ (0 : ℝ), ∀ ε > (0 : ℝ),
  ∀ᶠ b in late L, ∀ (w : Fin (n + 2) → Freq), (∑ i, w i = 0) →
    (∀ i, ‖w i‖ ≤ R) →
    let h := F19.rescaledTorusFrequency (corrLength L b) ∘ w
    ∃ hh : ∑ i, h i = 0, 0 < corrLength L b ∧
      ‖markedTransform L b h hh - (treeSum w : ℂ)‖ < ε

private abbrev ZeroBound (L : ℕ) (n : ℕ) := ∃ C > (0 : ℝ),
  ∀ᶠ b in late L, ‖markedTransform L b (n := n) 0 (by simp)‖ ≤ C

private theorem treeSum_bound {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 2) → Freq) (hw : ∑ i, w i = 0) :
    ‖(treeSum w : ℂ)‖ ≤ (trivalentTrees n).card := by
  have h := prod_nonneg (fun i (_ : i ∈ univ) => (profile_range (w i)).1.le)
  rw [Complex.norm_real, treeSum_eq hn w hw, Real.norm_of_nonneg
    (mul_nonneg h (interior_bounds w 1).1)]
  exact (mul_le_of_le_one_left (interior_bounds w 1).1
    (prod_le_one₀ (fun i _ => (profile_range (w i)).1.le) fun i _ => (profile_range (w i)).2)).trans
      (interior_bounds w 1).2

private theorem side_limit {L n : ℕ} (ih : ∀ k, 1 ≤ k → k < n → Limit L k)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∀ᶠ b in late L, ∀ (w : Fin (n + 2) → Freq), (∀ i, ‖w i‖ ≤ R) →
      ∀ (I : Finset (Fin (n + 2))) (ha : 2 ≤ I.card) (_ : 2 ≤ Iᶜ.card),
      let hI := le_trans (by decide : 1 ≤ 2) ha
      ‖sideTransform L b (F19.rescaledTorusFrequency (corrLength L b) ∘ w) I hI -
        (treeSum (subTuple I hI w) : ℂ)‖ ≤ δ := by
  have hl : ∀ᶠ b in late L, ∀ k : Fin n, 1 ≤ k.1 → ∀ w : Fin (k.1 + 2) → Freq,
      (hw : ∑ i, w i = 0) → (∀ i, ‖w i‖ ≤ (n + 2) * R) →
      ‖markedTransform L b (F19.rescaledTorusFrequency (corrLength L b) ∘ w)
        (scaledMap_sum w hw) - (treeSum w : ℂ)‖ ≤ δ := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : 1 ≤ k.1
    · filter_upwards [ih k.1 hk k.2 ((n + 2) * R) (by positivity) δ hδ] with b hb _ w hw hwr
      exact (hb w hw hwr).choose_spec.2.le
    · exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [hl] with b hb w hwr I ha hc
  have hcard : I.card + Iᶜ.card = n + 2 := by simp
  have hi := le_trans (by decide : 1 ≤ 2) ha
  have hk : I.card - 1 < n := by omega
  have hk' : 1 ≤ I.card - 1 := by omega
  have hv := hb ⟨I.card - 1, hk⟩ hk' _ (subTuple_sum I hi w)
    (subTuple_norm I hi w hR hwr)
  simpa only [sideTransform, subTuple_frequency] using hv

private abbrev PairLimit (L n : ℕ) :=
  ∀ R ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ b in late L, ∀ (w : Fin (n + 2) → Freq),
    (∑ i, w i = 0) → (∀ i, ‖w i‖ ≤ R) →
    ‖pairTransform L b (F19.rescaledTorusFrequency (corrLength L b) ∘ w) -
      (((∏ i, profilePsi (w i)) * treeForcing w 1 : ℝ) : ℂ)‖ ≤ ε

private theorem pair_approx {L n : ℕ} (ih : ∀ k, 1 ≤ k → k < n → Limit L k)
    (he : ∃ e : Pieces n ≃ MarkedEdges n, ∀ x : Pieces n,
      (e x).2.1.1 = x.1.1 ∧ (e x).1.1 = x.2.1.1 ∪ x.2.2.1.image (Auxiliary788.psi x.1.1)) (hn : 2 ≤ n) :
    PairLimit L n := by
  intro R hR ε hε
  let B : ℝ := ∑ k ∈ range n, (trivalentTrees k).card
  let K : ℝ := (parts n).card
  let δ := min 1 (ε / ((K + 1) * (2 * B + 1)))
  have hB : 0 ≤ B := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hden : 0 < (K + 1) * (2 * B + 1) := mul_pos (by linarith) (by linarith)
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hden)
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hbudget : K * (δ * (2 * B + 1)) ≤ ε := by
    calc
      _ ≤ (K + 1) * (δ * (2 * B + 1)) := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (mul_nonneg hδ.le (by linarith))
      _ = δ * ((K + 1) * (2 * B + 1)) := by ring
      _ ≤ _ := (le_div_iff₀ hden).1 (min_le_right _ _)
  filter_upwards [side_limit ih hR hδ] with b hb w hw hwr
  rw [← forcing_identity hn w hw he, Complex.ofReal_sum, pairTransform, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have ht (I : Finset (Fin (n + 2))) (ha : 2 ≤ I.card) (hc : 2 ≤ Iᶜ.card) :
      ‖(treeSum (subTuple I (le_trans (by decide : 1 ≤ 2) ha) w) : ℂ)‖ ≤ B := by
    have hs : I.card + Iᶜ.card = n + 2 := by simp
    have hk : I.card - 1 < n := by omega
    have hcB : ((trivalentTrees (I.card - 1)).card : ℝ) ≤ B :=
      single_le_sum (s := range n) (f := fun k => ((trivalentTrees k).card : ℝ))
        (fun k _ => Nat.cast_nonneg _) (mem_range.2 hk)
    exact (treeSum_bound (by omega : 1 ≤ I.card - 1) _ (subTuple_sum I _ w)).trans hcB
  calc
    _ ≤ ∑ _I : ↥(parts n), δ * (2 * B + 1) := by
      refine sum_le_sum fun I _ => ?_
      obtain ⟨-, h₁, h₂⟩ := (mem_filter.1 I.2).2
      have h₃ : 2 ≤ I.1ᶜᶜ.card := by simpa only [compl_compl] using h₁
      push_cast
      exact product_error hB hδ.le hδ' (hb w hwr I.1 h₁ h₂) (hb w hwr I.1ᶜ h₂ h₃)
        (ht I.1 h₁ h₂) (ht I.1ᶜ h₂ h₃)
    _ = K * (δ * (2 * B + 1)) := by simp [K]
    _ ≤ ε := hbudget

private theorem late_chart {L : ℕ} (hL : 1 ≤ L) (hr : Rates L) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ t in late L, 0 < corrLength L t ∧ R ≤ Real.pi * corrLength L t := by
  have hk : 0 < R / Real.pi + 1 := by positivity
  filter_upwards [scale_late hL hr hk] with t ht
  exact ⟨hk.trans_le ht, (div_le_iff₀ Real.pi_pos).1 (by linarith) |>.trans_eq (mul_comm _ _)⟩

private theorem initial {L n : ℕ} (hL : 1 ≤ L) (hr : Rates L) (hwins : Windows L)
    (hz : ZeroBound L n) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C > (0 : ℝ), ∀ H ≥ (0 : ℝ), ∀ᶠ t in late L, ∃ s : ℝ≥0,
      s ≤ t ∧ flowTime L s = flowTime L t - H ∧
      ∀ w : Fin (n + 2) → Freq, (∑ i, w i = 0) → (∀ i, ‖w i‖ ≤ R) →
        let h := F19.rescaledTorusFrequency (corrLength L t) ∘ w
        ∃ hh : ∑ i, h i = 0,
          IntervalIntegrable (fun b => damping L h b * clockRate L b) volume (s : ℝ) t ∧
          ‖Real.exp (-(∫ b in (s : ℝ)..(t : ℝ), damping L h b * clockRate L b)) • quot L h hh s‖ ≤
            C * Real.exp (-((n : ℝ) - 1) * H) := by
  obtain ⟨C, hC, hz⟩ := hz
  let p : ℝ := (1 + R ^ 2 / 12)⁻¹ ^ (n + 2)
  have hp : 0 < p := by positivity
  refine ⟨Real.exp 1 * (C / p), by positivity, fun H hH => ?_⟩
  let m := (n : ℝ) - 1
  let δ := 1 / (H + 1)
  have hδ : 0 < δ := by positivity
  filter_upwards [hwins H hH, scale_le hL hr H, late_chart hL hr hR, late_carrier L,
    late_window (hz.and (hr (δ / (n + 2)) (by positivity))) (H := H)] with t ht hscl htchart htcrit hl
  obtain ⟨s, hst, hs⟩ := ht
  refine ⟨s, hst, hs, fun w hw hwr => ?_⟩
  let h := F19.rescaledTorusFrequency (corrLength L t) ∘ w
  let hh : ∑ i, h i = 0 := scaledMap_sum w hw
  have hscl := hscl s hst hs
  have hwin := carrier_interval (L := L) (t := (t : ℝ)) (hscl s le_rfl hst).1.1 (by simpa using htcrit)
  have hst' : (s : ℝ) ≤ t := hst
  have hq := ((Auxiliary929.analytic_flowG L).continuousOn.mul (Auxiliary929.analytic_chi L).continuousOn).mono hwin
  have hq' := hq.intervalIntegrable_of_Icc (μ := volume) hst'
  have ha := ((damping_cont hL h).mono hwin |>.mul hq).intervalIntegrable_of_Icc (μ := volume) hst'
  have hqI : (∫ b in (s : ℝ)..(t : ℝ), clockRate L b) = H := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx =>
      clock_deriv (hwin (by rwa [Set.uIcc_of_le hst'] at hx))) hq', hs]
    ring
  have hlower : (m - δ) * H ≤ ∫ b in (s : ℝ)..(t : ℝ), damping L h b * clockRate L b := by
    rw [← hqI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hst' (hq'.const_mul _) ha fun x hx => ?_
    have hq0 := (clockRate_pos hL (hwin hx)).le
    lift x to ℝ≥0 using s.coe_nonneg.trans hx.1
    have hxT := hs.symm.trans_le (Auxiliary755.flowTime_mono s.coe_nonneg hx.1 (hwin hx).2)
    have huv := (hl x hx.2 hxT).2
    have he := (damping_error L h x).trans_lt
      (mul_lt_mul_of_pos_left huv (by positivity : 0 < (n : ℝ) + 2))
    rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) + 2 ≠ 0)] at he
    exact mul_le_mul_of_nonneg_right (by have := (abs_lt.1 he).1; dsimp [m]; linarith) hq0
  have hδH : δ * H ≤ 1 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith
  have hP := (pendant_bounds L h s hR fun i => by
    simpa only [h, Function.comp_def, Real.toNNReal_coe] using (chart htchart.1 (hscl s le_rfl hst).2 (hwr i) htchart.2).1).1
  have hY := quot_bound (hh := hh) ((ENNReal.coe_le_coe.2 hst).trans_lt htcrit) hp hP (hl s hst hs.ge).1
  refine ⟨hh, ha, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (1 + -m * H) * (C / p) := by
      apply mul_le_mul (Real.exp_le_exp.2 ?_) hY (norm_nonneg _) (Real.exp_nonneg _)
      nlinarith only [hlower, hδH]
    _ = _ := by rw [Real.exp_add]; ring

private theorem induction_step {L n : ℕ} (hL : 1 ≤ L) (hn : 2 ≤ n) (hr : Rates L) (hwins : Windows L)
    (hz : ZeroBound L n) (eqn : Equation L)
    (pairs : PairLimit L n) :
    Limit L n := by
  intro R hR ε hε
  obtain ⟨C, hC, hz⟩ := hz
  let p : ℝ := (1 + R ^ 2 / 12)⁻¹ ^ (n + 2)
  let B := C / p
  let K : ℝ := (trivalentTrees n).card
  let m := (n : ℝ) - 1
  have hp : 0 < p := by positivity
  have hB : 0 < B := div_pos hC hp
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hm : 0 < m := sub_pos.2 (by exact_mod_cast (show 1 < n by omega))
  let A := 2 * (B + K + 1) / ε + 1
  have hA : 1 < A := lt_add_of_pos_left _ (by positivity)
  let H := Real.log A / m
  have hH : 0 ≤ H := div_nonneg (Real.log_nonneg hA.le) hm.le
  have htail : Real.exp (-m * H) * (B + K) < ε / 2 := by
    have hs : -m * H = -Real.log A := by dsimp [H]; field_simp [hm.ne']
    rw [hs, Real.exp_neg, Real.exp_log (zero_lt_one.trans hA), inv_mul_eq_div,
      div_lt_iff₀ (zero_lt_one.trans hA)]
    dsimp [A]
    field_simp
    nlinarith
  let D : ℝ := 2 / p + (n + 2) * B + 2 * m * K
  let δ := ε / (2 * (H + 1) * (D + 1))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbudget : δ * D * H ≤ ε / 2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε.le hH, mul_nonneg hε.le hD,
      mul_nonneg hε.le (mul_nonneg hH hD)]
  filter_upwards [hwins H hH, late_chart hL hr hR, scale_le hL hr H, late_carrier L,
    late_window (hz.and ((hr δ hδ).and ((eqn n (by omega) R hR δ hδ).and (pairs R hR δ hδ))))
      (H := H)] with t ht htchart hscale htc hl w hw hwr
  obtain ⟨s, hst, hs⟩ := ht
  let h := F19.rescaledTorusFrequency (corrLength L t) ∘ w
  let hh : ∑ i, h i = 0 := scaledMap_sum w hw
  let Y := quot L h hh
  let r := fun x => xiSqReal L x / corrLength L t ^ 2
  let X := fun x => (treeInterior w (r x) : ℂ)
  let G := fun x => (treeForcing w (r x) : ℂ)
  let e := fun x => (clockRate L x)⁻¹ • derivWithin Y (Set.Ici 0) x + damping L h x • Y x - G x +
    (m - damping L h x) • Y x - uRate L x • (G x - m • X x)
  have hst' : (s : ℝ) ≤ t := hst
  have hsc := hscale s hst hs
  have hwin := carrier_interval (L := L) (t := (t : ℝ)) (hsc s le_rfl hst).1.1 (by simpa using htc)
  have hY (b : ℝ≥0) (hb : (b : ℝ) ∈ Set.Icc (s : ℝ) t) : ‖Y b‖ ≤ B := by
    have hbt := hs.symm.trans_le (Auxiliary755.flowTime_mono s.coe_nonneg hb.1 (hwin hb).2)
    apply quot_bound ((ENNReal.coe_le_coe.2 hb.2).trans_lt htc) hp _ (hl b hb.2 hbt).1
    exact (pendant_bounds L h b hR fun i => by
      simpa only [h, Function.comp_def, Real.toNNReal_coe] using (chart htchart.1 (hsc b hb.1 hb.2).2 (hwr i) htchart.2).1).1
  have hd (x : ℝ) (hx : x ∈ Set.Icc (s : ℝ) t) :
      HasDerivAt (fun z => Y z - X z) (clockRate L x • (e x - m • (Y x - X x))) x ∧
        ‖e x‖ ≤ δ * D := by
    have hxw := hwin hx
    have hpβ : 0 < corrLength L x.toNNReal := by
      rw [corrLength, Real.coe_toNNReal _ hxw.1.le]
      exact Real.sqrt_pos.2 (xiSq_pos hL hxw)
    have hpos : 0 < r x := div_pos (xiSq_pos hL hxw) (sq_pos_of_pos htchart.1)
    have hdX : HasDerivAt X ((clockRate L x * (1 + uRate L x)) • (G x - m • X x)) x := by
      have hrx := ((xiSq_deriv hL hxw).div_const (corrLength L t ^ 2)).congr_deriv
        (show _ = clockRate L x * (1 + uRate L x) * r x by dsimp [r]; ring)
      refine ((interior_deriv hn w hpos).comp x hrx).ofReal_comp.congr_deriv ?_
      simp only [G, X, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub]
      field_simp [show (↑(r x) : ℂ) ≠ 0 by exact_mod_cast hpos.ne']
      simp only [m, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    lift x to ℝ≥0 using hxw.1.le
    have hbt := hs.symm.trans_le (Auxiliary755.flowTime_mono s.coe_nonneg hx.1 hxw.2)
    obtain ⟨-, huv, heqn, hpair⟩ := hl x hx.2 hbt
    have hchart i := chart htchart.1 (hsc x hx.1 hx.2).2 (hwr i) htchart.2
    obtain ⟨hy, herr⟩ := heqn h hh (fun i => by simpa only [h, Function.comp_def] using (hchart i).1)
    have hdiff : HasDerivAt Y (derivWithin Y (Set.Ici 0) x) x :=
      hy.hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hxw.1)
    have hq0 := (clockRate_pos hL hxw).ne'
    refine ⟨(hdiff.sub hdX).congr_deriv ?_, ?_⟩
    · have he : e x - m • (Y x - X x) =
          (clockRate L x)⁻¹ • derivWithin Y (Set.Ici 0) x - (1 + uRate L x) • (G x - m • X x) := by
        simp only [e, sub_smul, add_smul, one_smul, smul_sub]
        abel
      conv_rhs => rw [he, smul_sub, smul_inv_smul₀ hq0, smul_smul]
    have hρ : Real.sqrt (r x) = corrLength L x / corrLength L t := by
      change Real.sqrt (xiSqReal L x / corrLength L t ^ 2) = _
      rw [Real.sqrt_div (xiSq_pos hL hxw).le, Real.sqrt_sq htchart.1.le]
      rfl
    let v := fun i => Real.sqrt (r x) • w i
    have hv : ∑ i, v i = 0 := by simp [v, ← smul_sum, hw]
    have hvr i : ‖v i‖ ≤ R := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hρ]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one htchart.1).2 (hsc x hx.1 hx.2).2)).trans (hwr i)
    have hvh : F19.rescaledTorusFrequency (corrLength L x) ∘ v = h := by
      funext i
      change F19.rescaledTorusFrequency (corrLength L x) (Real.sqrt (r x) • w i) = _
      rw [hρ]
      exact scale_frequency htchart.1 (by simpa using hpβ) (w i)
    have hprod : ∏ i, profilePsi (v i) = pendant L h x := by
      unfold pendant
      exact prod_congr rfl fun i _ => by simpa [ψ, v, hρ, h, Function.comp_def] using (hchart i).2.symm
    have hG : treeForcing v 1 = treeForcing w (r x) := by
      simp [treeForcing, v, trivalentEdgeFrequency, ← smul_sum]
    have hf := hpair v hv hvr
    rw [hvh, hprod, hG, Complex.ofReal_mul, ← Complex.real_smul] at hf
    let W := (clockRate L x)⁻¹ • derivWithin Y (Set.Ici 0) x + damping L h x • Y x - G x
    have hpP := (pendant_bounds L h x hR fun i => by simpa only [h, Function.comp_def, Real.toNNReal_coe] using (hchart i).1).1
    have hW : ‖W‖ ≤ 2 * δ / p := by
      have hPW : ‖pendant L h x • W‖ ≤ 2 * δ := by
        dsimp only [W]
        rw [smul_sub, ← sub_add_sub_cancel _ (pairTransform L x h)]
        exact (norm_add_le _ _).trans (by linarith only [herr, hf])
      rw [norm_smul, Real.norm_of_nonneg (hp.le.trans hpP)] at hPW
      apply (le_div_iff₀ hp).2
      nlinarith [mul_le_mul_of_nonneg_right hpP (norm_nonneg W)]
    have hdamp := (damping_error L h x).trans (mul_le_mul_of_nonneg_left huv.le (by positivity))
    have hX := interior_bounds w (r x)
    have hG' := forcing_bounds (by omega) w (r x)
    have hmodel : ‖G x - m • X x‖ ≤ 2 * m * K := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hm.le]
      simp only [G, X, Complex.norm_real, Real.norm_of_nonneg hX.1, Real.norm_of_nonneg hG'.1]
      nlinarith [mul_le_mul_of_nonneg_left hX.2 hm.le, hG'.2]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm m]
    have hu : |uRate L x| ≤ δ := by linarith [abs_nonneg (vRate L x)]
    exact (add_le_add (add_le_add hW (mul_le_mul hdamp (hY x hx) (norm_nonneg _) (by positivity)))
      (mul_le_mul hu hmodel (norm_nonneg _) hδ.le)).trans_eq (by dsimp [D]; ring)
  have hfinal := weighted_compare hst' hm.le (fun _ hx => clock_deriv (hwin hx))
    (fun _ hx => (clockRate_pos hL (hwin hx)).le)
    (fun _ hx => Auxiliary755.flowTime_mono (s.coe_nonneg.trans hx.1) hx.2 (by simpa using htc))
    (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2)
  have hXs : ‖X s‖ ≤ K := by
    dsimp only [X]
    rw [Complex.norm_real, Real.norm_of_nonneg (interior_bounds w _).1]
    exact (interior_bounds w _).2
  have hsbound := (norm_sub_le (Y s) (X s)).trans (add_le_add (hY s ⟨le_rfl, hst'⟩) hXs)
  rw [hs, sub_sub_cancel, show m * (flowTime L t - H - flowTime L t) = -m * H by ring] at hfinal
  have hYt : ‖Y t - X t‖ < ε := hfinal.trans_lt (by
    have := mul_le_mul_of_nonneg_left hsbound (Real.exp_nonneg (-m * H))
    linarith)
  have hrt : r t = 1 := by dsimp [r]; rw [← corrLength_sq, div_self (pow_ne_zero _ htchart.1.ne')]
  have hP : pendant L h t = ∏ i, profilePsi (w i) := by
    apply prod_congr rfl
    intro i _
    simpa [ψ, h, Function.comp_def, div_self htchart.1.ne'] using (chart htchart.1 le_rfl (hwr i) htchart.2).2
  have hPt := pendant_bounds L h t hR fun i => by
    simpa only [h, Function.comp_def, Real.toNNReal_coe] using (chart htchart.1 le_rfl (hwr i) htchart.2).1
  refine ⟨hh, htchart.1, ?_⟩
  have hrestore : markedTransform L t h hh - (treeSum w : ℂ) = pendant L h t • (Y t - X t) := by
    dsimp only [X, Y]
    rw [treeSum_eq (by omega) w hw, hrt, smul_sub, Complex.real_smul, Complex.real_smul,
      quot, Real.toNNReal_coe, ← hP, Complex.ofReal_mul]
    field_simp [show (↑(pendant L h t) : ℂ) ≠ 0 by exact_mod_cast (hp.trans_le hPt.1).ne']
  rw [hrestore, norm_smul, Real.norm_of_nonneg (hp.le.trans hPt.1)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hPt.2).trans_lt hYt

theorem marked_transform_tree_limit_by_pendant_induction_of_inputs_v2
    (h_pendant_removed_marked_transform_equation :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, 1 ≤ n → ∀ R ≥ (0 : ℝ),
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β →
        ∀ (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0),
          (∀ i, torusFreqNorm (h i) * corrLength L β ≤ R) →
          let ψ := fun (b : ℝ) i => F22.psiAtFrequency L b.toNNReal (h i)
          let P := fun b => ∏ i, ψ b i
          let Y := fun b : ℝ => markedTransform L b.toNNReal h hh / (P b : ℂ)
          let parts := (univ : Finset (Fin (n + 2))).powerset.filter
            (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)
          let sub := fun (I : Finset (Fin (n + 2))) (hI : 1 ≤ I.card) =>
            let g : Fin (I.card - 1 + 1) → UnitAddTorus (Fin 6) :=
              fun i => h ((I.equivFinOfCardEq (Nat.sub_add_cancel hI).symm).symm i)
            markedTransform L β (Fin.cons (-∑ i, g i) g) (by rw [Fin.sum_univ_succ]; simp)
          let forcing := ∑ I : parts,
            have hp := (mem_filter.mp I.property).2
            sub I.1 (le_trans (by decide : 1 ≤ 2) hp.2.1) *
              sub (I.1)ᶜ (le_trans (by decide : 1 ≤ 2) hp.2.2)
          let damping := (n : ℝ) - 1 + (n : ℝ) * vRate L β -
            uRate L β * ∑ i, (1 - ψ β i)
          0 < flowG L β ∧ 0 < P β ∧
          (∀ i, DifferentiableWithinAt ℝ (fun b => Real.log (ψ b i)) (Set.Ici 0) (β : ℝ) ∧
            timeDeriv L (fun b => Real.log (ψ b i)) β =
              -(1 + uRate L β) * (1 - ψ β i)) ∧
          DifferentiableWithinAt ℝ Y (Set.Ici 0) (β : ℝ) ∧
          ‖P β • ((flowG L β * chiReal L β)⁻¹ • derivWithin Y (Set.Ici 0) (β : ℝ) +
            damping • Y β) - forcing‖ < ε)
    (h_three_mark_pendant_quotient_tends_to_one :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ R ≥ (0 : ℝ),
      (∀ H ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L βt →
          0 < corrLength L βt ∧
          (∀ v ∈ Set.Icc (0 : ℝ) H, ∃ βs : ℝ≥0, βs ≤ βt ∧
            flowTime L βs = flowTime L βt - v ∧
            |corrLength L βs / corrLength L βt - Real.exp (-v / 2)| < ε) ∧
          ∃ βs : ℝ≥0, βs ≤ βt ∧ flowTime L βs = flowTime L βt - H ∧
            ∀ (w : Fin 3 → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
              (∀ i, ‖w i‖ ≤ R) →
              let h := fun i => F19.rescaledTorusFrequency (corrLength L βt) (w i)
              ∃ hh : ∑ i, h i = 0,
                let Y := fun b : ℝ≥0 =>
                  markedTransform L b h hh / ((∏ i, F22.psiAtFrequency L b (h i) : ℝ) : ℂ)
                ‖Y βt - Y βs‖ < ε) ∧
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β → ∀ (w : Fin 3 → EuclideanSpace ℝ (Fin 6)),
          (∑ i, w i = 0) → (∀ i, ‖w i‖ ≤ R) →
          have h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
          ∃ hh : ∑ i, h i = 0, 0 < corrLength L β ∧
            let P : ℂ := ((∏ i, profilePsi (w i) : ℝ) : ℂ)
            ‖markedTransform L β h hh / P - 1‖ < ε ∧ ‖markedTransform L β h hh - P‖ < ε)
    (h_internal_tree_edges_equiv_partition_subtrees :
    ∀ (n : ℕ) (_hn : 2 ≤ n),
    let Blocks := {A : Finset (Fin (n + 1)) // 2 ≤ A.card ∧ A ≠ univ}
    let Pieces := Σ A : Blocks,
      ↥(ShapeCount.hierSet A.1) ×
        ↥(ShapeCount.hierSet (insert none ((A.1)ᶜ.image some)))
    let Edge := Σ T : ↥(trivalentTrees n),
      {A : ↥T.1 // 2 ≤ A.1.card ∧ A.1 ≠ univ}
    ∃ e : Pieces ≃ Edge, ∀ x : Pieces,
      (e x).2.1.1 = x.1.1 ∧
      (e x).1.1 = x.2.1.1 ∪ x.2.2.1.image (fun B =>
        (univ.filter fun i => some i ∈ B) ∪ (if none ∈ B then x.1.1 else ∅)))
    (h_zero_frequency_transforms_bounded_by_damped_recursion :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let b := fun (n : ℕ) (c : ℝ) =>
        (markedTransform L c.toNNReal (n := n) 0 (by simp)).re
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        markedTransform L β (n := 0) 0 (by simp) = 1 ∧
        markedTransform L β (n := 1) 0 (by simp) = 1) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          let parts := (univ : Finset (Fin (n + 2))).powerset.filter
            (fun I => 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card)
          DifferentiableWithinAt ℝ (b n) (Set.Ici 0) (β : ℝ) ∧
          |(n : ℝ) * vRate L β| < ε ∧
          |timeDeriv L (b n) β + ((n : ℝ) - 1 + (n : ℝ) * vRate L β) * b n β -
            ∑ I ∈ parts, b (I.card - 1) β * b (Iᶜ.card - 1) β| < ε) ∧
      ∀ n : ℕ, ∃ t₀ : ℝ, ∃ C > (0 : ℝ), ∀ β : ℝ≥0,
        (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
        ‖markedTransform L β (n := n) 0 (by simp)‖ ≤ C)
    (h_occupation_continuation_and_operator_limit :
    ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
    let M := 4 * Bbar
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
    ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cfixed > (0 : ℝ),
    ∃ Cmom > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
      (∀ T ≥ entryS0 L,
        EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
        ClockStoppedBounds L δ M (entryS0 L) T ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          flowTime L β ∈ Set.Icc (entryS0 L) T →
          flowB L β ≤ M / 2 ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (flowLambda L β)) ∧
      ∀ R ≥ (0 : ℝ), ∀ ε' > (0 : ℝ), ∃ t₀ : ℝ, entryS0 L ≤ t₀ ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          |flowLambda L β| + |uRate L β| + |vRate L β| < ε' ∧
          ∀ θ, torusFreqNorm θ * corrLength L β ≤ R →
            F22.operatorProfileError L β θ < ENNReal.ofReal ε') :
    (∀ n : ℕ, 2 ≤ n → ∀ (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6))
        (T : ↥(trivalentTrees n)),
      let E := T.1.attach.filter fun A => 2 ≤ A.1.card ∧ A.1 ≠ univ
      let m := n - 1
      let p := fun (r : ℝ) (A : ↥T.1) =>
        profilePsi (Real.sqrt r • trivalentEdgeFrequency w T A)
      let f := fun (r : ℝ) => r ^ (m - 1) * (∏ A ∈ E, p r A) * (∑ A ∈ E, p r A)
      E.card = m ∧
      (∀ r > (0 : ℝ), HasDerivAt (fun r => r ^ m * ∏ A ∈ E, p r A) (f r) r) ∧
      IntervalIntegrable f volume 0 1 ∧ (∫ r in (0 : ℝ)..1, f r) = ∏ A ∈ E, p 1 A) ∧
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, 2 ≤ n → ∀ R ≥ (0 : ℝ),
      (∃ C > (0 : ℝ), ∀ H ≥ (0 : ℝ), ∃ t₀ : ℝ,
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L βt →
          ∃ βs : ℝ≥0, βs ≤ βt ∧ flowTime L βs = flowTime L βt - H ∧
            ∀ (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
              (∀ i, ‖w i‖ ≤ R) →
              let h := fun i => F19.rescaledTorusFrequency (corrLength L βt) (w i)
              ∃ hh : ∑ i, h i = 0,
                let ψ := fun (b : ℝ) i => F22.psiAtFrequency L b.toNNReal (h i)
                let a := fun b : ℝ =>
                  ((n : ℝ) - 1 + (n : ℝ) * vRate L b - uRate L b * ∑ i, (1 - ψ b i)) *
                    (flowG L b * chiReal L b)
                let Y := markedTransform L βs h hh / ((∏ i, ψ βs i : ℝ) : ℂ)
                IntervalIntegrable a volume (βs : ℝ) (βt : ℝ) ∧
                ‖Real.exp (-(∫ b in (βs : ℝ)..(βt : ℝ), a b)) • Y‖ ≤
                  C * Real.exp (-((n : ℝ) - 1) * H)) ∧
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β →
          ∀ (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
          (∀ i, ‖w i‖ ≤ R) →
          let h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
          ∃ hh : ∑ i, h i = 0,
            0 < corrLength L β ∧
            ‖markedTransform L β h hh -
              ((∑ T : ↥(trivalentTrees n), ∏ A : ↥T.1,
                profilePsi (trivalentEdgeFrequency w T A) : ℝ) : ℂ)‖ < ε := by
  obtain ⟨L₁, hL₁⟩ := h_pendant_removed_marked_transform_equation
  obtain ⟨L₂, hL₂⟩ := h_three_mark_pendant_quotient_tends_to_one
  obtain ⟨L₃, hL₃⟩ := h_zero_frequency_transforms_bounded_by_damped_recursion
  obtain ⟨c₀, Ce, Cboundary, Cb, CopAbs, -, -, -, -, K, K', hK⟩ :=
    h_occupation_continuation_and_operator_limit 1e-8 2 (by norm_num) le_rfl (by norm_num) 1e-10 (by norm_num) (by norm_num) 0
  obtain ⟨rankMax, -, -, -, γ, ce, -, -, hK⟩ := hK 1 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos one_pos
  obtain ⟨r₁, a₁, r₂, a₂, -, -, -, -, hK⟩ := hK 0 0 0 0 1 le_rfl 0 le_rfl
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow,
    Csplit, Cenv, Chs, Cfixed, -, Cmom, -, L₄, h₄, hL₄⟩ := hK r₁ a₁ r₂ a₂ le_rfl le_rfl le_rfl le_rfl
  refine ⟨tree_calculus, max L₁ (max L₂ (max L₃ L₄)), fun L hL => ?_⟩
  simp only [max_le_iff] at hL
  have hL0 := h₄.trans hL.2.2.2
  have hr : Rates L := by
    intro ε hε
    obtain ⟨T, -, hT⟩ := (hL₄ L hL.2.2.2).2.2.2 0 le_rfl ε hε
    exact late_iff.2 ⟨T, fun b hb ht => by have := (hT b hb ht).1; linarith [abs_nonneg (flowLambda L b)]⟩
  have hw : Windows L := by
    intro H hH
    obtain ⟨T, hT⟩ := (hL₂ L hL.2.1 0 le_rfl).1 H hH 1 one_pos
    exact late_iff.2 ⟨T, fun b hb ht => by obtain ⟨s, hsb, hs, -⟩ := (hT b hb ht).2.2; exact ⟨s, hsb, hs⟩⟩
  have hz (n : ℕ) : ZeroBound L n := by
    obtain ⟨T, C, hC, hT⟩ := (hL₃ L hL.2.2.1).2.2 n
    exact ⟨C, hC, late_iff.2 ⟨T, hT⟩⟩
  have he : Equation L := by
    intro n hn R hR ε hε
    obtain ⟨T, hT⟩ := hL₁ L hL.1 n hn R hR ε hε
    exact late_iff.2 ⟨T, fun b hb ht h hh hf => (hT b hb ht h hh hf).2.2.2⟩
  have hlim (n : ℕ) : 1 ≤ n → Limit L n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases eq_or_lt_of_le hn with h | h
      · subst n
        intro R hR ε hε
        obtain ⟨T, hT⟩ := (hL₂ L hL.2.1 R hR).2 ε hε
        refine late_iff.2 ⟨T, fun b hb ht w hsum hwr => ?_⟩
        obtain ⟨hh, hξ, -, h⟩ := hT b hb ht w hsum hwr
        exact ⟨hh, hξ, by simpa only [treeSum_one w hsum, Function.comp_def] using h⟩
      · exact induction_step hL0 h hr hw (hz n) he
          (pair_approx (fun k hk hkn => ih k hkn hk) (h_internal_tree_edges_equiv_partition_subtrees n h) h)
  intro n hn R hR
  obtain ⟨C, hC, hI⟩ := initial hL0 hr hw (hz n) hR
  refine ⟨⟨C, hC, fun H hH => ?_⟩, fun ε hε => late_iff.1 (hlim n (by omega) R hR ε hε)⟩
  exact late_iff.1 ((hI H hH).mono fun t ht => by
    simpa only [quot, Real.toNNReal_coe, damping, pendant, ψ, clockRate, Function.comp_def] using ht)

end Z6
