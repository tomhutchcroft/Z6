module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Assembly.ChiBijection
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Assembly.FlowGFlowVBounds
import all Z6.Proofs.EntryCoarseBootstrapSetup
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.EntryStoppedVolumeAndSpatialMomentsAux
import Z6.Proofs.EntryCoarseEarlyRegimeV2Aux

/-!
# Coarse early regime, uniform in the moment orders

The bounds for all moment orders come from the two exponential series of
entry_stopped_volume_and_spatial_moments at orders zero, with one extra threshold.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

private noncomputable abbrev walkEnd (L : ℕ) : ℝ≥0 :=
  (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal

private noncomputable abbrev deviation (L : ℕ) (β : ℝ≥0) : ℝ :=
  |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|

private noncomputable abbrev rates (L : ℕ) (β : ℝ≥0) : ℝ :=
  |gRate L β| + |vRate L β| + |uRate L β|

private noncomputable abbrev squareSup (L : ℕ) (β : ℝ≥0) : ℝ≥0∞ :=
  let τ := twoPoint L β
  let τ2 := τ ⋆ᵣ₊ τ
  ⨆ z, ((fun x => ENNReal.ofReal (interaction L x)) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z

private abbrev good (L : ℕ) (ε Cstar : ℝ) (β : ℝ≥0) : Prop :=
  deviation L β ≤ ε ∧ rates L β ≤ ε ∧
    squareSup L β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)

private theorem walk_time :
    ∃ A : ℝ, 0 < A ∧ ∃ Lw : ℕ, ∀ L ≥ Lw,
      let e := walkEnd L
      (1 / 2 : ℝ≥0) ≤ e ∧ (e : ℝ≥0∞) < criticalIntensity L ∧
      flowTime L e < entryS0 L ∧ flowTime L e ≤ A * entryR L := by
  obtain ⟨C, hC, hwalk⟩ := entry_walk_initial_bounds
  have hC₀ := zero_lt_one.trans_le hC
  have hlogC := Real.log_nonneg hC
  let A := 1 + Real.log C
  have hevt : ∀ᶠ L : ℕ in atTop,
      1 ≤ L ∧ Real.log C < Real.log (rangeCount L) ∧ entryJ L ^ (1 / 100 : ℝ) ≤ 1 / 2 :=
    (eventually_ge_atTop 1).and ((tendsto_log_rangeCount.eventually_gt_atTop _).and
      (Auxiliary521.tendsto_entryJ_rpow.eventually (ge_mem_nhds (by norm_num))))
  obtain ⟨Lw, hLw⟩ := eventually_atTop.1 hevt
  refine ⟨A, by dsimp [A]; linarith, Lw, fun L hL => ?_⟩
  obtain ⟨hL₁, hlarge, hhalf⟩ := hLw L hL
  obtain ⟨he, -, -, -, -, -, hχ, -, -, -, -, -, -, -⟩ := hwalk L hL₁ (walkEnd L) le_rfl
  obtain ⟨-, hlog, hbefore⟩ := Auxiliary513.entry_log hL₁ (Auxiliary521.entryJ_lt_one hL₁) hC₀ hlarge
  have hχ₀ : 0 < chiReal L (walkEnd L) := chiReal_pos (by
    rw [ENNReal.ofReal_coe_nnreal]
    exact he)
  have heq : (walkEnd L : ℝ) = 1 - entryJ L ^ (1 / 100 : ℝ) :=
    Real.coe_toNNReal _ (by linarith)
  have hgap : 0 < 1 - (walkEnd L : ℝ) := by
    rw [heq, sub_sub_cancel]
    exact Real.rpow_pos_of_pos (entryJ_pos hL₁) _
  refine ⟨?_, he, hbefore hχ hχ₀, ?_⟩
  · rw [← NNReal.coe_le_coe, heq]
    push_cast
    linarith
  · calc
      flowTime L (walkEnd L) ≤ Real.log (C * (1 - (walkEnd L : ℝ))⁻¹) :=
        Real.log_le_log hχ₀ hχ
      _ = Real.log C + Real.log ((1 - (walkEnd L : ℝ))⁻¹) :=
        Real.log_mul hC₀.ne' (inv_ne_zero hgap.ne')
      _ ≤ Real.log C * entryR L + entryR L := by
        change 1 + Real.log ((1 - (walkEnd L : ℝ))⁻¹) ≤ entryR L at hlog
        exact add_le_add (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (one_le_entryR hL₁) hlogC) (by linarith only [hlog])
      _ = A * entryR L := by dsimp [A]; ring

private theorem time_strictMono {L : ℕ} (hL : 1 ≤ L) :
    StrictMonoOn (fun b : ℝ≥0 => flowTime L b)
      {b : ℝ≥0 | (b : ℝ≥0∞) < criticalIntensity L} := by
  intro a ha b hb hab
  have ha' : ENNReal.ofReal (a : ℝ) < criticalIntensity L := by
    rw [ENNReal.ofReal_coe_nnreal]; exact ha
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
    rw [ENNReal.ofReal_coe_nnreal]; exact hb
  exact Real.log_lt_log (chiReal_pos ha') ((chi_bijection hL).1
    ⟨a.coe_nonneg, ha'⟩ ⟨b.coe_nonneg, hb'⟩ (NNReal.coe_lt_coe.mpr hab))

-- The infimum rules out violations strictly before s₀. At s₀ the square
-- estimate is pointwise, and the two real-valued stops pass to the left limit.
private theorem good_at_endpoint {L : ℕ} (hL : 1 ≤ L) {ε Cstar : ℝ}
    (he₀ : 0 < walkEnd L) (he : (walkEnd L : ℝ≥0∞) < criticalIntensity L)
    (hes : flowTime L (walkEnd L) < entryS0 L)
    (hclosed : sInf (insert (entryS0 L) {t : ℝ | flowTime L (walkEnd L) ≤ t ∧
      t ≤ entryS0 L ∧ ∃ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L ∧
        flowTime L b = t ∧ ¬ good L ε Cstar b}) = entryS0 L)
    (hsquare : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      flowTime L (walkEnd L) ≤ flowTime L b → flowTime L b ≤ entryS0 L →
      squareSup L b ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L b)) :
    ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      flowTime L (walkEnd L) ≤ flowTime L b → flowTime L b ≤ entryS0 L →
      good L ε Cstar b := by
  let exits := {t : ℝ | flowTime L (walkEnd L) ≤ t ∧ t ≤ entryS0 L ∧
    ∃ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L ∧ flowTime L b = t ∧ ¬ good L ε Cstar b}
  have hlower : BddBelow (insert (entryS0 L) exits) := by
    refine ⟨flowTime L (walkEnd L), ?_⟩
    rintro t (rfl | ht)
    · exact hes.le
    · exact ht.1
  have hbefore (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : flowTime L (walkEnd L) ≤ flowTime L b) (hs : flowTime L b < entryS0 L) :
      good L ε Cstar b := by
    by_contra hbad
    have hexit : flowTime L b ∈ exits := ⟨ht, hs.le, b, hb, rfl, hbad⟩
    have hle := csInf_le hlower (mem_insert_of_mem _ hexit)
    change sInf (insert (entryS0 L) exits) = entryS0 L at hclosed
    exact hs.not_ge (hclosed ▸ hle)
  intro b hb ht hs
  rcases hs.lt_or_eq with hlt | heq
  · exact hbefore b hb ht hlt
  · have hm := time_strictMono hL
    have heb : walkEnd L < b := (hm.lt_iff_lt he hb).mp (hes.trans_eq heq.symm)
    let : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨walkEnd L, heb⟩
    have hG := (flowG_flowV_bounds hL hb).1
    obtain ⟨_, hdev, hrates⟩ := Auxiliary513.flow_cont hL (he₀.trans heb) hb hG
    have hf : ∀ᶠ a in 𝓝[<] b, good L ε Cstar a := by
      filter_upwards [Ico_mem_nhdsLT heb] with a ha
      have ha' := (ENNReal.coe_lt_coe.mpr ha.2).trans hb
      exact hbefore a ha' (hm.monotoneOn he ha' ha.1) ((hm ha' hb ha.2).trans_eq heq)
    exact ⟨le_of_tendsto (hdev.tendsto.mono_left nhdsWithin_le_nhds) (hf.mono fun _ h => h.1),
      le_of_tendsto (hrates.tendsto.mono_left nhdsWithin_le_nhds) (hf.mono fun _ h => h.2.1),
      hsquare b hb ht hs⟩

private theorem scalar_bounds {L : ℕ} {β : ℝ≥0} (h : deviation L β ≤ 1 / 10) :
    1 / 2 ≤ flowG L β ∧ 1 / 2 ≤ flowV L β ∧ flowV L β ≤ 2 ∧
    1 / 2 ≤ flowS L β / entryQJ L ∧ flowS L β / entryQJ L ≤ 2 := by
  have hg : |flowG L β - 1| ≤ 1 / 10 := by
    dsimp [deviation] at h
    linarith [abs_nonneg (flowV L β - 1), abs_nonneg (flowS L β / entryQJ L - 1)]
  have hv : |flowV L β - 1| ≤ 1 / 10 := by
    dsimp [deviation] at h
    linarith [abs_nonneg (flowG L β - 1), abs_nonneg (flowS L β / entryQJ L - 1)]
  have hs : |flowS L β / entryQJ L - 1| ≤ 1 / 10 := by
    dsimp [deviation] at h
    linarith [abs_nonneg (flowG L β - 1), abs_nonneg (flowV L β - 1)]
  obtain ⟨hg, _⟩ := abs_le.mp hg
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem flow_regular {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
    DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β := by
  have hβr := NNReal.coe_pos.mpr hβ₀
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hG, _, hV, _⟩ := flowG_flowV_bounds hL hβ
  have hS := flowS_pos hL hβr hβ'
  exact ⟨hG, hV, hS, (Auxiliary755.differentiableAt_flowTime hβr hβ').differentiableWithinAt,
    ((Auxiliary645.differentiableAt_flowG hβr hβ').log hG.ne').differentiableWithinAt,
    ((Auxiliary645.differentiableAt_flowV hβr hβ').log hV.ne').differentiableWithinAt,
    ((Auxiliary645.differentiableAt_flowS hβr hβ').log hS.ne').differentiableWithinAt⟩

private theorem continuum_pos : 0 < continuumC4 := by
  unfold continuumC4
  exact div_pos (by norm_num) (mul_pos (by norm_num) (pow_pos Real.pi_pos _))

private theorem coupling_bounds {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hl : a ≤ entryJ L * entryQJ L ^ 3) (hu : entryJ L * entryQJ L ^ 3 ≤ A)
    (hdev : deviation L β ≤ 1 / 10) :
    continuumC4 / (32 * A) * entryJ L ≤ flowLambda L β ∧
    flowLambda L β ≤ (32 * continuumC4 / a) * entryJ L := by
  obtain ⟨_, hv₁, hv₂, hs₁, hs₂⟩ := scalar_bounds hdev
  have hj := entryJ_pos hL
  have hq := Auxiliary521.entryQJ_pos hL
  have hs₁ := (le_div_iff₀ hq).mp hs₁
  have hs₂ := (div_le_iff₀ hq).mp hs₂
  have hS : 0 < flowS L β := (mul_pos (by norm_num) hq).trans_le hs₁
  have hlow : a / 8 ≤ entryJ L * flowS L β ^ 3 := calc
    _ ≤ (entryJ L * entryQJ L ^ 3) / 8 := div_le_div_of_nonneg_right hl (by norm_num)
    _ = entryJ L * (1 / 2 * entryQJ L) ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs₁ 3) hj.le
  have hhigh : entryJ L * flowS L β ^ 3 ≤ 8 * A := calc
    _ ≤ entryJ L * (2 * entryQJ L) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS.le hs₂ 3) hj.le
    _ = 8 * (entryJ L * entryQJ L ^ 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by norm_num)
  have hquot : flowLambda L β / entryJ L =
      continuumC4 * flowV L β ^ 2 / (entryJ L * flowS L β ^ 3) := by
    rw [flowLambda, ← mul_div_assoc, div_div, mul_comm (flowS L β ^ 3)]
  have hd := mul_pos hj (pow_pos hS 3)
  constructor
  · rw [← le_div_iff₀ hj, hquot, le_div_iff₀ hd]
    calc
      _ ≤ continuumC4 / (32 * A) * (8 * A) :=
        mul_le_mul_of_nonneg_left hhigh (div_nonneg continuum_pos.le (by positivity))
      _ = continuumC4 * (1 / 2) ^ 2 := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hv₁ 2) continuum_pos.le
  · rw [← div_le_iff₀ hj, hquot, div_le_iff₀ hd]
    calc
      _ ≤ continuumC4 * 2 ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hv₂ 2) continuum_pos.le
      _ = (32 * continuumC4 / a) * (a / 8) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow
        (div_nonneg (mul_nonneg (by norm_num) continuum_pos.le) ha.le)

private theorem radial_moment {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {m : ℕ} {C : ℝ} (hC : 0 < C)
    (hS : 1 / 2 ≤ flowS L β / entryQJ L)
    (hcoord : ∀ i : Fin 6,
      Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * m) * normalizedTwoPoint L β z) ∧
      (∑' z, ((z i : ℤ) : ℝ) ^ (2 * m) * normalizedTwoPoint L β z) /
        ((2 * m).factorial * (entryQJ L * chiReal L β) ^ m) ≤ C) :
    Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
    twoPointMoment L β (2 * m) ≤
      (6 ^ m * (6 * (C * (2 * m).factorial)) * 2 ^ m) * corrLength L β ^ (2 * m) := by
  have hq := Auxiliary521.entryQJ_pos hL
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hscale : entryQJ L * chiReal L β ≤ 2 * corrLength L β ^ 2 := by
    have h := (le_div_iff₀ hq).mp hS
    rw [flowS] at h
    have hh := (le_div_iff₀ hχ).mp h
    rw [corrLength_sq]
    linarith
  have hrad := Auxiliary1319.radial m (normalizedTwoPoint_nonneg L β) fun i => (hcoord i).1
  have hfac : (0 : ℝ) < (2 * m).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨hrad.1, ?_⟩
  calc
    twoPointMoment L β (2 * m) ≤
        6 ^ m * (6 * (C * ((2 * m).factorial * (entryQJ L * chiReal L β) ^ m))) :=
      hrad.2 _ fun i => (div_le_iff₀ (by positivity)).mp (hcoord i).2
    _ = (6 ^ m * (6 * (C * (2 * m).factorial))) * (entryQJ L * chiReal L β) ^ m := by ring
    _ ≤ (6 ^ m * (6 * (C * (2 * m).factorial))) * (2 * corrLength L β ^ 2) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale m) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

theorem entry_coarse_early_regime_v2_of_inputs
    (h_entry_stopped_drift_decay_and_stop_improvement :
    ∃ εmax C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧ 0 < c ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ Cearly K₁ K₂ : ℝ, 0 < Cearly ∧ 0 < K₁ ∧ K₁ < K₂ ∧
    ∀ tolerance > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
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
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
      flowTime L β ≤ T →
      let j := entryJ L
      let R := entryR L
      let drift (b : ℝ) := (|gRate L b| + |vRate L b| + |uRate L b|) * (flowG L b * chiReal L b)
      IntervalIntegrable drift volume (βe : ℝ) (β : ℝ) ∧
      (∫ b in (βe : ℝ)..(β : ℝ), drift b) ≤ tolerance ∧
      stop₁ β < ε₀ ∧ stop₂ β < ε₀ ∧
      |vRate L β| + |uRate L β| ≤
        C * Real.exp (-c * (flowTime L β - te)) * j ^ (1 / 100 : ℝ) + Cearly * j * R ∧
      (te + K₁ * R ≤ flowTime L β →
        let χ := chiReal L β
        let G := flowG L β
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let FV := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - 2 / 3 * vRate L β ^ 2
        let FS := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
        volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
        0 < G ∧ 0 < χ ∧ 0 < m₂ β ∧ 0 < s₂ β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β| + |FV| + |FS| ≤ C * j) ∧
      (te + K₂ * R ≤ flowTime L β → stop₂ β ≤ C * j))
    (h_entry_stopped_variance_bounds_before_and_after_transient :
    ∃ εmax C : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ Cearly K : ℝ, 0 < Cearly ∧ 0 < K ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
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
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
      flowTime L β ≤ T →
      let j := entryJ L
      let R := entryR L
      let τ := twoPoint L β
      let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z
      let A := ⨆ θ, markVariance L β θ
      H ≤ ENNReal.ofReal (Cearly * j * (1 + flowTime L β)) ∧
      A ≤ ENNReal.ofReal (Cearly * j ^ 2 * R ^ 2) ∧
      eta2 L β ≤ ENNReal.ofReal (Cearly * j ^ 2 * R ^ 4) ∧
      (te + K * R ≤ flowTime L β →
        A + eta1 L β ≤ ENNReal.ofReal (C * j ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * j ^ 2 * R ^ 2)))
    (h_entry_stopped_volume_and_spatial_moments :
    ∃ εmax C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧ 0 < c ∧
    ∀ m k : ℕ, ∃ Cmk > (0 : ℝ),
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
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
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
      flowTime L β ≤ T →
      let j := entryJ L
      let scale := entryQJ L * chiReal L β
      let μ := normalizedTwoPoint L β
      let Z := normalizedVolume L β
      let N4 (b : ℝ) := twoPointMoment L b.toNNReal 4 / (entryQJ L * chiReal L b) ^ 2
      let U (i : Fin 6) (n : ℕ) (b : ℝ) :=
        (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * normalizedTwoPoint L b.toNNReal z) /
          ((2 * n).factorial * (entryQJ L * chiReal L b) ^ n)
      let Ji (i : Fin 6) (n : ℕ) :=
        (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) /
          ((2 * n).factorial * scale ^ n)
      let spatial := finLift fun A : Finset (Fin 6 → ℤ) =>
        ((A.card : ℝ) ^ 2 * corrLength L β ^ (2 * m))⁻¹ *
          ∑ x ∈ A, ∑ y ∈ A, ‖latticeEuclid (x - y)‖ ^ (2 * m)
      0 < j ∧ 0 < scale ∧ 0 < zetaReal L β ∧ 0 < corrLength L β ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * μ z) ∧
      twoPointMoment L β 4 ≤ C * scale ^ 2 ∧
      DifferentiableWithinAt ℝ N4 (Set.Ici 0) β ∧
      timeDeriv L N4 β + (3 - 2 / flowG L β) * N4 β ≤ C ∧
      (∀ i : Fin 6,
        Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * m) * μ z) ∧
        U i m β ≤ Cmk ∧
        (1 ≤ m →
          U i m 0 = 0 ∧
          (∀ n ≤ m, Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * μ z) ∧
            Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) ∧ Ji i n ≤ C ^ n) ∧
          DifferentiableWithinAt ℝ (U i m) (Set.Ici 0) β ∧
          timeDeriv L (U i m) β + ((m : ℝ) + 1 - 2 / flowG L β) * U i m β ≤
            (flowG L β)⁻¹ * ∑ h ∈ Finset.range m, ∑ l ∈ Finset.range m,
              if h + l ≤ m then Ji i (m - h - l) * U i h β * U i l β else 0)) ∧
      (∑' z, ENNReal.ofReal (Real.exp (c * ‖latticeEuclid z‖ / Real.sqrt scale) * μ z)) ≤
        ENNReal.ofReal C ∧
      volumeBiased L β (fun A => ENNReal.ofReal (Real.exp (c * Z A))) ≤ ENNReal.ofReal C ∧
      (1 ≤ k → volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmk) ∧
      volumeBiased L β (fun A => ENNReal.ofReal (Z A ^ k * spatial A)) ≤ ENNReal.ofReal Cmk)
    (h_entry_stopped_fourier_envelope_from_logistic :
    ∃ εmax ρ C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < ρ ∧ 0 < C ∧ 0 < c ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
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
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let E (b : ℝ≥0) :=
        let τ := twoPoint L b
        let τ2 := τ ⋆ᵣ₊ τ
        let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z
        let U := stop₃ b / susceptibility L b
        (flowG L b)⁻¹ - 1 + (H + 2 * U).toReal / flowG L b
      let βstar : ℝ≥0 := 1 / 2
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → βstar ≤ β → flowTime L β ≤ T →
        ∀ θ,
          let reciprocal (b : ℝ) := (phi L b.toNNReal θ)⁻¹
          0 < phi L β θ ∧ 0 ≤ d θ ∧ phi L β θ ≤ C / (1 + chiReal L β * d θ) ∧
          DifferentiableWithinAt ℝ reciprocal (Set.Ici 0) β ∧
          (1 - E β) * reciprocal β - 1 ≤ timeDeriv L reciprocal β ∧
          (∀ b ∈ Set.Icc βstar β,
            (if ρ ≤ chiReal L βstar * d θ then b = βstar else
              chiReal L b * d θ = ρ ∧ ∀ a ∈ Set.Ico βstar b, chiReal L a * d θ < ρ) →
            let pull (a : ℝ) := E a.toNNReal * (flowG L a * chiReal L a)
            let A := ∫ a in (b : ℝ)..(β : ℝ), pull a
            let z (a : ℝ≥0) := (phi L a θ)⁻¹
            IntervalIntegrable pull volume (b : ℝ) (β : ℝ) ∧
            c * ρ ≤ z b - Real.exp A ∧
            Real.exp (flowTime L β - flowTime L b - A) * (z b - Real.exp A) ≤ z β))
    (h_entry_coarse_square_stop_closes :
    ∃ εmax Cenv C : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < Cenv ∧ 0 < C ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 2 * C < Cstar →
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
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let exits : Set ℝ := {t | te ≤ t ∧ t ≤ entryS0 L ∧
        ∃ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L ∧ flowTime L b = t ∧ ¬ good b}
      let T := sInf (insert (entryS0 L) exits)
      T = entryS0 L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
        flowTime L β ≤ entryS0 L →
        let j := entryJ L
        let χ := chiReal L β
        let f (θ : UnitAddTorus (Fin 6)) := ‖Jhat θ‖ / (1 + χ * d θ) ^ 4
        Integrable f ∧
        stop₃ β ≤ ENNReal.ofReal (Cenv * χ ^ 4 * ∫ θ, f θ) ∧
        Cenv * χ ^ 4 * (∫ θ, f θ) ≤ C * j * χ + C * j * entryR L ^ 6 ∧
        stop₃ β < ENNReal.ofReal (Cstar * j * χ))
    (h_entry_coarse_energy_and_smoothed_weak_norm :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let τ4 := τ2 ⋆ᵣ₊ τ2
      let μ := fun z => ENNReal.ofReal (normalizedTwoPoint L β z)
      let K := fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)
      let ξ := corrLength L β
      let χ := chiReal L β
      0 < flowV L β ∧ 0 < ξ ∧ 0 < χ ∧ τ4 0 < ⊤ ∧
      (∀ z, ENNReal.ofReal (markedKernel L β z) ≤ ENNReal.ofReal ((flowV L β)⁻¹) * (μ ⋆ᵣ₊ μ) z) ∧
      (∀ z, τ4 z ≤ (if z = 0 then 1 else 0) + 4 * (β : ℝ≥0∞) * (J ⋆ᵣ₊ τ4) z) ∧
      markedSquareIntegral L β ≤ C * ξ ^ 6 / χ ^ 4 * (τ4 0).toReal ∧
      C * ξ ^ 6 / χ ^ 4 * (τ4 0).toReal ≤ C ^ 2 * (1 + (entryJ L * χ)⁻¹) ∧
      ∀ ℓ > (0 : ℝ), ENNReal.ofReal (ξ ^ (-6 : ℤ)) *
        Measure.count {z | ℓ < ξ ^ 6 * K z} ≤ ENNReal.ofReal (C * ℓ ^ (-(3 / 2) : ℝ))) :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)) ∧
    (∃ Kvol Kmom : ℕ → ℝ, ∃ L₁ : ℕ, L₀ ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        (∀ k : ℕ, 1 ≤ k → volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Kvol k) ∧
        (∀ q : ℕ, Summable (fun z => ‖latticeEuclid z‖ ^ (2 * q) * normalizedTwoPoint L β z) ∧
          twoPointMoment L β (2 * q) ≤ Kmom q * corrLength L β ^ (2 * q))) := by
  obtain ⟨εd, Cd, _, hεd₀, hεd₁, _, _, hdrift⟩ :=
    h_entry_stopped_drift_decay_and_stop_improvement
  obtain ⟨εv, Cv, hεv₀, _, _, hvariance⟩ :=
    h_entry_stopped_variance_bounds_before_and_after_transient
  obtain ⟨εm, Cm0, cm0, hεm₀, _, hCm0, hcm0, hmoments⟩ :=
    h_entry_stopped_volume_and_spatial_moments
  obtain ⟨εf, _, Cf, _, hεf₀, _, _, _, _, hfourier⟩ :=
    h_entry_stopped_fourier_envelope_from_logistic
  obtain ⟨εs, _, Cs, hεs₀, _, _, hCs, hsquare⟩ := h_entry_coarse_square_stop_closes
  obtain ⟨CbE, CE, hCbE, hCE, LE, _, henergy⟩ := h_entry_coarse_energy_and_smoothed_weak_norm
  obtain ⟨_, aQ, AQ, haQ, hAQ, hQ⟩ := entry_parameters
  obtain ⟨A, _, Lw, hwalk⟩ := walk_time
  let ε₀ := min εd (min εv (min εm (min εf εs)))
  have hε₀ : 0 < ε₀ := lt_min hεd₀ (lt_min hεv₀ (lt_min hεm₀ (lt_min hεf₀ hεs₀)))
  have hεd : ε₀ ≤ εd := min_le_left _ _
  have hεv : ε₀ ≤ εv := (min_le_right _ _).trans (min_le_left _ _)
  have hεm : ε₀ ≤ εm := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεf : ε₀ ≤ εf := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hεs : ε₀ ≤ εs := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  let Cstar := 2 * Cs + 1
  have hstar : 2 * Cs < Cstar := by dsimp [Cstar]; linarith
  have hstar₀ : 0 < Cstar := (by positivity : 0 < 2 * Cs).trans hstar
  obtain ⟨_, K₁, K₂, _, hK₁, hK₁₂, hdrift⟩ := hdrift ε₀ Cstar hε₀ hεd hstar₀
  obtain ⟨Ld, _, hdrift⟩ := hdrift 1 one_pos
  obtain ⟨_, K, _, hK, Lv, _, hvariance⟩ := hvariance ε₀ Cstar hε₀ hεv hstar₀
  obtain ⟨Lf, _, hfourier⟩ := hfourier ε₀ Cstar hε₀ hεf hstar₀
  have hstops (ε : ℝ) (hε : 0 < ε) (hεs' : ε ≤ εs) :
      ∃ Ls : ℕ, ∀ L : ℕ, Ls ≤ L → Lw ≤ L → 1 ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          flowTime L (walkEnd L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          good L ε Cstar β := by
    obtain ⟨Ls, _, hstop⟩ := hsquare ε Cstar hε hεs' hstar
    refine ⟨Ls, fun L hLs hLw hL₁ => ?_⟩
    obtain ⟨hehalf, he, hes, _⟩ := hwalk L hLw
    obtain ⟨hexit, hsq⟩ := hstop L hLs
    exact good_at_endpoint hL₁ ((by norm_num : (0 : ℝ≥0) < 1 / 2).trans_le hehalf) he hes
      hexit fun b hb ht hs => (hsq b hb ht hs).2.2.2.le
  obtain ⟨Ls, hstopped⟩ := hstops ε₀ hε₀ hεs
  let L₀ := max 1 (max Lw (max Ls (max LE (max Ld (max Lv Lf)))))
  have thresholds {L : ℕ} (hL : L₀ ≤ L) :
      1 ≤ L ∧ Lw ≤ L ∧ Ls ≤ L ∧ LE ≤ L ∧ Ld ≤ L ∧ Lv ≤ L ∧ Lf ≤ L := by
    simpa only [L₀, max_le_iff] using hL
  let Cb := max CbE (A + (K₂ + K))
  let Clambda := 32 * continuumC4 / aQ
  let C := max CE (max Cd (max Cv (max Cf (max Clambda Cstar))))
  let c := continuumC4 / (32 * AQ)
  have hCE' : CE ≤ C := le_max_left _ _
  have hCd' : Cd ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCv' : Cv ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCf' : Cf ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hClambda' : Clambda ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hCstar' : Cstar ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hK₂ := hK₁.trans hK₁₂
  have past_transient {L : ℕ} (hL₁ : 1 ≤ L) (hLw : Lw ≤ L) {β : ℝ≥0}
      (ht : Cb * entryR L ≤ flowTime L β) {k : ℝ} (hk : k ≤ K₂ + K) :
      flowTime L (walkEnd L) + k * entryR L ≤ flowTime L β := by
    have hR := zero_le_one.trans (one_le_entryR hL₁)
    calc
      _ ≤ A * entryR L + k * entryR L := add_le_add (hwalk L hLw).2.2.2 le_rfl
      _ = (A + k) * entryR L := by ring
      _ ≤ Cb * entryR L := mul_le_mul_of_nonneg_right
        ((add_le_add le_rfl hk).trans (le_max_right _ _)) hR
      _ ≤ _ := ht
  have after_walk {L : ℕ} (hL₁ : 1 ≤ L) (hLw : Lw ≤ L) {β : ℝ≥0}
      (ht : Cb * entryR L ≤ flowTime L β) :
      flowTime L (walkEnd L) ≤ flowTime L β := by
    simpa only [zero_mul, add_zero] using past_transient hL₁ hLw ht
      (k := 0) (add_nonneg hK₂.le hK.le)
  have hL₀ : 1 ≤ L₀ := le_max_left _ _
  refine ⟨Cb, C, c, hCbE.trans_le (le_max_left _ _), hCE.trans_le hCE',
    div_pos continuum_pos (mul_pos (by norm_num) hAQ), L₀, hL₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨hL₁, hLw, hLs, hLE, hLd, hLv, hLf⟩ := thresholds hL
    obtain ⟨hehalf, he, hes, _⟩ := hwalk L hLw
    have hg := hstopped L hLs hLw hL₁
    have hεsmall := hεd.trans hεd₁
    have hwindow {β : ℝ≥0} (ht : Cb * entryR L ≤ flowTime L β) :
        CbE * entryR L ≤ flowTime L β :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (one_le_entryR hL₁))).trans ht
    obtain ⟨henergy, hweak, _⟩ := henergy L hLE
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro β hb ht hs
      exact (scalar_bounds ((hg β hb (after_walk hL₁ hLw ht) hs).1.trans hεsmall)).1
    · intro β hb ht hs
      obtain ⟨hi, hbound⟩ := henergy β hb (hwindow ht) hs
      exact ⟨hi, hbound.trans hCE'⟩
    · intro β hb ht hs
      exact (hweak β hb (hwindow ht) hs).trans (ENNReal.ofReal_le_ofReal hCE')
    · intro β hb ht hs
      have hj := (entryJ_pos hL₁).le
      have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
      have hte := after_walk hL₁ hLw ht
      have heβ := (time_strictMono hL₁).le_iff_le he hb |>.mp hte
      have hhalf := hehalf.trans heβ
      have hβ₀ := (by norm_num : (0 : ℝ≥0) < 1 / 2).trans_le hhalf
      obtain ⟨hG, hV, hS, hdt, hdg, hdv, hds⟩ := flow_regular hL₁ hβ₀ hb
      have hdev := (hg β hb hte hs).1.trans hεsmall
      obtain ⟨hclambda, hlambda⟩ := coupling_bounds hL₁ haQ hAQ (hQ L hL₁).2.2.1
        (hQ L hL₁).2.2.2 hdev
      have hrate := (hdrift L hLd (entryS0 L) hes.le le_rfl hg β hb hte hs).2.2.2.2.2.2
        (past_transient hL₁ hLw ht (le_add_of_nonneg_right hK.le))
      obtain ⟨hη₁, hη₂⟩ := (hvariance L hLv (entryS0 L) hes.le le_rfl hg β hb hte hs).2.2.2
        (past_transient hL₁ hLw ht (le_add_of_nonneg_left hK₂.le))
      have hf := hfourier L hLf (entryS0 L) hes.le le_rfl hg β hb hhalf hs
      refine ⟨hG, hV, hS, hdt, hdg, hdv, hds, hclambda,
        hlambda.trans (mul_le_mul_of_nonneg_right hClambda' hj),
        hrate.trans (mul_le_mul_of_nonneg_right hCd' hj), ?_, ?_, ?_, ?_⟩
      · rw [add_comm]
        exact hη₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCv' (sq_nonneg _)))
      · exact hη₂.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCv' (sq_nonneg _)) (sq_nonneg _)))
      · intro θ
        have hd := (hf θ).2.1
        exact (hf θ).2.2.1.trans
          (div_le_div_of_nonneg_right hCf' (by positivity))
      · exact (hg β hb hte hs).2.2.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCstar' hj) hχ.le))
  · intro ε hε
    obtain ⟨Ls', hg⟩ := hstops (min ε₀ ε) (lt_min hε₀ hε) ((min_le_left _ _).trans hεs)
    refine ⟨max L₀ Ls', le_max_left _ _, fun L hL β hb ht hs => ?_⟩
    obtain ⟨hL, hLs'⟩ := max_le_iff.mp hL
    obtain ⟨hL₁, hLw, _⟩ := thresholds hL
    exact (hg L hLs' hLw hL₁ β hb (after_walk hL₁ hLw ht) hs).1.trans (min_le_right _ _)
  · intro k hk
    obtain ⟨Ck, hCk, hm⟩ := hmoments 0 k
    obtain ⟨Lk, _, hm⟩ := hm ε₀ Cstar hε₀ hεm hstar₀
    refine ⟨Ck, hCk, max L₀ Lk, le_max_left _ _, fun L hL β hb ht hs => ?_⟩
    obtain ⟨hL, hLk⟩ := max_le_iff.mp hL
    obtain ⟨hL₁, hLw, hLs, _⟩ := thresholds hL
    have hg := hstopped L hLs hLw hL₁
    have hte := after_walk hL₁ hLw ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv, _⟩ :=
      hm L hLk (entryS0 L) (hte.trans hs) le_rfl hg β hb hte hs
    exact hv hk
  · intro m
    obtain ⟨Cmk, hCmk, hm⟩ := hmoments m 1
    obtain ⟨Lm, _, hm⟩ := hm ε₀ Cstar hε₀ hεm hstar₀
    let Cm : ℝ := 6 ^ m * (6 * (Cmk * (2 * m).factorial)) * 2 ^ m
    refine ⟨Cm, by dsimp [Cm]; positivity, max L₀ Lm, le_max_left _ _, fun L hL β hb ht hs => ?_⟩
    obtain ⟨hL, hLm⟩ := max_le_iff.mp hL
    obtain ⟨hL₁, hLw, hLs, _⟩ := thresholds hL
    have hg := hstopped L hLs hLw hL₁
    have hte := after_walk hL₁ hLw ht
    have hS := (scalar_bounds ((hg β hb hte hs).1.trans (hεd.trans hεd₁))).2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, hc, _⟩ :=
      hm L hLm (entryS0 L) (hte.trans hs) le_rfl hg β hb hte hs
    exact radial_moment hL₁ hb hCmk hS fun i => by
      obtain ⟨hi, hui, _⟩ := hc i
      exact ⟨hi, by simpa only [Real.toNNReal_coe] using hui⟩
  · 
    obtain ⟨_, _, hm⟩ := hmoments 0 0
    obtain ⟨L₀₀, _, hm⟩ := hm ε₀ Cstar hε₀ hεm hstar₀
    refine ⟨fun k => Cm0 * ((k - 1).factorial : ℝ) / cm0 ^ (k - 1),
      fun q => Cm0 * ((2 * q).factorial : ℝ) / cm0 ^ (2 * q) * 2 ^ q,
      max L₀ L₀₀, le_max_left _ _, fun L hL β hb ht hs => ?_⟩
    obtain ⟨hL, hL₀₀⟩ := max_le_iff.mp hL
    obtain ⟨hL₁, hLw, hLs, _⟩ := thresholds hL
    have hg := hstopped L hLs hLw hL₁
    have hte := after_walk hL₁ hLw ht
    have hS := (scalar_bounds ((hg β hb hte hs).1.trans (hεd.trans hεd₁))).2.2.2.1
    obtain ⟨_, _, hζ, _, _, _, _, _, _, hsp, hvol, _⟩ :=
      hm L hL₀₀ (entryS0 L) (hte.trans hs) le_rfl hg β hb hte hs
    exact ⟨fun k hk => Auxiliary2482.volume_orders hb hcm0 hCm0 hζ hvol k hk,
      fun q => Auxiliary2482.spatial_orders hL₁ hb hcm0 hCm0 hS hsp q⟩

end Z6

end
