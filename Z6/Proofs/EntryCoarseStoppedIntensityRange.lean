module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters

/-!
# Intensity range on the coarse stopped interval

Use intensity as the independent variable. The reciprocal susceptibility has derivative -G, so the
first stopped bound controls the length of the interval.
-/

public section

open Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem entry_gap_small {C : ℝ} (hC : 0 < C) :
    ∀ᶠ L : ℕ in atTop, entryJ L ^ (1 / 100 : ℝ) ≤ min (1 / 2) (C⁻¹ / 4) := by
  have hcount : Tendsto rangeCount atTop atTop :=
    tendsto_atTop_mono (fun L => (Nat.le_mul_of_pos_left L (by norm_num)).trans
      (two_mul_le_rangeCount L)) tendsto_id
  have hj : Tendsto entryJ atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hcount).inv_tendsto_atTop
  exact (hj.rpow_const_nhds_zero (p := 1 / 100) (by norm_num)).eventually
    (ge_mem_nhds (by positivity))

private theorem intensity_of_flowG {L : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (hG : ∀ x ∈ Icc a b, 1 / 2 ≤ flowG L x) :
    b - a ≤ 2 * Real.exp (-flowTime L a) := by
  have hsub (x : ℝ) (hx : x ∈ Icc a b) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt (chiReal L)⁻¹ (-flowG L x) x := by
    have he := flowG_eq_deriv L (ha.trans_le hx.1)
    have hne : deriv (chiReal L) x ≠ 0 := by
      intro hz
      have hg := hG x hx
      rw [he, hz, zero_div] at hg
      norm_num at hg
    rw [he, ← neg_div]
    exact (differentiableAt_of_deriv_ne_zero hne).hasDerivAt.inv (chiReal_pos (hsub x hx)).ne'
  have hc : ContinuousOn (chiReal L)⁻¹ (Icc a b) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hd' : DifferentiableOn ℝ (chiReal L)⁻¹ (interior (Icc a b)) :=
    fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hle (x : ℝ) (hx : x ∈ interior (Icc a b)) : deriv (chiReal L)⁻¹ x ≤ -(1 / 2) := by
    rw [(hd x (interior_subset hx)).deriv]
    exact neg_le_neg (hG x (interior_subset hx))
  have h := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hc hd' hle
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  simp only [Pi.inv_apply] at h
  rw [Real.exp_neg, exp_flowTime (hsub a (left_mem_Icc.mpr hab))]
  linarith only [h, inv_pos.mpr (chiReal_pos hb)]

private theorem stopped_intensity_range {L : ℕ} {a b : ℝ≥0} {T : ℝ}
    (hχ : StrictMonoOn (chiReal L) {x | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L})
    (ha : (a : ℝ≥0∞) < criticalIntensity L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (ha₁ : 1 / 2 ≤ (a : ℝ)) (ha₂ : (a : ℝ) ≤ 1) (haχ : 4 ≤ chiReal L a)
    (ht : flowTime L a ≤ flowTime L b) (hT : flowTime L b ≤ T)
    (hstop : ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
      flowTime L a ≤ flowTime L γ → flowTime L γ ≤ T → 1 / 2 ≤ flowG L γ) :
    a ≤ b ∧ (b : ℝ) - a ≤ 2 * Real.exp (-flowTime L a) ∧ (b : ℝ) ≤ 2 ∧
      1 / 2 ≤ (b : ℝ) ∧ (b : ℝ) ≤ 3 / 2 := by
  let I : Set ℝ := {x | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L}
  have htime : StrictMonoOn (flowTime L) I :=
    Real.strictMonoOn_log.comp hχ (fun _ hx => chiReal_pos hx.2)
  have haI : (a : ℝ) ∈ I := ⟨a.property, by simpa using ha⟩
  have hbI : (b : ℝ) ∈ I := ⟨b.property, by simpa using hb⟩
  have hab := (htime.le_iff_le haI hbI).mp ht
  have hG (x : ℝ) (hx : x ∈ Icc (a : ℝ) (b : ℝ)) : 1 / 2 ≤ flowG L x := by
    have hxI : x ∈ I :=
      ⟨haI.1.trans hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt hbI.2⟩
    have h₁ := htime.monotoneOn haI hxI hx.1
    have h₂ := (htime.monotoneOn hxI hbI hx.2).trans hT
    have hx' : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ hxI.1
    simpa only [hx'] using hstop x.toNNReal hxI.2 (by rwa [hx']) (by rwa [hx'])
  have hlen := intensity_of_flowG (by linarith only [ha₁]) hab hbI.2 hG
  have hsmall : Real.exp (-flowTime L a) ≤ (4 : ℝ)⁻¹ := by
    rw [Real.exp_neg, exp_flowTime haI.2]
    exact (inv_le_inv₀ (chiReal_pos haI.2) (by norm_num)).mpr haχ
  have hupper : (b : ℝ) ≤ 3 / 2 := by linarith only [ha₂, hlen, hsmall]
  exact ⟨NNReal.coe_le_coe.mp hab, hlen, hupper.trans (by norm_num), ha₁.trans hab, hupper⟩

/-- The three stopped bounds hold on the entire interval of integration. -/
theorem entry_coarse_stopped_intensity_range_of_inputs
    (h_entry_coarse_bootstrap_setup :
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
          te ≤ flowTime L β → flowTime L β ≤ T → good β))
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
    (h_chi_bijection :
      ∀ (L : ℕ) (_hL : 1 ≤ L),
      let I : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L}
      StrictMonoOn (chiReal L) I ∧ chiReal L '' I = Set.Ici 1 ∧ flowTime L '' I = Set.Ici 0) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ ε₀ Cstar T : ℝ, 0 < ε₀ → ε₀ ≤ 1 / 2 → 0 < Cstar →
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
      te ≤ T → T ≤ entryS0 L →
      (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L γ → flowTime L γ ≤ T → good γ) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
        βe ≤ β ∧ (β : ℝ) - βe ≤ 2 * Real.exp (-te) ∧ (β : ℝ) ≤ 2 ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 := by
  -- Fix the bootstrap parameters just to obtain subcriticality at entry.
  obtain ⟨εmax, Cg, Cmin, hεmax, _, _, _, hsetup⟩ := h_entry_coarse_bootstrap_setup
  obtain ⟨N, hN, hinit⟩ := hsetup εmax hεmax le_rfl Cmin le_rfl
  -- The walk comparison fixes C before the choice of the uniform cutoff.
  obtain ⟨C, c, radius, hC, _, _, hwalk⟩ := h_entry_initial_walk_comparison
  obtain ⟨M, hM⟩ := eventually_atTop.1 (entry_gap_small (zero_lt_one.trans_le hC))
  refine ⟨max N M, hN.trans (le_max_left _ _), ?_⟩
  intro L hL ε₀ Cstar T _ hε _ βe te J K4 stop₁ stop₂ stop₃ good _ _ hgood β hβ ht hT
  obtain ⟨hNL, hML⟩ := max_le_iff.mp hL
  have hL₁ := hN.trans hNL
  have he : (βe : ℝ≥0∞) < criticalIntensity L := (hinit L hNL).1
  let d := entryJ L ^ (1 / 100 : ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos (entryJ_pos hL₁) _
  have hd₁ : d ≤ 1 / 2 := (le_min_iff.mp (hM L hML)).1
  have hd₂ : d ≤ C⁻¹ / 4 := (le_min_iff.mp (hM L hML)).2
  have heq : (βe : ℝ) = 1 - d := Real.coe_toNNReal _ (by linarith only [hd₁])
  have heχ : 4 ≤ chiReal L βe := by
    have hw := (hwalk.1 L hL₁).2.2.2.2.2.1 βe le_rfl
    refine le_trans ?_ hw.2.2.2.1
    rw [heq, sub_sub_cancel, ← div_eq_mul_inv, le_div_iff₀ hd]
    linarith only [hd₂]
  -- The bijection transports the time interval back to intensities.
  refine stopped_intensity_range (h_chi_bijection L hL₁).1 he hβ
    (by linarith only [heq, hd₁]) (by linarith only [heq, hd]) heχ ht hT ?_
  intro γ hγ hγe hγT
  have hs := (hgood γ hγ hγe hγT).1
  dsimp only [stop₁] at hs
  linarith only [hs, hε, neg_le_abs (flowG L γ - 1), abs_nonneg (flowV L γ - 1),
    abs_nonneg (flowS L γ / entryQJ L - 1)]

end Z6
