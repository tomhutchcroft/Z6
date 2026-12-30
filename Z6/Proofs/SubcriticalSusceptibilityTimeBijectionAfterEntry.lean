module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters

/-!
# Susceptibility time after entry

Conditional on `chi_bijection`: restrict the strictly increasing bijection `t = log χ` to the
subcritical tail `[β₀, β_c)` after entry, where `t β₀ = s₀`.
-/

public section

open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace ComplexConjugate

namespace Z6

theorem subcritical_susceptibility_time_bijection_after_entry_of_inputs
    (h_chi_bijection : ∀ (L : ℕ) (_hL : 1 ≤ L),
      let I : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L}
      StrictMonoOn (chiReal L) I ∧ chiReal L '' I = Set.Ici 1 ∧ flowTime L '' I = Set.Ici 0)
    {L : ℕ} (hL : 1 ≤ L) :
    ∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L ∧
      let I : Set ℝ≥0 := {β | β₀ ≤ β ∧ (β : ℝ≥0∞) < criticalIntensity L}
      let t : ℝ≥0 → ℝ := fun β => flowTime L β
      StrictMonoOn t I ∧ Set.BijOn t I (Set.Ici (entryS0 L)) ∧
      Tendsto (fun β : ℝ≥0 => (β : ℝ≥0∞)) (comap t atTop ⊓ 𝓟 I)
        (𝓝[<] (criticalIntensity L)) := by
  obtain ⟨hmono, himg, htime⟩ := h_chi_bijection L hL
  have hsm : StrictMonoOn (flowTime L) {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} := by
    intro a ha b hb hab
    have h1 := hmono ha hb hab
    have hpa : 0 < chiReal L a := by
      have : chiReal L a ∈ Set.Ici (1 : ℝ) := himg ▸ ⟨a, ha, rfl⟩
      exact lt_of_lt_of_le one_pos this
    exact Real.log_lt_log hpa h1
  have hs0 : entryS0 L ∈ flowTime L '' {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} := by
    rw [htime]; exact sq_nonneg _
  obtain ⟨b, hbI, hb⟩ := hs0
  have hcoe : ∀ β : ℝ≥0, ENNReal.ofReal (β : ℝ) = (β : ℝ≥0∞) := fun β => ENNReal.ofReal_coe_nnreal
  have hbc : ((b.toNNReal : ℝ≥0) : ℝ) = b := Real.coe_toNNReal _ hbI.1
  refine ⟨b.toNNReal, ?_, ?_, ?_⟩
  · refine lt_of_eq_of_lt (hcoe b.toNNReal).symm ?_
    rw [hbc]; exact hbI.2
  · rw [hbc]; exact hb
  intro I t
  have hsub : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      (β : ℝ) ∈ {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} :=
    fun β h => ⟨β.2, by rw [hcoe]; exact h⟩
  have hle : ∀ β ∈ I, b ≤ (β : ℝ) := fun β hβ => by
    have := Real.toNNReal_le_iff_le_coe.1 hβ.1
    exact this
  have hmonoI : StrictMonoOn t I := by
    intro x hx y hy hxy
    exact hsm (hsub x hx.2) (hsub y hy.2) (by exact_mod_cast hxy)
  have hlt : ∀ x ∈ I, ∀ y ∈ I, t x < t y → x < y := fun x hx y hy h =>
    lt_of_not_ge fun hh => absurd (hmonoI.monotoneOn hy hx hh) (not_le.2 h)
  refine ⟨hmonoI, ⟨?_, hmonoI.injOn, ?_⟩, ?_⟩
  · intro x hx
    show entryS0 L ≤ flowTime L x
    rw [← hb]
    exact hsm.monotoneOn hbI (hsub x hx.2) (hle x hx)
  · intro s hs
    have : s ∈ flowTime L '' {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} := by
      rw [htime]; exact le_trans (sq_nonneg _) hs
    obtain ⟨c, hc, hcs⟩ := this
    have hcb : b ≤ c := by
      by_contra h
      push Not at h
      have := hsm hc hbI h
      rw [hcs, hb] at this
      exact absurd hs (not_le.2 this)
    refine ⟨c.toNNReal, ⟨?_, ?_⟩, ?_⟩
    · exact Real.toNNReal_le_toNNReal hcb
    · refine lt_of_eq_of_lt (hcoe _).symm ?_
      rw [Real.coe_toNNReal _ hc.1]; exact hc.2
    · show flowTime L (c.toNNReal : ℝ) = s
      rw [Real.coe_toNNReal _ hc.1]; exact hcs
  · have hI : ∀ᶠ β : ℝ≥0 in comap t atTop ⊓ 𝓟 I, β ∈ I :=
      eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
    have hlt' : ∀ᶠ β : ℝ≥0 in comap t atTop ⊓ 𝓟 I, (β : ℝ≥0∞) < criticalIntensity L :=
      hI.mono fun β h => h.2
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hlt'.mono fun β h => h⟩
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨c, hac, hcc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
      set c' : ℝ≥0 := max c b.toNNReal with hc'
      have hc'I : c' ∈ I := by
        refine ⟨le_max_right _ _, ?_⟩
        rcases le_total c b.toNNReal with h | h
        · rw [hc', max_eq_right h]
          refine lt_of_eq_of_lt (hcoe b.toNNReal).symm ?_
          rw [hbc]; exact hbI.2
        · rw [hc', max_eq_left h]; exact hcc
      have hev : ∀ᶠ β : ℝ≥0 in comap t atTop ⊓ 𝓟 I, t c' < t β := by
        have : ∀ᶠ β : ℝ≥0 in comap t atTop, t c' < t β :=
          tendsto_comap.eventually (eventually_gt_atTop (t c'))
        exact (this.filter_mono inf_le_left)
      filter_upwards [hev, hI] with β h1 h2
      have := hlt c' hc'I β h2 h1
      calc a < c := hac
        _ ≤ c' := by exact_mod_cast le_max_left _ _
        _ < β := by exact_mod_cast this
    · exact hlt'.mono fun β h => lt_trans h ha
