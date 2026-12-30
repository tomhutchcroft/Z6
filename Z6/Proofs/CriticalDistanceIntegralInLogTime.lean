module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Model.CriticalFinite
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Distance to criticality as a time integral

Conditional on the susceptibility-time bijection after entry. The inverse intensity `b` of the
log-susceptibility time is built from that bijection (for `s ≥ s₀`) and the intermediate value
theorem (for `s < s₀`); its derivative is `e^(-s)/G`, and the distance to criticality is the
improper integral of the derivative.
-/

public section

open Filter MeasureTheory UnitAddTorus Asymptotics
open scoped DiscreteConvolution NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace Z6

namespace Auxiliary745

theorem mem_iff {L : ℕ} (hfin : criticalIntensity L ≠ ⊤) {x : ℝ} :
    x ∈ Set.Ico 0 (criticalIntensity L).toReal ↔ 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L :=
  and_congr_right fun hx => (ENNReal.ofReal_lt_iff_lt_toReal hx hfin).symm

theorem chi_deriv {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ENNReal.ofReal x < criticalIntensity L) :
    0 < flowG L x ∧ HasDerivWithinAt (chiReal L) (flowG L x * chiReal L x ^ 2) (Set.Ici 0) x := by
  have hg : 0 < flowG L x := by
    have h := Auxiliary243.flowG_pos hL (β := x.toNNReal) hx
    rwa [Real.coe_toNNReal _ hx0] at h
  refine ⟨hg, ?_⟩
  have hχ := chiReal_pos hx
  have hd : derivWithin (chiReal L) (Set.Ici 0) x ≠ 0 := fun he => by simp [flowG, he] at hg
  convert (differentiableWithinAt_of_derivWithin_ne_zero hd).hasDerivWithinAt using 1
  unfold flowG
  field_simp

theorem chi_strictMonoOn {L : ℕ} (hL : 1 ≤ L) :
    StrictMonoOn (chiReal L) (Set.Ico 0 (criticalIntensity L).toReal) ∧
    ContinuousOn (chiReal L) (Set.Ico 0 (criticalIntensity L).toReal) := by
  have hfin := (criticalIntensity_lt_top L hL).ne
  have hd : ∀ x ∈ Set.Ico 0 (criticalIntensity L).toReal,
      HasDerivWithinAt (chiReal L) (flowG L x * chiReal L x ^ 2)
        (Set.Ico 0 (criticalIntensity L).toReal) x ∧ 0 < flowG L x * chiReal L x ^ 2 := by
    intro x hx
    have hx' := (mem_iff hfin).1 hx
    obtain ⟨hg, hd⟩ := chi_deriv hL hx'.1 hx'.2
    exact ⟨hd.mono (fun _ hy => hy.1), mul_pos hg (sq_pos_of_pos (chiReal_pos hx'.2))⟩
  have hcont : ContinuousOn (chiReal L) (Set.Ico 0 (criticalIntensity L).toReal) :=
    fun x hx => (hd x hx).1.continuousWithinAt
  exact ⟨strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico _ _) hcont
    (fun x hx => ((hd x (interior_subset hx)).1).mono interior_subset)
    (fun x hx => (hd x (interior_subset hx)).2), hcont⟩

theorem flowTime_strictMonoOn {L : ℕ} (hL : 1 ≤ L) :
    StrictMonoOn (flowTime L) (Set.Ico 0 (criticalIntensity L).toReal) ∧
    ContinuousOn (flowTime L) (Set.Ico 0 (criticalIntensity L).toReal) := by
  have hfin := (criticalIntensity_lt_top L hL).ne
  obtain ⟨hm, hc⟩ := chi_strictMonoOn hL
  refine ⟨fun a ha c hc' hac => Real.log_lt_log (chiReal_pos ((mem_iff hfin).1 ha).2)
    (hm ha hc' hac), hc.log fun x hx => (chiReal_pos ((mem_iff hfin).1 hx).2).ne'⟩

theorem flowTime_zero (L : ℕ) : flowTime L 0 = 0 := by
  simp [flowTime, chiReal, Z6.Bridge.susceptibility_eq_chi,
    PercLib.Percolation.Bond.chi_intensity_zero]

theorem coe_mem {L : ℕ} (hL : 1 ≤ L) {x : ℝ≥0} (hx : (x : ℝ≥0∞) < criticalIntensity L) :
    (x : ℝ) ∈ Set.Ico 0 (criticalIntensity L).toReal :=
  (mem_iff (criticalIntensity_lt_top L hL).ne).2 ⟨x.2, by rwa [ENNReal.ofReal_coe_nnreal]⟩

/-- Surjectivity of the time onto `[0, ∞)` from the bijection after entry and the intermediate
value theorem below `β₀`. -/
theorem exists_preimage {L : ℕ} (hL : 1 ≤ L) (β₀ : ℝ≥0) (hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L)
    (hs0 : flowTime L β₀ = entryS0 L)
    (hsurj : ∀ s : ℝ, entryS0 L ≤ s → ∃ x : ℝ≥0, β₀ ≤ x ∧ (x : ℝ≥0∞) < criticalIntensity L ∧
      flowTime L x = s) (s : ℝ≥0) :
    ∃ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L ∧ flowTime L x = s := by
  by_cases hs : entryS0 L ≤ (s : ℝ)
  · obtain ⟨x, -, hx, hxs⟩ := hsurj s hs
    exact ⟨x, hx, hxs⟩
  · rw [not_le] at hs
    have hfin := (criticalIntensity_lt_top L hL).ne
    obtain ⟨hm, hc⟩ := flowTime_strictMonoOn hL
    have hmem := coe_mem hL hβ₀
    have hsub : Set.Icc (0 : ℝ) β₀ ⊆ Set.Ico 0 (criticalIntensity L).toReal :=
      fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hmem.2⟩
    have hivt := intermediate_value_Icc (β₀.2) (hc.mono hsub)
    have hmem' : (s : ℝ) ∈ Set.Icc (flowTime L 0) (flowTime L β₀) := by
      rw [flowTime_zero, hs0]
      exact ⟨s.2, hs.le⟩
    obtain ⟨x, hx, hxs⟩ := hivt hmem'
    refine ⟨x.toNNReal, ?_, ?_⟩
    · have hx' := (mem_iff hfin).1 (hsub hx)
      exact hx'.2
    · rw [Real.coe_toNNReal _ hx.1]
      exact hxs

theorem core {L : ℕ} (hL : 1 ≤ L) (b : ℝ≥0 → ℝ≥0)
    (hb : ∀ s : ℝ≥0, (b s : ℝ≥0∞) < criticalIntensity L ∧ flowTime L (b s) = s) :
    let β (s : ℝ) : ℝ := (b s.toNNReal : ℝ)
    (∀ s : ℝ, 0 < flowG L (β s)) ∧
    (∀ t : ℝ, 0 < t → HasDerivAt β (Real.exp (-t) / flowG L (β t)) t) ∧
    Tendsto β atTop (𝓝 (criticalIntensity L).toReal) := by
  intro β
  obtain ⟨hFm, -⟩ := flowTime_strictMonoOn hL
  have hmem : ∀ s, β s ∈ Set.Ico 0 (criticalIntensity L).toReal :=
    fun s => coe_mem hL (hb _).1
  have hFβ : ∀ s : ℝ, 0 ≤ s → flowTime L (β s) = s := by
    intro s hs
    have h := (hb s.toNNReal).2
    rw [h]
    exact Real.coe_toNNReal _ hs
  have hbmono : StrictMono b := by
    intro s s' h
    by_contra hle
    rw [not_lt] at hle
    have h1 := hFm.monotoneOn (coe_mem hL (hb s').1) (coe_mem hL (hb s).1) (NNReal.coe_le_coe.2 hle)
    rw [(hb s').2, (hb s).2] at h1
    exact absurd (NNReal.coe_lt_coe.2 h) (not_lt.2 h1)
  have hmono : Monotone β := fun s s' h =>
    NNReal.coe_le_coe.2 (hbmono.monotone (Real.toNNReal_le_toNNReal h))
  have hlt : ∀ a c : ℝ, 0 ≤ a → a < c → β a < β c := by
    intro a c ha hac
    by_contra hle
    rw [not_lt] at hle
    have h1 := hFm.monotoneOn (hmem c) (hmem a) hle
    rw [hFβ c (ha.trans hac.le), hFβ a ha] at h1
    exact absurd hac (not_lt.2 h1)
  have hFzero : (0 : ℝ) ∈ Set.Ico 0 (criticalIntensity L).toReal := by
    exact ⟨le_rfl, (hmem 0).1.trans_lt (hmem 0).2⟩
  have hpos : ∀ t : ℝ, 0 < t → 0 < β t := by
    intro t ht
    refine lt_of_le_of_ne (NNReal.coe_nonneg _) fun h0 => ?_
    have h1 := hFβ t ht.le
    rw [← h0, flowTime_zero] at h1
    exact ht.ne h1
  have hcont : ∀ t : ℝ, 0 < t → ContinuousAt β t := by
    intro t ht
    have hsm : StrictMonoOn β (Set.Ioi 0) := fun a ha c _ h => hlt a c ha.le h
    refine hsm.continuousAt_of_image_mem_nhds (Ioi_mem_nhds ht) ?_
    refine Filter.mem_of_superset (Ioo_mem_nhds (hpos t ht) (hmem t).2) fun x hx => ?_
    have hxI : x ∈ Set.Ico 0 (criticalIntensity L).toReal := ⟨hx.1.le, hx.2⟩
    have hs : 0 < flowTime L x := by
      have := hFm hFzero hxI hx.1
      rwa [flowTime_zero] at this
    refine ⟨flowTime L x, hs, ?_⟩
    exact hFm.injOn (hmem _) hxI (by rw [hFβ _ hs.le])
  refine ⟨fun s => Auxiliary243.flowG_pos hL (hb s.toNNReal).1, ?_, ?_⟩
  · intro t ht
    have hxI := hmem t
    have hx' := (mem_iff (criticalIntensity_lt_top L hL).ne).1 hxI
    obtain ⟨hg, hdw⟩ := chi_deriv hL hx'.1 hx'.2
    have hχ := chiReal_pos hx'.2
    have hd : HasDerivAt (chiReal L) (flowG L (β t) * chiReal L (β t) ^ 2) (β t) :=
      hdw.hasDerivAt (Ici_mem_nhds (hpos t ht))
    have hF : HasDerivAt (flowTime L) (flowG L (β t) * chiReal L (β t)) (β t) := by
      have h := hd.log hχ.ne'
      have e : flowG L (β t) * chiReal L (β t) ^ 2 / chiReal L (β t) =
          flowG L (β t) * chiReal L (β t) := by field_simp
      rw [e] at h
      exact h
    have hne : flowG L (β t) * chiReal L (β t) ≠ 0 := (mul_pos hg hχ).ne'
    have hinv := HasDerivAt.of_local_left_inverse (hcont t ht) hF hne
      (by filter_upwards [Ioi_mem_nhds ht] with y hy using hFβ y hy.le)
    convert hinv using 1
    have hexp := exp_flowTime hx'.2
    rw [hFβ t ht.le] at hexp
    rw [← hexp, Real.exp_neg]
    field_simp
  · have hbdd : BddAbove (Set.range β) := ⟨_, by rintro _ ⟨s, rfl⟩; exact (hmem s).2.le⟩
    have hT := tendsto_atTop_ciSup hmono hbdd
    suffices hℓ : ⨆ s, β s = (criticalIntensity L).toReal by rwa [hℓ] at hT
    refine le_antisymm (ciSup_le fun s => (hmem s).2.le) ?_
    by_contra hlt'
    rw [not_le] at hlt'
    have hℓ0 : 0 ≤ ⨆ s, β s := (hmem 0).1.trans (le_ciSup hbdd 0)
    have hℓI : (⨆ s, β s) ∈ Set.Ico 0 (criticalIntensity L).toReal := ⟨hℓ0, hlt'⟩
    have h1 : β (max 0 (flowTime L (⨆ s, β s) + 1)) ≤ ⨆ s, β s := le_ciSup hbdd _
    have h2 := hFm.monotoneOn (hmem _) hℓI h1
    rw [hFβ _ (le_max_left _ _)] at h2
    have := le_max_right 0 (flowTime L (⨆ s, β s) + 1)
    linarith

end Auxiliary745

theorem critical_distance_integral_in_log_time_of_inputs
    (h_subcritical_susceptibility_time_bijection_after_entry :
      ∀ (L : ℕ) (_hL : 1 ≤ L),
        ∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L ∧
          let I : Set ℝ≥0 := {β | β₀ ≤ β ∧ (β : ℝ≥0∞) < criticalIntensity L}
          let t : ℝ≥0 → ℝ := fun β => flowTime L β
          StrictMonoOn t I ∧ Set.BijOn t I (Set.Ici (entryS0 L)) ∧
          Tendsto (fun β : ℝ≥0 => (β : ℝ≥0∞)) (comap t atTop ⊓ 𝓟 I)
            (𝓝[<] (criticalIntensity L))) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ b : ℝ≥0 → ℝ≥0,
        (∀ s : ℝ≥0, b s < βc ∧ flowTime L (b s) = s) ∧
        let β (s : ℝ) : ℝ := (b s.toNNReal : ℝ)
        let integrand (s : ℝ) := Real.exp (-s) / flowG L (β s)
        (∀ s ≥ entryS0 L, 0 < flowG L (β s)) ∧
        ∀ t ≥ entryS0 L,
          HasDerivAt β (integrand t) t ∧ IntegrableOn integrand (Set.Ioi t) ∧
          (βc : ℝ) - β t = ∫ s in Set.Ioi t, integrand s := by
  refine ⟨1, le_rfl, fun L hL => ?_⟩
  have hfin := (criticalIntensity_lt_top L hL).ne
  obtain ⟨β₀, hβ₀, hs0, hrest⟩ := h_subcritical_susceptibility_time_bijection_after_entry L hL
  obtain ⟨-, hbij, -⟩ := hrest
  have hsurj : ∀ s : ℝ, entryS0 L ≤ s → ∃ x : ℝ≥0, β₀ ≤ x ∧ (x : ℝ≥0∞) < criticalIntensity L ∧
      flowTime L x = s := by
    intro s hs
    obtain ⟨x, ⟨h1, h2⟩, hx⟩ := hbij.surjOn (Set.mem_Ici.2 hs)
    exact ⟨x, h1, h2, hx⟩
  choose b hb using Auxiliary745.exists_preimage hL β₀ hβ₀ hs0 hsurj
  have hcrit : criticalIntensity L = ((criticalIntensity L).toNNReal : ℝ≥0) :=
    (ENNReal.coe_toNNReal hfin).symm
  have hs0pos : 0 < entryS0 L := by
    have := one_le_entryR hL
    rw [entryS0]
    nlinarith
  have hβ₀pos : 0 < β₀ := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, NNReal.coe_zero, Auxiliary745.flowTime_zero] at hs0
    exact hs0pos.ne hs0
  have hbc : 0 < (criticalIntensity L).toNNReal := by
    have h := hβ₀
    rw [hcrit] at h
    exact lt_trans hβ₀pos (ENNReal.coe_lt_coe.1 h)
  have hb' : ∀ s : ℝ≥0, b s < (criticalIntensity L).toNNReal ∧ flowTime L (b s) = s := by
    intro s
    refine ⟨?_, (hb s).2⟩
    have h := (hb s).1
    rw [hcrit] at h
    exact ENNReal.coe_lt_coe.1 h
  obtain ⟨hG, hD, hT⟩ := Auxiliary745.core hL b hb
  refine ⟨(criticalIntensity L).toNNReal, hcrit, hbc, b, hb', ?_⟩
  intro β integrand
  have hT' : Tendsto β atTop (𝓝 (((criticalIntensity L).toNNReal : ℝ≥0) : ℝ)) := by
    rw [ENNReal.coe_toNNReal_eq_toReal]
    exact hT
  refine ⟨fun s _ => hG s, fun t ht => ?_⟩
  have ht0 : 0 < t := hs0pos.trans_le ht
  have hderiv : ∀ x ∈ Set.Ici t, HasDerivAt β (integrand x) x :=
    fun x hx => hD x (ht0.trans_le hx)
  have hnonneg : ∀ x ∈ Set.Ioi t, 0 ≤ integrand x :=
    fun x _ => div_nonneg (Real.exp_pos _).le (hG _).le
  refine ⟨hD t ht0, integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hT', ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hT']

end Z6

end
