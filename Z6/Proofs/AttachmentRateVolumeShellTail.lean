module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.TwoPoint
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting

/-!
# Attachment rate on a volume shell

cyc:shell-attachment#large-rate-part and cyc:shell-attachment#small-seed-transfer
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

set_option linter.unusedVariables false

namespace Z6
namespace Auxiliary293

private theorem closeAt_empty' (ω : Bond → Bool) : closeAt ∅ ω = ω := by
  funext e
  simp [closeAt]

private theorem sq_encard_eq (A : Set (Fin 6 → ℤ)) :
    ((A.encard : ℝ≥0∞)) ^ 2 =
      ∑' y : Fin 6 → ℤ, ∑' z : Fin 6 → ℤ, (if y ∈ A ∧ z ∈ A then (1 : ℝ≥0∞) else 0) := by
  have h1 : (A.encard : ℝ≥0∞) = ∑' x, (if x ∈ A then (1 : ℝ≥0∞) else 0) := by
    rw [← ENNReal.tsum_set_one, tsum_subtype A fun _ => (1 : ℝ≥0∞)]
    refine tsum_congr fun x => ?_
    simp [Set.indicator_apply]
  rw [pow_two]
  nth_rewrite 1 [h1]
  nth_rewrite 1 [h1]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;> simp [hy, hz]

/-- `m₂ ≤ χ³` from the three-point tree-graph bound. -/
theorem volumeSecondMoment_le_cube (L : ℕ) (β : ℝ≥0) :
    volumeSecondMoment L β ≤ susceptibility L β ^ 3 := by
  have hmeas : ∀ y z : Fin 6 → ℤ, MeasurableSet
      {ω : Bond → Bool | y ∈ cluster ω 0 ∧ z ∈ cluster ω 0} := fun y z =>
    (measurableSet_mem_cluster y).inter (measurableSet_mem_cluster z)
  unfold volumeSecondMoment
  simp_rw [sq_encard_eq]
  have hm : ∀ y z : Fin 6 → ℤ, Measurable fun ω : Bond → Bool =>
      (if y ∈ cluster ω 0 ∧ z ∈ cluster ω 0 then (1 : ℝ≥0∞) else 0) := fun y z =>
    Measurable.ite (hmeas y z) measurable_const measurable_const
  rw [lintegral_tsum fun y => (Measurable.tsum fun z => hm y z).aemeasurable]
  simp_rw [lintegral_tsum fun z => (hm _ z).aemeasurable]
  have hint : ∀ y z : Fin 6 → ℤ, ∫⁻ ω, (if y ∈ cluster ω 0 ∧ z ∈ cluster ω 0 then (1 : ℝ≥0∞) else 0)
      ∂percolationMeasure L β = percolationMeasure L β
        {ω | y ∈ cluster ω 0 ∧ z ∈ cluster ω 0} := by
    intro y z
    rw [← lintegral_indicator_one (hmeas y z)]
    refine lintegral_congr fun ω => ?_
    simp [Set.indicator_apply]
  simp_rw [hint]
  calc ∑' y : Fin 6 → ℤ, ∑' z : Fin 6 → ℤ, percolationMeasure L β
          {ω | y ∈ cluster ω 0 ∧ z ∈ cluster ω 0}
      ≤ ∑' y : Fin 6 → ℤ, ∑' z : Fin 6 → ℤ, ∑' w : Fin 6 → ℤ,
          twoPoint L β (w - 0) * twoPoint L β (w - y) * twoPoint L β (w - z) := by
        refine tsum_le_tsum fun y => tsum_le_tsum fun z => ?_
        have h := (tree_graph_bounds L β ∅).2.1 0 y z
        simp only [closeAt_empty'] at h
        exact h
    _ = ∑' w : Fin 6 → ℤ, twoPoint L β (w - 0) *
          ((∑' y : Fin 6 → ℤ, twoPoint L β (w - y)) *
            (∑' z : Fin 6 → ℤ, twoPoint L β (w - z))) := by
        rw [show (∑' y : Fin 6 → ℤ, ∑' z : Fin 6 → ℤ, ∑' w : Fin 6 → ℤ,
          twoPoint L β (w - 0) * twoPoint L β (w - y) * twoPoint L β (w - z)) =
            ∑' y : Fin 6 → ℤ, ∑' w : Fin 6 → ℤ, ∑' z : Fin 6 → ℤ,
          twoPoint L β (w - 0) * twoPoint L β (w - y) * twoPoint L β (w - z) from
            tsum_congr fun y => tsum_comm]
        rw [tsum_comm]
        refine tsum_congr fun w => ?_
        rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun z => ?_
        ring
    _ = susceptibility L β ^ 3 := by
        have hs : ∀ w : Fin 6 → ℤ, ∑' y : Fin 6 → ℤ, twoPoint L β (w - y) =
            susceptibility L β := fun w => by
          rw [← tsum_twoPoint L β]
          exact (Equiv.subLeft w).tsum_eq (fun u => twoPoint L β u)
        simp_rw [hs, sub_zero]
        rw [ENNReal.tsum_mul_right, tsum_twoPoint]
        ring

/-- `ζ ≤ χ²` from `m₂ ≤ χ³`. -/
theorem zetaReal_le_sq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    zetaReal L β ≤ chiReal L β ^ 2 := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hfin : susceptibility L β ^ 3 ≠ ⊤ :=
    ENNReal.pow_ne_top (susceptibility_lt_top hβ).ne
  have h1 := ENNReal.toReal_mono hfin (volumeSecondMoment_le_cube L β)
  rw [volumeSecondMoment_toReal_eq hβ, ENNReal.toReal_pow, ← chiReal_coe] at h1
  nlinarith [h1, hχ]

/-- Existence of an intensity with a prescribed susceptibility in `[2, χ(β)]`. -/
theorem exists_beta_chi {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hb12 : (1 / 2 : ℝ) ≤ β) {y : ℝ}
    (hy2 : 2 ≤ y) (hyχ : y ≤ chiReal L β) :
    ∃ βy : ℝ≥0, βy ≤ β ∧ chiReal L βy = y := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hcont : ContinuousOn (chiReal L) (Set.Icc (1 / 2 : ℝ) β) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβ'
    exact (Auxiliary269.analyticOnNhd_chiReal L x ⟨hx0, hxc⟩).continuousAt.continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hb12 hcont
    (show y ∈ Set.Icc (chiReal L (1 / 2)) (chiReal L β) from
      ⟨(Auxiliary269.chiReal_half_le hL).trans hy2, hyχ⟩)
  refine ⟨⟨x, by linarith [hx.1]⟩, ?_, he⟩
  exact_mod_cast hx.2

private theorem meas_finLift {R : Type*} [Zero R] [MeasurableSpace R]
    (F : Finset (Fin 6 → ℤ) → R) : Measurable (finLift F) := by
  apply (measurable_const (a := (0 : R))).measurable_of_countable_ne
  apply Set.Countable.ofPred_finite.mono
  intro C h
  by_contra hn
  change ¬ C.Finite at hn
  exact h (by simp [finLift, hn])

private theorem volumeBiased_mono (L : ℕ) (β : ℝ≥0) {f g : Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ A, f A ≤ g A) : volumeBiased L β f ≤ volumeBiased L β g := by
  unfold volumeBiased
  gcongr with ω
  exact h _

private theorem volumeBiased_add_le (L : ℕ) (β : ℝ≥0) {f : Set (Fin 6 → ℤ) → ℝ≥0∞}
    (hf : Measurable f) (g : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun A => f A + g A) ≤ volumeBiased L β f + volumeBiased L β g := by
  unfold volumeBiased
  rw [ENNReal.div_add_div_same]
  gcongr
  simp_rw [mul_add]
  have hm : Measurable fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) * f (cluster ω 0) :=
    measurable_encard_cluster.mul (hf.comp (Bridge.measurable_cluster 0))
  exact (lintegral_add_left hm _).le

/-- The pointwise splitting of the exceptional event into its high-row and low-row parts. -/
private theorem split_event {ζ z θ : ℝ} (hζ : 0 < ζ) (hz : 0 < z) (hθ : 0 ≤ θ)
    (D : Finset (Fin 6 → ℤ) → ℝ) (low high : Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hsplit : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ENNReal.ofReal (D A) = low A + high A)
    (A : Set (Fin 6 → ℤ))
    (h1 : ENNReal.ofReal z < (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ)
    (h2 : (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ≤ ENNReal.ofReal (2 * z))
    (h3 : 1 + θ < finLift D A) :
    (1 < finLift high A) ∨ (ENNReal.ofReal θ < finLift low A) := by
  have hζ' : ENNReal.ofReal ζ ≠ 0 := (ENNReal.ofReal_pos.mpr hζ).ne'
  have hz' : 0 < ENNReal.ofReal z := ENNReal.ofReal_pos.mpr hz
  have hne0 : (A.encard : ℝ≥0∞) ≠ 0 := by
    intro h
    rw [h, ENNReal.zero_div] at h1
    exact absurd h1 (by simp)
  have hne : (A.encard : ℝ≥0∞) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at h2
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h2)
  have hfin : A.Finite := by
    rw [← Set.encard_ne_top_iff]
    intro h
    exact hne (by rw [h]; rfl)
  have hAe : A = ((hfin.toFinset : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) :=
    hfin.coe_toFinset.symm
  have hnon : hfin.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hne0
    have : A = ∅ := by rw [hAe, h]; simp
    rw [this]; simp
  have hD : finLift D A = D hfin.toFinset := by simp [finLift, hfin]
  have hlo : finLift low A = low hfin.toFinset := by simp [finLift, hfin]
  have hhi : finLift high A = high hfin.toFinset := by simp [finLift, hfin]
  rw [hD] at h3
  rw [hlo, hhi]
  have hpos : 0 < D hfin.toFinset := by linarith
  have h4 : ENNReal.ofReal (1 + θ) < ENNReal.ofReal (D hfin.toFinset) :=
    (ENNReal.ofReal_lt_ofReal_iff hpos).mpr h3
  rw [hsplit _ hnon, ENNReal.ofReal_add (zero_le_one' ℝ) hθ, ENNReal.ofReal_one] at h4
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  have : low hfin.toFinset + high hfin.toFinset ≤ ENNReal.ofReal θ + 1 :=
    add_le_add hcon.2 hcon.1
  rw [add_comm (ENNReal.ofReal θ)] at this
  exact absurd h4 (not_lt.mpr this)

/-- The exceptional event is covered by the high-row event and the low-row event. -/
theorem event_le (L : ℕ) (β : ℝ≥0) {ζ z θ : ℝ} (hζ : 0 < ζ) (hz : 0 < z) (hθ : 0 ≤ θ)
    (D : Finset (Fin 6 → ℤ) → ℝ) (low high : Finset (Fin 6 → ℤ) → ℝ≥0∞)
    (hsplit : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ENNReal.ofReal (D A) = low A + high A) :
    volumeBiased L β (fun A => if ENNReal.ofReal z < (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ∧
        (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ≤ ENNReal.ofReal (2 * z) ∧
        1 + θ < finLift D A then (1 : ℝ≥0∞) else 0) ≤
      volumeBiased L β (fun A => if (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ≤ ENNReal.ofReal (2 * z) ∧
          1 < finLift high A then (1 : ℝ≥0∞) else 0) +
      volumeBiased L β (fun A => if (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ≤ ENNReal.ofReal (2 * z) ∧
          (ENNReal.ofReal z < (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ∧
            ENNReal.ofReal θ < finLift low A) then (1 : ℝ≥0∞) else 0) := by
  have hZ : Measurable fun A : Set (Fin 6 → ℤ) => (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ :=
    Bridge.measurable_coe_encard.div_const _
  have hmeas : Measurable fun A : Set (Fin 6 → ℤ) =>
      if (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ≤ ENNReal.ofReal (2 * z) ∧
          1 < finLift high A then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite ((measurableSet_le hZ measurable_const).inter
      (measurableSet_lt measurable_const (meas_finLift high))) measurable_const measurable_const
  refine (volumeBiased_mono L β ?_).trans (volumeBiased_add_le L β hmeas _)
  intro A
  by_cases hc : ENNReal.ofReal z < (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ∧
      (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ≤ ENNReal.ofReal (2 * z) ∧ 1 + θ < finLift D A
  · have e0 : (if ENNReal.ofReal z < (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ∧
        (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ≤ ENNReal.ofReal (2 * z) ∧
        1 + θ < finLift D A then (1 : ℝ≥0∞) else 0) = 1 := by simp only [hc.1, hc.2.1, hc.2.2, and_self, ↓reduceIte]
    show (if ENNReal.ofReal z < (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ∧
        (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ≤ ENNReal.ofReal (2 * z) ∧
        1 + θ < finLift D A then (1 : ℝ≥0∞) else 0) ≤ _
    rw [e0]
    rcases split_event hζ hz hθ D low high hsplit A hc.1 hc.2.1 hc.2.2 with h | h
    · have e1 : (if (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ≤ ENNReal.ofReal (2 * z) ∧
          1 < finLift high A then (1 : ℝ≥0∞) else 0) = 1 := by simp only [hc.2.1, h, and_self, ↓reduceIte]
      rw [e1]; exact le_self_add
    · have e2 : (if (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ≤ ENNReal.ofReal (2 * z) ∧
          (ENNReal.ofReal z < (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ∧
            ENNReal.ofReal θ < finLift low A) then (1 : ℝ≥0∞) else 0) = 1 := by
        simp only [hc.2.1, hc.1, h, and_self, ↓reduceIte]
      rw [e2]; exact le_add_self
  · have e0 : (if ENNReal.ofReal z < (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ∧
        (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ≤ ENNReal.ofReal (2 * z) ∧
        1 + θ < finLift D A then (1 : ℝ≥0∞) else 0) = 0 := by simp only [hc, ↓reduceIte]
    rw [e0]; exact bot_le

/-- A cluster on the shell `(z, 2z]` of normalized volume forces `1 ≤ 2 z ζ`. -/
theorem shell_nonempty {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z) (A : Set (Fin 6 → ℤ))
    (h1 : ENNReal.ofReal z < (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ)
    (h2 : (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ ≤ ENNReal.ofReal (2 * z)) :
    1 ≤ 2 * z * ζ := by
  have hζ' : ENNReal.ofReal ζ ≠ 0 := (ENNReal.ofReal_pos.mpr hζ).ne'
  have hne0 : (A.encard : ℝ≥0∞) ≠ 0 := by
    intro h
    rw [h, ENNReal.zero_div] at h1
    exact absurd h1 (by simp)
  have hA : A.Nonempty := Set.nonempty_of_encard_ne_zero (by
    intro h; exact hne0 (by rw [h]; simp))
  have hone : (1 : ℝ≥0∞) ≤ (A.encard : ℝ≥0∞) := by
    have : (1 : ℕ∞) ≤ A.encard := Order.one_le_iff_pos.mpr (Set.encard_pos.mpr hA)
    exact_mod_cast this
  have h3 : (1 : ℝ≥0∞) / ENNReal.ofReal ζ ≤ ENNReal.ofReal (2 * z) :=
    (ENNReal.div_le_div_right hone _).trans h2
  rw [ENNReal.div_le_iff hζ' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_one] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3

end Auxiliary293

theorem attachment_rate_volume_shell_tail_of_inputs
    (h_large_rate_part_of_attachment_shell : ∀ (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (P : ℝ) (hP : 0 < P) (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            let ystar := lam ^ (-(ε / 2)) * Real.sqrt z
            let low (A : Finset Site) := R A (fun C =>
              if Y A C ≤ ENNReal.ofReal ystar then Z C ^ (m - 1) else 0)
            let high (A : Finset Site) := R A (fun C =>
              if ENNReal.ofReal ystar < Y A C then Z C ^ (m - 1) else 0)
            (∀ A : Finset Site, A.Nonempty →
              ENNReal.ofReal (attachRate L β m A) = low A + high A) ∧
            E (fun A C => if ENNReal.ofReal ystar < Y A C ∧ Z A ≤ ENNReal.ofReal (2 * z)
                then 1 else 0) ≤ ENNReal.ofReal (C * (M * lam ^ (ε / 2)) ^ j) ∧
            volumeBiased L β (fun A => if Z A ≤ ENNReal.ofReal (2 * z)
                then finLift high A else 0) ≤ ENNReal.ofReal (C * lam ^ (P + 1)) ∧
            volumeBiased L β (fun A => if Z A ≤ ENNReal.ofReal (2 * z) ∧ 1 < finLift high A
                then 1 else 0) ≤ ENNReal.ofReal (C * lam ^ P))
    (h_shell_attachment_small_seed_transfer : ∀ (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            let ystar := lam ^ (-(ε / 2)) * Real.sqrt z
            let h := lam ^ ε / Real.sqrt z
            let y := χ / (1 + h)
            ∀ βy : ℝ≥0, (βy : ℝ≥0∞) < criticalIntensity L → chiReal L βy = y →
              let Δ := (β : ℝ) - βy
              let low (A : Finset Site) := R A (fun C =>
                if Y A C ≤ ENNReal.ofReal ystar then Z C ^ (m - 1) else 0)
              let exceptional := fun A : Set Site => ENNReal.ofReal z < Z A ∧
                ENNReal.ofReal (lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ))) < finLift low A
              let old := volumeBiased L βy (fun A => if exceptional A then 1 else 0)
              let current := volumeBiased L β (fun A =>
                if Z A ≤ ENNReal.ofReal (2 * z) ∧ exceptional A then 1 else 0)
              Δ * Real.sqrt (2 * z * ζ) ≤ 2 * Real.sqrt 2 * M * lam ^ ε ∧
              current ≤ ENNReal.ofReal C * old ^ (1 / 2 : ℝ) ∧
              current ≤ ENNReal.ofReal (C * lam ^ (((j : ℝ) * ε - 1) / 2)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (P : ℝ) (hP : 0 < P)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let D (m : ℕ) := finLift (attachRate L β m)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            volumeBiased L β (fun A => if ENNReal.ofReal z < Z A ∧
                Z A ≤ ENNReal.ofReal (2 * z) ∧
                1 + lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) < D m A then 1 else 0) ≤
              ENNReal.ofReal (C * lam ^ P) := by
  obtain ⟨j, hj, hjε⟩ : ∃ j : ℕ, 1 ≤ j ∧ 2 * P + 1 ≤ (j : ℝ) * ε := by
    obtain ⟨n, hn⟩ := exists_nat_ge ((2 * P + 1) / ε)
    refine ⟨n + 1, by omega, ?_⟩
    have := (div_le_iff₀ hε).mp hn
    push_cast
    nlinarith
  obtain ⟨C1, hC1, L1, H1⟩ := h_large_rate_part_of_attachment_shell ε hε hε₁ P hP j hj δ M c₀ K K'
    hc₀ hc₀₁ hδ
  obtain ⟨C2, hC2, L2, H2⟩ := h_shell_attachment_small_seed_transfer ε hε hε₁ j hj δ M c₀ K K'
    hc₀ hc₀₁ hδ
  obtain ⟨η, hη, hηε, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η ^ ε = 1 / 32 ∧ η ≤ 1 := by
    refine ⟨(1 / 32 : ℝ) ^ (1 / ε), Real.rpow_pos_of_pos (by norm_num) _, ?_,
      Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)⟩
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
  obtain ⟨L3, hL3⟩ := Auxiliary269.exists_entryJ_small hc₀ hη
  refine ⟨C1 + C2, by positivity, max (max L1 L2) (max L3 1), ?_⟩
  intro L hL T hist β hβ hs hT
  have hL1 : L1 ≤ L := by omega
  have hL2 : L2 ≤ L := by omega
  have hL3' : L3 ≤ L := by omega
  have hL1' : 1 ≤ L := by omega
  intro Site ζ lam Z D m hm z hz1 hz2
  obtain ⟨hb12, hlam_le⟩ := Auxiliary269.lambda_le_of_stopped hL1' hist hβ hs hT
  obtain ⟨hχpos, hlampos, -, -⟩ := Auxiliary269.stopped_facts hL1' hβ hb12
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hlam_η : lam ≤ η := hlam_le.trans (hL3 L hL3' hL1')
  have hlamε : lam ^ ε ≤ 1 / 32 := by
    rw [← hηε]; exact Real.rpow_le_rpow hlampos.le hlam_η hε.le
  have hlam1 : lam ≤ 1 := hlam_η.trans hη1
  have hζ1 : 1 ≤ ζ := one_le_zetaReal hβ'
  have hζ : 0 < ζ := zero_lt_one.trans_le hζ1
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz1
  have hθ : 0 ≤ lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) := by positivity
  have h1 := H1 L hL1 T hist β hβ hs hT m hm z hz1 hz2
  obtain ⟨hsplit, -, -, h4⟩ := h1
  by_cases hzz : 1 ≤ 2 * z * ζ
  · have hexp : Real.exp 1 ≤ chiReal L β := by
      have h1s : 1 ≤ flowTime L β := (Auxiliary269.one_le_entryS0 hL1').trans hs
      rw [flowTime] at h1s
      exact (Real.le_log_iff_exp_le hχpos).mp h1s
    have hχ3 : 16 / 7 ≤ chiReal L β := by
      have := Real.exp_one_gt_d9
      linarith
    have hzsq : 1 ≤ 2 * z * chiReal L β ^ 2 := by
      have := Auxiliary293.zetaReal_le_sq hβ
      nlinarith
    have hsqz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
    have hsq : 1 / 2 ≤ chiReal L β * Real.sqrt z := by
      by_contra hcon
      rw [not_le] at hcon
      have h0 : 0 ≤ chiReal L β * Real.sqrt z := by positivity
      have hsq2 : (chiReal L β * Real.sqrt z) ^ 2 = chiReal L β ^ 2 * z := by
        rw [mul_pow, Real.sq_sqrt hz0.le]
      nlinarith
    have hh0 : 0 ≤ lam ^ ε / Real.sqrt z := by positivity
    have hhle : lam ^ ε / Real.sqrt z ≤ chiReal L β / 16 := by
      rw [div_le_iff₀ hsqz]
      nlinarith
    have hy2 : 2 ≤ chiReal L β / (1 + lam ^ ε / Real.sqrt z) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hyχ : chiReal L β / (1 + lam ^ ε / Real.sqrt z) ≤ chiReal L β :=
      div_le_self hχpos.le (by linarith)
    obtain ⟨βy, hβyβ, hβy⟩ := Auxiliary293.exists_beta_chi hL1' hβ hb12 hy2 hyχ
    have hβyc : (βy : ℝ≥0∞) < criticalIntensity L :=
      lt_of_le_of_lt (by exact_mod_cast hβyβ) hβ
    obtain ⟨-, -, h3⟩ := H2 L hL2 T hist β hβ hs hT m hm z hz1 hz2 βy hβyc hβy
    refine (Auxiliary293.event_le L β hζ hz0 hθ _ _ _ hsplit).trans ?_
    have hexpo : P ≤ ((j : ℝ) * ε - 1) / 2 := by linarith
    have hpow : lam ^ (((j : ℝ) * ε - 1) / 2) ≤ lam ^ P :=
      Real.rpow_le_rpow_of_exponent_ge hlampos hlam1 hexpo
    calc _ ≤ ENNReal.ofReal (C1 * lam ^ P) + ENNReal.ofReal (C2 * lam ^ (((j : ℝ) * ε - 1) / 2)) :=
          add_le_add h4 h3
      _ ≤ ENNReal.ofReal (C1 * lam ^ P) + ENNReal.ofReal (C2 * lam ^ P) := by
          gcongr
      _ = ENNReal.ofReal ((C1 + C2) * lam ^ P) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  · have hempty : (fun A : Set Site => if ENNReal.ofReal z < Z A ∧ Z A ≤ ENNReal.ofReal (2 * z) ∧
        1 + lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) < D m A then (1 : ℝ≥0∞) else 0) =
        fun _ => 0 := by
      funext A
      have hc : ¬ (ENNReal.ofReal z < Z A ∧ Z A ≤ ENNReal.ofReal (2 * z) ∧
          1 + lam ^ (-2 * ε) * z ^ (-(1 / 2 : ℝ)) < D m A) := fun hc =>
        hzz (Auxiliary293.shell_nonempty hζ hz0 A hc.1 hc.2.1)
      simp only [hc, ↓reduceIte]
    rw [hempty]
    simp [volumeBiased]

end Z6

end
