module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.RootedTestInterpolatedTreeNormAux

/-!
# Interpolated rooted tree norm

Conditional on the basic rooted tree norm and the stopped normalized volume moments. The tested
sum is split at a height; the lower part is bounded by the volume moments through the rerooting
identity, the upper part by the basic tree norm, and the height is optimized.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary343

private theorem intensity_pos_of_entry {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb : 0 ≤ b) (hs : entryS0 L ≤ flowTime L b) : 0 < b := by
  by_contra! h
  have hz : b = 0 := le_antisymm h hb
  have ht : flowTime L 0 = 0 := by
    simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero]
  have hspos : 0 < entryS0 L := by
    rw [entryS0]
    exact pow_pos (zero_lt_one.trans_le (one_le_entryR hL)) _
  exact hspos.not_ge (by simpa only [hz, ht] using hs)

private theorem corrLength_pos_of_entry {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L β) :
    0 < corrLength L β := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have h0 : 0 < (β : ℝ) := intensity_pos_of_entry hL β.coe_nonneg hs
  have hS := flowS_pos hL h0 hβ'
  have hχ := chiReal_pos hβ'
  have : 0 < xiSqReal L β := by
    unfold flowS at hS
    exact (div_pos_iff_of_pos_right hχ).1 hS
  exact Real.sqrt_pos.2 this

end Auxiliary343

set_option linter.unusedVariables false in
/-- Pointwise finiteness allows use of the real-valued scaled norm. -/
theorem rooted_test_interpolated_tree_norm_of_inputs
    (h_rooted_test_tree_norm : ∀ (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 2 < q₀) (hq₄ : q₀ ≤ 4)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
        let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
        eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤
          ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal))
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
    (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 2 < q₀) (hq₄ : q₀ ≤ 4)
    (r : ℝ≥0∞) (hr : ENNReal.ofReal (q₀ / 2) ≤ r) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤
        ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / (2 * r.toReal))) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ (q₀ / r.toReal) *
          scaledNorm L β r (fun x => (g x).toReal) := by
  set k : ℕ := ⌈m⌉₊ with hkdef
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
  have hmk : m ≤ (k : ℝ) := Nat.le_ceil m
  obtain ⟨Cb, hCb, Lb, hb⟩ := h_rooted_test_tree_norm (k : ℝ) (by exact_mod_cast hk) q₀ hq₀ hq₄
    δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Cm, hCm, Lm, hmo⟩ := h_stopped_normalized_volume_moments (k + 1) δ M c₀ K K' hc₀ hc₀1
  have hCm' : 0 ≤ Cm ^ ((k : ℝ)⁻¹) := Real.rpow_nonneg hCm.le _
  refine ⟨Cm ^ ((k : ℝ)⁻¹) + Cb, by positivity, max (max Lb Lm) 1, ?_⟩
  intro L hL T hT β hβ hs hT' g hg Hg
  have hLb : Lb ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLm : Lm ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hξ := Auxiliary343.corrLength_pos_of_entry hL1 hβ hs
  have h4 := hmo L hLm T hT β hβ hs hT' (k + 1) (by omega) le_rfl
  have hvb : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤
      ENNReal.ofReal Cm := by
    have h3 := h4.2.2
    simp only [Nat.add_sub_cancel] at h3
    rw [h3]
    exact ENNReal.ofReal_le_ofReal h4.2.1
  have htree : ∀ g' : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, g' x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2)
          (ENNReal.ofReal (k : ℝ)) (rootedLaw L β) ≤
        ENNReal.ofReal (Cb * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g' x).toReal) :=
    fun g' hg' => hb L hLb T hT β hβ hs hT' g' hg'
  have : IsProbabilityMeasure (rootedLaw L β) := isProbabilityMeasure_rootedLaw hβ
  have hmono : eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
        (ENNReal.ofReal m) (rootedLaw L β) ≤
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
        (ENNReal.ofReal (k : ℝ)) (rootedLaw L β) :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hmk)
  show eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
      (ENNReal.ofReal m) (rootedLaw L β) ≤ _
  refine hmono.trans ?_
  by_cases hrtop : r = ⊤
  · subst hrtop
    exact Auxiliary343.core_top hβ hξ k hk Cm Cb hCm.le hCb hvb q₀ _ g hg
  · have hρ : q₀ / 2 ≤ r.toReal := by
      have := ENNReal.toReal_mono hrtop hr
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    have hrρ : r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hrtop).symm
    generalize r.toReal = ρ at hρ hrρ ⊢
    subst hrρ
    exact Auxiliary343.core_finite hβ hξ k hk Cm Cb hCm.le hCb hvb q₀ ρ hq₀ hρ htree g hg

end Z6
