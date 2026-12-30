module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.TwoPointFourierEnergyFeedbackAux
public import Z6.Proofs.CommonBoundaryEntryRemainderDSAux
import Z6.Concentration.FirstEdge
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Proofs.DyadicSpatialRowRateOfInputsAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Bridge.Law
import Z6.Bridge.Critical
import PercLib.Analysis.SpreadOutWalk.Defs
public import Z6.Foundations.RootedLaw
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.MarkedRowCrudeSquareBound

/-! # The entry arm `2 λ^K μ_(λ^K χ)` -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2568

theorem tsum_J {L : ℕ} (hL : 1 ≤ L) : ∑' x, interaction L x = 1 := by
  rw [Bridge.interaction_eq_boxStep, PercLib.Analysis.tsum_boxStep (by decide) hL]

/-- Mass of a convolution of nonnegative summable kernels. -/
theorem conv_mass {f g : (Fin 6 → ℤ) → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : Summable f) (hg : Summable g) :
    (∀ x, Summable fun y => f y * g (x - y)) ∧
    Summable (fun x => ∑' y, f y * g (x - y)) ∧
    ∑' x, ∑' y, f y * g (x - y) = (∑' y, f y) * ∑' x, g x := by
  have hin : ∀ x, Summable fun y => f y * g (x - y) := fun x =>
    Summable.of_nonneg_of_le (fun y => mul_nonneg (hf0 y) (hg0 _))
      (fun y => mul_le_mul_of_nonneg_left (hg.le_tsum _ fun j _ => hg0 j) (hf0 y))
      (hf.mul_right (∑' x, g x))
  have hH0 : ∀ x, 0 ≤ ∑' y, f y * g (x - y) := fun x =>
    tsum_nonneg fun y => mul_nonneg (hf0 y) (hg0 _)
  have hE : ∀ x, ENNReal.ofReal (∑' y, f y * g (x - y)) =
      ∑' y, ENNReal.ofReal (f y) * ENNReal.ofReal (g (x - y)) := by
    intro x
    rw [ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hf0 y) (hg0 _)) (hin x)]
    exact tsum_congr fun y => ENNReal.ofReal_mul (hf0 y)
  have hS : ∑' x, ENNReal.ofReal (∑' y, f y * g (x - y)) =
      ENNReal.ofReal ((∑' y, f y) * ∑' x, g x) := by
    simp_rw [hE]
    rw [tsum_comm]
    have : ∀ y, ∑' x, ENNReal.ofReal (f y) * ENNReal.ofReal (g (x - y)) =
        ENNReal.ofReal (f y) * ∑' x, ENNReal.ofReal (g x) := by
      intro y
      rw [ENNReal.tsum_mul_left]
      congr 1
      exact (Equiv.subRight y).tsum_eq (fun x => ENNReal.ofReal (g x))
    simp_rw [this]
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hf0 hf,
      ← ENNReal.ofReal_tsum_of_nonneg hg0 hg, ← ENNReal.ofReal_mul (tsum_nonneg hf0)]
  have hne : ∑' x, ENNReal.ofReal (∑' y, f y * g (x - y)) ≠ ⊤ := by
    rw [hS]; exact ENNReal.ofReal_ne_top
  have hsum : Summable (fun x => ∑' y, f y * g (x - y)) := by
    have := ENNReal.summable_toReal hne
    simpa [ENNReal.toReal_ofReal (hH0 _)] using this
  refine ⟨hin, hsum, ?_⟩
  have h1 := ENNReal.tsum_toReal_eq (f := fun x => ENNReal.ofReal (∑' y, f y * g (x - y)))
    (fun _ => ENNReal.ofReal_ne_top)
  rw [hS, ENNReal.toReal_ofReal (mul_nonneg (tsum_nonneg hf0) (tsum_nonneg hg0))] at h1
  rw [h1]
  exact tsum_congr fun x => (ENNReal.toReal_ofReal (hH0 x)).symm

/-- The real first-edge bound `τ(z) ≤ b ∑_y J(y) τ(z - y)` for `z ≠ 0`. -/
theorem firstEdge_real (L : ℕ) (b : ℝ≥0) {z : Fin 6 → ℤ} (hz : z ≠ 0) :
    (twoPoint L b z).toReal ≤
      (b : ℝ) * ∑' y, interaction L y * (twoPoint L b (z - y)).toReal := by
  have h := Auxiliary17.twoPoint_le_firstEdge L b hz
  have hs : Summable fun y => interaction L y * ((b : ℝ) * (twoPoint L b (z - y)).toReal) :=
    Auxiliary2102.summable_interaction_mul L _
  have e : ∑' y : Fin 6 → ℤ, ENNReal.ofReal ((b : ℝ) * interaction L y) * twoPoint L b (z - y) =
      ENNReal.ofReal (∑' y, interaction L y * ((b : ℝ) * (twoPoint L b (z - y)).toReal)) := by
    refine Eq.trans ?_ (ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg
      (Bridge.interaction_nonneg L y) (mul_nonneg (NNReal.coe_nonneg b) ENNReal.toReal_nonneg)) hs).symm
    refine tsum_congr fun y => ?_
    have hne : twoPoint L b (z - y) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (twoPoint_le_one L b _)
    have e1 : interaction L y * ((b : ℝ) * (twoPoint L b (z - y)).toReal) =
        ((b : ℝ) * interaction L y) * (twoPoint L b (z - y)).toReal := by ring
    rw [e1, ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg b) (Bridge.interaction_nonneg L y)),
      ENNReal.ofReal_toReal hne]
  rw [e] at h
  have h2 := ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun y => mul_nonneg
    (Bridge.interaction_nonneg L y) (mul_nonneg (NNReal.coe_nonneg b) ENNReal.toReal_nonneg)) h
  refine h2.trans (le_of_eq ?_)
  rw [← tsum_mul_left]
  exact tsum_congr fun y => mul_left_comm _ _ _

noncomputable def atomP (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) : ℝ :=
  if x = 0 then (chiReal L β)⁻¹ else 0

theorem scaledNorm_atomP {L : ℕ} {β : ℝ≥0} (hχ : 0 < chiReal L β) {r : ℝ} (hr : 0 < r) :
    scaledNorm L β (ENNReal.ofReal r) (atomP L β) =
      ENNReal.ofReal (corrLength L β ^ (6 * (1 - 1 / r)) * (chiReal L β)⁻¹) := by
  have hrp : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  rw [scaledNorm, eLpNorm_count_eq_tsum (by simpa using hr) ENNReal.ofReal_ne_top, hrp]
  have : ∑' x, ‖atomP L β x‖ₑ ^ r = ENNReal.ofReal ((chiReal L β)⁻¹) ^ r := by
    rw [tsum_eq_single (0 : Fin 6 → ℤ)]
    · simp only [atomP, ite_true, Real.eNorm_eq_ofReal (inv_nonneg.2 hχ.le)]
    · intro x hx
      simp [atomP, hx, ENNReal.zero_rpow_of_pos hr]
  rw [this, ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one, one_div,
    ENNReal.ofReal_mul (Real.rpow_nonneg (corrLength_nonneg L β) _)]

/-- The smoothed endpoint profile `J * μ_β`. -/
noncomputable def smoothF (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) : ℝ :=
  ∑' y, interaction L y * normalizedTwoPoint L β (x - y)

theorem smoothF_def (L : ℕ) (β : ℝ≥0) :
    smoothF L β = fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y) := by
  funext x; rfl

/-- The smoothed part of the entry arm, `2 b c J * μ_b`. -/
noncomputable def entryG (L : ℕ) (b : ℝ≥0) (c : ℝ) (x : Fin 6 → ℤ) : ℝ :=
  2 * b * c * smoothF L b x

theorem smoothF_nonneg (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) : 0 ≤ smoothF L β x :=
  tsum_nonneg fun y => mul_nonneg (Bridge.interaction_nonneg L y)
    (normalizedTwoPoint_nonneg L β _)

/-- `J * μ` has mass one. -/
theorem smoothF_mass {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Summable (smoothF L β) ∧ ∑' x, smoothF L β x = 1 := by
  obtain ⟨-, hs, ht⟩ := conv_mass (Bridge.interaction_nonneg L) (normalizedTwoPoint_nonneg L β)
    (Bridge.summable_interaction L) (summable_normalizedTwoPoint hβ)
  refine ⟨hs, ?_⟩
  unfold smoothF
  rw [ht, tsum_J hL, tsum_normalizedTwoPoint hβ, one_mul]

/-- The first-edge split of the entry arm: `2 c μ_b ≤ 2 χ⁻¹ δ₀ + 2 b c J * μ_b` when
`χ_b = c χ_β`. -/
theorem entry_split (L : ℕ) {β b : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {c : ℝ} (hc : 0 < c)
    (hχb : chiReal L b = c * chiReal L β) (z : Fin 6 → ℤ) :
    2 * c * normalizedTwoPoint L b z ≤ 2 * atomP L β z + entryG L b c z := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hβ'
  have hG0 : 0 ≤ entryG L b c z := mul_nonneg (by positivity) (smoothF_nonneg L b z)
  have hμ : ∀ w, 2 * c * normalizedTwoPoint L b w = 2 * (twoPoint L b w).toReal / chiReal L β := by
    intro w
    rw [normalizedTwoPoint, hχb]
    field_simp
  by_cases hz : z = 0
  · subst hz
    have h1 : (twoPoint L b 0).toReal ≤ 1 := by
      have := twoPoint_le_one L b 0
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    rw [hμ]
    simp only [atomP, ↓reduceIte]
    have : 2 * (twoPoint L b 0).toReal / chiReal L β ≤ 2 * (chiReal L β)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hχ.le)
    linarith
  · rw [hμ]
    simp only [atomP, hz, ↓reduceIte, mul_zero, zero_add]
    have hfe := firstEdge_real L b hz
    have e : ∀ y, (twoPoint L b (z - y)).toReal = c * chiReal L β * normalizedTwoPoint L b (z - y) := by
      intro y
      rw [normalizedTwoPoint, ← hχb]
      field_simp [(chiReal_pos hb').ne']
    simp_rw [e] at hfe
    unfold entryG smoothF
    have hs : ∑' y, interaction L y * (c * chiReal L β * normalizedTwoPoint L b (z - y)) =
        c * chiReal L β * ∑' y, interaction L y * normalizedTwoPoint L b (z - y) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun y => by ring
    rw [hs] at hfe
    rw [div_le_iff₀ hχ]
    nlinarith [hfe, NNReal.coe_nonneg b]

theorem entryG_nonneg (L : ℕ) (b : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) (x : Fin 6 → ℤ) :
    0 ≤ entryG L b c x :=
  mul_nonneg (by positivity) (smoothF_nonneg L b x)

/-- Mass of the smoothed entry part. -/
theorem entryG_mass {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (c : ℝ) : Summable (entryG L b c) ∧ ∑' x, entryG L b c x = 2 * b * c := by
  obtain ⟨hs, ht⟩ := smoothF_mass hL hb
  unfold entryG
  exact ⟨hs.mul_left _, by rw [tsum_mul_left, ht, mul_one]⟩

/-- The smoothed entry part is dominated by `2 b J * μ_β`. -/
theorem entryG_le (L : ℕ) {β b : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hbβ : b ≤ β) {c : ℝ} (hc : 0 < c)
    (hχb : chiReal L b = c * chiReal L β) (x : Fin 6 → ℤ) :
    entryG L b c x ≤ 2 * b * smoothF L β x := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  have hcμ : ∀ w, c * normalizedTwoPoint L b w ≤ normalizedTwoPoint L β w := by
    intro w
    rw [normalizedTwoPoint, normalizedTwoPoint, hχb]
    have hm : (twoPoint L b w).toReal ≤ (twoPoint L β w).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (twoPoint_le_one L β w))
        (Auxiliary519.twoPoint_mono_intensity L hbβ w)
    rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hc hχ) hχ]
    calc c * (twoPoint L b w).toReal * chiReal L β
        = (twoPoint L b w).toReal * (c * chiReal L β) := by ring
      _ ≤ (twoPoint L β w).toReal * (c * chiReal L β) :=
          mul_le_mul_of_nonneg_right hm (mul_pos hc hχ).le
  have hsum : c * smoothF L b x ≤ smoothF L β x := by
    unfold smoothF
    rw [← tsum_mul_left]
    have e : ∀ y, c * (interaction L y * normalizedTwoPoint L b (x - y)) =
        interaction L y * (c * normalizedTwoPoint L b (x - y)) := fun y => mul_left_comm _ _ _
    simp_rw [e]
    exact Summable.tsum_le_tsum (fun y => mul_le_mul_of_nonneg_left (hcμ _)
      (Bridge.interaction_nonneg L y)) (Auxiliary2102.summable_interaction_mul L _)
      (Auxiliary2102.summable_interaction_mul L _)
  unfold entryG
  calc 2 * (b : ℝ) * c * smoothF L b x = 2 * b * (c * smoothF L b x) := by ring
    _ ≤ 2 * b * smoothF L β x := mul_le_mul_of_nonneg_left hsum (by positivity)

theorem entry_norm {L : ℕ} (hL : 1 ≤ L) {β b : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hbβ : b ≤ β) (hb2 : (b : ℝ) ≤ 2) {c : ℝ}
    (hc : 0 < c) (hχb : chiReal L b = c * chiReal L β) (hξ : 0 < corrLength L β) {p : ℝ}
    (h1 : 1 < p) (h2 : p < 3 / 2) :
    scaledNorm L β (ENNReal.ofReal p) (fun z => 2 * c * normalizedTwoPoint L b z) ≤
      ENNReal.ofReal (2 * (corrLength L β ^ (6 * (1 - 1 / p)) * (chiReal L β)⁻¹)) +
      ENNReal.ofReal (weakConst p * (4 * c) ^ (3 / p - 2)) *
        (ENNReal.ofReal 4 * latticeWeakNorm L β (3 / 2) (smoothF L β)) ^ (3 - 3 / p) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1.le
  have he : 0 ≤ 3 - 3 / p := by
    have : 3 / p ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hsplit := sn_mono' L β (ENNReal.ofReal p)
    (fun z => mul_nonneg (by positivity) (normalizedTwoPoint_nonneg L b z))
    (entry_split L hβ hb hc hχb)
  refine hsplit.trans ((sn_add_le L β hp1 _ _).trans (add_le_add ?_ ?_))
  · rw [sn_const_mul L β _ (by norm_num), scaledNorm_atomP hχ (by linarith),
      ← ENNReal.ofReal_mul (by norm_num)]
  · obtain ⟨hGs, hGm⟩ := entryG_mass hL hb c
    have hmass : ∑' x, entryG L b c x ≤ 4 * c := by
      rw [hGm]; nlinarith
    refine (scaled_weak hξ _ (entryG_nonneg L b hc.le) hGs (by positivity) hmass h1 h2).trans ?_
    gcongr
    calc latticeWeakNorm L β (3 / 2) (entryG L b c)
        ≤ latticeWeakNorm L β (3 / 2) (fun x => 4 * smoothF L β x) := by
          refine wn_mono L β _ fun x => ?_
          rw [abs_of_nonneg (entryG_nonneg L b hc.le x),
            abs_of_nonneg (mul_nonneg (by norm_num) (smoothF_nonneg L β x))]
          refine (entryG_le L hβ hbβ hc hχb x).trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith) (smoothF_nonneg L β x)
      _ ≤ _ := wn_smul_le L β _ (by norm_num) _

end Auxiliary2568

end Z6

/-!
# Restoration of a source row to a tested sum

A row whose kernel is dominated by a translation-invariant even majorant `k` is dominated by the
tested sum of `J * (k * g)`; the rooted tree norm and the scaled Young and Hölder inequalities
then bound the `L^100` size of the row by the product of the scaled norms of `k`, of the two arms
and of the marked kernel part.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2568

/-- Source rows are monotone in the test. -/
theorem row_mono (L : ℕ) (β : ℝ≥0)
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    {g g' : (Fin 6 → ℤ) → ℝ≥0∞} (h : ∀ x, g x ≤ g' x) (C : Set (Fin 6 → ℤ))
    (w : Fin 6 → ℤ) : sourceRowRate L β ρ g C w ≤ sourceRowRate L β ρ g' C w := by
  unfold sourceRowRate finLift
  split_ifs with hC
  · exact mul_le_mul' le_rfl (tsum_le_tsum fun a => tsum_le_tsum fun x =>
      mul_le_mul' le_rfl (h _))
  · exact le_rfl

/-- The `L^100` size of a row with a translation-invariant even majorant, through the rooted
tree norm. -/
theorem size_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) (k : (Fin 6 → ℤ) → ℝ)
    (hk0 : ∀ x, 0 ≤ k x) (hkev : ∀ x, k (-x) = k x) (hks : Summable k)
    (hρ : ∀ A x y, ρ A x y ≤ ENNReal.ofReal (k (y - x)))
    (Φ : (Fin 6 → ℤ) → ℝ≥0∞) (g₀ g₁ : (Fin 6 → ℤ) → ℝ) (hg₀ : ∀ x, 0 ≤ g₀ x)
    (hg₁ : ∀ x, 0 ≤ g₁ x) {B : ℝ} (hB₀ : ∀ x, g₀ x ≤ B) (hB₁ : ∀ x, g₁ x ≤ B)
    (hΦ : ∀ x, Φ x ≤ ENNReal.ofReal (g₀ x + g₁ x))
    {CT : ℝ} (hCT : 0 ≤ CT) (Fφ : ℝ≥0∞) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (htree : ∀ g' : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, g' x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2)
          (ENNReal.ofReal 100) (rootedLaw L β) ≤
        ENNReal.ofReal (CT * chiReal L β ^ 2 / corrLength L β ^ 6) * Fφ *
          scaledNorm L β r (fun x => (g' x).toReal)) :
    (∫⁻ p, (sourceRowRate L β ρ Φ p.1 p.2) ^ (100 : ℕ) ∂rootedLaw L β) ^ (1 / 100 : ℝ) ≤
      ENNReal.ofReal CT * Fφ *
        (scaledNorm L β r (fun x => ∑' y, k y * g₀ (x - y)) +
          scaledNorm L β r (fun x => ∑' y, k y * g₁ (x - y))) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  set g : (Fin 6 → ℤ) → ℝ := fun x => g₀ x + g₁ x with hgdef
  have hg : ∀ x, 0 ≤ g x := fun x => add_nonneg (hg₀ x) (hg₁ x)
  have hgB : ∀ x, g x ≤ 2 * B := fun x => by simp only [hgdef]; linarith [hB₀ x, hB₁ x]
  have hsum : ∀ (f : (Fin 6 → ℤ) → ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 2 * B) →
      ∀ x, Summable fun y => k y * f (x - y) := fun f hf0 hfB x =>
    Summable.of_nonneg_of_le (fun y => mul_nonneg (hk0 y) (hf0 _))
      (fun y => mul_le_mul_of_nonneg_left (hfB _) (hk0 y)) (hks.mul_right (2 * B))
  have hB0 : 0 ≤ B := (hg₀ 0).trans (hB₀ 0)
  have hs₀ := hsum g₀ hg₀ (fun x => (hB₀ x).trans (by linarith))
  have hs₁ := hsum g₁ hg₁ (fun x => (hB₁ x).trans (by linarith))
  set h : (Fin 6 → ℤ) → ℝ := fun x => ∑' y, k y * g (x - y) with hhdef
  have hhs : ∀ x, h x = (∑' y, k y * g₀ (x - y)) + ∑' y, k y * g₁ (x - y) := by
    intro x
    simp only [hhdef, hgdef, mul_add]
    exact (hs₀ x).tsum_add (hs₁ x)
  have hh : ∀ x, HasSum (fun y => (ENNReal.ofReal (k y)).toReal * g (x - y)) (h x) := by
    intro x
    simp only [ENNReal.toReal_ofReal (hk0 _)]
    exact (hsum g hg hgB x).hasSum
  have hh0 : ∀ x, 0 ≤ h x := fun x => tsum_nonneg fun y => mul_nonneg (hk0 y) (hg _)
  have hrow := Auxiliary2102.row_le_tested L β ρ (fun x => ENNReal.ofReal (k x)) hρ
    (fun x => by simp only [hkev]) (fun _ => ENNReal.ofReal_ne_top) g h hg hh
  have hcval : ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 =
      ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) := by
    rw [← Auxiliary214.ofReal_chiReal hβ, ← ENNReal.ofReal_pow hχ.le,
      ENNReal.ofReal_div_of_pos (by positivity)]
  have hstep : (∫⁻ p, (sourceRowRate L β ρ Φ p.1 p.2) ^ (100 : ℕ) ∂rootedLaw L β) ^
      (1 / ((100 : ℕ) : ℝ)) ≤ ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) *
      eLpNorm (fun q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum (Auxiliary2102.convJ L h) q.1 q.2)
        (ENNReal.ofReal ((100 : ℕ) : ℝ)) (rootedLaw L β) := by
    refine Auxiliary2102.lp_const_le (rootedLaw L β) 100 (by norm_num)
      (fun q => sourceRowRate L β ρ Φ q.1 q.2)
      (fun q => testedSum (Auxiliary2102.convJ L h) q.1 q.2) _ ENNReal.ofReal_ne_top
      (fun q => ?_) (Auxiliary343.aestronglyMeasurable_rootedLaw L β _)
    rw [← hcval]
    exact (row_mono L β ρ hΦ q.1 q.2).trans (hrow q.1 q.2)
  have e100 : ((100 : ℕ) : ℝ) = 100 := by norm_num
  rw [e100] at hstep
  refine hstep.trans ?_
  have htr := htree (Auxiliary2102.convJ L h) (Auxiliary2102.convJ_lt_top L h hh0)
  have hconv := Auxiliary2102.scaledNorm_convJ_le hL β hr h hh0
  have hadd : scaledNorm L β r h ≤ scaledNorm L β r (fun x => ∑' y, k y * g₀ (x - y)) +
      scaledNorm L β r (fun x => ∑' y, k y * g₁ (x - y)) := by
    have e : h = fun x => (∑' y, k y * g₀ (x - y)) + ∑' y, k y * g₁ (x - y) := funext hhs
    rw [e]
    exact sn_add_le L β hr _ _
  have hξ6 : 0 ≤ corrLength L β ^ 6 := pow_nonneg (corrLength_nonneg L β) 6
  calc ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) *
        eLpNorm (fun q : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum (Auxiliary2102.convJ L h) q.1 q.2)
          (ENNReal.ofReal 100) (rootedLaw L β)
      ≤ ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 2) *
        (ENNReal.ofReal (CT * chiReal L β ^ 2 / corrLength L β ^ 6) * Fφ *
          (scaledNorm L β r (fun x => ∑' y, k y * g₀ (x - y)) +
            scaledNorm L β r (fun x => ∑' y, k y * g₁ (x - y)))) := by
        gcongr
        exact htr.trans (by gcongr; exact hconv.trans hadd)
    _ ≤ _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        rcases eq_or_lt_of_le hξ6 with h0 | hpos
        · rw [← h0]; simp [hCT]
        · have hξne : corrLength L β ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
          apply le_of_eq; field_simp

/-- The chain of the scaled Young, Hölder and Young inequalities for the restored row:
`‖k * (ξ⁶ s (u * q))‖_(r) ≤ ‖k‖_(a) ‖s‖_(c) ‖u‖_(f) ‖q‖_(m)`. -/
theorem chain (L : ℕ) (β : ℝ≥0) {a b c e f m r : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hf : 1 ≤ f) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hy₁ : 1 + r⁻¹ = a⁻¹ + b⁻¹) (hT : ENNReal.HolderTriple c e b) (hy₂ : 1 + e⁻¹ = f⁻¹ + m⁻¹)
    (k s u q : (Fin 6 → ℤ) → ℝ) :
    scaledNorm L β r (fun x => ∑' y, k y *
        (corrLength L β ^ 6 * s (x - y) * ∑' z, u z * q (x - y - z))) ≤
      scaledNorm L β a k * (scaledNorm L β c s * (scaledNorm L β f u * scaledNorm L β m q)) := by
  have h1 := scaledNorm_convolution_le L β ha hb hr hy₁ k
    (fun x => corrLength L β ^ 6 * s x * ∑' z, u z * q (x - z))
  refine h1.trans (mul_le_mul' le_rfl ?_)
  have h2 := holder_scaled L β (hT := hT) hc he hb s (fun x => ∑' z, u z * q (x - z))
  refine h2.trans (mul_le_mul' le_rfl ?_)
  exact scaledNorm_convolution_le L β hf hm he hy₂ u q

end Auxiliary2568

end Z6
