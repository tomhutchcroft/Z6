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

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary343

theorem aemeasurable_rootedLaw (L : ℕ) (β : ℝ≥0)
    (f : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞) : AEMeasurable f (rootedLaw L β) := by
  unfold rootedLaw
  refine aemeasurable_sum_measure_iff.2 fun p => ?_
  exact aemeasurable_dirac.smul_measure _

theorem aestronglyMeasurable_rootedLaw (L : ℕ) (β : ℝ≥0)
    (f : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞) : AEStronglyMeasurable f (rootedLaw L β) :=
  (aemeasurable_rootedLaw L β f).aestronglyMeasurable

theorem eLpNorm_enn_eq {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} (f : α → ℝ≥0∞)
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]
  rfl

theorem lintegral_normVol_pow {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ)
    (C : ℝ) (hvb : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤
      ENNReal.ofReal C) :
    ∫⁻ p, ((p.1.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ k ∂rootedLaw L β ≤
      ENNReal.ofReal C := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  rw [lintegral_rootedLaw_of_invariant hβ
    (fun p => ((p.1.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ k) (by
      intro A w x
      simp only
      rw [(add_left_injective x).encard_image])]
  refine le_trans (le_of_eq ?_) hvb
  unfold volumeBiased
  congr 1
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
  simp only [normalizedVolume]
  rw [ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_toReal h]

theorem lower_part {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ)
    (hk : 1 ≤ k) (C : ℝ)
    (hvb : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤
      ENNReal.ofReal C)
    (g : (Fin 6 → ℤ) → ℝ≥0∞) (t : ℝ) (hg : ∀ x, g x ≤ ENNReal.ofReal t) :
    eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
        (ENNReal.ofReal (k : ℝ)) (rootedLaw L β) ≤
      ENNReal.ofReal (zetaReal L β * t) * ENNReal.ofReal C ^ ((k : ℝ)⁻¹) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [eLpNorm_enn_eq _ (aestronglyMeasurable_rootedLaw L β _) hkpos]
  set c := ENNReal.ofReal (zetaReal L β * t) with hc
  have hcne : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have h0 : ENNReal.ofReal (zetaReal L β) ≠ 0 := (ENNReal.ofReal_pos.2 hζ).ne'
  have htop : ENNReal.ofReal (zetaReal L β) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hH : ∀ p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ), testedSum g p.1 p.2 ≤
      c * ((p.1.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) := by
    intro p
    calc testedSum g p.1 p.2 ≤ ∑' _ : p.1, ENNReal.ofReal t :=
          tsum_le_tsum fun v => hg _
      _ = p.1.encard * ENNReal.ofReal t := ENNReal.tsum_set_const _ _
      _ = c * ((p.1.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) := by
          rw [hc, ENNReal.ofReal_mul hζ.le, div_eq_mul_inv]
          calc (p.1.encard : ℝ≥0∞) * ENNReal.ofReal t
              = (ENNReal.ofReal (zetaReal L β) * (ENNReal.ofReal (zetaReal L β))⁻¹) *
                ((p.1.encard : ℝ≥0∞) * ENNReal.ofReal t) := by
                rw [ENNReal.mul_inv_cancel h0 htop, one_mul]
            _ = _ := by ring
  have h1 : ∫⁻ p, (testedSum g p.1 p.2) ^ (k : ℝ) ∂rootedLaw L β ≤
      c ^ (k : ℝ) * ENNReal.ofReal C := by
    calc ∫⁻ p, (testedSum g p.1 p.2) ^ (k : ℝ) ∂rootedLaw L β
        ≤ ∫⁻ p, (c * ((p.1.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β))) ^ (k : ℝ)
            ∂rootedLaw L β :=
          lintegral_mono fun p => ENNReal.rpow_le_rpow (hH p) hkpos.le
      _ = ∫⁻ p, c ^ (k : ℝ) * (((p.1.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ k)
            ∂rootedLaw L β := by
          refine lintegral_congr fun p => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hkpos.le]
          simp only [ENNReal.rpow_natCast]
      _ = c ^ (k : ℝ) * ∫⁻ p, ((p.1.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ k
            ∂rootedLaw L β :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hkpos.le hcne)
      _ ≤ c ^ (k : ℝ) * ENNReal.ofReal C := by
          gcongr
          exact lintegral_normVol_pow hβ k C hvb
  calc (∫⁻ p, (testedSum g p.1 p.2) ^ (k : ℝ) ∂rootedLaw L β) ^ (1 / (k : ℝ))
      ≤ (c ^ (k : ℝ) * ENNReal.ofReal C) ^ (1 / (k : ℝ)) :=
        ENNReal.rpow_le_rpow h1 (by positivity)
    _ = c * ENNReal.ofReal C ^ ((k : ℝ)⁻¹) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hkpos.ne', ENNReal.rpow_one, one_div]

theorem scaledNorm_rpow (L : ℕ) (β : ℝ≥0) {p : ℝ} (hp : 0 < p) (f : (Fin 6 → ℤ) → ℝ) :
    (scaledNorm L β (ENNReal.ofReal p) f) ^ p =
      ENNReal.ofReal (corrLength L β ^ (6 * (p - 1))) * ∫⁻ x, ‖f x‖ₑ ^ p ∂Measure.count := by
  have hξ : 0 ≤ corrLength L β := Real.sqrt_nonneg _
  have hmeas : AEStronglyMeasurable f (Measure.count : Measure (Fin 6 → ℤ)) :=
    (measurable_of_countable f).aestronglyMeasurable
  unfold scaledNorm
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hp.le,
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hξ _) hp.le, ← Real.rpow_mul hξ]
  congr 3
  field_simp

/-- The part of `g` above the height `t`. -/
noncomputable def upperPart (g : (Fin 6 → ℤ) → ℝ≥0∞) (t : ℝ) : (Fin 6 → ℤ) → ℝ≥0∞ :=
  fun x => if ENNReal.ofReal t < g x then g x else 0

/-- The part of `g` at most the height `t`. -/
noncomputable def lowerPart (g : (Fin 6 → ℤ) → ℝ≥0∞) (t : ℝ) : (Fin 6 → ℤ) → ℝ≥0∞ :=
  fun x => if ENNReal.ofReal t < g x then 0 else g x

theorem lowerPart_add_upperPart (g : (Fin 6 → ℤ) → ℝ≥0∞) (t : ℝ) :
    g = lowerPart g t + upperPart g t := by
  funext x
  simp only [lowerPart, upperPart, Pi.add_apply]
  split_ifs <;> simp

theorem lowerPart_le (g : (Fin 6 → ℤ) → ℝ≥0∞) (t : ℝ) (x : Fin 6 → ℤ) :
    lowerPart g t x ≤ ENNReal.ofReal t := by
  simp only [lowerPart]
  split_ifs with h
  · exact zero_le
  · exact not_lt.1 h

theorem upperPart_lt_top {g : (Fin 6 → ℤ) → ℝ≥0∞} (hg : ∀ x, g x < ⊤) (t : ℝ)
    (x : Fin 6 → ℤ) : upperPart g t x < ⊤ := by
  simp only [upperPart]
  split_ifs
  · exact hg x
  · exact ENNReal.zero_lt_top

theorem upperPart_pointwise {g : (Fin 6 → ℤ) → ℝ≥0∞} (hg : ∀ x, g x < ⊤) {a ρ t : ℝ}
    (ha : 0 < a) (haρ : a ≤ ρ) (ht : 0 < t) (x : Fin 6 → ℤ) :
    ‖(upperPart g t x).toReal‖ₑ ^ a ≤
      ENNReal.ofReal (t ^ (a - ρ)) * ‖(g x).toReal‖ₑ ^ ρ := by
  have hρ : 0 < ρ := ha.trans_le haρ
  by_cases h : ENNReal.ofReal t < g x
  · have hy : t < (g x).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht.le (hg x).ne).1 h
    have hy0 : 0 < (g x).toReal := ht.trans hy
    simp only [upperPart, h, ite_true]
    rw [Real.eNorm_eq_ofReal hy0.le, ENNReal.ofReal_rpow_of_nonneg hy0.le ha.le,
      ENNReal.ofReal_rpow_of_nonneg hy0.le hρ.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (g x).toReal ^ a = (g x).toReal ^ (a - ρ) * (g x).toReal ^ ρ := by
          rw [← Real.rpow_add hy0]; congr 1; ring
      _ ≤ t ^ (a - ρ) * (g x).toReal ^ ρ := by
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos ht hy.le (by linarith)) (Real.rpow_nonneg hy0.le _)
  · simp only [upperPart, h, ite_false, ENNReal.toReal_zero, eNorm_zero]
    rw [ENNReal.zero_rpow_of_pos ha]
    exact zero_le

theorem upper_scaledNorm_le (L : ℕ) (β : ℝ≥0) (hξ : 0 < corrLength L β)
    {g : (Fin 6 → ℤ) → ℝ≥0∞} (hg : ∀ x, g x < ⊤) {a ρ t : ℝ}
    (ha : 0 < a) (haρ : a ≤ ρ) (ht : 0 < t) :
    (scaledNorm L β (ENNReal.ofReal a) (fun x => (upperPart g t x).toReal)) ^ a ≤
      ENNReal.ofReal ((corrLength L β ^ 6 * t) ^ (a - ρ)) *
        (scaledNorm L β (ENNReal.ofReal ρ) (fun x => (g x).toReal)) ^ ρ := by
  have hρ : 0 < ρ := ha.trans_le haρ
  rw [scaledNorm_rpow L β ha, scaledNorm_rpow L β hρ]
  have h1 : ∫⁻ x, ‖(upperPart g t x).toReal‖ₑ ^ a ∂Measure.count ≤
      ENNReal.ofReal (t ^ (a - ρ)) * ∫⁻ x, ‖(g x).toReal‖ₑ ^ ρ ∂Measure.count := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x => upperPart_pointwise hg ha haρ ht x
  have hxi := hξ.le
  calc ENNReal.ofReal (corrLength L β ^ (6 * (a - 1))) *
        ∫⁻ x, ‖(upperPart g t x).toReal‖ₑ ^ a ∂Measure.count
      ≤ ENNReal.ofReal (corrLength L β ^ (6 * (a - 1))) *
        (ENNReal.ofReal (t ^ (a - ρ)) * ∫⁻ x, ‖(g x).toReal‖ₑ ^ ρ ∂Measure.count) := by
        gcongr
    _ = ENNReal.ofReal ((corrLength L β ^ 6 * t) ^ (a - ρ)) *
        (ENNReal.ofReal (corrLength L β ^ (6 * (ρ - 1))) *
          ∫⁻ x, ‖(g x).toReal‖ₑ ^ ρ ∂Measure.count) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [Real.mul_rpow (by positivity) ht.le, mul_assoc, mul_comm (t ^ (a - ρ)), ← mul_assoc,
          ← Real.rpow_natCast, ← Real.rpow_mul hxi, ← Real.rpow_add hξ]
        push_cast
        congr 2
        ring

theorem key_real {V Φ N a ρ : ℝ} (hV : 0 < V) (hΦ : 0 < Φ) (hN : 0 < N) (ha : 0 < a)
    (hρ : 0 < ρ) :
    V * ((Φ ^ 2 / V) ^ (a / ρ) * N) = V ^ (1 - a / ρ) * Φ ^ (2 * (a / ρ)) * N ∧
    Φ ^ 2 * ((((Φ ^ 2 / V) ^ (a / ρ) * N) ^ (a - ρ) * N ^ ρ) ^ (1 / a)) =
      V ^ (1 - a / ρ) * Φ ^ (2 * (a / ρ)) * N := by
  have hu : 0 < Φ ^ 2 / V := by positivity
  have hP : (Φ ^ 2) ^ (a / ρ) = Φ ^ (2 * (a / ρ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΦ.le]
    norm_num
  have h1 : V * ((Φ ^ 2 / V) ^ (a / ρ) * N) = V ^ (1 - a / ρ) * Φ ^ (2 * (a / ρ)) * N := by
    rw [Real.div_rpow (by positivity) hV.le, hP, Real.rpow_sub hV, Real.rpow_one]
    have : 0 < V ^ (a / ρ) := Real.rpow_pos_of_pos hV _
    field_simp
  refine ⟨h1, ?_⟩
  have h2 : ((((Φ ^ 2 / V) ^ (a / ρ) * N) ^ (a - ρ) * N ^ ρ) ^ (1 / a)) =
      (Φ ^ 2 / V) ^ (a / ρ) / (Φ ^ 2 / V) * N := by
    have hh0 : 0 ≤ (Φ ^ 2 / V) ^ (a / ρ) * N := by positivity
    rw [Real.mul_rpow (Real.rpow_nonneg hh0 _) (Real.rpow_nonneg hN.le _),
      ← Real.rpow_mul hh0, ← Real.rpow_mul hN.le,
      Real.mul_rpow (Real.rpow_nonneg hu.le _) hN.le, ← Real.rpow_mul hu.le,
      mul_assoc, ← Real.rpow_add hN]
    have e1 : a / ρ * ((a - ρ) * (1 / a)) = a / ρ - 1 := by field_simp
    have e2 : (a - ρ) * (1 / a) + ρ * (1 / a) = 1 := by field_simp; ring
    rw [e1, e2, Real.rpow_one, Real.rpow_sub_one hu.ne']
  rw [h2]
  have : Φ ^ 2 * ((Φ ^ 2 / V) ^ (a / ρ) / (Φ ^ 2 / V) * N) =
      V * ((Φ ^ 2 / V) ^ (a / ρ) * N) := by
    field_simp
  rw [this, h1]

theorem le_eLpNorm_count {g : (Fin 6 → ℤ) → ℝ≥0∞} (hg : ∀ x, g x < ⊤) {p : ℝ≥0∞} (hp : p ≠ 0)
    (x : Fin 6 → ℤ) : g x ≤ eLpNorm (fun y => (g y).toReal) p Measure.count := by
  have h := eNorm_le_eLpNorm_count (fun y => (g y).toReal) x hp
  rwa [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hg x).ne] at h

theorem core_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (k : ℕ) (hk : 1 ≤ k) (Cm Cb : ℝ) (hCm : 0 ≤ Cm) (hCb : 0 < Cb)
    (hvb : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤
      ENNReal.ofReal Cm)
    (q₀ ρ : ℝ) (hq₀ : 2 < q₀) (hρ : q₀ / 2 ≤ ρ)
    (htree : ∀ g' : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, g' x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2)
          (ENNReal.ofReal (k : ℝ)) (rootedLaw L β) ≤
        ENNReal.ofReal (Cb * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g' x).toReal))
    (g : (Fin 6 → ℤ) → ℝ≥0∞) (hg : ∀ x, g x < ⊤) :
    eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
        (ENNReal.ofReal (k : ℝ)) (rootedLaw L β) ≤
      ENNReal.ofReal ((Cm ^ ((k : ℝ)⁻¹) + Cb) * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / (2 * ρ))) *
        (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ (q₀ / ρ) *
        scaledNorm L β (ENNReal.ofReal ρ) (fun x => (g x).toReal) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hV : 0 < flowV L β := flowV_pos hβ'
  have hζ : zetaReal L β = flowV L β * chiReal L β ^ 2 := by
    unfold flowV; field_simp
  have ha : 0 < q₀ / 2 := by linarith
  have hρpos : 0 < ρ := ha.trans_le hρ
  have hs : 0 < corrLength L β ^ 6 := pow_pos hξ 6
  have hq : q₀ / (2 * ρ) = (q₀ / 2) / ρ := by field_simp
  have hq2 : q₀ / ρ = 2 * ((q₀ / 2) / ρ) := by field_simp
  have hspos : 0 < q₀ / ρ := by positivity
  rw [hq]
  generalize hΦdef : eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β) = Φ at htree ⊢
  set N := scaledNorm L β (ENNReal.ofReal ρ) (fun x => (g x).toReal) with hNdef
  set X := eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
    (ENNReal.ofReal (k : ℝ)) (rootedLaw L β) with hXdef
  have hCm' : 0 ≤ Cm ^ ((k : ℝ)⁻¹) := Real.rpow_nonneg hCm _
  have hCf : 0 < (Cm ^ ((k : ℝ)⁻¹) + Cb) * chiReal L β ^ 2 / corrLength L β ^ 6 *
      flowV L β ^ (1 - (q₀ / 2) / ρ) := by positivity
  set Cf := (Cm ^ ((k : ℝ)⁻¹) + Cb) * chiReal L β ^ 2 / corrLength L β ^ 6 *
      flowV L β ^ (1 - (q₀ / 2) / ρ) with hCfdef
  have hΦs : Φ ≠ 0 → Φ ^ (q₀ / ρ) ≠ 0 := fun h0 h => by
    rcases ENNReal.rpow_eq_zero_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h0 h1
    · linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hΦ0 : Φ = 0
  · calc X ≤ _ := htree g hg
      _ = 0 := by rw [hΦ0]; simp
      _ ≤ _ := zero_le
  have hcne : ENNReal.ofReal Cf ≠ 0 := (ENNReal.ofReal_pos.2 hCf).ne'
  by_cases hN0 : N = 0
  · have hE : eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal ρ) Measure.count = 0 := by
      have h := hN0
      simp only [hNdef, scaledNorm] at h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hξ _)).ne'
      · exact h
    have hg0 : ∀ x, g x ≤ ENNReal.ofReal 0 := fun x => by
      have := le_eLpNorm_count hg (p := ENNReal.ofReal ρ) (by simpa using hρpos) x
      rwa [hE, ← ENNReal.ofReal_zero] at this
    have := lower_part hβ k hk Cm hvb g 0 hg0
    calc X ≤ _ := this
      _ = 0 := by simp
      _ ≤ _ := zero_le
  by_cases hNtop : N = ⊤
  · rw [hNtop, ENNReal.mul_top (mul_ne_zero hcne (hΦs hΦ0))]
    exact le_top
  by_cases hΦtop : Φ = ⊤
  · rw [hΦtop, ENNReal.top_rpow_of_pos hspos, ENNReal.mul_top hcne, ENNReal.top_mul hN0]
    exact le_top
  clear_value N X
  obtain ⟨Nr, hNr, hNeq⟩ : ∃ Nr : ℝ, 0 < Nr ∧ N = ENNReal.ofReal Nr :=
    ⟨N.toReal, ENNReal.toReal_pos hN0 hNtop, (ENNReal.ofReal_toReal hNtop).symm⟩
  obtain ⟨Φr, hΦr, hΦeq⟩ : ∃ Φr : ℝ, 0 < Φr ∧ Φ = ENNReal.ofReal Φr :=
    ⟨Φ.toReal, ENNReal.toReal_pos hΦ0 hΦtop, (ENNReal.ofReal_toReal hΦtop).symm⟩
  subst hΦeq
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (Φr ^ 2 / flowV L β) ^ ((q₀ / 2) / ρ) * Nr := ⟨_, rfl⟩
  have hhpos : 0 < h := by rw [hh]; positivity
  obtain ⟨hk1, hk2⟩ := key_real hV hΦr hNr ha hρpos
  rw [← hh] at hk1 hk2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = h / corrLength L β ^ 6 := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht]; positivity
  have hst : corrLength L β ^ 6 * t = h := by rw [ht]; field_simp
  have hup := upper_scaledNorm_le L β hξ hg (a := q₀ / 2) (ρ := ρ) (t := t) ha hρ htpos
  rw [hst, ← hNdef] at hup
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = scaledNorm L β (ENNReal.ofReal (q₀ / 2))
      (fun x => (upperPart g t x).toReal) := ⟨_, rfl⟩
  rw [← hYdef] at hup
  have hY : Y ≤ ENNReal.ofReal (((h ^ (q₀ / 2 - ρ)) * Nr ^ ρ) ^ (1 / (q₀ / 2))) := by
    calc Y = (Y ^ (q₀ / 2)) ^ (q₀ / 2)⁻¹ := (ENNReal.rpow_rpow_inv ha.ne' Y).symm
      _ ≤ (ENNReal.ofReal (h ^ (q₀ / 2 - ρ)) * N ^ ρ) ^ (q₀ / 2)⁻¹ :=
          ENNReal.rpow_le_rpow hup (inv_nonneg.2 ha.le)
      _ = _ := by
          rw [hNeq, ENNReal.ofReal_rpow_of_nonneg hNr.le hρpos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hhpos.le _),
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hhpos.le _)
              (Real.rpow_nonneg hNr.le _)) (inv_nonneg.2 ha.le), one_div]
  have hsplit : (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2) =
      (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum (lowerPart g t) p.1 p.2) +
        (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum (upperPart g t) p.1 p.2) := by
    funext p
    simp only [Pi.add_apply, testedSum]
    rw [← tsum_add]
    exact tsum_congr fun v => congrFun (lowerPart_add_upperPart g t) _
  have hp1 : 1 ≤ ENNReal.ofReal (k : ℝ) := ENNReal.one_le_ofReal.2 (by exact_mod_cast hk)
  have hlow := lower_part hβ k hk Cm hvb (lowerPart g t) t (lowerPart_le g t)
  have hupp := htree (upperPart g t) (upperPart_lt_top hg t)
  rw [← hYdef] at hupp
  have hXle : X ≤ ENNReal.ofReal (zetaReal L β * t) * ENNReal.ofReal Cm ^ ((k : ℝ)⁻¹) +
      ENNReal.ofReal (Cb * chiReal L β ^ 2 / corrLength L β ^ 6) * ENNReal.ofReal Φr ^ 2 *
        ENNReal.ofReal (((h ^ (q₀ / 2 - ρ)) * Nr ^ ρ) ^ (1 / (q₀ / 2))) := by
    calc X = eLpNorm ((fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum (lowerPart g t) p.1 p.2) +
        (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum (upperPart g t) p.1 p.2))
          (ENNReal.ofReal (k : ℝ)) (rootedLaw L β) := by rw [hXdef, hsplit]
      _ ≤ _ := eLpNorm_add_le hp1
      _ ≤ _ := add_le_add hlow (hupp.trans (by gcongr))
  refine hXle.trans ?_
  have hCmr : ENNReal.ofReal Cm ^ ((k : ℝ)⁻¹) = ENNReal.ofReal (Cm ^ ((k : ℝ)⁻¹)) :=
    ENNReal.ofReal_rpow_of_nonneg hCm (inv_nonneg.2 hkpos.le)
  have hYr : 0 ≤ ((h ^ (q₀ / 2 - ρ)) * Nr ^ ρ) ^ (1 / (q₀ / 2)) :=
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hhpos.le _) (Real.rpow_nonneg hNr.le _)) _
  have hζpos : 0 < zetaReal L β := by rw [hζ]; positivity
  have hc1 : 0 ≤ Cb * chiReal L β ^ 2 / corrLength L β ^ 6 := by positivity
  have hζt : 0 ≤ zetaReal L β * t := (mul_pos hζpos htpos).le
  have hEq : zetaReal L β * t * Cm ^ ((k : ℝ)⁻¹) +
      Cb * chiReal L β ^ 2 / corrLength L β ^ 6 * Φr ^ 2 *
        ((h ^ (q₀ / 2 - ρ)) * Nr ^ ρ) ^ (1 / (q₀ / 2)) =
      Cf * Φr ^ (2 * ((q₀ / 2) / ρ)) * Nr := by
    rw [hζ, ht, hCfdef]
    linear_combination ((Cm ^ ((k : ℝ)⁻¹)) * chiReal L β ^ 2 / corrLength L β ^ 6) * hk1 +
      (Cb * chiReal L β ^ 2 / corrLength L β ^ 6) * hk2
  have e1 : ENNReal.ofReal (zetaReal L β * t * Cm ^ ((k : ℝ)⁻¹)) =
      ENNReal.ofReal (zetaReal L β * t) * ENNReal.ofReal (Cm ^ ((k : ℝ)⁻¹)) :=
    ENNReal.ofReal_mul hζt
  have e2 : ENNReal.ofReal (Cb * chiReal L β ^ 2 / corrLength L β ^ 6 * Φr ^ 2 *
        ((h ^ (q₀ / 2 - ρ)) * Nr ^ ρ) ^ (1 / (q₀ / 2))) =
      ENNReal.ofReal (Cb * chiReal L β ^ 2 / corrLength L β ^ 6) * ENNReal.ofReal Φr ^ 2 *
        ENNReal.ofReal (((h ^ (q₀ / 2 - ρ)) * Nr ^ ρ) ^ (1 / (q₀ / 2))) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hc1 (sq_nonneg _)), ENNReal.ofReal_mul hc1,
      ENNReal.ofReal_pow hΦr.le]
  have e3 : ENNReal.ofReal (Cf * Φr ^ (2 * ((q₀ / 2) / ρ)) * Nr) =
      ENNReal.ofReal Cf * ENNReal.ofReal Φr ^ (2 * ((q₀ / 2) / ρ)) * ENNReal.ofReal Nr := by
    rw [ENNReal.ofReal_mul (mul_nonneg hCf.le (Real.rpow_nonneg hΦr.le _)),
      ENNReal.ofReal_mul hCf.le, ENNReal.ofReal_rpow_of_nonneg hΦr.le (by positivity)]
  rw [hCmr, hNeq, hq2, ← e1, ← e2, ← ENNReal.ofReal_add (mul_nonneg hζt hCm')
    (mul_nonneg (mul_nonneg hc1 (sq_nonneg _)) hYr), ← e3]
  exact ENNReal.ofReal_le_ofReal hEq.le

theorem core_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (k : ℕ) (hk : 1 ≤ k) (Cm Cb : ℝ) (hCm : 0 ≤ Cm) (hCb : 0 < Cb)
    (hvb : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤
      ENNReal.ofReal Cm)
    (q₀ : ℝ) (Φ : ℝ≥0∞)
    (g : (Fin 6 → ℤ) → ℝ≥0∞) (hg : ∀ x, g x < ⊤) :
    eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
        (ENNReal.ofReal (k : ℝ)) (rootedLaw L β) ≤
      ENNReal.ofReal ((Cm ^ ((k : ℝ)⁻¹) + Cb) * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / (2 * (⊤ : ℝ≥0∞).toReal))) *
        Φ ^ (q₀ / (⊤ : ℝ≥0∞).toReal) *
        scaledNorm L β ⊤ (fun x => (g x).toReal) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hV : 0 < flowV L β := flowV_pos hβ'
  have hζ : zetaReal L β = flowV L β * chiReal L β ^ 2 := by
    unfold flowV; field_simp
  have hs : 0 < corrLength L β ^ 6 := pow_pos hξ 6
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hCm' : 0 ≤ Cm ^ ((k : ℝ)⁻¹) := Real.rpow_nonneg hCm _
  simp only [ENNReal.toReal_top, div_zero, mul_zero, sub_zero, ENNReal.rpow_zero,
    mul_one, Real.rpow_one]
  have hN : scaledNorm L β ⊤ (fun x => (g x).toReal) =
      ENNReal.ofReal (corrLength L β ^ 6) *
        eLpNorm (fun x => (g x).toReal) ⊤ Measure.count := by
    unfold scaledNorm
    simp only [ENNReal.toReal_top, inv_zero, sub_zero, mul_one]
    congr 2
    exact Real.rpow_natCast _ 6
  have hsne : ENNReal.ofReal (corrLength L β ^ 6) ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  by_cases hE : eLpNorm (fun x => (g x).toReal) ⊤ Measure.count = ⊤
  · rw [hN, hE, ENNReal.mul_top hsne, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hg1 : ∀ x, g x ≤ ENNReal.ofReal (eLpNorm (fun x => (g x).toReal) ⊤ Measure.count).toReal :=
    fun x => by
      rw [ENNReal.ofReal_toReal hE]
      exact le_eLpNorm_count hg (by simp) x
  have hlow := lower_part hβ k hk Cm hvb g _ hg1
  refine hlow.trans ?_
  set Et := (eLpNorm (fun x => (g x).toReal) ⊤ Measure.count).toReal with hEt
  have hEt0 : 0 ≤ Et := ENNReal.toReal_nonneg
  rw [hN, ← ENNReal.ofReal_toReal hE, ← hEt, ENNReal.ofReal_rpow_of_nonneg hCm
    (inv_nonneg.2 hkpos.le), ← ENNReal.ofReal_mul (mul_nonneg
      (by rw [hζ]; positivity) hEt0), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hζ]
  have : (Cm ^ ((k : ℝ)⁻¹) + Cb) * chiReal L β ^ 2 / corrLength L β ^ 6 * flowV L β *
      (corrLength L β ^ 6 * Et) = (Cm ^ ((k : ℝ)⁻¹) + Cb) * (flowV L β * chiReal L β ^ 2 * Et) := by
    field_simp
  rw [this]
  have h0 : 0 ≤ flowV L β * chiReal L β ^ 2 * Et := by positivity
  nlinarith [mul_nonneg hCb.le h0]

end Auxiliary343

end Z6
