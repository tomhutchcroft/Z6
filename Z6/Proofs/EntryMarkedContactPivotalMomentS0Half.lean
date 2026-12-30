module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.MarkedContactShortStretchMomentAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Spatial.PivotalPathSwitchingAux

/-! # Marked contact pivotal moments on the entry history (range s0/2) -/

public section

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

private theorem s0half_square_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

set_option linter.unusedVariables false in
/-- The marked measure is evaluated by exposing `C` first, summing out its volume vertex and its
endpoints of the ordered contact bonds via `attachWeight`, and keeping the exterior configuration,
the contact ends in `A`, and its volume vertex `w`. -/
theorem entry_marked_contact_pivotal_moment_of_inputs_s0half
    (h_pivotal_volume_moment_bound : ∀ (j : ℕ) (hj : 1 ≤ j),
      ∃ C : ℝ,
        ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
        ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let z := volumeBiased L β (fun A =>
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
        (∫⁻ ω, ∑' v : clusterOff U ω u,
            ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
              ∂percolationMeasure L β) ≤
          ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
            (1 + z) ^ (1 / 2 : ℝ))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          (let Δ := flowTime L βt - entryS0 L
          let lambda₀ := flowLambda L β₀
          let lambdaT := flowLambda L βt
          lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
          (let θ₀ := (3 + δ) / (21 / 2 - δ)
          θ₀ < 0.287 ∧
          flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
          c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
      (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
        |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
        (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
          flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
          flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
        (∀ βs : ℝ≥0, βs ≤ βt →
          flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
          let d := flowLambda L βt
          let ε := Cw * d * Real.log (1 / d)
          let h := flowTime L βt - flowTime L βs
          flowLambda L βs ≤ 2 * d ∧
          |flowG L βs / flowG L βt - 1| ≤ ε ∧
          |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
          |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
        (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
          flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
        c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
        (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
        (let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
        let E := rootBracket L β (fun ω A =>
          ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
              (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
        lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
        p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
        (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := flowG L β * chiReal L β / aβ
        nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (r : ℕ) (hr : 1 ≤ r)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
        let ν (j : ℕ)
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
              (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω,
              ∑' A : clustersOff C ω,
                ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                  (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                    ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
              ∂percolationMeasure L β) C) /
            ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        ∀ (j : ℕ), 1 ≤ j → ∀ i : Fin (j + 1),
          ν j (fun ω _ u w =>
              ENNReal.ofReal (((pivotalDist ω (u i) w : ℝ) / nχ) ^ r)) ≤
            ENNReal.ofReal (C₁ * G ^ (-(1 / 2) : ℝ) * flowB L β ^ r) *
              (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
              (1 + z (2 * r + 2)) ^ (1 / 4 : ℝ) := by
  -- The direct contact estimate makes the order-dependent input threshold unnecessary.
  clear hδ
  obtain ⟨C, hC⟩ := h_pivotal_volume_moment_bound (2 * r) (by omega)
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₀, hwindow⟩ :=
    h_stopped_scale_window 0 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  let D : ℝ := Real.sqrt (max C 0) * 2 ^ r
  refine ⟨D, max 1 L₀, ?_⟩
  intro L hL T history β hβ hentry hT G χ pair Y Z z ν a nχ j hj i
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hhalf : entryS0 L / 2 ≤ flowTime L β := hentry
  have hβhalf := (hwindow L ((le_max_right _ _).trans hL) T history).2.2 β hβ hhalf hT |>.1
  have hβr : 0 < (β : ℝ) := by linarith
  have hβnn : 0 < β := NNReal.coe_pos.mp hβr
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG : 0 < G := Auxiliary243.flowG_pos hL₁ hβ
  have hχ : 0 < χ := chiReal_pos hsub
  have ha : 0 < a :=
    div_pos (entryJ_pos hL₁)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβr (entryJ_pos hL₁))))
  have hnχ : 0 < nχ := div_pos (mul_pos hG hχ) ha
  have hζ : 0 ≤ zetaReal L β := zero_le_one.trans (one_le_zetaReal hsub)
  let B := flowB L β
  have hB : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) hG.le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let scale := ((β : ℝ) * (G * χ))⁻¹
  have hscale : 0 ≤ scale := inv_nonneg.mpr (mul_nonneg hβr.le (mul_nonneg hG.le hχ.le))
  have hscale_eq : scale * Real.sqrt (zetaReal L β) = B / (β : ℝ) := by
    dsimp only [scale, B]
    rw [flowB, flowV, Real.sqrt_div hζ, Real.sqrt_sq hχ.le]
    change ((β : ℝ) * (G * χ))⁻¹ * Real.sqrt (zetaReal L β) =
      Real.sqrt (zetaReal L β) / χ / G / (β : ℝ)
    rw [div_div, div_div, ← div_eq_inv_mul]
    congr 1
    ring
  have hscale_le : scale * Real.sqrt (zetaReal L β) ≤ 2 * B := by
    rw [hscale_eq, div_le_iff₀ hβr]
    nlinarith only [mul_nonneg hB (sub_nonneg.mpr hβhalf)]
  have hζpow : zetaReal L β ^ (((2 * r : ℕ) : ℝ) / 2) =
      Real.sqrt (zetaReal L β) ^ (2 * r) := by
    rw [pow_mul _ 2 r, Real.sq_sqrt hζ, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hDpow : (D * B ^ r) ^ 2 = max C 0 * (2 * B) ^ (2 * r) := by
    rw [show D * B ^ r = Real.sqrt (max C 0) * (2 * B) ^ r by
      simp only [D, mul_pow, mul_assoc]]
    rw [mul_pow, Real.sq_sqrt (le_max_right C 0), pow_mul']
  have hcoeff : scale ^ (2 * r) * (C * zetaReal L β ^ (((2 * r : ℕ) : ℝ) / 2)) ≤
      (D * B ^ r) ^ 2 := by
    calc
      _ ≤ scale ^ (2 * r) * (max C 0 * zetaReal L β ^ (((2 * r : ℕ) : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hζ _)) (by positivity)
      _ = max C 0 * (scale * Real.sqrt (zetaReal L β)) ^ (2 * r) := by
        rw [hζpow, mul_pow]
        ring
      _ ≤ max C 0 * (2 * B) ^ (2 * r) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hscale (Real.sqrt_nonneg _)) hscale_le _) (le_max_right C 0)
      _ = _ := hDpow.symm
  let F (ω : Config) (u w : Site) := ENNReal.ofReal (((pivotalDist ω u w : ℝ) / nχ) ^ r)
  have hF (u w : Site) : Measurable (fun ω => F ω u w) :=
    (measurable_from_nat (f := fun k => ENNReal.ofReal (((k : ℝ) / nχ) ^ r))).comp
      (Auxiliary107.pivotalDist_measurable u w)
  let E := ENNReal.ofReal ((D * B ^ r) ^ 2) * (1 + z (2 * r + 2)) ^ (1 / 2 : ℝ)
  have hE (U : Finset Site) (u : Site) :
      (∫⁻ ω, ∑' w : clusterOff U ω u, F (closeAt U ω) u w ^ 2
        ∂percolationMeasure L β) ≤ susceptibility L β * E := by
    have hsplit (ω : Config) (w : Site) :
        F ω u w ^ 2 = ENNReal.ofReal (scale ^ (2 * r)) *
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist ω u w) ^ (2 * r)) := by
      have hnonneg : 0 ≤ ((pivotalDist ω u w : ℝ) / nχ) ^ r := by positivity
      dsimp only [F]
      rw [← ENNReal.ofReal_pow hnonneg 2, ← pow_mul', ← ENNReal.ofReal_mul (pow_nonneg hscale _),
        ← mul_pow]
      have hx : (pivotalDist ω u w : ℝ) / nχ = scale * ((β : ℝ) * a * pivotalDist ω u w) := by
        dsimp only [nχ, scale]
        field_simp [hG.ne', hχ.ne', ha.ne', hβr.ne']
      rw [hx]
    have hzindex : 2 * r + 2 - 1 = 2 * r + 1 := by omega
    have hvol :
        (∫⁻ ω, ∑' w : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u w) ^ (2 * r))
          ∂percolationMeasure L β) ≤
          ENNReal.ofReal (C * zetaReal L β ^ (((2 * r : ℕ) : ℝ) / 2)) * susceptibility L β *
            (1 + z (2 * r + 2)) ^ (1 / 2 : ℝ) := by
      simpa only [z, Z, hzindex] using hC L hL₁ β hβnn U u hβ
    simp_rw [hsplit, ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hvol _).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hscale _)]
    exact (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoeff) _) _).trans
      (le_of_eq (by dsimp only [E]; ac_rfl))
  have hmarked := Auxiliary88.marked_contact_cs hL₁ hβ j i F hF E hE
  change ν j (fun ω _ u w => F ω (u i) w) ≤ _
  refine hmarked.trans_eq ?_
  change ENNReal.ofReal (G ^ (-(1 / 2) : ℝ)) * (pair (fun A C => Y A C ^ (2 * j))) ^
    (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) = _
  dsimp only [E]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
    ENNReal.ofReal_pow (mul_nonneg hD (pow_nonneg hB _)), s0half_square_half]
  rw [ENNReal.ofReal_mul (mul_nonneg hD (Real.rpow_nonneg hG.le _))]
  rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul hD]
  ac_rfl

end Z6
