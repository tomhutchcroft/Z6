module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.TripleContactPairMoments

/-!
# Hundredth moment of the common boundary weight

We combine the rooted row reduction and the scale sum, using the stopped window and the scale
exponent comparison to absorb the powers of G and V.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- Compare one power product with the common denominator, retaining a gain of 1/20. -/
private theorem power_product {d G V k : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hk : 0 < k) (hk₁ : k ≤ 1)
    (hG : k * d ^ (0.287 : ℝ) ≤ G) (hV : k * d ^ (0.574 : ℝ) ≤ V)
    (b p q : ℝ) (hp : 0 ≤ p) (hp₂ : p ≤ 2) (hq : 0 ≤ q) (hq₃ : q ≤ 3)
    (hexp : 1 / 20 + 0.287 * (2 - p) + 0.574 * (3 - q) ≤ b) :
    d ^ b * G ^ p * V ^ q ≤ (k ^ 5)⁻¹ * d ^ (1 / 20 : ℝ) * (G ^ 2 * V ^ 3) := by
  have hG₀ : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hV₀ : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hrest : k ^ 5 * d ^ b ≤ d ^ (1 / 20 : ℝ) * G ^ (2 - p) * V ^ (3 - q) := by
    calc
      k ^ 5 * d ^ b ≤ k ^ ((2 - p) + (3 - q)) *
          d ^ (1 / 20 + 0.287 * (2 - p) + 0.574 * (3 - q)) := by
        rw [← Real.rpow_ofNat k 5]
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hk hk₁ (by linarith))
          (Real.rpow_le_rpow_of_exponent_ge hd hd₁ hexp) (by positivity) (by positivity)
      _ = d ^ (1 / 20 : ℝ) * (k * d ^ (0.287 : ℝ)) ^ (2 - p) *
          (k * d ^ (0.574 : ℝ)) ^ (3 - q) := by
        rw [Real.rpow_add hk, Real.rpow_add hd, Real.rpow_add hd,
          Real.rpow_mul hd.le 0.287, Real.rpow_mul hd.le 0.574,
          Real.mul_rpow hk.le (by positivity), Real.mul_rpow hk.le (by positivity)]
        ring
      _ ≤ _ := by
        have hp' := sub_nonneg.mpr hp₂
        have hq' := sub_nonneg.mpr hq₃
        gcongr
  rw [mul_assoc (k ^ 5)⁻¹, le_inv_mul_iff₀ (by positivity : 0 < k ^ 5)]
  calc
    _ = k ^ 5 * d ^ b * G ^ p * V ^ q := by ring
    _ ≤ d ^ (1 / 20 : ℝ) * G ^ (2 - p) * V ^ (3 - q) * G ^ p * V ^ q := by gcongr
    _ = d ^ (1 / 20 : ℝ) * (G ^ 2 * V ^ 3) := by
      rw [Real.rpow_sub hG₀, Real.rpow_sub hV₀, Real.rpow_ofNat, Real.rpow_ofNat]
      field_simp

/-- The two contributions for a fixed pair of row types. -/
private theorem pair_bound {L : ℕ} {β : ℝ≥0} {d G V k : ℝ}
    (heq : flowLambda L β = d) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hk : 0 < k) (hk₁ : k ≤ 1)
    (hG : k * d ^ (0.287 : ℝ) ≤ G) (hV : k * d ^ (0.574 : ℝ) ≤ V)
    (i j : Fin 2) :
    let a := twoSourceExponent
    let h := twoSourceHeight L β
    d ^ (2 - 1 / 2000 : ℝ) * (h j * (h i ^ (1 / (1 + a i)) *
      G ^ (a i / (1 + a i)) * V ^ (a j / 2) + h i * V ^ ((a i + a j) / 2))) ≤
      2 * ((k ^ 5)⁻¹ * d ^ (1 / 20 : ℝ) * (G ^ 2 * V ^ 3)) := by
  intro a h
  let γ : Fin 2 → ℝ := ![0, 7 / 100]
  have hh (r : Fin 2) : h r = d ^ γ r := by
    fin_cases r <;> simp [h, γ, twoSourceHeight, heq]
  have hpa : 0 ≤ a i / (1 + a i) := by fin_cases i <;> norm_num [a, twoSourceExponent]
  have hpb : a i / (1 + a i) ≤ 2 := by fin_cases i <;> norm_num [a, twoSourceExponent]
  have hqa : 0 ≤ a j / 2 := by fin_cases j <;> norm_num [a, twoSourceExponent]
  have hqb : a j / 2 ≤ 3 := by fin_cases j <;> norm_num [a, twoSourceExponent]
  have h₁ := power_product hd hd₁ hk hk₁ hG hV
    (2 - 1 / 2000 + γ j + γ i * (1 / (1 + a i))) (a i / (1 + a i)) (a j / 2)
    hpa hpb hqa hqb (by fin_cases i <;> fin_cases j <;> norm_num [a, γ, twoSourceExponent])
  have h₂ := power_product hd hd₁ hk hk₁ hG hV
    (2 - 1 / 2000 + γ j + γ i) 0 ((a i + a j) / 2) le_rfl (by norm_num)
    (by fin_cases i <;> fin_cases j <;> norm_num [a, twoSourceExponent])
    (by fin_cases i <;> fin_cases j <;> norm_num [a, twoSourceExponent])
    (by fin_cases i <;> fin_cases j <;> norm_num [a, γ, twoSourceExponent])
  rw [Real.rpow_add hd, Real.rpow_add hd, Real.rpow_mul hd.le] at h₁
  rw [Real.rpow_add hd, Real.rpow_add hd, Real.rpow_zero, mul_one] at h₂
  rw [hh j, hh i, two_mul]
  exact le_trans (le_of_eq (by ring)) (add_le_add h₁ h₂)

/-- Sum the eight power products and the remainder, then put back the prefactor. -/
private theorem scale_estimate {L : ℕ} {β : ℝ≥0} {d G V k A B : ℝ}
    (heq : flowLambda L β = d) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hk : 0 < k) (hk₁ : k ≤ 1)
    (hG : k * d ^ (0.287 : ℝ) ≤ G) (hV : k * d ^ (0.574 : ℝ) ≤ V)
    (hA : 0 < A) (hB : 0 < B) :
    let a := twoSourceExponent
    let h := twoSourceHeight L β
    A * d ^ 2 / (G ^ 2 * V ^ 3) * (B * d ^ (-(1 / 2000 : ℝ)) *
      (∑ i : Fin 2, ∑ j : Fin 2, h j * (h i ^ (1 / (1 + a i)) *
        G ^ (a i / (1 + a i)) * V ^ (a j / 2) + h i * V ^ ((a i + a j) / 2))) + B * d ^ 3) ≤
      (9 * A * B * (k ^ 5)⁻¹) * d ^ (1 / 20 : ℝ) := by
  intro a h
  have hG₀ : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hV₀ : 0 < V := lt_of_lt_of_le (by positivity) hV
  let R := (k ^ 5)⁻¹ * d ^ (1 / 20 : ℝ) * (G ^ 2 * V ^ 3)
  let F (i j : Fin 2) := h j * (h i ^ (1 / (1 + a i)) *
    G ^ (a i / (1 + a i)) * V ^ (a j / 2) + h i * V ^ ((a i + a j) / 2))
  have hsum : d ^ (2 - 1 / 2000 : ℝ) * (∑ i, ∑ j, F i j) ≤ 8 * R := by
    calc
      _ = ∑ i, ∑ j, d ^ (2 - 1 / 2000 : ℝ) * F i j := by simp only [Finset.mul_sum]
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, 2 * R :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          pair_bound heq hd hd₁ hk hk₁ hG hV i j
      _ = _ := by simp only [Fin.sum_univ_two]; ring
  have htail : d ^ (5 : ℝ) ≤ R := by
    have ht := power_product hd hd₁ hk hk₁ hG hV 5 0 0 le_rfl (by norm_num)
      le_rfl (by norm_num) (by norm_num)
    simpa only [Real.rpow_zero, mul_one] using ht
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < G ^ 2 * V ^ 3)]
  calc
    _ = A * B * (d ^ (2 - 1 / 2000 : ℝ) * (∑ i, ∑ j, F i j) + d ^ (5 : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hd, Real.rpow_ofNat, Real.rpow_ofNat]
      unfold F
      ring
    _ ≤ A * B * (8 * R + R) := mul_le_mul_of_nonneg_left (add_le_add hsum htail) (by positivity)
    _ = _ := by unfold R; ring

/-- Use the scale comparison for G and the stopped-window inequality for V. -/
private theorem scale_lower_bounds {δ d c G V b : ℝ}
    (hδ : δ ≤ 1e-8) (hd : 0 < d) (hd₁ : d ≤ 1) (hc : 0 < c)
    (hG : c * d ^ (2 / 7 + 8 * δ) ≤ G) (hb : 1 / 2 ≤ b) (hV : b ^ 2 * G ^ 2 ≤ V) :
    let k := min 1 (min c (c ^ 2 / 4))
    k * d ^ (0.287 : ℝ) ≤ G ∧ k * d ^ (0.574 : ℝ) ≤ V := by
  intro k
  have hG' : c * d ^ (0.287 : ℝ) ≤ G :=
    le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith only [hδ] :
        2 / 7 + 8 * δ ≤ 0.287)) hc.le) hG
  have hkc : k ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hkv : k ≤ c ^ 2 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(mul_le_mul_of_nonneg_right hkc (by positivity)).trans hG', ?_⟩
  calc
    k * d ^ (0.574 : ℝ) ≤ (c ^ 2 / 4) * d ^ (0.574 : ℝ) :=
      mul_le_mul_of_nonneg_right hkv (by positivity)
    _ = (1 / 2 : ℝ) ^ 2 * (c * d ^ (0.287 : ℝ)) ^ 2 := by
      rw [show (0.574 : ℝ) = 0.287 * 2 by norm_num, Real.rpow_mul hd.le, Real.rpow_ofNat]
      ring
    _ ≤ b ^ 2 * G ^ 2 := by gcongr
    _ ≤ V := hV

theorem common_boundary_hundredth_moment_of_inputs
    (h_common_boundary_rooted_row_reduction :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let V := flowV L β
            let d := flowLambda L β
            let κ := boundaryOverlapWeight L β
            let rowNorm (g : (Fin 6 → ℤ) → ℝ≥0∞) (m : ℝ) :=
              (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m)
            let Jμ (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) *
              ENNReal.ofReal (normalizedTwoPoint L β (x - z))
            let Φ (x : Fin 6 → ℤ) := ENNReal.ofReal (corrLength L β ^ 6) * Jμ x *
              ∑' z, Jμ z * ENNReal.ofReal (markedKernel L β (x - z))
            volumeBiased L β (fun A => κ A ^ (100 : ℕ)) ^ (1/100 : ℝ) ≤
              ENNReal.ofReal (C * d ^ 2 / (G ^ 2 * V ^ 3)) * rowNorm Φ 100)
    (h_common_boundary_scale_sum :
      ∀ (ε : ℝ) (_ : 0 < ε)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let V := flowV L β
            let d := flowLambda L β
            let rowNorm (g : (Fin 6 → ℤ) → ℝ≥0∞) (m : ℝ) :=
              (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m)
            let Jμ (x : Fin 6 → ℤ) := ∑' z, ENNReal.ofReal (interaction L z) *
              ENNReal.ofReal (normalizedTwoPoint L β (x - z))
            let Φ (x : Fin 6 → ℤ) := ENNReal.ofReal (corrLength L β ^ 6) * Jμ x *
              ∑' z, Jμ z * ENNReal.ofReal (markedKernel L β (x - z))
            let a := twoSourceExponent
            let h := twoSourceHeight L β
            rowNorm Φ 100 ≤ ENNReal.ofReal (C * d ^ (-ε) *
              (∑ i : Fin 2, ∑ j : Fin 2, h j * (h i ^ (1 / (1 + a i)) *
                G ^ (a i / (1 + a i)) * V ^ (a j / 2) + h i * V ^ ((a i + a j) / 2))) + C * d ^ 3))
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (_ : 0 ≤ W) (_ : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1),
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
    (h_scale_exponent_lower_bound :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1)
        (_ : δ ≤ 1e-8),
        ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
            flowTime L βt ≤ T →
            c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ := boundaryOverlapWeight L β
        volumeBiased L β (fun A => κ A ^ (100 : ℕ)) ^ (1/100 : ℝ) ≤
          ENNReal.ofReal (C * d ^ (1/20 : ℝ)) := by
  obtain ⟨A, hA, LA, hred⟩ :=
    h_common_boundary_rooted_row_reduction δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨B, hB, LB, hsum⟩ :=
    h_common_boundary_scale_sum (1 / 2000) (by norm_num) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨_, _, _, _, _, _, _, _, LW, hw⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨c, hc, LG, hg⟩ := h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  let k := min 1 (min c (c ^ 2 / 4))
  have hk : 0 < k := by unfold k; positivity
  have hk₁ : k ≤ 1 := min_le_left _ _
  refine ⟨9 * A * B * (k ^ 5)⁻¹, by positivity,
    max (max LA LB) (max (max LW LG) (max 1 ⌈c₀⁻¹⌉₊)), ?_⟩
  intro L hL T H β hβ hs ht
  obtain ⟨hAB, hrest⟩ := max_le_iff.mp hL
  obtain ⟨hLA, hLB⟩ := max_le_iff.mp hAB
  obtain ⟨hWG, hLc⟩ := max_le_iff.mp hrest
  obtain ⟨hLW, hLG⟩ := max_le_iff.mp hWG
  obtain ⟨hL₁, hLc₀⟩ := max_le_iff.mp hLc
  obtain ⟨hd, hd₁⟩ := Auxiliary242.lambda_le_one hL₁ hLc₀ H hβ hs ht
  have hs' : entryS0 L / 2 ≤ flowTime L β :=
    (half_le_self (show 0 ≤ entryS0 L from sq_nonneg _)).trans hs
  obtain ⟨hb, _, _, _, hv, _⟩ := (hw L hLW T H).2.2 β hβ hs' ht
  obtain ⟨hG, hV⟩ := scale_lower_bounds hδ hd hd₁ hc (hg L hLG T H β hβ hs ht) hb hv
  have hV₀ : 0 < flowV L β := lt_of_lt_of_le (by positivity) hV
  refine (hred L hLA T H β hβ hs ht).trans ?_
  refine (mul_le_mul_right (hsum L hLB T H β hβ hs ht) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (scale_estimate (L := L) (β := β) rfl hd hd₁ hk hk₁ hG hV hA hB)

end Z6

end
