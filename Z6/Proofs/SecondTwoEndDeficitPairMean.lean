module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.FlowVariables
import Z6.Proofs.SecondTwoEndDeficitPairMeanAux
import Z6.Proofs.SecondTwoEndDeficitPairMeanAux2

/-!
# Mean of the second two-end deficit by a size coupling

The conditional theorem `Z6.second_two_end_deficit_pair_mean_of_inputs` takes the first deficit
mean, the stopped volume moments and the stopped scale window as hypotheses. The coupling
inequality is proved in the helper files from the exposed-cluster identity.
-/

open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology

public section

namespace Z6

set_option linter.unusedVariables false in
/-- The pointwise truncation estimate holds for each fixed tail order and all positive cutoffs. The
mean bound uses the cutoff λ to the power minus ν over two and a sufficiently high order chosen
before the range threshold. -/
theorem second_two_end_deficit_pair_mean_of_inputs
    (h_first_two_end_deficit_pair_mean : ∀ (ν : ℝ) (hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let Md (m : ℕ+) (A F : Set Site) :=
          finLift (fun A' => finLift (clockPairDeficit L β m A') F) A
        (∀ (A F : Finset Site), Disjoint A F → A.Nonempty → F.Nonempty →
          ∀ m : ℕ+, (m = 1 ∨ m = 2) →
            clockPairDeficit L β m A F ≤ attachRate L β 1 A * attachRate L β m F) ∧
        pair (fun A F => ENNReal.ofReal (Md 1 A F)) =
          ENNReal.ofReal (pathDeficit L β 2 / (G ^ 3 * χ ^ 4)) ∧
        pair (fun A F => ENNReal.ofReal (Md 1 A F)) ≤ ENNReal.ofReal (C * lam ^ (1 - ν)))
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
    (ν : ℝ) (hν : 0 < ν) (j : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ Cj > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let ζ := zetaReal L β
        let Md (m : ℕ+) (A F : Set Site) :=
          finLift (fun A' => finLift (clockPairDeficit L β m A') F) A
        (∀ h a a' : ℝ, 0 < h → 0 ≤ a' → a' ≤ a →
          a ^ 2 - a' ^ 2 ≤ 2 * h * ζ * (a - a') + (if h * ζ < a then a ^ 2 else 0)) ∧
        (∀ (A F : Finset Site), Disjoint A F → A.Nonempty → F.Nonempty →
          ∀ h : ℝ, 0 < h → clockPairDeficit L β 2 A F ≤
            2 * h * clockPairDeficit L β 1 A F + Cj * (G ^ 2)⁻¹ * h ^ (-(j : ℤ))) ∧
        pair (fun A F => ENNReal.ofReal (Md 2 A F)) ≤ ENNReal.ofReal (C * lam ^ (1 - ν)) := by
  -- the tail order used for the mean bound, chosen from ν only
  set j' : ℕ := ⌈4 / ν⌉₊ with hj'
  have hj4 : 4 ≤ ν * j' := by
    have : 4 / ν ≤ j' := Nat.le_ceil _
    rw [div_le_iff₀ hν] at this
    linarith
  obtain ⟨C₁, hC₁, L₁, hmom⟩ := h_stopped_normalized_volume_moments (j + j' + 2) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨c, hc, Ct, hCt, Cw, -, Ca, -, L₂, hwin⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨C₃, hC₃, L₃, hfirst⟩ :=
    h_first_two_end_deficit_pair_mean (ν / 2) (half_pos hν) δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨C₁, hC₁, 2 * C₃ + C₁ * (c ^ 2)⁻¹ * Ct ^ (ν * j' / 2 - 0.574 - (1 - ν)) + 1,
    by positivity, max (max L₁ L₂) (max L₃ 1), ?_⟩
  intro L hL T hH β hβ hs hT
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
  have hLa : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLb : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLc : L₃ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  intro Site G χ lam pair ζ Md
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hζ1 : 1 ≤ ζ := one_le_zetaReal hβ'
  have hζ : 0 < ζ := zero_lt_one.trans_le hζ1
  have hχ : 0 < χ := chiReal_pos hβ'
  -- volume moments
  have hz := hmom L hLa T hH β hβ hs hT
  have hVk : ∀ k : ℕ, 1 ≤ k → k ≤ j + j' + 2 →
      (volumeMoment L β k).toReal ≤ C₁ * (χ * ζ ^ (k - 1)) := by
    intro k hk1 hk2
    have := (hz k hk1 hk2).2.1
    have hpos : 0 < χ * ζ ^ (k - 1) := mul_pos hχ (pow_pos hζ _)
    exact (div_le_iff₀ hpos).mp this
  have hVj : (volumeMoment L β (j + 2)).toReal ≤ C₁ * (χ * ζ ^ (j + 1)) := by
    have := hVk (j + 2) (by omega) (by omega)
    simpa using this
  have hVj' : (volumeMoment L β (j' + 2)).toReal ≤ C₁ * (χ * ζ ^ (j' + 1)) := by
    have := hVk (j' + 2) (by omega) (by omega)
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · intro h a a' hh ha' haa
    exact Auxiliary534.real_coupling h a a' ζ hh (zero_le_one.trans hζ1) ha' haa
  · intro A F _ hA hF h hh
    exact Auxiliary534.clock_pair_bound hβ hζ A F hA hF h hh j C₁ hC₁.le hVj
  · -- the window supplies G ≥ c λ^0.287 and λ ≤ Ct
    have hs0 : 0 ≤ entryS0 L := by unfold entryS0; positivity
    have hs2 : entryS0 L / 2 ≤ flowTime L β := by linarith
    have hw := (hwin L hLb T hH).2.2 β hβ hs2 hT
    obtain ⟨hb1, -, hCtl, hGc, -⟩ := hw
    have hb0 : (0 : ℝ) < β := by linarith
    have hlam : 0 < lam := flowLambda_pos hL1 hb0 hβ'
    have hlamC : lam ≤ Ct := by
      have h1 := one_le_entryR hL1
      have h2 : 1 ≤ flowTime L β := by
        have : 1 ≤ entryS0 L := by unfold entryS0; nlinarith
        linarith
      rw [le_div_iff₀ hlam] at hCtl
      nlinarith
    have hfirst' := hfirst L hLc T hH β hβ hs hT
    obtain ⟨-, -, hf3⟩ := hfirst'
    have hh : 0 < lam ^ (-(ν / 2)) := Real.rpow_pos_of_pos hlam _
    have hpair := Auxiliary534.pair_second_le hL1 hβ hζ _ hh j' C₁ hC₁.le hVj'
    have hmain := Auxiliary534.final_arith ν hν lam G c Ct C₁ C₃ j' hj4 hlam hlamC hc hGc hC₁.le hC₃.le
    calc pair (fun A F => ENNReal.ofReal (Md 2 A F)) ≤ _ := hpair
      _ ≤ ENNReal.ofReal (2 * lam ^ (-(ν / 2))) * ENNReal.ofReal (C₃ * lam ^ (1 - ν / 2)) +
          ENNReal.ofReal (C₁ * (G ^ 2)⁻¹ * (lam ^ (-(ν / 2))) ^ (-(j' : ℤ))) := by
          gcongr
          exact hf3
      _ = ENNReal.ofReal (2 * lam ^ (-(ν / 2)) * (C₃ * lam ^ (1 - ν / 2)) +
          C₁ * (G ^ 2)⁻¹ * (lam ^ (-(ν / 2))) ^ (-(j' : ℤ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := Real.rpow_pos_of_pos hlam (1 - ν)
          nlinarith [hmain]

end Z6

end
