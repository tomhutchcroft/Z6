module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.SpatialWeightAndResolvedContactPairMomentsAux
public import Z6.Proofs.SpatialWeightAndResolvedContactPairMomentsAux2
public import Z6.Proofs.SpatialWeightAndResolvedContactPairMomentsAux3
public import Z6.Proofs.SpatialWeightAndResolvedContactPairMomentsAux4
import Z6.Assembly.RangeLeCorrLengthHistory
import Z6.Assembly.SpatialMomentFlow
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ChiBijection
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Spatial weight and resolved one-contact pair moments -/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
open Auxiliary583

set_option linter.unusedVariables false in
/-- The resolved one-contact law keeps one uniform mark in each cluster. The first mark represents the
origin after rerooting. The two pivotal counts are computed in their respective clusters,
including the effective exterior cluster. -/
theorem spatial_weight_and_resolved_contact_pair_moments_of_inputs
    (h_uniform_spatial_moments : ∀ (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
            C * corrLength L βt ^ (2 * n) ∧
          volumeBiased L βt (finLift fun A => ENNReal.ofReal
              ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
          ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
          ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
    (h_joining_pair_moments_and_power_tails : ∀ (q : ℝ) (hq : 0 ≤ q) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let single (F : ℝ≥0∞ → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) *
                ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                  ENNReal.ofReal (interaction L (x.1 - u.1)) *
                    ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
              ENNReal.ofReal (G * χ ^ 2)
        pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
        pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
        single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
        (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
          (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
            Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
            (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
          (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
            (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
          let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
            1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
          (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
            Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)))
    (h_resolved_one_contact_polynomial_moments : ∀ (s j₁ j₂ j₃ j₄ : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ C' > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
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
        let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
                ENNReal.ofReal (interaction L ((c : Site) - b)) *
                  ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let g (ω : Bond → Bool) (A F : Set Site) (c y : Site) :=
          let q := (pivotalDist ω c y : ℝ) /
            (clockScale L β * Real.sqrt (normalizedVolume L β F))
          ENNReal.ofReal ((1 + normalizedVolume L β A) ^ j₁ *
            (1 + finLift (shapeSpread L β) A) ^ j₂ *
            (1 + normalizedVolume L β F) ^ j₃ * (1 + q) ^ j₄)
        one (fun _ _ _ _ _ => 1) = 1 ∧
        (∀ f : Set Site → Set Site → ℝ≥0∞, one (fun _ A F _ _ => f A F) = pair f) ∧
        one (fun ω A F c y => g ω A F c y ^ s) ≤
          ENNReal.ofReal (C * (1 + flowTime L β) * G⁻¹ * flowB L β ^ (s * j₄)) ∧
        ENNReal.ofReal (C * (1 + flowTime L β) * G⁻¹ * flowB L β ^ (s * j₄)) ≤
          ENNReal.ofReal (C' * lam ^ (-(2 : ℝ))) ∧
        one (fun _ A F _ _ => Y A F) ≤ ENNReal.ofReal (6 * lam) ∧
        one (fun _ A F _ _ => Y A F ^ 2) ≤ ENNReal.ofReal C)
    (j p : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let w := fun x : Site => (1 + ‖latticeEuclid x‖ / ξ) ^ (2 * j)
        let Q (f : (Bond → Bool) → Set Site → Set Site → Site → Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (b : A) (x : A) (c : F.val) (y : F.val),
                ENNReal.ofReal (interaction L (c.val - x.val)) * f ω A F.val b x c y) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        (∀ x y, w (x + y) ≤ w x * w y) ∧
        (∀ x, 0 < interaction L x → w x ≤ (4 : ℝ) ^ j) ∧
        Summable (fun x => (twoPoint L β x).toReal * w x) ∧
        Summable (fun x => sigmaLaw L β x * w x) ∧
        (∑' x, (twoPoint L β x).toReal * w x) ≤ C * χ ∧
        (∑' x, sigmaLaw L β x * w x) ≤ C ∧
        Q (fun _ A F _ _ _ _ => Y A F ^ 2) ≤ ENNReal.ofReal C ∧
        Q (fun ω _ _ b x _ _ => ENNReal.ofReal (((pivotalDist ω b x : ℝ) / clockScale L β) ^ p)) +
          Q (fun ω _ _ _ _ c y => ENNReal.ofReal (((pivotalDist ω c y : ℝ) / clockScale L β) ^ p)) ≤
            ENNReal.ofReal (C / G) ∧
        Q (fun _ _ _ b x _ _ => ENNReal.ofReal (w (x - b))) +
          Q (fun _ _ _ _ _ c y => ENNReal.ofReal (w (y - c))) ≤ ENNReal.ofReal (C / G) := by
  classical
  obtain ⟨C1, L1, H1⟩ := h_uniform_spatial_moments j hj δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Cq, hCq, Hq⟩ := h_joining_pair_moments_and_power_tails (p : ℝ) (Nat.cast_nonneg p)
    δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C2, hC2, L2, H2⟩ := Hq 1 1 0 0 one_pos one_pos le_rfl le_rfl 0
  obtain ⟨C3, hC3, C3', hC3', L3, H3⟩ :=
    h_resolved_one_contact_polynomial_moments 0 0 0 0 0 δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨L4, H4⟩ := range_le_corrLength_history δ M c₀ K K' hc₀ hc₀₁
  have hK1pos : 0 < (2 : ℝ) ^ (2 * j) * (1 + |C1|) := by positivity
  have hK1le : (2 : ℝ) ^ (2 * j) * (1 + C1) ≤ (2 : ℝ) ^ (2 * j) * (1 + |C1|) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self C1]) (by positivity)
  refine ⟨C3 + 2 * Cq + 2 * ((2 : ℝ) ^ (2 * j) * (1 + |C1|)), by positivity,
    max (max L1 L2) (max (max L3 L4) 1), ?_⟩
  intro L hL T hT β hβ hs hTT
  have hLm : max (max L1 L2) (max (max L3 L4) 1) ≤ L := hL
  have hL1 : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLm
  have hL2 : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLm
  have hL3 : L3 ≤ L :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hLm
  have hL4 : L4 ≤ L :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hLm
  have h1L : 1 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLm
  have hS0 := Auxiliary269.one_le_entryS0 h1L
  have hβ0 : 0 < β := by
    rcases eq_or_ne β 0 with h | h
    · exfalso
      have h0 : flowTime L (β : ℝ) = 0 := by
        rw [h]
        simp [flowTime, Auxiliary815.chiReal_zero']
      linarith
    · exact pos_iff_ne_zero.2 h
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos h1L hβ
  obtain ⟨hrange, -⟩ := H4 L hL4 T hT β β le_rfl hβ (by linarith) hTT
  have hξ : 0 < corrLength L β := corrLength_pos_of_range h1L hrange
  obtain ⟨hmom, -⟩ := H1 L hL1 T hT β hβ hs hTT
  obtain ⟨wb1, wb2, wb3, wb4⟩ := weight_bounds h1L hβ0 hβ j C1 hmom hξ
  have hsingle := (H2 L hL2 T hT β hβ hs hTT).2.2.1
  have hY := (H3 L hL3 T hT β hβ hs hTT).2.2.2.2.2
  have hcs := clockScale_nonneg hG hχ
  have hCge : (2 : ℝ) ^ (2 * j) * (1 + |C1|) ≤ C3 + 2 * Cq + 2 * ((2 : ℝ) ^ (2 * j) * (1 + |C1|)) := by
    linarith
  dsimp only
  refine ⟨fun x y => weight_submul j hξ.le x y, fun x hx => weight_le_four j hξ (hrange x hx),
    wb1, wb2, ?_, ?_, ?_, ?_, ?_⟩
  · exact wb3.trans (mul_le_mul_of_nonneg_right (hK1le.trans hCge) hχ.le)
  · exact wb4.trans (hK1le.trans hCge)
  · refine le_trans (le_of_eq ?_) (hY.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    congr 2
    funext ω A
    refine tsum_congr fun F => ?_
    beta_reduce
    exact inner_eq_two L A F.val (fun _ _ =>
      (mergeRate L A F.val / ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2)
  · have hQF : rootBracket L β (fun ω A => numQ L (fun ω _ _ c y =>
        ENNReal.ofReal (((pivotalDist ω c y : ℝ) / clockScale L β) ^ p)) ω A) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) ≤ ENNReal.ofReal (Cq / flowG L β) := by
      refine le_trans (le_of_eq ?_) hsingle
      rw [← pivot_numerator_eq L β p hcs]
      rfl
    have hA : rootBracket L β (fun ω A => numQ L (fun ω b x _ _ =>
        ENNReal.ofReal (((pivotalDist ω b x : ℝ) / clockScale L β) ^ p)) ω A) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
        rootBracket L β (fun ω A => numQ L (fun ω _ _ c y =>
        ENNReal.ofReal (((pivotalDist ω c y : ℝ) / clockScale L β) ^ p)) ω A) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
      rw [swap_pivotal hβ]
    refine le_trans (add_le_add (le_of_eq hA) le_rfl) ?_
    refine le_trans (add_le_add hQF hQF) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) hG.le)
  · set wf : Site → ℝ := fun x => (1 + ‖latticeEuclid x‖ / corrLength L β) ^ (2 * j) with hwf
    have hw0 : ∀ z, 0 ≤ wf z := fun z => by positivity
    have hQF := QF_weight_le h1L hβ wf hw0 wb1
      ((2 : ℝ) ^ (2 * j) * (1 + |C1|))
      (wb3.trans (mul_le_mul_of_nonneg_right hK1le hχ.le)) hG
    have hA : rootBracket L β (fun ω A => numQ L (fun _ b x _ _ =>
        ENNReal.ofReal (wf (x - b))) ω A) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
        rootBracket L β (fun ω A => numQ L (fun _ _ _ c y =>
        ENNReal.ofReal (wf (y - c))) ω A) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
      rw [swap_weight hβ (fun z => ENNReal.ofReal (wf z))
        (fun z => by simp only [hwf, weight_neg])]
    refine le_trans (add_le_add (le_of_eq hA) le_rfl) ?_
    refine le_trans (add_le_add hQF hQF) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) hG.le)

end Z6

end
