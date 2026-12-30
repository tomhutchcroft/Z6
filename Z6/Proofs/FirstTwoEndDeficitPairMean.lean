module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.FirstTwoEndDeficitPairMeanAux
public import Z6.Proofs.FirstTwoEndDeficitPairMeanAux2
public import Z6.Proofs.FirstTwoEndDeficitPairMeanAux3
public import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Bridge.Moments
import PercLib.Percolation.Bond.Intensity

/-!
# Mean of the first two-end deficit under the pair law

The pair-law mean of the normalized deficit equals the rank-two path deficit, and equals the
rank-one removal moment of pivotal exponent one, by the collapse identity. The product bound for
the deficit is the trivial bound by the two rooted attachment rates.
-/

public section

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary533

theorem key {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ₀ : 0 < β)
    (hcol : rootBracket L β (fun ω K => leftInt L β ω K) =
      ENNReal.ofReal (switchingFactor L β ^ (2 - 1)) *
        rootBracket L β (fun ω K => finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
          ((pivotalDist ω b c).choose (2 - 1) : ℝ≥0∞) * 1 * psiE L β F b c) K))
    (hH : Hnum L β (flowG L β * chiReal L β / switchingFactor L β) /
      ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ≠ ⊤) :
    (rootBracket L β (fun ω A => ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F *
        ENNReal.ofReal (finLift (fun A' => finLift (fun F' => clockPairDeficit L β 1 A' F')
          F.val) A)) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      ENNReal.ofReal (pathDeficit L β 2 / (flowG L β ^ 3 * chiReal L β ^ 4))) ∧
    (rootBracket L β (fun ω A => ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F *
        ENNReal.ofReal (finLift (fun A' => finLift (fun F' => clockPairDeficit L β 1 A' F')
          F.val) A)) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2) =
      Hnum L β (flowG L β * chiReal L β / switchingFactor L β) /
        ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)) := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hj := entryJ_pos hL
  have hβr : (0 : ℝ) < β := by exact_mod_cast hβ₀
  have ha : 0 < switchingFactor L β :=
    div_pos hj (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβr hj)))
  set a := switchingFactor L β with ha_def
  set c0 := flowG L β * chiReal L β / a with hc0def
  have hc0 : 0 < c0 := by positivity
  have hright := right_eq L β hc0
  set Hn := Hnum L β c0 with hHn_def
  set N := ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) with hN
  have hNpos : 0 < flowG L β ^ 2 * chiReal L β ^ 3 := by positivity
  have hN0 : N ≠ 0 := (ENNReal.ofReal_pos.mpr hNpos).ne'
  have hNT : N ≠ ⊤ := ENNReal.ofReal_ne_top
  have hHnT : Hn ≠ ⊤ := by
    have := ENNReal.mul_ne_top hH hNT
    rwa [ENNReal.div_mul_cancel hN0 hNT] at this
  set c := ENNReal.ofReal (flowG L β * chiReal L β) with hc
  have hcpos : 0 < flowG L β * chiReal L β := by positivity
  have hc0' : c ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
  have hcT : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hleft : rootBracket L β (fun ω K => leftInt L β ω K) = c * Hn := by
    rw [hcol, hright, show (2 - 1 : ℕ) = 1 from rfl, pow_one, ← mul_assoc,
      ← ENNReal.ofReal_mul ha.le, hc]
    congr 2
    rw [hc0def]
    field_simp
  have hfinLeft : rootBracket L β (fun ω K => leftInt L β ω K) ≠ ⊤ := by
    rw [hleft]; exact ENNReal.mul_ne_top hcT hHnT
  have hP := pair_rootBracket hL hβ
  set D1 := ENNReal.ofReal ((flowG L β * chiReal L β) ^ 2) with hD1
  set D2 := ENNReal.ofReal (flowG L β * chiReal L β ^ 2) with hD2
  have hD1pos : 0 < (flowG L β * chiReal L β) ^ 2 := by positivity
  have hD2pos : 0 < flowG L β * chiReal L β ^ 2 := by positivity
  have hD1ne0 : D1 ≠ 0 := (ENNReal.ofReal_pos.mpr hD1pos).ne'
  have hD1neT : D1 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hD12 : D1 * D2 = c * N := by
    rw [hD1, hD2, hc, hN, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hD12' : D1 * D2 = ENNReal.ofReal (flowG L β ^ 3 * chiReal L β ^ 4) := by
    rw [hD1, hD2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hPD : rootBracket L β (fun ω A => ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
      (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F *
        ENNReal.ofReal (finLift (fun A' => finLift (fun F' => clockPairDeficit L β 1 A' F')
          F.val) A)) / D2 =
      rootBracket L β (fun ω K => leftInt L β ω K) * (D1 * D2)⁻¹ := by
    rw [hP, div_eq_mul_inv, mul_assoc,
      ENNReal.mul_inv (Or.inl hD1ne0) (Or.inl hD1neT)]
  refine ⟨?_, ?_⟩
  · rw [hPD, pathDeficit_two_eq hβ hfinLeft,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal hfinLeft, div_eq_mul_inv,
      ← hD12']
  · rw [hPD, hleft, hD12, ENNReal.mul_inv (Or.inl hc0') (Or.inl hcT), div_eq_mul_inv]
    calc c * Hn * (c⁻¹ * N⁻¹) = (c * c⁻¹) * (Hn * N⁻¹) := by ring
      _ = Hn * N⁻¹ := by rw [ENNReal.mul_inv_cancel hc0' hcT, one_mul]

end Auxiliary533

set_option linter.unusedVariables false in
/-- The pair-law denominator is Gχ², and its cluster volumes cancel those in M₁. -/
theorem first_two_end_deficit_pair_mean_of_inputs
    (h_path_switching_collapse_identity : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ₀ : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (hn : NeZero n),
        let Site := Fin 6 → ℤ
        let shift (x : Site) (e : Bond) : Bond :=
          ⟨e.val.map (x + ·), fun h => e.property ((Sym2.isDiag_map (Equiv.addLeft x).injective).mp h)⟩
        let exteriorTest {E : Type} [MeasurableSpace E]
            (ψ : Finset Site → Site → Site → (Bond → Bool) → E) :=
          (∀ F b c, Measurable (ψ F b c)) ∧
          (∀ F b c (ω : Bond → Bool) x,
            ψ (F.map (Equiv.addLeft x).toEmbedding) (x + b) (x + c) (ω ∘ shift (-x)) = ψ F b c ω)
        let left (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
            (mark : (Fin n → Finset Site) → ℝ≥0∞) :=
          rootBracket L β (fun ω K =>
            ∑' A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
              let F := pathUnion A.val
              pathWeight L A.val * mark A.val *
                ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω))
        let right (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
            (mark : Finset Site → ℝ≥0∞) :=
          rootBracket L β (fun ω K =>
            finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
              ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * mark F * ψ F b c (closeAt F ω)) K)
        let switch := switchingFactor L β
        (∀ ψ, exteriorTest ψ →
          left ψ (fun _ => 1) = ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun _ => 1) ∧
          ∀ i : Fin n, left ψ (fun A => (A i).card) ≤
            ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun F => F.card)) ∧
        ∀ ψ : Finset Site → Site → Site → (Bond → Bool) → ℂ, exteriorTest ψ →
          let absTest := fun F b c ω => ‖ψ F b c ω‖ₑ
          right absTest (fun _ => 1) < ⊤ →
          let lhs := fun (ω : Bond → Bool) (K : Set Site) =>
            ∑' A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
              let F := pathUnion A.val
              (pathWeight L A.val).toReal *
                ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω)
          let rhs := fun (ω : Bond → Bool) (K : Set Site) =>
            finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
              ((pivotalDist ω b c).choose (n - 1) : ℂ) * ψ F b c (closeAt F ω)) K
          left absTest (fun _ => 1) < ⊤ ∧
          Integrable (fun ω => lhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
            (percolationMeasure L β) ∧
          Integrable (fun ω => rhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
            (percolationMeasure L β) ∧
          rootBracketComplex L β lhs = (switch : ℂ) ^ (n - 1) * rootBracketComplex L β rhs)
    (h_normalized_removal_pivotal_moments : ∀ (q ν₀ : ℝ) (hq : 0 ≤ q) (hν : 0 < ν₀)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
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
            let normalizer := ENNReal.ofReal (G ^ 2 * χ ^ 3)
            let H (q : ℝ) :=
              (∫⁻ ω, finLift (fun A : Finset (Fin 6 → ℤ) =>
                ∑ c ∈ A, ENNReal.ofReal ((pivotalDist ω 0 c : ℝ) / nχ) ^ q *
                  ∑' (i : {i : Fin 6 → ℤ // i ∉ A}) (j : {j : Fin 6 → ℤ // j ∉ A}),
                    ENNReal.ofReal (interaction L i * interaction L ((j : Fin 6 → ℤ) - c) *
                      offDeficit L β A 1 1 i j)) (cluster ω 0) ∂percolationMeasure L β) / normalizer
            let C (q : ℝ) :=
              ν 1 (fun ω _ u _ => ENNReal.ofReal ((pivotalDist ω (u 0) (u 1) : ℝ) / nχ) ^ q)
            let bound := ENNReal.ofReal (C₁ * flowLambda L β ^ (1 - ν₀))
            H 0 = ENNReal.ofReal (lossQ L β) / normalizer ∧ C 0 = lossP L β / normalizer ∧
              H q ≤ bound ∧ C q ≤ bound ∧ 2 * H q + C q ≤ bound)
    (ν : ℝ) (hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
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
          finLift (fun A' => finLift (fun F' => clockPairDeficit L β m A' F') F) A
        (∀ (A F : Finset Site), Disjoint A F → A.Nonempty → F.Nonempty →
          ∀ m : ℕ+, (m = 1 ∨ m = 2) →
            clockPairDeficit L β m A F ≤ attachRate L β 1 A * attachRate L β m F) ∧
        pair (fun A F => ENNReal.ofReal (Md 1 A F)) =
          ENNReal.ofReal (pathDeficit L β 2 / (G ^ 3 * χ ^ 4)) ∧
        pair (fun A F => ENNReal.ofReal (Md 1 A F)) ≤ ENNReal.ofReal (C * lam ^ (1 - ν)) := by
  obtain ⟨C₁, L₁, hrem⟩ := h_normalized_removal_pivotal_moments 1 ν zero_le_one hν δ M c₀ K K'
    hδ hc₀ hc₀₁
  refine ⟨max C₁ 1, lt_of_lt_of_le one_pos (le_max_right _ _), max L₁ 1, ?_⟩
  intro L hL T hhist β hβ hs ht
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hrem' := hrem L ((le_max_left _ _).trans hL) T hhist β hβ hs ht
  obtain ⟨-, -, hHq, -, -⟩ := hrem'
  have hts : 0 < flowTime L β :=
    lt_of_lt_of_le (pow_pos (zero_lt_one.trans_le (one_le_entryR hL1)) 2) hs
  have hβr : 0 < (β : ℝ) := by
    refine lt_of_le_of_ne β.coe_nonneg ?_
    intro hz
    simp [← hz, flowTime, chiReal, Bridge.susceptibility_eq_chi,
      PercLib.Percolation.Bond.chi_intensity_zero] at hts
  have hβ₀ : 0 < β := by exact_mod_cast hβr
  have hlam : 0 < flowLambda L β :=
    flowLambda_pos hL1 hβr (by rwa [ENNReal.ofReal_coe_nnreal])
  have hc := h_path_switching_collapse_identity L hL1 β hβ₀ hβ 2 inferInstance
  have hext : ∀ (F : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ) (x : Fin 6 → ℤ),
      Auxiliary533.psiE L β (F.map (Equiv.addLeft x).toEmbedding) (x + b) (x + c) = Auxiliary533.psiE L β F b c := by
    intro F b c x
    have : F.map (Equiv.addLeft x).toEmbedding = F.image (· + x) := by
      ext y; simp [add_comm]
    rw [this, add_comm x b, add_comm x c]
    exact Auxiliary533.psiE_image L β F b c x
  have hE := hc.1 (fun F b c _ => Auxiliary533.psiE L β F b c)
    ⟨fun F b c => measurable_const, fun F b c ω x => hext F b c x⟩
  have hcol := hE.1
  have hH : Auxiliary533.Hnum L β (flowG L β * chiReal L β / switchingFactor L β) /
      ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ≠ ⊤ :=
    (hHq.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨k1, k2⟩ := Auxiliary533.key hL1 hβ hβ₀ hcol hH
  intro Site G χ lam pair Md
  refine ⟨?_, k1, ?_⟩
  · intro A F _ _ _ m hm
    exact Auxiliary533.pair_le hL1 hβ A F m hm
  · rw [show pair (fun A F => ENNReal.ofReal (Md 1 A F)) = _ from k2]
    refine hHq.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlam.le _)

end Z6

end
