module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
import Z6.Proofs.MarkedPathDomainChangeCapAndTailsAux
import all Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.TripleContactPairMoments
import Z6.Foundations.FlowVariables

/-! # Marked path domain change -/

public section

open Classical
open Classical MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Classical
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
open Auxiliary1301

private theorem cap_bound {L n : ℕ} [NeZero n] {β : ℝ≥0} {α z d : ℝ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β) (hc : 0 < chiReal L β)
    (hl : 0 < flowLambda L β) (hs : Auxiliary1304.Switch L β n α) (hd : 0 ≤ d) (hz : 0 < z)
    {p : S → Prop} {f : Test} (he : Auxiliary1304.Estimate L β (ENNReal.ofReal d) z (Auxiliary1301.phi L β p) f) :
    collapse L β n (good L β α) p ≤
      ENNReal.ofReal (d * (flowG L β ^ (n + 2) * chiReal L β ^ (n + 3) * z) *
        flowLambda L β ^ (-((n - 1 : ℕ) : ℝ) * α)) * pair L β f := by
  have h := Auxiliary1304.normalize hb hg hl hs ENNReal.ofReal_ne_top hz he
  have hN : 0 < flowG L β ^ (n + 2) * chiReal L β ^ (n + 3) * z :=
    mul_pos (mul_pos (pow_pos hg _) (pow_pos hc _)) hz
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hN).ne' ENNReal.ofReal_ne_top] at h
  rw [collapse_cap]
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hd hN.le), ENNReal.ofReal_mul hd]
  ac_rfl

private theorem pair_mono {L : ℕ} {β : ℝ≥0} {f g : Test} (h : ∀ A B, f A B ≤ g A B) :
    pair L β f ≤ pair L β g := by
  unfold Auxiliary1301.pair Auxiliary1304.pair rootBracket
  exact ENNReal.div_le_div_right (lintegral_mono fun ω => ENNReal.div_le_div_right
    (tsum_le_tsum fun B => mul_le_mul_right (h _ _) _) _) _

private theorem pair_add {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) (f g : Test) :
    pair L β (fun A B => f A B + g A B) = pair L β f + pair L β g := by
  unfold Auxiliary1301.pair Auxiliary1304.pair
  rw [← ENNReal.add_div]
  refine congrArg (· / _) ?_
  simp only [mul_add]
  exact Auxiliary45.rootBracket_pair_add hb
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * f A B)
    (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * g A B)

private theorem mark_pair_bound {L r : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {Cr C₄ : ℝ} (hr : 0 < Cr) (h₄ : 0 < C₄)
    (hZr : pair L β (fun A B => Z L β A ^ (r : ℝ) + Z L β B ^ (r : ℝ)) ≤ ENNReal.ofReal Cr)
    (hZ4 : pair L β (fun A B => Z L β A ^ (4 : ℝ) + Z L β B ^ (4 : ℝ)) ≤ ENNReal.ofReal C₄)
    (hY4 : pair L β (fun A B => Y L β A B ^ (4 : ℝ)) ≤ ENNReal.ofReal C₄) :
    pair L β (markTest L β r) ≤ ENNReal.ofReal (Cr + 2 * C₄) := by
  unfold markTest
  rw [pair_add hb, pair_add hb]
  simp only [← ENNReal.rpow_natCast, Nat.cast_ofNat]
  have h1 : pair L β (fun _ B => Z L β B ^ (r : ℝ)) ≤ ENNReal.ofReal Cr :=
    (pair_mono (fun _ _ => le_add_left le_rfl)).trans hZr
  have h2 : pair L β (fun _ B => Z L β B ^ (4 : ℝ)) ≤ ENNReal.ofReal C₄ :=
    (pair_mono (fun _ _ => le_add_left le_rfl)).trans hZ4
  have he : Cr + 2 * C₄ = Cr + (C₄ + C₄) := by ring
  rw [he, ENNReal.ofReal_add hr.le (add_nonneg h₄.le h₄.le), ENNReal.ofReal_add h₄.le h₄.le]
  exact add_le_add h1 (add_le_add hY4 h2)

private theorem absorb_growth {l G c q e A : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) (hG : 0 < G)
    (hc : 0 < c) (h : c * l ^ (0.287 : ℝ) ≤ G)
    (he : q + 0.287 ≤ e) (hA : 0 ≤ A) :
    A * G⁻¹ * l ^ e ≤ (A / c) * l ^ q := by
  have hh := Real.rpow_le_rpow_of_exponent_ge hl hl₁ he
  rw [Real.rpow_add hl] at hh
  have hz : l ^ e / G ≤ l ^ q / c := (div_le_div_iff₀ hG hc).mpr <| calc
    l ^ e * c ≤ (l ^ q * l ^ (0.287 : ℝ)) * c := mul_le_mul_of_nonneg_right hh hc.le
    _ = l ^ q * (c * l ^ (0.287 : ℝ)) := by ring
    _ ≤ l ^ q * G := mul_le_mul_of_nonneg_left h (by positivity)
  convert mul_le_mul_of_nonneg_left hz hA using 1 <;> ring

/-- The cap on the new cluster and the pivotal truncation are separate events. The tail bounds concern
positive magnitudes of the nonpositive contribution.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem marked_path_domain_change_cap_and_tails_of_inputs_v2
    (h_exterior_deficits_nonneg_and_domain_order : ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U U' : Finset (Fin 6 → ℤ)) (_hUU' : U ⊆ U'),
    let μ := percolationMeasure L β
    (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ,
      let common := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
        ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ
      offMoment L β U p u < ⊤ ∧ offMoment L β U q v < ⊤ ∧ common < ⊤ ∧
      0 ≤ offDeficit L β U' p q u v ∧
      offDeficit L β U' p q u v ≤ offDeficit L β U p q u v ∧
      offDeficit L β U p q u v ≤ common.toReal) ∧
    ∀ u z v y : Fin 6 → ℤ,
      0 ≤ vertexDeficit L β U' u z v y ∧
      vertexDeficit L β U' u z v y ≤ vertexDeficit L β U u z v y ∧
      vertexDeficit L β U u z v y ≤
        (μ {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧
          y ∈ clusterOff U ω u}).toReal)
    (h_path_switching_collapse_identity : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ₀ : 0 < β)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (_inst : NeZero n),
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
    (_h_finite_deficit_path_pair_test_sum : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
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
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let loss (m : ℕ) (A F : Set Site) :=
          finLift (fun A' => finLift (fun F' => ENNReal.ofReal (contactLoss L β m A' F')) F) A
        let test (q : Fin 3) (k : EuclideanSpace ℝ (Fin 6)) (A : Set Site) :=
          let θ : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
          if q = 0 then finLift (fun A' => ENNReal.ofReal |attachRate L β 1 A' - 1|) A
          else if q = 1 then
            let D := attachRate L β 2
            finLift (fun A' => ENNReal.ofReal |D A' - volumeBiasedReal L β (finLift D)|) A
          else ‖markResidual L β θ A‖ₑ
        let Tsum (k : EuclideanSpace ℝ (Fin 6)) :=
          ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i.val + j.val ≤ 2),
            ∑ p : Fin 2, ∑ p' : Fin 2, ∑ q : Fin 3,
              pair (fun A F => Z A ^ i.val * Z F ^ j.val *
                (Y A F * (test q k A + loss (p.val + 1) A F) +
                (test q k F + loss (p.val + 1) F A) * loss (p'.val + 1) A F +
                (A.encard : ℝ≥0∞) / (F.encard : ℝ≥0∞) *
                  loss (p.val + 1) A F * loss (p'.val + 1) A F))
        let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
        (⨆ k : {k : EuclideanSpace ℝ (Fin 6) // ‖k‖ * corrLength L β ≤ 1}, Tsum k.val) ≤
          ENNReal.ofReal (C * lam ^ (1 + ca)))
    (h_joining_pair_moments_and_power_tails : ∀ (q : ℝ) (_hq : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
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
    (_h_two_contact_rerooting_with_inverse_collapsed_volume : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let G := flowG L β
    let χ := chiReal L β
    let shift (x : Site) (e : Bond) : Bond :=
      ⟨e.val.map (x + ·), fun h => e.property ((Sym2.isDiag_map (Equiv.addLeft x).injective).mp h)⟩
    let internal (F : Set Site) (ω : Bond → Bool) :=
      fun e : Bond => if ∀ x ∈ e.val, x ∈ F then ω e else false
    let h (F : Finset Site) (b c : Site) :=
      ∫⁻ ω, ∑' A : clustersOff F ω, (A.val.encard : ℝ≥0∞) ^ 2 *
        (∑' x : A.val, ENNReal.ofReal (interaction L (b - x.val))) *
        (∑' y : A.val, ENNReal.ofReal (interaction L (c - y.val))) ∂percolationMeasure L β
    let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
        (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
          ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
              f ω A F v w (fun j => x j) (fun j => y j)) /
        ENNReal.ofReal (G ^ 2 * χ ^ 3)
    ∀ Φ : (Bond → Bool) → Finset Site → Site → Site → ℝ≥0∞,
      (∀ F b c, Measurable fun ω => Φ ω F b c) →
      (∀ (ω : Bond → Bool) (F : Finset Site) (b c x : Site),
        Φ (ω ∘ shift (-x)) (F.map (Equiv.addLeft x).toEmbedding) (x + b) (x + c) = Φ ω F b c) →
      rootBracket L β (fun ω => finLift fun F =>
        ∑ b ∈ F, ∑ c ∈ F, h F b c * Φ (internal F ω) F b c) =
      ENNReal.ofReal (G ^ 2 * χ ^ 3) *
        two (fun ω A F _ _ _ y => ENNReal.ofReal (normalizedVolume L β A / normalizedVolume L β F) *
          finLift (fun S => Φ (internal F ω) S (y 0) (y 1)) F))
    (h_polynomial_tests_of_one_and_two_contacts : ∀ (ε : ℝ) (_hε : 0 < ε) (j₁ j₂ j₃ j₄ : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let two (f : (Bond → Bool) → Set Site → Set Site → Site → Site →
            (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
                (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                  f ω A F v w (fun j => x j) (fun j => y j)) /
            ENNReal.ofReal (G ^ 2 * χ ^ 3)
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
        two (fun ω A F _ _ _ y => g ω A F (y 0) (y 1)) ≤ ENNReal.ofReal (C * lam ^ (1 - ε)) ∧
        one (fun ω A F c y => Y A F * g ω A F c y) ≤ ENNReal.ofReal (C * lam ^ (1 - ε)))
    (_h_additive_weighted_exterior_domain_change : ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset (Fin 6 → ℤ)) (j₁ j₂ j₃ : (Fin 6 → ℤ) → ℝ≥0),
    let Site := Fin 6 → ℤ
    let μ := percolationMeasure L β
    let claim (q : Finset Site → Site → Site → ℝ)
        (a b d e : Finset Site → Site → ℝ) :=
      let summed (f : Finset Site → Site → Site → ℝ) :=
        ∑' u : Site, ∑' v : Site, ∑' w : Site,
          (j₁ u : ℝ≥0∞) * (j₂ v : ℝ≥0∞) * (j₃ w : ℝ≥0∞) *
            ∫⁻ ω, finLift (fun C => ENNReal.ofReal (f C u v)) (clusterOff F ω w) ∂μ
      let loss := summed (fun C u v => q F u v - q (F ∪ C) u v)
      let left := summed (fun C u v => a C u * e C v)
      let right := summed (fun C u v => b C v * d C u)
      let cross := summed (fun C u v => d C u * e C v)
      loss + cross = left + right ∧ loss ≤ left + right ∧
      (left + right < ⊤ → loss.toReal = left.toReal + right.toReal - cross.toReal)
    (∀ s p : ℕ+, claim (fun U => offDeficit L β U s p)
      (fun C u => if u ∈ C then (C.card : ℝ) ^ (s : ℕ) else 0)
      (fun C v => if v ∈ C then (C.card : ℝ) ^ (p : ℕ) else 0)
      (fun C => momentDeletionIncrement L β F C s)
      (fun C => momentDeletionIncrement L β F C p)) ∧
    ∀ z y : Site, claim (fun U u v => vertexDeficit L β U u z v y)
      (fun C u => if u ∈ C ∧ z ∈ C then 1 else 0)
      (fun C v => if v ∈ C ∧ y ∈ C then 1 else 0)
      (fun C u => (twoPointOff L β F u z).toReal - (twoPointOff L β (F ∪ C) u z).toReal)
      (fun C v => (twoPointOff L β F v y).toReal - (twoPointOff L β (F ∪ C) v y).toReal))
    (_h_exact_positive_deficit_path_hierarchy : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (_inst : NeZero n),
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let θ (k : Space) : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
    let del (k : Space) (B U : Finset Site) :=
      (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)) /
        (gx * B.card : ℝ)
    let rh (k : Space) (U : Finset Site) (u v : Site) := fun ω =>
      finLift (fun B => (B.card : ℂ) * (markResidual L β (θ (-k)) B - del k B U) *
        phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
    let Res (k : Space) (A : Fin n → Finset Site) :=
      let U := pathUnion A
      (gx : ℂ) * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v : ℝ) *
          (∫ ω, rh k U u v ω + rh (-k) U v u ω ∂μ)
    let F (A : Fin n → Finset Site) (U : Finset Site) (k : Space) :=
      phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) U k
    let chordRates (A : Fin n → Finset Site) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
    let Ch (k : Space) (A : Fin n → Finset Site) := F A (pathUnion A) k * (chordRates A : ℂ)
    let DD (k : Space) (A : Fin n → Finset Site) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω, (mergeRate L U Y).toReal *
        finLift (fun Y' => F A (U ∪ Y') k - F A U k) Y ∂μ
    let branchH (f : (Fin n → Finset Site) → ℂ) := F16.pathSum L n f
    let brH (f : (Fin n → Finset Site) → ℂ) := rootBracketComplex L β (branchH f)
    let integH (f : (Fin n → Finset Site) → ℂ) :=
      Integrable (fun ω => branchH f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let ζ := zetaReal L β
    let Fr (m : ℕ+) (A : Fin n → Finset Site) (U : Finset Site) :=
      pathEndDeficit L β (A 0) (A (Fin.rev 0)) U 1 m
    let res₁ (m : ℕ+) (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (B.card : ℝ) * contactResidual L β 1 B U *
        momentDeletionIncrement L β U B m v) (clusterOff U ω u)
    let res₂ (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B U +
        ζ * B.card * contactResidual L β 2 B U) * momentDeletionIncrement L β U B 1 u)
        (clusterOff U ω v)
    let endSum (A : Fin n → Finset Site) (f : Site → Site → (Bond → Bool) → ℝ) :=
      let U := pathUnion A
      gx * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v * ∫ ω, f u v ω ∂μ
    let dm (m : ℕ+) (A : Fin n → Finset Site) (i : Option (Fin n)) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω,
        let weight := match i with
          | none => (mergeRate L U Y).toReal
          | some j => (mergeRate L (A j) Y).toReal * ((Y.val.encard : ℝ≥0∞).toReal)
        weight * finLift (fun Y' => Fr m A (U ∪ Y') - Fr m A U) Y ∂μ
    let rmk (i : Fin n) (A : Fin n → Finset Site) :=
      gx * (A i).card * contactResidual L β 1 (A i) (otherClustersUnion A i) * Fr 1 A (pathUnion A)
    let EA (i : Fin n) (A : Fin n → Finset Site) :=
      (A i).card * (endSum A (fun u v ω => res₁ 1 A u v ω + res₁ 1 A v u ω) -
        chordRates A * Fr 1 A (pathUnion A) + dm 1 A none) + rmk i A + dm 1 A (some i)
    let EK (A : Fin n → Finset Site) :=
      endSum A (fun u v ω => res₁ 2 A u v ω + res₂ A u v ω) -
        chordRates A * Fr 2 A (pathUnion A) + dm 2 A none
    (∀ k : Space, integH (Res k) ∧ integH (Ch k) ∧ integH (DD k) ∧
      HasDerivWithinAt (fun b : ℝ => phasedPathDeficit L b.toNNReal n k)
        ((2 * gx : ℝ) * markRayleigh L β (θ k) * phasedPathDeficit L β n k +
          ((n : ℂ) + 2) * phasedPathDeficit L β (n + 1) k + phasedCycleSum L β (n + 2) 1 k +
          brH (Res k) - brH (Ch k) + brH (DD k)) (Ici 0) (β : ℝ)) ∧
    let branch (f : (Fin n → Finset Site) → ℝ) := F16.pathSum L n f
    let br (f : (Fin n → Finset Site) → ℝ) := rootBracketReal L β (branch f)
    let integ (f : (Fin n → Finset Site) → ℝ) :=
      Integrable (fun ω => branch f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let Cthree (i : Fin (n + 2)) := cycleSum L β (n + 2) (markVector [0, 1, i])
    (∀ i : Fin n, Cthree i.succ.succ < ⊤ ∧ integ (EA i) ∧
      HasDerivWithinAt (fun b : ℝ => markedPathDeficit L b.toNNReal n i)
        (3 * gx * markedPathDeficit L β n i +
          ((i.val : ℝ) + 2) * markedPathDeficit L β (n + 1) i.succ +
          ((n : ℝ) - i.val + 1) * markedPathDeficit L β (n + 1) i.castSucc +
          (Cthree i.succ.succ).toReal + br (EA i)) (Ici 0) (β : ℝ)) ∧
    Cthree 1 < ⊤ ∧ integ EK ∧
    HasDerivWithinAt (fun b : ℝ => secondMomentPathDeficit L b.toNNReal n)
      (3 * gx * secondMomentPathDeficit L β n +
        ((n : ℝ) + 2) * secondMomentPathDeficit L β (n + 1) +
        2 * markedPathDeficit L β (n + 1) (Fin.last n) + (Cthree 1).toReal +
        gx * ζ * (1 + vRate L β / 3) * pathDeficit L β n + br EK) (Ici 0) (β : ℝ))
    (_h_attachment_row_marginal_and_loss_bounds :     ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
        (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
          volumeBiased L β (attachmentRow L β f) = pair f) ∧
        ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
          attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
    (n : ℕ) [NeZero n] (α γ q : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hq : 0 < q) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let norm := G ^ (n + 2) * χ ^ (n + 3) * ζ
        let loss := fun (U : Shape) (b c : Site) (C : Shape) =>
          clockDeficit L β U 1 1 b c - clockDeficit L β (U ∪ C) 1 1 b c
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C.val * f A C.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let pairTest := pair fun A C => mergeRate L A C / ENNReal.ofReal (G * χ) *
          finLift (fun F => finLift (fun S => ENNReal.ofReal (contactLoss L β 1 F S)) C) A
        let collapse (seed : (Bond → Bool) → Site → Site → Prop) (exterior : Shape → Prop) :=
          rootBracket L β fun ω => finLift fun F =>
            ∑ b ∈ F, ∑ c ∈ F,
              if seed ω b c then
                ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
                ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) *
                ∫⁻ η, ∑' C : clustersOff F η,
                  mergeRate L F C.val * finLift (fun A =>
                    if exterior A then ENNReal.ofReal ((A.card : ℝ) * loss F b c A) else 0) C.val
                  ∂percolationMeasure L β
              else 0
        let good := fun (ω : Bond → Bool) (b c : Site) =>
          (pivotalDist ω b c : ℝ) ≤ lam ^ (-α) * clockScale L β
        let small := fun C : Shape => (C.card : ℝ) ≤ lam ^ (-γ) * ζ
        (∀ U C : Shape, Disjoint U C → ∀ b ∈ U, ∀ c ∈ U, 0 ≤ loss U b c C) ∧
        collapse good small ≤
          ENNReal.ofReal (C * norm * lam ^ (-((n - 1 : ℕ) : ℝ) * α - γ)) * pairTest ∧
        collapse good (fun A => ¬ small A) ≤ ENNReal.ofReal (C * norm * lam ^ q) ∧
        collapse (fun ω b c => ¬ good ω b c) (fun _ => True) ≤
          ENNReal.ofReal (C * norm * lam ^ q) ∧
        ∀ i : Fin n,
          let actual := rootBracket L β fun ω => finLift fun F =>
            ∑' A : {A : Fin n → Shape // (fun l => (A l : Set Site)) ∈ cycleTuples n ω F},
              let U := pathUnion A.val
              pathWeight L A.val *
                ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                  ∫⁻ η, ∑' B : clustersOff U η, mergeRate L (A.val i) B.val *
                    finLift (fun C => ENNReal.ofReal ((C.card : ℝ) * loss U b c C)) B.val
                    ∂percolationMeasure L β
          actual ≤ collapse good small + collapse good (fun A => ¬ small A) +
            collapse (fun ω b c => ¬ good ω b c) (fun _ => True) := by
  have _ := hq
  refine ⟨1, one_pos, ?_⟩
  intro τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  let a := ((n - 1 : ℕ) : ℝ) * α
  let p := q + a + 0.287
  let r := ⌈2 * p / γ⌉₊
  let s := ⌈(q + 1) / α⌉₊
  have hr : 2 * p ≤ (r : ℝ) * γ := (div_le_iff₀ hγ).mp (Nat.le_ceil _)
  have hs : q + 1 ≤ (s : ℝ) * α := (div_le_iff₀ hα).mp (Nat.le_ceil _)
  obtain ⟨Cr, hCr, hmr⟩ := h_joining_pair_moments_and_power_tails r (Nat.cast_nonneg _)
    δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C₄, hC₄, hm₄⟩ := h_joining_pair_moments_and_power_tails 4 (by norm_num)
    δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨_, _, Lr, hmr⟩ := hmr 1 1 0 0 zero_lt_one zero_lt_one le_rfl le_rfl 0
  obtain ⟨_, _, L₄, hm₄⟩ := hm₄ 1 1 0 0 zero_lt_one zero_lt_one le_rfl le_rfl 0
  obtain ⟨P, hP, Lp, hp⟩ := h_polynomial_tests_of_one_and_two_contacts (1 / 2) (by norm_num)
    2 0 (s + (n-1) + 1) (s + (n-1) + 2) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨c, hc, _, _, _, _, _, _, Lw, hw⟩ := h_stopped_scale_window 0 1 le_rfl zero_lt_one
    δ M c₀ K K' hc₀ hc₀₁
  let C := 2 + (Cr + 2 * C₄) / c + P / c
  have hC₂ : 2 ≤ C := by
    dsimp [C]
    linarith only [show 0 ≤ (Cr + 2 * C₄) / c by positivity, show 0 ≤ P / c by positivity]
  have hCrC : (Cr + 2 * C₄) / c ≤ C := by dsimp [C]; linarith only [show 0 ≤ P / c by positivity]
  have hPC : P / c ≤ C := by dsimp [C]; linarith only [show 0 ≤ (Cr + 2 * C₄) / c by positivity]
  refine ⟨C, zero_lt_two.trans_le hC₂, max 1 (max ⌈c₀⁻¹⌉₊ (max Lr (max L₄ (max Lp Lw)))), ?_⟩
  intro L hL T hS β hb ht hu
  have hT := hS.1
  simp only [max_le_iff] at hL
  obtain ⟨hL, hLc, hLr, hL₄, hLp, hLw⟩ := hL
  obtain ⟨hl, hl₁⟩ := Auxiliary242.lambda_le_one hL hLc hT hb ht hu
  have hwindow := (hw L hLw T hT).2.2 β hb (by
    have h0 : 0 ≤ entryS0 L := sq_nonneg _
    linarith) hu
  have hb₀ : 0 < β := by exact_mod_cast (show (0 : ℝ) < β by linarith only [hwindow.1])
  have hGrowth := hwindow.2.2.2.1
  have hg := Auxiliary243.flowG_pos hL hb
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have ha := Auxiliary631.switchingFactor_pos hL hb₀
  have hswitch := Auxiliary1301.switch_le (n := n) α ha
  have ho : Auxiliary1301.Ordered L β := fun F B x y => sub_nonneg.mpr
    ((h_exterior_deficits_nonneg_and_domain_order L β hb F (F ∪ B)
      Finset.subset_union_left).1 1 1 x y).2.2.2.2.1
  have hcapE := cap_estimate hL hb ho (mul_pos hg hχ) γ
  have hmarkE := mark_estimate hL hb hg hχ hζ hl hl₁ γ p r hr
  have hMarkPair := mark_pair_bound hb hCr hC₄ (hmr L hLr T hT β hb ht hu).1
    (hm₄ L hL₄ T hT β hb ht hu).1 (hm₄ L hL₄ T hT β hb ht hu).2.1
  have hpiv := pivotal_estimate hL hb hg hχ hζ hl ha n α s hP (hp L hLp T hT β hb ht hu).1
  intro Site Shape G χ ζ lam norm loss pair pairTest collapse good small
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U B _ b _ c' _
    exact loss_nn ho U b c' B
  · change Auxiliary1301.collapse L β n (Auxiliary1301.good L β α) (Auxiliary1301.small L β γ) ≤
      ENNReal.ofReal (C * norm * lam ^ (-((n - 1 : ℕ) : ℝ) * α - γ)) * Auxiliary1301.pair L β (Auxiliary1301.pairTest L β)
    rw [← ENNReal.ofReal_ofNat (n := 2)] at hcapE
    refine (cap_bound hb hg hχ hl hswitch (by norm_num) (by positivity) hcapE).trans ?_
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    rw [sub_eq_add_neg, Real.rpow_add hl]
    have he : -((n - 1 : ℕ) : ℝ) * α = -a := by unfold a; ring
    rw [he]
    change 2 * (G ^ (n + 2) * χ ^ (n + 3) * (lam ^ (-γ) * ζ)) * lam ^ (-a) ≤ _
    calc
      _ = 2 * norm * (lam ^ (-a) * lam ^ (-γ)) := by unfold norm; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ (by positivity)) (by positivity)
  · change Auxiliary1301.collapse L β n (Auxiliary1301.good L β α) (fun A => ¬ Auxiliary1301.small L β γ A) ≤ _
    refine (cap_bound hb hg hχ hl hswitch (by positivity) hζ hmarkE).trans ?_
    refine (mul_le_mul_right hMarkPair _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : -((n - 1 : ℕ) : ℝ) * α = -a := by unfold a; ring
    rw [he]
    change (lam ^ p / G * norm * lam ^ (-a)) * (Cr + 2 * C₄) ≤ C * norm * lam ^ q
    calc
      _ = norm * ((Cr + 2 * C₄) * G⁻¹ * lam ^ (p - a)) := by
        rw [sub_eq_add_neg, Real.rpow_add hl p (-a), div_eq_mul_inv]
        ring
      _ ≤ norm * (((Cr + 2 * C₄) / c) * lam ^ q) := mul_le_mul_of_nonneg_left
        (absorb_growth hl hl₁ hg hc hGrowth (by unfold p; linarith) (by positivity)) (by positivity)
      _ = ((Cr + 2 * C₄) / c) * norm * lam ^ q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCrC (by positivity)) (by positivity)
  · change Auxiliary1301.collapse L β n (fun ω b c' => ¬ Auxiliary1301.good L β α ω b c') (fun _ => True) ≤ _
    refine hpiv.trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : q + 0.287 ≤ ((s + 2 : ℕ) : ℝ) * α + 1 / 2 := by
      push_cast
      nlinarith only [hs, hα]
    change P * (G ^ (n + 2) * χ ^ (n + 3)) * G⁻¹ *
      lam ^ (((s + 2 : ℕ) : ℝ) * α + 1 / 2) * ζ ≤ C * norm * lam ^ q
    calc
      _ = norm * (P * G⁻¹ * lam ^ (((s + 2 : ℕ) : ℝ) * α + 1 / 2)) := by unfold norm; ring
      _ ≤ norm * ((P / c) * lam ^ q) := mul_le_mul_of_nonneg_left
        (absorb_growth hl hl₁ hg hc hGrowth hexp hP.le) (by positivity)
      _ = (P / c) * norm * lam ^ q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPC (by positivity)) (by positivity)
  · intro i actual
    change Auxiliary1301.actual L β n i ≤ Auxiliary1301.collapse L β n (Auxiliary1301.good L β α) (Auxiliary1301.small L β γ) +
      Auxiliary1301.collapse L β n (Auxiliary1301.good L β α) (fun A => ¬ Auxiliary1301.small L β γ A) +
      Auxiliary1301.collapse L β n (fun ω b c' => ¬ Auxiliary1301.good L β α ω b c') (fun _ => True)
    rw [← collapse_split hb]
    refine (actual_le_path hb i).trans_eq ?_
    rw [collapse_all]
    have hh := ((h_path_switching_collapse_identity L hL β hb₀ hb n inferInstance).1
      (fun F b c' _ => Auxiliary1301.phi L β (fun _ => True) F b c')
      ⟨fun _ _ _ => measurable_const, fun F b c' _ x => phi_shift hb F b c' x⟩).1
    simpa only [mul_one] using hh

end Z6
