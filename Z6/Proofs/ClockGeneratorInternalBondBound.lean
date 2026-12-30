module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.ClockGeneratorInternalBondBoundAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux2
import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import Z6.Proofs.ClockGeneratorInternalBondBoundAux4
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.ClockGeneratorInternalBondBoundAux6
import Z6.Proofs.ClockGeneratorInternalBondBoundAux7
import Z6.Proofs.ClockGeneratorInternalBondBoundAux8

/-!
# Internal-bond opening bound

The conditional theorem `Z6.clock_generator_internal_bond_bound_of_inputs`: the switching input
(`clk:cut#switching`, applied per bond) and the moment generator (`base:moment-generator`, its
bracket finiteness at `k = 2`) are the hypotheses.
-/

public section

open MeasureTheory
open MeasureTheory Filter
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem clock_generator_internal_bond_bound_of_inputs
    (h_clock_ordered_contact_switching : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
    (allowed : Set Bond) (_hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (_hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
    (x y : Site),
    open Classical in
    let R := Finset.univ.map r
    let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
    let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
      Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
      x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
      ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
    let orderedCut (ω : Bond → Bool) :=
      y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
        StrictMono (fun i => p.edges.idxOf (r i).val)
    let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
    (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
      chain ω A →
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
    (∀ ω : Bond → Bool, orderedCut ω →
      (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
    (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (entryJ L ^ j) *
        (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
          then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ j) *
        (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β)))
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (∀ k : ℕ, 1 ≤ k →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
        ((rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    vRate L β = 3 * vbCov L β (attachRate L β 1)
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    open Classical in
    let joined (ω : Bond → Bool) (b c : Site) (e : Bond) : Set Bond :=
      {d ∈ pivotalBonds ω b c |
        ∃ u ∈ e.val, ∃ v ∈ e.val,
          u ∈ cluster (Function.update ω d false) b ∧
          v ∉ cluster (Function.update ω d false) b}
    let internal (ω : Bond → Bool) (A : Set Site) := finLift (fun F =>
      ∑ e ∈ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = false),
        bondRate L e * ∑ b ∈ F, ∑ c ∈ F, clockDeficit L β F 1 1 b c *
          (φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c))) A
    let G := flowG L β
    let χ := chiReal L β
    let pair (f : Set Site → Set Site → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (G * χ ^ 2)
    let Y (A B : Set Site) := mergeRate L A B / ENNReal.ofReal (G * χ)
    let Md (A B : Set Site) :=
      ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β 1 F) B) A)
    let p := pair (fun A B => Y A B * Md A B)
    let raw := rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        mergeRate L A B ^ 2 * ENNReal.ofReal ((G * χ) ^ 2) *
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * Md A B)
    (∀ (ω : Bond → Bool) (b c : Site) (e : Bond), c ∈ cluster ω b →
      ω e = false → (∀ u ∈ e.val, u ∈ cluster ω b) →
      pivotalDist ω b c =
        pivotalDist (Function.update ω e true) b c + (joined ω b c e).ncard ∧
      |φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)| ≤
        (clockDiscreteLip φ).toReal * (joined ω b c e).ncard) ∧
    Integrable (fun ω => internal ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) ∧
    clockDiscreteLip φ < ⊤ ∧ raw < ⊤ ∧ p < ⊤ ∧
    (switchingFactor L β)⁻¹ * raw.toReal = clockScale L β * G ^ 3 * χ ^ 4 * p.toReal ∧
    |rootBracketReal L β internal| ≤
      clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * p.toReal := by
  intro joined internal G χ pair Y Md p raw
  have hS : Auxiliary631.SwitchInput := @h_clock_ordered_contact_switching
  have hmg := ((h_moment_generator L hL β hβ).1 2 (by norm_num)).1
  have hlip := Auxiliary631.lip_lt_top φ hφ
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL hβ
  have hb : (0 : ℝ) ≤ ((flowG L β) ^ 2)⁻¹ := by positivity
  have hMd : ∀ A B, Md A B ≤ ENNReal.ofReal (((flowG L β) ^ 2)⁻¹) := fun A B =>
    ENNReal.ofReal_le_ofReal (Auxiliary631.finLift2_le _ hb (fun A B => Auxiliary631.pairDeficit_one_bound hL hβ A B) A B)
  have hraw : raw < ⊤ := Auxiliary631.raw_lt_top hβ Md _ (ENNReal.ofReal ((G * χ) ^ 2))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hMd hmg
  have hpi := Auxiliary631.pair_identity hL hβ0 hβ Md
  have hp : p < ⊤ := hpi.1 hraw
  have hbound := Auxiliary631.lintegral_enorm_le hS hL hβ0 hβ φ hφ
  have hae := Auxiliary631.aestronglyMeasurable_integrand L β φ
  have hs0 : 0 < switchingFactor L β := Auxiliary631.switchingFactor_pos hL hβ0
  have hfin : ∫⁻ ω, ‖internal ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal‖ₑ
      ∂percolationMeasure L β < ⊤ :=
    lt_of_le_of_lt hbound (ENNReal.mul_lt_top hlip (ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hs0)) hraw))
  refine ⟨Auxiliary631.first_conjunct φ hφ, ⟨hae, hfin⟩, hlip, hraw, hp, hpi.2, ?_⟩
  have hint : Integrable (fun ω => internal ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) := ⟨hae, hfin⟩
  have hne : clockDiscreteLip φ * ((ENNReal.ofReal (switchingFactor L β))⁻¹ * raw) ≠ ⊤ :=
    (ENNReal.mul_lt_top hlip (ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hs0)) hraw)).ne
  have h1 : |rootBracketReal L β internal| ≤
      (∫⁻ ω, ‖internal ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal‖ₑ
        ∂percolationMeasure L β).toReal := by
    rw [← integral_norm_eq_lintegral_eNorm (show AEStronglyMeasurable (fun ω =>
      internal ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) from hae)]
    exact norm_integral_le_integral_norm (μ := percolationMeasure L β) (fun ω : Bond → Bool =>
      internal ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
  have h2 := ENNReal.toReal_mono hne hbound
  have h3 : (clockDiscreteLip φ * ((ENNReal.ofReal (switchingFactor L β))⁻¹ * raw)).toReal =
      (clockDiscreteLip φ).toReal * ((switchingFactor L β)⁻¹ * raw.toReal) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hs0.le]
  have h4 := hpi.2
  calc |rootBracketReal L β internal| ≤ _ := h1
    _ ≤ _ := h2
    _ = (clockDiscreteLip φ).toReal * ((switchingFactor L β)⁻¹ * raw.toReal) := h3
    _ = _ := by rw [h4]; ring

end Z6
