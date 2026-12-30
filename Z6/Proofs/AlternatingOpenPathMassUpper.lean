module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
public import Z6.Proofs.AlternatingOpenPathMassUpperAux
import Z6.Proofs.AlternatingOpenPathMassUpperAux2

/-!
# Alternating mass of open paths

Use the positive kernel row estimate to control the errors of both endpoint vectors. The
Hilbert–Schmidt input at powers 0, 0, 1 gives the second moment needed in the weighted error.
Write e for the positive part of D₁ − 1. The one-contact majorization of the ordinary block gives
B1 ≤ D₁ + T e. Thus 1 + e + T e dominates B1 and both ordinary endpoint vectors. Its excess over 1
has mean O(sqrt(lambda)) by the provisional variance bound and the attachment marginal identity.
The positive block row bound controls the image of this excess by O(sqrt(lambda)/G) times the
corresponding attachment vector. Symmetry lets us use the same estimate to the left and right of
the volume insertion. The remaining term, the marked block between constants, uses Young's
inequality with the second volume moment.

This route bypasses the profile, trace and boundary premises.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6
namespace Auxiliary2985.AlternatingOpenPathMassUpper
open Auxiliary93
variable {L : ℕ} {b : ℝ≥0} {n : ℕ}

theorem scale_est {G d c C : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hc : 0 < c) (hC : 0 < C)
    (hg : c * d ^ (0.287 : ℝ) ≤ G) :
    let q := ENNReal.ofReal ((6 + C) * (1 + c⁻¹) * d ^ (2e-5 / 4 : ℝ))
    let s := ENNReal.ofReal (Real.sqrt d)
    5 * s ≤ q ∧ ENNReal.ofReal G⁻¹ * (5 * s) ≤ q ∧
      ENNReal.ofReal G⁻¹ * (s * (ENNReal.ofReal C + 1)) ≤ q := by
  let p := (2e-5 / 4 : ℝ)
  have hp : 0 < d ^ p := by positivity
  have hs : Real.sqrt d ≤ d ^ p := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by unfold p; norm_num)
  have hG : 0 < G := lt_of_lt_of_le (by positivity) hg
  have ha : G⁻¹ * Real.sqrt d ≤ c⁻¹ * d ^ p := by
    rw [inv_mul_le_iff₀ hG]
    calc
      _ ≤ d ^ (0.287 + p) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by unfold p; norm_num)
      _ = c * d ^ (0.287 : ℝ) * (c⁻¹ * d ^ p) := by
        rw [Real.rpow_add hd]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hg (by positivity)
  have hq : (1 + c⁻¹) * d ^ p = d ^ p + c⁻¹ * d ^ p := by ring
  have hk : Real.sqrt d ≤ (1 + c⁻¹) * d ^ p := by
    rw [hq]
    exact hs.trans (le_add_of_nonneg_right (by positivity))
  have hk' : G⁻¹ * Real.sqrt d ≤ (1 + c⁻¹) * d ^ p := by
    rw [hq]
    exact ha.trans (le_add_of_nonneg_left hp.le)
  intro q s
  have he : q = ENNReal.ofReal (6+C) * ENNReal.ofReal ((1+c⁻¹)*d^p) := by
    unfold q
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
  have h5 : (5 : ℝ≥0∞) ≤ ENNReal.ofReal (6+C) := by
    simpa using ENNReal.ofReal_le_ofReal (show (5 : ℝ) ≤ 6+C by linarith)
  have h6 : ENNReal.ofReal C + 1 ≤ ENNReal.ofReal (6+C) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hC.le zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hb : ENNReal.ofReal G⁻¹ * s ≤ ENNReal.ofReal ((1+c⁻¹)*d^p) := by
    unfold s
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hk'
  rw [he, mul_left_comm _ 5, ← mul_assoc _ s, mul_comm _ (ENNReal.ofReal C + 1)]
  exact ⟨mul_le_mul' h5 (ENNReal.ofReal_le_ofReal hk), mul_le_mul' h5 hb, mul_le_mul' h6 hb⟩

theorem uniform_pow {A x : ℝ} (ha : 0 ≤ A) (hx : 0 ≤ x) (hx1 : x ≤ 1) (i : ℕ) :
    (1+A*x)^i ≤ 1 + (1+A)^i * x := by
  induction i with
  | zero => simpa
  | succ i ih =>
    have he : (1+A*x)^i ≤ (1+A)^i :=
      pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (mul_le_of_le_one_right ha hx1)) _
    rw [pow_succ, mul_add, mul_one, pow_succ]
    exact (add_le_add ih (mul_le_mul_of_nonneg_right he (mul_nonneg ha hx))).trans_eq (by ring)

theorem final_pow {A x : ℝ} (ha : 0 ≤ A) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (a : ℝ≥0∞) (i : ℕ) (hi : i ≤ n+3) (hle : a ≤ (1+ENNReal.ofReal (A*x))^i) :
    a.toReal ≤ 1 + (1+A)^(n+3) * x := by
  have ht := ENNReal.toReal_mono
    (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)) hle
  rw [ENNReal.toReal_pow, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (mul_nonneg ha hx)] at ht
  exact (ht.trans (uniform_pow ha hx hx1 i)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hi) hx))

variable (h : Valid L b)
include h

theorem control {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hd : 0 < flowLambda L b) (hd1 : flowLambda L b ≤ 1)
    (hg : c * flowLambda L b ^ (0.287 : ℝ) ≤ flowG L b)
    (hv : avg L b (z L b ^ 2) ≤ ENNReal.ofReal C)
    (he : eta1 L b ≤ ENNReal.ofReal (flowLambda L b))
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1)
    (hm' : volumeBiasedReal L b (finLift (attachRate L b 2)) ≤ 1) :
    Control L b (ENNReal.ofReal ((6 + C) * (1+c⁻¹) * flowLambda L b ^ (2e-5 / 4 : ℝ))) := by
  let s := ENNReal.ofReal (Real.sqrt (flowLambda L b))
  have hs : s ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hd)).ne'
  have hs' : s ≠ ⊤ := ENNReal.ofReal_ne_top
  have hs1 : s ≤ 1 := ENNReal.ofReal_le_one.mpr (Real.sqrt_le_one.mpr hd1)
  have hsq : avg L b (err L b ^ 2) ≤ s^2 := by
    unfold s
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hd.le]
    exact (err_sq h hm).trans he
  have hsla := slack_le h hs hs' hs1 hsq
  obtain ⟨h₁,h₂,h₃⟩ := scale_est hd hd1 hc hC hg
  refine ⟨?_, ?_, hsla.trans h₁, (mul_le_mul_right hsla _).trans h₂, ?_⟩
  · rw [avgD h]
    exact ENNReal.ofReal_le_one.mpr hm.le
  · rw [avgD h]
    exact ENNReal.ofReal_le_one.mpr hm'
  exact (mul_le_mul_right ((young hs hs' hsq (z L b)).trans
    (mul_le_mul_right (add_le_add hv le_rfl) _)) _).trans h₃

theorem moment_from_pair {C : ℝ} (hC : 0 < C)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1)
    (hp : rootBracket L b (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * 1) =
        ENNReal.ofReal (flowG L b * chiReal L b ^ 2) *
          volumeBiased L b (fun K => ENNReal.ofReal (finLift (attachRate L b 1) K) * 1))
    (hs : ENNReal.ofReal (flowG L b ^ (-(3 : ℤ))) *
          volumeBiased L b (fun A => ENNReal.ofReal (normalizedVolume L b A ^ 2)) *
          (rootBracket L b (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * 1) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)) ≤
          ENNReal.ofReal (C * flowG L b ^ (-(3 : ℤ)))) :
    avg L b (z L b ^ 2) ≤ ENNReal.ofReal C := by
  have hg := gp h
  have hx := cp h
  have hm' : volumeBiased L b (fun K => ENNReal.ofReal (finLift (attachRate L b 1) K) * 1) = 1 := by
    rw [vb h]
    simp only [mul_one, finLift_coe]
    change avg L b (D L b 0) = 1
    rw [avgD h, hm, ENNReal.ofReal_one]
  rw [hp, hm', mul_one, ENNReal.div_self (ENNReal.ofReal_pos.mpr
    (show 0 < flowG L b * chiReal L b ^ 2 by positivity)).ne' ENNReal.ofReal_ne_top, mul_one,
    ENNReal.ofReal_mul hC.le, mul_comm (ENNReal.ofReal C)] at hs
  have hn : 0 < flowG L b ^ (-(3 : ℤ)) := by positivity
  have ht := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hn).ne' ENNReal.ofReal_ne_top).mp hs
  rw [vb h] at ht
  have hh (A : X) : 0 ≤ normalizedVolume L b A :=
    div_nonneg ENNReal.toReal_nonneg (zp h).le
  simp only [ENNReal.ofReal_pow (hh _)] at ht
  exact ht

end Auxiliary2985.AlternatingOpenPathMassUpper

open Auxiliary2985.AlternatingOpenPathMassUpper

set_option linter.unusedVariables false in
theorem alternating_open_path_mass_upper_alt_of_inputs
    (h_even_cycle_trace_and_volume_truncation : ∀ (m : ℕ) (inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ D > (0 : ℝ), ∀ (a b : Fin m → ℕ) (ν P : ℝ), 0 < ν → 0 < P →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let graph := ContactGraph.cycle m
        let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let half := fun i : Fin (2 * m) => (⟨i.val / 2, by omega⟩ : Fin m)
        let degrees := fun (a b : Fin m → ℕ) (i : Fin (2 * m)) =>
          if graph.odd i then b (half i) else a (half i)
        let ordinaryMass := fun a b (test : Fin m → ℕ → ℝ≥0) =>
          alternatingCycleMeasure L β m (degrees a b) (fun i n => test (half i) n)
        let mass := fun (fe fo : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) =>
          exposureSum L β graph root
            (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
              clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
              else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
            (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) (fun _ => 0)
            (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
              (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
              else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        ∀ test : Fin m → ℕ → ℝ≥0, (∀ j n, test j n ≤ 1) →
          let fe := fun j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ a j)
          let fo := fun j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ b j)
          let H := fun θ j (A C : Sh) => ((Z A : ℂ) ^ a j) *
            block θ (fun E => (Z E : ℂ) ^ b j) (test j) A C
          let cap := flowLambda L β ^ (-ν)
          let cut := fun (k : Fin m → ℕ) j (A : Finset (Fin 6 → ℤ)) => if k j = 0 ∨ Z A ≤ cap
            then ENNReal.ofReal (Z A ^ k j) else 0
          let ordinary := Finset.univ.filter fun j => a j = 0 ∧ b j = 0 ∧ ∀ n, test j n = 1
          (∀ θ j A C, Summable (term θ (fun E => (Z E : ℂ) ^ b j) (test j) A C)) ∧
          (∀ θ, Summable (wordTerm (H θ))) ∧ Integrable (fun θ => tr (H θ)) (nuMeasure L β) ∧
          mass fe fo test < ⊤ ∧
          (ordinaryMass a b test : ℂ) = (∫ θ, tr (H θ) ∂nuMeasure L β) / (continuumC4 : ℂ) ∧
          ((Finset.univ.filter (fun j => 0 < a j)).card +
              (Finset.univ.filter (fun j => 0 < b j)).card ≤ 4 →
            2 ≤ ordinary.card →
            mass fe fo test ≤ ENNReal.ofReal (C * flowLambda L β ^ (-D)) ∧
            mass fe fo test - mass (cut a) (cut b) test ≤ ENNReal.ofReal (C * flowLambda L β ^ P)))
    (h_unmarked_cycle_attachment_profiles : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
    let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    err β θ < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| + (err β θ).toReal ≤ C * d ^ (2 / 100000 : ℝ) ∧
    markVariance L β θ ≤ ENNReal.ofReal (C * d ^ (3 / 5 - 4 / 1000000 : ℝ))))
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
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
    (h_alternating_volume_block_hilbert_schmidt : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (a b c : ℕ) (r : ℕ), 18 ≤ r → Even r →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let G := flowG L β
        let χ := chiReal L β
        let f := fun A : Finset (Fin 6 → ℤ) => (Z A : ℂ) ^ b
        let vb := volumeBiased L β
        let z := fun A => normalizedVolume L β A
        let R := fun A : Sh => attachmentRow L β (fun _ C => ENNReal.ofReal (z C ^ b)) A.val
        let pair := rootBracket L β (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C *
              ENNReal.ofReal (z A ^ (2 * a) * z C ^ (2 * b))) / ENNReal.ofReal (G * χ ^ 2)
        let first := ENNReal.ofReal (G ^ (-(2 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * c))) *
          ∑' A, prob A * ENNReal.ofReal (Z A ^ (2 * a)) * R A ^ 2
        let second := ENNReal.ofReal (G ^ (-(3 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * c))) * pair
        (∀ A C, ‖block 0 f (fun _ => 1) A C‖ₑ ≤ ENNReal.ofReal G⁻¹ * R A) ∧
        ∀ (θ : UnitAddTorus (Fin 6)) (test : ℕ → ℝ≥0), (∀ n, test n ≤ 1) →
          (∀ A C, Summable (term θ f test A C) ∧
            ‖block θ f test A C‖ ≤ ‖block 0 f (fun _ => 1) A C‖) ∧
          (∑' (A : Sh) (C : Sh), prob A * prob C *
            ‖(Z A : ℂ) ^ a * block θ f test A C * (Z C : ℂ) ^ c‖ₑ ^ 2) ≤ first ∧
          first ≤ second ∧ second ≤ ENNReal.ofReal (C₀ * G ^ (-(3 : ℤ))))
    (h_positive_two_contact_kernel_and_boundary : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let G := flowG L β
        let normal := fun (A C : Sh) => G ^ 2 * chiReal L β * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ E _ _ => f E) A.val (z +ᵥ C.val) / (normal A C : ℂ)
        let B₀ := fun A C => ∑' z, term 0 (fun _ => 1) A C z
        let residualTerm := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ)
            (A C : Sh) (p : (Fin 6 → ℤ) × Sh) =>
          let C' := p.1 +ᵥ C.val
          let E := p.2.val
          let μ := percolationMeasure L β {ω | (E : Set (Fin 6 → ℤ)) ∈ clustersOff (A.val ∪ C') ω}
          let wt := μ * mergeRate L A.val E * mergeRate L E C'
          let extra := Real.exp ((β : ℝ) * (mergeRate L E (A.val ∩ C')).toReal) - 1
          mFourier p.1 θ * f E * (wt.toReal : ℂ) * (extra : ℂ) / (normal A C : ℂ)
        let R := fun θ f A C => ∑' p, residualTerm θ f A C p
        let R₀ := R 0 (fun _ => 1)
        (∀ A C, (B₀ A C).im = 0 ∧ 0 ≤ (B₀ A C).re ∧ (B₀ A C).re ≤
            G⁻¹ * min (attachRate L β 1 A.val) (attachRate L β 1 C.val)) ∧
        (∑' (A : Sh) (C : Sh), prob A * prob C * ‖B₀ A C‖ₑ ^ 2) ≤ ENNReal.ofReal (C₀ / G) ∧
        (∀ A C, (R₀ A C).im = 0 ∧ 0 ≤ (R₀ A C).re ∧ R₀ A C = R₀ C A) ∧
        (∀ A : Sh, 0 < prob A →
          (∑' C, prob C * ENNReal.ofReal (R₀ A C).re) = boundaryOverlapWeight L β A.val) ∧
        volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * flowLambda L β ^ (3 / 5 : ℝ)) ∧
        ∀ (θ₁ θ₂ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ) (b d : ℝ≥0),
          (∀ A : Sh, ‖f A.val‖ ≤ b ∧ ‖g A.val‖ ≤ d) →
          IsCovariant (θ₁ - θ₂) f → IsCovariant θ₂ g →
          (∀ A C, Summable (term θ₂ f A C) ∧ Summable (residualTerm θ₂ f A C) ∧
            ‖R θ₂ f A C‖ ≤ b * (R₀ A C).re) ∧
          ∀ A : Sh,
            let error := fun C : Sh => ((prob C).toReal : ℂ) * R θ₂ f A C * g C.val
            Summable error ∧ markedBlock L β (fun _ E _ _ => f E) g A.val =
              contactOperator L β (fun E => f E * contactOperator L β g E) A.val - ∑' C, error C)
    (h_marked_attachment_means : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    secondBiasedMean L β (attachRate L β 1) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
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
    (n : ℕ) (hn : 2 ≤ n) (heven : Even n) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        ∀ oddStart : Bool,
        let g := ContactGraph.path n oddStart
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let one := fun _ : Set (Fin 6 → ℤ) => (1 : ℂ)
        let D₁ := finLift (fun A => ((attachRate L β 1 A : ℝ) : ℂ))
        let D₂ := finLift (fun A => ((attachRate L β 2 A : ℝ) : ℂ))
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let BZ := markedBlock L β (fun _ A _ _ => (normalizedVolume L β A : ℂ))
        let innerB := fun f h => (clusterInner L β f h).re
        let plain := exposureIe L β g root baseMarks (fun _ _ _ _ => 1)
        plain = (if oddStart then innerB D₁ ((B^[n / 2 - 1]) D₁)
          else innerB one ((B^[n / 2]) one)) ∧
        plain ≤ 1 + C * lam ^ (2e-5 / 4 : ℝ) ∧
        ∀ j : Fin g.n, g.odd j = true →
          let marked := exposureIe L β g root (marks (some j)) (fun _ _ _ _ => 1)
          marked = (if oddStart then
            if j = root ∨ j = Fin.last n then innerB D₂ ((B^[n / 2 - 1]) D₁)
            else innerB D₁ ((B^[j.val / 2 - 1]) (BZ ((B^[(n - j.val) / 2 - 1]) D₁)))
          else innerB one ((B^[j.val / 2]) (BZ ((B^[(n - j.val) / 2]) one)))) ∧
          marked ≤ 1 + C * lam ^ (2e-5 / 4 : ℝ) := by
  obtain ⟨τ₀,hτ₀,hHS⟩ := h_alternating_volume_block_hilbert_schmidt Cb CopAbs δ M c₀
    K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τ₀,hτ₀,?_⟩
  intro τe hτ hτ' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨C,hC,N,hN⟩ := hHS τe hτ hτ' 0 0 1 18 le_rfl (by decide)
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨c,hc,_,_,_,_,_,_,N',hN'⟩ := h_stopped_scale_window 0 1 le_rfl zero_lt_one
    δ M c₀ K K' hc₀ hc₀1
  let A := (6+C)*(1+c⁻¹)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨(1+A)^(n+3), by positivity, max (max N N') (max 1 ⌈c₀⁻¹ / 1⌉₊), ?_⟩
  intro L hL T E β hb hs ht
  obtain ⟨⟨hL₁,hL₂⟩,hL₃,hL₄⟩ := (show (N ≤ L ∧ N' ≤ L) ∧ 1 ≤ L ∧ ⌈c₀⁻¹ / 1⌉₊ ≤ L by
    simpa only [max_le_iff] using hL)
  have h : Valid L β := ⟨hL₃,hb⟩
  have half : entryS0 L / 2 ≤ flowTime L β :=
    (half_le_self (show 0 ≤ entryS0 L from sq_nonneg _)).trans hs
  obtain ⟨hd,hd1⟩ := Auxiliary154.small_coupling hL₃ E.1 zero_lt_one hL₄ hb hs ht
  have hg := ((hN' L hL₂ T E.1).2.2 β hb half ht).2.2.2.1
  have he := Auxiliary154.eta_le E.1 hb half ht
  obtain ⟨_,hm₂,hm⟩ := h_marked_attachment_means L hL₃ β hb
  have hv : vRate L β ≤ 0 := by
    have hr := (E.1.1.2.2.2 β β.coe_nonneg (by simpa using hb) half ht).2.1
    have hle : vRate L β / flowLambda L β ≤ 0 := by linarith [(abs_le.mp hr).2]
    simpa only [zero_mul] using (div_le_iff₀ hd).mp hle
  have hm' : volumeBiasedReal L β (finLift (attachRate L β 2)) ≤ 1 := by
    rw [hm₂]
    linarith
  -- With both pair powers zero the normalized pair mass is one.
  have hv₂ : avg L β (z L β ^ 2) ≤ ENNReal.ofReal C := by
    apply moment_from_pair h hC hm
      ((h_moment_generator L hL₃ β hb).2.2.1 (fun _ => 1))
    have hbound := ((hN L hL₁ T E β hb hs ht).2 0 (fun _ => 1) (fun _ => le_rfl)).2.2.2
    simpa only [Nat.mul_zero, Nat.mul_one, pow_zero, one_mul, ENNReal.ofReal_one] using hbound
  have H := control h hc hC hd hd1 hg hv₂ he hm hm'
  exact finish_paths h H hn heven _ (final_pow ha.le (Real.rpow_nonneg hd.le _)
    (Real.rpow_le_one hd.le hd1 (by norm_num)))

end Z6
