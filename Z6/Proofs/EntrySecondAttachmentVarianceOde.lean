module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.EntryDeletionSpectrumBounds
import Z6.Assembly.MarkResidualAndKernelIdentities
import Z6.Proofs.EntryFourierVarianceDampingOdeAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Defs.Sec2
import Z6.Assembly.AttachmentNormalization
import Z6.Foundations.Rerooting
import Z6.Proofs.EntryWalkInitialScalarLimits
import all Z6.Proofs.SecondAttachmentHTermBound
import all Z6.Proofs.EntrySecondAttachmentVarianceOdeAux

/-!
# Second attachment variance: the damped differential inequality

The estimates of the individual terms are in `Z6.Proofs.EntrySecondAttachmentVarianceOdeAux`.
-/

public section

open MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace EntrySecondAttachmentSplit

private theorem ssae_toReal1 {x : ℝ≥0∞} {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (h : ENNReal.ofReal s * x ≤ ENNReal.ofReal t) : x.toReal ≤ t / s := by
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal ht] at h2
  rw [le_div_iff₀ hs]
  linarith

/-- The final Young-inequality arithmetic, with `s = √η₂`, `t = √η₁`, `q² = Q`. -/
private theorem ssae_final {d g v X1 X2 X3 lin sqr s t q δ j R Cr Ck Cv : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hq : 0 ≤ q) (hδ : δ ≤ 1 / 50)
    (hR : 1 ≤ R) (hCv : 0 < Cv) (hCk : 0 < Ck)
    (hgv : |g| + |v| ≤ 1 / 100)
    (h0 : d + (3 + 2 * g + 2 * v) * s ^ 2 ≤
      2 * (1 + v / 3) * X1 + 3 * X2 + 4 * X3 + lin + 2 * sqr)
    (h1 : X1 ≤ s * t) (h2 : X2 ≤ s * (δ * s)) (h3 : X3 ≤ δ * s * q)
    (hq2 : q ^ 2 = Cv * R ^ 2 * t ^ 2 + Cv * j ^ 2)
    (h4 : lin ≤ 2 * Cr * j * s * (3 / 2)) (h5 : sqr ≤ 2 * Ck * j ^ 2 * (3 / 2)) :
    d + 1 * s ^ 2 ≤ (5 + Cv + 9 * Cr ^ 2 + 6 * Ck) * (R ^ 2 * t ^ 2 + j ^ 2) := by
  have hg := (abs_le.mp ((le_add_of_nonneg_right (abs_nonneg v)).trans hgv)).1
  have hv := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg g)).trans hgv)
  have hc : (298 / 100) * s ^ 2 ≤ (3 + 2 * g + 2 * v) * s ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [neg_abs_le g, neg_abs_le v]) (sq_nonneg s)
  have e1 : 2 * (1 + v / 3) * X1 ≤ 2 * (1 + v / 3) * (s * t) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have e1' : 2 * (1 + v / 3) * (s * t) ≤ (201 / 100) * (s * t) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hs ht)
  have y1 : (201 / 100) * (s * t) ≤ s ^ 2 / 4 + 41 / 10 * t ^ 2 := by
    have h := sq_nonneg (s / 2 - 201 / 100 * t)
    have e : (s / 2 - 201 / 100 * t) ^ 2 =
        s ^ 2 / 4 - 201 / 100 * (s * t) + 40401 / 10000 * t ^ 2 := by ring
    linarith [sq_nonneg t]
  have y2 : X2 ≤ s ^ 2 / 50 := by
    have h := mul_le_mul_of_nonneg_right hδ (sq_nonneg s)
    have e : s * (δ * s) = δ * s ^ 2 := by ring
    linarith
  have y3 : 4 * X3 ≤ s ^ 2 / 25 + q ^ 2 / 25 := by
    have hsq : δ * s * q ≤ 1 / 50 * (s * q) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hδ (mul_nonneg hs hq)
    have h := sq_nonneg (s - q)
    have e : (s - q) ^ 2 = s ^ 2 - 2 * (s * q) + q ^ 2 := by ring
    linarith
  have y4 : lin ≤ s ^ 2 / 4 + 9 * Cr ^ 2 * j ^ 2 := by
    have h := sq_nonneg (s / 2 - 3 * Cr * j)
    have e : (s / 2 - 3 * Cr * j) ^ 2 = s ^ 2 / 4 - 3 * Cr * j * s + 9 * Cr ^ 2 * j ^ 2 := by
      ring
    linarith
  have hR2 : t ^ 2 ≤ R ^ 2 * t ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg t) (one_le_pow₀ hR)
  have hp1 : 0 ≤ R ^ 2 * t ^ 2 := by positivity
  have hp2 : 0 ≤ Cr ^ 2 * j ^ 2 := by positivity
  have hp3 : 0 ≤ j ^ 2 := sq_nonneg j
  have hp4 : 0 ≤ Cv * (R ^ 2 * t ^ 2) := by positivity
  have hp5 : 0 ≤ Ck * j ^ 2 := by positivity
  have hp6 : 0 ≤ Cv * j ^ 2 := by positivity
  have hp7 : 0 ≤ Cr ^ 2 * (R ^ 2 * t ^ 2) := by positivity
  have hp8 : 0 ≤ Ck * (R ^ 2 * t ^ 2) := by positivity
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hgoal : (5 + Cv + 9 * Cr ^ 2 + 6 * Ck) * (R ^ 2 * t ^ 2 + j ^ 2) =
      5 * (R ^ 2 * t ^ 2) + Cv * (R ^ 2 * t ^ 2) + 9 * (Cr ^ 2 * (R ^ 2 * t ^ 2)) +
        6 * (Ck * (R ^ 2 * t ^ 2)) + 5 * j ^ 2 + Cv * j ^ 2 + 9 * (Cr ^ 2 * j ^ 2) +
        6 * (Ck * j ^ 2) := by ring
  have hq2' : q ^ 2 = Cv * (R ^ 2 * t ^ 2) + Cv * j ^ 2 := by rw [hq2]; ring
  have h5' : 2 * sqr ≤ 6 * (Ck * j ^ 2) := by linarith
  have y4' : lin ≤ s ^ 2 / 4 + 9 * (Cr ^ 2 * j ^ 2) := by linarith
  rw [hgoal]
  linarith only [h0, hc, e1, e1', y1, y2, y3, y4', h5', hq2', hR2, hp1, hp2, hp3, hp4, hp5,
    hp6, hp7, hp8, hs2]

private theorem ssae_one_le_entryR {L : ℕ} (hL : 1 ≤ L) : 1 ≤ entryR L := by
  have hj := entryJ_pos hL
  have hl : 0 ≤ Real.log (entryJ L)⁻¹ :=
    Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hj, (Auxiliary521.entryJ_lt_one hL).le⟩)
  rw [entryR]
  linarith

set_option linter.unusedVariables false in
theorem ode_of_inputs
    (h_evo : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let Site := Fin 6 → ℤ
      let n₁ := finLift (fun A => attachRate L β 1 A - 1)
      let n₂ := finLift (centredD2 L β)
      let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
      let Z := normalizedVolume L β
      let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
      let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
        rootBracket L β (fun ω A =>
          ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
      let ℓ := fun m (A C : Finset Site) =>
        ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
      let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
        ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
      let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
        (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
      let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
      let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
      let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
      let cross₁ := fun A => n₂ A * n₁ A
      let quad := fun A => n₂ A * Tn₂ A
      let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
      ContDiffOn ℝ 1 eta {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} ∧
      eta2 L β < ⊤ ∧ near < ⊤ ∧ far < ⊤ ∧ far₁ < ⊤ ∧ sq < ⊤ ∧
      (∀ f ∈ ({cross₁, quad, cross₂} : Set (Set Site → ℝ)),
        Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal * f (cluster ω 0))
          (percolationMeasure L β)) ∧
      timeDeriv L eta β + (3 + 2 * gRate L β + 2 * vRate L β) * eta β ≤
        2 * (1 + vRate L β / 3) * volumeBiasedReal L β cross₁ +
          3 * volumeBiasedReal L β quad + 4 * volumeBiasedReal L β cross₂ +
          2 * near.toReal + 4 * far.toReal + 4 * far₁.toReal + 2 * sq.toReal)
    (h_row : ∀ (c₀ C₀ : ℝ), 0 < c₀ → 0 < C₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K3 := fun β =>
          let τ := twoPoint L β
          J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
        let K4 := fun β =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        te ≤ T →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
          c₀ ≤ flowG L β ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
          (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
          |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
          (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let m₂ := volumeMoment L β 2
          let row := finLift fun A : Finset Site =>
            (∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B *
              finLift (fun C =>
                ENNReal.ofReal (contactLossNum L β 2 A C) +
                2 * ENNReal.ofReal (contactLossNum L β 2 C A) +
                2 * (C.card : ℝ≥0∞) * ENNReal.ofReal (contactLossNum L β 1 C A)) B
              ∂percolationMeasure L β) / A.card
          (volumeBiased L β (fun A => row A ^ 2)) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal (C * entryJ L * chiReal L β * m₂.toReal))
    (h_squared : ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let Site := Fin 6 → ℤ
      let J := fun z => ENNReal.ofReal (interaction L z)
      let χ := susceptibility L β
      let m₂ := volumeMoment L β 2
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let K2 := J ⋆ᵣ₊ τ2
      let k₂ := fun z => 2 * (m₂ * (J ⋆ᵣ₊ τ) z + χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) z)
      let squaredLoss := (1 / 2 : ℝ≥0∞) * rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
          finLift (fun A' => finLift (fun B' =>
            ENNReal.ofReal (contactLossNum L β 2 A' B' + contactLossNum L β 2 B' A') ^ 2) B) A)
      squaredLoss ≤ 2 * (∑' z, K2 z * (k₂ ⋆ᵣ₊ τ2) z ^ 2))
    (h_kernel : ∀ (c₀ C₀ : ℝ), 0 < c₀ → 0 < C₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K3 := fun β =>
          let τ := twoPoint L β
          J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
        let K4 := fun β =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        te ≤ T →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
          c₀ ≤ flowG L β ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
          (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
          |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
          (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          let χ := susceptibility L β
          let m₂ := volumeMoment L β 2
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          let K2 := J ⋆ᵣ₊ τ2
          let k₂ := fun z => 2 * (m₂ * (J ⋆ᵣ₊ τ) z + χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) z)
          2 * (∑' z, K2 z * (k₂ ⋆ᵣ₊ τ2) z ^ 2) ≤
            ENNReal.ofReal (C * entryJ L ^ 2 * chiReal L β ^ 2 * m₂.toReal ^ 2))
    (h_volume : ∀ (c₀ C₀ : ℝ), 0 < c₀ → 0 < C₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K3 := fun β =>
          let τ := twoPoint L β
          J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
        let K4 := fun β =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        te ≤ T →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
          c₀ ≤ flowG L β ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
          (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
          |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
          (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          let Y := fun A : Set (Fin 6 → ℤ) => normalizedVolume L β A
          let n₁ := finLift fun A => attachRate L β 1 A - 1
          volumeBiased L β (fun A => ENNReal.ofReal (Y A ^ 2 * n₁ A ^ 2)) ≤
            ENNReal.ofReal (C * entryR L ^ 2) * eta1 L β + ENNReal.ofReal (C * entryJ L ^ 2))
    :
    ∀ (c₀ C₀ : ℝ), 0 < c₀ → 0 < C₀ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K3 := fun β =>
          let τ := twoPoint L β
          J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
        let K4 := fun β =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        te ≤ T →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
          c₀ ≤ flowG L β ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
          (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
          |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
          (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          let e := fun b : ℝ => (eta2 L b.toNNReal).toReal
          DifferentiableWithinAt ℝ e (Set.Ici 0) β ∧
          timeDeriv L e β + c * e β ≤ C * (entryR L ^ 2 * (eta1 L β).toReal + entryJ L ^ 2) := by
  intro c₀ C₀ hc₀ hC₀
  obtain ⟨Cr, hCr, Lr, hrow⟩ := h_row c₀ C₀ hc₀ hC₀
  obtain ⟨Ck, hCk, Lk, hker⟩ := h_kernel c₀ C₀ hc₀ hC₀
  obtain ⟨Cv, hCv, Lv, hvol⟩ := h_volume c₀ C₀ hc₀ hC₀
  obtain ⟨Sp, _, spec⟩ := entry_deletion_spectrum_bounds
  have hj := (Auxiliary521.tendsto_entryJ.mono_right nhdsWithin_le_nhds).const_mul C₀
  rw [mul_zero] at hj
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.1 ((Filter.eventually_ge_atTop 1).and
    (hj.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))))
  refine ⟨1, 5 + Cv + 9 * Cr ^ 2 + 6 * Ck, one_pos, by positivity,
    max (max Lr Lk) (max Lv L₁), ?_⟩
  intro L hL T βe te J K3 K4 heT hist win β hβ hlo hhi e
  obtain ⟨hL1, hsmall⟩ := hL₁ L (le_of_max_le_right (le_of_max_le_right hL))
  change C₀ * entryJ L < 1 / 1000 at hsmall
  have hrowβ := hrow L (le_of_max_le_left (le_of_max_le_left hL)) T heT hist win β hβ hlo hhi
  have hkerβ := hker L (le_of_max_le_right (le_of_max_le_left hL)) T heT hist win β hβ hlo hhi
  have hvolβ := hvol L (le_of_max_le_left (le_of_max_le_right hL)) T heT hist win β hβ hlo hhi
  have hsq := h_squared L hL1 β hβ
  have hev := h_evo L hL1 β hβ
  dsimp only at hrowβ hkerβ hvolβ hsq hev
  obtain ⟨hcd, he2, hnear, hfar, hfar₁, hsqf, _, hode⟩ := hev
  obtain ⟨_, hG0, _, hspec, _⟩ := spec L hL1 β hβ
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hb
  have hj0 := entryJ_pos hL1
  have hc : chiReal L β ≤ Real.exp T := (exp_flowTime hb).symm.trans_le
    (Real.exp_le_exp.mpr hhi)
  have h4 := (hist β hβ (one_le_chiReal hb) hc).2.2.2
  obtain ⟨hg, _, hgv, h3⟩ := win β hβ hlo hhi
  have herr := Auxiliary1048.error_bound hβ (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    (mul_pos hC₀ hj0).le h3 h4
  have hG : 0 < flowG L β := by linarith
  -- differentiability
  have hmem : (β : ℝ) ∈ {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} :=
    ⟨β.2, hb⟩
  have hdiff : DifferentiableWithinAt ℝ e (Set.Ici 0) β := by
    refine ((hcd.differentiableOn (by norm_num)) β hmem).mono_of_mem_nhdsWithin ?_
    have hU : IsOpen {b : ℝ | ENNReal.ofReal b < criticalIntensity L} :=
      isOpen_lt ENNReal.continuous_ofReal continuous_const
    filter_upwards [inter_mem_nhdsWithin (Set.Ici (0 : ℝ)) (hU.mem_nhds hb),
      self_mem_nhdsWithin] with b hb' hb0
    exact ⟨hb0, hb'.2⟩
  refine ⟨hdiff, ?_⟩
  -- the spectral ratio δ = err / G is small
  obtain ⟨δ, hδ0, hδ, hT⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 / 50 ∧
      (volumeBiased L β fun A =>
        ‖contactOperator L β (fun B => ((finLift (centredD2 L β) B : ℝ) : ℂ)) A‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (δ * Real.sqrt (eta2 L β).toReal) :=
    ⟨_, div_nonneg ENNReal.toReal_nonneg hG.le,
      (div_le_iff₀ hG).2 (herr.trans (by linarith)), hspec⟩
  have h1f := ssae_eta1_lt_top hL1 hβ
  have hE : e β = (eta2 L β).toReal := by simp only [e, Real.toNNReal_coe]
  have hnT (K : Set (Fin 6 → ℤ)) :
      ENNReal.ofReal |(contactOperator L β (fun B => ((finLift (centredD2 L β) B : ℝ) : ℂ)) K).re| ≤
        ‖contactOperator L β (fun B => ((finLift (centredD2 L β) B : ℝ) : ℂ)) K‖ₑ :=
    (ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)).trans_eq (ofReal_norm _)
  have hs2 : (volumeBiased L β fun K => ENNReal.ofReal |finLift (centredD2 L β) K| ^ 2) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt (eta2 L β).toReal) :=
    le_of_eq (by rw [ssae_eta2, ssae_sqrt_eq he2])
  have hs1 : (volumeBiased L β fun K =>
      ENNReal.ofReal |finLift (fun A => attachRate L β 1 A - 1) K| ^ 2) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt (eta1 L β).toReal) :=
    le_of_eq (by rw [ssae_eta1 hL1 hβ, ssae_sqrt_eq h1f])
  -- the volume term
  have hQ0 : 0 ≤ Cv * entryR L ^ 2 * (eta1 L β).toReal + Cv * entryJ L ^ 2 := by positivity
  have hQ : (volumeBiased L β fun K => ENNReal.ofReal
      |normalizedVolume L β K * finLift (fun A => attachRate L β 1 A - 1) K| ^ 2) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (Cv * entryR L ^ 2 * (eta1 L β).toReal + Cv * entryJ L ^ 2)) := by
    have hv : (volumeBiased L β fun K => ENNReal.ofReal
        |normalizedVolume L β K * finLift (fun A => attachRate L β 1 A - 1) K| ^ 2) ≤
        ENNReal.ofReal (Cv * entryR L ^ 2 * (eta1 L β).toReal + Cv * entryJ L ^ 2) := by
      calc _ = volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2 *
            finLift (fun A => attachRate L β 1 A - 1) A ^ 2)) := by
            congr 1
            funext K
            rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_pow]
        _ ≤ _ := hvolβ
        _ = _ := by
          conv_rhs => rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal h1f.ne]
    calc _ ≤ (ENNReal.ofReal (Cv * entryR L ^ 2 * (eta1 L β).toReal + Cv * entryJ L ^ 2)) ^
          (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hv (by norm_num)
      _ = _ := by rw [ssae_sqrt_eq ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal hQ0]
  -- the three Cauchy-Schwarz bounds
  have hX1 := ssae_pair hβ _ _ _ _ (fun _ => le_rfl) (fun _ => le_rfl)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hs2 hs1
  have hX2 := ssae_pair hβ _ _ _ _ (fun _ => le_rfl) hnT
    (Real.sqrt_nonneg _) (mul_nonneg hδ0 (Real.sqrt_nonneg _)) hs2 hT
  have hX3 := ssae_pair hβ _ _ _ _ hnT (fun _ => le_rfl)
    (mul_nonneg hδ0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) hT hQ
  -- the linear loss terms
  have hm : 0 < (volumeMoment L β 2).toReal := by
    rw [volumeMoment_two]
    exact pos_of_mul_pos_right (Auxiliary913.scale_pos hL1 hβ) hG.le
  have hB : 0 ≤ Cr * entryJ L * chiReal L β * (volumeMoment L β 2).toReal := by positivity
  have hlin := ssae_linear hL1 hβ hB hrowβ he2 hnear hfar hfar₁
  rw [← volumeMoment_two] at hlin
  have hG2 : 1 / flowG L β ^ 2 ≤ 3 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hlin' := hlin.trans (le_of_eq (show 2 * (flowG L β * (volumeMoment L β 2).toReal) *
      chiReal L β * (Real.sqrt (eta2 L β).toReal *
        (Cr * entryJ L * chiReal L β * (volumeMoment L β 2).toReal)) /
      (flowG L β ^ 3 * (volumeMoment L β 2).toReal ^ 2 * chiReal L β ^ 2) =
      (2 * Cr * entryJ L * Real.sqrt (eta2 L β).toReal) * (1 / flowG L β ^ 2) by
    field_simp))
  have hlin'' := hlin'.trans (mul_le_mul_of_nonneg_left hG2 (by positivity))
  -- the squared loss
  have hsq2 := (ssae_sq hL1 hβ).trans ((mul_le_mul' le_rfl hsq).trans (mul_le_mul' (le_refl (2 : ℝ≥0∞)) hkerβ))
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)] at hsq2
  have hsq3 := ssae_toReal1 (by positivity) (by positivity) hsq2
  have hG3 : 1 / flowG L β ^ 3 ≤ 3 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsq4 := hsq3.trans (le_of_eq (show 2 * (Ck * entryJ L ^ 2 * chiReal L β ^ 2 *
      (volumeMoment L β 2).toReal ^ 2) /
      (flowG L β ^ 3 * (volumeMoment L β 2).toReal ^ 2 * chiReal L β ^ 2) =
      (2 * Ck * entryJ L ^ 2) * (1 / flowG L β ^ 3) by
    field_simp))
  have hsq5 := hsq4.trans (mul_le_mul_of_nonneg_left hG3 (by positivity))
  beta_reduce at hlin'' hsq5
  have hfin := ssae_final (d := timeDeriv L e β) (g := gRate L β) (v := vRate L β)
    (s := Real.sqrt (eta2 L β).toReal) (t := Real.sqrt (eta1 L β).toReal)
    (q := Real.sqrt (Cv * entryR L ^ 2 * (eta1 L β).toReal + Cv * entryJ L ^ 2))
    (j := entryJ L) (R := entryR L) (Cr := Cr) (Ck := Ck) (Cv := Cv)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hδ
    (ssae_one_le_entryR hL1) hCv hCk hgv
    (by
      rw [Real.sq_sqrt ENNReal.toReal_nonneg, ← hE]
      linarith [hode])
    hX1 hX2 hX3
    (by rw [Real.sq_sqrt hQ0, Real.sq_sqrt ENNReal.toReal_nonneg])
    hlin'' hsq5
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg, ← hE] at hfin
  exact hfin

end EntrySecondAttachmentSplit
end Z6
