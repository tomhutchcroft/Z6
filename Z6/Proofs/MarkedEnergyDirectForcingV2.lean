module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec8
public import Z6.Defs.EntryStanding
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Foundations.Brackets
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedEnergyHighFrequencyTailAux
import Z6.Proofs.MarkedRowCrudeSquareBound

/-!
# Direct forcing in the marked energy equation

Use Fourier feedback at order four for the row trace, then apply Cauchy-Schwarz with one copy of
the cutoff on each factor.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped ContDiff

namespace Z6
namespace Auxiliary2310

private abbrev Freq := UnitAddTorus (Fin 6)
private abbrev Site := Fin 6 → ℤ

private theorem entry_margin (Cb : ℝ) :
    ∃ N : ℕ, ∀ L ≥ N, Cb * entryR L ≤ entryS0 L / 4 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (max 0 (4 * Cb)))
  refine ⟨N, fun L hL => ?_⟩
  have hlog := hN L hL
  have hR : 0 ≤ entryR L := by
    rw [entryR_eq]
    linarith only [(le_max_left (0 : ℝ) (4 * Cb)).trans hlog]
  have hR' : 4 * Cb ≤ entryR L := by
    rw [entryR_eq]
    linarith only [(le_max_right (0 : ℝ) (4 * Cb)).trans hlog]
  have h := mul_le_mul_of_nonneg_right hR' hR
  rw [entryS0]
  nlinarith only [h]

private theorem measurable_volumeBiased {X : Type*} [MeasurableSpace X] (L : ℕ) (β : ℝ≥0)
    (F : X → Set Site → ℂ) (hF : ∀ A : Finset Site, Measurable fun x => F x A) :
    Measurable fun x => volumeBiasedComplex L β (fun _ A => F x A) := by
  classical
  let G := fun (p : X × (Bond → Bool)) => ∑' A : Finset Site,
    if cluster p.2 0 = (A : Set Site) then (A.card : ℂ) * F p.1 A else 0
  have hm : Measurable G := by
    refine Measurable.tsum fun A => Measurable.ite
      ((measurableSet_cluster_eq 0 A).preimage measurable_snd)
      (measurable_const.mul ((hF A).comp measurable_fst)) measurable_const
  have he (x : X) (cfg : Bond → Bool) : G (x, cfg) = (((cluster cfg 0).encard : ℝ≥0∞).toReal : ℂ) * F x (cluster cfg 0) := by
    by_cases h : (cluster cfg 0).Finite
    · let A := h.toFinset
      have hA : (A : Set Site) = cluster cfg 0 := h.coe_toFinset
      rw [← hA]
      unfold G
      rw [tsum_eq_single A]
      · simp only [hA.symm, ite_true, Auxiliary214.encard_toReal_coe, Complex.ofReal_natCast]
      · intro B hB
        exact ite_eq_right (fun eq => hB (Finset.coe_injective (eq.symm.trans hA.symm)))
    · have htop : (cluster cfg 0).encard = ⊤ := Set.encard_eq_top h
      simp only [htop, ENat.toENNReal_top, ENNReal.toReal_top, Complex.ofReal_zero, zero_mul]
      unfold G
      simp only [ite_eq_right (fun (hA : cluster cfg 0 = _) => h (hA ▸ Finset.finite_toSet _)), tsum_zero]
  have hm' := (hm.stronglyMeasurable.integral_prod_right' (ν := percolationMeasure L β)).measurable
  simpa only [he, volumeBiasedComplex] using hm'.div_const (chiReal L β : ℂ)

private theorem cs_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ) (hg₂ : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ ∧
      |∫ x, f x * g x ∂μ| ≤
        Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hflp := (memLp_two_iff_integrable_sq hf).2 hf₂
  have hglp := (memLp_two_iff_integrable_sq hg).2 hg₂
  have hi : Integrable (fun x => f x * g x) μ := hflp.integrable_mul hglp
  have hp : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (hp.symm ▸ hflp) (hp.symm ▸ hglp)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by simp only [norm_mul]
    _ ≤ _ := by
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow] using hh

private theorem feedback_bound {Cp B H A P : ℝ}
    (hCp : 0 ≤ Cp) (hB : 1 ≤ B) (hH : 1 ≤ H) (hA : 0 ≤ A) (hP : 0 ≤ P)
    {J : ℝ≥0∞} (hJ : J ≤ ENNReal.ofReal (B + A))
    (h : ENNReal.ofReal P ≤ ENNReal.ofReal Cp * (1 + ENNReal.ofReal (H ^ 4) * J)) :
    P ≤ (Cp * (B + 1)) * H ^ 4 * (1 + A) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hHA : 1 ≤ H ^ 4 * (1 + A) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) (by linarith only [hA])
  have hBA : B + A ≤ B * (1 + A) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB) hA]
  have h' : ENNReal.ofReal P ≤ ENNReal.ofReal (Cp * (1 + H ^ 4 * (B + A))) := by
    calc
      _ ≤ ENNReal.ofReal Cp * (1 + ENNReal.ofReal (H ^ 4) * J) := h
      _ ≤ ENNReal.ofReal Cp * (1 + ENNReal.ofReal (H ^ 4) * ENNReal.ofReal (B + A)) := by
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ H ^ 4),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity),
          ← ENNReal.ofReal_mul hCp]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h'
  rw [ENNReal.toReal_ofReal hP, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hmul := mul_le_mul_of_nonneg_left hBA (by positivity : 0 ≤ H ^ 4)
  calc
    P ≤ Cp * (1 + H ^ 4 * (B + A)) := hreal
    _ ≤ Cp * ((B + 1) * H ^ 4 * (1 + A)) := by
      apply mul_le_mul_of_nonneg_left _ hCp
      nlinarith only [hHA, hmul]
    _ = _ := by ring

private theorem trace_cs {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q φ : X → ℝ} (hq : AEStronglyMeasurable q μ) (hφ : AEStronglyMeasurable φ μ)
    (hq0 : ∀ x, 0 ≤ q x) (hq₂ : Integrable (fun x => q x ^ 2) μ)
    (hφ₄ : Integrable (fun x => φ x ^ 4) μ) :
    (∫⁻ x, ENNReal.ofReal (q x * φ x ^ 2) ∂μ) ≤ ENNReal.ofReal
      (Real.sqrt (∫ x, q x ^ 2 ∂μ) * Real.sqrt (∫ x, φ x ^ 4 ∂μ)) := by
  have he (x : X) : (φ x ^ 2) ^ 2 = φ x ^ 4 := by ring
  obtain ⟨hi, hcs⟩ := cs_integral (g := fun x => φ x ^ 2) hq (hφ.pow 2) hq₂ (by simpa only [he] using hφ₄)
  have hnn : ∀ x, 0 ≤ q x * φ x ^ 2 := fun x => mul_nonneg (hq0 x) (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)]
  simp only [he] at hcs
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hcs)

private theorem cutoff_cs {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u q b : X → ℝ} {n : X → ℝ≥0∞} {D N : ℝ}
    (hu : AEStronglyMeasurable u μ) (hq : AEStronglyMeasurable q μ)
    (hb : AEStronglyMeasurable b μ) (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hcut : ∀ x, u x = 0 ∨ q x ≤ D) (hD : 0 ≤ D)
    (hrow : ∀ x, ENNReal.ofReal (b x ^ 2) ≤ ENNReal.ofReal (q x) * n x)
    (hn : (∫⁻ x, n x ∂μ) ≤ ENNReal.ofReal N)
    (hN : 0 ≤ N) (hi : Integrable (fun x => u x ^ 2 * q x ^ 2) μ) :
    Integrable (fun x => u x ^ 2 * q x * b x) μ ∧
      |4 * ∫ x, u x ^ 2 * q x * b x ∂μ| ≤
        4 * Real.sqrt (∫ x, u x ^ 2 * q x ^ 2 ∂μ) * Real.sqrt (D * N) := by
  have hpoint (x : X) : ENNReal.ofReal ((u x * b x) ^ 2) ≤ ENNReal.ofReal D * n x := by
    rcases hcut x with hz | hc
    · simp [hz]
    calc
      _ ≤ ENNReal.ofReal (b x ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hu01 x).1 (hu01 x).2)
      _ ≤ ENNReal.ofReal (q x) * n x := hrow x
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _
  have hg : (∫⁻ x, ENNReal.ofReal ((u x * b x) ^ 2) ∂μ) ≤ ENNReal.ofReal (D * N) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal D * n x ∂μ := lintegral_mono hpoint
      _ = ENNReal.ofReal D * ∫⁻ x, n x ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by rw [ENNReal.ofReal_mul hD]; exact mul_le_mul_right hn _
  have hnn : 0 ≤ᵐ[μ] (fun x => (u x * b x) ^ 2) :=
    Eventually.of_forall fun x => sq_nonneg _
  have hgint : Integrable (fun x => (u x * b x) ^ 2) μ :=
    ⟨(hu.mul hb).pow 2, (hasFiniteIntegral_iff_ofReal hnn).2
      (hg.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hgint hnn] at hg
  have hgreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), ENNReal.toReal_ofReal (mul_nonneg hD hN)]
    at hgreal
  have hfint : Integrable (fun x => (u x * q x) ^ 2) μ := by simpa only [mul_pow] using hi
  obtain ⟨hint, hcs⟩ := cs_integral (f := fun x => u x * q x) (g := fun x => u x * b x)
    (hu.mul hq) (hu.mul hb) hfint hgint
  have he (x : X) : (u x * q x) * (u x * b x) = u x ^ 2 * q x * b x := by ring
  simp only [he] at hint
  simp only [he, show ∀ x, (u x * q x) ^ 2 = u x ^ 2 * q x ^ 2 from fun _ => mul_pow _ _ _] at hcs
  refine ⟨hint, ?_⟩
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgreal) (Real.sqrt_nonneg _))) (by norm_num)

private theorem forcing_scale {c Ccap Ctrace d G H A θ ε : ℝ}
    (hc : 0 < c) (hcap : 0 ≤ Ccap) (htrace : 0 ≤ Ctrace)
    (hd : 0 < d) (hH : 0 ≤ H) (hA : 0 ≤ A) (hs : c * d ^ θ ≤ G) :
    4 * Real.sqrt A *
      Real.sqrt ((Ccap * d ^ (3 / 5 - ε)) * (Ctrace * G⁻¹ ^ 2 * H ^ 2 * (1 + A))) ≤
      (4 * Real.sqrt (Ccap * Ctrace) * c⁻¹) * H * d ^ (3 / 10 - θ - ε / 2) *
        Real.sqrt A * Real.sqrt (1 + A) := by
  have hlpow : 0 < d ^ θ := Real.rpow_pos_of_pos hd _
  have hG : 0 < G := (mul_pos hc hlpow).trans_le hs
  have hinv : G⁻¹ ≤ c⁻¹ * d ^ (-θ) := by
    rw [Real.rpow_neg hd.le, ← mul_inv]
    exact inv_anti₀ (mul_pos hc hlpow) hs
  have hpow : Real.sqrt (d ^ (3 / 5 - ε)) = d ^ (3 / 10 - ε / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd.le]
    congr 1
    ring
  have hsplit :
      (Ccap * d ^ (3 / 5 - ε)) * (Ctrace * G⁻¹ ^ 2 * H ^ 2 * (1 + A)) =
        (Ccap * Ctrace) * (d ^ (3 / 5 - ε) * (G⁻¹ ^ 2 * (H ^ 2 * (1 + A)))) := by ring
  rw [hsplit, Real.sqrt_mul (mul_nonneg hcap htrace), Real.sqrt_mul (by positivity : 0 ≤ d ^ (3 / 5 - ε)),
    Real.sqrt_mul (sq_nonneg G⁻¹), Real.sqrt_mul (sq_nonneg H), hpow,
    Real.sqrt_sq (inv_nonneg.mpr hG.le), Real.sqrt_sq hH]
  calc
    _ ≤ 4 * Real.sqrt A * (Real.sqrt (Ccap * Ctrace) *
        (d ^ (3 / 10 - ε / 2) * ((c⁻¹ * d ^ (-θ)) * (H * Real.sqrt (1 + A))))) := by
      gcongr
    _ = _ := by
      rw [show 3 / 10 - θ - ε / 2 = (3 / 10 - ε / 2) + (-θ) by ring, Real.rpow_add hd]
      ring

end Auxiliary2310

open Auxiliary2310 in

set_option linter.unusedVariables false in
/-- The direct forcing includes the coefficient 4 from the energy equation. H1 supplies the early
energy, weak norm and G bound, and H2 supplies the preliminary threshold. -/
theorem marked_energy_forcing_of_inputs_v2
    (h_marked_row_crude_square_bound : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let b := fun θ : UnitAddTorus (Fin 6) =>
        volumeBiasedComplex L β (fun _ A =>
          ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)
        let n := fun θ : UnitAddTorus (Fin 6) =>
        volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
          ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
        (∀ θ, n θ < ⊤ ∧ ENNReal.ofReal (‖b θ‖ ^ 2) ≤ ENNReal.ofReal ((markedKernelHat L β θ).re) * n θ) ∧
        (∫⁻ θ, n θ ∂nuMeasure L β) ≤
          ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) *
            ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re * phi L β θ ^ 2) ∂nuMeasure L β)
    (h_two_point_fourier_energy_feedback : ∀ (Cb Ce : ℝ) (hCe : 0 < Ce)
      (p : ℝ) (hp : 3 < p) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntryEarlyG Cb L → EntryWeakThreeHalves Cb Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ βe : ℝ≥0, βe ≤ β → entryS0 L / 4 ≤ flowTime L βe →
        flowTime L βe ≤ entryS0 L →
        (∀ b₁ b₂ : ℝ≥0, βe ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ β → flowTime L b₂ ≤ entryS0 L →
          flowS L b₂ ≤ flowS L b₁) →
        (∀ b : ℝ≥0, βe ≤ b → b ≤ β → flowTime L b ≤ entryS0 L →
          1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ce / flowLambda L b ∧
          c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L) →
      let Past := {b : ℝ≥0 // βe ≤ b ∧ b ≤ β}
        let J := 1 + ⨆ b : Past, ENNReal.ofReal (markedSquareIntegral L b.1)
        let H := Real.log (1 / flowLambda L β)
        Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
        ENNReal.ofReal (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤
          ENNReal.ofReal Cₚ * (1 + ENNReal.ofReal (H ^ 4) * J))
    (h_marked_energy_cutoff_reduction : ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 10) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hη₀ : ∀ s ≤ 1, η s = 0) (hη₁ : ∀ s ≥ 2, η s = 1) (hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1) (Cb CopAbs : ℝ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let R := fun β : ℝ≥0 => flowLambda L β ^ (-3 / 20 : ℝ)
        let e := fun (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) => η (torusFreqNorm θ * corrLength L β / R β) ^ 2
        let I := fun β : ℝ≥0 => ∫ θ, e β θ * (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β
      Integrable (fun θ => e β θ * (markedKernelHat L β θ).re ^ 2) (nuMeasure L β) ∧
      Integrable (fun θ => timeDeriv L (fun a => e a.toNNReal θ) β * (markedKernelHat L β θ).re ^ 2)
        (nuMeasure L β) ∧
      markedSquareIntegral L β ≤ C₀ + I β ∧
      |∫ θ, timeDeriv L (fun a => e a.toNNReal θ) β * (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β| ≤
        C * flowLambda L β ^ (3 / 10 - 2 * ε) ∧
      ∀ θ : UnitAddTorus (Fin 6), R β ≤ torusFreqNorm θ * corrLength L β →
        (markedKernelHat L β θ).re ≤ C * flowLambda L β ^ (3 / 5 - ε))
    (h_scale_exponent_lower_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
      (hδ : δ ≤ 1e-8),
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
          c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 10) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hη₀ : ∀ s ≤ 1, η s = 0) (hη₁ : ∀ s ≥ 2, η s = 1) (hη01 : ∀ s, 0 ≤ η s ∧ η s ≤ 1) (Cb CopAbs : ℝ) (Ce : ℝ) (hCe : 0 < Ce)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
    ∀ (βe : ℝ≥0), βe ≤ β → entryS0 L / 4 ≤ flowTime L βe →
      flowTime L βe ≤ entryS0 L →
      (∀ b₁ b₂ : ℝ≥0, βe ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ β → flowTime L b₂ ≤ entryS0 L →
        flowS L b₂ ≤ flowS L b₁) →
      (∀ b : ℝ≥0, βe ≤ b → b ≤ β → flowTime L b ≤ entryS0 L →
        1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ce / flowLambda L b ∧
        c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L) →
    let R := fun β : ℝ≥0 => flowLambda L β ^ (-3 / 20 : ℝ)
      let e := fun (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) => η (torusFreqNorm θ * corrLength L β / R β) ^ 2
      let I := fun β : ℝ≥0 => ∫ θ, e β θ * (markedKernelHat L β θ).re ^ 2 ∂nuMeasure L β
    let b := fun θ : UnitAddTorus (Fin 6) =>
      (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
    let n := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
        ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
    ∀ (A : ℝ), I β = A →
    (∀ b : ℝ≥0, βe ≤ b → b < β → I b < A) →
      (∫⁻ θ, n θ ∂nuMeasure L β) ≤
        ENNReal.ofReal (C * (flowG L β)⁻¹ ^ 2 * (Real.log (1 / flowLambda L β)) ^ 2 * (1 + A)) ∧
      Integrable (fun θ => e β θ * (markedKernelHat L β θ).re * b θ) (nuMeasure L β) ∧
      |4 * ∫ θ, e β θ * (markedKernelHat L β θ).re * b θ ∂nuMeasure L β| ≤
        C * (Real.log (1 / flowLambda L β)) * flowLambda L β ^ (3 / 10 - (2 / 7 + 8 * δ) - ε / 2) *
          Real.sqrt A * Real.sqrt (1 + A) := by
  obtain ⟨τe₀, hτe₀, hcutoff⟩ :=
    h_marked_energy_cutoff_reduction ε hε hεsmall η hη hη₀ hη₁ hη01 Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτe₀, fun τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst => ?_⟩
  obtain ⟨C₀, hC₀, Ccap, hCcap, Lcap, cutoff⟩ := hcutoff τe hτe hτele Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  let Ce' := max Ce Cweak
  have hCe' : 0 < Ce' := lt_max_of_lt_left hCe
  obtain ⟨Cp, hCp, Lp, feedback⟩ :=
    h_two_point_fourier_energy_feedback Cb Ce' hCe' 4 (by norm_num) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Le, he⟩ := entry_margin Cb
  obtain ⟨Ls, hs⟩ := Auxiliary269.exists_entryJ_small hc₀ (inv_pos.mpr (Real.exp_pos 1))
  obtain ⟨c, hc, Lg, growth⟩ := h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀1 hδ
  let Cm := max CI 0
  let B := 1 + C₀ + Cm
  have hB : 1 ≤ B := by
    dsimp [B, Cm]
    linarith only [hC₀, le_max_right CI 0]
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  let Q := C₀ + 1
  let P := Cp * (B + 1)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  let Ctrace := Real.sqrt (Q * P)
  have hCtrace : 0 < Ctrace := Real.sqrt_pos.2 (mul_pos hQ hP)
  let Cforce := 4 * Real.sqrt (Ccap * Ctrace) * c⁻¹
  let C := max Ctrace Cforce
  refine ⟨C, hCtrace.trans_le (le_max_left _ _),
    max 1 (max Le (max Ls (max Lcap (max Lp Lg)))), ?_⟩
  intro L hL T stand β hβ ht hT βe hβe helo hehi mono scales
    R e I b n A hIA hcross
  simp only [max_le_iff] at hL
  obtain ⟨hL1, hLe, hLs, hLcap, hLp, hLg⟩ := hL
  have hstand := stand
  obtain ⟨hist, earlyG, earlyEnergy, weak, _⟩ := stand
  have hcut := cutoff L hLcap T hstand
  obtain ⟨hIint, _, hqbound, _, hcap⟩ := hcut β hβ ht hT
  have hA : 0 ≤ A := by
    rw [← hIA]
    exact integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  let d := flowLambda L β
  let H := Real.log (1 / d)
  obtain ⟨hβhalf, hdup⟩ := Auxiliary269.lambda_le_of_stopped hL1 hist hβ ht hT
  have hβpos : 0 < (β : ℝ) := by linarith only [hβhalf]
  have hβ0 : 0 < β := by exact_mod_cast hβpos
  have hd : 0 < d := flowLambda_pos hL1 hβpos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have hdsmall : d ≤ (Real.exp 1)⁻¹ := hdup.trans (hs L hLs hL1)
  have hd1 : d ≤ 1 := hdsmall.trans (inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one))
  have hH : 1 ≤ H := by
    apply (Real.le_log_iff_exp_le (div_pos one_pos hd)).2
    rw [one_div]
    simpa only [inv_inv] using inv_anti₀ hd hdsmall
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hscale := growth L hLg T hist β hβ ht hT
  let Past := {a : ℝ≥0 // βe ≤ a ∧ a ≤ β}
  have hpast (a : Past) : markedSquareIntegral L a.1 ≤ C₀ + Cm + A := by
    have ha : (a.1 : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.coe_le_coe.mpr a.2.2).trans_lt hβ
    by_cases htime : flowTime L a.1 ≤ entryS0 L
    · have hle := Auxiliary269.time_mono a.2.1 (susceptibility_lt_top ha).ne
      have hbound := (earlyEnergy a.1 ha ((he L hLe).trans (helo.trans hle)) htime).2
      linarith only [hbound, hC₀, hA, le_max_left CI 0]
    · have hle := Auxiliary269.time_mono a.2.2 (susceptibility_lt_top hβ).ne
      have hbound := (hcut a.1 ha (le_of_not_ge htime) (hle.trans hT)).2.2.1
      have hI : I a.1 ≤ A := by
        rcases lt_or_eq_of_le a.2.2 with hlt | heq
        · exact (hcross a.1 a.2.1 hlt).le
        · rw [heq, hIA]
      change markedSquareIntegral L a.1 ≤ C₀ + I a.1 at hbound
      linarith only [hbound, hI, le_max_right CI 0]
  have hJ : 1 + (⨆ a : Past, ENNReal.ofReal (markedSquareIntegral L a.1)) ≤
      ENNReal.ofReal (B + A) := by
    calc
      _ ≤ 1 + ENNReal.ofReal (C₀ + Cm + A) :=
        add_le_add_right (iSup_le fun a => ENNReal.ofReal_le_ofReal (hpast a)) 1
      _ = _ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
        congr 1
        dsimp [B]
        ring
  have weak' : EntryWeakThreeHalves Cb Ce' L := fun β' hβ' h1 h2 =>
    (weak β' hβ' h1 h2).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have scales' : ∀ b : ℝ≥0, βe ≤ b → b ≤ β → flowTime L b ≤ entryS0 L →
      1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ce' / flowLambda L b ∧
      c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L := by
    intro b h1 h2 h3
    obtain ⟨a1, a2, a3, a4, a5⟩ := scales b h1 h2 h3
    have hbc : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr h2).trans_lt hβ
    have hbpos : 0 < flowLambda L b :=
      flowLambda_pos hL1 (by linarith only [a1]) (by simpa only [ENNReal.ofReal_coe_nnreal] using hbc)
    exact ⟨a1, a2, a3.trans (div_le_div_of_nonneg_right (le_max_left _ _) hbpos.le), a4, a5⟩
  obtain ⟨hφ₄, hφbound⟩ :=
    feedback L hLp T hist earlyG weak' β hβ ht hT βe hβe helo hehi mono scales' 
  simp only [Real.rpow_ofNat] at hφ₄ hφbound
  have hφreal : (∫ x, phi L β x ^ 4 ∂nuMeasure L β) ≤ P * H ^ 4 * (1 + A) :=
    feedback_bound hCp.le hB hH hA (integral_nonneg fun _ => by positivity) hJ hφbound
  let q : Freq → ℝ := fun x => (markedKernelHat L β x).re
  have hqm : Continuous q := Auxiliary431.q_cont hβ
  have hqpos : ∀ x, 0 ≤ q x := Auxiliary431.q_nonneg hL1 hβ
  have hqint := (Auxiliary75.marked_fourier hβ (0 : Freq)).2
  have hqreal : (∫ x, q x ^ 2 ∂nuMeasure L β) ≤ Q * (1 + A) := by
    change markedSquareIntegral L β ≤ Q * (1 + A)
    change markedSquareIntegral L β ≤ C₀ + I β at hqbound
    dsimp [Q]
    nlinarith only [hqbound, hIA, mul_nonneg hC₀.le hA]
  have hqφ := trace_cs hqm.aestronglyMeasurable (Auxiliary214.continuous_phi hβ).aestronglyMeasurable
    hqpos hqint hφ₄
  have hqφ' : (∫⁻ x, ENNReal.ofReal (q x * phi L β x ^ 2) ∂nuMeasure L β) ≤
      ENNReal.ofReal (Ctrace * H ^ 2 * (1 + A)) := by
    refine hqφ.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ Real.sqrt (Q * (1 + A)) * Real.sqrt (P * H ^ 4 * (1 + A)) :=
        mul_le_mul (Real.sqrt_le_sqrt hqreal) (Real.sqrt_le_sqrt hφreal)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [Real.sqrt_mul hQ.le, Real.sqrt_mul (by positivity : 0 ≤ P * H ^ 4),
          Real.sqrt_mul hP.le, show H ^ 4 = (H ^ 2) ^ 2 by ring,
          Real.sqrt_sq (sq_nonneg H), show Ctrace = Real.sqrt Q * Real.sqrt P from Real.sqrt_mul hQ.le P]
        calc
          _ = Real.sqrt Q * Real.sqrt P * H ^ 2 * (Real.sqrt (1 + A)) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt (by positivity)]
  obtain ⟨hrow, hrowtrace⟩ := h_marked_row_crude_square_bound L hL1 β hβ0 hβ
  let N := Ctrace * (flowG L β)⁻¹ ^ 2 * H ^ 2 * (1 + A)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hn : (∫⁻ x, n x ∂nuMeasure L β) ≤ ENNReal.ofReal N := by
    refine hrowtrace.trans ?_
    calc
      _ ≤ ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) *
          ENNReal.ofReal (Ctrace * H ^ 2 * (1 + A)) := mul_le_mul_right hqφ' _
      _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; dsimp [N]; ring
  let u : Freq → ℝ := fun x => η (torusFreqNorm x * corrLength L β / R β)
  have hu : Continuous u := hη.continuous.comp ((Auxiliary431.freq_cont.mul_const _).div_const _)
  have hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1 := fun _ => hη01 _
  have hb : Measurable b := by
    apply Complex.continuous_re.measurable.comp
    apply measurable_volumeBiased
    intro F
    exact (measurable_const.mul
      ((Complex.continuous_conj.comp (Auxiliary214.continuous_X F)).measurable)).mul
      (Auxiliary214.continuous_T hL1 hβ F).measurable
  let D := Ccap * d ^ (3 / 5 - ε)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have huD (x : Freq) : u x = 0 ∨ q x ≤ D := by
    by_cases hx : R β ≤ torusFreqNorm x * corrLength L β
    · exact Or.inr (hcap x hx)
    · apply Or.inl
      apply hη₀
      have hR : 0 < R β := Real.rpow_pos_of_pos hd _
      exact (div_le_iff₀ hR).2 (by simpa only [one_mul] using (le_of_not_ge hx))
  have hb2 (x : Freq) : ENNReal.ofReal (b x ^ 2) ≤ ENNReal.ofReal (q x) * n x := by
    refine le_trans ?_ (hrow x).2
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs (b x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  obtain ⟨hint, hforce⟩ := cutoff_cs hu.aestronglyMeasurable hqm.aestronglyMeasurable
    hb.aestronglyMeasurable hu01 huD hD hb2 hn hN hIint
  change |4 * ∫ x, e β x * q x * b x ∂nuMeasure L β| ≤
    4 * Real.sqrt (I β) * Real.sqrt (D * N) at hforce
  rw [hIA] at hforce
  refine ⟨hn.trans (ENNReal.ofReal_le_ofReal ?_), hint, hforce.trans ?_⟩
  · dsimp [N, H, d]
    gcongr
    exact le_max_left _ _
  · refine (forcing_scale hc hCcap.le hCtrace.le hd hH0 hA hscale).trans ?_
    change Cforce * H * d ^ (3 / 10 - (2 / 7 + 8 * δ) - ε / 2) *
      Real.sqrt A * Real.sqrt (1 + A) ≤
        C * H * d ^ (3 / 10 - (2 / 7 + 8 * δ) - ε / 2) * Real.sqrt A * Real.sqrt (1 + A)
    gcongr
    exact le_max_right _ _

end Z6

end
