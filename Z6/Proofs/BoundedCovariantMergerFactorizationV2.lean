module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec5
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.BoundedCovariantMergerFactorizationAux
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux

/-!
# Bounded covariant merger factorization

Decompose the second test along the Fourier mark and apply the boundary pairing and the operator
profile; the helpers are in the Aux file.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary812 in
theorem bounded_covariant_merger_factorization_of_inputs_v2
    (h_occupation_continuation_and_operator_limit :
      ∀ (δ Bbar : ℝ) (_hδ : 0 < δ) (_hδ₁ : δ ≤ 1e-8) (_hBbar : 1 < Bbar)
        (δe : ℝ) (_hδe : 0 < δe) (_hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
      let M := 4 * Bbar
      ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
      ∃ K K' : ℕ → ℝ,
      ∀ (ε ς τ W P wide : ℝ),
        0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
      ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
      ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
      ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
      ∀ Klook : ℝ, 0 ≤ Klook →
      ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
        0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
      ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
        radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
      ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
      ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
      ∃ Cfixed > (0 : ℝ),
      ∃ Cmom > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
        (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
        (∀ T ≥ entryS0 L,
          EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
            rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
            CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
          ClockStoppedBounds L δ M (entryS0 L) T ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            flowTime L β ∈ Set.Icc (entryS0 L) T →
            flowB L β ≤ M / 2 ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
              volumeMoment L β k < ⊤ ∧
              (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom) ∧
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (flowLambda L β)) ∧
        ∀ R ≥ (0 : ℝ), ∀ ε' > (0 : ℝ), ∃ t₀ : ℝ, entryS0 L ≤ t₀ ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
            |flowLambda L β| + |uRate L β| + |vRate L β| < ε' ∧
            ∀ θ, torusFreqNorm θ * corrLength L β ≤ R →
              F22.operatorProfileError L β θ < ENNReal.ofReal ε')
    (h_bounded_marks_boundary_pairing :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (θ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ) (F G : ℝ≥0)
        (_hfCov : IsCovariant θ f) (_hgCov : IsCovariant θ g)
        (_hf : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ F)
        (_hg : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖g A‖ ≤ G),
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let delta := contactOperator L β (contactOperator L β g) - B g
      (∀ A C : Finset (Fin 6 → ℤ), Summable (fun z : Fin 6 → ℤ =>
        markedContactKernel L β (fun _ _ _ _ => 1) A (C.image (· + z)) *
          g ((· + z) '' (C : Set (Fin 6 → ℤ))))) ∧
      Integrable (fun q => conj (f q.1) * delta q.1) (rootedLaw L β) ∧ boundaryMass L β < ⊤ ∧
      ‖clusterInner L β f delta‖ ≤ (boundaryMass L β).toReal * F * G)
    (h_primitive_boundary_mass_estimates :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (Cb CopAbs Klook Cop : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntryOperatorProfiles Cb CopAbs Klook Cop L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
        let d := flowLambda L β
        boundaryMass L β ≤ ENNReal.ofReal (C * d ^ (3 / 5 : ℝ)) ∧
        boundaryMass L β ≤ ENNReal.ofReal (C * flowG L β * d ^ (1 / 8 : ℝ)))
    (h_scalar_fourier_profile_comparison :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
        (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (Cσ : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        EntrySigmaFourthMoment Cσ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ θ : UnitAddTorus (Fin 6),
        let d := flowLambda L β
        let R := max 1 (torusFreqNorm θ * corrLength L β)
        R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
        let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
        let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
        let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
        let ψ (θ : UnitAddTorus (Fin 6)) := profilePsi
          (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d ∧
        |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d) ∧
        ψ θ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ θ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ θ)
    (h_sigma_transform_eq_rayleigh :
      ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      Summable (fun z => sigmaLaw L β z) ∧
      (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
        volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
      volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
        markRayleigh L β θ * (phi L β θ : ℂ))
    (_h_contactOperator_self_adjoint :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (θ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ)
        (_hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + x) '' A) = mFourier x θ * f A)
        (_hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), g ((· + x) '' A) = mFourier x θ * g A)
        (_hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
        (_hg2 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤),
      volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
          volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) * g K) ∧
      volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
        ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
          rootBracketComplex L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (((A.encard : ℝ≥0∞).toReal : ℂ) *
                  ((((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ)) *
                  ((mergeRate L A B).toReal : ℂ)) *
                (conj (f A) * g B))) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (R Bf Bg : ℝ), 0 ≤ R → 0 ≤ Bf → 0 ≤ Bg →
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        t₀ ≤ flowTime L β → ∀ θ, torusFreqNorm θ * corrLength L β ≤ R →
        ∀ f g : Set (Fin 6 → ℤ) → ℂ, IsCovariant θ f → IsCovariant θ g →
          (∀ A : Finset (Fin 6 → ℤ), ‖f A‖ ≤ Bf ∧ ‖g A‖ ≤ Bg) →
          let X := fourierMark θ
          let inner := clusterInner L β
          ‖inner f (contactOperator L β g) - inner f X * inner X g‖ < ε := by
  have H0 := h_occupation_continuation_and_operator_limit 1e-8 2 (by norm_num) le_rfl
    (by norm_num) 1e-10 (by norm_num) (by norm_num) 0
  dsimp only at H0
  obtain ⟨c₀, Ce, Cboundary, Cb, CopAbs, hc₀, hc₀₁, hCe, hCbd, K, K', H1⟩ := H0
  obtain ⟨rankMax, _, _, _, γ, ce, hγ, hce, H2⟩ :=
    H1 1 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos one_pos
  obtain ⟨r1m, a1m, r2m, a2m, hr1, ha1, hr2, ha2, H3⟩ := H2 0 0 0 0 1 le_rfl (0 : ℝ) le_rfl
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow,
    Csplit, Cenv, Chs, Cfixed, hCfixed, Cmom, hCmom, L₀, hL₀1, HL⟩ :=
    H3 r1m a1m r2m a2m le_rfl le_rfl le_rfl le_rfl
  obtain ⟨C₁, hC₁, L₁, HB⟩ := h_primitive_boundary_mass_estimates 1e-8 (4 * 2) c₀ K K' le_rfl hc₀
    hc₀₁ Cb CopAbs 0 Cop
  obtain ⟨C₂, hC₂, L₂, HS⟩ := h_scalar_fourier_profile_comparison 1e-8 (4 * 2) c₀ K K' le_rfl
    hc₀ hc₀₁ Cσ
  refine ⟨max (max L₀ L₁) L₂, fun L hL R Bf Bg hR hBf hBg ε hε => ?_⟩
  have hLL₀ : L₀ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLL₁ : L₁ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLL₂ : L₂ ≤ L := (le_max_right _ _).trans hL
  have hL1 : 1 ≤ L := hL₀1.trans hLL₀
  obtain ⟨_, Hhist, Hlam, Hop⟩ := HL L hLL₀
  set Rm : ℝ := max 1 R with hRm
  have hRm1 : 1 ≤ Rm := le_max_left _ _
  have hRm0 : 0 < Rm := zero_lt_one.trans_le hRm1
  set φ0 : ℝ := (C₂ * (1 + R ^ 2 / 12))⁻¹ with hφ0def
  have hφ0 : 0 < φ0 := by positivity
  obtain ⟨x, hx, hxs⟩ := exists_small C₁ (C₂ ^ 2 * Rm ^ 3) Rm Bf Bg φ0 ε hε
  set ε' : ℝ := (min x (min ((4 / Rm) ^ 128) 1)) / 2 with hε'
  have hε'pos : 0 < ε' := by
    have : 0 < min x (min ((4 / Rm) ^ 128) 1) := lt_min hx (lt_min (by positivity) one_pos)
    positivity
  have hε'x : ε' < x := by
    have := min_le_left x (min ((4 / Rm) ^ 128) 1)
    have hp : 0 < min x (min ((4 / Rm) ^ 128) 1) := lt_min hx (lt_min (by positivity) one_pos)
    linarith
  have hε'R : ε' ≤ (4 / Rm) ^ 128 := by
    have := (min_le_right x (min ((4 / Rm) ^ 128) 1)).trans (min_le_left _ _)
    have hp : 0 < min x (min ((4 / Rm) ^ 128) 1) := lt_min hx (lt_min (by positivity) one_pos)
    linarith
  obtain ⟨t₀, ht₀s, Ht⟩ := Hop R hR ε' hε'pos
  refine ⟨t₀, fun β hβ ht θ hθ f g hfc hgc hbd => ?_⟩
  dsimp only
  have hS0 : 1 ≤ entryS0 L := by
    rw [entryS0]
    nlinarith [one_le_entryR hL1]
  have hT : entryS0 L ≤ flowTime L β := ht₀s.trans ht
  have hβpos : (0 : ℝ) < β := pos_of_flowTime_pos' β.coe_nonneg (by linarith)
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hd0 : 0 < flowLambda L β := flowLambda_pos hL1 hβpos hβr
  obtain ⟨hlam, hopθ⟩ := Ht β hβ ht
  have hdε : flowLambda L β < ε' := by
    have := le_abs_self (flowLambda L β)
    linarith [abs_nonneg (uRate L β), abs_nonneg (vRate L β)]
  obtain ⟨hHist, -, -, -, hSig, hOpP, -⟩ := (Hhist (flowTime L β) hT).1
  -- variance
  have hvar := Hlam β hβ hT
  have hAle : markVariance L β θ ≤ ENNReal.ofReal (flowLambda L β) :=
    (le_iSup (fun θ => markVariance L β θ) θ).trans (le_add_self.trans hvar)
  have hAfin : markVariance L β θ < ⊤ := hAle.trans_lt ENNReal.ofReal_lt_top
  have hA : (markVariance L β θ).toReal ≤ ε' := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAle
    rw [ENNReal.toReal_ofReal hd0.le] at this
    linarith
  -- boundary mass
  have hB1 := (HB L hLL₁ (flowTime L β) hHist hOpP β hβ (by linarith) le_rfl)
  dsimp only at hB1
  have hm : (boundaryMass L β).toReal ≤ C₁ * ε' ^ (3 / 5 : ℝ) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB1.1
    have h2 : C₁ * flowLambda L β ^ (3 / 5 : ℝ) ≤ C₁ * ε' ^ (3 / 5 : ℝ) := by
      gcongr
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    linarith
  -- scalar profile
  have hs0 : 0 ≤ torusFreqNorm θ * corrLength L β := by
    unfold torusFreqNorm corrLength
    positivity
  have hRθ : max 1 (torusFreqNorm θ * corrLength L β) ≤ Rm := max_le_max le_rfl hθ
  have hdR : flowLambda L β ≤ (4 / Rm) ^ 128 := (hdε.le).trans hε'R
  have hRle : max 1 (torusFreqNorm θ * corrLength L β) ≤ 4 * flowLambda L β ^ (-(1 / 128 : ℝ)) :=
    hRθ.trans (rpow_cond Rm _ hRm0 hd0 hdR)
  have hSc := HS L hLL₂ (flowTime L β) hHist hSig β hβ hT le_rfl θ
  dsimp only at hSc
  obtain ⟨_, _, hscal, hψ1, hψ2, -⟩ := hSc hRle
  have hψeq := psi_single _ hs0
  have hψle : profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6)
      (torusFreqNorm θ * corrLength L β))) ≤ 1 := by
    rw [hψeq, div_le_one (by positivity)]
    have : 0 ≤ (torusFreqNorm θ * corrLength L β) ^ 2 / 12 := by positivity
    linarith only [this]
  have hφ_up : phi L β θ ≤ C₂ := by
    refine hψ2.trans ?_
    exact mul_le_of_le_one_right hC₂.le hψle
  have hφ_low : φ0 ≤ phi L β θ := by
    refine le_trans ?_ hψ1
    rw [hψeq, hφ0def]
    have hsR : (torusFreqNorm θ * corrLength L β) ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ hs0 hθ 2
    have h12 : 1 / (1 + R ^ 2 / 12) ≤ 1 / (1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith only [hsR]
    rw [mul_inv, div_eq_mul_inv _ C₂, mul_comm]
    have := mul_le_mul_of_nonneg_left (show (1 + R ^ 2 / 12)⁻¹ ≤
      (1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12)⁻¹ by simpa using h12) (inv_nonneg.2 hC₂.le)
    simpa [mul_comm] using this
  have hφpos : 0 < phi L β θ := hφ0.trans_le hφ_low
  -- Rayleigh quotient
  have hSig' := h_sigma_transform_eq_rayleigh L β hβ θ
  have hSre := rayleigh_eq hL1 hβ θ
  set w := (volumeBiasedComplex L β (fun _ K => conj (fourierMark θ K) *
      contactOperator L β (fourierMark θ) K)).re with hw
  have hscal' : |w / phi L β θ ^ 2 - 1| ≤ C₂ * max 1 (torusFreqNorm θ * corrLength L β) ^ 4 *
      flowLambda L β * Real.log (1 / flowLambda L β) := by
    simp only [Real.toNNReal_coe, hSig'.2.1, hSre, Complex.ofReal_re] at hscal
    exact hscal
  have hrb : ‖markRayleigh L β θ - (phi L β θ : ℂ)‖ ≤ 2 * (C₂ ^ 2 * Rm ^ 3) * Rm * Real.sqrt ε' := by
    have e : markRayleigh L β θ - (phi L β θ : ℂ) =
        ((phi L β θ * (w / phi L β θ ^ 2 - 1) : ℝ) : ℂ) := by
      have hpc : (phi L β θ : ℂ) ≠ 0 := by exact_mod_cast hφpos.ne'
      rw [markRayleigh, hSre]
      push_cast
      field_simp
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hφpos]
    exact rayleigh_real_bound _ _ _ C₂ _ Rm ε' hφpos hφ_up hC₂ (le_max_left _ _) hRθ hd0 hdε hscal'
  -- boundary pairing instance
  have hbp : BoundaryPairing L β θ := boundaryPairing_intro fun u hu F hF => by
    have := h_bounded_marks_boundary_pairing L hL1 β hβ θ u u F F hu hu hF hF
    exact ⟨this.2.2.1, this.2.2.2⟩
  have hopε : F22.operatorProfileError L β θ ≤ ENNReal.ofReal ε' := (hopθ θ hθ).le
  have hbdf : ∀ A : Finset (Fin 6 → ℤ), ‖f A‖ ≤ ((Bf.toNNReal : ℝ≥0) : ℝ) := fun A => by
    rw [Real.coe_toNNReal _ hBf]; exact (hbd A).1
  have hbdg : ∀ A : Finset (Fin 6 → ℤ), ‖g A‖ ≤ ((Bg.toNNReal : ℝ≥0) : ℝ) := fun A => by
    rw [Real.coe_toNNReal _ hBg]; exact (hbd A).2
  have hcore := core (f := f) hL1 hβ hε'pos.le hopε hbp hm hφ0 hφ_low hrb hAfin hA hgc hbdf hbdg
  rw [Real.coe_toNNReal _ hBf, Real.coe_toNNReal _ hBg] at hcore
  exact hcore.trans_lt (hxs ε' hε'pos.le hε'x)

end Z6
