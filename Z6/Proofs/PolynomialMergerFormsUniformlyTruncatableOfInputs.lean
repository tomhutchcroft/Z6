module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Assembly.MomentGenerator
import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux
import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux3
import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux5
import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux6
import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux8
import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux9
import Z6.Proofs.FourierVarianceThresholds

/-! # Polynomial merger forms are uniformly truncatable (conditional on two inputs) -/

open Classical Filter MeasureTheory UnitAddTorus Set
open ProbabilityTheory Asymptotics
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace BigOperators
open scoped Pointwise ComplexConjugate

public section

namespace Z6

private theorem mom_bound_of_one {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {N : ℕ} {C : ℝ} (hC : 0 < C)
    (h : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ N) ≤
      ENNReal.ofReal C) :
    Auxiliary2671.MomBound L β N (1 + C) := by
  intro n hn
  calc volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n)
      ≤ volumeBiased L β (fun A => 1 + ENNReal.ofReal (normalizedVolume L β A) ^ N) :=
        Auxiliary2671.vb_mono hβ fun A => by
          rcases le_or_gt (ENNReal.ofReal (normalizedVolume L β A)) 1 with h1 | h1
          · exact (pow_le_one' h1 n).trans le_self_add
          · exact (pow_le_pow_right' h1.le hn).trans le_add_self
    _ = 1 + volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ N) := by
        rw [Auxiliary2671.vb_add hβ, Auxiliary265.volumeBiased_one hβ]
    _ ≤ 1 + ENNReal.ofReal C := by gcongr
    _ = ENNReal.ofReal (1 + C) := by
        rw [ENNReal.ofReal_add (by norm_num) hC.le, ENNReal.ofReal_one]

/-- The pair-law estimates use nonnegative expectations, with explicit finiteness. Uniform truncation
means one sufficiently late time threshold for all subsequent large H. The two differences
telescope by cutting the first test and then the second.
Conditional form: `h_occupation_continuation_and_operator_limit` gives `eta1 ≤ 1` late;
`h_eventually_bounded_volume_biased_moments` gives the uniform moment bound. -/
theorem polynomial_merger_forms_uniformly_truncatable_of_inputs_v2
    (h_occupation_continuation_and_operator_limit : ∀
      (δ Bbar : ℝ) (_hδ : 0 < δ) (_hδ₁ : δ ≤ 1e-8) (_hBbar : 1 < Bbar)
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
    (h_eventually_bounded_volume_biased_moments :
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, ∃ (t₀ C : ℝ), 0 < C ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) ≤
            ENNReal.ofReal C) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ m : ℕ, ∃ t₀ : ℝ,
      let Site := Fin 6 → ℤ
      let D (b : ℝ≥0) := finLift (attachRate L b 1)
      let B (b : ℝ≥0) (f : Set Site → ℂ) :=
        volumeBiased L b (fun A => ENNReal.ofReal (D b A) * ‖f A‖ₑ ^ 2)
      let U (b : ℝ≥0) (f : Set Site → ℂ) := volumeBiased L b (fun A => ‖f A‖ₑ ^ 4)
      let envelope (b : ℝ≥0) (f g : Set Site → ℂ) :=
        ∀ A : Finset Site, ‖f A‖ ≤ 1 + normalizedVolume L b A ^ m ∧
          ‖g A‖ ≤ 1 + normalizedVolume L b A ^ m
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
        ∀ θ f g, IsCovariant θ f → IsCovariant θ g → envelope β f g →
          let p := clusterInner L β f (contactOperator L β g)
          eta1 L β < ⊤ ∧ B β f < ⊤ ∧ B β g < ⊤ ∧ U β f < ⊤ ∧ U β g < ⊤ ∧
          ‖p‖ₑ ≤ B β f ^ (1 / 2 : ℝ) * B β g ^ (1 / 2 : ℝ) ∧
          B β f ^ (1 / 2 : ℝ) * B β g ^ (1 / 2 : ℝ) ≤
            (1 + eta1 L β) ^ (1 / 2 : ℝ) * U β f ^ (1 / 4 : ℝ) * U β g ^ (1 / 4 : ℝ)) ∧
      ∀ ε > (0 : ℝ), ∃ H₀ : ℝ, ∀ H ≥ H₀,
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
        ∀ θ f g, IsCovariant θ f → IsCovariant θ g → envelope β f g →
          let cut (a : Set Site → ℂ) (A : Set Site) := if normalizedVolume L β A ≤ H then a A else 0
          let T := contactOperator L β
          let inner := clusterInner L β
          let X := fourierMark θ
          ‖inner f (T g) - inner (cut f) (T g)‖ +
            ‖inner (cut f) (T g) - inner (cut f) (T (cut g))‖ +
            ‖inner f X * inner X g - inner (cut f) X * inner X g‖ +
            ‖inner (cut f) X * inner X g - inner (cut f) X * inner X (cut g)‖ < ε := by
  obtain ⟨L₁, hL₁⟩ := h_eventually_bounded_volume_biased_moments
  obtain ⟨L₂, hL₂1, hL₂⟩ := Auxiliary2671.eta_small h_occupation_continuation_and_operator_limit
  refine ⟨max L₁ L₂, fun L hL m => ?_⟩
  have hLa : L ≥ L₁ := le_trans (le_max_left _ _) hL
  have hLb : L ≥ L₂ := le_trans (le_max_right _ _) hL
  have hL1 : 1 ≤ L := le_trans hL₂1 hLb
  obtain ⟨t₀, C, hCpos, hmom⟩ := hL₁ L hLa (4 * m + 1)
  obtain ⟨t₁, ht₁⟩ := hL₂ L hLb
  refine ⟨max t₀ t₁, ?_⟩
  have hP : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → Auxiliary2671.PairInputs L β := by
    intro β hβ
    obtain ⟨_, hmean, hfirst, hsecond, _, _⟩ := moment_generator hL1 hβ
    exact ⟨hmean, hfirst, hsecond, fun θ f g hf hg hf2 hg2 =>
      contactOperator_self_adjoint hL1 hβ θ f g hf hg hf2 hg2⟩
  have hC : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → max t₀ t₁ ≤ flowTime L β →
      Auxiliary2671.MomBound L β (4 * m + 1) (1 + C) := fun β hβ ht =>
    mom_bound_of_one hβ hCpos (hmom β hβ (le_trans (le_max_left _ _) ht))
  have hC0 : (0 : ℝ) ≤ 1 + C := by linarith
  dsimp only
  constructor
  · intro β hβ ht θ f g hf hg henv
    exact Auxiliary2671.pair_bound' hL1 hβ (hP β hβ) (hC β hβ ht) f g hf hg (fun A => (henv A).1)
      (fun A => (henv A).2)
  · intro ε hε
    set K : ℝ := 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * (32 * (1 + C)) ^ (1 / 4 : ℝ) *
      (16 * (1 + (1 + C))) ^ (1 / 4 : ℝ) + 16 * (1 + C) * (1 + (1 + C)) with hK
    have hK0 : 0 ≤ K := by positivity
    set δ : ℝ := ε / (K + 1) with hδ
    have hδp : 0 < δ := by positivity
    refine ⟨max 1 (1 / δ ^ 4) + 1, fun H hH β hβ ht θ f g hf hg henv => ?_⟩
    have hH1 : 1 ≤ H := by
      have := le_max_left 1 (1 / δ ^ 4)
      linarith
    have hHp : 0 < H := by linarith
    have hHd : 1 / δ ^ 4 < H := by
      have := le_max_right 1 (1 / δ ^ 4)
      linarith
    have hs : (1 / H) ^ (1 / 4 : ℝ) < δ := by
      have h1 : 1 / H < δ ^ 4 := by
        rw [div_lt_iff₀ hHp]
        have h2 : 1 < δ ^ 4 * H :=
          lt_of_eq_of_lt (by field_simp) (mul_lt_mul_of_pos_left hHd (pow_pos hδp 4))
        linarith
      calc (1 / H) ^ (1 / 4 : ℝ) < (δ ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
        _ = δ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδp.le]
          norm_num
    have hsmall : K * (1 / H) ^ (1 / 4 : ℝ) < ε := by
      calc K * (1 / H) ^ (1 / 4 : ℝ) ≤ K * δ := by gcongr
        _ = K * ε / (K + 1) := by rw [hδ]; ring
        _ < ε := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
    have hteta : eta1 L β ≤ 1 := ht₁ β hβ (le_trans (le_max_right _ _) ht)
    have key := Auxiliary2671.tail_estimate hL1 hβ (hP β hβ) (hC β hβ ht) hC0 hH1 hteta f g hf hg
      (fun A => (henv A).1) (fun A => (henv A).2)
    simp only [Auxiliary2671.cutPart_eq] at key
    exact lt_of_le_of_lt (by convert key using 2) hsmall

end Z6

end
