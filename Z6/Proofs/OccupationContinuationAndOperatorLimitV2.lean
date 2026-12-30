module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.Defs.EntryStanding
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.External.Russo
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram

/-! # Global continuation at fixed range and the operator limit -/

public section

open Filter MeasureTheory ProbabilityTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate RealInnerProductSpace

namespace Z6

private theorem v2_entryHistory_mono {L : ℕ} {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {T T' : ℝ}
    (h : T ≤ T') (H : EntryHistory L δ M c₀ K K' T') : EntryHistory L δ M c₀ K K' T :=
  ⟨⟨H.1.1, H.1.2.1, H.1.2.2.1, fun β h0 hβ h1 h2 => H.1.2.2.2 β h0 hβ h1 (h2.trans h)⟩, H.2⟩

/-- The finite demands used in continuation are set before L. The later ISE moment orders and scaled
radii are independent of that range choice. -/
theorem occupation_continuation_and_operator_limit_of_inputs_v2
    (h_augmented_provisional_bounds_at_all_subcritical_times :
      ∀ (δ Bbar : ℝ) (_hδ : 0 < δ) (_hδ₁ : δ ≤ 1e-8) (_hBbar : 1 < Bbar) (δe : ℝ) (_hδe : 0 < δe) (_hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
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
          ∀ T ≥ entryS0 L,
            EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
            rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
            CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
            ClockStoppedBounds L δ M (entryS0 L) T ∧
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              flowTime L β ∈ Set.Icc (entryS0 L) T →
              flowB L β ≤ M / 2 ∧
              ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
                volumeMoment L β k < ⊤ ∧
                (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom)
    (h_stopped_reciprocal_coupling :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ)
    (h_stopped_scalar_ratios :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs))
    (h_fixed_range_operator_profile_limit :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
      ∃ L₀ : ℕ, ∀ L ≥ L₀, (∀ T : ℝ, EntryHistory L δ M c₀ K K' T) →
        EntryOperatorProfiles Cb CopAbs Klook Cop L →
        EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
        open Classical in
        let err := F22.operatorProfileError L
        let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
          twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
        let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
        ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          t₀ ≤ flowTime L β → square β < ⊤ ∧ Integrable (fun k => phi L β k ^ 4) (nuMeasure L β) ∧
          |ratio β - 1| < ε ∧ ∀ k, err β k ≤ ENNReal.ofReal (ε / 2))
    (h_continuation_entry_history_and_strict_start :
      ∀ (δ Bbar : ℝ) (_hδ : 0 < δ) (_hδ₁ : δ ≤ 1e-8) (_hBbar : 1 < Bbar) (δe : ℝ) (_hδe : 0 < δe) (_hmargin : 2 * (δe / 4) < δ / 20),
        let M := 4 * Bbar
        Tendsto (fun L : ℕ => entryS0 L / Real.log (rangeCount L : ℝ)) atTop atTop ∧
        (∀ A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀,
          Real.exp (-(entryS0 L) / 4) ≤ entryJ L ^ A) ∧
        (∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
        ∃ K K' : ℕ → ℝ,
        ∀ (ε ς τ W P wide : ℝ),
          0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
        ∀ rankFloor : ℕ,
        ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
        ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
        ∀ (momentOrder h r N profileOrder : ℕ),
        ∀ Klook : ℝ, 0 ≤ Klook →
        ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
          0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
        ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
          radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
        ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
        ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
        ∃ Cfixed > (0 : ℝ),
        ∃ Ccoarse Cmom : ℝ, 0 < Ccoarse ∧ 0 < Cmom ∧
        ∀ η > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
          EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
            rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
            CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L (entryS0 L) ∧
          ProvisionalBounds L δ M (entryS0 L) (entryS0 L) ∧
          (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            flowTime L β ∈ Set.Icc (flowTime L ((1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal)) (entryS0 L) →
            1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2) ∧
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            flowTime L β ∈ Set.Icc (Cb * entryR L) (entryS0 L) →
            let j := entryJ L
            let J := fun z => ENNReal.ofReal (interaction L z)
            let τ₂ := twoPoint L β ⋆ᵣ₊ twoPoint L β
            let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
            let d := fun θ => 1 - (Jhat θ).re
            0 < entryQJ L ∧
            |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ η ∧
            c₀ * j ≤ flowLambda L β ∧ flowLambda L β ≤ c₀⁻¹ * j ∧
            |gRate L β| + |vRate L β| + |uRate L β| ≤ Ccoarse * j ∧
            eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Ccoarse * j ^ 2) ∧
            eta2 L β ≤ ENNReal.ofReal (Ccoarse * j ^ 2 * entryR L ^ 2) ∧
            (∀ θ, 0 < 1 + chiReal L β * d θ ∧ phi L β θ ≤ Ccoarse / (1 + chiReal L β * d θ)) ∧
            (⨆ z, (J ⋆ᵣ₊ (τ₂ ⋆ᵣ₊ τ₂)) z) ≤ ENNReal.ofReal (Ccoarse * j * chiReal L β) ∧
            (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
              volumeMoment L β k < ⊤ ∧
              (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom ∧
              Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
              twoPointMoment L β (2 * k) ≤ Cmom * corrLength L β ^ (2 * k)) ∧
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            flowTime L β ∈ Set.Icc (entryS0 L / 4) (entryS0 L) →
            let lam := flowLambda L β
            0 < lam ∧
            0 < entryQJ L ∧ |flowB L β - 1| ≤ η ∧
            |lam / (continuumC4 / entryQJ L ^ 3) - 1| ≤ η ∧
            DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
            |gRate L β / lam + 3| + |vRate L β / lam + 6| + |uRate L β / lam + 1 / 2| +
              |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| ≤ δe / 4) ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L →
            let lam := flowLambda L β
            c₀ * entryJ L ≤ lam ∧ lam ≤ c₀⁻¹ * entryJ L ∧ 0 < lam ∧
            |gRate L β / lam + 3| < δ ∧ |vRate L β / lam + 6| < δ ∧
            |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧
            |vRate L β + 6 * lam| + |uRate L β + lam / 2| ≤ (δe / 4) * lam ∧
            eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧
            flowB L β ≤ Bbar))
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ) :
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
            F22.operatorProfileError L β θ < ENNReal.ofReal ε' := by
  -- The all-times hypothesis already supplies the necessary entry data.
  have _ := h_continuation_entry_history_and_strict_start
  intro M
  obtain ⟨c₀, Ce, Cboundary, Cb, CopAbs, hc₀, hc₀1, hCe, hCbd, K, K', H1⟩ :=
    h_augmented_provisional_bounds_at_all_subcritical_times δ Bbar hδ hδ₁ hBbar δe hδe hmargin
      rankFloor
  refine ⟨c₀, Ce, Cboundary, Cb, CopAbs, hc₀, hc₀1, hCe, hCbd, K, K', ?_⟩
  intro ε ς τ W P wide hε hς hτ hW hP hwide
  obtain ⟨rankMax, hr1, hr2, hr3, γ, ce, hγ, hce, H2⟩ := H1 ε ς τ W P wide hε hς hτ hW hP hwide
  refine ⟨rankMax, hr1, hr2, hr3, γ, ce, hγ, hce, ?_⟩
  intro momentOrder h r N profileOrder horder Klook hKlook
  obtain ⟨r1, a1, r2, a2, hr1', ha1', hr2', ha2', H3⟩ :=
    H2 momentOrder h r N profileOrder horder Klook hKlook
  refine ⟨r1, a1, r2, a2, hr1', ha1', hr2', ha2', ?_⟩
  intro radius₁ a₁ radius₂ a₂ i1 i2 i3 i4
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow,
    Csplit, Cenv, Chs, Cfixed, hCfixed, Cmom, hCmom, L₀, hL₀1, Hmain⟩ :=
    H3 radius₁ a₁ radius₂ a₂ i1 i2 i3 i4
  obtain ⟨L1, hL1⟩ := h_stopped_reciprocal_coupling δ M c₀ K K' hc₀ hc₀1
  obtain ⟨L2, hL2⟩ := h_stopped_scalar_ratios δ M c₀ K K' hc₀ hc₀1
  obtain ⟨L3, hL3⟩ := h_fixed_range_operator_profile_limit δ M c₀ K K' hδ₁ hc₀ hc₀1 Cb CopAbs
    Klook Cop Cprofile Cmark Cform
  refine ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow,
    Csplit, Cenv, Chs, Cfixed, hCfixed, Cmom, hCmom, max (max L₀ L1) (max L2 L3), ?_, ?_⟩
  · exact le_trans hL₀1 (le_trans (le_max_left _ _) (le_max_left _ _))
  intro L hL
  have hLa : L₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLb : L1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLc : L2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLd : L3 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL1' : 1 ≤ L := le_trans hL₀1 hLa
  obtain ⟨hβ0, hT⟩ := Hmain L hLa
  have hEH : ∀ T, EntryHistory L δ M c₀ K K' T := by
    intro T
    rcases le_total (entryS0 L) T with hs | hs
    · exact (hT T hs).1.1
    · exact v2_entryHistory_mono hs (hT _ le_rfl).1.1
  obtain ⟨_, _, _, _, _, hop, _, _, _, _, _, hcp, _⟩ := (hT (entryS0 L) le_rfl).1
  have hcp0 : EntryCycleProfiles Klook 0 Cprofile Cmark Cform L := by
    intro β hβ h1 h2
    have H := hcp β hβ h1 h2
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := H
    exact ⟨a1, a2, a3, a4, a5, a6, a7, fun m hm => a8 m (le_trans hm (Nat.zero_le _))⟩
  have hfix := hL3 L hLd hEH hop hcp0
  obtain ⟨β₀, hβ₀c, hβ₀t⟩ := hβ0
  have hlam0 : 0 < flowLambda L β₀ := by
    have hs0 : 0 ≤ entryS0 L := by unfold entryS0; positivity
    have hh : entryS0 L / 2 ≤ flowTime L β₀ := by rw [hβ₀t]; linarith
    have h0 := ((hEH (entryS0 L)).2 β₀ hβ₀c hh (le_of_eq hβ₀t)).2.1
    exact lt_of_lt_of_le (mul_pos hc₀ (entryJ_pos hL1')) h0
  refine ⟨⟨β₀, hβ₀c, hβ₀t⟩, hT, ?_, ?_⟩
  · intro β hβ hs
    have hP := ((hT (flowTime L β) hs).2.1).1.2.2.2 (β : ℝ) (NNReal.coe_nonneg β)
      (by rw [ENNReal.ofReal_coe_nnreal]; exact hβ) hs le_rfl
    have := hP.2.2.2.1
    rw [Real.toNNReal_coe] at this
    exact this
  · intro R hR ε' hε'
    obtain ⟨t₁, ht₁⟩ := hfix ε' hε'
    refine ⟨max (max (entryS0 L) t₁) (entryS0 L + 2 / ε'), le_trans (le_max_left _ _)
      (le_max_left _ _), ?_⟩
    intro β hβ ht
    have hs : entryS0 L ≤ flowTime L β :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have ht1 : t₁ ≤ flowTime L β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
    have ht2 : entryS0 L + 2 / ε' ≤ flowTime L β := le_trans (le_max_right _ _) ht
    obtain ⟨hrec, -⟩ := hL1 L hLb (flowTime L β) (hEH _) β₀ hβ₀c hβ₀t β hβ hs le_rfl
    obtain ⟨hr1, hr2, -⟩ := hL2 L hLc (flowTime L β) (hEH _) β hβ hs le_rfl
    have hΔ : 2 / ε' ≤ flowTime L β - entryS0 L := by linarith
    have hΔ0 : 0 ≤ flowTime L β - entryS0 L := le_trans (by positivity) hΔ
    have hi0 : 0 < (flowLambda L β₀)⁻¹ := inv_pos.mpr hlam0
    have h10 : (10 : ℝ) * (flowTime L β - entryS0 L) ≤
        (21 / 2 - δ) * (flowTime L β - entryS0 L) :=
      mul_le_mul_of_nonneg_right (by linarith) hΔ0
    have hlinv : 20 / ε' ≤ (flowLambda L β)⁻¹ := by
      have : 20 / ε' = 10 * (2 / ε') := by ring
      rw [this]
      nlinarith
    have hlam : 0 < flowLambda L β := inv_pos.mp (lt_of_lt_of_le (by positivity) hlinv)
    have hlle : flowLambda L β ≤ ε' / 20 := by
      have := inv_anti₀ (by positivity) hlinv
      rwa [inv_inv, inv_div] at this
    refine ⟨?_, ?_⟩
    · have h1 := hr2
      have h2 := abs_nonneg (gRate L β)
      rw [abs_of_pos hlam]
      linarith [abs_nonneg (uRate L β), abs_nonneg (vRate L β)]
    · intro θ _
      have := (ht₁ β hβ ht1).2.2.2 θ
      exact lt_of_le_of_lt this ((ENNReal.ofReal_lt_ofReal_iff hε').mpr (by linarith))

end Z6
