module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.AugmentedProvisionalBoundsAtAllSubcriticalTimesAux

/-! # Augmented continuation on all finite subcritical windows -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace AugmentedProvisionalBoundsAtAllSubcriticalTimesV2

/-- The entry history is monotone in the tolerance tau: it occurs only as an upper bound. -/
theorem aux12_history_mono {δ M c₀ Ce Cboundary Cb CopAbs ν ε ς τ τ' W P wide : ℝ}
    {rankMax h : ℕ} {γ c : ℝ} {r N order : ℕ} {K K' : ℕ → ℝ}
    {Klook : ℝ} {profileOrder : ℕ} {Cσ Cop Cprofile Cmark : ℝ} {Cform : ℕ → ℝ}
    {CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed : ℝ}
    {L : ℕ} {T : ℝ} (hle : τ' ≤ τ)
    (hH : EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs ν ε ς τ' W P wide
      rankMax h γ c r N order K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
      CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T) :
    EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs ν ε ς τ W P wide
      rankMax h γ c r N order K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
      CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, rest⟩ := hH
  refine ⟨a1, a2, a3, a4, a5, a6, ?_, ?_, rest⟩
  · obtain ⟨hτ, hr, ha, hmain⟩ := a7
    refine ⟨hτ.trans_le hle, hr, ha, ?_⟩
    intro β hβ h1 h2 θ h3 h4
    exact (hmain β hβ h1 h2 θ h3 h4).trans hle
  · intro β hβ h1 h2
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, rrest⟩ := a8 β hβ h1 h2
    refine ⟨r1, r2, r3, r4, r5, r6, fun θ => ⟨fun hw hp => ((r7 θ).1 hw hp).trans hle, (r7 θ).2⟩,
      rrest⟩

end AugmentedProvisionalBoundsAtAllSubcriticalTimesV2

set_option linter.unusedVariables false in
/-- The global history uses continuation_finite_catalogue_choice_order and
continuation_no_subcritical_boundary_attainment at the requested order. -/
theorem augmented_provisional_bounds_at_all_subcritical_times_of_inputs_v2
    (h_continuation_no_subcritical_boundary_attainment :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
        (rankFloor momentOrder : ℕ)
        (h r N order profileOrder : ℕ) (horder : 1 ≤ order) (Klook : ℝ) (hKlook : 0 ≤ Klook),
      1 ≤ profileOrder →
      let M := 4 * Bbar
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ βT : ℝ≥0,
        (βT : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βT →
          let strict (β : ℝ≥0) : Prop :=
            let lam := flowLambda L β
            |gRate L β / lam + 3| < δ ∧ |vRate L β / lam + 6| < δ ∧
            |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧
            eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧
            flowB L β < M
          (∀ β : ℝ≥0, β ≤ βT → entryS0 L ≤ flowTime L β → strict β) ∧
          ClockStoppedBounds L δ M (entryS0 L) (flowTime L βT))
    (h_subcritical_susceptibility_time_bijection_after_entry :
      ∀ (L : ℕ) (hL : 1 ≤ L),
      ∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L ∧
        let I : Set ℝ≥0 := {β | β₀ ≤ β ∧ (β : ℝ≥0∞) < criticalIntensity L}
        let t : ℝ≥0 → ℝ := fun β => flowTime L β
        StrictMonoOn t I ∧ Set.BijOn t I (Set.Ici (entryS0 L)) ∧
        Tendsto (fun β : ℝ≥0 => (β : ℝ≥0∞)) (comap t atTop ⊓ 𝓟 I)
          (𝓝[<] (criticalIntensity L)))
    (h_continuation_stopped_B_bound_improves :
      ∀ (δ c₀ Ce Cboundary Cb CopAbs ε ς W P wide : ℝ)
        (rankMax : ℕ) (K K' : ℕ → ℝ)
        (q : ℕ) (hq : IsClockCutOrder q) (hrank : clockMaxRank q ≤ rankMax)
        (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
        (Bbar : ℝ) (hBbar : 1 < Bbar),
      ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
      ∀ (γ ce Cfixed : ℝ), 0 < γ → 0 < ce → 0 < Cfixed →
      ∀ (h r N : ℕ)
        (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
      1 ≤ profileOrder →
      let M := 4 * Bbar
      ∀ a : ℝ, 2 / 3 < a → a < 1 → ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∀ mBase ≥ m₀, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
        ClockStoppedBounds L δ M (entryS0 L) T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
          flowB L β₀ ≤ Bbar) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          flowTime L β ∈ Set.Icc (entryS0 L) T → flowB L β ≤ M / 2)
    (h_continuation_finite_catalogue_choice_order :
      ∀ (a : ℝ) (ha : 2 / 3 < a) (ha₁ : a < 1)
        (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
        (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20),
      let M := 4 * Bbar
      let ell₀ := Real.log 2 / 10
      let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
      let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
      ∃ c₀ Ce Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧
      ∃ K K' : ℕ → ℝ,
      ∃ C_M > (0 : ℝ), ∃ Cboundary > (0 : ℝ),
      ∀ εloss ∈ Set.Ioo (0 : ℝ) (δ / 20), ∀ n₀ : ℕ, 1 ≤ n₀ →
      ∃ Nloss : ℕ, max 2701 (n₀ + 1) ≤ Nloss ∧ Odd Nloss ∧ C_M / εloss ≤ (Nloss : ℝ) ∧
      ∀ q : ℕ, IsClockCutOrder q →
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∀ spatialRanks decoratedHalfRanks : Finset ℕ,
        (∀ k ∈ decoratedHalfRanks, 2700 ≤ 2 * k) →
      let rankFloor := max (max (Nloss + 3) (clockMaxRank q))
        (max (spatialRanks.sup id) (decoratedHalfRanks.sup fun k => 2 * k))
      ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
      ∃ γ₀ ∈ Set.Ioc (0 : ℝ) γstar, ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀,
      ∀ (ε ς τ W P wide : ℝ),
        0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
      ∃ ce > (0 : ℝ), ∃ Cfixed > (0 : ℝ),
      ∃ c > (0 : ℝ), ∃ c_e > (0 : ℝ), ∃ κ > (0 : ℝ),
      ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
      let aCap := c_e / 4
      ∀ (J momentOrder pivotalOrder : ℕ), 3 / aCap < (J : ℝ) →
      ∀ (h r N profileOrder : ℕ), 1 ≤ profileOrder →
      ∀ Klook : ℝ, 0 ≤ Klook →
      ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
        0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
      ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
        radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
      ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
      ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
      ∃ Cvol Csp CpivMoment : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < CpivMoment ∧
      ∃ terms : List ClockErrorTerm,
        terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
        (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
      ∃ Cclock > (0 : ℝ), ∃ C_a > (0 : ℝ), ∃ Ccyc > (0 : ℝ), ∃ Ccap > (0 : ℝ),
      ∃ mBase : ℕ, m₀ ≤ mBase ∧
      let m (j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
      (⨆ j, Cclock / (m j : ℝ)) ≤ 1 / 6 ∧
      Summable (fun j => (m j : ℝ) ^ (-3 / 2 : ℝ)) ∧
      Cclock * (∑' j, (m j : ℝ) ^ (-3 / 2 : ℝ)) ≤ C_a * (mBase : ℝ) ^ (-3 / 2 : ℝ) ∧
      6 * C_a * ell₀ * (mBase : ℝ) ^ (-3 / 2 : ℝ) ≤ Real.log (3 / 2) / 2 ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
        1 + entryS0 L ≤ (entryJ L)⁻¹ ∧
        EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed
          L (entryS0 L) ∧
        ∀ T ≥ entryS0 L, ClockStoppedBounds L δ M (entryS0 L) T →
          EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
          rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
          CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            flowTime L β ∈ Set.Icc (entryS0 L / 2) T →
            let ξ := corrLength L β
            0 < flowLambda L β ∧ 0 < ξ ∧
            (∀ k : ℕ, k ≤ 5 → volumeBiased L β (fun A =>
              ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤ ENNReal.ofReal C_M) ∧
            volumeBiased L β (finLift fun A => ENNReal.ofReal ((shapeSpread L β A) ^ 2)) ≤
              ENNReal.ofReal C_M ∧
            volumeBiased L β (finLift fun A => ENNReal.ofReal
              ((normalizedVolume L β A : ℝ) ^ 2 * shapeSpread L β A)) ≤ ENNReal.ofReal C_M ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ max momentOrder (J + 2) →
              volumeMoment L β k < ⊤ ∧
              (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
            (∀ k : ℕ, 1 ≤ k → k ≤ max momentOrder (J + 1) →
              Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
              Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
              twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Csp * corrLength L β ^ (2 * k)) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ pivotalOrder → ∀ U : Finset (Fin 6 → ℤ), ∀ u : Fin 6 → ℤ,
              let A := (β : ℝ) * switchingFactor L β
              let z := volumeBiased L β (fun D =>
                ((D.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
              (∫⁻ ω, ∑' v : clusterOff U ω u,
                  ENNReal.ofReal ((A * pivotalDist (closeAt U ω) u v) ^ j)
                  ∂percolationMeasure L β) ≤
                ENNReal.ofReal (CpivMoment * zetaReal L β ^ ((j : ℝ) / 2)) *
                  susceptibility L β * (1 + z) ^ (1 / 2 : ℝ)) ∧
            (entryS0 L ≤ flowTime L β →
              -Cclock * flowLambda L β ^ κ ≤ clockDiscrepancyH L β ∧
              (∀ (k : ℕ) [NeZero k], 2 ≤ k → k ∈ spatialRanks → ∀ i : Fin k, i ≠ 0 →
                |spatialCycleCoeff L β k i - spatialCycleConst k i.val| ≤ Ccyc * flowLambda L β ^ c) ∧
              0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧ 1 ≤ clockScale L β ∧
              ∀ mFilter ≥ m₀,
                let Wm (N : ℕ) := clockFilter mFilter (fun z : ℝ => clockTest (clockScale L β) z N)
                let displacement (z : Fin 6 → ℤ) := ‖latticeEuclid z‖ ^ 2 / xiSqReal L β
                Integrable Wm (clockK L β) ∧
                Integrable (fun p : (Finset (Fin 6 → ℤ) × Finset Bond) × ℕ ×
                    (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
                  displacement (p.2.2.2 - p.2.2.1) * Wm p.2.1) (clockLabelledMeasure L β) ∧
                (∫ N, Wm N ∂clockK L β) +
                    clockLabelledH L β displacement Wm / cycleUnitU L β 2 ≤
                  Ccap * clockFilterKernel mFilter 1 * (mFilter : ℝ) ^ (-3 : ℝ) +
                  Ccap * (8 : ℝ) ^ mFilter * flowLambda L β ^ aCap + Ccap * flowLambda L β)) ∧
          ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
            let s := flowTime L βs
            let t := flowTime L βt
            let ell := F18.weightedTimeIntegral L s t (fun _ => 1)
            IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
              volume (βs : ℝ) (βt : ℝ) ∧
            IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyH L b.toNNReal *
              (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
            IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyD L b.toNNReal *
              (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
            (ell ≤ ell₀ → ∀ mFilter ≥ m₀,
              |clockIntegralD L s t| ≤ Cclock / (mFilter : ℝ) * |clockIntegralH L s t| +
                Cclock * ell * (mFilter : ℝ) ^ (-3 / 2 : ℝ) +
                clockAdmissibleError terms mFilter (flowLambda L βs)))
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
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom := by
  intro M
  -- Fix the finite catalogue. Its loss rank also covers the requested rank floor.
  have ha : (2 / 3 : ℝ) < 3 / 4 := by norm_num
  have ha₁ : (3 / 4 : ℝ) < 1 := by norm_num
  obtain ⟨c₀, Ce, Cb, CopAbs, hc₀, hc₀₁, hCe, K, K', C_M, _, Cboundary, hCbdy, hchoice⟩ :=
    h_continuation_finite_catalogue_choice_order (3 / 4) ha ha₁ δ Bbar hδ hδ₁ hBbar δe hδe hmargin
  refine ⟨c₀, Ce, Cboundary, Cb, CopAbs, hc₀, hc₀₁, hCe, hCbdy, K, K', ?_⟩
  obtain ⟨Nloss, hNloss, _, _, hcut⟩ :=
    hchoice (δ / 40) ⟨by positivity, by linarith only [hδ]⟩ (rankFloor + 1) (Nat.succ_pos _)
  have hq : IsClockCutOrder 2702 := ⟨⟨1351, rfl⟩, by decide, by decide⟩
  obtain ⟨m₀, _, hranks⟩ := hcut 2702 hq
  obtain ⟨rankMax, hrank, hmin, heven, γ, hγ, hdemands⟩ := hranks ∅ ∅ (by simp)
  have hfloor : max (Nloss + 3) (clockMaxRank 2702) ≤ rankMax :=
    (le_max_left _ _).trans hrank
  have hrequested : rankFloor ≤ rankMax := by
    have := (le_max_left _ _).trans hfloor
    omega
  have hclock : clockMaxRank 2702 ≤ rankMax := (le_max_right _ _).trans hfloor
  intro ε ς τ W P wide hε hς hτ hW hP hwide
  -- The tolerance threshold depends on the rows and the rank, which are already fixed.
  obtain ⟨τe₀, hτe₀, himprove0⟩ := h_continuation_stopped_B_bound_improves
    δ c₀ Ce Cboundary Cb CopAbs ε ς W P wide rankMax K K' 2702 hq hclock hδ₁ hc₀ hc₀₁ Bbar hBbar
  have hτ' : 0 < min τ τe₀ := lt_min hτ hτe₀
  obtain ⟨ce, hce, Cfixed, hfixed, c, _, c_e, _, κ, _, powers, horders⟩ :=
    hdemands γ ⟨hγ.1, le_rfl⟩ ε ς (min τ τe₀) W P wide hε hς hτ' hW hP hwide
  refine ⟨rankMax, hrequested, hmin, heven, γ, ce, hγ.1, hce, ?_⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt (3 / (c_e / 4))
  intro momentOrder h r N profileOrder hprofileOrder Klook hKlook
  obtain ⟨R₁, A₁, R₂, A₂, hR₁, hA₁, hR₂, hA₂, hradii⟩ :=
    horders J momentOrder 1 hJ h r N profileOrder hprofileOrder Klook hKlook
  refine ⟨R₁, A₁, R₂, A₂, hR₁, hA₁, hR₂, hA₂, ?_⟩
  intro radius₁ a₁ radius₂ a₂ hr₁ ha₁' hr₂ ha₂
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc,
    Crow, Csplit, Cenv, Chs, Cvol, Csp, CpivMoment, hvol, _, _, hterms⟩ :=
    hradii radius₁ a₁ radius₂ a₂ hr₁ ha₁' hr₂ ha₂
  obtain ⟨terms, _, _, Cclock, _, C_a, _, Ccyc, _, Ccap, _, mBase, _, hbase⟩ := hterms
  obtain ⟨_, _, _, _, L₁, hL₁, hcat⟩ := hbase
  -- All four range thresholds are independent of the window endpoint.
  obtain ⟨L₂, _, hstop⟩ := h_continuation_no_subcritical_boundary_attainment
    δ Bbar hδ hδ₁ hBbar rankFloor momentOrder h r N 1 profileOrder le_rfl Klook hKlook hprofileOrder
  obtain ⟨L₃, hentry⟩ := AugmentedProvisionalBoundsAtAllSubcriticalTimesAlt.aux12_entry_B
    hBbar hc₀ hc₀₁ Cb Cweak
  obtain ⟨m, _, himprove⟩ := himprove0 (min τ τe₀) hτ' (min_le_right _ _) γ ce Cfixed hγ.1 hce hfixed
    h r N Klook profileOrder Cσ Cop Cprofile Cmark Cform CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut
    Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs hprofileOrder (3 / 4) ha ha₁
  obtain ⟨L₄, _, hB⟩ := himprove m le_rfl
  refine ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc,
    Crow, Csplit, Cenv, Chs, Cfixed, hfixed, Cvol, hvol, max (max L₁ L₂) (max L₃ L₄),
    le_max_of_le_left (le_max_of_le_left hL₁), ?_⟩
  intro L hL
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨hl₁, hl₂⟩, hl₃, hl₄⟩ := hL
  obtain ⟨β₀, hβ₀, ht₀, htime⟩ :=
    h_subcritical_susceptibility_time_bijection_after_entry L (hL₁.trans hl₁)
  refine ⟨⟨β₀, hβ₀, ht₀⟩, ?_⟩
  intro T hT
  -- Realize T by the time bijection and apply no boundary attainment there.
  obtain ⟨βT, hβT, htimeT⟩ := htime.2.1.surjOn (show T ∈ Set.Ici (entryS0 L) from hT)
  change flowTime L βT = T at htimeT
  have hclosed : ClockStoppedBounds L δ M (entryS0 L) T := by
    rw [← htimeT]
    exact (hstop L hl₂ βT hβT.2 (hT.trans_eq htimeT.symm)).2
  obtain ⟨hfull, hpoint, _⟩ := (hcat L hl₁).2.2 T hT hclosed
  have hstart := hentry L hl₃ hfull.1 hfull.2.2.2.1
  refine ⟨AugmentedProvisionalBoundsAtAllSubcriticalTimesV2.aux12_history_mono
    (min_le_left τ τe₀) hfull, hclosed,
    fun β hβ ht => ⟨hB L hl₄ T hfull hclosed hstart β hβ ht, ?_⟩⟩
  have hhalf : entryS0 L / 2 ≤ entryS0 L := half_le_self (sq_nonneg _)
  have hmom := (hpoint β hβ ⟨hhalf.trans ht.1, ht.2⟩).2.2.2.2.2.1
  exact fun k hk hk' => hmom k hk (le_max_of_le_left hk')

end Z6
