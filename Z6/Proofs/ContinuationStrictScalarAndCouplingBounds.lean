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
public import Z6.Defs.Sec2
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-!
# Strict scalar and coupling bounds on a stopped interval

Apply scalar slaving after changing from intensity to log-susceptibility time.
-/

public section

open Asymptotics Classical Filter MeasureTheory ProbabilityTheory Set UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped BigOperators Classical ComplexConjugate DiscreteConvolution ENNReal NNReal
  Pointwise RealInnerProductSpace Topology

namespace Z6

/-- The inverse on the positive subcritical carrier is differentiable at every time
in the closed window, even when the window consists of one point. -/
private theorem aux36_exists_stopped_time_inverse {L : ℕ} (hL : 1 ≤ L) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : ENNReal.ofReal b < criticalIntensity L) :
    ∃ φ : ℝ → ℝ, φ (flowTime L a) = a ∧ φ (flowTime L b) = b ∧
      ∀ t ∈ Icc (flowTime L a) (flowTime L b),
        0 < φ t ∧ ENNReal.ofReal (φ t) < criticalIntensity L ∧ flowTime L (φ t) = t ∧
        ∀ f : ℝ → ℝ, DifferentiableWithinAt ℝ f (Ici 0) (φ t) →
          HasDerivAt (f ∘ φ) (timeDeriv L f (φ t)) t := by
  let D := Ioo 0 (criticalIntensity L).toReal
  let φ := Function.invFunOn (flowTime L) D
  have hsub : D ⊆ Ico 0 (criticalIntensity L).toReal := fun _ hx => ⟨hx.1.le, hx.2⟩
  obtain ⟨hm, hc⟩ := Auxiliary774.flowTime_strictMonoOn hL
  have hmD := hm.mono hsub
  have hcD := hc.mono hsub
  have hD : Icc a b ⊆ D := by
    intro x hx
    have hx0 := ha.trans_le hx.1
    have hxc := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
    exact ⟨hx0, ((Auxiliary774.mem_carrier_iff hL).2 ⟨hx0.le, hxc⟩).2⟩
  have hleft : LeftInvOn φ (flowTime L) D := hmD.injOn.leftInvOn_invFunOn
  have hmaps : MapsTo φ (flowTime L '' D) D := (surjOn_image _ _).mapsTo_invFunOn
  have hright : RightInvOn φ (flowTime L) (flowTime L '' D) :=
    (surjOn_image _ _).rightInvOn_invFunOn
  have hmono : StrictMonoOn φ (flowTime L '' D) := by
    intro r hr s hs hrs
    by_contra! hle
    have h := hmD.monotoneOn (hmaps hs) (hmaps hr) hle
    exact hrs.not_ge (by simpa only [hright hs, hright hr] using h)
  refine ⟨φ, hleft (hD ⟨le_rfl, hab⟩), hleft (hD ⟨hab, le_rfl⟩), ?_⟩
  intro t ht
  obtain ⟨x, hx, rfl⟩ := Auxiliary774.exists_time hL ha.le hab hb ht.1 ht.2
  have hxD := hD hx
  have hxinv : φ (flowTime L x) = x := hleft hxD
  have hxcrit := ((Auxiliary774.mem_carrier_iff hL).1 (hsub hxD)).2
  refine ⟨by simpa only [hxinv] using hxD.1, by simpa only [hxinv] using hxcrit, ?_, ?_⟩
  · rw [hxinv]
  obtain ⟨y, hy₀, hyx⟩ := exists_between hxD.1
  obtain ⟨z, hxz, hzc⟩ := exists_between hxD.2
  have hyD : y ∈ D := ⟨hy₀, hyx.trans hxD.2⟩
  have hzD : z ∈ D := ⟨hxD.1.trans hxz, hzc⟩
  have himg : flowTime L '' D ∈ 𝓝 (flowTime L x) :=
    mem_of_superset (Ioo_mem_nhds (hmD hyD hxD hyx) (hmD hxD hzD hxz))
      (fun _ ht => hcD.surjOn_Icc hyD hzD (Ioo_subset_Icc_self ht))
  have hφimg : φ '' (flowTime L '' D) ∈ 𝓝 (φ (flowTime L x)) := by
    rw [hxinv]
    refine mem_of_superset (isOpen_Ioo.mem_nhds hxD) fun w hw => ?_
    exact ⟨flowTime L w, ⟨w, hw, rfl⟩, hleft hw⟩
  have hcont : ContinuousAt φ (flowTime L x) :=
    hmono.continuousAt_of_image_mem_nhds himg hφimg
  have hdiff : DifferentiableAt ℝ (flowTime L) (φ (flowTime L x)) := by
    rw [hxinv]
    exact Auxiliary774.differentiableAt_flowTime hxD.1 hxcrit
  have hne : deriv (flowTime L) (φ (flowTime L x)) ≠ 0 := by
    rw [hxinv, Auxiliary774.deriv_flowTime hxD.1 hxcrit]
    exact (mul_pos (Auxiliary774.flowG_pos' hL hxD.1.le hxcrit) (chiReal_pos hxcrit)).ne'
  have hinv : ∀ᶠ t in 𝓝 (flowTime L x), flowTime L (φ t) = t :=
    mem_of_superset himg fun _ ht => hright ht
  have hderiv := HasDerivAt.of_local_left_inverse hcont hdiff.hasDerivAt hne hinv
  intro f hf
  have hpos : 0 < φ (flowTime L x) := by simpa only [hxinv] using hxD.1
  exact hasDerivAt_comp_of_leftInverse hderiv hpos hinv
    (hf.differentiableAt (Ici_mem_nhds hpos)) hdiff

private theorem aux36_abs_normalized_add {x k lam d : ℝ} (h : 0 < lam) :
    |x / lam + k| ≤ d ↔ |x + k * lam| ≤ d * lam := by
  rw [show x / lam + k = (x + k * lam) / lam by field_simp,
    abs_div, abs_of_pos h, div_le_iff₀ h]

-- The entry, first-exit, and catalogue hypotheses are not used in the proof.
set_option linter.unusedVariables false in
/-- The strict bounds use continuation_one_loop_forcings_at_fixed_tolerance on the stopped interval. -/
theorem continuation_strict_scalar_and_coupling_bounds_of_inputs
    (h_continuation_one_loop_forcings_at_fixed_tolerance :
      ∀ (Cb CopAbs : ℝ) (δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
      (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (M_B : ℝ)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∀ ε > (0 : ℝ), ∃ N : ℕ, 2701 ≤ N ∧ Odd N ∧
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        1 ≤ profileOrder →
        ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
          EntryStanding L δ (max 2 M_B) c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          EntryStrictVariance Cvar L →
          EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let lam := flowLambda L β
            let G := flowG L β
            let χ := chiReal L β
            let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
            let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
            let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
              (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
            let F_S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
              (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
            volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
            0 < G ∧ 0 < χ ∧ 0 < m₂ β ∧ 0 < s₂ β ∧ 0 < lam ∧
            (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
            DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
            (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
            DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
            |gRate L β + 3 * lam| + |F_V + 15 * lam| + |F_S + (13 / 2) * lam| ≤ ε * lam)
    (h_continuation_entry_history_and_strict_start :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
      (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20),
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
    (h_continuation_closed_interval_at_possible_first_exit :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar),
        let M := 4 * Bbar
        ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
        ∃ K K' : ℕ → ℝ,
        ∀ (ε ς τ W P wide : ℝ),
          0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
        ∀ rankFloor : ℕ,
        ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
        ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
        ∀ (momentOrder pivotalOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
        ∀ Klook : ℝ, 0 ≤ Klook →
        ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
          0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
        ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
          radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
        ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
        ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
        ∃ Cfixed > (0 : ℝ),
        ∃ Cvol Csp CpivMoment : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < CpivMoment ∧
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ βT : ℝ≥0,
          (βT : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βT →
            let strict (β : ℝ≥0) : Prop :=
              let lam := flowLambda L β
              |gRate L β / lam + 3| < δ ∧ |vRate L β / lam + 6| < δ ∧
              |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧
              eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧
              flowB L β < M
            (∀ β : ℝ≥0, β < βT → entryS0 L ≤ flowTime L β → strict β) →
            let T := flowTime L βT
            ClockStoppedBounds L δ M (entryS0 L) T ∧
            EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
            rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
            CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              flowTime L β ∈ Set.Icc (entryS0 L / 2) T →
              (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
                volumeMoment L β k < ⊤ ∧
                (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
              (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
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
                    susceptibility L β * (1 + z) ^ (1 / 2 : ℝ)))
    (h_scalar_slaving_on_small_coupling_interval :
      ∀ (C C' : ℝ) (hC : 0 < C) (hC' : 0 < C'),
        ∃ lam₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ),
        ∀ (s₀ T ε ε₀ : ℝ), s₀ ≤ T → 0 < ε → 0 < ε₀ →
        ∀ (g v u lam F_V F_S : ℝ → ℝ),
          lam s₀ ≤ lam₀ →
          (∀ t ∈ Set.Icc s₀ T,
            0 < lam t ∧ lam t ≤ C' * lam s₀ ∧
            HasDerivAt lam ((2 * v t - 3 * u t) * lam t) t ∧
            HasDerivAt v (F_V t - 3 * g t - (1 + g t + v t / 3) * v t) t ∧
            HasDerivAt u (F_S t - 2 * g t - (1 + g t + u t) * u t) t ∧
            |g t| + |v t| + |u t| ≤ C * lam t ∧
            |(2 * v t - 3 * u t) * lam t| ≤ C * lam t ^ 2 ∧
            |g t + 3 * lam t| ≤ ε * lam t ∧ |F_V t + 15 * lam t| ≤ ε * lam t ∧
            |F_S t + (13 / 2) * lam t| ≤ ε * lam t) →
          |v s₀ + 6 * lam s₀| + |u s₀ + lam s₀ / 2| ≤ ε₀ * lam s₀ →
          ∀ t ∈ Set.Icc s₀ T,
            |v t + 6 * lam t| + |u t + lam t / 2| ≤
              C₁ * (ε + lam s₀) * lam t + 2 * ε₀ * Real.exp (-(t - s₀) / 2) * lam t)
    (h_clock_stopped_scale_consequences :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
          ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
            EntryHistory L δ (max 2 M_B) c₀ K K' T →
            ClockStoppedBounds L δ M_B (entryS0 L) T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let lam := flowLambda L β
              let dlam := timeDeriv L (flowLambda L) β
              DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
              DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
              DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
              DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
              0 < lam ∧ 0 < clockScale L β ∧
              0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
              |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
              10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
              cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
              (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
                C_A * lam ^ A)
    (h_scalar_evolution :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
          DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) β ∧
          timeDeriv L (vRate L) β + (1 + gRate L β + vRate L β / 3) * vRate L β =
            (derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
                  (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
                2 / 3 * vRate L β ^ 2) - 3 * gRate L β) ∧
        ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
          DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (uRate L) (Set.Ici 0) β ∧
          timeDeriv L (uRate L) β + (1 + gRate L β + uRate L β) * uRate L β =
            (derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
                  (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β) -
              2 * gRate L β) ∧
        (DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
          timeDeriv L (flowLambda L) β = (2 * vRate L β - 3 * uRate L β) * flowLambda L β))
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
    (Cb CopAbs : ℝ) (δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (M_B δe : ℝ) (hδe : 0 < δe)
    (hmargin : 2 * (δe / 4) < δ / 20) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) δ, ∃ N : ℕ, 2701 ≤ N ∧ Odd N ∧
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryStrictVariance Cvar L →
      EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
      (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
        |vRate L β₀ + 6 * flowLambda L β₀| + |uRate L β₀ + flowLambda L β₀ / 2| ≤
          (δe / 4) * flowLambda L β₀) →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        0 < lam ∧ DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        |gRate L β / lam + 3| < δ ∧ |vRate L β / lam + 6| ≤ δ / 20 ∧
        |uRate L β / lam + 1 / 2| ≤ δ / 20 ∧
        |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| ≤ δ / 4 := by
  have hδpos : 0 < δ := by linarith
  obtain ⟨C, cₑ, hC, -, hclock⟩ :=
    h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨lam₀, hlam₀, C₁, hC₁, hslave⟩ :=
    h_scalar_slaving_on_small_coupling_interval C 1 hC zero_lt_one
  -- Reserve the entry-error contribution before choosing the forcing tolerance.
  let gap := δ / 20 - 2 * (δe / 4)
  have hgap : 0 < gap := sub_pos.mpr hmargin
  let η := min lam₀ (gap / (4 * C₁))
  have hη : 0 < η := lt_min hlam₀ (div_pos hgap (by positivity))
  let ε := min (δ / 2) η
  have hε : 0 < ε := lt_min (by positivity) hη
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨Lsmall, hLsmall⟩ := Auxiliary269.exists_entryJ_small hc₀ hη
  obtain ⟨_, _, Lclock, hLclock⟩ := hclock 0
  obtain ⟨N, hN, hNodd, τe₀, hτe₀, hforcings⟩ :=
    h_continuation_one_loop_forcings_at_fixed_tolerance Cb CopAbs δ c₀ Cvar K K' hδ hc₀ hc₀₁
      Cboundary hCboundary M_B rowLoss rowDecay rowWindow rowPower rowWidth ε hε
  refine ⟨ε, ⟨hε, hεδ⟩, N, hN, hNodd, τe₀, hτe₀, ?_⟩
  intro τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst hProfile γ ce Ce hγ hce hCe
  obtain ⟨Lforce, hLforce₁, hLforce⟩ := hforcings τe hτe hτele Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
    Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst hProfile γ ce Ce hγ hce hCe
  refine ⟨max Lforce (max Lclock Lsmall), hLforce₁.trans (le_max_left _ _), ?_⟩
  intro L hL T hstanding hvariance hrank hentry hstop β hβ hβs hβT
  have hL₁ : 1 ≤ L := hLforce₁.trans ((le_max_left _ _).trans hL)
  have hhistory : EntryHistory L δ (max 2 M_B) c₀ K K' T := hstanding.1
  have hforce := hLforce L ((le_max_left _ _).trans hL) T hstanding hvariance hrank hstop
  have hscale := hLclock L ((le_max_of_le_right (le_max_left _ _)).trans hL) T hhistory hstop
  have hβcrit : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨a, ha, haβ, has⟩ := Auxiliary269.exists_entry_time hL₁ hβ hβs
  have ha₀ : 0 < a := by linarith
  let β₀ : ℝ≥0 := ⟨a, ha₀.le⟩
  have hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_le_ofReal haβ).trans_lt hβcrit
  have hs₀ : 0 ≤ entryS0 L := by linarith [Auxiliary269.one_le_entryS0 hL₁]
  have hsHalf : entryS0 L / 2 ≤ flowTime L β₀ := by
    change entryS0 L / 2 ≤ flowTime L a
    rw [has]
    linarith
  have hlamEntry := (hhistory.2 β₀ hβ₀ hsHalf has.le).2.2.1
  obtain ⟨φ, hφa, hφβ, hφ⟩ := aux36_exists_stopped_time_inverse hL₁ ha₀ haβ hβcrit
  rw [has] at hφa hφ
  let g := gRate L ∘ φ
  let v := vRate L ∘ φ
  let u := uRate L ∘ φ
  let lam := flowLambda L ∘ φ
  let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
  let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
  let FV (b : ℝ) := derivWithin (derivWithin m₂ (Ici 0)) (Ici 0) b /
    (flowG L b ^ 2 * chiReal L b ^ 2 * m₂ b) - 12 - 6 * vRate L b - (2 / 3) * vRate L b ^ 2
  let FS (b : ℝ) := derivWithin (derivWithin s₂ (Ici 0)) (Ici 0) b /
    (flowG L b ^ 2 * chiReal L b ^ 2 * s₂ b) - 6 - 4 * uRate L b
  have hlamSmall : lam (entryS0 L) ≤ η := by
    change flowLambda L (φ (entryS0 L)) ≤ η
    rw [hφa]
    exact hlamEntry.trans (hLsmall L ((le_max_of_le_right (le_max_right _ _)).trans hL) hL₁)
  have hinitial : |v (entryS0 L) + 6 * lam (entryS0 L)| +
      |u (entryS0 L) + lam (entryS0 L) / 2| ≤ (δe / 4) * lam (entryS0 L) := by
    simp only [v, u, lam, Function.comp_apply, hφa]
    exact hentry β₀ hβ₀ has
  -- Transfer the pointwise estimates and exact equations to the log-time interval.
  have hdata (t : ℝ) (ht : t ∈ Icc (entryS0 L) (flowTime L β)) :
      0 < lam t ∧
      HasDerivAt lam ((2 * v t - 3 * u t) * lam t) t ∧
      HasDerivAt v (FV (φ t) - 3 * g t - (1 + g t + v t / 3) * v t) t ∧
      HasDerivAt u (FS (φ t) - 2 * g t - (1 + g t + u t) * u t) t ∧
      |g t| + |v t| + |u t| ≤ C * lam t ∧
      |(2 * v t - 3 * u t) * lam t| ≤ C * lam t ^ 2 ∧
      (2 * v t - 3 * u t) * lam t ≤ 0 ∧
      |g t + 3 * lam t| + |FV (φ t) + 15 * lam t| + |FS (φ t) + (13 / 2) * lam t| ≤
        ε * lam t := by
    obtain ⟨hxpos, hxcrit, hxt, hd⟩ := hφ t ht
    let x : ℝ≥0 := ⟨φ t, hxpos.le⟩
    have hx : (x : ℝ≥0∞) < criticalIntensity L := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact hxcrit
    have hxs : entryS0 L ≤ flowTime L x := by
      change entryS0 L ≤ flowTime L (φ t)
      rw [hxt]
      exact ht.1
    have hxT : flowTime L x ≤ T := by
      change flowTime L (φ t) ≤ T
      rw [hxt]
      exact ht.2.trans hβT
    obtain ⟨_, _, _, _, hlpos, _, _, hsum, hdown, hdown', _, _⟩ := hscale x hx hxs hxT
    obtain ⟨⟨_, _, hvd, hvEq⟩, ⟨_, _, hud, huEq⟩, hld, hlEq⟩ :=
      h_scalar_evolution L hL₁ x hxpos hx
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, herrors⟩ := hforce x hx hxs hxT
    have hv : timeDeriv L (vRate L) (φ t) = FV (φ t) - 3 * g t -
        (1 + g t + v t / 3) * v t :=
      eq_sub_of_add_eq hvEq
    have hu : timeDeriv L (uRate L) (φ t) = FS (φ t) - 2 * g t -
        (1 + g t + u t) * u t :=
      eq_sub_of_add_eq huEq
    have hneg : timeDeriv L (flowLambda L) (x : ℝ) ≤ 0 :=
      (Auxiliary774.timeDeriv_neg_of_window hlpos hdown).le
    refine ⟨hlpos, ?_, hv ▸ hd _ hvd, hu ▸ hd _ hud, hsum, ?_, ?_, herrors⟩
    · exact hlEq ▸ hd _ hld
    · change |(2 * vRate L x - 3 * uRate L x) * flowLambda L x| ≤ C * flowLambda L x ^ 2
      rw [← hlEq, abs_of_nonpos hneg]
      exact hdown'
    · exact hlEq ▸ hneg
  have hlamAnti : AntitoneOn lam (Icc (entryS0 L) (flowTime L β)) := by
    have hcont : ContinuousOn lam (Icc (entryS0 L) (flowTime L β)) :=
      fun t ht => (hdata t ht).2.1.continuousAt.continuousWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
      (fun t ht => (hdata t (interior_subset ht)).2.1.differentiableAt.differentiableWithinAt) ?_
    intro t ht
    obtain ⟨_, hd, _, _, _, _, hneg, _⟩ := hdata t (interior_subset ht)
    simpa only [hd.deriv] using hneg
  have hslaved := hslave (entryS0 L) (flowTime L β) ε (δe / 4) hβs hε (by positivity)
    g v u lam (FV ∘ φ) (FS ∘ φ) (hlamSmall.trans (min_le_left _ _)) (by
      intro t ht
      obtain ⟨hp, hlam, hv, hu, hsum, habs, _, herr⟩ := hdata t ht
      have hle := hlamAnti ⟨le_rfl, hβs⟩ ht ht.1
      refine ⟨hp, by simpa only [one_mul] using hle, hlam, hv, hu, hsum, habs, ?_, ?_, ?_⟩
      · linarith only [herr, abs_nonneg (FV (φ t) + 15 * lam t),
          abs_nonneg (FS (φ t) + (13 / 2) * lam t)]
      · change |FV (φ t) + 15 * lam t| ≤ _
        linarith only [herr, abs_nonneg (g t + 3 * lam t),
          abs_nonneg (FS (φ t) + (13 / 2) * lam t)]
      · change |FS (φ t) + (13 / 2) * lam t| ≤ _
        linarith only [herr, abs_nonneg (g t + 3 * lam t), abs_nonneg (FV (φ t) + 15 * lam t)])
    hinitial (flowTime L β) ⟨hβs, le_rfl⟩
  simp only [v, u, lam, Function.comp_apply, hφβ] at hslaved
  have hforcingCost : C₁ * (ε + lam (entryS0 L)) ≤ gap / 2 := by
    have hsmall := (min_le_right lam₀ (gap / (4 * C₁)))
    have hmul := mul_le_mul_of_nonneg_left
      (add_le_add ((min_le_right (δ / 2) η).trans hsmall) (hlamSmall.trans hsmall)) hC₁.le
    calc
      _ ≤ C₁ * (gap / (4 * C₁) + gap / (4 * C₁)) := hmul
      _ = _ := by
        field_simp
        norm_num
  have hdecay : Real.exp (-(flowTime L β - entryS0 L) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨_, _, hG, hχ, _, _, hlam, _, _, _, _, herr⟩ := hforce β hβ hβs hβT
  have hsum : |vRate L β + 6 * flowLambda L β| + |uRate L β + flowLambda L β / 2| ≤
      (δ / 20) * flowLambda L β := by
    have h1 := mul_le_mul_of_nonneg_right hforcingCost hlam.le
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdecay (show 0 ≤ 2 * (δe / 4) by positivity)) hlam.le
    have h3 : gap / 2 * flowLambda L β ≤ gap * flowLambda L β :=
      mul_le_mul_of_nonneg_right (by linarith) hlam.le
    simp only [lam, Function.comp_apply, gap] at h1
    dsimp [gap] at h3
    linarith only [hslaved, h1, h2, h3]
  have hg : |gRate L β / flowLambda L β + 3| < δ := by
    have hbound : |gRate L β + 3 * flowLambda L β| ≤ ε * flowLambda L β :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans herr)
    exact ((aux36_abs_normalized_add hlam).mpr hbound).trans_lt hεδ
  have hv : |vRate L β / flowLambda L β + 6| ≤ δ / 20 :=
    (aux36_abs_normalized_add hlam).mpr ((le_add_of_nonneg_right (abs_nonneg _)).trans hsum)
  have hu : |uRate L β / flowLambda L β + 1 / 2| ≤ δ / 20 := by
    apply (aux36_abs_normalized_add hlam).mpr
    rw [show 1 / 2 * flowLambda L β = flowLambda L β / 2 by ring]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hsum
  have hβpos : 0 < β := by
    have h : (0 : ℝ) < β := ha₀.trans_le haβ
    exact NNReal.coe_pos.mp h
  obtain ⟨_, _, hlamd, hlamEq⟩ := h_scalar_evolution L hL₁ β hβpos hβ
  refine ⟨hlam, hlamd, ?_, hg, hv, hu, ?_⟩
  · rw [derivWithin_flowTime β.coe_nonneg hβcrit]
    exact mul_pos hG hχ
  · rw [hlamEq, show (2 * vRate L β - 3 * uRate L β) * flowLambda L β /
        flowLambda L β ^ 2 + 21 / 2 =
        2 * (vRate L β / flowLambda L β + 6) -
          3 * (uRate L β / flowLambda L β + 1 / 2) by field_simp; ring]
    obtain ⟨hvl, hvu⟩ := abs_le.mp hv
    obtain ⟨hul, huu⟩ := abs_le.mp hu
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Z6
