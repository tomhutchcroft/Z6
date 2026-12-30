module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Spatial.ConditionalSecondHighDerivativeAux

/-!
# High derivative bound for the conditional second moment

Apply the seed moment estimate, the rerooting identity, and the stopped-history scale comparisons
to the directional Fourier derivative.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary92

set_option linter.unusedVariables false in
/-- **Twenty-fourth derivative bound.** Under SH, there is `C` (independent of `H`) such that for
every `H ≥ 1`: at `t` in the stopped history, `d = λ(t)`, `s = t - 2 log(1/d)`, `G = G(s)`, if
`M_24(t) ≤ H ξ(t)^24` then for every coordinate vector `e` the function `f(w) = σ̂_A(w e) - φ_t(w
e/ξ(t))` (with values in `E = L²(P̂_s)`) has `‖f^(24)(w)‖_E ≤ C H/G` for `w ∈ [-1, 1]`; for every
seed `A`, `f` is `C^24` (needed by the application of base:interpolation). The derivative of the
`E`-valued map is taken pointwise in `A`. -/
theorem conditional_second_high_derivative_of_inputs
    (h_spatial_seed_bound : ∀ (p : ℕ) (hp : 2 ≤ p)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs βt : ℝ≥0, βs < βt → (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
        ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          seedSpatialMoment L βs βt p A ≤
            ENNReal.ofReal (C / flowG L βs) * (ENNReal.ofReal (twoPointMoment L βt p) +
              (((A.card : ℝ≥0∞) ^ 2)⁻¹ * ∑ u ∈ A, ∑ u' ∈ A,
              ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p))))
    (h_spatial_reroot : ∀ (L : ℕ) (βs βt : ℝ≥0) (hst : βs < βt)
      (hβ : (βt : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
      (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
        seedSpatialMoment L βs βt 0 A =
          susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞)) *
            ∫⁻ q, ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)
              ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs)))) ∧
      volumeBiased L βs (finLift fun A =>
          ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
            ∑ u ∈ A, ∑ u' ∈ A, ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p)) =
        ENNReal.ofReal (twoPointMoment L βs p) ∧
      volumeBiased L βs (finLift (seedSpatialMoment L βs βt p)) =
        ENNReal.ofReal (twoPointMoment L βt p))
    (h_crude_spatial_moment_bound : ∀ (n : ℕ) (hn : 1 ≤ n)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
          twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
            C * corrLength L βt ^ (2 * n) / flowG L βt ^ (n - 1))
    (h_stopped_scale_window : ∀
      (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt 24 ≤ H * corrLength L βt ^ 24 →
      ∀ i : Fin 6,
        (∀ A : Finset (Fin 6 → ℤ), ContDiff ℝ ((24 : ℕ) : WithTop ℕ∞)
          (fun r' : ℝ => (∫ P, Complex.exp (((inner ℝ (r' • EuclideanSpace.single i (1 : ℝ)) P : ℝ) : ℂ) * Complex.I)
              ∂(seedMeasure L βs βt A)) -
              ((phi L βt (fun l => (((r' • EuclideanSpace.single i (1 : ℝ)) l / (2 * Real.pi * corrLength L βt) : ℝ) :
              UnitAddCircle)) : ℝ) : ℂ))) ∧
        ∀ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 →
        volumeBiased L βs (finLift fun A =>
            ‖iteratedDeriv 24 (fun r' : ℝ => (∫ P, Complex.exp (((inner ℝ (r' • EuclideanSpace.single i (1 : ℝ)) P : ℝ) : ℂ) * Complex.I)
              ∂(seedMeasure L βs βt A)) -
              ((phi L βt (fun l => (((r' • EuclideanSpace.single i (1 : ℝ)) l / (2 * Real.pi * corrLength L βt) : ℝ) :
              UnitAddCircle)) : ℝ) : ℂ)) r‖ₑ ^ 2) ≤
          ENNReal.ofReal ((C * H / flowG L βs) ^ 2) := by
  obtain ⟨Cseed, Lseed, hseed⟩ := h_spatial_seed_bound 24 (by decide) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Ccrude, Lcrude, hcrude⟩ :=
    h_crude_spatial_moment_bound 24 (by decide) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, Lw, hw⟩ :=
    h_stopped_scale_window 2 1 (by norm_num) zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Le, he⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_log_rangeCount (Ct + 2))
  let a := min c (1 / 2)
  let Q := max (K 24) 0 * (1 + Cw) ^ 24 +
    max Ccrude 0 * ((1 + Cw) ^ 24 / a ^ 23)
  let D := max Cseed 0 + 2
  have ha : 0 < a := lt_min hc (by norm_num)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨Real.sqrt (2 * (1 + Q)) * D, fun H hH =>
    ⟨max (max 1 Le) (max Lseed (max Lcrude Lw)), ?_⟩⟩
  intro L hL T hist t ht hent htT s htime hMt i
  have hL₁ : 1 ≤ L := by omega
  have hse : Ct + 1 ≤ entryS0 L / 2 := by
    have hl := he L (by omega)
    rw [entryS0_eq]
    nlinarith [sq_nonneg (Real.log (rangeCount L) - 1)]
  have htHalf : entryS0 L / 2 ≤ flowTime L t := by linarith only [hent, hse, hCt]
  obtain ⟨_, hwindow, hwide⟩ := hw L (by omega) T hist
  obtain ⟨htβ, _, hCt', hGt, _, _⟩ := hwide t ht htHalf htT
  let d := flowLambda L t
  have hd : 0 < d := flowLambda_pos hL₁ (by linarith) (by simpa using ht)
  have hd₁ : d < 1 := by
    have htd := (le_div_iff₀ hd).mp hCt'
    by_contra! hd'
    have htle := le_mul_of_one_le_right (show 0 ≤ flowTime L t by linarith) hd'
    linarith
  have hlog : 0 < Real.log (1 / d) := Real.log_pos ((lt_div_iff₀ hd).2 (by simpa using hd₁))
  have hstt : flowTime L s < flowTime L t := by linarith only [htime, hlog]
  have hsT : flowTime L s ≤ T := hstt.le.trans htT
  obtain ⟨_, _, hmono, hcompare, hlook⟩ := hwindow t ht hent htT
  obtain ⟨u, _, huHalf, hutime⟩ := hlook
  have hsHalf : entryS0 L / 2 ≤ flowTime L s := by rwa [htime, ← hutime]
  have hsfin : susceptibility L s ≠ ⊤ := by
    intro htop
    have : 0 < flowTime L s := by linarith only [hsHalf, hse, hCt]
    simp [flowTime_coe, htop] at this
  have hst : s < t := by
    by_contra! h
    exact hstt.not_ge (Auxiliary269.time_mono h hsfin)
  have hs : (s : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.2 hst.le).trans_lt ht
  have hG : a * d ≤ flowG L s := by
    rcases le_or_gt (entryS0 L) (flowTime L s) with hpost | hentry
    · have hd' : d ≤ d ^ (0.287 : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd hd₁.le
          (by norm_num : (0.287 : ℝ) ≤ 1)
      exact (mul_le_mul (min_le_left _ _) hd' hd.le hc.le).trans
        (hGt.trans (hmono s hst.le hpost).1)
    · exact (mul_le_of_le_one_right ha.le hd₁.le).trans
        ((min_le_right _ _).trans (hist.2 s hs hsHalf hentry.le).1)
  have hGs : 0 < flowG L s := (mul_pos ha hd).trans_le hG
  have hGs₂ : flowG L s ≤ 2 := by
    obtain ⟨hb, _, _, _, hV, _⟩ := hwide s hs hsHalf hsT
    exact window_G_upper hs hb hV
  let ξ := corrLength L t
  have hξ : 0 < ξ := corrLength_pos hL₁ (by linarith) ht
  have hratio := (hcompare s hst.le (by linarith only [htime])).2.2.1
  have hξs : corrLength L s ^ 2 ≤ (1 + Cw) * d ^ 2 * ξ ^ 2 := by
    apply window_xi_sq hd hξ hCw.le
    dsimp only [ξ]
    simpa only [corrLength_sq, show flowTime L t - flowTime L s = 2 * Real.log (1 / d) by
      linarith only [htime]] using hratio
  have hM48 : twoPointMoment L s 48 ≤ Q * ξ ^ 48 := by
    apply earlier_moment_bound hd hd₁.le ha hG hCw.le hξs (le_max_right _ _) (le_max_right _ _)
    rcases le_or_gt (flowTime L s) (entryS0 L) with hentry | hpost
    · left
      exact ((hist.2 s hs hsHalf hentry).2.2.2.2.2.2.1 24).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (corrLength_nonneg L s) _))
    · right
      have hm := hcrude L (by omega) T hist s hs hpost.le hsT
      have hp := sigmaMoment_nonneg L s 48 hGs.le
      exact (le_add_of_nonneg_right hp).trans (hm.trans (by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (pow_nonneg (corrLength_nonneg L s) _)) (pow_nonneg hGs.le _)))
  have hreroot := (h_spatial_reroot L s t hst ht 48).2.1
  simp_rw [← ofReal_pairMoment] at hreroot
  exact differentiate_seed_difference hL₁ hs ht hGs hGs₂ hξ hH hQ hMt hM48
    (fun A hA => by
      have hb := hseed L (by omega) T hist s t hst ht hsHalf htT A hA
      rwa [← ofReal_pairMoment] at hb) hreroot i

end Z6

end
