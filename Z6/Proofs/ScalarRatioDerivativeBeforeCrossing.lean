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
public import Z6.Defs.Entry
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Spatial.MarkProfileDerivativeBoundsAux

/-! # Scalar ratio derivative before crossing -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

-- The start of the window has an error bounded by one and a small rescaled frequency.
private theorem scalar_window_small (Cw : ℝ) :
    ∃ η > (0 : ℝ), ∀ d : ℝ, 0 < d → d ≤ η →
      d ≤ 1 / 2 ∧ Cw * d * Real.log (1 / d) ≤ 1 ∧ d ^ (31 / 64 : ℝ) ≤ 1 / 8 := by
  have hlog : Tendsto (fun d : ℝ => Cw * d * Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, mul_zero, neg_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul Cw).neg
  have hpow : Tendsto (fun d : ℝ => d ^ (31 / 64 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (31 / 64 : ℝ) (Or.inr (by norm_num))).tendsto
    simpa only [Real.zero_rpow (by norm_num : (31 / 64 : ℝ) ≠ 0)] using
      h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hgood : ∀ᶠ d : ℝ in 𝓝[>] 0,
      d ≤ 1 / 2 ∧ Cw * d * Real.log (1 / d) ≤ 1 ∧ d ^ (31 / 64 : ℝ) ≤ 1 / 8 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      hlog.eventually_le_const zero_lt_one, hpow.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8)]
      with d hd he hp
    exact ⟨hd.2.le, he, hp⟩
  obtain ⟨η, hη, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hgood
  exact ⟨η, hη, fun d hd hde => hs ⟨hd, hde⟩⟩

private theorem scalar_initial_phi {d R k ξ x φ : ℝ} (hd : 0 < d)
    (hk : 0 ≤ k * ξ) (hkR : k * ξ ≤ R) (hR : R ≤ 4 * d ^ (-(1 / 128 : ℝ)))
    (hpow : d ^ (31 / 64 : ℝ) ≤ 1 / 8) (hx : x ≤ ξ ^ 2 * d ^ (1 / 2 : ℝ) * 2)
    (hφ : 1 - φ ≤ k ^ 2 * x / 12) : 1 / 2 < φ := by
  have hfreq := pow_le_pow_left₀ hk (hkR.trans hR) 2
  have hp : (d ^ (-(1 / 128 : ℝ))) ^ 2 * d ^ (1 / 2 : ℝ) = d ^ (31 / 64 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
    norm_num
  have hbound : k ^ 2 * x ≤ 4 := calc
    _ ≤ k ^ 2 * (ξ ^ 2 * d ^ (1 / 2 : ℝ) * 2) :=
      mul_le_mul_of_nonneg_left hx (sq_nonneg k)
    _ = (k * ξ) ^ 2 * (d ^ (1 / 2 : ℝ) * 2) := by ring
    _ ≤ (4 * d ^ (-(1 / 128 : ℝ))) ^ 2 * (d ^ (1 / 2 : ℝ) * 2) :=
      mul_le_mul_of_nonneg_right hfreq (by positivity)
    _ = 32 * d ^ (31 / 64 : ℝ) := by rw [← hp]; ring
    _ ≤ 4 := by linarith
  linarith

private theorem scalar_toReal_le {x : ℝ≥0∞} {d : ℝ}
    (hd : 0 ≤ d) (hx : x ≤ ENNReal.ofReal d) : x.toReal ≤ d := by
  simpa only [ENNReal.toReal_ofReal hd] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hx

private theorem scalar_rate_bound {g lam δ : ℝ} (hlam : 0 < lam) (hδ : δ ≤ 1e-5)
    (hg : |g / lam + 3| ≤ δ) : |g| ≤ 4 * lam := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hg
  refine abs_le.mpr ⟨?_, (div_le_iff₀ hlam).mp (by linarith)⟩
  have h := (le_div_iff₀ hlam).mp (show -(4 : ℝ) ≤ g / lam by linarith)
  simpa only [neg_mul] using h

private theorem scalar_sigma_abs_le_one {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    |(∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re| ≤ 1 := by
  have hm := Auxiliary415.hmean_of hL hb
  have hG := Auxiliary49.flowG_pos_of_mean_one hb hm
  have hσ := Auxiliary103.sigma_nonneg hL hb hG hm
  have hmass := Auxiliary103.sigma_mass hL hb hG hm
  have hfin : (∑' z, ENNReal.ofReal (sigmaLaw L b z)) ≠ ⊤ := by rw [hmass]; simp
  have hs : Summable (sigmaLaw L b) := by
    simpa only [fun z => ENNReal.toReal_ofReal (hσ z)] using ENNReal.summable_toReal hfin
  have hmassReal : (∑' z, sigmaLaw L b z) = 1 := by
    apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hσ) zero_le_one).mp
    rw [ENNReal.ofReal_tsum_of_nonneg hσ hs, hmass, ENNReal.ofReal_one]
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa only [smul_eq_mul, hmassReal] using (Auxiliary269.fourier_facts _ hσ hs).2.2 θ

private theorem scalar_ratio_bound {d R φ n : ℝ} (hd : 0 ≤ d) (hR : 1 ≤ R)
    (hφ : 2 * (4 * (1 + R ^ 2 / 12))⁻¹ < φ) (hn : |n| ≤ 24 * d) :
    |n / φ ^ 2| ≤ 216 * R ^ 4 * d := by
  have hq : 0 < 4 * (1 + R ^ 2 / 12) := by positivity
  have hφpos : 0 < φ := (mul_pos (by norm_num) (inv_pos.mpr hq)).trans hφ
  have hR₂ : 1 ≤ R ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hR 2
  have hqle : 4 * (1 + R ^ 2 / 12) ≤ 2 * (3 * R ^ 2) := by linarith
  have hdenom : 1 ≤ 3 * R ^ 2 * φ := by
    have hqφ : 2 < φ * (4 * (1 + R ^ 2 / 12)) :=
      (div_lt_iff₀ hq).mp (by simpa only [div_eq_mul_inv] using hφ)
    have h := mul_le_mul_of_nonneg_left hqle hφpos.le
    linarith
  have hdenom₂ : 1 ≤ (3 * R ^ 2 * φ) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hdenom 2
  rw [abs_div, abs_of_nonneg (sq_nonneg φ), div_le_iff₀ (pow_pos hφpos _)]
  calc
    |n| ≤ 24 * d := hn
    _ ≤ 24 * d * (3 * R ^ 2 * φ) ^ 2 := le_mul_of_one_le_right (by positivity) hdenom₂
    _ = 216 * R ^ 4 * d * φ ^ 2 := by ring

set_option linter.unusedVariables false in
theorem scalar_ratio_derivative_before_crossing_of_inputs
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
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
    (h_fourier_attachment_reciprocal_evolution :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
        let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
        let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
          (flowG L β ^ 2 * chiReal L β ^ 3)
        let reciprocal (b : ℝ) := (phi L b.toNNReal θ)⁻¹ - 1
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z θ) ∧ markVariance L β θ < ⊤ ∧
        DifferentiableWithinAt ℝ a (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ reciprocal (Set.Ici 0) β ∧
        timeDeriv L a β =
          (2 * (markVariance L β θ).toReal - R θ - gRate L β * ω β) / phi L β θ ^ 2 ∧
        timeDeriv L reciprocal β = reciprocal β + (1 - a β))
    (h_fourier_attachment_second_evolution :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
        let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
        let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
          (flowG L β ^ 2 * chiReal L β ^ 3)
        let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
        DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
        timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
        timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
        |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β)
    (h_one_sub_phi_le :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (θ : UnitAddTorus (Fin 6)),
        1 - phi L β θ ≤ torusFreqNorm θ ^ 2 * xiSqReal L β / 12)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let H := Real.log (1 / d)
    let cR := (4 * (1 + R ^ 2 / 12))⁻¹
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    ∀ βs : ℝ≥0, βs ≤ β → flowTime L βs = flowTime L β - H / 2 →
    1 / 2 < phi L βs θ ∧ ∀ b ∈ Set.Icc βs β,
      Summable (fun z => (sigmaLaw L b z : ℂ) • mFourier z θ) ∧ flowLambda L b ≤ 2 * d ∧
      |xiSqReal L b / xiSqReal L β / Real.exp (flowTime L b - flowTime L β) - 1| ≤ C * d * H ∧
      ((∀ v ∈ Set.Icc βs b, 2 * cR < phi L v θ) → |timeDeriv L a b| ≤ C * R ^ 4 * d) := by
  obtain ⟨_, _, _, _, Cw, hCw, _, _, Lw, hLw⟩ :=
    h_stopped_scale_window (1 / 2) 1 (by norm_num) zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨η, hη, hsmall⟩ := scalar_window_small Cw
  obtain ⟨Lj, hLj⟩ := Auxiliary269.exists_entryJ_small hc₀ hη
  let C := max Cw 216
  refine ⟨C, hCw.trans_le (le_max_left _ _), max Lw (max Lj 1), ?_⟩
  intro L hL T hist β hβ ht₀ htT θ d R hRfreq H cR ω a βs hβsβ hβstime
  have hL₁ : 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hLw' : Lw ≤ L := (le_max_left _ _).trans hL
  have hLj' : Lj ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨_, hpost, hhistory⟩ := hLw L hLw' T hist
  obtain ⟨_, _, _, hwindow, ⟨_, _, hstart, hstartEq⟩⟩ := hpost β hβ ht₀ htT
  obtain ⟨hβhalf, hdentry⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hist hβ ht₀ htT
  obtain ⟨_, hd', hξ, _⟩ := Auxiliary269.stopped_facts hL₁ hβ hβhalf
  have hd : 0 < d := hd'
  have hξsq : 0 < xiSqReal L β := by
    rw [← corrLength_sq]
    positivity
  obtain ⟨hdHalf, herr, hpow⟩ := hsmall d hd (hdentry.trans (hLj L hLj' hL₁))
  have hH : 0 ≤ H := Real.log_nonneg ((le_div_iff₀ hd).2 (by linarith only [hdHalf]))
  -- The window may reach before entry, so use the lower endpoint of the entry history.
  have hstime : entryS0 L / 2 ≤ flowTime L βs := by
    rw [hβstime]
    have heq : flowTime L β - H / 2 = flowTime L β - (1 / 2) * H := by ring
    rw [heq, ← hstartEq]
    exact hstart
  have hsub (b : ℝ≥0) (hb : b ≤ β) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.2 hb).trans_lt hβ
  have htime_mono {b₁ b₂ : ℝ≥0} (hb : b₁ ≤ b₂) (h₂ : b₂ ≤ β) :
      flowTime L b₁ ≤ flowTime L b₂ :=
    Auxiliary269.time_mono hb (susceptibility_lt_top (hsub b₂ h₂)).ne
  have hcmp (b : ℝ≥0) (hb : b ∈ Set.Icc βs β) :
      flowLambda L b ≤ 2 * d ∧
        |xiSqReal L b / xiSqReal L β / Real.exp (flowTime L b - flowTime L β) - 1|
          ≤ Cw * d * H := by
    have hlook : flowTime L β - flowTime L b ≤ (1 / 2) * H := by
      linarith only [htime_mono hb.1 hb.2, hβstime]
    obtain ⟨hlam, _, hxi, _⟩ := hwindow b hb.2 hlook
    refine ⟨hlam, ?_⟩
    rw [div_div, ← neg_sub (flowTime L β) (flowTime L b)]
    exact hxi
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨?_, ?_⟩
  · have hs := (hcmp βs ⟨le_rfl, hβsβ⟩).2
    have hexp : Real.exp (flowTime L βs - flowTime L β) = d ^ (1 / 2 : ℝ) := by
      rw [hβstime, Real.rpow_def_of_pos hd]
      dsimp only [H]
      rw [one_div, Real.log_inv]
      congr 1
      ring
    rw [hexp, div_div] at hs
    have hξs : xiSqReal L βs ≤ xiSqReal L β * d ^ (1 / 2 : ℝ) * 2 := by
      have hratio : xiSqReal L βs / (xiSqReal L β * d ^ (1 / 2 : ℝ)) ≤ 2 := by
        linarith only [(abs_le.mp hs).2, herr]
      rw [mul_comm _ (2 : ℝ)]
      exact (div_le_iff₀ (mul_pos hξsq (Real.rpow_pos_of_pos hd _))).mp hratio
    rw [← corrLength_sq L β] at hξs
    exact scalar_initial_phi hd
      (mul_nonneg (by unfold torusFreqNorm; positivity) (corrLength_nonneg L β))
      (le_max_right _ _) hRfreq hpow hξs (h_one_sub_phi_le L hL₁ βs (hsub βs hβsβ) θ)
  · intro b hb
    have hbsub := hsub b hb.2
    have hbtime : entryS0 L / 2 ≤ flowTime L b := hstime.trans (htime_mono hb.1 hb.2)
    have hbT := (htime_mono hb.2 le_rfl).trans htT
    obtain ⟨hlam, hxi⟩ := hcmp b hb
    obtain ⟨hsum, _, _, _, _, hderiv, _⟩ := h_fourier_attachment_reciprocal_evolution L hL₁ b hbsub θ
    have hscale : Cw * d * H ≤ C * d * H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le) hH
    refine ⟨hsum, hlam, hxi.trans hscale, fun hbefore => ?_⟩
    let loss (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L b z : ℂ) • mFourier z k).re /
      (flowG L b ^ 2 * chiReal L b ^ 3)
    obtain ⟨_, _, _, _, _, _, _, hloss, hzero⟩ := h_fourier_attachment_second_evolution L hL₁ b hbsub θ
    change |loss θ| ≤ loss 0 at hloss
    change loss 0 = 2 * (eta1 L b).toReal - gRate L b at hzero
    change timeDeriv L a b =
      (2 * (markVariance L b θ).toReal - loss θ - gRate L b * ω b) / phi L b θ ^ 2 at hderiv
    have hbsub' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hbsub
    have hbpos : (0 : ℝ) < b := by linarith only [(hhistory b hbsub hbtime hbT).1]
    have hlampos := flowLambda_pos hL₁ hbpos hbsub'
    have hp := hist.1.2.2.2 b b.coe_nonneg hbsub' hbtime hbT
    have hpvar : eta1 L b + eta2 L b + (⨆ k, markVariance L b k) ≤ ENNReal.ofReal (flowLambda L b) := by
      simpa only [Real.toNNReal_coe] using hp.2.2.2.1
    have hA : (markVariance L b θ).toReal ≤ flowLambda L b :=
      scalar_toReal_le hlampos.le ((le_iSup (fun k => markVariance L b k) θ).trans
        ((le_add_left le_rfl).trans hpvar))
    have heta : (eta1 L b).toReal ≤ flowLambda L b :=
      scalar_toReal_le hlampos.le ((le_add_right le_rfl).trans ((le_add_right le_rfl).trans hpvar))
    have hg : |gRate L b| ≤ 4 * flowLambda L b :=
      scalar_rate_bound hlampos hist.1.2.1 hp.1
    have hloss' : |loss θ| ≤ 6 * flowLambda L b := by
      rw [hzero] at hloss
      linarith only [hloss, heta, hg, neg_abs_le (gRate L b)]
    have hω : |ω b| ≤ 1 := scalar_sigma_abs_le_one hL₁ hbsub θ
    have hApos : 0 ≤ 2 * (markVariance L b θ).toReal := by positivity
    have hnum : |2 * (markVariance L b θ).toReal - loss θ - gRate L b * ω b| ≤ 24 * d := by
      calc
        _ ≤ |2 * (markVariance L b θ).toReal - loss θ| + |gRate L b * ω b| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le (2 * (markVariance L b θ).toReal - loss θ) (-(gRate L b * ω b))
        _ ≤ 2 * (markVariance L b θ).toReal + |loss θ| + |gRate L b| := by
          apply add_le_add
          · simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg hApos] using
              abs_add_le (2 * (markVariance L b θ).toReal) (-loss θ)
          · rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) hω
        _ ≤ 24 * d := by linarith only [hA, hloss', hg, hlam]
    have hφ : 2 * (4 * (1 + R ^ 2 / 12))⁻¹ < phi L b θ := hbefore b ⟨hb.1, le_rfl⟩
    rw [hderiv]
    exact (scalar_ratio_bound hd.le hR hφ hnum).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (pow_nonneg (zero_le_one.trans hR) _)) hd.le)

end Z6

end
