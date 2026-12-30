module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
import PercLib.Probability.ExponentialMoments
import Z6.Evolution.AttachmentNormalization
import Z6.Evolution.FirstSecondAttachRateBounds
import Z6.Evolution.Generator
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.TreeGraph
import Z6.Proofs.EntryCoarseVolumeVarianceTerms

/-!
# Centered variance and covariance in the early regime

We use the stopped moment theorem's tolerance for the coarse estimates on G and V. We split at Z =
48 R.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6
namespace Auxiliary600

private theorem biased_exp {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hV : 1 / 2 ≤ flowV L β) :
    volumeBiased L β (fun A => ENNReal.ofReal (Real.exp (normalizedVolume L β A / 8))) ≤
      ENNReal.ofReal 2 := by
  let X := fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞).toReal
  let χ := chiReal L β
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < χ := chiReal_pos hb
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hb)
  have he : ENNReal.ofReal χ = susceptibility L β := by
    rw [show χ = _ from chiReal_coe L β, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hX : ∀ ω, 0 ≤ X ω := fun _ => ENNReal.toReal_nonneg
  have hmom : ∀ m : ℕ, 1 ≤ m →
      ∫⁻ ω, ENNReal.ofReal (X ω ^ m) ∂percolationMeasure L β ≤
        ENNReal.ofReal (Nat.doubleFactorial (2 * m - 3) * χ ^ (2 * m - 1)) := by
    intro m hm
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hχ.le, he]
    refine le_trans ?_ (volumeMoment_le_tree L β hm)
    apply lintegral_mono
    intro ω
    dsimp only
    rw [ENNReal.ofReal_pow (hX ω)]
    exact pow_le_pow_left' ENNReal.ofReal_toReal_le _
  let r := (4 * χ ^ 2)⁻¹
  have hr : r < (2 * χ ^ 2)⁻¹ := by
    unfold r
    rw [← one_div, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [sq_pos_of_pos hχ])
  have hbound := PercLib.Probability.lintegral_mul_exp_le
    measurable_encard_cluster.ennreal_toReal hX hχ hmom (show 0 ≤ r by unfold r; positivity) hr
  have hscale : χ ^ 2 / 2 ≤ zetaReal L β := by
    change 1 / 2 ≤ zetaReal L β / χ ^ 2 at hV
    linarith [(le_div_iff₀ (sq_pos_of_pos hχ)).mp hV]
  unfold volumeBiased
  apply (ENNReal.div_le_iff (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    (susceptibility_lt_top hβ).ne).2
  refine le_trans ?_ (hbound.trans ?_)
  · refine lintegral_mono_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
    rw [ENNReal.ofReal_mul (hX ω), show ENNReal.ofReal (X ω) = _ from ENNReal.ofReal_toReal hω]
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    change X ω / zetaReal L β / 8 ≤ (4 * χ ^ 2)⁻¹ * X ω
    rw [div_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (hX ω) (by positivity) (by linarith)
  · rw [← he, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    have heq : 1 - 2 * r * χ ^ 2 = 1 / 2 := by unfold r; field_simp; ring
    rw [heq, div_le_iff₀ (by positivity)]
    have hs : 1 / 2 ≤ Real.sqrt (1 / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    nlinarith

/-- Above the cutoff, one half of the exponential absorbs the volume and
the other half yields the factor j³. -/
private theorem split_at_log {j R z d : ℝ} (hj : 0 < j)
    (hR : R = 1 + Real.log j⁻¹) (hR₁ : 1 ≤ R) (hz : 0 ≤ z)
    (hd : 0 ≤ d) (hd₂ : d ≤ 2) :
    z * (d - 1) ^ 2 ≤ 48 * R * (d - 1) ^ 2 + 16 * j ^ 3 * Real.exp (z / 8) := by
  rcases le_total z (48 * R) with h | h
  · exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  have hs : (d - 1) ^ 2 ≤ 1 := by nlinarith
  have hx : z ≤ 16 * Real.exp (z / 16) := by linarith [Real.add_one_le_exp (z / 16)]
  have he : Real.exp (z / 16) ≤ j ^ 3 * Real.exp (z / 8) := by
    rw [Real.log_inv] at hR
    calc
      _ ≤ Real.exp (3 * Real.log j + z / 8) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by
        rw [Real.exp_add, show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hj]
  calc
    _ ≤ z := mul_le_of_le_one_right hz hs
    _ ≤ 16 * j ^ 3 * Real.exp (z / 8) := by linarith
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by linarith) (sq_nonneg _))

private theorem rate_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 1 / 2 ≤ flowG L β)
    (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) :
    attachRate L β 1 A ≤ 2 := by
  have h := (first_second_attach_rate_bounds_of_inputs
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL hβ A hA).1
  exact h.trans ((inv_le_iff_one_le_mul₀ (by linarith : 0 < flowG L β)).mpr (by linarith))

private theorem weighted_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 1 / 2 ≤ flowG L β)
    (hV : 1 / 2 ≤ flowV L β) (hη : eta1 L β < ⊤) :
    volumeBiasedReal L β (fun A => normalizedVolume L β A *
      (finLift (attachRate L β 1) A - 1) ^ 2) ≤
        48 * entryR L * (eta1 L β).toReal + 32 * entryJ L ^ 3 := by
  have hj := entryJ_pos hL
  have hR := one_le_entryR hL
  have hR₀ : 0 < entryR L := by linarith
  have hζ := zero_lt_one.trans_le (one_le_zetaReal
    (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (β : ℝ) < criticalIntensity L))
  have hZ (A) : 0 ≤ normalizedVolume L β A := div_nonneg ENNReal.toReal_nonneg hζ.le
  obtain ⟨-, -, -, hmean, -, -⟩ := attachment_normalization_of_inputs.{0}
    (fun _ _ _ J hJ f _ hb => merger_generator_deriv J hJ f hb)
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL hβ
  let F := fun A => normalizedVolume L β A * (finLift (attachRate L β 1) A - 1) ^ 2
  have H : volumeBiased L β (fun A => ENNReal.ofReal (F A)) ≤
      ENNReal.ofReal (48 * entryR L) * eta1 L β +
        ENNReal.ofReal (16 * entryJ L ^ 3) * ENNReal.ofReal 2 := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right (biased_exp hβ hV) _))
    unfold eta1
    apply Auxiliary2967.vb_linear_bound hβ _ _ _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    intro A hA
    dsimp only [F]
    rw [finLift_coe, finLift_coe, hmean]
    have hd : 0 ≤ attachRate L β 1 A := by
      have hg : 0 < flowG L β := by linarith
      unfold attachRate
      positivity
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 48 * entryR L),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * entryJ L ^ 3),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (split_at_log hj rfl hR (hZ _) hd (rate_bound hL hβ hG A hA))
  rw [Auxiliary49.volumeBiasedReal_eq_toReal hβ F (fun A => mul_nonneg (hZ A) (sq_nonneg _))]
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hη.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) H
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hη.ne)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by norm_num)] at h
  linarith only [h]

private theorem collect_bounds {a b : ℝ≥0∞} {K C j R v w e : ℝ}
    (hK : 0 < K) (hC : K + 48 ≤ C) (hj : 0 < j) (hjR : j ≤ R)
    (ha : a ≤ ENNReal.ofReal (K * j ^ 2))
    (hb : b ≤ ENNReal.ofReal (K * j ^ 2 * R ^ 2))
    (hv : v ≤ e) (he : e ≤ 48 * R * a.toReal + 32 * j ^ 3)
    (hw : w ≤ Real.sqrt (a.toReal * b.toReal)) :
    e ≤ C * R * a.toReal + C * j ^ 3 ∧
    C * R * a.toReal + C * j ^ 3 ≤ C ^ 2 * j ^ 2 * R ∧
    Real.sqrt (a.toReal * b.toReal) ≤ C * j ^ 2 * R ∧
    v + w ≤ C ^ 3 * j ^ 2 * R := by
  have hR := hj.trans_le hjR
  have hc : 0 < C := by linarith
  have hkc : K ≤ C := by linarith
  have ha' : a.toReal ≤ K * j ^ 2 := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ K * j ^ 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
  have hb' : b.toReal ≤ K * j ^ 2 * R ^ 2 := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ K * j ^ 2 * R ^ 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have e' : e ≤ C * R * a.toReal + C * j ^ 3 := by
    apply he.trans
    gcongr <;> linarith
  have e'' : C * R * a.toReal + C * j ^ 3 ≤ C ^ 2 * j ^ 2 * R := by
    calc
      _ = C * R * a.toReal + C * j ^ 2 * j := by ring
      _ ≤ C * R * (K * j ^ 2) + C * j ^ 2 * R := by gcongr
      _ = C * (K + 1) * j ^ 2 * R := by ring
      _ ≤ C * C * j ^ 2 * R := by gcongr; linarith
      _ = _ := by ring
  have s : Real.sqrt (a.toReal * b.toReal) ≤ C * j ^ 2 * R := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ K * j ^ 2 * (K * j ^ 2 * R ^ 2) := by gcongr
      _ = (K * j ^ 2 * R) ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine ⟨e', e'', s, ?_⟩
  calc
    _ ≤ C ^ 2 * j ^ 2 * R + C * j ^ 2 * R :=
      add_le_add (hv.trans (e'.trans e'')) (hw.trans s)
    _ = (C ^ 2 + C) * j ^ 2 * R := by ring
    _ ≤ _ := by
      have h2 : 2 ≤ C := by linarith
      have h3 : C ^ 2 + C ≤ C ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg C)]
      gcongr

end Auxiliary600

open Auxiliary600

/-- The intermediate bounds in the proof use the volume-biased Z(D₁-1)² expectation and Cauchy–Schwarz
for the covariance. -/
theorem entry_centered_second_bias_variance_and_covariance_of_inputs
    (h_entry_coarse_early_regime :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)))
    (h_entry_stopped_volume_and_spatial_moments :
    ∃ εmax C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧ 0 < c ∧
    ∀ m k : ℕ, ∃ Cmk > (0 : ℝ),
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
      flowTime L β ≤ T →
      let j := entryJ L
      let scale := entryQJ L * chiReal L β
      let μ := normalizedTwoPoint L β
      let Z := normalizedVolume L β
      let N4 (b : ℝ) := twoPointMoment L b.toNNReal 4 / (entryQJ L * chiReal L b) ^ 2
      let U (i : Fin 6) (n : ℕ) (b : ℝ) :=
        (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * normalizedTwoPoint L b.toNNReal z) /
          ((2 * n).factorial * (entryQJ L * chiReal L b) ^ n)
      let Ji (i : Fin 6) (n : ℕ) :=
        (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) /
          ((2 * n).factorial * scale ^ n)
      let spatial := finLift fun A : Finset (Fin 6 → ℤ) =>
        ((A.card : ℝ) ^ 2 * corrLength L β ^ (2 * m))⁻¹ *
          ∑ x ∈ A, ∑ y ∈ A, ‖latticeEuclid (x - y)‖ ^ (2 * m)
      0 < j ∧ 0 < scale ∧ 0 < zetaReal L β ∧ 0 < corrLength L β ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * μ z) ∧
      twoPointMoment L β 4 ≤ C * scale ^ 2 ∧
      DifferentiableWithinAt ℝ N4 (Set.Ici 0) β ∧
      timeDeriv L N4 β + (3 - 2 / flowG L β) * N4 β ≤ C ∧
      (∀ i : Fin 6,
        Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * m) * μ z) ∧
        U i m β ≤ Cmk ∧
        (1 ≤ m →
          U i m 0 = 0 ∧
          (∀ n ≤ m, Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * μ z) ∧
            Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) ∧ Ji i n ≤ C ^ n) ∧
          DifferentiableWithinAt ℝ (U i m) (Set.Ici 0) β ∧
          timeDeriv L (U i m) β + ((m : ℝ) + 1 - 2 / flowG L β) * U i m β ≤
            (flowG L β)⁻¹ * ∑ h ∈ Finset.range m, ∑ l ∈ Finset.range m,
              if h + l ≤ m then Ji i (m - h - l) * U i h β * U i l β else 0)) ∧
      (∑' z, ENNReal.ofReal (Real.exp (c * ‖latticeEuclid z‖ / Real.sqrt scale) * μ z)) ≤
        ENNReal.ofReal C ∧
      volumeBiased L β (fun A => ENNReal.ofReal (Real.exp (c * Z A))) ≤ ENNReal.ofReal C ∧
      (1 ≤ k → volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmk) ∧
      volumeBiased L β (fun A => ENNReal.ofReal (Z A ^ k * spatial A)) ≤ ENNReal.ofReal Cmk) :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let D₁ := finLift (attachRate L β 1)
      let D₂ := finLift (attachRate L β 2)
      let Z := normalizedVolume L β
      let var := secondBiasedVar L β (attachRate L β 1)
      let cov := vbCov L β (attachRate L β 1) (attachRate L β 2)
      let EZ := volumeBiasedReal L β (fun A => Z A * (D₁ A - 1) ^ 2)
      let j := entryJ L
      let R := entryR L
      eta1 L β < ⊤ ∧ eta2 L β < ⊤ ∧
      volumeMoment L β 2 < ⊤ ∧ 0 < zetaReal L β ∧
      Integrable (fun p => Z p.1 * (D₁ p.1 - 1) ^ 2) (rootedLaw L β) ∧
      Integrable (fun p => (D₁ p.1 - volumeBiasedReal L β D₁) *
        (D₂ p.1 - volumeBiasedReal L β D₂)) (rootedLaw L β) ∧
      var ≤ EZ ∧ EZ ≤ C * R * (eta1 L β).toReal + C * j ^ 3 ∧
      C * R * (eta1 L β).toReal + C * j ^ 3 ≤ C ^ 2 * j ^ 2 * R ∧
      |cov| ≤ Real.sqrt ((eta1 L β).toReal * (eta2 L β).toReal) ∧
      Real.sqrt ((eta1 L β).toReal * (eta2 L β).toReal) ≤ C * j ^ 2 * R ∧
      var + |cov| ≤ C ^ 3 * j ^ 2 * R := by
  obtain ⟨B, K, _, hB, hK, -, L₀, hL₀, coarse, near, -⟩ := h_entry_coarse_early_regime
  obtain ⟨ε, _, _, hε, hε', -⟩ := h_entry_stopped_volume_and_spatial_moments
  obtain ⟨N, hN, close⟩ := near ε hε
  refine ⟨B, K + 48, hB, by positivity, N, hL₀.trans hN, ?_⟩
  intro L hL β hβ ht ht'
  have hL₁ := hL₀.trans (hN.trans hL)
  have hnear := close L hL β hβ ht ht'
  have hG : 1 / 2 ≤ flowG L β := by
    linarith only [hnear, hε', neg_le_abs (flowG L β - 1), abs_nonneg (flowV L β - 1),
      abs_nonneg (flowS L β / entryQJ L - 1)]
  have hV : 1 / 2 ≤ flowV L β := by
    linarith only [hnear, hε', abs_nonneg (flowG L β - 1), neg_le_abs (flowV L β - 1),
      abs_nonneg (flowS L β / entryQJ L - 1)]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hη, hη₂, -⟩ :=
    (coarse L (hN.trans hL)).2.2.2 β hβ ht ht'
  obtain ⟨_, -, variance⟩ := entry_coarse_volume_variance_terms (1 / 2) (by norm_num)
  obtain ⟨ha, hb, -, -, hi, hi', hv, -, -, -, hw⟩ :=
    variance L hL₁ β hβ hV (rate_bound hL₁ hβ hG)
  have hjR : entryJ L ≤ entryR L := by
    refine le_trans ?_ (one_le_entryR hL₁)
    exact inv_le_one_of_one_le₀ (by exact_mod_cast rangeCount_pos hL₁ : (1 : ℝ) ≤ rangeCount L)
  have hη₁ : eta1 L β ≤ ENNReal.ofReal (K * entryJ L ^ 2) :=
    (le_add_right le_rfl).trans hη
  obtain ⟨he, he', hs, hsum⟩ := collect_bounds hK le_rfl (entryJ_pos hL₁) hjR hη₁ hη₂
    hv (weighted_bound hL₁ hβ hG hV ha) hw
  have hζ := zero_lt_one.trans_le (one_le_zetaReal
    (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (β : ℝ) < criticalIntensity L))
  exact ⟨ha, hb, volumeMoment_lt_top hβ 2, hζ, hi, hi', hv, he, he', hw, hs, hsum⟩

end Z6
