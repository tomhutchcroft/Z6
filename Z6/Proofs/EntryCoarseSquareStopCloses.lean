module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Assembly.ChiDivergence
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.ChiBijection
import all Z6.Proofs.EntryCoarseBootstrapSetup
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.SquareDiagram
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.RootedTestRefinedTreeNormAux
import Z6.Bridge.Critical

/-!
# Closure of the coarse square stop

Fourier inversion and a product majorant at scale L√χ give the absolute square bound. Strict
improvement of the three stops then extends the good interval at any proposed earlier exit.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1050

private abbrev Torus := UnitAddTorus (Fin 6)
private abbrev Site := Fin 6 → ℤ
private abbrev Kernel := Site → ℝ≥0∞

private theorem transform_mul {f g : Kernel} (hf : ∑' z, f z ≠ ⊤) (hg : ∑' z, g z ≠ ⊤)
    (θ : Torus) :
    (∑' z, ((f ⋆ᵣ₊ g) z).toReal * mFourier z θ) =
      (∑' z, (f z).toReal * mFourier z θ) * (∑' z, (g z).toReal * mFourier z θ) := by
  have fin (k : Kernel) (hk : ∑' z, k z ≠ ⊤) (z : Site) : k z ≠ ⊤ :=
    ne_top_of_le_ne_top hk (le_tsum _ z)
  have hs (k : Kernel) (hk : ∑' z, k z ≠ ⊤) :
      Summable fun z => ‖((k z).toReal : ℂ)‖ :=
    Auxiliary214.summable_norm_ofReal (ENNReal.summable_toReal hk) fun _ => ENNReal.toReal_nonneg
  rw [Auxiliary22.mul_series _ _ (hs f hf) (hs g hg)]
  refine tsum_congr fun z => ?_
  simp only [Auxiliary523.conv_eq, ENNReal.tsum_toReal_eq
    (fun x => ENNReal.mul_ne_top (fin f hf x) (fin g hg (z - x))),
    ENNReal.toReal_mul, Complex.ofReal_tsum, Complex.ofReal_mul]

private theorem invert {k : Kernel} (hk : ∑' z, k z ≠ ⊤) {f : Torus → ℝ}
    (hf : Integrable f)
    (h : ∀ θ, ‖∑' z, (k z).toReal * mFourier z θ‖ ≤ f θ) :
    (⨆ z, k z) ≤ ENNReal.ofReal (∫ θ, f θ) := by
  refine iSup_le fun z => ?_
  have hn : 0 ≤ ∫ θ, f θ := integral_nonneg (fun θ => (norm_nonneg _).trans (h θ))
  rw [ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top hk (le_tsum _ z)) hn]
  let c := fun x => ((k x).toReal : ℂ)
  have hs : Summable fun x => ‖c x‖ :=
    Auxiliary214.summable_norm_ofReal (ENNReal.summable_toReal hk) fun _ => ENNReal.toReal_nonneg
  have hi := Auxiliary214.mFourierCoeff_hat c hs z
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at hi
  rw [show (k z).toReal = ‖c z‖ by
    simp [c, Real.norm_of_nonneg ENNReal.toReal_nonneg], ← hi]
  refine norm_integral_le_of_norm_le hf (Eventually.of_forall fun θ => ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Auxiliary269.norm_mFourier_le_one _ θ)).trans (h θ)

private theorem square_inversion {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) {A : ℝ}
    (Jhat : Torus → ℂ)
    (hJ : ∀ θ, Jhat θ = ∑' z, (interaction L z : ℂ) * mFourier z θ)
    (d : Torus → ℝ) (henv : ∀ θ, 0 < phi L β θ ∧
      phi L β θ ≤ A / (1 + chiReal L β * d θ)) :
    let χ := chiReal L β
    let f := fun θ => ‖Jhat θ‖ / (1 + χ * d θ) ^ 4
    Integrable f →
    (⨆ z, Auxiliary513.fourth L β z) ≤ ENNReal.ofReal (A ^ 4 * χ ^ 4 * ∫ θ, f θ) := by
  intro χ f hf
  have hχ : 0 < χ := chiReal_pos (by simpa using hb)
  let τ := twoPoint L β
  let J := fun z => ENNReal.ofReal (interaction L z)
  have ht : ∑' z, τ z ≠ ⊤ := by rw [tsum_twoPoint]; exact (susceptibility_lt_top hb).ne
  have hJ' : ∑' z, J z ≠ ⊤ := by rw [Auxiliary513.interaction_mass hL]; simp
  have h2 : ∑' z, (τ ⋆ᵣ₊ τ) z ≠ ⊤ := by
    rw [Auxiliary523.tsum_conv]; exact ENNReal.mul_ne_top ht ht
  have h4 : ∑' z, ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) z ≠ ⊤ := by
    rw [Auxiliary523.tsum_conv]; exact ENNReal.mul_ne_top h2 h2
  have hk : ∑' z, Auxiliary513.fourth L β z ≠ ⊤ := by
    unfold Auxiliary513.fourth
    rw [Auxiliary523.tsum_conv]; exact ENNReal.mul_ne_top hJ' h4
  rw [← integral_const_mul]
  refine invert hk (hf.const_mul _) fun θ => ?_
  have htθ : (∑' z, (τ z).toReal * mFourier z θ) = ((χ * phi L β θ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← phiHat_eq_ofReal_phi]
    unfold phiHat
    rw [← tsum_mul_left]
    refine tsum_congr fun z => ?_
    simp only [normalizedTwoPoint, Complex.ofReal_div, smul_eq_mul]
    rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hχ.ne')]
  have hjθ : (∑' z, (J z).toReal * mFourier z θ) = Jhat θ := by
    simp only [hJ, J, ENNReal.toReal_ofReal (Bridge.interaction_nonneg L _)]
  unfold Auxiliary513.fourth
  rw [transform_mul hJ' h4, transform_mul h2 h2, transform_mul ht ht, htθ, hjθ]
  obtain ⟨hp, hle⟩ := henv θ
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos hχ hp).le]
  calc
    _ = ‖Jhat θ‖ * χ ^ 4 * phi L β θ ^ 4 := by ring
    _ ≤ ‖Jhat θ‖ * χ ^ 4 * (A / (1 + χ * d θ)) ^ 4 := by gcongr
    _ = _ := by unfold f; rw [div_pow]; ring

private theorem profile_integral {ξ : ℝ} (hξ : 0 < ξ) :
    (∫ θ, Auxiliary344.profile ξ (-6) θ) ≤ 6 ^ 6 / ξ ^ 6 := by
  have hc := Auxiliary344.continuous_profile ξ (-6) hξ.le
  have hn := Auxiliary344.profile_nonneg ξ (-6) hξ.le
  have h := Auxiliary344.profile_norm ξ (-6) 1 hξ one_pos (by norm_num)
  rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hc.aestronglyMeasurable,
    lintegral_congr (fun θ => Real.eNorm_eq_ofReal (hn θ)),
    ← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport
      (.of_compactSpace _)) (Eventually.of_forall hn)] at h
  have h6 (x : ℝ) : x ^ (6 : ℝ) = x ^ (6 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 6
  simp only [div_one, one_mul, show (2 : ℝ) / ((2 - -6) / 6 - 1) = 6 by norm_num,
    Real.rpow_neg hξ.le, h6, ← div_eq_mul_inv] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private theorem profile_scale {L : ℕ} (hL : 1 ≤ L) {χ : ℝ} (hχ : 0 < χ) :
    χ ^ 4 * (∫ θ, Auxiliary344.profile (L * Real.sqrt χ) (-6) θ) ≤
      (6 ^ 6 * 729) * entryJ L * χ := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0 : ℝ) < L := by linarith
  have hd : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hcnt : (rangeCount L : ℝ) ≤ 729 * (L : ℝ) ^ 6 := by
    rw [rangeCount_cast]
    calc
      _ ≤ (2 * (L : ℝ) + 1) ^ 6 := sub_le_self _ zero_le_one
      _ ≤ (3 * (L : ℝ)) ^ 6 := by gcongr; linarith
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left (profile_integral (ξ := L * Real.sqrt χ)
    (by positivity)) (by positivity : 0 ≤ χ ^ 4)).trans ?_
  rw [mul_pow, show Real.sqrt χ ^ 6 = χ ^ 3 by
    rw [show 6 = 2 * 3 by decide, pow_mul, Real.sq_sqrt hχ.le], entryJ]
  field_simp
  linarith only [hcnt]

/-- Use the scaled profile inside the walk ball and the gap outside it. -/
private theorem pointwise {χ m d u ξ : ℝ} {θ : Torus} (hχ : 0 < χ)
    (hm : 0 < m) (hm1 : m ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hξ : 0 < ξ)
    (h : m * (torusFreqNorm θ * ξ) ^ 2 ≤ χ * d ∨ m ≤ d) :
    χ ^ 4 * (u / (1 + χ * d) ^ 4) ≤
      (2 / m) ^ 4 * (χ ^ 4 * Auxiliary344.profile ξ (-6) θ + u) := by
  have hp := Auxiliary344.profile_nonneg ξ (-6) hξ.le θ
  have hrad : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
  rcases h with h | h
  · have hd : 0 < 1 + χ * d := by linarith [mul_nonneg hm.le (sq_nonneg (torusFreqNorm θ * ξ))]
    have hratio : 1 / (1 + χ * d) ≤ 2 / m / (1 + torusFreqNorm θ * ξ) ^ 2 := by
      field_simp
      nlinarith only [mul_nonneg hm.le (sq_nonneg (1 - torusFreqNorm θ * ξ)), hm1, h]
    have hr := Auxiliary344.radial_le_profile ξ (-6) hξ.le (by norm_num) θ
    rw [show (-2 : ℝ) + -6 = -((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast] at hr
    calc
      _ ≤ χ ^ 4 * (1 / (1 + χ * d)) ^ 4 := by rw [div_pow, one_pow]; gcongr
      _ ≤ χ ^ 4 * (2 / m / (1 + torusFreqNorm θ * ξ) ^ 2) ^ 4 := by gcongr
      _ = (2 / m) ^ 4 * (χ ^ 4 * ((1 + torusFreqNorm θ * ξ) ^ 8)⁻¹) := by
        rw [div_pow, ← pow_mul]; ring
      _ ≤ _ := by gcongr; exact le_add_of_le_of_nonneg (by gcongr) hu
  · have hd := hm.trans_le h
    have hr : χ / (1 + χ * d) ≤ 2 / m := by
      field_simp
      nlinarith
    calc
      _ = (χ / (1 + χ * d)) ^ 4 * u := by rw [div_pow]; ring
      _ ≤ (2 / m) ^ 4 * u := by gcongr
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

private theorem square_integral {L : ℕ} (hL : 1 ≤ L) {χ m A B C : ℝ}
    (hχ : 0 < χ) (hm : 0 < m) (hm1 : m ≤ 1)
    (hC₁ : A ^ 4 * (2 / m) ^ 4 * (6 ^ 6 * 729) ≤ C)
    (hC₂ : A ^ 4 * (2 / m) ^ 4 * B ≤ C)
    {J : Torus → ℂ} (hJ : Continuous J) (hn : ∀ θ, ‖J θ‖ ≤ 1)
    (hi : Integrable (fun θ => ‖J θ‖))
    (hb : (∫ θ, ‖J θ‖) ≤ B * entryJ L * entryR L ^ 6)
    (d : Torus → ℝ) (hd : Continuous d) (hd0 : ∀ θ, 0 ≤ d θ)
    (hgap : ∀ θ, m * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d θ ∨ m ≤ d θ) :
    let f := fun θ => ‖J θ‖ / (1 + χ * d θ) ^ 4
    Integrable f ∧ A ^ 4 * χ ^ 4 * (∫ θ, f θ) ≤
      C * entryJ L * χ + C * entryJ L * entryR L ^ 6 := by
  intro f
  let ξ := L * Real.sqrt χ
  have hl : 0 < L := hL
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hj := entryJ_pos hL
  have hf : Integrable f := by
    have hc : Continuous f := hJ.norm.div
      ((continuous_const.add (continuous_const.mul hd)).pow 4) fun θ =>
        pow_ne_zero _ (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hχ.le (hd0 θ))))
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp := (Auxiliary344.continuous_profile ξ (-6) hξ.le).integrable_of_hasCompactSupport
    (μ := volume) (.of_compactSpace _)
  have hbound : (∫ θ, χ ^ 4 * f θ) ≤
      ∫ θ, (2 / m) ^ 4 * (χ ^ 4 * Auxiliary344.profile ξ (-6) θ + ‖J θ‖) := by
    refine integral_mono (hf.const_mul _) (((hp.const_mul _).add hi).const_mul _) fun θ =>
      pointwise hχ hm hm1 (norm_nonneg _) (hn θ) hξ ?_
    refine (hgap θ).imp_left fun h => ?_
    unfold ξ
    rw [mul_pow, mul_pow, Real.sq_sqrt hχ.le]
    convert mul_le_mul_of_nonneg_left h hχ.le using 1
    ring
  rw [integral_const_mul, integral_const_mul, integral_add (hp.const_mul _) hi,
    integral_const_mul] at hbound
  refine ⟨hf, ?_⟩
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ A ^ 4)).trans ?_
  rw [← mul_assoc, mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (profile_scale hL hχ) (by positivity :
      0 ≤ A ^ 4 * (2 / m) ^ 4)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    gcongr
  · refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ A ^ 4 * (2 / m) ^ 4)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    gcongr

private theorem eventually_entry {D : ℝ} (hD : 0 < D) :
    ∀ᶠ L in atTop,
      let e := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      (1 / 2 : ℝ≥0) ≤ e ∧ entryR L ^ 6 ≤ D⁻¹ * (1 - (e : ℝ))⁻¹ := by
  have ht : Tendsto (fun x : ℝ => x ^ (1 / 600 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1 / 600 : ℝ) ≠ 0)] using
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 600)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have hs := ((ht.sub (tendsto_log_mul_rpow_nhdsGT_zero
    (by norm_num : (0 : ℝ) < 1 / 600))).comp Auxiliary521.tendsto_entryJ).pow 6
  rw [sub_zero, zero_pow (by decide)] at hs
  filter_upwards [eventually_ge_atTop 1, hs.eventually (ge_mem_nhds (inv_pos.mpr hD)),
    Auxiliary521.tendsto_entryJ_rpow.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with L hL hsmall hhalf
  have hj := entryJ_pos hL
  change entryJ L ^ (1 / 100 : ℝ) ≤ 1 / 2 at hhalf
  intro e
  have he : (e : ℝ) = 1 - entryJ L ^ (1 / 100 : ℝ) := Real.coe_toNNReal _ (by linarith)
  constructor
  · rw [← NNReal.coe_le_coe, he]; push_cast; linarith
  · rw [he, sub_sub_cancel, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hj _)]
    refine le_trans (le_of_eq ?_) hsmall
    rw [entryR, Real.log_inv, show (1 / 100 : ℝ) = 1 / 600 * (↑(6 : ℕ) : ℝ) by norm_num,
      Real.rpow_mul_natCast hj.le]
    simp only [Function.comp_apply]
    ring

private theorem time_mono {L : ℕ}
    (hm : StrictMonoOn (chiReal L) {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L}) :
    StrictMonoOn (fun b : ℝ≥0 => flowTime L b) {b : ℝ≥0 | (b : ℝ≥0∞) < criticalIntensity L} := by
  intro a ha b hb hab
  have ha' : ENNReal.ofReal (a : ℝ) < criticalIntensity L := by
    rw [ENNReal.ofReal_coe_nnreal]; exact ha
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
    rw [ENNReal.ofReal_coe_nnreal]; exact hb
  exact Real.log_lt_log (chiReal_pos ha') (hm ⟨a.2, ha'⟩ ⟨b.2, hb'⟩ hab)

private theorem close_exit {L : ℕ} {te s : ℝ} {good : ℝ≥0 → Prop}
    (hm : StrictMonoOn (fun b : ℝ≥0 => flowTime L b)
      {b : ℝ≥0 | (b : ℝ≥0∞) < criticalIntensity L})
    (hsurj : flowTime L '' {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} = Ici 0)
    (hte : 0 < te) :
    let X := {t | te ≤ t ∧ t ≤ s ∧
      ∃ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L ∧ flowTime L b = t ∧ ¬ good b}
    let T := sInf (insert s X)
    te < T → T ≤ s →
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L b →
      flowTime L b ≤ T → good b) →
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → flowTime L b = T →
      ∀ᶠ x in 𝓝 b, good x) → T = s := by
  intro X T ht hTs hgood hopen
  refine hTs.eq_or_lt.resolve_right fun hlt => ?_
  obtain ⟨b, ⟨hb₀, hb⟩, hbt⟩ := show T ∈ flowTime L ''
      {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} from
    hsurj.symm ▸ (show T ∈ Ici (0 : ℝ) from (hte.trans ht).le)
  let a := b.toNNReal
  have ha : (a : ℝ≥0∞) < criticalIntensity L := hb
  have hat : flowTime L a = T := by rwa [show (a : ℝ) = b from Real.coe_toNNReal _ hb₀]
  have hsub : ∀ᶠ x : ℝ≥0 in 𝓝 a, (x : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.continuous_coe.tendsto a).eventually (gt_mem_nhds ha)
  obtain ⟨y, hy, hI⟩ := exists_Ico_subset_of_mem_nhds ((hopen a ha hat).and hsub) (exists_gt a)
  obtain ⟨z, hz, hzy⟩ := exists_between hy
  have hz' := (hI ⟨hz.le, hzy⟩).2
  have hl : min s (flowTime L z) ∈ lowerBounds (insert s X) := by
    rintro t (rfl | ⟨ht', -, x, hx, rfl, hbad⟩)
    · exact min_le_left _ _
    have hax : a ≤ x := (hm.le_iff_le ha hx).mp (hat.le.trans
      (le_of_not_ge fun h => hbad (hgood x hx ht' h)))
    have hzx : z ≤ x := le_of_not_gt fun h => hbad (hI ⟨hax, h.trans hzy⟩).1
    exact (min_le_right _ _).trans (hm.monotoneOn hz' hx hzx)
  exact (lt_min hlt (hat.symm.trans_lt (hm ha hz' hz))).not_ge
    (le_csInf (insert_nonempty _ _) hl)

end Auxiliary1050

open Auxiliary1050 in
/-- The absolute Fourier bound precedes the choice Cstar > 2C. The exit time is the infimum with s₀
adjoined. -/
theorem entry_coarse_square_stop_closes_of_inputs
    (h_entry_stopped_fourier_envelope_from_logistic :
    ∃ εmax ρ C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < ρ ∧ 0 < C ∧ 0 < c ∧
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
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let E (b : ℝ≥0) :=
        let τ := twoPoint L b
        let τ2 := τ ⋆ᵣ₊ τ
        let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z
        let U := stop₃ b / susceptibility L b
        (flowG L b)⁻¹ - 1 + (H + 2 * U).toReal / flowG L b
      let βstar : ℝ≥0 := 1 / 2
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → βstar ≤ β → flowTime L β ≤ T →
        ∀ θ,
          let reciprocal (b : ℝ) := (phi L b.toNNReal θ)⁻¹
          0 < phi L β θ ∧ 0 ≤ d θ ∧ phi L β θ ≤ C / (1 + chiReal L β * d θ) ∧
          DifferentiableWithinAt ℝ reciprocal (Set.Ici 0) β ∧
          (1 - E β) * reciprocal β - 1 ≤ timeDeriv L reciprocal β ∧
          (∀ b ∈ Set.Icc βstar β,
            (if ρ ≤ chiReal L βstar * d θ then b = βstar else
              chiReal L b * d θ = ρ ∧ ∀ a ∈ Set.Ico βstar b, chiReal L a * d θ < ρ) →
            let pull (a : ℝ) := E a.toNNReal * (flowG L a * chiReal L a)
            let A := ∫ a in (b : ℝ)..(β : ℝ), pull a
            let z (a : ℝ≥0) := (phi L a θ)⁻¹
            IntervalIntegrable pull volume (b : ℝ) (β : ℝ) ∧
            c * ρ ≤ z b - Real.exp A ∧
            Real.exp (flowTime L β - flowTime L b - A) * (z b - Real.exp A) ≤ z β))
    (h_entry_walk_heat_kernel :
    ∃ C c radius : ℝ, 0 < C ∧ 0 < c ∧ 0 < radius ∧
      ∀ L : ℕ, 1 ≤ L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
        let Jpow (n : ℕ) := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
        let Jhat (θ : UnitAddTorus (Fin 6)) := ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d θ := 1 - (Jhat θ).re
        (∀ n : ℕ, 1 ≤ n → (⨆ z, Jpow n z) ≤
          ENNReal.ofReal (C * entryJ L / (n : ℝ) ^ 3)) ∧
        Integrable (fun θ => ‖Jhat θ‖) volume ∧
        (∫ θ, ‖Jhat θ‖) ≤ C * entryJ L * entryR L ^ 6 ∧
        (∀ θ, torusFreqNorm θ ≤ radius / L →
          c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d θ ∧
          d θ ≤ C * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) ∧
        (∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ d θ))
    (h_entry_walk_initial_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      ∀ β : ℝ≥0, β ≤ βe →
        let χ := chiReal L β
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
        let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let logBound := C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))
        (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
        DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
        1 - (β : ℝ) ≤ χ⁻¹ ∧ χ⁻¹ ≤ 1 - (β : ℝ) + C * entryJ L ∧
        C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
        0 ≤ 1 - flowG L β ∧ K3 0 < ⊤ ∧ 1 - flowG L β ≤ (K3 0).toReal ∧
        (⨆ z, K3 z) ≤ ENNReal.ofReal logBound ∧
        (⨆ z, K4 z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2)
    (h_entry_stopped_drift_decay_and_stop_improvement :
    ∃ εmax C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧ 0 < c ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ Cearly K₁ K₂ : ℝ, 0 < Cearly ∧ 0 < K₁ ∧ K₁ < K₂ ∧
    ∀ tolerance > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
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
      let R := entryR L
      let drift (b : ℝ) := (|gRate L b| + |vRate L b| + |uRate L b|) * (flowG L b * chiReal L b)
      IntervalIntegrable drift volume (βe : ℝ) (β : ℝ) ∧
      (∫ b in (βe : ℝ)..(β : ℝ), drift b) ≤ tolerance ∧
      stop₁ β < ε₀ ∧ stop₂ β < ε₀ ∧
      |vRate L β| + |uRate L β| ≤
        C * Real.exp (-c * (flowTime L β - te)) * j ^ (1 / 100 : ℝ) + Cearly * j * R ∧
      (te + K₁ * R ≤ flowTime L β →
        let χ := chiReal L β
        let G := flowG L β
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let FV := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - 2 / 3 * vRate L β ^ 2
        let FS := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
        volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
        0 < G ∧ 0 < χ ∧ 0 < m₂ β ∧ 0 < s₂ β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β| + |FV| + |FS| ≤ C * j) ∧
      (te + K₂ * R ≤ flowTime L β → stop₂ β ≤ C * j))
    (h_entry_coarse_bootstrap_setup :
    ∃ εmax Cg Cmin : ℝ, 0 < εmax ∧ εmax ≤ 1 / 2 ∧ 0 < Cg ∧ 0 < Cmin ∧
    ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ εmax →
    ∀ Cstar : ℝ, Cmin ≤ Cstar →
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
      let exits : Set ℝ := { t | te ≤ t ∧ t ≤ entryS0 L ∧
        ∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = t ∧ ¬ good β }
      let T := sInf (insert (entryS0 L) exits)
      (βe : ℝ≥0∞) < criticalIntensity L ∧ 0 < te ∧ te < T ∧ T ≤ entryS0 L ∧
      0 < entryQJ L ∧ 0 < flowG L βe ∧ 0 < flowV L βe ∧ 0 < flowS L βe ∧
      stop₁ βe < ε₀ ∧ stop₂ βe < ε₀ ∧
      stop₃ βe < ENNReal.ofReal (Cstar * entryJ L * chiReal L βe) ∧
      DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe : ℝ) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) (βe : ℝ) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe : ℝ) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe : ℝ) ∧
      |gRate L βe| ≤ Cg * entryJ L ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L β → flowTime L β ≤ T → good β))
    (h_box_truncation : ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)))
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
    (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
      susceptibility L β ≤ ENNReal.ofReal C ∧
      (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
      (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
          ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
          ∂percolationMeasure L β) atTop (𝓝 0))) :
    ∃ εmax Cenv C : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < Cenv ∧ 0 < C ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 2 * C < Cstar →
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
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let exits : Set ℝ := {t | te ≤ t ∧ t ≤ entryS0 L ∧
        ∃ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L ∧ flowTime L b = t ∧ ¬ good b}
      let T := sInf (insert (entryS0 L) exits)
      T = entryS0 L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
        flowTime L β ≤ entryS0 L →
        let j := entryJ L
        let χ := chiReal L β
        let f (θ : UnitAddTorus (Fin 6)) := ‖Jhat θ‖ / (1 + χ * d θ) ^ 4
        Integrable f ∧
        stop₃ β ≤ ENNReal.ofReal (Cenv * χ ^ 4 * ∫ θ, f θ) ∧
        Cenv * χ ^ 4 * (∫ θ, f θ) ≤ C * j * χ + C * j * entryR L ^ 6 ∧
        stop₃ β < ENNReal.ofReal (Cstar * j * χ) := by
  obtain ⟨εf, _, A, _, hef, hef', -, hA, -, hfourier⟩ := h_entry_stopped_fourier_envelope_from_logistic
  obtain ⟨B, c, r, -, hc, -, hheat⟩ := h_entry_walk_heat_kernel
  obtain ⟨D, hD, hinit⟩ := h_entry_walk_initial_bounds
  obtain ⟨εd, _, _, hed, -, -, -, hdrift⟩ := h_entry_stopped_drift_decay_and_stop_improvement
  obtain ⟨εs, _, Cmin, hes, -, -, hmin, hsetup⟩ := h_entry_coarse_bootstrap_setup
  let m := min 1 c
  have hm : 0 < m := lt_min one_pos hc
  -- Both frequency estimates and the bootstrap threshold are independent of Cstar.
  let C := max Cmin (max (A ^ 4 * (2 / m) ^ 4 * (6 ^ 6 * 729)) (A ^ 4 * (2 / m) ^ 4 * B))
  have hC : 0 < C := hmin.trans_le (le_max_left _ _)
  refine ⟨min εf (min εd εs), A ^ 4, C, lt_min hef (lt_min hed hes),
    (min_le_left _ _).trans hef', pow_pos hA _, hC, ?_⟩
  intro ε₀ Cstar hε he hstar
  have hs : 0 < Cstar := (by positivity : 0 < 2 * C).trans hstar
  obtain ⟨hef₀, hes₀⟩ := le_min_iff.mp he
  obtain ⟨hed₀, hes₀⟩ := le_min_iff.mp hes₀
  obtain ⟨Lf, -, hf⟩ := hfourier ε₀ Cstar hε hef₀ hs
  obtain ⟨_, _, _, -, -, -, hd⟩ := hdrift ε₀ Cstar hε hed₀ hs
  obtain ⟨Ld, -, hd⟩ := hd 1 one_pos
  obtain ⟨Ls, -, hset⟩ := hsetup ε₀ hε hes₀ Cstar
    ((show Cmin ≤ C from le_max_left _ _).trans (by linarith))
  obtain ⟨Li, hi⟩ := eventually_atTop.1 (eventually_entry (zero_lt_one.trans_le hD))
  refine ⟨max 1 (max Lf (max Ld (max Ls Li))), le_max_left _ _, ?_⟩
  intro L hL βe te J K4 stop₁ stop₂ stop₃ good Jhat d exits T
  obtain ⟨hL, hLf, hLd, hLs, hLi⟩ : 1 ≤ L ∧ Lf ≤ L ∧ Ld ≤ L ∧ Ls ≤ L ∧ Li ≤ L := by
    simpa only [max_le_iff] using hL
  obtain ⟨heβ, hte, ht, hTs, -, -, -, -, -, -, -, -, -, -, -, -, hg⟩ := hset L hLs
  have hfour := hf L hLf T ht.le hTs hg
  have hdr := hd L hLd T ht.le hTs hg
  obtain ⟨hχmono, -, hsurj⟩ := chi_bijection_of_inputs @flowG_flowV_bounds
    h_box_truncation h_subcritical_uniform_integrability @chi_divergence hL
  have hmono := time_mono hχmono
  obtain ⟨hehalf, hR⟩ := hi L hLi
  have hχe : entryR L ^ 6 ≤ chiReal L βe :=
    hR.trans (hinit L hL βe le_rfl).2.2.2.2.2.1
  have hsquare (β : ℝ≥0) (hb : (β : ℝ≥0∞) < criticalIntensity L)
      (htb : te ≤ flowTime L β) (hbT : flowTime L β ≤ T) :
      let j := entryJ L
      let χ := chiReal L β
      let f (θ : UnitAddTorus (Fin 6)) := ‖Jhat θ‖ / (1 + χ * d θ) ^ 4
      Integrable f ∧
      stop₃ β ≤ ENNReal.ofReal (A ^ 4 * χ ^ 4 * ∫ θ, f θ) ∧
      A ^ 4 * χ ^ 4 * (∫ θ, f θ) ≤ C * j * χ + C * j * entryR L ^ 6 ∧
      stop₃ β < ENNReal.ofReal (Cstar * j * χ) := by
    intro j χ f
    have hj : 0 < j := entryJ_pos hL
    have hχ : 0 < χ := chiReal_pos (by simpa using hb)
    have heb : βe ≤ β := (hmono.le_iff_le heβ hb).mp htb
    have hχe₀ : 0 < chiReal L βe := chiReal_pos (by
      rw [ENNReal.ofReal_coe_nnreal]; exact heβ)
    have hRχ : entryR L ^ 6 ≤ χ := hχe.trans ((Real.log_le_log_iff hχe₀ hχ).mp htb)
    have henv := hfour β hb (hehalf.trans heb) hbT
    obtain ⟨-, hint, hmass, hlo, hhi⟩ := hheat L hL
    have hJ : Continuous Jhat := (Auxiliary269.fourier_facts _ (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L)).2.1
    have hgap (θ : Torus) : m * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d θ ∨ m ≤ d θ := by
      rcases le_total (torusFreqNorm θ) (r / L) with h | h
      · left
        refine le_trans ?_ (hlo θ h).1
        gcongr
        exact min_le_right _ _
      · exact Or.inr ((min_le_right _ _).trans (hhi θ h))
    obtain ⟨hfi, hbound⟩ := square_integral (A := A) (B := B) (C := C)
      hL hχ hm (min_le_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hJ (Auxiliary616.norm_Jhat_le_one hL)
      hint hmass d (continuous_const.sub (Complex.continuous_re.comp hJ)) (fun θ => (henv θ).2.1) hgap
    have hinv := square_inversion (A := A) hL hb Jhat (fun _ => rfl) d
      (fun θ => ⟨(henv θ).1, (henv θ).2.2.1⟩) hfi
    refine ⟨hfi, hinv, hbound, hinv.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by positivity)).mpr (hbound.trans_lt ?_))⟩
    calc
      _ ≤ C * j * χ + C * j * χ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hRχ (by positivity))
      _ = 2 * C * j * χ := by ring
      _ < _ := by gcongr
  -- At the proposed exit all three inequalities persist in a neighborhood.
  have hclose : T = entryS0 L := by
    refine close_exit (good := good) hmono hsurj hte ht hTs hg ?_
    intro b hb hbt
    have htb : te ≤ flowTime L b := ht.le.trans hbt.ge
    have heb : βe ≤ b := (hmono.le_iff_le heβ hb).mp htb
    have hb₀ : 0 < b := (by norm_num : (0 : ℝ≥0) < 1 / 2).trans_le (hehalf.trans heb)
    obtain ⟨hχ, h₁, h₂⟩ := Auxiliary513.flow_cont hL hb₀ hb (flowG_flowV_bounds hL hb).1
    have h₃ := Auxiliary513.fourth_cont hL hb hχ
    have hr : ContinuousAt (fun x : ℝ≥0 => ENNReal.ofReal (Cstar * entryJ L * chiReal L x)) b :=
      ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hχ)
    obtain ⟨-, -, hs₁, hs₂, -⟩ := hdr b hb htb hbt.le
    have hs₃ := (hsquare b hb htb hbt.le).2.2.2
    filter_upwards [h₁.eventually (gt_mem_nhds hs₁), h₂.eventually (gt_mem_nhds hs₂),
      h₃.eventually_lt hr hs₃] with x hx hy hz using ⟨hx.le, hy.le, hz.le⟩
  exact ⟨hclose, fun β hb htb hbs => hsquare β hb htb (hbs.trans hclose.ge)⟩

end Z6
