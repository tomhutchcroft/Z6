module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Foundations.EntryParameters
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Clock thinned scalar transform and susceptibility

Conditional form: the thinning scale-and-mass bound (`clk:thinning#scale-and-mass`) and the
stopped scale consequences (`clk:stopped-consequences`) are premises.
-/

public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary723

/-- Algebraic core: the transform equals the error mass plus the inverse ratio. -/
theorem core {f₀ E r z lam C₁ K : ℝ} (hf : f₀ = E + r⁻¹) (hE0 : 0 ≤ E)
    (hE : E ≤ C₁ * lam) (hr : |r - 1 - z| ≤ K * lam) (hK : K * lam ≤ 1 / 2)
    (hz0 : 0 ≤ z) (hlam : 0 ≤ lam) (hK0 : 0 ≤ K) :
    |f₀ - (1 + z)⁻¹| ≤ (C₁ + 2 * K) * lam := by
  have hr1 := (abs_le.1 hr).1
  have hrpos : 1 / 2 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hz : 0 < 1 + z := by linarith
  have h1 : r⁻¹ - (1 + z)⁻¹ = (1 + z - r) / (r * (1 + z)) := by
    field_simp
  have h2 : |r⁻¹ - (1 + z)⁻¹| ≤ 2 * (K * lam) := by
    rw [h1, abs_div, abs_of_pos (mul_pos hr0 hz), div_le_iff₀ (mul_pos hr0 hz)]
    have : |1 + z - r| ≤ K * lam := by rw [abs_sub_comm]; convert hr using 2; ring
    have hd : 1 / 2 ≤ r * (1 + z) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hK0 hlam)]
  have h3 : f₀ - (1 + z)⁻¹ = E + (r⁻¹ - (1 + z)⁻¹) := by rw [hf]; ring
  rw [h3]
  calc |E + (r⁻¹ - (1 + z)⁻¹)| ≤ |E| + |r⁻¹ - (1 + z)⁻¹| := abs_add_le _ _
    _ ≤ C₁ * lam + 2 * (K * lam) := by rw [abs_of_nonneg hE0]; linarith
    _ = (C₁ + 2 * K) * lam := by ring

/-- Existence of the thinned intensity. -/
theorem exists_gamma {J : ℝ} (hJ : 0 < J) {β : ℝ≥0} (hβ : 0 < β) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) :
    ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ β ∧
      1 - Real.exp (-((γ : ℝ) * J)) = (1 - Real.exp (-((β : ℝ) * J))) * q := by
  have hβr : (0 : ℝ) < β := NNReal.coe_pos.2 hβ
  have he0 : 0 < Real.exp (-((β : ℝ) * J)) := Real.exp_pos _
  have he1 : Real.exp (-((β : ℝ) * J)) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  set P := (1 - Real.exp (-((β : ℝ) * J))) * q with hP
  have hP0 : 0 < P := mul_pos (by linarith) hq0
  have hPb : P ≤ 1 - Real.exp (-((β : ℝ) * J)) := by
    rw [hP]; nlinarith
  have hP1 : 0 < 1 - P := by linarith
  have hlt : 1 - P < 1 := by linarith
  set g := -Real.log (1 - P) / J with hg
  have hlog : Real.log (1 - P) < 0 := Real.log_neg hP1 hlt
  have hgpos : 0 < g := div_pos (by linarith) hJ
  have hgβ : g ≤ β := by
    rw [hg, div_le_iff₀ hJ]
    have : Real.log (Real.exp (-((β : ℝ) * J))) ≤ Real.log (1 - P) :=
      Real.log_le_log he0 (by linarith)
    rw [Real.log_exp] at this
    linarith
  refine ⟨⟨g, hgpos.le⟩, hgpos, hgβ, ?_⟩
  show 1 - Real.exp (-(g * J)) = P
  have : -(g * J) = Real.log (1 - P) := by rw [hg]; field_simp
  rw [this, Real.exp_log hP1]; ring

/-- The clock test lies in the unit interval. -/
theorem clockTest_mem {n z : ℝ} (hn : 1 ≤ n) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (N : ℕ) :
    0 ≤ clockTest n z N ∧ clockTest n z N ≤ 1 := by
  have hn0 : 0 < n := by linarith
  have h1 : z / n ≤ 1 := by rw [div_le_one hn0]; linarith
  have h0 : 0 ≤ z / n := div_nonneg hz0 hn0.le
  unfold clockTest
  simp only [RCLike.ofReal_real_eq_id, id]
  exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩

/-- The rooted cluster sum of the clock test integrates to the error mass plus the
susceptibility at the thinned intensity. -/
theorem integral_clock {L : ℕ} {β γ : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hγ : γ ≤ β) {n z : ℝ} (hn : 1 ≤ n) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hint : ∀ x : Site, IntegrableOn (fun ω => clockTest n z (pivotalDist ω 0 x))
      {ω | x ∈ cluster ω 0} (percolationMeasure L β))
    (hsum : Summable fun x : Site =>
      (∫ ω in {ω | x ∈ cluster ω 0}, clockTest n z (pivotalDist ω 0 x)
        ∂percolationMeasure L β) - (twoPoint L γ x).toReal) :
    Integrable (fun ω => ∑' x : cluster ω 0, clockTest n z (pivotalDist ω 0 x))
      (percolationMeasure L β) ∧
    ∫ ω, ∑' x : cluster ω 0, clockTest n z (pivotalDist ω 0 x) ∂percolationMeasure L β =
      (∑' x : Site, ((∫ ω in {ω | x ∈ cluster ω 0}, clockTest n z (pivotalDist ω 0 x)
        ∂percolationMeasure L β) - (twoPoint L γ x).toReal)) + chiReal L γ := by
  set μ := percolationMeasure L β with hμ
  let F : Site → (Bond → Bool) → ℝ := fun x =>
    {ω | x ∈ cluster ω 0}.indicator (fun ω => clockTest n z (pivotalDist ω 0 x))
  have hF0 : ∀ x ω, 0 ≤ F x ω := fun x ω => by
    simp only [F, Set.indicator_apply]
    split_ifs
    · exact (clockTest_mem hn hz0 hz1 _).1
    · exact le_rfl
  have hw : ∀ ω, ∑' x : cluster ω 0, clockTest n z (pivotalDist ω 0 x) = ∑' x, F x ω := by
    intro ω
    rw [tsum_subtype (cluster ω 0) (fun x => clockTest n z (pivotalDist ω 0 x))]
    refine tsum_congr fun x => ?_
    simp only [F, Set.indicator_apply, Set.mem_ofPred_eq]
  have Fint : ∀ x, Integrable (F x) μ := fun x =>
    (integrable_indicator_iff (measurableSet_mem_cluster x)).2 (hint x)
  have hFint : ∀ x, ∫ ω, F x ω ∂μ = ∫ ω in {ω | x ∈ cluster ω 0},
      clockTest n z (pivotalDist ω 0 x) ∂μ := fun x =>
    integral_indicator (measurableSet_mem_cluster x)
  have hγc : (γ : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hγ) hβ
  have hτ : Summable fun x : Site => (twoPoint L γ x).toReal := by
    apply ENNReal.summable_toReal
    rw [tsum_twoPoint]
    exact (susceptibility_lt_top hγc).ne
  have hτsum : ∑' x : Site, (twoPoint L γ x).toReal = chiReal L γ := by
    rw [chiReal_coe, ← tsum_twoPoint, ENNReal.tsum_toReal_eq (twoPoint_ne_top L γ)]
  have ha : Summable fun x : Site => ∫ ω, F x ω ∂μ := by
    have := hsum.add hτ
    refine this.congr fun x => ?_
    rw [hFint]; ring
  have hnorm : Summable fun x : Site => ∫ ω, ‖F x ω‖ ∂μ := by
    refine ha.congr fun x => ?_
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hF0 x ω)]
  have hHS := hasSum_integral_of_summable_integral_norm Fint hnorm
  have hwF : (fun ω => ∑' x : cluster ω 0, clockTest n z (pivotalDist ω 0 x)) =
      fun ω => ∑' x, F x ω := funext hw
  refine ⟨?_, ?_⟩
  · -- integrability through the extended-real sum
    let G : (Bond → Bool) → ℝ≥0∞ := fun ω => ∑' x, ENNReal.ofReal (F x ω)
    have hGm : AEMeasurable G μ :=
      AEMeasurable.tsum fun x => (Fint x).1.aemeasurable.ennreal_ofReal
    have hlin : ∫⁻ ω, G ω ∂μ ≠ ⊤ := by
      have : ∫⁻ ω, G ω ∂μ = ∑' x, ENNReal.ofReal (∫ ω, F x ω ∂μ) := by
        simp only [G]
        rw [lintegral_tsum fun x => (Fint x).1.aemeasurable.ennreal_ofReal]
        refine tsum_congr fun x => ?_
        rw [ofReal_integral_eq_lintegral_ofReal (Fint x) (Eventually.of_forall (hF0 x))]
      rw [this, ← ENNReal.ofReal_tsum_of_nonneg
        (fun x => integral_nonneg (hF0 x)) ha]
      exact ENNReal.ofReal_ne_top
    have hGw : (fun ω => ∑' x : cluster ω 0, clockTest n z (pivotalDist ω 0 x)) =
        fun ω => (G ω).toReal := by
      funext ω
      rw [hw ω]
      simp only [G]
      rw [ENNReal.tsum_toReal_eq (fun x => ENNReal.ofReal_ne_top)]
      exact tsum_congr fun x => (ENNReal.toReal_ofReal (hF0 x ω)).symm
    rw [hGw]
    exact integrable_toReal_of_lintegral_ne_top hGm hlin
  · rw [hwF, ← hHS.tsum_eq, ← hτsum, ← Summable.tsum_add hsum hτ]
    refine tsum_congr fun x => ?_
    rw [hFint]; ring

/-- Abstract bound on the ratio error. -/
theorem rbound {r z g₀ gS v₀ C₁ CA lam rc G χ n : ℝ} (hg0 : 0 ≤ g₀) (hgS0 : 0 ≤ gS)
    (hgsum : g₀ + gS ≤ C₁ * lam) (hv : v₀ ≤ Real.log (1 + 2 * z))
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hX : 0 < rc * G * χ)
    (hinv : n⁻¹ + (rc * G * χ)⁻¹ ≤ CA * lam) (hn : 0 < n)
    (hr : |r - 1 - z| ≤ 4 * g₀ * v₀ * z + z ^ 2 / (2 * rc * G * χ)) :
    |r - 1 - z| ≤ (8 * C₁ + CA) * lam := by
  have hg : g₀ ≤ C₁ * lam := by linarith
  have hv2 : v₀ ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (x := 1 + 2 * z) (by linarith)
    linarith
  have h1 : g₀ * v₀ ≤ g₀ * 2 := mul_le_mul_of_nonneg_left hv2 hg0
  have h2 : g₀ * v₀ * z ≤ g₀ * 2 * 1 := mul_le_mul h1 hz1 hz0 (by positivity)
  have hA : 4 * g₀ * v₀ * z ≤ 8 * (C₁ * lam) := by nlinarith
  have hXi : (rc * G * χ)⁻¹ ≤ CA * lam := by
    have : 0 ≤ n⁻¹ := inv_nonneg.2 hn.le
    linarith
  have hz2 : z ^ 2 ≤ 1 := by nlinarith
  have hB : z ^ 2 / (2 * rc * G * χ) ≤ CA * lam := by
    rw [show 2 * rc * G * χ = 2 * (rc * G * χ) by ring, div_le_iff₀ (by positivity)]
    have hmul : 1 ≤ rc * G * χ * (CA * lam) := (inv_le_iff_one_le_mul₀' hX).1 hXi
    nlinarith
  linarith

end Auxiliary723

/-- Conditional on the thinning scale-and-mass bound and the stopped scale consequences. -/
theorem clock_thinned_scalar_transform_and_susceptibility_of_inputs
    (h_thinned_connection_scale_and_error_mass : ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ z : ℝ, 0 ≤ z → z ≤ flowLambda L β ^ (-(1 / 10 : ℝ)) →
      ∀ γ : ℝ≥0, 0 < γ → γ ≤ β →
        let p (b : ℝ≥0) := 1 - Real.exp (-((b : ℝ) * entryJ L))
        let χ := chiReal L β
        let G := flowG L β
        let n := clockScale L β
        p γ = p β * (1 - z / n) →
        let t := flowTime L β
        let r := χ / chiReal L γ
        let v₀ := Real.log r
        let vStar := Real.log (1 + 4 * z)
        let test (x : Site) (ω : Bond → Bool) := clockTest n z (pivotalDist ω 0 x)
        let err (x : Site) :=
          (∫ ω in {ω | x ∈ cluster ω 0}, test x ω ∂percolationMeasure L β) -
            (twoPoint L γ x).toReal
        (∃ g₀ gS : ℝ, 0 ≤ g₀ ∧ 0 ≤ gS ∧ g₀ + gS ≤ C * flowLambda L β ∧
          (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
            flowTime L b ∈ Set.Icc (t - vStar) t →
            |gRate L b| ≤ g₀ ∧ |uRate L b| ≤ gS) ∧
          g₀ * v₀ ≤ 1 / 4 ∧ gS * v₀ ≤ 1 / 4 ∧
          |r - 1 - z| ≤ 4 * g₀ * v₀ * z +
            z ^ 2 / (2 * (rangeCount L : ℝ) * G * χ)) ∧
        (∃ intensity : ℝ → ℝ≥0, intensity t = β ∧ intensity (t - v₀) = γ ∧
          (∀ v ∈ Set.Icc (0 : ℝ) v₀, (intensity (t - v) : ℝ≥0∞) < criticalIntensity L ∧
            flowTime L (intensity (t - v)) = t - v) ∧
          (let f (v : ℝ) := Real.exp v * G / flowG L (intensity (t - v))
           IntervalIntegrable f volume 0 v₀ ∧
             G * χ * ((β : ℝ) - γ) = ∫ v in (0 : ℝ)..v₀, f v)) ∧
        0 ≤ v₀ ∧ v₀ ≤ Real.log (1 + 2 * z) ∧
        (∀ x : Site, IntegrableOn (test x) {ω | x ∈ cluster ω 0} (percolationMeasure L β) ∧
          0 ≤ err x) ∧
        Summable err ∧
        (∀ θ : UnitAddTorus (Fin 6), Summable (fun x => (err x : ℂ) * mFourier x θ) ∧
          ‖∑' x, (err x : ℂ) * mFourier x θ‖ ≤ ∑' x, err x) ∧
        (∑' x, err x) / χ ≤ C * flowLambda L β * z * min 1 (4 * z))
    (h_clock_stopped_scale_consequences : ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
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
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ z ∈ Set.Icc (0 : ℝ) 1,
          let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
          let w (ω : Bond → Bool) :=
            ∑' x : cluster ω 0, clockTest (clockScale L β) z (pivotalDist ω 0 x)
          let f₀ := (∫ ω, w ω ∂percolationMeasure L β) / chiReal L β
          z < clockScale L β ∧ 0 < chiReal L β ∧
          Integrable w (percolationMeasure L β) ∧
          |f₀ - (1 + z)⁻¹| ≤ C * flowLambda L β ∧
          ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ β ∧ p γ = p β * (1 - z / clockScale L β) ∧
            0 < chiReal L γ ∧
            |chiReal L β / chiReal L γ - (1 + z)| ≤ C * flowLambda L β   := by
  obtain ⟨C₁, hC₁, L₁, H1⟩ := h_thinned_connection_scale_and_error_mass δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨C₂, cₑ, hC₂, hcₑ, H2⟩ :=
    h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨CA, hCA, L₂, H2A⟩ := H2 1
  have hK3 : 0 < 8 * C₁ + CA := by positivity
  refine ⟨C₁ + 2 * (8 * C₁ + CA), by positivity,
    max (max L₁ L₂) (max 1 ⌈c₀⁻¹ * (2 * (8 * C₁ + CA) + 2)⌉₊), ?_⟩
  intro L hL T hEH hCSB β hβ hs hT z hz
  have hLa : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLb : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLc : 1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLd : ⌈c₀⁻¹ * (2 * (8 * C₁ + CA) + 2)⌉₊ ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨hz0, hz1⟩ := hz
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hβhalf, hlamJ⟩ := Auxiliary269.lambda_le_of_stopped hLc hEH hβ hs hT
  have hβ0 : (0 : ℝ) < β := by linarith
  have hlam0 : 0 < flowLambda L β := flowLambda_pos hLc hβ0 hβ'
  have hlamS : flowLambda L β ≤ 1 / (2 * (8 * C₁ + CA) + 2) := by
    refine hlamJ.trans ?_
    have hr : (L : ℝ) ≤ (rangeCount L : ℝ) := by
      exact_mod_cast (by have := two_mul_le_rangeCount L; omega : L ≤ rangeCount L)
    have hrpos : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hLc
    have hLr : c₀⁻¹ * (2 * (8 * C₁ + CA) + 2) ≤ (rangeCount L : ℝ) :=
      (Nat.le_ceil _).trans ((by exact_mod_cast hLd : (⌈c₀⁻¹ * (2 * (8 * C₁ + CA) + 2)⌉₊ : ℝ)
        ≤ L).trans hr)
    rw [entryJ, ← div_eq_mul_inv, div_le_div_iff₀ hrpos (by positivity)]
    nlinarith [hLr]
  have hlam1 : flowLambda L β ≤ 1 := by
    refine hlamS.trans ?_
    rw [div_le_one (by positivity)]; linarith
  have hK3l : (8 * C₁ + CA) * flowLambda L β ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hlamS hK3.le
    refine this.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2 := H2A L hLb T hEH hCSB β hβ hs hT
  dsimp only at h2
  obtain ⟨-, -, -, -, -, hn0, hDGχ, -, -, -, -, hinv⟩ := h2
  rw [Real.rpow_one] at hinv
  have hCAl : CA * flowLambda L β ≤ 1 / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith) hlam0.le) hK3l
  have hninv : (clockScale L β)⁻¹ ≤ CA * flowLambda L β := by
    have : 0 ≤ ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ := inv_nonneg.2 hDGχ.le
    linarith
  have hn1 : 1 < clockScale L β := by
    by_contra hcon
    replace hcon : clockScale L β ≤ 1 := not_lt.1 hcon
    have := one_le_inv₀ hn0 |>.2 hcon
    linarith
  have hχ0 : 0 < chiReal L β := chiReal_pos hβ'
  have hzlam : z ≤ flowLambda L β ^ (-(1 / 10 : ℝ)) :=
    hz1.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam0 hlam1 (by norm_num))
  -- the thinned intensity
  have hJ : 0 < entryJ L := by
    unfold entryJ
    have : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hLc
    positivity
  obtain ⟨γ, hγ0, hγβ, hpγ⟩ := Auxiliary723.exists_gamma hJ (β := β)
    (NNReal.coe_pos.1 hβ0) (q := 1 - z / clockScale L β)
    (by rw [sub_pos, div_lt_one hn0]; linarith)
    (by have : 0 ≤ z / clockScale L β := div_nonneg hz0 hn0.le
        linarith)
  have hγc : (γ : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hγβ) hβ
  have hγ' : ENNReal.ofReal (γ : ℝ) < criticalIntensity L := by simpa using hγc
  have hχγ : 0 < chiReal L γ := chiReal_pos hγ'
  have h1 := H1 L hLa T hEH hCSB β hβ hs hT z hz0 hzlam γ hγ0 hγβ
  dsimp only at h1
  obtain ⟨⟨g₀, gS, hg0, hgS0, hgsum, -, -, -, hr⟩, -, -, hvle, hx, hS, -, hbound⟩ := h1 hpγ
  obtain ⟨hWint, hWeq⟩ := Auxiliary723.integral_clock hβ hγβ hn1.le hz0 hz1 (fun x => (hx x).1) hS
  intro p w f₀
  have hf₀ : f₀ = (∑' x : Site, ((∫ ω in {ω | x ∈ cluster ω 0},
        clockTest (clockScale L β) z (pivotalDist ω 0 x) ∂percolationMeasure L β) -
        (twoPoint L γ x).toReal)) / chiReal L β + (chiReal L β / chiReal L γ)⁻¹ := by
    show (∫ ω, w ω ∂percolationMeasure L β) / chiReal L β = _
    rw [show (∫ ω, w ω ∂percolationMeasure L β) = _ from hWeq, add_div, inv_div]
  have hE : (∑' x : Site, ((∫ ω in {ω | x ∈ cluster ω 0},
        clockTest (clockScale L β) z (pivotalDist ω 0 x) ∂percolationMeasure L β) -
        (twoPoint L γ x).toReal)) / chiReal L β ≤ C₁ * flowLambda L β := by
    refine hbound.trans ?_
    have hm : min 1 (4 * z) ≤ 1 := min_le_left _ _
    have hm0 : 0 ≤ min 1 (4 * z) := le_min zero_le_one (by linarith)
    have : z * min 1 (4 * z) ≤ 1 := by nlinarith
    have hCl : 0 ≤ C₁ * flowLambda L β := by positivity
    calc C₁ * flowLambda L β * z * min 1 (4 * z)
        = (C₁ * flowLambda L β) * (z * min 1 (4 * z)) := by ring
      _ ≤ (C₁ * flowLambda L β) * 1 := mul_le_mul_of_nonneg_left this hCl
      _ = _ := mul_one _
  have hE0 : 0 ≤ (∑' x : Site, ((∫ ω in {ω | x ∈ cluster ω 0},
        clockTest (clockScale L β) z (pivotalDist ω 0 x) ∂percolationMeasure L β) -
        (twoPoint L γ x).toReal)) / chiReal L β :=
    div_nonneg (tsum_nonneg fun x => (hx x).2) hχ0.le
  have hrr : |chiReal L β / chiReal L γ - 1 - z| ≤ (8 * C₁ + CA) * flowLambda L β := by
    exact Auxiliary723.rbound hg0 hgS0 hgsum hvle hz0 hz1 hDGχ hinv hn0 hr
  have hfin : |f₀ - (1 + z)⁻¹| ≤ (C₁ + 2 * (8 * C₁ + CA)) * flowLambda L β :=
    Auxiliary723.core hf₀ hE0 hE hrr hK3l hz0 hlam0.le hK3.le
  refine ⟨hz1.trans_lt hn1, hχ0, hWint, hfin, γ, hγ0, hγβ, hpγ, hχγ, ?_⟩
  have : |chiReal L β / chiReal L γ - (1 + z)| ≤ (8 * C₁ + CA) * flowLambda L β := by
    rw [show chiReal L β / chiReal L γ - (1 + z) = chiReal L β / chiReal L γ - 1 - z by ring]
    exact hrr
  refine this.trans ?_
  have : 0 ≤ C₁ * flowLambda L β := by positivity
  nlinarith

end Z6

end
