module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Proofs.ClockFilteredHMassViaClosureDSAux
import Z6.Proofs.ClockFilterRadialProductIdentities
import Z6.Proofs.ClockRadialProfilePushforwardIntegral

/-!
# Closure bookkeeping for the filtered scalar H mass

clk:filtered-moments#scalar-mass

`nuMeasure L β q` is the law of the clock of the tested seed piece (the third piece of the ordered
pivotal chain, finite-cut gap `2`) under the closure, after cutting the seed `q` times. The
filtered clock of the closure is the integral of the filtered remainder clock against it, and the
filtered model is computed from the radial identities.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Nat

namespace Z6

namespace Auxiliary2575

/-- The closing weight of the closure kernel (the `weight` of `clockClosureMeasure`). -/
noncomputable def closureWeight (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site) : ℝ≥0∞ :=
  ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
    ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
      ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x}, ((clusterOff F ω x).encard : ℝ≥0∞) ^ 2
        ∂percolationMeasure L β

/-- The closure law of the clock of the tested seed piece after `q` cuts. -/
noncomputable def nuMeasure (L : ℕ) (β : ℝ≥0) (q : ℕ) : Measure ℕ :=
  Measure.sum fun F : Finset Site => ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset,
    ∑ b ∈ F, ∑ c ∈ F, Measure.sum fun N : ℕ =>
      (F18.seedClockMass L β F E b c N *
          (closureWeight L β F b c * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) *
          ENNReal.ofReal ((clockScale L β ^ q)⁻¹)) •
        ∑ S ∈ (Finset.range N).powersetCard q, Measure.dirac (gapCard N S 2)

theorem lintegral_nuMeasure (L : ℕ) (β : ℝ≥0) (q : ℕ) (f0 : ℕ → ℝ≥0∞) :
    ∫⁻ G, f0 G ∂nuMeasure L β q =
      ∑' F : Finset Site, ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
        ∑' N : ℕ, F18.seedClockMass L β F E b c N *
          (closureWeight L β F b c * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) *
          (ENNReal.ofReal ((clockScale L β ^ q)⁻¹) *
            ∑ S ∈ (Finset.range N).powersetCard q, f0 (gapCard N S 2)) := by
  unfold nuMeasure
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul, mul_assoc]

theorem lintegral_closure (L : ℕ) (β : ℝ≥0) (f : ℕ → ℝ≥0∞) :
    ∫⁻ p : Finset Site × ℕ, f p.2 ∂clockClosureMeasure L β =
      ∑' F : Finset Site, ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
        ∑' N : ℕ, F18.seedClockMass L β F E b c N *
          (closureWeight L β F b c * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) * f N := by
  unfold clockClosureMeasure F18.seedClockSum closureWeight
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul, mul_assoc]

/-- The closure integral of a cut remainder is its integral against `nuMeasure`. -/
theorem closure_nu (L : ℕ) (β : ℝ≥0) (q : ℕ) (hn : 0 ≤ clockScale L β) (u : ℕ → ℝ)
    (hu : ∀ G, 0 ≤ u G) :
    ∫⁻ p : Finset Site × ℕ, ENNReal.ofReal (∑ S ∈ (Finset.range p.2).powersetCard q,
        (clockScale L β ^ q)⁻¹ * u (gapCard p.2 S 2)) ∂clockClosureMeasure L β =
      ∫⁻ G, ENNReal.ofReal (u G) ∂nuMeasure L β q := by
  rw [lintegral_nuMeasure]
  refine (lintegral_closure L β (fun N => ENNReal.ofReal (∑ S ∈ (Finset.range N).powersetCard q,
    (clockScale L β ^ q)⁻¹ * u (gapCard N S 2)))).trans ?_
  refine tsum_congr fun F => Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => tsum_congr fun N => ?_
  congr 1
  rw [← Finset.mul_sum, ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hn q)),
    ENNReal.ofReal_sum_of_nonneg (fun S _ => hu _)]

/-- The filtered closure clock is the integral of the filtered remainder clock: integrability and the
value. -/
theorem closure_W_eq (L : ℕ) (β : ℝ≥0) (q m : ℕ) (hn : 1 ≤ clockScale L β) (hq : 2 ≤ q)
    (hqm : q < m) (V W : ℕ → ℝ)
    (hVdef : ∀ G, V G = clockFilter m (fun z : ℝ => (-z) ^ q * clockTest (clockScale L β) z G))
    (hWdef : ∀ N, W N = clockFilter m (fun z : ℝ => clockTest (clockScale L β) z N))
    (hV : Integrable V (nuMeasure L β q)) :
    Integrable (fun p : Finset Site × ℕ => W p.2) (clockClosureMeasure L β) ∧
    ∫ p, W p.2 ∂clockClosureMeasure L β = ∫ G, V G ∂nuMeasure L β q := by
  obtain ⟨Vp, hVp⟩ : ∃ Vp : ℕ → ℝ, ∀ G, Vp G = max (V G) 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨Vm, hVm⟩ : ∃ Vm : ℕ → ℝ, ∀ G, Vm G = max (-V G) 0 := ⟨_, fun _ => rfl⟩
  have hsplit : ∀ G, V G = Vp G - Vm G := by
    intro G
    rw [hVp, hVm]
    rcases le_total 0 (V G) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  obtain ⟨Wp, hWp⟩ : ∃ Wp : ℕ → ℝ, ∀ N, Wp N = ∑ S ∈ (Finset.range N).powersetCard q,
      (clockScale L β ^ q)⁻¹ * Vp (gapCard N S 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨Wm, hWm⟩ : ∃ Wm : ℕ → ℝ, ∀ N, Wm N = ∑ S ∈ (Finset.range N).powersetCard q,
      (clockScale L β ^ q)⁻¹ * Vm (gapCard N S 2) := ⟨_, fun _ => rfl⟩
  have hW : ∀ N, W N = Wp N - Wm N := by
    intro N
    rw [hWdef, filter_clockTest_cut _ hn m q N 2 (by omega) hq hqm, hWp, hWm,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← mul_sub, ← hsplit, hVdef]
  have hn0 : 0 ≤ clockScale L β := by linarith
  have hVp0 : ∀ G, 0 ≤ Vp G := fun G => (hVp G).symm ▸ le_max_right _ _
  have hVm0 : ∀ G, 0 ≤ Vm G := fun G => (hVm G).symm ▸ le_max_right _ _
  have hWp0 : ∀ N, 0 ≤ Wp N := fun N => (hWp N).symm ▸
    Finset.sum_nonneg fun S _ => mul_nonneg (by positivity) (hVp0 _)
  have hWm0 : ∀ N, 0 ≤ Wm N := fun N => (hWm N).symm ▸
    Finset.sum_nonneg fun S _ => mul_nonneg (by positivity) (hVm0 _)
  have hofp : ∀ G, ENNReal.ofReal (Vp G) = ENNReal.ofReal (V G) := by
    intro G; rw [hVp]
    rcases le_total 0 (V G) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  have hofm : ∀ G, ENNReal.ofReal (Vm G) = ENNReal.ofReal (-V G) := by
    intro G; rw [hVm]
    rcases le_total 0 (-V G) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  have hLp : ∫⁻ p : Finset Site × ℕ, ENNReal.ofReal (Wp p.2) ∂clockClosureMeasure L β =
      ∫⁻ G, ENNReal.ofReal (V G) ∂nuMeasure L β q := by
    simp only [hWp]
    rw [closure_nu L β q hn0 Vp hVp0]
    simp only [hofp]
  have hLm : ∫⁻ p : Finset Site × ℕ, ENNReal.ofReal (Wm p.2) ∂clockClosureMeasure L β =
      ∫⁻ G, ENNReal.ofReal (-V G) ∂nuMeasure L β q := by
    simp only [hWm]
    rw [closure_nu L β q hn0 Vm hVm0]
    simp only [hofm]
  have hfinp : ∫⁻ G, ENNReal.ofReal (V G) ∂nuMeasure L β q ≠ ⊤ := by
    refine ne_top_of_le_ne_top hV.hasFiniteIntegral.ne (lintegral_mono fun G => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hfinm : ∫⁻ G, ENNReal.ofReal (-V G) ∂nuMeasure L β q ≠ ⊤ := by
    refine ne_top_of_le_ne_top hV.hasFiniteIntegral.ne (lintegral_mono fun G => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  have hmeas : ∀ f : ℕ → ℝ, AEStronglyMeasurable (fun p : Finset Site × ℕ => f p.2)
      (clockClosureMeasure L β) := fun f =>
    ((measurable_of_countable f).comp measurable_snd).aestronglyMeasurable
  have hIp : Integrable (fun p : Finset Site × ℕ => Wp p.2) (clockClosureMeasure L β) :=
    (lintegral_ofReal_ne_top_iff_integrable (hmeas Wp) (ae_of_all _ fun p => hWp0 p.2)).mp
      (by rw [hLp]; exact hfinp)
  have hIm : Integrable (fun p : Finset Site × ℕ => Wm p.2) (clockClosureMeasure L β) :=
    (lintegral_ofReal_ne_top_iff_integrable (hmeas Wm) (ae_of_all _ fun p => hWm0 p.2)).mp
      (by rw [hLm]; exact hfinm)
  have hWae : (fun p : Finset Site × ℕ => Wp p.2 - Wm p.2) =ᵐ[clockClosureMeasure L β]
      fun p => W p.2 := ae_of_all _ fun p => (hW p.2).symm
  refine ⟨(hIp.sub hIm).congr hWae, ?_⟩
  calc ∫ p, W p.2 ∂clockClosureMeasure L β
      = ∫ p, (Wp p.2 - Wm p.2) ∂clockClosureMeasure L β := integral_congr_ae hWae.symm
    _ = (∫ p, Wp p.2 ∂clockClosureMeasure L β) - ∫ p, Wm p.2 ∂clockClosureMeasure L β :=
        integral_sub hIp hIm
    _ = (∫⁻ p : Finset Site × ℕ, ENNReal.ofReal (Wp p.2) ∂clockClosureMeasure L β).toReal -
        (∫⁻ p : Finset Site × ℕ, ENNReal.ofReal (Wm p.2) ∂clockClosureMeasure L β).toReal := by
        exact congrArg₂ (· - ·)
          (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => hWp0 p.2) (hmeas Wp))
          (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => hWm0 p.2) (hmeas Wm))
    _ = (∫⁻ G, ENNReal.ofReal (V G) ∂nuMeasure L β q).toReal -
        (∫⁻ G, ENNReal.ofReal (-V G) ∂nuMeasure L β q).toReal := by rw [hLp, hLm]
    _ = ∫ G, V G ∂nuMeasure L β q := (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hV).symm

/-- The real and imaginary positive and negative parts recombine to the complex integral. -/
theorem parts_eq {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℂ}
    (hf : Integrable f ν) :
    ((((∫⁻ x, ENNReal.ofReal (f x).re ∂ν).toReal -
        (∫⁻ x, ENNReal.ofReal (-(f x).re) ∂ν).toReal : ℝ) : ℂ) +
      Complex.I * (((∫⁻ x, ENNReal.ofReal (f x).im ∂ν).toReal -
        (∫⁻ x, ENNReal.ofReal (-(f x).im) ∂ν).toReal : ℝ) : ℂ)) = ∫ x, f x ∂ν := by
  have e1 : ∫ x, (f x).re ∂ν = (∫⁻ x, ENNReal.ofReal (f x).re ∂ν).toReal -
      (∫⁻ x, ENNReal.ofReal (-(f x).re) ∂ν).toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.re
  have e2 : ∫ x, (f x).im ∂ν = (∫⁻ x, ENNReal.ofReal (f x).im ∂ν).toReal -
      (∫⁻ x, ENNReal.ofReal (-(f x).im) ∂ν).toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.im
  rw [← e1, ← e2]
  have h1 : ∫ x, (f x).re ∂ν = (∫ x, f x ∂ν).re := integral_re hf
  have h2 : ∫ x, (f x).im ∂ν = (∫ x, f x ∂ν).im := integral_im hf
  rw [h1, h2]
  apply Complex.ext <;> simp

/-- The filtered remainder clock against a finite clock law. -/
theorem filter_clock_law (ν : Measure ℕ) [IsFiniteMeasure ν] (n : ℝ) (hn : 1 ≤ n) (q m : ℕ) :
    let A (z : ℂ) := ∫ G, (-z) ^ q * clockTest n z G ∂ν
    AnalyticAt ℂ A (1 / 4) ∧
    Integrable (fun G => clockFilter m (fun z : ℝ => (-z) ^ q * clockTest n z G)) ν ∧
    clockFilter m A =
      ((∫ G, clockFilter m (fun z : ℝ => (-z) ^ q * clockTest n z G) ∂ν : ℝ) : ℂ) := by
  intro A
  have hR : (0 : ℝ) < 1 / 8 := by norm_num
  have hb : ∀ G : ℕ, ∀ z ∈ ball (1 / 4 : ℂ) (1 / 8),
      ‖(-z) ^ q * clockTest n z G‖ ≤ (fun _ => (1 : ℝ)) G := by
    intro G z hz
    have hz' := ball_subset_closedBall hz
    have h1 := norm_one_sub_div_le hn hz'
    have h2 := norm_le_of_mem_disk hz'
    simp only [clockTest, norm_mul, norm_pow, norm_neg]
    have : ‖z‖ ^ q ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
    have h1' : ‖1 - z / ((n : ℝ) : ℂ)‖ ^ G ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
    calc ‖z‖ ^ q * ‖1 - z / ((n : ℝ) : ℂ)‖ ^ G ≤ 1 * 1 :=
          mul_le_mul this h1' (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hdiff : ∀ G : ℕ, Differentiable ℂ (fun z : ℂ => (-z) ^ q * clockTest n z G) := by
    intro G; unfold clockTest; fun_prop
  have hd : ∀ G : ℕ, DifferentiableOn ℂ (fun z : ℂ => (-z) ^ q * clockTest n z G)
      (ball (1 / 4) (1 / 8)) := fun G => (hdiff G).differentiableOn
  obtain ⟨hA, hI, hD⟩ := iteratedDeriv_integral hR (integrable_const (μ := ν) (1 : ℝ)) hd hb
    (fun z _ => (measurable_of_countable _).aestronglyMeasurable) m
  have hV : ∀ G : ℕ, clockFilter m (fun z : ℂ => (-z) ^ q * clockTest n z G) =
      ((clockFilter m (fun z : ℝ => (-z) ^ q * clockTest n z G) : ℝ) : ℂ) := by
    intro G
    refine clockFilter_ofReal isOpen_univ (Set.mem_univ _) (hdiff G).differentiableOn
      (fun x _ => ?_) m
    simp only [clockTest]
    push_cast
    rfl
  refine ⟨hA, ?_, ?_⟩
  · refine Integrable.mono' (hI.norm.const_mul ‖((-1 / 4 : ℂ) ^ m / (m ! : ℂ))‖)
      (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun G => ?_)
    rw [← Complex.norm_real, ← hV G]
    unfold clockFilter
    rw [norm_smul]
  · show ((-1 / 4 : ℂ) ^ m / (m ! : ℂ)) • iteratedDeriv m A (1 / 4) = _
    rw [hD, ← integral_smul, ← integral_complex_ofReal]
    congr 1
    funext G
    rw [← hV G]
    rfl

theorem psi_pos (w : EuclideanSpace ℝ (Fin 6)) : 0 < profilePsi w := by
  unfold profilePsi; positivity

theorem psi_le_one (w : EuclideanSpace ℝ (Fin 6)) : profilePsi w ≤ 1 := by
  unfold profilePsi
  rw [div_le_one (by positivity)]
  have : 0 ≤ ‖w‖ ^ 2 / 12 := by positivity
  linarith

theorem re_pos_of_mem_ball {z : ℂ} (hz : z ∈ ball (1 / 4 : ℂ) (1 / 8)) : 0 < z.re := by
  rw [mem_ball, dist_eq_norm] at hz
  have h := (Complex.abs_re_le_norm (z - 1 / 4)).trans hz.le
  rw [Complex.sub_re] at h
  norm_num at h
  have := (abs_le.mp h).1
  linarith

/-- The filtered model of the decorated cycle. -/
theorem model_filter (q m : ℕ) (hm : 1 ≤ m) (hqm : q ≤ m)
    (dens : EuclideanSpace ℝ (Fin 6) → ℝ)
    (hdens : ∀ w, dens w = profilePsi w ^ (q + 2) * (profilePsi w + 2 * profilePsi w ^ 2))
    (hint : Integrable dens omegaMeasure)
    (hΦ : Integrable (fun r : ℝ => r⁻¹ * (1 + 2 * r) * clockFilterKernel m r)
      clockRadialMeasure) :
    let M (z : ℂ) := ∫ w, (-z) ^ q * ((dens w : ℂ) * clockRadialKernel z (profilePsi w))
      ∂omegaMeasure
    AnalyticAt ℂ M (1 / 4) ∧
    clockFilter m M = ((∫ r, r⁻¹ * (1 + 2 * r) * clockFilterKernel m r ∂clockRadialMeasure :
      ℝ) : ℂ) := by
  intro M
  have hR : (0 : ℝ) < 1 / 8 := by norm_num
  have hd0 : ∀ w, 0 ≤ dens w := fun w => by
    rw [hdens]; have := psi_pos w; positivity
  have hdm : Measurable dens := by
    rw [show dens = fun w => profilePsi w ^ (q + 2) * (profilePsi w + 2 * profilePsi w ^ 2)
      from funext hdens]
    unfold profilePsi
    fun_prop
  have hb : ∀ w, ∀ z ∈ ball (1 / 4 : ℂ) (1 / 8),
      ‖(-z) ^ q * ((dens w : ℂ) * clockRadialKernel z (profilePsi w))‖ ≤ dens w := by
    intro w z hz
    have h2 := norm_le_of_mem_disk (ball_subset_closedBall hz)
    have hK := norm_clockRadialKernel_le (re_pos_of_mem_ball hz).le (psi_pos w).le
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hd0 w)]
    have : ‖z‖ ^ q ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
    calc ‖z‖ ^ q * (dens w * ‖clockRadialKernel z (profilePsi w)‖) ≤ 1 * (dens w * 1) :=
          mul_le_mul this (mul_le_mul_of_nonneg_left hK (hd0 w))
            (mul_nonneg (hd0 w) (norm_nonneg _)) zero_le_one
      _ = dens w := by ring
  have hdiff : ∀ r : ℝ, 0 ≤ r → DifferentiableOn ℂ (fun z : ℂ => (-z) ^ q * clockRadialKernel z r)
      {z : ℂ | 0 < z.re} := by
    intro r hr
    unfold clockRadialKernel
    refine DifferentiableOn.mul (by fun_prop) (DifferentiableOn.inv (by fun_prop) ?_)
    intro z hz
    exact clockRadialKernel_ne (le_of_lt hz) hr
  have hd : ∀ w, DifferentiableOn ℂ
      (fun z : ℂ => (-z) ^ q * ((dens w : ℂ) * clockRadialKernel z (profilePsi w)))
      (ball (1 / 4) (1 / 8)) := by
    intro w
    have h := ((hdiff (profilePsi w) (psi_pos w).le).const_mul (dens w : ℂ)).mono
      (fun z hz => re_pos_of_mem_ball hz)
    refine h.congr fun z _ => ?_
    ring
  have hms : ∀ z ∈ ball (1 / 4 : ℂ) (1 / 8), AEStronglyMeasurable
      (fun w => (-z) ^ q * ((dens w : ℂ) * clockRadialKernel z (profilePsi w))) omegaMeasure := by
    intro z _
    refine Measurable.aestronglyMeasurable ?_
    unfold clockRadialKernel profilePsi at *
    fun_prop
  obtain ⟨hA, -, hD⟩ := iteratedDeriv_integral hR hint hd hb hms m
  refine ⟨hA, ?_⟩
  -- the filter of each radial kernel
  have hker : ∀ r : ℝ, 0 < r → r ≤ 1 →
      clockFilter m (fun z : ℂ => (-z) ^ q * clockRadialKernel z r) =
        (((r ^ q)⁻¹ * clockFilterKernel m r : ℝ) : ℂ) := by
    intro r hr0 hr1
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    rw [clockFilter_ofReal (e := fun x : ℝ => (-x) ^ q * clockRadialKernel x r) hU
      (by simp) (hdiff r hr0.le) (fun x _ => ?_) m]
    · have h := (clock_filter_radial_product_identities m hm q hqm 1 le_rfl r ⟨hr0, hr1⟩).2.2.1
      exact congrArg _ h
    · simp only [clockRadialKernel, RCLike.ofReal_real_eq_id, id]
      push_cast
      rfl
  have hpt : ∀ w, ((-1 / 4 : ℂ) ^ m / (m ! : ℂ)) • iteratedDeriv m
      (fun z : ℂ => (-z) ^ q * ((dens w : ℂ) * clockRadialKernel z (profilePsi w))) (1 / 4) =
      ((profilePsi w)⁻¹ * (1 + 2 * profilePsi w) * clockFilterKernel m (profilePsi w) *
        (profilePsi w ^ 4 : ℝ) : ℝ) := by
    intro w
    have hf : (fun z : ℂ => (-z) ^ q * ((dens w : ℂ) * clockRadialKernel z (profilePsi w))) =
        fun z => (dens w : ℂ) * ((-z) ^ q * clockRadialKernel z (profilePsi w)) := by
      funext z; ring
    rw [hf, iteratedDeriv_const_mul_field, smul_eq_mul, mul_left_comm]
    have h : ((-1 / 4 : ℂ) ^ m / (m ! : ℂ)) *
        iteratedDeriv m (fun z : ℂ => (-z) ^ q * clockRadialKernel z (profilePsi w)) (1 / 4) =
        (((profilePsi w ^ q)⁻¹ * clockFilterKernel m (profilePsi w) : ℝ) : ℂ) :=
      hker (profilePsi w) (psi_pos w) (psi_le_one w)
    rw [h, hdens, ← Complex.ofReal_mul]
    congr 1
    have hp := (psi_pos w).ne'
    field_simp
    ring
  show ((-1 / 4 : ℂ) ^ m / (m ! : ℂ)) • iteratedDeriv m M (1 / 4) = _
  rw [hD, ← integral_smul]
  simp only [hpt]
  rw [integral_complex_ofReal]
  congr 1
  have hΦm : Measurable fun r : ℝ => r⁻¹ * (1 + 2 * r) * clockFilterKernel m r := by
    unfold clockFilterKernel; fun_prop
  exact (clock_radial_profile_pushforward_integral (𝕜 := ℝ) _ hΦm hΦ).2

/-- The analytic transfer applied to the cut error `(-z)^q (A - M)`. -/
theorem final_bound
    (htr1 : ∀ (E : ℂ → ℂ) (M ε : ℝ), AnalyticOnNhd ℂ E (closedBall (1 / 4 : ℂ) (1 / 8)) →
      (∀ z ∈ closedBall (1 / 4 : ℂ) (1 / 8), ‖E z‖ ≤ M) →
      (∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖E (x : ℂ)‖ ≤ ε) →
      ∀ (m : ℕ), 1 ≤ m → ‖clockFilter m E‖ ≤ 8 ^ m * Real.sqrt (M * ε))
    (q m : ℕ) (hm : 1 ≤ m) (Efun Afun Mfun : ℂ → ℂ) (CT ε : ℝ)
    (hEq : ∀ z ∈ closedBall (1 / 4 : ℂ) (1 / 8), Efun z = Afun z - Mfun z)
    (hEan : AnalyticOnNhd ℂ Efun (closedBall (1 / 4) (1 / 8)))
    (hEbd : ∀ z ∈ closedBall (1 / 4 : ℂ) (1 / 8), ‖Efun z‖ ≤ CT)
    (hEre : ∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖Afun (x : ℂ) - Mfun (x : ℂ)‖ ≤ ε)
    (hA : AnalyticAt ℂ (fun z => (-z) ^ q * Afun z) (1 / 4))
    (hM : AnalyticAt ℂ (fun z => (-z) ^ q * Mfun z) (1 / 4)) :
    ‖clockFilter m (fun z => (-z) ^ q * Afun z) - clockFilter m (fun z => (-z) ^ q * Mfun z)‖ ≤
      8 ^ m * Real.sqrt (CT * ε) := by
  set E' : ℂ → ℂ := fun z => (-z) ^ q * Efun z with hE'
  have hpow : ∀ z ∈ closedBall (1 / 4 : ℂ) (1 / 8), ‖(-z) ^ q‖ ≤ 1 := by
    intro z hz
    rw [norm_pow, norm_neg]
    exact pow_le_one₀ (norm_nonneg _) (by linarith [norm_le_of_mem_disk hz])
  have han : AnalyticOnNhd ℂ E' (closedBall (1 / 4) (1 / 8)) := by
    intro z hz
    exact ((Differentiable.analyticAt (by fun_prop : Differentiable ℂ fun z : ℂ => (-z) ^ q)
      z).mul (hEan z hz))
  have hbd : ∀ z ∈ closedBall (1 / 4 : ℂ) (1 / 8), ‖E' z‖ ≤ CT := by
    intro z hz
    rw [hE', norm_mul]
    calc ‖(-z) ^ q‖ * ‖Efun z‖ ≤ 1 * ‖Efun z‖ :=
          mul_le_mul_of_nonneg_right (hpow z hz) (norm_nonneg _)
      _ ≤ CT := by rw [one_mul]; exact hEbd z hz
  have hre : ∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖E' (x : ℂ)‖ ≤ ε := by
    intro x hx
    have hxD : (x : ℂ) ∈ closedBall (1 / 4 : ℂ) (1 / 8) := by
      rw [mem_closedBall, dist_eq_norm,
        show (x : ℂ) - 1 / 4 = ((x - 1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    rw [hE', norm_mul]
    calc ‖(-(x : ℂ)) ^ q‖ * ‖Efun x‖ ≤ 1 * ‖Efun x‖ :=
          mul_le_mul_of_nonneg_right (hpow _ hxD) (norm_nonneg _)
      _ ≤ ε := by rw [one_mul, hEq _ hxD]; exact hEre x hx
  have hfil := htr1 E' CT ε han hbd hre m hm
  have hev : E' =ᶠ[𝓝 (1 / 4)] fun z => (-z) ^ q * Afun z - (-z) ^ q * Mfun z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))]
      with z hz
    show (-z) ^ q * Efun z = _
    rw [hEq z (ball_subset_closedBall hz), mul_sub]
  have hsub : clockFilter m E' = clockFilter m (fun z => (-z) ^ q * Afun z) -
      clockFilter m (fun z => (-z) ^ q * Mfun z) := by
    unfold clockFilter
    rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_sub hA.contDiffAt hM.contDiffAt, smul_sub]
  rw [← hsub]
  exact hfil

theorem radial {B : ℝ} (m : ℕ)
    (hf : Integrable (fun r : ℝ => r⁻¹ * clockFilterKernel m r) clockRadialMeasure)
    (hb : (∫ r, r⁻¹ * clockFilterKernel m r ∂clockRadialMeasure) ≤
      B * clockFilterKernel m 1 / (m : ℝ) ^ 3) :
    let model := fun r : ℝ => r⁻¹ * (1 + 2 * r) * clockFilterKernel m r
    Integrable model clockRadialMeasure ∧
    (∫ r, model r ∂clockRadialMeasure) ≤ 3 * B * clockFilterKernel m 1 / (m : ℝ) ^ 3 := by
  intro model
  have hr : ∀ᵐ r ∂clockRadialMeasure, r ∈ Set.Ioo (0 : ℝ) 1 := by
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  have hnon {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ model r := by
    have hr' : 0 < r := hr.1
    unfold model clockFilterKernel
    positivity
  have hle {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
      model r ≤ 3 * (r⁻¹ * clockFilterKernel m r) := by
    have hr' : 0 < r := hr.1
    have hk : 0 ≤ clockFilterKernel m r := by unfold clockFilterKernel; positivity
    unfold model
    calc
      _ = (1 + 2 * r) * (r⁻¹ * clockFilterKernel m r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hr.2]) (by positivity)
  have hB₁ := hf.const_mul 3
  have hInt : Integrable model clockRadialMeasure := hB₁.mono'
    (by dsimp [model, clockFilterKernel]; fun_prop)
    (hr.mono fun r h => by rw [Real.norm_of_nonneg (hnon h)]; exact hle h)
  refine ⟨hInt, (integral_mono_ae hInt hB₁ (hr.mono fun _ h => hle h)).trans ?_⟩
  rw [integral_const_mul]
  simpa only [mul_div_assoc, mul_assoc] using
    mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 3)

theorem H_bound {L : ℕ} {β : ℝ≥0} (W : ℕ → ℝ) (hW : ∀ N, 0 ≤ W N)
    (hInt : Integrable (fun p : Finset Site × ℕ => W p.2) (clockClosureMeasure L β))
    (hdom : (∫⁻ p : Finset Site × ℕ, ENNReal.ofReal (W p.2)
      ∂(ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockSeedH L β)) ≤
      ∫⁻ p : Finset Site × ℕ, ENNReal.ofReal (W p.2) ∂clockClosureMeasure L β) :
    Integrable W (clockH L β) ∧ (∫ N, W N ∂clockH L β) ≤ clockClosure L β (fun _ => W) := by
  have hmap : clockH L β = Measure.map Prod.snd
      (ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockSeedH L β) := by
    rw [clockH, clockMuH, Measure.map_smul]
    exact measurable_snd.aemeasurable
  have hm : Measurable W := measurable_of_countable _
  have hmp : Measurable (Prod.snd : Finset Site × ℕ → ℕ) := measurable_snd
  have e1 : ∀ p : Finset Site × ℕ, ‖W p.2‖ₑ = ENNReal.ofReal (W p.2) :=
    fun p => Real.eNorm_of_nonneg (hW _)
  have e2 : ∀ N : ℕ, ‖W N‖ₑ = ENNReal.ofReal (W N) := fun N => Real.eNorm_of_nonneg (hW _)
  have hfin : ∫⁻ p : Finset Site × ℕ, ENNReal.ofReal (W p.2) ∂clockClosureMeasure L β < ⊤ := by
    have := hInt.hasFiniteIntegral
    simp only [HasFiniteIntegral, e1] at this
    exact this
  have haux : (∫⁻ N, ENNReal.ofReal (W N) ∂clockH L β) ≤
      ∫⁻ p : Finset Site × ℕ, ENNReal.ofReal (W p.2) ∂clockClosureMeasure L β := by
    rw [hmap, lintegral_map hm.ennreal_ofReal hmp]
    exact hdom
  have hi : Integrable W (clockH L β) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, e2]
    exact haux.trans_lt hfin
  refine ⟨hi, ?_⟩
  change (∫ N, W N ∂clockH L β) ≤
    ∫ p : Finset Site × ℕ, W p.2 ∂clockClosureMeasure L β
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hW) hi.1,
    integral_eq_lintegral_of_nonneg_ae (f := fun p : Finset Site × ℕ => W p.2)
      (ae_of_all _ fun p => hW p.2) hInt.1]
  exact ENNReal.toReal_mono hfin.ne haux

end Auxiliary2575

end Z6
