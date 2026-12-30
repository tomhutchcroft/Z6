module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import all Z6.Proofs.PhasedPathRemainderCurvatureBoundAux
import all Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import all Z6.Proofs.LabelledRhsContinuityAux
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import all Z6.Proofs.LabelledLatticeIntegrability
import Z6.Proofs.ClockGeneratorInternalBondBoundAux8
import all Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import all Z6.Proofs.NormalizedSpatialPathDeficitEquation
import Z6.Proofs.PhiTimeDerivativeRayleigh
import all Z6.Proofs.PhasedPathGeneratorPositiveTermExpansion
import Z6.Proofs.SigmaTransformEqRayleigh
import Z6.Proofs.MomentGenerator
import Z6.Evolution.ContactoperatorSelfAdjoint
import all Z6.Evolution.FutureFourierMarkTransport
import all Z6.Evolution.FutureFourierMarkTransportAux

/-!
# Analytic identities for the uniform labelled clock remainder

Auxiliary for clk:remainder-curvature#uniform-bound.
-/

public section

open Filter MeasureTheory UnitAddTorus Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace Auxiliary2442
noncomputable section

open Auxiliary580

variable {L : ℕ} {β : ℝ≥0}

private theorem test_base {n z : ℝ} (hn : 1 ≤ n) (hz : z ∈ Icc (0 : ℝ) (1 / 2)) :
    0 ≤ 1 - z / n ∧ 1 - z / n ≤ 1 := by
  have hp : 0 < n := one_pos.trans_le hn
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr (hz.2.trans (by linarith))),
    sub_le_self _ (div_nonneg hz.1 hp.le)⟩

private theorem test_bounds {n z : ℝ} (hn : 1 ≤ n) (hz : z ∈ Icc (0 : ℝ) (1 / 2)) :
    (∀ N, clockTest n z N ∈ Icc (0 : ℝ) 1) ∧ Antitone (clockTest n z) := by
  obtain ⟨h₀, h₁⟩ := test_base hn hz
  exact ⟨fun N => ⟨pow_nonneg h₀ _, pow_le_one₀ h₀ h₁⟩,
    fun _ _ h => pow_le_pow_of_le_one h₀ h₁ h⟩

private theorem test_cast (n z : ℝ) (N : ℕ) :
    Complex.ofReal (clockTest n z N) = clockTest n (z : ℂ) N := by
  simp [clockTest]

private theorem test_lip {n z : ℝ} (hn : 1 ≤ n) (hz : z ∈ Icc (0 : ℝ) (1 / 2)) :
    (⨆ N, |clockTest n z N|) + n * (clockDiscreteLip (clockTest n z)).toReal ≤ 2 := by
  have hp : 0 < n := one_pos.trans_le hn
  obtain ⟨hb, ha⟩ := test_bounds hn hz
  have hs : (⨆ N, |clockTest n z N|) ≤ 1 :=
    ciSup_le fun N => (abs_of_nonneg (hb N).1).symm ▸ (hb N).2
  have hl : clockDiscreteLip (clockTest n z) ≤ ENNReal.ofReal (z / n) := by
    refine iSup_le fun N => ?_
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (ha (Nat.le_succ N)))]
    apply ENNReal.ofReal_le_ofReal
    have hstep : -(clockTest n z (N + 1) - clockTest n z N) =
        (z / n) * clockTest n z N := by simp only [clockTest, RCLike.ofReal_real_eq_id, id_eq, pow_succ]; ring
    rw [hstep]
    exact mul_le_of_le_one_right (div_nonneg hz.1 hp.le) (hb N).2
  have h := mul_le_mul_of_nonneg_left
    (ENNReal.toReal_le_of_le_ofReal (div_nonneg hz.1 hp.le) hl) hp.le
  rw [mul_comm n (z / n), div_mul_cancel₀ _ hp.ne'] at h
  linarith [hz.2]

private theorem frequency_eq (k : Space) : F19.rescaledTorusFrequency 1 k = Auxiliary580.θ k := by
  funext i
  simp [F19.rescaledTorusFrequency, Auxiliary580.θ]

private theorem phase_eq (k : Space) (d : Site) :
    mFourier d (F19.rescaledTorusFrequency 1 k) = F16.latticePhase k d := by
  exact Auxiliary855.phase_eq k d

private theorem tau_center (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Space) (hp : 0 < chiReal L β * phi L β (Auxiliary580.θ k)) :
    ((derivWithin (fun b : ℝ => Real.log (chiReal L b * phi L b.toNNReal (Auxiliary580.θ k)))
      (Ici 0) β : ℝ) : ℂ) = (gx L β : ℂ) * markRayleigh L β (Auxiliary580.θ k) := by
  have hs (l : ℕ) (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity l)
      (θ : UnitAddTorus (Fin 6)) :=
    sigma_transform_eq_rayleigh_of_inputs.{0}
      (fun l hl x hx k f g hf hg hf2 hg2 =>
        contactOperator_self_adjoint_of_inputs
          (fun _ h _ hc => moment_generator_of_inputs.{0}
            (fun _ _ _ J hJ F _ hF => merger_generator_deriv J hJ F hF)
            (fun _ hs _ hd => attachment_normalization hs hd) box_truncation
            (fun _ hs _ hd => subcritical_uniform_integrability hs hd) h hc)
          (fun l' b' A y _ hE => cluster_conditioning_indep l' b' A y hE)
          hl hx k f g hf hg hf2 hg2)
      (fun _ _ hc k => fourier_mark_norm hc k)
      (fun _ _ _ J hJ F _ hF => merger_generator_deriv J hJ F hF)
      box_truncation subcritical_uniform_integrability hb θ
  obtain ⟨hd, he⟩ := phi_time_derivative_rayleigh_of_inputs
    (fun _ _ hb k => fourier_mark_norm hb k) hs box_truncation
    (fun _ hl _ hb => subcritical_uniform_integrability hl hb) hL hβ (Auxiliary580.θ k)
  have hg : gx L β ≠ 0 := (mul_pos (Auxiliary243.flowG_pos hL hβ)
    (chiReal_pos (by simpa using hβ))).ne'
  have hχ := Auxiliary2966.chi_derivative hg
  have hφ := Auxiliary2966.fourier_factor_derivative hβ (Auxiliary580.θ k) hg hd he
  have hder := (hχ.fun_mul hφ).log (by simpa using hp.ne')
  rw [hder.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)]
  simp only [Real.toNNReal_coe]
  conv_rhs => rw [← Auxiliary565.real_ray hβ k, ← Complex.ofReal_mul]
  congr 1
  field_simp [hp.ne', show chiReal L β ≠ 0 from (mul_ne_zero_iff.mp hp.ne').1,
    show phi L β (Auxiliary580.θ k) ≠ 0 from (mul_ne_zero_iff.mp hp.ne').2]
  ring
private theorem pivotal_swap (ω : Config) (b c : Site) :
    pivotalDist ω b c = pivotalDist ω c b := by
  have h (η : Config) : c ∈ cluster η b ↔ b ∈ cluster η c :=
    ⟨fun hb => cluster_eq_of_mem hb ▸ mem_cluster_self η b,
     fun hc => cluster_eq_of_mem hc ▸ mem_cluster_self η c⟩
  unfold pivotalDist
  congr 1
  ext e
  simp only [pivotalBonds, Set.mem_ofPred_eq]
  rw [h ω, h (Function.update ω e false)]

private def seedWeight (φ : ℕ → ℝ) (hφ : ∀ j, 0 ≤ φ j) : Config → Auxiliary659.Weight 1 :=
  fun ω _ b c => ⟨φ (pivotalDist ω b c), hφ _⟩

private theorem path_one (w : Config → Auxiliary659.Weight 1) (f : Auxiliary659.FieldAt 1) :
    Auxiliary659.path L β w f = rootBracketComplex L β (fun ω => finLift fun F =>
      ∑ b ∈ F, ∑ c ∈ F, (w ω (fun _ => F) b c : ℂ) *
        Auxiliary659.label L b c (f (fun _ => F))) := by
  unfold Auxiliary659.path rootBracketComplex
  refine integral_congr_ae (.of_forall fun ω => ?_)
  apply congrArg (· / _)
  by_cases hK : (cluster ω 0).Finite
  · let F := hK.toFinset
    have hF : (F : Set Site) = cluster ω 0 := hK.coe_toFinset
    dsimp only
    rw [← hF, finLift_coe, finLift_coe]
    let A : {A : T 1 // (fun j => (A j : Set Site)) ∈ cycleTuples 1 ω (F : Set Site)} :=
      ⟨fun _ => F, ⟨fun _ => ⟨0, hF.symm⟩, fun _ _ _ => Subsingleton.elim _ _, rfl⟩⟩
    rw [tsum_eq_single A]
    · simp [A, Auxiliary659.total, pathWeight_one]
    · rintro ⟨B, hB⟩ hne
      have h : B = fun _ => F := funext fun j => by
        rw [Subsingleton.elim j 0]
        exact Finset.coe_injective hB.2.2
      exact (hne (Subtype.ext h)).elim
  · simp [finLift, hK]

private theorem seed_loss (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Space) (F : Shape) (b c : Site) :
    Auxiliary659.label L b c (fun u v : Out F => Auxiliary659.loss L β k F u v) =
      ∫ ω, ∑' C : clustersOff F ω, ((mergeRate L F C).toReal : ℂ) *
        finLift (fun A => Auxiliary659.label L b c (fun u v : Out F => vol L β F u v k) -
          Auxiliary659.label L b c (fun u v : Out (F ∪ A) => vol L β (F ∪ A) u v k)) C
        ∂percolationMeasure L β := by
  simp_rw [Auxiliary659.label_eq, pair_vol L β {b} {c} _ _ (Finset.Subset.refl _)]
  have h := Auxiliary580.dom_pair hL hβ k {b} {c} F
  simp only [Auxiliary659.loss, vol_sub hβ]
  refine h.trans ?_
  have hf (f : Shape → ℂ) (S : Set Site) : finLift (fun B => -f B) S = -finLift f S := by
    by_cases hS : S.Finite <;> simp [finLift,hS]
  simp only [Auxiliary580.dom, ← integral_neg, ← tsum_neg, ← mul_neg, ← hf, neg_sub]

private theorem seed_path (w : Config → Auxiliary659.Weight 1)
    (f : (F : Shape) → Out F → Out F → ℂ) :
    Auxiliary659.path L β w (fun A => f (pathUnion A)) =
      rootBracketComplex L β (fun ω => finLift fun F =>
        ∑ b ∈ F, ∑ c ∈ F, (w ω (fun _ => F) b c : ℂ) * Auxiliary659.label L b c (f F)) := by
  rw [path_one]
  have hU (F : Shape) : pathUnion (fun _ : Fin 1 => F) = F :=
    congrFun (Auxiliary659.constant_tuple rfl (fun _ : Fin 1 => F)) 0
  refine congrArg (rootBracketComplex L β) (funext fun ω => congrArg finLift (funext fun F => ?_))
  exact congrArg (fun U => ∑ b ∈ F, ∑ c ∈ F, (w ω (fun _ => F) b c : ℂ) *
    Auxiliary659.label L b c (f U)) (hU F)

private theorem label_swap {F : Shape} (b c : Site) (f : Out F → Out F → ℂ) :
    Auxiliary659.label L c b (fun u v => f v u) = Auxiliary659.label L b c f := by
  rw [Auxiliary659.label_eq, Auxiliary659.label_eq, pair_fin, pair_fin, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [mul_comm (attachWeight L {c} v)]

private theorem exterior_eq (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Space) (φ : ℕ → ℝ) (hφ : ∀ j, 0 ≤ φ j) :
    Auxiliary659.err L β (seedWeight φ hφ) k =
      labelledAttachmentX L β (F16.latticePhase k) (fun j => (φ j : ℂ)) +
      labelledAttachmentY L β (F16.latticePhase k) (fun j => (φ j : ℂ)) -
      Auxiliary659.center L β k * labelledPhasedClockH L β (F19.rescaledTorusFrequency 1 k)
        (fun j => (φ j : ℂ)) -
      labelledDomainLoss L β (F16.latticePhase k) (fun j => (φ j : ℂ)) := by
  let w := seedWeight φ hφ
  change Auxiliary659.err L β w k = _
  have hx : Auxiliary659.path L β w (fun _ u v => att L β k u v) =
      labelledAttachmentX L β (F16.latticePhase k) (fun j => (φ j : ℂ)) := by
    rw [seed_path w (fun _ u v => att L β k u v)]
    rfl
  have hy : Auxiliary659.path L β w (fun _ u v => att L β (-k) v u) =
      labelledAttachmentY L β (F16.latticePhase k) (fun j => (φ j : ℂ)) := by
    rw [seed_path w (fun _ u v => att L β (-k) v u)]
    simp only [labelledAttachmentY, labelledAttachmentX, phase_neg, w, seedWeight]
    refine congrArg (rootBracketComplex L β) (funext fun ω => congrArg finLift (funext fun F => ?_))
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [pivotal_swap ω b c, label_swap]
    rfl
  have hvol : Auxiliary659.path L β w (fun A u v => vol L β (pathUnion A) u v k) =
      labelledPhasedClockH L β (F19.rescaledTorusFrequency 1 k) (fun j => (φ j : ℂ)) := by
    rw [seed_path w (fun F u v => vol L β F u v k)]
    simp only [labelledPhasedClockH, phase_eq, w, seedWeight]
    rfl
  have hchord : Auxiliary659.path L β w (fun A u v => vol L β (pathUnion A) u v k *
      (∑ i : Fin 1, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ((mergeRate L (A i) (A j)).toReal : ℂ))) = 0 := by
    have hr (A : T 1) : (∑ i : Fin 1, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ((mergeRate L (A i) (A j)).toReal : ℂ)) = 0 := by
      simp [Finset.univ_unique, Finset.filter_singleton]
    simp only [hr, mul_zero, Auxiliary659.path, Auxiliary659.total, Auxiliary659.label, tsum_zero,
      Finset.sum_const_zero, rootBracketComplex]
    simp [finLift]
  have hdomain : Auxiliary659.path L β w (fun A u v => Auxiliary659.loss L β k (pathUnion A) u v) =
      labelledDomainLoss L β (F16.latticePhase k) (fun j => (φ j : ℂ)) := by
    rw [seed_path w (fun F => fun u v => Auxiliary659.loss L β k F u v)]
    simp only [seed_loss hL hβ k]
    rfl
  simp only [Auxiliary659.err, phase_neg, hx, hy, hvol, hchord, hdomain, sub_zero]

private theorem label_marginal (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (clockLabelledMeasure L β).map
      (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site => p.2.1) = clockMuH L β := by
  let g : (Finset Site × Finset Bond) × ℕ × Site × Site → ℕ := fun p => p.2.1
  have hg : Measurable g := measurable_fst.comp measurable_snd
  apply Measure.ext
  intro s hs
  rw [clockMuH, Measure.map_apply hg hs, Measure.map_apply measurable_snd hs]
  simp only [clockLabelledMeasure, clockSeedH, F18.seedClockSum,
    Measure.sum_apply _ (hg hs), Measure.sum_apply _ (measurable_snd hs),
    _root_.sum_apply, smul_apply, smul_eq_mul]
  refine tsum_congr fun F => Finset.sum_congr rfl fun E _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => tsum_congr fun N => ?_
  rw [Measure.map_apply (measurable_of_countable _) (hg hs)]
  by_cases h : N ∈ s
  · rw [show (fun p : Site × Site => ((F, E), N, p)) ⁻¹' (g ⁻¹' s) = univ from by
      ext p; simp [g, h]]
    rw [Auxiliary883.exteriorLabels_mass hβ, Measure.dirac_apply_of_mem (show (F,N) ∈ Prod.snd ⁻¹' s from h)]
    simp [mul_comm]
  · rw [show (fun p : Site × Site => ((F, E), N, p)) ⁻¹' (g ⁻¹' s) = ∅ from by
      ext p; simp [g, h]]
    simp [Measure.dirac_apply' _ (measurable_snd hs), h]

private theorem zero_label (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) :
    clockLabelledH L β (fun d => mFourier d (F19.rescaledTorusFrequency 1 0))
      (fun j => (φ j : ℂ)) = Complex.ofReal (∫ j, φ j ∂clockMuH L β) := by
  have hphase (d : Site) : mFourier d (F19.rescaledTorusFrequency 1 0) = 1 := by
    rw [Auxiliary855.phase_eq]; simp
  simp only [clockLabelledH, hphase, one_mul, integral_complex_ofReal]
  rw [← label_marginal hβ]
  congr 1
  exact (integral_map (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_of_countable φ).aestronglyMeasurable).symm

private theorem generator_cast (φ : ℕ → ℝ) :
    clockGeneratorTest (fun j => (φ j : ℂ)) = fun j => Complex.ofReal (clockGeneratorTest φ j) := by
  funext j
  simp [clockGeneratorTest]

private theorem scalar_phase (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : ∀ j, |φ j| ≤ 1) :
    labelledPhasedClockH L β (F19.rescaledTorusFrequency 1 0) (fun j => (φ j : ℂ)) =
      Complex.ofReal (∫ j, φ j ∂clockMuH L β) := by
  rw [← Auxiliary884.clock_eq hL hβ _ (D := 1) (fun j => by simpa using hφ j)]
  exact zero_label hβ φ

private theorem zero_center (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : gx L β ≠ 0) {hθ : torusFreqNorm (F19.rescaledTorusFrequency 1 0) * corrLength L β ≤ 1} :
    logTwoPointFourierDeriv L β (F19.rescaledTorusFrequency 1 0) hθ = gx L β := by
  have hf : F19.rescaledTorusFrequency 1 (0 : Space) = 0 := by
    rw [frequency_eq]
    funext i
    simp [Auxiliary580.θ]
  have he : (fun b : ℝ => Real.log (chiReal L b * phi L b.toNNReal (F19.rescaledTorusFrequency 1 0)))
      =ᶠ[𝓝[Ici 0] (β : ℝ)] (fun b => Real.log (chiReal L b)) := by
    have hsub : ∀ᶠ b : ℝ in 𝓝[Ici 0] (β : ℝ), (b.toNNReal : ℝ≥0∞) < criticalIntensity L :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (ENNReal.continuous_coe.comp continuous_real_toNNReal)
        continuous_const).mem_nhds (by simpa using hβ))
    filter_upwards [hsub] with b hb
    rw [hf, Auxiliary2966.phi_at_zero hb, mul_one]
  have hc := (Auxiliary2966.chi_derivative hg).log (chiReal_pos (by simpa using hβ)).ne'
  unfold logTwoPointFourierDeriv
  rw [he.derivWithin_eq_of_mem (mem_Ici.mpr β.coe_nonneg)]
  exact (hc.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)).trans
    (mul_div_cancel_right₀ _ (chiReal_pos (by simpa using hβ)).ne')

private theorem zero_remainder_eq (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hg : gx L β ≠ 0)
    (φ : ℕ → ℝ) (hφ : ∀ j, |φ j| ≤ 1)
    (hθ : torusFreqNorm (F19.rescaledTorusFrequency 1 0) * corrLength L β ≤ 1)
    {r : ℝ} {R : ℂ}
    (hs : HasDerivWithinAt (fun b : ℝ => ∫ j, φ j ∂clockMuH L b.toNNReal)
      (2 * flowG L β * chiReal L β * (∫ j, φ j ∂clockMuH L β) +
        switchingFactor L β * (∫ j, clockGeneratorTest φ j ∂clockMuH L β) +
        cycleUnitU L β 3 * clockCycleSource L β φ + r) (Ici 0) β)
    (hl : HasDerivWithinAt
      (fun b : ℝ => labelledPhasedClockH L b.toNNReal (F19.rescaledTorusFrequency 1 0)
        (fun j => (φ j : ℂ)))
      (2 * (logTwoPointFourierDeriv L β _ hθ : ℂ) *
          labelledPhasedClockH L β (F19.rescaledTorusFrequency 1 0) (fun j => (φ j : ℂ)) +
        (switchingFactor L β : ℂ) * labelledPhasedClockH L β (F19.rescaledTorusFrequency 1 0)
          (clockGeneratorTest fun j => (φ j : ℂ)) +
        (cycleUnitU L β 3 : ℂ) * clockPhasedSource L β (fun j => (φ j : ℂ)) 0 + R) (Ici 0) β)
    (hstep : labelledPhasedClockH L β (F19.rescaledTorusFrequency 1 0)
      (clockGeneratorTest fun j => (φ j : ℂ)) =
      clockLabelledH L β (fun d => mFourier d (F19.rescaledTorusFrequency 1 0))
        (clockGeneratorTest fun j => (φ j : ℂ))) :
    R = (r : ℂ) := by
  have he : (fun b : ℝ => labelledPhasedClockH L b.toNNReal (F19.rescaledTorusFrequency 1 0)
        (fun j => (φ j : ℂ))) =ᶠ[𝓝[Ici 0] (β : ℝ)]
      (fun b : ℝ => Complex.ofReal (∫ j, φ j ∂clockMuH L b.toNNReal)) := by
    have hsub : ∀ᶠ b : ℝ in 𝓝[Ici 0] (β : ℝ), (b.toNNReal : ℝ≥0∞) < criticalIntensity L :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (ENNReal.continuous_coe.comp continuous_real_toNNReal)
        continuous_const).mem_nhds (by simpa using hβ))
    filter_upwards [hsub] with b hb
    exact scalar_phase hL hb φ hφ
  have hsc := hs.ofReal_comp.congr_of_eventuallyEq he (by simpa using scalar_phase hL hβ φ hφ)
  have hd := (hl.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)).symm.trans
    (hsc.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg))
  have hsource : clockPhasedSource L β (fun j => (φ j : ℂ)) 0 =
      Complex.ofReal (clockCycleSource L β φ) := by
    simp [clockPhasedSource, clockCycleSource, integral_complex_ofReal]
  rw [zero_center hβ hg, scalar_phase hL hβ φ hφ, hstep, generator_cast, zero_label hβ, hsource] at hd
  simp only [gx, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at hd
  linear_combination hd

private theorem opening_le_zero_phase (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : Space)
    (φ : ℕ → ℝ) (hφ : ∀ j, |φ j| ≤ 1) (ha : Antitone φ) :
    ‖labelledInternalOpening L β (F16.latticePhase k) (fun j => (φ j : ℂ))‖ ≤
      ‖labelledInternalOpening L β (F16.latticePhase 0) (fun j => (φ j : ℂ))‖ := by
  let K (k : Space) := Auxiliary884.contraction L (F16.latticePhase k) β
  have hK (k : Space) (F : Shape) (b c : Site) : K k F b c =
      clockLabelledG L β F b c (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) := by
    rw [Auxiliary884.exteriorLabels_phase hβ]
    simp only [K, Auxiliary884.contraction, phase_eq]
  have hK₀ (F : Shape) (b c : Site) : K 0 F b c = (clockDeficit L β F 1 1 b c : ℂ) := by
    have hp (d : Site) : mFourier d (F19.rescaledTorusFrequency 1 0) = 1 := by
      rw [Auxiliary855.phase_eq]; simp
    rw [hK, clockLabelledG]
    simp [hp, Measure.real, Auxiliary884.exteriorLabels_mass hβ, ENNReal.toReal_ofReal,
      Auxiliary631.clockDeficit_nonneg hβ]
  have hKn (k : Space) (F : Shape) (b c : Site) :
      ‖K k F b c‖ ≤ clockDeficit L β F 1 1 b c := by
    rw [hK, clockLabelledG]
    let inst : IsFiniteMeasure (F18.exteriorLabels L β F b c) :=
      ⟨by rw [Auxiliary884.exteriorLabels_mass hβ]; exact ENNReal.ofReal_lt_top⟩
    simpa [Measure.real, Auxiliary884.exteriorLabels_mass hβ, ENNReal.toReal_ofReal
      (Auxiliary631.clockDeficit_nonneg hβ F b c)] using norm_integral_le_of_norm_le_const
        (μ := F18.exteriorLabels L β F b c) (Eventually.of_forall fun p : Site × Site =>
          Auxiliary23.norm_mFourier_apply_le (F19.rescaledTorusFrequency 1 k) (p.2 - p.1))
  let ψ : ℕ → ℂ := fun j => (φ j : ℂ)
  let J (ω : Config) (F : Shape) (b c : Site) :=
    ∑ e ∈ TreeWitnesses.toBonds F.sym2, if ω e = false then
      bondRate L e * (φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c))
    else 0
  have hJ (ω : Config) (F : Shape) (b c : Site) :
      Auxiliary884.jumpSum L ψ ω F b c = (J ω F b c : ℂ) := by
    unfold Auxiliary884.jumpSum J
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split <;> simp [ψ, *]
  have hJn (ω : Config) (F : Shape) (hF : (F : Set Site) = cluster ω 0)
      (b c : Site) (hb : b ∈ F) (hc : c ∈ F) : 0 ≤ J ω F b c := by
    have hbc : c ∈ cluster ω b := by
      rw [cluster_eq_of_mem (show b ∈ cluster ω 0 from hF ▸ hb), ← hF]
      exact hc
    refine Finset.sum_nonneg fun e _ => ?_
    split
    · exact mul_nonneg (Auxiliary631.bondRate_nonneg L e) (sub_nonneg.mpr
        (ha (pivotalDist_antitone (Auxiliary631.le_update_true ω e) hbc)))
    · exact le_rfl
  have hS (ω : Config) (F : Shape) :
      Auxiliary631.Sfun L β φ F ω =
        ∑ b ∈ F, ∑ c ∈ F, J ω F b c * clockDeficit L β F 1 1 b c := by
    let v (e : Bond) (b c : Site) : ℝ := if ω e = false then
      bondRate L e * (φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c))
      else 0
    let B := TreeWitnesses.toBonds F.sym2
    symm
    calc
      _ = ∑ b ∈ F, ∑ e ∈ B, ∑ c ∈ F, v e b c * clockDeficit L β F 1 1 b c := by
        simp only [J, Finset.sum_mul, B, v]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ e ∈ B, ∑ b ∈ F, ∑ c ∈ F, v e b c * clockDeficit L β F 1 1 b c :=
        Finset.sum_comm
      _ = _ := by
        unfold Auxiliary631.Sfun
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : ω e = false
        · simp only [he, ite_true, v, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
        · simp [he, v]
  let Q (ω : Config) := Auxiliary631.intl L β φ ω (cluster ω 0) /
    ((cluster ω 0).encard : ℝ≥0∞).toReal
  have hQ : Integrable Q (percolationMeasure L β) := by
    let B := (entryJ L * (1 + 1)) * Auxiliary629.cap L β
    refine (((Auxiliary545.moment hβ 0 4).1).const_mul B).mono'
      (Auxiliary631.aestronglyMeasurable_integrand L β φ) ?_
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    obtain ⟨F, hF⟩ := (hω 0).exists_finset_coe
    have hF1 : 1 ≤ (F.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, hF.symm ▸ mem_cluster_self ω 0⟩
    have hterm (b c : Site) : ‖J ω F b c * clockDeficit L β F 1 1 b c‖ ≤
        B * (F.card : ℝ) ^ 2 := by
      have hj := Auxiliary884.jump_bound hL (φ := ψ) (D := 1) one_pos.le
        (fun N => by simpa [ψ] using hφ N) ω F b c
      rw [hJ, Complex.norm_real] at hj
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Auxiliary631.clockDeficit_nonneg hβ F b c)]
      have hd := ENNReal.toReal_le_of_le_ofReal (Auxiliary629.cap_nonneg L β) (Auxiliary629.deficit_bound hβ F b c)
      have hp := ENNReal.toReal_ofReal (Auxiliary631.clockDeficit_nonneg hβ F b c)
      rw [hp] at hd
      calc
        _ ≤ ((entryJ L * (1 + 1)) * (F.card : ℝ) ^ 2) * Auxiliary629.cap L β :=
          mul_le_mul hj hd (Auxiliary631.clockDeficit_nonneg hβ F b c) (by positivity [entryJ_pos hL])
        _ = _ := by unfold B; ring
    change ‖Q ω‖ ≤ B * ((cluster ω 0).encard : ℝ≥0∞).toReal ^ 4
    simp only [Q, Auxiliary631.intl_eq, ← hF, finLift_coe, hS, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast]
    rw [norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    refine (div_le_self (norm_nonneg _) hF1).trans ?_
    calc
      _ ≤ ∑ _b ∈ F, ∑ _c ∈ F, B * (F.card : ℝ) ^ 2 :=
        (norm_sum_le ..).trans (Finset.sum_le_sum fun b _ =>
          (norm_sum_le ..).trans (Finset.sum_le_sum fun c _ => hterm b c))
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  let A (k : Space) (ω : Config) := (finLift (fun F =>
    ∑ b ∈ F, ∑ c ∈ F, Auxiliary884.jumpSum L ψ ω F b c * K k F b c) (cluster ω 0)) /
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ)
  have hA (k : Space) : labelledInternalOpening L β (F16.latticePhase k) ψ =
      ∫ ω, A k ω ∂percolationMeasure L β := by
    unfold labelledInternalOpening rootBracketComplex
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [Auxiliary884.jump_eq, A, K, Auxiliary884.contraction]
  have hA₀ : (∫ ω, A 0 ω ∂percolationMeasure L β) = Complex.ofReal (∫ ω, Q ω ∂percolationMeasure L β) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    obtain ⟨F, hF⟩ := (hω 0).exists_finset_coe
    simp only [A, Q, Auxiliary631.intl_eq, ← hF, finLift_coe, hJ, hK₀, hS,
      Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hA, hA, hA₀, Complex.norm_real]
  apply le_trans (norm_integral_le_of_norm_le hQ ?_) (le_abs_self _)
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  obtain ⟨F, hF⟩ := (hω 0).exists_finset_coe
  have hJp (b c : Site) (hb : b ∈ F) (hc : c ∈ F) := hJn ω F hF b c hb hc
  simp only [A, Q, Auxiliary631.intl_eq, ← hF, finLift_coe, hJ, hS, norm_div,
    Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine div_le_div_of_nonneg_right ((norm_sum_le ..).trans
    (Finset.sum_le_sum fun b hb => (norm_sum_le ..).trans
      (Finset.sum_le_sum fun c hc => ?_))) ENNReal.toReal_nonneg
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hJp b c hb hc)]
  exact mul_le_mul_of_nonneg_left (hKn k F b c) (hJp b c hb hc)

end
end Auxiliary2442

end Z6
