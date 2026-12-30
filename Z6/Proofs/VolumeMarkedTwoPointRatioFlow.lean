module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram

public import Z6.Evolution.AttachmentNormalizationAux
import Z6.Proofs.VolumeMarkedTwoPointRatioFlowAux3
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.PhiBounds
import Z6.Evolution.ContactoperatorSelfAdjoint
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.ContactoperatorSelfAdjointAux2
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.RootedLaw
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.MarkedRowCrudeSquareBoundAux

/-! # Evolution of the volume-marked profile ratio -/

public section

open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary832

open Auxiliary2965 (Site Config size measurable_size)

/-- A cluster function dominated by `C * |K|^2` is integrable for the root-cluster law. -/
theorem integrable_cluster_of_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : Set Site → E) (C : ℝ) (hF : ∀ A, ‖F A‖ ≤ C * (size A).toReal ^ 2) :
    Integrable (fun ω => F (cluster ω 0)) (percolationMeasure L β) := by
  have hm : AEStronglyMeasurable (fun ω => F (cluster ω 0)) (percolationMeasure L β) := by
    apply ((measurable_lift_set (fun A => F A)).comp
      (Bridge.measurable_cluster 0)).aestronglyMeasurable.congr
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hf
    obtain ⟨A, hA⟩ := (hf 0).exists_finset_coe
    simp only [← hA, finLift_coe, Function.comp_apply]
  have hI := integrable_toReal_of_lintegral_ne_top
    ((measurable_size 0).pow_const 2).aemeasurable (volumeMoment_lt_top hβ 2).ne
  refine (hI.const_mul C).mono' hm (ae_of_all _ fun ω => ?_)
  rw [ENNReal.toReal_pow]
  exact hF _

/-- Integrability for the rooted law from integrability of the size-weighted function. -/
theorem integrable_rootedLaw_of {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (u : Set Site → E)
    (hu : Integrable (fun ω => (size (cluster ω 0)).toReal • u (cluster ω 0))
      (percolationMeasure L β)) :
    Integrable (fun p : Set Site × Site => u p.1) (rootedLaw L β) := by
  refine ⟨(Auxiliary257.aemeasurable_rootedLaw L β _).aestronglyMeasurable, ?_⟩
  change (∫⁻ p, ‖u p.1‖ₑ ∂rootedLaw L β) < ⊤
  rw [Auxiliary257.lintegral_fst_rootedLaw hβ (fun A => ‖u A‖ₑ), volumeBiased]
  have heq : ∀ᵐ ω ∂percolationMeasure L β,
      ‖(size (cluster ω 0)).toReal • u (cluster ω 0)‖ₑ =
        ((cluster ω 0).encard : ℝ≥0∞) * ‖u (cluster ω 0)‖ₑ := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    rw [eNorm_smul, Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
    change ENNReal.ofReal (size (cluster ω 0)).toReal * _ = size (cluster ω 0) * _
    rw [ENNReal.ofReal_toReal hω]
  rw [← lintegral_congr_ae heq]
  exact (ENNReal.div_ne_top hu.2.ne
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne').lt_top

end Auxiliary832

open Auxiliary832
open Auxiliary2965 (Site Config size measurable_size)

theorem volume_marked_two_point_ratio_flow_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (_instF : Fintype Λ) (_instD : DecidableEq Λ)
      (J : Sym2 Λ → ℝ) (_hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (_hβ : 0 ≤ β),
      let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
        ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
      let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
        open Classical in
        Finset.univ.image fun x => Finset.univ.filter fun y =>
          Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
      let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
      let gen : Finset (Finset Λ) → ℝ := fun π =>
        (1 / 2) * ∑ p ∈ π.offDiag,
          W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
      HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (∀ k : ℕ, 1 ≤ k →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
        ((rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    vRate L β = 3 * vbCov L β (attachRate L β 1)
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_fourier_attachment_second_evolution : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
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
    (h_sigma_transform_eq_rayleigh : ∀ (L : ℕ) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    Summable (fun z => sigmaLaw L β z) ∧
    (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
      volumeBiasedComplex L β (fun _ K =>
        conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
    volumeBiasedComplex L β (fun _ K =>
        conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
      markRayleigh L β θ * (phi L β θ : ℂ))
    (h_box_truncation : ∀ L : ℕ,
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
    (_h_subcritical_uniform_integrability :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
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
              ∂percolationMeasure L β) atTop (𝓝 0)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let X := fourierMark θ
    let Z := normalizedVolume L β
    let D (j : ℕ) := finLift (attachRate L β j)
    let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
    let inner := clusterInner L β
    let f₁ (A : Set (Fin 6 → ℤ)) := Z A * (D 1 A - 1) * ‖X A‖ ^ 2
    let e₁ := volumeBiasedReal L β f₁ + 2 * (inner (ZX 1) (markResidual L β θ)).re
    let q (b : ℝ) := (markedKernelHat L b.toNNReal θ).re
    let ratio (b : ℝ) := q b / phi L b.toNNReal θ ^ 2
    Integrable (fun q => f₁ q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (ZX 1 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
    DifferentiableWithinAt ℝ ratio (Set.Ici 0) β ∧
    timeDeriv L ratio β = -vRate L β * ratio β + e₁ / phi L β θ ^ 2 := by
  intro X Z Dd ZX inner f₁ e₁ q ratio
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hβ
  have hβ0 : (0 : ℝ) ≤ β := β.coe_nonneg
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hχ := chiReal_pos hβ'
  obtain ⟨upper, hub, hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  obtain ⟨_, hmean, _, hsecond, hv, _⟩ := h_moment_generator L hL β hβ
  have hG := Auxiliary45.flowG_pos_of_attachment_mean hβ hmean
  have hD1 := Auxiliary45.finLift_attachRate_one_bounds hL hβ hG
  let D := flowG L β * chiReal L β ^ 2
  let S := flowG L β * chiReal L β
  have hD : 0 < D := mul_pos hG (sq_pos_of_pos hχ)
  have hS : 0 < S := mul_pos hG hχ
  have hmarkAt (t : ℝ≥0) (ht : (t : ℝ≥0∞) < criticalIntensity L) :=
    mark_residual_and_kernel_identities_of_inputs
      (fun _ hL' _ hβ'' => attachment_normalization hL' hβ'')
      (fun _ _ hβ'' θ' => fourier_mark_norm hβ'' θ') hL ht θ
  have hmark := hmarkAt β hβ
  have hnear := (ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hβ')
  have hnear' : ∀ᶠ t in 𝓝[Ici 0] (β : ℝ), ENNReal.ofReal t < criticalIntensity L ∧ 0 ≤ t :=
    (hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hQ : (fun b : ℝ => (markedKernelHat L b.toNNReal θ).re) =ᶠ[𝓝[Ici 0] (β : ℝ)]
      fun t => latticeScore L (markedScore θ) t / secondMass L t := by
    filter_upwards [hnear'] with t ⟨ht', ht0⟩
    exact (marked_ratio ht' θ (hmarkAt t.toNNReal ht').2.2.2.2.1).trans
      (by simp [Real.coe_toNNReal t ht0])
  have hQβ := hQ.eq_of_nhdsWithin (Set.mem_Ici.2 hβ0)
  have hW : (markedKernelHat L β θ).re =
      volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re hmark.2.2.2.2.1
  have hbox : ∀ (m R : ℕ) (x : Site) (ω : Config), (∀ i, |x i| + R + L ≤ (m : ℤ)) →
      (∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) →
        cluster (window (Finset.Icc ((fun _ => -(m : ℤ)) : Site) (fun _ => (m : ℤ))) ω) x =
          cluster ω x := by
    intro m R y η hmargin hins
    classical
    have he : window (Finset.Icc ((fun _ => -(m : ℤ)) : Site) (fun _ => (m : ℤ))) η =
        fun e => if ∀ a ∈ e.1, ∀ i, |a i| ≤ (m : ℤ) then η e else false := by
      funext e
      simp only [window, mem_sites]
    rw [he]
    exact ((h_box_truncation L).1 m R y η hmargin).2 hins
  have hn := lattice_hasDerivWithinAt h_merger_generator_deriv 2 (by norm_num) hL hbox
    (score_bound θ) (ENNReal.coe_lt_coe.mp hub) hu (volumeMoment_lt_top hu 3)
  have hg2 := biased_square_finite hβ (fourierMark θ) 1 (by simp) 0 (fun A => by
    rw [pow_zero, mul_one, ← ofReal_norm]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (mark_norm_le θ A))
  have hf2 := biased_square_finite hβ (scaledMark L β θ) (ENNReal.ofReal (zetaReal L β)⁻¹)
    ENNReal.ofReal_lt_top 1 (fun A => by
      rw [← ofReal_norm, scaledMark, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
        (mark_norm_le θ A))).trans ?_
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), pow_one]
      exact mul_le_mul_right ENNReal.ofReal_toReal_le _)
  have hf (x : Site) (A : Set Site) : scaledMark L β θ ((· + x) '' A) =
      mFourier x θ * scaledMark L β θ A := by
    simp only [scaledMark, fourierMark_translate, size, (add_left_injective x).encard_image]
    ring
  have hpair := (contactOperator_self_adjoint_of_inputs h_moment_generator
    cluster_conditioning_indep hL hβ θ (scaledMark L β θ)
    (fourierMark θ) hf (fourierMark_translate θ) hf2 hg2).2
  have hB : volumeBiasedComplex L β (fun _ A =>
      conj (scaledMark L β θ A) * contactOperator L β (fourierMark θ) A) = biasedCross L β θ := by
    simp only [biasedCross, scaledMark, map_mul, Complex.conj_ofReal]
  rw [hB] at hpair
  change biasedCross L β θ = (D : ℂ)⁻¹ * _ at hpair
  have hcross : (∫ ω, clusterRow L (crossMark θ) ω ∂percolationMeasure L β) =
      ((D * zetaReal L β : ℝ) : ℂ) * biasedCross L β θ := by
    simp only [cross_integral hβ, Auxiliary45.pairTerm_eq, hpair, Complex.ofReal_mul]
    rw [mul_assoc, mul_left_comm (D : ℂ), ← mul_assoc (D : ℂ),
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hD.ne'), one_mul]
  have hmval : secondMass L β = chiReal L β * zetaReal L β := by
    simpa only [secondMass, Real.toNNReal_coe] using volumeSecondMoment_toReal_eq hβ
  have hm0 : 0 < secondMass L β := hmval ▸ mul_pos hχ hζ
  have hprod : D * zetaReal L β = secondMass L β * S := by rw [hmval]; dsimp [D, S]; ring
  have hn' : HasDerivWithinAt (latticeScore L (markedScore θ))
      (secondMass L β * S * ((markedKernelHat L β θ).re + correction L β θ +
        2 * (biasedCross L β θ).re)) (Ici 0) (β : ℝ) := hn.congr_deriv (by
    rw [latticeFlux_split hL hβ, diagonal_integral hL hβ θ hD.le (fun A => (hD1 A).1)
      (hsecond (markWeight θ) (markWeight_translate θ)), hcross, Complex.re_ofReal_mul,
      biasedDiag_eq hβ θ _ hD1 hmark.2.2.2.1, ← hW, hprod]
    ring)
  have hchi := Auxiliary2966.chi_derivative hS.ne'
  have hlog' := hv.hasDerivWithinAt.congr_deriv
    (show _ = vRate L β * S by
      rw [vRate, timeDeriv_eq _ hβ0 hβ', div_mul_cancel₀ _ hS.ne'])
  have hV := hlog'.exp
  rw [Real.exp_log (flowV_pos hβ')] at hV
  have hV' := hV.congr_of_eventuallyEq
    (hnear'.mono fun t ht => (Real.exp_log (flowV_pos ht.1)).symm)
    (Real.exp_log (flowV_pos hβ')).symm
  have hmeq (t : ℝ) (ht : ENNReal.ofReal t < criticalIntensity L) :
      secondMass L t = flowV L t * chiReal L t ^ 3 := by
    unfold secondMass flowV zetaReal
    field_simp [(chiReal_pos ht).ne']
  have hm := (hV'.mul (hchi.fun_pow 3)).congr_of_eventuallyEq
    (hnear'.mono fun t ht => hmeq t ht.1) (hmeq β hβ')
  have hm' : HasDerivWithinAt (secondMass L) (secondMass L β * ((3 + vRate L β) * S))
      (Ici 0) (β : ℝ) := by
    apply hm.congr_deriv
    rw [hmeq β hβ']
    ring
  have hq := (hn'.fun_div hm' hm0.ne').congr_of_eventuallyEq hQ hQβ
  have hqd : HasDerivWithinAt (fun b : ℝ => (markedKernelHat L b.toNNReal θ).re)
      (S * (correction L β θ + 2 * (biasedCross L β θ).re -
        (2 + vRate L β) * (markedKernelHat L β θ).re)) (Ici 0) (β : ℝ) := by
    refine hq.congr_deriv ?_
    have hqs : latticeScore L (markedScore θ) β = (markedKernelHat L β θ).re * secondMass L β := by
      have := hQβ
      simp only [Real.toNNReal_coe] at this
      rw [this]
      field_simp
    rw [hqs]
    field_simp
    ring
  obtain ⟨_, _, _, hφd, _, hφt, _⟩ := h_fourier_attachment_second_evolution L hL β hβ θ
  have hσ := h_sigma_transform_eq_rayleigh L β hβ θ
  have hωβ : (∑' z, (sigmaLaw L (β : ℝ) z : ℂ) • mFourier z θ).re =
      (markRayleigh L β θ).re * phi L β θ := by
    rw [hσ.2.1, hσ.2.2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hφb := phi_bounds hL hβ θ
  have hφpos : 0 < phi L β θ := lt_of_lt_of_le hφb.2.2.1 hφb.2.2.2
  have hφpos' : 0 < phi L (β : ℝ).toNNReal θ := by simpa only [Real.toNNReal_coe] using hφpos
  have hφeq : derivWithin (fun b : ℝ => phi L b.toNNReal θ) (Ici 0) (β : ℝ) =
      ((markRayleigh L β θ).re * phi L β θ - phi L β θ) * S := by
    have h := hφt
    beta_reduce at h
    rw [timeDeriv_eq _ hβ0 hβ', hωβ, div_eq_iff hS.ne'] at h
    simpa only [Real.toNNReal_coe] using h
  have hφ' := hφd.hasDerivWithinAt
  have hrat := hqd.fun_div (hφ'.fun_pow 2) (pow_ne_zero 2 hφpos'.ne')
  have hc : volumeBiasedReal L β f₁ = correction L β θ := by
    unfold correction volumeBiasedReal
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hf
    obtain ⟨A, hA⟩ := (hf 0).exists_finset_coe
    simp only [f₁, Z, Dd, X, ← hA, finLift_coe, normalizedVolume,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  have hin : inner (ZX 1) (markResidual L β θ) = volumeBiasedComplex L β (fun _ A =>
      (((size A).toReal / zetaReal L β : ℝ) : ℂ) * conj (fourierMark θ A) *
        markResidual L β θ A) := by
    show clusterInner L β (ZX 1) (markResidual L β θ) = _
    unfold clusterInner
    congr 1
    funext _ A
    simp only [ZX, Z, X, normalizedVolume, size, pow_one, map_mul, Complex.conj_ofReal]
  have he₁ : e₁ = correction L β θ + 2 * ((biasedCross L β θ).re -
      (markRayleigh L β θ).re * (markedKernelHat L β θ).re) := by
    show volumeBiasedReal L β f₁ + 2 * (inner (ZX 1) (markResidual L β θ)).re = _
    rw [hc, hin, residual_eq hL hβ θ, hW]
  have hratβ : ratio β = (markedKernelHat L β θ).re / phi L β θ ^ 2 := by
    simp only [ratio, q, Real.toNNReal_coe]
  have hrat' : HasDerivWithinAt ratio
      (S * (e₁ - vRate L β * (markedKernelHat L β θ).re) / phi L β θ ^ 2) (Ici 0) (β : ℝ) := by
    refine hrat.congr_deriv ?_
    simp only [Real.toNNReal_coe]
    rw [hφeq, he₁]
    field_simp
    ring
  refine ⟨?_, ?_, hrat'.differentiableWithinAt, ?_⟩
  · refine integrable_rootedLaw_of hβ f₁ ?_
    refine integrable_cluster_of_bound hβ (fun A => (size A).toReal • f₁ A)
      (((flowG L β)⁻¹ + 1) / zetaReal L β) fun A => ?_
    have h1 := hD1 A
    have hx := mark_norm_le θ A
    have hs : 0 ≤ (size A).toReal := ENNReal.toReal_nonneg
    have hg : 0 ≤ (flowG L β)⁻¹ := h1.1.trans h1.2
    simp only [f₁, Z, Dd, X, normalizedVolume, smul_eq_mul, Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (div_nonneg hs hζ.le), abs_of_nonneg (sq_nonneg ‖fourierMark θ A‖)]
    have hd : |finLift (attachRate L β 1) A - 1| ≤ (flowG L β)⁻¹ + 1 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2]
    have hx2 : ‖fourierMark θ A‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    calc (size A).toReal * ((size A).toReal / zetaReal L β *
          |finLift (attachRate L β 1) A - 1| * ‖fourierMark θ A‖ ^ 2)
        ≤ (size A).toReal * ((size A).toReal / zetaReal L β * ((flowG L β)⁻¹ + 1) * 1) := by
          gcongr
      _ = ((flowG L β)⁻¹ + 1) / zetaReal L β * (size A).toReal ^ 2 := by ring
  · refine integrable_rootedLaw_of hβ (fun A => conj (ZX 1 A) * markResidual L β θ A) ?_
    refine integrable_cluster_of_bound hβ
      (fun A => (size A).toReal • (conj (ZX 1 A) * markResidual L β θ A))
      (((flowG L β)⁻¹ + ‖markRayleigh L β θ‖) / zetaReal L β) fun A => ?_
    have hx := mark_norm_le θ A
    have hT := Auxiliary214.norm_contactOperator_fourierMark_le hL hβ θ A
    have hs : 0 ≤ (size A).toReal := ENNReal.toReal_nonneg
    have hN : ‖markResidual L β θ A‖ ≤ (flowG L β)⁻¹ + ‖markRayleigh L β θ‖ := by
      unfold markResidual
      calc _ ≤ ‖contactOperator L β (fourierMark θ) A‖ +
            ‖markRayleigh L β θ * fourierMark θ A‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_mul]
          gcongr
          exact mul_le_of_le_one_right (norm_nonneg _) hx
    have hZ : ‖(ZX 1 A)‖ = (size A).toReal / zetaReal L β * ‖fourierMark θ A‖ := by
      simp only [ZX, Z, X, normalizedVolume, pow_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hs hζ.le)]
    rw [norm_smul, norm_mul, RCLike.norm_conj, hZ, Real.norm_of_nonneg hs]
    calc (size A).toReal * ((size A).toReal / zetaReal L β * ‖fourierMark θ A‖ *
          ‖markResidual L β θ A‖)
        ≤ (size A).toReal * ((size A).toReal / zetaReal L β * 1 *
          ((flowG L β)⁻¹ + ‖markRayleigh L β θ‖)) := by
          gcongr
      _ = ((flowG L β)⁻¹ + ‖markRayleigh L β θ‖) / zetaReal L β * (size A).toReal ^ 2 := by ring
  · rw [timeDeriv_eq _ hβ0 hβ', hrat'.derivWithin (uniqueDiffOn_Ici 0 β hβ0), hratβ]
    show S * _ / _ / S = _
    field_simp
    ring
