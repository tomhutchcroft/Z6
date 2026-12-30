module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Proofs.CenteredContactContractionAux
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Foundations.Brackets
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting

/-!
# Centered contact contraction: the fixed-intensity core

For a covariant mark bounded everywhere and orthogonal to the Fourier mark, the energy of the
contact operator is bounded by the operator-approximation error times the norm plus the
boundary-weight middle term.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary1020

variable {L : ℕ} {β : ℝ≥0}

theorem nsq_lt_top_of_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L) {g : Set Site → ℂ} {b : ℝ}
    (hg : ∀ K, ‖g K‖ ≤ b) : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
  have h1 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) ≤ ENNReal.ofReal b ^ 2 * 1 := by
    rw [← Auxiliary265.volumeBiased_one hβ, ← volumeBiased_const_mul hβ]
    refine Auxiliary265.volumeBiased_mono' fun K => ?_
    exact (pow_le_pow_left' (Auxiliary417.nnnorm_le_ofReal (hg K)) 2).trans_eq (mul_one _).symm
  exact h1.trans_lt (by simp [ENNReal.ofReal_lt_top])

theorem isCovariant_of_all {θ : UnitAddTorus (Fin 6)} {f : Set Site → ℂ}
    (hf : ∀ (x : Site) (A : Set Site), f ((· + x) '' A) = mFourier x θ * f A) :
    IsCovariant θ f := by
  intro A _ x
  have himg : (· + x) '' A = x +ᵥ A := by
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, add_comm _ _⟩
  rw [← himg]
  exact hf x A

/-- The Rayleigh form of the marked block on a centered mark is at most `τ` times its norm. -/
theorem inner_block_centered (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : UnitAddTorus (Fin 6)} {f : Set Site → ℂ} (hcov : IsCovariant θ f)
    (hfin : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
    (hcent : clusterInner L β (fourierMark θ) f = 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hop : ∀ g : Set Site → ℂ, IsCovariant θ g →
      volumeBiased L β (fun K => ‖g K‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 →
      clusterInner L β (fourierMark θ) g = 0 →
      volumeBiased L β (fun K => ‖markedBlock L β (fun _ _ _ _ => 1) g K‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal τ) :
    ‖clusterInner L β f (markedBlock L β (fun _ _ _ _ => 1) f)‖ ≤
      τ * (volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2)).toReal := by
  have hfin' : Auxiliary265.nsq L β f ≠ ⊤ := hfin.ne
  by_cases hz : Auxiliary265.nsq L β f = 0
  · rw [Auxiliary265.inner_eq_zero_of_nsq_zero hβ _ hz, norm_zero]
    have : (Auxiliary265.nsq L β f).toReal = 0 := by rw [hz]; simp
    change 0 ≤ τ * (Auxiliary265.nsq L β f).toReal
    rw [this]; simp
  set a := (Auxiliary265.nsq L β f).toReal with ha
  have ha0 : 0 < a := ENNReal.toReal_pos hz hfin'
  set s := Real.sqrt a with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 ha0
  have hss : s * s = a := Real.mul_self_sqrt ha0.le
  set B := markedBlock L β (fun _ _ _ _ => 1) with hB
  set g : Set Site → ℂ := fun K => (((s⁻¹ : ℝ)) : ℂ) * f K with hg
  have hgcov : IsCovariant θ g := by
    intro A hA x
    simp only [hg]
    rw [hcov A hA x]
    ring
  have hnf : Auxiliary265.nsq L β f = ENNReal.ofReal a := (ENNReal.ofReal_toReal hfin').symm
  have hgn : Auxiliary265.nsq L β g = 1 := by
    rw [hg, Auxiliary265.nsq_const_mul hβ, hnf]
    rw [show (‖(((s⁻¹ : ℝ)) : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖(((s⁻¹ : ℝ)) : ℂ)‖ from
      (ofReal_norm _).symm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_pow, hsdef, Real.sq_sqrt ha0.le,
      ← ENNReal.ofReal_mul (inv_nonneg.2 ha0.le), inv_mul_cancel₀ ha0.ne']
    simp
  have hgc : clusterInner L β (fourierMark θ) g = 0 := by
    rw [hg, Auxiliary265.inner_const_mul_right, hcent, mul_zero]
  have hsz : volumeBiased L β (fun K => ‖g K‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 := by
    change (Auxiliary265.nsq L β g) ^ (1 / 2 : ℝ) ≤ 1
    rw [hgn]; simp
  have hBg := hop g hgcov hsz hgc
  change (Auxiliary265.nsq L β (B g)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal τ at hBg
  have hBgfin : Auxiliary265.nsq L β (B g) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at hBg
    exact absurd (top_le_iff.1 hBg) ENNReal.ofReal_ne_top
  have hfg : f = fun K => ((s : ℝ) : ℂ) * g K := by
    funext K
    simp only [hg]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne']
    simp
  have hBf : B f = fun K => ((s : ℝ) : ℂ) * B g K := by
    conv_lhs => rw [hfg]
    exact Auxiliary265.markedBlock_const_mul _ _ _
  have hnBf : Auxiliary265.nsq L β (B f) = ENNReal.ofReal (s ^ 2) * Auxiliary265.nsq L β (B g) := by
    rw [hBf, Auxiliary265.nsq_const_mul hβ, show (‖((s : ℝ) : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖((s : ℝ) : ℂ)‖
      from (ofReal_norm _).symm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg hs.le]
  have hBffin : Auxiliary265.nsq L β (B f) ≠ ⊤ := by
    rw [hnBf]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBgfin
  have hcs := Auxiliary265.norm_inner_le hβ hfin' hBffin
  set b := (Auxiliary265.nsq L β (B g)).toReal with hbdef
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hbτ : b ^ (1 / 2 : ℝ) ≤ τ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBg
    rw [ENNReal.toReal_ofReal hτ, ← ENNReal.toReal_rpow] at this
    exact this
  have h1 : (Auxiliary265.nsq L β (B f)).toReal = s ^ 2 * b := by
    rw [hnBf, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have e1 : (s ^ 2) ^ (1 / 2 : ℝ) = s := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
  have e2 : (Auxiliary265.nsq L β f).toReal ^ (1 / 2 : ℝ) = s := by
    rw [← ha, hsdef, Real.sqrt_eq_rpow]
  rw [h1, Real.mul_rpow (by positivity) hb0, e1, e2] at hcs
  change ‖clusterInner L β f (B f)‖ ≤ τ * a
  calc _ ≤ s * (s * b ^ (1 / 2 : ℝ)) := hcs
    _ ≤ s * (s * τ) := by gcongr
    _ = τ * a := by rw [← hss]; ring

/-- The part of the proof valid for a fixed `β` below criticality. -/
theorem centered_core (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (h_w : ∀ (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ) (_hf : IsCovariant θ f)
        (_hb : ∃ c : ℝ, ∀ A, ‖f A‖ ≤ c) (m : ℝ) (_hm : 1 ≤ m),
        let κ := boundaryOverlapWeight L β
        let 𝓑 := markedBlock L β (fun _ _ _ _ => 1) f
        let diff (A : Set (Fin 6 → ℤ)) := conj (f A) *
          (contactOperator L β (contactOperator L β f) A - 𝓑 A)
        let middle := volumeBiased L β (fun A => κ A * (‖f A‖₊ : ℝ≥0∞) ^ 2)
        let supNorm := eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1) ⊤ (rootedLaw L β)
        Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * diff (cluster ω 0))
          (percolationMeasure L β) ∧ middle < ⊤ ∧
        (clusterInner L β f (fun A => contactOperator L β (contactOperator L β f) A - 𝓑 A)).re ≤
          middle.toReal ∧
        middle ≤ volumeBiased L β (fun A => κ A ^ m) ^ (1/m) * supNorm ^ (2/m) *
          volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) ^ (1-1/m))
    {θ : UnitAddTorus (Fin 6)} {f : Set Site → ℂ}
    (hfc : ∀ (x : Site) (A : Set Site), f ((· + x) '' A) = mFourier x θ * f A)
    {c : ℝ} (hfb : ∀ A, ‖f A‖ ≤ c)
    (hcent : clusterInner L β (fourierMark θ) f = 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hop : ∀ g : Set Site → ℂ, IsCovariant θ g →
      volumeBiased L β (fun K => ‖g K‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 →
      clusterInner L β (fourierMark θ) g = 0 →
      volumeBiased L β (fun K => ‖markedBlock L β (fun _ _ _ _ => 1) g K‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal τ) :
    volumeBiased L β (fun A => (‖contactOperator L β f A‖₊ : ℝ≥0∞) ^ 2) < ⊤ ∧
    (volumeBiased L β (fun A => (‖contactOperator L β f A‖₊ : ℝ≥0∞) ^ 2)).toReal ≤
      τ * (volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2)).toReal +
        (volumeBiased L β (fun A => boundaryOverlapWeight L β A * (‖f A‖₊ : ℝ≥0∞) ^ 2)).toReal ∧
    (volumeBiased L β (fun A => boundaryOverlapWeight L β A * (‖f A‖₊ : ℝ≥0∞) ^ 2) <  ⊤ ∧
      volumeBiased L β (fun A => boundaryOverlapWeight L β A * (‖f A‖₊ : ℝ≥0∞) ^ 2) ≤
        volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) *
          eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1) ⊤ (rootedLaw L β) ^
            (2 / (100 : ℝ)) *
          volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) ^ (1 - 1 / (100 : ℝ))) := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hfb ∅)
  have hb1 : ∀ K, ‖contactOperator L β f K‖ ≤ c * (flowG L β)⁻¹ :=
    Auxiliary417.contactOperator_bound' hL hβ f hfb
  have hb2 : ∀ K, ‖contactOperator L β (contactOperator L β f) K‖ ≤
      c * (flowG L β)⁻¹ * (flowG L β)⁻¹ :=
    Auxiliary417.contactOperator_bound' hL hβ _ hb1
  have hcov1 : ∀ (x : Site) (A : Set Site), contactOperator L β f ((· + x) '' A) =
      mFourier x θ * contactOperator L β f A := fun x A => contactOperator_covariant f hfc x A
  have hen := nsq_lt_top_of_bound hβ hb1
  have hf2 := nsq_lt_top_of_bound hβ hfb
  have hsa := (contactOperator_self_adjoint hL hβ θ f (contactOperator L β f) hfc hcov1 hf2 hen).1
  set energy := volumeBiased L β (fun A => (‖contactOperator L β f A‖₊ : ℝ≥0∞) ^ 2) with henergy
  have hE : energy.toReal = (clusterInner L β f
      (fun K => contactOperator L β (contactOperator L β f) K)).re := by
    have e1 : volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) *
        contactOperator L β f K) =
        ((volumeBiasedReal L β (fun K => ‖contactOperator L β f K‖ ^ 2) : ℝ) : ℂ) := by
      rw [← volumeBiasedComplex_ofReal]
      congr 1
      funext _ K
      rw [Complex.conj_mul']
      push_cast
      rfl
    have e2 := Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun K => ‖contactOperator L β f K‖ ^ 2)
      (fun K => by positivity)
    have e3 : (volumeBiased L β fun K => ENNReal.ofReal (‖contactOperator L β f K‖ ^ 2)) =
        energy := by
      refine congrArg (volumeBiased L β) (funext fun K => ?_)
      rw [Auxiliary214.ofReal_norm_sq, eNorm_eq_nnNorm]
    rw [e3] at e2
    show energy.toReal = (volumeBiasedComplex L β _).re
    rw [hsa, e1, Complex.ofReal_re, e2]
  have hmeas : AEStronglyMeasurable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (conj (f (cluster ω 0)) * contactOperator L β (contactOperator L β f) (cluster ω 0)))
      (percolationMeasure L β) :=
    Auxiliary265.aestronglyMeasurable_comp_cluster hβ (fun K => (((K.encard : ℝ≥0∞).toReal : ℂ) *
      (conj (f K) * contactOperator L β (contactOperator L β f) K)))
  have hT2int : Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (conj (f (cluster ω 0)) * contactOperator L β (contactOperator L β f) (cluster ω 0)))
      (percolationMeasure L β) := by
    refine Integrable.mono' ((Auxiliary49.integrable_root_card hβ).mul_const
      (c * (c * (flowG L β)⁻¹ * (flowG L β)⁻¹))) hmeas (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact mul_le_mul (hfb _) (hb2 _) (norm_nonneg _) hc0
  obtain ⟨hI, hmid, hre, hbd⟩ := h_w θ f (isCovariant_of_all hfc) ⟨c, hfb⟩ 100 (by norm_num)
  set 𝓑 := markedBlock L β (fun _ _ _ _ => 1) f with h𝓑
  have hprod : Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (conj (f (cluster ω 0)) * 𝓑 (cluster ω 0))) (percolationMeasure L β) := by
    refine (hT2int.sub hI).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  have hsplit : clusterInner L β f (fun K => contactOperator L β (contactOperator L β f) K) =
      clusterInner L β f 𝓑 + clusterInner L β f
        (fun A => contactOperator L β (contactOperator L β f) A - 𝓑 A) := by
    unfold clusterInner volumeBiasedComplex
    rw [← add_div, ← integral_add hprod hI]
    congr 2
    funext ω
    ring
  have hblock := inner_block_centered hβ (isCovariant_of_all hfc) hf2 hcent hτ hop
  have hk : (fun A => boundaryOverlapWeight L β A ^ (100 : ℝ)) =
      fun A => boundaryOverlapWeight L β A ^ (100 : ℕ) := by
    funext A
    rw [← ENNReal.rpow_natCast]
    norm_num
  rw [hk] at hbd
  refine ⟨hen, ?_, hmid, hbd⟩
  rw [hE, hsplit, Complex.add_re]
  have := (Complex.re_le_norm (clusterInner L β f 𝓑)).trans hblock
  linarith

end Auxiliary1020
end Z6

end
