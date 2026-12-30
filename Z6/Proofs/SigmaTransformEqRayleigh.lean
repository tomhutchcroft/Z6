module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# The joining-pair transform equals the Rayleigh quotient

sec:spatial
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary829

theorem sigma_neg (L : ℕ) (β : ℝ≥0) (z : Fin 6 → ℤ) :
    sigmaLaw L β (-z) = sigmaLaw L β z := by
  unfold sigmaLaw
  simp only [twoPoint_neg]

theorem sigma_summable {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : Summable (fun z => sigmaLaw L b z) := by
  have hm := Auxiliary415.hmean_of hL hb
  have hG := Auxiliary49.flowG_pos_of_mean_one hb hm
  have hσ := Auxiliary103.sigma_nonneg hL hb hG hm
  have hmass := Auxiliary103.sigma_mass hL hb hG hm
  have hfin : (∑' z, ENNReal.ofReal (sigmaLaw L b z)) ≠ ⊤ := by rw [hmass]; simp
  simpa only [fun z => ENNReal.toReal_ofReal (hσ z)] using ENNReal.summable_toReal hfin

theorem conj_sigma_transform (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    conj (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ) =
      ∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ := by
  have h1 : conj (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ) =
      ∑' z, (sigmaLaw L β z : ℂ) • mFourier (-z) θ := by
    rw [Complex.conj_tsum]
    refine tsum_congr fun z => ?_
    rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, mFourier_neg]
  rw [h1]
  rw [← (Equiv.neg (Fin 6 → ℤ)).tsum_eq]
  refine tsum_congr fun z => ?_
  simp only [Equiv.neg_apply, sigma_neg, neg_neg]

theorem interaction_zero_left (x : Fin 6 → ℤ) : interaction 0 x = 0 := by
  unfold interaction
  split_ifs with h
  · exact absurd (by
      funext i
      have := h.2 i
      simp only [Nat.cast_zero, abs_nonpos_iff] at this
      simpa using this) h.1
  · rfl

theorem percolationMeasure_zero_left (β : ℝ≥0) :
    percolationMeasure 0 β = percolationMeasure 0 0 := by
  unfold percolationMeasure
  congr 1
  funext e
  congr 2
  simp only [interaction_zero_left]
  rcases e with ⟨e, -⟩
  induction e using Sym2.ind with
  | _ x y => simp

theorem sigma_zero_left (β : ℝ≥0) (z : Fin 6 → ℤ) : sigmaLaw 0 β z = 0 := by
  unfold sigmaLaw
  have : (fun b : ℝ => (twoPoint 0 b.toNNReal z).toReal) =
      fun _ => (twoPoint 0 0 z).toReal := by
    funext b
    simp only [twoPoint, percolationMeasure_zero_left]
  rw [this]
  simp

theorem mergeRate_zero_left (A B : Set (Fin 6 → ℤ)) : mergeRate 0 A B = 0 := by
  simp [mergeRate, interaction_zero_left]

theorem contactOperator_zero_left (β : ℝ≥0) (f : Set (Fin 6 → ℤ) → ℂ)
    (K : Set (Fin 6 → ℤ)) : contactOperator 0 β f K = 0 := by
  simp [contactOperator, finLift, mergeRate_zero_left]

private theorem inner_zero_of_phi_zero {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (hphi : phi L β θ = 0) :
    clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) = 0 := by
  obtain ⟨hn, -⟩ := Auxiliary265.nsq_fourierMark hβ θ
  have hX : Auxiliary265.nsq L β (fourierMark θ) ≠ ⊤ := by rw [hn]; exact ENNReal.ofReal_ne_top
  have hX' : volumeBiased L β (fun A => ‖fourierMark θ A‖ₑ ^ 2) < ⊤ :=
    lt_top_iff_ne_top.mpr hX
  have hT : Auxiliary265.nsq L β (contactOperator L β (fourierMark θ)) ≠ ⊤ := by
    have h := Auxiliary140.contact_sq_le hL hβ (θ := θ) (fourierMark θ)
      (Auxiliary265.isCovariant_fourierMark θ) hX'
    exact (h.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hX')).ne
  have h := Auxiliary265.norm_inner_le hβ hX hT
  rw [hn, hphi, ENNReal.ofReal_zero, ENNReal.toReal_zero, Real.zero_rpow (by norm_num),
    zero_mul] at h
  exact norm_le_zero_iff.mp h

end Auxiliary829

/-- Conditional form of `sigma_transform_eq_rayleigh`: the five inputs are premises. -/
theorem sigma_transform_eq_rayleigh_of_inputs
    (_h_contactOperator_self_adjoint : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
      (f g : Set (Fin 6 → ℤ) → ℂ)
      (_hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + x) '' A) = mFourier x θ * f A)
      (_hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), g ((· + x) '' A) = mFourier x θ * g A)
      (_hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
      (_hg2 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤),
      volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
          volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) * g K) ∧
      volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
        ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
          rootBracketComplex L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (((A.encard : ℝ≥0∞).toReal : ℂ) *
                  ((((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ)) *
                  ((mergeRate L A B).toReal : ℂ)) *
                (conj (f A) * g B)))
    (_h_fourier_mark_norm : ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (θ : UnitAddTorus (Fin 6)),
      volumeBiasedReal L β (fun A =>
          ‖(((A.encard : ℝ≥0∞).toReal : ℂ))⁻¹ * ∑' x : A, mFourier (x : Fin 6 → ℤ) θ‖ ^ 2) =
        phi L β θ)
    (_h_merger_generator_deriv : ∀ (Λ : Type*) (_instF : Fintype Λ) (_instD : DecidableEq Λ)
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
    (_h_box_truncation : ∀ (L : ℕ),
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
    (_h_subcritical_uniform_integrability : ∀ {L : ℕ} (_hL : 1 ≤ L) {β₂ : ℝ≥0}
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
    {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    Summable (fun z => sigmaLaw L β z) ∧
    (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
      volumeBiasedComplex L β (fun _ K =>
        conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
    volumeBiasedComplex L β (fun _ K =>
        conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
      markRayleigh L β θ * (phi L β θ : ℂ) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hV : volumeBiasedComplex 0 β (fun _ K =>
        conj (fourierMark θ K) * contactOperator 0 β (fourierMark θ) K) = 0 := by
      simp [Auxiliary829.contactOperator_zero_left, volumeBiasedComplex]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Auxiliary829.sigma_zero_left]
      exact summable_zero
    · rw [hV]
      simp [Auxiliary829.sigma_zero_left]
    · rw [hV]
      simp [markRayleigh, hV]
  · obtain ⟨-, hσ⟩ := Auxiliary140.sigma_pairing hL hβ θ
    have hS : (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ) =
        clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) := by
      rw [← hσ]
      exact (Complex.conj_eq_iff_re.mp (Auxiliary829.conj_sigma_transform L β θ)).symm
    refine ⟨Auxiliary829.sigma_summable hL hβ, hS, ?_⟩
    by_cases hφ : phi L β θ = 0
    · have h0 := Auxiliary829.inner_zero_of_phi_zero hL hβ θ hφ
      change clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) = _
      rw [h0, hφ]
      simp
    · exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hφ)).symm

end Z6

end
