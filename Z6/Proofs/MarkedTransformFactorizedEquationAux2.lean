module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec10
public import Z6.Foundations.Rerooting
public import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.TwoPoint
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Foundations.TwoPoint.Translation
import Z6.Evolution.FutureFourierMarkTransportAux
import TauCeti.Analysis.Fourier.Monomial

/-!
# Marked transform factorized equation: rerooting of Fourier marks

Mass transport identity `Ê[s · X_(-θ)] = Ê[s]` for a covariant `s` of frequency `θ`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary807

theorem mFourier_torus_neg (x : Fin 6 → ℤ) (θ : UnitAddTorus (Fin 6)) :
    mFourier x (-θ) = conj (mFourier x θ) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_apply, smul_neg, fourier_neg', fourier_apply]

abbrev Site := Fin 6 → ℤ

theorem mFourier_torus_add (x : Fin 6 → ℤ) (θ θ' : UnitAddTorus (Fin 6)) :
    mFourier x (θ + θ') = mFourier x θ * mFourier x θ' := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add]
  rfl

theorem mFourier_torus_zero (x : Fin 6 → ℤ) : mFourier x (0 : UnitAddTorus (Fin 6)) = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [fourier_apply, smul_zero, AddCircle.toCircle_zero]
  rfl

theorem mFourier_torus_sum {ι : Type*} (x : Fin 6 → ℤ) (h : ι → UnitAddTorus (Fin 6))
    (J : Finset ι) : mFourier x (∑ i ∈ J, h i) = ∏ i ∈ J, mFourier x (h i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [mFourier_torus_zero]
  | insert a J ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, mFourier_torus_add, ih]

theorem fourierMark_torus_neg (θ : UnitAddTorus (Fin 6)) (A : Set Site) :
    fourierMark (-θ) A = conj (fourierMark θ A) := by
  unfold fourierMark
  rw [map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_tsum]
  simp_rw [mFourier_torus_neg]

theorem fourierMark_translate (θ : UnitAddTorus (Fin 6)) (z : Site) (A : Set Site) :
    fourierMark θ ((· + z) '' A) = mFourier z θ * fourierMark θ A := by
  let e := (Equiv.addRight z).image A
  have he : ((· + z) '' A) = (Equiv.addRight z) '' A := rfl
  rw [fourierMark, he, (Equiv.addRight z).injective.encard_image,
    ← e.tsum_eq]
  change _ * (∑' x : A, mFourier (x.1 + z) θ) = _
  simp only [fourierMark, mFourier_add]
  rw [tsum_mul_right]
  ring

theorem encard_toReal_eq_card (A : Set Site) :
    ((A.encard : ℝ≥0∞)).toReal = (Nat.card A : ℝ) := by
  by_cases hA : A.Finite
  · rw [← hA.cast_ncard_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast, Nat.card_coe_set_eq]
  · have h1 : A.encard = ⊤ := Set.encard_eq_top_iff.mpr hA
    have : Infinite A := Set.infinite_coe_iff.mpr hA
    rw [h1, ENat.toENNReal_top, ENNReal.toReal_top, Nat.card_eq_zero_of_infinite]
    simp

theorem measurable_cluster_comp (H : Set Site → ℂ) (hH : ∀ A, ¬A.Finite → H A = 0) (x : Site) :
    Measurable fun ω : Bond → Bool => H (cluster ω x) := by
  classical
  have := Auxiliary45.measurable_pair_of_zero_infinite (R := ℂ)
    (fun A B => if A = B then H A else 0) (fun A B hA => by
      by_cases h : A = B
      · subst h; simp [hH A hA]
      · simp [h])
    (fun A B hB => by
      by_cases h : A = B
      · subst h; simp [hH A hB]
      · simp [h]) x x
  simpa using this

/-- The mass transport kernel for rerooting a covariant test. -/
noncomputable def tR (s : Set Site → ℂ) (ω : Bond → Bool) (x y : Site) : ℂ :=
  open Classical in
  if y ∈ cluster ω x then s ((· + (-x)) '' cluster ω x) else 0

theorem image_add_infinite {A : Set Site} (hA : ¬A.Finite) (x : Site) :
    ¬((· + x) '' A).Finite := fun h =>
  hA ((Set.finite_image_iff (add_left_injective x).injOn).mp h)

theorem tR_measurable (s : Set Site → ℂ) (hs0 : ∀ A, ¬A.Finite → s A = 0) (x y : Site) :
    Measurable fun ω : Bond → Bool => tR s ω x y := by
  classical
  unfold tR
  exact measurable_cluster_comp (fun A => if y ∈ A then s ((· + (-x)) '' A) else 0)
    (fun A hA => by
      by_cases hy : y ∈ A
      · simp only [hy, ↓reduceIte]
        exact hs0 _ (image_add_infinite hA _)
      · simp only [hy, ↓reduceIte]) x

theorem tR_shift (s : Set Site → ℂ) (ω : Bond → Bool) (z x y : Site) :
    tR s (shiftConfig z ω) (x + z) (y + z) = tR s ω x y := by
  classical
  unfold tR
  rw [cluster_shiftConfig]
  have hmem : y + z ∈ (· + z) '' cluster ω x ↔ y ∈ cluster ω x :=
    (add_left_injective z).mem_set_image
  have himg : (· + (-(x + z))) '' ((· + z) '' cluster ω x) = (· + (-x)) '' cluster ω x := by
    rw [Set.image_image]
    congr 1
    funext c
    abel
  simp only [hmem, himg]

theorem tR_out (s : Set Site → ℂ) (ω : Bond → Bool) :
    (∑' y, ‖tR s ω 0 y‖ₑ) = ((cluster ω 0).encard : ℝ≥0∞) * ‖s (cluster ω 0)‖ₑ := by
  classical
  have : ∀ y, ‖tR s ω 0 y‖ₑ = (cluster ω 0).indicator (fun _ => ‖s (cluster ω 0)‖ₑ) y := by
    intro y
    unfold tR
    by_cases hy : y ∈ cluster ω 0 <;> simp [hy]
  simp_rw [this]
  rw [← tsum_subtype (cluster ω 0) (fun _ => ‖s (cluster ω 0)‖ₑ), ENNReal.tsum_set_const]

theorem tR_in (s : Set Site → ℂ) (θ : UnitAddTorus (Fin 6))
    (hcov : ∀ A x, s ((· + x) '' A) = mFourier x θ * s A) (ω : Bond → Bool) :
    (∑' x, tR s ω x 0) = (∑' x : cluster ω 0, mFourier (x : Site) (-θ)) * s (cluster ω 0) := by
  classical
  have : ∀ x, tR s ω x 0 = (cluster ω 0).indicator
      (fun x => mFourier x (-θ) * s (cluster ω 0)) x := by
    intro x
    unfold tR
    by_cases hx : x ∈ cluster ω 0
    · have h0 : 0 ∈ cluster ω x := (mem_cluster_comm ω 0 x).1 hx
      have hc : cluster ω x = cluster ω 0 := cluster_eq_of_mem hx
      rw [ite_eq_left h0, Set.indicator_of_mem hx, hc, hcov, mFourier_torus_neg, ← mFourier_neg]
    · have h0 : 0 ∉ cluster ω x := fun h => hx ((mem_cluster_comm ω 0 x).2 h)
      rw [ite_eq_right h0, Set.indicator_of_notMem hx]
  simp_rw [this]
  rw [← tsum_subtype (cluster ω 0) (fun x => mFourier x (-θ) * s (cluster ω 0)), tsum_mul_right]

theorem reroot_mark {L : ℕ} {β : ℝ≥0} (θ : UnitAddTorus (Fin 6)) (s : Set Site → ℂ)
    (hs0 : ∀ A, ¬A.Finite → s A = 0)
    (hcov : ∀ A x, s ((· + x) '' A) = mFourier x θ * s A)
    (hint : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ‖s (cluster ω 0)‖ₑ
      ∂percolationMeasure L β) < ⊤) :
    volumeBiasedComplex L β (fun _ K => s K * fourierMark (-θ) K) =
      volumeBiasedComplex L β (fun _ K => s K) := by
  classical
  have hmeasE (x y : Site) : Measurable fun ω : Bond → Bool => ‖tR s ω x y‖ₑ :=
    (tR_measurable s hs0 x y).eNorm
  have hout : (∑' y, ∫⁻ ω, ‖tR s ω 0 y‖ₑ ∂percolationMeasure L β) ≠ ⊤ := by
    rw [← lintegral_tsum fun y => (hmeasE 0 y).aemeasurable]
    simp_rw [tR_out]
    exact hint.ne
  have hstep (x : Site) :
      (∫⁻ ω, ‖tR s ω x 0‖ₑ ∂percolationMeasure L β) =
        ∫⁻ ω, ‖tR s ω 0 (-x)‖ₑ ∂percolationMeasure L β := by
    calc
      (∫⁻ ω, ‖tR s ω x 0‖ₑ ∂percolationMeasure L β) =
          ∫⁻ ω, ‖tR s (shiftConfig (-x) ω) 0 (-x)‖ₑ ∂percolationMeasure L β := by
        refine lintegral_congr fun ω => ?_
        have h := tR_shift s ω (-x) x 0
        simp only [add_neg_cancel, zero_add] at h
        rw [h]
      _ = ∫⁻ ω, ‖tR s ω 0 (-x)‖ₑ ∂percolationMeasure L β :=
        (measurePreserving_shiftConfig L β (-x)).lintegral_comp_emb
          (shiftConfig (-x)).measurableEmbedding (fun ω => ‖tR s ω 0 (-x)‖ₑ)
  have hin : (∑' x, ∫⁻ ω, ‖tR s ω x 0‖ₑ ∂percolationMeasure L β) ≠ ⊤ := by
    simp_rw [hstep]
    have h := (Equiv.neg Site).tsum_eq (fun y => ∫⁻ ω, ‖tR s ω 0 y‖ₑ ∂percolationMeasure L β)
    exact (h.trans_ne hout :)
  have hmain := Auxiliary45.complex_integral_mass_transport L β (tR s) (tR_measurable s hs0)
    (fun ω z x y => tR_shift s ω z x y) hout hin
  have hL : ∀ ω : Bond → Bool, (∑' y, tR s ω 0 y) =
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * s (cluster ω 0) := by
    intro ω
    have : ∀ y, tR s ω 0 y = (cluster ω 0).indicator (fun _ => s (cluster ω 0)) y := by
      intro y
      unfold tR
      by_cases hy : y ∈ cluster ω 0 <;> simp [hy]
    simp_rw [this]
    rw [← tsum_subtype (cluster ω 0) (fun _ => s (cluster ω 0)), tsum_const,
      encard_toReal_eq_card]
    simp
  have hR : ∀ ω : Bond → Bool, (∑' x, tR s ω x 0) =
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
        (s (cluster ω 0) * fourierMark (-θ) (cluster ω 0)) := by
    intro ω
    rw [tR_in s θ hcov]
    by_cases hf : (cluster ω 0).Finite
    · rw [← Auxiliary2966.mass_smul_fourierMark (-θ) _ hf, Complex.real_smul]
      ring
    · rw [hs0 _ hf]
      simp
  unfold volumeBiasedComplex
  congr 1
  simp_rw [← hR]
  simp_rw [hL] at hmain
  exact hmain.symm

/-- The marked cluster test of a set of labels, as a function of a set of sites. -/
@[expose] noncomputable def mt (L : ℕ) (β : ℝ≥0) {ι : Type*} (h : ι → UnitAddTorus (Fin 6))
    (J : Finset ι) : Set Site → ℂ := fun A =>
  open Classical in
  if A.Finite then
    (normalizedVolume L β A : ℂ) ^ (J.card - 1) * ∏ i ∈ J, fourierMark (h i) A
  else 0

theorem mt_of_infinite (L : ℕ) (β : ℝ≥0) {ι : Type*} (h : ι → UnitAddTorus (Fin 6))
    (J : Finset ι) {A : Set Site} (hA : ¬A.Finite) : mt L β h J A = 0 := by
  simp [mt, hA]

theorem finLift_markedClusterTest (L : ℕ) (β : ℝ≥0) {ι : Type*} (h : ι → UnitAddTorus (Fin 6))
    (J : Finset ι) (hJ : J.Nonempty) :
    finLift (markedClusterTest L β h J hJ) = mt L β h J := by
  funext K
  unfold finLift mt markedClusterTest
  by_cases hK : K.Finite
  · simp [hK, Set.Finite.coe_toFinset]
  · simp [hK]

theorem normalizedVolume_image_add (L : ℕ) (β : ℝ≥0) (x : Site) (A : Set Site) :
    normalizedVolume L β ((· + x) '' A) = normalizedVolume L β A := by
  simp only [normalizedVolume, (add_left_injective x).injOn.encard_image]

theorem mt_cov (L : ℕ) (β : ℝ≥0) {ι : Type*} (h : ι → UnitAddTorus (Fin 6))
    (J : Finset ι) (A : Set Site) (x : Site) :
    mt L β h J ((· + x) '' A) = mFourier x (∑ i ∈ J, h i) * mt L β h J A := by
  by_cases hA : A.Finite
  · have hA' : ((· + x) '' A).Finite := hA.image _
    simp only [mt, hA, hA', ↓reduceIte, normalizedVolume_image_add, fourierMark_translate,
      Finset.prod_mul_distrib, mFourier_torus_sum]
    ring
  · have hA' := image_add_infinite hA x
    rw [mt_of_infinite L β h J hA', mt_of_infinite L β h J hA, mul_zero]

theorem normalizedVolume_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Set Site) : 0 ≤ normalizedVolume L β A :=
  div_nonneg ENNReal.toReal_nonneg (Auxiliary214.zetaReal_pos' hβ).le

theorem norm_mt_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {ι : Type*} (h : ι → UnitAddTorus (Fin 6)) (J : Finset ι) (A : Set Site) :
    ‖mt L β h J A‖ ≤ normalizedVolume L β A ^ (J.card - 1) := by
  by_cases hA : A.Finite
  · simp only [mt, hA, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real, norm_prod]
    rw [Real.norm_of_nonneg (normalizedVolume_nonneg hβ A)]
    refine mul_le_of_le_one_right (pow_nonneg (normalizedVolume_nonneg hβ A) _) ?_
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun i _ => Auxiliary2966.norm_fourierMark_le_one _ _ hA)
  · rw [mt_of_infinite L β h J hA, norm_zero]
    exact pow_nonneg (normalizedVolume_nonneg hβ A) _

end Auxiliary807
end Z6

end
