module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.PhiBounds
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.MarkedRowCrudeSquareBound

import all Z6.Proofs.EntryRestoredAlternatingKernelComparisonAux

/-! # Restoration of the full alternating kernel -/

public section

open Classical Filter MeasureTheory Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

open Auxiliary1339

private theorem raw_bound {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (θ : Freq) (hp : 0 < phi L β θ) {b : ℝ} (hb : 0 ≤ b)
    (hs : avg L β (fun A => avg L β (fun D =>
      ‖fullKernel L β θ A D - cutKernel L β θ A D‖ₑ ^ 2)) ≤ ENNReal.ofReal b) :
    F22.clusterOperatorNorm L β θ (fun f => markedBlock L β (fun _ _ _ _ => 1) f -
      (Jhat L θ ^ 2 * ((phi L β θ ^ 2 / flowG L β ^ 2 : ℝ) : ℂ)) • markProjection L β θ f) ≤
      ENNReal.ofReal (Real.sqrt b) := by
  unfold F22.clusterOperatorNorm
  refine iSup₂_le fun f hf => ?_
  let K (A D : Finset Site) := cutKernel L β θ A D - fullKernel L β θ A D
  let E := markedBlock L β (fun _ _ _ _ => 1) f.1 -
    (Jhat L θ ^ 2 * ((phi L β θ ^ 2 / flowG L β ^ 2 : ℝ) : ℂ)) • markProjection L β θ f.1
  have hf₁ : volumeBiased L β (fun D => ‖f.1 D‖ₑ ^ 2) ≤ 1 := by
    simpa only [ENNReal.one_rpow] using
      (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp
        (show _ ≤ (1 : ℝ≥0∞) ^ (1 / 2 : ℝ) from by simpa only [ENNReal.one_rpow] using hf)
  have hf₂ := lt_of_le_of_lt hf₁ ENNReal.one_lt_top
  have he : volumeBiased L β (fun A => ‖E A‖ₑ ^ 2) =
      avg L β (fun A => ‖row L β (fun D => K A D * f.1 D)‖ₑ ^ 2) := by
    apply Auxiliary257.volumeBiased_congr hβ
    intro A hA hn
    obtain ⟨A, rfl⟩ := hA.exists_finset_coe
    have hn' : A.Nonempty := by simpa using hn
    simp only [E, finLift_coe, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      block_action θ f.1 f.2.1, ← full_action hβ hG θ hp f.1 hn']
    rw [row_sub hβ f.1 hf₂ _ _
      (fun D hD => (cut_norm_le hβ hG θ hn' hD).trans
        (sub_nonneg.mp ((norm_nonneg _).trans (norm_difference hL hβ hG θ hn' hD).2)))
      (fun D hD => full_norm_le hL hβ hG θ hn' hD)]
  change (volumeBiased L β (fun A => ‖E A‖ₑ ^ 2)) ^ (1 / 2 : ℝ) ≤ _
  have hh : volumeBiased L β (fun A => ‖E A‖ₑ ^ 2) ≤ ENNReal.ofReal b := by
    rw [he]
    refine le_trans (avg_le hβ ?_) hs
    intro A _
    simpa only [K, ← ofReal_norm, norm_sub_rev (cutKernel L β θ A _) (fullKernel L β θ A _)]
      using (row_moment_bound hβ f.1 (K A)).trans (mul_le_of_le_one_right' hf₁)
  refine (ENNReal.rpow_le_rpow hh (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg hb (by norm_num), Real.sqrt_eq_rpow]

private theorem scalar_bound {G d e j C : ℝ} (hG : 1 / 2 ≤ G) (hG' : G ≤ 1)
    (hd : 0 ≤ d) (he : e ≤ C * j ^ 2) (hC : 0 < C) :
    G ^ (-2 : ℤ) * (G ^ (-2 : ℤ) - 1 - d + e) ≤
      (32 + 4 * C + 1) * (1 - G + j ^ 2) := by
  have hp : 0 < G ^ 2 := by positivity
  have hq : (1 / 4 : ℝ) ≤ G ^ 2 := by nlinarith
  have hpow : G ^ (-2 : ℤ) = (G ^ 2)⁻¹ := by norm_num [zpow_neg]
  have hb : G ^ (-2 : ℤ) ≤ 4 := by
    rw [hpow, ← mul_le_mul_iff_right₀ hp, mul_inv_cancel₀ hp.ne']
    linarith
  have hc : G ^ (-2 : ℤ) - 1 ≤ 8 * (1 - G) := by
    rw [hpow]
    have h₀ : 0 ≤ 1 - G := sub_nonneg.mpr hG'
    have h₁ : 1 + G ≤ 8 * G ^ 2 := by linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ h₀
    rw [← mul_le_mul_iff_right₀ hp, mul_sub, mul_inv_cancel₀ hp.ne', mul_one]
    nlinarith only [h₂]
  have h₀ : 0 ≤ 8 * (1 - G) + C * j ^ 2 := by positivity
  calc
    _ ≤ G ^ (-2 : ℤ) * (8 * (1 - G) + C * j ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 4 * (8 * (1 - G) + C * j ^ 2) := mul_le_mul_of_nonneg_right hb h₀
    _ ≤ _ := by nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hG'), sq_nonneg j]

set_option linter.unusedVariables false in
/-- Restore the full two-point function in the alternating kernel. The HS norm uses the two
independent volume-biased averages of the translation transform, as in the global operator
estimate. -/
theorem entry_restored_alternating_kernel_comparison_of_inputs
    (h_entry_operator_common_boundary_mass : ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      boundaryMass L β ≤ ENNReal.ofReal (C * entryJ L ^ 2))
    (h_contact_operator_boundary_form : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + z) '' A) = mFourier z θ * f A)
    (hf₂ : volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤),
    let G := flowG L β
    let χ := chiReal L β
    let kernel (A B : Finset (Fin 6 → ℤ)) :=
      ∑' (u : Fin 6 → ℤ) (v : Fin 6 → ℤ),
        ENNReal.ofReal (attachWeight L A u) * twoPointOff L β (A ∪ B) u v *
          ENNReal.ofReal (attachWeight L B v)
    let summand (A B : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :=
      ((kernel A (B.image (· + z))).toReal : ℂ) * mFourier z θ * f (B : Set (Fin 6 → ℤ))
    let applyKernel (A B : Finset (Fin 6 → ℤ)) :=
      (∑' z, summand A B z) / ((G ^ 2 * χ * A.card * B.card : ℝ) : ℂ)
    let 𝓑 := finLift fun A =>
      volumeBiasedComplex L β (fun _ B => finLift (applyKernel A) B)
    let boundaryWeight (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
      1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal))
    let integrand (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
      conj (f q.2.1) * f q.2.2 * (boundaryWeight q : ℂ)
    let diff (A : Set (Fin 6 → ℤ)) :=
      conj (f A) * (contactOperator L β (contactOperator L β f) A - 𝓑 A)
    let weighted (F : Set (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) :=
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)
    let contactTerm (g : Set (Fin 6 → ℤ) → ℂ) (A : Finset (Fin 6 → ℤ))
        (ω : Bond → Bool) (B : clustersOff A ω) :=
      (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ) *
        ((mergeRate L A B).toReal : ℂ) * g B
    (∀ A B : Finset (Fin 6 → ℤ), Summable (summand A B)) ∧
    (∀ (g : Set (Fin 6 → ℤ) → ℂ), g = f ∨ g = contactOperator L β f →
      ∀ A : Finset (Fin 6 → ℤ),
        (∀ᵐ ω ∂percolationMeasure L β, Summable (contactTerm g A ω)) ∧
        Integrable (fun ω => ∑' B, contactTerm g A ω B) (percolationMeasure L β)) ∧
    (∀ A : Finset (Fin 6 → ℤ),
      Integrable (weighted (finLift (applyKernel A))) (percolationMeasure L β)) ∧
    Integrable (weighted diff) (percolationMeasure L β) ∧
    Integrable integrand (boundaryMeasure L β) ∧
    (volumeBiasedComplex L β (fun _ A => diff A) =
      ∫ q, integrand q ∂boundaryMeasure L β) ∧
    boundaryMass L β =
      ∫⁻ q, ENNReal.ofReal (boundaryWeight q) ∂boundaryMeasure L β)
    (h_entry_coarse_early_regime : ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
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
    (h_alternating_cluster_kernel : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift : Shape → Site → Shape := fun A z =>
      ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let covariant := fun a : Shape → Site => ∀ A z, a (shift A z) = a A + z
    let rep := fun (a : Shape → Site) A => shift A (-a A)
    let weight := fun (a : Shape → Site) (A : Shape) =>
      (volumeBiased L β (finLift fun C =>
        if h : C.Nonempty then if rep a ⟨C, h⟩ = A then 1 else 0 else 0)).toReal
    let contact := fun (A C : Shape) =>
      ∑' u : Site, ∑' v : Site, attachWeight L A.1 u *
        (twoPointOff L β (A.1 ∪ C.1) u v).toReal * attachWeight L C.1 v
    let kernel := fun (A C : Shape) =>
      ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)⁻¹ *
        ∑' z : Site, mFourier z θ * (contact A (shift C z) : ℂ)
    let l2 := fun a (f : Shape → ℂ) => Summable (fun A => weight a A * ‖f A‖ ^ 2)
    let inner := fun a (f g : Shape → ℂ) => ∑' A, (weight a A : ℂ) * conj (f A) * g A
    let B := fun a (f : Shape → ℂ) A => ∑' C, (weight a C : ℂ) * kernel A C * f C
    let X := fun A : Shape => fourierMark θ (A.1 : Set Site)
    let u := fun A => X A / (Real.sqrt (phi L β θ) : ℂ)
    let project := fun a f A => u A * inner a u f
    (∀ A C, (∀ x : Site, Summable (fun y => attachWeight L A.1 x *
        (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y)) ∧
      Summable (fun x : Site => ∑' y : Site, attachWeight L A.1 x *
        (twoPointOff L β (A.1 ∪ C.1) x y).toReal * attachWeight L C.1 y) ∧
      Summable (fun z : Site => mFourier z θ * (contact A (shift C z) : ℂ))) ∧
    (∀ a, covariant a →
      Summable (weight a) ∧ (∑' A, weight a A) = 1 ∧ l2 a u ∧ inner a u u = 1 ∧
      (∀ f, l2 a f → l2 a (B a f) ∧
        ∀ A, Summable (fun C => (weight a C : ℂ) * kernel A C * f C)) ∧
      (∃ M > (0 : ℝ), ∀ f, l2 a f →
        (∑' A, weight a A * ‖B a f A‖ ^ 2) ≤ M * ∑' A, weight a A * ‖f A‖ ^ 2) ∧
      (∀ f g, l2 a f → l2 a g →
        Summable (fun A => (weight a A : ℂ) * conj (f A) * B a g A) ∧
        Summable (fun A => (weight a A : ℂ) * conj (B a f A) * g A) ∧
        inner a f (B a g) = inner a (B a f) g) ∧
      ∀ f, l2 a f →
        Summable (fun A => (weight a A : ℂ) * conj (u A) * f A) ∧
        l2 a (project a f) ∧ inner a u (f - project a f) = 0) ∧
    ∀ a b, covariant a → covariant b →
      let U := fun (f : Shape → ℂ) A => mFourier (a A) θ * f (rep a A)
      let V := fun (g : Shape → ℂ) A => mFourier (b A) θ * g (rep b A)
      (∀ A, rep a A = A → weight b (rep b A) = weight a A) ∧
      (∀ f A, rep a A = A → V (U f) A = f A) ∧
      (∀ g A, rep b A = A → U (V g) A = g A) ∧
      ∀ f, l2 a f → l2 b (U f) ∧ inner b (U f) (U f) = inner a f f ∧
        (∀ A, rep b A = A → B b (U f) A = U (B a f) A)) :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let G := flowG L β
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let raw (θ : UnitAddTorus (Fin 6)) :=
        F22.clusterOperatorNorm L β θ (fun f => B f -
          (Jhat θ ^ 2 * ((phi L β θ ^ 2 / G ^ 2 : ℝ) : ℂ)) • markProjection L β θ f)
      let χ := chiReal L β
      let full (A D : Finset (Fin 6 → ℤ)) :=
        ∑' x : Fin 6 → ℤ, ∑' y : Fin 6 → ℤ,
          attachWeight L A x * (twoPoint L β (y - x)).toReal * attachWeight L D y
      let fourier (κ : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℂ)
          (θ : UnitAddTorus (Fin 6)) (A D : Finset (Fin 6 → ℤ)) :=
        (∑' z, mFourier z θ * κ A (D.image (· + z))) /
          ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)
      let Kfull := fourier (fun A D => (full A D : ℂ))
      let K := fourier (markedContactKernel L β (fun _ _ _ _ => 1))
      let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
        volumeBiased L β (finLift fun D => ‖Kfull θ A D - K θ A D‖ₑ ^ 2))
      let gap := G ^ (-2 : ℤ) - 1 - (eta1 L β).toReal + (boundaryMass L β).toReal
      0 < G ∧ 0 < χ ∧ susceptibility L β < ⊤ ∧
      eta1 L β < ⊤ ∧ boundaryMass L β < ⊤ ∧ 0 ≤ gap ∧
      ∀ θ : UnitAddTorus (Fin 6), 0 < phi L β θ ∧
        (∀ A D : Finset (Fin 6 → ℤ), A.Nonempty → D.Nonempty →
          Summable (fun z => mFourier z θ * (full A (D.image (· + z)) : ℂ)) ∧
          Summable (fun z => mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) ∧
          Kfull θ A D = Jhat θ ^ 2 * ((phi L β θ / G ^ 2 : ℝ) : ℂ) *
            fourierMark θ A * conj (fourierMark θ D)) ∧
        hs θ ≤ ENNReal.ofReal (G ^ (-2 : ℤ) * gap) ∧
        G ^ (-2 : ℤ) * gap ≤ C * (1 - G + entryJ L ^ 2) ∧
        raw θ ≤ ENNReal.ofReal (C * Real.sqrt (1 - G + entryJ L ^ 2)) := by
  obtain ⟨Cb₁, C₁, hCb₁, hC₁, L₁, hL₁, hboundary⟩ := h_entry_operator_common_boundary_mass
  obtain ⟨Cb₂, C₂, c, hCb₂, _, _, L₂, _, hcoarse, hclose, _, _⟩ := h_entry_coarse_early_regime
  obtain ⟨L₃, hL₃, hnear⟩ := hclose (1 / 2) (by norm_num)
  let C := 32 + 4 * C₁ + 1
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  refine ⟨max Cb₁ Cb₂, C, hCb₁.trans_le (le_max_left _ _), zero_lt_one.trans_le hC,
    max L₁ L₃, hL₁.trans (le_max_left _ _), ?_⟩
  intro L hL β hβ hlo hhi
  have hL₁' := (le_max_left L₁ L₃).trans hL
  have hL₃' := (le_max_right L₁ L₃).trans hL
  have hL' := hL₁.trans hL₁'
  have hR : 0 ≤ entryR L := zero_le_one.trans (one_le_entryR hL')
  have hlo₁ := (mul_le_mul_of_nonneg_right (le_max_left Cb₁ Cb₂) hR).trans hlo
  have hlo₂ := (mul_le_mul_of_nonneg_right (le_max_right Cb₁ Cb₂) hR).trans hlo
  have hb₁ := hboundary L hL₁' β hβ hlo₁ hhi
  have hbfin := hb₁.trans_lt ENNReal.ofReal_lt_top
  have hb₂ : (boundaryMass L β).toReal ≤ C₁ * entryJ L ^ 2 := by
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hC₁.le (sq_nonneg _))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hb₁
  obtain ⟨_, _, _, hreg⟩ := hcoarse L (hL₃.trans hL₃')
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hη, _, _, _⟩ := hreg β hβ hlo₂ hhi
  have hηfin : eta1 L β < ⊤ := (le_self_add.trans hη).trans_lt ENNReal.ofReal_lt_top
  have hG := (flowG_flowV_bounds hL' hβ).1
  have hG' := (flowG_flowV_bounds hL' hβ).2.1
  have hhalf : 1 / 2 ≤ flowG L β := by
    have hk := hnear L hL₃' β hβ hlo₂ hhi
    have hl := neg_abs_le (flowG L β - 1)
    linarith [abs_nonneg (flowV L β - 1), abs_nonneg (flowS L β / entryQJ L - 1)]
  let e : Set (Fin 6 → ℤ) → ℂ := fun _ => 1
  have he : volumeBiased L β (fun A => (‖e A‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
    simp [e, Auxiliary265.volumeBiased_one hβ]
  have hf := h_contact_operator_boundary_form L hL' β hβ 0 e cov_one he
  have hblock := Auxiliary257.block_eq L β 0 e cov_one
  have hDiff := hf.2.2.2.1
  have hn := hf.2.2.2.2.1
  have hform := hf.2.2.2.2.2.1
  have hmass := hf.2.2.2.2.2.2
  dsimp only at hDiff hn hform hmass
  rw [hblock] at hDiff hform
  simp only [e, map_one, one_mul] at hDiff hn hform
  let w (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
    1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal))
  have hw : Integrable w (boundaryMeasure L β) := by
    have hwC : Integrable (fun q => (w q : ℂ)) (boundaryMeasure L β) := hn
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hwC.re
  have hInt : (∫ q, w q ∂boundaryMeasure L β) = (boundaryMass L β).toReal := by
    have hw₀ q : 0 ≤ w q := Auxiliary257.bw_nonneg L β q.1 q.2.1 q.2.2
    exact (ENNReal.toReal_ofReal (integral_nonneg hw₀)).symm.trans (congrArg ENNReal.toReal
      ((ofReal_integral_eq_lintegral_ofReal hw (Filter.Eventually.of_forall hw₀)).trans hmass.symm))
  have hform' : volumeBiasedComplex L β (fun _ A =>
      contactOperator L β (contactOperator L β (fun _ => 1)) A -
        markedBlock L β (fun _ _ _ _ => 1) (fun _ => 1) A) = ((boundaryMass L β).toReal : ℂ) := by
    exact hform.trans (integral_complex_ofReal.trans (congrArg Complex.ofReal hInt))
  obtain ⟨hgap, hdefect⟩ := defect_average hL' hβ hG
    (zeroContact_average hL' hβ hG hDiff hform')
  have hscalar : cap L β * gapValue L β ≤ C * (1 - flowG L β + entryJ L ^ 2) :=
    scalar_bound hhalf hG' ENNReal.toReal_nonneg hb₂ hC₁
  refine ⟨hG, Auxiliary214.chiReal_pos' hβ, susceptibility_lt_top hβ, hηfin, hbfin, hgap, ?_⟩
  intro θ
  obtain ⟨_, _, hpos, hle⟩ := phi_bounds hL' hβ θ
  have hphi := hpos.trans_le hle
  have hHS := hs_bound hL' hβ hG hdefect θ
  refine ⟨hphi, ?_, hHS, hscalar, ?_⟩
  · intro A D hA hD
    refine ⟨(full_transform hβ A D θ).2.2.1, ?_, kernel_rank_one hβ hG θ hA hD⟩
    have hs := ((h_alternating_cluster_kernel L hL' β hβ θ).1 ⟨A, hA⟩ ⟨D, hD⟩).2.2
    refine hs.congr fun z => ?_
    have hD' : (D.image (· + z)).Nonempty := hD.image _
    change mFourier z θ * ((∑' x : Fin 6 → ℤ, ∑' y : Fin 6 → ℤ,
      attachWeight L A x *
        (twoPointOff L β (A ∪ D.map ((Equiv.addRight z).toEmbedding)) x y).toReal *
        attachWeight L (D.map ((Equiv.addRight z).toEmbedding)) y : ℝ) : ℂ) = _
    rw [Finset.map_eq_image, Auxiliary257.markedContactKernel_one]
    exact congrArg (fun r : ℝ => mFourier z θ * (r : ℂ))
      (Auxiliary93.kernel_real L β A (D.image (· + z)) hA hD').symm
  · refine (raw_bound hL' hβ hG θ hphi (mul_nonneg (by positivity) hgap) hHS).trans ?_
    refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hscalar).trans ?_)
    rw [Real.sqrt_mul (zero_le_one.trans hC)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hC)) (Real.sqrt_nonneg _)

end Z6
