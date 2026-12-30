module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.PairSmallClusterContactMomentAux

/-! # Contact moments with a small end -/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary83

private noncomputable def truncatedScore (j L : ℕ) (b R : ℝ) (U : Finset Site)
    (A : Set Site) : ℝ≥0∞ :=
  if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then ENNReal.ofReal (|shapeScore L b U A| ^ j)
  else 0

private theorem truncatedScore_infinite (j L : ℕ) (b R : ℝ) (U : Finset Site)
    {A : Set Site} (hA : ¬A.Finite) : truncatedScore j L b R U A = 0 := by
  simp [truncatedScore, Set.encard_eq_top_iff.mpr hA, ENNReal.ofReal_ne_top]

private theorem truncatedScore_shift (j L : ℕ) (b R : ℝ) (z : Site) (A : Set Site) :
    truncatedScore j L b R ∅ ((· + z) '' A) = truncatedScore j L b R ∅ A := by
  simp only [truncatedScore, (add_left_injective z).encard_image, shapeScore_shift]

private theorem volumeBiased_score_sq {L : ℕ} {β : ℝ≥0} {R : ℝ}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : ℕ) (D : ℝ≥0∞)
    (hscore : (∫⁻ ω in {ω | ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ENNReal.ofReal (|siteScore L β ∅ 0 (cluster ω 0)| ^ (2 * j)) ∂percolationMeasure L β)
      ≤ D * susceptibility L β) :
    volumeBiased L β (fun A => truncatedScore j L β R ∅ A ^ 2) ≤ ENNReal.ofReal R * D := by
  let S := {ω : Config | ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}
  have hS : MeasurableSet S := measurableSet_le measurable_encard_cluster measurable_const
  unfold volumeBiased
  have heq : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * truncatedScore j L β R ∅ (cluster ω 0) ^ 2
      ∂percolationMeasure L β) =
      ∫⁻ ω in S, ((cluster ω 0).encard : ℝ≥0∞) *
        ENNReal.ofReal (|siteScore L β ∅ 0 (cluster ω 0)| ^ (2 * j)) ∂percolationMeasure L β := by
    rw [← lintegral_indicator hS]
    apply lintegral_congr
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, truncatedScore, ite_eq_left (show _ ≤ ENNReal.ofReal R from hω),
        shapeScore_eq L β ∅ (mem_cluster_self ω 0), ← ENNReal.ofReal_pow (by positivity),
        ← pow_mul, Nat.mul_comm j 2]
    · rw [Set.indicator_of_notMem hω, truncatedScore, ite_eq_right (show ¬_ ≤ ENNReal.ofReal R from hω)]
      simp
  rw [heq]
  have hχ := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  calc
    _ ≤ (∫⁻ ω in S, ENNReal.ofReal R *
          ENNReal.ofReal (|siteScore L β ∅ 0 (cluster ω 0)| ^ (2 * j)) ∂percolationMeasure L β) /
            susceptibility L β := by
      apply ENNReal.div_le_div_right
      apply setLIntegral_mono' hS
      intro ω hω
      exact mul_le_mul_left (show ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R from hω) _
    _ ≤ (ENNReal.ofReal R * (D * susceptibility L β)) / susceptibility L β := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.div_le_div_right (mul_le_mul_right hscore _) _
    _ = _ := by rw [← mul_assoc, ENNReal.mul_div_cancel_right hχ (susceptibility_lt_top hβ).ne]

private theorem exteriorScore_integral (j L : ℕ) (β : ℝ≥0) (R : ℝ) (U : Finset Site)
    (x : Site) (hx : x ∉ U) :
    (∫⁻ ω, ((clusterOff U ω x).encard : ℝ≥0∞) *
      truncatedScore j L β R U (clusterOff U ω x) ∂percolationMeasure L β) =
    ∫⁻ ω in {ω | ((clusterOff U ω x).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
      ENNReal.ofReal (((clusterOff U ω x).encard : ℝ≥0∞).toReal *
        |siteScore L β U x (clusterOff U ω x)| ^ j) ∂percolationMeasure L β := by
  let S := {ω : Config | ((clusterOff U ω x).encard : ℝ≥0∞) ≤ ENNReal.ofReal R}
  have hS : MeasurableSet S := measurableSet_le
    (Bridge.measurable_coe_encard.comp (Auxiliary47.measurable_clusterOff' U x)) measurable_const
  rw [← lintegral_indicator hS]
  apply lintegral_congr
  intro ω
  by_cases hω : ω ∈ S
  · have hfin := (lt_of_le_of_lt (show ((clusterOff U ω x).encard : ℝ≥0∞) ≤
        ENNReal.ofReal R from hω) ENNReal.ofReal_lt_top).ne
    have hmem : x ∈ clusterOff U ω x := ⟨hx, mem_cluster_self _ _⟩
    rw [Set.indicator_of_mem hω, truncatedScore, ite_eq_left (show _ ≤ ENNReal.ofReal R from hω), shapeScore_eq L β U hmem,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  · rw [Set.indicator_of_notMem hω, truncatedScore, ite_eq_right (show ¬_ ≤ ENNReal.ofReal R from hω), mul_zero]

private theorem attachmentMean_enorm {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hL : 1 ≤ L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A)) = 1 := by
  have hs := Auxiliary49.volumeBiasedReal_eq_toReal hβ (finLift (attachRate L β 1))
    (fun A => (Auxiliary49.finLift_attachRate_one_bounds hL hβ hG A).1)
  rw [hmean] at hs
  have hf : volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A)) ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.toReal_top] at hs
    exact one_ne_zero hs
  rw [← ENNReal.ofReal_toReal hf, ← hs, ENNReal.ofReal_one]

private theorem attachmentSquare_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hL : 1 ≤ L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A) ^ 2) ≤
      2 * (1 + eta1 L β) := by
  let F := finLift (fun A => ENNReal.ofReal ((attachRate L β 1 A -
    volumeBiasedReal L β (finLift (attachRate L β 1))) ^ 2))
  have hχ := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hone : volumeBiased L β (fun _ => 1) = 1 := by
    unfold volumeBiased
    simp only [mul_one]
    exact ENNReal.div_self hχ (susceptibility_lt_top hβ).ne
  calc
    _ ≤ volumeBiased L β (fun A => 2 * (1 + F A)) := by
      apply Auxiliary215.volumeBiased_mono
      intro A
      by_cases hA : A.Finite
      · obtain ⟨A, rfl⟩ := hA.exists_finset_coe
        have hn := (Auxiliary49.finLift_attachRate_one_bounds hL hβ hG (A : Set Site)).1
        rw [finLift_coe] at hn
        simp only [F, finLift_coe, hmean]
        rw [← ENNReal.ofReal_pow hn]
        calc
          _ ≤ ENNReal.ofReal (2 * (1 + (attachRate L β 1 A - 1) ^ 2)) := by
            apply ENNReal.ofReal_le_ofReal
            nlinarith only [sq_nonneg (attachRate L β 1 A - 2)]
          _ = _ := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
            norm_num
      · simp [finLift, hA]
    _ = _ := by
      rw [Auxiliary214.volumeBiased_const_mul' _ _ _ (by simp), Auxiliary215.volumeBiased_add hβ, hone]
      rfl

private theorem volumeBiased_cs_half {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f g : Set Site → ℝ≥0∞) :
    volumeBiased L β (fun A => f A * g A) ≤
      (volumeBiased L β (fun A => f A ^ 2)) ^ (1 / 2 : ℝ) *
      (volumeBiased L β (fun A => g A ^ 2)) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.rpow_le_rpow (Auxiliary214.volumeBiased_cs hβ f g) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul] at h
  norm_num at h
  exact h

private theorem score_difference_pow_le (j : ℕ) {W : ℝ≥0∞} (hW : W ≠ ⊤) {s t : ℝ}
    (h : W.toReal = s - t) :
    W ^ j ≤ ENNReal.ofReal ((2 : ℝ) ^ (j - 1)) *
      (ENNReal.ofReal (|t| ^ j) + ENNReal.ofReal (|s| ^ j)) := by
  have hnn : 0 ≤ s - t := h ▸ ENNReal.toReal_nonneg
  have hle : (s - t) ^ j ≤ (2 : ℝ) ^ (j - 1) * (|t| ^ j + |s| ^ j) := by
    calc
      _ ≤ (|s| + |t|) ^ j := by
        gcongr
        simpa only [abs_of_nonneg hnn] using abs_sub s t
      _ ≤ _ := by simpa only [add_comm (|s| ^ j)] using add_pow_le (abs_nonneg s) (abs_nonneg t) j
  have hc := ENNReal.ofReal_le_ofReal hle
  rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_pow hnn, ← h, ENNReal.ofReal_toReal hW] at hc

private theorem min_cutoff_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : ℕ) (R : ℝ) :
    contactIntegral L β (fun A B => if (min A.encard B.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then
      mergeRate L A B ^ j else 0) ≤
    2 * contactIntegral L β (fun A B => if (B.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then
      mergeRate L A B ^ j else 0) := by
  let F (A B : Set Site) := if (B.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then mergeRate L A B ^ j else 0
  have hswap := contactIntegral_swap hβ F (fun z A B => by
    simp only [F, (add_left_injective z).encard_image, Auxiliary45.mergeRate_shift])
  calc
    _ ≤ contactIntegral L β (fun A B => F A B + F B A) := by
      apply contactIntegral_mono hβ
      refine ae_of_all _ fun ω B => ?_
      by_cases hA : ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R <;>
        by_cases hB : (B.1.encard : ℝ≥0∞) ≤ ENNReal.ofReal R <;>
        simp [F, min_le_iff, hA, hB, Auxiliary45.mergeRate_symm L B.1 (cluster ω 0)]
    _ = _ := by rw [contactIntegral_add hβ, ← hswap, two_mul]

private theorem score_cs_coefficient {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R)
    (j : ℕ) (η : ℝ≥0∞) :
    (2 * (1 + η)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (c * R ^ j) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((2 * c) ^ (1 / 2 : ℝ) * R ^ ((j : ℝ) / 2)) * (1 + η) ^ (1 / 2 : ℝ) := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h (e : ℝ≥0∞) : 2 * e * ENNReal.ofReal (c * R ^ j) =
      ENNReal.ofReal (2 * c * R ^ j) * e := by
    rw [mul_assoc (2 : ℝ) c, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    ac_rfl
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hh, h, ENNReal.mul_rpow_of_nonneg _ _ hh,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hh, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hR]
  simp only [div_eq_mul_inv, one_mul]

private theorem beta_factor_le {b : ℝ} (hb : 1 / 2 ≤ b) : 1 + (b ^ 2)⁻¹ ≤ 5 := by
  have hb' : 0 < b := by linarith
  have hb₂ : (1 : ℝ) / 4 ≤ b ^ 2 := by nlinarith only [hb, sq_nonneg (b - 1 / 2)]
  have hi : (b ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos hb')]
    linarith
  linarith

set_option linter.unusedVariables false in
theorem pair_small_cluster_contact_moment_of_inputs
    (h_cluster_shape_score_difference : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ) (hβ : 0 < β)
    (U A C : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (hu : u ∈ A)
    (hA : Disjoint A (U ∪ C)) (hC : Disjoint C U),
    let π (V : Finset (Fin 6 → ℤ)) (b : ℝ) :=
      (percolationMeasure L b.toNNReal {ω | clusterOff V ω u = (A : Set (Fin 6 → ℤ))}).toReal
    let W := (mergeRate L (A : Set (Fin 6 → ℤ)) (C : Set (Fin 6 → ℤ))).toReal
    π U β = Real.exp (-β * W) * π (U ∪ C) β ∧
      (0 < π U β →
        DifferentiableAt ℝ (fun b : ℝ => Real.log (π U b)) β ∧
        DifferentiableAt ℝ (fun b : ℝ => Real.log (π (U ∪ C) b)) β ∧
        W = deriv (fun b : ℝ => Real.log (π (U ∪ C) b)) β -
          deriv (fun b : ℝ => Real.log (π U b)) β))
    (h_shape_score_truncated : ∀ (j : ℕ) (hj : 1 ≤ j),
    ∃ C : ℝ, ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 0 < R →
      ∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ENNReal.ofReal (|deriv (fun b : ℝ => Real.log
              (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ (2 * j)) ∂percolationMeasure L β.toNNReal ≤
        ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ j * R ^ (j - 1)) * offMoment L β.toNNReal U 1 u)
    (h_shape_score_weighted : ∀ (j : ℕ) (hj : 1 ≤ j),
    ∃ C : ℝ, ∀ (L : ℕ) (β : ℝ), 0 < β → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (R : ℝ), 0 < R →
      ∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
          ENNReal.ofReal (((clusterOff U ω u).encard : ℝ≥0∞).toReal *
            |deriv (fun b : ℝ => Real.log
              (percolationMeasure L b.toNNReal {ω' | clusterOff U ω' u = clusterOff U ω u}).toReal) β| ^ j) ∂percolationMeasure L β.toNNReal ≤
        ENNReal.ofReal (C * (1 + (β ^ 2)⁻¹) ^ ((j : ℝ) / 2) * R ^ ((j : ℝ) / 2)) *
          offMoment L β.toNNReal U 1 u)
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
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
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        ∀ R : ℝ, 0 ≤ R →
          pair (fun A C => if (min A.encard C.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then
            mergeRate L A C ^ j else 0) ≤
            ENNReal.ofReal (C₁ * R ^ ((j : ℝ) / 2)) * (1 + eta1 L β) ^ (1 / 2 : ℝ) := by
  obtain ⟨Cs, hs⟩ := h_shape_score_truncated j hj
  obtain ⟨Cw, hw⟩ := h_shape_score_weighted j hj
  obtain ⟨_, _, _, _, _, _, _, _, L₀, hwindow⟩ :=
    h_stopped_scale_window 0 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  let c : ℝ := max Cs 0 * 5 ^ j
  let p : ℝ := (2 * c) ^ (1 / 2 : ℝ)
  let w : ℝ := max Cw 0 * 5 ^ ((j : ℝ) / 2)
  let q : ℝ := 2 ^ (j - 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hw₀ : 0 ≤ w := by dsimp [w]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  refine ⟨2 * q * (p + w), max 1 L₀, ?_⟩
  intro L hL T hhist β hβ ht hT
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hs₀ : 0 ≤ entryS0 L := by rw [entryS0_eq]; positivity
  have hhalf := (hwindow L ((le_max_right _ _).trans hL) T hhist).2.2 β hβ
    ((by linarith : entryS0 L / 2 ≤ entryS0 L).trans ht) hT |>.1
  have hb : 0 < (β : ℝ) := by linarith
  have ha : 0 ≤ 1 + ((β : ℝ) ^ 2)⁻¹ := by positivity
  have ha₅ := beta_factor_le hhalf
  have hχ : 0 < chiReal L β := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  obtain ⟨_, hmean, hfirst, hsecond, _⟩ := h_moment_generator L hL₁ β hβ
  have hG := Auxiliary49.flowG_pos_of_mean_one hβ hmean
  let N := ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
  have hN : N ≠ 0 := (ENNReal.ofReal_pos.2 (mul_pos hG (sq_pos_of_pos hχ))).ne'
  have hmass : contactIntegral L β (fun _ _ => 1) = N := by
    unfold contactIntegral
    rw [hfirst (fun _ => 1)]
    simp only [mul_one, attachmentMean_enorm hβ hG hL₁ hmean, N]
  dsimp only
  intro R hR
  let F (A B : Set Site) := if (B.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then mergeRate L A B ^ j else 0
  let f := truncatedScore j L β R ∅
  let H (A B : Set Site) := finLift (fun U => truncatedScore j L β R U B) A
  let d (A : Set Site) := ENNReal.ofReal (finLift (attachRate L β 1) A)
  let S := (1 + eta1 L β) ^ (1 / 2 : ℝ)
  let r := R ^ ((j : ℝ) / 2)
  change contactIntegral L β (fun A B => if (min A.encard B.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then
    mergeRate L A B ^ j else 0) / N ≤ ENNReal.ofReal (2 * q * (p + w) * r) * S
  apply le_trans (ENNReal.div_le_div_right (min_cutoff_le hβ j R) N)
  change 2 * contactIntegral L β F / N ≤ _
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · have hzero : contactIntegral L β F = 0 := by
      rw [contactIntegral_rows hβ]
      have h (ω : Config) (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}) :
          F (cluster ω 0) B.1 = 0 := by
        rcases B with ⟨B, ⟨x, rfl⟩, _⟩
        have hpos : (0 : ℝ≥0∞) < ((cluster ω x).encard : ℝ≥0∞) := by
          exact_mod_cast (Set.encard_pos.mpr ⟨x, mem_cluster_self ω x⟩)
        change (if ((cluster ω x).encard : ℝ≥0∞) ≤ ENNReal.ofReal (0 : ℝ) then
          mergeRate L (cluster ω 0) (cluster ω x) ^ j else 0) = 0
        rw [ENNReal.ofReal_zero, ite_eq_right hpos.not_ge]
      simp only [h, mul_zero, tsum_zero, lintegral_zero]
    simp [hzero]
  -- Split the merger rate using the scores on the small cluster.
  have hsplit : contactIntegral L β F ≤
      ENNReal.ofReal q * (contactIntegral L β (fun _ B => f B) + contactIntegral L β H) := by
    rw [← contactIntegral_add hβ, ← contactIntegral_mul hβ _ ENNReal.ofReal_ne_top]
    apply contactIntegral_mono hβ
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, ae_shape_probability_pos hβ] with ω hfin hpos
    rintro ⟨B, ⟨x, rfl⟩, hne⟩
    by_cases hx : ((cluster ω x).encard : ℝ≥0∞) ≤ ENNReal.ofReal R
    · let U := (hfin 0).toFinset
      let A := (hfin x).toFinset
      have hU : (U : Set Site) = cluster ω 0 := (hfin 0).coe_toFinset
      have hA : (A : Set Site) = cluster ω x := (hfin x).coe_toFinset
      have hxU : x ∉ U := fun h => hne (cluster_eq_of_mem (hU ▸ (show x ∈ (U : Set Site) from h)))
      have hxA : x ∈ A := by
        change x ∈ (A : Set Site)
        rw [hA]
        exact mem_cluster_self ω x
      have hdis : Disjoint A (∅ ∪ U) := by
        rw [Finset.empty_union]
        exact Finset.disjoint_left.2 fun y hy =>
          Auxiliary45.cluster_disjoint_of_root_cluster_eq ω U hU.symm hxU (hA ▸ (show y ∈ (A : Set Site) from hy))
      have hprob := hpos x
      rw [← hA] at hprob
      have hdiff := (h_cluster_shape_score_difference L hL₁ β hb ∅ A U x hxA hdis
        (Finset.disjoint_empty_right U)).2 (by simpa only [clusterOff_empty, Real.toNNReal_coe] using hprob)
      have hdiff' : (mergeRate L A U).toReal = siteScore L β U x A - siteScore L β ∅ x A := by
        simpa only [Finset.empty_union, siteScore] using hdiff.2.2
      have hcut : ((A : Set Site).encard : ℝ≥0∞) ≤ ENNReal.ofReal R := by rwa [hA]
      simp only [F, hx, ite_true, f, truncatedScore]
      rw [← hA, ← hU, show H U A = truncatedScore j L β R U A from finLift_coe _ _,
        truncatedScore, ite_eq_left hcut,
        shapeScore_eq L β ∅ hxA, shapeScore_eq L β U hxA, Auxiliary45.mergeRate_symm L U A]
      exact score_difference_pow_le j (Auxiliary57.mergeRate_lt_top L A U).ne hdiff'
    · simp [F, hx]
  have htrunc := hs L (β : ℝ) hb ∅ 0 R hRpos
  have hoff : offMoment L β ∅ 1 0 = susceptibility L β := by
    simp only [offMoment, pow_one, clusterOff_empty, susceptibility]
  have htrunc' :
      (∫⁻ ω in {ω | ((cluster ω 0).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
        ENNReal.ofReal (|siteScore L β ∅ 0 (cluster ω 0)| ^ (2 * j)) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (c * R ^ (j - 1)) * susceptibility L β := by
    simp only [Real.toNNReal_coe, clusterOff_empty, hoff] at htrunc
    dsimp only [siteScore]
    simp only [clusterOff_empty]
    refine htrunc.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    calc
      _ ≤ max Cs 0 * (1 + ((β : ℝ) ^ 2)⁻¹) ^ j * R ^ (j - 1) := by gcongr; exact le_max_left _ _
      _ ≤ _ := by dsimp [c]; gcongr
  have hf₂ := volumeBiased_score_sq hβ j _ htrunc'
  rw [← ENNReal.ofReal_mul hR, show R * (c * R ^ (j - 1)) = c * R ^ j by
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hj]] at hf₂
  -- The full-space score uses the second pair marginal and Cauchy–Schwarz.
  have hbefore : contactIntegral L β (fun _ B => f B) ≤ N * (ENNReal.ofReal (p * r) * S) := by
    have hmarg := hsecond f (truncatedScore_shift j L β R)
    change contactIntegral L β (fun _ B => f B) = N * volumeBiased L β (fun A => d A * f A) at hmarg
    rw [hmarg]
    apply mul_le_mul_right
    refine (volumeBiased_cs_half hβ d f).trans ?_
    calc
      _ ≤ (2 * (1 + eta1 L β)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (c * R ^ j) ^ (1 / 2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow (attachmentSquare_le hβ hG hL₁ hmean) (by norm_num))
          (ENNReal.rpow_le_rpow hf₂ (by norm_num))
      _ = _ := score_cs_coefficient hc hR j (eta1 L β)
  -- Conditioning on the root cluster brings the other score under the deleted law.
  have hafter : contactIntegral L β H ≤ ENNReal.ofReal (w * r) * N := by
    rw [← hmass]
    refine contactIntegral_exterior_le hβ H (fun A B hB => by
      by_cases hA : A.Finite
      · obtain ⟨A, rfl⟩ := hA.exists_finset_coe
        exact (finLift_coe _ _).trans (truncatedScore_infinite j L β R A hB)
      · simp [H, finLift, hA]) _ ?_
    intro U x
    simp only [H, finLift_coe]
    rw [exteriorScore_integral j L β R U x x.2]
    have hdel := hw L (β : ℝ) hb U x R hRpos
    simp only [Real.toNNReal_coe] at hdel
    refine hdel.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    calc
      _ ≤ max Cw 0 * (1 + ((β : ℝ) ^ 2)⁻¹) ^ ((j : ℝ) / 2) * r := by
        gcongr
        exact le_max_left _ _
      _ ≤ w * r := by
        dsimp only [w]
        gcongr
  have hS : 1 ≤ S := by
    dsimp only [S]
    simpa only [ENNReal.one_rpow] using
      ENNReal.rpow_le_rpow (show (1 : ℝ≥0∞) ≤ 1 + eta1 L β from le_add_of_nonneg_right zero_le)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hr : 0 ≤ r := Real.rpow_nonneg hR _
  have hsum : ENNReal.ofReal (p * r) * S + ENNReal.ofReal (w * r) ≤
      ENNReal.ofReal ((p + w) * r) * S := by
    calc
      _ ≤ ENNReal.ofReal (p * r) * S + ENNReal.ofReal (w * r) * S :=
        add_le_add le_rfl (le_mul_of_one_le_right' hS)
      _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  calc
    _ ≤ 2 * (ENNReal.ofReal q *
        (N * (ENNReal.ofReal (p * r) * S) + ENNReal.ofReal (w * r) * N)) / N := by
      exact ENNReal.div_le_div_right
        (mul_le_mul_right (hsplit.trans (mul_le_mul_right (add_le_add hbefore hafter) _)) _) _
    _ = 2 * (ENNReal.ofReal q * (ENNReal.ofReal (p * r) * S + ENNReal.ofReal (w * r))) := by
      rw [mul_comm N (ENNReal.ofReal (p * r) * S), ← add_mul,
        ← mul_assoc (ENNReal.ofReal q), ← mul_assoc (2 : ℝ≥0∞),
        ENNReal.mul_div_cancel_right hN ENNReal.ofReal_ne_top]
    _ ≤ 2 * (ENNReal.ofReal q * (ENNReal.ofReal ((p + w) * r) * S)) :=
      mul_le_mul_right (mul_le_mul_right hsum _) _
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← (by norm_num : ENNReal.ofReal (2 : ℝ) = 2),
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

end Z6
