module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Defs.Sec5
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux

/-! # The middle-cluster marginal of the common-boundary measure -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ

/-- An exterior cluster test can be summed over finite shapes below criticality. -/
private theorem exterior_lintegral_eq_tsum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (C : Finset Site)
    (F : Set Site → ℝ≥0∞) :
    (∫⁻ ω, ∑' A : clustersOff C ω, F A.1 ∂percolationMeasure L β) =
      ∑' A : Finset Site, Auxiliary93.shapeProb L β C A * F A := by
  let F₀ (A : Set Site) := if A.Finite then F A else 0
  calc
    _ = ∫⁻ ω, ∑' A : clustersOff C ω, F₀ A.1 ∂percolationMeasure L β := by
      apply lintegral_congr_ae
      filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
      refine tsum_congr fun ⟨A, hA⟩ => ?_
      obtain ⟨x, _, rfl⟩ := hA
      have hfin : (cluster (closeAt C ω) x).Finite :=
        (hω x).subset fun _ hy => Auxiliary13.mem_cluster_of_closeAt hy
      simp [F₀, hfin]
    _ = _ := by
      simp_rw [Auxiliary45.tsum_clustersOff_eq_finset C _ F₀ (fun A hA => ite_eq_right hA)]
      simpa only [Set.indicator_apply, F₀, Finset.finite_toSet, ite_true] using
        (Auxiliary93.shape_lintegral L β C fun A => F A)

/-- The mass of a middle event with the same exterior test on the two independent samples. -/
private theorem boundary_apply_exterior_tests {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (E : Set (Finset Site)) (P : Finset Site → Set Site → Prop)
    [decP : ∀ C A, Decidable (P C A)] :
    boundaryMeasure L β {q | q.1 ∈ E ∧ P q.1 q.2.1 ∧ P q.1 q.2.2} =
      ∑' C : Finset Site, if C ∈ E then
        Auxiliary93.rootProb L β C / (C.card : ℝ≥0∞) *
          (∑' A : Finset Site, if P C A then Auxiliary93.edge L β C A else 0) ^ 2 /
          ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        else 0 := by
  rw [Auxiliary93.boundary_atoms hβ, Measure.sum_apply_of_countable, tsum_prod']
  refine tsum_congr fun C => ?_
  rw [tsum_prod']
  by_cases hC : C ∈ E
  · let p := Auxiliary93.rootProb L β C / (C.card : ℝ≥0∞)
    let d := ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
    let w (A : Finset Site) := if P C A then Auxiliary93.edge L β C A else 0
    simp only [hC, ite_true]
    calc
      _ = ∑' A : Finset Site, ∑' B : Finset Site, p * w A * w B / d := by
        refine tsum_congr fun A => tsum_congr fun B => ?_
        by_cases hA : P C A <;> by_cases hB : P C B <;>
          simp [Measure.dirac_apply, Auxiliary93.asBoundary,
            Auxiliary93.raw, p, d, w, hC, hA, hB]
      _ = _ := by
        change _ = p * (∑' A, w A) ^ 2 / d
        simp only [div_eq_mul_inv, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ← mul_assoc,
          pow_two]
  · simp [Measure.dirac_apply, Auxiliary93.asBoundary, hC]

private theorem normalize_middle_square (p c s g x : ℝ≥0∞)
    (hc : c ≠ 0) (hc' : c ≠ ⊤) (hg : g ≠ 0) (hg' : g ≠ ⊤) :
    p / c * s ^ 2 / (g ^ 2 * x) = p * (c * (s / (g * c)) ^ 2) / x := by
  simp only [div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (pow_ne_zero 2 hg)) (Or.inl (ENNReal.pow_ne_top hg')),
    ENNReal.mul_inv (Or.inl hg) (Or.inl hg'), ENNReal.inv_pow]
  calc
    _ = p * (c * c⁻¹) * (c⁻¹ * (s * g⁻¹) ^ 2) * x⁻¹ := by
      rw [ENNReal.mul_inv_cancel hc hc', mul_one]
      ring
    _ = _ := by ring

/-- Factoring the two identical exterior sums leaves a square under the volume-biased law. -/
private theorem boundary_apply_exterior_square {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (E : Set (Finset Site)) (P : Finset Site → Set Site → Prop)
    [decP : ∀ C A, Decidable (P C A)] :
    boundaryMeasure L β {q | q.1 ∈ E ∧ P q.1 q.2.1 ∧ P q.1 q.2.2} =
      volumeBiased L β (finLift fun C => if C ∈ E then
        ((∫⁻ ω, ∑' A : clustersOff C ω,
          if P C A then ((A : Set Site).encard : ℝ≥0∞) * mergeRate L C A else 0
          ∂percolationMeasure L β) / ENNReal.ofReal (flowG L β * chiReal L β * C.card)) ^ 2
        else 0) := by
  have hx : 0 < chiReal L β := chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  let g := ENNReal.ofReal (flowG L β * chiReal L β)
  have hg : g ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG hx)).ne'
  have hg' : g ≠ ⊤ := ENNReal.ofReal_ne_top
  have hχ : ENNReal.ofReal (chiReal L β) = susceptibility L β := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hden : ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) =
      g ^ 2 * susceptibility L β := by
    calc
      _ = ENNReal.ofReal ((flowG L β * chiReal L β) ^ 2 * chiReal L β) := by congr 1; ring
      _ = _ := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (mul_pos hG hx).le, hχ]
  have hrow (C : Finset Site) :
      (∫⁻ ω, ∑' A : clustersOff C ω,
          if P C A then ((A : Set Site).encard : ℝ≥0∞) * mergeRate L C A else 0
          ∂percolationMeasure L β) =
        ∑' A : Finset Site, if P C A then Auxiliary93.edge L β C A else 0 := by
    rw [exterior_lintegral_eq_tsum hβ C
      (fun A => if P C A then (A.encard : ℝ≥0∞) * mergeRate L C A else 0)]
    refine tsum_congr fun A => ?_
    by_cases hA : P C A <;>
      simp [hA, Auxiliary93.edge, Set.encard_coe_eq_coe_finsetCard]
  rw [boundary_apply_exterior_tests hβ E P, volumeBiased_eq_tsum hβ]
  simp only [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right] at ⊢
  simp only [← div_eq_mul_inv]
  refine tsum_congr fun C => ?_
  by_cases hC : C ∈ E
  · simp only [hC, ite_true, hrow, hden]
    by_cases hcard : C.Nonempty
    · have hc : (C.card : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast Finset.card_ne_zero.mpr hcard
      rw [ENNReal.ofReal_mul (mul_pos hG hx).le, ENNReal.ofReal_natCast]
      exact normalize_middle_square _ _ _ _ _ hc (ENNReal.natCast_ne_top _) hg hg'
    · have hempty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hcard
      have hroot : Auxiliary93.rootProb L β (∅ : Finset Site) = 0 := by
        rw [Auxiliary93.rootProb]
        have heq : {ω : Bond → Bool | cluster ω 0 = (↑(∅ : Finset Site) : Set Site)} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro ω hω
          have hm := mem_cluster_self ω (0 : Site)
          rw [Set.mem_ofPred_eq] at hω
          simp [hω] at hm
        rw [heq, measure_empty]
      simp [hroot, hempty]
  · simp [hC]

private theorem exterior_univ_eq_attachRate {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (C : Finset Site) :
    (∫⁻ ω, ∑' A : clustersOff C ω, ((A : Set Site).encard : ℝ≥0∞) * mergeRate L C A
      ∂percolationMeasure L β) / ENNReal.ofReal (flowG L β * chiReal L β * C.card) =
      ENNReal.ofReal (attachRate L β 1 C) := by
  by_cases hC : C.Nonempty
  · have hx : 0 < chiReal L β := chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
    have hc : 0 < (C.card : ℝ) := by exact_mod_cast hC.card_pos
    have hfin : attachMoment L β C 1 ≠ ⊤ :=
      ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (susceptibility_lt_top hβ).ne)
        (Auxiliary49.attachMoment_one_le hL β C)
    rw [Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment, attachRate, volumeMoment_one,
      ← chiReal_coe, ENNReal.ofReal_div_of_pos (mul_pos (mul_pos hG hc) hx),
      ENNReal.ofReal_toReal hfin, mul_right_comm (flowG L β)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hC, Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment]
    simp [attachRate, attachMoment, attachWeight]

private theorem volumeBiased_finLift_le_mul {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (c : ℝ≥0∞)
    {F F' : Finset Site → ℝ≥0∞} (h : ∀ C, F C ≤ c * F' C) :
    volumeBiased L β (finLift F) ≤ c * volumeBiased L β (finLift F') := by
  rw [← volumeBiased_const_mul hβ, volumeBiased, volumeBiased]
  apply ENNReal.div_le_div_right
  apply lintegral_mono
  intro ω
  apply mul_le_mul_right
  by_cases hfin : (cluster ω 0).Finite
  · simpa only [finLift, dite_eq_left hfin] using h hfin.toFinset
  · simp [finLift, hfin]

set_option linter.unusedVariables false in
/-- The middle marginal is stated on arbitrary events of finite middle clusters. Each contact-rate
test uses the actual weighted normalized merger rate. -/
theorem common_boundary_middle_cluster_marginal_of_inputs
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let μ := boundaryMeasure L β
        let D := attachRate L β 1
        let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
          mergeRate L C A / ENNReal.ofReal (G * x)
        let H (I : Set ℝ≥0∞) (C : Finset (Fin 6 → ℤ)) :=
          (∫⁻ ω, ∑' A : clustersOff C ω,
            if Y C A ∈ I then ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A else 0
            ∂percolationMeasure L β) / ENNReal.ofReal (G * x * C.card)
        (∀ C : Finset (Fin 6 → ℤ), C.Nonempty → H Set.univ C = ENNReal.ofReal (D C)) ∧
        μ {q | 2 < D q.1} ≤ 4 * eta1 L β ∧
        ∀ E : Set (Finset (Fin 6 → ℤ)),
          μ {q | q.1 ∈ E} =
            volumeBiased L β (finLift fun C => if C ∈ E then ENNReal.ofReal (D C ^ 2) else 0) ∧
          μ {q | q.1 ∈ E ∧ D q.1 ≤ 2} ≤
            4 * volumeBiased L β (finLift fun C => if C ∈ E then 1 else 0) ∧
          ∀ ℓ : ℝ, 0 ≤ ℓ →
            μ {q | q.1 ∈ E ∧ D q.1 ≤ 2 ∧ ENNReal.ofReal ℓ < Y q.1 q.2.1 ∧
              ENNReal.ofReal ℓ < Y q.1 q.2.2} =
              volumeBiased L β (finLift fun C =>
                if C ∈ E ∧ D C ≤ 2 then H (Set.Ioi (ENNReal.ofReal ℓ)) C ^ 2 else 0) := by
  refine ⟨1, ?_⟩
  intro L hL T _ β hβ _ _
  dsimp only
  let D := attachRate L β 1
  have hmean := (h_moment_generator L hL β hβ).2.1
  have hG := Auxiliary49.flowG_pos_of_mean_one hβ hmean
  have hfull := exterior_univ_eq_attachRate hL hβ hG
  have hmarg (E : Set (Finset Site)) :
      boundaryMeasure L β {q | q.1 ∈ E} =
        volumeBiased L β (finLift fun C => if C ∈ E then ENNReal.ofReal (D C ^ 2) else 0) := by
    have hsquare (C : Finset Site) :
        ENNReal.ofReal (attachRate L β 1 C) ^ 2 = ENNReal.ofReal (attachRate L β 1 C ^ 2) :=
      (ENNReal.ofReal_pow (by unfold attachRate; positivity) 2).symm
    simpa only [and_true, ite_true, hfull, hsquare, D] using
      boundary_apply_exterior_square hβ hG E (fun _ _ => True)
  refine ⟨fun C _ => by simpa only [Set.mem_univ, ite_true] using hfull C, ?_, ?_⟩
  · change boundaryMeasure L β {q | q.1 ∈ {C | 2 < D C}} ≤ _
    rw [hmarg, eta1, hmean]
    apply volumeBiased_finLift_le_mul hβ
    intro C
    by_cases hC : 2 < D C
    · simp only [Set.mem_ofPred_eq, hC, ite_true]
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (D C - 2)])
    · simp [hC]
  · intro E
    refine ⟨hmarg E, ?_, ?_⟩
    · change boundaryMeasure L β {q | q.1 ∈ {C | C ∈ E ∧ D C ≤ 2}} ≤ _
      rw [hmarg]
      apply volumeBiased_finLift_le_mul hβ
      intro C
      by_cases hC : C ∈ E ∧ D C ≤ 2
      · have hD : 0 ≤ D C := by unfold D attachRate; positivity
        simp only [Set.mem_ofPred_eq, hC, ite_true, mul_one]
        rw [← ENNReal.ofReal_ofNat]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hC.2])
      · simp [hC]
    · intro ℓ _
      have htest := boundary_apply_exterior_square hβ hG {C | C ∈ E ∧ D C ≤ 2}
        (fun C A => ENNReal.ofReal ℓ < mergeRate L C A / ENNReal.ofReal (flowG L β * chiReal L β))
        (decP := fun _ _ => inferInstance)
      simp only [Set.mem_ofPred_eq, and_assoc, D] at htest
      refine htest.trans ?_
      apply congrArg (fun F => volumeBiased L β (finLift F))
      funext C
      by_cases hC : C ∈ E ∧ attachRate L β 1 C ≤ 2 <;> simp [hC, Set.mem_Ioi]

end Z6
