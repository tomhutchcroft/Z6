module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.Brackets
import Z6.Foundations.RootedLaw
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZeroAux
import Z6.Evolution.AlternatingClusterKernel
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.SpatialMassFirstDerivativeAux

/-! # First derivative of the spatial mass -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate RealInnerProductSpace

namespace Z6

open Auxiliary821 (sqDist pointGain rootProb)

private abbrev Site := Fin 6 → ℤ

private theorem lattice_sub (x y : Site) :
    latticeEuclid (x - y) = latticeEuclid x - latticeEuclid y := by
  ext i
  simp [latticeEuclid]

private theorem centered_sum (A : Finset Site) :
    ∑ x ∈ A, (latticeEuclid x - clusterCentre A) = 0 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    clusterCentre, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]

private theorem sum_norm_sub_sq (A : Finset Site) (v : EuclideanSpace ℝ (Fin 6)) :
    ∑ x ∈ A, ‖v - latticeEuclid x‖ ^ 2 =
      clusterInertia A + (A.card : ℝ) * ‖v - clusterCentre A‖ ^ 2 := by
  have h (x : Site) : v - latticeEuclid x =
      (v - clusterCentre A) - (latticeEuclid x - clusterCentre A) := by abel
  calc
    ∑ x ∈ A, ‖v - latticeEuclid x‖ ^ 2 =
        ∑ x ∈ A, (‖v - clusterCentre A‖ ^ 2 -
          2 * ⟪v - clusterCentre A, latticeEuclid x - clusterCentre A⟫ +
          ‖latticeEuclid x - clusterCentre A‖ ^ 2) :=
      Finset.sum_congr rfl fun x _ => (congrArg (fun u => ‖u‖ ^ 2) (h x)).trans (norm_sub_sq_real _ _)
    _ = _ := ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← inner_sum]
  have hz := centered_sum A
  rw [Finset.sum_sub_distrib] at hz
  rw [hz, inner_zero_right, mul_zero, sub_zero, Finset.sum_const, nsmul_eq_mul,
    clusterInertia, add_comm]

private theorem sum_sqDist (A : Finset Site) (z : Site) :
    ∑ x ∈ A, sqDist (z - x) = ENNReal.ofReal (clusterInertia A) +
      (A.card : ℝ≥0∞) * ENNReal.ofReal (‖latticeEuclid z - clusterCentre A‖ ^ 2) := by
  have hi : 0 ≤ clusterInertia A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [sqDist, lattice_sub]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), sum_norm_sub_sq,
    ENNReal.ofReal_add hi (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]

private theorem average_over_root {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (F : Set Site → Site → ℝ≥0∞)
    (hF : ∀ A w z, F ((· + z) '' A) (w + z) = F A w) :
    (∫⁻ ω, F (cluster ω 0) 0 ∂percolationMeasure L b) =
      ∫⁻ ω, (∑' w : cluster ω 0, F (cluster ω 0) w) /
        ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L b := by
  have h := lintegral_tsum_cluster_of_invariant hb
    (fun p => F p.1 p.2 / (p.1.encard : ℝ≥0∞))
    (fun A w z => by rw [hF, (add_left_injective z).encard_image])
  rw [← lintegral_congr_ae (μ := percolationMeasure L b) (f := fun ω =>
    ((cluster ω 0).encard : ℝ≥0∞) *
      (F (cluster ω 0) 0 / ((cluster ω 0).encard : ℝ≥0∞)))] 
  · rw [← h]
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  · filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
    rw [mul_comm, ENNReal.div_mul_cancel
      (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω]

private theorem spatial_mass_eq {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    spatialSecondMoment L b = 2 * clusterAverage L b (finLift fun A =>
      (A.card : ℝ≥0∞) * ENNReal.ofReal (clusterInertia A)) := by
  let F (A : Set Site) (w : Site) := ∑' x : A, sqDist (x - w)
  have hF (A : Set Site) (w z : Site) : F ((· + z) '' A) (w + z) = F A w := by
    unfold F
    let e := Equiv.Set.image (fun x : Site => x + z) A (add_left_injective z)
    rw [← e.tsum_eq (fun x => sqDist (x - (w + z)))]
    exact tsum_congr fun x => congrArg sqDist (add_sub_add_right_eq_sub x.1 w z)
  have hmass : spatialSecondMoment L b = ∫⁻ ω, F (cluster ω 0) 0
      ∂percolationMeasure L b := by
    rw [Auxiliary853.spatialSecondMoment_eq_tsum, ← Auxiliary853.lintegral_tsum_cluster]
    simp [F, sqDist]
  let H (K : Set Site) := finLift (fun A => (A.card : ℝ≥0∞) *
    ENNReal.ofReal (clusterInertia A)) K / (K.encard : ℝ≥0∞)
  rw [hmass, average_over_root hb F hF]
  change _ = 2 * ∫⁻ ω, H (cluster ω 0) ∂percolationMeasure L b
  rw [← lintegral_const_mul'' _ (aemeasurable_comp_cluster' hb H)]
  refine lintegral_congr_ae ((Auxiliary853.ae_cluster_finset hb).mono fun ω ⟨A, hA⟩ => ?_)
  dsimp only [H]
  rw [hA, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  simp only [div_eq_mul_inv, ← mul_assoc]
  congr 1
  change (∑' w : (A : Set Site), ∑' x : (A : Set Site), sqDist ((x : Site) - w)) = _
  rw [Finset.tsum_subtype' A (fun w => ∑' x : (A : Set Site), sqDist ((x : Site) - w))]
  have hsum (w : Site) : (∑' x : (A : Set Site), sqDist ((x : Site) - w)) =
      ∑ x ∈ A, sqDist (x - w) := by
    rw [Finset.tsum_subtype' A (fun x => sqDist (x - w))]
  simp only [hsum]
  rw [Finset.sum_comm]
  simp_rw [sum_sqDist]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ← clusterInertia]
  ring

private theorem attachMeasure_shift (L : ℕ) (b : ℝ≥0) (A : Finset Site) (y z : Site) :
    attachMeasure L b (A.map (Equiv.addRight z).toEmbedding) (y + z) =
      attachMeasure L b A y := by
  classical
  unfold attachMeasure
  let B := A.map (Equiv.addRight z).toEmbedding
  let f (C : Finset Site) (v x : Site) :=
    ENNReal.ofReal (attachWeight L C x) * twoPointOff L b C x v
  change (∑' x : ↥((B : Set Site)ᶜ), f B (y + z) x) =
    ∑' x : ↥((A : Set Site)ᶜ), f A y x
  rw [tsum_subtype, tsum_subtype, ← (Equiv.addRight z).tsum_eq
    (((B : Set Site)ᶜ).indicator (f B (y + z)))]
  refine tsum_congr fun x => ?_
  have hw : attachWeight L B (x + z) = attachWeight L A x := by
    simp [attachWeight, B, Finset.sum_map, add_sub_add_right_eq_sub]
  by_cases hx : x ∈ A
  · simp [hx, B]
  · simp [hx, B, f, hw, Auxiliary77.off_shift]

private noncomputable def spatialGain (L : ℕ) (b : ℝ≥0) (A : Finset Site) (w : Site) : ℝ≥0∞ :=
    ∑' z : Site, sqDist (z - w) * attachMeasure L b A z

private theorem spatialGain_shift (L : ℕ) (b : ℝ≥0) (A : Set Site) (w z : Site) :
    finLift (fun B => spatialGain L b B (w + z)) ((· + z) '' A) =
      finLift (fun B => spatialGain L b B w) A := by
  classical
  by_cases hA : A.Finite
  · let C := hA.toFinset.map (Equiv.addRight z).toEmbedding
    have hC : (C : Set Site) = (· + z) '' A := by simp [C]
    rw [← hC, finLift_coe, ← hA.coe_toFinset, finLift_coe]
    unfold spatialGain
    rw [← (Equiv.addRight z).tsum_eq
      (fun y => sqDist (y - (w + z)) * attachMeasure L b C y)]
    exact tsum_congr fun y => by
      simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub, C, attachMeasure_shift]
  · have hB : ¬ ((· + z) '' A).Finite :=
      fun h => hA ((Set.finite_image_iff (add_left_injective z).injOn).1 h)
    simp only [finLift, dite_eq_right hA, dite_eq_right hB]

private theorem sum_spatialGain (L : ℕ) (b : ℝ≥0) (A : Finset Site) :
    ∑ w ∈ A, spatialGain L b A w =
      ENNReal.ofReal (clusterInertia A) * attachMoment L b A 1 +
      (A.card : ℝ≥0∞) * attachSecondMoment L b A := by
  have hm : (∑' z, attachMeasure L b A z) = attachMoment L b A 1 := by
    unfold attachMeasure attachMoment
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, Auxiliary47.offMoment_one_eq_tsum_twoPointOff]
  simp only [spatialGain]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  simp_rw [← Finset.sum_mul, sum_sqDist, add_mul, mul_assoc]
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hm, attachSecondMoment]

private theorem spatial_bracket {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    (∑' z, sqDist z * pointGain L b z) =
      clusterAverage L b (finLift fun A => ENNReal.ofReal (clusterInertia A) * attachMoment L b A 1 +
        (A.card : ℝ≥0∞) * attachSecondMoment L b A) := by
  let F (A : Set Site) (w : Site) := finLift (fun B => spatialGain L b B w) A
  have hF := spatialGain_shift L b
  calc
    _ = ∑' A, rootProb L b A * spatialGain L b A 0 := by
      simp only [pointGain, ← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_congr fun A => ?_
      simp only [spatialGain, sub_zero, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun z => by ac_rfl
    _ = ∫⁻ ω, F (cluster ω 0) 0 ∂percolationMeasure L b := by
      rw [lintegral_comp_cluster_eq_tsum hb]
      simp only [finLift_coe, rootProb]
    _ = _ := by
      rw [average_over_root hb F hF, clusterAverage]
      refine lintegral_congr_ae ((Auxiliary853.ae_cluster_finset hb).mono fun ω ⟨A, hA⟩ => ?_)
      dsimp only
      rw [hA, finLift_coe]
      simp only [F, finLift_coe, Finset.tsum_subtype', sum_spatialGain]

set_option linter.unusedVariables false in
/-- The first derivative of the spatial mass, expressed using the exterior attachment measure and the
inertia of the root cluster. -/
theorem spatial_mass_first_derivative_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (instF : Fintype Λ) (instD : DecidableEq Λ)
      (J : Sym2 Λ → ℝ) (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (hβ : 0 ≤ β),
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
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (h_box_truncation : ∀ (L : ℕ),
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
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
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
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    spatialSecondMoment L β =
      2 * clusterAverage L β (finLift fun A =>
        (A.card : ℝ≥0∞) * ENNReal.ofReal (clusterInertia A)) ∧
    clusterAverage L β (finLift fun A => ENNReal.ofReal (clusterInertia A) * attachMoment L β A 1 +
      (A.card : ℝ≥0∞) * attachSecondMoment L β A) < ⊤ ∧
    HasDerivWithinAt (fun b : ℝ => (spatialSecondMoment L b.toNNReal).toReal)
      (clusterAverage L β (finLift fun A =>
        ENNReal.ofReal (clusterInertia A) * attachMoment L β A 1 +
          (A.card : ℝ≥0∞) * attachSecondMoment L β A)).toReal
      (Set.Ici 0) β := by
  have hd := Auxiliary821.spatial_box_to_lattice hL hβ
  dsimp only at hd
  rw [spatial_bracket hβ] at hd
  exact ⟨spatial_mass_eq hβ, hd⟩

end Z6
