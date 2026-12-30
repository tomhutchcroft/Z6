module

public import Mathlib
import Z6.Proofs.DecoratedCycleFourMarkCapAndTailAux
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
public import Z6.Defs.Sec7
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureFourierMarkTransportAux
public import Z6.Proofs.CycleGeneratorRootResidualBoundAux
import all Z6.Proofs.CycleGeneratorRootResidualBoundAux
import Z6.Proofs.TwoContactPolynomialReductionToOne
public import Z6.Proofs.CappedClosingCycleParityBoundAux
import all Z6.Proofs.CappedClosingCycleParityBoundAux
import Z6.Proofs.SequentialClusterExposureCoupling
import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Proofs.OddFirstCycleSmallRateBoundaryAux
import all Z6.Proofs.OddFirstCycleSmallRateBoundaryAux
import Z6.Proofs.IncreasingDistinctClusterComparison
import Z6.Proofs.PrescribedClustersProbabilityInVolume
import Z6.Foundations.ClusterConditioning
public import Z6.Proofs.GenuineParityIdentificationMass
import all Z6.Proofs.GenuineParityIdentificationMass
public import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux

/-! # Estimates for the four-mark reduction -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary1457
section OddPath
open Auxiliary576
variable {L : ℕ} {β : ℝ≥0}

private theorem odd_law_eq (g : ContactGraph) :
    Auxiliary164.joLaw g = hybridLaw (fun i => g.odd i = true) (fun _ => ∅)
      (fun A _ => unionShapes (fun i : {i // g.odd i = true} => A i)) := by
  funext ω A
  apply propext
  have hu : unionShapes (fun i : {i // g.odd i = true} => A i) = g.oddUnion A := by
    ext x
    simp only [unionShapes, ContactGraph.oddUnion, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Subtype.exists, Finset.mem_filter, exists_prop]
  simp only [Auxiliary164.joLaw, hybridLaw, distinctEvent, Set.mem_ofPred_eq, off_empty, hu]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun i => h1 i i.2, fun i j h => Subtype.ext (h2 _ _ i.2 j.2 h)⟩,
      fun i => h3 i (Bool.eq_false_iff.mpr i.2)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun i hi => h1 ⟨i, hi⟩, fun i j hi hj h => congrArg Subtype.val
      (h2 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h), fun i hi => h3 ⟨i, Bool.eq_false_iff.mp hi⟩⟩

private theorem independent_odd (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (r : Fin g.n → Site) (w : (Fin g.n → Finset Site) → ℝ≥0∞)
    (hw : Monotone w) (hr : ∀ A, w A ≠ 0 → ∀ i, r i ∈ A i) :
    atomSum L β (Auxiliary164.joLaw g) w ≤
      ∑' A : Fin g.n → Finset Site, (∏ i, Auxiliary93.shapeProb L β ∅ (A i)) * w A := by
  let p (i : Fin g.n) := g.odd i = true
  let U (A : Subtype p → Finset Site) := unionShapes A
  let F (A : Fin g.n → Finset Site) (_ : Fin g.n) := U (fun i : Subtype p => A i)
  have he : Auxiliary164.joLaw g = hybridLaw p (fun _ => ∅) F := by
    unfold p F U
    exact odd_law_eq g
  have hseq : Sequential L β := by
    intro n U r hr f hf hfm
    have inc := increasing_distinct_cluster_comparison_of_inputs
      (fun L β hb _ D r hr => sequential_cluster_exposure_coupling_of_inputs
        prescribed_clusters_probability_in_volume
        (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) L β hb D r hr)
      L β hb ((U : Set Site)ᶜ) r hr
    exact inc.1 (fun S => f (fun i => (S i).1)) (hf.comp fun _ _ h i => (h i).1)
      (hfm.comp (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)))
  rw [he]
  let : DecidablePred p := fun _ => Classical.propDecidable _
  refine le_trans (b := atomSum L β (hybridLaw p (fun _ => ∅) (fun _ _ => ∅)) w) ?_ ?_
  · rw [atomSum_split L β p _ w (distinctMass L β ∅)
      (fun B => independentMass L β (fun _ => U B)) (fun A => by simpa only [F] using hybrid_prob L β p (fun _ => ∅) F A),
      atomSum_split L β p _ w (distinctMass L β ∅)
      (fun _ => independentMass L β (fun _ => ∅)) (fun A => by simpa only using hybrid_prob L β p (fun _ => ∅) (fun _ _ => ∅) A)]
    refine tsum_le_tsum fun B => mul_le_mul_right ?_ _
    exact independent_domain_le hb _ _ (fun _ => Finset.empty_subset _)
      (fun i : {i // ¬ p i} => r i) _ (hw.comp (merge_mono p B))
      (fun C hC i => by
        simpa only [(restrict_merge p B C).2 i] using hr ((splitShapes p).symm (B,C)) hC i)
  · refine (hybrid_le_separate hb hseq p r (fun _ => ∅) (fun _ _ => ∅) (fun _ _ => le_rfl)
      (fun _ _ => ∅) (fun _ _ => rfl) (fun _ _ => rfl) w hw hr).trans_eq ?_
    exact tsum_congr fun A => by rw [separate_prob]; rfl

-- Translation averaging of the shape at the leaf.
private theorem leaf_sum (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (f : Set Site → ℝ≥0∞) (hf : ∀ z B, f ((· + z) '' B) = f B) :
    (∑' B : Finset Site, Auxiliary93.shapeProb L β ∅ B *
      ((B.card : ℝ≥0∞) * (mergeRate L A B * f B))) =
      A.card * (susceptibility L β * volumeBiased L β f) := by
  have htr (z : Site) (B : Finset Site) : Auxiliary93.shapeProb L β ∅ (Auxiliary93.translate z B) =
      Auxiliary93.shapeProb L β ∅ B := by
    rw [Auxiliary93.translate_apply]
    simpa only [Finset.image_empty] using Auxiliary93.shapeProb_shift L β ∅ B z
  let W (B : Finset Site) := mergeRate L A B * f B
  have hh (B : Finset Site) :
      (∑' x, mergeRate L A (Auxiliary93.translate x B)) = (A.card : ℝ≥0∞) * B.card := by
    simp only [Auxiliary93.translate_apply, Finset.coe_image, Auxiliary49.mergeRate_finite_left]
    have h (x : Site) :
        (∑' y : (· + x) '' (B : Set Site), ENNReal.ofReal (attachWeight L A y)) =
          ∑' y : (B : Set Site), ENNReal.ofReal (attachWeight L A (y + x)) :=
      tsum_image (fun y => ENNReal.ofReal (attachWeight L A y)) (add_left_injective x).injOn
    simp_rw [h]
    rw [tsum_comm]
    have hx (y : (B : Set Site)) :
        (∑' x, ENNReal.ofReal (attachWeight L A (y + x))) = A.card :=
      ((Equiv.addLeft (y : Site)).tsum_eq _).trans (Auxiliary243.weight_sum hL A)
    simp [hx, tsum_fintype, mul_comm]
  have hmean :
      (∑' B, Auxiliary93.shapeProb L β ∅ B * (B.card * W B)) =
        ∑' B, Auxiliary93.rootProb L β B * ∑' x, W (Auxiliary93.translate x B) := by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm (f := fun B x => Auxiliary93.rootProb L β B * W (Auxiliary93.translate x B))]
    calc
      _ = ∑' x : Site, ∑' B, if x ∈ B then Auxiliary93.shapeProb L β ∅ B * W B else 0 := by
        rw [tsum_comm]
        refine tsum_congr fun B => ?_
        rw [tsum_eq_sum (s := B) (fun x hx => ite_eq_right hx)]
        simp [mul_left_comm]
      _ = _ := by
        refine tsum_congr fun x => ?_
        rw [← (Auxiliary93.translate x).tsum_eq (fun B : Finset Site =>
          if x ∈ B then Auxiliary93.shapeProb L β ∅ B * W B else 0)]
        refine tsum_congr fun B => ?_
        have hx : x ∈ Auxiliary93.translate x B ↔ 0 ∈ B := by rw [Auxiliary93.translate_apply]; simp
        simp only [hx, htr, Auxiliary93.rootProb, Auxiliary93.rootProb_eq, ite_mul, zero_mul]
  change (∑' B, Auxiliary93.shapeProb L β ∅ B * (B.card * W B)) = _
  rw [hmean, volumeBiased, Auxiliary93.root_mass_lintegral hb,
    ENNReal.mul_div_cancel (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
      (susceptibility_lt_top hb).ne, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun B => ?_
  simp only [W, Auxiliary93.translate_apply, Finset.coe_image, hf, ENNReal.tsum_mul_right]
  rw [show (∑' x, mergeRate L A ((· + x) '' (B : Set Site))) =
    (B.card : ℝ≥0∞) * A.card by
      simpa only [mul_comm, Auxiliary93.translate_apply, Finset.coe_image] using hh B, Auxiliary93.rootedMass]
  ac_rfl

private noncomputable def pathWeight (L : ℕ) {n : ℕ}
    (f : Fin (n+1) → Set Site → ℝ≥0∞) (A : Fin (n+1) → Finset Site) : ℝ≥0∞ :=
  (∏ i : Fin n, mergeRate L (A i.castSucc) (A i.succ)) *
    (A (Fin.last n)).card * ∏ i, f i (A i)

private theorem independent_path (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (f : Fin (n+1) → Set Site → ℝ≥0∞)
    (hf : ∀ i z B, f i ((· + z) '' B) = f i B) (A : Finset Site) :
    (∑' B : Fin n → Finset Site, (∏ i, Auxiliary93.shapeProb L β ∅ (B i)) * pathWeight L f (Fin.cons A B)) =
      (A.card : ℝ≥0∞) * (f 0 A * (susceptibility L β ^ n * ∏ i : Fin n, volumeBiased L β (f i.succ))) := by
  induction n generalizing A with
  | zero => simp [pathWeight]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Finset Site)).tsum_eq, tsum_prod']
    have he (B : Finset Site) (C : Fin n → Finset Site) :
        pathWeight L f (Fin.cons A (Fin.cons B C)) =
          (mergeRate L A B * f 0 A) * pathWeight L (fun i => f i.succ) (Fin.cons B C) := by
      simp only [pathWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        ]
      ac_rfl
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, he]
    calc
      _ = ∑' B : Finset Site, Auxiliary93.shapeProb L β ∅ B * (mergeRate L A B * f 0 A) *
          ∑' C : Fin n → Finset Site, (∏ i, Auxiliary93.shapeProb L β ∅ (C i)) *
            pathWeight L (fun i => f i.succ) (Fin.cons B C) := by
        simp only [← ENNReal.tsum_mul_left]
        exact tsum_congr fun B => tsum_congr fun C => by ac_rfl
      _ = _ := by
        simp_rw [ih (fun i => f i.succ) (fun i => hf i.succ)]
        let D := susceptibility L β ^ n * ∏ i : Fin n, volumeBiased L β (f i.succ.succ)
        have hh (B : Finset Site) :
            Auxiliary93.shapeProb L β ∅ B * (mergeRate L A B * f 0 A) *
                (B.card * (f 1 B * D)) =
              (Auxiliary93.shapeProb L β ∅ B * (B.card * (mergeRate L A B * f 1 B))) * (f 0 A * D) := by
          ac_rfl
        change (∑' B : Finset Site, Auxiliary93.shapeProb L β ∅ B * (mergeRate L A B * f 0 A) *
          (B.card * (f 1 B * D))) = _
        simp_rw [hh]
        rw [ENNReal.tsum_mul_right, leaf_sum hL hb A (f 1) (hf 1), pow_succ]
        unfold D
        ac_rfl

-- Resolve one endpoint on each edge of the path before restoring the domains.
private theorem odd_path_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) {n : ℕ} (e : Fin (n+1) ≃ Fin g.n) (f : Fin (n+1) → Set Site → ℝ≥0∞)
    (hmono : ∀ i, Monotone (f i)) (htr : ∀ i z A, f i ((· + z) '' A) = f i A) :
    atomSum L β (Auxiliary164.joLaw g) (fun A =>
      if (0 : Site) ∈ A (e 0) then pathWeight L f (A ∘ e) else 0) ≤
      susceptibility L β ^ (n+1) * ∏ i, volumeBiased L β (f i) := by
  let P (A : Fin (n+1) → Finset Site) :=
    if (0 : Site) ∈ A 0 then pathWeight L f A else 0
  let R (y : Fin n → Site) (A : Fin (n+1) → Finset Site) :=
    if (0 : Site) ∈ A 0 then
      (∏ i : Fin n, if y i ∈ A i.succ then mergeRate L (A i.castSucc) ({y i} : Finset Site) else 0) *
      (A (Fin.last n)).card * ∏ i, f i (A i) else 0
  have hR (A) : P A = ∑' y, R y A := by
    by_cases h : (0 : Site) ∈ A 0
    · simp only [P, R, h, ite_true, ENNReal.tsum_mul_right, pathWeight]
      congr 2
      rw [prod_weights (X := fun _ => Site) (fun i y =>
        if y ∈ A i.succ then mergeRate L (A i.castSucc) ({y} : Finset Site) else 0)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Auxiliary49.mergeRate_finite_left L (A i.castSucc),
        tsum_subtype (A i.succ : Set Site) (fun y => ENNReal.ofReal (attachWeight L (A i.castSucc) y))]
      refine tsum_congr fun y => ?_
      by_cases hy : y ∈ A i.succ
      · simp [hy, Auxiliary49.mergeRate_finite_left]
      · simp [hy]
    · simp [P, R, h]
  have hmonoR (y) : Monotone (R y) := by
    intro A B h
    unfold R
    split_ifs with ha hb
    · refine mul_le_mul' (mul_le_mul' (Finset.prod_le_prod (fun i _ => ?_)) ?_)
        (Finset.prod_le_prod fun i _ => hmono i (Finset.coe_subset.mpr (h i)))
      · by_cases hy : y i ∈ A i.succ
        · rw [ite_eq_left hy, ite_eq_left (h i.succ hy), Auxiliary45.mergeRate_symm, Auxiliary45.mergeRate_symm L (B _ : Set Site)]
          exact Auxiliary2966.mergeRate_mono L _ (Finset.coe_subset.mpr (h _))
        · rw [ite_eq_right hy]; exact zero_le
      · exact_mod_cast Finset.card_le_card (h (Fin.last n))
    · exact (hb (h _ ha)).elim
    · exact zero_le
    · exact le_rfl
  let prob (A : Fin g.n → Finset Site) := ∏ i, Auxiliary93.shapeProb L β ∅ (A i)
  have h (y : Fin n → Site) :
      atomSum L β (Auxiliary164.joLaw g) (fun A => R y (A ∘ e)) ≤
        ∑' A : Fin g.n → Finset Site, prob A * R y (A ∘ e) := by
    refine independent_odd hb g (Fin.cons 0 y ∘ e.symm) _
      (fun _ _ h => hmonoR y (fun i => h (e i))) ?_
    intro A hA i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp only [Function.comp_apply, e.symm_apply_apply]
    unfold R at hA
    split at hA
    next ha =>
      cases j using Fin.cases with
      | zero => exact ha
      | succ j =>
        by_contra hj
        exact hA (by rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), zero_mul, zero_mul])
    next => contradiction
  have hc :
      atomSum L β (Auxiliary164.joLaw g) (fun A => P (A ∘ e)) ≤
        ∑' A : Fin g.n → Finset Site, prob A * P (A ∘ e) := by
    simp only [atomSum, hR, ← ENNReal.tsum_mul_left]
    rw [tsum_comm, tsum_comm (f := fun A y => prob A * R y (A ∘ e))]
    exact tsum_le_tsum h
  refine hc.trans_eq ?_
  rw [← (e.arrowCongr (Equiv.refl (Finset Site))).tsum_eq]
  change (∑' A : Fin (n+1) → Finset Site,
    (∏ i, Auxiliary93.shapeProb L β ∅ (A (e.symm i))) * P ((A ∘ e.symm) ∘ e)) = _
  have he (A : Fin (n+1) → Finset Site) : (A ∘ e.symm) ∘ e = A := by funext i; simp
  simp_rw [he]
  have hprod (A : Fin (n+1) → Finset Site) :
      (∏ i, Auxiliary93.shapeProb L β ∅ (A (e.symm i))) = ∏ i, Auxiliary93.shapeProb L β ∅ (A i) :=
    Equiv.prod_comp e.symm (fun i : Fin (n+1) => Auxiliary93.shapeProb L β ∅ (A i))
  simp_rw [hprod]
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Finset Site)).tsum_eq, tsum_prod']
  let D := susceptibility L β ^ n * ∏ i : Fin n, volumeBiased L β (f i.succ)
  calc
    _ = ∑' A : Finset Site, Auxiliary93.rootedMass L β A * f 0 A * D := by
      refine tsum_congr fun A => ?_
      rw [Auxiliary93.rootedMass, Auxiliary93.rootProb, Auxiliary93.rootProb_eq]
      by_cases hA : (0 : Site) ∈ A
      · simp only [P, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hA, ite_true,
          mul_assoc, ENNReal.tsum_mul_left, independent_path hL hb n f htr]
        unfold D
        ac_rfl
      · simp [P, hA]
    _ = _ := by
      have hi : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * f 0 (cluster ω 0) ∂percolationMeasure L β) =
          susceptibility L β * volumeBiased L β (f 0) := by
        rw [volumeBiased, ENNReal.mul_div_cancel (zero_lt_one.trans_le
          (one_le_susceptibility L β)).ne' (susceptibility_lt_top hb).ne]
      rw [ENNReal.tsum_mul_right, ← Auxiliary93.root_mass_lintegral hb, hi]
      rw [Fin.prod_univ_succ, pow_succ]
      unfold D
      ring

private theorem odd_shape_raw (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (root : Fin g.n) (a : Fin g.n → ℕ) (γ : ℝ) (f : Auxiliary1033.Test g) :
    exposureSum L β g root (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a
      (withCutoff L β g a γ fun _ A _ _ => f A) =
      atomSum L β (Auxiliary164.joLaw g) (fun A => if (0 : Site) ∈ A root then
        (∏ e, mergeRate L (A (g.ends e).1) (A (g.ends e).2)) *
          (∏ i, ((A i).card : ℝ≥0∞) ^ a i) / (A root).card *
          (cutoffWeight L β g γ A * f A) else 0) := by
  rw [Auxiliary1033.raw_eq hb]
  unfold Auxiliary1033.mass atomSum
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => ?_
  unfold Auxiliary1033.row Auxiliary1033.base Auxiliary1033.prob Auxiliary1033.share
  dsimp only
  rw [Auxiliary1033.card_formula (g := g) (Auxiliary1033.zpos hb)]
  split_ifs
  · simp only [div_eq_mul_inv]; ac_rfl
  · simp

theorem odd_good_volume_tail (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) (hk : 0 < k) (a : Fin (2*k) → ℕ) (ha : (∑ i, a i) = 4)
    (t : Fin (2*k)) (ν γ : ℝ) (_hν : 0 < ν) (_hγ : 0 < γ) (j : ℕ) {C : ℝ} (hC : 0 < C)
    (hG : 0 < flowG L β) (hl : 0 < flowLambda L β) (_hl₁ : flowLambda L β ≤ 1)
    (hv : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ j) ≤ ENNReal.ofReal C) :
    let g := ContactGraph.cycle k
    let root : Fin (2*k) := ⟨0, by omega⟩
    exposureJo L β g root a (withCutoff L β g a γ fun _ A _ _ =>
      if flowLambda L β ^ (-ν) < normalizedVolume L β (A t) ∧
        ¬ Auxiliary1033.badShape L β g γ A then 1 else 0) ≤
      C * flowLambda L β ^ (ν * j - 7 * γ - 1) / flowG L β ^ (2*k-1) := by
  intro g root
  let n := 2*k-1
  let e : Fin (n+1) ≃ Fin (2*k) := finCongr (by unfold n; omega)
  let lam := flowLambda L β
  let G := flowG L β
  let χ := chiReal L β
  let ζ := zetaReal L β
  let c := lam ^ (-ν)
  let W (i : Fin (n+1)) (A : Set Site) := if e i = t then
    if ENNReal.ofReal (c * ζ) < (A.encard : ℝ≥0∞) then (1 : ℝ≥0∞) else 0 else 1
  let D := G * χ * ζ ^ 2 * lam ^ (-7 * γ)
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hb'
  have hζ : 0 < ζ := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hc : 0 < c := Real.rpow_pos_of_pos hl _
  have hS : susceptibility L β = ENNReal.ofReal χ := by
    rw [show χ = _ from chiReal_coe L β, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hf (i) : Monotone (W i) := by
    intro A B hAB
    by_cases h : e i = t
    · simp only [W, h, ite_true]
      split_ifs with ha hb
      · exact le_rfl
      · exact (hb (ha.trans_le (ENat.toENNReal_le.mpr (Set.encard_le_encard hAB)))).elim
      all_goals simp
    · simp [W, h]
  have htr (i z A) : W i ((· + z) '' A) = W i A := by
    simp only [W, (add_left_injective z).encard_image A]
  have htest {A : Set Site} (hf : (A.encard : ℝ≥0∞) ≠ ⊤) :
      ENNReal.ofReal (c * ζ) < (A.encard : ℝ≥0∞) ↔ c < normalizedVolume L β A := by
    rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal (by positivity)]
    exact (lt_div_iff₀ hζ).symm
  have hrot : finRotate (2*k) (e (Fin.last n)) = root := by
    apply Fin.ext
    rw [Auxiliary167.rot_val (2*k) (by omega)]
    change (if n + 1 < 2*k then n+1 else 0) = 0
    rw [ite_eq_right (by unfold n; omega)]
  have mark (A : Fin g.n → Finset Site) (hcut : cutoffWeight L β g γ A ≠ 0)
      (hg : ¬ Auxiliary1033.badShape L β g γ A) (hr : (0 : Site) ∈ A root) :
      (∏ i, ((A i).card : ℝ≥0∞) ^ a i) / (A root).card ≤
        (A (e (Fin.last n))).card * ENNReal.ofReal (ζ ^ 2 * lam ^ (-6*γ)) := by
    let x := lam ^ (-γ)
    have hx : 0 < x := Real.rpow_pos_of_pos hl _
    have hlo : x⁻¹ = lam ^ γ := by unfold x; rw [Real.rpow_neg hl.le, inv_inv]
    have hcut' (i) : lam ^ γ ≤ normalizedVolume L β (A i) := by
      by_contra hn
      exact hcut (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hn))
    have hh := Auxiliary1205.marks hζ hx hx A a (by change 2 ≤ ∑ i : Fin (2*k), a i; rw [ha]; decide) root (e (Fin.last n))
      (fun i => ⟨by simpa only [hlo, Auxiliary1205.normalized_finset] using hcut' i,
        by simpa only [Auxiliary1205.normalized_finset] using
          (le_of_not_gt fun h => hg (.inl ⟨i, h⟩) : normalizedVolume L β (A i) ≤ x)⟩)
    simp only [Auxiliary1205.share, hr, ite_true, ← div_eq_mul_inv] at hh
    change _ ≤ _ * ENNReal.ofReal (Auxiliary1205.markedCost ζ x x (∑ i : Fin (2*k), a i)) at hh
    rw [ha, Auxiliary1205.markedCost] at hh
    refine hh.trans_eq ?_
    congr 2
    norm_num only [Nat.reduceSub, mul_assoc, ← pow_add]
    unfold x lam
    rw [← Real.rpow_mul_natCast hl.le]
    congr 1
    ring
  have hedges (A : Fin g.n → Finset Site) :
      (∏ i : Fin (2*k), mergeRate L (A i) (A (finRotate (2*k) i))) =
        (∏ i : Fin n, mergeRate L (A (e i.castSucc)) (A (e i.succ))) *
          mergeRate L (A (e (Fin.last n))) (A root) := by
    rw [← e.prod_comp, Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hi : finRotate (2*k) (e i.castSucc) = e i.succ := by
        apply Fin.ext
        rw [Auxiliary167.rot_val (2*k) (by omega)]
        change (if i.val + 1 < 2*k then i.val + 1 else 0) = i.val + 1
        rw [ite_eq_left (by have := i.isLt; unfold n at this; omega)]
      rw [hi]
    · rw [hrot]
  let test : Auxiliary1033.Test g := fun A =>
    if c < normalizedVolume L β (A t) ∧ ¬ Auxiliary1033.badShape L β g γ A then 1 else 0
  have hprob := odd_path_bound hL hb g e W hf htr
  have hmono : exposureSum L β g root (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a
      (withCutoff L β g a γ fun _ A _ _ => test A) ≤
      ENNReal.ofReal D * (susceptibility L β ^ (n+1) * ∏ i, volumeBiased L β (W i)) := by
    rw [odd_shape_raw hb g root a γ test]
    refine le_trans ?_ (mul_le_mul_right hprob _)
    unfold atomSum
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    rw [mul_left_comm]
    apply mul_le_mul_right
    by_cases hcond : c < normalizedVolume L β (A t) ∧ ¬ Auxiliary1033.badShape L β g γ A
    · by_cases hc' : cutoffWeight L β g γ A = 0
      · simp [test, hc']
      · have hW : (∏ i, W i ((A ∘ e) i)) = 1 := by
          apply Finset.prod_eq_one
          intro i _
          have hF : ((A t : Set Site).encard : ℝ≥0∞) ≠ ⊤ := by
            simp [Set.encard_coe_eq_coe_finsetCard]
          by_cases hi : e i = t
          · change W i (A (e i) : Set Site) = 1
            rw [hi]
            simp only [W, hi, ite_true, (htest hF).mpr hcond.1]
          · simp [W, hi]
        have hh : mergeRate L (A (e (Fin.last n))) (A root) ≤ ENNReal.ofReal (G*χ*lam^(-γ)) :=
          le_of_not_gt fun h => hcond.2 (Or.inr (Or.inr ⟨e (Fin.last n), by
            simpa only [g, ContactGraph.cycle, hrot] using h⟩))
        have hval : pathWeight L W (A ∘ e) =
            (∏ i : Fin n, mergeRate L (A (e i.castSucc)) (A (e i.succ))) *
              (A (e (Fin.last n))).card := by
          unfold pathWeight
          rw [hW, mul_one]
          rfl
        simp only [test, ite_eq_left hcond, mul_one]
        change _ ≤ ENNReal.ofReal D * if (0 : Site) ∈ A root then pathWeight L W (A ∘ e) else 0
        rw [hval]
        split
        next hr =>
          change ((∏ i : Fin (2*k), mergeRate L (A i) (A (finRotate (2*k) i))) *
            (∏ i : Fin (2*k), ((A i).card : ℝ≥0∞) ^ a i)) / (A root).card *
              cutoffWeight L β g γ A ≤ _
          rw [mul_div_assoc, hedges]
          refine (mul_le_of_le_one_right' (Auxiliary164.cutoffWeight_le_one L β g γ A)).trans ?_
          refine (mul_le_mul' (mul_le_mul_right hh _) (mark A hc' hcond.2 hr)).trans_eq ?_
          have hD : ENNReal.ofReal (G * χ * lam ^ (-γ)) *
              ENNReal.ofReal (ζ ^ 2 * lam ^ (-6*γ)) = ENNReal.ofReal D := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            unfold D
            rw [show -7 * γ = -γ + (-6*γ) by ring, Real.rpow_add hl]
            congr 1
            ring
          calc _ = (ENNReal.ofReal (G * χ * lam ^ (-γ)) *
              ENNReal.ofReal (ζ ^ 2 * lam ^ (-6*γ))) *
            ((∏ i : Fin n, mergeRate L (A (e i.castSucc)) (A (e i.succ))) *
              (A (e (Fin.last n))).card) := by ac_rfl
               _ = _ := by rw [hD]
        next => simp
    · simp only [test, ite_eq_right hcond, mul_zero, ite_self, zero_le]
  have hvW : (∏ i, volumeBiased L β (W i)) ≤ ENNReal.ofReal (c⁻¹ ^ j * C) := by
    rw [Finset.prod_eq_single (e.symm t)]
    · have he : W (e.symm t) = fun A => if ENNReal.ofReal (c*ζ) < (A.encard : ℝ≥0∞) then 1 else 0 := by
        funext A; simp [W]
      rw [he]
      have hpt (A : Set Site) (hA : (A.encard : ℝ≥0∞) ≠ ⊤) :
          (if ENNReal.ofReal (c*ζ) < (A.encard : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) ≤
          ENNReal.ofReal (c⁻¹ ^ j) * ENNReal.ofReal (normalizedVolume L β A) ^ j := by
        split_ifs with ha
        · have h := (htest hA).mp ha
          rw [← ENNReal.ofReal_pow (show 0 ≤ normalizedVolume L β A from
            div_nonneg ENNReal.toReal_nonneg hζ.le), ← ENNReal.ofReal_mul (by positivity),
            ENNReal.one_le_ofReal, ← mul_pow]
          exact one_le_pow₀ ((le_inv_mul_iff₀ hc).mpr (by simpa using h.le))
        · exact zero_le
      unfold volumeBiased at hv ⊢
      have hmon : ∀ᵐ ω ∂percolationMeasure L β,
          ((cluster ω 0).encard : ℝ≥0∞) *
            (if ENNReal.ofReal (c*ζ) < ((cluster ω 0).encard : ℝ≥0∞) then 1 else 0) ≤
          ENNReal.ofReal (c⁻¹ ^ j) *
            (((cluster ω 0).encard : ℝ≥0∞) * ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) ^ j) := by
        filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
        rw [mul_left_comm]
        exact mul_le_mul_right (hpt _ hω) _
      refine (ENNReal.div_le_div_right (lintegral_mono_ae hmon) _).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_div_assoc,
        ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right hv _
    · intro i _ hi
      have he : e i ≠ t := fun h => hi (e.injective (by simpa using h))
      simp only [W, he, ite_false, volumeBiased, mul_one, ← volumeMoment_one, volumeMoment, pow_one]
      exact ENNReal.div_self (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
        (susceptibility_lt_top hb).ne
    · simp
  have hbound := hmono.trans (mul_le_mul_right (mul_le_mul_right hvW _) _)
  rw [hS, ← ENNReal.ofReal_pow hχ.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at hbound
  have hU : exposureUnit L β g a = lam * χ * (G*χ)^(2*k) * ζ^2 := by
    change cycleUnitU L β (2*k) * ζ ^ (((∑ i : Fin (2*k), a i : ℕ) : ℤ) - 2) = _
    rw [ha]
    norm_num only [Nat.cast_ofNat, Int.reduceSub, zpow_ofNat]
    change χ * (G * χ) ^ (2*k) * lam * ζ ^ 2 = _
    ring
  change (exposureSum L β g root (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a
    (withCutoff L β g a γ fun _ A _ _ => test A)).toReal / _ ≤ _
  rw [hU, div_le_iff₀ (by positivity)]
  refine (ENNReal.toReal_le_of_le_ofReal (by unfold D; positivity) hbound).trans_eq ?_
  have hc' : c⁻¹ ^ j = lam ^ (ν * j) := by
    unfold c
    rw [Real.rpow_neg hl.le, inv_inv, Real.rpow_mul_natCast hl.le]
  rw [hc']
  have hn : n + 1 = 2*k := by unfold n; omega
  rw [← hn, mul_pow, pow_succ G, show ν * (j : ℝ) - 7 * γ - 1 = ν*j + (-7*γ) + (-1) by ring,
    Real.rpow_add hl, Real.rpow_add hl, Real.rpow_neg_one]
  change _ = _ / G ^ n * _
  dsimp only [D, G, χ, lam]
  have hGn : flowG L β ^ n ≠ 0 := pow_ne_zero _ hG.ne'
  field_simp [hG.ne', hGn, hl.ne']

end OddPath
end Auxiliary1457
end Z6
