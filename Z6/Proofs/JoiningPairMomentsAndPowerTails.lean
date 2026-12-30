module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Foundations.Brackets
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux2
import Z6.Assembly.FlowGFlowVBounds

/-!
# Joining pair moments and power tails

Condition on the root cluster to identify the selecting contact marginal, then regroup the joint
law and absorb the rate power into the power of the total.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1197

abbrev Site := Fin 6 → ℤ

/-- Sum over contact endpoints outside the fixed root set, evaluated in the
exterior configuration. -/
noncomputable def row (L : ℕ) (n : ℝ) (F : ℝ≥0∞ → ℝ≥0∞) (A : Finset Site)
    (η : Bond → Bool) : ℝ≥0∞ :=
  ∑' x : {x : Site // x ∉ A}, ENNReal.ofReal (attachWeight L A x) *
    ∑' v : cluster η x, F (ENNReal.ofReal ((pivotalDist η x v : ℝ) / n))

lemma row_measurable (L : ℕ) (n : ℝ) (F : ℝ≥0∞ → ℝ≥0∞)
    (A : Finset Site) : Measurable (row L n F A) := by
  refine Measurable.tsum fun x => measurable_const.mul ?_
  have h (η : Bond → Bool) :
      (∑' v : cluster η x, F (ENNReal.ofReal ((pivotalDist η x v : ℝ) / n))) =
        ∑' v : Site, {ω : Bond → Bool | v ∈ cluster ω x}.indicator
          (fun ω => F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / n))) η := by
    rw [tsum_subtype (cluster η x) (fun v => F (ENNReal.ofReal ((pivotalDist η x v : ℝ) / n)))]
    rfl
  simp_rw [h]
  exact Measurable.tsum fun v =>
    ((measurable_of_countable (fun m : ℕ => F (ENNReal.ofReal ((m : ℝ) / n)))).comp
      (Auxiliary107.pivotalDist_measurable x v)).indicator
        ((Bridge.measurable_cluster x) (measurableSet_mem v))

lemma row_eq (L : ℕ) (n : ℝ) (F : ℝ≥0∞ → ℝ≥0∞) (ω : Bond → Bool) (A : Finset Site)
    (hA : cluster ω 0 = (A : Set Site)) :
    (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ (A : Set Site)},
      ((A : Set Site).encard : ℝ≥0∞) *
        ∑' u : (A : Set Site), ∑' x : B.val, ENNReal.ofReal (interaction L (x.1 - u.1)) *
          ∑' v : B.val, F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / n))) =
      (A.card : ℝ≥0∞) * row L n F A (closeAt A ω) := by
  rw [ENNReal.tsum_mul_left, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  apply congrArg ((A.card : ℝ≥0∞) * ·)
  let g (B : Set Site) (x : Site) := ∑' v : B, F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / n))
  let S (B : Set Site) := ∑' u : (A : Set Site), ∑' x : B,
    ENNReal.ofReal (interaction L (x.1 - u.1)) * g B x
  have h₁ : (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ (A : Set Site)}, S B.val)
      = ∑' B : clustersOff A ω, S B.val :=
    tsum_congr_set_coe S (Auxiliary49.clustersOff_eq_of_root_cluster_eq ω A hA).symm
  refine h₁.trans ?_
  have h₂ : ∀ B : clustersOff A ω, S B.val =
      ∑' x : B.val, ENNReal.ofReal (attachWeight L A x) * g B.val x :=
    fun B => Auxiliary530.sum_attach L A B.val (g B.val)
  simp_rw [h₂]
  rw [Auxiliary49.tsum_clustersOff_vertices A ω
    (fun B x => ENNReal.ofReal (attachWeight L A x) * g B x)]
  refine tsum_congr fun x => congrArg (_ * ·) (tsum_congr fun v => ?_)
  rw [Auxiliary530.pivotalDist_closeAt ω A hA x.2]

/-- Conditioning identifies the two unnormalized marginals for any test.
Measurability in the configuration follows from the countable distance range. -/
lemma single_eq_marked {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℝ) (F : ℝ≥0∞ → ℝ≥0∞) :
    rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) *
          ∑' u : A, ∑' x : B.val, ENNReal.ofReal (interaction L (x.1 - u.1)) *
            ∑' v : B.val, F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / n))) =
      rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
        (A'.card : ℝ≥0∞) * ∫⁻ ω,
          ∑' C : clustersOff A' ω, ∑' x : C.val,
            ENNReal.ofReal (attachWeight L A' x) *
              ∑' v : C.val, F (ENNReal.ofReal ((pivotalDist (closeAt A' ω) x v : ℝ) / n))
          ∂percolationMeasure L β) A) := by
  dsimp only [rootBracket]
  -- Keep both cardinality factors so that no cancellation at the empty set is needed.
  let Ψ (A : Finset Site) (η : Bond → Bool) :=
    (A.card : ℝ≥0∞) * row L n F A η / (A.card : ℝ≥0∞)
  have hm (A : Finset Site) : Measurable (Ψ A) :=
    (measurable_const.mul (row_measurable L n F A)).div_const _
  refine (Auxiliary530.lintegral_root_decomp hβ
    (fun A _ hE => cluster_conditioning_indep L β A 0 hE) Ψ hm _ ?_).trans ?_
  · intro ω A hA
    rw [hA, row_eq L n F ω A hA, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  · refine Eq.trans ?_ (lintegral_comp_cluster_eq_tsum hβ
      (fun A => finLift _ A / (A.encard : ℝ≥0∞))).symm
    refine tsum_congr fun A => ?_
    rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    have hm' : Measurable fun ω => row L n F A (closeAt A ω) :=
      (row_measurable L n F A).comp (measurable_closeAt A)
    simp only [Ψ, div_eq_mul_inv _ (A.card : ℝ≥0∞)]
    have hm'' : Measurable fun ω => (A.card : ℝ≥0∞) * row L n F A (closeAt A ω) :=
      measurable_const.mul hm'
    rw [lintegral_mul_const _ hm'', lintegral_const_mul _ hm']
    congr 3
    refine lintegral_congr fun ω => ?_
    exact (Auxiliary49.tsum_clustersOff_vertices A ω (fun C x =>
      ENNReal.ofReal (attachWeight L A x) *
        ∑' v : C, F (ENNReal.ofReal ((pivotalDist (closeAt A ω) x v : ℝ) / n)))).symm

abbrev Joint (k : ℕ) := ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)
abbrev Grouped (k : ℕ) := (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin k → ℝ≥0∞)

variable {k : ℕ}

def regroup (p : Joint k) : Grouped k := ((p.1, p.2.1, p.2.2.1), p.2.2.2)

lemma measurable_regroup : Measurable (regroup (k := k)) := by
  unfold regroup
  fun_prop

lemma group_pair (μ : Measure (Joint k)) {f : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ p, f p.1 ∂μ.map regroup) = ∫⁻ p, f (p.1, p.2.1, p.2.2.1) ∂μ :=
  lintegral_map (hf.comp measurable_fst) measurable_regroup

lemma group_single (μ : Measure (Joint k)) (i : Fin k) {f : ℝ≥0∞ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ p, f (p.2 i) ∂μ.map regroup) = ∫⁻ p, f (p.2.2.2 i) ∂μ :=
  lintegral_map (hf.comp ((measurable_pi_apply i).comp measurable_snd)) measurable_regroup

/-- Absorb the rate insertion into the power of the total. The remaining
inverse-flow insertion is allowed by the one-insertion estimate. -/
lemma tail_transport (μ : Measure (Joint k)) (G q r s : ℝ)
    (hG : 0 ≤ G) (hq : 0 ≤ q) (hr : 0 ≤ r) (t : ℝ≥0∞) :
    let Ξ (p : Joint k) := 1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
    (∫⁻ p in {p | t < Ξ p},
       Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤
    ∫⁻ p, let X := 1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ i, p.2 i
           if t < X then X ^ (q + r) * p.1.2.2 ^ (0 : ℝ) * ENNReal.ofReal (G⁻¹ ^ s)
           else 0 ∂μ.map regroup := by
  let X (p : Grouped k) := 1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ i, p.2 i
  have hX : Measurable X := by unfold X; fun_prop
  have hm : Measurable fun p : Grouped k =>
      if t < X p then X p ^ (q + r) * p.1.2.2 ^ (0 : ℝ) * ENNReal.ofReal (G⁻¹ ^ s)
      else 0 := by
    apply Measurable.ite (measurableSet_lt measurable_const hX) _ measurable_const
    fun_prop
  intro Ξ
  have hset : MeasurableSet {p | t < Ξ p} :=
    measurableSet_lt measurable_const (hX.comp measurable_regroup)
  rw [← lintegral_indicator hset]
  refine le_trans ?_ (lintegral_map hm measurable_regroup).symm.le
  refine lintegral_mono fun p => ?_
  change Set.indicator {p | t < Ξ p} _ p ≤
    if t < Ξ p then Ξ p ^ (q + r) * p.2.2.1 ^ (0 : ℝ) * ENNReal.ofReal (G⁻¹ ^ s) else 0
  by_cases hp : t < Ξ p
  · rw [Set.indicator_of_mem (show p ∈ {p | t < Ξ p} from hp), ite_eq_left hp]
    have hy : p.2.2.1 ≤ Ξ p := le_add_right le_add_self
    rw [ENNReal.rpow_zero, mul_one, ENNReal.rpow_add_of_nonneg _ _ hq hr,
      Real.rpow_neg hG, Real.inv_rpow hG]
    exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hy hr)) le_rfl
  · rw [Set.indicator_of_notMem (show p ∉ {p | t < Ξ p} from hp), ite_eq_right hp]

end Auxiliary1197

open Auxiliary1197

set_option linter.unusedVariables false in
/-- The three marginals and joint power tails under the four input estimates. -/
theorem joining_pair_moments_and_power_tails_of_inputs
    (h_joining_pair_volume_moment : ∀ (q : ℝ) (hq : 0 ≤ q)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
            let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
            pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal C)
    (h_joining_pair_rate_moment : ∀ (q : ℝ) (hq : 0 ≤ q)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
            let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
            pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal C)
    (h_selecting_contact_pivotal_volume_tail : ∀ (q : ℝ) (hq : 0 < q)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let Site := Fin 6 → ℤ
              let G := flowG L β
              let χ := chiReal L β
              let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
              let nχ := G * χ / a
              let marked (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
                rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
                  (A'.card : ℝ≥0∞) * ∫⁻ ω,
                    ∑' C : clustersOff A' ω, ∑' x : (C : Set Site),
                      ENNReal.ofReal (attachWeight L A' x) *
                        ∑' v : (C : Set Site), f (closeAt A' ω) A C x v
                    ∂percolationMeasure L β) A) / ENNReal.ofReal (G * χ ^ 2)
              marked (fun ω _ _ x v => ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ) ^ q) ≤
                ENNReal.ofReal (C * G⁻¹))
    (h_pivotal_pair_all_power_tail : ∀ (n : ℕ) (q P ν aY aG : ℝ) (hq : 0 < q) (hP : 0 < P) (hν : 0 < ν)
    (haY : 0 ≤ aY) (haG : 0 ≤ aG) (hInsert : aY = 0 ∨ aG = 0)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let Site := Fin 6 → ℤ
              let G := flowG L β
              let χ := chiReal L β
              let ζ := zetaReal L β
              let lam := flowLambda L β
              let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
                rootBracket L β (fun ω A =>
                  ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                    (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                  ENNReal.ofReal (G * χ ^ 2)
              let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
              let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
              let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
              let nχ := G * χ / a
              let marked (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
                rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
                  (A'.card : ℝ≥0∞) * ∫⁻ ω,
                    ∑' C : clustersOff A' ω, ∑' x : (C : Set Site),
                      ENNReal.ofReal (attachWeight L A' x) *
                        ∑' v : (C : Set Site), f (closeAt A' ω) A C x v
                    ∂percolationMeasure L β) A) / ENNReal.ofReal (G * χ ^ 2)
              let ShapeMarks := ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞
              ∀ μ : Measure (ShapeMarks × (Fin n → ℝ≥0∞)),
                (∀ f : ShapeMarks → ℝ≥0∞, Measurable f →
                  (∫⁻ p, f p.1 ∂μ) = E (fun A C => f (Z A, Z C, Y A C))) →
                (∀ k : Fin n, ∀ f : ℝ≥0∞ → ℝ≥0∞, Measurable f →
                  (∫⁻ p, f (p.2 k) ∂μ) =
                    marked (fun ω _ _ x v => f (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ)))) →
                (∫⁻ p, let Xi := 1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ k, p.2 k
                        if ENNReal.ofReal (lam ^ (-ν)) < Xi then
                          Xi ^ q * p.1.2.2 ^ aY * ENNReal.ofReal (G⁻¹ ^ aG)
                        else 0 ∂μ) ≤ ENNReal.ofReal (C * lam ^ P))
    (q : ℝ) (hq : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let single (F : ℝ≥0∞ → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) *
                ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                  ENNReal.ofReal (interaction L (x.1 - u.1)) *
                    ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
              ENNReal.ofReal (G * χ ^ 2)
        pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
        pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
        single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
        (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
          (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
            Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
            (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
          (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
            (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
          let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
            1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
          (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
            Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)) := by
  obtain ⟨Cz, hz, Lz, hz'⟩ :=
    h_joining_pair_volume_moment q hq δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cy, hy, Ly, hy'⟩ :=
    h_joining_pair_rate_moment q hq δ M c₀ K K' hδ hc₀ hc₀₁
  -- At zero the single moment is the pair mass. Only positive powers
  -- require the pivotal estimate and the tail estimate.
  let e := if 0 < q then q else 1
  have he : 0 < e := by unfold e; split <;> positivity
  obtain ⟨Cn, hn, Ln, hn'⟩ :=
    h_selecting_contact_pivotal_volume_tail e he δ M c₀ K K' hc₀ hc₀₁ hδ
  let Cq := Cz + Cy + Cn
  have hCq : 0 < Cq := by unfold Cq; positivity
  have hzq : Cz ≤ Cq := by unfold Cq; linarith
  have hyq : Cy ≤ Cq := by unfold Cq; linarith
  have hnq : Cn ≤ Cq := by unfold Cq; linarith
  refine ⟨Cq, hCq, ?_⟩
  intro P ν r s hP hν hr hs k
  obtain ⟨C, hC, Lt, ht'⟩ :=
    h_pivotal_pair_all_power_tail k (e + r) P ν 0 s (add_pos_of_pos_of_nonneg he hr)
      hP hν le_rfl hs (.inl rfl) δ M c₀ K K' hc₀ hc₀₁ hδ
  refine ⟨C, hC, 1 + Lz + Ly + Ln + Lt, ?_⟩
  intro L hL T H β hβ h₀ hT G χ d pair Y Z a nχ single
  have hbounds := flowG_flowV_bounds (L := L) (by omega) hβ
  have hG : 0 < G := hbounds.1
  have hG₁ : G ≤ 1 := hbounds.2.1
  have hrate : pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq :=
    (hy' L (by omega) T H β hβ h₀ hT).trans (ENNReal.ofReal_le_ofReal hyq)
  refine ⟨(hz' L (by omega) T H β hβ h₀ hT).trans (ENNReal.ofReal_le_ofReal hzq),
    hrate, ?_, ?_⟩
  · rcases hq.eq_or_lt with hzero | hpos
    · simp only [← hzero, ENNReal.rpow_zero] at hrate ⊢
      have hmass : single (fun _ => 1) = pair (fun _ _ => 1) :=
        congrArg (· / ENNReal.ofReal (G * χ ^ 2)) (Auxiliary530.one_const_eq_pair L β (fun _ _ => 1))
      rw [hmass]
      exact hrate.trans (ENNReal.ofReal_le_ofReal
        ((le_div_iff₀ hG).2 (mul_le_of_le_one_right hCq.le hG₁)))
    · have hnβ := hn' L (by omega) T H β hβ h₀ hT
      rw [show e = q from ite_eq_left hpos] at hnβ
      unfold single
      rw [single_eq_marked hβ nχ (fun n => n ^ q)]
      refine hnβ.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hnq hG.le
  · intro hpos μ hpair hsingle
    have ht := ht' L (by omega) T H β hβ h₀ hT
    rw [show e = q from ite_eq_left hpos] at ht
    refine (tail_transport μ G q r s hG.le hq hr (ENNReal.ofReal (d ^ (-ν)))).trans
      (ht (μ.map regroup) ?_ ?_)
    · intro f hf
      exact (group_pair μ hf).trans (hpair (fun x y z => f (x, y, z)) hf)
    · intro i f hf
      refine (group_single μ i hf).trans ((hsingle i f hf).trans ?_)
      exact congrArg (· / ENNReal.ofReal (G * χ ^ 2)) (single_eq_marked hβ nχ f)

end Z6
