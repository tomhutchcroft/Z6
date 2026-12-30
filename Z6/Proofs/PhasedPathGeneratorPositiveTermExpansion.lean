module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.LabelledClockAttachmentDomainAndInternalSigns
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux

/-! # Expansion of the phased path generator into positive functionals -/

public section

open Classical MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary580
noncomputable section

variable {L n : ℕ} [NeZero n] {β : ℝ≥0} {U : Shape}

private abbrev dom (L : ℕ) (β : ℝ≥0) (U : Shape) (g : Shape → ℂ) :=
  ∫ ω, ∑' C : clustersOff U ω, ((mergeRate L U C.val).toReal : ℂ) *
    finLift g C.val ∂μ L β

private theorem rate_le (hL : 1 ≤ L) (U : Shape) (ω : Config) :
    ∑' C : clustersOff U ω, mergeRate L U C.val ≤ U.card := by
  simp_rw [Auxiliary49.mergeRate_finite_left]
  exact (Auxiliary49.tsum_clustersOff_vertices U ω
    (fun _ x => ENNReal.ofReal (attachWeight L U x))).trans_le (att_sum hL U U)

private theorem dom_sum {ι : Type} (hL : 1 ≤ L) (β : ℝ≥0) (U : Shape)
    (s : Finset ι) (w : ι → ℂ) (g : ι → Shape → ℂ) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hg : ∀ i B, ‖g i B‖ₑ ≤ M) :
    (∑ i ∈ s, w i * dom L β U (g i)) = dom L β U (fun B => ∑ i ∈ s, w i * g i B) := by
  let t (i : ι) (ω : Config) (C : clustersOff U ω) :=
    ((mergeRate L U C.val).toReal : ℂ) * finLift (g i) C.val
  have hb (i : ι) (ω : Config) :
      ∑' C : clustersOff U ω, ‖t i ω C‖ₑ ≤ U.card * M := by
    refine le_trans ?_ (mul_le_mul_left (rate_le hL U ω) M)
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun C => ?_
    unfold t
    rw [eNorm_mul]
    refine mul_le_mul' (ecast_le _) ?_
    by_cases hc : C.val.Finite
    · simpa only [finLift, dite_eq_left hc] using hg i hc.toFinset
    · simp [finLift,hc]
  have ht := ENNReal.mul_ne_top (ENNReal.natCast_ne_top U.card) hM
  have hs (i : ι) (ω : Config) : Summable (t i ω) :=
    Summable.of_eNorm (ne_top_of_le_ne_top ht (hb i ω))
  have hi (i : ι) : Integrable (fun ω => ∑' C, t i ω C) (μ L β) := by
    refine ⟨(Auxiliary45.measurable_tsum_clustersOff_complex U
      (fun B => ((mergeRate L U B).toReal : ℂ) * finLift (g i) B)
      (fun B h => by simp [finLift,h])).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => U.card * M) fun ω =>
      eNorm_tsum_le_tsum_eNorm.trans (hb i ω)) ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ht.lt_top
  simp only [dom, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hi i).const_mul (w i))]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun i _ => (hs i ω).mul_left (w i))]
  refine tsum_congr fun C => ?_
  by_cases h : C.val.Finite
  · simp only [t, finLift, dite_eq_left h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · simp [t,finLift,h]

private theorem dom_pair (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Space) (A B U : Shape) :
    pair L A B (fun u v : Out U => dom L β U (fun C =>
      vol L β U u v k - vol L β (U ∪ C) u v k)) =
    -dom L β U (fun C => phasedPathEndDeficit L β A B (U ∪ C) k -
      phasedPathEndDeficit L β A B U k) := by
  let g (p : Out U × Out U) (C : Shape) :=
    vol L β U p.1 p.2 k - vol L β (U ∪ C) p.1 p.2 k
  let w (p : Out U × Out U) := ((attachWeight L A p.1 * attachWeight L B p.2 : ℝ) : ℂ)
  have ht := (susceptibility_lt_top hb).ne
  have h := dom_sum hL β U (cand L A U ×ˢ cand L B U) w g
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ht ht,ENNReal.mul_ne_top ht ht⟩)
    (fun p C => eNorm_sub_le.trans (add_le_add (vol_norm hb _ _ _ _) (vol_norm hb _ _ _ _)))
  simp only [Finset.sum_product, w, g] at h
  rw [pair_fin, h]
  have he (C : Shape) :
      (∑ u ∈ cand L A U, ∑ v ∈ cand L B U,
        ((attachWeight L A u * attachWeight L B v : ℝ) : ℂ) *
        (vol L β U u v k - vol L β (U ∪ C) u v k)) =
      -(phasedPathEndDeficit L β A B (U ∪ C) k - phasedPathEndDeficit L β A B U k) := by
    rw [← pair_vol L β A B U (U ∪ C) Finset.subset_union_left,
      ← pair_vol L β A B U U (Finset.Subset.refl _)]
    simp only [pair_fin, mul_sub, Finset.sum_sub_distrib, neg_sub]
  simp_rw [he]
  have hf (f : Shape → ℂ) (S : Set Site) :
      finLift (fun B => -f B) S = -finLift f S := by
    by_cases hS : S.Finite <;> simp [finLift,hS]
  simp only [dom, hf, mul_neg, tsum_neg, integral_neg]

private theorem br_vol (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (k : Space) :
    branch L β n (fun A u v => vol L β (pathUnion A) u v k) = phasedPathDeficit L β n k := by
  exact congrArg (br L β) (funext fun A => pair_vol L β (A 0) (A (Fin.rev 0))
    (pathUnion A) (pathUnion A) (Finset.Subset.refl _) k)

private abbrev rates (L : ℕ) (A : T n) :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (mergeRate L (A i) (A j)).toReal

private theorem br_chord (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (k : Space) :
    branch L β n (fun A u v => vol L β (pathUnion A) u v k *
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ((mergeRate L (A i) (A j)).toReal : ℂ))) =
      br L β (fun A : T n => ep L β k A * (rates L A : ℂ)) := by
  refine congrArg (br L β) (funext fun A => ?_)
  rw [ep, ← pair_vol L β _ _ (pathUnion A) _ (Finset.Subset.refl _)]
  simp only [rates, pair, Complex.ofReal_sum, ← mul_assoc, tsum_mul_right]

private abbrev changeDom (L : ℕ) (β : ℝ≥0) (k : Space) (A : T n) :=
  dom L β (pathUnion A) (fun C =>
    phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A ∪ C) k - ep L β k A)

private theorem br_dom (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] (k : Space) :
    branch L β n (fun A u v => dom L β (pathUnion A) (fun B =>
      ∑' z, ∑' y, F16.latticePhase k (y - z) *
        ((vertexDeficit L β (pathUnion A) u z v y -
          vertexDeficit L β (pathUnion A ∪ B) u z v y : ℝ) : ℂ))) =
      -br L β (changeDom L β k : T n → ℂ) := by
  rw [← br_neg]
  refine congrArg (br L β) (funext fun A => ?_)
  simp_rw [vol_sub hb]
  exact dom_pair hL hb k _ _ _

open scoped ComplexOrder
open Auxiliary730

private theorem branch_pos (L : ℕ) (β : ℝ≥0)
    (g : (A : T n) → Out (pathUnion A) → Out (pathUnion A) → ℂ)
    (hg : ∀ A u v, 0 ≤ g A u v) : 0 ≤ (branch L β n g).re := by
  apply re_nonneg_of_nonneg
  refine rootBracketComplex_nonneg L β _ fun ω => finLift_nonneg (fun F => ?_) _
  refine tsum_nonneg fun A => ?_
  rw [Complex.real_smul]
  refine mul_nonneg (complex_nonneg_of_nonneg ENNReal.toReal_nonneg)
    (tsum_nonneg fun u => tsum_nonneg fun v => mul_nonneg ?_ (hg A.val u v))
  exact complex_nonneg_of_nonneg (mul_nonneg (attachWeight_nonneg ..) (attachWeight_nonneg ..))

end
end Auxiliary580

open Auxiliary580 Auxiliary730
open scoped ComplexOrder

/-- The second attachment interchanges the roots and reverses the signed displacement. The domain term
uses the point-resolved difference before summing its volume labels. The linear path coefficient
uses the same Rayleigh quotient as the exact path generator. -/
theorem phased_path_generator_positive_term_expansion_of_inputs
    (h_exact_positive_deficit_path_hierarchy : ∀
    (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (_inst : NeZero n),
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let θ (k : Space) : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
    let del (k : Space) (B U : Finset Site) :=
      (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)) /
        (gx * B.card : ℝ)
    let rh (k : Space) (U : Finset Site) (u v : Site) := fun ω =>
      finLift (fun B => (B.card : ℂ) * (markResidual L β (θ (-k)) B - del k B U) *
        phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
    let Res (k : Space) (A : Fin n → Finset Site) :=
      let U := pathUnion A
      (gx : ℂ) * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v : ℝ) *
          (∫ ω, rh k U u v ω + rh (-k) U v u ω ∂μ)
    let F (A : Fin n → Finset Site) (U : Finset Site) (k : Space) :=
      phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) U k
    let chordRates (A : Fin n → Finset Site) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
    let Ch (k : Space) (A : Fin n → Finset Site) := F A (pathUnion A) k * (chordRates A : ℂ)
    let DD (k : Space) (A : Fin n → Finset Site) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω, (mergeRate L U Y).toReal *
        finLift (fun Y' => F A (U ∪ Y') k - F A U k) Y ∂μ
    let branchH (f : (Fin n → Finset Site) → ℂ) := F16.pathSum L n f
    let brH (f : (Fin n → Finset Site) → ℂ) := rootBracketComplex L β (branchH f)
    let integH (f : (Fin n → Finset Site) → ℂ) :=
      Integrable (fun ω => branchH f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let ζ := zetaReal L β
    let Fr (m : ℕ+) (A : Fin n → Finset Site) (U : Finset Site) :=
      pathEndDeficit L β (A 0) (A (Fin.rev 0)) U 1 m
    let res₁ (m : ℕ+) (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (B.card : ℝ) * contactResidual L β 1 B U *
        momentDeletionIncrement L β U B m v) (clusterOff U ω u)
    let res₂ (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B U +
        ζ * B.card * contactResidual L β 2 B U) * momentDeletionIncrement L β U B 1 u)
        (clusterOff U ω v)
    let endSum (A : Fin n → Finset Site) (f : Site → Site → (Bond → Bool) → ℝ) :=
      let U := pathUnion A
      gx * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v * ∫ ω, f u v ω ∂μ
    let dm (m : ℕ+) (A : Fin n → Finset Site) (i : Option (Fin n)) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω,
        let weight := match i with
          | none => (mergeRate L U Y).toReal
          | some j => (mergeRate L (A j) Y).toReal * ((Y.val.encard : ℝ≥0∞).toReal)
        weight * finLift (fun Y' => Fr m A (U ∪ Y') - Fr m A U) Y ∂μ
    let rmk (i : Fin n) (A : Fin n → Finset Site) :=
      gx * (A i).card * contactResidual L β 1 (A i) (otherClustersUnion A i) * Fr 1 A (pathUnion A)
    let EA (i : Fin n) (A : Fin n → Finset Site) :=
      (A i).card * (endSum A (fun u v ω => res₁ 1 A u v ω + res₁ 1 A v u ω) -
        chordRates A * Fr 1 A (pathUnion A) + dm 1 A none) + rmk i A + dm 1 A (some i)
    let EK (A : Fin n → Finset Site) :=
      endSum A (fun u v ω => res₁ 2 A u v ω + res₂ A u v ω) -
        chordRates A * Fr 2 A (pathUnion A) + dm 2 A none
    (∀ k : Space, integH (Res k) ∧ integH (Ch k) ∧ integH (DD k) ∧
      HasDerivWithinAt (fun b : ℝ => phasedPathDeficit L b.toNNReal n k)
        ((2 * gx : ℝ) * markRayleigh L β (θ k) * phasedPathDeficit L β n k +
          ((n : ℂ) + 2) * phasedPathDeficit L β (n + 1) k + phasedCycleSum L β (n + 2) 1 k +
          brH (Res k) - brH (Ch k) + brH (DD k)) (Ici 0) (β : ℝ)) ∧
    let branch (f : (Fin n → Finset Site) → ℝ) := F16.pathSum L n f
    let br (f : (Fin n → Finset Site) → ℝ) := rootBracketReal L β (branch f)
    let integ (f : (Fin n → Finset Site) → ℝ) :=
      Integrable (fun ω => branch f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let Cthree (i : Fin (n + 2)) := cycleSum L β (n + 2) (markVector [0, 1, i])
    (∀ i : Fin n, Cthree i.succ.succ < ⊤ ∧ integ (EA i) ∧
      HasDerivWithinAt (fun b : ℝ => markedPathDeficit L b.toNNReal n i)
        (3 * gx * markedPathDeficit L β n i +
          ((i.val : ℝ) + 2) * markedPathDeficit L β (n + 1) i.succ +
          ((n : ℝ) - i.val + 1) * markedPathDeficit L β (n + 1) i.castSucc +
          (Cthree i.succ.succ).toReal + br (EA i)) (Ici 0) (β : ℝ)) ∧
    Cthree 1 < ⊤ ∧ integ EK ∧
    HasDerivWithinAt (fun b : ℝ => secondMomentPathDeficit L b.toNNReal n)
      (3 * gx * secondMomentPathDeficit L β n +
        ((n : ℝ) + 2) * secondMomentPathDeficit L β (n + 1) +
        2 * markedPathDeficit L β (n + 1) (Fin.last n) + (Cthree 1).toReal +
        gx * ζ * (1 + vRate L β / 3) * pathDeficit L β n + br EK) (Ici 0) (β : ℝ))
    (h_exterior_deficits_nonneg_and_domain_order : ∀
    (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U U' : Finset (Fin 6 → ℤ)) (_hUU' : U ⊆ U'),
    let μ := percolationMeasure L β
    (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ,
      let common := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
        ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ
      offMoment L β U p u < ⊤ ∧ offMoment L β U q v < ⊤ ∧ common < ⊤ ∧
      0 ≤ offDeficit L β U' p q u v ∧
      offDeficit L β U' p q u v ≤ offDeficit L β U p q u v ∧
      offDeficit L β U p q u v ≤ common.toReal) ∧
    ∀ u z v y : Fin 6 → ℤ,
      0 ≤ vertexDeficit L β U' u z v y ∧
      vertexDeficit L β U' u z v y ≤ vertexDeficit L β U u z v y ∧
      vertexDeficit L β U u z v y ≤
        (μ {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧
          y ∈ clusterOff U ω u}).toReal)
    (h_deleted_mean_phased_attachment_volume : ∀
    (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (B U : Finset (Fin 6 → ℤ)) (_hBU : Disjoint B U) (_hB : B.Nonempty)
    (k : EuclideanSpace ℝ (Fin 6)),
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let θ (w : Space) : UnitAddTorus (Fin 6) := fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)
    let del := (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)) /
      (gx * B.card : ℝ)
    let terms (ω : Bond → Bool) := fun C : clustersOff (U ∪ B) ω =>
      ((mergeRate L B C).toReal : ℂ) * finLift (fourierVolume (-k)) C
    (∀ᵐ ω ∂μ, Summable (terms ω)) ∧ Integrable (fun ω => ∑' C, terms ω C) μ ∧
    (∫ ω, ∑' C, terms ω C ∂μ) =
      (gx : ℂ) * (markRayleigh L β (θ k) * fourierVolume (-k) B +
        (B.card : ℂ) * (markResidual L β (θ (-k)) B - del)))
    (L : ℕ) (hL : 1 ≤ L)
    (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) [NeZero n] :
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
        let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
          X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
            Ch w (phased k) - DD w (phased k)

        (∀ f : Site → ℝ≥0,
          let f' := fun z => (f z : ℂ)
          0 ≤ (H one f').re ∧ 0 ≤ (Ch one f').re ∧ 0 ≤ (DD one f').re ∧
            0 ≤ (X one f').re ∧ 0 ≤ (Y one f').re) ∧
        ∀ k : EuclideanSpace ℝ (Fin 6),
          0 < phi L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle)) →
          let Hβ := fun b : ℝ => phasedPathDeficit L b.toNNReal n k
          H one (phased k) = Hβ β ∧
          DifferentiableWithinAt ℝ Hβ (Set.Ici 0) β ∧
          derivWithin Hβ (Set.Ici 0) β - (2 * G * χ : ℝ) * r k * Hβ β -
            (n + 2 : ℕ) * phasedPathDeficit L β (n + 1) k - phasedCycleSum L β (n + 2) 1 k =
              E one k := by
  intro Site Shape Tuple Test LabelWeight one G χ U path phased r D H X Y Ch DD E
  have hp : path one = branch L β n := by
    funext f
    simp only [path, one, NNReal.coe_one, Complex.ofReal_one, one_mul, branch, br]
    refine congrArg (rootBracketComplex L β) (funext fun η => ?_)
    unfold F16.pathSum
    refine congrArg finLift (funext fun F => tsum_congr fun A => ?_)
    rw [Complex.real_smul]
    exact congrArg (_ * ·) (pair_labels L (A.val 0) (A.val (Fin.rev 0)) (f A.val))
  constructor
  · intro f f'
    have hf (z : Site) : 0 ≤ f' z := complex_nonneg_of_nonneg (f z).coe_nonneg
    have hd (W : Shape) (u v : Site) : 0 ≤ D f' W u v := by
      refine tsum_nonneg fun z => tsum_nonneg fun y => mul_nonneg (hf _) ?_
      exact complex_nonneg_of_nonneg ((h_exterior_deficits_nonneg_and_domain_order L β hβ
        W W (Finset.Subset.refl _)).2 u z v y).1
    simp only [H, Ch, DD, X, Y, hp]
    refine ⟨branch_pos L β _ (fun A u v => hd _ _ _), branch_pos L β _ ?_,
      branch_pos L β _ ?_, branch_pos L β _ ?_, branch_pos L β _ ?_⟩
    · intro A u v
      exact mul_nonneg (hd _ _ _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        complex_nonneg_of_nonneg ENNReal.toReal_nonneg)
    · intro A u v
      refine integral_complex_nonneg fun ω => tsum_nonneg fun C => mul_nonneg
        (complex_nonneg_of_nonneg ENNReal.toReal_nonneg) (finLift_nonneg (fun B => ?_) _)
      refine tsum_nonneg fun z => tsum_nonneg fun y => mul_nonneg (hf _) ?_
      exact complex_nonneg_of_nonneg (sub_nonneg.mpr
        ((h_exterior_deficits_nonneg_and_domain_order L β hβ (U A) (U A ∪ B)
          Finset.subset_union_left).2 u z v y).2.1)
    · exact fun A u v => integral_complex_nonneg fun ω =>
        labelledRootAttachment_nonneg L β (U A) ω u v f' hf
    · exact fun A u v => integral_complex_nonneg fun ω =>
        labelledRootAttachment_nonneg L β (U A) ω v u _ (fun z => hf (-z))
  intro k _hφ Hβ
  have hrow : ∀ (B W : Shape), Disjoint B W → B.Nonempty → ∀ q : Space,
      (∫ ω, row L W q B ω ∂μ L β) =
        (gx L β : ℂ) * (markRayleigh L β (θ q) * fourierVolume (-q) B + resid L β q B W) :=
    fun B W hd hn q => (h_deleted_mean_phased_attachment_volume L hL β hβ B W hd hn q).2.2
  have hr := res_br hL hβ hrow k n
  have hv : H one (phased k) = phasedPathDeficit L β n k := by
    simp only [H, hp]
    exact br_vol L β n k
  have hc : Ch one (phased k) = br L β (fun A : T n => ep L β k A * (rates L A : ℂ)) := by
    simp only [Ch, hp]
    exact br_chord L β n k
  have hd : DD one (phased k) = -br L β (changeDom L β k : T n → ℂ) := by
    simp only [DD, hp]
    exact br_dom hL hβ n k
  have hx : X one (phased k) = branch L β n (fun _ u v => att L β k u v) := by
    simp only [X, hp]
    rfl
  have hy : Y one (phased k) = branch L β n (fun _ u v => att L β (-k) v u) := by
    simp only [Y, hp, phased, phase_neg]
    rfl
  have hder := ((h_exact_positive_deficit_path_hierarchy L hL β hβ n inferInstance).1 k).2.2.2
  change HasDerivWithinAt Hβ
    (((2 * gx L β : ℝ) : ℂ) * markRayleigh L β (θ k) * phasedPathDeficit L β n k +
      ((n : ℂ) + 2) * phasedPathDeficit L β (n + 1) k + phasedCycleSum L β (n + 2) 1 k +
      br L β (fun A : T n => (gx L β : ℂ) * pair L (A 0) (A (Fin.rev 0))
        (fun u v : Out (pathUnion A) => ∫ ω, rh L β k u v ω + rh L β (-k) v u ω ∂μ L β)) -
      br L β (fun A : T n => ep L β k A * (rates L A : ℂ)) +
      br L β (changeDom L β k : T n → ℂ)) (Ici 0) (β : ℝ) at hder
  have hb0 : Hβ β = phasedPathDeficit L β n k := by simp [Hβ]
  refine ⟨hv.trans hb0.symm,hder.differentiableWithinAt,?_⟩
  have hu : UniqueDiffWithinAt ℝ (Ici 0) (β : ℝ) :=
    uniqueDiffOn_Ici _ _ (show (β : ℝ) ∈ Ici 0 from β.coe_nonneg)
  have he : E one k = X one (phased k) + Y one (phased k) -
      (2 * G * χ : ℝ) * r k * H one (phased k) - Ch one (phased k) - DD one (phased k) := rfl
  rw [he, hv, hc, hd, hx, hy, hb0]
  rw [hder.derivWithin hu]
  rw [hr]
  simp only [G, χ, r, gx, Nat.cast_add, Nat.cast_ofNat, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

end Z6
