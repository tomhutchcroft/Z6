module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.FlowVariables
import Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux2

/-!
# Evaluation of the stopped scalar sources

Condition on the root cluster with its internal bonds retained. The two possible locations of the
extra volume label then give the two genuine triangle tests.
-/

public section

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2991.StoppedClockScalarSourcesProfile
noncomputable section

open Auxiliary170 (edgeWeight EdgeLabels)
open Auxiliary538 (openAt meets cluster_eq_of_agree)

private abbrev Block := Finset Site
private abbrev Ω := Bond → Bool
private abbrev tri : ContactGraph :=
  ⟨3, 3, fun i => (i, finRotate 3 i), fun i => i.val % 2 == 1, true⟩

private theorem triple {X : Type} (f : (Fin 3 → X) → ℝ≥0∞) :
    ∑' u, f u = ∑' x, ∑' y, ∑' z, f ![x,y,z] := by
  let e : X × X × X ≃ (Fin 3 → X) :=
    ⟨fun p => ![p.1,p.2.1,p.2.2], fun u => (u 0, u 1, u 2), fun _ => rfl,
      fun u => by funext i; fin_cases i <;> rfl⟩
  rw [← e.tsum_eq, tsum_prod']
  exact tsum_congr fun _ => tsum_prod'

-- Vertex counting and the middle edge sum follow the corresponding private
-- lemmas in Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux.
private theorem vertices (a : Fin 3 → ℕ) (A : Fin 3 → Block) :
    (∑' v : (i : Fin 3) → Fin (a i) → Site,
      ∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) =
      ∏ i, ((A i).card : ℝ≥0∞) ^ a i := by
  rw [Auxiliary170.prod_tsum_weights (fun i (v : Fin (a i) → Site) =>
    ∏ s, if v s ∈ A i then (1 : ℝ≥0∞) else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Auxiliary170.prod_tsum_weights (fun (_ : Fin (a i)) (x : Site) =>
    if x ∈ A i then (1 : ℝ≥0∞) else 0)]
  rw [tsum_eq_sum (s := A i) (fun x hx => ite_eq_right hx)]
  simp

private theorem middle (L : ℕ) (A B : Block) :
    (∑' l : EdgeLabels, edgeWeight L A B l) = mergeRate L A B := by
  rw [tsum_eq_sum (s := A ×ˢ B) (fun l hl => by simp [edgeWeight,
    show ¬ (l.1 ∈ A ∧ l.2 ∈ B) by simpa using hl]), Finset.sum_product]
  rw [mergeRate, Finset.tsum_subtype' A (fun a =>
    ∑' b : (B : Set Site), ENNReal.ofReal (interaction L (b-a)))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.tsum_subtype' B (fun b => ENNReal.ofReal (interaction L (b-a)))]
  exact Finset.sum_congr rfl fun b hb => by simp [edgeWeight, ha, hb]

private def marks (a : Fin 3 → ℕ) (F A B : Block) : ℝ≥0∞ :=
  (F.card : ℝ≥0∞) ^ a 0 * A.card ^ a 1 * B.card ^ a 2

private def weight (L : ℕ) (A B : Block) (b c : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (attachWeight L A b * attachWeight L B c) * mergeRate L A B

private theorem reverse_dist (ω : Ω) (c b : Site) :
    pivotalDist ω c b = pivotalDist ω b c := by
  unfold pivotalDist
  congr 1
  ext e
  simp only [pivotalBonds, Set.mem_ofPred_eq]
  rw [mem_cluster_comm, mem_cluster_comm (ω := Function.update ω e false)]

-- Sum the middle edge first, leaving the two incident edges in the order
-- used by the two-contact identity. The seed clock reads the endpoints in reverse.
private theorem labelled (L : ℕ) (a : Fin 3 → ℕ) (F A B : Block) (ω : Ω) (w : ℕ → ℝ≥0∞) :
    labelledWeight L tri a (fun η _ ℓ _ => w (pivotalDist (η 0) (ℓ 2).2 (ℓ 0).1))
        (fun _ => ω) ![F,A,B] =
      ∑ b ∈ F, ∑ c ∈ F, w (pivotalDist ω b c) * (weight L A B b c * marks a F A B) := by
  let v (c b : Site) := w (pivotalDist ω c b)
  have hprod : (∏ i : Fin 3, ((![F,A,B] i).card : ℝ≥0∞) ^ a i) = marks a F A B := by
    simp [Fin.prod_univ_succ, marks, mul_assoc]
  unfold labelledWeight
  simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, vertices, hprod]
  rw [triple]
  change (∑' r, ∑' m, ∑' l,
    (∏ e : Fin 3, edgeWeight L (![F,A,B] e) (![F,A,B] (finRotate 3 e)) (![r,m,l] e)) *
      marks a F A B * v l.2 r.1) = _
  trans (∑' l, ∑' r, edgeWeight L B F l * edgeWeight L F A r * v l.2 r.1) *
    (mergeRate L A B * marks a F A B)
  · rw [tsum_comm (f := fun l r => edgeWeight L B F l * edgeWeight L F A r * v l.2 r.1),
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun r => ?_
    rw [tsum_comm, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun l => ?_
    rw [← middle, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
    change (edgeWeight L F A r * (edgeWeight L A B m * edgeWeight L B F l)) *
      marks a F A B * v l.2 r.1 = _
    ac_rfl
  rw [Auxiliary170.sum_labels, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold v weight
  rw [reverse_dist, ENNReal.ofReal_mul (show 0 ≤ attachWeight L A b from
    Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _)]
  ac_rfl

-- After any single deletion the cluster is still contained in the seed,
-- so agreement on all bonds meeting the seed still determines connectivity.
private theorem dist_open {F : Block} {ω : Ω} {b : Site}
    (hf : cluster ω b = (F : Set Site)) (c : Site) :
    pivotalDist ω b c = pivotalDist (openAt F ω) b c := by
  have hag (e) (he : meets F e) : ω e = openAt F ω e := by simp [openAt, he]
  have ho := cluster_eq_of_agree hag hf
  have hu (e : Bond) : cluster (Function.update ω e false) b =
      cluster (Function.update (openAt F ω) e false) b := by
    have hsub : cluster (Function.update ω e false) b ⊆ (F : Set Site) := by
      rw [← hf]
      apply cluster_mono
      intro d
      by_cases hd : d = e <;> simp [hd]
    obtain ⟨S,hS⟩ := (F.finite_toSet.subset hsub).exists_finset_coe
    rw [← hS]
    symm
    refine cluster_eq_of_agree (ω := Function.update ω e false) ?_ hS.symm
    rintro d ⟨x,hx,hxd⟩
    have hxF : x ∈ F := hsub (hS ▸ (show x ∈ (S : Set Site) from hx))
    by_cases hd : d = e <;> simp [hd, hag d ⟨x,hxF,hxd⟩]
  unfold pivotalDist
  congr 1
  ext e
  simp only [pivotalBonds, Set.mem_ofPred_eq, hf, ho, hu]
  by_cases he : meets F e
  · rw [hag e he]
  have hne : Function.update (openAt F ω) e false = openAt F ω := by
    rw [← show openAt F ω e = false by simp [openAt, he], Function.update_eq_self]
  simp [hne, ho]

private def seed (F : Block) (b c : Site) (w : ℕ → ℝ≥0∞) (ω : Ω) :=
  if cluster ω 0 = (F : Set Site) then
    (F.card : ℝ≥0∞)⁻¹ * w (pivotalDist ω b c) else 0

private theorem seed_meas (F : Block) (b c : Site) (w : ℕ → ℝ≥0∞) :
    Measurable (seed F b c w) :=
  Measurable.ite (measurableSet_cluster_eq 0 F)
    (((measurable_of_countable w).comp (Auxiliary631.measurable_pivotalDist b c)).const_mul _)
    measurable_const

private theorem seed_open (F : Block) (b c : Site) (hb : b ∈ F) (w : ℕ → ℝ≥0∞) (ω : Ω) :
    seed F b c w ω = seed F b c w (openAt F ω) := by
  have hag (e) (he : meets F e) : ω e = openAt F ω e := by simp [openAt, he]
  have h : cluster ω 0 = (F : Set Site) ↔ cluster (openAt F ω) 0 = (F : Set Site) :=
    ⟨cluster_eq_of_agree hag, cluster_eq_of_agree fun e he => (hag e he).symm⟩
  by_cases hf : cluster ω 0 = (F : Set Site)
  · have hbf := (cluster_eq_of_mem (show b ∈ cluster ω 0 by rw [hf]; exact hb)).trans hf
    simp only [seed, hf, h.mp hf, ite_true, dist_open hbf c]
  simp [seed, hf, mt h.mpr hf]

private def outside (F A B : Block) : Set Ω :=
  {ω | (A : Set Site) ∈ clustersOff F ω ∧ (B : Set Site) ∈ clustersOff F ω}

private theorem off_meas (F A B : Block) : MeasurableSet (outside F A B) :=
  (Auxiliary45.measurableSet_mem_clustersOff F A).inter (Auxiliary45.measurableSet_mem_clustersOff F B)

private theorem separate (L : ℕ) (β : ℝ≥0) (F A B : Block) (b c : Site)
    (hb : b ∈ F) (w : ℕ → ℝ≥0∞) :
    (∫⁻ ω, seed F b c w ω * (outside F A B).indicator (fun _ => 1) ω ∂percolationMeasure L β) =
      (∫⁻ ω, seed F b c w ω ∂percolationMeasure L β) *
        percolationMeasure L β (outside F A B) := by
  rw [Auxiliary538.lintegral_mul_separated L β F (seed_meas F b c w)
    (measurable_const.indicator (off_meas F A B)) (seed_open F b c hb w)
      (fun ω => by simp only [Set.indicator_apply, outside, Set.mem_ofPred_eq,
        Auxiliary45.clustersOff_closeAt]), lintegral_indicator_const (off_meas F A B), one_mul]

private theorem valid (F A B : Block) (ω : Ω) :
    (((∀ i : Fin 3, (![F,A,B] i : Set Site) ∈ clusters ω) ∧
      Function.Injective ![F,A,B]) ∧ (0 : Site) ∈ F) ↔
      cluster ω 0 = (F : Set Site) ∧ ω ∈ outside F A B ∧ B ≠ A := by
  constructor
  · rintro ⟨⟨h, hi⟩, h0⟩
    obtain ⟨x, hx⟩ := (show (F : Set Site) ∈ clusters ω from h 0)
    have hf := (cluster_eq_of_mem (show (0 : Site) ∈ cluster ω x by rw [hx]; exact h0)).trans hx
    refine ⟨hf, ?_, fun he => (by decide : (2 : Fin 3) ≠ 1) (hi he)⟩
    simp only [outside, Set.mem_ofPred_eq, Auxiliary45.clustersOff_eq_of_root_cluster_eq ω F hf]
    exact ⟨⟨h 1, fun he => (by decide : (1 : Fin 3) ≠ 0) (hi (Finset.coe_inj.mp he))⟩,
      h 2, fun he => (by decide : (2 : Fin 3) ≠ 0) (hi (Finset.coe_inj.mp he))⟩
  · rintro ⟨hf,ho,hba⟩
    simp only [outside, Set.mem_ofPred_eq, Auxiliary45.clustersOff_eq_of_root_cluster_eq ω F hf,
      Ne, Finset.coe_inj] at ho
    refine ⟨⟨?_, ?_⟩, show (0 : Site) ∈ (F : Set Site) from hf ▸ mem_cluster_self ω 0⟩
    · intro i
      fin_cases i
      · exact ⟨0,hf⟩
      · exact ho.1.1
      · exact ho.2.1
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [ho.1.2, ho.2.2, hba, Ne.symm hba, Ne.symm ho.1.2, Ne.symm ho.2.2]

private def row (L : ℕ) (a : Fin 3 → ℕ) (w : ℕ → ℝ≥0∞) (F A B : Block) (ω : Ω) :=
  ∑ b ∈ F, ∑ c ∈ F, seed F b c w ω * (outside F A B).indicator (fun _ => 1) ω *
    (weight L A B b c * marks a F A B)

private theorem row_meas (L : ℕ) (a : Fin 3 → ℕ) (w : ℕ → ℝ≥0∞) (F A B : Block) :
    Measurable (row L a w F A B) :=
  Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun c _ =>
    ((seed_meas F b c w).mul (measurable_const.indicator (off_meas F A B))).mul_const _

private theorem row_eq (L : ℕ) (a : Fin 3 → ℕ) (w : ℕ → ℝ≥0∞) (F A B : Block) (ω : Ω) :
    (if ((∀ i : Fin 3, (![F,A,B] i : Set Site) ∈ clusters ω) ∧ Function.Injective ![F,A,B]) ∧
        (0 : Site) ∈ F then
      labelledWeight L tri a (fun η _ ℓ _ => w (pivotalDist (η 0) (ℓ 2).2 (ℓ 0).1))
        (fun _ => ω) ![F,A,B] / (F.card : ℝ≥0∞) else 0) =
    {B : Block | B ≠ A}.indicator (fun B => row L a w F A B ω) B := by
  simp only [valid, Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hba : B ≠ A
  · rw [ite_eq_left hba]
    by_cases hf : cluster ω 0 = (F : Set Site)
    · by_cases ho : ω ∈ outside F A B
      · rw [ite_eq_left ⟨hf, ho, hba⟩, labelled, div_eq_mul_inv, Finset.sum_mul]
        unfold row
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [seed, ite_eq_left hf, Set.indicator_of_mem ho, mul_one]
        ac_rfl
      simp [ho, row]
    simp [hf, row, seed]
  simp [hba]

private def raw (L : ℕ) (β : ℝ≥0) (a : Fin 3 → ℕ) (w : ℕ → ℝ≥0∞) :=
  exposureSum L β tri (0 : Fin 3)
    (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) a (fun η _ ℓ _ => w (pivotalDist (η 0) (ℓ 2).2 (ℓ 0).1))

private theorem raw_rows (L : ℕ) (β : ℝ≥0) (a : Fin 3 → ℕ) (w : ℕ → ℝ≥0∞) :
    raw L β a w = ∑' F, ∑' A, ∑' B : {B : Block // B ≠ A},
      ∫⁻ ω, row L a w F A B.val ω ∂percolationMeasure L β := by
  let g (ω : Ω) := ∑' F, ∑' A, ∑' B : {B : Block // B ≠ A}, row L a w F A B.val ω
  have hm F A : Measurable (fun ω => ∑' B : {B : Block // B ≠ A}, row L a w F A B.val ω) :=
    Measurable.tsum fun B : {B : Block // B ≠ A} => row_meas L a w F A B.val
  have hm' F : Measurable (fun ω => ∑' A, ∑' B : {B : Block // B ≠ A}, row L a w F A B.val ω) :=
    Measurable.tsum (hm F)
  have hg : Measurable g := Measurable.tsum hm'
  trans ∫⁻ ω : Option (Fin 3) → Ω, g (ω none)
    ∂Measure.pi fun _ => percolationMeasure L β
  · unfold raw exposureSum
    refine lintegral_congr fun ω => ?_
    rw [triple]
    refine tsum_congr fun F => tsum_congr fun A => ?_
    refine Eq.trans ?_ (tsum_subtype {B : Block | B ≠ A} (fun B => row L a w F A B (ω none))).symm
    refine tsum_congr fun B => Eq.trans ?_ (row_eq L a w F A B (ω none))
    congr 1
  rw [(measurePreserving_eval (fun _ : Option (Fin 3) => percolationMeasure L β) none).lintegral_comp hg]
  unfold g
  rw [lintegral_tsum fun F => (hm' F).aemeasurable]
  refine tsum_congr fun F => ?_
  rw [lintegral_tsum fun A => (hm F A).aemeasurable]
  exact tsum_congr fun A => lintegral_tsum fun B => (row_meas L a w F A B.val).aemeasurable

private def mass (L : ℕ) (β : ℝ≥0) (F : Block) (b c : Site) (w : ℕ → ℝ≥0∞) :=
  ∫⁻ ω, seed F b c w ω ∂percolationMeasure L β

private def pair (L : ℕ) (β : ℝ≥0) (F A B : Block) (b c : Site) :=
  percolationMeasure L β (outside F A B) * weight L A B b c

private theorem row_integral (L : ℕ) (β : ℝ≥0) (a : Fin 3 → ℕ) (w : ℕ → ℝ≥0∞)
    (F A B : Block) :
    (∫⁻ ω, row L a w F A B ω ∂percolationMeasure L β) =
      ∑ b ∈ F, ∑ c ∈ F, mass L β F b c w * (pair L β F A B b c * marks a F A B) := by
  have h b c : Measurable (fun ω => seed F b c w ω * (outside F A B).indicator (fun _ => 1) ω) :=
    (seed_meas F b c w).mul
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator (off_meas F A B))
  unfold row
  rw [lintegral_finsetSum _ fun b _ => Finset.measurable_fun_sum _ fun c _ =>
    (h b c).mul_const _]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [lintegral_finsetSum _ fun c _ => (h b c).mul_const _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lintegral_mul_const _ (h b c), separate L β F A B b c hb w]
  simp only [mass, pair, mul_assoc]

-- In this expansion the clock depends only on the seed. Both exterior
-- clusters are read from one configuration off that seed.
private theorem raw_eq (L : ℕ) (β : ℝ≥0) (a : Fin 3 → ℕ) (w : ℕ → ℝ≥0∞) :
    raw L β a w = ∑' F : Block, ∑ b ∈ F, ∑ c ∈ F, mass L β F b c w *
      ∑' A, ∑' B : {B : Block // B ≠ A}, pair L β F A B.val b c * marks a F A B.val := by
  rw [raw_rows]
  simp only [row_integral, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun F => ?_
  simp_rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]

private theorem mass_eq (L : ℕ) (β : ℝ≥0) (F : Block) (b c : Site) (w : ℕ → ℝ≥0∞) :
    mass L β F b c w = ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑' N,
      F18.seedClockMass L β F E b c N * w N := by
  have h ω : seed F b c w ω = ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset,
      ∑' N, Auxiliary629.atom F E b c N ω * w N := by
    rw [Auxiliary629.atom_sum, seed]
    split_ifs with hf
    · rw [hf, Set.encard_coe_eq_coe_finsetCard]
      rfl
    rfl
  unfold mass
  simp_rw [h]
  rw [lintegral_finsetSum _ fun E _ => Measurable.tsum fun N =>
    (Auxiliary629.atom_meas F E b c N).mul_const _]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [lintegral_tsum fun N => ((Auxiliary629.atom_meas F E b c N).mul_const _).aemeasurable]
  refine tsum_congr fun N => ?_
  rw [Auxiliary629.mass_atom, lintegral_mul_const _ (Auxiliary629.atom_meas F E b c N)]

private abbrev extMarks : Fin 3 → ℕ := ![0,1,2]
private abbrev seedMarks : Fin 3 → ℕ := ![1,1,1]

private theorem marks_add (F A B : Block) :
    marks extMarks F A B + marks seedMarks F A B =
      (A.card : ℝ≥0∞) * B.card * ((F.card : ℝ≥0∞) + B.card) := by
  simp [marks, extMarks, seedMarks]
  ring

-- Split the volume label before taking real parts, while all sums are positive.
private theorem source_sum (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) :
    (∫⁻ p, (p.2.1 : ℝ≥0∞) * w p.1 ∂F18.sourceLaw L β) =
      (raw L β extMarks w + raw L β seedMarks w) * ENNReal.ofReal (cycleUnitU L β 3)⁻¹ := by
  rw [raw_eq, raw_eq]
  unfold F18.sourceLaw F18.seedClockSum
  simp only [lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul, Finset.sum_const, nsmul_eq_mul, Nat.cast_add,
    ← tsum_add, ← Finset.sum_add_distrib, ← mul_add, ← ENNReal.tsum_mul_right,
    Finset.sum_mul]
  refine tsum_congr fun F => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mass_eq]
  simp only [Finset.sum_mul, ← ENNReal.tsum_mul_right]
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine Finset.sum_congr rfl fun E _ => tsum_congr fun N => tsum_congr fun A =>
    tsum_congr fun B => ?_
  rw [marks_add]
  unfold pair weight outside
  ac_rfl

private theorem raw_le (L : ℕ) (β : ℝ≥0) (a : Fin 3 → ℕ) {w : ℕ → ℝ≥0∞}
    (hw : ∀ n, w n ≤ 1) :
    raw L β a w ≤ raw L β a (fun _ => 1) := by
  rw [raw_eq, raw_eq]
  refine tsum_le_tsum fun F => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_left (lintegral_mono fun ω => ?_) _
  unfold seed
  split
  · exact mul_le_mul_right (hw _) _
  exact le_rfl

private theorem volume_eq (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) (t : ℕ → ℝ) (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1)
    (he : raw L β extMarks (fun _ => 1) < ⊤) (hs : raw L β seedMarks (fun _ => 1) < ⊤) :
    Integrable (fun p => (p.2.1 : ℝ) / zetaReal L β * t p.1) (F18.sourceLaw L β) ∧
    clockVolumeSource L β t =
      (raw L β extMarks (fun n => ENNReal.ofReal (t n))).toReal / (cycleUnitU L β 3 * zetaReal L β) +
      (raw L β seedMarks (fun n => ENNReal.ofReal (t n))).toReal / (cycleUnitU L β 3 * zetaReal L β) := by
  let w n := ENNReal.ofReal (t n)
  have hw n : w n ≤ 1 := ENNReal.ofReal_le_one.mpr (ht n).2
  have hem := (raw_le L β extMarks hw).trans_lt he
  have hsm := (raw_le L β seedMarks hw).trans_lt hs
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hG : 0 ≤ flowG L β := flowG_nonneg (by simpa using hβ)
  have hU : 0 ≤ cycleUnitU L β 3 := by unfold cycleUnitU; positivity
  have hz : 0 ≤ zetaReal L β := div_nonneg ENNReal.toReal_nonneg hχ.le
  let f := fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * t p.1
  have hn : 0 ≤ᵐ[F18.sourceLaw L β] f := ae_of_all _ fun p =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hz) (ht p.1).1
  have hm : AEStronglyMeasurable f (F18.sourceLaw L β) :=
    (measurable_of_countable _).aestronglyMeasurable
  have hlin : (∫⁻ p, ENNReal.ofReal (f p) ∂F18.sourceLaw L β) =
      (raw L β extMarks w + raw L β seedMarks w) * ENNReal.ofReal (cycleUnitU L β 3)⁻¹ *
        ENNReal.ofReal (zetaReal L β)⁻¹ := by
    rw [← source_sum, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p => ?_
    unfold f w
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.ofReal_mul
      (mul_nonneg (Nat.cast_nonneg _) (ht _).1), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩, ?_⟩
  · rw [hlin]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hem,hsm⟩)
      ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  · change (∫ p, f p ∂F18.sourceLaw L β) = _
    rw [integral_eq_lintegral_of_nonneg_ae hn hm, hlin, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_add hem.ne hsm.ne,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hU), ENNReal.toReal_ofReal (inv_nonneg.mpr hz)]
    simp only [div_eq_mul_inv, mul_inv, w]
    ring

private theorem units (L : ℕ) (β : ℝ≥0) (a : Fin 3 → ℕ) (ha : ∑ i, a i = 3) :
    exposureUnit L β tri a = cycleUnitU L β 3 * zetaReal L β := by
  change cycleUnitU L β 3 * zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2) = _
  rw [ha]
  norm_num

private def tested (L : ℕ) (β : ℝ≥0) (a : Fin 3 → ℕ) (t : ℕ → ℝ) :=
  exposureG L β tri (0 : Fin 3) a (fun η _ ℓ _ =>
    ENNReal.ofReal (t (pivotalDist (η 0) (ℓ 2).2 (ℓ 0).1)))

private theorem tested_eq (L : ℕ) (β : ℝ≥0) (a : Fin 3 → ℕ) (ha : ∑ i, a i = 3)
    (t : ℕ → ℝ) : tested L β a t =
      (raw L β a (fun n => ENNReal.ofReal (t n))).toReal / (cycleUnitU L β 3 * zetaReal L β) := by
  unfold tested exposureG
  rw [units L β a ha]
  rfl

private theorem volume (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) (hn : 1 ≤ clockScale L β)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2))
    (he : raw L β extMarks (fun _ => 1) < ⊤) (hs : raw L β seedMarks (fun _ => 1) < ⊤) :
    let t := clockTest (clockScale L β) z
    Integrable (fun p => (p.2.1 : ℝ) / zetaReal L β * t p.1) (F18.sourceLaw L β) ∧
    clockVolumeSource L β t = tested L β extMarks t + tested L β seedMarks t := by
  intro t
  rw [tested_eq L β extMarks (by decide), tested_eq L β seedMarks (by decide)]
  refine volume_eq L β hβ hl t (fun n => ?_) he hs
  have hp := lt_of_lt_of_le zero_lt_one hn
  have h0 : 0 ≤ 1 - z / clockScale L β :=
    sub_nonneg.mpr ((div_le_one hp).mpr (hz.2.trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans hn)))
  change (1 - z / clockScale L β) ^ n ∈ Set.Icc (0 : ℝ) 1
  exact ⟨pow_nonneg h0 _, pow_le_one₀ h0 (sub_le_self _ (div_nonneg hz.1 hp.le))⟩

private theorem combine {l a b d x y z u v s t r : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hx : |x| ≤ a * l ^ u) (hy : |y - s| ≤ b * l ^ v) (hz : |z - t| ≤ d * l ^ r) :
    |x| + |y + z - (s + t)| ≤ (a + b + d) * l ^ min u (min v r) := by
  have h c (hc : min u (min v r) ≤ c) := Real.rpow_le_rpow_of_exponent_ge hl hl1 hc
  rw [add_sub_add_comm, add_mul, add_mul, add_assoc (a * _)]
  exact add_le_add (hx.trans (mul_le_mul_of_nonneg_left (h _ (min_le_left _ _)) ha.le))
    ((abs_add_le _ _).trans (add_le_add
      (hy.trans (mul_le_mul_of_nonneg_left (h _ ((min_le_right _ _).trans (min_le_left _ _))) hb.le))
      (hz.trans (mul_le_mul_of_nonneg_left (h _ ((min_le_right _ _).trans (min_le_right _ _))) hd.le))))

end
end Auxiliary2991.StoppedClockScalarSourcesProfile

set_option linter.unusedVariables false in
theorem stopped_clock_scalar_sources_profile_of_inputs
    (h_stopped_clock_cycle_source_profile : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Ce : ℝ) (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        let test := clockTest (clockScale L β) z
        Integrable (fun p => test p.1) (F18.sourceLaw L β) ∧
        |clockCycleSource L β test - clockCycleProfile z| ≤ C * flowLambda L β ^ c)
    (h_stopped_clock_volume_source_exterior_mark_profile : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Ce : ℝ) (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        let test := clockTest (clockScale L β) z
        let g : ContactGraph :=
          ⟨3, 3, fun i => (i, finRotate 3 i), fun i => i.val % 2 == 1, true⟩
        let a : Fin g.n → ℕ := ![0, 1, 2]
        let model (r : ℝ) := r * (1 + 2 * r) * clockRadialKernel z r
        let exterior := exposureG L β g (0 : Fin 3) a (fun η _ ℓ _ =>
          ENNReal.ofReal (test (pivotalDist (η 0) (ℓ 2).2 (ℓ 0).1)))
        let mass := exposureSum L β g (0 : Fin 3)
          (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
          (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        mass < ⊤ ∧ Integrable model clockRadialMeasure ∧
        |exterior - ∫ r, model r ∂clockRadialMeasure| ≤ C * flowLambda L β ^ c)
    (h_stopped_clock_volume_source_seed_mark_profile : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Ce : ℝ) (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        let test := clockTest (clockScale L β) z
        let g : ContactGraph :=
          ⟨3, 3, fun i => (i, finRotate 3 i), fun i => i.val % 2 == 1, true⟩
        let a : Fin g.n → ℕ := ![1, 1, 1]
        let model (r : ℝ) := r ^ 2 * clockRadialKernel z r ^ 2
        let seed := exposureG L β g (0 : Fin 3) a (fun η _ ℓ _ =>
          ENNReal.ofReal (test (pivotalDist (η 0) (ℓ 2).2 (ℓ 0).1)))
        let mass := exposureSum L β g (0 : Fin 3)
          (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
          (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        mass < ⊤ ∧ Integrable model clockRadialMeasure ∧
        |seed - ∫ r, model r ∂clockRadialMeasure| ≤ C * flowLambda L β ^ c)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Ce : ℝ) (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        let test := clockTest (clockScale L β) z
        Integrable (fun p => test p.1) (F18.sourceLaw L β) ∧
        Integrable (fun p => (p.2.1 : ℝ) / zetaReal L β * test p.1) (F18.sourceLaw L β) ∧
        |clockCycleSource L β test - clockCycleProfile z| +
          |clockVolumeSource L β test - clockVolumeProfile z| ≤ C * flowLambda L β ^ c := by
  obtain ⟨tc, htc, cyc⟩ := h_stopped_clock_cycle_source_profile
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ Ce Cboundary q hq rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨tx, htx, ext⟩ := h_stopped_clock_volume_source_exterior_mark_profile
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ Ce Cboundary q hq rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨ts, hts, sd⟩ := h_stopped_clock_volume_source_seed_mark_profile
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ Ce Cboundary q hq rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min tc (min tx ts), lt_min htc (lt_min htx hts), ?_⟩
  intro τ hτ ht earlyCut earlyErr Cfixed
  obtain ⟨htc', htx', hts'⟩ := (show τ ≤ tc ∧ τ ≤ tx ∧ τ ≤ ts by
    simpa only [le_min_iff] using ht)
  obtain ⟨u,hu,hc⟩ := cyc τ hτ htc' earlyCut earlyErr Cfixed
  obtain ⟨v,hv,hx⟩ := ext τ hτ htx' earlyCut earlyErr Cfixed
  obtain ⟨r,hr,hs⟩ := sd τ hτ hts' earlyCut earlyErr Cfixed
  refine ⟨min u (min v r), lt_min hu (lt_min hv hr), ?_⟩
  intro Klook p m n Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform
    cutC pairC tailC pivotalC sourceC traceC splitC envelopeC order horder
  obtain ⟨a,ha,Nc,Hc⟩ := hc Klook p m n Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform
    cutC pairC tailC pivotalC sourceC traceC splitC envelopeC order horder
  obtain ⟨b,hb,Nx,Hx⟩ := hx Klook p m n Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform
    cutC pairC tailC pivotalC sourceC traceC splitC envelopeC order horder
  obtain ⟨d,hd,Ns,Hs⟩ := hs Klook p m n Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform
    cutC pairC tailC pivotalC sourceC traceC splitC envelopeC order horder
  obtain ⟨_,_,N,H⟩ := Auxiliary663.scales δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  refine ⟨a+b+d, add_pos (add_pos ha hb) hd, max (max Nc Nx) (max Ns N), ?_⟩
  intro L hL T hst hstop hvar hloss hfix β hβ hlo hhi z hz test
  obtain ⟨hl, hl1, hn, _⟩ := H L (by omega) T hst.1 β hβ hlo hhi
  obtain ⟨hi,ec⟩ := Hc L (by omega) T hst hstop hvar hloss hfix β hβ hlo hhi z hz
  obtain ⟨mx,ix,ex⟩ := Hx L (by omega) T hst hstop hvar hloss hfix β hβ hlo hhi z hz
  obtain ⟨ms,is,es⟩ := Hs L (by omega) T hst hstop hvar hloss hfix β hβ hlo hhi z hz
  obtain ⟨hi', hv'⟩ := Auxiliary2991.StoppedClockScalarSourcesProfile.volume L β hβ hl hn z hz mx ms
  refine ⟨hi,hi',?_⟩
  have hmodel := integral_add ix is
  change clockVolumeProfile z = _ at hmodel
  rw [hv', hmodel]
  exact Auxiliary2991.StoppedClockScalarSourcesProfile.combine hl hl1 ha hb hd ec ex es

end Z6
