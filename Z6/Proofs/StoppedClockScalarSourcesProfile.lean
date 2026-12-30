module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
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
namespace Auxiliary682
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

-- Split the volume label before taking real parts, while all sums are positive.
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

end
end Auxiliary682

end Z6
