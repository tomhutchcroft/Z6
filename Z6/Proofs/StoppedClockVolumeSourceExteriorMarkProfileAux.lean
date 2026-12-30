module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvature
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvatureAux
import all Z6.Proofs.ClockPairBridgePolynomialCycleCoefficientsAux
import all Z6.Proofs.StoppedClockScalarSourcesProfile
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.PathDeficitsLeClosingCycleAux
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# Cutting the seed with a doubled exterior mark

Auxiliary for clk:source-laws#V-single-double. Adapt the rerooting and label sums of
StoppedSpatialClockSourceFiniteCutCurvature and its auxiliary module. The two outside clusters
stay fixed under switching, so the extra label of the second cluster stays on that cluster at
every rank.
-/

public section
open Filter MeasureTheory Classical Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology
namespace Z6
namespace Auxiliary685
open Auxiliary574 (Shape tupleEvent rootFactor shapes)
open Auxiliary752 (tuple_eq PathT pack inside links total row switched tri_row link_prod
  inside_one pack_sum mid_meas graph E EL cutEdges coeff poly)
noncomputable section
variable {L d : ℕ} {β : ℝ≥0}

open Auxiliary682 (weight)
private def marks (A B : Shape) := (A.card : ℝ≥0∞) * B.card ^ 2
private def tri (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) (D : Fin 3 → Shape) :=
  ∑ b ∈ D 0, ∑ c ∈ D 0, (∫⁻ ω, (tupleEvent D).indicator (fun η => w (pivotalDist η b c)) ω
    ∂percolationMeasure L β) * (weight L (D 1) (D 2) b c * marks (D 1) (D 2))
private theorem reroot (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) :
    (∑' D, tri L β w D * rootFactor 0 (D 0)) = ∑' D, tri L β w D * rootFactor 0 (D 1) := by
  let t (x y : Site) := ∑' D, tri L β w D * rootFactor x (D 0) * rootFactor y (D 1)
  have hs (z : Site) (D : Fin 3 → Shape) : tri L β w (Auxiliary155.shiftTuple z D) = tri L β w D := by
    have hh (b c : Site) : (∫⁻ ω, (tupleEvent (Auxiliary155.shiftTuple z D)).indicator
        (fun η => w (pivotalDist η (b+z) (c+z))) ω ∂percolationMeasure L β) =
        ∫⁻ ω, (tupleEvent D).indicator (fun η => w (pivotalDist η b c)) ω ∂percolationMeasure L β := by
      rw [← (measurePreserving_shiftConfig L β z).lintegral_comp_emb
        (shiftConfig z).measurableEmbedding]
      refine lintegral_congr fun ω => ?_
      simp only [indicator_apply,Auxiliary678.pivotal_shift]
      rw [tuple_eq,tuple_eq]; exact if_congr (Auxiliary155.mem_tupleEvent_shift ω z D) rfl rfl
    unfold tri
    rw [Auxiliary155.shiftTuple_apply,Finset.sum_image (add_left_injective z).injOn]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_image (add_left_injective z).injOn]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hh]
    simp only [weight,marks,Auxiliary155.shiftTuple_apply,Finset.coe_image,Auxiliary45.mergeRate_shift,
      attachWeight,Finset.sum_image (add_left_injective z).injOn,add_sub_add_right_eq_sub,
      Finset.card_image_of_injective _ (add_left_injective z)]
  have ht (x y z : Site) : t (x+z) (y+z) = t x y := by
    unfold t; rw [← (Auxiliary155.shiftTuple z).tsum_eq]
    exact tsum_congr fun D => by
      rw [hs]; simp only [Auxiliary155.shiftTuple_apply,rootFactor,indicator_apply,Finset.mem_coe,
        Finset.card_image_of_injective _ (add_left_injective z)]
      simp
  have one (D : Fin 3 → Shape) (i : Fin 3) :
      tri L β w D * (∑' x, rootFactor x (D i)) = tri L β w D := by
    by_cases h : (tupleEvent D).Nonempty
    · obtain ⟨ω,hω⟩ := h
      obtain ⟨x,hx⟩ := hω.1 i
      rw [Auxiliary574.tsum_rootFactor _ ⟨x,Finset.mem_coe.mp (hx.symm ▸ mem_cluster_self ω x)⟩,mul_one]
    simp [tri,Set.not_nonempty_iff_eq_empty.mp h]
  have ho : (∑' y, t 0 y) = ∑' D, tri L β w D * rootFactor 0 (D 0) := by
    unfold t; rw [tsum_comm]
    exact tsum_congr fun D => by rw [ENNReal.tsum_mul_left,mul_right_comm,one]
  have hi : (∑' x, t x 0) = ∑' D, tri L β w D * rootFactor 0 (D 1) := by
    unfold t; rw [tsum_comm]
    exact tsum_congr fun D => by rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,one]
  rw [← ho,← hi,← (Equiv.neg Site).tsum_eq (fun x => t x 0)]
  exact tsum_congr fun y => by simpa using (ht 0 y (-y)).symm

private theorem source (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) :
    Auxiliary682.raw L β Auxiliary682.extMarks w = ∑' D, tri L β w D * rootFactor 0 (D 1) := by
  have aux (F A B : Shape) :
      tri L β w ![F,A,B] * rootFactor 0 F = {B | B ≠ A}.indicator
        (fun B => ∑ b ∈ F, ∑ c ∈ F, Auxiliary682.mass L β F b c w *
          (Auxiliary682.pair L β F A B b c * marks A B)) B := by
    unfold tri
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,show ![F,A,B] (2 : Fin 3) = B from rfl,Finset.sum_mul]
    conv_rhs => simp only [indicator_apply,mem_ofPred_eq]
    by_cases h : B ≠ A
    · rw [ite_eq_left h]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c _ => ?_
      have eq : (∫⁻ ω, (tupleEvent ![F,A,B]).indicator (fun η => w (pivotalDist η b c)) ω
          ∂percolationMeasure L β) * rootFactor 0 F =
          Auxiliary682.mass L β F b c w * percolationMeasure L β (Auxiliary682.outside F A B) := by
        rw [Auxiliary682.mass,← Auxiliary682.separate L β F A B b c hb w,← lintegral_mul_const _
          ((show Measurable (fun ω => w (pivotalDist ω b c)) from (measurable_of_countable w).comp (Auxiliary107.pivotalDist_measurable b c)).indicator
            (Auxiliary574.tupleEvent_meas _))]
        refine lintegral_congr fun ω => ?_
        have hv := Auxiliary682.valid F A B ω
        change ω ∈ tupleEvent ![F,A,B] ∧ (0 : Site) ∈ F ↔ _ at hv
        simp only [rootFactor,indicator_apply,Finset.mem_coe,Auxiliary682.seed]
        split_ifs <;> first | solve | simp; done | ac_rfl | tauto
      rw [mul_right_comm,eq,Auxiliary682.pair]; ac_rfl
    have he : tupleEvent ![F,A,B] = ∅ := Set.eq_empty_of_forall_notMem fun _ hw =>
      h fun he => (by decide : (2 : Fin 3) ≠ 1) (hw.2 he)
    simp [he,h]
  rw [← reroot,Auxiliary682.triple]
  simp only [Matrix.cons_val_zero,aux,← tsum_subtype]
  rw [Auxiliary682.raw_rows]
  simp only [Auxiliary682.row_integral, Auxiliary682.marks, Auxiliary682.extMarks, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, one_mul, pow_one, marks]
  rfl

private def raw (L : ℕ) (β : ℝ≥0) (d : ℕ) (w : ℕ → ℝ≥0∞) :=
  ∑' A, ∑' B, ∑' X : PathT d, (∫⁻ ω, (tupleEvent (pack A B X)).indicator
    (inside L w X) ω ∂percolationMeasure L β) * links L A B X * marks A B * rootFactor 0 A

private theorem raw_src (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (d : ℕ) (w : ℕ → ℝ≥0∞) :
    raw L β d w = ENNReal.ofReal (switchingFactor L β ^ d) * Auxiliary682.raw L β Auxiliary682.extMarks (total d w) := by
  rw [source]
  rw [Auxiliary682.triple,tsum_comm (ι := Shape)]
  simp_rw [tsum_comm (ι := Shape) (ι' := Shape) (f := fun F B => tri L β _ ![F,_,B] * _)]
  simp only [raw,← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => tsum_congr fun B => ?_
  simp only [tri,Matrix.cons_val_zero,Matrix.cons_val_one,show ∀ F : Shape, ![F,A,B] 2 = B from fun _ => rfl,
    links,Finset.mul_sum,Finset.sum_mul]
  have pair (F G : Shape) (g : Site → Site → ℝ≥0∞) :
      ∑ u ∈ F, ∑ v ∈ G, g u v = ∑' u, ∑' v, if u ∈ F ∧ v ∈ G then g u v else 0 := by
    rw [tsum_eq_sum (s := F) (fun u hu => by simp [hu])]
    exact Finset.sum_congr rfl fun u hu => by rw [tsum_eq_sum (s := G) (fun v hv => by simp [hv])]; simp [hu]
  simp_rw [pair]
  rw [tsum_comm,tsum_comm (ι := Shape)]
  refine tsum_congr fun u => ?_
  rw [tsum_comm,tsum_comm (ι := Shape)]
  refine tsum_congr fun v => ?_
  have eq := (row hβ d w A B u v).trans (switched hL hb d w A B u v)
  rw [← tri_row hβ] at eq
  have iteM (p : Prop) [Decidable p] (a b : ℝ≥0∞) : (if p then a*b else 0) = (if p then a else 0)*b := by split <;> simp
  simp only [mul_comm (ENNReal.ofReal (switchingFactor L β ^ d))]
  simp only [iteM,ENNReal.tsum_mul_right]
  rw [eq]; ac_rfl

private abbrev a (d : ℕ) := markVector [(0 : Fin (d+3)), Fin.last (d+2), Fin.last (d+2)]

private lemma prod_marks (D : Fin (d+3) → Shape) :
    (∏ j, ((D j).card : ℝ≥0∞) ^ a d j) = marks (D 0) (D (Fin.last _)) := by
  have he (i) : a d i = (if i = 0 then 1 else 0) + (if i = Fin.last (d+2) then 2 else 0) := by
    simp only [a,markVector,List.count_cons,List.count_nil,beq_iff_eq]
    split_ifs <;> omega
  simp only [he,pow_add,Finset.prod_mul_distrib]
  simp [marks]

private lemma plain (hβ : (β : ℝ≥0∞) < criticalIntensity L) (d : ℕ) :
    raw L β d (fun _ => 1) = cycleSum L β (d+3) (a d) := by
  rw [Auxiliary711.expand hβ (d := d+2), Auxiliary574.anchored, pack_sum]
  refine tsum_congr fun A => tsum_congr fun B => tsum_congr fun X => ?_
  have hw : pathWeight L (Fin.snoc X B) = pathWeight L X * mergeRate L (X (Fin.last d)) B := by
    rw [Auxiliary574.path_prod,Fin.prod_univ_castSucc,Auxiliary574.path_prod]; simp [← Fin.castSucc_succ]
  have h1 : inside L (fun _ => 1) X = fun _ => pathWeight L X := funext (inside_one L X)
  rw [h1,lintegral_indicator_const (Auxiliary574.tupleEvent_meas _),link_prod,prod_marks,pack,
    Auxiliary574.cycle_cons,hw]
  simp [Fin.snoc_apply_zero]
  rw [Auxiliary45.mergeRate_symm L B A, Auxiliary45.mergeRate_symm L (X 0) A]
  ac_rfl

private abbrev terminalMarks (m : ℕ) (hm : 3 < m) : Fin m → ℕ :=
  markVector [⟨0, by omega⟩, ⟨m-1, by omega⟩, ⟨m-1, by omega⟩]

private abbrev terminalTest (m : ℕ) (hm : 3 < m) (t : ℕ → ℝ) :
    LabelledTest (graph m) (terminalMarks m hm) :=
  fun η _ ℓ _ =>
    ENNReal.ofReal (t (pivotalDist (η ⟨3, hm⟩)
      (ℓ ((finRotate m).symm ⟨3, hm⟩)).2 (ℓ ⟨3, hm⟩).1))

private lemma vertex (hd : 3 ≤ d) (t : ℕ → ℝ)
    (D : Fin (d+3) → Shape) (ω : Bond → Bool) :
    labelledWeight L (graph (d+3)) (a d) (terminalTest (d+3) (by omega) t) (fun _ => ω) D =
    (∑' ℓ : Fin (d+3) → EL, E L D ℓ * ENNReal.ofReal (t (pivotalDist ω
      (ℓ ⟨2,by omega⟩).2 (ℓ ⟨3,by omega⟩).1))) * marks (D 0) (D (Fin.last _)) := by
  have vert : (∑' v : (i : Fin (d+3)) → Fin (a d i) → Site,
      ∏ i, ∏ s, if v i s ∈ D i then (1 : ℝ≥0∞) else 0) = marks (D 0) (D (Fin.last _)) := by
    rw [← prod_marks, Auxiliary170.prod_tsum_weights (fun i (v : Fin (a d i) → Site) =>
      ∏ s, if v s ∈ D i then (1 : ℝ≥0∞) else 0)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Auxiliary170.prod_tsum_weights (fun (_ : Fin (a d i)) (x : Site) =>
      if x ∈ D i then (1 : ℝ≥0∞) else 0)]
    rw [tsum_eq_sum (s := D i) (fun x hx => ite_eq_right hx)]
    simp
  have rot : (finRotate (d+3)).symm ⟨3,by omega⟩ = ⟨2,by omega⟩ :=
    (Equiv.symm_apply_eq _).mpr (Auxiliary574.rot (⟨2,by omega⟩ : Fin (d+2))).symm
  unfold labelledWeight
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun ℓ => ?_
  simp only [terminalTest,rot,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,vert]
  exact mul_right_comm _ _ _

private lemma exposed (hd : 3 ≤ d) (t : ℕ → ℝ) :
    exposureG L β (graph (d+3)) 0 (a d) (terminalTest (d+3) (by omega) t) =
    (raw L β d (fun n => ENNReal.ofReal (t n))).toReal /
      (cycleUnitU L β (d+3) * zetaReal L β) := by
  let w n := ENNReal.ofReal (t n)
  let term (A B : Shape) (X : PathT d) (ω : Bond → Bool) :=
    (tupleEvent (pack A B X)).indicator (inside L w X) ω *
      links L A B X * marks A B * rootFactor 0 A
  have hi (X : PathT d) : Measurable (inside L w X) :=
    Measurable.tsum fun p => (mid_meas p w).const_mul _
  have hm (A B X) : Measurable (term A B X) :=
    ((((hi X).indicator (Auxiliary574.tupleEvent_meas _)).mul_const _).mul_const _).mul_const _
  have hs : (∑ i, a d i) = 3 := sum_markVector _
  unfold exposureG exposureUnit
  rw [hs]; norm_num
  congr 2
  let g (ω) := ∑' A, ∑' B, ∑' X, term A B X ω
  have hg : Measurable g := Measurable.tsum fun A => Measurable.tsum fun B => Measurable.tsum (hm A B)
  trans ∫⁻ ω : Option (Fin (d+3)) → Bond → Bool, g (ω none) ∂Measure.pi fun _ => percolationMeasure L β
  · unfold exposureSum
    refine lintegral_congr fun ω => ?_
    rw [pack_sum]
    refine tsum_congr fun A => tsum_congr fun B => tsum_congr fun X => ?_
    rw [vertex hd t,cutEdges hd w]
    simp only [term,tupleEvent,mem_ofPred_eq,rootFactor,indicator_apply,Finset.mem_coe,pack,
      Fin.cons_zero,← Fin.succ_last,Fin.cons_succ,div_eq_mul_inv,ite_and]
    split_ifs <;> simp
  rw [(measurePreserving_eval (fun _ : Option (Fin (d+3)) => percolationMeasure L β) none).lintegral_comp hg]
  unfold g raw
  rw [lintegral_tsum fun A => (Measurable.tsum fun B => Measurable.tsum (hm A B)).aemeasurable]
  refine tsum_congr fun A => ?_
  rw [lintegral_tsum fun B => (Measurable.tsum (hm A B)).aemeasurable]
  refine tsum_congr fun B => ?_
  rw [lintegral_tsum fun X => (hm A B X).aemeasurable]
  refine tsum_congr fun X => ?_
  have h := (hi X).indicator (Auxiliary574.tupleEvent_meas (pack A B X))
  unfold term
  rw [lintegral_mul_const _ ((h.mul_const _).mul_const _),lintegral_mul_const _ (h.mul_const _),
    lintegral_mul_const _ h]

-- A positive measure on the integer seed clock, before normalization.
private def seedLaw (L : ℕ) (β : ℝ≥0) : Measure ℕ :=
  Measure.sum fun F : Shape => ∑ b ∈ F, ∑ c ∈ F,
    (∑' A, ∑' B : {B : Shape // B ≠ A},
      Auxiliary682.pair L β F A B.val b c * Auxiliary682.marks Auxiliary682.extMarks F A B.val) •
    (∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, Measure.sum fun N =>
      F18.seedClockMass L β F E b c N • Measure.dirac N)

private lemma seed_integral (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) :
    (∫⁻ m, w m ∂seedLaw L β) = Auxiliary682.raw L β Auxiliary682.extMarks w := by
  rw [Auxiliary682.raw_eq]
  simp only [seedLaw,lintegral_sum_measure,lintegral_finsetSum_measure,lintegral_smul_measure,
    lintegral_dirac,smul_eq_mul,Auxiliary682.mass_eq]
  refine tsum_congr fun F => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  exact mul_comm _ _

private lemma total_finite (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (d : ℕ) : Auxiliary682.raw L β Auxiliary682.extMarks (total d (fun _ => 1)) < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  have h := raw_src hL hb hβ d (fun _ => 1)
  rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos (Auxiliary631.switchingFactor_pos hL hb) d)).ne',
    plain hβ] at h
  exact (Auxiliary711.finite_cycle (d := d+2) hβ (a d)).ne h

private lemma mass_finite (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Auxiliary682.raw L β Auxiliary682.extMarks (fun _ => 1) < ⊤ := by
  have he : total 0 (fun _ => 1) = fun _ => 1 := by funext m; simp [total]
  rw [← he]
  exact total_finite hL hb hβ 0

private abbrev scalar (L : ℕ) (β : ℝ≥0) := Auxiliary682.tested L β Auxiliary682.extMarks

private lemma as_integral (L : ℕ) (β : ℝ≥0) (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) :
    scalar L β t = (∫ j, t j ∂seedLaw L β) / (cycleUnitU L β 3 * zetaReal L β) := by
  have hn : 0 ≤ᵐ[seedLaw L β] t := ae_of_all _ ht
  rw [integral_eq_lintegral_of_nonneg_ae hn (measurable_of_countable _).aestronglyMeasurable,
    seed_integral,scalar,Auxiliary682.tested_eq L β _ (by decide)]

private lemma coeff_nonneg {n : ℝ} (hn : 0 < n) (d : ℕ) {t : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j)
    (m : ℕ) : 0 ≤ coeff n d t m :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ht _)

private lemma law (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 0 < clockScale L β) (d : ℕ) (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j)
    (ht' : ∀ j, t j ≤ 1) :
    Integrable (coeff (clockScale L β) d t) (seedLaw L β) ∧
    scalar L β (coeff (clockScale L β) d t) =
      (raw L β d (fun j => ENNReal.ofReal (t j))).toReal /
        (cycleUnitU L β (d+3) * zetaReal L β) := by
  let n := clockScale L β
  let w j := ENNReal.ofReal (t j)
  have hs := Auxiliary631.switchingFactor_pos hL hb
  have hU : cycleUnitU L β (d+3) = n ^ d * switchingFactor L β ^ d * cycleUnitU L β 3 := by
    rw [← mul_pow,show n * switchingFactor L β = flowG L β * chiReal L β from div_mul_cancel₀ _ hs.ne']
    simp only [cycleUnitU,pow_add]; ring
  have he (m) : ENNReal.ofReal (coeff n d t m) = ENNReal.ofReal (n^d)⁻¹ * total d w m := by
    rw [coeff,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg (fun _ _ => ht _)]
    rfl
  have heq : (∫⁻ m, ENNReal.ofReal (coeff n d t m) ∂seedLaw L β) =
      ENNReal.ofReal (n^d)⁻¹ * Auxiliary682.raw L β Auxiliary682.extMarks (total d w) := by
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, seed_integral]
  have hnn : 0 ≤ᵐ[seedLaw L β] coeff n d t := ae_of_all _ (coeff_nonneg hn d ht)
  have hm := (measurable_of_countable (coeff n d t)).aestronglyMeasurable (μ := seedLaw L β)
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩,?_⟩
  · rw [heq,← seed_integral]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_mono (g := total d (fun _ => 1)) ?_).trans_lt ?_)
    · exact fun m => show total d w m ≤ total d (fun _ => 1) m from
        Finset.sum_le_sum fun _ _ => ENNReal.ofReal_le_one.mpr (ht' _)
    rw [seed_integral]
    exact total_finite hL hb hβ d
  rw [as_integral L β _ (coeff_nonneg hn d ht), integral_eq_lintegral_of_nonneg_ae hnn hm, heq,
    raw_src hL hb hβ, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),hU]
  simp only [div_eq_mul_inv,mul_inv,w]
  have hne := pow_ne_zero d hs.ne'
  field_simp

private lemma polynomial (hL : 1 ≤ L) (hb : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hn : 0 < clockScale L β) (d : ℕ) :
    scalar L β (poly (clockScale L β) d) = normalizedCycleSum L β (d+3) (a d) := by
  rw [poly, (law hL hb hβ hn d (fun _ => 1) (by simp) (by simp)).2]
  simp only [ENNReal.ofReal_one, plain hβ, normalizedCycleSum,a,sum_markVector]
  norm_num

private lemma terminal (hL : 1 ≤ L) (hb : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hn : 0 < clockScale L β)
    (d m : ℕ) (hd : 3 ≤ d) (he : m = d+3) (hm : 3 < m) (t : ℕ → ℝ)
    (ht : ∀ j, 0 ≤ t j) (ht' : ∀ j, t j ≤ 1) :
    scalar L β (coeff (clockScale L β) d t) =
      exposureG L β (graph m) ⟨0, by change 0 < m; omega⟩ (terminalMarks m hm) (terminalTest m hm t) := by
  subst m
  exact (law hL hb hβ hn d t ht ht').2.trans (exposed hd t).symm

private lemma scalar_cut (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 0 < clockScale L β) (d : ℕ) (z : ℝ) (t : ℕ → ℝ)
    (ht : ∀ j, 0 ≤ t j) (ht' : ∀ j, t j ≤ 1)
    (hcut : ∀ j, t j = (∑ i ∈ Finset.range d, (-z)^i * poly (clockScale L β) i j) +
      (-z)^d * coeff (clockScale L β) d t j) :
    scalar L β t = (∑ i ∈ Finset.range d, (-z)^i * scalar L β (poly (clockScale L β) i)) +
      (-z)^d * scalar L β (coeff (clockScale L β) d t) := by
  let n := clockScale L β
  let f (i : ℕ) (j : ℕ) := (-z)^i * poly n i j
  let g (j : ℕ) := (-z)^d * coeff n d t j
  have hf (i : ℕ) (_ : i ∈ Finset.range d) : Integrable (f i) (seedLaw L β) :=
    (law hL hb hβ hn i (fun _ => 1) (by simp) (by simp)).1.const_mul _
  have hg : Integrable g (seedLaw L β) := (law hL hb hβ hn d t ht ht').1.const_mul _
  have he : t = fun j => (∑ i ∈ Finset.range d, f i j) + g j := funext hcut
  rw [as_integral L β t ht, as_integral L β _ (coeff_nonneg hn d ht)]
  have hp (i) := as_integral L β _ (coeff_nonneg hn i (t := fun _ => 1) (by simp))
  simp only [poly,hp]
  conv_lhs => enter [1]; rw [he]
  rw [integral_add (integrable_finsetSum _ hf) hg, integral_finsetSum _ hf,add_div,Finset.sum_div]
  simp only [f,g,integral_const_mul,mul_div_assoc,poly,n]

end
end Auxiliary685
end Z6
