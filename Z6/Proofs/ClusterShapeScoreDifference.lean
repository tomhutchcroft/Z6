module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.TwoStageClusterExplorationTranscript

/-!
# Cluster shape score difference

The shape event off the smaller deletion set requires the added boundary bonds to remain closed.
Finite range makes each finite shape probability a finite sum of products of bond probabilities.
-/

public section

open MeasureTheory Filter Set
open Classical
open scoped NNReal ENNReal Topology

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

private noncomputable def contactBonds (A C : Finset Site) : Finset Bond :=
  Finset.univ.image fun p : A × C => Auxiliary218.mkBond p.1 p.2

private theorem bernoulli_singleton_real (L : ℕ) (b : ℝ≥0) (e : Bond) (q : Bool) :
    (ProbabilityTheory.bernoulliMeasure true false (percolationProfile L b e)).real {q} =
      if q = true then 1 - Real.exp (-(b : ℝ) * bondRate L e)
      else Real.exp (-(b : ℝ) * bondRate L e) := by
  cases q <;> simp [coe_percolationProfile]

/-- The closed contact bonds contribute the exponential of the total merger rate. -/
private theorem all_contact_bonds_closed_probability (L : ℕ) (b : ℝ≥0) (A C : Finset Site)
    (hAC : Disjoint A C) :
    (percolationMeasure L b ((contactBonds A C : Set Bond).pi fun _ => {false})).toReal =
      Real.exp (-(b : ℝ) * (mergeRate L (A : Set Site) (C : Set Site)).toReal) := by
  classical
  have hne (p : A × C) : (p.1 : Site) ≠ (p.2 : Site) :=
    fun h => Finset.disjoint_left.mp hAC p.1.property (h.symm ▸ p.2.property)
  have hinj : Function.Injective (fun p : A × C => Auxiliary218.mkBond p.1 p.2) := by
    intro p q h
    apply Auxiliary57.boundary_pair_injective A (C : Set Site)
      (Set.disjoint_left.mpr fun _ hc ha => Finset.disjoint_left.mp hAC ha hc)
    simpa only [Auxiliary218.mkBond_val (hne p), Auxiliary218.mkBond_val (hne q)] using
      congrArg Subtype.val h
  have hsum : ∑ e ∈ contactBonds A C, bondRate L e =
      (mergeRate L (A : Set Site) (C : Set Site)).toReal := by
    rw [contactBonds, Finset.sum_image hinj.injOn, Fintype.sum_prod_type,
      Auxiliary57.mergeRate_toReal_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun c _ => by
      rw [Auxiliary218.mkBond_eq (hne (a, c)), Auxiliary218.bondRate_mk]
  let μ (e : Bond) := ProbabilityTheory.bernoulliMeasure true false (percolationProfile L b e)
  change ((Measure.infinitePi μ) _).toReal = _
  rw [Measure.infinitePi_pi μ (fun _ _ => measurableSet_singleton false), ENNReal.toReal_prod,
    ← hsum, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun e _ => by
    simpa only [measureReal_def, Bool.false_eq_true, ite_false] using
      bernoulli_singleton_real L b e false

/-- A configuration agreeing on all bonds incident to the cluster has the same cluster. -/
private theorem cluster_eq_of_incident_agreement {ω η : Config} {u : Site} {A : Set Site}
    (hω : cluster ω u = A)
    (hagree : ∀ e : Bond, (∃ a ∈ e.1, a ∈ A) → ω e = η e) :
    cluster η u = A := by
  apply Subset.antisymm
  · intro x hx
    by_contra hxA
    have hu : u ∈ A := hω ▸ Relation.ReflTransGen.refl
    obtain ⟨a, ha, b, hb, hab, hopen⟩ := Auxiliary218.exists_exit hu hx hxA
    let e : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩
    have he := hagree e ⟨a, Sym2.mem_mk_left a b, ha⟩
    exact hb (hω ▸ Auxiliary218.mem_cluster_of_bond e rfl (hω.symm ▸ ha) (he.trans hopen))
  · rw [← hω]
    intro x hx
    induction hx with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b ha hab ih =>
      obtain ⟨hne, hopen⟩ := hab
      let e : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩
      have he := hagree e ⟨a, Sym2.mem_mk_left a b, hω ▸ ha⟩
      exact Auxiliary218.mem_cluster_of_bond e rfl ih (he.symm.trans hopen)

private theorem cluster_shape_deletion {U A C : Finset Site} {u : Site} (hu : u ∈ A)
    (hA : Disjoint A (U ∪ C)) (hC : Disjoint C U) (ω : Config) :
    clusterOff U ω u = (A : Set Site) ↔
      clusterOff (U ∪ C) ω u = (A : Set Site) ∧
        ∀ e ∈ contactBonds A C, ω e = false := by
  classical
  have hd := Finset.disjoint_left.mp hA
  have huU : u ∉ U := fun h => hd hu (Finset.mem_union_left C h)
  have huUC : u ∉ U ∪ C := hd hu
  rw [clusterOff_of_notMem huU, clusterOff_of_notMem huUC]
  have hagree (hclosed : ∀ e ∈ contactBonds A C, ω e = false) (e : Bond)
      (he : ∃ a ∈ e.1, a ∈ (A : Set Site)) : closeAt U ω e = closeAt (U ∪ C) ω e := by
    by_cases hU : ∃ a ∈ U, a ∈ e.1
    · obtain ⟨a, ha, hae⟩ := hU
      have hU : ∃ a ∈ U, a ∈ e.1 := ⟨a, ha, hae⟩
      have hUC : ∃ a ∈ U ∪ C, a ∈ e.1 := ⟨a, Finset.mem_union_left C ha, hae⟩
      simp only [closeAt, hU, hUC, ite_true]
    · by_cases hUC : ∃ a ∈ U ∪ C, a ∈ e.1
      · obtain ⟨a, hae, ha⟩ := he
        obtain ⟨c, hc, hce⟩ := hUC
        have hcC : c ∈ C := (Finset.mem_union.mp hc).resolve_left fun h => hU ⟨c, h, hce⟩
        have hne : a ≠ c := fun h => hd ha (h ▸ hc)
        have heq : e = ⟨s(a, c), Sym2.mk_isDiag_iff.not.mpr hne⟩ :=
          Subtype.ext ((Sym2.mem_and_mem_iff hne).mp ⟨hae, hce⟩)
        have hbit : ω e = false :=
          hclosed e (Finset.mem_image.mpr
            ⟨(⟨a, ha⟩, ⟨c, hcC⟩), Finset.mem_univ _, (Auxiliary218.mkBond_eq hne).trans heq.symm⟩)
        have hUC : ∃ a ∈ U ∪ C, a ∈ e.1 := ⟨c, hc, hce⟩
        simp only [closeAt, hU, hUC, ite_true, ite_false, hbit]
      · simp only [closeAt, hU, hUC, ite_false]
  constructor
  · intro hshape
    have hclosed : ∀ e ∈ contactBonds A C, ω e = false := by
      intro e he
      obtain ⟨⟨⟨a, ha⟩, ⟨c, hc⟩⟩, -, rfl⟩ := Finset.mem_image.mp he
      have hne : a ≠ c := fun h => hd ha (h ▸ Finset.mem_union_right U hc)
      rw [Auxiliary218.mkBond_eq hne]
      apply Bool.eq_false_of_not_eq_true
      intro hopen
      let e : Bond := ⟨s(a, c), Sym2.mk_isDiag_iff.not.mpr hne⟩
      have hea : a ∉ U := fun h => hd ha (Finset.mem_union_left C h)
      have hec : c ∉ U := Finset.disjoint_left.mp hC hc
      have hbit : closeAt U ω e = true := (Auxiliary57.closeAt_exterior U ω hea hec hne).trans hopen
      have hcA : c ∈ (A : Set Site) :=
        hshape ▸ Auxiliary218.mem_cluster_of_bond e rfl (hshape.symm ▸ ha) hbit
      exact hd hcA (Finset.mem_union_right U hc)
    exact ⟨cluster_eq_of_incident_agreement hshape (hagree hclosed), hclosed⟩
  · rintro ⟨hshape, hclosed⟩
    exact cluster_eq_of_incident_agreement hshape fun e he => (hagree hclosed e he).symm

private theorem cluster_shape_probability_deletion (L : ℕ) (b : ℝ≥0)
    {U A C : Finset Site} {u : Site} (hu : u ∈ A)
    (hA : Disjoint A (U ∪ C)) (hC : Disjoint C U) :
    (percolationMeasure L b {ω | clusterOff U ω u = (A : Set Site)}).toReal =
      Real.exp (-(b : ℝ) * (mergeRate L (A : Set Site) (C : Set Site)).toReal) *
        (percolationMeasure L b {ω | clusterOff (U ∪ C) ω u = (A : Set Site)}).toReal := by
  have huUC : u ∉ U ∪ C := Finset.disjoint_left.mp hA hu
  have hac : Disjoint A C :=
    Finset.disjoint_left.mpr fun _ ha hc =>
      Finset.disjoint_left.mp hA ha (Finset.mem_union_right U hc)
  let B : Set Bond := contactBonds A C
  let E : Set Config := {ω | clusterOff (U ∪ C) ω u = (A : Set Site)}
  let D : Set Config := B.pi fun _ => {false}
  have hE : MeasurableSet E := by
    simp only [E, clusterOff_of_notMem huUC]
    exact measurable_clusterOff (U ∪ C) u (measurableSet_singleton _)
  have hD : MeasurableSet D :=
    MeasurableSet.pi (contactBonds A C).countable_toSet fun _ _ => measurableSet_singleton _
  have hEd (ω η : Config) (h : ∀ e ∈ Bᶜ, ω e = η e) : ω ∈ E ↔ η ∈ E := by
    have heq : closeAt (U ∪ C) ω = closeAt (U ∪ C) η := by
      funext e
      simp only [closeAt]
      split_ifs with he
      · rfl
      · apply h
        intro heB
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp heB
        have hne : (p.1 : Site) ≠ (p.2 : Site) :=
          fun h => Finset.disjoint_left.mp hac p.1.property (h.symm ▸ p.2.property)
        exact he ⟨p.2, Finset.mem_union_right U p.2.property, by
          rw [Auxiliary218.mkBond_val hne]
          exact Sym2.mem_mk_right (p.1 : Site) (p.2 : Site)⟩
    simp only [E, mem_ofPred_eq, clusterOff_of_notMem huUC, heq]
  have hDd (ω η : Config) (h : ∀ e ∈ B, ω e = η e) : ω ∈ D ↔ η ∈ D :=
    ⟨fun hw e he => h e he ▸ hw e he, fun hw e he => (h e he).symm ▸ hw e he⟩
  have hevent : {ω | clusterOff U ω u = (A : Set Site)} = E ∩ D := by
    ext ω
    exact cluster_shape_deletion hu hA hC ω
  rw [hevent, Auxiliary218.indep_percolation L b disjoint_compl_left hE hD hEd hDd,
    ENNReal.toReal_mul, show (percolationMeasure L b D).toReal =
      Real.exp (-(b : ℝ) * (mergeRate L (A : Set Site) (C : Set Site)).toReal) from
      all_contact_bonds_closed_probability L b A C hac, mul_comm]

private theorem ae_open_has_positive_rate (L : ℕ) (b : ℝ≥0) :
    ∀ᵐ ω ∂percolationMeasure L b, ∀ e : Bond, ω e = true → 0 < bondRate L e := by
  apply ae_all_iff.2
  intro e
  by_cases hr : 0 < bondRate L e
  · exact Eventually.of_forall fun _ _ => hr
  · have hm : percolationMeasure L b {ω | ω e = true} = 0 := by
      rw [Auxiliary218.percolation_eval_true, Auxiliary218.bondRate_eq_zero hr]
      simp
    exact (measure_eq_zero_iff_ae_notMem.1 hm).mono fun _ h ho => (h ho).elim

private theorem differentiable_cluster_shape_probability (L : ℕ) {β : ℝ} (hβ : 0 < β)
    (U A : Finset Site) (u : Site) (hu : u ∉ U) :
    DifferentiableAt ℝ
      (fun b : ℝ => (percolationMeasure L b.toNNReal {ω | clusterOff U ω u = (A : Set Site)}).toReal)
      β := by
  classical
  have hfinite := Auxiliary218.finite_bonds L A.finite_toSet
  let F := hfinite.toFinset
  let extend (s : F → Bool) (e : Bond) : Bool := if he : e ∈ F then s ⟨e, he⟩ else false
  let S : Set (F → Bool) := {s | clusterOff U (extend s) u = (A : Set Site)}
  have hshape (b : ℝ≥0) :
      percolationMeasure L b {ω | clusterOff U ω u = (A : Set Site)} =
        percolationMeasure L b (cylinder F S) := by
    apply measure_congr
    filter_upwards [ae_open_has_positive_rate L b] with ω hω
    change clusterOff U ω u = (A : Set Site) ↔ clusterOff U (extend (F.restrict ω)) u = _
    rw [clusterOff_of_notMem hu, clusterOff_of_notMem hu]
    have hlocal (e : Bond) (he : ∃ a ∈ e.1, a ∈ (A : Set Site)) :
        closeAt U ω e = closeAt U (extend (F.restrict ω)) e := by
      have hraw : ω e = extend (F.restrict ω) e := by
        by_cases hf : e ∈ F
        · simp [extend, hf, Finset.restrict]
        · have hfalse : ω e = false := Bool.eq_false_of_not_eq_true fun ht =>
            hf (hfinite.mem_toFinset.mpr ⟨hω e ht, he⟩)
          simp [extend, hf, hfalse]
      simp only [closeAt, hraw]
    exact ⟨fun h => cluster_eq_of_incident_agreement h hlocal,
      fun h => cluster_eq_of_incident_agreement h fun e he => (hlocal e he).symm⟩
  let weight (b : ℝ) (e : Bond) (q : Bool) :=
    if q = true then 1 - Real.exp (-b * bondRate L e) else Real.exp (-b * bondRate L e)
  let T := S.toFinite.toFinset
  have hformula (b : ℝ) (hb : 0 ≤ b) :
      (percolationMeasure L b.toNNReal {ω | clusterOff U ω u = (A : Set Site)}).toReal =
        ∑ s ∈ T, ∏ e : F, weight b e (s e) := by
    let p := percolationProfile L b.toNNReal
    let μ (e : F) := ProbabilityTheory.bernoulliMeasure true false (p e)
    rw [hshape b.toNNReal]
    change (Measure.infinitePi (fun e : Bond =>
      ProbabilityTheory.bernoulliMeasure true false (p e)) (cylinder F S)).toReal = _
    rw [Measure.infinitePi_cylinder _ (S.toFinite.measurableSet)]
    change ((Measure.pi μ) S).toReal = _
    have hT : (T : Set (F → Bool)) = S := S.toFinite.coe_toFinset
    rw [← hT, ← sum_measure_singleton, ENNReal.toReal_sum (fun s _ => measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    simpa only [measureReal_def, weight, Real.coe_toNNReal _ hb] using
      bernoulli_singleton_real L b.toNNReal e (s e)
  have hd : DifferentiableAt ℝ (fun b : ℝ => ∑ s ∈ T, ∏ e : F, weight b e (s e)) β := by
    apply DifferentiableAt.fun_sum
    intro s _
    apply DifferentiableAt.fun_finsetProd
    intro e _
    have hexp : DifferentiableAt ℝ (fun b : ℝ => Real.exp (-b * bondRate L e)) β :=
      ((differentiableAt_id.neg).mul_const (bondRate L e)).exp
    cases hs : s e
    · simpa only [weight, hs, Bool.false_eq_true, ite_false] using hexp
    · have hconst : DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) β := differentiableAt_const _
      simpa only [weight, hs, ite_eq_left rfl] using hconst.fun_sub hexp
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hβ] with b hb using hformula b hb.le

/-- The logarithmic score is used for shapes of positive probability. The outside set `C` is disjoint
from the prior deletion set `U`, as in the contact exposure. -/
theorem cluster_shape_score_difference {L : ℕ} (hL : 1 ≤ L) {β : ℝ} (hβ : 0 < β)
    (U A C : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (hu : u ∈ A)
    (hA : Disjoint A (U ∪ C)) (hC : Disjoint C U) :
    let π (V : Finset (Fin 6 → ℤ)) (b : ℝ) :=
      (percolationMeasure L b.toNNReal {ω | clusterOff V ω u = (A : Set (Fin 6 → ℤ))}).toReal
    let W := (mergeRate L (A : Set (Fin 6 → ℤ)) (C : Set (Fin 6 → ℤ))).toReal
    π U β = Real.exp (-β * W) * π (U ∪ C) β ∧
      (0 < π U β →
        DifferentiableAt ℝ (fun b : ℝ => Real.log (π U b)) β ∧
        DifferentiableAt ℝ (fun b : ℝ => Real.log (π (U ∪ C) b)) β ∧
        W = deriv (fun b : ℝ => Real.log (π (U ∪ C) b)) β -
          deriv (fun b : ℝ => Real.log (π U b)) β) := by
  have _ := hL
  dsimp only
  let π (V : Finset Site) (b : ℝ) :=
    (percolationMeasure L b.toNNReal {ω | clusterOff V ω u = (A : Set Site)}).toReal
  let W := (mergeRate L (A : Set Site) (C : Set Site)).toReal
  have hfactor (b : ℝ) (hb : 0 ≤ b) : π U b = Real.exp (-b * W) * π (U ∪ C) b := by
    simpa only [π, W, Real.coe_toNNReal _ hb] using
      cluster_shape_probability_deletion L b.toNNReal hu hA hC
  refine ⟨hfactor β hβ.le, fun hpos => ?_⟩
  change 0 < π U β at hpos
  have hpos' : 0 < π (U ∪ C) β := by
    rw [hfactor β hβ.le] at hpos
    exact pos_of_mul_pos_right hpos (Real.exp_pos _).le
  have huUC : u ∉ U ∪ C := Finset.disjoint_left.mp hA hu
  have huU : u ∉ U := fun h => huUC (Finset.mem_union_left C h)
  have hd : DifferentiableAt ℝ (π U) β :=
    differentiable_cluster_shape_probability L hβ U A u huU
  have hd' : DifferentiableAt ℝ (π (U ∪ C)) β :=
    differentiable_cluster_shape_probability L hβ (U ∪ C) A u huUC
  have hlog := hd.log hpos.ne'
  have hlog' := hd'.log hpos'.ne'
  refine ⟨hlog, hlog', ?_⟩
  have heq : (fun b => Real.log (π U b)) =ᶠ[𝓝 β]
      (fun b => -b * W + Real.log (π (U ∪ C) b)) := by
    filter_upwards [eventually_gt_nhds hβ,
      hd'.continuousAt.eventually (eventually_gt_nhds hpos')] with b hb hp
    rw [hfactor b hb.le, Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp]
  have hderiv := ((hasDerivAt_id β).neg.mul_const W).add hlog'.hasDerivAt
  have hscore := (hderiv.congr_of_eventuallyEq heq).deriv
  change W = deriv (fun b => Real.log (π (U ∪ C) b)) β - deriv (fun b => Real.log (π U b)) β
  rw [hscore]
  ring

end Z6
