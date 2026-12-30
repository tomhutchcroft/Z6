module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Model
public import Z6.TwoPoint.Library
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# Last exit in a box
The box restricts the later path only. The earlier cluster is taken off `A` in the full lattice.
Everything here is in `ℝ≥0∞`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Exit

/-- Union of the earlier and the fresh field. -/
def join (q : Config × Config) : Config := fun e => q.1 e || q.2 e

/-- The later connection off `A` inside the box about `y`, in `ℝ≥0∞`. -/
def pE (L : ℕ) (γ : ℝ≥0) (R : ℕ) (A : Finset Pt) (x y : Pt) : ℝ≥0∞ :=
  percolationMeasure L γ {ω | y ∈ clusterOff A (boxConfig R y ω) x}

/-- The charge of an earlier cluster `B`, in `ℝ≥0∞`. -/
def hE (L : ℕ) (β γ : ℝ≥0) (R : ℕ) (B : Finset Pt) (y : Pt) : ℝ≥0∞ :=
  (if y ∈ B then 1 else 0) + ENNReal.ofReal (kappa L β γ) *
    ∑' v, ENNReal.ofReal (attachWeight L B v) * pE L γ R B v y

theorem pE_le_one (L : ℕ) (γ : ℝ≥0) (R : ℕ) (A : Finset Pt) (x y : Pt) : pE L γ R A x y ≤ 1 :=
  prob_le_one

theorem closeAt_box (B : Finset Pt) (R : ℕ) (y : Pt) (ω : Config) :
    closeAt B (boxConfig R y ω) = boxConfig R y (closeAt B ω) := by
  funext e
  simp only [closeAt, boxConfig]
  split_ifs <;> rfl

theorem box_open {R : ℕ} {y : Pt} {ω : Config} {e : Bond} (h : boxConfig R y ω e = true) :
    ω e = true := by
  simp only [boxConfig] at h
  split_ifs at h
  exact h

theorem close_open {B : Finset Pt} {ω : Config} {e : Bond} (h : closeAt B ω e = true) :
    (∀ z ∈ e.1, z ∉ B) ∧ ω e = true := by
  simp only [closeAt] at h
  split_ifs at h with hb
  exact ⟨fun z hz hzB => hb ⟨z, hzB, hz⟩, h⟩

theorem close_open_of {B : Finset Pt} {ω : Config} {e : Bond} (h : ∀ z ∈ e.1, z ∉ B)
    (ho : ω e = true) : closeAt B ω e = true := by
  simp only [closeAt]
  rw [ite_eq_right (by rintro ⟨z, hz, hze⟩; exact h z hze hz)]
  exact ho

theorem measurable_box (R : ℕ) (y : Pt) : Measurable (boxConfig R y) := by
  refine measurable_pi_iff.2 fun e => ?_
  by_cases h : ∀ x ∈ e.1, ∀ i : Fin 6, |x i - y i| ≤ (R : ℤ)
  · simp only [boxConfig, ite_eq_left h]
    exact measurable_pi_apply e
  · simp only [boxConfig, ite_eq_right h]
    exact measurable_const

theorem measurable_join : Measurable join :=
  measurable_pi_iff.2 fun e => by unfold join; fun_prop

theorem measurableSet_conn (R : ℕ) (v y : Pt) :
    MeasurableSet {ω : Config | y ∈ cluster (boxConfig R y ω) v} :=
  ((Bridge.measurable_cluster v).comp (measurable_box R y)) (measurableSet_mem y)

theorem measurableSet_later (R : ℕ) (A : Finset Pt) (x y : Pt) :
    MeasurableSet {ω : Config | y ∈ clusterOff A (boxConfig R y ω) x} :=
  ((measurable_clusterOff A x).comp (measurable_box R y)) (measurableSet_mem y)

/-- Deterministic last exit from the earlier cluster `B`. The suffix avoids `B` and stays in the
box; the earlier cluster is not confined. Source: `tp:boxexit`, step 2. -/
theorem last_exit {A B : Finset Pt} {q : Config × Config} {R : ℕ} {x y : Pt} (hx : x ∉ A)
    (hB : clusterOff A q.1 x = (B : Set Pt)) (hy : y ∉ B)
    (h : y ∈ clusterOff A (boxConfig R y (join q)) x) :
    ∃ u ∈ B, ∃ v, ∃ hne : u ≠ v, v ∉ B ∧
      q.2 ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true ∧
      y ∈ cluster (closeAt B (boxConfig R y (join q))) v := by
  rw [clusterOff_of_notMem hx] at hB
  have hxB : x ∈ B := by
    have : x ∈ (B : Set Pt) := hB ▸ mem_cluster_self _ _
    exact this
  have key : ∀ z, y ∈ cluster (closeAt A (boxConfig R y (join q))) z →
      (∃ u ∈ B, ∃ v, ∃ hne : u ≠ v, v ∉ B ∧
        q.2 ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true ∧
        y ∈ cluster (closeAt B (boxConfig R y (join q))) v) ∨
      (z ∉ B ∧ y ∈ cluster (closeAt B (boxConfig R y (join q))) z) := by
    intro z hz
    induction hz using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inr ⟨hy, mem_cluster_self _ _⟩
    | head hac hrest ih =>
      rename_i a c
      rcases ih with ih | ⟨hc, hcy⟩
      · exact Or.inl ih
      obtain ⟨hne, ho⟩ := hac
      obtain ⟨hoff, hbox⟩ := close_open ho
      by_cases ha : a ∈ B
      · refine Or.inl ⟨a, ha, c, hne, hc, ?_, hcy⟩
        have hj := box_open hbox
        simp only [join, Bool.or_eq_true] at hj
        refine hj.resolve_left fun hold => hc ?_
        have haB : a ∈ cluster (closeAt A q.1) x := by rw [hB]; exact ha
        have : c ∈ cluster (closeAt A q.1) x :=
          Relation.ReflTransGen.tail haB ⟨hne, close_open_of hoff hold⟩
        rw [hB] at this
        exact this
      · refine Or.inr ⟨ha, Relation.ReflTransGen.head ⟨hne, close_open_of ?_ hbox⟩ hcy⟩
        intro z hz
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        · exact ha
        · exact hc
  rcases key x h.2 with h | h
  · exact h
  · exact absurd hxB h.1

/-- The rate factor `κ` is nonnegative. -/
theorem kappa_nonneg (L : ℕ) {β γ : ℝ≥0} (hle : β ≤ γ) : 0 ≤ kappa L β γ := by
  have hj : 0 ≤ entryJ L := by unfold entryJ; positivity
  have h : (β : ℝ) ≤ γ := by exact_mod_cast hle
  refine div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_)) hj
  have := mul_nonneg (sub_nonneg.2 h) hj
  linarith

/-- Fresh opening of one bond. -/
theorem fresh_bond {L : ℕ} (hL : 1 ≤ L) {β γ : ℝ≥0} (hle : β ≤ γ) {u v : Pt} (h : u ≠ v) :
    percolationMeasure L (γ - β) {η | η ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true} =
      ENNReal.ofReal (kappa L β γ) * ENNReal.ofReal (interaction L (v - u)) := by
  rw [measure_bond_open L (γ - β) h, ← ENNReal.ofReal_mul (kappa_nonneg L hle)]
  congr 1
  have hj := (entryJ_pos hL).ne'
  rw [NNReal.coe_sub hle, interaction_eq_ite]
  split_ifs
  · rw [kappa, div_mul_cancel₀ _ hj]
    congr 2
    ring
  · simp

theorem clusterOff_ae_finite {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (A : Finset Pt) (x : Pt)
    (hx : x ∉ A) : ∀ᵐ ω ∂percolationMeasure L β, (clusterOff A ω x).Finite := by
  have hm : Measurable fun ω : Config => ((clusterOff A ω x).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp (measurable_clusterOff A x)
  have hf : (∫⁻ ω, ((clusterOff A ω x).encard : ℝ≥0∞) ∂percolationMeasure L β) ≠ ⊤ := by
    have h := offMoment_one_le_susceptibility L β A x hx
    simp only [offMoment, pow_one] at h
    exact ne_top_of_le_ne_top (susceptibility_lt_top hs).ne h
  filter_upwards [ae_lt_top hm hf] with ω hω
  rw [← Set.encard_ne_top_iff]
  intro h
  rw [h] at hω
  exact absurd hω (by simp)

/-- One frozen candidate `B, u, v`: earlier exposure, fresh edge, suffix off `B`. -/
theorem candidate_cost {L : ℕ} (hL : 1 ≤ L) {β γ : ℝ≥0} (hle : β ≤ γ) (A B : Finset Pt)
    (R : ℕ) (x y u v : Pt) (hu : u ∈ B) :
    ((percolationMeasure L β).prod (percolationMeasure L (γ - β)))
      {q | q.1 ∈ Auxiliary108.exitEvent A x B x ∧ ∃ hne : u ≠ v, v ∉ B ∧
        q.2 ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true ∧
        y ∈ cluster (closeAt B (boxConfig R y (join q))) v} ≤
      percolationMeasure L β (Auxiliary108.exitEvent A x B x) *
        (ENNReal.ofReal (kappa L β γ) *
          (ENNReal.ofReal (interaction L (v - u)) * pE L γ R B v y)) := by
  by_cases hne : u ≠ v
  swap
  · refine (measure_mono (t := ∅) ?_).trans (by simp)
    rintro q ⟨-, hne', hv', -⟩
    exact (hne hne').elim
  by_cases hv : v ∈ B
  · refine (measure_mono (t := ∅) ?_).trans (by simp)
    rintro q ⟨-, hne', hv', -⟩
    exact (hv' hv).elim
  let P := Auxiliary108.exitEvent A x B x
  let Q : Set Config := {η | η ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true}
  let T : Set Config := {ω | y ∈ cluster (boxConfig R y ω) v}
  have hP : MeasurableSet P := Auxiliary108.measurable_exitEvent A x B x
  have hQ : MeasurableSet Q :=
    (measurable_pi_apply (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) :
      Measurable fun η : Config => η _) (measurableSet_singleton true)
  have hT : MeasurableSet T := measurableSet_conn R v y
  have hE : MeasurableSet ((Prod.fst ⁻¹' P ∩ Prod.snd ⁻¹' Q) ∩
      (fun q : Config × Config => closeAt B (join q)) ⁻¹' T) :=
    ((measurable_fst hP).inter (measurable_snd hQ)).inter
      (((measurable_closeAt B).comp measurable_join) hT)
  have h := exteriorProduct L β γ hle B P Q hP hQ
    (fun ω ω' hag => Auxiliary108.exitEvent_determined A x B x hag)
    (fun ω ω' hag => by
      have := hag ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ ⟨u, hu, Sym2.mem_mk_left _ _⟩
      simp only [Q, Set.mem_ofPred_eq, this])
    (T.indicator 1) (measurable_one.indicator hT)
  have hr : (∫⁻ ω, T.indicator 1 (closeAt B ω) ∂percolationMeasure L γ) = pE L γ R B v y := by
    rw [show (fun ω => T.indicator (1 : Config → ℝ≥0∞) (closeAt B ω)) =
      ((closeAt B) ⁻¹' T).indicator 1 from rfl,
      lintegral_indicator_one (measurable_closeAt B hT), pE]
    refine congrArg _ (Set.ext fun ω => ?_)
    change y ∈ cluster (boxConfig R y (closeAt B ω)) v ↔ y ∈ clusterOff B (boxConfig R y ω) v
    rw [clusterOff_of_notMem hv, closeAt_box]
  rw [hr, show percolationMeasure L (γ - β) Q = _ from fresh_bond hL hle hne] at h
  refine le_of_eq (Eq.trans ?_ (h.trans (by ring)))
  rw [← lintegral_indicator_one (μ := (percolationMeasure L β).prod _) (s := _) ?_]
  rotate_left
  · convert hE using 1
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, P, Q, T, closeAt_box]
    tauto
  refine lintegral_congr fun q => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, closeAt_box, P, Q, T]
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  tauto

/-- Source: `tp:boxexit`, in `ℝ≥0∞`. -/
theorem boxExitE {L : ℕ} (hL : 1 ≤ L) {β γ : ℝ≥0} (hs : Subcritical L β) (hle : β ≤ γ)
    (A : Finset Pt) (R : ℕ) (x y : Pt) (hx : x ∉ A) :
    pE L γ R A x y ≤ ∑' B : Finset Pt,
      percolationMeasure L β (Auxiliary108.exitEvent A x B x) * hE L β γ R B y := by
  let μ := (percolationMeasure L β).prod (percolationMeasure L (γ - β))
  let E : Set (Config × Config) := {q | y ∈ clusterOff A (boxConfig R y (join q)) x}
  have h0 : pE L γ R A x y = μ E := by
    rw [pE, ← superposition_law L β γ hle]
    exact Measure.map_apply measurable_join (measurableSet_later R A x y)
  have hcov : μ E ≤ μ (⋃ B : Finset Pt, {q | q.1 ∈ Auxiliary108.exitEvent A x B x} ∩ E) := by
    refine measure_mono_ae ?_
    have hf := (Measure.quasiMeasurePreserving_fst (μ := percolationMeasure L β)
      (ν := percolationMeasure L (γ - β))).ae (clusterOff_ae_finite hs A x hx)
    filter_upwards [hf] with q hq hqE
    refine Set.mem_iUnion.2 ⟨hq.toFinset, ⟨hq.coe_toFinset.symm, ?_⟩, hqE⟩
    rw [Set.Finite.mem_toFinset, clusterOff_of_notMem hx]
    exact mem_cluster_self _ _
  rw [h0]
  refine hcov.trans ((measure_iUnion_le _).trans (tsum_le_tsum fun B => ?_))
  have hfst : μ {q | q.1 ∈ Auxiliary108.exitEvent A x B x} =
      percolationMeasure L β (Auxiliary108.exitEvent A x B x) := by
    have := Measure.prod_prod (μ := percolationMeasure L β) (ν := percolationMeasure L (γ - β))
      (Auxiliary108.exitEvent A x B x) Set.univ
    rw [measure_univ, mul_one] at this
    rw [← this]
    congr 1
    ext q
    simp
  by_cases hy : y ∈ B
  · refine (measure_mono Set.inter_subset_left).trans (hfst.le.trans ?_)
    refine le_mul_of_one_le_right bot_le ?_
    rw [hE, ite_eq_left hy]
    exact le_self_add
  have hsub : {q | q.1 ∈ Auxiliary108.exitEvent A x B x} ∩ E ⊆ ⋃ u ∈ B, ⋃ v,
      {q | q.1 ∈ Auxiliary108.exitEvent A x B x ∧ ∃ hne : u ≠ v, v ∉ B ∧
        q.2 ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true ∧
        y ∈ cluster (closeAt B (boxConfig R y (join q))) v} := by
    rintro q ⟨hq, hqE⟩
    obtain ⟨u, hu, v, hh⟩ := last_exit hx hq.1 hy hqE
    exact Set.mem_iUnion₂.2 ⟨u, hu, Set.mem_iUnion.2 ⟨v, hq, hh⟩⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun u hu => (measure_iUnion_le _).trans
    (tsum_le_tsum fun v => candidate_cost hL hle A B R x y u v hu)).trans ?_
  simp_rw [ENNReal.tsum_mul_left, ← Finset.mul_sum]
  gcongr
  rw [hE]
  refine le_add_left (mul_le_mul_right (le_of_eq ?_) _)
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun v => ?_
  rw [← Finset.sum_mul, attachWeight,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => Bridge.interaction_nonneg L _]

theorem hE_le {L : ℕ} (hL : 1 ≤ L) (β γ : ℝ≥0) (R : ℕ) (B : Finset Pt) (y : Pt) :
    hE L β γ R B y ≤ 1 + ENNReal.ofReal (kappa L β γ) * B.card := by
  rw [hE, ← Auxiliary243.weight_sum hL B]
  gcongr with v
  · split_ifs <;> simp
  · exact (mul_le_mul_right (pE_le_one L γ R B v y) _).trans (mul_one _).le

theorem hE_ne_top {L : ℕ} (hL : 1 ≤ L) (β γ : ℝ≥0) (R : ℕ) (B : Finset Pt) (y : Pt) :
    hE L β γ R B y ≠ ⊤ :=
  ne_top_of_le_ne_top (by finiteness) (hE_le hL β γ R B y)

end Z6.TwoPoint.Exit
end
