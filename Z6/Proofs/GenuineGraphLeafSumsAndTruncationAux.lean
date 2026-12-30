module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Common.PairBracket
import Z6.Proofs.CutoffCyclePositiveSandwichAux
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
public import Z6.Proofs.MarkedCycleExactMergerExpansionAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Leaf sums and genuine graph truncation -/

@[expose] public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary1205

abbrev Site := Fin 6 → ℤ
abbrev Shape := Finset Site
variable {L : ℕ} {β : ℝ≥0}

theorem normalized_finset (L : ℕ) (β : ℝ≥0) (A : Shape) : normalizedVolume L β A = A.card / zetaReal L β := by
  simp [normalizedVolume]

theorem unmarked (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hl : 0 < flowLambda L β) (γ : ℝ) (A : Shape) (ha : A.Nonempty) :
    (∑' y, ENNReal.ofReal (attachWeight L A y) *
      percolationMeasure L β {ω | y ∉ A ∧ ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤
        ((clusterOff A ω y).encard : ℝ≥0∞)}) ≤
      ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ) * normalizedVolume L β A * attachRate L β 1 A) := by
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hc := chiReal_pos hb'
  have hz := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
  have ht : 0 < flowLambda L β ^ γ * zetaReal L β := by positivity
  have he : flowG L β * chiReal L β * flowLambda L β ^ (-γ) * normalizedVolume L β A * attachRate L β 1 A =
      (attachMoment L β A 1).toReal / (flowLambda L β ^ γ * zetaReal L β) := by
    rw [attachRate, normalized_finset, volumeMoment_one, ← chiReal_coe, Real.rpow_neg hl.le]
    field_simp
  rw [he, ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_toReal (Auxiliary867.attachMoment_lt_top hb A 1).ne,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr ht).ne') (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.tsum_mul_right]
  refine le_trans ?_ (tsum_subtype {y | y ∉ A} (fun y => ENNReal.ofReal (attachWeight L A y) * offMoment L β A 1 y)).symm.le
  refine tsum_le_tsum fun y => ?_
  by_cases hy : y ∈ A
  · simp [Set.indicator, hy]
  rw [Set.indicator_of_mem (show y ∈ {y | y ∉ A} from hy), mul_assoc]
  apply mul_le_mul_right
  rw [mul_comm, offMoment]
  simp only [hy, not_false_eq_true, true_and, pow_one, clusterOff_of_notMem hy]
  exact mul_meas_ge_le_lintegral
    (Bridge.measurable_coe_encard.comp (measurable_clusterOff A y)) _

theorem marked (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β) {C : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hfin : volumeMoment L β k < ⊤)
    (hm : (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ C)
    (A : Shape) : attachMoment L β A k ≤ ENNReal.ofReal
      (C * (flowG L β * chiReal L β) * zetaReal L β ^ k * normalizedVolume L β A / flowG L β) := by
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hc := chiReal_pos hb'
  have hz := zero_lt_one.trans_le (one_le_zetaReal hb')
  replace hm := (div_le_iff₀ (by positivity)).mp hm
  refine (Auxiliary49.attachMoment_le hL β A k).trans ?_
  rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.natCast_ne_top A.card) hfin.ne),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, normalized_finset]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg A.card)).trans_eq ?_
  rw [show zetaReal L β ^ k = zetaReal L β ^ (k-1) * zetaReal L β by
    rw [← pow_succ, Nat.sub_add_cancel hk]]
  field_simp

open Auxiliary93 (shapeProb rootProb edge rootedMass)

noncomputable section

variable {v s : ℕ}
abbrev Tup (v : ℕ) := Fin v → Shape
def occurs (S : Finset (Fin v)) (A : Tup v) : Set (Bond → Bool) :=
  {ω | (∀ i ∈ S, (A i : Set Site) ∈ clusters ω) ∧ Set.InjOn A S}

theorem meas_occurs (S : Finset (Fin v)) (A : Tup v) : MeasurableSet (occurs S A) := by
  by_cases hi : Set.InjOn A S
  · simp only [occurs, hi, and_true]
    simp only [Set.ofPred_forall, clusters, Set.mem_range, Set.ofPred_exists]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _
  · simp [occurs, hi]

theorem extend_prob (L : ℕ) (β : ℝ≥0) (S : Finset (Fin v)) (A : Tup v) (j : Fin v) (hj : j ∉ S) (B : Shape) :
    percolationMeasure L β (occurs (insert j S) (Function.update A j B)) ≤
    percolationMeasure L β (occurs S A) * shapeProb L β (S.biUnion A) B := by
  let U := S.biUnion A
  let touch : Set Bond := {e | ∃ x ∈ U, x ∈ e.1}
  refine (measure_mono (t := occurs S A ∩ {ω | (B : Set Site) ∈ clustersOff U ω}) ?_).trans_eq ?_
  · rintro ω ⟨h, hin⟩
    have e (i) (hi : i ∈ S) : Function.update A j B i = A i := Function.update_of_ne (by rintro rfl; contradiction) _ _
    have hi (i) (hi : i ∈ S) : (A i : Set Site) ∈ clusters ω := by
      rw [← e i hi]; exact h i (Finset.mem_insert_of_mem hi)
    refine ⟨⟨hi, fun i im k km he => hin (Finset.mem_insert_of_mem im)
      (Finset.mem_insert_of_mem km) (by rw [e i im, e k km, he])⟩, ?_⟩
    obtain ⟨x, hx⟩ := h j (Finset.mem_insert_self _ _)
    rw [Function.update_self] at hx
    have hd : ∀ y ∈ cluster ω x, y ∉ U := by
      intro y hy hyU
      obtain ⟨i, im, hyi⟩ := Finset.mem_biUnion.mp hyU
      obtain ⟨z, hz⟩ := hi i im
      have he := (cluster_eq_of_mem hy).symm.trans
        (cluster_eq_of_mem (show y ∈ cluster ω z by rw [hz]; exact hyi))
      have hij : i = j := hin (Finset.mem_insert_of_mem im) (Finset.mem_insert_self _ _)
        (by rw [e i im, Function.update_self]; exact Finset.coe_injective (hz.symm.trans (he.symm.trans hx)))
      exact hj (hij ▸ im)
    exact ⟨x, hd x (mem_cluster_self _ _), hx.symm.trans (Auxiliary530.cluster_closeAt_eq_of_disjoint hd).symm⟩
  · apply Auxiliary218.indep_percolation L β (S := touch) (T := touchᶜ) disjoint_compl_right
      (meas_occurs _ _) (Auxiliary45.measurableSet_mem_clustersOff U B)
    · intro ω η he
      have tr (ω η : Bond → Bool) (he : ∀ e ∈ touch, ω e = η e) : ω ∈ occurs S A → η ∈ occurs S A := by
        rintro ⟨h, hi⟩
        refine ⟨fun i im => ?_, hi⟩
        obtain ⟨x, hx⟩ := h i im
        have hm : x ∈ A i := by change x ∈ (A i : Set Site); rw [← hx]; exact mem_cluster_self _ _
        exact ⟨x, (Auxiliary59.cluster_eq_of_agree_touching _ x hm ω η fun e ⟨y, hy, ye⟩ =>
          he e ⟨y, Finset.mem_biUnion.mpr ⟨i, im, hy⟩, ye⟩).mp hx⟩
      exact ⟨tr ω η he, tr η ω fun e h => (he e h).symm⟩
    · intro ω η he
      have eq : closeAt U ω = closeAt U η := by
        funext e; unfold closeAt; split
        · rfl
        · exact he e (by assumption)
      simp only [clustersOff, eq, Set.mem_ofPred_eq]

theorem row_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A U : Finset Site) :
    (∑' C, shapeProb L β U C * ((C.card : ℝ≥0∞) * mergeRate L A C)) ≤ A.card * susceptibility L β := by
  let F : Set Site → ℝ≥0∞ := fun C => (C.encard : ℝ≥0∞) * mergeRate L A C
  let F₀ : Set Site → ℝ≥0∞ := fun C => if C.Finite then F C else 0
  calc
    _ = ∫⁻ ω, ∑' C : clustersOff U ω, F₀ C.1 ∂percolationMeasure L β := by
      simp_rw [Auxiliary45.tsum_clustersOff_eq_finset U _ F₀ (fun B hB => ite_eq_right hB)]
      simpa only [Set.indicator_apply, F₀, Finset.finite_toSet, ite_true, F,
        Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
        using (Auxiliary93.shape_lintegral L β U fun C => (C.card : ℝ≥0∞) * mergeRate L A C).symm
    _ ≤ ∫⁻ ω, ∑' x, ENNReal.ofReal (attachWeight L A x) * ((clusterOff U ω x).encard : ℝ≥0∞) ∂percolationMeasure L β := by
      refine lintegral_mono fun ω => ?_
      have h := Auxiliary257.tsum_clustersOff_eq U ω (fun x => ENNReal.ofReal (attachWeight L A x))
        (fun _ => 1)
      simp only [ENNReal.tsum_set_const, mul_one] at h
      rw [← h]
      refine tsum_le_tsum fun C => ?_
      rw [← Auxiliary49.mergeRate_finite_left L A C.1, mul_comm]
      by_cases hC : C.1.Finite <;> simp [F₀, F, hC]
    _ ≤ _ := by
      have hm (x : Site) : Measurable fun ω : Bond → Bool => ((clusterOff U ω x).encard : ℝ≥0∞) := by
        by_cases hx : x ∈ U
        · simp only [Z6.clusterOff_of_mem hx]; exact measurable_const
        · simp only [Z6.clusterOff_of_notMem hx]
          exact Bridge.measurable_coe_encard.comp (measurable_clusterOff U x)
      rw [lintegral_tsum fun x => ((hm x).const_mul _).aemeasurable, ← Auxiliary243.weight_sum hL A, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun x => ?_
      rw [lintegral_const_mul _ (hm x)]
      gcongr
      have hle : offMoment L β U 1 x ≤ susceptibility L β := by
        by_cases hx : x ∈ U
        · rw [offMoment_of_mem L β hx (by decide : (1 : ℕ) ≠ 0)]
          exact bot_le
        · exact Auxiliary45.offMoment_one_le_susceptibility L β U x hx
      simpa only [offMoment, pow_one] using hle

def fiber (f : Tup v → ℝ≥0∞) (S : Finset (Fin v)) (A : Tup v) := ∑' B, if ∀ i ∈ S, B i = A i then f B else 0

theorem fiber_insert (f : Tup v → ℝ≥0∞) (S : Finset (Fin v)) (A : Tup v)
    {j : Fin v} (hj : j ∉ S) :
    fiber f S A = ∑' C, fiber f (insert j S) (Function.update A j C) := by
  unfold fiber
  rw [tsum_comm (ι := Shape)]
  refine tsum_congr fun B => ?_
  have hi (C) : (∀ i ∈ insert j S, B i = Function.update A j C i) ↔ C = B j ∧ ∀ i ∈ S, B i = A i := by
    rw [Finset.forall_mem_insert, Function.update_self, eq_comm]
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
    rw [Function.update_of_ne (show i ≠ j by rintro rfl; contradiction)]
  simp_rw [hi, ite_and]
  rw [tsum_ite_eq]

def price (L : ℕ) (u w : Fin s → Fin v) (R : ℝ≥0∞) (S : Finset (Fin v)) (A : Tup v) (e : Fin s) :=
  if u e ∈ S ∧ w e ∈ S then mergeRate L (A (u e)) (A (w e)) else R

variable {u w : Fin s → Fin v}

theorem crossing (conn : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    {S : Finset (Fin v)} (hs : S.Nonempty) (hn : S ≠ Finset.univ) :
    ∃ i ∈ S, ∃ j ∉ S, ∃ e, (u e = i ∧ w e = j) ∨ (u e = j ∧ w e = i) := by
  by_contra! h
  obtain ⟨r, hr⟩ := hs
  apply hn
  refine Finset.eq_univ_of_forall fun j => ?_
  induction conn r j with
  | refl => exact hr
  | @tail i j _ hij ih =>
    obtain ⟨e, he⟩ := hij
    by_contra hj
    exact he.elim (fun hp => h i ih j hj e |>.1 hp.1 hp.2)
      (fun hp => h i ih j hj e |>.2 hp.1 hp.2)

theorem price_step {S : Finset (Fin v)} {A B : Tup v} {i j : Fin v} (hi : i ∈ S) {e : Fin s}
    (he : (u e = i ∧ w e = j) ∨ (u e = j ∧ w e = i))
    (eq : ∀ k ∈ S, B k = A k)
    {R : ℝ≥0∞} (cap : ∀ t, mergeRate L (B (u t)) (B (w t)) ≤ R) :
    (∏ t, price L u w R (insert j S) B t) ≤ (∏ t ∈ Finset.univ.erase e, price L u w R S A t) * mergeRate L (A i) (B j) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e)]
  refine mul_le_mul' (Finset.prod_le_prod fun t _ => ?_) ?_
  · unfold price
    by_cases h : u t ∈ S ∧ w t ∈ S
    · rw [ite_eq_left h, ite_eq_left ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2⟩, eq _ h.1, eq _ h.2]
    rw [ite_eq_right h]
    split
    · exact cap _
    · exact le_rfl
  · rcases he with ⟨a,b⟩ | ⟨a,b⟩
    · simp [price,a,b,hi,eq _ hi]
    · simp [price,a,b,hi,eq _ hi,Auxiliary45.mergeRate_symm L (B j) (A i)]

theorem witness {f : Tup v → ℝ≥0∞} {S : Finset (Fin v)} {A : Tup v}
    (h : fiber f S A ≠ 0) : ∃ B, (∀ i ∈ S, B i = A i) ∧ f B ≠ 0 := by
  contrapose! h
  apply tsum_eq_zero_iff.mpr
  intro B
  split
  · exact h B (by assumption)
  · rfl

theorem fiber_bound (hL : 1 ≤ L) (conn : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    {d R : ℝ≥0∞} (hd : d ≠ 0) (ht : d ≠ ⊤)
    (f : Tup v → ℝ≥0∞) (K : ℝ≥0∞)
    (hf : ∀ B, f B ≠ 0 → (∀ i, d ≤ (B i).card ∧ ((B i).card : ℝ≥0∞) * susceptibility L β ≤ R * d) ∧
      (∀ e, mergeRate L (B (u e)) (B (w e)) ≤ R) ∧
      f B ≤ percolationMeasure L β (occurs Finset.univ B) * K * ∏ e, mergeRate L (B (u e)) (B (w e)))
    (S : Finset (Fin v)) (hs : S.Nonempty) (A : Tup v) :
    fiber f S A ≤ percolationMeasure L β (occurs S A) * K * ∏ e, price L u w R S A e := by
  revert hs A
  refine Finset.strongDownwardInduction (p := fun S : Finset (Fin v) => S.Nonempty → ∀ A,
    fiber f S A ≤ percolationMeasure L β (occurs S A) * K * ∏ e, price L u w R S A e) (n := Fintype.card (Fin v)) ?_ S (Finset.card_le_univ _)
  intro S ih _ hs A
  by_cases hn : S = Finset.univ
  · subst S
    have he : fiber f Finset.univ A = f A := by
      simp only [fiber, Finset.mem_univ, forall_const, ← funext_iff]
      rw [tsum_ite_eq]
    rw [he]
    by_cases hz : f A = 0
    · rw [hz]; exact zero_le
    simpa only [price, Finset.mem_univ, and_self, ite_true] using (hf A hz).2.2
  by_cases hz : fiber f S A = 0
  · rw [hz]; exact zero_le
  obtain ⟨i, hi, j, hj, e, he⟩ := crossing conn hs hn
  obtain ⟨B, eq, hb⟩ := witness hz
  have hpar := ((hf B hb).1 i).2
  rw [eq _ hi] at hpar
  let P := ∏ t ∈ Finset.univ.erase e, price L u w R S A t
  let M := percolationMeasure L β (occurs S A) * K * P
  have hprod : ∏ t, price L u w R S A t = P * R := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e)]
    congr 1
    rcases he with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [price,a,b,hj]
  rw [hprod, ← mul_assoc, fiber_insert f S A hj]
  apply (ENNReal.mul_le_mul_iff_left hd ht).mp
  refine le_trans ?_ (show M * (∑' C, shapeProb L β (S.biUnion A) C * ((C.card : ℝ≥0∞) * mergeRate L (A i) C)) ≤ M * R * d by
    rw [mul_assoc M R d]
    exact mul_le_mul_right ((row_le hL β _ _).trans hpar) _)
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun C => ?_
  by_cases hz' : fiber f (insert j S) (Function.update A j C) = 0
  · rw [hz', zero_mul]; exact zero_le
  obtain ⟨D, hD, hpos⟩ := witness hz'
  have eD (k) (hk : k ∈ S) : D k = A k := (hD _ (Finset.mem_insert_of_mem hk)).trans
    (Function.update_of_ne (by rintro rfl; contradiction) _ _)
  have ej : D j = C := by simpa using hD j (Finset.mem_insert_self _ _)
  have hp := price_step hi he eD (hf D hpos).2.1
  rw [ej] at hp
  have hp' : (∏ t, price L u w R (insert j S) (Function.update A j C) t) ≤ P * mergeRate L (A i) C := by
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun t _ => ?_)) hp
    unfold price; split
    · next h => rw [hD _ h.1, hD _ h.2]
    · rfl
  have hc := ((hf D hpos).1 j).1
  rw [ej] at hc
  refine (mul_le_mul' ((ih (Finset.card_le_univ _) (Finset.ssubset_insert hj) (Finset.insert_nonempty _ _) _).trans
    (mul_le_mul' (mul_le_mul_left (extend_prob L β S A j hj C) _) hp')) hc).trans_eq ?_
  unfold M
  ac_rfl

/-- Bound a fixed pair of positions, summing out all other clusters. -/
theorem pair_fiber (hL : 1 ≤ L) (conn : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (e : Fin s) (he : u e ≠ w e) (f : Tup v → ℝ≥0∞)
    (A C : Shape) {d R : ℝ≥0∞} (hd : d ≠ 0) (ht : d ≠ ⊤) (K : ℝ≥0∞)
    (hf : ∀ B, B (u e) = A → B (w e) = C → f B ≠ 0 →
      (∀ i, d ≤ (B i).card ∧ ((B i).card : ℝ≥0∞) * susceptibility L β ≤ R * d) ∧
      (∀ t, mergeRate L (B (u t)) (B (w t)) ≤ R) ∧
      f B ≤ percolationMeasure L β (occurs Finset.univ B) * K * ∏ t, mergeRate L (B (u t)) (B (w t)))
    (hA : (0 : Site) ∈ A) :
    fiber f {w e, u e} (Function.update (fun _ => A) (w e) C) ≤
      rootProb L β A * shapeProb L β A C * K * (R ^ (s-1) * mergeRate L A C) := by
  let D := Function.update (fun _ : Fin v => A) (w e) C
  have hD : D (u e) = A := Function.update_of_ne he _ _
  have hC : D (w e) = C := Function.update_self _ _ _
  let S : Finset (Fin v) := {w e, u e}
  let g (B : Tup v) := if ∀ i ∈ S, B i = D i then f B else 0
  have hg : fiber f S D = fiber g S D := by unfold fiber; refine tsum_congr fun B => ?_; unfold g; split <;> rfl
  rw [hg]
  by_cases hz : fiber g S D = 0
  · rw [hz]; exact zero_le
  have hh (B) (hb : g B ≠ 0) := by
    have h : ∀ i ∈ S, B i = D i := by by_contra h; simp [g, h] at hb
    have ha := (h (u e) (by simp [S])).trans hD
    have hc := (h (w e) (by simp [S])).trans hC
    rw [show g B = f B from ite_eq_left h] at hb
    exact hf B ha hc hb
  have hm : percolationMeasure L β (occurs S D) ≤ rootProb L β A * shapeProb L β A C := by
    have h := extend_prob L β {u e} (fun _ => A) (w e) (by simpa using he.symm) C
    have heq : occurs {u e} (fun _ => A) = {ω | cluster ω 0 = (A : Set Site)} := by
      ext ω
      simp only [occurs, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq,
        Finset.coe_singleton, Set.injOn_singleton, and_true]
      constructor
      · rintro ⟨x,hx⟩; exact (cluster_eq_of_mem (show (0 : Site) ∈ cluster ω x by rw [hx]; exact hA)).trans hx
      · exact fun hx => ⟨0,hx⟩
    rw [heq, Finset.singleton_biUnion] at h
    exact h
  refine (fiber_bound (R := R) (β := β) hL conn hd ht g K (fun B hb => ?_) S
    (by simp [S]) D).trans (mul_le_mul' (mul_le_mul_left hm _) ?_)
  · have h : ∀ i ∈ S, B i = D i := by by_contra h; simp [g, h] at hb
    rw [show g B = f B from ite_eq_left h]; exact hh B hb
  obtain ⟨B,hB,hb⟩ := witness hz
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e)]
  have hR : (∏ t ∈ Finset.univ.erase e, R) = R ^ (s-1) := by simp
  rw [← hR]
  refine mul_le_mul' (Finset.prod_le_prod fun t _ => ?_) ?_
  · unfold price; split
    · next h => rw [← hB _ h.1, ← hB _ h.2]; exact (hh B hb).2.1 _
    · exact le_rfl
  · simp [price, S, hC, hD]

open Auxiliary1102 (tupleEvent tupleSum translateTuple translateTuple_mem translateTuple_coe)

theorem full_occurs (A : Tup v) : occurs Finset.univ A = tupleEvent A := by
  ext ω
  simp only [occurs, tupleEvent, Set.mem_ofPred_eq, Finset.mem_univ, forall_const, Finset.coe_univ,
    Set.injOn_univ, Function.Injective, Finset.coe_inj]

theorem prob_shift (L : ℕ) (β : ℝ≥0) (A : Tup v) (z : Site) :
    percolationMeasure L β (occurs Finset.univ (translateTuple z A)) =
    percolationMeasure L β (occurs Finset.univ A) := by
  have aux (B : Tup v) (ω) : tupleSum (fun D => if D = B then 1 else 0) ω =
      (tupleEvent B).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    unfold tupleSum; rw [tsum_eq_single B]
    · simp
    · intro D hD; simp [hD, Set.indicator_apply]
  rw [full_occurs, full_occurs, ← (measurePreserving_shiftConfig L β z).measure_preimage
    (Auxiliary1102.measurableSet_tupleEvent _).nullMeasurableSet]
  congr 1
  ext ω
  have h := Auxiliary1102.tupleSum_translate z ω (fun D => if D = translateTuple z A then 1 else 0)
    (fun D => if D = A then 1 else 0) (fun D => by simp)
  rw [aux, aux] at h
  simp only [Set.indicator_apply] at h
  change shiftConfig z ω ∈ tupleEvent (translateTuple z A) ↔ ω ∈ tupleEvent A
  split_ifs at h <;> simp_all

def share (A : Shape) (x : Site) : ℝ≥0∞ := if x ∈ A then (A.card : ℝ≥0∞)⁻¹ else 0

theorem share_sum (A : Shape) (h : A.Nonempty) : ∑' x, share A x = 1 := by
  rw [tsum_eq_sum (s := A) (fun x hx => show share A x = 0 from ite_eq_right hx)]
  have hn : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  simp only [share, Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel hn (by finiteness)

def mass (L : ℕ) (β : ℝ≥0) (r : Fin v) (f : Tup v → ℝ≥0∞) :=
  ∑' A, percolationMeasure L β (occurs Finset.univ A) * f A * share (A r) 0

theorem reroot (L : ℕ) (β : ℝ≥0) (r t : Fin v) (f : Tup v → ℝ≥0∞)
    (hf : ∀ z A, f (translateTuple z A) = f A) : mass L β r f = mass L β t f := by
  let tr (i j : Fin v) (x : Site) := ∑' A, percolationMeasure L β (occurs Finset.univ A) *
    f A * share (A i) 0 * share (A j) x
  have hm (i j) : ∑' x, tr i j x = mass L β i f := by
    unfold tr; rw [tsum_comm]; refine tsum_congr fun A => ?_
    rw [ENNReal.tsum_mul_left]
    by_cases h : occurs Finset.univ A = ∅
    · simp [h]
    obtain ⟨ω,hω⟩ := Set.nonempty_iff_ne_empty.mpr h
    obtain ⟨x,hx⟩ := hω.1 j (Finset.mem_univ j)
    rw [share_sum _ ⟨x, Finset.mem_coe.mp (hx ▸ mem_cluster_self _ x)⟩, mul_one]
  rw [← hm r t, ← hm t r, ← (Equiv.neg Site).tsum_eq (tr t r)]
  refine tsum_congr fun x => ?_
  unfold tr
  rw [← (translateTuple x).tsum_eq]
  refine tsum_congr fun A => ?_
  have h (i : Fin v) (y) : share (translateTuple x A i) (y + x) = share (A i) y := by
    simp only [share, translateTuple_mem, show (translateTuple x A i).card = (A i).card from Finset.card_map _]
  have hr := h r (-x)
  have ht := h t 0
  rw [neg_add_cancel] at hr
  rw [zero_add] at ht
  rw [prob_shift, hf, hr, ht, Equiv.neg_apply, mul_right_comm]

def weight (L : ℕ) (u w : Fin s → Fin v) (a : Fin v → ℕ) (B : Tup v) :=
  (∏ e, mergeRate L (B (u e)) (B (w e))) * ∏ i, ((B i).card : ℝ≥0∞) ^ a i

theorem exposure_eq (L : ℕ) (β : ℝ≥0) (u w : Fin s → Fin v) (a : Fin v → ℕ) (r : Fin v) (f : Tup v → ℝ≥0∞) :
    let g : ContactGraph := ⟨v, s, fun j => (u j, w j), fun _ => false, false⟩
    exposureSum L β g r
      (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a (fun _ A _ _ => f A) =
      mass L β r (fun B => weight L u w a B * f B) := by
  intro g
  let E (A : Tup v) : Set (Option (Fin v) → Bond → Bool) := Function.eval (none : Option (Fin v)) ⁻¹' occurs Finset.univ A
  have hm (A) : MeasurableSet (E A) := (meas_occurs _ _).preimage (measurable_pi_apply none)
  have he (ω : Option (Fin v) → Bond → Bool) (A : Tup v) :
      (if ((∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A) ∧
          (0 : Site) ∈ A r then labelledWeight L g a (fun _ B _ _ => f B) (fun _ => ω none) A /
        (A r).card else 0) =
      (E A).indicator (fun _ => weight L u w a A * f A * share (A r) 0) ω := by
    rw [Auxiliary164.label_identity]
    simp only [E, Set.indicator_apply, Function.eval, Set.mem_preimage, occurs, Set.mem_ofPred_eq,
      Finset.coe_univ, Finset.mem_univ, forall_const, Set.injOn_univ, share, mul_ite, mul_zero,
      ite_and, div_eq_mul_inv]; rfl
  unfold exposureSum
  refine Eq.trans (b := ∫⁻ ω, ∑' A, (E A).indicator (fun _ => weight L u w a A * f A * share (A r) 0) ω ∂Measure.pi (fun _ : Option (Fin v) => percolationMeasure L β)) ?_ ?_
  · refine lintegral_congr fun ω => tsum_congr fun A => Eq.trans ?_ (he ω A)
    dsimp only; split_ifs <;> rfl
  rw [lintegral_tsum fun A => (measurable_const.indicator (hm A)).aemeasurable]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator_const (hm A)]
  unfold E
  rw [(measurePreserving_eval (fun _ : Option (Fin v) => percolationMeasure L β) none).measure_preimage
    (meas_occurs _ _).nullMeasurableSet]
  dsimp only
  ac_rfl

theorem mass_pair (L : ℕ) (β : ℝ≥0) (i j : Fin v) (hij : i ≠ j) (f : Tup v → ℝ≥0∞) : mass L β i f = ∑' A, ∑' C, fiber
      (fun B => percolationMeasure L β (occurs Finset.univ B) * f B * share (B i) 0)
      {j,i} (Function.update (fun _ => A) j C) := by
  let F (B : Tup v) := percolationMeasure L β (occurs Finset.univ B) * f B * share (B i) 0
  change _ = ∑' A, ∑' C, fiber F _ _
  unfold fiber
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Function.update_self, Function.update_of_ne hij]
  rw [tsum_comm (ι := Shape)]
  simp_rw [ite_and]
  conv_rhs => arg 1; ext; rw [tsum_comm]
  rw [tsum_comm (ι := Shape)]
  refine tsum_congr fun B => ?_
  rw [tsum_eq_single (B j)]
  · simp [F]
  · intro b hb; simp [Ne.symm hb]

theorem attachRate_translate (L : ℕ) (β : ℝ≥0) (m : ℕ) (A : Finset Site) (z : Site) :
    attachRate L β m (A.image (· + z)) = attachRate L β m A := by
  have hm (x : Site) : x + z ∈ A.image (· + z) ↔ x ∈ A := by simp
  let e := (Equiv.addRight z).subtypeEquiv (p := fun x => x ∉ A)
    (q := fun x => x ∉ A.image (· + z)) (fun x => (not_congr (hm x)).symm)
  have h : attachMoment L β (A.image (· + z)) m = attachMoment L β A m := by
    unfold attachMoment
    rw [← e.tsum_eq]
    refine tsum_congr fun x => ?_
    change ENNReal.ofReal (attachWeight L (A.image (· + z)) ((x : Site) + z)) *
      offMoment L β (A.image (· + z)) m ((x : Site) + z) = _
    rw [Auxiliary227.attachWeight_image, Auxiliary227.offMoment_image]
  simp only [attachRate, h, Finset.card_image_of_injective _ (add_left_injective z)]

def Z (L : ℕ) (β : ℝ≥0) (A : Shape) : ℝ := A.card / zetaReal L β
def Y (L : ℕ) (β : ℝ≥0) (A C : Shape) : ℝ := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
def D (L : ℕ) (β : ℝ≥0) (x : ℝ) (A : Shape) : Prop := x⁻¹ ≤ Z L β A ∧ x ^ 3 < max (attachRate L β 1 A) (attachRate L β 2 A)
def score (L : ℕ) (β : ℝ≥0) (x : ℝ) (A C : Shape) := max (max (max (Z L β A) (Z L β C)) (Y L β A C))
    (if D L β x A ∨ D L β x C then x else 0)

def charge (L : ℕ) (β : ℝ≥0) (x : ℝ) (u w : Fin s → Fin v) (e : Fin s) (B : Tup v) : Prop :=
  let q := score L β x (B (u e)) (B (w e))
  x ≤ q ∧ (∀ i, x⁻¹ ≤ Z L β (B i) ∧ Z L β (B i) ≤ q) ∧ ∀ j, Y L β (B (u j)) (B (w j)) ≤ q

theorem charge_shift (L : ℕ) (β : ℝ≥0) (x : ℝ) (u w : Fin s → Fin v) (e : Fin s) (B : Tup v) (z : Site) :
    charge L β x u w e (translateTuple z B) ↔ charge L β x u w e B := by
  have h (i) : translateTuple z B i = (B i).image (· + z) :=
    Finset.coe_injective ((translateTuple_coe _ _ _).trans Finset.coe_image.symm)
  have hd (i) : D L β x (translateTuple z B i) ↔ D L β x (B i) := by
    simp only [D, Z, h, attachRate_translate, Finset.card_image_of_injective _ (add_left_injective z)]
  simp only [charge, score, hd]
  simp only [Z, Y, h, Finset.coe_image, Auxiliary45.mergeRate_shift, Finset.card_image_of_injective _ (add_left_injective z)]

theorem incident (hs : 0 < s) (loopless : ∀ e, u e ≠ w e) (conn : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) (i : Fin v) :
    ∃ e, u e = i ∨ w e = i := by
  have hn : {i} ≠ (Finset.univ : Finset (Fin v)) := by
    intro h
    have hh (j : Fin v) : j = i := Finset.mem_singleton.mp (h.symm ▸ Finset.mem_univ j)
    exact loopless ⟨0,hs⟩ ((hh _).trans (hh _).symm)
  obtain ⟨k,hk,j,_,e,he⟩ := crossing conn (Finset.singleton_nonempty _) hn
  obtain rfl := Finset.mem_singleton.mp hk
  exact ⟨e, he.imp And.left And.right⟩

theorem choose_charge (hs : 0 < s) (loopless : ∀ e, u e ≠ w e) (conn : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (x : ℝ) (B : Tup v) (hlo : ∀ i, x⁻¹ ≤ Z L β (B i))
    (bad : (∃ i, x < Z L β (B i)) ∨ (∃ i, D L β x (B i)) ∨ ∃ j, x < Y L β (B (u j)) (B (w j))) :
    ∃ e, charge L β x u w e B := by
  let q (e : Fin s) := score L β x (B (u e)) (B (w e))
  obtain ⟨e,_,he⟩ := Finset.exists_max_image Finset.univ q ⟨⟨0,hs⟩, Finset.mem_univ _⟩
  have h (j) := he j (Finset.mem_univ _)
  have hz (i) : Z L β (B i) ≤ q e := by
    obtain ⟨j,hj⟩ := incident hs loopless conn i
    refine le_trans ?_ (h j)
    rcases hj with rfl | rfl <;> simp [q, score, le_max_iff]
  have hy (j) : Y L β (B (u j)) (B (w j)) ≤ q e := le_trans (le_max_of_le_left (le_max_right _ _)) (h j)
  refine ⟨e, ?_, fun i => ⟨hlo i,hz i⟩, hy⟩
  rcases bad with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨j,hj⟩
  · exact hi.le.trans (hz i)
  · obtain ⟨j,hj⟩ := incident hs loopless conn i
    refine le_trans (le_max_of_le_right ?_) (h j)
    rcases hj with rfl | rfl <;> simp [hi]
  · exact hj.le.trans (hy j)

def markedCost (ζ x q : ℝ) (n : ℕ) := ζ ^ (n-2) * x ^ 2 * q ^ n

theorem marks {ζ x q : ℝ} (hz : 0 < ζ) (hx : 0 < x) (hq : 0 < q)
    (B : Tup v) (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (i j : Fin v)
    (hc : ∀ k, x⁻¹ ≤ (B k).card / ζ ∧ (B k).card / ζ ≤ q) :
    (∏ t, ((B t).card : ℝ≥0∞) ^ a t) * share (B i) 0 ≤ (B j).card * ENNReal.ofReal (markedCost ζ x q (∑ t, a t)) := by
  have hlo (k) := (le_div_iff₀ hz).mp (hc k).1
  have hi := (show 0 < x⁻¹ * ζ by positivity).trans_le (hlo i)
  unfold share
  split
  · rw [← div_eq_mul_inv, ENNReal.div_le_iff (by exact_mod_cast hi.ne') (by finiteness)]
    have he : (∏ t, ((B t).card : ℝ≥0∞) ^ a t) = ENNReal.ofReal (∏ t, ((B t).card : ℝ) ^ a t) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun t _ => by positivity)]
      simp [ENNReal.ofReal_pow]
    rw [he, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul' (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hm : 0 ≤ markedCost ζ x q (∑ i, a i) := by unfold markedCost; positivity
    refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right (hlo j) hm) (hlo i)
      (by positivity) (by positivity))
    calc
      _ ≤ ∏ t, (q * ζ) ^ a t := Finset.prod_le_prod₀ (fun _ _ => by positivity)
        fun k _ => pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hz).mp (hc k).2) _
      _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, mul_pow, markedCost,
          show ζ ^ (∑ t, a t) = ζ ^ ((∑ t, a t)-2) * ζ ^ 2 by rw [← pow_add, Nat.sub_add_cancel hd]]
        field_simp
  · simp

def cost (ζ χ x : ℝ) (d s : ℕ) := ζ ^ (d-2) * x ^ 2 * (χ*x) ^ (s-1)
def tail (L : ℕ) (β : ℝ≥0) (x : ℝ) (n : ℕ) (A C : Shape) : ℝ≥0∞ :=
  if x ≤ score L β x A C then ENNReal.ofReal (score L β x A C ^ n) else 0
def pair (L : ℕ) (β : ℝ≥0) (F : Shape → Shape → ℝ≥0∞) := ∑' A, rootProb L β A * ∑' C, edge L β A C * F A C

theorem charge_mass (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hg' : flowG L β ≤ 1) {x : ℝ} (hx : 1 ≤ x)
    (conn : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (e : Fin s) (he : u e ≠ w e) (r : Fin v) :
    mass L β r (fun B => if charge L β x u w e B then weight L u w a B else 0) ≤
      ENNReal.ofReal (cost (zetaReal L β) (chiReal L β) x (∑ i, a i) s) * pair L β (tail L β x ((∑ i, a i)+(s-1))) := by
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hc := chiReal_pos hb'
  have hz := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hx0 := zero_lt_one.trans_le hx
  let f (B : Tup v) := if charge L β x u w e B then weight L u w a B else 0
  have hf (z B) : f (translateTuple z B) = f B := by
    simp only [f, charge_shift, weight, translateTuple_coe, Auxiliary45.mergeRate_shift,
      show ∀ i, (translateTuple z B i).card = (B i).card from fun _ => Finset.card_map _]
  rw [reroot L β r (u e) f hf, mass_pair L β _ _ he, pair, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun C => ?_
  let q := score L β x A C
  let F (B : Tup v) := percolationMeasure L β (occurs Finset.univ B) * f B * share (B (u e)) 0
  let I := Function.update (fun _ : Fin v => A) (w e) C
  by_cases hn : fiber F {w e, u e} I = 0
  · exact hn.le.trans zero_le
  have ha (B) (hB : F B ≠ 0) : (0 : Site) ∈ B (u e) ∧ charge L β x u w e B := by
    constructor
    · by_contra h; simp [F, share, h] at hB
    · by_contra h; simp [F, f, h] at hB
  obtain ⟨B,eq,hnB⟩ := witness hn
  have eu : B (u e) = A := by simpa [I,he] using eq (u e) (by simp)
  have ew : B (w e) = C := by simpa [I] using eq (w e) (by simp)
  have hq : x ≤ q := by simpa only [eu,ew] using (ha B hnB).2.1
  have hq0 := hx0.trans_le hq
  let z := zetaReal L β
  let c := chiReal L β
  refine (pair_fiber (β := β) (d := ENNReal.ofReal (x⁻¹*z)) (R := ENNReal.ofReal (c*x*q))
    hL conn e he F A C (ENNReal.ofReal_pos.mpr (by unfold z; positivity)).ne' ENNReal.ofReal_ne_top
    (C.card * ENNReal.ofReal (markedCost z x q (∑ i, a i))) ?_ (eu ▸ (ha B hnB).1)).trans_eq ?_
  · intro T hu hw ht
    have h := (ha T ht).2
    have hv := h.2.1
    have hy := h.2.2
    rw [hu,hw] at hv hy
    refine ⟨fun i => ⟨?_,?_⟩, fun j => ?_, ?_⟩
    · rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hz).mp (hv i).1)
    · have hs : ENNReal.ofReal c = susceptibility L β := by
        rw [show c = _ from chiReal_coe L β, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
      rw [← hs, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by unfold c; positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ hz).mp (hv i).2) hc.le).trans_eq ?_
      change q * z * c = _; field_simp
    · rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
        (Auxiliary243.mergeRate_le_card hL (T (u j)) (T (w j))))]
      apply ENNReal.ofReal_le_ofReal
      refine ((div_le_iff₀ (mul_pos hg hc)).mp (hy j)).trans ?_
      change q * (flowG L β * c) ≤ _
      rw [mul_comm q, mul_comm (flowG L β)]
      gcongr; exact hg'.trans hx
    · have hm := marks hz hx0 hq0 T a hd (u e) (w e) hv
      rw [hw] at hm
      unfold F f; rw [ite_eq_left h, weight]
      refine le_trans (le_of_eq ?_) (mul_le_mul_left (mul_le_mul_right hm _) _)
      ac_rfl
  · rw [tail, ite_eq_left hq, edge]
    have hm : ENNReal.ofReal (markedCost z x q (∑ i, a i)) * ENNReal.ofReal (c*x*q) ^ (s-1) =
        ENNReal.ofReal (cost z c x (∑ i, a i) s) * ENNReal.ofReal (q ^ ((∑ i, a i)+(s-1))) := by
      rw [← ENNReal.ofReal_pow (by unfold c; positivity), ← ENNReal.ofReal_mul (by unfold markedCost z; positivity),
        ← ENNReal.ofReal_mul (by unfold cost z c; positivity), markedCost, cost, pow_add, mul_pow (c*x)]
      congr 1; ring
    rw [show score L β x A C = q from rfl]
    simp only [mul_assoc] at hm ⊢
    refine Eq.trans ?_ (congrArg (fun y => rootProb L β A * shapeProb L β A C *
      C.card * mergeRate L A C * y) hm) |>.trans ?_ <;> ac_rfl

theorem graph_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hg' : flowG L β ≤ 1) {γ : ℝ} (hl : 0 < flowLambda L β)
    (hx : 1 ≤ flowLambda L β ^ (-γ)) (hs : 0 < s) (loopless : ∀ e, u e ≠ w e)
    (conn : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (r : Fin v) {H : ℝ} (hH : 0 ≤ H)
    (hp : pair L β (tail L β (flowLambda L β ^ (-γ)) ((∑ i, a i)+(s-1))) ≤ ENNReal.ofReal (chiReal L β ^ 2 * H)) :
    let g : ContactGraph := ⟨v, s, fun j => (u j, w j), fun _ => false, false⟩
    let x := flowLambda L β ^ (-γ)
    let bad (A : Tup v) := (∃ i, x < normalizedVolume L β (A i)) ∨
      (∃ i, flowLambda L β ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
      ∃ j, ENNReal.ofReal (flowG L β * chiReal L β * x) < mergeRate L (A (u j)) (A (w j))
    exposureG L β g r a (withCutoff L β g a γ (fun _ A _ _ => if bad A then 1 else 0)) ≤
      s * x ^ (s+1) * H / flowG L β ^ s := by
  intro g x bad
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hc := chiReal_pos hb'
  have hz := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  let f (A : Tup v) := cutoffWeight L β g γ A * if bad A then 1 else 0
  let F (e : Fin s) (B : Tup v) := if charge L β x u w e B then weight L u w a B else 0
  have h (B : Tup v) : weight L u w a B * f B ≤ ∑ e, F e B := by
    by_cases hcut : ∀ i, x⁻¹ ≤ Z L β (B i)
    · have hw : cutoffWeight L β g γ B = 1 := by
        refine Finset.prod_eq_one fun i _ => ite_eq_left ?_
        rw [normalized_finset, show flowLambda L β ^ γ = x⁻¹ by simp [x, Real.rpow_neg hl.le]]
        exact hcut i
      unfold f; rw [hw, one_mul]
      split
      · next hbad =>
        obtain ⟨e,he⟩ := choose_charge hs loopless conn x B hcut (by
          rcases hbad with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨j,hj⟩
          · rw [normalized_finset] at hi; exact .inl ⟨i,hi⟩
          · rw [show -3*γ = -γ * (3 : ℕ) by norm_num; ring, Real.rpow_mul_natCast hl.le] at hi
            exact .inr (.inl ⟨i,hcut i,hi⟩)
          · refine .inr (.inr ⟨j,(lt_div_iff₀ (mul_pos hg hc)).mpr ?_⟩)
            rw [mul_comm]
            exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
              (Auxiliary243.mergeRate_le_card hL (B (u j)) (B (w j))))).mp hj)
        exact le_trans (by simp [F,he]) (Finset.single_le_sum (f := fun e => F e B)
          (fun _ _ => zero_le) (Finset.mem_univ e))
      · simp
    push Not at hcut
    obtain ⟨i,hi⟩ := hcut
    have hw : cutoffWeight L β g γ B = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right ?_)
      rw [normalized_finset, show flowLambda L β ^ γ = x⁻¹ by simp [x, Real.rpow_neg hl.le]]
      exact hi.not_ge
    simp [f,hw]
  let c := cost (zetaReal L β) (chiReal L β) x (∑ i, a i) s
  have hc0 : 0 ≤ c := by unfold c cost; positivity
  have hm : mass L β r (fun B => weight L u w a B * f B) ≤ ENNReal.ofReal
      (s * (c * (chiReal L β ^ 2 * H))) := by
    calc
      _ ≤ ∑ e, mass L β r (F e) := by
        unfold mass; rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        exact tsum_le_tsum fun B => by
          simp only [← Finset.sum_mul, ← Finset.mul_sum]
          exact mul_le_mul_left (mul_le_mul_right (h B) _) _
      _ ≤ ∑ _ : Fin s, ENNReal.ofReal c * ENNReal.ofReal (chiReal L β ^ 2 * H) :=
        Finset.sum_le_sum fun e _ => (charge_mass hL hb hg hg' hx conn a hd e (loopless e) r).trans
          (mul_le_mul_right hp _)
      _ = _ := by simp [ENNReal.ofReal_mul (Nat.cast_nonneg s), ENNReal.ofReal_mul hc0]
  unfold exposureG
  rw [← exposure_eq L β u w a r f] at hm
  have hunit : exposureUnit L β g a = chiReal L β * (flowG L β * chiReal L β) ^ s * zetaReal L β ^ ((∑ i, a i) - 2) := by
    simp only [exposureUnit,g, Bool.false_eq_true, ite_false, cycleUnitT]
    rw [show ((∑ i, a i : ℕ) : ℤ) - 2 = ((↑((∑ i, a i)-2 : ℕ)) : ℤ) by omega, zpow_natCast]
  rw [hunit]
  refine (div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by positivity) hm)
    (by positivity)).trans_eq ?_
  unfold c cost
  rw [show s+1 = 2+(s-1) by omega, pow_add, mul_pow, mul_pow, show chiReal L β ^ s =
    chiReal L β ^ (s-1) * chiReal L β by rw [← pow_succ, Nat.sub_add_cancel hs]]
  field_simp

def avg (L : ℕ) (β : ℝ≥0) (f : Shape → ℝ≥0∞) := ∑' A, rootedMass L β A * f A
theorem first (hL : 1 ≤ L) (β : ℝ≥0) (f : Shape → ℝ≥0∞) : pair L β (fun A _ => f A) ≤ susceptibility L β * avg L β f := by
  unfold pair avg; rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_right (mul_le_mul_left (Auxiliary93.edge_row_le hL β A) _) _).trans_eq ?_
  unfold rootedMass; ac_rfl
theorem second (hL : 1 ≤ L) (β : ℝ≥0) (f : Shape → ℝ≥0∞) (hf : ∀ A z, f (A.image (· + z)) = f A) :
    pair L β (fun _ C => f C) ≤ susceptibility L β * avg L β f := by
  refine le_trans (le_of_eq ?_) (first hL β f)
  rw [pair, Auxiliary93.pair_marginal hL β f hf, pair]
  exact tsum_congr fun _ => by rw [ENNReal.tsum_mul_right]; ac_rfl

def U (L : ℕ) (β : ℝ≥0) (j : ℕ) (A C : Shape) := ENNReal.ofReal (Y L β A C) ^ (2*j) + ENNReal.ofReal (Z L β C) ^ (2*j)

theorem high (j : ℕ) (hj : 1 ≤ j) {x z y : ℝ} (hx : 1 ≤ x) (hz : 0 ≤ z) (hy : x < y) {m : ℕ} (hm : m = 1 ∨ m = 2) :
    x^j * z^(m-1) ≤ y^(2*j) + z^(2*j) := by
  have hx0 := zero_lt_one.trans_le hx
  have hy0 := hx0.trans hy
  rw [mul_comm 2 j, pow_mul, pow_mul, sq, sq]
  have h := pow_le_pow_left₀ hx0.le hy.le j
  rcases hm with rfl|rfl
  · simp only [Nat.sub_self,pow_zero,mul_one]
    exact le_add_of_le_of_nonneg (h.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hx.trans hy.le)))) (by positivity)
  simp only [Nat.reduceSub,pow_one]
  rcases le_total z (y^j) with h'|h'
  · exact le_add_of_le_of_nonneg (mul_le_mul h h' hz (by positivity)) (by positivity)
  have hl := le_self_pow₀ ((one_le_pow₀ (hx.trans hy.le)).trans h') (by omega : j ≠ 0)
  exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul (h.trans (h'.trans hl)) hl hz (by positivity))

def exc (L : ℕ) (β : ℝ≥0) (x : ℝ) (j : ℕ) (A : Shape) : ℝ≥0∞ := if D L β x A then ENNReal.ofReal (x^j) else 0

theorem tail_point {x : ℝ} (hx : 1 ≤ x) {p n j : ℕ} (hj : p+n = j) (A C : Shape) :
    ENNReal.ofReal (x^p) * tail L β x n A C ≤ ENNReal.ofReal (Z L β A)^(2*j) +
      U L β j A C + exc L β x j A + exc L β x j C := by
  unfold tail; split
  · next h =>
    have h1 := hx.trans h
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine le_trans (b := ENNReal.ofReal (score L β x A C ^ j)) (ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [← hj,pow_add]
      gcongr
    have aux (t : ℝ) (ht : 1 ≤ t) : ENNReal.ofReal (t^j) ≤ ENNReal.ofReal t ^ (2*j) := by
      rw [ENNReal.ofReal_pow (by positivity)]; exact pow_le_pow_right' (by simpa using ht) (by omega)
    unfold score at h1 ⊢; unfold U
    rcases max_choice (max (max (Z L β A) (Z L β C)) (Y L β A C)) (if D L β x A ∨ D L β x C then x else 0) with he|he <;> rw [he] at h1 ⊢
    · refine le_add_right (le_add_right ?_)
      rcases max_choice (max (Z L β A) (Z L β C)) (Y L β A C) with he|he <;> rw [he] at h1 ⊢
      · rcases max_choice (Z L β A) (Z L β C) with he|he <;> rw [he] at h1 ⊢
        · exact le_add_right (aux _ h1)
        · exact le_add_left (le_add_left (aux _ h1))
      exact le_add_left (le_add_right (aux _ h1))
    · split_ifs at h1 ⊢
      · next hh =>
        rcases hh with hh|hh
        · exact le_add_right (le_add_left (by rw [exc,ite_eq_left hh]))
        · exact le_add_left (by rw [exc,ite_eq_left hh])
      · norm_num at h1
  · simp

end
end Auxiliary1205
end Z6
