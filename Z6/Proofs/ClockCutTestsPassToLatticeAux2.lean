module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
import Z6.Bridge.Law
import Z6.Foundations.TwoPoint

/-!
# Box truncation and pivotal bonds for the clock cut tests

The free box configuration `cfgT m ω` closes every bond with an endpoint outside the sup-ball of
radius `m`. We show: it is a measurable decreasing map; on a configuration whose root cluster lies
in the box the cluster and the pivotal bonds are unchanged; pivotal bonds lie in the cluster; and
the pivotal distance is at most the square of the cluster size.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

@[expose] public section

namespace Z6.Auxiliary1016

open Classical in
/-- The free box configuration: bonds with an endpoint outside the box of radius `m` are
closed. -/
noncomputable def cfgT (m : ℕ) (ω : Bond → Bool) : Bond → Bool := fun e =>
  if ∀ u ∈ e.val, ∀ i, |u i| ≤ (m : ℤ) then ω e else false

theorem cfgT_le (m : ℕ) (ω : Bond → Bool) : cfgT m ω ≤ ω := by
  intro e
  unfold cfgT
  split_ifs
  · exact le_rfl
  · exact Bool.false_le _

theorem update_false_le (ω : Bond → Bool) (e : Bond) : Function.update ω e false ≤ ω := by
  classical
  intro e'
  by_cases h : e' = e
  · subst h
    simp
  · simp [Function.update_of_ne h]

theorem cfgT_update (m : ℕ) (ω : Bond → Bool) (e : Bond) :
    cfgT m (Function.update ω e false) = Function.update (cfgT m ω) e false := by
  classical
  funext e'
  by_cases h : e' = e
  · subst h
    simp [cfgT]
  · simp [cfgT, Function.update_of_ne h]

theorem measurable_cfgT (m : ℕ) : Measurable (cfgT m) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  unfold cfgT
  by_cases h : ∀ u ∈ e.val, ∀ i, |u i| ≤ (m : ℤ)
  · have hfun : (fun ω : Bond → Bool => if ∀ u ∈ e.val, ∀ i, |u i| ≤ (m : ℤ) then ω e else false)
        = fun ω => ω e := by
      funext ω
      exact ite_eq_left h
    rw [hfun]
    exact measurable_pi_apply e
  · have hfun : (fun ω : Bond → Bool => if ∀ u ∈ e.val, ∀ i, |u i| ≤ (m : ℤ) then ω e else false)
        = fun _ => false := by
      funext ω
      exact ite_eq_right h
    rw [hfun]
    exact measurable_const

/-- The sup-ball of radius `m`. -/
def box (m : ℕ) : Set (Fin 6 → ℤ) := {u | ∀ i, |u i| ≤ (m : ℤ)}

theorem cluster_cfgT_of_subset {m : ℕ} {ω : Bond → Bool} {x : Fin 6 → ℤ}
    (h : cluster ω x ⊆ box m) : cluster (cfgT m ω) x = cluster ω x := by
  classical
  refine Set.Subset.antisymm (cluster_mono (cfgT_le m ω) x) ?_
  intro y hy
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    obtain ⟨hne, hopen⟩ := hbc
    refine ih.tail ⟨hne, ?_⟩
    have hbK : b ∈ cluster ω x := hb
    have hcK : c ∈ cluster ω x := hb.tail ⟨hne, hopen⟩
    have hbb := h hbK
    have hcb := h hcK
    have hcond : ∀ u ∈ (⟨s(b, c), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond).val,
        ∀ i, |u i| ≤ (m : ℤ) := by
      intro u hu
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact hbb
      · exact hcb
    unfold cfgT
    rw [ite_eq_left hcond]
    exact hopen

theorem cluster_subset_update_of_not_mem {ω : Bond → Bool} {x : Fin 6 → ℤ} {e : Bond}
    (h : ∀ u ∈ e.val, u ∉ cluster ω x) :
    cluster ω x ⊆ cluster (Function.update ω e false) x := by
  classical
  intro y hy
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    obtain ⟨hne, hopen⟩ := hbc
    refine ih.tail ⟨hne, ?_⟩
    have hbe : (⟨s(b, c), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ≠ e := by
      intro heq
      apply h b _ hb
      rw [← heq]
      exact Sym2.mem_mk_left b c
    rw [Function.update_of_ne hbe]
    exact hopen

/-- Both endpoints of a pivotal bond lie in the cluster of the root. -/
theorem mem_cluster_of_mem_pivotalBonds {ω : Bond → Bool} {x y : Fin 6 → ℤ} {e : Bond}
    (he : e ∈ pivotalBonds ω x y) : ∀ u ∈ e.val, u ∈ cluster ω x := by
  classical
  obtain ⟨hopen, hy, hy'⟩ := he
  obtain ⟨e, hne⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => hne (by simp [h])
    have hopen' : ω ⟨s(a, b), hne⟩ = true := hopen
    have hopen'' : ω ⟨s(b, a), Sym2.mk_isDiag_iff.not.mpr hab.symm⟩ = true := by
      have : (⟨s(b, a), Sym2.mk_isDiag_iff.not.mpr hab.symm⟩ : Bond) = ⟨s(a, b), hne⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [this]
      exact hopen'
    by_cases ha : a ∈ cluster ω x
    · have hb : b ∈ cluster ω x := ha.tail ⟨hab, hopen'⟩
      intro u hu
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact ha
      · exact hb
    · by_cases hb : b ∈ cluster ω x
      · exact absurd (hb.tail ⟨hab.symm, hopen''⟩) ha
      · exfalso
        apply hy'
        refine cluster_subset_update_of_not_mem (e := ⟨s(a, b), hne⟩) ?_ hy
        intro u hu
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact ha
        · exact hb

theorem pivotalBonds_cfgT {m : ℕ} {ω : Bond → Bool} {x : Fin 6 → ℤ} (y : Fin 6 → ℤ)
    (h : cluster ω x ⊆ box m) : pivotalBonds (cfgT m ω) x y = pivotalBonds ω x y := by
  classical
  have hupd : ∀ e : Bond, cluster (Function.update (cfgT m ω) e false) x =
      cluster (Function.update ω e false) x := by
    intro e
    rw [← cfgT_update]
    exact cluster_cfgT_of_subset
      (Set.Subset.trans (cluster_mono (update_false_le ω e) x) h)
  ext e
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · exact Bool.le_iff_imp.1 (cfgT_le m ω e) h1
    · rwa [cluster_cfgT_of_subset h] at h2
    · rwa [hupd] at h3
  · intro hp
    have hend := mem_cluster_of_mem_pivotalBonds hp
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨?_, ?_, ?_⟩
    · have hcond : ∀ u ∈ e.val, ∀ i, |u i| ≤ (m : ℤ) := fun u hu => h (hend u hu)
      unfold cfgT
      rw [ite_eq_left hcond]
      exact h1
    · rwa [cluster_cfgT_of_subset h]
    · rwa [hupd]

theorem exists_box_of_finite {V : Set (Fin 6 → ℤ)} (h : V.Finite) :
    ∃ m0 : ℕ, ∀ m ≥ m0, V ⊆ box m := by
  obtain ⟨S, hS⟩ := h.exists_finset_coe
  refine ⟨S.sup fun u => Finset.univ.sup fun i => (u i).natAbs, fun m hm u hu i => ?_⟩
  have hu' : u ∈ S := by
    rw [← Finset.mem_coe, hS]
    exact hu
  have h1 : (u i).natAbs ≤ (Finset.univ.sup fun i => (u i).natAbs) :=
    Finset.le_sup (f := fun i => (u i).natAbs) (Finset.mem_univ i)
  have h2 : (Finset.univ.sup fun i => (u i).natAbs) ≤
      S.sup fun u => Finset.univ.sup fun i => (u i).natAbs :=
    Finset.le_sup (f := fun u => Finset.univ.sup fun i => (u i).natAbs) hu'
  have h3 : (u i).natAbs ≤ m := h1.trans (h2.trans hm)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3

theorem finite_mem_sym2 (e : Sym2 (Fin 6 → ℤ)) : {u | u ∈ e}.Finite := by
  induction e using Sym2.ind with
  | _ a b =>
    refine (Set.toFinite ({a, b} : Set (Fin 6 → ℤ))).subset fun u hu => ?_
    rcases Sym2.mem_iff.mp hu with h | h <;> simp [h]

theorem exists_box_of_finset (R : Finset Bond) :
    ∃ m1 : ℕ, ∀ m ≥ m1, ∀ e ∈ R, ∀ u ∈ e.val, ∀ i, |u i| ≤ (m : ℤ) := by
  have hfin : (⋃ e ∈ (R : Set Bond), {u | u ∈ e.val}).Finite :=
    (R.finite_toSet).biUnion fun e _ => finite_mem_sym2 e.val
  obtain ⟨m1, hm1⟩ := exists_box_of_finite hfin
  refine ⟨m1, fun m hm e he u hu i => ?_⟩
  exact hm1 m hm (Set.mem_biUnion (x := e) he hu) i

/-- The pivotal distance is at most the square of the cluster size. -/
theorem pivotalDist_le (ω : Bond → Bool) (x y : Fin 6 → ℤ) :
    ((pivotalDist ω x y : ℕ) : ℝ≥0∞) ≤ (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) ^ 2 := by
  have hfin : (pivotalBonds ω x y).Finite := by
    by_cases hc : y ∈ cluster ω x
    · exact pivotalBonds_finite hc
    · have : pivotalBonds ω x y = ∅ := by
        ext e
        simp [pivotalBonds, hc]
      rw [this]
      exact Set.finite_empty
  have h1 : ((pivotalDist ω x y : ℕ) : ℕ∞) = (pivotalBonds ω x y).encard :=
    hfin.cast_ncard_eq
  have h2 : (pivotalBonds ω x y).encard ≤ (cluster ω x).encard * (cluster ω x).encard := by
    have hsub : Subtype.val '' pivotalBonds ω x y ⊆
        (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) => s(p.1, p.2)) '' ((cluster ω x) ×ˢ (cluster ω x)) := by
      rintro _ ⟨e, he, rfl⟩
      have hend := mem_cluster_of_mem_pivotalBonds he
      obtain ⟨e, hne⟩ := e
      induction e using Sym2.ind with
      | _ a b =>
        exact ⟨(a, b), ⟨hend a (Sym2.mem_mk_left a b), hend b (Sym2.mem_mk_right a b)⟩, rfl⟩
    calc (pivotalBonds ω x y).encard
        = (Subtype.val '' pivotalBonds ω x y).encard :=
          (Subtype.val_injective.injOn.encard_image).symm
      _ ≤ _ := Set.encard_le_encard hsub
      _ ≤ ((cluster ω x) ×ˢ (cluster ω x)).encard := Set.encard_image_le _ _
      _ = _ := Set.encard_prod
  have h3 : ((pivotalDist ω x y : ℕ) : ℕ∞) ≤ (cluster ω x).encard * (cluster ω x).encard :=
    h1 ▸ h2
  have h4 := (ENat.toENNReal_le).2 h3
  rw [pow_two]
  simpa using h4

theorem measurableSet_mem_cluster_at (x y : Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | y ∈ cluster ω x} :=
  Bridge.measurable_cluster x (measurableSet_mem y)

theorem measurableSet_mem_pivotalBonds_at (x y : Fin 6 → ℤ) (e : Bond) :
    MeasurableSet {ω : Bond → Bool | e ∈ pivotalBonds ω x y} := by
  classical
  have hupdate : Measurable (fun ω : Bond → Bool => Function.update ω e false) := by
    fun_prop
  have hclosed : MeasurableSet {ω : Bond → Bool |
      y ∈ cluster (Function.update ω e false) x} :=
    (measurableSet_mem_cluster_at x y).preimage hupdate
  change MeasurableSet {ω : Bond → Bool |
    ω e = true ∧ y ∈ cluster ω x ∧ y ∉ cluster (Function.update ω e false) x}
  exact ((measurable_pi_apply e) (measurableSet_singleton true)).inter
    ((measurableSet_mem_cluster_at x y).inter hclosed.compl)

theorem measurable_pivotalBonds_at (x y : Fin 6 → ℤ) :
    Measurable (fun ω : Bond → Bool => pivotalBonds ω x y) :=
  Measurable.of_mem fun e => measurableSet_setOfPred.mp (measurableSet_mem_pivotalBonds_at x y e)

theorem measurable_pivotalDist_at (x y : Fin 6 → ℤ) :
    Measurable (fun ω : Bond → Bool => pivotalDist ω x y) := by
  unfold pivotalDist
  exact measurable_ncard.comp (measurable_pivotalBonds_at x y)

open Classical in
/-- The test functional of the statement: the cluster of `x` contains `y` and the selected
bonds `R` are pivotal, weighted by `ψ` of the pivotal distance. -/
noncomputable def testF (x y : Fin 6 → ℤ) (R : Finset Bond) (ψ : ℕ → ℝ) (ω : Bond → Bool) : ℝ :=
  if y ∈ cluster ω x ∧ (↑R : Set Bond) ⊆ pivotalBonds ω x y then ψ (pivotalDist ω x y) else 0

open Classical in
/-- The configuration with the bonds of `R` opened. -/
def openedF (R : Finset Bond) (ω : Bond → Bool) : Bond → Bool :=
  fun e => if e ∈ R then true else ω e

open Classical in
/-- The closed-selected-bonds test: `R` closed, then evaluate the test with `R` opened. -/
noncomputable def closedF (x y : Fin 6 → ℤ) (R : Finset Bond) (ψ : ℕ → ℝ)
    (ω : Bond → Bool) : ℝ :=
  if ∀ e ∈ R, ω e = false then testF x y R ψ (openedF R ω) else 0

/-- The polynomial dominating function in the cluster size. -/
noncomputable def domF (C : ℝ) (a : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (C + 1) * (1 + (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) ^ 2) ^ a

theorem openedF_mono (R : Finset Bond) {ω ω' : Bond → Bool} (h : ω ≤ ω') :
    openedF R ω ≤ openedF R ω' := by
  intro e
  unfold openedF
  split_ifs
  · exact le_rfl
  · exact h e

theorem openedF_eq_self {R : Finset Bond} {ω : Bond → Bool} (h : ∀ e ∈ R, ω e = true) :
    openedF R ω = ω := by
  funext e
  unfold openedF
  by_cases he : e ∈ R
  · rw [ite_eq_left he, h e he]
  · rw [ite_eq_right he]

theorem openedF_cfgT {R : Finset Bond} {m : ℕ} (ω : Bond → Bool)
    (hR : ∀ e ∈ R, ∀ u ∈ e.val, ∀ i, |u i| ≤ (m : ℤ)) :
    openedF R (cfgT m ω) = cfgT m (openedF R ω) := by
  funext e
  dsimp only [openedF, cfgT]
  by_cases he : e ∈ R
  · rw [ite_eq_left he, ite_eq_left (hR e he), ite_eq_left he]
  · by_cases hb : ∀ u ∈ e.val, ∀ i, |u i| ≤ (m : ℤ)
    · rw [ite_eq_right he, ite_eq_left hb, ite_eq_left hb, ite_eq_right he]
    · rw [ite_eq_right he, ite_eq_right hb, ite_eq_right hb]

theorem testF_eq_zero_of_not_open {x y : Fin 6 → ℤ} {R : Finset Bond} {ψ : ℕ → ℝ}
    {ω : Bond → Bool} (h : ¬ ∀ e ∈ R, ω e = true) : testF x y R ψ ω = 0 := by
  classical
  unfold testF
  rw [ite_eq_right]
  rintro ⟨-, hsub⟩
  exact h fun e he => (hsub (Finset.mem_coe.2 he)).1

theorem norm_testF_le {ψ : ℕ → ℝ} {a : ℕ} {C : ℝ} (hψ : ∀ N, |ψ N| ≤ C * (1 + (N : ℝ)) ^ a)
    (x y : Fin 6 → ℤ) (R : Finset Bond) (ω : Bond → Bool) :
    ‖testF x y R ψ ω‖ₑ ≤ domF C a x ω := by
  classical
  unfold testF
  split_ifs with h
  · have hC : 0 ≤ C := by
      have := hψ 0
      simp only [Nat.cast_zero, add_zero, one_pow, mul_one] at this
      exact (abs_nonneg _).trans this
    have h1 : ‖ψ (pivotalDist ω x y)‖ₑ ≤
        ENNReal.ofReal (C * (1 + ((pivotalDist ω x y : ℕ) : ℝ)) ^ a) := by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hψ _)
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_pow (by positivity)]
    unfold domF
    have h2 : ENNReal.ofReal (1 + ((pivotalDist ω x y : ℕ) : ℝ)) ≤
        1 + (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) ^ 2 := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_natCast]
      exact add_le_add le_rfl (pivotalDist_le ω x y)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (pow_le_pow_left' h2 a)
  · simp

theorem norm_closedF_le {ψ : ℕ → ℝ} {a : ℕ} {C : ℝ} (hψ : ∀ N, |ψ N| ≤ C * (1 + (N : ℝ)) ^ a)
    (x y : Fin 6 → ℤ) (R : Finset Bond) (ω : Bond → Bool) :
    ‖closedF x y R ψ ω‖ₑ ≤ domF C a x (openedF R ω) := by
  classical
  unfold closedF
  split_ifs
  · exact norm_testF_le hψ x y R _
  · simp

theorem domF_mono (C : ℝ) (a : ℕ) (x : Fin 6 → ℤ) {ω ω' : Bond → Bool} (h : ω ≤ ω') :
    domF C a x ω ≤ domF C a x ω' := by
  unfold domF
  have h1 : (cluster ω x).encard ≤ (cluster ω' x).encard :=
    Set.encard_le_encard (cluster_mono h x)
  have h2 : (((cluster ω x).encard : ℕ∞) : ℝ≥0∞) ≤ (((cluster ω' x).encard : ℕ∞) : ℝ≥0∞) :=
    ENat.toENNReal_le.2 h1
  gcongr

theorem measurable_domF (C : ℝ) (a : ℕ) (x : Fin 6 → ℤ) : Measurable (domF C a x) := by
  unfold domF
  have h : Measurable (fun ω : Bond → Bool => (((cluster ω x).encard : ℕ∞) : ℝ≥0∞)) :=
    Measurable.of_discrete.comp (measurable_encard.comp (Bridge.measurable_cluster x))
  fun_prop

theorem measurable_testF (x y : Fin 6 → ℤ) (R : Finset Bond) (ψ : ℕ → ℝ) :
    Measurable (testF x y R ψ) := by
  classical
  unfold testF
  have hs : MeasurableSet {ω : Bond → Bool |
      y ∈ cluster ω x ∧ (↑R : Set Bond) ⊆ pivotalBonds ω x y} := by
    have : {ω : Bond → Bool | y ∈ cluster ω x ∧ (↑R : Set Bond) ⊆ pivotalBonds ω x y} =
        {ω | y ∈ cluster ω x} ∩ ⋂ e ∈ R, {ω | e ∈ pivotalBonds ω x y} := by
      ext ω
      simp [Set.subset_def]
    rw [this]
    exact (measurableSet_mem_cluster_at x y).inter
      (Finset.measurableSet_biInter R fun e _ => measurableSet_mem_pivotalBonds_at x y e)
  exact Measurable.ite hs (Measurable.of_discrete.comp (measurable_pivotalDist_at x y))
    measurable_const

theorem measurable_openedF (R : Finset Bond) : Measurable (openedF R) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  unfold openedF
  by_cases he : e ∈ R
  · simp only [he, ite_true]
    exact measurable_const
  · simp only [he, ite_false]
    exact measurable_pi_apply e

theorem measurable_closedF (x y : Fin 6 → ℤ) (R : Finset Bond) (ψ : ℕ → ℝ) :
    Measurable (closedF x y R ψ) := by
  classical
  unfold closedF
  have hs : MeasurableSet {ω : Bond → Bool | ∀ e ∈ R, ω e = false} := by
    have : {ω : Bond → Bool | ∀ e ∈ R, ω e = false} = ⋂ e ∈ R, {ω | ω e = false} := by
      ext ω
      simp
    rw [this]
    exact Finset.measurableSet_biInter R fun e _ =>
      (measurableSet_singleton false).preimage (measurable_pi_apply e)
  exact Measurable.ite hs ((measurable_testF x y R ψ).comp (measurable_openedF R))
    measurable_const

theorem testF_cfgT {m : ℕ} {ω : Bond → Bool} {x : Fin 6 → ℤ} (y : Fin 6 → ℤ) (R : Finset Bond)
    (ψ : ℕ → ℝ) (h : cluster ω x ⊆ box m) :
    testF x y R ψ (cfgT m ω) = testF x y R ψ ω := by
  unfold testF
  simp only [pivotalDist]
  rw [cluster_cfgT_of_subset h, pivotalBonds_cfgT y h]

theorem closedF_cfgT {m : ℕ} {ω : Bond → Bool} {x : Fin 6 → ℤ} (y : Fin 6 → ℤ) {R : Finset Bond}
    (ψ : ℕ → ℝ) (hR : ∀ e ∈ R, ∀ u ∈ e.val, ∀ i, |u i| ≤ (m : ℤ))
    (h : cluster (openedF R ω) x ⊆ box m) :
    closedF x y R ψ (cfgT m ω) = closedF x y R ψ ω := by
  classical
  unfold closedF
  have hcfg : ∀ e ∈ R, cfgT m ω e = ω e := fun e he => by
    unfold cfgT
    exact ite_eq_left (hR e he)
  have hcond : (∀ e ∈ R, cfgT m ω e = false) ↔ ∀ e ∈ R, ω e = false :=
    forall₂_congr fun e he => by rw [hcfg e he]
  rw [openedF_cfgT ω hR, testF_cfgT y R ψ h]
  by_cases hc : ∀ e ∈ R, ω e = false
  · rw [ite_eq_left hc, ite_eq_left (hcond.2 hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt hcond.1 hc)]

end Z6.Auxiliary1016
