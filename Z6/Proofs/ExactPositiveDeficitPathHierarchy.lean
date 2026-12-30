module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Proofs.ExactPositiveDeficitPathHierarchyAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.FlowVariables

/-!
# Exact positive deficit path hierarchy

The exhaustion premise supplies differentiability on the diagonal. To identify its derivative with
the sum of the outer and inner derivatives, we estimate the mixed increment using independent
sprinkling and the subcritical radius tail.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary547

variable {n L : ℕ} [NeZero n] {β b γ : ℝ≥0}

private def region (n L m : ℕ) := box ((n+1)*(L+1)*(m+1))

private def occurs (A : T n) : Set Ω :=
  {ω | (fun i => (A i : Set X)) ∈ cycleTuples n ω (cluster ω 0)}

-- Tuple measurability follows the indicator argument of MarkedCycleGeneratorWithRemainderAux.
private theorem meas_occurs (A : T n) : MeasurableSet (occurs A) := by
  have h (B : Finset X) : MeasurableSet {ω | (B : Set X) ∈ clusters ω} := by
    rw [show {ω | (B : Set X) ∈ clusters ω} = ⋃ x : X, {ω | cluster ω x = (B : Set X)} by
      ext; simp [clusters]]
    exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _
  rw [show occurs A = (⋂ i, {ω | (A i : Set X) ∈ clusters ω}) ∩
      ({_w : Ω | Function.Injective (fun i => (A i : Set X))} ∩
        {ω | cluster ω 0 = (A 0 : Set X)}) by ext; simp [occurs, cycleTuples, eq_comm]]
  exact (MeasurableSet.iInter fun i => h _).inter
    ((MeasurableSet.const _).inter (measurableSet_cluster_eq _ _))

private theorem link {A B : Finset X} (h : mergeRate L A B ≠ 0) :
    ∃ x ∈ A, ∃ y ∈ B, ‖y-x‖ ≤ L := by
  by_contra hn
  apply h
  refine tsum_eq_zero_iff.mpr fun x => tsum_eq_zero_iff.mpr fun y => ?_
  unfold interaction
  split_ifs with hz
  · apply False.elim
    refine hn ⟨x,x.2,y,y.2,(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
    rw [Int.norm_eq_abs]
    exact_mod_cast hz.2 i
  simp

private theorem rooted {ω : Ω} {A : Finset X} (h : (A : Set X) ∈ clusters ω)
    {x : X} (hx : x ∈ A) : cluster ω x = (A : Set X) := by
  obtain ⟨y,hy⟩ := h
  exact (cluster_eq_of_mem (show x ∈ cluster ω y by rw [hy]; exact hx)).trans hy

-- Induct along a nonzero path in the lower configuration. The upper cluster
-- through each chosen site remains inside the box, so the path is stable
-- if the two configurations agree on its internal bonds.
private theorem contained {m : ℕ} {ω η : Ω} (h : ω ∉ bad (region n L) m)
    (hle : η ≤ ω) {A : T n} (ha : η ∈ occurs A) (hw : pathWeight L A ≠ 0)
    (j : Fin n) : ∃ x ∈ region n L m, cluster η x = (A j : Set X) ∧
      cluster ω x ⊆ region n L m := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    let R := (L : ℝ) + m
    have hR : 0 ≤ R := by unfold R; positivity
    have big : ((n+1 : ℕ) : ℝ) * R ≤ (↑((n+1+1)*(L+1)*(m+1) : ℕ) : ℝ) := by
      unfold R
      push_cast
      rw [mul_assoc]
      gcongr <;> nlinarith
    have small (i : Fin (n+1)) : ((i.val : ℝ) + 1)*R ≤ (↑((n+1+1)*(L+1)*(m+1) : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt : (i.val : ℝ)+1 ≤ ↑(n+1 : ℕ)) hR).trans big
    have in_box (i : Fin (n+1)) (x : X) (hx : ‖x‖ ≤ i.val * R) :
        x ∈ region (n+1) L m := mem_box (hx.trans ((by linarith : (i.val : ℝ)*R ≤
          (i.val + 1 : ℝ)*R).trans (small i)))
    have first : ∃ x, ‖x‖ ≤ j.val * R ∧ cluster η x = (A j : Set X) := by
      induction j using Fin.induction with
      | zero => exact ⟨0, by simp, ha.2.2.symm⟩
      | succ i ih =>
        obtain ⟨x,hx,he⟩ := ih
        have hw' : mergeRate L (A i.castSucc) (A i.succ) ≠ 0 := by
          intro hz
          apply hw
          apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨?_,Finset.mem_univ i.castSucc⟩)
          · rw [show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
            exact hz
          · simp
        obtain ⟨a,ha',y,hy,hya⟩ := link hw'
        have hax := near h (in_box i.castSucc x hx) (cluster_mono hle _
          (show a ∈ cluster η x by rw [he]; exact ha'))
        refine ⟨y, ?_, rooted (ha.1 i.succ) hy⟩
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hx ⊢
        unfold R at hx ⊢
        nlinarith [norm_le_norm_sub_add a x, norm_le_norm_sub_add y a]
    obtain ⟨x,hx,he⟩ := first
    refine ⟨x, in_box j x hx, he, fun y hy => mem_box (le_trans ?_ (small j))⟩
    have hyx := near h (in_box j x hx) hy
    unfold R at hx ⊢
    nlinarith [norm_le_norm_sub_add y x, Nat.cast_nonneg (α := ℝ) L]

private noncomputable def obs (L : ℕ) (f : T n → ℂ) (ω : Ω) :=
  F16.pathSum L n f ω (cluster ω 0) / (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ)

private theorem sum_eq (L : ℕ) (f : T n → ℂ) (ω : Ω) :
    F16.pathSum L n f ω (cluster ω 0) =
      ∑' A : T n, (occurs A).indicator (fun _ => (pathWeight L A).toReal • f A) ω := by
  unfold F16.pathSum finLift
  split_ifs with hf
  · let g := fun A : T n => (pathWeight L A).toReal • f A
    have hset : {A : T n | (fun i => (A i : Set X)) ∈ cycleTuples n ω hf.toFinset} =
        {A | ω ∈ occurs A} := by simp [occurs]
    refine (tsum_subtype {A : T n | (fun i => (A i : Set X)) ∈ cycleTuples n ω hf.toFinset} g).trans ?_
    rw [hset]
    exact tsum_congr fun A => by simp [Set.indicator_apply, g]
  · symm
    refine Eq.trans ?_ (tsum_zero (α := ℂ) (β := T n) (L := .unconditional _))
    refine tsum_congr fun A => Set.indicator_of_notMem (fun ha => hf ?_) _
    rw [← (show ω ∈ occurs A from ha).2.2]
    exact Finset.finite_toSet _

private theorem obs_meas (L : ℕ) (f : T n → ℂ) : Measurable (obs L f) := by
  unfold obs
  simp_rw [sum_eq]
  refine Measurable.div (Measurable.tsum fun A => measurable_const.indicator (meas_occurs A)) ?_
  exact Complex.measurable_ofReal.comp
    ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).ennreal_toReal)

omit [NeZero n] in
private theorem root_inside {m : ℕ} {ω : Ω} (h : ω ∉ bad (region n L) m) :
    cluster ω 0 ⊆ region n L m := by
  intro y hy
  have hs := near h (show (0 : X) ∈ region n L m from mem_box (by rw [norm_zero]; positivity)) hy
  rw [sub_zero] at hs
  refine mem_box (hs.le.trans ?_)
  exact_mod_cast (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < (n+1)*(L+1)))

private theorem stable {m : ℕ} {ω η : Ω} (h : ω ∉ bad (region n L) m)
    (hle : η ≤ ω) (hag : Agree (region n L m) ω η) (f : T n → ℂ) :
    obs L f ω = obs L f η := by
  have he := cluster_same hle hag (root_inside h)
  unfold obs
  rw [sum_eq, sum_eq, he]
  congr 1
  refine tsum_congr fun A => ?_
  by_cases hw : pathWeight L A = 0
  · simp [hw, Set.indicator_apply]
  have ht : ω ∈ occurs A ↔ η ∈ occurs A := by
    constructor
    · intro ha
      refine ⟨fun j => ?_, ha.2.1, ha.2.2.trans he⟩
      obtain ⟨x,_,hx,hs⟩ := contained h le_rfl ha hw j
      exact ⟨x, (cluster_same hle hag hs).symm.trans hx⟩
    · intro ha
      refine ⟨fun j => ?_, ha.2.1, ha.2.2.trans he.symm⟩
      obtain ⟨x,_,hx,hs⟩ := contained h hle ha hw j
      exact ⟨x, (cluster_same hle hag hs).trans hx⟩
  simp only [Set.indicator_apply, ht]

private noncomputable def cand (n : ℕ) (ω : Ω) (S : Finset X) : Finset (T n) :=
  Fintype.piFinset (fun _ => S.image (fun x => if h : (cluster ω x).Finite then h.toFinset else ∅))

private theorem cand_card (n : ℕ) (ω : Ω) (S : Finset X) : (cand n ω S).card ≤ S.card ^ n := by
  simp only [cand, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left Finset.card_image_le _

private theorem sum_good {m : ℕ} {ω : Ω} (h : ω ∉ bad (region n L) m) (f : T n → ℂ) :
    F16.pathSum L n f ω (cluster ω 0) =
      ∑ A ∈ cand n ω (region n L m),
        (occurs A).indicator (fun _ => (pathWeight L A).toReal • f A) ω := by
  rw [sum_eq]
  apply tsum_eq_sum
  intro A hA
  by_cases hw : pathWeight L A = 0
  · simp [hw, Set.indicator_apply]
  refine Set.indicator_of_notMem (fun ha => hA ?_) _
  apply Fintype.mem_piFinset.mpr
  intro j
  obtain ⟨x,hx,he,_⟩ := contained h le_rfl ha hw j
  exact Finset.mem_image.mpr ⟨x, hx, by simp [he]⟩

private theorem weight_bound (hL : 1 ≤ L) {A : T n} {Q : ℝ} (hq : 1 ≤ Q)
    (ha : ∀ i, ((A i).card : ℝ) ≤ Q) : (pathWeight L A).toReal ≤ Q ^ n := by
  have hp := zero_le_one.trans hq
  have hw : pathWeight L A ≤ ENNReal.ofReal Q ^ n := by
    refine (Finset.prod_le_pow_card _ _ (ENNReal.ofReal Q) fun i _ => ?_).trans ?_
    · refine (merge_le hL _ _).trans ?_
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (ha _)
    · refine pow_le_pow_right₀ (by simpa using ENNReal.ofReal_le_ofReal hq) ?_
      simp
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hp] using
    ENNReal.toReal_mono (by finiteness) hw

private theorem obs_bound (hL : 1 ≤ L) {m : ℕ} {ω : Ω} (h : ω ∉ bad (region n L) m)
    {M Q : ℝ} (hm : 0 ≤ M) (hq : 1 ≤ Q) (hs : ((region n L m).card : ℝ) ≤ Q)
    {f g : T n → ℂ} (hf : ∀ A, ‖f A - g A‖ ≤ M * (A 0).card * (A (Fin.rev 0)).card) :
    ‖obs L f ω - obs L g ω‖ ≤ M * Q ^ (n+n+2) := by
  have hp := zero_le_one.trans hq
  have hfin := (region n L m).finite_toSet.subset (root_inside h)
  have hden : 1 ≤ ‖(((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ENNReal.toReal_natCast]
    exact_mod_cast Finset.card_pos.mpr
      (show hfin.toFinset.Nonempty from ⟨0, hfin.mem_toFinset.mpr Relation.ReflTransGen.refl⟩)
  unfold obs
  rw [← sub_div, norm_div, sum_good h, sum_good h, ← Finset.sum_sub_distrib]
  refine (div_le_self (norm_nonneg _) hden).trans ((norm_sum_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (Q^n * (M * Q * Q)) ?_).trans ?_
  · intro A _
    by_cases ha : ω ∈ occurs A
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha, ← smul_sub, norm_smul,
        Real.norm_of_nonneg ENNReal.toReal_nonneg]
      by_cases hw : pathWeight L A = 0
      · rw [hw, ENNReal.toReal_zero, zero_mul]; positivity
      have hc (j : Fin n) : ((A j).card : ℝ) ≤ Q := by
        obtain ⟨x,_,he,hx⟩ := contained h le_rfl ha hw j
        rw [he] at hx
        exact le_trans (by exact_mod_cast Finset.card_le_card (show A j ⊆ region n L m from hx)) hs
      refine mul_le_mul (weight_bound hL hq hc) ((hf A).trans ?_) (norm_nonneg _) (by positivity)
      gcongr <;> apply hc
    rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha, sub_self, norm_zero]
    positivity
  rw [nsmul_eq_mul]
  have hc : ((cand n ω (region n L m)).card : ℝ) ≤ Q ^ n :=
    le_trans (by exact_mod_cast cand_card n ω (region n L m)) (pow_le_pow_left₀ (by positivity) hs _)
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ Q^n * (M * Q * Q))).trans
    (le_of_eq (by rw [pow_add, pow_add]; ring))

private noncomputable def scale (n L : ℕ) : ℝ := ((4 * ((n+1)*(L+1)) + 1 : ℕ) : ℝ)^6

private theorem scale_one (n L : ℕ) : 1 ≤ scale n L :=
  one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 (4*((n+1)*(L+1))))

private theorem region_size (n L m : ℕ) :
    ((region n L m).card : ℝ) ≤ capacity (scale n L) m ∧
    ((region n L (m+1)).card : ℝ) ≤ capacity (scale n L) m := by
  suffices ∀ j ≤ m+1, ((region n L j).card : ℝ) ≤ capacity (scale n L) m from
    ⟨this m (by omega), this _ le_rfl⟩
  intro j hj
  rw [region, card_box, capacity, scale, ← mul_pow]
  exact_mod_cast Nat.pow_le_pow_left (show 2*((n+1)*(L+1)*(j+1))+1 ≤
      (4*((n+1)*(L+1))+1)*(2*m+1) by
    have := Nat.mul_le_mul_left ((n+1)*(L+1)) (show j+1 ≤ 4*m+2 by omega)
    nlinarith) 6

private theorem obs_local (hL : 1 ≤ L) {M : ℝ} (hm : 0 ≤ M)
    {f g : T n → ℂ} (hf : ∀ A, ‖f A - g A‖ ≤ M * (A 0).card * (A (Fin.rev 0)).card) :
    Local (scale n L) (n+n+2) M (fun ω => obs L f ω - obs L g ω) (region n L) := by
  refine ⟨(obs_meas _ _).sub (obs_meas _ _), ⟨0, mem_box (by rw [norm_zero]; positivity)⟩, region_size _ _,
    fun m _ h => obs_bound hL h hm (cap_one (scale_one n L) m) (region_size n L m).2 hf, ?_⟩
  intro m ω h η hle hag
  rw [stable h hle hag f, stable h hle hag g]

private noncomputable def ends (L n : ℕ) [NeZero n] (k : Wave) (b : ℝ≥0) (A : T n) :=
  phasedPathEndDeficit L b (A 0) (A (Fin.rev 0)) (pathUnion A) k

private noncomputable def mixed (L n : ℕ) [NeZero n] (k : Wave) (b a : ℝ≥0) :=
  rootBracketComplex L b (F16.pathSum L n (ends L n k a))

-- The exterior difference costs t³. Varying the law of the path costs
-- another t³, uniformly over the exterior kernel.
private theorem mixed_bound (hL : 1 ≤ L) (hg : (γ : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] (k : Wave) :
    ∃ C : ℝ, ∀ {β b : ℝ≥0}, β ≤ b → b ≤ γ → ∀ {t : ℝ}, 0 ≤ t → (b : ℝ)-β ≤ t^4 →
      ‖(mixed L n k b b - mixed L n k b β) -
        (mixed L n k β b - mixed L n k β β)‖ ≤ C * t^6 := by
  obtain ⟨K,_,hk⟩ := local_estimate hL hg (scale_one n L) (n+n+2)
  obtain ⟨D,hd,hend⟩ := end_estimate hL hg
  refine ⟨K*D, ?_⟩
  intro β b hβ hb t ht hδ
  have hi (a : ℝ≥0) (ha : a ≤ γ) :
      Integrable (obs L (ends L n k a)) (percolationMeasure L b) ∧
      Integrable (obs L (ends L n k a)) (percolationMeasure L β) := by
    have h : Local (scale n L) (n+n+2) D (obs L (ends L n k a)) (region n L) := by
      have he : (fun ω => obs L (ends L n k a) ω - obs L (fun _ : T n => 0) ω) =
          obs L (ends L n k a) := by
        funext ω
        simp [obs, sum_eq]
      rw [← he]
      apply obs_local hL hd
      intro A
      rw [sub_zero]
      exact (hend (le_refl a) ha ht ((sub_self _).le.trans (by positivity)) k _ _ _).1
    exact ⟨(hk hβ hb ht hδ hd h).1, (hk hβ hb ht hδ hd h).2.1⟩
  have hm : 0 ≤ D * t^3 := by positivity
  have hl := obs_local (n := n) (f := ends L n k b) (g := ends L n k β) hL hm
    (fun A => (hend hβ hb ht hδ k _ _ _).2)
  have h := (hk hβ hb ht hδ hm hl).2.2.2
  obtain ⟨hb1,hb2⟩ := hi b hb
  obtain ⟨ha1,ha2⟩ := hi β (hβ.trans hb)
  rw [integral_sub hb1 ha1, integral_sub hb2 ha2] at h
  exact h.trans (le_of_eq (by ring))

-- Differentiability on the diagonal lets us identify the derivative using
-- only positive increments t⁴. This includes the endpoint of the half-line.
private theorem diagonal {a r : ℝ} (ha : 0 ≤ a) (hr : a < r) {C : ℝ}
    {F G H : ℝ → ℂ} {x y : ℂ}
    (hf : DifferentiableWithinAt ℝ F (Ici 0) a)
    (hg : HasDerivWithinAt G x (Ici 0) a)
    (hh : HasDerivWithinAt H y (Ici 0) a)
    (he : ∀ t : ℝ, 0 < t → a+t^4 ≤ r →
      ‖(F (a+t^4) - G (a+t^4) - H (a+t^4)) - (F a - G a - H a)‖ ≤ C*t^6) :
    HasDerivWithinAt F (x+y) (Ici 0) a := by
  let u := fun t : ℝ => a+t^4
  have hu : Tendsto u (𝓝[>] 0) (𝓝 a) := by
    simpa [u] using (tendsto_const_nhds (x := a)).add
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).pow 4)
  have hu' : Tendsto u (𝓝[>] 0) (𝓝[Ici 0 \ {a}] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hu, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h : a < u t := lt_add_of_pos_right a (by positivity)
    exact ⟨ha.trans h.le, h.ne'⟩
  have hd := hf.hasDerivWithinAt
  have hd' := (hasDerivWithinAt_iff_tendsto_slope.mp ((hd.sub hg).sub hh)).comp hu'
  have hlim : Tendsto (fun t : ℝ => C*t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).pow 2)
  have hn : ‖derivWithin F (Ici 0) a - x - y‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto hd'.norm hlim ?_
    filter_upwards [self_mem_nhdsWithin, hu.eventually (Iio_mem_nhds hr)]
      with t (ht : 0 < t) (ht' : u t < r)
    simp only [Function.comp_apply, slope_def_module, norm_smul, Pi.sub_apply, u,
      add_sub_cancel_left, norm_inv, Real.norm_of_nonneg (by positivity : 0 ≤ t^4)]
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (he t ht ht'.le).trans (le_of_eq (by ring))
  rw [show x+y = derivWithin F (Ici 0) a by
    have := norm_le_zero_iff.mp hn
    linear_combination -this]
  exact hd

private theorem combine (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] (k : Wave)
    (hd : DifferentiableWithinAt ℝ (fun b : ℝ => phasedPathDeficit L b.toNNReal n k)
      (Ici 0) (β : ℝ))
    {a c d e r s : ℂ}
    (ho : HasDerivWithinAt (fun b : ℝ => mixed L n k b.toNNReal β)
      ((n : ℂ)*a - c + d) (Ici 0) (β : ℝ))
    (hi : HasDerivWithinAt (fun b : ℝ => mixed L n k β b.toNNReal)
      (e + 2*a + r + s) (Ici 0) (β : ℝ)) :
    HasDerivWithinAt (fun b : ℝ => phasedPathDeficit L b.toNNReal n k)
      (r + ((n : ℂ)+2)*a + e + s - c + d) (Ici 0) (β : ℝ) := by
  obtain ⟨γ,hg,hg'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  have hr : (β : ℝ) < γ := ENNReal.coe_lt_coe.mp hg
  obtain ⟨C,hC⟩ := mixed_bound hL hg' n k
  rw [show r + ((n : ℂ)+2)*a + e + s - c + d =
    ((n : ℂ)*a - c + d) + (e + 2*a + r + s) by ring]
  refine diagonal (C := C) β.coe_nonneg hr hd ho hi ?_
  intro t ht ht'
  let b := ((β : ℝ)+t^4).toNNReal
  have he : (b : ℝ) = (β : ℝ)+t^4 := Real.coe_toNNReal _ (by positivity)
  have hl : β ≤ b := by
    change (β : ℝ) ≤ ↑b
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  have hb : b ≤ γ := Real.toNNReal_le_iff_le_coe.mpr ht'
  have h := hC hl hb ht.le (by rw [he, add_sub_cancel_left])
  rw [Real.toNNReal_coe]
  change ‖(mixed L n k b b - mixed L n k b β - mixed L n k β b) -
    (mixed L n k β β - mixed L n k β β - mixed L n k β β)‖ ≤ _
  convert h using 2
  abel

end Auxiliary547

set_option linter.unusedVariables false in
/-- The intensity derivative is taken within the nonnegative intensities. Exterior roots are summed
off the path. The real marked family uses the two directed scalar residuals at frequency zero and
includes both marked terms. The paper uses one-based indices along the path and zero-based indices
on cycles. -/
theorem exact_positive_deficit_path_hierarchy_of_inputs
    (h_phased_deficit_path_outer_derivative : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (_inst : NeZero n) (k : EuclideanSpace ℝ (Fin 6)),
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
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
    let outer (b : ℝ) :=
      rootBracketComplex L b.toNNReal (F16.pathSum L n (fun A => F A (pathUnion A) k))
    integH (Ch k) ∧ integH (DD k) ∧
    HasDerivWithinAt outer ((n : ℂ) * phasedPathDeficit L β (n + 1) k -
      brH (Ch k) + brH (DD k)) (Ici 0) (β : ℝ))
    (h_phased_deficit_path_inner_derivative : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (_inst : NeZero n) (k : EuclideanSpace ℝ (Fin 6)),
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
    let branchH (f : (Fin n → Finset Site) → ℂ) := F16.pathSum L n f
    let brH (f : (Fin n → Finset Site) → ℂ) := rootBracketComplex L β (branchH f)
    let integH (f : (Fin n → Finset Site) → ℂ) :=
      Integrable (fun ω => branchH f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let inner (b : ℝ) := rootBracketComplex L β (F16.pathSum L n (fun A =>
      phasedPathEndDeficit L b.toNNReal (A 0) (A (Fin.rev 0)) (pathUnion A) k))
    integH (Res k) ∧
    HasDerivWithinAt inner
      (phasedCycleSum L β (n + 2) 1 k + 2 * phasedPathDeficit L β (n + 1) k +
        (2 * gx : ℝ) * markRayleigh L β (θ k) * phasedPathDeficit L β n k +
        brH (Res k)) (Ici 0) (β : ℝ))
    (h_volume_marked_deficit_path_derivatives : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (_inst : NeZero n),
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let chordRates (A : Fin n → Finset Site) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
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
    (h_deficit_path_generator_compact_subcritical_exhaustion : ∀ (L : ℕ) (hL : 1 ≤ L) (bMax : ℝ≥0) (hMax : (bMax : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (_inst : NeZero n) (i : Fin n) (k : EuclideanSpace ℝ (Fin 6)),
    let Site := Fin 6 → ℤ
    let box (N : ℕ) := Finset.Icc (fun _ : Fin 6 => -(N : ℤ)) (fun _ => (N : ℤ))
    let restrict (S : Finset Site) (ω : Bond → Bool) :=
      fun e : Bond => if ∀ x ∈ e.val, x ∈ S then ω e else false
    let K (S : Finset Site) (ω : Bond → Bool) (u : Site) : Set Site :=
      {x | u ∈ S ∧ x ∈ cluster (restrict S ω) u}
    let moment (p : ℕ+) (S : Finset Site) (b : ℝ) (u : Site) :=
      (∫⁻ ω, ((K S ω u).encard : ℝ≥0∞) ^ (p : ℕ) ∂percolationMeasure L b.toNNReal).toReal
    let deficit (p : ℕ+) (S : Finset Site) (b : ℝ) (u v : Site) :=
      moment 1 S b u * moment p S b v -
        (∫⁻ ω in {ω | K S ω u ≠ K S ω v},
          ((K S ω u).encard : ℝ≥0∞) * ((K S ω v).encard : ℝ≥0∞) ^ (p : ℕ)
            ∂percolationMeasure L b.toNNReal).toReal
    let phased (S : Finset Site) (b : ℝ) (u v : Site) :=
      let μ := percolationMeasure L b.toNNReal
      ∑ z ∈ S, ∑ y ∈ S, F16.latticePhase k (y - z) *
        ((μ {ω | z ∈ K S ω u} * μ {ω | y ∈ K S ω v}).toReal -
          (μ {ω | z ∈ K S ω u ∧ y ∈ K S ω v ∧ v ∉ K S ω u}).toReal : ℝ)
    let bracket {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (S : Finset Site) (b : ℝ) (f : (Fin n → Finset Site) → E) :=
      (S.card : ℝ)⁻¹ • ∑ x ∈ S,
        ∫ ω, (((K S ω x).encard : ℝ≥0∞).toReal)⁻¹ •
          ∑' A : {A : Fin n → Finset Site //
              (fun j => (A j : Set Site)) ∈ cycleTuples n (restrict S ω) (K S ω x) ∧
              ∀ j, A j ⊆ S},
            (pathWeight L A.val).toReal • f A.val ∂percolationMeasure L b.toNNReal
    let volumeTerm (m : ℕ+) (S : Finset Site) (b : ℝ) (A : Fin n → Finset Site) :=
      let D := S \ pathUnion A
      ∑ u ∈ D, ∑ v ∈ D, attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v *
        deficit m D b u v
    let H (N : ℕ) (b : ℝ) := bracket (box N) b (fun A =>
      let D := box N \ pathUnion A
      ∑ u ∈ D, ∑ v ∈ D, (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v : ℝ) *
        phased D b u v)
    let A (N : ℕ) (b : ℝ) := bracket (box N) b (fun a => ((a i).card : ℝ) * volumeTerm 1 (box N) b a)
    let K₂ (N : ℕ) (b : ℝ) := bracket (box N) b (volumeTerm 2 (box N) b)
    let converges {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (f : ℕ → ℝ → E) (g : ℝ → E) :=
      (∀ b ∈ Icc (0 : ℝ) (bMax : ℝ), DifferentiableWithinAt ℝ g (Ici 0) b ∧
        ∀ N, DifferentiableWithinAt ℝ (f N) (Ici 0) b) ∧
      TendstoUniformlyOn f g atTop (Icc (0 : ℝ) (bMax : ℝ)) ∧
      TendstoUniformlyOn (fun N b => derivWithin (f N) (Ici 0) b)
        (fun b => derivWithin g (Ici 0) b) atTop (Icc (0 : ℝ) (bMax : ℝ))
    converges H (fun b => phasedPathDeficit L b.toNNReal n k) ∧
    converges A (fun b => markedPathDeficit L b.toNNReal n i) ∧
    converges K₂ (fun b => secondMomentPathDeficit L b.toNNReal n))
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] :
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
        gx * ζ * (1 + vRate L β / 3) * pathDeficit L β n + br EK) (Ici 0) (β : ℝ) := by
  refine ⟨?_, h_volume_marked_deficit_path_derivatives L hL β hβ n inferInstance⟩
  intro k
  obtain ⟨hc, hd, ho⟩ := h_phased_deficit_path_outer_derivative L hL β hβ n inferInstance k
  obtain ⟨hr, hi⟩ := h_phased_deficit_path_inner_derivative L hL β hβ n inferInstance k
  have hdiff := ((h_deficit_path_generator_compact_subcritical_exhaustion
    L hL β hβ n inferInstance 0 k).1.1 (β : ℝ) ⟨β.coe_nonneg, le_rfl⟩).1
  exact ⟨hr, hc, hd, Auxiliary547.combine hL hβ n k hdiff ho hi⟩

end Z6
