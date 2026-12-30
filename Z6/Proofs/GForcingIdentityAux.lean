module
public import Mathlib
public import Z6.Proofs.MomentGenerator
import all Z6.Proofs.MomentGeneratorAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Bridge.Sharpness
import Z6.Evolution.GeneratorAux
import all Z6.Evolution.AttachmentNormalization
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Evolution.ContactoperatorSelfAdjointAux
/-!
# Two-root free-box derivative
We differentiate the product of the sizes of two distinct clusters at a fixed pair of sites.
Opening a bond either grows one cluster or removes the pair. The free-box transfer adapts the
single-root argument of Z6.Proofs.MomentGeneratorAux.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Classical
open scoped NNReal ENNReal Topology
namespace Z6.Auxiliary819
open Auxiliary2965 Auxiliary818
open PercLib.Probability.FiniteProfile
variable {V : Type*}

def value (R : V → V → Prop) (w : V → ℝ≥0∞) (x y : V) : ℝ≥0∞ :=
  if R x y then 0 else w x * w y

/-- With the loss flag set the bond joins the roots. Otherwise it adds a third cluster to x. -/
def term (d : Bool) (R : V → V → Prop) (w : V → ℝ≥0∞) (j : V → V → ℝ≥0∞)
    (x y a b : V) : ℝ≥0∞ :=
  if d then
    if ¬ R x y ∧ R x a ∧ R y b then j a b * w x * w y else 0
  else
    if ¬ R x y ∧ R x a ∧ ¬ R x b ∧ ¬ R y b then j a b * w b * w y else 0

abbrev rel (ω : Config) (x y : Site) := y ∈ cluster ω x
abbrev vol (ω : Config) (x : Site) := size (cluster ω x)
abbrev score (x y : Site) (ω : Config) := value (rel ω) (vol ω) x y
abbrev partRow (L : ℕ) (d : Bool) (x y : Site) (ω : Config) :=
  term d (rel ω) (vol ω) (rate L) x y
def total (L : ℕ) (d : Bool) (x y : Site) (ω : Config) :=
  ∑' a, ∑' b, partRow L d x y ω a b
def cutTotal (L : ℕ) (d : Bool) (x y : Site) (S : Finset Site) (ω : Config) :=
  ∑ a : S, ∑ b : S, partRow L d x y (Auxiliary818.window S ω) a b

section Finite
variable [Fintype V]
abbrev card (π : Setoid V) (x : V) : ℝ≥0∞ := (Auxiliary27.classFinset π x).card
abbrev test (x y : V) (π : Setoid V) := (value π.r (card π) x y).toReal
abbrev T (J : Sym2 V → ℝ) (d : Bool) (x y : V) (π : Setoid V) :=
  term d π.r (card π) (fun a b => ENNReal.ofReal (J s(a,b))) x y
def delta (J : Sym2 V → ℝ) (x y : V) (π : Setoid V) (a b : V) :=
  (T J false x y π a b).toReal + (T J false y x π a b).toReal -
    (T J true x y π a b).toReal

private theorem changeCard (π : Setoid V) (a b x : V) :
    (card (Auxiliary27.merge π s(a,b)) x).toReal =
    (card π x).toReal + (if π x a ∧ ¬ π x b then (card π b).toReal else 0) +
      (if π x b ∧ ¬ π x a then (card π a).toReal else 0) := by
  have hd (u v : V) (huv : ¬ π u v) :
      Disjoint (Auxiliary27.classFinset π u) (Auxiliary27.classFinset π v) := by
    rw [Finset.disjoint_left]
    exact fun _ h k => huv (π.iseqv.trans ((Auxiliary27.mem_classFinset _ _ _).1 h)
      (π.iseqv.symm ((Auxiliary27.mem_classFinset _ _ _).1 k)))
  simp only [card, ENNReal.toReal_natCast]
  by_cases ha : π x a <;> by_cases hb : π x b
  · rw [Auxiliary27.classFinset_merge_same π a b x (π.iseqv.trans (π.iseqv.symm ha) hb)]
    simp [ha, hb]
  · rw [Auxiliary27.classFinset_merge_left π a b x ha, Finset.card_union_of_disjoint
      (hd a b fun h => hb (π.iseqv.trans ha h)), (Auxiliary27.classFinset_eq_iff π x a).2 ha]
    simp [ha, hb]
  · rw [Auxiliary27.classFinset_merge_right π a b x hb, Finset.card_union_of_disjoint
      (hd a b fun h => ha (π.iseqv.trans hb (π.iseqv.symm h))),
      (Auxiliary27.classFinset_eq_iff π x b).2 hb]
    simp [ha, hb, add_comm]
  · rw [Auxiliary27.classFinset_merge_other π a b x ha hb]
    simp [ha, hb]

private theorem changeTest (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (x y : V) (π : Setoid V) (a b : V) :
    J s(a,b) * (test x y (Auxiliary27.merge π s(a,b)) - test x y π) =
      delta J x y π a b + delta J x y π b a := by
  simp only [test, value, delta, T, term, Bool.false_eq_true, ↓reduceIte,
    apply_ite ENNReal.toReal, ENNReal.toReal_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hJ _),
    Auxiliary27.merge_iff, changeCard, Sym2.eq_swap (a := b) (b := a)]
  by_cases h : π x y
  · simp [h, π.iseqv.symm h]
  have hy : ¬ π y x := fun k => h (π.iseqv.symm k)
  have hn (z : V) (hz : π x z) : ¬ π y z := fun k => h (π.iseqv.trans hz (π.iseqv.symm k))
  by_cases ha : π x a <;> by_cases hb : π x b
  · simp [h, hy, ha, hb, hn a ha, hn b hb]
  · by_cases hb' : π y b <;> simp [h, hy, ha, hb, hn a ha, hb'] <;> ring
  · by_cases ha' : π y a <;> simp [h, hy, ha, hb, hn b hb, ha'] <;> ring
  · by_cases ha' : π y a <;> by_cases hb' : π y b <;>
      simp [h, hy, ha, hb, ha', hb'] <;> ring

private theorem opening [LinearOrder V] (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (x y : V) (η : Auxiliary27.Bond V → Bool) :
    (∑ e : Auxiliary27.Bond V, J e.1 * (test x y (Auxiliary27.components (force e true η)) -
      test x y (Auxiliary27.components η))) = ∑ a, ∑ b, delta J x y (Auxiliary27.components η) a b := by
  let π := Auxiliary27.components η
  let G (e : Sym2 V) := J e * (test x y (Auxiliary27.merge π e) - test x y π)
  simp only [Auxiliary27.components_force]
  have hsum : (∑ e : Auxiliary27.Bond V, G e.1) =
      ∑ e ∈ (Finset.univ : Finset V).sym2 with ¬ e.IsDiag, G e := by
    rw [← Finset.sum_subtype]
    intro e
    simp
  change (∑ e : Auxiliary27.Bond V, G e.1) = ∑ a, ∑ b, delta J x y π a b
  rw [hsum, ← Auxiliary27.half_offDiag_eq_sym2]
  have hsplit : (∑ p ∈ (Finset.univ : Finset V).offDiag, G s(p.1, p.2)) =
      ∑ a, ∑ b, G s(a,b) := by
    have heq : (Finset.univ : Finset V).offDiag =
        ((Finset.univ : Finset V) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2) := by
      ext p; simp
    rw [heq, Finset.sum_filter, ← Finset.sum_product (f := fun p : V × V => G s(p.1,p.2))]
    refine Finset.sum_congr rfl ?_
    rintro ⟨a,b⟩ _
    by_cases h : a = b
    · subst b
      have he : Auxiliary27.merge π s(a,a) = π :=
        le_antisymm ((Auxiliary27.merge_le_iff π π _ _).mpr ⟨le_rfl, π.iseqv.refl _⟩) le_sup_left
      simp [G, he]
    · simp [h]
  rw [hsplit]
  simp_rw [show ∀ a b, G s(a,b) = delta J x y π a b + delta J x y π b a from
    changeTest J hJ x y π, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => delta J x y π b a)]
  ring

def finMean [DecidableEq V] (J : Sym2 V → ℝ) (F : Setoid V → ℝ) (t : ℝ) :=
  ∑ η, finiteWeight J t η * F (Auxiliary27.components η)
def sumT (J : Sym2 V → ℝ) (d : Bool) (x y : V) (π : Setoid V) :=
  ∑ a, ∑ b, (T J d x y π a b).toReal

private theorem finDeriv [LinearOrder V] (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (x y : V) (t : ℝ) :
    HasDerivAt (finMean J (test x y))
      (finMean J (sumT J false x y) t + finMean J (sumT J false y x) t -
        finMean J (sumT J true x y) t) t := by
  have h (F : Setoid V → ℝ) (u : ℝ) : finMean J F u =
      expectation (fun e : Auxiliary27.Bond V => 1 - Real.exp (-u * J e.1)) (F ∘ Auxiliary27.components) := by
    unfold finMean expectation
    refine Finset.sum_congr (by ext; simp) fun η _ => ?_
    rw [mul_comm]
    simp [weight, finiteWeight, neg_mul]
  have hd := Auxiliary27.expectation_opening_deriv (fun e : Auxiliary27.Bond V => J e.1) t
    (test x y ∘ Auxiliary27.components)
  simp only [Function.comp_apply, opening J hJ x y] at hd
  rw [show finMean J (test x y) = _ from funext (h _)]
  apply hd.congr_deriv
  rw [h, h, h]
  simp only [expectation, Function.comp_apply, delta, sumT, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sub_mul, add_mul]

private theorem finCont [DecidableEq V] (J : Sym2 V → ℝ) (F : Setoid V → ℝ) :
    Continuous (finMean J F) := by
  apply continuous_finsetSum
  intro η _
  apply Continuous.mul _ continuous_const
  unfold finiteWeight
  apply continuous_finsetProd
  intro e _
  split_ifs <;> fun_prop
end Finite

def avg (L : ℕ) (F : Config → ℝ≥0∞) (t : ℝ) :=
  (∫⁻ ω, F ω ∂percolationMeasure L t.toNNReal).toReal

variable (L : ℕ) (S : Finset Site)
private theorem rel_box (ω : Config) (x y : S) :
    rel (Auxiliary818.window S ω) x y ↔
      Auxiliary27.components (fun e => ω (Auxiliary818.liftBond (Equiv.refl S) e)) x y := by
  unfold rel
  have h := Auxiliary818.cluster_window_image (Equiv.refl S) ω x
  simp only [Equiv.refl_apply] at h
  rw [h]
  exact (show Function.Injective (fun v : S => ((Equiv.refl S) v : Site)) from
    Subtype.val_injective).mem_set_image

private theorem score_box [DecidableEq S] (x y : S) (t : ℝ) :
    avg L (score x y ∘ Auxiliary818.window S) t =
      finMean (restrictedRate L (Equiv.refl S)) (test x y) t.toNNReal := by
  let F (η : Auxiliary27.Bond S → Bool) := value (Auxiliary27.components η).r (card (Auxiliary27.components η)) x y
  have he : score x y ∘ Auxiliary818.window S = fun ω => F (fun e => ω (Auxiliary818.liftBond (Equiv.refl S) e)) := by
    funext ω
    simp only [Function.comp_apply, score, value, rel_box, vol, F]
    split_ifs
    · rfl
    · exact congrArg₂ (· * ·) (Auxiliary818.size_window (Equiv.refl S) ω x) (Auxiliary818.size_window (Equiv.refl S) ω y)
  rw [he]
  exact Auxiliary818.finite_integral L S _ _ F (fun η => by unfold F value; split_ifs <;> simp [card, ENNReal.mul_ne_top])

private theorem total_box [DecidableEq S] (d : Bool) (x y : S) (t : ℝ) :
    avg L (cutTotal L d x y S) t =
      finMean (restrictedRate L (Equiv.refl S)) (sumT (restrictedRate L (Equiv.refl S)) d x y)
        t.toNNReal := by
  let J := restrictedRate L (Equiv.refl S)
  let F (η : Auxiliary27.Bond S → Bool) := ∑ a, ∑ b, T J d x y (Auxiliary27.components η) a b
  have ht (η : Auxiliary27.Bond S → Bool) (a b : S) : T J d x y (Auxiliary27.components η) a b ≠ ⊤ := by
    unfold T term
    split_ifs <;> simp [card, ENNReal.mul_ne_top]
  have he : cutTotal L d x y S = fun ω => F (fun e => ω (Auxiliary818.liftBond (Equiv.refl S) e)) := by
    funext ω
    unfold cutTotal F
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hv (v : S) : vol (Auxiliary818.window S ω) v =
        card (Auxiliary27.components (fun e => ω (Auxiliary818.liftBond (Equiv.refl S) e))) v :=
      Auxiliary818.size_window (Equiv.refl S) ω v
    simp only [partRow, term, rel_box, hv, T]
    have hj : J s(a,b) = interaction L ((b : Site) - a) := by
      unfold J
      rw [restrictedRate, Sym2.map_mk, Bridge.coe_boxKernel_mk]
      rfl
    simp only [hj, rate]
  have hn (η) : F η ≠ ⊤ := by simp [F, ht]
  rw [he, avg, Auxiliary818.finite_integral L S (Equiv.refl S) _ F hn]
  refine Finset.sum_congr rfl fun η _ => ?_
  unfold F
  rw [ENNReal.toReal_sum (by simp [ht])]
  simp_rw [ENNReal.toReal_sum (fun b _ => ht η _ b)]
  rfl

def cutDeriv (x y : Site) :=
  avg L (cutTotal L false x y S) + avg L (cutTotal L false y x S) - avg L (cutTotal L true x y S)

private theorem finite_step {x y : Site} (hx : x ∈ S) (hy : y ∈ S) :
    Continuous (cutDeriv L S x y) ∧ ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (avg L (score x y ∘ Auxiliary818.window S)) (cutDeriv L S x y t) (Ici 0) t := by
  let order : LinearOrder S := LinearOrder.lift' (Fintype.equivFin S) (Fintype.equivFin S).injective
  let : DecidableEq S := order.toDecidableEq
  let J := restrictedRate L (Equiv.refl S)
  let X : S := ⟨x,hx⟩
  let Y : S := ⟨y,hy⟩
  have hc (d : Bool) (u v : S) : Continuous (avg L (cutTotal L d u v S)) := by
    rw [show avg L (cutTotal L d u v S) = _ from funext (total_box L S d u v)]
    exact (finCont J _).comp continuous_real_toNNReal.subtype_val
  refine ⟨((hc false X Y).add (hc false Y X)).sub (hc true X Y), fun t ht => ?_⟩
  have hd := finDeriv J (fun _ => NNReal.coe_nonneg _) X Y t
  apply (hd.hasDerivWithinAt.congr_deriv ?_).congr_of_mem _ ht
  · symm
    change avg L (cutTotal L false X Y S) t + avg L (cutTotal L false Y X S) t -
      avg L (cutTotal L true X Y S) t = _
    rw [total_box, total_box, total_box, Real.coe_toNNReal t ht]
  · intro u hu
    exact (score_box L S X Y u).trans (by rw [Real.coe_toNNReal u hu])

variable (x y : Site)

theorem measurable_score : Measurable (score x y) :=
  measurable_const.ite (measurable_mem x y) ((measurable_size x).mul (measurable_size y))
theorem measurable_total (d : Bool) : Measurable (total L d x y) := by
  refine Measurable.tsum fun a => Measurable.tsum fun b => ?_
  cases d <;> simp only [partRow, term, Bool.false_eq_true, ↓reduceIte]
  · exact ((measurable_const.mul (measurable_size b)).mul (measurable_size y)).ite
      ((measurable_mem x y).compl.inter ((measurable_mem x a).inter
      ((measurable_mem x b).compl.inter (measurable_mem y b).compl))) measurable_const
  · exact ((measurable_const.mul (measurable_size x)).mul (measurable_size y)).ite
      ((measurable_mem x y).compl.inter ((measurable_mem x a).inter
      (measurable_mem y b))) measurable_const

/-- The two terms control the new cluster and the second marked cluster respectively. -/
private def envelope (ω : Config) :=
  (∑' a, ∑' b, if a ∈ cluster ω x then rate L a b * (vol ω x + vol ω b)^2 else 0) +
    (vol ω x + vol ω y)^3

private theorem meas_env : Measurable (envelope L x y) :=
  (Measurable.tsum fun a => Measurable.tsum fun b =>
    (measurable_const.mul (((measurable_size x).add (measurable_size b)).pow_const 2)).ite
      (measurable_mem x a) measurable_const).add
    (((measurable_size x).add (measurable_size y)).pow_const 3)

private theorem vol_mono : Monotone (fun ω => vol ω x) :=
  fun _ _ h => ENat.toENNReal_le.2 (Set.encard_le_encard (cluster_mono h x))

private theorem mono_env : Monotone (envelope L x y) := by
  intro ω η h
  have hv (z) : vol ω z ≤ vol η z := vol_mono z h
  apply add_le_add
  · refine tsum_le_tsum fun a => tsum_le_tsum fun b => ?_
    by_cases ha : a ∈ cluster ω x
    · rw [ite_eq_left ha, ite_eq_left (cluster_mono h x ha)]
      gcongr <;> exact hv _
    · rw [ite_eq_right ha]; exact bot_le
  · gcongr <;> exact hv _

private theorem sum_pow_fin (p : ℕ) {β : ℝ≥0} (hp : volumeMoment L β p < ⊤) :
    (∫⁻ ω, (vol ω x + vol ω y)^p ∂percolationMeasure L β) < ⊤ := by
  apply lt_of_le_of_lt (lintegral_mono fun _ => pow_add_le _ _ _)
  unfold vol
  have hm : Measurable (fun ω => size (cluster ω x)^p + size (cluster ω y)^p) :=
    ((measurable_size x).pow_const p).add ((measurable_size y).pow_const p)
  rw [lintegral_const_mul _ hm,
    lintegral_add_left ((measurable_size x).pow_const p), lintegral_size_pow, lintegral_size_pow]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp))
    (ENNReal.add_lt_top.2 ⟨hp, hp⟩)

private theorem env_fin (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, envelope L x y ω ∂percolationMeasure L β) < ⊤ := by
  unfold envelope vol
  have hm : Measurable (fun ω => (size (cluster ω x) + size (cluster ω y))^3) :=
    ((measurable_size x).add (measurable_size y)).pow_const 3
  rw [lintegral_add_right _ hm]
  refine ENNReal.add_lt_top.2 ⟨?_, sum_pow_fin L x y 3 (volumeMoment_lt_top hb 3)⟩
  have hm2 : Measurable (fun ω => ∑' a, ∑' b, if a ∈ cluster ω x then
      rate L a b * (size (cluster ω x) + size (cluster ω b))^2 else 0) :=
    (Measurable.tsum fun a => Measurable.tsum fun b =>
      (measurable_const.mul (((measurable_size x).add (measurable_size b)).pow_const 2)).ite
        (measurable_mem x a) measurable_const)
  rw [← (measurePreserving_shiftConfig L β x).lintegral_comp hm2]
  apply lt_of_eq_of_lt _ (lintegral_env_lt_top hL 2 hb)
  refine lintegral_congr fun ω => ?_
  rw [← (Equiv.addRight x).tsum_eq]
  refine tsum_congr fun a => ?_
  rw [← (Equiv.addRight x).tsum_eq]
  refine tsum_congr fun b => ?_
  have hm := add_mem_cluster_shiftConfig_iff x ω 0 a
  have hv := size_shift ω 0 x
  rw [zero_add] at hm hv
  simp [env, hm, hv, size_shift, rate, add_sub_add_right_eq_sub]

private theorem total_le (hL : 1 ≤ L) (d : Bool) (ω : Config) :
    total L d x y ω ≤ envelope L x y ω := by
  have bound (u v w : ℝ≥0∞) (hu : u ≤ w) : u * v ≤ w ^ 2 + v ^ 2 := by
    rcases le_total v w with h | h
    · exact (mul_le_mul' hu h).trans (by rw [sq]; exact le_self_add)
    · exact (mul_le_mul' (hu.trans h) le_rfl).trans (by rw [← sq]; exact le_add_self)
  let g (a b : Site) := if a ∈ cluster ω x then rate L a b * vol ω y ^ 2 else 0
  have hg : (∑' a, ∑' b, g a b) ≤ (vol ω x + vol ω y) ^ 3 := by
    have e (a : Site) : (∑' b, g a b) =
        (cluster ω x).indicator (fun _ => vol ω y ^ 2) a := by
      by_cases ha : a ∈ cluster ω x <;> simp [g, ha, ENNReal.tsum_mul_right, rate_row L a hL]
    simp_rw [e]
    rw [← tsum_subtype, ENNReal.tsum_set_const, pow_succ' _ 2]
    exact mul_le_mul' le_self_add (pow_le_pow_left' le_add_self _)
  refine le_trans ?_ (add_le_add le_rfl hg)
  unfold total
  simp_rw [← tsum_add]
  refine tsum_le_tsum fun a => tsum_le_tsum fun b => ?_
  unfold partRow term g rel
  split_ifs with hd h ha hb
  all_goals try first | exact bot_le | tauto
  all_goals
    rw [← mul_add, mul_assoc]
    exact mul_le_mul_right (bound _ _ _ (by first | exact le_self_add | exact le_add_self)) _

theorem total_fin (hL : 1 ≤ L) (d : Bool) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, total L d x y ω ∂percolationMeasure L β) < ⊤ :=
  (lintegral_mono (total_le L x y hL d)).trans_lt (env_fin L x y hL hb)

private theorem cut_le (hL : 1 ≤ L) (d : Bool) (ω : Config) :
    cutTotal L d x y S ω ≤ envelope L x y ω := by
  apply le_trans _ ((total_le L x y hL d (Auxiliary818.window S ω)).trans
    (mono_env L x y (Auxiliary818.window_le S ω)))
  unfold cutTotal total
  simp only [Finset.sum_coe_sort]
  rw [Finset.sum_coe_sort S (fun a => ∑ b ∈ S, partRow L d x y (Auxiliary818.window S ω) a b)]
  exact le_trans (Finset.sum_le_sum (fun _ _ => sum_le_tsum S)) (sum_le_tsum S)

/-- Both marked clusters and every possible third cluster fit in the free box. -/
private def inside (ω : Config) : Prop :=
  cluster ω x ⊆ (S : Set Site) ∧ cluster ω y ⊆ (S : Set Site) ∧
    ∀ a b, a ∈ cluster ω x → rate L a b ≠ 0 → cluster ω b ⊆ (S : Set Site)

private theorem meas_inside : MeasurableSet {ω | inside L S x y ω} := by
  simp only [inside, Set.ofPred_and]
  refine (Auxiliary818.measurable_inside S x).inter ((Auxiliary818.measurable_inside S y).inter ?_)
  apply measurableSet_setOfPred.2
  apply Measurable.forall
  intro a
  apply Measurable.forall
  intro b
  exact (show Measurable (fun ω : Config => a ∈ cluster ω x) from (measurable_mem x a).mem).imp
    (measurable_const.imp (show Measurable (fun ω : Config => cluster ω b ⊆ (S : Set Site))
      from (Auxiliary818.measurable_inside S b).mem))

private theorem eventually_inside (ω : Config) (hω : ∀ z, (cluster ω z).Finite) :
    ∀ᶠ n : ℕ in atTop, inside L (boxSites n) x y ω := by
  obtain ⟨R, hR⟩ := (eventually_subset_boxSites (hω x)).exists
  have hnear : ∀ᶠ n : ℕ in atTop, ∀ b ∈ boxSites (R + L), cluster ω b ⊆ (boxSites n : Set Site) :=
    (boxSites (R + L)).eventually_all.2 fun b _ => eventually_subset_boxSites (hω b)
  filter_upwards [eventually_subset_boxSites (hω x), eventually_subset_boxSites (hω y), hnear]
    with n hx hy hn
  refine ⟨hx,hy,fun a b ha hab => hn b ?_⟩
  have hd : ∀ i, |(b - a) i| ≤ (L : ℤ) := by
    by_contra h
    exact hab (by rw [rate, interaction, ite_eq_right (fun k => h k.2), ENNReal.ofReal_zero])
  rw [mem_boxSites]
  intro i
  have hc := (mem_boxSites R a).1 (hR ha) i
  have he := hd i
  simp only [Pi.sub_apply] at he
  rw [abs_le] at hc he ⊢
  push_cast
  constructor <;> linarith

private theorem cut_eq (d : Bool) (ω : Config) (h : inside L S x y ω) :
    cutTotal L d x y S ω = total L d x y ω := by
  have hx := Auxiliary818.cluster_window_eq S ω x h.1
  have hy := Auxiliary818.cluster_window_eq S ω y h.2.1
  have e (a b : Site) : partRow L d x y (Auxiliary818.window S ω) a b =
      partRow L d x y ω a b ∧ (a ∉ S ∨ b ∉ S → partRow L d x y ω a b = 0) := by
    by_cases ha : a ∈ cluster ω x
    · by_cases hr : rate L a b = 0
      · simp [partRow, term, rel, vol, hx, hy, hr]
      have hb := h.2.2 a b ha hr
      have h₁ : a ∈ S := h.1 ha
      have h₂ : b ∈ S := hb (mem_cluster_self ω b)
      simp [partRow, term, rel, vol, hx, hy, Auxiliary818.cluster_window_eq S ω b hb, h₁, h₂]
    · simp [partRow, term, rel, hx, ha]
  unfold cutTotal total
  simp only [Finset.sum_coe_sort, (e _ _).1]
  rw [Finset.sum_coe_sort S (fun a => ∑ b ∈ S, partRow L d x y ω a b),
    tsum_eq_sum (s := S) (fun a ha => by simp_rw [show ∀ b, partRow L d x y ω a b = 0 from fun b => (e a b).2 (.inl ha), tsum_zero])]
  exact Finset.sum_congr rfl fun a _ => (tsum_eq_sum fun b hb => (e a b).2 (.inr hb)).symm

private def tail (ω : Config) :=
  if inside L S x y ω then 0 else envelope L x y ω

private theorem meas_tail : Measurable (tail L S x y) :=
  measurable_const.ite (meas_inside L S x y) (meas_env L x y)
private theorem tail_le (ω : Config) : tail L S x y ω ≤ envelope L x y ω := by
  unfold tail; split_ifs <;> simp
private theorem mono_tail : Monotone (tail L S x y) := by
  intro ω η h
  by_cases he : inside L S x y η
  · have hw : inside L S x y ω := ⟨(cluster_mono h x).trans he.1,
      (cluster_mono h y).trans he.2.1, fun a b ha hr =>
      (cluster_mono h b).trans (he.2.2 a b (cluster_mono h x ha) hr)⟩
    simp [tail, hw, he]
  · conv_rhs => rw [tail, ite_eq_right he]
    exact (tail_le L S x y ω).trans (mono_env L x y h)

private theorem tail_limit (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    Tendsto (fun n => ∫⁻ ω, tail L (boxSites n) x y ω ∂percolationMeasure L b) atTop (𝓝 0) := by
  rw [← lintegral_zero (μ := percolationMeasure L b)]
  apply tendsto_lintegral_filter_of_dominated_convergence (envelope L x y)
  · exact Eventually.of_forall fun _ => meas_tail _ _ _ _
  · exact Eventually.of_forall fun _ => ae_of_all _ (tail_le _ _ _ _)
  · exact (env_fin L x y hL hb).ne
  · filter_upwards [ae_finite_clusters hb] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_inside L x y ω hω] with n hn
    simp [tail, hn]

private theorem uniform_total (hL : 1 ≤ L) (d : Bool) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    TendstoUniformlyOn (fun n => avg L (cutTotal L d x y (boxSites n)))
      (avg L (total L d x y)) atTop (Icc 0 (b : ℝ)) := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  have h := ((ENNReal.continuousAt_toReal (x := 0) ENNReal.zero_ne_top).tendsto.comp
    (tail_limit L x y hL hb))
  rw [ENNReal.toReal_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn t ht
  have htb : t.toNNReal ≤ b := by simpa using Real.toNNReal_le_toNNReal ht.2
  have hs := (ENNReal.coe_le_coe.2 htb).trans_lt hb
  let μ := percolationMeasure L t.toNNReal
  let S := boxSites n
  let F := cutTotal L d x y S
  let G := total L d x y
  let U := tail L S x y
  have hT : (∫⁻ ω, U ω ∂percolationMeasure L b) ≠ ⊤ :=
    ne_top_of_le_ne_top (env_fin L x y hL hb).ne (lintegral_mono (tail_le _ _ _ _))
  have hG : (∫⁻ ω, G ω ∂μ) ≠ ⊤ := (total_fin L x y hL d hs).ne
  have hF : (∫⁻ ω, F ω ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (env_fin L x y hL hs).ne (lintegral_mono (cut_le _ _ _ _ hL d))
  have hm := meas_tail L S x y
  have hu := Auxiliary818.monotone_percolation_integral (L := L) htb hm (mono_tail L S x y)
  have compare (P Q : Config → ℝ≥0∞) (hQ : (∫⁻ ω, Q ω ∂μ) ≠ ⊤)
      (hp : ∀ ω, P ω ≤ Q ω + U ω) :
      (∫⁻ ω, P ω ∂μ).toReal ≤ (∫⁻ ω, Q ω ∂μ).toReal +
        (∫⁻ ω, U ω ∂percolationMeasure L b).toReal := by
    have hv := (lintegral_mono (μ := μ) hp).trans_eq (lintegral_add_right _ hm)
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hQ,hT⟩)
      (hv.trans (add_le_add_right hu _))).trans_eq (ENNReal.toReal_add hQ hT)
  have h₁ := compare G F hF fun ω => by
    by_cases hi : inside L S x y ω
    · rw [show F ω = G ω from cut_eq _ _ _ _ _ _ hi]; exact le_self_add
    · exact (total_le L x y hL d ω).trans (by simp [U, tail, hi])
  have h₂ := compare F G hG fun ω => by
    by_cases hi : inside L S x y ω
    · rw [show F ω = G ω from cut_eq _ _ _ _ _ _ hi]; exact le_self_add
    · exact (cut_le L S x y hL d ω).trans (by simp [U, tail, hi])
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ hn
  change |(∫⁻ ω, G ω ∂μ).toReal - (∫⁻ ω, F ω ∂μ).toReal| ≤
    (∫⁻ ω, U ω ∂percolationMeasure L b).toReal
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem score_le (ω : Config) : score x y ω ≤ (vol ω x + vol ω y)^2 := by
  unfold score value
  split_ifs
  · exact bot_le
  rw [sq]
  exact mul_le_mul' le_self_add le_add_self

theorem score_fin {β : ℝ≥0} (hb : volumeMoment L β 2 < ⊤) :
    (∫⁻ ω, score x y ω ∂percolationMeasure L β) < ⊤ :=
  (lintegral_mono (score_le x y)).trans_lt (sum_pow_fin L x y 2 hb)

private theorem score_limit
    (hag : ∀ (ω : Config) (u : Site), (cluster ω u).Finite →
      ∀ᶠ n in atTop, cluster (Auxiliary818.window (boxSites n) ω) u = cluster ω u)
    (hm₂ : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → volumeMoment L b 2 < ⊤)
    (t : ℝ) (ht : (t.toNNReal : ℝ≥0∞) < criticalIntensity L) :
    Tendsto (fun n => avg L (score x y ∘ Auxiliary818.window (boxSites n)) t) atTop
      (𝓝 (avg L (score x y) t)) := by
  apply (ENNReal.continuousAt_toReal (score_fin L x y (hm₂ _ ht)).ne).tendsto.comp
  apply tendsto_lintegral_filter_of_dominated_convergence (fun ω => (vol ω x + vol ω y)^2)
  · exact Eventually.of_forall fun n => (measurable_score x y).comp (Auxiliary818.window_measurable _)
  · refine Eventually.of_forall fun n => ae_of_all _ fun ω => (score_le x y _).trans ?_
    exact pow_le_pow_left' (add_le_add (vol_mono x (Auxiliary818.window_le _ ω))
      (vol_mono y (Auxiliary818.window_le _ ω))) _
  · exact (sum_pow_fin L x y 2 (hm₂ _ ht)).ne
  · filter_upwards [ae_finite_clusters ht] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hag ω x (hω x), hag ω y (hω y)] with n hx hy
    simp [score, value, rel, vol, hx, hy]

theorem pair_deriv
    (hag : ∀ (ω : Config) (u : Site), (cluster ω u).Finite →
      ∀ᶠ n in atTop, cluster (Auxiliary818.window (boxSites n) ω) u = cluster ω u)
    (hm₂ : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → volumeMoment L b 2 < ⊤)
    (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasDerivWithinAt (avg L (score x y))
      (avg L (total L false x y) β + avg L (total L false y x) β - avg L (total L true x y) β)
      (Ici 0) β := by
  obtain ⟨c, hβc, hc⟩ := exists_between hβ
  let b := c.toNNReal
  have hc' := ENNReal.coe_toNNReal hc.ne_top
  have hβb : β < b := ENNReal.coe_lt_coe.1 (hc' ▸ hβc)
  have hb : (b : ℝ≥0∞) < criticalIntensity L := hc' ▸ hc
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_subset_boxSites (show ({x,y} : Set Site).Finite by simp))
  have hn (n : ℕ) := finite_step L (boxSites (n+N)) (x := x) (y := y)
    (hN _ (Nat.le_add_left _ _) (by simp)) (hN _ (Nat.le_add_left _ _) (by simp))
  have hu := ((uniform_total L x y hL false hb).add
    (uniform_total L y x hL false hb)).sub (uniform_total L x y hL true hb)
  apply hasDerivWithinAt_of_flux_limit (avg L (score x y))
    (avg L (total L false x y) + avg L (total L false y x) - avg L (total L true x y))
    (fun n => avg L (score x y ∘ Auxiliary818.window (boxSites (n+N))))
    (fun n => cutDeriv L (boxSites (n+N)) x y) β.coe_nonneg (show (β : ℝ) < b from hβb)
    (fun n => (hn n).1) (fun n => (hn n).2)
  · exact fun u h => (tendsto_add_atTop_nat N).eventually (hu u h)
  · intro t ht
    have ht' := (ENNReal.coe_le_coe.2 (show t.toNNReal ≤ b by
      simpa using Real.toNNReal_le_toNNReal ht.2)).trans_lt hb
    exact (score_limit L x y hag hm₂ t ht').comp (tendsto_add_atTop_nat N)
  · intro t
    by_cases ht : 0 ≤ t
    · rw [max_eq_left ht]
    · simp [avg, max_eq_right (le_of_not_ge ht), Real.toNNReal_of_nonpos (le_of_not_ge ht)]

def edgeMean (β : ℝ≥0) (F : Site → Config → ℝ≥0∞) :=
  ∫⁻ ω, ∑' z, rate L 0 z * F z ω ∂percolationMeasure L β

private theorem edge_sum (β : ℝ≥0) (F : Site → Config → ℝ≥0∞) (hm : ∀ z, Measurable (F z))
    (hf : ∀ z, (∫⁻ ω, F z ω ∂percolationMeasure L β) < ⊤) :
    edgeMean L β F < ⊤ ∧ (edgeMean L β F).toReal =
      ∑ z ∈ boxSites L, interaction L z * avg L (F z) β := by
  unfold edgeMean
  have hms (z) : Measurable (fun ω => rate L 0 z * F z ω) := measurable_const.mul (hm z)
  rw [lintegral_tsum fun z => (hms z).aemeasurable]
  simp_rw [lintegral_const_mul _ (hm _)]
  rw [tsum_eq_sum (s := boxSites L) (fun z hz => by
    simp [rate, Bridge.interaction_eq_zero_of_notMem L z hz])]
  have hn (z) : rate L 0 z * (∫⁻ ω, F z ω ∂percolationMeasure L β) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf z).ne
  refine ⟨lt_top_iff_ne_top.2 (by simp [hn]), ?_⟩
  rw [ENNReal.toReal_sum (fun z _ => hn z)]
  simp [rate, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Bridge.interaction_nonneg _ _), avg]

def grow (ω : Config) (u v : Site) := rate L u v * total L false u v ω
theorem meas_grow (u v : Site) : Measurable (fun ω => grow L ω u v) :=
  measurable_const.mul (measurable_total L u v false)
theorem grow_shift (ω : Config) (u v z : Site) :
    grow L (shiftConfig z ω) (u+z) (v+z) = grow L ω u v := by
    unfold grow total
    simp only [rate, add_sub_add_right_eq_sub]
    congr 1
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun a => ?_
    rw [← (Equiv.addRight z).tsum_eq]
    exact tsum_congr fun b => by
      simp [partRow, term, rel, rate, vol, add_mem_cluster_shiftConfig_iff, size_shift]

private theorem swap_gain (β : ℝ≥0) :
    edgeMean L β (total L false 0) = edgeMean L β (fun z => total L false z 0) := by
  refine (lintegral_swap L β (grow L) (meas_grow L) (grow_shift L)).trans (lintegral_congr fun ω => tsum_congr fun a => ?_)
  simp [grow, rate, Bridge.interaction_neg]

theorem loss_eq {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    lossP L β = edgeMean L β (total L true 0) := by
  have hm (a b : Site) : Measurable fun ω => mergeRate L (cluster ω a) (cluster ω b) :=
    (Auxiliary282.measurable_mergeRate L).comp ((Bridge.measurable_cluster a).prodMk (Bridge.measurable_cluster b))
  have e : lossP L β = Z6.pairBracket L β (mergeRate L) := by
    unfold lossP Z6.pairBracket
    congr 1
    funext ω A
    exact tsum_congr fun B => by simp only [size, sq, mul_assoc]
  rw [e, Z6.pairBracket_contact hβ _ hm (fun z A B => Auxiliary45.mergeRate_shift L A B z)]
  refine lintegral_congr fun ω => tsum_congr fun b => ?_
  by_cases hb : b ∈ cluster ω 0
  · simp [total, partRow, term, rel, Z6.contactRow, hb]
  simp only [Z6.contactRow, hb, ↓reduceIte, total, partRow, term, rel, not_false_eq_true,
    true_and]
  rw [mergeRate, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  rw [tsum_subtype (cluster ω 0) (fun a => _ * (∑' c : cluster ω b, rate L a c))]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ cluster ω 0
  · rw [indicator_of_mem ha, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
      tsum_subtype (cluster ω b) (fun c => rate L 0 b * size (cluster ω 0) * size (cluster ω b) *
        rate L a c)]
    exact tsum_congr fun c => by by_cases hc : c ∈ cluster ω b <;>
      simp [ha, hc, vol, mul_comm, mul_assoc, mul_left_comm]
  · simp [ha]

theorem first_eq {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        size A * size B.1 * mergeRate L A B) = edgeMean L β (score 0) := by
  have e := Z6.pairBracket_contact hβ (fun _ _ => 1) (fun _ _ => measurable_const)
    (fun _ _ _ => rfl)
  unfold Z6.pairBracket at e
  simp only [mul_one] at e
  rw [e]
  refine lintegral_congr fun ω => tsum_congr fun b => ?_
  simp [Z6.contactRow, score, value, rel, vol, mul_ite, mul_assoc]

def gain (β : ℝ≥0) := edgeMean L β (total L false 0)

theorem second_deriv
    (hag : ∀ (ω : Config) (u : Site), (cluster ω u).Finite →
      ∀ᶠ n in atTop, cluster (Auxiliary818.window (boxSites n) ω) u = cluster ω u)
    (hm₂ : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → volumeMoment L b 2 < ⊤)
    (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hfirst : ∀ t : ℝ≥0, (t : ℝ≥0∞) < criticalIntensity L →
      HasDerivWithinAt (chiReal L) (edgeMean L t (score 0)).toReal (Ici 0) t) :
    lossP L β < ⊤ ∧ gain L β < ⊤ ∧
    HasDerivWithinAt (derivWithin (chiReal L) (Ici 0))
      (2 * (gain L β).toReal - (lossP L β).toReal) (Ici 0) β := by
  have ha := edge_sum L β (total L false 0) (fun z => measurable_total L 0 z false)
    (fun z => total_fin L 0 z hL false hβ)
  have hc := edge_sum L β (fun z => total L false z 0) (fun z => measurable_total L z 0 false)
    (fun z => total_fin L z 0 hL false hβ)
  have hp := edge_sum L β (total L true 0) (fun z => measurable_total L 0 z true)
    (fun z => total_fin L 0 z hL true hβ)
  rw [← swap_gain] at hc
  rw [loss_eq L hβ]
  refine ⟨hp.1,ha.1,?_⟩
  have hd := HasDerivWithinAt.fun_sum (u := boxSites L) fun z _ =>
    (pair_deriv L 0 z hag hm₂ hL hβ).const_mul (interaction L z)
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← ha.2, ← hc.2, ← hp.2, ← two_mul] at hd
  have he (t : ℝ) (ht : 0 ≤ t) (hs : (t.toNNReal : ℝ≥0∞) < criticalIntensity L) :
      derivWithin (chiReal L) (Ici 0) t =
        ∑ z ∈ boxSites L, interaction L z * avg L (score 0 z) t := by
    have h := (hfirst t.toNNReal hs).derivWithin (uniqueDiffOn_Ici 0 _ t.toNNReal.coe_nonneg)
    rw [(edge_sum L _ _ (measurable_score 0) (fun z => score_fin L 0 z (hm₂ _ hs))).2,
      Real.coe_toNNReal t ht] at h
    exact h
  have h₀ : ((β : ℝ).toNNReal : ℝ≥0∞) < criticalIntensity L := by simpa
  apply hd.congr_of_eventuallyEq _ (he β β.coe_nonneg h₀)
  have hcont : Continuous (fun t : ℝ => (t.toNNReal : ℝ≥0∞)) :=
    ENNReal.continuous_coe.comp continuous_real_toNNReal
  filter_upwards [self_mem_nhdsWithin, (hcont.continuousWithinAt
    (s := Ici 0) (x := (β : ℝ))).eventually (gt_mem_nhds h₀)] with t ht hs
  exact he t ht hs

def apart (A : Finset Site) (ω : Config) :=
  ∑' y : ↥((A : Set Site)ᶜ), ∑' b : ↥((A : Set Site)ᶜ),
    ENNReal.ofReal (attachWeight L A y) * ENNReal.ofReal (attachWeight L A b) * score y b ω

theorem measurable_apart (A : Finset Site) : Measurable (apart L A) :=
  Measurable.tsum fun _ => Measurable.tsum fun _ => measurable_const.mul (measurable_score _ _)

private theorem weight_eq (A : Finset Site) (v : Site) :
    (∑' a : (A : Set Site), rate L a v) = ENNReal.ofReal (attachWeight L A v) := by
  simp only [tsum_fintype, rate, attachWeight,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]
  exact Finset.sum_coe_sort A (fun a : Site => ENNReal.ofReal (interaction L (v - a)))

private theorem total_out (A : Finset Site) (ω : Config) (hx : cluster ω x = (A : Set Site)) :
    total L false x y ω = if y ∈ A then 0 else
      ∑' b : ↥((A : Set Site)ᶜ), ENNReal.ofReal (attachWeight L A b) * score y b ω := by
  by_cases hy : y ∈ A
  · simp [total, partRow, term, rel, hx, hy]
  rw [ite_eq_right hy, total, tsum_comm]
  simp_rw [← weight_eq]
  rw [tsum_subtype (A : Set Site)ᶜ (fun b => (∑' a : (A : Set Site), rate L a b) * score y b ω)]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ A
  · simp [partRow, term, rel, hx, hb]
  rw [indicator_of_mem (show b ∈ (A : Set Site)ᶜ from hb), ← ENNReal.tsum_mul_right,
    tsum_subtype (A : Set Site) (fun a => rate L a b * score y b ω)]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ A <;> by_cases he : b ∈ cluster ω y <;>
    simp [partRow, term, score, value, rel, hx, hy, ha, hb, he, mul_comm, mul_assoc]

private theorem sum_grow (A : Finset Site) (ω : Config) (h : cluster ω 0 = (A : Set Site)) :
    (∑' a : (A : Set Site), ∑' y, grow L ω a y) = apart L A ω := by
  unfold apart grow
  rw [tsum_comm, tsum_subtype (A : Set Site)ᶜ (fun y => ∑' b : ↥((A : Set Site)ᶜ),
    ENNReal.ofReal (attachWeight L A y) * ENNReal.ofReal (attachWeight L A b) * score y b ω)]
  refine tsum_congr fun y => ?_
  have e (a : (A : Set Site)) : cluster ω a = (A : Set Site) :=
    (cluster_eq_of_mem (show (a : Site) ∈ cluster ω 0 from h.symm ▸ a.2)).trans h
  simp_rw [total_out L _ y A ω (e _)]
  by_cases hy : y ∈ A
  · simp [hy]
  rw [indicator_of_mem (show y ∈ (A : Set Site)ᶜ from hy)]
  simp_rw [ite_eq_right hy]
  rw [ENNReal.tsum_mul_right, weight_eq, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun b => (mul_assoc _ _ _).symm

/-- Move the first endpoint of the marked bond through the root cluster by mass transport. -/
theorem gain_reroot {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    gain L β = ∫⁻ ω, finLift (fun A => apart L A ω) (cluster ω 0) / vol ω 0
      ∂percolationMeasure L β := by
  let q (ω : Config) (a : Site) (A : Set Site) := (∑' y, grow L ω a y) / size A
  have hm (u a) : Measurable (fun ω => q ω a (cluster ω u)) :=
    (Measurable.tsum fun y => meas_grow L a y).div (measurable_size u)
  have hc (ω a z A) : q (shiftConfig z ω) (a+z) ((· + z) '' A) = q ω a A := by
    unfold q
    rw [size_image_add, ← (Equiv.addRight z).tsum_eq]
    exact congrArg (· / size A) (tsum_congr fun y => grow_shift L ω a y z)
  refine Eq.trans ?_ ((reroot_rows L β q hm hc).symm.trans ?_)
  · refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
    dsimp only [q, size]
    rw [ENNReal.mul_div_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω]
    rfl
  · refine lintegral_congr_ae ((ae_finite_clusters hβ).mono fun ω hω => ?_)
    let A := (hω 0).toFinset
    have h : cluster ω 0 = (A : Set Site) := (hω 0).coe_toFinset.symm
    dsimp only [vol]
    rw [h, finLift_coe, ← sum_grow L A ω h, div_eq_mul_inv, ← ENNReal.tsum_mul_right,
      tsum_subtype (A : Set Site) (fun a => (∑' y, grow L ω a y) * (size (A : Set Site))⁻¹)]
    exact tsum_congr fun a => by simp only [q, indicator_apply, div_eq_mul_inv]

def offGain (β : ℝ≥0) (A : Finset Site) :=
  ∫⁻ ω, apart L A (closeAt A ω) ∂percolationMeasure L β

theorem conditioning {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hc : ∀ (A : Finset Site) (E : Set Config), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω 0 = (A : Set Site)} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
          percolationMeasure L β (closeAt A ⁻¹' E)) :
    gain L β = clusterAverage L β (finLift (offGain L β)) := by
  let F (ω : Config) (K : Set Site) := finLift (fun A => apart L A ω) K / size K
  rw [gain_reroot L hβ, lintegral_congr_ae (ae_eq_tsum_indicator_cluster hβ F)]
  have hm (A : Finset Site) : Measurable fun ω => F ω A := by
    simp only [F, finLift_coe]
    exact (measurable_apart L A).div_const _
  unfold clusterAverage
  rw [lintegral_tsum fun A => ((hm A).indicator (measurableSet_cluster_eq 0 A)).aemeasurable,
    lintegral_comp_cluster_eq_tsum hβ (fun K => finLift (offGain L β) K / size K)]
  refine tsum_congr fun A => ?_
  let C : Set Config := {ω | cluster ω 0 = (A : Set Site)}
  have hC : MeasurableSet C := measurableSet_cluster_eq 0 A
  rw [lintegral_indicator hC, finLift_coe]
  have he (ω : Config) (hω : ω ∈ C) : F ω A = apart L A (closeAt A ω) / size A := by
    simp only [F, finLift_coe]
    congr 1
    refine tsum_congr fun a => tsum_congr fun b => ?_
    simp only [score, value, rel, vol, Z6.exterior_cluster ω A hω (show (a : Site) ∉ A from a.2),
      Z6.exterior_cluster ω A hω (show (b : Site) ∉ A from b.2)]
  rw [lintegral_congr_ae ((ae_restrict_mem hC).mono he)]
  simp only [div_eq_mul_inv]
  have hm' := (measurable_apart L A).comp (measurable_closeAt A)
  rw [lintegral_mul_const _ (show Measurable (fun ω => apart L A (closeAt A ω)) from hm'),
    Z6.integral_on_cluster L β A (hc A) _ (measurable_apart L A), mul_assoc]
  rfl

end Z6.Auxiliary819
