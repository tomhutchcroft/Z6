module
public import Z6.Proofs.GForcingIdentityAux
public import Z6.Proofs.SpatialMassFirstDerivativeAux
import all Z6.Proofs.MomentGeneratorAux
import all Z6.Proofs.GForcingIdentityAux
import Z6.Spatial.AttachmentSquareCurvatureAux
import Z6.Foundations.TwoPoint.Translation
import Z6.Bridge.Sharpness
import Z6.Evolution.GeneratorAux
import all Z6.Evolution.AttachmentNormalization
/-! # Differentiation of a displacement-weighted pair in free boxes -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Classical
open scoped NNReal ENNReal Topology
namespace Z6.Auxiliary857
open Auxiliary2965 Auxiliary818
open Auxiliary821 (sqDist)
open Auxiliary819 (rel vol avg finMean)
open PercLib.Probability.FiniteProfile
variable {V : Type*}

theorem flip (x y : Site) : sqDist (x-y) = sqDist (y-x) := by
  simp only [sqDist, Auxiliary105.lattice_sub, norm_sub_rev]
def cross (A B : Set Site) := ∑' u : A, ∑' v : B, sqDist (v.val - u.val)
theorem cross_symm (A B : Set Site) : cross A B = cross B A := by
  unfold cross
  rw [tsum_comm]
  exact tsum_congr fun v => tsum_congr fun u => flip _ _
abbrev dst (ω : Config) (x y : Site) := cross (cluster ω x) (cluster ω y)
def value (R : V → V → Prop) (w : V → V → ℝ≥0∞) (x y : V) : ℝ≥0∞ :=
  if R x y then 0 else w x y

/-- With the loss flag set the bond joins the roots. Otherwise it adds a third cluster to x. -/
def term (d : Bool) (R : V → V → Prop) (w : V → V → ℝ≥0∞) (j : V → V → ℝ≥0∞)
    (x y a b : V) : ℝ≥0∞ :=
  if d then
    if ¬ R x y ∧ R x a ∧ R y b then j a b * w x y else 0
  else
    if ¬ R x y ∧ R x a ∧ ¬ R x b ∧ ¬ R y b then j a b * w b y else 0

abbrev score (x y : Site) (ω : Config) := value (rel ω) (dst ω) x y
abbrev partRow (L : ℕ) (d : Bool) (x y : Site) (ω : Config) :=
  term d (rel ω) (dst ω) (rate L) x y
def total (L : ℕ) (d : Bool) (x y : Site) (ω : Config) :=
  ∑' a, ∑' b, partRow L d x y ω a b
def cutTotal (L : ℕ) (d : Bool) (x y : Site) (S : Finset Site) (ω : Config) :=
  ∑ a : S, ∑ b : S, partRow L d x y (Auxiliary818.window S ω) a b

section Finite
variable [Fintype V]
variable (p : V → Site)
def D (π : Setoid V) (x y : V) :=
  ∑ u ∈ Auxiliary27.classFinset π x, ∑ v ∈ Auxiliary27.classFinset π y, sqDist (p v - p u)
theorem Dfin (π : Setoid V) (x y : V) : D p π x y ≠ ⊤ := by simp [D, sqDist]
private theorem swapD (π : Setoid V) (x y : V) : D p π x y = D p π y x := by
  unfold D
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => flip _ _
abbrev test (x y : V) (π : Setoid V) := (value π.r (D p π) x y).toReal
abbrev T (J : Sym2 V → ℝ) (d : Bool) (x y : V) (π : Setoid V) :=
  term d π.r (D p π) (fun a b => ENNReal.ofReal (J s(a,b))) x y
def delta (J : Sym2 V → ℝ) (x y : V) (π : Setoid V) (a b : V) :=
  (T p J false x y π a b).toReal + (T p J false y x π a b).toReal -
    (T p J true x y π a b).toReal

private theorem changeD (π : Setoid V) (a b x y : V)
    (ha : π x a) (hb : ¬π x b) (hya : ¬π y a) (hyb : ¬π y b) :
    (D p (Auxiliary27.merge π s(a,b)) x y).toReal =
      (D p π x y).toReal + (D p π b y).toReal := by
  rw [← ENNReal.toReal_add (Dfin p π x y) (Dfin p π b y)]
  have hd : Disjoint (Auxiliary27.classFinset π a) (Auxiliary27.classFinset π b) := by
    rw [Finset.disjoint_left]
    exact fun _ h k => hb (π.iseqv.trans ha (π.iseqv.trans ((Auxiliary27.mem_classFinset _ _ _).1 h)
      (π.iseqv.symm ((Auxiliary27.mem_classFinset _ _ _).1 k))))
  unfold D
  rw [Auxiliary27.classFinset_merge_left π a b x ha, Auxiliary27.classFinset_merge_other π a b y hya hyb,
    Finset.sum_union hd, (Auxiliary27.classFinset_eq_iff π x a).2 ha]

private theorem changeTest (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (x y : V) (π : Setoid V) (a b : V) :
    J s(a,b) * (test p x y (Auxiliary27.merge π s(a,b)) - test p x y π) =
      delta p J x y π a b + delta p J x y π b a := by
  simp only [test, value, delta, T, term, Bool.false_eq_true, ↓reduceIte,
    apply_ite ENNReal.toReal, ENNReal.toReal_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hJ _),
    Auxiliary27.merge_iff, Sym2.eq_swap (a := b) (b := a)]
  by_cases h : π x y
  · simp [h, π.iseqv.symm h]
  have hy : ¬ π y x := fun k => h (π.iseqv.symm k)
  have hn (z : V) (hz : π x z) : ¬ π y z := fun k => h (π.iseqv.trans hz (π.iseqv.symm k))
  have same (hab : π a b) : Auxiliary27.merge π s(a,b) = π :=
    le_antisymm ((Auxiliary27.merge_le_iff π π _ _).mpr ⟨le_rfl,hab⟩) le_sup_left
  by_cases ha : π x a <;> by_cases hb : π x b
  · simp [h, hy, ha, hb, hn a ha, hn b hb, same (π.iseqv.trans (π.iseqv.symm ha) hb)]
  · by_cases k : π y b <;> simp [h, hy, ha, hb, hn a ha, k]
    rw [changeD p π a b x y ha hb (hn a ha) k]; simp
  · by_cases k : π y a <;> simp [h, hy, ha, hb, hn b hb, k]
    rw [Sym2.eq_swap, changeD p π b a x y hb ha (hn b hb) k]; simp
  · by_cases k : π y a <;> by_cases l : π y b <;> simp [h, hy, ha, hb, k, l]
    · rw [same (π.iseqv.trans (π.iseqv.symm k) l)]; simp
    · rw [swapD p _ x, changeD p π a b y x k l ha hb, swapD p π y x]; simp
    · rw [swapD p _ x, Sym2.eq_swap, changeD p π b a y x l k hb ha, swapD p π y x]; simp
    · simp [D, Auxiliary27.classFinset_merge_other π a b x ha hb, Auxiliary27.classFinset_merge_other π a b y k l]
private theorem opening [LinearOrder V] (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (x y : V) (η : Auxiliary27.Bond V → Bool) :
    (∑ e : Auxiliary27.Bond V, J e.1 * (test p x y (Auxiliary27.components (force e true η)) -
      test p x y (Auxiliary27.components η))) = ∑ a, ∑ b, delta p J x y (Auxiliary27.components η) a b := by
  let π := Auxiliary27.components η
  let G (e : Sym2 V) := J e * (test p x y (Auxiliary27.merge π e) - test p x y π)
  simp only [Auxiliary27.components_force]
  have hsum : (∑ e : Auxiliary27.Bond V, G e.1) =
      ∑ e ∈ (Finset.univ : Finset V).sym2 with ¬ e.IsDiag, G e := by
    rw [← Finset.sum_subtype]
    intro e
    simp
  change (∑ e : Auxiliary27.Bond V, G e.1) = ∑ a, ∑ b, delta p J x y π a b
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
  simp_rw [show ∀ a b, G s(a,b) = delta p J x y π a b + delta p J x y π b a from
    changeTest p J hJ x y π, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => delta p J x y π b a)]
  ring

def sumT (J : Sym2 V → ℝ) (d : Bool) (x y : V) (π : Setoid V) :=
  ∑ a, ∑ b, (T p J d x y π a b).toReal

private theorem finDeriv [LinearOrder V] (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (x y : V) (t : ℝ) :
    HasDerivAt (finMean J (test p x y))
      (finMean J (sumT p J false x y) t + finMean J (sumT p J false y x) t -
        finMean J (sumT p J true x y) t) t := by
  have h (F : Setoid V → ℝ) (u : ℝ) : finMean J F u =
      expectation (fun e : Auxiliary27.Bond V => 1 - Real.exp (-u * J e.1)) (F ∘ Auxiliary27.components) := by
    unfold finMean expectation
    refine Finset.sum_congr (by ext; simp) fun η _ => ?_
    rw [mul_comm]
    simp [weight, finiteWeight, neg_mul]
  have hd := Auxiliary27.expectation_opening_deriv (fun e : Auxiliary27.Bond V => J e.1) t
    (test p x y ∘ Auxiliary27.components)
  simp only [Function.comp_apply, opening p J hJ x y] at hd
  rw [show finMean J (test p x y) = _ from funext (h _)]
  apply hd.congr_deriv
  rw [h, h, h]
  simp only [expectation, Function.comp_apply, delta, sumT, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sub_mul, add_mul]

end Finite
variable (L : ℕ) (S : Finset Site)
private theorem D_box (ω : Config) (x y : S) :
    dst (Auxiliary818.window S ω) x y =
    D Subtype.val (Auxiliary27.components (fun e => ω (Auxiliary818.liftBond (Equiv.refl S) e))) x y := by
  let π := Auxiliary27.components (fun e => ω (Auxiliary818.liftBond (Equiv.refl S) e))
  have he (v : S) : cluster (Auxiliary818.window S ω) v = Subtype.val '' (Auxiliary27.classFinset π v : Set S) := by
    have h := Auxiliary818.cluster_window_image (Equiv.refl S) ω v
    simpa only [Equiv.refl_apply, show (Auxiliary27.classFinset π v : Set S) = {w | π v w} by
      ext; exact Auxiliary27.mem_classFinset ..] using h
  unfold dst cross
  rw [he, he, tsum_image (fun u => ∑' v : Subtype.val '' (Auxiliary27.classFinset π y : Set S),
    sqDist (v.val - u)) Subtype.val_injective.injOn,
    Finset.tsum_subtype' (Auxiliary27.classFinset π x) (fun w =>
       ∑' v : Subtype.val '' (Auxiliary27.classFinset π y : Set S), sqDist (v.val - w.val))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [tsum_image (fun v => sqDist (v - u.val)) Subtype.val_injective.injOn,
    Finset.tsum_subtype' (Auxiliary27.classFinset π y) (fun w => sqDist (w.val - u.val))]
private theorem score_box [DecidableEq S] (x y : S) (t : ℝ) :
    avg L (score x y ∘ Auxiliary818.window S) t =
      finMean (restrictedRate L (Equiv.refl S)) (test Subtype.val x y) t.toNNReal := by
  let F (η : Auxiliary27.Bond S → Bool) := value (Auxiliary27.components η).r (D Subtype.val (Auxiliary27.components η)) x y
  have he : score x y ∘ Auxiliary818.window S = fun ω => F (fun e => ω (Auxiliary818.liftBond (Equiv.refl S) e)) := by
    funext ω
    simp only [Function.comp_apply, score, value, Auxiliary819.rel_box, D_box, F]
  rw [he]
  exact Auxiliary818.finite_integral L S _ _ F (fun η => by unfold F value; split_ifs <;> simp [Dfin])

private theorem total_box [DecidableEq S] (d : Bool) (x y : S) (t : ℝ) :
    avg L (cutTotal L d x y S) t =
      finMean (restrictedRate L (Equiv.refl S)) (sumT Subtype.val (restrictedRate L (Equiv.refl S)) d x y)
        t.toNNReal := by
  let J := restrictedRate L (Equiv.refl S)
  let F (η : Auxiliary27.Bond S → Bool) := ∑ a, ∑ b, T Subtype.val J d x y (Auxiliary27.components η) a b
  have ht (η : Auxiliary27.Bond S → Bool) (a b : S) : T Subtype.val J d x y (Auxiliary27.components η) a b ≠ ⊤ := by
    unfold T term
    split_ifs <;> simp [Dfin, ENNReal.mul_ne_top]
  have he : cutTotal L d x y S = fun ω => F (fun e => ω (Auxiliary818.liftBond (Equiv.refl S) e)) := by
    funext ω
    unfold cutTotal F
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [partRow, term, Auxiliary819.rel_box, D_box, T]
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
    exact (Auxiliary819.finCont J _).comp continuous_real_toNNReal.subtype_val
  refine ⟨((hc false X Y).add (hc false Y X)).sub (hc true X Y), fun t ht => ?_⟩
  have hd := finDeriv Subtype.val J (fun _ => NNReal.coe_nonneg _) X Y t
  apply (hd.hasDerivWithinAt.congr_deriv ?_).congr_of_mem _ ht
  · symm
    change avg L (cutTotal L false X Y S) t + avg L (cutTotal L false Y X S) t -
      avg L (cutTotal L true X Y S) t = _
    rw [total_box, total_box, total_box, Real.coe_toNNReal t ht]
  · intro u hu
    exact (score_box L S X Y u).trans (by rw [Real.coe_toNNReal u hu])

variable (x y : Site)

theorem cross_eq (A B : Set Site) :
    cross A B = ∑' u, ∑' v, if u ∈ A ∧ v ∈ B then sqDist (v-u) else 0 := by
  unfold cross
  rw [tsum_subtype A (fun u => ∑' v : B, sqDist (v.val - u))]
  refine tsum_congr fun u => ?_
  by_cases hu : u ∈ A
  · rw [indicator_of_mem hu, tsum_subtype B (fun v => sqDist (v-u))]
    simp [hu, indicator_apply]
  · simp [hu]
theorem meas_dst : Measurable (fun ω => dst ω x y) := by
  simp only [dst, cross_eq]
  exact Measurable.tsum fun u => Measurable.tsum fun v =>
    measurable_const.ite ((measurable_mem x u).inter (measurable_mem y v)) measurable_const
theorem measurable_score : Measurable (score x y) :=
  measurable_const.ite (measurable_mem x y) (meas_dst x y)
theorem measurable_total (d : Bool) : Measurable (total L d x y) := by
  refine Measurable.tsum fun a => Measurable.tsum fun b => ?_
  cases d <;> simp only [partRow, term, Bool.false_eq_true, ↓reduceIte]
  · exact (measurable_const.mul (meas_dst b y)).ite
      ((measurable_mem x y).compl.inter ((measurable_mem x a).inter
      ((measurable_mem x b).compl.inter (measurable_mem y b).compl))) measurable_const
  · exact (measurable_const.mul (meas_dst x y)).ite
      ((measurable_mem x y).compl.inter ((measurable_mem x a).inter
      (measurable_mem y b))) measurable_const

-- Count sites and squared displacements together. A ball of radius m
-- bounds this sum by a polynomial of degree eight, even before averaging.
def mark (ω : Config) (a : Site) :=
  ∑' u, if u ∈ cluster ω a then 1 + sqDist (u-a) else 0
theorem mm (a : Site) : Measurable (fun ω => mark ω a) :=
  Measurable.tsum fun u => measurable_const.ite (measurable_mem a u) measurable_const
theorem mo (a : Site) : Monotone (fun ω => mark ω a) := by
  intro ω η h
  exact tsum_le_tsum fun u => by split_ifs with hu hv <;>
    first | exact le_rfl | exact bot_le | exact (hv (cluster_mono h a hu)).elim
theorem ms (ω : Config) (a z : Site) :
    mark (shiftConfig z ω) (a+z) = mark ω a := by
  unfold mark
  rw [← (Equiv.addRight z).tsum_eq]
  simp [add_mem_cluster_shiftConfig_iff]
theorem vol_le (ω : Config) (a : Site) : vol ω a ≤ mark ω a := by
  rw [vol, size, ← mul_one ((cluster ω a).encard : ℝ≥0∞), ← ENNReal.tsum_set_const,
    tsum_subtype (cluster ω a) (fun _ => (1 : ℝ≥0∞))]
  exact tsum_le_tsum fun u => by simp [indicator_apply]; split <;> simp
theorem mark_le (ω : Config) (a u : Site) (hu : u ∈ cluster ω a) :
    sqDist (u-a) ≤ mark ω a := by
  unfold mark
  exact le_trans (by simp [hu]) (le_tsum _ u)
private theorem mark_fin {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) (a : Site) :
    (∫⁻ ω, mark ω a ^ 4 ∂percolationMeasure L β) < ⊤ := by
  rw [← (measurePreserving_shiftConfig L β a).lintegral_comp ((mm a).pow_const 4)]
  simp only [show ∀ ω, mark (shiftConfig a ω) a = mark ω 0 by
    intro ω; simpa using ms ω 0 a]
  refine Foundations.lintegral_lt_top_of_ball_bound hb _ (C := 7^4) (by norm_num) (8*4)
    fun ω m hm => ?_
  have hu (u : Site) (h : u ∈ cluster ω 0) :
      1 + sqDist (u-0) ≤ ENNReal.ofReal (7 * (2 * m + 1 : ℝ)^2) := by
    have hs : ‖latticeEuclid u‖ ^ 2 ≤ 6 * (m : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i, (latticeEuclid u i) ^ 2 ≤ ∑ _i : Fin 6, (m : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi : |(u i : ℝ)| ≤ (m : ℝ) := by exact_mod_cast Foundations.abs_le_of_norm_lt (hm u h) i
            exact sq_le_sq' (abs_le.1 hi).1 (abs_le.1 hi).2
        _ = _ := by simp
    rw [sub_zero, sqDist, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have ht : mark ω 0 ≤ ENNReal.ofReal (7 * (2 * m + 1 : ℝ)^8) := by
    let c := ENNReal.ofReal (7 * (2 * m + 1 : ℝ)^2)
    calc
      _ ≤ ∑' u, (cluster ω 0).indicator (fun _ => c) u :=
        tsum_le_tsum fun u => by simp only [indicator_apply]; split <;> first | exact hu _ ‹_› | exact le_rfl
      _ = ((cluster ω 0).encard : ℝ≥0∞) * c := by rw [← tsum_subtype, ENNReal.tsum_set_const]
      _ ≤ _ := by
        refine (mul_le_mul_left (ENat.toENNReal_le.2 (Foundations.encard_le_of_forall_norm_lt hm)) c).trans_eq ?_
        unfold c
        rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        push_cast
        congr 1; ring
  exact (pow_le_pow_left' ht 4).trans_eq (by rw [← ENNReal.ofReal_pow (by positivity), mul_pow, pow_mul])
def base (ω : Config) :=
  mark ω x + mark ω y + (sqDist (y-x) + ∑ z ∈ boxSites L, sqDist z)
theorem mb : Measurable (base L x y) := ((mm x).add (mm y)).add measurable_const
theorem bm : Monotone (base L x y) :=
  fun _ _ h => add_le_add (add_le_add (mo x h) (mo y h)) le_rfl
theorem vx (ω : Config) : vol ω x ≤ base L x y ω :=
  (vol_le ω x).trans (le_self_add.trans le_self_add)
private theorem pair_fin {f g : Config → ℝ≥0∞} (mf : Measurable f) (mg : Measurable g)
    {β : ℝ≥0} (hf : (∫⁻ ω, f ω ^ 4 ∂percolationMeasure L β) < ⊤)
    (hg : (∫⁻ ω, g ω ^ 4 ∂percolationMeasure L β) < ⊤) :
    (∫⁻ ω, (f ω + g ω) ^ 4 ∂percolationMeasure L β) < ⊤ := by
  apply lt_of_le_of_lt (lintegral_mono fun _ => pow_add_le _ _ _)
  have h : Measurable (fun ω => f ω ^ 4 + g ω ^ 4) := (mf.pow_const 4).add (mg.pow_const 4)
  rw [lintegral_const_mul _ h, lintegral_add_left (mf.pow_const 4)]
  exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨hf,hg⟩)
private theorem base_fin {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, base L x y ω ^ 4 ∂percolationMeasure L β) < ⊤ := by
  unfold base
  refine pair_fin L ((mm x).add (mm y)) measurable_const
    (pair_fin L (mm x) (mm y) (mark_fin L hb x) (mark_fin L hb y)) ?_
  simp [sqDist, ENNReal.add_lt_top]

-- A merger at a ∈ K_x can introduce the whole cluster at b. Rerooting
-- at a below pays for summing over K_x with one extra volume factor.
def nearby (ω : Config) (a : Site) := ∑' b, rate L a b * mark ω b ^ 3
theorem mn (a : Site) : Measurable (fun ω => nearby L ω a) :=
  Measurable.tsum fun b => measurable_const.mul ((mm b).pow_const 3)
theorem ns (ω : Config) (a z : Site) :
    nearby L (shiftConfig z ω) (a+z) = nearby L ω a := by
  unfold nearby
  rw [← (Equiv.addRight z).tsum_eq]
  simp [rate, ms]
def around (ω : Config) := ∑' a, if a ∈ cluster ω x then nearby L ω a else 0
theorem ma : Measurable (around L x) :=
  Measurable.tsum fun a => (mn L a).ite (measurable_mem x a) measurable_const
theorem am : Monotone (around L x) := by
  intro ω η h
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ cluster ω x
  · rw [ite_eq_left ha, ite_eq_left (cluster_mono h x ha)]
    exact tsum_le_tsum fun b => mul_le_mul_right (pow_le_pow_left' (mo b h) _) _
  · rw [ite_eq_right ha]; exact bot_le

private theorem around_fin {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, around L x ω ∂percolationMeasure L β) < ⊤ := by
  rw [← (measurePreserving_shiftConfig L β x).lintegral_comp (ma L x)]
  have hh (ω) : around L x (shiftConfig x ω) = around L 0 ω := by
    unfold around
    rw [← (Equiv.addRight x).tsum_eq]
    have e := add_mem_cluster_shiftConfig_iff x ω 0
    simp only [zero_add] at e
    simp [ns, e]
  simp_rw [hh]
  unfold around
  rw [reroot_rows L β (fun ω a _ => nearby L ω a) (fun _ _ => mn L _) (fun ω a z _ => ns L ω a z)]
  let F (b : Site) (ω : Config) := vol ω 0 * mark ω b ^ 3
  have hf (b) : (∫⁻ ω, F b ω ∂percolationMeasure L β) < ⊤ := by
    apply lt_of_le_of_lt _ (pair_fin L (measurable_size 0) (mm b)
      (by rw [lintegral_size_pow]; exact volumeMoment_lt_top hb _) (mark_fin L hb b))
    apply lintegral_mono
    intro ω
    dsimp only
    rw [pow_succ' _ 3]
    exact mul_le_mul' le_self_add (pow_le_pow_left' le_add_self _)
  refine lt_of_eq_of_lt ?_ (Auxiliary819.edge_sum L β F
    (fun b => (measurable_size 0).mul ((mm b).pow_const 3)) hf).1
  refine lintegral_congr fun ω => ?_
  simp only [nearby, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun b => mul_left_comm _ _ _

-- The first term handles the two fixed roots, the second all possible
-- third clusters. Both increase with the open configuration.
def envelope (ω : Config) := 512 * (base L x y ω ^ 4 + around L x ω)
theorem meas_env : Measurable (envelope L x y) :=
  measurable_const.mul (((mb L x y).pow_const 4).add (ma L x))
theorem mono_env : Monotone (envelope L x y) :=
  fun _ _ h => mul_le_mul_right (add_le_add (pow_le_pow_left' (bm L x y h) _) (am L x h)) _
theorem env_fin {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, envelope L x y ω ∂percolationMeasure L β) < ⊤ := by
  unfold envelope
  have hm : Measurable (fun ω => base L x y ω ^ 4 + around L x ω) :=
    ((mb L x y).pow_const 4).add (ma L x)
  rw [lintegral_const_mul _ hm, lintegral_add_right _ (ma L x)]
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨base_fin L x y hb, around_fin L x hb⟩)

theorem tri (u v w : Site) {t : ℝ≥0∞} (hu : sqDist (u-w) ≤ t) (hv : sqDist (v-w) ≤ t) :
    sqDist (u-v) ≤ 4*t := by
  rw [show u-v = (u-w) - (v-w) by abel, sqDist, Auxiliary105.lattice_sub]
  refine (ENNReal.ofReal_le_ofReal (Auxiliary105.sub_norm_sq_le _ _)).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact (mul_le_mul_right (add_le_add hu hv) _).trans_eq (by norm_num; ring)

theorem dst_bound (ω : Config) (a b : Site) (ha : a ∈ cluster ω x) (hab : b-a ∈ boxSites L)
    {t : ℝ≥0∞} (ht : base L x y ω ≤ t) (hb : mark ω b ≤ t) :
    dst ω b y ≤ 64*t^3 := by
  have hx : mark ω x ≤ t := le_self_add.trans (le_self_add.trans ht)
  have hy : mark ω y ≤ t := le_add_self.trans (le_self_add.trans ht)
  have hz : sqDist (y-x) ≤ t := le_self_add.trans (le_add_self.trans ht)
  have hba : sqDist (b-a) ≤ t := (Finset.single_le_sum (f := sqDist)
    (fun _ _ => zero_le) hab).trans (le_add_self.trans (le_add_self.trans ht))
  have hv (u : cluster ω b) (v : cluster ω y) : sqDist (v.val - u.val) ≤ 64*t := by
    have h1 := tri v.val x y ((mark_le ω y _ v.2).trans hy) ((flip _ _).trans_le hz)
    have h2 := tri u.val a b ((mark_le ω b _ u.2).trans hb) ((flip _ _).trans_le hba)
    have h3 := tri v.val u.val a (tri v.val a x h1 (((mark_le ω x _ ha).trans hx).trans
      (by simpa using mul_le_mul_left (show (1:ℝ≥0∞) ≤ 4 by norm_num) t)))
      (h2.trans (by simpa using mul_le_mul_left (show (1:ℝ≥0∞) ≤ 4 by norm_num) (4*t)))
    exact h3.trans_eq (by ring)
  apply le_trans (tsum_le_tsum fun u => tsum_le_tsum fun v => hv u v)
  simp_rw [ENNReal.tsum_set_const]
  exact (mul_le_mul' ((vol_le ω b).trans hb) (mul_le_mul_left ((vol_le ω y).trans hy) _)).trans_eq (by ring)

theorem basic (ω : Config) : dst ω x y ≤ 64 * base L x y ω ^ 3 :=
  dst_bound L x y ω x x (mem_cluster_self ..) (by rw [sub_self]; exact zero_boxSites L)
    le_rfl (le_self_add.trans le_self_add)
theorem score_le (ω : Config) : score x y ω ≤ envelope L x y ω := by
  have hv : 1 ≤ vol ω x := by
    simpa [vol, size] using ENat.toENNReal_le.2
      (Set.one_le_encard_iff_nonempty.mpr ⟨x,mem_cluster_self ω x⟩)
  unfold score value
  split
  · exact bot_le
  exact (basic L x y ω).trans (mul_le_mul' (by norm_num : (64:ℝ≥0∞) ≤ 512)
    ((pow_le_pow_right₀ (hv.trans (vx L x y ω)) (by decide : 3 ≤ 4)).trans le_self_add))
theorem score_fin {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, score x y ω ∂percolationMeasure L β) < ⊤ :=
  (lintegral_mono (score_le L x y)).trans_lt (env_fin L x y hb)

theorem total_le (hL : 1 ≤ L) (d : Bool) (ω : Config) :
    total L d x y ω ≤ envelope L x y ω := by
  let B := base L x y ω
  let H (a : Site) := if a ∈ cluster ω x then B ^ 3 + nearby L ω a else 0
  have hh : (∑' a, H a) ≤ B^4 + around L x ω := by
    have e (a) : H a = (cluster ω x).indicator (fun _ => B^3) a +
        if a ∈ cluster ω x then nearby L ω a else 0 := by simp [H, indicator_apply]; split <;> simp
    simp_rw [e]
    rw [tsum_add, ← tsum_subtype, ENNReal.tsum_set_const, pow_succ' B 3]
    exact add_le_add (mul_le_mul_left (vx L x y ω) _) le_rfl
  refine le_trans ?_ (mul_le_mul_right hh 512)
  rw [total, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ cluster ω x
  · unfold H
    rw [ite_eq_left ha]
    have he : B^3 = ∑' b, rate L a b * B^3 := by rw [ENNReal.tsum_mul_right, rate_row L a hL, one_mul]
    rw [he, nearby, ← tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun b => ?_
    rw [← mul_add, mul_left_comm]
    have ht : 64 * (B + mark ω b)^3 ≤ 512 * (B^3 + mark ω b ^ 3) :=
      (mul_le_mul_right (pow_add_le _ _ _) _).trans_eq (by ring)
    by_cases hab : b-a ∈ boxSites L
    · unfold partRow term
      split_ifs
      all_goals first | exact bot_le |
        exact mul_le_mul_right ((basic L x y ω).trans ((mul_le_mul_right
          (pow_le_pow_left' le_self_add _) _).trans ht)) _ |
        exact mul_le_mul_right ((dst_bound L x y ω a b ha hab le_self_add le_add_self).trans ht) _
    · simp [partRow, term, rate, Bridge.interaction_eq_zero_of_notMem _ _ hab]
  · simp [partRow, term, rel, ha]
open Auxiliary819 (inside meas_inside eventually_inside)
theorem total_fin (hL : 1 ≤ L) (d : Bool) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, total L d x y ω ∂percolationMeasure L β) < ⊤ :=
  (lintegral_mono (total_le L x y hL d)).trans_lt (env_fin L x y hb)

private theorem cut_le (hL : 1 ≤ L) (d : Bool) (ω : Config) :
    cutTotal L d x y S ω ≤ envelope L x y ω := by
  apply le_trans _ ((total_le L x y hL d (Auxiliary818.window S ω)).trans
    (mono_env L x y (Auxiliary818.window_le S ω)))
  unfold cutTotal total
  simp only [Finset.sum_coe_sort]
  rw [Finset.sum_coe_sort S (fun a => ∑ b ∈ S, partRow L d x y (Auxiliary818.window S ω) a b)]
  exact le_trans (Finset.sum_le_sum (fun _ _ => sum_le_tsum S)) (sum_le_tsum S)

private theorem cut_eq (d : Bool) (ω : Config) (h : inside L S x y ω) :
    cutTotal L d x y S ω = total L d x y ω := by
  have hx := Auxiliary818.cluster_window_eq S ω x h.1
  have hy := Auxiliary818.cluster_window_eq S ω y h.2.1
  have e (a b : Site) : partRow L d x y (Auxiliary818.window S ω) a b =
      partRow L d x y ω a b ∧ (a ∉ S ∨ b ∉ S → partRow L d x y ω a b = 0) := by
    by_cases ha : a ∈ cluster ω x
    · by_cases hr : rate L a b = 0
      · simp [partRow, term, rel, dst, hx, hy, hr]
      have hb := h.2.2 a b ha hr
      have h₁ : a ∈ S := h.1 ha
      have h₂ : b ∈ S := hb (mem_cluster_self ω b)
      simp [partRow, term, rel, dst, hx, hy, Auxiliary818.cluster_window_eq S ω b hb, h₁, h₂]
    · simp [partRow, term, rel, hx, ha]
  unfold cutTotal total
  simp only [Finset.sum_coe_sort, (e _ _).1]
  rw [Finset.sum_coe_sort S (fun a => ∑ b ∈ S, partRow L d x y ω a b),
    tsum_eq_sum (s := S) (fun a ha => by simp_rw [show ∀ b, partRow L d x y ω a b = 0 from fun b => (e a b).2 (.inl ha), tsum_zero])]
  exact Finset.sum_congr rfl fun a _ => (tsum_eq_sum fun b hb => (e a b).2 (.inr hb)).symm

-- Outside the agreement event, bound both the box and lattice expressions
-- at the upper endpoint of the compact intensity interval.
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

private theorem tail_limit {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    Tendsto (fun n => ∫⁻ ω, tail L (boxSites n) x y ω ∂percolationMeasure L b) atTop (𝓝 0) := by
  rw [← lintegral_zero (μ := percolationMeasure L b)]
  apply tendsto_lintegral_filter_of_dominated_convergence (envelope L x y)
  · exact Eventually.of_forall fun _ => meas_tail _ _ _ _
  · exact Eventually.of_forall fun _ => ae_of_all _ (tail_le _ _ _ _)
  · exact (env_fin L x y hb).ne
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
    (tail_limit L x y hb))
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
    ne_top_of_le_ne_top (env_fin L x y hb).ne (lintegral_mono (tail_le _ _ _ _))
  have hG : (∫⁻ ω, G ω ∂μ) ≠ ⊤ := (total_fin L x y hL d hs).ne
  have hF : (∫⁻ ω, F ω ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (env_fin L x y hs).ne (lintegral_mono (cut_le _ _ _ _ hL d))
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

private theorem score_limit
    (hag : ∀ (ω : Config) (u : Site), (cluster ω u).Finite →
      ∀ᶠ n in atTop, cluster (Auxiliary818.window (boxSites n) ω) u = cluster ω u)
    (hm₂ : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → volumeMoment L b 2 < ⊤)
    (t : ℝ) (ht : (t.toNNReal : ℝ≥0∞) < criticalIntensity L) :
    Tendsto (fun n => avg L (score x y ∘ Auxiliary818.window (boxSites n)) t) atTop
      (𝓝 (avg L (score x y) t)) := by
  apply (ENNReal.continuousAt_toReal (score_fin L x y ht).ne).tendsto.comp
  apply tendsto_lintegral_filter_of_dominated_convergence (envelope L x y)
  · exact Eventually.of_forall fun n => (measurable_score x y).comp (Auxiliary818.window_measurable _)
  · exact Eventually.of_forall fun n => ae_of_all _ fun ω =>
      (score_le L x y _).trans (mono_env L x y (Auxiliary818.window_le _ ω))
  · exact (env_fin L x y ht).ne
  · have ha (u) : ∀ᵐ ω ∂percolationMeasure L t.toNNReal, (cluster ω u).Finite := by
      have h := ae_lt_top ((measurable_size u).pow_const 2)
        (by rw [lintegral_size_pow]; exact (hm₂ _ ht).ne)
      filter_upwards [h] with ω hω
      rw [← Set.encard_ne_top_iff]
      intro htop
      simp [size, htop] at hω
    filter_upwards [ae_all_iff.2 ha] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hag ω x (hω x), hag ω y (hω y)] with n hx hy
    simp [score, value, rel, dst, hx, hy]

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

open Auxiliary819 (edgeMean edge_sum)
theorem dst_shift (ω : Config) (x y z : Site) :
    dst (shiftConfig z ω) (x+z) (y+z) = dst ω x y := by
  simp only [dst, cross_eq]
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun a => ?_
  rw [← (Equiv.addRight z).tsum_eq]
  simp [add_mem_cluster_shiftConfig_iff]
def weighted (F : Site → Site → Config → ℝ≥0∞) (ω : Config) (a b : Site) := rate L a b * F a b ω
theorem meas_grow (u v : Site) : Measurable (fun ω => weighted L (total L false) ω u v) :=
  measurable_const.mul (measurable_total L u v false)
theorem grow_shift (ω : Config) (u v z : Site) :
    weighted L (total L false) (shiftConfig z ω) (u+z) (v+z) = weighted L (total L false) ω u v := by
    unfold weighted total
    simp only [rate, add_sub_add_right_eq_sub]
    congr 1
    rw [← (Equiv.addRight z).tsum_eq]
    refine tsum_congr fun a => ?_
    rw [← (Equiv.addRight z).tsum_eq]
    exact tsum_congr fun b => by
      simp [partRow, term, rel, rate, add_mem_cluster_shiftConfig_iff, dst_shift]

private theorem swap_gain (β : ℝ≥0) :
    edgeMean L β (total L false 0) = edgeMean L β (fun z => total L false z 0) := by
  refine (lintegral_swap L β (weighted L (total L false)) (meas_grow L) (grow_shift L)).trans
    (lintegral_congr fun ω => tsum_congr fun a => ?_)
  simp [weighted, rate, Bridge.interaction_neg]

def gain (β : ℝ≥0) := edgeMean L β (total L false 0)

theorem second_deriv (s₂ : ℝ → ℝ)
    (hag : ∀ (ω : Config) (u : Site), (cluster ω u).Finite →
      ∀ᶠ n in atTop, cluster (Auxiliary818.window (boxSites n) ω) u = cluster ω u)
    (hm₂ : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → volumeMoment L b 2 < ⊤)
    (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hfirst : ∀ t : ℝ≥0, (t : ℝ≥0∞) < criticalIntensity L →
      HasDerivWithinAt s₂ (edgeMean L t (score 0)).toReal (Ici 0) t) :
    edgeMean L β (total L true 0) < ⊤ ∧ gain L β < ⊤ ∧
    HasDerivWithinAt (derivWithin s₂ (Ici 0))
      (2 * (gain L β).toReal - (edgeMean L β (total L true 0)).toReal) (Ici 0) β := by
  have ha := edge_sum L β (total L false 0) (fun z => measurable_total L 0 z false)
    (fun z => total_fin L 0 z hL false hβ)
  have hc := edge_sum L β (fun z => total L false z 0) (fun z => measurable_total L z 0 false)
    (fun z => total_fin L z 0 hL false hβ)
  have hp := edge_sum L β (total L true 0) (fun z => measurable_total L 0 z true)
    (fun z => total_fin L 0 z hL true hβ)
  rw [← swap_gain] at hc
  refine ⟨hp.1,ha.1,?_⟩
  have hd := HasDerivWithinAt.fun_sum (u := boxSites L) fun z _ =>
    (pair_deriv L 0 z hag hm₂ hL hβ).const_mul (interaction L z)
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← ha.2, ← hc.2, ← hp.2, ← two_mul] at hd
  have he (t : ℝ) (ht : 0 ≤ t) (hs : (t.toNNReal : ℝ≥0∞) < criticalIntensity L) :
      derivWithin s₂ (Ici 0) t =
        ∑ z ∈ boxSites L, interaction L z * avg L (score 0 z) t := by
    have h := (hfirst t.toNNReal hs).derivWithin (uniqueDiffOn_Ici 0 _ t.toNNReal.coe_nonneg)
    rw [(edge_sum L _ _ (measurable_score 0) (fun z => score_fin L 0 z hs)).2,
      Real.coe_toNNReal t ht] at h
    exact h
  have h₀ : ((β : ℝ).toNNReal : ℝ≥0∞) < criticalIntensity L := by simpa
  apply hd.congr_of_eventuallyEq _ (he β β.coe_nonneg h₀)
  have hcont : Continuous (fun t : ℝ => (t.toNNReal : ℝ≥0∞)) :=
    ENNReal.continuous_coe.comp continuous_real_toNNReal
  filter_upwards [self_mem_nhdsWithin, (hcont.continuousWithinAt
    (s := Ici 0) (x := (β : ℝ))).eventually (gt_mem_nhds h₀)] with t ht hs
  exact he t ht hs

def rowSum (F : Site → Site → Config → ℝ≥0∞) (ω : Config) :=
  ∑' a : cluster ω 0, ∑' b, weighted L F ω a b
theorem reroot (F : Site → Site → Config → ℝ≥0∞)
    (hM : ∀ a b, Measurable fun ω => weighted L F ω a b)
    (hS : ∀ ω a b z, weighted L F (shiftConfig z ω) (a+z) (b+z) = weighted L F ω a b)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    edgeMean L β (F 0) = ∫⁻ ω, rowSum L F ω / vol ω 0 ∂percolationMeasure L β := by
  let q (ω : Config) (a : Site) (A : Set Site) := (∑' y, weighted L F ω a y) / size A
  have hm (u a) : Measurable (fun ω => q ω a (cluster ω u)) :=
    (Measurable.tsum fun y => hM a y).div (measurable_size u)
  have hc (ω a z A) : q (shiftConfig z ω) (a+z) ((· + z) '' A) = q ω a A := by
    unfold q
    rw [size_image_add, ← (Equiv.addRight z).tsum_eq]
    exact congrArg (· / size A) (tsum_congr fun y => hS ω a y z)
  refine Eq.trans ?_ ((reroot_rows L β q hm hc).symm.trans ?_)
  · refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
    dsimp only [q, size]
    rw [ENNReal.mul_div_cancel (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' hω]
    rfl
  · refine lintegral_congr fun ω => ?_
    rw [rowSum, div_eq_mul_inv, ← ENNReal.tsum_mul_right, tsum_subtype (cluster ω 0)
      (fun a => (∑' b, weighted L F ω a b) * (vol ω 0)⁻¹)]
    exact tsum_congr fun a => by simp only [q, vol, indicator_apply, div_eq_mul_inv]

def expec (β : ℝ≥0) (g : Finset Site → Config → ℝ≥0∞) (A : Finset Site) :=
  ∫⁻ ω, g A (closeAt A ω) ∂percolationMeasure L β
theorem conditioning (F : Site → Site → Config → ℝ≥0∞)
    (g : Finset Site → Config → ℝ≥0∞)
    (hM : ∀ a b, Measurable fun ω => weighted L F ω a b)
    (hS : ∀ ω a b z, weighted L F (shiftConfig z ω) (a+z) (b+z) = weighted L F ω a b)
    (hmG : ∀ A, Measurable (g A))
    (heG : ∀ (A : Finset Site) ω, cluster ω 0 = (A : Set Site) → rowSum L F ω = g A (closeAt A ω))
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hc : ∀ (A : Finset Site) (E : Set Config), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω 0 = (A : Set Site)} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
          percolationMeasure L β (closeAt A ⁻¹' E)) :
    edgeMean L β (F 0) = clusterAverage L β (finLift (expec L β g)) := by
  let U (ω : Config) (K : Set Site) := finLift (fun A => g A (closeAt A ω)) K / size K
  have hu : (fun ω => rowSum L F ω / vol ω 0) =ᵐ[percolationMeasure L β] (fun ω => U ω (cluster ω 0)) := by
    filter_upwards [ae_finite_clusters hβ] with ω hω
    let A := (hω 0).toFinset
    have e : cluster ω 0 = (A : Set Site) := (hω 0).coe_toFinset.symm
    simp only [heG A ω e, U, vol, e, finLift_coe]
  rw [reroot L F hM hS hβ, lintegral_congr_ae hu, lintegral_congr_ae (ae_eq_tsum_indicator_cluster hβ U)]
  have hm (A : Finset Site) : Measurable fun ω => U ω A := by
    simp only [U, finLift_coe]
    exact ((hmG A).comp (measurable_closeAt A)).div_const _
  unfold clusterAverage
  rw [lintegral_tsum fun A => ((hm A).indicator (measurableSet_cluster_eq 0 A)).aemeasurable,
    lintegral_comp_cluster_eq_tsum hβ (fun K => finLift (expec L β g) K / size K)]
  refine tsum_congr fun A => ?_
  let C : Set Config := {ω | cluster ω 0 = (A : Set Site)}
  have hC : MeasurableSet C := measurableSet_cluster_eq 0 A
  rw [lintegral_indicator hC, finLift_coe]
  simp_rw [show ∀ ω, U ω A = g A (closeAt A ω) / size A by simp [U, finLift_coe]]
  simp only [div_eq_mul_inv]
  have hm' := (hmG A).comp (measurable_closeAt A)
  rw [lintegral_mul_const _ (show Measurable (fun ω => g A (closeAt A ω)) from hm'),
    Z6.integral_on_cluster L β A (hc A) _ (hmG A), mul_assoc]
  rfl

theorem row_out (F : Site → Site → Config → ℝ≥0∞)
    (A : Finset Site) (ω : Config) (h : cluster ω 0 = (A : Set Site)) (G : Site → ℝ≥0∞)
    (e : ∀ a, cluster ω a = (A : Set Site) → ∀ b, F a b ω = if b ∈ A then 0 else G b) :
    rowSum L F ω = ∑' b : ↥((A : Set Site)ᶜ), ENNReal.ofReal (attachWeight L A b) * G b := by
  unfold rowSum weighted
  rw [h, tsum_comm, tsum_subtype (A : Set Site)ᶜ (fun b => ENNReal.ofReal (attachWeight L A b) * G b)]
  refine tsum_congr fun b => ?_
  have ha (a : (A : Set Site)) : cluster ω a = (A : Set Site) :=
    (cluster_eq_of_mem (show (a : Site) ∈ cluster ω 0 from h.symm ▸ a.2)).trans h
  simp_rw [e _ (ha _) b]
  by_cases hb : b ∈ A
  · simp [hb]
  rw [indicator_of_mem (show b ∈ (A : Set Site)ᶜ from hb)]
  simp_rw [ite_eq_right hb, ENNReal.tsum_mul_right, Auxiliary819.weight_eq]
end Z6.Auxiliary857
