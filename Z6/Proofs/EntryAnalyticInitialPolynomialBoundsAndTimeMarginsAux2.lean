module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import Z6.Proofs.EntryAnalyticInitialPolynomialBoundsAndTimeMarginsAux
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.RootedLaw
import Z6.Foundations.Rerooting
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Bridge.Law

/-!
# Polynomial bounds for two marked sites on the initial cycle

Use the coarse regime at the initial time for the scaled weak norm, the spatial scale and the
lower bounds on the normalizing factors. Charge one spatial displacement at a time to preserve
three unweighted factors on the closed diagram, including when both marks lie in one cluster.
-/

public section

open MeasureTheory Filter Set UnitAddTorus
open Classical
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate
namespace Z6
namespace Auxiliary1055
open Auxiliary523 DiscreteConvolution
variable {L : ℕ} {β : ℝ≥0}

private noncomputable def radius (L : ℕ) (β : ℝ≥0) :=
  1 + ENNReal.ofReal (entryQJ L) + ENNReal.ofReal (xiSqReal L β)

private noncomputable def W (L : ℕ) (β : ℝ≥0) (z : Site) :=
  radius L β + ‖latticeEuclid z‖ₑ ^ 2

private theorem W_neg (z : Site) : W L β (-z) = W L β z := by
  have he : latticeEuclid (-z) = -latticeEuclid z := by ext i; simp [latticeEuclid]
  simp [W, he]

private theorem W_add (z y : Site) : W L β (z+y) ≤ 2 * (W L β z + W L β y) := by
  have he : latticeEuclid (z + y) = latticeEuclid z + latticeEuclid y := by
    ext i; simp [latticeEuclid]
  have h : ‖latticeEuclid (z+y)‖ₑ ^ 2 ≤ 2 * (‖latticeEuclid z‖ₑ ^ 2 + ‖latticeEuclid y‖ₑ ^ 2) := by
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    conv_rhs => lhs; rw [← ENNReal.ofReal_ofNat (n := 2)]
    rw [← ENNReal.ofReal_mul (by norm_num), he]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖latticeEuclid z‖ - ‖latticeEuclid y‖)]))
  unfold W
  rw [add_add_add_comm, mul_add]
  exact add_le_add (by rw [two_mul]; exact le_add_right le_self_add) h

private theorem W_tau (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    ∑' y, W L β y * twoPoint L β y ≤ 2 * radius L β * susceptibility L β := by
  have he : spatialSecondMoment L β = ENNReal.ofReal (xiSqReal L β) * susceptibility L β := by
    rw [xiSqReal, Real.toNNReal_coe, chiReal_coe, ← ENNReal.toReal_div,
      ENNReal.ofReal_toReal (ENNReal.div_ne_top (spatialSecondMoment_lt_top hb).ne
        (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'),
      ENNReal.div_mul_cancel (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
        (susceptibility_lt_top hb).ne]
  simp only [W, add_mul, tsum_add, ENNReal.tsum_mul_left, tsum_twoPoint,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← Auxiliary519.spatial_moment_series]
  rw [he, two_mul, add_mul]
  exact add_le_add le_rfl (mul_le_mul_left (le_add_self) _)

private theorem Good.add {t f g : Site → ℝ≥0∞} {k : ℕ} {a b : ℝ≥0∞} (hf : Good t f k a) (hg : Good t g k b) :
    Good t (fun z => f z + g z) k (a+b) := by
  intro u z
  rw [conv_eq, add_mul]
  simp only [add_mul, tsum_add]
  simpa only [conv_eq] using add_le_add (hf u z) (hg u z)

private theorem Good.mul {t f : Site → ℝ≥0∞} {k : ℕ} {a : ℝ≥0∞} (hf : Good t f k a) (c : ℝ≥0∞) :
    Good t (fun z => c * f z) k (c*a) := by
  intro u z
  rw [conv_eq, mul_assoc]
  simp only [mul_assoc, ENNReal.tsum_mul_left]
  simpa only [conv_eq] using mul_le_mul_right (hf u z) c

private theorem Good.le {t f g : Site → ℝ≥0∞} {k : ℕ} {a b : ℝ≥0∞} (hf : Good t f k a) (h : ∀ z, g z ≤ f z) (ha : a ≤ b) :
    Good t g k b := by
  intro u z
  exact (conv_mono h (fun _ => le_rfl) z).trans
    ((hf u z).trans (mul_le_mul_left ha _))

private theorem tau (t : Kernel) : Good t t 1 1 := by
  intro u z
  rw [one_mul, cp_one]
  exact le_iSup _ z

private noncomputable def weighted (L : ℕ) (β : ℝ≥0) (x : Site) :=
  W L β x * twoPoint L β x

private theorem shifted (hb : (β : ℝ≥0∞) < criticalIntensity L) (a : Site) :
    ∑' x, W L β (a-x) * twoPoint L β (a-x) ≤ 2 * radius L β * susceptibility L β :=
  ((Equiv.subLeft a).tsum_eq (weighted L β)).le.trans (W_tau hb)

private theorem W_three (a b c : Site) :
    W L β (a+b+c) ≤ 4 * (W L β a + W L β b + W L β c) := by
  refine (W_add _ _).trans ((mul_le_mul_right (add_le_add_left (W_add _ _) _) _).trans ?_)
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc, mul_add (2 : ℝ≥0∞) (_ + _) (W L β c)]
  exact mul_le_mul_right (add_le_add_right (le_mul_of_one_le_left' (by norm_num)) _) _

private theorem bridge (hb : (β : ℝ≥0∞) < criticalIntensity L) (a b : Site) :
    let t := twoPoint L β
    ∑' x, ∑' y, t (a-x) * t (b-y) * W L β (y-x) ≤
      20 * susceptibility L β ^ 2 * W L β (b-a) := by
  intro t
  let X := susceptibility L β
  let w := W L β
  have h (x y : Site) : w (y-x) ≤ 4 * (w (a-x) + w (b-a) + w (b-y)) := by
    have e := W_three (L := L) (β := β) (a-x) (b-a) (-(b-y))
    rwa [show a-x+(b-a)+-(b-y) = y-x by abel, W_neg] at e
  have hs (d : Site) : ∑' x, w (d-x) * t (d-x) ≤ 2 * w (b-a) * X :=
    (shifted hb d).trans (mul_le_mul_left (mul_le_mul_right le_self_add _) _)
  have hm (d : Site) : ∑' x, t (d-x) = X := Auxiliary473.tsum_sub_left L β d
  refine le_trans (b := ∑' x, ∑' y, 4 * (w (a-x) * t (a-x) * t (b-y) +
      w (b-a) * t (a-x) * t (b-y) + t (a-x) * (w (b-y) * t (b-y))))
    (tsum_le_tsum fun x => tsum_le_tsum fun y =>
      (mul_le_mul_right (h x y) _).trans_eq (by ring)) ?_
  simp only [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hm]
  exact (mul_le_mul_right (add_le_add (add_le_add (mul_le_mul_left (hs a) _) le_rfl)
    (mul_le_mul_right (hs b) _)) _).trans_eq (by unfold X w; ring)

private noncomputable def single (L : ℕ) (β : ℝ≥0) : Test := fun u y A =>
  ∑' x : A, (W L β (x.val-u) + W L β (y-u))
private noncomputable def double (L : ℕ) (β : ℝ≥0) : Test := fun _ _ A => links A A (W L β)

private theorem mean_single (L : ℕ) (β : ℝ≥0) (z : Site) :
    mean L β (single L β) z = ∑' x, percolationMeasure L β
      {ω | x ∈ cluster ω 0 ∧ z ∈ cluster ω 0} * (W L β x + W L β z) := by
  let S := fun x : Site => {ω : Config | x ∈ cluster ω 0 ∧ z ∈ cluster ω 0}
  have hs (x) : MeasurableSet (S x) := (measurableSet_mem_cluster x).inter (measurableSet_mem_cluster z)
  let F := fun x => (S x).indicator (fun _ => W L β x + W L β z)
  trans ∫⁻ ω, ∑' x, F x ω ∂percolationMeasure L β
  · apply lintegral_congr; intro ω
    by_cases h : z ∈ cluster ω 0
    · simp only [evalT, mem_cluster_self, h, and_self, single, sub_zero]
      rw [tsum_subtype _ (fun x => W L β x + W L β z)]
      exact tsum_congr fun x => by simp [F,S,indicator_apply,h]
    simp [evalT,F,S,h]
  rw [lintegral_tsum (fun x => (measurable_const.indicator (hs x)).aemeasurable)]
  exact tsum_congr fun x => by rw [lintegral_indicator_const (hs x), mul_comm]

private theorem mean_double (L : ℕ) (β : ℝ≥0) (z : Site) :
    mean L β (double L β) z = ∑' x, ∑' y, percolationMeasure L β
      {ω | x ∈ cluster ω 0 ∧ y ∈ cluster ω 0 ∧ z ∈ cluster ω 0} * W L β (y-x) := by
  let S := fun x y : Site => {ω : Config | x ∈ cluster ω 0 ∧ y ∈ cluster ω 0 ∧ z ∈ cluster ω 0}
  have hs (x y) : MeasurableSet (S x y) := (measurableSet_mem_cluster x).inter
    ((measurableSet_mem_cluster y).inter (measurableSet_mem_cluster z))
  let F := fun x y => (S x y).indicator (fun _ => W L β (y-x))
  have hf (x y) : Measurable (F x y) := measurable_const.indicator (hs x y)
  trans ∫⁻ ω, ∑' x, ∑' y, F x y ω ∂percolationMeasure L β
  · apply lintegral_congr; intro ω
    by_cases h : z ∈ cluster ω 0
    · simp [evalT,mem_cluster_self,h,double,links]
      rw [tsum_subtype _ (fun x => ∑' y : cluster ω 0, W L β (y.val-x))]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ cluster ω 0
      · rw [indicator_of_mem hx, tsum_subtype _ (fun y => W L β (y-x))]
        exact tsum_congr fun y => by simp [F,S,indicator_apply,h,hx]
      simp [hx,F,S]
    simp [evalT,F,S,h]
  rw [lintegral_tsum (fun x => (Measurable.tsum (hf x)).aemeasurable)]
  refine tsum_congr fun x => ?_
  rw [lintegral_tsum (fun y => (hf x y).aemeasurable)]
  exact tsum_congr fun y => by rw [lintegral_indicator_const (hs x y), mul_comm]

private theorem close_empty (ω : Config) : closeAt ∅ ω = ω := by
  funext e; simp [closeAt]

private theorem single_good (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    Good (twoPoint L β) (mean L β (single L β)) 1
      (100 * radius L β * susceptibility L β ^ 2) := by
  let t := twoPoint L β
  let X := susceptibility L β
  let w := W L β
  have hw : Good t (weighted L β) 0 (2 * radius L β * X) := Good.mass (W_tau hb)
  refine ((((hw.conv (tau t)).add ((tau t).conv hw)).mul (8 * X))).le ?_ ?_
  · intro z
    rw [mean_single]
    have h := (tree_graph_bounds L β ∅).2.1
    simp only [close_empty] at h
    refine le_trans (tsum_le_tsum fun x => mul_le_mul_left (h 0 x z) _) ?_
    simp only [← ENNReal.tsum_mul_right,sub_zero]
    rw [tsum_comm, conv_eq, conv_eq, ← tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    have he (x : Site) : w x + w z ≤ 2 * (w a + w (a-x)) + 2 * (w a + w (z-a)) := by
      simpa only [add_neg_cancel_left, show a + -(a-x) = x by abel,
        show a + (z-a) = z by abel,W_neg] using
        add_le_add (W_add (L := L) (β := β) a (-(a-x))) (W_add a (z-a))
    rw [Auxiliary13.twoPoint_sub_comm L β a z]
    refine le_trans (b := ∑' x, t a * t (z-a) *
      ((4*w a+2*w (z-a))*t (a-x)+2*(w (a-x)*t (a-x))))
      (tsum_le_tsum fun x => (mul_le_mul_right (he x) _).trans_eq (by unfold t; ring)) ?_
    rw [ENNReal.tsum_mul_left,tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,
      show ∑' x, t (a-x) = X from Auxiliary473.tsum_sub_left L β a]
    have H := (shifted hb a).trans (mul_le_mul_left (mul_le_mul_right
      (show radius L β ≤ w a from le_self_add) 2) X)
    refine (mul_le_mul_right (add_le_add_right (mul_le_mul_right H 2) _) _).trans ?_
    unfold weighted t w X
    ring_nf
    gcongr; norm_num
  · unfold X; ring_nf; gcongr; norm_num

private theorem branch (hb : (β : ℝ≥0∞) < criticalIntensity L) (a b z : Site) :
    let t := twoPoint L β
    let w := W L β
    let X := susceptibility L β
    (∑' x, ∑' y, (t a * t (a-z) * t (b-a) * t (b-x) * t (b-y) +
        t a * t (a-y) * t (b-a) * t (b-x) * t (b-z) +
        t a * t (a-x) * t (b-a) * t (b-y) * t (b-z)) * w (y-x)) ≤
      20 * X^2 * radius L β * (t a * t (a-z) * t (b-a)) +
      40 * X^2 * (t a * (weighted L β (b-a) * t (b-z))) := by
  intro t w X
  let T := fun c d : Site => ∑' x, ∑' y, t (c-x) * t (d-y) * w (y-x)
  have h (c d : Site) : T c d ≤ 20 * X^2 * w (d-c) := bridge hb c d
  refine le_trans (b := t a * t (a-z) * t (b-a) * T b b +
      t a * t (b-a) * t (b-z) * T b a + t a * t (b-a) * t (b-z) * T a b) ?_ ?_
  · unfold T
    simp only [← ENNReal.tsum_mul_left, ← tsum_add]
    exact (tsum_congr fun _ => tsum_congr fun _ => by ring).le
  refine (add_le_add (add_le_add (mul_le_mul_right (h b b) _) (mul_le_mul_right (h b a) _))
    (mul_le_mul_right (h a b) _)).trans_eq ?_
  have hz : W L β 0 = radius L β := by
    have h0 : latticeEuclid 0 = 0 := by ext; simp [latticeEuclid]
    simp [W,h0]
  unfold w
  rw [sub_self,hz,← neg_sub b a,W_neg]
  unfold weighted t
  ring

private theorem double_good (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    Good (twoPoint L β) (mean L β (double L β)) 2
      (100 * radius L β * susceptibility L β ^ 3) := by
  let t := twoPoint L β
  let X := susceptibility L β
  have hw : Good t (weighted L β) 0 (2 * radius L β * X) := Good.mass (W_tau hb)
  refine ((((tau t).conv (tau t)).mul (20 * X^3 * radius L β)).add
    (((tau t).conv (hw.conv (tau t))).mul (40 * X^2))).le ?_ (by unfold X; exact le_of_eq (by ring))
  intro z
  rw [mean_double]
  have h := (tree_graph_bounds L β ∅).2.2
  simp only [close_empty] at h
  refine le_trans (tsum_le_tsum fun x => tsum_le_tsum fun y => mul_le_mul_left (h 0 x y z) _) ?_
  simp only [← ENNReal.tsum_mul_right, sub_zero]
  rw [Auxiliary473.tsum_four]
  refine (tsum_le_tsum fun a => tsum_le_tsum fun b => branch hb a b z).trans_eq ?_
  simp only [tsum_add, ENNReal.tsum_mul_left]
  rw [conv_eq, conv_eq]
  congr 1
  · simp only [show ∀ a, ∑' b, twoPoint L β (b-a) = X from Auxiliary473.tsum_sub_right L β,
      ENNReal.tsum_mul_right]
    unfold t
    rw [← Auxiliary473.tau2_eq, conv_eq]
    ring
  · congr 1
    refine tsum_congr fun a => ?_
    rw [conv_eq, ← (Equiv.addRight a).tsum_eq]
    congr 1
    refine tsum_congr fun b => ?_
    simp only [Equiv.coe_addRight,add_sub_cancel_right,show z-a-b = z-(b+a) by abel]
    rw [Auxiliary13.twoPoint_sub_comm L β (b+a) z]

private theorem subset_sum {A B : Set Site} (h : A ⊆ B) (f : Site → ℝ≥0∞) :
    ∑' x : A, f x ≤ ∑' x : B, f x :=
  CompleteLattice.summable.tsum_le_tsum_of_inj (Set.inclusion h) (Set.inclusion_injective h)
    (fun _ _ => zero_le) (fun _ => le_rfl) CompleteLattice.summable

private noncomputable def test (L : ℕ) (β : ℝ≥0) (P : Prop) (d : ℕ) : Test :=
  if P then
    if d = 0 then fun u y _ => W L β (y-u)
    else if d = 1 then single L β else double L β
  else
    if d = 0 then fun _ _ _ => 1
    else if d = 1 then fun _ _ A => A.encard else fun _ _ _ => 0

private theorem valid (L : ℕ) (β : ℝ≥0) (P : Prop) (d : ℕ) : Valid (test L β P d) := by
  have hs : Valid (single L β) := by
    constructor
    · exact fun u y _ _ h => subset_sum h (fun x => W L β (x-u) + W L β (y-u))
    intro u y z A
    unfold single
    rw [← (Equiv.Set.image (· + z) A (add_left_injective z)).tsum_eq]
    exact tsum_congr fun x => by
      change W L β (x.val+z-(u+z)) + _ = _
      rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  have hd : Valid (double L β) := by
    constructor
    · intro u y A B h
      exact (subset_sum h (fun x => ∑' y : A, W L β (y.val-x))).trans
        (tsum_le_tsum fun x => subset_sum h (fun y => W L β (y-x.val)))
    intro u y z A
    unfold double links
    rw [← (Equiv.Set.image (· + z) A (add_left_injective z)).tsum_eq]
    refine tsum_congr fun x => ?_
    rw [← (Equiv.Set.image (· + z) A (add_left_injective z)).tsum_eq]
    exact tsum_congr fun y => by
      change W L β (y.val+z-(x.val+z)) = _
      rw [add_sub_add_right_eq_sub]
  have hc : Valid (fun _ _ A => A.encard) :=
    ⟨fun _ _ _ _ h => ENat.toENNReal_mono (Set.encard_mono h),
      fun _ _ z A => by dsimp only; rw [(add_left_injective z).encard_image]⟩
  unfold test
  split_ifs <;> first | exact hs | exact hd | exact hc |
    exact ⟨fun _ _ _ _ _ => le_rfl, fun _ _ _ _ => by simp⟩

private theorem basic (L : ℕ) (β : ℝ≥0) (f : Kernel) (z : Site) :
    mean L β (fun u y _ => f (y-u)) z = f z * twoPoint L β z := by
  refine Eq.trans ?_ (lintegral_indicator_const (measurableSet_mem_cluster z) (f z))
  exact lintegral_congr fun ω => by simp [evalT,mem_cluster_self,indicator_apply]

private theorem tests_good (hb : (β : ℝ≥0∞) < criticalIntensity L) (P : Prop) [Decidable P] (d : ℕ) (hd : d ≤ 2) :
    Good (twoPoint L β) (mean L β (test L β P d)) (d + if P then 0 else 1)
      (susceptibility L β ^ d * if P then 100 * radius L β * susceptibility L β else 1) := by
  let t := twoPoint L β
  let X := susceptibility L β
  let R := radius L β
  by_cases h : P
  · interval_cases d <;> simp [test,h]
    · have hw : Good t (weighted L β) 0 (2 * R * X) := Good.mass (W_tau hb)
      exact hw.le (fun z => (basic L β (W L β) z).le)
        (mul_le_mul_left (mul_le_mul_left (by norm_num) _) _)
    · exact (single_good hb).le (fun _ => le_rfl) (le_of_eq (by ring))
    · exact (double_good hb).le (fun _ => le_rfl) (le_of_eq (by ring))
  interval_cases d <;> simp [test,h]
  · exact (tau t).le (fun z => by simpa only [one_mul] using (basic L β (fun _ => 1) z).le) le_rfl
  · refine (((tau t).conv (tau t)).mul X).le (fun z => ?_) (by simp [X])
    have he : mean L β (fun _ _ A => A.encard) z = volumeMarkedTwoPoint L β z := by
      rw [volumeMarkedTwoPoint, ← lintegral_indicator (measurableSet_mem_cluster z)]
      exact lintegral_congr fun ω => by simp [evalT,mem_cluster_self,indicator_apply]
    rw [he]
    exact (entry_marked_two_point_tree_bounds hb z).1
  · intro u z
    simp only [conv_eq,mean,evalT,ite_self,lintegral_zero,zero_mul,tsum_zero,zero_le]

private theorem jump (hL : 1 ≤ L) {x : Site} (hx : JE L x ≠ 0) :
    W L β x ≤ 7 * radius L β := by
  have hbox : x ≠ 0 ∧ ∀ i, |x i| ≤ (L : ℤ) := by
    by_contra h
    exact hx (by simp [JE,interaction_eq_ite,h])
  have hs : ‖latticeEuclid x‖ ^ 2 ≤ 6 * entryQJ L := by
    rw [norm_sq_latticeEuclid]
    refine (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 6))) =>
      show ((x i : ℤ) : ℝ)^2 ≤ entryQJ L from le_trans ?_ (sq_le_entryQJ hL))).trans_eq (by simp)
    rw [← sq_abs]; gcongr; exact_mod_cast hbox.2 i
  rw [W, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine (add_le_add_right (ENNReal.ofReal_le_ofReal hs) _).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact (add_le_add_right (mul_le_mul_right
    (show ENNReal.ofReal (entryQJ L) ≤ radius L β from le_add_right le_add_self) 6) _).trans_eq
    (by ring)

variable {n : ℕ} [NeZero n]

private theorem distance (hL : 1 ≤ L) (p : Fin n → Pair)
    (he : ∀ j, JE L ((p (finRotate _ j)).1 - (p j).2) ≠ 0)
    (x : Site) (T : ℝ≥0∞) (hx : W L β (x-(p 0).1) ≤ T)
    (ht : ∀ j, W L β ((p j).2-(p j).1) ≤ T) (i : Fin n) :
    W L β ((p i).1-x) ≤ 36 ^ i.val * T := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    induction i using Fin.induction with
    | zero =>
      rw [← neg_sub, W_neg]
      simpa using hx
    | succ j ih =>
      have hj := he j.castSucc
      rw [show finRotate (m+1) j.castSucc = j.succ from finRotate_of_lt j.isLt] at hj
      have hT : T ≤ 36 ^ j.val * T := le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))
      have hJ := (jump (β := β) hL hj).trans (mul_le_mul_right
        ((show radius L β ≤ W L β ((p j.castSucc).2-(p j.castSucc).1) from le_self_add).trans
          ((ht _).trans hT)) _)
      rw [show (p j.succ).1-x = (p j.succ).1-(p j.castSucc).2 +
        ((p j.castSucc).2-(p j.castSucc).1) + ((p j.castSucc).1-x) by abel]
      exact (W_three _ _ _).trans ((mul_le_mul_right
        (add_le_add (add_le_add hJ ((ht _).trans hT)) ih) _).trans_eq
          (by simp only [Fin.val_succ,Fin.val_castSucc,pow_succ]; ring))

private def degree (i j : Fin n) : ℕ :=
  (if j = 0 then 1 else 0) + if j = i then 1 else 0

private noncomputable def charge (L : ℕ) (β : ℝ≥0) (p : Fin n → Pair)
    (i c : Fin n) (x y : Site) :=
  let d := W L β ((p c).2-(p c).1)
  if c = 0 then W L β (x-(p c).1) + d else if c = i then W L β (y-(p c).1) + d else d

private theorem spatial (hL : 1 ≤ L) (p : Fin n → Pair)
    (he : ∀ j, JE L ((p (finRotate _ j)).1 - (p j).2) ≠ 0)
    (x y : Site) (i : Fin n) (hi : i ≠ 0) :
    W L β (y-x) ≤ 36 ^ (n+1) * ∑ c, charge L β p i c x y := by
  let T := ∑ c, charge L β p i c x y
  have h (c) : charge L β p i c x y ≤ T := Finset.single_le_sum (f := fun j => charge L β p i j x y) (fun _ _ => zero_le) (Finset.mem_univ c)
  have hx : W L β (x-(p 0).1) ≤ T := by
    refine le_trans ?_ (h 0); simp [charge]
  have hy : W L β (y-(p i).1) ≤ T := by
    refine le_trans ?_ (h i); simp [charge,hi]
  have ht (j) : W L β ((p j).2-(p j).1) ≤ T := by
    refine le_trans ?_ (h j); unfold charge; dsimp only
    split_ifs <;> simp
  have hT : T ≤ 36 ^ n * T := le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))
  have H := (distance hL p he x T hx ht i).trans
    (mul_le_mul_left (pow_le_pow_right' (by norm_num) i.isLt.le) _)
  rw [show y-x = y-(p i).1 + ((p i).1-x) by abel]
  refine (W_add _ _).trans ((mul_le_mul_right (add_le_add (hy.trans hT) H) _).trans ?_)
  rw [pow_succ',mul_assoc (36 : ℝ≥0∞)]
  exact le_trans (b := 4 * (36^n * T)) (le_of_eq (by ring)) (mul_le_mul_left (by norm_num) _)

private theorem charge_eq (L : ℕ) (β : ℝ≥0) (A : Tuple n) (p : Fin n → Pair)
    (i c : Fin n) (hi : i ≠ 0) :
    (∑' x : (A 0 : Set Site), ∑' y : (A i : Set Site), charge L β p i c x.val y.val) =
    ∏ j, test L β (j=c) (degree i j) (p j).1 (p j).2 (A j) := by
  let a := fun j : Fin n => ((A j).card : ℝ≥0∞)
  let d := test L β True (degree i c) (p c).1 (p c).2 (A c)
  have he (j : Fin n) : test L β (j=c) (degree i j) (p j).1 (p j).2 (A j) =
      (if j = c then d else 1) * ((if j = 0 then (if j=c then 1 else a j) else 1) *
        (if j = i then (if j=c then 1 else a j) else 1)) := by
    by_cases hc : j = c
    · subst j; simp [d]
    by_cases hz : j = 0
    · subst j; simp [test,degree,hc,Ne.symm hi,a]
    by_cases hj : j = i
    · subst j; simp [test,degree,hc,hi,a]
    simp [test,degree,hc,hz,hj]
  simp only [he, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  by_cases hc : c = 0
  · subst c
    simp [charge,d,test,degree,hi,Ne.symm hi,a,single,Finset.mul_sum,mul_add,mul_comm]
  by_cases hc' : c = i
  · subst c
    simp [charge,d,test,degree,hi,Ne.symm hi,a,single,mul_comm]
  simp [charge,d,test,degree,hc,hc',Ne.symm hc,Ne.symm hc',a,mul_comm,mul_left_comm,mul_assoc]

private theorem pointwise (hL : 1 ≤ L) (i : Fin n) (A : Tuple n) (p : Fin n → Pair)
    (he : ∀ j, JE L ((p (finRotate _ j)).1 - (p j).2) ≠ 0) :
    links (A 0) (A i) (W L β) ≤ 36 ^ (n+1) *
      ∑ c, ∏ j, test L β (j=c) (degree i j) (p j).1 (p j).2 (A j) := by
  by_cases hi : i = 0
  · subst i
    refine le_trans ?_ (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun c =>
      ∏ j, test L β (j=c) (degree 0 j) (p j).1 (p j).2 (A j)) (fun _ _ => zero_le)
        (Finset.mem_univ (0 : Fin n)))
    rw [Finset.prod_eq_single 0]
    · simp [test,degree,double]
    · intro j _ hj; simp [test,degree,hj]
    simp
  refine (tsum_le_tsum fun x : (A 0 : Set Site) => tsum_le_tsum fun y : (A i : Set Site) =>
    spatial (β := β) hL p he x.val y.val i hi).trans_eq ?_
  simp only [ENNReal.tsum_mul_left,Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun c _ => charge_eq L β A p i c hi)

private theorem raw (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < xiSqReal L β) (i : Fin n) {D : ℝ}
    (hh : (⨆ x, (cp (twoPoint L β) (n+1) ⋆ᵣ₊ JE L) x) ≤
      susceptibility L β ^ (n-2) * ENNReal.ofReal (D^7) ^ 2) :
    let X := susceptibility L β
    let E := 36 ^ (n+1) * (n * (X^2 * (100 * radius L β * X) *
      (X ^ (n-2) * ENNReal.ofReal (D^7) ^ 2)))
    cycleSum L β n (markVector [0,i]) < ⊤ ∧ ContDiffAt ℝ 2 (phasedCycleSum L β n i) 0 ∧
    ENNReal.ofReal (xiSqReal L β) * cycleSum L β n (markVector [0,i]) ≤ E ∧
    |(Laplacian.laplacian (phasedCycleSum L β n i) 0).re| ≤ 6 * E.toReal := by
  intro X E
  have hdeg : ∑ j, degree i j = 2 := by simp [degree,Finset.sum_add_distrib]
  refine estimate hL hb i (W L β) _ (36 ^ (n+1)) (X^2 * (100 * radius L β * X)) _
    (ENNReal.ofReal_ne_zero_iff.mpr hx)
    (fun z => ⟨le_add_right le_add_self,add_le_add_left (le_add_right le_self_add) _⟩)
    (fun c j => test L β (j=c) (degree i j))
    (fun c j => degree i j + if j=c then 0 else 1)
    (fun c j => X ^ degree i j * if j=c then 100 * radius L β * X else 1)
    (fun _ _ => valid _ _ _ _) (fun c j => tests_good hb (j=c) (degree i j) (by unfold degree; split_ifs <;> decide))
    ?_ ?_ hh (pointwise hL i) ?_
  · intro c
    rw [Finset.sum_add_distrib,hdeg]
    have hs : (∑ j : Fin n, if j=c then 0 else 1) + (∑ j : Fin n, if j=c then 1 else 0) = n := by
      rw [← Finset.sum_add_distrib]
      simp [show ∀ j : Fin n, (if j=c then 0 else 1) + (if j=c then 1 else 0) = (1 : ℕ) by intro j; split <;> simp]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hs
    omega
  · intro c
    simp only [Finset.prod_ite_eq',Finset.mem_univ,ite_true,le_refl,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hdeg]
  · have : X ≠ ⊤ := (susceptibility_lt_top hb).ne
    unfold radius; finiteness

private theorem radius_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : 1/2 ≤ flowS L β / entryQJ L) :
    chiReal L β / 2 ≤ xiSqReal L β ∧ (radius L β).toReal ≤ 5 * xiSqReal L β := by
  have hq := Auxiliary519.qpos hL
  have h1 : 1 ≤ entryQJ L := by
    rw [entryQJ_eq, entryJ, ← div_eq_mul_inv]
    apply (one_le_div (by exact_mod_cast rangeCount_pos hL : (0 : ℝ) < rangeCount L)).mpr
    rw [rangeCount_cast]
    have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
    exact (sub_le_self _ zero_le_one).trans (le_mul_of_one_le_left (by positivity)
      (by nlinarith only [hl, sq_nonneg (L : ℝ)]))
  have hc := one_le_chiReal (L := L) (β := β) (by simpa using hb)
  have h := (le_div_iff₀ (zero_lt_one.trans_le hc)).mp ((le_div_iff₀ hq).mp hs)
  have hh := (le_mul_of_one_le_right (by positivity : 0 ≤ 1 / 2 * entryQJ L) hc).trans h
  have hx : 0 < xiSqReal L β := by linarith
  refine ⟨by nlinarith only [h,mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hc)], ?_⟩
  rw [radius, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_one,
    ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hx.le]
  linarith

private theorem units {c : ℝ} (hc : 0 < c) (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 1/2 ≤ flowG L β) (hl : c * entryJ L ≤ flowLambda L β) {k r : ℕ} (hr : r ≤ k)
    {d a x : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (h : |x| ≤ a * chiReal L β ^ (r+1) * d) :
    |x / (cycleUnitU L β r * d)| ≤ a * (2 ^ k / (c * entryJ L)) := by
  have hj := entryJ_pos hL
  have ht := chiReal_pos (L := L) (β := β) (by simpa using hb)
  have hG : 0 < flowG L β := lt_of_lt_of_le (by norm_num) hg
  have hv := (mul_pos hc hj).trans_le hl
  have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  rw [abs_div, abs_of_pos (mul_pos hu hd), div_le_iff₀ (mul_pos hu hd), ← mul_assoc _ (cycleUnitU L β r)]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hd.le)
  rw [mul_assoc, cycleUnitU]
  apply mul_le_mul_of_nonneg_left _ ha
  have hg' : 1 ≤ 2 ^ k * flowG L β ^ r := by
    refine le_trans (b := 2 ^ r * flowG L β ^ r) ?_ (by gcongr; norm_num)
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), pow_succ]
  calc
    _ ≤ chiReal L β ^ r * chiReal L β * flowLambda L β * (2 ^ k * flowG L β ^ r) :=
      (mul_le_mul_of_nonneg_left hl (by positivity)).trans (le_mul_of_one_le_right (by positivity) hg')
    _ = _ := by ring

private noncomputable def factor (k : ℕ) : ℝ := 36 ^ (k+1) * k * 500

private theorem normalized {c D : ℝ} (hc : 0 < c) (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 1/2 ≤ flowG L β) (hl : c * entryJ L ≤ flowLambda L β) (hd : 0 < D)
    (hs : 1/2 ≤ flowS L β / entryQJ L)
    (hh : (⨆ x, (cp (twoPoint L β) (n+1) ⋆ᵣ₊ JE L) x) ≤
      susceptibility L β ^ (n-2) * ENNReal.ofReal (D^7) ^ 2)
    (i : Fin n) {k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) :
    cycleSum L β n (markVector [0,i]) < ⊤ ∧
    ContDiffAt ℝ 2 (phasedCycleSum L β n i) 0 ∧
    |normalizedCycleSum L β n (markVector [0,i])| + |spatialCycleCoeff L β n i| ≤
      7 * (factor k * D^14) * (2 ^ k / (c * entryJ L)) := by
  have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
  obtain ⟨hx,hr⟩ := radius_bound hL hb hs
  have hp := (half_pos hχ).trans_le hx
  obtain ⟨hf,hc2,hm,hd2⟩ := raw hL hb hp i hh
  refine ⟨hf,hc2,?_⟩
  let X := susceptibility L β
  let E := 36 ^ (n+1) * (n * (X^2 * (100 * radius L β * X) *
      (X ^ (n-2) * ENNReal.ofReal (D^7) ^ 2)))
  have hE : E ≠ ⊤ := by
    have : X ≠ ⊤ := (susceptibility_lt_top hb).ne
    unfold E radius; finiteness
  have h : E.toReal ≤ factor k * D^14 * chiReal L β ^ (n+1) * xiSqReal L β := by
    unfold E X
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,
      ← chiReal_coe,ENNReal.toReal_ofReal (by positivity : 0 ≤ D^7)]
    conv_rhs => rw [show n+1 = n-2+3 by omega,pow_add (chiReal L β)]
    unfold factor
    refine le_trans (b := 36 ^ (k+1) * (k * (chiReal L β^2 * (100 * (5*xiSqReal L β) *
      chiReal L β) * (chiReal L β ^ (n-2) * (D^7)^2)))) ?_ (by exact le_of_eq (by ring))
    gcongr; norm_num
  have ha : 0 ≤ factor k * D^14 := by unfold factor; positivity
  have hm' := (ENNReal.toReal_mono hE hm).trans h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,mul_comm (xiSqReal L β)] at hm'
  rw [normalizedCycleSum_two_marks,spatialCycleCoeff]
  have h₁ := units hc hL hb hg hl hk (d := 1) zero_lt_one ha
    (x := (cycleSum L β n (markVector [0,i])).toReal) (by
      rw [abs_of_nonneg ENNReal.toReal_nonneg,mul_one]
      exact le_of_mul_le_mul_right hm' hp)
  rw [mul_one] at h₁
  have h₂ := units hc hL hb hg hl hk hp (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) ha)
    (x := -(Laplacian.laplacian (phasedCycleSum L β n i) 0).re) (by
      rw [abs_neg]
      exact (hd2.trans (mul_le_mul_of_nonneg_left h (by norm_num))).trans_eq (by ring))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

private theorem absorb {L k : ℕ} {c D : ℝ} (hL : 1 ≤ L) (hc : 0 < c)
    (hd : D = (entryJ L)⁻¹) (hk : 7 * factor k * 2 ^ k / c ≤ D) :
    7 * (factor k * D^14) * (2 ^ k / (c * entryJ L)) ≤ entryJ L ^ (-(16:ℝ)) := by
  have hj := entryJ_pos hL
  have hd' : 0 < D := hd.symm ▸ inv_pos.mpr hj
  calc
    _ = (7 * factor k * 2^k / c) * D^15 := by rw [hd]; field_simp
    _ ≤ D * D^15 := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by rw [← pow_succ',hd,inv_pow,Real.rpow_neg hj.le]; norm_num

end Auxiliary1055

set_option linter.unusedVariables false in
open Auxiliary1055 in
theorem Auxiliary1055.c6_3_1_of_inputs
    (h_entry_coarse_early_regime :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m))) :
    ∃ Cb c : ℝ, 0 < Cb ∧ 0 < c ∧
    ∀ (rankMax : ℕ) (Klook f₁ f₂ : ℝ), 0 ≤ Klook → 0 ≤ f₁ → f₁ < f₂ → f₂ ≤ 1 →
    ∃ A > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let H := Real.log (1 / entryJ L)
      let gap := entryS0 L / 32 - Cb * entryR L
      let fractionGap := f₂ * entryS0 L - f₁ * entryS0 L
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L / 32 →
      let bound := entryJ L ^ (-A)
      (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ rankMax →
        (∀ i : Fin q, cycleSum L β q (markVector [0, i]) < ⊤ ∧
          ContDiffAt ℝ 2 (phasedCycleSum L β q i) 0 ∧
          |normalizedCycleSum L β q (markVector [0, i])| + |spatialCycleCoeff L β q i| ≤ bound)) := by
  obtain ⟨B,C,c,hB,hC,hc,N,hN,hcoarse,hclose,-,-⟩ := h_entry_coarse_early_regime
  refine ⟨B,c,hB,hc,?_⟩
  intro k K f₁ f₂ _ _ _ _
  obtain ⟨M,hM,h₁⟩ := hclose (1/2) (by norm_num)
  let F := 7 * factor k * 2 ^ k / c
  have hD : Tendsto (fun L : ℕ => (rangeCount L : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    exact tendsto_atTop_mono (fun L => (Nat.le_mul_of_pos_left L (by norm_num)).trans
      (two_mul_le_rangeCount L)) tendsto_id
  have hev : ∀ᶠ L : ℕ in atTop, M ≤ L ∧ 32*B ≤ Real.log (rangeCount L) ∧
      10 ≤ (rangeCount L : ℝ) ∧ Real.exp 2 ≤ rangeCount L ∧ 2*C ≤ rangeCount L ∧ F ≤ rangeCount L :=
    (eventually_ge_atTop M).and ((tendsto_log_rangeCount.eventually_ge_atTop _).and
      ((hD.eventually_ge_atTop _).and ((hD.eventually_ge_atTop _).and
        ((hD.eventually_ge_atTop _).and (hD.eventually_ge_atTop _)))))
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp hev
  refine ⟨16, by norm_num, N₀,hN.trans (hM.trans (h₀ _ le_rfl).1),?_⟩
  intro L hLL H gap fractionGap β hb ht bound q _ hq hqk i
  obtain ⟨hm,hlog,hd,he,hc',hk⟩ := h₀ L hLL
  have hL := hN.trans (hM.trans hm)
  let D := (rangeCount L : ℝ)
  have hd' : D = (entryJ L)⁻¹ := by simp [entryJ,D]
  have hpos : 0 < D := lt_of_lt_of_le (by norm_num) hd
  have hlog' : 0 ≤ Real.log D := le_trans (by positivity : 0 ≤ 32*B) hlog
  have hl : B * entryR L ≤ flowTime L β := by
    rw [ht,entryS0,entryR_eq]
    nlinarith only [mul_le_mul_of_nonneg_right hlog (by linarith : 0 ≤ 1 + Real.log D), hlog']
  have hu : flowTime L β ≤ entryS0 L := by rw [ht,entryS0]; nlinarith [sq_nonneg (entryR L)]
  have ht' : flowTime L β ≤ D := by
    have h := Real.quadratic_le_exp_of_nonneg hlog'
    rw [Real.exp_log hpos] at h
    rw [ht,entryS0_eq]
    change (1 + Real.log D) ^ 2 / 32 ≤ D
    nlinarith
  obtain ⟨hg,-,hw,hβ⟩ := hcoarse L (hM.trans hm)
  have hs : 1/2 ≤ flowS L β / entryQJ L := by
    have Hs := h₁ L hm β hb hl hu
    linarith [neg_le_abs (flowS L β / entryQJ L - 1),abs_nonneg (flowG L β - 1),
      abs_nonneg (flowV L β - 1)]
  have hlam := (hβ β hb hl hu).2.2.2.2.2.2.2.1
  have hh := height hL hb hd' hd he hc' ht' (radius_bound hL hb hs).1 (hw β hb hl hu) hC hq
  obtain ⟨hfin,hreg,hbound⟩ := normalized hc hL hb (hg β hb hl hu) hlam hpos hs hh i hq hqk
  exact ⟨hfin,hreg,hbound.trans (absorb hL hc hd' hk)⟩

end Z6
