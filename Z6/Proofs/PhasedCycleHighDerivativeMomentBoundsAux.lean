module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.CycleGeneratorChordBound
import all Z6.Proofs.CycleGeneratorChordBoundAux
import all Z6.Proofs.SmallClosingClusterShellsAux
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import Z6.Proofs.SelectingContactPivotalVolumeTail
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux2
import Z6.Proofs.TripleContactPairMoments
import all Z6.Proofs.JoiningPairRateMoment
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Assembly.SpatialMomentFlow
import Z6.Assembly.MomentGenerator
import Z6.Spatial.RangeLeCorrlengthHistory
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Proofs.DeletedPivotalScaledShellMomentsAux
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux4
import Z6.Spatial.PivotalPathSwitchingAux

/-! # Spatial weights in the two-contact collapse -/
public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6.Auxiliary1317
noncomputable section
open Auxiliary367
variable {L r m R : ℕ} {β : ℝ≥0} {ξ n : ℝ}
private def W (ξ : ℝ) (m : ℕ) (z : Site) := ENNReal.ofReal ((max 1 (‖latticeEuclid z‖ / ξ)) ^ m)
private def D (ξ n : ℝ) (m R : ℕ) (ω : Conf) (x v : Site) :=
  max ((max 1 (Auxiliary367.dist n ω x v)) ^ R) (W ξ m (v-x))
private theorem negW (ξ : ℝ) (m : ℕ) (x y : Site) : W ξ m (x-y) = W ξ m (y-x) := by
  have h : latticeEuclid (x-y) = -latticeEuclid (y-x) := by
    rw [← neg_sub]; ext; simp [latticeEuclid]
  rw [W, W, h, norm_neg]
private theorem W_one (ξ : ℝ) (m : ℕ) (z : Site) : 1 ≤ W ξ m z :=
  ENNReal.one_le_ofReal.mpr (one_le_pow₀ (le_max_left _ _))
private theorem W_step (hξ : 0 < ξ) (m : ℕ) (v x y w : Site) (hy : ‖latticeEuclid (y-x)‖ ≤ ξ) :
    W ξ m (w-v) ≤ ENNReal.ofReal (3^m) * max (W ξ m (v-x)) (W ξ m (w-y)) := by
  let a := max 1 (‖latticeEuclid (v-x)‖ / ξ)
  let b := max 1 (‖latticeEuclid (w-y)‖ / ξ)
  have ha : 1 ≤ a := le_max_left _ _
  have hb : 1 ≤ b := le_max_left _ _
  have hp : latticeEuclid (w-v) = latticeEuclid (w-y) + latticeEuclid (y-x) - latticeEuclid (v-x) := by
    ext; simp [latticeEuclid]
  have h : max 1 (‖latticeEuclid (w-v)‖ / ξ) ≤ 3 * max a b := by
    have h1 := (le_max_right 1 (‖latticeEuclid (v-x)‖ / ξ)).trans (le_max_left a b)
    have h2 := (le_max_right 1 (‖latticeEuclid (w-y)‖ / ξ)).trans (le_max_right a b)
    have h3 := (div_le_one hξ).mpr hy
    rw [hp]
    have h4 := div_le_div_of_nonneg_right ((norm_sub_le (latticeEuclid (w-y) + latticeEuclid (y-x))
      (latticeEuclid (v-x))).trans (add_le_add_left (norm_add_le _ _) _)) hξ.le
    rw [add_div, add_div] at h4
    apply max_le <;> linarith [le_max_left a b]
  have he : ENNReal.ofReal ((max a b)^m) ≤ max (W ξ m (v-x)) (W ξ m (w-y)) := by
    rcases max_choice a b with h|h <;> rw [h]
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine le_trans ?_ (mul_le_mul_right he _)
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h _)
private def F (ξ n : ℝ) (m R : ℕ) (ω : Conf) (y : Fin 2 → Site) (w : Site) :=
  D ξ n m R ω (y 0) w ^ 2 + D ξ n m R ω (y 1) w ^ 2
private def fac (m R : ℕ) : ℝ := 2 * 3^R * 3^m
private theorem poly_le (hr : r ≤ R) (ξ n : ℝ) (m : ℕ) (ω : Conf) (y : Fin 2 → Site) (w : Site) :
    poly r n ω (y 0) (y 1) w ≤
    ENNReal.ofReal (3^R) * max (D ξ n m R ω (y 0) w) (D ξ n m R ω (y 1) w) := by
  let a := max 1 (Auxiliary367.dist n ω (y 0) w)
  let b := max 1 (Auxiliary367.dist n ω (y 1) w)
  have h1 : 1 ≤ max a b := le_max_of_le_left (le_max_left _ _)
  have h2 : 1 + Auxiliary367.dist n ω (y 0) w + Auxiliary367.dist n ω (y 1) w ≤ 3 * max a b :=
    (add_le_add (add_le_add h1 (le_max_of_le_left (le_max_right _ _)))
      (le_max_of_le_right (le_max_right _ _))).trans_eq (by ring)
  refine (pow_le_pow_left₀ zero_le h2 _).trans ((pow_le_pow_right₀
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ≥0∞) ≤ 3) h1) (by omega : r-2 ≤ R)).trans ?_)
  rw [mul_pow, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  apply mul_le_mul_right
  rcases max_choice a b with h|h <;> rw [h]
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_right (le_max_left _ _)
private theorem split_le (hr : r ≤ R) (hξ : 0 < ξ) (n : ℝ) (m : ℕ) (ω : Conf)
    (x y : Fin 2 → Site) (v w : Site) (hy : ‖latticeEuclid (y 0-x 0)‖ ≤ ξ) :
    (poly r n ω (y 0) (y 1) w + poly r n ω (x 0) (x 1) v) * W ξ m (w-v) ≤
      ENNReal.ofReal (fac m R) * (F ξ n m R ω y w + F ξ n m R ω x v) := by
  let a := D ξ n m R ω (y 0) w
  let b := D ξ n m R ω (y 1) w
  let c := D ξ n m R ω (x 0) v
  let d := D ξ n m R ω (x 1) v
  let z := max (max a b) (max c d)
  have h := (poly_le hr ξ n m ω y w).trans (mul_le_mul_right (le_max_left (max a b) (max c d)) _)
  have h' := (poly_le hr ξ n m ω x v).trans (mul_le_mul_right (le_max_right (max a b) (max c d)) _)
  have hw : max (W ξ m (v-x 0)) (W ξ m (w-y 0)) ≤ z :=
    max_le (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))
      (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
  refine (mul_le_mul' (add_le_add h h') ((W_step hξ m v _ _ w hy).trans (mul_le_mul_right hw _))).trans ?_
  have aux (u t : ℝ≥0∞) : max u t ^ 2 ≤ u^2 + t^2 := by
    rcases max_choice u t with h|h <;> rw [h]
    · exact le_self_add
    · exact le_add_self
  refine le_trans ?_ (mul_le_mul_right ((aux (max a b) (max c d)).trans (add_le_add (aux a b) (aux c d))) _)
  rw [fac, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  unfold z; exact le_of_eq (by ring)
private def s (L : ℕ) (β : ℝ≥0) := ENNReal.ofReal (flowG L β * chiReal L β)
private def testRow (L : ℕ) (β : ℝ≥0) (m R : ℕ) (ω : Conf) (A B : Shape) (y : Fin 2 → Site) (w : Site) :=
  F (corrLength L β) (clockScale L β) m R ω y w * (1 + Y L (s L β) A B)
private def valRow (L : ℕ) (β : ℝ≥0) (m R : ℕ) (ω : Conf) (A B : Shape) :=
  twoRow L A B (testRow L β m R ω A B)
private theorem row_le (hs : s L β ≠ 0) (m R : ℕ) (ω : Conf) (A B : Shape) :
    valRow L β m R ω A B ≤ (oneRow L A B (fun _ _ => 2 * (1 + 3 * Y L (s L β) A B ^ 4)) +
      oneRow L A B (fun y w => D (corrLength L β) (clockScale L β) m R ω y w ^ 4) * 4) * s L β := by
  let q := Y L (s L β) A B
  let f := D (corrLength L β) (clockScale L β) m R ω
  have hW : mergeRate L A B = q * s L β := (ENNReal.div_mul_cancel hs ENNReal.ofReal_ne_top).symm
  have hp (i : Fin 2) : twoRow L A B (fun y w => f (y i) w ^ 2 * (1+q)) =
      oneRow L A B (fun y w => f y w ^ 2 * (1+q)) * mergeRate L A B :=
    two_one L A B (fun y w => f y w ^ 2 * (1+q)) i
  unfold valRow testRow F
  simp only [add_mul, two_add]
  rw [hp, hp, hW]
  simp only [← add_mul, ← one_add, ← one_scale, ← mul_assoc]
  apply one_mono
  intro y w
  apply mul_le_mul_left
  have h := young (f y w ^ 2) q
  have h' := young (f y w ^ 2) (q^2)
  have hq := young 1 (q^2)
  calc
    _ = 2 * (f y w ^ 2 * q + f y w ^ 2 * q^2) := by unfold f q; ring
    _ ≤ 2 * (((f y w ^ 2)^2 + (1^2 + (q^2)^2)) + ((f y w ^ 2)^2 + (q^2)^2)) :=
      mul_le_mul_right (add_le_add (h.trans (add_le_add le_rfl (by simpa only [one_mul] using hq))) h') _
    _ ≤ _ := by
      rw [show (3:ℝ≥0∞) = 2+1 by norm_num, add_mul, one_mul]
      unfold f q
      exact (le_self_add (a := _) (b := 2 * Y L (s L β) A B ^ 4)).trans_eq (by ring)
private theorem measD (ξ n : ℝ) (m R : ℕ) (x w : Site) :
    Measurable fun ω => D ξ n m R ω x w := by
  have h : Measurable (fun ω => Auxiliary367.dist n ω x w) :=
    (measurable_of_countable (fun k : ℕ => ENNReal.ofReal ((k : ℝ) / n))).comp
      (Auxiliary107.pivotalDist_measurable _ _)
  exact ((measurable_const.max h).pow_const _).max measurable_const

private theorem both_rows (hb : (β : ℝ≥0∞) < criticalIntensity L) (m R : ℕ) :
    let g := valRow L β m R
    rows L β (fun ω A B => g ω A B + g ω B A) = 2 * rows L β g := by
  intro g
  have hm (A B : Shape) : Measurable (fun ω => g ω A B) :=
    Measurable.tsum fun _ => Measurable.tsum fun w => Measurable.tsum fun _ =>
      Measurable.tsum fun y => measurable_const.mul (Measurable.mul_const
        (((measD _ _ _ _ (y 0) w).pow_const _).add ((measD _ _ _ _ (y 1) w).pow_const _)) _)
  have he : rows L β g = rows L β (fun ω A B => g ω B A) := by
    refine Auxiliary538.pair_mt hb g ?_ (fun A B => hm A B)
    intro z ω A B
    let e (S : Shape) := Equiv.Set.image (· + z) S (add_left_injective z)
    have he (S : Shape) (x : S) : (e S x).val = x.val + z := rfl
    unfold g valRow twoRow
    rw [← (e A).tsum_eq]
    refine tsum_congr fun v => ?_
    rw [← (e B).tsum_eq]
    refine tsum_congr fun w => ?_
    rw [← (Equiv.piCongrRight fun _ : Fin 2 => e A).tsum_eq]
    refine tsum_congr fun x => ?_
    rw [← (Equiv.piCongrRight fun _ : Fin 2 => e B).tsum_eq]
    refine tsum_congr fun y => ?_
    simp only [testRow, F, D, Auxiliary367.dist, J, Equiv.piCongrRight_apply, Pi.map, he,
      add_sub_add_right_eq_sub, Auxiliary533.pivotal_shift, Y, Auxiliary45.mergeRate_shift]
  rw [two_mul, he]
  unfold rows rootBracket
  simp only [tsum_add, ENNReal.add_div]
  have hg : AEMeasurable (fun ω =>
      (∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ cluster ω 0}, g ω (cluster ω 0) B) /
        size (cluster ω 0)) (percolationMeasure L β) := by
    let t := fun ω A B => if B = A then 0 else g ω A B / (size A * size B)
    have h (x : Site) : AEMeasurable (fun ω => t ω (cluster ω 0) (cluster ω x))
        (percolationMeasure L β) := by
      refine Auxiliary538.aemeasurable_comp_cluster_two hb 0 x t fun A B => ?_
      exact Measurable.ite (MeasurableSet.const _) measurable_const ((hm A B).div_const _)
    refine (show AEMeasurable (fun ω => ∑' x : Site, t ω (cluster ω 0) (cluster ω x))
      (percolationMeasure L β) from AEMeasurable.tsum h).congr ?_
    filter_upwards [Auxiliary538.ae_all_cluster_finite hb] with ω hω
    exact Auxiliary538.tsum_sites_ne ω hω _ (g ω (cluster ω 0)) _
  unfold size at hg
  rw [lintegral_add_left' hg]
  exact congrArg (· + _) he

private def charge (L : ℕ) (β : ℝ≥0) (m : ℕ) (A B : Shape) (v w : Site) :=
  W (corrLength L β) m (w-v) * (1 + Y L (s L β) A B)
private def post (L : ℕ) (β : ℝ≥0) (m : ℕ) [NeZero r] (i k : Fin r) :=
  rootBracket L β (fun ω A =>
    ∑' H : {H : Shape // H ∈ clusters ω ∧ H ≠ A},
      ∑' (v : A) (w : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
        (∏ j, J L (x j) (y j)) *
          ((ENNReal.ofReal (clockScale L β ^ (r - 2)))⁻¹ *
            ((branch ω (x 1) (x 0) v).choose (0 : Fin r).val : ℝ≥0∞) *
            ((branch ω (x 0) (x 1) v).choose (k.val - (0 : Fin r).val) : ℝ≥0∞) *
            ((branch ω (y 0) (y 1) w).choose (i.val - k.val - 1) : ℝ≥0∞) *
            ((branch ω (y 1) (y 0) w).choose (r - i.val - 1) : ℝ≥0∞) *
            charge L β m A H v w)) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
private theorem post_le [NeZero r] (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 0 < clockScale L β) (hξ : 0 < corrLength L β)
    (hj : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β)
    (hr : r ≤ R) (m : ℕ) (i k : Fin r) (hk : k < i) :
    post L β m i k ≤ ENNReal.ofReal (fac m R) * (2 * M2 L β (testRow L β m R)) := by
  unfold M2 post
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply ENNReal.div_le_div_right
  change _ ≤ _ * (2 * rows L β (valRow L β m R))
  rw [← both_rows hb m R]
  unfold rows rootBracket
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  dsimp only
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  refine ENNReal.div_le_div_right (tsum_le_tsum fun B => ?_) _
  let A := cluster ω 0
  have flip' : valRow L β m R ω B A = ∑' (v : A) (_w : B.val) (x : Fin 2 → A) (y : Fin 2 → B.val),
      (∏ j, J L (x j) (y j)) * testRow L β m R ω B A (fun j => x j) v := by
    unfold valRow twoRow
    rw [tsum_comm]
    refine tsum_congr fun v => tsum_congr fun w => ?_
    rw [tsum_comm]
    refine tsum_congr fun x => tsum_congr fun y => congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_)
    unfold J
    rw [← Bridge.interaction_neg L, neg_sub]
  unfold A at flip'
  rw [flip']
  unfold valRow twoRow
  simp only [← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun v => tsum_le_tsum fun w => tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
  dsimp only
  by_cases h : 0 < interaction L ((y 0).val - (x 0).val)
  · rw [← mul_add, mul_left_comm (ENNReal.ofReal _)]
    apply mul_le_mul_right
    unfold charge testRow Y
    rw [Auxiliary45.mergeRate_symm L B.val (cluster ω 0), ← add_mul, ← mul_assoc _ (W _ _ _) _, ← mul_assoc (ENNReal.ofReal (fac _ _)) _ _]
    exact mul_le_mul_left ((mul_le_mul_left (branches ω (fun j => x j) (fun j => y j)
      v w _ hn i k hk) _).trans (split_le hr hξ (clockScale L β) m ω (fun j => x j) (fun j => y j) v w (hj _ h))) _
  · simp [Fin.prod_univ_two, J, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt h)]
private def prior (L : ℕ) (β : ℝ≥0) (m : ℕ) [NeZero r] (t k : Fin r) :=
  ∫⁻ ω, ∑' q : {q : Fin r → Shape // (∀ j, q j ∈ clusters ω) ∧ Function.Injective q},
    if 0 ∈ fstArc k q.val then
      (∑' (v : q.val 0) (w : q.val t) (u : (j : Fin r) → q.val j)
        (z : (j : Fin r) → q.val (finRotate r j)),
        (∏ j, J L (u j) (z j)) * charge L β m (fstArc k q.val) (sndArc k q.val) v w) /
        size (fstArc k q.val) else 0 ∂percolationMeasure L β
private def marksW (ξ : ℝ) (m : ℕ) (A B : Shape) := ∑' (v : A) (w : B), W ξ m (w.val-v.val)
private def cycleW (L : ℕ) (β : ℝ≥0) (m : ℕ) [NeZero r] (i : Fin r) (q : Fin r → Shape) :=
  cycleWeight L q * marksW (corrLength L β) m (q 0) (q i)
private def weighted (L : ℕ) (β : ℝ≥0) (m : ℕ) [NeZero r] (i j l : Fin r) (q : Fin r → Shape) :=
  cycleW L β m i q * (1 + Y L (s L β) (q j) (q l))
private theorem weight_tr [NeZero r] (L : ℕ) (β : ℝ≥0) (m : ℕ) (i j l : Fin r)
    (z : Site) (q : Fin r → Shape) : weighted L β m i j l (tr z ∘ q) = weighted L β m i j l q := by
  have hw (A B) : mergeRate L (tr z A) (tr z B) = mergeRate L A B := Auxiliary45.mergeRate_shift _ _ _ _
  simp only [weighted, cycleW, cycleWeight, Function.comp_apply, Y, hw]
  congr 2
  let e (S : Shape) : S ≃ tr z S := Equiv.Set.image (· + z) S (add_left_injective z)
  unfold marksW
  rw [← (e (q 0)).tsum_eq]
  refine tsum_congr fun v => ?_
  rw [← (e (q i)).tsum_eq]
  exact tsum_congr fun w => congrArg (W _ _) (add_sub_add_right_eq_sub w.val v.val z)

private abbrev Tuple (r : ℕ) := Fin r → Finset Site
private def sets (q : Tuple r) : Fin r → Shape := fun j => q j
private theorem prior_le [NeZero r] (L : ℕ) (β : ℝ≥0) (m : ℕ) {i j l : Fin r} (c : Cut i j l) :
    Auxiliary155.mass L β 0 (fun q => weighted L β m i j l (sets q)) ≤ prior L β m c.t c.k := by
  let f := weighted L β m i j l
  have hn (ω : Conf) (q : Fin r → Shape) (h : good ω q) (a : Fin r) : (q a).Nonempty := by
    obtain ⟨x,hx⟩ := h.1 a
    exact ⟨x, (root_mem (h.1 a) x).mpr hx.symm⟩
  have he := reroot L β f (weight_tr _ _ _ _ _ _) (fun q => q 0) (fun q => fstArc c.k (q ∘ c.p))
    (fun _ _ => rfl) (by intros; simp only [fstArc, Function.comp_apply, tr, Equiv.coe_fn_mk, Set.image_iUnion])
    (fun ω q h => ⟨h.2.2 0, hn ω q h 0⟩)
    (fun ω q h => ⟨Set.finite_iUnion (fun a : {a : Fin r // a ≤ c.k} => h.2.2 (c.p a)),
      (hn ω q h (c.p c.k)).mono (sub_fst (q ∘ c.p) le_rfl)⟩)
  rw [Auxiliary155.mass_eq_rootBracket]
  refine le_trans ?_ (he.trans_le ?_)
  · refine lintegral_mono fun ω => ?_
    let T := {A : Tuple r // sets A ∈ cycleTuples r ω (cluster ω 0)}
    let inc : T → Fin r → Shape := fun A => sets A.val
    have hi : Function.Injective inc := fun _ _ h => Subtype.ext
      (funext fun a => Finset.coe_injective (congrFun h a))
    unfold row
    refine le_trans ?_ (tsum_comp_le_tsum_of_injective hi _)
    dsimp only
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun A => ?_
    have hg : good ω (inc A) := ⟨A.2.1,A.2.2.1,fun h => (A.val h).finite_toSet⟩
    have h0 : inc A 0 = cluster ω 0 := A.2.2.2
    rw [ite_eq_left hg, root, h0, ite_eq_left (mem_cluster_self ω 0)]
    exact le_rfl
  refine lintegral_mono fun ω => ?_
  let S : Set (Fin r → Shape) := {q | (∀ h, q h ∈ clusters ω) ∧ Function.Injective q}
  let g (q : Fin r → Shape) := if 0 ∈ fstArc c.k q then
      (∑' (v : q 0) (w : q c.t) (u : (j : Fin r) → q j) (z : (j : Fin r) → q (finRotate r j)),
        (∏ j, J L (u j) (z j)) * charge L β m (fstArc c.k q) (sndArc c.k q) v w) /
        size (fstArc c.k q) else 0
  change row _ _ ω ≤ ∑' q : S, g q.val
  rw [tsum_subtype S g, ← (c.p.symm.arrowCongr (Equiv.refl Shape)).tsum_eq]
  refine tsum_le_tsum fun q => ?_
  change (if good ω q then f q * root (fstArc c.k (q ∘ c.p)) 0 else 0) ≤ S.indicator g (q ∘ c.p)
  split
  next h =>
    have hmem : q ∘ c.p ∈ S := ⟨fun a => h.1 (c.p a), h.2.1.comp c.p.injective⟩
    have hw : cycleWeight L (q ∘ c.p) = cycleWeight L q := by
      simp only [cycleWeight, Function.comp_apply, c.rot]
      exact Equiv.prod_comp c.p (fun a => mergeRate L (q a) (q (finRotate r a)))
    have hz : marksW (corrLength L β) m ((q ∘ c.p) 0) ((q ∘ c.p) c.t) =
        marksW (corrLength L β) m (q 0) (q i) := by
      rcases c.seeds with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp only [Function.comp_apply,h₁,h₂]
      rw [marksW, tsum_comm, marksW]
      exact tsum_congr fun v => tsum_congr fun w => negW _ _ _ _
    rw [Set.indicator_of_mem hmem]
    unfold g root
    split
    · simp only [charge, ENNReal.tsum_mul_right, sum_edges, ENNReal.tsum_mul_left, div_eq_mul_inv, hw]
      unfold marksW at hz
      rw [hz, ← mul_assoc]
      exact mul_le_mul_left (mul_le_mul_right (add_le_add le_rfl
        (ENNReal.div_le_div_right (end_bound c q) _)) _) _
    · simp
  exact zero_le

private theorem W_bound {p : ℕ} {C : ℝ} (hξ : 0 < ξ) (hC : 0 ≤ C) (hm : m ≤ p)
    {f : Site → ℝ} (hf : ∀ z, 0 ≤ f z) (h1 : ∑' z, ENNReal.ofReal (f z) = 1)
    (hs : Summable (fun z => ‖latticeEuclid z‖ ^ p * f z))
    (h : (∑' z, ‖latticeEuclid z‖ ^ p * f z) ≤ C * ξ ^ p) :
    ∑' z, ENNReal.ofReal (f z) * W ξ m z ≤ ENNReal.ofReal (1+C) := by
  rw [ENNReal.ofReal_add zero_le_one hC, ENNReal.ofReal_one, ← h1]
  have hx : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ p * f z / ξ ^ p)) ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => by have := hf z; positivity) (hs.div_const _),
      tsum_div_const]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mpr h)
  refine le_trans ?_ (add_le_add le_rfl hx)
  rw [← tsum_add]
  refine tsum_le_tsum fun z => ?_
  have hfz := hf z
  rw [W, ← ENNReal.ofReal_mul hfz, ← ENNReal.ofReal_add hfz (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total (‖latticeEuclid z‖ / ξ) 1 with hh|hh
  · rw [max_eq_left hh, one_pow, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  rw [max_eq_right hh, mul_comm _ (f z), mul_div_assoc, ← div_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh hm) hfz).trans (le_add_of_nonneg_left hfz)
private theorem W_off (hb : (β : ℝ≥0∞) < criticalIntensity L) {C : ℝ}
    (h : ∑' z, ENNReal.ofReal (normalizedTwoPoint L β z) * W ξ m z ≤ ENNReal.ofReal C)
    (A : Finset Site) (x : Site) :
    ∑' v, twoPointOff L β A x v * W ξ m (v-x) ≤ susceptibility L β * ENNReal.ofReal C := by
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← ENNReal.tsum_mul_left]
  conv_rhs => rw [← (Equiv.subRight x).tsum_eq]
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  refine tsum_le_tsum fun v => ?_
  change _ ≤ _ * (ENNReal.ofReal (normalizedTwoPoint L β (v-x)) * _)
  have he : ENNReal.ofReal (chiReal L β) = susceptibility L β := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  rw [← mul_assoc, normalizedTwoPoint, ENNReal.ofReal_div_of_pos hχ, ← he,
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hχ).ne' ENNReal.ofReal_ne_top,
    ENNReal.ofReal_toReal (twoPoint_ne_top L β _)]
  exact mul_le_mul_left (Auxiliary227.twoPointOff_le_twoPoint ..) _
private theorem cost_off (hb : (β : ℝ≥0∞) < criticalIntensity L) {C P : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P)
    (h : ∑' z, ENNReal.ofReal (normalizedTwoPoint L β z) * W ξ (m*4) z ≤ ENNReal.ofReal C)
    (A : Finset Site) (x : Site)
    (hp : ∫⁻ ω, ∑' v : clusterOff A ω x, Auxiliary367.dist n (closeAt A ω) x v ^ (R*4)
        ∂percolationMeasure L β ≤ susceptibility L β * ENNReal.ofReal P) :
    ∫⁻ ω, ∑' v : clusterOff A ω x, D ξ n m R (closeAt A ω) x v ^ 4
      ∂percolationMeasure L β ≤ susceptibility L β * ENNReal.ofReal (C+P) := by
  have hm (v : Site) : MeasurableSet {ω | v ∈ clusterOff A ω x} :=
    Auxiliary47.measurable_clusterOff' A x (measurableSet_mem v)
  have he : (∫⁻ ω, ∑' v : clusterOff A ω x, W ξ (m*4) (v.val-x) ∂percolationMeasure L β) =
      ∑' v, twoPointOff L β A x v * W ξ (m*4) (v-x) := by
    simp_rw [tsum_subtype (clusterOff A _ x) (fun v => W ξ (m*4) (v-x))]
    rw [lintegral_tsum]
    swap
    · intro v; exact (measurable_const.indicator (hm v)).aemeasurable
    exact tsum_congr fun v => (lintegral_indicator_const (hm v) _).trans (mul_comm _ _)
  rw [ENNReal.ofReal_add hC hP, mul_add]
  refine le_trans ?_ (add_le_add (he.trans_le (W_off hb h A x)) hp)
  rw [← lintegral_add_left]
  · refine lintegral_mono fun ω => ?_
    rw [← tsum_add]
    refine tsum_le_tsum fun v => ?_
    dsimp only [D]
    rcases max_choice ((max 1 (Auxiliary367.dist n (closeAt A ω) x v)) ^ R) (W ξ m (v.val-x)) with e|e
    · rw [e, ← pow_mul]
      rcases max_choice 1 (Auxiliary367.dist n (closeAt A ω) x v) with e'|e'
      · rw [e',one_pow]; exact (W_one ..).trans le_self_add
      · rw [e']; exact le_add_self
    · rw [e,W,W,pow_mul,← ENNReal.ofReal_pow (by positivity)]; exact le_self_add
  · simp_rw [tsum_subtype (clusterOff A _ x) (fun v => W ξ (m*4) (v-x))]
    exact Measurable.tsum fun v => measurable_const.indicator (hm v)

-- Conditioning on the first cluster, as in JoiningPairMomentsAndPowerTails.
private theorem single_le (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) {C : ℝ} (_hC : 0 ≤ C)
    (hc : ∀ (A : Finset Site) (x : Site), x ∉ A →
      ∫⁻ ω, ∑' v : clusterOff A ω x, D ξ n m R (closeAt A ω) x v ^ 4
        ∂percolationMeasure L β ≤ susceptibility L β * ENNReal.ofReal C) :
    E L β (fun ω _ _ x v => D ξ n m R ω x v ^ 4) ≤ ENNReal.ofReal (C / flowG L β) := by
  let f (η : Conf) (x v : Site) := D ξ n m R η x v ^ 4
  let H (x : Site) (η : Conf) := ∑' v : cluster η x, f η x v
  let g (A : Finset Site) (η : Conf) := ∑' x : {x : Site // x ∉ A},
    ENNReal.ofReal (attachWeight L A x) * H x η
  have hm (x : Site) : Measurable (H x) := by
    simp only [H, tsum_subtype (cluster _ x) (f _ x)]
    exact Measurable.tsum fun v => ((measD _ _ _ _ x v).pow_const _).indicator
      (Bridge.measurable_cluster x (measurableSet_mem v))
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have he : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  let b := susceptibility L β * ENNReal.ofReal C
  unfold E rows rootBracket
  refine (ENNReal.div_le_div_right (b := susceptibility L β * b) ?_ _).trans ?_
  swap
  · unfold b
    rw [he, ← ENNReal.ofReal_mul hχ.le, ← ENNReal.ofReal_mul hχ.le,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))
  have ht : b ≠ ⊤ := ENNReal.mul_ne_top (susceptibility_lt_top hb).ne ENNReal.ofReal_ne_top
  change _ ≤ (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β) * b
  rw [← lintegral_mul_const' _ _ ht, lintegral_comp_cluster_eq_tsum hb (fun A => (A.encard : ℝ≥0∞)*b)]
  refine (Auxiliary530.lintegral_root_decomp hb (fun A _ hE => cluster_conditioning_indep L β A 0 hE)
    g (fun A => Measurable.tsum fun x => measurable_const.mul (hm x)) _ ?_).trans_le ?_
  · intro ω A hA
    rw [hA]
    have hn : (A.card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (show A.Nonempty from ⟨0, show 0 ∈ (A : Shape) from hA ▸ mem_cluster_self ω 0⟩))
    simp only [oneRow,size,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,
      ENNReal.tsum_mul_left, Auxiliary415.mul_div_cancel_left_ennreal _ hn (ENNReal.natCast_ne_top _)]
    let a (B : Shape) (x : Site) := ∑' v : B, f ω x v
    let u (B : Shape) := ∑' y : (A : Shape), ∑' x : B, J L y x * a B x
    refine (tsum_congr_set_coe u (Auxiliary49.clustersOff_eq_of_root_cluster_eq ω A hA).symm).trans ?_
    refine (tsum_congr (fun B : clustersOff A ω => Auxiliary530.sum_attach L A B.val (a B.val))).trans ?_
    rw [Auxiliary49.tsum_clustersOff_vertices A ω (fun B x => ENNReal.ofReal (attachWeight L A x) * a B x)]
    refine tsum_congr fun x => congrArg (_ * ·) (tsum_congr fun v => ?_)
    simp only [f,D,Auxiliary367.dist,Auxiliary530.pivotalDist_closeAt ω A hA x.2]
  refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
  rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  unfold g
  rw [lintegral_tsum]
  swap
  · intro x; exact (measurable_const.mul ((hm x).comp (measurable_closeAt A))).aemeasurable
  refine le_trans ?_ (mul_le_mul_left (Auxiliary47.attachWeight_tsum_le_card hL A) b)
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_right
  have e (ω : Conf) : clusterOff A ω x = cluster (closeAt A ω) x := clusterOff_of_notMem x.2 ω
  refine le_trans ?_ (hc A x x.2)
  exact le_of_eq (lintegral_congr fun ω => congrArg (fun B : Shape => ∑' v : B, f (closeAt A ω) x v) (e ω).symm)

private def pivC (R : ℕ) (M Cp Cv : ℝ) := (2 * |M|) ^ (R*4) * |Cp| * (1 + Cv) ^ (1/2 : ℝ)
private def pivRaw (L : ℕ) (β : ℝ≥0) (q : ℕ) (Cp : ℝ) :=
  ∀ (A : Finset Site) (x : Site),
    (∫⁻ ω, ∑' v : clusterOff A ω x, ENNReal.ofReal (((β : ℝ) * switchingFactor L β *
      pivotalDist (closeAt A ω) x v) ^ q) ∂percolationMeasure L β) ≤
    ENNReal.ofReal (Cp * zetaReal L β ^ ((q : ℝ) / 2)) * susceptibility L β *
      (1 + volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (q+1))) ^ (1/2 : ℝ)
private theorem piv_est {M Cp Cv : ℝ} (hv : 0 < Cv) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hb' : 1/2 ≤ (β : ℝ)) (hg : 0 < flowG L β) (ha : 0 < switchingFactor L β)
    (hn : 0 < clockScale L β) (hB : flowB L β ≤ M)
    (hp : pivRaw L β (R*4) Cp)
    (hz : volumeBiased L β (fun A =>
      ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (R*4+1)) ≤ ENNReal.ofReal Cv)
    (A : Finset Site) (x : Site) :
    ∫⁻ ω, ∑' v : clusterOff A ω x, Auxiliary367.dist (clockScale L β) (closeAt A ω) x v ^ (R*4)
        ∂percolationMeasure L β ≤ susceptibility L β * ENNReal.ofReal (pivC R M Cp Cv) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hζ := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := β) (by simpa using hb))
  have hx : 0 < (β:ℝ) := by linarith
  have he : (β : ℝ) * switchingFactor L β * clockScale L β =
      (β:ℝ)*flowG L β*chiReal L β := by unfold clockScale; field_simp
  have hz' := ENNReal.rpow_le_rpow (add_le_add (le_refl 1) hz) (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hv.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ENNReal.ofReal_one] at hz'
  unfold Auxiliary367.dist
  rw [Auxiliary1005.red3 L β A x _ _ hn ha (by positivity), he]
  refine (mul_le_mul_right ((hp A x).trans (mul_le_mul' le_rfl hz')) _).trans ?_
  rw [mul_comm _ (susceptibility L β), mul_assoc (susceptibility L β), mul_left_comm _ (susceptibility L β),
    mul_comm _ (ENNReal.ofReal ((1+Cv)^(1/2 : ℝ))), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  have h := Auxiliary1005.real_bound (m := R*4) hζ hg hχ hb' hB
  unfold pivC

  calc
    _ = (((β:ℝ)*flowG L β*chiReal L β)⁻¹ ^ (R*4) * zetaReal L β ^ ((↑(R*4 : ℕ):ℝ)/2)) *
        Cp * (1+Cv)^(1/2 : ℝ) := by ring
    _ ≤ _ := by

      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right h (abs_nonneg _))) (by positivity)

private structure Ready (L : ℕ) (β : ℝ≥0) (m R : ℕ) (C : ℝ) : Prop where
  hL : 1 ≤ L
  hb : (β : ℝ≥0∞) < criticalIntensity L
  hb0 : 0 < β
  hg : 0 < flowG L β
  hg1 : flowG L β ≤ 1
  hχ : 0 < chiReal L β
  hξ : 0 < corrLength L β
  hd : 0 < flowLambda L β
  hd1 : flowLambda L β ≤ 1
  hj : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β
  hC : 0 < C
  mu : ∑' z, ENNReal.ofReal (normalizedTwoPoint L β z) * W (corrLength L β) m z ≤ ENNReal.ofReal C
  sig : ∑' z, ENNReal.ofReal (sigmaLaw L β z) * W (corrLength L β) m z ≤ ENNReal.ofReal C
  sn : ∀ z, 0 ≤ sigmaLaw L β z
  bound : ∀ {r : ℕ} [NeZero r], r ≤ R → ∀ i k : Fin r, k < i →
    post L β m i k ≤ ENNReal.ofReal (C / flowG L β)

private theorem rate_est (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc : 0 < c₀) (hc' : c₀ ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → pair L β (fun A B => 2 * (1 + 3 * Y L (s L β) A B ^ 4)) ≤ ENNReal.ofReal D := by
  obtain ⟨U,N,H⟩ := Auxiliary1297.rate 4 (by decide) δ M c₀ K K' hc hc'
  obtain ⟨V,_,N',H'⟩ := Auxiliary1297.vol 8 δ M c₀ K K' hc hc'
  let d := ENNReal.ofReal (|U| * M^4) * (1+1 : ℝ≥0∞) ^ (1/2 : ℝ) *
    (1 + ENNReal.ofReal V) ^ (1/2 : ℝ)
  refine ⟨((1 + d * 3) * 2).toReal, ENNReal.toReal_nonneg, N+N'+⌈c₀⁻¹⌉₊+1, ?_⟩
  intro L hL T ht b hb hs hT
  have hL1 : 1 ≤ L := by omega
  have hζ := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := b) (by simpa using hb))
  have h1 := (Auxiliary242.lambda_le_one hL1 (by omega) ht hb hs hT).2
  have hs' := Auxiliary269.one_le_entryS0 hL1
  obtain ⟨_,_,_,he,hB⟩ := ht.1.2.2.2 b b.coe_nonneg (by simpa) (by linarith) hT
  have he1 : eta1 L b ≤ 1 := by
    rw [Real.toNNReal_coe] at he
    exact (le_add_right (le_add_right le_rfl)).trans (he.trans (ENNReal.ofReal_le_one.mpr h1))
  have hB0 := (Auxiliary530.stopped_facts hL1 ht hc hb hs hT).2.2.2.2.2.2.2.1
  have hz := (Auxiliary1005.zbound hb hζ rfl 7).trans_le (H' L (by omega) T ht b hb hs hT 8 le_rfl)
  have hU : U * flowB L b ^ 4 ≤ |U| * M ^ 4 :=
    (mul_le_mul_of_nonneg_right (le_abs_self U) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hB 4) (abs_nonneg _))
  rw [ENNReal.ofReal_toReal (by unfold d; finiteness)]
  simp_rw [mul_comm (2:ℝ≥0∞), mul_comm (3:ℝ≥0∞)]
  rw [pair_mul _ (by finiteness), pair_add hb, pair_mul _ (by finiteness)]
  have hh : (0 : ℝ) ≤ 1/2 := by norm_num
  rw [pair_eq, pair_eq]
  refine mul_le_mul_left (add_le_add (Auxiliary2963.pair_one_le hL1 hb)
    (mul_le_mul_left ((H L (by omega) T ht b hb hs hT).trans ?_) _)) _
  exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hU)
    (ENNReal.rpow_le_rpow (add_le_add le_rfl he1) hh)) (ENNReal.rpow_le_rpow (add_le_add le_rfl hz) hh)

private def totalC (m R : ℕ) (A B H : ℝ) := A + fac m R * (2 * (H + (A + B) * 4))
private theorem combined {A B H : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (hg1 : flowG L β ≤ 1)
    (hn : 0 < clockScale L β) (hξ : 0 < corrLength L β)
    (hj : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β)
    (hy : pair L β (fun X Y' => 2 * (1 + 3 * Y L (s L β) X Y' ^ 4)) ≤ ENNReal.ofReal H)
    (hs : E L β (fun ω _ _ x v => D (corrLength L β) (clockScale L β) m R ω x v ^ 4) ≤
      ENNReal.ofReal ((A+B)/flowG L β)) [NeZero r] (hr : r ≤ R) (i k : Fin r) (hk : k < i) :
    post L β m i k ≤ ENNReal.ofReal (totalC m R A B H / flowG L β) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hs0 : s L β ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hg hχ)).ne'
  have h := (collapse hb hg (F := testRow L β m R) (c := 4) (by finiteness)
    (row_le hs0 m R)).trans (add_le_add hy (mul_le_mul_left hs _))
  refine (post_le hb hn hξ hj hr m i k hk).trans (le_trans (mul_le_mul_right
    (mul_le_mul_right h _) _) ?_)
  have hf : 0 < fac m R := by unfold fac; positivity
  rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hH (by positivity), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hf.le]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hg]
  calc
    _ = fac m R * (2 * (H * flowG L β + (A+B)*4)) := by field_simp
    _ ≤ _ := le_add_of_nonneg_of_le hA.le (by gcongr; exact mul_le_of_le_one_right hH hg1)
private theorem setup (m R : ℕ) (δ M c₀ Cp Cs : ℝ) (K K' : ℕ → ℝ) (hc : 0 < c₀) (hc' : c₀ ≤ 1) :
    ∃ C > (0:ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) →
      pivRaw L β (R*4) Cp →
      twoPointMoment L β (2*(2*m+1)) + sigmaMoment L β (2*(2*m+1)) ≤
        Cs * corrLength L β ^ (2*(2*m+1)) → Ready L β m R C := by
  obtain ⟨H,hH,N,hN⟩ := rate_est δ M c₀ K K' hc hc'
  obtain ⟨V,hV,N',hN'⟩ := Auxiliary1297.vol (R*4+1) δ M c₀ K K' hc hc'
  let A := 1+|Cs|
  let B := pivC R M Cp V
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B pivC; positivity
  have ha : A ≤ totalC m R A B H := le_add_of_nonneg_right (by unfold fac; positivity)
  refine ⟨_,hA.trans_le ha,N+N'+⌈c₀⁻¹⌉₊+1,?_⟩
  intro L hL T ht b hb hs hT hj hp hsp
  have hL1 : 1 ≤ L := by omega
  have hb' := (Auxiliary269.lambda_le_of_stopped hL1 ht hb hs hT).1
  have hx : 0 < (b : ℝ) := by linarith
  have hb0 := NNReal.coe_pos.mp hx
  obtain ⟨hg,hχ,hd,_,_,_,hBM,_⟩ := Auxiliary530.stopped_facts hL1 ht hc hb hs hT
  have hd1 := (Auxiliary242.lambda_le_one hL1 (by omega) ht hb hs hT).2
  have hξ := Auxiliary92.corrLength_pos hL1 hx hb
  have hmean := (moment_generator hL1 hb).2.1
  have hn := Auxiliary103.sigma_nonneg hL1 hb hg hmean
  have hg1 := Auxiliary103.flowG_le_one hL1 hb hg hmean
  let p := 2*(2*m+1)
  have h₁ : 0 ≤ twoPointMoment L b p := tsum_nonneg fun z =>
    mul_nonneg (by positivity) (normalizedTwoPoint_nonneg _ _ _)
  have h₂ : 0 ≤ sigmaMoment L b p := tsum_nonneg fun z => mul_nonneg (by positivity) (hn _)
  have h₃ := hsp.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have htau : ∑' z, ENNReal.ofReal (normalizedTwoPoint L b z) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L b)
      (summable_normalizedTwoPoint hb), tsum_normalizedTwoPoint hb, ENNReal.ofReal_one]
  obtain ⟨hμ,hσ,_⟩ := spatial_moment_flow hL1 hb0 hb p
  have hu := W_bound hξ (abs_nonneg Cs) (m := m) (by unfold p; omega)
    (normalizedTwoPoint_nonneg L b) htau hμ ((le_add_of_nonneg_right h₂).trans h₃)
  have hu' := W_bound hξ (abs_nonneg Cs) (m := m*4) (by unfold p; omega)
    (normalizedTwoPoint_nonneg L b) htau hμ ((le_add_of_nonneg_right h₂).trans h₃)
  have hv := W_bound hξ (abs_nonneg Cs) (m := m) (by unfold p; omega)
    hn (Auxiliary103.sigma_mass hL1 hb hg hmean) hσ ((le_add_of_nonneg_left h₁).trans h₃)
  refine ⟨hL1,hb,hb0,hg,hg1,hχ,hξ,hd,hd1,hj,hA.trans_le ha,
    hu.trans (ENNReal.ofReal_le_ofReal ha), hv.trans (ENNReal.ofReal_le_ofReal ha), hn, ?_⟩
  have hζ := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := b) (by simpa using hb))
  have hz := (Auxiliary1005.zbound hb hζ rfl (R*4)).trans_le (hN' L (by omega) T ht b hb hs hT _ (by omega))
  have hf := Auxiliary529.switchingFactor_pos L b hL1 hx
  have hn' : 0 < clockScale L b := by unfold clockScale; positivity
  intro r inst hr i k hk
  exact combined hA hB hH hb hg hg1 hn' hξ hj (hN L (by omega) T ht b hb hs hT)
    (single_le hL1 hb hg (by positivity) fun U x _ => cost_off hb hA.le hB hu' U x
      (piv_est hV hb hb' hg hf hn' hBM hp hz U x)) hr i k hk

private def budget (L : ℕ) (β : ℝ≥0) (r : ℕ) (C : ℝ) :=
  (flowLambda L β)⁻¹ * (C / flowG L β) * cycleUnitU L β r
private def cs (L : ℕ) (A : Tuple r) := ∑ j, ∑ l ∈ Finset.univ.filter (j < ·), mergeRate L (A j) (A l)
private def z (L : ℕ) (β : ℝ≥0) [NeZero r] (A : Tuple r) :=
  percolationMeasure L β (Auxiliary155.tupleEvent A) * (Auxiliary155.siteWeight (A 0) 0 * cycleWeight L (sets A))
private def zp [NeZero r] (L : ℕ) (β : ℝ≥0) (m : ℕ) (i : Fin r) (A : Tuple r) :=
  z L β A * marksW (corrLength L β) m (A 0) (A i)
private def Sw (L : ℕ) (β : ℝ≥0) (m : ℕ) (r : ℕ) [NeZero r] :=
  ∀ i : Fin r, i ≠ 0 → ∀ k : Fin r, k < i →
    prior L β m i k / ENNReal.ofReal (cycleUnitU L β r) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ * post L β m i k
variable {C : ℝ} [NeZero r]
private theorem Ready.units (a : Ready L β m R C) (l : ℕ) :
    0 < cycleUnitU L β l ∧ 0 < budget L β l C := by
  have := a.hg
  have := a.hχ
  have := a.hd
  have := a.hC
  unfold budget cycleUnitU
  constructor <;> positivity
private theorem Ready.weights (a : Ready L β m R C) (hr : r ≤ R) (hs : Sw L β m r)
    (i : Fin r) (hi : i ≠ 0) (j l : Fin r) (hjl : j ≠ l) :
    ∑' A, zp L β m i A * (1 + Y L (s L β) (A j) (A l)) ≤ ENNReal.ofReal (budget L β r C) := by
  obtain ⟨c⟩ := cut_exists hi hjl
  have h := hs c.t (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le _) c.lt)) c.k c.lt
  have h' := congrArg (· * ENNReal.ofReal (cycleUnitU L β r)) h
  rw [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (a.units r).1).ne' ENNReal.ofReal_ne_top] at h'
  have h0 := prior_le L β m c
  rw [h'] at h0
  have h1 := h0.trans (mul_le_mul_left (mul_le_mul_right (a.bound hr c.t c.k c.lt) _) _)
  rw [← ENNReal.ofReal_inv_of_pos a.hd, ← ENNReal.ofReal_mul (inv_nonneg.mpr a.hd.le),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr a.hd.le) (div_nonneg a.hC.le a.hg.le))] at h1
  simpa only [Auxiliary155.mass, weighted, cycleW, zp, z, sets, budget, mul_assoc] using h1
private theorem Ready.plain (a : Ready L β m R C) (hr : r ≤ R) (hs : Sw L β m r)
    (i : Fin r) (hi : i ≠ 0) :
    ∑' A, zp L β m i A ≤ ENNReal.ofReal (budget L β r C) :=
  (tsum_le_tsum fun _ => le_mul_of_one_le_right zero_le le_self_add).trans (a.weights hr hs i hi i 0 hi)
private theorem Ready.chord (a : Ready L β m R C) (hr : r ≤ R) (hs : Sw L β m r)
    (i : Fin r) (hi : i ≠ 0) :
    ∑' A, zp L β m i A * cs L A ≤ ENNReal.ofReal
      ((R : ℝ)^2 * (budget L β r C * (flowG L β * chiReal L β))) := by
  let b := ENNReal.ofReal (budget L β r C) * s L β
  have h (j l : Fin r) (hjl : j ≠ l) :
      ∑' A, zp L β m i A * mergeRate L (A j) (A l) ≤ b := by
    have hs0 : s L β ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos a.hg a.hχ)).ne'
    refine le_trans ?_ (mul_le_mul_left (a.weights hr hs i hi j l hjl) (s L β))
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun A => ?_
    rw [mul_assoc, add_mul, Y, ENNReal.div_mul_cancel hs0 ENNReal.ofReal_ne_top]
    exact mul_le_mul_right le_add_self _
  have hcard (S : Finset (Fin r)) : (S.card : ℝ≥0∞) ≤ R :=
    Nat.cast_le.mpr ((S.card_le_univ.trans_eq (Fintype.card_fin r)).trans hr)
  simp only [cs, Finset.mul_sum, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (a.units r).2.le,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, sq, mul_assoc]
  refine (Finset.sum_le_sum (g := fun _ => (R : ℝ≥0∞) * b) fun j _ => ?_).trans ?_
  · refine (Finset.sum_le_sum fun l hl => h j l (Finset.mem_filter.mp hl).2.ne).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_left (hcard _) _
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_left (hcard _) _

-- Scaled version of the series majorant in EntryInitialMarginsAndPathsAux.
private abbrev Space := EuclideanSpace ℝ (Fin 6)
private def Ctrl (m : ℕ) (ξ : ℝ) (f : Space → ℂ) (a : ℝ≥0∞) : Prop :=
  a ≠ ⊤ → ContDiff ℝ m f ∧ ∀ k : ℕ, k ≤ m → ∀ x,
    ‖iteratedFDeriv ℝ k f x‖ₑ ≤ a * ENNReal.ofReal (ξ ^ k)
private theorem Ctrl.mono {f : Space → ℂ} {a b : ℝ≥0∞} (hf : Ctrl m ξ f a) (hab : a ≤ b) : Ctrl m ξ f b := by
  intro hb
  obtain ⟨h,h'⟩ := hf (ne_top_of_le_ne_top hb hab)
  exact ⟨h, fun k hk x => (h' k hk x).trans (mul_le_mul_left hab _)⟩
private theorem Ctrl.scale {f : Space → ℂ} {a : ℝ≥0∞} (hf : Ctrl m ξ f a) (t : ℝ≥0∞) :
    Ctrl m ξ (fun x => (t.toReal : ℂ) * f x) (t * a) := by
  intro h
  by_cases ht : t = 0
  · simp only [ht, ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul]
    exact ⟨contDiff_const, fun k _ x => by simp⟩
  have ha : a ≠ ⊤ := by rintro rfl; exact h (ENNReal.mul_top ht)
  obtain ⟨hd,hm⟩ := hf ha
  refine ⟨contDiff_const.mul hd, fun k hk x => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun u : Space => (t.toReal : ℂ) • f u) x‖ₑ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (i := k) (hd.contDiffAt.of_le (by exact_mod_cast hk)), eNorm_smul,
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_assoc]
  exact mul_le_mul' ENNReal.ofReal_toReal_le (hm k hk x)
private theorem ctrl_sum {ι : Type*} {g : ι → Space → ℂ} {u : ι → ℝ≥0∞}
    (h : ∀ i, Ctrl m ξ (g i) (u i)) : Ctrl m ξ (fun x => ∑' i, g i x) (∑' i, u i) := by
  intro ht
  have hi (i) := h i (ENNReal.lt_top_of_tsum_ne_top ht i).ne
  have hd (i) : ContDiff ℝ ((m : ℕ∞) : WithTop ℕ∞) (g i) := (hi i).1
  let v (k : ℕ) (i : ι) := (u i * ENNReal.ofReal (ξ^k)).toReal
  have hs (k : ℕ) (_ : (k : ℕ∞) ≤ m) : Summable (v k) := by
    unfold v
    exact ENNReal.summable_toReal (by rw [ENNReal.tsum_mul_right]; exact ENNReal.mul_ne_top ht ENNReal.ofReal_ne_top)
  have hm (k : ℕ) (i : ι) (x : Space) (hk : (k : ℕ∞) ≤ m) :
      ‖iteratedFDeriv ℝ k (g i) x‖ ≤ v k i := by
    simpa only [toReal_eNorm] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.lt_top_of_tsum_ne_top ht i).ne ENNReal.ofReal_ne_top)
      ((hi i).2 k (by exact_mod_cast hk) x)
  refine ⟨contDiff_tsum hd hs hm, fun k hk x => ?_⟩
  rw [iteratedFDeriv_tsum_apply hd hs hm (by exact_mod_cast hk), ← ENNReal.tsum_mul_right]
  exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun i => (hi i).2 k hk x)
private theorem phase (hξ : 0 < ξ) (m : ℕ) (z : Site) :
    Ctrl m ξ (fun x => F16.latticePhase x z) (W ξ m z) := by
  let v := latticeEuclid z
  let l : Space →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM.comp (innerSL ℝ v)
  let g := fun x => Complex.exp (l x)
  have he : (fun x => F16.latticePhase x z) = g := by
    funext x; simp [g, l, v, F16.latticePhase, real_inner_comm x]
  let t := (ContinuousLinearMap.toSpanSingleton ℂ l).restrictScalars ℝ
  have hl : ‖l‖ ≤ ‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x; simpa [l] using norm_inner_le_norm (𝕜 := ℝ) v x
  have ht : ‖t‖ ≤ ‖v‖ := by simpa [t] using hl
  have hd : fderiv ℝ g = t ∘ g := funext fun x => (l.hasFDerivAt.cexp).fderiv
  have hg : ContDiff ℝ ⊤ g := l.contDiff.cexp
  have hb (k : ℕ) (x : Space) : ‖iteratedFDeriv ℝ k g x‖ ≤ ‖v‖ ^ k := by
    induction k with
    | zero => simp [g, l, Complex.norm_exp]
    | succ k ih =>
      rw [← norm_iteratedFDeriv_fderiv, hd, pow_succ']
      exact (t.norm_iteratedFDeriv_comp_left hg.contDiffAt le_top).trans
        (mul_le_mul ht ih (norm_nonneg _) (norm_nonneg _))
  rw [he]
  intro _
  refine ⟨hg.of_le le_top, fun k hk x => ?_⟩
  rw [← ofReal_norm, W, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (hb k x).trans ((le_of_eq (show ‖v‖^k = (‖v‖/ξ)^k * ξ^k by rw [← mul_pow, div_mul_cancel₀ _ hξ.ne'])).trans ?_)
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (le_max_right 1 _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hk)) (by positivity)

end
end Z6.Auxiliary1317
