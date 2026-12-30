module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables
import Z6.Foundations.ClusterConditioning
import Z6.Bridge.Law

/-!
# Non-separated triples of contacts

The six possible collisions are bounded by retaining one endpoint, then splitting the contact
weight at a threshold.
-/

@[expose] public section

open Classical MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6.Auxiliary1012
noncomputable section

abbrev X := Fin 6 → ℤ
abbrev Ω := Bond → Bool
abbrev S := Ω × Ω
abbrev late (p : S) : Ω := fun e => p.1 e || p.2 e
abbrev cl (p : S) := cluster (late p)
abbrev mass (A : Set X) : ℝ≥0∞ := A.encard
abbrev J (L : ℕ) (x y : X) := ENNReal.ofReal (interaction L (y - x))
abbrev row (L : ℕ) (B : Set X) (x : X) := ∑' y : B, J L x y

private def three (A : Type) : A × A × A ≃ (Fin 3 → A) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun u := (u 0, u 1, u 2)
  left_inv _ := rfl
  right_inv u := by funext i; fin_cases i <;> rfl

private lemma sum3 {A : Type} (f : (Fin 3 → A) → ℝ≥0∞) :
    ∑' u, f u = ∑' x, ∑' y, ∑' z, f ![x,y,z] := by
  rw [← (three A).tsum_eq, tsum_prod']
  exact tsum_congr fun _ => tsum_prod'

private lemma sum_prod (L : ℕ) (B : Set X) (u : Fin 3 → X) :
    (∑' v : Fin 3 → B, ∏ i, J L (u i) (v i)) = ∏ i, row L B (u i) := by
  rw [sum3]
  simp only [Fin.prod_univ_three]
  change (∑' x : B, ∑' y : B, ∑' z : B, J L (u 0) x * J L (u 1) y * J L (u 2) z) = _
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, row]

abbrev Test := Ω → Set X → Set X → ℝ≥0∞
def tri (L : ℕ) (ω : Ω) (A B : Set X) : ℝ≥0∞ :=
  ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
    if Function.Injective (fun i => cluster ω (u i)) ∧
        Function.Injective (fun i => cluster ω (v i)) then
      ∏ i, J L (u i) (v i) else 0

private def bad (L : ℕ) (ω : Ω) (A B : Set X) : ℝ≥0∞ :=
  ∑' u : Fin 3 → A, if Function.Injective (fun i => cluster ω (u i))
    then 0 else ∏ i, row L B (u i)

private lemma sum_bad (L : ℕ) (ω : Ω) (A B : Set X) :
    (∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
      if Function.Injective (fun i => cluster ω (u i)) then 0 else
        ∏ i, J L (u i) (v i)) = bad L ω A B := by
  refine tsum_congr fun u => ?_
  split_ifs
  · simp
  exact sum_prod L B (fun i => u i)

private lemma union_bound (L : ℕ) (ω : Ω) (A B : Set X) :
    mergeRate L A B ^ 3 ≤ tri L ω A B + (bad L ω A B + bad L ω B A) := by
  change (∑' x : A, ∑' y : B, J L x y) ^ 3 ≤ _
  rw [← Auxiliary243.tsum_pi_prod (fun (x : A) (y : B) => J L x y) 3, ← sum_bad, ← sum_bad L ω B]
  conv_rhs => enter [2,2]; rw [tsum_comm]
  unfold tri
  simp only [← tsum_add]
  refine tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
  have hs : (∏ i, J L (v i) (u i)) = ∏ i, J L (u i) (v i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold J
    rw [← Bridge.interaction_neg L ((u i).val - (v i).val), neg_sub]
  rw [hs]
  split_ifs <;> simp_all only [zero_add, add_zero, le_refl, le_add_self] <;> grind

private def part (L : ℕ) (ω : Ω) (A B : Set X) (x : X) :=
  ∑' y : A, if cluster ω x = cluster ω y then row L B y else 0

private lemma cycle3 {A : Type} (f : A → A → A → ℝ≥0∞) :
    (∑' x, ∑' y, ∑' z, f y z x) = ∑' x, ∑' y, ∑' z, f x y z := by
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_comm

private lemma bad_bound (L : ℕ) (ω : Ω) (A B : Set X) :
    bad L ω A B ≤ 3 * ∑' x : A, row L B x * (part L ω A B x * mergeRate L A B) := by
  let f (x y z : A) := row L B x *
    (if cluster ω x = cluster ω y then row L B y else 0) * row L B z
  have hf : (∑' x, ∑' y, ∑' z, f x y z) =
      ∑' x : A, row L B x * (part L ω A B x * mergeRate L A B) := by
    simp only [f, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, part, mul_assoc]
    rfl
  have hrot : (∑' x, ∑' y, ∑' z, f z x y) = ∑' x, ∑' y, ∑' z, f x y z :=
    (cycle3 (fun x y z => f y z x)).trans (cycle3 f)
  unfold bad
  rw [sum3, ← hf, show ∀ a : ℝ≥0∞, 3 * a = a + a + a by intro a; ring]
  conv_rhs => enter [1,2]; rw [← cycle3 f]
  conv_rhs => enter [2]; rw [← hrot]
  simp only [← tsum_add]
  refine tsum_le_tsum fun x => tsum_le_tsum fun y => tsum_le_tsum fun z => ?_
  split_ifs with h
  · exact bot_le
  simp only [Fin.prod_univ_three]
  change row L B x * row L B y * row L B z ≤ _
  by_cases hxy : cluster ω x = cluster ω y
  · exact le_add_right (le_add_right (by simp only [f, hxy, ↓reduceIte, le_refl]))
  by_cases hyz : cluster ω y = cluster ω z
  · refine le_add_right (le_add_left ?_)
    simp only [f, hyz, ↓reduceIte]
    exact le_of_eq (by ac_rfl)
  by_cases hzx : cluster ω z = cluster ω x
  · refine le_add_left ?_
    simp only [f, hzx, ↓reduceIte]
    exact le_of_eq (by ac_rfl)
  exfalso
  apply h
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (hxy hij)
    | exact False.elim (hxy hij.symm)
    | exact False.elim (hyz hij)
    | exact False.elim (hyz hij.symm)
    | exact False.elim (hzx hij)
    | exact False.elim (hzx hij.symm)

private lemma part_bounds (L : ℕ) (ω : Ω) (A B : Set X) (x : X) :
    part L ω A B x ≤ mergeRate L A B ∧ part L ω A B x ≤ mergeRate L (cluster ω x) B := by
  refine ⟨tsum_le_tsum fun y => ?_, ?_⟩
  · split_ifs
    · exact le_rfl
    exact bot_le
  change _ ≤ ∑' y : cluster ω x, row L B y
  rw [tsum_subtype (cluster ω x) (row L B)]
  refine CompleteLattice.summable.tsum_le_tsum_of_inj
    Subtype.val Subtype.val_injective (fun _ _ => bot_le) (fun y => ?_) CompleteLattice.summable
  split_ifs with h
  · rw [Set.indicator_of_mem (show y.val ∈ cluster ω x by rw [h]; exact mem_cluster_self _ _)]
  exact bot_le

abbrev mom (L : ℕ) (w : ℝ≥0∞) (n : ℕ) : Test := fun _ A B =>
  mergeRate L A B * (mergeRate L A B / w) ^ n

def tail (L : ℕ) (R : ℝ≥0∞) : Test := fun ω A B =>
  ∑' x : A, ∑' y : B, J L x y * (if R < mergeRate L (cluster ω x) B then 1 else 0)

private lemma tail_row (L : ℕ) (R : ℝ≥0∞) (ω : Ω) (A B : Set X) :
    tail L R ω A B = ∑' x : A, row L B x *
        (if R < mergeRate L (cluster ω x) B then 1 else 0) := by
  simp only [tail, ENNReal.tsum_mul_right, row]

private lemma cut {d : ℝ≥0∞} (hd : d ≠ 0) (hf : d ≠ ⊤) (Y : ℝ≥0∞) :
    Y ^ 2 ≤ d ^ 2 * Y ^ 4 + d⁻¹ ^ 2 := by
  rcases le_total Y d⁻¹ with h | h
  · exact le_add_left (pow_le_pow_left' h 2)
  have h1 : 1 ≤ d * Y := (ENNReal.mul_inv_cancel hd hf).symm.le.trans (by gcongr)
  refine le_add_right ?_
  calc Y ^ 2 = 1 ^ 2 * Y ^ 2 := by simp
    _ ≤ (d * Y) ^ 2 * Y ^ 2 := by gcongr
    _ = _ := by ring

abbrev err (L : ℕ) (w d a : ℝ≥0∞) : Test := fun ω A B =>
  a * mom L w 1 ω A B + d ^ 2 * mom L w 4 ω A B + d⁻¹ ^ 2 * tail L (a * w) ω A B

private lemma bad_cut (L : ℕ) {w d : ℝ≥0∞} (hw : w ≠ 0) (hwf : w ≠ ⊤)
    (hd : d ≠ 0) (hf : d ≠ ⊤) (a : ℝ≥0∞) (ω : Ω) (A B : Set X) :
    bad L ω A B * (w⁻¹ ^ 2) ≤ 3 * err L w d a ω A B := by
  let W := mergeRate L A B
  let Y := W / w
  have h : ∀ x : A, part L ω A B x * W * w⁻¹ ^ 2 ≤
      a * Y ^ 1 + d ^ 2 * Y ^ 4 + d⁻¹ ^ 2 *
        (if a * w < mergeRate L (cluster ω x) B then 1 else 0) := by
    intro x
    obtain ⟨h₁, h₂⟩ := part_bounds L ω A B x
    split_ifs with ht
    · rw [mul_one, add_assoc]
      refine le_add_left (le_trans ?_ (cut hd hf Y))
      calc _ ≤ W * W * w⁻¹ ^ 2 := by gcongr
        _ = Y ^ 2 := by rw [show Y = W * w⁻¹ from div_eq_mul_inv _ _]; ring
    · refine le_add_right (le_add_right ?_)
      calc _ ≤ a * w * W * w⁻¹ ^ 2 := by gcongr; exact h₂.trans (le_of_not_gt ht)
        _ = a * Y ^ 1 * (w * w⁻¹) := by rw [show Y = W * w⁻¹ from div_eq_mul_inv _ _]; ring
        _ = _ := by rw [ENNReal.mul_inv_cancel hw hwf, mul_one]
  refine (mul_le_mul_left (bad_bound L ω A B) _).trans ?_
  rw [mul_assoc, ← ENNReal.tsum_mul_right]
  apply mul_le_mul_right
  calc _ ≤ ∑' x : A, row L B x * (a * Y ^ 1 + d ^ 2 * Y ^ 4 + d⁻¹ ^ 2 *
        (if a * w < mergeRate L (cluster ω x) B then 1 else 0)) := by
          refine tsum_le_tsum fun x => ?_
          rw [mul_assoc]
          exact mul_le_mul_right (h x) _
    _ = _ := by
      unfold err mom
      rw [tail_row]
      simp only [mul_add, tsum_add]
      conv_rhs => enter [2]; rw [← ENNReal.tsum_mul_left]
      simp only [← mul_assoc, ENNReal.tsum_mul_right, Y, W]
      change _ = _ + ∑' x : A, d⁻¹ ^ 2 * row L B x * _
      congr 1
      · change mergeRate L A B * a * _ + mergeRate L A B * _ * _ = _
        ring
      exact tsum_congr fun x => by ac_rfl

abbrev μ (L : ℕ) (s b : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (b - s))
abbrev den (L : ℕ) (b : ℝ≥0) := ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
abbrev normW (L : ℕ) (b : ℝ≥0) := ENNReal.ofReal (flowG L b * chiReal L b)

def rows (F : Test) (p : S) : ℝ≥0∞ :=
  ∑' B : {B : Set X // B ∈ clusters (late p) ∧ B ≠ cl p 0}, mass B.val * F p.1 (cl p 0) B.val

def avg (L : ℕ) (s b : ℝ≥0) (F : Test) : ℝ≥0∞ :=
  (∫⁻ p, rows F p ∂μ L s b) / den L b

private def Good (F : Test) := ∀ x y : X, Measurable fun p : S => F p.1 (cl p x) (cl p y)
private abbrev flip (F : Test) : Test := fun ω A B => F ω B A
private def kernel (F : Test) (p : S) (x y : X) :=
  if cl p y = cl p x then 0 else F p.1 (cl p x) (cl p y)

private lemma rows_eq (F : Test) (p : S) : rows F p = ∑' y, kernel F p 0 y := by
  unfold rows
  simp only [mass, ← ENNReal.tsum_set_const]
  exact Auxiliary59.weighted_cluster_partition (late p) (cl p 0) (fun _ B => F p.1 (cl p 0) B)

private lemma cl_meas (x : X) : Measurable fun p : S => cl p x :=
  (Bridge.measurable_cluster x).comp Auxiliary243.measurable_late

private lemma Good.kernel_meas {F : Test} (h : Good F) (x y : X) :
    Measurable fun p : S => kernel F p x y := by
  refine Measurable.ite ?_ measurable_const (h x y)
  have he : {p : S | cl p y = cl p x} = {p | y ∈ cl p x} :=
    Set.ext fun p => show cl p y = cl p x ↔ y ∈ cl p x from
      ⟨fun e => e ▸ mem_cluster_self _ _, cluster_eq_of_mem⟩
  rw [he]
  exact (measurableSet_mem y).preimage (cl_meas x)

private lemma Good.rows_meas {F : Test} (h : Good F) : Measurable (rows F) := by
  simp_rw [show rows F = fun p => ∑' y, kernel F p 0 y from funext (rows_eq F)]
  exact Measurable.tsum (h.kernel_meas 0)

private lemma Good.add {F G : Test} (h : Good F) (g : Good G) :
    Good (fun ω A B => F ω A B + G ω A B) := fun x y => (h x y).add (g x y)
private lemma Good.smul {F : Test} (h : Good F) (k : ℝ≥0∞) :
    Good (fun ω A B => k * F ω A B) := fun x y => measurable_const.mul (h x y)
private lemma good_mom (L : ℕ) (w : ℝ≥0∞) (n : ℕ) : Good (mom L w n) := by
  intro x y
  have h := (Auxiliary282.measurable_mergeRate L).comp ((cl_meas x).prodMk (cl_meas y))
  exact h.mul ((h.div measurable_const).pow_const _)

private lemma good_tail (L : ℕ) (R : ℝ≥0∞) : Good (tail L R) := by
  intro x y
  have he : (fun p : S => tail L R p.1 (cl p x) (cl p y)) =
      fun p => ∑' u : X, if u ∈ cl p x then
        (∑' v : X, if v ∈ cl p y then J L u v else 0) *
          (if R < mergeRate L (cluster p.1 u) (cl p y) then 1 else 0) else 0 := by
    funext p
    rw [tail_row, tsum_subtype (cl p x) (fun u => row L (cl p y) u *
      (if R < mergeRate L (cluster p.1 u) (cl p y) then 1 else 0))]
    simp only [Set.indicator_apply, row, tsum_subtype (cl p y) (J L _)]
  rw [he]
  refine Measurable.tsum fun u => Measurable.ite
    ((measurableSet_mem u).preimage (cl_meas x)) (Measurable.mul ?_ ?_) measurable_const
  · exact Measurable.tsum fun v => Measurable.ite ((measurableSet_mem v).preimage (cl_meas y))
      measurable_const measurable_const
  · have hm := (Auxiliary282.measurable_mergeRate L).comp
      (((Bridge.measurable_cluster u).comp measurable_fst).prodMk (cl_meas y))
    exact Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const

private lemma good_err (L : ℕ) (w d a : ℝ≥0∞) : Good (err L w d a) :=
  (((good_mom L w 1).smul a).add ((good_mom L w 4).smul (d ^ 2))).add
    ((good_tail L (a * w)).smul (d⁻¹ ^ 2))

private lemma err_shift (L : ℕ) (w d a : ℝ≥0∞) (ω : Ω) (A B : Set X) (z : X) :
    err L w d a (shiftConfig z ω) ((· + z) '' A) ((· + z) '' B) = err L w d a ω A B := by
  unfold err mom
  simp only [Auxiliary45.mergeRate_shift, tail_row]
  congr 2
  rw [tsum_image (fun x => row L ((· + z) '' B) x *
    (if a * w < mergeRate L (cluster (shiftConfig z ω) x) ((· + z) '' B) then 1 else 0))
    (add_left_injective z).injOn]
  refine tsum_congr fun x => ?_
  rw [cluster_shiftConfig, Auxiliary45.mergeRate_shift, row, tsum_image (J L (x.val + z))
    (add_left_injective z).injOn]
  simp only [row, J, add_sub_add_right_eq_sub]

private lemma avg_flip (L : ℕ) (s b : ℝ≥0) (w d a : ℝ≥0∞) :
    avg L s b (flip (err L w d a)) = avg L s b (err L w d a) := by
  let F := err L w d a
  have hF : Good F := good_err L w d a
  have hflip : Good (flip F) := fun x y => hF y x
  unfold avg
  congr 1
  simp only [rows_eq]
  rw [lintegral_tsum fun y => (hflip.kernel_meas 0 y).aemeasurable,
    lintegral_tsum fun y => (hF.kernel_meas 0 y).aemeasurable, ← (Equiv.neg X).tsum_eq]
  refine tsum_congr fun x => ?_
  change (∫⁻ p, kernel (flip F) p 0 (-x) ∂μ L s b) = _
  have hs := (measurePreserving_shiftConfig L s (-x)).prod
    (measurePreserving_shiftConfig L (b - s) (-x))
  rw [← hs.lintegral_comp (hflip.kernel_meas 0 (-x))]
  refine lintegral_congr fun p => ?_
  have hshift : ∀ y, cl (Prod.map (shiftConfig (-x)) (shiftConfig (-x)) p) (y + -x) =
      (· + -x) '' cl p y := by
    have he : late (Prod.map (shiftConfig (-x)) (shiftConfig (-x)) p) =
        shiftConfig (-x) (late p) := by
      funext e
      obtain ⟨e, rfl⟩ := (bondTranslate (-x)).surjective e
      simp only [late, Prod.map_fst, Prod.map_snd, shiftConfig_apply_bondTranslate]
    intro y
    unfold cl
    rw [he, cluster_shiftConfig]
  have h₀ := hshift 0
  have hx := hshift x
  rw [zero_add] at h₀
  rw [add_neg_cancel] at hx
  simp only [kernel, flip, h₀, hx, Prod.map_fst, F, err_shift,
    (add_left_injective (-x)).image_injective.eq_iff, eq_comm]

variable {L : ℕ} {s b : ℝ≥0}

private lemma avg_add (F : Test) {G : Test} (hg : Good G) :
    avg L s b (fun ω A B => F ω A B + G ω A B) = avg L s b F + avg L s b G := by
  have he : ∀ p, rows (fun ω A B => F ω A B + G ω A B) p = rows F p + rows G p := by
    intro p
    simp only [rows, mul_add, tsum_add]
  unfold avg
  simp only [he]
  rw [lintegral_add_right _ hg.rows_meas, ENNReal.add_div]

private lemma avg_mul {F : Test} (hF : Good F) (k : ℝ≥0∞) :
    avg L s b (fun ω A B => k * F ω A B) = k * avg L s b F := by
  have he : ∀ p, rows (fun ω A B => k * F ω A B) p = k * rows F p := by
    intro p
    simp only [rows, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => by ac_rfl
  unfold avg
  simp only [he]
  rw [lintegral_const_mul _ hF.rows_meas, mul_div_assoc]

private lemma avg_mono {F G : Test} (h : ∀ ω A B, F ω A B ≤ G ω A B) :
    avg L s b F ≤ avg L s b G :=
  ENNReal.div_le_div_right (lintegral_mono fun p =>
    tsum_le_tsum fun _B => mul_le_mul_right (h p.1 (cl p 0) _) _) _

private lemma row_cancel (F : Test) (p : S) (hp : mass (cl p 0) ≠ ⊤) :
    (∑' B : {B : Set X // B ∈ clusters (late p) ∧ B ≠ cl p 0},
      mass (cl p 0) * mass B.val * F p.1 (cl p 0) B.val) / mass (cl p 0) = rows F p := by
  simp only [mul_assoc, ENNReal.tsum_mul_left]
  rw [mul_comm, ENNReal.mul_div_cancel_right
    (zero_lt_one.trans_le (one_le_encard_cluster (late p))).ne' hp]
  rfl

private lemma ae_fin (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ p ∂μ L s b, mass (cl p 0) ≠ ⊤ := by
  refine ae_of_ae_map (p := fun ω : Ω => mass (cluster ω 0) ≠ ⊤)
    Auxiliary243.measurable_late.aemeasurable ?_
  rw [Auxiliary59.superposition_law L s b hs]
  exact ae_encard_cluster_ne_top hb

def count (L : ℕ) (s b : ℝ≥0) (F : Test) :=
  (∫⁻ p, (∑' B : {B : Set X // B ∈ clusters (late p) ∧ B ≠ cl p 0},
    mass (cl p 0) * mass B.val * F p.1 (cl p 0) B.val) / mass (cl p 0) ∂μ L s b) /
      ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)

private lemma count_avg (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L b) (hz : 0 < chiReal L b) (F : Test) :
    count L s b F = avg L s b (fun ω A B => F ω A B * (normW L b)⁻¹ ^ 2) := by
  have hw : normW L b ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have he : ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4) =
      normW L b ^ 2 * den L b := by
    unfold normW den
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hr : ∀ p, rows (fun ω A B => F ω A B * (normW L b)⁻¹ ^ 2) p =
      rows F p * (normW L b)⁻¹ ^ 2 := by
    intro p
    simp only [rows, ← mul_assoc, ENNReal.tsum_mul_right]
  unfold count avg
  rw [lintegral_congr_ae ((ae_fin hs hb).mono fun p hp => row_cancel F p hp), he]
  simp only [hr]
  rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hw)),
    div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (pow_ne_zero 2 hw))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)), ENNReal.inv_pow, mul_assoc]

def pair (L : ℕ) (b : ℝ≥0) (n : ℕ) :=
  rootBracket L b (fun ω A =>
    ∑' B : {B : Set X // B ∈ clusters ω ∧ B ≠ A},
      mass A * mass B.val * mergeRate L A B.val *
        (mergeRate L A B.val / normW L b) ^ n) / den L b

private lemma avg_mom (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (n : ℕ) :
    avg L s b (mom L (normW L b) n) = pair L b n := by
  let F := mom L (normW L b) n
  let T (A B : Set X) := mass A * mass B * F (fun _ => false) A B
  let U (ω : Ω) := (∑' B : {B : Set X // B ∈ clusters ω ∧ B ≠ cluster ω 0},
       T (cluster ω 0) B.val) / mass (cluster ω 0)
  have hm : AEMeasurable U ((μ L s b).map late) := by
    rw [show (μ L s b).map late = percolationMeasure L b from Auxiliary59.superposition_law L s b hs]
    exact (Auxiliary45.aemeasurable_pair_row hb T).div measurable_encard_cluster.aemeasurable
  have he : pair L b n = (∫⁻ ω, U ω ∂percolationMeasure L b) / den L b := by
    simp only [pair, rootBracket, U, T, F, mom, mul_assoc]
  rw [he, ← Auxiliary59.superposition_law L s b hs, lintegral_map' hm Auxiliary243.measurable_late.aemeasurable]
  unfold avg
  congr 1
  exact lintegral_congr_ae ((ae_fin hs hb).mono fun p hp => (row_cancel F p hp).symm)

def ns (L : ℕ) (s b : ℝ≥0) := count L s b (fun _ A B => mergeRate L A B ^ 3) -
  count L s b (tri L)

theorem coarse (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L b) (hz : 0 < chiReal L b)
    (hsplit : ns L s b + count L s b (tri L) =
      count L s b (fun _ A B => mergeRate L A B ^ 3)) :
    ns L s b ≤ pair L b 2 := by
  refine ((le_add_right le_rfl).trans hsplit.le).trans ?_
  rw [count_avg hs hb hg hz, ← avg_mom hs hb]
  apply avg_mono
  intro ω A B
  unfold mom
  rw [div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem six (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L b) (hz : 0 < chiReal L b) {d : ℝ≥0∞} (hd : d ≠ 0) (hf : d ≠ ⊤)
    (a : ℝ≥0∞) :
    ns L s b ≤ 6 * (a * pair L b 1 + d ^ 2 * pair L b 4 +
      d⁻¹ ^ 2 * avg L s b (tail L (a * normW L b))) := by
  let w := normW L b
  let F := err L w d a
  have hF := good_err L w d a
  have hF' : Good (flip F) := fun x y => hF y x
  have hw : w ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc := bad_cut L hw ENNReal.ofReal_ne_top hd hf a
  have h1 : avg L s b F = a * pair L b 1 + d ^ 2 * pair L b 4 +
      d⁻¹ ^ 2 * avg L s b (tail L (a * normW L b)) := by
    unfold F err
    rw [avg_add _ ((good_tail L (a * w)).smul _), avg_add _ ((good_mom L w 4).smul _),
      avg_mul (good_mom L w 1), avg_mul (good_mom L w 4), avg_mul (good_tail L (a * w)),
      avg_mom hs hb, avg_mom hs hb]
  unfold ns
  rw [count_avg hs hb hg hz, count_avg hs hb hg hz, ← h1]
  apply tsub_le_iff_left.mpr
  let G : Test := fun ω A B => tri L ω A B * w⁻¹ ^ 2
  calc
    _ ≤ avg L s b (fun ω A B => G ω A B + (3 * F ω A B + 3 * flip F ω A B)) := by
      apply avg_mono
      intro ω A B
      refine (mul_le_mul_left (union_bound L ω A B) _).trans ?_
      rw [add_mul, add_mul]
      exact add_le_add le_rfl (add_le_add (hc ω A B) (hc ω B A))
    _ = _ := by
      rw [avg_add G ((hF.smul 3).add (hF'.smul 3)), avg_add _ (hF'.smul 3),
        avg_mul hF, avg_mul hF', avg_flip]
      change avg L s b G + (3 * avg L s b F + 3 * avg L s b F) = _
      rw [show ∀ x : ℝ≥0∞, 3 * x + 3 * x = 6 * x by intro x; ring]

abbrev k : ℝ := 2 * (11 / 5000)
abbrev i₀ : ℝ := 1 / 100000
abbrev e₁ : ℝ := 1 - 1 / 500

/-- Uniform exponential gain for the exposure cutoff, and separation from the endpoint. -/
theorem small {c c₀ : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ d : ℝ, 0 < d → d ≤ c₀⁻¹ * entryJ L →
      d ≤ 1 ∧ d ^ k ≤ 1 / 2 ∧ Real.exp (-(d ^ (-i₀))) ≤ c ^ 2 / 2 * d ^ 6 := by
  have hk : 0 < k := by norm_num [k]
  have hi : -i₀ < 0 := by norm_num [i₀]
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 600000 1 zero_lt_one).comp
    (tendsto_rpow_neg_nhdsGT_zero hi)
  have hp : Tendsto (fun d : ℝ => d ^ k) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_rpow_const hk.le).continuousWithinAt (x := 0) (s := Ioi 0)
    simpa only [ContinuousWithinAt, Real.zero_rpow hk.ne'] using h
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, d ≤ 1 ∧ d ^ k ≤ 1 / 2 ∧
      Real.exp (-(d ^ (-i₀))) ≤ c ^ 2 / 2 * d ^ 6 := by
    filter_upwards [self_mem_nhdsWithin, (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))), hp.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
      ht.eventually (ge_mem_nhds (show 0 < c ^ 2 / 2 by positivity))] with d hd hd1 hk' h
    have h0 : 0 < d := hd
    refine ⟨le_of_lt hd1, hk', ?_⟩
    change (d ^ (-i₀)) ^ (600000 : ℝ) * Real.exp (-1 * d ^ (-i₀)) ≤ c ^ 2 / 2 at h
    rw [← Real.rpow_mul h0.le, show -i₀ * 600000 = -(6 : ℝ) by norm_num [i₀],
      Real.rpow_neg h0.le, Real.rpow_ofNat, neg_one_mul, ← div_eq_inv_mul] at h
    exact (div_le_iff₀ (by positivity)).mp h
  obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hj := (Auxiliary521.tendsto_entryJ.mono_right nhdsWithin_le_nhds).const_mul c₀⁻¹
  rw [mul_zero] at hj
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hj.eventually (gt_mem_nhds hr))
  exact ⟨N, fun L hL d hd hdl => hsub ⟨hd, hdl.trans_lt (hN L hL)⟩⟩

private lemma tail_scale {d c G y z : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hy : 0 < y) (hz : y < z) (hg : c * d ≤ G)
    (he : Real.exp (-(d ^ (-i₀))) ≤ c ^ 2 / 2 * d ^ 6) :
    2 * G⁻¹ ^ 2 * Real.exp (-(2 * (d ^ (-i₀) * y / (z - y)) / 2) * (z / y - 1)) ≤ d ^ 4 := by
  have hgap := sub_pos.mpr hz
  rw [show -(2 * (d ^ (-i₀) * y / (z - y)) / 2) * (z / y - 1) = -(d ^ (-i₀)) by
    field_simp]
  have hgp : 0 < G := (mul_pos hc hd).trans_le hg
  have hgi := one_div_le_one_div_of_le (mul_pos hc hd) hg
  rw [one_div, one_div] at hgi
  calc _ ≤ 2 * (c * d)⁻¹ ^ 2 * (c ^ 2 / 2 * d ^ 6) := by gcongr
    _ = d ^ 4 := by field_simp

abbrev budget (K : ℝ) := 6 * (25 + K)

private lemma real_cut {d K t : ℝ} (hd : 0 < d) (hK : 0 < K) (ht : d ≤ t) :
    6 * (2 * t * (12 * d) + d ^ 2 * K + d⁻¹ ^ 2 * d ^ 4) ≤ budget K * d * t := by
  rw [show d⁻¹ ^ 2 * d ^ 4 = d ^ 2 by field_simp]
  have h : d ^ 2 ≤ d * t := by rw [sq]; gcongr
  unfold budget
  linarith only [h, mul_le_mul_of_nonneg_right h hK.le]

private lemma enn_cut {d K t : ℝ} (hd : 0 < d) (hK : 0 < K) (ht : d ≤ t) :
    6 * (ENNReal.ofReal (2 * t) * ENNReal.ofReal (12 * d) +
      ENNReal.ofReal d ^ 2 * ENNReal.ofReal K +
      (ENNReal.ofReal d)⁻¹ ^ 2 * ENNReal.ofReal (d ^ 4)) ≤
        ENNReal.ofReal (budget K * d * t) := by
  have ht' := hd.trans_le ht
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (real_cut hd hK ht))
  conv_rhs => rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (show 0 ≤ 2 * t by positivity),
    ENNReal.ofReal_mul (show 0 ≤ d ^ 2 by positivity),
    ENNReal.ofReal_mul (show 0 ≤ d⁻¹ ^ 2 by positivity),
    ENNReal.ofReal_pow hd.le, ENNReal.ofReal_pow (show 0 ≤ d⁻¹ by positivity), ENNReal.ofReal_inv_of_pos hd]
  norm_num

/-- The first pair moment is used without an exponent loss at every positive gap. -/
theorem fine (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {d c K x y : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hc : 0 < c) (hK : 0 < K)
    (hx : 0 < x) (hy : y = x * d ^ k) (hyz : y < chiReal L b) (hzx : chiReal L b ≤ x)
    (hg : c * d ≤ flowG L b)
    (he : Real.exp (-(d ^ (-i₀))) ≤ c ^ 2 / 2 * d ^ 6)
    (h1 : pair L b 1 ≤ ENNReal.ofReal (12 * d)) (h4 : pair L b 4 ≤ ENNReal.ofReal K)
    (htail : ∀ a : ℝ, 0 < a →
      avg L s b (tail L (ENNReal.ofReal (a * flowG L b * chiReal L b))) ≤
        ENNReal.ofReal (2 * (flowG L b)⁻¹ ^ 2 * Real.exp (-(a/2) * (chiReal L b/y-1)))) :
    ns L s b ≤ ENNReal.ofReal (budget K * d * (d ^ (-i₀) * y / (chiReal L b - y))) := by
  have hy' : 0 < y := hy.symm ▸ mul_pos hx (Real.rpow_pos_of_pos hd _)
  have hG := (mul_pos hc hd).trans_le hg
  let t := d ^ (-i₀) * y / (chiReal L b - y)
  have ht : d ≤ t := by
    apply (le_div_iff₀ (sub_pos.mpr hyz)).mpr
    calc d * (chiReal L b - y) ≤ d * x := by gcongr; linarith
      _ ≤ y := by rw [hy, mul_comm]; gcongr; exact Real.self_le_rpow_of_le_one hd.le hd1 (by norm_num [k])
      _ ≤ _ := le_mul_of_one_le_left hy'.le
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num [i₀]))
  have ht' : 0 < t := hd.trans_le ht
  have ht2 := htail (2 * t) (by positivity)
  rw [mul_assoc (2 * t), ENNReal.ofReal_mul (show 0 ≤ 2 * t by positivity)] at ht2
  have ht4 : avg L s b (tail L (ENNReal.ofReal (2 * t) * normW L b)) ≤
      ENNReal.ofReal (d ^ 4) :=
    ht2.trans (ENNReal.ofReal_le_ofReal (tail_scale hc hd hy' hyz hg he))
  refine (six hs hb hG (hy'.trans hyz) (ENNReal.ofReal_pos.mpr hd).ne'
    ENNReal.ofReal_ne_top (ENNReal.ofReal (2 * t))).trans (le_trans ?_ (enn_cut hd hK ht))
  gcongr

theorem endpoint {d x y K : ℝ} (hd : 0 < d) (hx : 0 < x) (hK : 0 < K)
    (hy : y = x * d ^ k) (hk : d ^ k ≤ 1 / 2) :
    y < x ∧ budget K * d * (d ^ (-i₀) * y / (x - y)) ≤
      2 * budget K * d ^ (1 + k - i₀) := by
  have h : x / 2 ≤ x - y := by rw [hy]; nlinarith
  have hyx : y < x := by linarith
  have hy' : 0 < y := by rw [hy]; positivity
  have hK' : 0 < budget K := by unfold budget; positivity
  refine ⟨hyx, ?_⟩
  calc _ ≤ budget K * d * (d ^ (-i₀) * y / (x / 2)) := by gcongr
    _ = _ := by
      rw [hy, sub_eq_add_neg, Real.rpow_add hd, Real.rpow_add hd, Real.rpow_one]
      field_simp

theorem transfer {A B d D x : ℝ} (hD : 0 < D) (hd : 0 < d)
    (hA : A ≤ B) (hB : 0 < B) (hx : 0 ≤ x) (h : x ≤ D * d) :
    ENNReal.ofReal (A * x ^ e₁) ≤ ENNReal.ofReal (B * D ^ e₁ * d ^ e₁) := by
  rw [mul_assoc, ← Real.mul_rpow hD.le hd.le]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hx _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h (by norm_num [e₁])) hB.le)

theorem first_moment {u d : ℝ} (hu : u ≤ 2 * d)
    (h : pair L b 1 < ⊤) (hm : (pair L b 1).toReal ≤ 6 * u) :
    pair L b 1 ≤ ENNReal.ofReal (12 * d) := by
  rw [← ENNReal.ofReal_toReal h.ne]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem uniform {d y z K : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hK : 0 < K) (hy : 0 < y) (hyz : y ≤ z)
    (h : ns L s b ≤ ENNReal.ofReal (K * d ^ e₁))
    (hf : y < z → ns L s b ≤ ENNReal.ofReal (budget K * d * (d ^ (-i₀) * y / (z - y)))) :
    ns L s b ≤ ENNReal.ofReal (2 * budget K * d ^ e₁ *
      (if z = y then 1 else min 1 (d ^ (-i₀) * y / (z - y)))) := by
  have hK' : K ≤ 2 * budget K := by unfold budget; linarith
  have h₁ : ns L s b ≤ ENNReal.ofReal (2 * budget K * d ^ e₁ * 1) := by
    rw [mul_one]
    exact h.trans (ENNReal.ofReal_le_ofReal (by gcongr))
  split_ifs with he
  · exact h₁
  have hlt := lt_of_le_of_ne hyz (Ne.symm he)
  rw [mul_min_of_nonneg _ _ (by unfold budget; positivity), ENNReal.ofReal_min]
  refine le_min h₁ ((hf hlt).trans (ENNReal.ofReal_le_ofReal ?_))
  have hpos : 0 < budget K := by unfold budget; positivity
  have hle := Real.self_le_rpow_of_le_one hd.le hd1 (show e₁ ≤ 1 by norm_num [e₁])
  have hbp : budget K ≤ 2 * budget K := by linarith
  gcongr

end
end Z6.Auxiliary1012
