module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux4
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Foundations.TwoPoint.Translation

/-!
# The two-contact estimates for the chord term
The two branches are compared by pair mass transport.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary367

abbrev Site := Fin 6 → ℤ
abbrev Conf := Bond → Bool
abbrev Shape := Set Site
variable {L r : ℕ} {β : ℝ≥0}

noncomputable section

@[expose] def size (A : Shape) : ℝ≥0∞ := A.encard
@[expose] def Z (ζ : ℝ) (A : Shape) := size A / ENNReal.ofReal ζ
@[expose] def Y (L : ℕ) (s : ℝ≥0∞) (A B : Shape) := mergeRate L A B / s
@[expose] def label (b : Bool) (u v : ℝ≥0∞) := if b then u + v else 1
@[expose] def wt (L : ℕ) (s : ℝ≥0∞) (ζ : ℝ) (b : Bool) (A B : Shape) :=
  label b (Z ζ A) (Z ζ B) * Y L s A B
@[expose] def J (L : ℕ) (x y : Site) := ENNReal.ofReal (interaction L (y-x))
@[expose] def branch (ω : Conf) (x y w : Site) :=
  (pivotalBonds ω x y ∩ pivotalBonds ω x w).ncard
@[expose] def dist (n : ℝ) (ω : Conf) (x w : Site) :=
  ENNReal.ofReal ((pivotalDist ω x w : ℝ) / n)
@[expose] def poly (r : ℕ) (n : ℝ) (ω : Conf) (y y' w : Site) :=
  (1 + dist n ω y w + dist n ω y' w) ^ (r-2)

private theorem prod_weights {X : Fin r → Type} (w : (i : Fin r) → X i → ℝ≥0∞) :
    (∑' u : (i : Fin r) → X i, ∏ i, w i (u i)) = ∏ i, ∑' x, w i x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← (Fin.consEquiv X).tsum_eq, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih]
    exact ENNReal.tsum_mul_right

private def oneRow (L : ℕ) (A B : Shape) (f : Site → Site → ℝ≥0∞) :=
  size A * ∑' x : A, ∑' y : B, J L x y * ∑' w : B, f y w

private def twoRow (L : ℕ) (A B : Shape) (f : (Fin 2 → Site) → Site → ℝ≥0∞) :=
  ∑' (_v : A) (w : B) (x : Fin 2 → A) (y : Fin 2 → B),
    (∏ j, J L (x j) (y j)) * f (fun j => y j) w

private theorem one_const (L : ℕ) (A B : Shape) (b : ℝ≥0∞) :
    oneRow L A B (fun _ _ => b) = size A * size B * mergeRate L A B * b := by
  simp only [oneRow, ENNReal.tsum_set_const, ENNReal.tsum_mul_right, mergeRate, size, J]
  ac_rfl

private theorem one_add (L : ℕ) (A B : Shape) (f g : Site → Site → ℝ≥0∞) :
    oneRow L A B (fun x y => f x y + g x y) = oneRow L A B f + oneRow L A B g := by
  simp only [oneRow, tsum_add, mul_add]

private theorem one_scale (L : ℕ) (A B : Shape) (f : Site → Site → ℝ≥0∞) (c : ℝ≥0∞) :
    oneRow L A B (fun x y => f x y * c) = oneRow L A B f * c := by
  simp only [oneRow, ENNReal.tsum_mul_right, ← mul_assoc]

private theorem two_add (L : ℕ) (A B : Shape) (f g : (Fin 2 → Site) → Site → ℝ≥0∞) :
    twoRow L A B (fun y w => f y w + g y w) = twoRow L A B f + twoRow L A B g := by
  simp only [twoRow, tsum_add, mul_add]

private theorem two_one (L : ℕ) (A B : Shape) (f : Site → Site → ℝ≥0∞) (k : Fin 2) :
    twoRow L A B (fun y w => f (y k) w) = oneRow L A B f * mergeRate L A B := by
  let D (j : Fin 2) (w : B) (x : A) (y : B) := J L x y * if j = k then f y w else 1
  have h (w : B) (x : Fin 2 → A) (y : Fin 2 → B) :
      (∏ j, J L (x j) (y j)) * f (y k) w = ∏ j, D j w (x j) (y j) := by
    simp only [D, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h1 (w : B) (x : Fin 2 → A) := prod_weights (fun j (y : B) => D j w (x j) y)
  have h2 (w : B) := prod_weights (fun j (x : A) => ∑' y : B, D j w x y)
  have hw (w : B) : (∏ j, ∑' x : A, ∑' y : B, D j w x y) =
      (∑' x : A, ∑' y : B, J L x y * f y w) * mergeRate L A B := by
    rw [Fin.prod_univ_two]
    fin_cases k <;> simp only [D, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one, ↓reduceIte, mul_one]
    · rfl
    · rw [mul_comm]; rfl
  unfold twoRow oneRow
  simp only [h, h1, h2, hw, ENNReal.tsum_set_const, ENNReal.tsum_mul_right, size, mul_assoc]
  rw [tsum_comm (ι := B) (ι' := A)]
  have hs (x : A) : (∑' w : B, ∑' y : B, J L x y * f y w) =
      ∑' y : B, J L x y * ∑' w : B, f y w := by
    rw [tsum_comm]; simp only [ENNReal.tsum_mul_left]
  simp_rw [hs]

private theorem one_mono (L : ℕ) (A B : Shape) {f g : Site → Site → ℝ≥0∞} (h : ∀ y w, f y w ≤ g y w) :
    oneRow L A B f ≤ oneRow L A B g :=
  by
    refine mul_le_mul_right (tsum_le_tsum fun x => tsum_le_tsum fun y => ?_) _
    exact mul_le_mul_right (tsum_le_tsum fun w : B => h y w) _

private theorem two_mono (L : ℕ) (A B : Shape) {f g : (Fin 2 → Site) → Site → ℝ≥0∞}
    (h : ∀ y w, f y w ≤ g y w) :
    twoRow L A B f ≤ twoRow L A B g :=
  tsum_le_tsum fun _ => tsum_le_tsum fun w => tsum_le_tsum fun _ => tsum_le_tsum fun y =>
    mul_le_mul_right (h (fun j => (y j).val) w) _

private theorem young (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rw [sq, sq]
  rcases le_total x y with h|h
  · exact (mul_le_mul_left h _).trans le_add_self
  · exact (mul_le_mul_right h _).trans le_self_add

private def rows (L : ℕ) (β : ℝ≥0) (F : Conf → Shape → Shape → ℝ≥0∞) :=
  rootBracket L β fun ω A => ∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ A}, F ω A B

private theorem rows_add (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Shape → Shape → ℝ≥0∞) (G : Conf → Shape → Shape → ℝ≥0∞) :
    rows L β (fun ω A B => F A B + G ω A B) =
      rows L β (fun _ => F) + rows L β G := by
  unfold rows rootBracket
  simp only [tsum_add, ENNReal.add_div]
  exact lintegral_add_left' ((Auxiliary45.aemeasurable_pair_row hβ F).div
    measurable_encard_cluster.aemeasurable) _

private theorem rows_mul (F : Conf → Shape → Shape → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    rows L β (fun ω A B => F ω A B * c) = rows L β F * c := by
  unfold rows rootBracket
  simp only [ENNReal.tsum_mul_right, div_eq_mul_inv, mul_right_comm _ c]
  exact lintegral_mul_const' _ _ hc

private abbrev Label := Conf → Shape → Shape → Site → Site → ℝ≥0∞

private def E (L : ℕ) (β : ℝ≥0) (F : Label) :=
  rows L β (fun ω A B => oneRow L A B (F ω A B)) /
    ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

private def M2 (L : ℕ) (β : ℝ≥0) (F : Conf → Shape → Shape → (Fin 2 → Site) → Site → ℝ≥0∞) :=
  rows L β (fun ω A B => twoRow L A B (F ω A B)) /
    ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)

private def pair (L : ℕ) (β : ℝ≥0) (F : Shape → Shape → ℝ≥0∞) :=
  E L β (fun _ A B _ _ => F A B)

private theorem E_add (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Shape → Shape → ℝ≥0∞)
    (G : Label) : E L β (fun ω A B y w => F A B + G ω A B y w) = pair L β F + E L β G := by
  unfold pair E
  simp only [one_add]
  rw [rows_add hβ (fun A B => oneRow L A B (fun _ _ => F A B)), ENNReal.add_div]

private theorem E_mul (F : Label) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    E L β (fun ω A B y w => F ω A B y w * c) = E L β F * c := by
  unfold E
  simp only [one_scale]
  rw [rows_mul _ hc, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

private theorem pair_add (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F G : Shape → Shape → ℝ≥0∞) :
    pair L β (fun A B => F A B + G A B) = pair L β F + pair L β G :=
  E_add hβ F (fun _ A B _ _ => G A B)

private theorem pair_mul (F : Shape → Shape → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    pair L β (fun A B => F A B * c) = pair L β F * c := E_mul (fun _ A B _ _ => F A B) hc

private theorem collapse (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    {F : Conf → Shape → Shape → (Fin 2 → Site) → Site → ℝ≥0∞} {u : Shape → Shape → ℝ≥0∞}
    {H : Label} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ ω A B, twoRow L A B (F ω A B) ≤
      (oneRow L A B (fun _ _ => u A B) + oneRow L A B (H ω A B) * c) *
        ENNReal.ofReal (flowG L β * chiReal L β)) :
    M2 L β F ≤ pair L β u + E L β H * c := by
  let s := ENNReal.ofReal (flowG L β * chiReal L β)
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hs : s ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  have ht : s ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) =
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) * s := by
    unfold s
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  unfold M2
  rw [he]
  let U := fun A B => oneRow L A B (fun _ _ => u A B)
  let V := fun ω A B => oneRow L A B (H ω A B)
  refine (ENNReal.div_le_div_right (b := rows L β
    (fun ω A B => (U A B + V ω A B * c) * s)) ?_ _).trans ?_
  · refine lintegral_mono fun ω => ENNReal.div_le_div_right (tsum_le_tsum fun B => ?_) _
    exact h ω _ B
  rw [rows_mul _ ht, ENNReal.mul_div_mul_right _ _ hs ht, rows_add hβ U, rows_mul V hc,
    ENNReal.add_div, ENNReal.mul_div_right_comm (b := c)]
  exact le_rfl

private theorem choose_le (ω : Conf) (x y w : Site) (j : ℕ) :
    ((branch ω x y w).choose j : ℝ≥0∞) ≤ (pivotalDist ω x w : ℝ≥0∞)^j := by
  have hf : (pivotalBonds ω x w).Finite := by
    by_cases h : w ∈ cluster ω x
    · exact pivotalBonds_finite h
    · simp [pivotalBonds, h]
  have hle : branch ω x y w ≤ pivotalDist ω x w :=
    Set.ncard_le_ncard Set.inter_subset_right hf
  exact_mod_cast (Nat.choose_le_pow (branch ω x y w) j).trans (Nat.pow_le_pow_left hle j)

private theorem cutoff (R t : ℝ≥0∞) (hR : 1 ≤ R) (m : ℕ) (ht : 1 ≤ R^m * t)
    (u v x y : ℝ≥0∞) :
    max (max 1 (max u v)) (max x y) ^ r ≤
      R^r + (u^(r+m) * t + v^(r+m) * t + x^(r+m) * t + y^(r+m) * t) := by
  have h (a b : ℝ≥0∞) (hab : a^(r+m) * t ≤ b) : a^r ≤ R^r + b := by
    rcases le_total a R with h|h
    · exact (pow_le_pow_left₀ zero_le h r).trans le_self_add
    refine le_trans ?_ (hab.trans le_add_self)
    rw [pow_add, mul_assoc]
    exact le_mul_of_one_le_right zero_le (ht.trans (mul_le_mul_left
      (pow_le_pow_left₀ zero_le h _) _))
  have eq (a b : ℝ≥0∞) : max a b ^ r = max (a^r) (b^r) :=
    (show Monotone (fun a : ℝ≥0∞ => a^r) from fun _ _ h => pow_le_pow_left₀ zero_le h r).map_max
  simp only [eq, max_le_iff]
  exact ⟨⟨(pow_le_pow_left₀ zero_le hR _).trans le_self_add,
    h u _ ((le_self_add.trans le_self_add).trans le_self_add),
    h v _ ((le_add_self.trans le_self_add).trans le_self_add)⟩,
    h x _ (le_add_self.trans le_self_add), h y _ le_add_self⟩

private theorem pair_eq (F : Shape → Shape → ℝ≥0∞) :
    pair L β F = rootBracket L β (fun ω A =>
        ∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * F A B) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
  unfold pair E rows
  simp only [one_const, size]

@[expose] def moment (L : ℕ) (β : ℝ≥0) (r : ℕ) (b : Bool) :=
  rootBracket L β (fun ω A =>
    ∑' B : {B : clusters ω // (B : Shape) ≠ A},
      size A * ∑' w : (B : Shape), ∑' x : A, ∑' y : (B : Shape),
        ∑' x' : A, ∑' y' : (B : Shape),
          J L x y * J L x' y' *
            (ENNReal.ofReal ((1 + ((pivotalDist ω y w + pivotalDist ω y' w : ℕ) : ℝ) /
              clockScale L β) ^ (r-2) *
              (if b then normalizedVolume L β A + normalizedVolume L β B else 1)) *
              Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A B)) /
    ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)

@[expose] def pairSq (L : ℕ) (β : ℝ≥0) :=
  rootBracket L β (fun ω A =>
    ∑' H : {H : clusters ω // (H : Shape) ≠ A},
      size A * size H * mergeRate L A H *
        Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A H ^ 2) /
    ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

private theorem reindex (ω : Conf) (A : Shape) (f : Shape → ℝ≥0∞) :
    (∑' H : {H : clusters ω // (H : Shape) ≠ A}, f H) =
    (∑' H : {H : Shape // H ∈ clusters ω ∧ H ≠ A}, f H) :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun H => H ∈ clusters ω) (fun H => H ≠ A)).tsum_eq
    (fun H => f H.val)

theorem pairSq_eq : pairSq L β =
    rootBracket L β (fun ω A =>
      ∑' H : {H : Shape // H ∈ clusters ω ∧ H ≠ A},
        size A * size H * mergeRate L A H *
          Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A H ^ 2) /
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) := by
  unfold pairSq
  congr 2
  funext ω A
  exact reindex ω A fun H => size A * size H * mergeRate L A H * Y L _ A H ^ 2

private theorem ordered (L : ℕ) (A B : Shape) (f : Site → Site → Site → ℝ≥0∞) :
    twoRow L A B (fun y w => f (y 0) (y 1) w) =
      size A * ∑' w : B, ∑' x : A, ∑' y : B, ∑' x' : A, ∑' y' : B,
        J L x y * J L x' y' * f y y' w := by
  simp only [twoRow, ENNReal.tsum_set_const, size, Fin.prod_univ_two]
  congr 1
  refine tsum_congr fun w => ?_
  rw [Auxiliary538.tsum_fin_two_eq (fun x x' : A => ∑' y : Fin 2 → B,
    J L x (y 0) * J L x' (y 1) * f (y 0) (y 1) w)]
  refine tsum_congr fun x => ?_
  rw [tsum_comm (ι := B) (ι' := A)]
  exact tsum_congr fun x' => Auxiliary538.tsum_fin_two_eq (fun y y' : B => J L x y * J L x' y' * f y y' w)

private def test (L : ℕ) (β : ℝ≥0) (r : ℕ) (b : Bool) (ω : Conf) (A B : Shape)
    (y : Fin 2 → Site) (w : Site) :=
  poly r (clockScale L β) ω (y 0) (y 1) w *
    wt L (ENNReal.ofReal (flowG L β * chiReal L β)) (zetaReal L β) b A B

private theorem moment_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (hn : 0 < clockScale L β)
    (r : ℕ) (b : Bool) : moment L β r b = M2 L β (test L β r b) := by
  have hz := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb))
  unfold moment M2 rows rootBracket
  congr 1
  refine lintegral_congr_ae ((Auxiliary538.ae_all_cluster_finite hb).mono fun ω hω => ?_)
  let A := cluster ω 0
  have hv (B : Shape) (h : B.Finite) : ENNReal.ofReal (normalizedVolume L β B) = Z (zetaReal L β) B := by
    unfold normalizedVolume Z size
    rw [ENNReal.ofReal_div_of_pos hz, ENNReal.ofReal_toReal (by exact_mod_cast h.encard_lt_top.ne)]
  have hu (B : Shape) : 0 ≤ normalizedVolume L β B := div_nonneg ENNReal.toReal_nonneg hz.le
  dsimp only
  apply congrArg (· / size A)
  refine Eq.trans ?_ (reindex ω A (fun B => twoRow L A B (test L β r b ω A B)))
  refine tsum_congr fun B => ?_
  have hf : (B : Shape).Finite := by obtain ⟨x,hx⟩ := B.val.property; rw [← hx]; exact hω _
  have he : ENNReal.ofReal (if b then normalizedVolume L β A + normalizedVolume L β B else 1) =
      label b (Z (zetaReal L β) A) (Z (zetaReal L β) B) := by
    cases b
    · simp [label]
    · exact (ENNReal.ofReal_add (hu A) (hu B)).trans (congrArg₂ (· + ·) (hv A (hω 0)) (hv _ hf))
  unfold test
  rw [ordered L A B (fun y y' w => poly r (clockScale L β) ω y y' w * wt L _ _ b A B)]
  congr 1
  refine tsum_congr fun w => tsum_congr fun x => tsum_congr fun y =>
    tsum_congr fun x' => tsum_congr fun y' => ?_
  unfold A at he ⊢
  rw [Nat.cast_add, add_div, ← add_assoc, ENNReal.ofReal_mul (by positivity), he,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one]
  simp only [poly, dist, wt, mul_assoc]

private def rowTest (L : ℕ) (β : ℝ≥0) (r : ℕ) (b : Bool) (ω : Conf) (A B : Shape) :=
  twoRow L A B (test L β r b ω A B)

private theorem cov (r : ℕ) (b : Bool) (z : Site) (ω : Conf) (A B : Shape) :
    rowTest L β r b (shiftConfig z ω) ((· + z) '' A) ((· + z) '' B) =
      rowTest L β r b ω A B := by
  let e (S : Shape) := Equiv.Set.image (· + z) S (add_left_injective z)
  have he (S : Shape) (x : S) : (e S x).val = x.val + z := rfl
  have hc (S : Shape) : size ((· + z) '' S) = size S :=
    congrArg (fun n : ℕ∞ => (n : ℝ≥0∞)) ((add_left_injective z).encard_image S)
  unfold rowTest twoRow
  rw [← (e A).tsum_eq]
  refine tsum_congr fun v => ?_
  rw [← (e B).tsum_eq]
  refine tsum_congr fun w => ?_
  rw [← (Equiv.piCongrRight fun _ : Fin 2 => e A).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [← (Equiv.piCongrRight fun _ : Fin 2 => e B).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [test, poly, dist, J, Equiv.piCongrRight_apply, Pi.map, he, add_sub_add_right_eq_sub,
    Auxiliary533.pivotal_shift, wt, Z, hc, Y, Auxiliary45.mergeRate_shift]

private theorem meas (r : ℕ) (b : Bool) (A B : Shape) :
    Measurable fun ω => rowTest L β r b ω A B := by
  have h (x y : Site) : Measurable (fun ω => dist (clockScale L β) ω x y) :=
    (measurable_of_countable (fun k : ℕ => ENNReal.ofReal ((k : ℝ) / clockScale L β))).comp
      (Auxiliary107.pivotalDist_measurable _ _)
  exact Measurable.tsum fun _ => Measurable.tsum fun w => Measurable.tsum fun _ =>
    Measurable.tsum fun y => measurable_const.mul (Measurable.mul_const
      (((measurable_const.add (h (y 0) w)).add (h (y 1) w)).pow_const _) _)

private theorem both (hb : (β : ℝ≥0∞) < criticalIntensity L) (r : ℕ) (b : Bool) :
    let F := rowTest L β r b
    rows L β (fun ω A B => F ω A B + F ω B A) = 2 * rows L β F := by
  intro F
  have he : rows L β F = rows L β (fun ω A B => F ω B A) :=
    Auxiliary538.pair_mt hb F (cov r b) (fun A B => meas r b A B)
  rw [two_mul, he] -- rewrite the first summand back after splitting
  unfold rows rootBracket
  simp only [tsum_add, ENNReal.add_div]
  have hm : AEMeasurable (fun ω =>
      (∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ cluster ω 0}, F ω (cluster ω 0) B) /
        size (cluster ω 0)) (percolationMeasure L β) := by
    let t := fun ω A B => if B = A then 0 else F ω A B / (size A * size B)
    have h (x : Site) : AEMeasurable (fun ω => t ω (cluster ω 0) (cluster ω x))
        (percolationMeasure L β) := by
      refine Auxiliary538.aemeasurable_comp_cluster_two hb 0 x t fun A B => ?_
      exact Measurable.ite (MeasurableSet.const _) measurable_const ((meas r b A B).div_const _)
    refine (show AEMeasurable (fun ω => ∑' x : Site, t ω (cluster ω 0) (cluster ω x)) (percolationMeasure L β) from AEMeasurable.tsum h).congr ?_
    filter_upwards [Auxiliary538.ae_all_cluster_finite hb] with ω hω
    exact Auxiliary538.tsum_sites_ne ω hω _ (F ω (cluster ω 0)) _
  unfold size at hm
  rw [lintegral_add_left' hm]
  exact congrArg (· + _) he

private theorem branch_le (ω : Conf) (x y v : Site) (n : ℝ) (hn : 0 < n)
    (D : ℝ≥0∞) (hd : dist n ω x v ≤ D) (j : ℕ) :
    ((branch ω x y v).choose j : ℝ≥0∞) ≤ (ENNReal.ofReal n * D)^j := by
  refine (choose_le _ _ _ _ _).trans (pow_le_pow_left₀ zero_le ?_ _)
  refine le_trans ?_ (mul_le_mul_right hd _)
  rw [dist, ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast,
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hn).ne' ENNReal.ofReal_ne_top]

private theorem branches (ω : Conf) (x y : Fin 2 → Site) (v w : Site)
    (n : ℝ) (hn : 0 < n) (i k : Fin r) (hk : k < i) :
    (ENNReal.ofReal (n ^ (r - 2)))⁻¹ *
      ((branch ω (x 1) (x 0) v).choose 0 : ℝ≥0∞) *
      ((branch ω (x 0) (x 1) v).choose (k.val - 0) : ℝ≥0∞) *
      ((branch ω (y 0) (y 1) w).choose (i.val - k.val - 1) : ℝ≥0∞) *
      ((branch ω (y 1) (y 0) w).choose (r - i.val - 1) : ℝ≥0∞) ≤
      poly r n ω (y 0) (y 1) w + poly r n ω (x 0) (x 1) v := by
  let D := max (1 + dist n ω (y 0) w + dist n ω (y 1) w)
    (1 + dist n ω (x 0) v + dist n ω (x 1) v)
  have hx : dist n ω (x 0) v ≤ D := le_max_of_le_right (le_add_self.trans le_self_add)
  have hy : dist n ω (y 0) w ≤ D := le_max_of_le_left (le_add_self.trans le_self_add)
  have hz : dist n ω (y 1) w ≤ D := le_max_of_le_left le_add_self
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_right (branch_le _ _ _ _ _ hn D hx _) _)
    (branch_le _ _ _ _ _ hn D hy _) zero_le zero_le) (branch_le _ _ _ _ _ hn D hz _) zero_le zero_le).trans ?_
  rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add,
    show k.val + (i.val - k.val - 1 + (r - i.val - 1)) = r - 2 by omega,
    mul_pow, ENNReal.ofReal_pow hn.le, ENNReal.inv_mul_cancel_left
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hn).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  unfold D poly
  cases max_choice (1 + dist n ω (y 0) w + dist n ω (y 1) w)
    (1 + dist n ω (x 0) v + dist n ω (x 1) v) with
  | inl h => rw [h]; exact le_self_add
  | inr h => rw [h]; exact le_add_self

@[expose] def switched (L : ℕ) (β : ℝ≥0) [NeZero r] (i k : Fin r) (b : Bool) :=
  rootBracket L β (fun ω A =>
    ∑' H : {H : Shape // H ∈ clusters ω ∧ H ≠ A},
      ∑' (v : A) (w : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
        (∏ j, J L (x j) (y j)) *
          ((ENNReal.ofReal (clockScale L β ^ (r - 2)))⁻¹ *
            ((branch ω (x 1) (x 0) v).choose (0 : Fin r).val : ℝ≥0∞) *
            ((branch ω (x 0) (x 1) v).choose (k.val - (0 : Fin r).val) : ℝ≥0∞) *
            ((branch ω (y 0) (y 1) w).choose (i.val - k.val - 1) : ℝ≥0∞) *
            ((branch ω (y 1) (y 0) w).choose (r - i.val - 1) : ℝ≥0∞) *
            wt L (ENNReal.ofReal (flowG L β * chiReal L β)) (zetaReal L β) b A H)) /
    ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)

private theorem flip (r : ℕ) (b : Bool) (ω : Conf) (A B : Shape) :
    (∑' (v : A) (_w : B) (x : Fin 2 → A) (y : Fin 2 → B),
      (∏ j, J L (x j) (y j)) * test L β r b ω B A (fun j => x j) v) =
    rowTest L β r b ω B A := by
  have hj (x y : Site) : J L x y = J L y x := by
    unfold J
    rw [← Bridge.interaction_neg L (y-x), neg_sub]
  unfold rowTest twoRow
  rw [tsum_comm]
  refine tsum_congr fun _ => tsum_congr fun v => ?_
  rw [tsum_comm]
  exact tsum_congr fun y => tsum_congr fun x => congrArg (· * _) (Finset.prod_congr rfl fun j _ => hj _ _)

theorem switched_le [NeZero r] (hb : (β : ℝ≥0∞) < criticalIntensity L) (hn : 0 < clockScale L β)
    (b : Bool) {i k : Fin r} (hk : k < i) :
    switched L β i k b ≤ 2 * moment L β r b := by
  rw [moment_eq hb hn]
  unfold M2 switched
  rw [← mul_div_assoc]
  apply ENNReal.div_le_div_right
  change _ ≤ 2 * rows L β (rowTest L β r b)
  rw [← both hb r b]
  refine lintegral_mono fun ω => ENNReal.div_le_div_right (tsum_le_tsum fun B => ?_) _
  let A := cluster ω 0
  dsimp only
  rw [← flip r b ω (cluster ω 0) B]
  unfold rowTest twoRow
  simp only [← tsum_add]
  refine tsum_le_tsum fun v => tsum_le_tsum fun w => tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
  have he : wt L (ENNReal.ofReal (flowG L β * chiReal L β)) (zetaReal L β) b B A =
      wt L (ENNReal.ofReal (flowG L β * chiReal L β)) (zetaReal L β) b A B := by
    simp only [wt, label, Y, Auxiliary45.mergeRate_symm L B A, add_comm (Z _ B)]
  unfold test
  unfold A at he
  rw [he, ← mul_add, ← add_mul]
  exact mul_le_mul_right (mul_le_mul_left (branches ω (fun j => x j) (fun j => y j) v w _ hn i k hk) _) _

private theorem row_bound (L : ℕ) (A B : Shape) (b t u v s : ℝ≥0∞) (hs : s ≠ 0) (hst : s ≠ ⊤)
    (p : Site → Site → ℝ≥0∞) :
    twoRow L A B (fun y w => (b + (u*t + v*t + p (y 0) w*t + p (y 1) w*t)) * Y L s A B) ≤
      (oneRow L A B (fun _ _ => Y L s A B ^ 2 * b + ((u^2 + v^2) +
        Y L s A B ^ 4 * 4) * t) + oneRow L A B (fun y w => p y w ^ 2) * (2*t)) * s := by
  let q := Y L s A B
  have hW : mergeRate L A B = q * s := (ENNReal.div_mul_cancel hs hst).symm
  have hc (a) : twoRow L A B (fun _ _ => a) =
      oneRow L A B (fun _ _ => a) * mergeRate L A B := two_one L A B (fun _ _ => a) 0
  have hp (i : Fin 2) : twoRow L A B (fun y w => p (y i) w*t*q) =
      oneRow L A B (fun y w => p y w*t*q) * mergeRate L A B := two_one L A B (fun y w => p y w*t*q) i
  simp only [add_mul, two_add]
  rw [hc, hc, hc, hp, hp, hW]
  simp only [← add_mul, ← one_add, ← one_scale, ← mul_assoc]
  apply one_mono
  intro y w
  apply mul_le_mul_left
  calc
    _ = q^2*b + (u*q^2 + v*q^2 + p y w*q^2 + p y w*q^2)*t := by unfold q; ring
    _ ≤ q^2*b + ((u^2+(q^2)^2) + (v^2+(q^2)^2) + (p y w^2+(q^2)^2) + (p y w^2+(q^2)^2))*t :=
      add_le_add le_rfl (mul_le_mul_left (add_le_add (add_le_add (add_le_add
        (young _ _) (young _ _)) (young _ _)) (young _ _)) _)
    _ = _ := by unfold q; ring

@[expose] def cost (r : ℕ) : ℝ := 3 ^ (r-2) * 2

theorem cost_pos (r : ℕ) : 0 < cost r := by unfold cost; positivity

private theorem poly_bound (r : ℕ) (hr : 2 ≤ r) (b : Bool) (u v x y : ℝ≥0∞) :
    (1+x+y)^(r-2) * label b u v ≤
      max (max 1 (max u v)) (max x y) ^ r * ENNReal.ofReal (cost r) := by
  let D := max (max 1 (max u v)) (max x y)
  have h1 : 1 ≤ D := le_max_of_le_left (le_max_left _ _)
  have hx : x ≤ D := le_max_of_le_right (le_max_left _ _)
  have hy : y ≤ D := le_max_of_le_right (le_max_right _ _)
  have hxy : 1+x+y ≤ D * 3 := (add_le_add (add_le_add h1 hx) hy).trans_eq (by ring)
  have huv : label b u v ≤ D * 2 := by
    rw [mul_two]
    cases b
    · exact h1.trans le_self_add
    · exact add_le_add (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
  refine (mul_le_mul (pow_le_pow_left₀ zero_le hxy _) huv zero_le zero_le).trans ?_
  rw [mul_pow, mul_mul_mul_comm, ← pow_succ]
  have he : ENNReal.ofReal (cost r) = (3 : ℝ≥0∞) ^ (r-2) * 2 := by
    unfold cost
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [he]
  exact mul_le_mul_left (pow_le_pow_right₀ h1 (by omega)) _

private theorem estimate (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hn : 0 < clockScale L β) (hr : 2 ≤ r) (b : Bool) (R t : ℝ≥0∞) (hR : 1 ≤ R)
    (m : ℕ) (ht : 1 ≤ R^m * t) (hRf : R ≠ ⊤) (htf : t ≠ ⊤) :
    let Y' := Y L (ENNReal.ofReal (flowG L β * chiReal L β))
    let q := (r+m)*2
    moment L β r b ≤ (pairSq L β * R^r +
      (pair L β (fun A B => Z (zetaReal L β) A ^ q + Z (zetaReal L β) B ^ q) +
        pair L β (fun A B => Y' A B ^ 4) * 4) * t +
      E L β (fun ω _ _ x w => dist (clockScale L β) ω x w ^ q) * (2*t)) *
        ENNReal.ofReal (cost r) := by
  intro Y' q
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hs := (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  have hp : pairSq L β = pair L β (fun A B => Y' A B ^ 2) := by
    rw [pair_eq, pairSq_eq]; rfl
  rw [moment_eq hb hn, hp, ← pair_mul _ (ENNReal.pow_ne_top hRf),
    ← pair_mul _ (by finiteness : (4 : ℝ≥0∞) ≠ ⊤), ← pair_add hb, ← pair_mul _ htf, ← pair_add hb]
  let z := Z (zetaReal L β)
  let p ω x w := dist (clockScale L β) ω x w ^ (r+m)
  let F := fun ω A B (y : Fin 2 → Site) w => (R^r + (z A ^ (r+m) * t + z B ^ (r+m) * t +
    p ω (y 0) w * t + p ω (y 1) w * t)) * Y' A B
  refine le_trans (b := M2 L β F * ENNReal.ofReal (cost r)) ?_ (mul_le_mul_left ?_ _)
  · unfold M2
    rw [← ENNReal.mul_div_right_comm, ← rows_mul _ ENNReal.ofReal_ne_top]
    apply ENNReal.div_le_div_right
    refine lintegral_mono fun ω => ENNReal.div_le_div_right (tsum_le_tsum fun B => ?_) _
    have hscl (A B : Shape) : twoRow L A B (F ω A B) * ENNReal.ofReal (cost r) =
        twoRow L A B (fun y w => F ω A B y w * ENNReal.ofReal (cost r)) := by
      simp only [twoRow, ← mul_assoc, ENNReal.tsum_mul_right]
    dsimp only
    rw [hscl]
    apply two_mono
    intro y w
    unfold test poly wt
    rw [← mul_assoc, mul_right_comm _ (Y' _ _)]
    exact mul_le_mul_left ((poly_bound r hr b _ _ _ _).trans
      (mul_le_mul_left (cutoff R t hR m ht _ _ _ _) _)) _
  · apply collapse hb hG (by finiteness)
    intro ω A B
    simp only [q, pow_mul]
    exact row_bound L A B (R^r) t _ _ _ hs ENNReal.ofReal_ne_top (p ω)

@[expose] def kappa : ℝ := (1/250 : ℝ)/8
@[expose] def alpha (r : ℕ) : ℝ := kappa / (16 * r)
@[expose] def tail (C D c : ℝ) := C + D * 4 + 2*C/c
@[expose] def bound (r : ℕ) (P C D c : ℝ) :=
  2 + cost r + cost r * tail C D c + 2 * cost r * (P + tail C D c)

theorem bound_pos (r : ℕ) {P C D c : ℝ} (hP : 0 < P) (hC : 0 < C) (hD : 0 < D)
    (hc : 0 < c) : 0 < bound r P C D c := by unfold bound cost tail; positivity

private theorem scalar {P C D c d G : ℝ} [NeZero r] (hP : 0 < P) (hC : 0 < C)
    (hD : 0 < D) (hc : 0 < c) (hd : 0 < d) (hd1 : d ≤ 1) (hG : c*d ≤ G)
    (p m : ℝ≥0∞) (hp : p ≤ ENNReal.ofReal (P * d ^ (1 + 1/250 : ℝ)))
    (hm : m ≤ (p * ENNReal.ofReal (d ^ (-(r : ℝ) * alpha r)) +
      (ENNReal.ofReal C + ENNReal.ofReal D * 4) * ENNReal.ofReal (d^3) +
      ENNReal.ofReal (C/G) * (2 * ENNReal.ofReal (d^3))) * ENNReal.ofReal (cost r)) :
    let B := bound r P C D c
    p < ⊤ ∧ m < ⊤ ∧ 2 ≤ B ∧
      d⁻¹ * m.toReal ≤ B * d ^ (-(r : ℝ) * alpha r - 1) * p.toReal + B * d ∧
      2 * d⁻¹ * m.toReal ≤ B * d ^ (kappa / 16) := by
  intro B
  have hp' := hp.trans_lt ENNReal.ofReal_lt_top
  have hfin : p * ENNReal.ofReal (d ^ (-(r : ℝ) * alpha r)) +
      (ENNReal.ofReal C + ENNReal.ofReal D * 4) * ENNReal.ofReal (d^3) +
      ENNReal.ofReal (C/G) * (2 * ENNReal.ofReal (d^3)) < ⊤ := by finiteness
  have hx := cost_pos r
  have ht : 0 < tail C D c := by unfold tail; positivity
  have hg := (mul_pos hc hd).trans_le hG
  have hdiv : C/G * (2*d^3) ≤ 2*C/c * d^2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hg hc]
    nlinarith [mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 2*C*d^2)]
  have hu : (C+D*4)*d^3 ≤ (C+D*4)*d^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le hd1 (by decide)) (by positivity)
  have hb : d⁻¹ * m.toReal ≤ cost r * d ^ (-(r : ℝ) * alpha r - 1) * p.toReal +
      cost r * tail C D c * d := by
    rw [inv_mul_le_iff₀ hd, Real.rpow_sub hd, Real.rpow_one]
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin.ne ENNReal.ofReal_ne_top) hm
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at hr
    simp only [ENNReal.toReal_ofReal hx.le, ENNReal.toReal_ofReal hC.le,
      ENNReal.toReal_ofReal hD.le, ENNReal.toReal_ofReal (div_nonneg hC.le hg.le),
      ENNReal.toReal_ofReal (pow_nonneg hd.le 3), ENNReal.toReal_ofReal (Real.rpow_nonneg hd.le _),
      ENNReal.toReal_ofNat] at hr
    apply hr.trans
    refine (mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl hu) hdiv) hx.le).trans_eq ?_
    unfold tail
    field_simp
    ring
  have h2 : 2 ≤ B := by unfold B bound; linarith [mul_pos hx ht, mul_pos hx (add_pos hP ht)]
  refine ⟨hp', hm.trans_lt (by finiteness), h2, hb.trans ?_, ?_⟩
  · have h1 : cost r ≤ B := by unfold B bound; linarith [mul_pos hx ht, mul_pos hx (add_pos hP ht)]
    have h2' : cost r * tail C D c ≤ B := by unfold B bound; linarith [mul_pos hx (add_pos hP ht)]
    gcongr
  have hpR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_ofReal (by positivity)] at hpR
  have hpow : d ^ (-(r : ℝ)*alpha r-1) * d ^ (1+1/250 : ℝ) ≤ d ^ (kappa/16) := by
    rw [← Real.rpow_add hd]
    apply Real.rpow_le_rpow_of_exponent_ge hd hd1
    have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
    rw [show -(r : ℝ)*alpha r = -(kappa/16) by unfold alpha; field_simp]
    norm_num [kappa]
  have hl : d ≤ d ^ (kappa/16) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num [kappa] : kappa/16 ≤ 1)
  have hcB : 2 * cost r * (P + tail C D c) ≤ B := by unfold B bound; linarith [mul_pos hx ht]
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hcB (by positivity))
  calc
    _ ≤ 2 * (cost r * d ^ (-(r : ℝ)*alpha r-1) * (P*d ^ (1+1/250 : ℝ)) +
        cost r * tail C D c * d ^ (kappa/16)) := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ cost r * P)]

@[expose] def pairs (L : ℕ) (β : ℝ≥0) (F : Shape → Shape → ℝ≥0∞) :=
  rootBracket L β (fun ω A =>
    ∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ A}, size A * size B * mergeRate L A B * F A B) /
    ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

@[expose] def singlePow (L : ℕ) (β : ℝ≥0) (q : ℕ) :=
  rootBracket L β (fun ω A =>
    ∑' B : {B : Shape // B ∈ clusters ω ∧ B ≠ A}, size A *
      ∑' x : A, ∑' y : B.val, J L x y * ∑' w : B.val, dist (clockScale L β) ω y w ^ q) /
    ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

theorem controlled [NeZero r] (hr : 2 ≤ r) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 0 < clockScale L β) (b : Bool) {P C D c : ℝ} (hP : 0 < P) (hC : 0 < C)
    (hD : 0 < D) (hc : 0 < c) (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    (hG : c * flowLambda L β ≤ flowG L β) {m : ℕ} (hm : 3 ≤ alpha r * m)
    (hp : pairSq L β ≤ ENNReal.ofReal (P * flowLambda L β ^ (1 + 1/250 : ℝ)))
    (hy : pairs L β (fun A B => Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A B ^ 4) ≤
      ENNReal.ofReal (D * flowLambda L β ^ (1 + 1/500 : ℝ)))
    (hz : pairs L β (fun A B => Z (zetaReal L β) A ^ ((r+m)*2) + Z (zetaReal L β) B ^ ((r+m)*2)) ≤
      ENNReal.ofReal C)
    (hs : singlePow L β ((r+m)*2) ≤ ENNReal.ofReal (C / flowG L β)) :
    let B := bound r P C D c
    let d := flowLambda L β
    pairSq L β < ⊤ ∧ moment L β r b < ⊤ ∧ 2 ≤ B ∧
      d⁻¹ * (moment L β r b).toReal ≤ B * d ^ (-(r : ℝ) * alpha r - 1) * (pairSq L β).toReal + B * d ∧
      2 * d⁻¹ * (moment L β r b).toReal ≤ B * d ^ (kappa / 16) := by
  let d := flowLambda L β
  let R := ENNReal.ofReal (d ^ (-alpha r))
  have ha : 0 < alpha r := by unfold alpha kappa; positivity
  have hR : 1 ≤ R :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (neg_nonpos.mpr ha.le))
  have ht : 1 ≤ R ^ m * ENNReal.ofReal (d ^ 3) := by
    unfold R
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.one_le_ofReal, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_natCast, ← Real.rpow_add hd]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num; linarith)
  have hRr : R^r = ENNReal.ofReal (d ^ (-(r : ℝ) * alpha r)) := by
    unfold R
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast hd.le,
      show -alpha r * (r : ℝ) = -(r : ℝ) * alpha r by ring]
  have hy' := hy.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hD.le
    (Real.rpow_le_one hd.le hd1 (by norm_num))))
  apply scalar hP hC hD hc hd hd1 hG _ _ hp
  apply (estimate hb ((mul_pos hc hd).trans_le hG) hn hr b R _ hR m ht
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).trans
  rw [hRr, pair_eq, pair_eq]
  exact mul_le_mul_left (add_le_add (add_le_add le_rfl (mul_le_mul_left
    (add_le_add hz (mul_le_mul_left hy' _)) _)) (mul_le_mul_left hs _)) _

theorem sum_edges (L : ℕ) (q : Fin r → Shape) :
  (∑' (u : (j : Fin r) → q j) (z : (j : Fin r) → q (finRotate r j)),
    ∏ j, J L (u j) (z j)) = cycleWeight L q := by
  have h (u : (j : Fin r) → q j) := prod_weights
    (fun j (z : q (finRotate r j)) => J L (u j) z.val)
  simp_rw [h]
  exact prod_weights (fun j (x : q j) => ∑' z : q (finRotate r j), J L x z)

end
end Auxiliary367
end Z6
