module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
import Z6.Bridge.Law
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.Brackets
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Proofs.ClockHMassDominatesPairBridgeClosure
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# The displaced internal-bond moment bound

The conditional theorem `labelled_internal_opening_displaced_moment_bound_of_inputs` derives the
bound `ℐ[w_j;e_z] ≤ C_j χ⁴ G^(1/2)` from the displaced switching bound, the deficit order, the
uniform spatial moments and the weight and pair moments. The deficit is replaced by `τ(x'-x)
τ(y'-y)`, the two exterior sums cost `χ² w_j(y-x)`, the contact displacements cost `4^j` each, one
contact of `W²` is resolved and the arithmetic-geometric mean inequality (the pointwise form of
Cauchy-Schwarz) closes the pair bracket with `ℚY² ≤ C` and `ℚw_(4j)(x-b) + ℚw_(4j)(y-c) ≤ C/G`.
-/

public section

open MeasureTheory UnitAddTorus Filter
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2582

/-! ### Weights -/

theorem w3_le {w : Site → ℝ} (hw0 : ∀ v, 0 ≤ w v) (hsub : ∀ u v, w (u + v) ≤ w u * w v)
    (a b c : Site) : w (a + b + c) ≤ w a * w b * w c :=
  (hsub (a + b) c).trans (mul_le_mul_of_nonneg_right (hsub a b) (hw0 c))

theorem latticeEuclid_neg' (x : Site) : latticeEuclid (-x) = -latticeEuclid x := by
  ext i
  simp [latticeEuclid]

/-! ### Sums in `ℝ≥0∞` -/

theorem tsum_swap4 {α β γ δ : Type*} (F : α → β → γ → δ → ℝ≥0∞) :
    ∑' x, ∑' y, ∑' a, ∑' b, F x y a b = ∑' a, ∑' b, ∑' x, ∑' y, F x y a b := by
  calc ∑' x, ∑' y, ∑' a, ∑' b, F x y a b = ∑' x, ∑' a, ∑' y, ∑' b, F x y a b :=
        tsum_congr fun _ => tsum_comm
    _ = ∑' a, ∑' x, ∑' y, ∑' b, F x y a b := tsum_comm
    _ = ∑' a, ∑' x, ∑' b, ∑' y, F x y a b :=
        tsum_congr fun _ => tsum_congr fun _ => tsum_comm
    _ = ∑' a, ∑' b, ∑' x, ∑' y, F x y a b := tsum_congr fun _ => tsum_comm

theorem tsum_comm' {α β : Type*} (f : α → β → ℝ≥0∞) :
    ∑' a, ∑' b, f a b = ∑' b, ∑' a, f a b := tsum_comm

theorem prod_tsum2 {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (R : ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) * R = ∑' a, ∑' b, f a * g b * R := by
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]

theorem prod_tsum4 {α β γ δ : Type*} (f : α → β → ℝ≥0∞) (g : γ → δ → ℝ≥0∞) :
    (∑' x, ∑' e, f x e) * (∑' a, ∑' b, g a b) = ∑' x, ∑' e, ∑' a, ∑' b, f x e * g a b := by
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun e => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]

theorem amgm (p q s : ℝ≥0∞) (hs0 : s ≠ 0) (hst : s ≠ ⊤) :
    p * q ≤ s * p ^ 2 + s⁻¹ * q ^ 2 := by
  rcases le_or_gt q (s * p) with h | h
  · calc p * q ≤ p * (s * p) := by gcongr
      _ = s * p ^ 2 := by ring
      _ ≤ _ := le_self_add
  · have hp : p ≤ s⁻¹ * q := by
      calc p = s⁻¹ * (s * p) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hs0 hst, one_mul]
        _ ≤ s⁻¹ * q := by gcongr
    calc p * q ≤ s⁻¹ * q * q := by gcongr
      _ = s⁻¹ * q ^ 2 := by ring
      _ ≤ _ := le_add_self

theorem sq_mul_le (u v : ℝ≥0∞) : (u * v) ^ 2 ≤ u ^ 4 + v ^ 4 := by
  rcases le_total u v with h | h
  · calc (u * v) ^ 2 ≤ (v * v) ^ 2 := by gcongr
      _ = v ^ 4 := by ring
      _ ≤ _ := le_add_self
  · calc (u * v) ^ 2 ≤ (u * u) ^ 2 := by gcongr
      _ = u ^ 4 := by ring
      _ ≤ _ := le_self_add

/-! ### Root brackets -/

theorem rb_mono {L : ℕ} {β : ℝ≥0} {F G : (Bond → Bool) → Set Site → ℝ≥0∞}
    (h : ∀ ω A, F ω A ≤ G ω A) : rootBracket L β F ≤ rootBracket L β G :=
  lintegral_mono fun _ => ENNReal.div_le_div_right (h _ _) _

theorem rb_const_mul {L : ℕ} {β : ℝ≥0} (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (F : (Bond → Bool) → Set Site → ℝ≥0∞) :
    rootBracket L β (fun ω A => c * F ω A) = c * rootBracket L β F := by
  unfold rootBracket
  simp_rw [mul_div_assoc]
  exact lintegral_const_mul' c _ hc

/-! ### The deficit replacement and the exterior sums -/

/-- The deficit is at most `τ(x'-x) τ(y'-y)`; with `w(y'-x') ≤ w(x'-x) w(y-x) w(y'-y)` the
displaced sum is at most `w(y-x) (∑ w τ)²`. -/
theorem inner_le {L : ℕ} {β : ℝ≥0} (w : Site → ℝ) (hw0 : ∀ v, 0 ≤ w v)
    (hsub : ∀ u v, w (u + v) ≤ w u * w v) (hsym : ∀ v, w (-v) = w v)
    (U : Finset Site) (hD : ∀ x x' y y', 0 ≤ vertexDeficit L β U x x' y y') (x y : Site) :
    ∑' x' : Site, ∑' y' : Site,
        ENNReal.ofReal (w (y' - x')) * ‖vertexDeficit L β U x x' y y'‖ₑ ≤
      ENNReal.ofReal (w (y - x)) *
        ((∑' u, ENNReal.ofReal (w u) * twoPoint L β u) *
          (∑' u, ENNReal.ofReal (w u) * twoPoint L β u)) := by
  have hterm : ∀ x' y', ENNReal.ofReal (w (y' - x')) * ‖vertexDeficit L β U x x' y y'‖ₑ ≤
      ENNReal.ofReal (w (y - x)) * ((ENNReal.ofReal (w (x' - x)) * twoPoint L β (x' - x)) *
        (ENNReal.ofReal (w (y' - y)) * twoPoint L β (y' - y))) := by
    intro x' y'
    have hDle : ‖vertexDeficit L β U x x' y y'‖ₑ ≤
        twoPoint L β (x' - x) * twoPoint L β (y' - y) := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hD x x' y y')]
      calc ENNReal.ofReal (vertexDeficit L β U x x' y y')
          ≤ ENNReal.ofReal (twoPointOff L β U x x' * twoPointOff L β U y y').toReal := by
            apply ENNReal.ofReal_le_ofReal
            unfold vertexDeficit
            exact sub_le_self _ ENNReal.toReal_nonneg
        _ ≤ twoPointOff L β U x x' * twoPointOff L β U y y' := ENNReal.ofReal_toReal_le
        _ ≤ _ := mul_le_mul' (Auxiliary227.twoPointOff_le_twoPoint L β U x x')
            (Auxiliary227.twoPointOff_le_twoPoint L β U y y')
    have hwle : ENNReal.ofReal (w (y' - x')) ≤
        ENNReal.ofReal (w (x' - x)) * ENNReal.ofReal (w (y - x)) *
          ENNReal.ofReal (w (y' - y)) := by
      rw [← ENNReal.ofReal_mul (hw0 _), ← ENNReal.ofReal_mul (mul_nonneg (hw0 _) (hw0 _))]
      apply ENNReal.ofReal_le_ofReal
      have h := w3_le hw0 hsub (-(x' - x)) (y - x) (y' - y)
      rw [hsym] at h
      calc w (y' - x') = w (-(x' - x) + (y - x) + (y' - y)) := by congr 1; abel
        _ ≤ _ := h
    calc _ ≤ (ENNReal.ofReal (w (x' - x)) * ENNReal.ofReal (w (y - x)) *
          ENNReal.ofReal (w (y' - y))) * (twoPoint L β (x' - x) * twoPoint L β (y' - y)) :=
          mul_le_mul' hwle hDle
      _ = _ := by ring
  have hshift (z : Site) : ∑' x' : Site, ENNReal.ofReal (w (x' - z)) * twoPoint L β (x' - z) =
      ∑' u, ENNReal.ofReal (w u) * twoPoint L β u :=
    (Equiv.subRight z).tsum_eq (fun u => ENNReal.ofReal (w u) * twoPoint L β u)
  calc _ ≤ ∑' x' : Site, ∑' y' : Site, ENNReal.ofReal (w (y - x)) *
        ((ENNReal.ofReal (w (x' - x)) * twoPoint L β (x' - x)) *
          (ENNReal.ofReal (w (y' - y)) * twoPoint L β (y' - y))) :=
        tsum_le_tsum fun x' => tsum_le_tsum fun y' => hterm x' y'
    _ = ENNReal.ofReal (w (y - x)) *
        ((∑' x' : Site, ENNReal.ofReal (w (x' - x)) * twoPoint L β (x' - x)) *
          (∑' y' : Site, ENNReal.ofReal (w (y' - y)) * twoPoint L β (y' - y))) := by
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = _ := by rw [hshift x, hshift y]

/-- The exterior sums: `∑_(x,y) J_A(x) J_B(y) w(y-x) ≤ c² ∑_(a ∈ A, b ∈ B) w(b-a)` when
`w ≤ c` on the support of `J` and `∑ J = 1`. -/
theorem outer_le {L : ℕ} (hL : 1 ≤ L) (w : Site → ℝ) (hw0 : ∀ v, 0 ≤ w v)
    (hsub : ∀ u v, w (u + v) ≤ w u * w v) (hsym : ∀ v, w (-v) = w v)
    {c : ℝ} (hc : 0 ≤ c) (hJw : ∀ v, 0 < interaction L v → w v ≤ c)
    (A₀ B₀ U : Finset Site) (Q : ℝ≥0∞) :
    ∑' x : {v : Site // v ∉ U}, ∑' y : {v : Site // v ∉ U},
      ENNReal.ofReal (attachWeight L A₀ x) * ENNReal.ofReal (attachWeight L B₀ y) *
        (ENNReal.ofReal (w ((y : Site) - x)) * Q) ≤
      ENNReal.ofReal c * ENNReal.ofReal c * Q *
        ∑' a : (A₀ : Set Site), ∑' b : (B₀ : Set Site), ENNReal.ofReal (w ((b : Site) - a)) := by
  have hJ0 : ∀ v, 0 ≤ interaction L v := Bridge.interaction_nonneg L
  have hJ : ∀ a : Site, ∑' x : Site, ENNReal.ofReal (interaction L (x - a)) = 1 := by
    intro a
    have he : (fun x : Site => interaction L (x - a)) = fun x => interaction L (x + -a) := by
      funext x; rw [sub_eq_add_neg]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => hJ0 _)
      (by rw [he]; exact Auxiliary269.summable_interaction_add L (-a)), he,
      Auxiliary269.tsum_interaction_add hL, ENNReal.ofReal_one]
  have hAW : ∀ (C₀ : Finset Site) (x : Site), ENNReal.ofReal (attachWeight L C₀ x) =
      ∑' a : (C₀ : Set Site), ENNReal.ofReal (interaction L (x - a)) := by
    intro C₀ x
    unfold attachWeight
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hJ0 _),
      Finset.tsum_subtype' C₀ (fun a => ENNReal.ofReal (interaction L (x - a)))]
  have hreal : ∀ x y a b : Site, interaction L (x - a) * interaction L (y - b) * w (y - x) ≤
      c * c * w (b - a) * (interaction L (x - a) * interaction L (y - b)) := by
    intro x y a b
    rcases (hJ0 (x - a)).eq_or_lt with h1 | h1
    · rw [← h1]; simp
    rcases (hJ0 (y - b)).eq_or_lt with h2 | h2
    · rw [← h2]; simp
    have hw : w (y - x) ≤ c * c * w (b - a) := by
      have h := w3_le hw0 hsub (a - x) (b - a) (y - b)
      have e1 : a - x + (b - a) + (y - b) = y - x := by abel
      have e2 : w (a - x) = w (x - a) := by rw [← hsym (x - a), neg_sub]
      rw [e1, e2] at h
      calc w (y - x) ≤ w (x - a) * w (b - a) * w (y - b) := h
        _ ≤ c * w (b - a) * c :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hJw _ h1) (hw0 _)) (hJw _ h2) (hw0 _)
            (mul_nonneg hc (hw0 _))
        _ = c * c * w (b - a) := by ring
    calc _ ≤ interaction L (x - a) * interaction L (y - b) * (c * c * w (b - a)) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg h1.le h2.le)
      _ = _ := by ring
  have hterm : ∀ (x y : Site) (a b : Site),
      ENNReal.ofReal (interaction L (x - a)) * ENNReal.ofReal (interaction L (y - b)) *
        (ENNReal.ofReal (w (y - x)) * Q) ≤
      ENNReal.ofReal c * ENNReal.ofReal c * Q * (ENNReal.ofReal (w (b - a)) *
        (ENNReal.ofReal (interaction L (x - a)) * ENNReal.ofReal (interaction L (y - b)))) := by
    intro x y a b
    have h := ENNReal.ofReal_le_ofReal (hreal x y a b)
    rw [ENNReal.ofReal_mul (mul_nonneg (hJ0 _) (hJ0 _)), ENNReal.ofReal_mul (hJ0 _),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc hc) (hw0 _)),
      ENNReal.ofReal_mul (mul_nonneg hc hc), ENNReal.ofReal_mul hc,
      ENNReal.ofReal_mul (hJ0 _)] at h
    calc _ = ENNReal.ofReal (interaction L (x - a)) * ENNReal.ofReal (interaction L (y - b)) *
          ENNReal.ofReal (w (y - x)) * Q := by ring
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal c * ENNReal.ofReal (w (b - a)) *
          (ENNReal.ofReal (interaction L (x - a)) * ENNReal.ofReal (interaction L (y - b))) * Q :=
          mul_le_mul' h le_rfl
      _ = _ := by ring
  calc _ ≤ ∑' x : Site, ∑' y : Site,
        ENNReal.ofReal (attachWeight L A₀ x) * ENNReal.ofReal (attachWeight L B₀ y) *
          (ENNReal.ofReal (w (y - x)) * Q) :=
        (tsum_le_tsum fun x : {v : Site // v ∉ U} => tsum_comp_le_tsum_of_injective
          (f := (Subtype.val : {v : Site // v ∉ U} → Site)) Subtype.val_injective
          (fun y : Site => ENNReal.ofReal (attachWeight L A₀ x) *
            ENNReal.ofReal (attachWeight L B₀ y) * (ENNReal.ofReal (w (y - x)) * Q))).trans
          (tsum_comp_le_tsum_of_injective (f := (Subtype.val : {v : Site // v ∉ U} → Site))
            Subtype.val_injective (fun x : Site => ∑' y : Site,
            ENNReal.ofReal (attachWeight L A₀ x) * ENNReal.ofReal (attachWeight L B₀ y) *
              (ENNReal.ofReal (w (y - x)) * Q)))
    _ = ∑' x : Site, ∑' y : Site, ∑' a : (A₀ : Set Site), ∑' b : (B₀ : Set Site),
        ENNReal.ofReal (interaction L (x - a)) * ENNReal.ofReal (interaction L (y - b)) *
          (ENNReal.ofReal (w (y - x)) * Q) := by
      refine tsum_congr fun x => tsum_congr fun y => ?_
      rw [hAW, hAW]
      exact prod_tsum2 _ _ _
    _ ≤ ∑' x : Site, ∑' y : Site, ∑' a : (A₀ : Set Site), ∑' b : (B₀ : Set Site),
        ENNReal.ofReal c * ENNReal.ofReal c * Q * (ENNReal.ofReal (w ((b : Site) - a)) *
          (ENNReal.ofReal (interaction L (x - a)) * ENNReal.ofReal (interaction L (y - b)))) :=
        tsum_le_tsum fun x => tsum_le_tsum fun y => tsum_le_tsum fun a => tsum_le_tsum fun b =>
          hterm x y a b
    _ = ∑' a : (A₀ : Set Site), ∑' b : (B₀ : Set Site), ∑' x : Site, ∑' y : Site,
        ENNReal.ofReal c * ENNReal.ofReal c * Q * (ENNReal.ofReal (w ((b : Site) - a)) *
          (ENNReal.ofReal (interaction L (x - a)) * ENNReal.ofReal (interaction L (y - b)))) :=
        tsum_swap4 _
    _ = ENNReal.ofReal c * ENNReal.ofReal c * Q * ∑' a : (A₀ : Set Site), ∑' b : (B₀ : Set Site),
        ENNReal.ofReal (w ((b : Site) - a)) *
          ((∑' x : Site, ENNReal.ofReal (interaction L (x - a))) *
            (∑' y : Site, ENNReal.ofReal (interaction L (y - b)))) := by
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = _ := by simp_rw [hJ, mul_one]

/-- One contact of `W(A,B)²` is resolved; the displacement `b-a` costs `w(x-a) c w(b-e)` across
the contact `(x,e)`. -/
theorem resolve_le {L : ℕ} (w : Site → ℝ) (hw0 : ∀ v, 0 ≤ w v)
    (hsub : ∀ u v, w (u + v) ≤ w u * w v)
    {c : ℝ} (hc : 0 ≤ c) (hJw : ∀ v, 0 < interaction L v → w v ≤ c) (A B : Set Site) :
    mergeRate L A B * mergeRate L A B *
        ∑' a : A, ∑' b : B, ENNReal.ofReal (w ((b : Site) - a)) ≤
      ENNReal.ofReal c * ∑' (a : A) (x : A) (e : B) (b : B),
        ENNReal.ofReal (interaction L ((e : Site) - x)) *
          (mergeRate L A B * ENNReal.ofReal (w ((x : Site) - a)) *
            ENNReal.ofReal (w ((b : Site) - e))) := by
  have hJ0 : ∀ v, 0 ≤ interaction L v := Bridge.interaction_nonneg L
  have hreal : ∀ a x e b : Site, interaction L (e - x) * w (b - a) ≤
      c * (interaction L (e - x) * (w (x - a) * w (b - e))) := by
    intro a x e b
    rcases (hJ0 (e - x)).eq_or_lt with h1 | h1
    · rw [← h1]; simp
    have h := w3_le hw0 hsub (x - a) (e - x) (b - e)
    have e1 : x - a + (e - x) + (b - e) = b - a := by abel
    rw [e1] at h
    have hw : w (b - a) ≤ c * (w (x - a) * w (b - e)) :=
      calc w (b - a) ≤ w (x - a) * w (e - x) * w (b - e) := h
        _ ≤ w (x - a) * c * w (b - e) := by
          gcongr
          · exact hw0 _
          · exact hw0 _
          · exact hJw _ h1
        _ = _ := by ring
    calc _ ≤ interaction L (e - x) * (c * (w (x - a) * w (b - e))) :=
          mul_le_mul_of_nonneg_left hw h1.le
      _ = _ := by ring
  have hterm : ∀ a x e b : Site,
      mergeRate L A B * (ENNReal.ofReal (interaction L (e - x)) * ENNReal.ofReal (w (b - a))) ≤
      ENNReal.ofReal c * (ENNReal.ofReal (interaction L (e - x)) *
        (mergeRate L A B * ENNReal.ofReal (w (x - a)) * ENNReal.ofReal (w (b - e)))) := by
    intro a x e b
    have h := ENNReal.ofReal_le_ofReal (hreal a x e b)
    rw [ENNReal.ofReal_mul (hJ0 _), ENNReal.ofReal_mul hc,
      ENNReal.ofReal_mul (hJ0 _), ENNReal.ofReal_mul (hw0 _)] at h
    calc _ = mergeRate L A B * (ENNReal.ofReal (interaction L (e - x)) *
          ENNReal.ofReal (w (b - a))) := rfl
      _ ≤ mergeRate L A B * (ENNReal.ofReal c * (ENNReal.ofReal (interaction L (e - x)) *
          (ENNReal.ofReal (w (x - a)) * ENNReal.ofReal (w (b - e))))) := mul_le_mul' le_rfl h
      _ = _ := by ring
  calc _ = ∑' (x : A) (e : B) (a : A) (b : B), mergeRate L A B *
        (ENNReal.ofReal (interaction L ((e : Site) - x)) * ENNReal.ofReal (w ((b : Site) - a))) := by
        rw [mul_assoc]
        conv_lhs => enter [2, 1]; unfold mergeRate
        rw [prod_tsum4]
        simp_rw [← ENNReal.tsum_mul_left]
    _ ≤ ∑' (x : A) (e : B) (a : A) (b : B), ENNReal.ofReal c *
        (ENNReal.ofReal (interaction L ((e : Site) - x)) *
          (mergeRate L A B * ENNReal.ofReal (w ((x : Site) - a)) *
            ENNReal.ofReal (w ((b : Site) - e)))) :=
        tsum_le_tsum fun x => tsum_le_tsum fun e => tsum_le_tsum fun a => tsum_le_tsum fun b =>
          hterm a x e b
    _ = ∑' (a : A) (x : A) (e : B) (b : B), ENNReal.ofReal c *
        (ENNReal.ofReal (interaction L ((e : Site) - x)) *
          (mergeRate L A B * ENNReal.ofReal (w ((x : Site) - a)) *
            ENNReal.ofReal (w ((b : Site) - e)))) := by
      refine Eq.trans (tsum_congr fun x => tsum_comm' _) ?_
      exact tsum_comm' _
    _ = _ := by simp_rw [ENNReal.tsum_mul_left]

/-! ### The test and the two-point weight -/

/-- `n Lip_d(e_z) ≤ z` for `n ≥ 1` and `0 ≤ z ≤ 1`. -/
theorem lip_le {n z : ℝ} (hn : 1 ≤ n) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    clockDiscreteLip (clockTest n (z : ℂ)) ≤ ENNReal.ofReal (z / n) := by
  have hn0 : 0 < n := by linarith
  have hr0 : 0 ≤ z / n := div_nonneg hz0 hn0.le
  have hr1 : z / n ≤ 1 := (div_le_one hn0).2 (by linarith)
  unfold clockDiscreteLip
  refine iSup_le fun N => ?_
  have h : clockTest n (z : ℂ) (N + 1) - clockTest n (z : ℂ) N =
      ((-((1 - z / n) ^ N * (z / n)) : ℝ) : ℂ) := by
    change (1 - (z : ℂ) / (n : ℂ)) ^ (N + 1) - (1 - (z : ℂ) / (n : ℂ)) ^ N = _
    push_cast
    ring
  rw [h, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.2 hr1) _) hr0)]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_left hr0 (pow_le_one₀ (sub_nonneg.2 hr1) (by linarith)))

/-- The real weighted two-point sum in `ℝ≥0∞`. -/
theorem tau_sum_le {L : ℕ} {β : ℝ≥0} (w : Site → ℝ) (hw0 : ∀ v, 0 ≤ w v) {B : ℝ}
    (hsum : Summable fun x => (twoPoint L β x).toReal * w x)
    (hle : (∑' x, (twoPoint L β x).toReal * w x) ≤ B) :
    ∑' u, ENNReal.ofReal (w u) * twoPoint L β u ≤ ENNReal.ofReal B := by
  have : IsProbabilityMeasure (percolationMeasure L β) := by
    unfold percolationMeasure; infer_instance
  have hfin : ∀ u, twoPoint L β u ≠ ⊤ := fun u => measure_ne_top _ _
  calc _ = ∑' u, ENNReal.ofReal ((twoPoint L β u).toReal * w u) := by
        refine tsum_congr fun u => ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin u), mul_comm]
    _ = ENNReal.ofReal (∑' u, (twoPoint L β u).toReal * w u) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun u => mul_nonneg ENNReal.toReal_nonneg (hw0 u))
          hsum).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hle

/-! ### The pair bracket -/

/-- A sum over the two marks and the resolved contact of a cluster pair, weighted by `J`. -/
noncomputable def contactSum (L : ℕ) (A B : Set Site) (h : Site → Site → Site → Site → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∑' (b : A) (x : A) (e : B) (y : B),
    ENNReal.ofReal (interaction L ((e : Site) - x)) * h b x e y

theorem tsum4_mul_left {α β γ δ : Type*} (E : ℝ≥0∞) (F : α → β → γ → δ → ℝ≥0∞) :
    ∑' (a : α) (b : β) (c : γ) (d : δ), E * F a b c d =
      E * ∑' (a : α) (b : β) (c : γ) (d : δ), F a b c d := by
  simp only [ENNReal.tsum_mul_left]

theorem sum4_split {α β γ δ : Type*} (t₁ t₂ t₃ : α → β → γ → δ → ℝ≥0∞) (s r : ℝ≥0∞) :
    ∑' (a : α) (b : β) (c : γ) (d : δ), (s * t₁ a b c d + r * (t₂ a b c d + t₃ a b c d)) =
      s * ∑' (a : α) (b : β) (c : γ) (d : δ), t₁ a b c d +
        r * (∑' (a : α) (b : β) (c : γ) (d : δ), t₂ a b c d +
          ∑' (a : α) (b : β) (c : γ) (d : δ), t₃ a b c d) := by
  simp only [tsum_add, ENNReal.tsum_mul_left]

/-- The pointwise pair bound: deficit replacement, the exterior sums and one resolved contact. -/
theorem pair_point {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (f : Site → ℝ≥0) (w : Site → ℝ)
    (hf : ∀ v, (f v : ℝ≥0∞) = ENNReal.ofReal (w v))
    (hw0 : ∀ v, 0 ≤ w v) (hsub : ∀ u v, w (u + v) ≤ w u * w v) (hsym : ∀ v, w (-v) = w v)
    {κ : ℝ} (hκ : 0 ≤ κ) (hJw : ∀ v, 0 < interaction L v → w v ≤ κ)
    (hD : ∀ U x x' y y', 0 ≤ vertexDeficit L β U x x' y y')
    {tb : ℝ} (hT : ∑' u, ENNReal.ofReal (w u) * twoPoint L β u ≤ ENNReal.ofReal tb)
    {E : ℝ≥0∞} (hE0 : E ≠ 0) (hEt : E ≠ ⊤) (A B : Set Site) :
    mergeRate L A B ^ 2 * finLift (fun A₀ => finLift (fun B₀ =>
          ∑' x : {v : Site // v ∉ A₀ ∪ B₀}, ∑' y : {v : Site // v ∉ A₀ ∪ B₀},
            ENNReal.ofReal (attachWeight L A₀ x) * ENNReal.ofReal (attachWeight L B₀ y) *
              ∑' x' : Site, ∑' y' : Site,
                (f (y' - x') : ℝ≥0∞) * ‖vertexDeficit L β (A₀ ∪ B₀) x x' y y'‖ₑ) B) A ≤
      ENNReal.ofReal tb * ENNReal.ofReal tb *
          (ENNReal.ofReal κ * ENNReal.ofReal κ * ENNReal.ofReal κ) * E *
        contactSum L A B (fun b x e y => mergeRate L A B / E * ENNReal.ofReal (w (x - b)) *
          ENNReal.ofReal (w (y - e))) := by
  by_cases hA : A.Finite
  swap
  · simp [finLift, hA]
  by_cases hB : B.Finite
  swap
  · simp [finLift, hB]
  obtain ⟨A₀, rfl⟩ := hA.exists_finset_coe
  obtain ⟨B₀, rfl⟩ := hB.exists_finset_coe
  simp only [finLift_coe]
  set W := mergeRate L (A₀ : Set Site) (B₀ : Set Site) with hWdef
  set Tb := ENNReal.ofReal tb
  set U := A₀ ∪ B₀
  have hS : ∑' x : {v : Site // v ∉ U}, ∑' y : {v : Site // v ∉ U},
      ENNReal.ofReal (attachWeight L A₀ x) * ENNReal.ofReal (attachWeight L B₀ y) *
        ∑' x' : Site, ∑' y' : Site,
          (f (y' - x') : ℝ≥0∞) * ‖vertexDeficit L β U x x' y y'‖ₑ ≤
      ENNReal.ofReal κ * ENNReal.ofReal κ * (Tb * Tb) *
        ∑' a : (A₀ : Set Site), ∑' b : (B₀ : Set Site), ENNReal.ofReal (w ((b : Site) - a)) := by
    refine le_trans (tsum_le_tsum fun x => tsum_le_tsum fun y => ?_)
      (outer_le hL w hw0 hsub hsym hκ hJw A₀ B₀ U (Tb * Tb))
    refine mul_le_mul' le_rfl ?_
    simp_rw [hf]
    refine (inner_le w hw0 hsub hsym U (hD U) x y).trans (mul_le_mul' le_rfl ?_)
    exact mul_le_mul' hT hT
  have hR := resolve_le w hw0 hsub hκ hJw (A₀ : Set Site) (B₀ : Set Site)
  have hWE : ∀ (a x : (A₀ : Set Site)) (e b : (B₀ : Set Site)),
      ENNReal.ofReal (interaction L ((e : Site) - x)) *
          (W * ENNReal.ofReal (w ((x : Site) - a)) * ENNReal.ofReal (w ((b : Site) - e))) =
        E * (ENNReal.ofReal (interaction L ((e : Site) - x)) *
          (W / E * ENNReal.ofReal (w ((x : Site) - a)) * ENNReal.ofReal (w ((b : Site) - e)))) := by
    intro a x e b
    have hW : W / E * E = W := ENNReal.div_mul_cancel hE0 hEt
    calc _ = ENNReal.ofReal (interaction L ((e : Site) - x)) *
          (W / E * E * ENNReal.ofReal (w ((x : Site) - a)) *
            ENNReal.ofReal (w ((b : Site) - e))) := by rw [hW]
      _ = _ := by ring
  simp only [← hWdef] at hR
  simp_rw [hWE] at hR
  rw [tsum4_mul_left] at hR
  calc W ^ 2 * _ ≤ W ^ 2 * (ENNReal.ofReal κ * ENNReal.ofReal κ * (Tb * Tb) *
        ∑' a : (A₀ : Set Site), ∑' b : (B₀ : Set Site), ENNReal.ofReal (w ((b : Site) - a))) :=
        mul_le_mul' le_rfl hS
    _ = ENNReal.ofReal κ * ENNReal.ofReal κ * (Tb * Tb) *
        (W * W * ∑' a : (A₀ : Set Site), ∑' b : (B₀ : Set Site),
          ENNReal.ofReal (w ((b : Site) - a))) := by ring
    _ ≤ ENNReal.ofReal κ * ENNReal.ofReal κ * (Tb * Tb) * (ENNReal.ofReal κ * (E *
        ∑' (a : (A₀ : Set Site)) (x : (A₀ : Set Site)) (e : (B₀ : Set Site)) (b : (B₀ : Set Site)),
          ENNReal.ofReal (interaction L ((e : Site) - x)) *
            (W / E * ENNReal.ofReal (w ((x : Site) - a)) *
              ENNReal.ofReal (w ((b : Site) - e))))) := mul_le_mul' le_rfl hR
    _ = _ := by unfold contactSum; ring

/-- The pair bracket of the switching bound is at most `K (s ℚY² + s⁻¹ (ℚw⁴ + ℚw⁴))`, up to the
normalizations of `ℚ`. -/
theorem pair_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Site → ℝ≥0) (w m : Site → ℝ) (hf : ∀ v, (f v : ℝ≥0∞) = ENNReal.ofReal (w v))
    (hw0 : ∀ v, 0 ≤ w v) (hsub : ∀ u v, w (u + v) ≤ w u * w v) (hsym : ∀ v, w (-v) = w v)
    {κ : ℝ} (hκ : 0 ≤ κ) (hJw : ∀ v, 0 < interaction L v → w v ≤ κ)
    (hm : ∀ v, m v = w v ^ 4)
    (hD : ∀ U x x' y y', 0 ≤ vertexDeficit L β U x x' y y')
    {tb : ℝ} (hT : ∑' u, ENNReal.ofReal (w u) * twoPoint L β u ≤ ENNReal.ofReal tb)
    {E : ℝ≥0∞} (hE0 : E ≠ 0) (hEt : E ≠ ⊤) (s : ℝ≥0∞) (hs0 : s ≠ 0) (hst : s ≠ ⊤) :
    rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        mergeRate L A B.val ^ 2 * finLift (fun A₀ => finLift (fun B₀ =>
          ∑' x : {v : Site // v ∉ A₀ ∪ B₀}, ∑' y : {v : Site // v ∉ A₀ ∪ B₀},
            ENNReal.ofReal (attachWeight L A₀ x) * ENNReal.ofReal (attachWeight L B₀ y) *
              ∑' x' : Site, ∑' y' : Site,
                (f (y' - x') : ℝ≥0∞) * ‖vertexDeficit L β (A₀ ∪ B₀) x x' y y'‖ₑ) B.val) A) ≤
    ENNReal.ofReal tb * ENNReal.ofReal tb *
        (ENNReal.ofReal κ * ENNReal.ofReal κ * ENNReal.ofReal κ) * E *
      (s * rootBracket L β (fun ω A =>
          ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
            contactSum L A F.val (fun _ _ _ _ => (mergeRate L A F.val / E) ^ 2)) +
        s⁻¹ * (rootBracket L β (fun ω A =>
          ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
            contactSum L A F.val (fun b x _ _ => ENNReal.ofReal (m (x - b)))) +
          rootBracket L β (fun ω A =>
          ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
            contactSum L A F.val (fun _ _ e y => ENNReal.ofReal (m (y - e)))))) := by
  set K := ENNReal.ofReal tb * ENNReal.ofReal tb *
    (ENNReal.ofReal κ * ENNReal.ofReal κ * ENNReal.ofReal κ) * E with hK
  have hKt : K ≠ ⊤ := by
    simp only [hK]
    finiteness
  let Tm (A B : Set Site) : ℝ≥0∞ :=
    contactSum L A B (fun b x e y => mergeRate L A B / E * ENNReal.ofReal (w (x - b)) *
      ENNReal.ofReal (w (y - e)))
  let T₁ (A B : Set Site) : ℝ≥0∞ := contactSum L A B (fun _ _ _ _ => (mergeRate L A B / E) ^ 2)
  let T₂ (A B : Set Site) : ℝ≥0∞ := contactSum L A B (fun b x _ _ => ENNReal.ofReal (m (x - b)))
  let T₃ (A B : Set Site) : ℝ≥0∞ := contactSum L A B (fun _ _ e y => ENNReal.ofReal (m (y - e)))
  have hsplit : ∀ A B : Set Site, Tm A B ≤ s * T₁ A B + s⁻¹ * (T₂ A B + T₃ A B) := by
    intro A B
    simp only [Tm, T₁, T₂, T₃, contactSum]
    rw [← sum4_split]
    refine tsum_le_tsum fun b => tsum_le_tsum fun x => tsum_le_tsum fun e => tsum_le_tsum fun y => ?_
    set J := ENNReal.ofReal (interaction L ((e : Site) - x))
    set Y := mergeRate L A B / E
    set u := ENNReal.ofReal (w ((x : Site) - b))
    set v := ENNReal.ofReal (w ((y : Site) - e))
    have hu : ENNReal.ofReal (m ((x : Site) - b)) = u ^ 4 := by
      rw [hm, ENNReal.ofReal_pow (hw0 _)]
    have hv : ENNReal.ofReal (m ((y : Site) - e)) = v ^ 4 := by
      rw [hm, ENNReal.ofReal_pow (hw0 _)]
    rw [hu, hv]
    have h1 : Y * (u * v) ≤ s * Y ^ 2 + s⁻¹ * (u ^ 4 + v ^ 4) :=
      (amgm Y (u * v) s hs0 hst).trans (add_le_add le_rfl (mul_le_mul' le_rfl (sq_mul_le u v)))
    calc J * (Y * u * v) = J * (Y * (u * v)) := by ring
      _ ≤ J * (s * Y ^ 2 + s⁻¹ * (u ^ 4 + v ^ 4)) := mul_le_mul' le_rfl h1
      _ = _ := by ring
  calc _ ≤ rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, K * Tm A B.val) :=
        rb_mono fun ω A => tsum_le_tsum fun B =>
          pair_point hL f w hf hw0 hsub hsym hκ hJw hD hT hE0 hEt A B.val
    _ = K * rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, Tm A B.val) := by
        simp_rw [ENNReal.tsum_mul_left]
        exact rb_const_mul K hKt _
    _ ≤ K * rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (s * T₁ A B.val + s⁻¹ * (T₂ A B.val + T₃ A B.val))) :=
        mul_le_mul' le_rfl (rb_mono fun ω A => tsum_le_tsum fun B => hsplit A B.val)
    _ = K * (rootBracket L β (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, s * T₁ A B.val) +
        rootBracket L β (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, s⁻¹ * (T₂ A B.val + T₃ A B.val))) :=
        congrArg (K * ·) (Auxiliary45.rootBracket_pair_add hβ (fun A B => s * T₁ A B)
          (fun A B => s⁻¹ * (T₂ A B + T₃ A B)))
    _ = _ := by
        have h₁ : rootBracket L β (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, s * T₁ A B.val) =
            s * rootBracket L β (fun ω A =>
              ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, T₁ A B.val) := by
          simp_rw [ENNReal.tsum_mul_left]
          exact rb_const_mul s hst _
        have h₂ : rootBracket L β (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, s⁻¹ * (T₂ A B.val + T₃ A B.val)) =
            s⁻¹ * (rootBracket L β (fun ω A =>
              ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, T₂ A B.val) +
              rootBracket L β (fun ω A =>
              ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, T₃ A B.val)) := by
          simp_rw [ENNReal.tsum_mul_left]
          rw [rb_const_mul s⁻¹ (ENNReal.inv_ne_top.2 hs0)]
          exact congrArg (s⁻¹ * ·) (Auxiliary45.rootBracket_pair_add hβ T₂ T₃)
        rw [h₁, h₂]

/-! ### Real arithmetic -/

theorem le_ofReal_mul {X Y : ℝ≥0∞} {x y : ℝ} (hX : X ≤ ENNReal.ofReal x)
    (hY : Y ≤ ENNReal.ofReal y) : X * Y ≤ ENNReal.ofReal (x * y) := by
  refine (mul_le_mul' hX hY).trans ?_
  rcases le_total 0 x with hx | hx
  · rw [ENNReal.ofReal_mul hx]
  · rw [ENNReal.ofReal_of_nonpos hx, zero_mul]
    exact bot_le

theorem le_ofReal_add {X Y : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : X ≤ ENNReal.ofReal x) (hY : Y ≤ ENNReal.ofReal y) :
    X + Y ≤ ENNReal.ofReal (x + y) :=
  (add_le_add hX hY).trans_eq (ENNReal.ofReal_add hx hy).symm

theorem final_real {z n a G χ g Cw C4 κ : ℝ} (hz1 : z ≤ 1) (ha : 0 < a)
    (hG : 0 < G) (hχ : 0 < χ) (hg : 0 < g) (hGg : g ^ 2 = G) (hn : n = G * χ / a)
    (hC4 : 0 ≤ C4) (hκ : 0 ≤ κ) :
    z / n * a⁻¹ * (Cw * χ * (Cw * χ) * (κ * κ * κ) * (G * χ) *
        (g⁻¹ * (C4 * (G * χ ^ 2)) + g * (C4 / G * (G * χ ^ 2)))) ≤
      Cw ^ 2 * (κ * κ * κ) * (2 * C4) * χ ^ 4 * g := by
  subst hn hGg
  have h : z / (g ^ 2 * χ / a) * a⁻¹ * (Cw * χ * (Cw * χ) * (κ * κ * κ) * (g ^ 2 * χ) *
        (g⁻¹ * (C4 * (g ^ 2 * χ ^ 2)) + g * (C4 / g ^ 2 * (g ^ 2 * χ ^ 2)))) =
      z * (Cw ^ 2 * (κ * κ * κ) * (2 * C4) * χ ^ 4 * g) := by
    field_simp
    ring
  rw [h]
  exact mul_le_of_le_one_left (by positivity) hz1

end Auxiliary2582

set_option linter.unusedVariables false in
/-- Conditional form of `labelled_internal_opening_displaced_moment_bound`. Use of the premises:
`h_labelled_internal_opening_displaced_switching_bound` with `f = w_j`, `φ = e_z`;
`h_exterior_deficits_nonneg_and_domain_order` for `D^(A∪A') ≥ 0`;
`h_spatial_weight_and_resolved_contact_pair_moments` at `j` (submultiplicativity, the `4^j`
contact bound and `∑ τ w_j ≤ Cχ`) and at `4j` (`ℚY² ≤ C`, `ℚw_(4j)(x-b) + ℚw_(4j)(y-c) ≤ C/G`). -/
theorem labelled_internal_opening_displaced_moment_bound_of_inputs
    (h_labelled_internal_opening_displaced_switching_bound :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (f : Site → ℝ≥0) (φ : ℕ → ℂ),
        let g (U : Finset Site) (b c : Site) : ℝ≥0∞ :=
          ∑' x : {v : Site // v ∉ U}, ∑' y : {v : Site // v ∉ U},
            ENNReal.ofReal (interaction L ((x : Site) - b)) *
              ENNReal.ofReal (interaction L ((y : Site) - c)) *
              ∑' x' : Site, ∑' y' : Site,
                (f (y' - x') : ℝ≥0∞) * ‖vertexDeficit L β U x x' y y'‖ₑ
        let internal := rootBracket L β fun ω => finLift fun F =>
          ∑ b ∈ F, ∑ c ∈ F,
            (∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F},
              ENNReal.ofReal (bondRate L e) *
                ‖φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)‖ₑ) *
              g F b c
        let pairSum := rootBracket L β fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B.val ^ 2 * finLift (fun A₀ => finLift (fun B₀ =>
              ∑' x : {v : Site // v ∉ A₀ ∪ B₀}, ∑' y : {v : Site // v ∉ A₀ ∪ B₀},
                ENNReal.ofReal (attachWeight L A₀ x) * ENNReal.ofReal (attachWeight L B₀ y) *
                  ∑' x' : Site, ∑' y' : Site,
                    (f (y' - x') : ℝ≥0∞) * ‖vertexDeficit L β (A₀ ∪ B₀) x x' y y'‖ₑ) B.val) A
        internal ≤ clockDiscreteLip φ * (ENNReal.ofReal (switchingFactor L β))⁻¹ * pairSum)
    (h_exterior_deficits_nonneg_and_domain_order :
      ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (U U' : Finset (Fin 6 → ℤ)) (hUU' : U ⊆ U'),
        let μ := percolationMeasure L β
        (∀ p q : ℕ+, ∀ u v : Fin 6 → ℤ,
          let common := ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
            ((clusterOff U ω u).encard : ℝ≥0∞) ^ ((p : ℕ) + (q : ℕ)) ∂μ
          offMoment L β U p u < ⊤ ∧ offMoment L β U q v < ⊤ ∧ common < ⊤ ∧
          0 ≤ offDeficit L β U' p q u v ∧
          offDeficit L β U' p q u v ≤ offDeficit L β U p q u v ∧
          offDeficit L β U p q u v ≤ common.toReal) ∧
        ∀ u z v y : Fin 6 → ℤ,
          0 ≤ vertexDeficit L β U' u z v y ∧
          vertexDeficit L β U' u z v y ≤ vertexDeficit L β U u z v y ∧
          vertexDeficit L β U u z v y ≤
            (μ {ω | z ∈ clusterOff U ω u ∧ v ∈ clusterOff U ω u ∧
              y ∈ clusterOff U ω u}).toReal)
    (h_uniform_spatial_moments :
      ∀ (n : ℕ) (hn : 1 ≤ n)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
            flowTime L βt ≤ T →
            twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
                C * corrLength L βt ^ (2 * n) ∧
              volumeBiased L βt (finLift fun A => ENNReal.ofReal
                  ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                    ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
              ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
              ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
                |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
    (h_spatial_weight_and_resolved_contact_pair_moments :
      ∀ (j p : ℕ) (hj : 1 ≤ j)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let ξ := corrLength L β
            let w := fun x : Site => (1 + ‖latticeEuclid x‖ / ξ) ^ (2 * j)
            let Q (f : (Bond → Bool) → Set Site → Set Site → Site → Site → Site → Site → ℝ≥0∞) :=
              rootBracket L β (fun ω A =>
                ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
                  ∑' (b : A) (x : A) (c : F.val) (y : F.val),
                    ENNReal.ofReal (interaction L (c.val - x.val)) * f ω A F.val b x c y) /
                ENNReal.ofReal (G * χ ^ 2)
            let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
            (∀ x y, w (x + y) ≤ w x * w y) ∧
            (∀ x, 0 < interaction L x → w x ≤ (4 : ℝ) ^ j) ∧
            Summable (fun x => (twoPoint L β x).toReal * w x) ∧
            Summable (fun x => sigmaLaw L β x * w x) ∧
            (∑' x, (twoPoint L β x).toReal * w x) ≤ C * χ ∧
            (∑' x, sigmaLaw L β x * w x) ≤ C ∧
            Q (fun _ A F _ _ _ _ => Y A F ^ 2) ≤ ENNReal.ofReal C ∧
            Q (fun ω _ _ b x _ _ => ENNReal.ofReal (((pivotalDist ω b x : ℝ) / clockScale L β) ^ p)) +
              Q (fun ω _ _ _ _ c y => ENNReal.ofReal (((pivotalDist ω c y : ℝ) / clockScale L β) ^ p)) ≤
                ENNReal.ofReal (C / G) ∧
            Q (fun _ _ _ b x _ _ => ENNReal.ofReal (w (x - b))) +
              Q (fun _ _ _ _ _ c y => ENNReal.ofReal (w (y - c))) ≤ ENNReal.ofReal (C / G))
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∀ j : ℕ, 1 ≤ j → ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let ξ := corrLength L β
        let w (v : Site) : ℝ≥0 := Real.toNNReal ((1 + ‖latticeEuclid v‖ / ξ) ^ (2 * j))
        let g (U : Finset Site) (b c : Site) : ℝ≥0∞ :=
          ∑' x : {v : Site // v ∉ U}, ∑' y : {v : Site // v ∉ U},
            ENNReal.ofReal (interaction L ((x : Site) - b)) *
              ENNReal.ofReal (interaction L ((y : Site) - c)) *
              ∑' x' : Site, ∑' y' : Site,
                (w (y' - x') : ℝ≥0∞) * ‖vertexDeficit L β U x x' y y'‖ₑ
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          rootBracket L β (fun ω => finLift fun F =>
            ∑ b ∈ F, ∑ c ∈ F,
              (∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F},
                ENNReal.ofReal (bondRate L e) *
                  ‖test (pivotalDist (Function.update ω e true) b c) -
                    test (pivotalDist ω b c)‖ₑ) *
                g F b c) ≤
            ENNReal.ofReal (C * chiReal L β ^ 4 * flowG L β ^ (1 / 2 : ℝ)) := by
  clear h_uniform_spatial_moments
  intro j hj M
  obtain ⟨Cw, hCw, L₁, hL₁⟩ := h_spatial_weight_and_resolved_contact_pair_moments j 1 hj δ M c₀
    K K' hδ hc₀ hc₀₁
  obtain ⟨C4, hC4, L₂, hL₂⟩ := h_spatial_weight_and_resolved_contact_pair_moments (4 * j) 1
    (by omega) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨D, -, L₃, hL₃⟩ := Auxiliary663.scales δ M c₀ K K' hc₀ hc₀₁
  refine ⟨Cw ^ 2 * ((4 : ℝ) ^ j * 4 ^ j * 4 ^ j) * (2 * C4), by positivity,
    max (max L₁ L₂) (max L₃ 1), le_max_of_le_right (le_max_right _ _), ?_⟩
  intro L hL T hH β hβ hs hT ξ w g z hz test
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
  have hLa : L₁ ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
  have hLb : L₂ ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
  have hLc : L₃ ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  obtain ⟨-, -, hn1, -⟩ := hL₃ L hLc T hH β hβ hs hT
  have hβ0 : 0 < β := by
    have := (Auxiliary269.lambda_le_of_stopped hL1 hH hβ hs hT).1
    exact NNReal.coe_pos.mp (by linarith)
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL1 hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have ha : 0 < switchingFactor L β := by
    have h := Auxiliary710.clockScale_pos hL1 hβ0 hβ
    unfold clockScale at h
    exact (div_pos_iff_of_pos_left (mul_pos hG hχ)).mp h
  have hW1 := hL₁ L hLa T hH β hβ hs hT
  have hW2 := hL₂ L hLb T hH β hβ hs hT
  dsimp only at hW1 hW2
  obtain ⟨hsub, hJw, hsum1, -, hτw, -, -, -, -⟩ := hW1
  obtain ⟨-, -, -, -, -, -, hY2, -, hw4⟩ := hW2
  have hS := h_labelled_internal_opening_displaced_switching_bound L hL1 β hβ0 hβ w test
  dsimp only at hS
  refine hS.trans ?_
  -- the weights
  set wR : Site → ℝ := fun v => (1 + ‖latticeEuclid v‖ / corrLength L β) ^ (2 * j) with hwR
  have hξ : 0 ≤ corrLength L β := Real.sqrt_nonneg _
  have hw0 : ∀ v, 0 ≤ wR v := fun v =>
    pow_nonneg (by have := div_nonneg (norm_nonneg (latticeEuclid v)) hξ; linarith) _
  have hsym : ∀ v, wR (-v) = wR v := fun v => by simp only [hwR, Auxiliary2582.latticeEuclid_neg', norm_neg]
  have hTb : ∑' u, ENNReal.ofReal (wR u) * twoPoint L β u ≤
      ENNReal.ofReal (Cw * chiReal L β) := Auxiliary2582.tau_sum_le wR hw0 hsum1 hτw
  have hD : ∀ U x x' y y', 0 ≤ vertexDeficit L β U x x' y y' := by
    intro U x x' y y'
    have h := h_exterior_deficits_nonneg_and_domain_order L β hβ U U subset_rfl
    dsimp only at h
    exact (h.2 x x' y y').1
  set m4 : Site → ℝ := fun v => (1 + ‖latticeEuclid v‖ / corrLength L β) ^ (2 * (4 * j))
    with hm4def
  have hm4 : ∀ v, m4 v = wR v ^ 4 := fun v => by simp only [hm4def, hwR]; ring
  set g₀ := flowG L β ^ (1 / 2 : ℝ) with hg₀
  have hg : 0 < g₀ := Real.rpow_pos_of_pos hG _
  have hGg : g₀ ^ 2 = flowG L β := by
    rw [hg₀, ← Real.sqrt_eq_rpow, Real.sq_sqrt hG.le]
  set E := ENNReal.ofReal (flowG L β * chiReal L β) with hE
  have hE0 : E ≠ 0 := by rw [hE]; exact (ENNReal.ofReal_pos.2 (mul_pos hG hχ)).ne'
  have hEt : E ≠ ⊤ := ENNReal.ofReal_ne_top
  have hs0 : ENNReal.ofReal g₀⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hg)).ne'
  have hpair := Auxiliary2582.pair_le hL1 hβ w wR m4 (fun v => rfl) hw0 hsub hsym (κ := (4 : ℝ) ^ j)
    (by positivity) hJw hm4 hD hTb hE0 hEt (ENNReal.ofReal g₀⁻¹) hs0 ENNReal.ofReal_ne_top
  -- the pair moments
  set Dd := ENNReal.ofReal (flowG L β * chiReal L β ^ 2) with hDd
  have hDd0 : Dd ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hDdt : Dd ≠ ⊤ := ENNReal.ofReal_ne_top
  have hR1 := (ENNReal.div_le_iff hDd0 hDdt).1 hY2
  rw [ENNReal.div_add_div_same] at hw4
  have hR23 := (ENNReal.div_le_iff hDd0 hDdt).1 hw4
  have hsinv : (ENNReal.ofReal g₀⁻¹)⁻¹ = ENNReal.ofReal g₀ := by
    rw [← ENNReal.ofReal_inv_of_pos (inv_pos.2 hg), inv_inv]
  rw [hsinv] at hpair
  have hlip := Auxiliary2582.lip_le hn1 hz.1 (by linarith [hz.2]) (z := z)
  have hainv : (ENNReal.ofReal (switchingFactor L β))⁻¹ =
      ENNReal.ofReal (switchingFactor L β)⁻¹ := (ENNReal.ofReal_inv_of_pos ha).symm
  rw [hainv]
  refine le_trans (b := ENNReal.ofReal ?r) ?h1 ?h2
  case h1 =>
    open Auxiliary2582 in
    exact le_ofReal_mul (le_ofReal_mul hlip le_rfl)
      (hpair.trans (le_ofReal_mul (le_ofReal_mul (le_ofReal_mul (le_ofReal_mul le_rfl le_rfl)
        (le_ofReal_mul (le_ofReal_mul le_rfl le_rfl) le_rfl)) le_rfl)
        (le_ofReal_add (by positivity) (by positivity)
          (le_ofReal_mul le_rfl (hR1.trans_eq (ENNReal.ofReal_mul hC4.le).symm))
          (le_ofReal_mul le_rfl (hR23.trans_eq
            (ENNReal.ofReal_mul (div_nonneg hC4.le hG.le)).symm)))))
  case h2 =>
    refine ENNReal.ofReal_le_ofReal ?_
    exact Auxiliary2582.final_real (by linarith [hz.2]) ha hG hχ hg hGg rfl hC4.le (by positivity)

end Z6
