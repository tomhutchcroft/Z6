module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.DecoratedCycleGenuineClockSecondMoment
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux

/-!
# Estimates for geometric clock profiles on decorated cycles

For small parameters we use monotonicity of the genuine law and bound the replacement error on the
model side.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate

namespace Z6
namespace Auxiliary727
noncomputable section

open Auxiliary170 (even odd half degrees)
open Auxiliary662 (model weight Space)

variable {L m d : ℕ} {β : ℝ≥0} {n z : ℝ}

private def Small (z : ℝ) := z ∈ Set.Icc 0 (1 / 2)
private def test (n z : ℝ) (k : ℕ) := (clockTest n z k).toNNReal
private def kernel (z : ℝ) (w : Space) := clockRadialKernel z (profilePsi w)
private def freq (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : Space :=
  WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
    ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))

private lemma psi_eq (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    F22.psiAtFrequency L β θ = profilePsi (freq L β θ) := by
  have hnorm : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)) :
      Space)‖ = ‖torusFreqNorm θ * corrLength L β‖ := PiLp.norm_single 2 (fun _ : Fin 6 => ℝ) 0 _
  have hn (i : Fin 6) :
      |(AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val| = ‖θ i‖ := by
    have hb := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).property
    have ha : |(AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hb.1, hb.2]
    rw [← (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2
      (by simpa using ha), AddCircle.coe_equivIoc]
  unfold F22.psiAtFrequency profilePsi
  rw [hnorm, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
  simp only [freq, WithLp.ofLp_toLp, Real.norm_eq_abs, abs_mul, hn, mul_pow, sq_abs,
    ← Finset.mul_sum, torusFreqNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  ring

private lemma bounds (hn : 1 ≤ n) (hz : Small z) (k : ℕ) :
    0 ≤ clockTest n z k ∧ clockTest n z k ≤ 1 := by
  have hn0 : 0 < n := by linarith
  have h : z / n ≤ 1 := (div_le_one hn0).2 (by linarith [hz.2])
  have h' : 0 ≤ z / n := div_nonneg hz.1 hn0.le
  simp only [clockTest, RCLike.ofReal_real_eq_id, id_eq]
  exact ⟨pow_nonneg (sub_nonneg.mpr h) _, pow_le_one₀ (sub_nonneg.mpr h) (by linarith)⟩

private lemma test_coe (hn : 1 ≤ n) (hz : Small z) (k : ℕ) :
    (test n z k : ℂ) = clockTest n (z : ℂ) k := by
  rw [test, Real.coe_toNNReal _ (bounds hn hz k).1]
  simp [clockTest]

private lemma test_one (n : ℝ) (k : ℕ) : test n 0 k = 1 := by simp [test, clockTest]
private lemma ker_one (w : Space) : kernel 0 w = 1 := by simp [kernel, clockRadialKernel]

private lemma psi_bounds (w : Space) : 0 ≤ profilePsi w ∧ profilePsi w ≤ 1 := by
  unfold profilePsi
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (by apply le_add_of_nonneg_right; positivity) |>.trans (by norm_num)⟩

private lemma ker_bounds (hz : 0 ≤ z) (w : Space) : 0 ≤ kernel z w ∧ kernel z w ≤ 1 := by
  have h := mul_nonneg hz (psi_bounds w).1
  simp only [kernel, clockRadialKernel, RCLike.ofReal_real_eq_id, id_eq]
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩

private lemma ker_meas (z : ℝ) : Measurable (kernel z) := by
  unfold kernel clockRadialKernel profilePsi
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  fun_prop

private def Diag (L : ℕ) (β : ℝ≥0) (z ε : ℝ) : Prop :=
  ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ flowLambda L β ^ (-0.000001 : ℝ) →
    let u := normalizedMark L β θ
    let B := markedBlock L β (fun η _ x y => (test (clockScale L β) z (pivotalDist η x y) : ℂ))
    ‖clusterInner L β u (B u) -
      ((profilePsi (freq L β θ) ^ 2 * kernel z (freq L β θ) : ℝ) : ℂ)‖ ≤ ε

private def Block (L : ℕ) (β : ℝ≥0) (D : ℝ) : Prop :=
  ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤
    flowLambda L β ^ (-(1 / 1000000 : ℝ)) →
    ∀ z : ℝ, z ∈ Set.Ioc 0 (1 / 2) →
      let ψ := F22.psiAtFrequency L β θ
      let u := normalizedMark L β θ
      let B := markedBlock L β (fun η _ x y =>
        clockTest (clockScale L β) (z : ℂ) (pivotalDist η x y))
      ‖clusterInner L β u (B u) - ((ψ ^ 2 * clockRadialKernel z ψ : ℝ) : ℂ)‖ ≤ D / z ^ 2

private lemma diagonal {D t ε : ℝ} (hn : 1 ≤ clockScale L β) (h : Block L β D)
    (he : 0 ≤ ε) (hD : D ≤ ε * t ^ 2) (ht : 0 < t) (hz : Small z) (htz : t ≤ z) :
    Diag L β z ε := by
  intro θ hθ
  rw [show (-0.000001 : ℝ) = -(1 / 1000000 : ℝ) by norm_num] at hθ
  have hb := h θ hθ z ⟨ht.trans_le htz, hz.2⟩
  dsimp only [kernel]
  simp only [test_coe hn hz]
  rw [psi_eq] at hb
  exact hb.trans ((div_le_iff₀ (pow_pos (ht.trans_le htz) _)).2
    (hD.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htz 2) he)))

private def radial (a : Fin (2*m) → ℕ) (z : Fin d → ℝ) (w : Space) :=
  model a w * ∏ i, kernel (z i) w

private def observed (a : Fin (2*m) → ℕ) (pos : Fin d ↪ Fin (2*m)) (n : ℝ)
    (z : Fin d → ℝ) : LabelledTest (.cycle m) a :=
  fun η _ ℓ _ => 1 * ENNReal.ofReal (∏ i, clockTest n (z i)
    (pivotalDist (η (pos i)) (ℓ ((finRotate (2*m)).symm (pos i))).2 (ℓ (pos i)).1))

private def Ordinary (L : ℕ) (β : ℝ≥0) (m : ℕ) [NeZero m] (C : ℝ) : Prop :=
  2700 ≤ 2*m → ∀ a : Fin (2*m) → ℕ, (∀ i, a i ≤ 2) → (∑ i, a i) ≤ 4 →
    ∀ (J : Finset (Fin m)) (y : Fin m → ℝ), J.card ≤ 3 →
      (∀ j ∈ J, a (even j) = 0 ∧ a (even (j+1)) = 0 ∧ a (odd j) = 0 ∧ j+1 ∉ J) →
      (∀ j, Small (y j)) → (∀ j ∉ J, y j = 0) →
      ∀ ε : ℝ, 0 ≤ ε → (∀ j ∈ J, Diag L β (y j) ε) →
      Integrable (radial a y) omegaMeasure ∧
      |alternatingCycleMeasure L β m a (fun i k => test (clockScale L β) (y (half i)) k) -
        ∫ w, radial a y w ∂omegaMeasure| ≤ C * (ε + flowLambda L β ^ (0.000002 : ℝ))

private lemma radial_pairs (a : Fin (2*m) → ℕ) (J : Finset (Fin m)) (y : Fin m → ℝ)
    (hy : ∀ j ∉ J, y j = 0) :
    (fun w => profilePsi w ^ (2*m) * (∏ j, weight (a (even j)) (profilePsi w) *
       weight (a (odd j)) (profilePsi w)) * ∏ j ∈ J, kernel (y j) w) = radial a y := by
  funext w
  rw [radial, model, Auxiliary170.prod_pairs (fun i => weight (a i) (profilePsi w)),
    Finset.prod_subset (Finset.subset_univ J) (fun j _ hj => by rw [hy j hj, ker_one])]

private lemma half_odd (j : Fin m) : half (odd j) = j := by
  apply Fin.ext
  simp only [half, odd]
  omega

private lemma observed_eq [NeZero m] (L : ℕ) (β : ℝ≥0) (hn : 1 ≤ clockScale L β)
    (a : Fin (2*m) → ℕ) (pos : Fin d ↪ Fin (2*m)) (p : Fin d ↪ Fin m)
    (hp : ∀ i, odd (p i) = pos i) (z : Fin d → ℝ) (hz : ∀ i, Small (z i))
    (y : Fin m → ℝ) (hy : ∀ i, y (p i) = z i)
    (hy0 : ∀ j ∉ Finset.univ.map p, y j = 0) :
    alternatingCycleMeasure L β m a (fun i k => test (clockScale L β) (y (half i)) k) =
    exposureIe L β (.cycle m) (0 : Fin (2*m)) a (observed a pos (clockScale L β) z) := by
  unfold alternatingCycleMeasure
  apply congrArg (exposureIe L β (.cycle m) (0 : Fin (2*m)) a)
  funext η A ℓ v
  rw [Auxiliary170.prod_pairs]
  have he (j : Fin m) : (even j).val % 2 ≠ 1 := by simp [even]
  have ho (j : Fin m) : (odd j).val % 2 = 1 := by simp [odd]
  simp only [he, ho, ite_false, ite_true, half_odd, one_mul, observed]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map p))
    (fun j _ hj => by rw [hy0 j hj, test_one, ENNReal.coe_one]), Finset.prod_map,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (bounds hn (hz i) _).1)]
  exact Finset.prod_congr rfl fun i _ => by rw [hy, hp]; rfl

private def Sites (a : Fin (2*m) → ℕ) (pos : Fin d ↪ Fin (2*m)) : Prop :=
  let g := ContactGraph.cycle m
  (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) ∧
  (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) ∧
  (∀ i j, i ≠ j → pos j ≠ finRotate (2*m) (finRotate (2*m) (pos i)))

private lemma paired [NeZero m] {a : Fin (2*m) → ℕ} {pos : Fin d ↪ Fin (2*m)}
    (hm : 2700 ≤ 2*m) (s : Sites a pos) :
    ∃ p : Fin d ↪ Fin m, (∀ i, odd (p i) = pos i) ∧
      ∀ j ∈ Finset.univ.map p, a (even j) = 0 ∧ a (even (j+1)) = 0 ∧ a (odd j) = 0 ∧
        j+1 ∉ Finset.univ.map p := by
  have h (i : Fin d) : odd (half (pos i)) = pos i := by
    have ho : (pos i).val % 2 = 1 := beq_iff_eq.mp (s.1 i).1
    apply Fin.ext
    simp only [odd, half]
    omega
  let p : Fin d ↪ Fin m := ⟨fun i => half (pos i), fun i j e => pos.injective
    ((h i).symm.trans ((congrArg odd e).trans (h j)))⟩
  have hp : ∀ i, odd (p i) = pos i := h
  refine ⟨p,hp,?_⟩
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
  refine ⟨s.2.1 i (even (p i)) _ (.inr ?_), s.2.1 i (odd (p i)) _ (.inl ?_),
    by rw [hp]; exact (s.1 i).2, ?_⟩
  · exact Prod.ext rfl ((Auxiliary170.rotate_even _).trans (hp i))
  · exact Prod.ext (hp i) (Auxiliary170.rotate_odd _)
  · intro hmem
    obtain ⟨l,_,hl⟩ := Finset.mem_map.mp hmem
    by_cases hil : i = l
    · subst l
      have hzero := add_left_cancel (show p i + 0 = p i + 1 by simpa using hl)
      have hm : 1 < m := by omega
      have := congrArg Fin.val hzero
      simp [Nat.mod_eq_of_lt hm] at this
    · apply s.2.2 i l hil
      rw [← hp l, ← hp i, Auxiliary170.rotate_odd, Auxiliary170.rotate_even, hl]

private lemma trace [NeZero m] {a : Fin (2*m) → ℕ} {pos : Fin d ↪ Fin (2*m)}
    {C ε : ℝ} (h : Ordinary L β m C) (hn : 1 ≤ clockScale L β) (hm : 2700 ≤ 2*m)
    (ha : ∀ i, a i ≤ 2) (hs : (∑ i, a i) ≤ 4) (hd : d ≤ 3)
    (s : Sites a pos) (z : Fin d → ℝ) (hz : ∀ i, Small (z i))
    (he : 0 ≤ ε) (hdiag : ∀ i, z i ≠ 0 → Diag L β (z i) ε) :
    Integrable (radial a z) omegaMeasure ∧
    |exposureIe L β (.cycle m) (0 : Fin (2*m)) a (observed a pos (clockScale L β) z) -
      ∫ w, radial a z w ∂omegaMeasure| ≤ C * (ε + flowLambda L β ^ (0.000002 : ℝ)) := by
  obtain ⟨p,hp,hj⟩ := paired hm s
  let y := Function.extend p z (fun _ => 0)
  have hy : ∀ i, y (p i) = z i := p.injective.extend_apply z _
  have hy0 : ∀ j ∉ Finset.univ.map p, y j = 0 := by
    intro j h
    exact Function.extend_apply' z _ j (by simpa using h)
  let J := (Finset.univ.map p).filter (fun j => y j ≠ 0)
  have sub : J ⊆ Finset.univ.map p := Finset.filter_subset _ _
  have hj0 : ∀ j ∉ J, y j = 0 := fun j e => by
    by_contra hne
    exact e (Finset.mem_filter.mpr ⟨by by_contra hn'; exact hne (hy0 j hn'), hne⟩)
  have hy' (j) : Small (y j) := by
    by_cases hm' : j ∈ Finset.univ.map p
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hm'
      rw [hy]; exact hz i
    · rw [hy0 _ hm']; exact ⟨le_rfl,by norm_num⟩
  have H := h hm a ha hs J y ((Finset.card_le_card sub).trans (by simpa using hd))
    (fun j hj' => ⟨(hj j (sub hj')).1, (hj j (sub hj')).2.1, (hj j (sub hj')).2.2.1,
      fun e => (hj j (sub hj')).2.2.2 (sub e)⟩) hy' hj0 ε he (by
        intro j hmem
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (sub hmem)
        have hne := (Finset.mem_filter.mp hmem).2
        rw [hy] at hne ⊢
        exact hdiag i hne)
  have hr : radial a y = radial a z := by
    funext w
    unfold radial
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map p))
      (fun j _ hj' => by rw [hy0 j hj', ker_one]), Finset.prod_map]
    simp only [hy]
  rw [observed_eq L β hn a pos p hp z hz y hy hy0, hr] at H
  exact H

private def actual [NeZero m] (L : ℕ) (β : ℝ≥0) (a : Fin (2*m) → ℕ)
    (pos : Fin d ↪ Fin (2*m)) (z : Fin d → ℝ) :=
  exposureG L β (.cycle m) (0 : Fin (2*m)) a (observed a pos (clockScale L β) z)

private lemma antitone [NeZero m] (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 1 ≤ clockScale L β) (a : Fin (2*m) → ℕ) (pos : Fin d ↪ Fin (2*m))
    {x y : Fin d → ℝ} (hx : ∀ i, Small (x i)) (hy : ∀ i, Small (y i)) (h : x ≤ y) :
    actual L β a pos y ≤ actual L β a pos x := by
  unfold actual exposureG
  refine div_le_div_of_nonneg_right (ENNReal.toReal_mono ?_ ?_) (Auxiliary164.exposureUnit_nonneg hb _ _)
  · refine (lt_of_le_of_lt (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ (fun _ _ _ _ => 1) ?_)
      (Auxiliary164.raw_finite hb _ _ _ (Auxiliary164.conn_of_hg _ (.inl ⟨m,rfl⟩)) _ _ .univ ?_)).ne
    · intro η A ℓ v
      rw [observed, one_mul, ENNReal.ofReal_le_one]
      exact Finset.prod_le_one₀ (fun i _ => (bounds hn (hx i) _).1)
        (fun i _ => (bounds hn (hx i) _).2)
    · exact fun _ _ hh => ⟨fun i _ => hh.1 i, fun i hi => (hi (Finset.mem_univ i)).elim⟩
  · refine Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ fun η A ℓ v => ?_
    simp only [observed, one_mul]
    refine ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun i _ => (bounds hn (hy i) _).1) ?_)
    intro i _
    have hn0 : 0 < clockScale L β := by linarith
    simp only [clockTest, RCLike.ofReal_real_eq_id, id_eq]
    exact pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hn0).mpr (by linarith [(hy i).2])))
      (sub_le_sub_left (div_le_div_of_nonneg_right (h i) hn0.le) _) _

private lemma ker_gap {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |x-y| ≤ t)
    (w : Space) : |kernel x w - kernel y w| ≤ t := by
  obtain ⟨hp,hp1⟩ := psi_bounds w
  have h1 : 1 ≤ 1 + x * profilePsi w := le_add_of_nonneg_right (mul_nonneg hx hp)
  have h2 : 1 ≤ 1 + y * profilePsi w := le_add_of_nonneg_right (mul_nonneg hy hp)
  simp only [kernel, clockRadialKernel, RCLike.ofReal_real_eq_id, id_eq]
  rw [inv_sub_inv (by linarith) (by linarith), abs_div,
    show 1 + y * profilePsi w - (1 + x * profilePsi w) = (y-x) * profilePsi w by ring,
    abs_mul, abs_of_nonneg hp, abs_sub_comm]
  exact (div_le_self (by positivity)
    ((one_le_mul_of_one_le_of_one_le h1 h2).trans (le_abs_self _))).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hp1).trans h)

private lemma prod_gap {x y : Fin d → ℝ} {t : ℝ} (hx : ∀ i, Small (x i))
    (hy : ∀ i, Small (y i)) (h : ∀ i, |x i - y i| ≤ t)
    (w : Space) (s : Finset (Fin d)) :
    |(∏ i ∈ s, kernel (x i) w) - ∏ i ∈ s, kernel (y i) w| ≤ s.card * t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    let X := ∏ j ∈ s, kernel (x j) w
    let Y := ∏ j ∈ s, kernel (y j) w
    have ha := ker_bounds (hx i).1 w
    have hY : 0 ≤ Y := Finset.prod_nonneg fun j _ => (ker_bounds (hy j).1 w).1
    have hY1 : Y ≤ 1 := Finset.prod_le_one₀ (fun j _ => (ker_bounds (hy j).1 w).1)
      (fun j _ => (ker_bounds (hy j).1 w).2)
    calc
      |kernel (x i) w * X - kernel (y i) w * Y| =
          |kernel (x i) w * (X - Y) + (kernel (x i) w - kernel (y i) w) * Y| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul,abs_of_nonneg ha.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans ih)
        (by rw [abs_mul,abs_of_nonneg hY]
            exact (mul_le_of_le_one_right (abs_nonneg _) hY1).trans
              (ker_gap (hx i).1 (hy i).1 (h i) w)))

private lemma integrable_radial {a : Fin (2*m) → ℕ} (hi : Integrable (model a) omegaMeasure)
    {x : Fin d → ℝ} (hx : ∀ i, Small (x i)) : Integrable (radial a x) omegaMeasure := by
  refine hi.mul_bdd (c := 1) (Finset.measurable_prod Finset.univ (fun i _ => ker_meas (x i))).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (ker_bounds (hx i).1 w).1)]
  exact Finset.prod_le_one₀ (fun i _ => (ker_bounds (hx i).1 w).1)
    (fun i _ => (ker_bounds (hx i).1 w).2)

private lemma integral_gap {a : Fin (2*m) → ℕ} {B t : ℝ}
    (hi : Integrable (model a) omegaMeasure) (hB : (∫ w, model a w ∂omegaMeasure) ≤ B)
    (hd : d ≤ 3) (ht : 0 ≤ t) {x y : Fin d → ℝ}
    (hx : ∀ i, Small (x i)) (hy : ∀ i, Small (y i)) (h : ∀ i, |x i - y i| ≤ t) :
    |(∫ w, radial a x w ∂omegaMeasure) - ∫ w, radial a y w ∂omegaMeasure| ≤ B * (3*t) := by
  have hix := integrable_radial hi hx
  have hiy := integrable_radial hi hy
  rw [← integral_sub hix hiy]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hix.sub hiy).abs
    (hi.mul_const (3*t)) ?_).trans ?_)
  · intro w
    change |radial a x w - radial a y w| ≤ _
    rw [radial, radial, ← mul_sub, abs_mul, abs_of_nonneg (Auxiliary662.model_pos a w)]
    refine mul_le_mul_of_nonneg_left ((prod_gap hx hy h w Finset.univ).trans ?_)
      (Auxiliary662.model_pos a w)
    simp only [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) ht
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hB (by positivity)

private lemma sandwich [NeZero m] {a : Fin (2*m) → ℕ} {pos : Fin d ↪ Fin (2*m)}
    {B E t : ℝ} (hb : (β : ℝ≥0∞) < criticalIntensity L) (hn : 1 ≤ clockScale L β)
    (hd : d ≤ 3) (ht : 0 < t) (ht1 : t ≤ 1/2)
    (hB : (∫ w, model a w ∂omegaMeasure) ≤ B)
    (H : ∀ x : Fin d → ℝ, (∀ i, Small (x i)) → (∀ i, x i ≠ 0 → t ≤ x i) →
      Integrable (radial a x) omegaMeasure ∧
      |actual L β a pos x - ∫ w, radial a x w ∂omegaMeasure| ≤ E)
    (z : Fin d → ℝ) (hz : ∀ i, Small (z i)) :
    Integrable (radial a z) omegaMeasure ∧
    |actual L β a pos z - ∫ w, radial a z w ∂omegaMeasure| ≤ E + B * (3*t) := by
  have hi : Integrable (model a) omegaMeasure := by
    have hz0 : radial a (fun _ : Fin d => 0) = model a := by
      funext w; simp [radial, ker_one]
    rw [← hz0]
    exact
      (H (fun _ => 0) (fun _ => ⟨le_rfl, by norm_num⟩) (fun _ e => (e rfl).elim)).1
  let x (i : Fin d) := if t ≤ z i then z i else 0
  let y (i : Fin d) := max t (z i)
  have hx (i) : Small (x i) := by unfold x; split; exact hz i; exact ⟨le_rfl, by norm_num⟩
  have hy (i) : Small (y i) := ⟨ht.le.trans (le_max_left _ _), max_le ht1 (hz i).2⟩
  have h₁ := (H x hx (by intro i; unfold x; split <;> simp_all only [ne_eq, not_true_eq_false,
    false_implies, implies_true])).2
  have h₂ := (H y hy (fun _ _ => le_max_left _ _)).2
  have h₃ := integral_gap hi hB hd ht.le hx hz (by
    intro i; unfold x; split <;> rw [abs_le] <;> grind [Small])
  have h₄ := integral_gap hi hB hd ht.le hy hz (by
    intro i; unfold y; rw [abs_le]; grind [Small])
  have h₅ := antitone hb hn a pos hx hz (by intro i; unfold x; split; exact le_rfl; exact (hz i).1)
  have h₆ := antitone hb hn a pos hz hy (fun _ => le_max_right _ _)
  refine ⟨integrable_radial hi hz, abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [h₆, (abs_le.mp h₂).1, (abs_le.mp h₄).1]
  · linarith only [h₅, (abs_le.mp h₁).2, (abs_le.mp h₃).2]

private def power (u e : ℝ) := min u (min (e/3) 0.000002)
private def total (U D B : ℝ) := U + B * (4*D + 1) + B * (3/2)

private lemma finish [NeZero m] {a : Fin (2*m) → ℕ} {pos : Fin d ↪ Fin (2*m)}
    {U D B C u e : ℝ} (hu : 0 < u) (he : 0 < e) (hU : 0 < U) (hD : 0 < D)
    (hC : 0 < C) (hCB : C ≤ B) (hB : (∫ w, model a w ∂omegaMeasure) ≤ B)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hn : 1 ≤ clockScale L β)
    (hl : 0 < flowLambda L β) (hl1 : flowLambda L β ≤ 1)
    (hm : 2700 ≤ 2*m) (ha : ∀ i, a i ≤ 2) (hs : (∑ i, a i) ≤ 4)
    (hd : d ≤ 3) (s : Sites a pos)
    (ho : Ordinary L β m C) (hblock : Block L β (D * flowLambda L β ^ e))
    (htransfer : ∀ z : Fin d → ℝ, (∀ i, Small (z i)) →
      |actual L β a pos z -
        exposureIe L β (.cycle m) (0 : Fin (2*m)) a (observed a pos (clockScale L β) z)| ≤
      U * flowLambda L β ^ u)
    (z : Fin d → ℝ) (hz : ∀ i, Small (z i)) :
    Integrable (radial a z) omegaMeasure ∧
    |actual L β a pos z - ∫ w, radial a z w ∂omegaMeasure| ≤ total U D B * flowLambda L β ^ power u e := by
  let r := flowLambda L β ^ power u e
  have hr : 0 < r := Real.rpow_pos_of_pos hl _
  have hr1 : r ≤ 1 := Real.rpow_le_one hl.le hl1 (by unfold power; positivity)
  have shrink {b : ℝ} (hb' : power u e ≤ b) : flowLambda L β ^ b ≤ r :=
    Real.rpow_le_rpow_of_exponent_ge hl hl1 hb'
  have hcube : flowLambda L β ^ e ≤ r^3 := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast hl.le]
    apply Real.rpow_le_rpow_of_exponent_ge hl hl1
    have hle : power u e ≤ e/3 := (min_le_right _ _).trans (min_le_left _ _)
    push_cast
    linarith
  have hcut : D * flowLambda L β ^ e ≤ (4 * D * r) * (r/2)^2 :=
    (mul_le_mul_of_nonneg_left hcube hD.le).trans_eq (by ring)
  have heps : 0 ≤ 4 * D * r := by positivity
  have hgap := sandwich (a := a) (pos := pos) (E := (U + B*(4*D+1))*r)
    hb hn hd (half_pos hr) (by linarith) hB
  have ht : ∀ x : Fin d → ℝ, (∀ i, Small (x i)) → (∀ i, x i ≠ 0 → r/2 ≤ x i) →
      Integrable (radial a x) omegaMeasure ∧
        |actual L β a pos x - ∫ w, radial a x w ∂omegaMeasure| ≤ (U + B*(4*D+1))*r := by
    intro x hx hx'
    obtain ⟨hi,hi'⟩ := trace ho hn hm ha hs hd s x hx heps
      (fun i hi => diagonal hn hblock heps hcut (half_pos hr) (hx i) (hx' i hi))
    refine ⟨hi,(abs_sub_le _ _ _).trans ((add_le_add (htransfer x hx) hi').trans ?_)⟩
    rw [add_mul, mul_assoc B, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (shrink (min_le_left _ _)) hU.le)
      (mul_le_mul hCB (add_le_add le_rfl (shrink ((min_le_right _ _).trans (min_le_right _ _))))
        (by positivity) (hC.le.trans hCB))
  obtain ⟨hi,hgap'⟩ := hgap ht z hz
  exact ⟨hi,hgap'.trans_eq (by unfold total; dsimp [r]; ring)⟩

end
end Auxiliary727
end Z6
