module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import all Z6.Proofs.ScalarCycleHierarchyOnEntryHistory
public import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
public import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.ClockStoppedScaleConsequencesAux

/-! # Three-mark splitting and normalized comparison -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary411
noncomputable section

variable {r L R : ℕ}

abbrev labels (m : Fin 3 → Fin r) (j : Fin r) :=
  Finset.univ.filter (fun v => m v = j)

abbrev child (m : Fin 3 → Fin r) (j : Fin r) (S : Finset (Fin 3)) (v : Fin 3) :=
  if m v < j then (m v).castSucc else if j < m v then (m v).succ
  else if v ∈ S then j.succ else j.castSucc

abbrev row (m : Fin 3 → Fin r) (F : (Fin 3 → Fin (r + 1)) → ℝ) :=
  ∑ j : Fin r, ∑ S ∈ (labels m j).powerset, F (child m j S)

abbrev aim (m : Fin 3 → Fin r) :=
  if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r

private theorem fiber (m : Fin 3 → Fin r) (j : Fin r) :
    (labels m j).card = markVector (List.ofFn m) j := by
  simp only [labels, Finset.card_filter, Fin.sum_univ_succ, markVector, List.ofFn_succ,
    List.count_cons, List.ofFn_zero, List.count_nil, Fin.sum_univ_zero, beq_iff_eq]
  split_ifs <;> omega

private theorem total (m : Fin 3 → Fin r) : ∑ j, (labels m j).card = 3 := by
  simp only [fiber, sum_markVector, List.length_ofFn]

private theorem least_two (m : Fin 3 → Fin r) (hm : 2 ≤ (Finset.univ.image m).card) :
    ∃ j k, j ≠ k ∧ 0 < markVector (List.ofFn m) j ∧ 0 < markVector (List.ofFn m) k := by
  obtain ⟨j,hj,k,hk,h⟩ := Finset.one_lt_card.mp hm
  exact ⟨j,k,h, by simpa only [markVector, List.count_pos_iff, List.mem_ofFn, Finset.mem_image, Finset.mem_univ, true_and] using hj,
    by simpa only [markVector, List.count_pos_iff, List.mem_ofFn, Finset.mem_image, Finset.mem_univ, true_and] using hk⟩

private theorem double_iff (m : Fin 3 → Fin r) (hm : 2 ≤ (Finset.univ.image m).card) :
    (∃ j, markVector (List.ofFn m) j = 2) ↔ ¬ Function.Injective m := by
  simp only [← fiber]
  constructor
  · rintro ⟨j,hj⟩ hi
    have h : (labels m j).card ≤ 1 := Finset.card_le_one.mpr fun _ hx _ hy =>
      hi ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    omega
  · intro hn
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨x,y,hxy,hn⟩ := hn
    refine ⟨m x, le_antisymm ?_ (Finset.one_lt_card.mpr
      ⟨x, by simp [labels], y, by simp [labels, hxy], hn⟩)⟩
    have hss : labels m (m x) ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _, fun h => ?_⟩
      obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hm
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
      exact hab ((Finset.mem_filter.mp (h hu)).2.trans (Finset.mem_filter.mp (h hv)).2.symm)
    have h : (labels m (m x)).card < 3 := by simpa using Finset.card_lt_card hss
    omega

private theorem collapse {m : Fin 3 → Fin r} {j : Fin r} {S : Finset (Fin 3)} {x y : Fin 3}
    (h : child m j S x = child m j S y) : m x = m y := by
  unfold child at h
  replace h := congrArg Fin.val h
  split_ifs at h <;> simp only [Fin.val_castSucc, Fin.val_succ] at h <;> omega

private theorem valid (m : Fin 3 → Fin r) (hm : 2 ≤ (Finset.univ.image m).card)
    (j : Fin r) (S : Finset (Fin 3)) : 2 ≤ (Finset.univ.image (child m j S)).card := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hm
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
  exact Finset.one_lt_card.mpr ⟨_, Finset.mem_image_of_mem _ hu, _,
    Finset.mem_image_of_mem _ hv, fun h => hab (collapse h)⟩

private theorem simple_count {m : Fin 3 → Fin r} {j : Fin r}
    (hj : (labels m j).card ≤ 1) :
    ((labels m j).powerset.card : ℝ) = 1 + (labels m j).card := by
  rw [Finset.card_powerset]
  interval_cases (labels m j).card <;> norm_num

private theorem other {m : Fin 3 → Fin r} {j k : Fin r} (hj : (labels m j).card = 2)
    (h : k ≠ j) : (labels m k).card ≤ 1 := by
  have hle := Finset.sum_le_sum_of_subset (f := fun l => (labels m l).card)
    (Finset.subset_univ ({k,j} : Finset (Fin r)))
  rw [total, Finset.sum_pair h, hj] at hle
  omega

private theorem double_row {m : Fin 3 → Fin r} {j : Fin r} (hj : (labels m j).card = 2)
    (D B : ℝ) :
    (∑ S ∈ (labels m j).powerset, if Function.Injective (child m j S) then D else B) =
      2 * B + 2 * D := by
  obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp hj
  have pair (v) : m v = j ↔ v = x ∨ v = y := by
    simpa [labels] using (show v ∈ labels m j ↔ v = x ∨ v = y by rw [he]; simp)
  have hx := (pair x).mpr (.inl rfl)
  have hy := (pair y).mpr (.inr rfl)
  have iff (S) : Function.Injective (child m j S) ↔ child m j S x ≠ child m j S y := by
    refine ⟨fun hi => hi.ne hxy, fun hn u v huv => ?_⟩
    have h := collapse huv
    by_cases hu : m u = j
    · have hv := (pair v).mp (h.symm.trans hu)
      rcases (pair u).mp hu with rfl | rfl <;> rcases hv with rfl | rfl <;> grind
    exact Finset.card_le_one.mp (other hj hu) u (by simp [labels]) v (by simp [labels,h])
  have hp : (labels m j).powerset = {∅, {x}, {y}, {x,y}} := by
    rw [he, Finset.powerset_insert, show ({y} : Finset (Fin 3)).powerset = {∅,{y}} by
      rw [show ({y} : Finset (Fin 3)) = insert y ∅ by rfl, Finset.powerset_insert]
      simp]
    ext
    simp
    tauto
  rw [hp]
  simp only [iff]
  have h1 : ({x} : Finset (Fin 3)) ≠ {x,y} := fun h => hxy.symm
    (Finset.mem_singleton.mp (h.symm ▸ (by simp : y ∈ ({x,y} : Finset (Fin 3))) : y ∈ ({x} : Finset (Fin 3))))
  have h2 : ({y} : Finset (Fin 3)) ≠ {x,y} := fun h => hxy
    (Finset.mem_singleton.mp (h.symm ▸ (by simp : x ∈ ({x,y} : Finset (Fin 3))) : x ∈ ({y} : Finset (Fin 3))))
  rw [Finset.sum_insert (by simp; exact (Finset.insert_ne_empty _ _).symm), Finset.sum_insert (by simp [hxy, h1]),
    Finset.sum_insert (by simp [h2]), Finset.sum_singleton]
  have hn : j.succ ≠ j.castSucc := by simp [Fin.ext_iff]
  simp [child, hx, hy, hxy, hxy.symm, hn, hn.symm]
  ring

private theorem row_count (m : Fin 3 → Fin r) (hm : 2 ≤ (Finset.univ.image m).card)
    (D B : ℝ) :
    row m (fun n => if Function.Injective n then D else B) =
      if Function.Injective m then ((r : ℝ) + 3) * D else ((r : ℝ) + 2) * B + 2 * D := by
  have hsum (A : ℝ) : ∑ j, (1 + ((labels m j).card : ℝ)) * A = ((r : ℝ) + 3) * A := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Nat.cast_sum, total]
    simp
  unfold row
  split
  next hi =>
    refine (Finset.sum_congr rfl ?_).trans (hsum D)
    intro j _
    have hj : (labels m j).card ≤ 1 := Finset.card_le_one.mpr fun _ hx _ hy =>
      hi ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hc (S) : Function.Injective (child m j S) := fun _ _ h => hi (collapse h)
    simp only [ite_eq_left (hc _), Finset.sum_const, nsmul_eq_mul, simple_count hj]
  next hn =>
    obtain ⟨j,hj⟩ := (double_iff m hm).mpr hn
    rw [← fiber] at hj
    obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp hj
    have hx : m x = j := (Finset.mem_filter.mp (show x ∈ labels m j by rw [he]; simp)).2
    have hy : m y = j := (Finset.mem_filter.mp (show y ∈ labels m j by rw [he]; simp)).2
    trans ∑ k, ((1 + ((labels m k).card : ℝ)) * B + if k = j then 2 * D - B else 0)
    · refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : k = j
      · subst k
        rw [double_row hj, hj, ite_eq_left rfl]
        push_cast
        ring
      have hc (S) : ¬ Function.Injective (child m k S) := by
        intro hi
        apply hxy
        apply hi
        unfold child
        rw [hx,hy]
        rcases lt_or_gt_of_ne h with h|h <;> simp [h,h.asymm]
      simp only [ite_eq_right (hc _), Finset.sum_const, nsmul_eq_mul, simple_count (other hj h),
        ite_eq_right h, add_zero]
    rw [Finset.sum_add_distrib, hsum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    ring

theorem recurrence (hr : 2 ≤ r) :
    (r : ℝ) * cycleConst (r + 1) = ((r : ℝ) + 3) * cycleConst (r + 2) ∧
    (r : ℝ) * threeMarkConstDoubled r =
      ((r : ℝ) + 2) * threeMarkConstDoubled (r + 1) + 2 * cycleConst (r + 2) + cycleConst r := by
  have recu (n : ℕ) (hn : 2 ≤ n) :
      ((n : ℝ) - 1) * cycleConst n = ((n : ℝ) + 2) * cycleConst (n + 1) := by
    have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hn' := sub_pos.mpr h
    unfold cycleConst
    push_cast
    rw [add_sub_cancel_right, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
    field_simp
  have h := recu (r+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, add_assoc,
    show (1:ℝ) + 2 = 3 by norm_num] at h
  refine ⟨h, ?_⟩
  unfold threeMarkConstDoubled
  linarith only [h, recu r hr]

private theorem centered (hr : 2 ≤ r) (m : Fin 3 → Fin r) (hm : 2 ≤ (Finset.univ.image m).card)
    (F : (Fin 3 → Fin (r + 1)) → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hF : ∀ n, 2 ≤ (Finset.univ.image n).card → |F n - aim n| ≤ E) :
    |row m F + (if Function.Injective m then 0 else cycleConst r) - r * aim m| ≤
      ((r : ℝ) + 4) * E := by
  have fix : row m aim + (if Function.Injective m then 0 else cycleConst r) = r * aim m := by
    unfold aim
    rw [row_count m hm]
    unfold threeMarkConstDistinct
    split
    · rw [add_zero]; exact (recurrence hr).1.symm
    · exact (recurrence hr).2.symm
  rw [← fix, add_sub_add_right_eq_sub]
  have h : row m (fun _ => E) ≤ ((r : ℝ) + 4) * E := by
    have h := row_count m hm E E
    simp only [ite_self] at h
    rw [h]
    split <;> linarith
  apply le_trans _ h
  unfold row
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => hF _ (valid m hm j S))

abbrev val₃ (L : ℕ) [NeZero r] (m : Fin 3 → Fin r) (x : ℝ) :=
  normalizedCycleSum L x.toNNReal r (markVector (List.ofFn m))

abbrev support₂ (m : Fin 3 → Fin r) (j : Fin r) :=
  if 0 < markVector (List.ofFn m) j then 1 else 0

abbrev lower (L : ℕ) [NeZero r] (m : Fin 3 → Fin r) (x : ℝ) :=
  if Function.Injective m then 0 else normalizedCycleSum L x.toNNReal r (support₂ m)

abbrev err (L : ℕ) [NeZero r] (m : Fin 3 → Fin r) (x : ℝ) :=
  timeDeriv L (val₃ L m) x + (r : ℝ) * val₃ L m x -
    (row m (fun n => val₃ L n x) + lower L m x)

abbrev tilt (L r : ℕ) (x : ℝ) :=
  r * gRate L x + timeDeriv L (flowLambda L) x / flowLambda L x + vRate L x

private theorem lambda_deriv {b : ℝ} (hb : 0 < b) (hs : ENNReal.ofReal b < criticalIntensity L)
    (hg : 0 < flowG L b) (hd : timeDeriv L (flowLambda L) b ≠ 0) :
    HasDerivAt (flowLambda L) (flowG L b * chiReal L b * timeDeriv L (flowLambda L) b) b := by
  rw [timeDeriv_eq _ hb.le hs, derivWithin_of_mem_nhds (Ici_mem_nhds hb)] at hd ⊢
  have hn : deriv (flowLambda L) b ≠ 0 := fun h => hd (by rw [h, zero_div])
  rw [mul_div_cancel₀ _ (mul_pos hg (chiReal_pos hs)).ne']
  exact (differentiableAt_of_deriv_ne_zero hn).hasDerivAt

private theorem unit_deriv {b : ℝ≥0} (r : ℕ)
    (hb : 0 < (b : ℝ)) (hs : ENNReal.ofReal b < criticalIntensity L)
    (hg : 0 < flowG L b) (hl : 0 < flowLambda L b)
    (hd : timeDeriv L (flowLambda L) b ≠ 0) :
    let H := flowG L b * chiReal L b
    HasDerivAt (fun x : ℝ => cycleUnitU L x.toNNReal r * zetaReal L x.toNNReal)
      (H * (cycleUnitU L b r * zetaReal L b) * (3 + r + tilt L r b)) (b : ℝ) := by
  intro H
  have hc := chiReal_pos hs
  have hz := zero_lt_one.trans_le (one_le_zetaReal hs)
  have hv : 0 < flowV L b := div_pos hz (by positivity)
  have hχ := (Auxiliary269.analyticOnNhd_chiReal L b ⟨hb, hs⟩).differentiableAt
  have dχ : HasDerivAt (chiReal L) (chiReal L b * H) (b : ℝ) := by
    convert hχ.hasDerivAt using 1
    rw [show deriv (chiReal L) b = flowG L b * chiReal L b ^ 2 from
      ((eq_div_iff (pow_ne_zero 2 hc.ne')).mp (flowG_eq_deriv L hb)).symm]
    unfold H
    ring
  have logD (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f b) (hp : 0 < f b) :
      HasDerivAt f (f b * H * timeDeriv L (fun x => Real.log (f x)) b) (b : ℝ) := by
    convert hf.hasDerivAt using 1
    rw [timeDeriv_eq _ hb.le hs, derivWithin_of_mem_nhds (Ici_mem_nhds hb),
      (hf.hasDerivAt.log hp.ne').deriv]
    unfold H
    field_simp
  have dH : HasDerivAt (fun x => flowG L x * chiReal L x)
      (H * (H * (1 + gRate L b))) (b : ℝ) := by
    convert (logD _ (Auxiliary645.differentiableAt_flowG hb hs) hg).mul dχ using 1
    unfold H gRate
    ring
  have dP : HasDerivAt (fun x => (flowG L x * chiReal L x) ^ r)
      (H ^ r * r * (H * (1 + gRate L b))) (b : ℝ) := by
    convert dH.pow r using 1
    change _ = (r : ℝ) * H ^ (r - 1) * _
    cases r with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ]; ring
  have dZ : HasDerivAt (zetaReal L) (zetaReal L b * H * (2 + vRate L b)) (b : ℝ) := by
    refine HasDerivAt.congr_of_eventuallyEq (f := fun x => flowV L x * chiReal L x ^ 2) ?_ ?_
    · convert (logD _ (Auxiliary645.differentiableAt_flowV hb hs) hv).mul (dχ.pow 2) using 1
      unfold vRate
      simp only [Pi.pow_apply]
      change _ = zetaReal L b / chiReal L b ^ 2 * H * _ * _ + zetaReal L b / chiReal L b ^ 2 * _
      field_simp
      ring
    filter_upwards [hχ.continuousAt.eventually_ne hc.ne'] with x hx
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 hx)).symm
  refine HasDerivAt.congr_of_eventuallyEq (f := fun x =>
    chiReal L x * (flowG L x * chiReal L x) ^ r * flowLambda L x * zetaReal L x) ?_ ?_
  · convert (((dχ.mul dP).mul (lambda_deriv hb hs hg hd)).mul dZ) using 1
    unfold cycleUnitU tilt H
    simp only [Pi.mul_apply]
    field_simp
    ring
  filter_upwards [lt_mem_nhds hb] with x hx
  simp only [cycleUnitU, Real.coe_toNNReal _ hx.le]

abbrev raw₃ (L : ℕ) (b : ℝ≥0) [NeZero r] (m : Fin 3 → Fin r) :=
  (cycleSum L b r (markVector (List.ofFn m))).toReal

abbrev extra (L : ℕ) (b : ℝ≥0) [NeZero r] (m : Fin 3 → Fin r) :=
  if ∃ j, markVector (List.ofFn m) j = 2 then
    flowG L b * chiReal L b * zetaReal L b * (1 + vRate L b / 3) *
      (cycleSum L b r (support₂ m)).toReal
  else 0

private theorem extra_eq [NeZero r] (m : Fin 3 → Fin r) (hm : 2 ≤ (Finset.univ.image m).card)
    (b : ℝ≥0) (hu : 0 < cycleUnitU L b r) :
    extra L b m = flowG L b * chiReal L b * (cycleUnitU L b r * zetaReal L b) *
      ((1 + vRate L b / 3) * lower L m b) := by
  unfold extra lower
  rw [if_congr (double_iff m hm) rfl rfl]
  by_cases hi : Function.Injective m
  · simp [hi]
  have hcard : (Finset.univ.image m).card = 2 := by
    have hlt := Finset.card_image_le (s := Finset.univ) (f := m)
    have hn : (Finset.univ.image m).card ≠ (Finset.univ : Finset (Fin 3)).card :=
      fun e => hi fun _ _ h => Finset.card_image_iff.mp e (Finset.mem_univ _) (Finset.mem_univ _) h
    rw [Finset.card_univ, Fintype.card_fin] at hn hlt
    omega
  have hs : ∑ j, support₂ m j = 2 := by
    unfold support₂
    rw [← Finset.card_filter, ← hcard]
    congr 1
    ext
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, markVector, List.count_pos_iff,
      List.mem_ofFn, Finset.mem_image]
  simp only [ite_eq_left hi, ite_eq_right hi, normalizedCycleSum, Real.toNNReal_coe, hs,
    Nat.cast_ofNat, sub_self, zpow_zero, mul_one]
  field_simp

private theorem val_eq (L : ℕ) (b : ℝ) [NeZero r] (m : Fin 3 → Fin r) :
    val₃ L m b = raw₃ L b.toNNReal m / (cycleUnitU L b.toNNReal r * zetaReal L b.toNNReal) := by
  norm_num [val₃, normalizedCycleSum, sum_markVector, raw₃]

private theorem row_eq (L : ℕ) (b : ℝ≥0) (m : Fin 3 → Fin r) :
    row m (fun n => val₃ L n b) =
      row m (raw₃ L b) / (flowG L b * chiReal L b * (cycleUnitU L b r * zetaReal L b)) := by
  have hnext : cycleUnitU L b (r+1) * zetaReal L b =
      flowG L b * chiReal L b * (cycleUnitU L b r * zetaReal L b) := by
    unfold cycleUnitU
    rw [pow_succ]; ring
  simp only [row, val_eq, Real.toNNReal_coe, hnext, Finset.sum_div]

private theorem algebra {H U : ℝ} (hp : 0 < H) (hu : 0 < U) (X Y Z E r t v : ℝ) :
    (((3 * H * X + Y + H * U * ((1 + v/3) * Z) + E) * U -
      X * (H * U * (3 + r + t))) / U ^ 2) / H + r * (X / U) - (Y / (H * U) + Z) =
      E / (H * U) - t * (X / U) + v / 3 * Z := by
  field_simp
  ring

private theorem normalized {b : ℝ≥0} [NeZero r] (m : Fin 3 → Fin r)
    (hm : 2 ≤ (Finset.univ.image m).card) (hb : 0 < (b : ℝ))
    (hs : ENNReal.ofReal b < criticalIntensity L)
    (hg : 0 < flowG L b) (hl : 0 < flowLambda L b)
    (hd : timeDeriv L (flowLambda L) b ≠ 0) (E : ℝ)
    (h : HasDerivWithinAt (fun x : ℝ => raw₃ L x.toNNReal m)
      (3 * flowG L b * chiReal L b * raw₃ L b m + row m (raw₃ L b) + extra L b m + E)
      (Ici 0) (b : ℝ)) :
    DifferentiableAt ℝ (val₃ L m) (b : ℝ) ∧
    err L m b = E / (flowG L b * chiReal L b * cycleUnitU L b r * zetaReal L b) -
      tilt L r b * val₃ L m b + vRate L b / 3 * lower L m b := by
  have hc := chiReal_pos hs
  have hu : 0 < cycleUnitU L b r := by unfold cycleUnitU; positivity
  have hz := zero_lt_one.trans_le (one_le_zetaReal hs)
  have hn : cycleUnitU L (b : ℝ).toNNReal r * zetaReal L (b : ℝ).toNNReal ≠ 0 := by
    simpa only [Real.toNNReal_coe] using (mul_pos hu hz).ne'
  have dq := (h.hasDerivAt (Ici_mem_nhds hb)).div (unit_deriv r hb hs hg hl hd) hn
  have eq : val₃ L m = fun x : ℝ =>
      raw₃ L x.toNNReal m / (cycleUnitU L x.toNNReal r * zetaReal L x.toNNReal) :=
    funext fun x => val_eq _ x _
  refine ⟨eq.symm ▸ dq.differentiableAt, ?_⟩
  unfold err
  rw [row_eq, eq, timeDeriv_eq _ hb.le hs, derivWithin_of_mem_nhds (Ici_mem_nhds hb)]
  simp only [Real.toNNReal_coe] at dq ⊢
  erw [dq.deriv]
  rw [extra_eq m hm b hu, mul_assoc 3 (flowG L b), mul_assoc _ (cycleUnitU L b r)]
  exact algebra (mul_pos hg hc) (mul_pos hu hz) _ _ _ _ _ _ _

structure Regular (L : ℕ) (b : ℝ) : Prop where
  pos : 0 < b
  sub : ENNReal.ofReal b < criticalIntensity L
  g : 0 < flowG L b
  lam : 0 < flowLambda L b
  small : flowLambda L b ≤ 1
  nonzero : timeDeriv L (flowLambda L) b ≠ 0
  d : |timeDeriv L (flowLambda L) b / flowLambda L b| ≤ 11 * flowLambda L b
  gr : |gRate L b| ≤ 4 * flowLambda L b
  vr : |vRate L b| ≤ 7 * flowLambda L b

theorem regular {δ M c₀ T : ℝ} {K K' : ℕ → ℝ} {b : ℝ≥0} (hL : 1 ≤ L)
    (hLc : ⌈c₀⁻¹⌉₊ ≤ L) (H : EntryHistory L δ M c₀ K K' T)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L b)
    (ht : flowTime L b ≤ T) : Regular L b := by
  have h0 := (Auxiliary269.lambda_le_of_stopped hL H hb hs ht).1
  have hc : ENNReal.ofReal b < criticalIntensity L := by simpa using hb
  obtain ⟨hl,hl1⟩ := Auxiliary242.lambda_le_one hL hLc H hb hs ht
  have hδ := H.1.2.1
  obtain ⟨hg,hv,hd,_⟩ := H.1.2.2.2 b b.coe_nonneg hc
    ((half_le_self (by unfold entryS0; positivity : 0 ≤ entryS0 L)).trans hs) ht
  refine ⟨by linarith only [h0], hc, Auxiliary774.flowG_pos' hL b.coe_nonneg hc, hl, hl1, ?_, ?_, ?_, ?_⟩
  · intro he
    rw [he, zero_div] at hd
    linarith only [hd, hδ, le_abs_self ((0:ℝ) + 21/2)]
  · rw [← div_le_iff₀ hl, ← abs_of_pos hl, ← abs_div, abs_of_pos hl,
      show timeDeriv L (flowLambda L) b / flowLambda L b / flowLambda L b =
        timeDeriv L (flowLambda L) b / flowLambda L b ^ 2 by field_simp]
    exact abs_le.mpr ⟨by linarith only [abs_le.mp hd,hδ],by linarith only [abs_le.mp hd,hδ]⟩
  · rw [← div_le_iff₀ hl, ← abs_of_pos hl, ← abs_div]
    exact abs_le.mpr ⟨by linarith only [abs_le.mp hg,hδ],by linarith only [abs_le.mp hg,hδ]⟩
  · rw [← div_le_iff₀ hl, ← abs_of_pos hl, ← abs_div]
    exact abs_le.mpr ⟨by linarith only [abs_le.mp hv,hδ],by linarith only [abs_le.mp hv,hδ]⟩

theorem Regular.weaken {b A B e p : ℝ} (h : Regular L b) (hB : 0 ≤ B) (hAB : A ≤ B)
    (hp : p ≤ e) :
    A * flowLambda L b ^ e ≤ B * flowLambda L b ^ p :=
  (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg h.lam.le _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h.lam h.small hp) hB)

abbrev cost (R : ℕ) : ℝ := 4 * (R : ℝ) + 18

private theorem tilt_le {b : ℝ} (h : Regular L b) (hrR : r ≤ R) :
    |tilt L r b| ≤ cost R * flowLambda L b ∧ |vRate L b / 3| ≤ cost R * flowLambda L b := by
  have hl := h.lam
  have hg := mul_le_mul_of_nonneg_left h.gr (Nat.cast_nonneg (α := ℝ) r)
  have hR := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrR) hl.le
  constructor
  · refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h.vr).trans ?_)
    rw [abs_mul, Nat.abs_cast]
    unfold cost
    linarith only [hR, hg, h.d]
  · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    unfold cost
    linarith only [h.vr, hl, mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hl.le]

private theorem perturb {d e u x v y A B D p : ℝ} (hd : 0 < d) (hs : d ≤ 1)
    (hD : 0 < D) (hB : 0 < B) (hp : p ≤ 1/2) (he : |e| ≤ A * d ^ p)
    (hu : |u| ≤ D * d) (hv : |v| ≤ D * d)
    (hx : |x| ≤ B * d ^ (-(1/2 : ℝ))) (hy : |y| ≤ B * d ^ (-(1/2 : ℝ))) :
    |e - u * x + v * y| ≤ (A + D * B + D * B) * d ^ p := by
  have bound {a b : ℝ} (ha : |a| ≤ D * d) (hb : |b| ≤ B * d ^ (-(1/2 : ℝ))) :
      |a * b| ≤ D * B * d ^ p := by
    rw [abs_mul]
    apply (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans
    rw [mul_mul_mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    conv_lhs => lhs; rw [← Real.rpow_one d]
    rw [← Real.rpow_add hd, show (1:ℝ) + -(1/2) = 1/2 by norm_num]
    exact Real.rpow_le_rpow_of_exponent_ge hd hs hp
  rw [add_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add he (bound hu hx))) (bound hv hy))

theorem equation {b : ℝ≥0} [NeZero r] (hr : 2 ≤ r) (hrR : r ≤ R) (m : Fin 3 → Fin r)
    (hm : 2 ≤ (Finset.univ.image m).card) (h : Regular L b)
    {A B p : ℝ} (hB : 0 < B) (hp : p ≤ 1/2) (E : ℝ)
    (hd : HasDerivWithinAt (fun x : ℝ => raw₃ L x.toNNReal m)
      (3 * flowG L b * chiReal L b * raw₃ L b m + row m (raw₃ L b) + extra L b m + E)
      (Ici 0) (b : ℝ))
    (he : |E| / (flowG L b * chiReal L b * cycleUnitU L b r * zetaReal L b) ≤
      A * flowLambda L b ^ p)
    (hc : ∀ (i : Fin r) (a : Fin r → ℕ), i ≠ 0 → (∑ j, a j) = 3 →
      (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) →
      normalizedCycleSum L b r (markVector [0,i]) + normalizedCycleSum L b r a ≤
        B * flowLambda L b ^ (-(1/2 : ℝ))) :
    DifferentiableAt ℝ (val₃ L m) (b : ℝ) ∧
      |err L m b| ≤ (A + cost R * B + cost R * B) * flowLambda L b ^ p := by
  obtain ⟨hd',eq⟩ := normalized m hm h.pos h.sub h.g h.lam h.nonzero E hd
  have hg := h.g
  have hl := h.lam
  have hχ := chiReal_pos h.sub
  have hz := zero_lt_one.trans_le (one_le_zetaReal h.sub)
  have hu : 0 < cycleUnitU L b r := by unfold cycleUnitU; positivity
  have nn (a : Fin r → ℕ) : 0 ≤ normalizedCycleSum L b r a := by
    unfold normalizedCycleSum
    positivity
  have crude (i : Fin r) (hi : i ≠ 0) := hc i _ hi (by rw [sum_markVector,List.length_ofFn])
    (least_two m hm)
  refine ⟨hd', ?_⟩
  rw [eq]
  obtain ⟨hθ,hv⟩ := tilt_le h hrR
  refine perturb hl h.small (by unfold cost; positivity) hB hp ?_ hθ hv ?_ ?_
  · rw [abs_div, abs_of_pos (by positivity : 0 < flowG L b * chiReal L b *
      cycleUnitU L b r * zetaReal L b)]
    exact he
  · simp only [val₃, Real.toNNReal_coe, abs_of_nonneg (nn _)]
    exact (le_add_of_nonneg_left (nn _)).trans (crude ⟨1,hr⟩ (by simp [Fin.ext_iff]))
  · unfold lower
    split
    · rw [abs_zero]; positivity
    next hn =>
      obtain ⟨i,hi,hi'⟩ := Auxiliary409.lower_source (by simpa using h.sub :
        (b : ℝ≥0∞) < criticalIntensity L) m hm hn
      rw [Real.toNNReal_coe, abs_of_nonneg (nn _)]
      exact hi'.trans_le ((le_add_of_nonneg_right (nn _)).trans (crude i hi))

private theorem barrier_sign {d u p a H X X' D e σ : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1) (hu : |u / d| ≤ 11 * d) (hp : 0 < p) (hp1 : p ≤ 1/11)
    (ha : 2 ≤ a) (hH : 0 < H) (hD : 0 < D) (he : 0 < e) (hσ : |σ| = 1)
    (hx : |X' / H + a * X| ≤ D * d ^ p) :
    e * (a * H) * (σ * X - D * d ^ p) +
      e * (σ * X' - D * (H * u * p * d ^ (p-1))) ≤ 0 := by
  have hu' : -1 ≤ u / d * p := by
    have h := mul_le_mul_of_nonneg_right (abs_le.mp hu).1 hp.le
    linarith only [h, hp1, mul_le_mul_of_nonneg_right hd1 hp.le]
  have h1 := (le_abs_self (σ * (X' / H + a * X))).trans (by
    rw [abs_mul, hσ, one_mul]; exact hx : |σ * (X' / H + a * X)| ≤ D * d ^ p)
  have h2 : σ * X' + H * a * σ * X ≤ D * d ^ p * H := by
    convert mul_le_mul_of_nonneg_right h1 hH.le using 1
    field_simp
  have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ a + u / d * p by linarith only [hu',ha])
    (show 0 ≤ D * d ^ p * H by positivity)
  rw [Real.rpow_sub_one hd.ne']
  apply le_of_eq_of_le (b := e * ((σ * X' + H * a * σ * X) -
    (a + u / d * p) * (D * d ^ p * H)))
  · ring
  exact mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.mpr
    (h2.trans (by simpa only [one_mul] using h3)))

private theorem compare {x y a D p k : ℝ} {f : ℝ → ℝ} (hxy : x ≤ y)
    (ha : 2 ≤ a) (hD : 0 < D) (hp : 0 < p) (hp1 : p ≤ 1/11)
    (hi : |f x - k| ≤ D * flowLambda L x ^ p)
    (he : ∀ z ∈ Icc x y, Regular L z ∧ DifferentiableAt ℝ f z ∧
      |timeDeriv L f z + a * (f z - k)| ≤ D * flowLambda L z ^ p) :
    |f y - k| ≤ D * flowLambda L y ^ p := by
  have side (σ : ℝ) (hσ : |σ| = 1) : σ * (f y - k) ≤ D * flowLambda L y ^ p := by
    let F := fun z => Real.exp (a * flowTime L z) *
      (σ * (f z - k) - D * flowLambda L z ^ p)
    have hF (z) (hz : z ∈ Icc x y) : DifferentiableAt ℝ F z ∧ deriv F z ≤ 0 := by
      obtain ⟨h,hf,hs⟩ := he z hz
      have ht := (Auxiliary774.differentiableAt_flowTime h.pos h.sub).hasDerivAt
      rw [Auxiliary774.deriv_flowTime h.pos h.sub] at ht
      have hl := lambda_deriv h.pos h.sub h.g h.nonzero
      have hd : HasDerivAt F _ z := (ht.const_mul a).exp.mul
        (((hf.hasDerivAt.sub_const k).const_mul σ).sub
          ((hl.rpow_const (Or.inl h.lam.ne')).const_mul D))
      rw [timeDeriv_eq _ h.pos.le h.sub, derivWithin_of_mem_nhds (Ici_mem_nhds h.pos)] at hs
      exact ⟨hd.differentiableAt, hd.deriv.trans_le (barrier_sign h.lam h.small h.d hp hp1 ha
        (mul_pos h.g (chiReal_pos h.sub)) hD (Real.exp_pos _) hσ hs)⟩
    have hmono : AntitoneOn F (Icc x y) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun z hz => (hF z hz).1.continuousAt.continuousWithinAt)
      (fun z hz => (hF z (interior_subset hz)).1.differentiableWithinAt)
      (fun z hz => (hF z (interior_subset hz)).2)
    have hx : F x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr ((le_abs_self _).trans (by rw [abs_mul, hσ, one_mul]; exact hi)))
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
      ((hmono (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy).trans hx) (Real.exp_pos _))
  exact abs_le.mpr ⟨neg_le.mp (by simpa using side (-1) (by simp)),
    by simpa using side 1 (by simp)⟩

abbrev Post (L : ℕ) (T : ℝ) (b : ℝ≥0) :=
  (b : ℝ≥0∞) < criticalIntensity L ∧ entryS0 L ≤ flowTime L b ∧ flowTime L b ≤ T

abbrev gain (R r : ℕ) : ℝ := ((R : ℝ) + 6) ^ (R - r)

theorem gain_ge (R r : ℕ) : 1 ≤ gain R r :=
  one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) R])

variable {T p D : ℝ}

structure Data (L R : ℕ) [NeZero R] (T p D : ℝ) : Prop where
  large : 1 ≤ L
  pos : 0 < D
  pow : 0 < p
  small : p ≤ 1/11
  reg : ∀ b, Post L T b → Regular L b
  top : ∀ b, Post L T b → ∀ m : Fin 3 → Fin R, 2 ≤ (Finset.univ.image m).card →
    |val₃ L m b - aim m| ≤ D * flowLambda L b ^ p
  init : ∀ b, Post L T b → flowTime L b = entryS0 L →
    ∀ (l : ℕ) [NeZero l], 2 ≤ l → l ≤ R → ∀ m : Fin 3 → Fin l, 2 ≤ (Finset.univ.image m).card →
    |val₃ L m b - aim m| ≤ D * flowLambda L b ^ p
  two : ∀ b, Post L T b → ∀ (l : ℕ) [NeZero l], 2 ≤ l → l ≤ R → ∀ i : Fin l, i ≠ 0 →
    |normalizedCycleSum L b l (markVector [0,i]) - cycleConst l| ≤ D * flowLambda L b ^ p
  ode : ∀ b, Post L T b → ∀ (l : ℕ) [NeZero l], 2 ≤ l → l ≤ R →
    ∀ m : Fin 3 → Fin l, 2 ≤ (Finset.univ.image m).card →
    DifferentiableAt ℝ (val₃ L m) (b : ℝ) ∧ |err L m b| ≤ D * flowLambda L b ^ p

variable [NeZero R]

private theorem source_step (H : Data L R T p D) [NeZero r] (hr : 2 ≤ r) (hrR : r < R)
    (m : Fin 3 → Fin r) (hm : 2 ≤ (Finset.univ.image m).card) (b : ℝ≥0) (hb : Post L T b)
    (ih : ∀ n : Fin 3 → Fin (r+1), 2 ≤ (Finset.univ.image n).card →
      |val₃ L n b - aim n| ≤ gain R (r+1) * D * flowLambda L b ^ p) :
    |timeDeriv L (val₃ L m) b + r * (val₃ L m b - aim m)| ≤
      gain R r * D * flowLambda L b ^ p := by
  let K := if Function.Injective m then (0:ℝ) else cycleConst r
  have hd := H.pos
  have hl := (H.reg b hb).lam
  have hlow : |lower L m b - K| ≤ D * flowLambda L b ^ p := by
    unfold lower K
    split
    · rw [sub_self, abs_zero]; positivity
    next hn =>
      obtain ⟨i,hi,he⟩ := Auxiliary409.lower_source hb.1 m hm hn
      rw [Real.toNNReal_coe]
      unfold support₂
      rw [he]
      exact H.two b hb r hr hrR.le i hi
  have hgain := gain_ge R (r+1)
  have h0 := zero_lt_one.trans_le hgain
  have hc := centered hr m hm (fun n => val₃ L n b) (by positivity) ih
  have he := (H.ode b hb r hr hrR.le m hm).2
  rw [show timeDeriv L (val₃ L m) b + r * (val₃ L m b - aim m) =
    err L m b + (lower L m b - K) +
      (row m (fun n => val₃ L n b) + K - r * aim m) by unfold err; ring]
  apply (abs_add_le _ _).trans
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add he hlow)) hc).trans ?_
  have heq : gain R r = ((R : ℝ) + 6) * gain R (r+1) := by
    unfold gain
    rw [show R - r = R - (r+1) + 1 by omega, pow_succ']
  rw [heq]
  have hD : 0 ≤ D * flowLambda L b ^ p := by positivity
  have h1 := mul_le_mul_of_nonneg_right hgain hD
  have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrR.le : (r : ℝ) ≤ R)
    (mul_nonneg h0.le hD)
  linarith only [h1,h2]

theorem Data.bound (H : Data L R T p D) (hr : 2 ≤ r) (hrR : r ≤ R) :
    ∀ [NeZero r], ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
      ∀ b, Post L T b → |val₃ L m b - aim m| ≤ gain R r * D * flowLambda L b ^ p := by
  induction hrR using Nat.decreasingInduction with
  | self =>
    intro _ m hm b hb
    simpa only [gain, Nat.sub_self, pow_zero, one_mul] using H.top b hb m hm
  | of_succ l hl ih =>
    intro _ m hm b hb
    have hc := (H.reg b hb).sub
    obtain ⟨x,hx,hxs⟩ := Auxiliary774.exists_start H.large b.coe_nonneg hc hb.2.1
    have post (z : ℝ) (hz : z ∈ Icc x (b : ℝ)) : Post L T ⟨z,hx.1.trans hz.1⟩ := by
      have hzc := (ENNReal.ofReal_le_ofReal hz.2).trans_lt hc
      refine ⟨?_, hxs.ge.trans (Auxiliary774.flowTime_le_of_le H.large hx.1 hz.1 hzc),
        (Auxiliary774.flowTime_le_of_le H.large (hx.1.trans hz.1) hz.2 hc).trans hb.2.2⟩
      erw [← ENNReal.ofReal_coe_nnreal]
      exact hzc
    have hD := H.pos
    have hg := zero_lt_one.trans_le (gain_ge R l)
    refine compare (a := (l : ℝ)) hx.2 (by exact_mod_cast hr) (mul_pos hg hD)
      H.pow H.small ?_ ?_
    · have hp := post x (left_mem_Icc.mpr hx.2)
      exact (H.init _ hp hxs l hr hl.le m hm).trans
        ((H.reg _ hp).weaken (mul_pos hg hD).le (le_mul_of_one_le_left hD.le (gain_ge R l)) le_rfl)
    intro z hz
    have hp := post z hz
    exact ⟨H.reg _ hp, (H.ode _ hp l hr hl.le m hm).1,
      source_step H hr hl m hm _ hp (fun n hn => ih (by omega) n hn _ hp)⟩

omit [NeZero R] in
theorem initial {b : ℝ≥0} {δ M c₀ ce Ce : ℝ} {K K' : ℕ → ℝ}
    (hL : 1 ≤ L) (H : EntryHistory L δ M c₀ K K' T)
    (hc : 0 < c₀) (hce : 0 < ce) (hCe : 0 < Ce) (hp : p ≤ ce)
    (hD : Ce * (c₀⁻¹) ^ ce ≤ D)
    (hb : Post L T b) (h : Regular L b) (he : flowTime L b = entryS0 L)
    (E : F20b.EarlyCycleSystem R (1/2) ce 1 Ce L b)
    (l : ℕ) [NeZero l] (hl : 2 ≤ l) (hlR : l ≤ R)
    (m : Fin 3 → Fin l) (hm : 2 ≤ (Finset.univ.image m).card) :
    |val₃ L m b - aim m| ≤ D * flowLambda L b ^ p := by
  have hs := (E.2 l hl hlR).2.2.2 m hm
  have hj := entryJ_pos hL
  have ht := (H.2 b hb.1 ((half_le_self (by unfold entryS0; positivity : 0 ≤ entryS0 L)).trans
    he.ge) he.le).2.1
  have ht' : entryJ L ≤ c₀⁻¹ * flowLambda L b := by
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact ht
  apply hs.2.2.2.2.trans
  calc
    _ ≤ Ce * (c₀⁻¹ * flowLambda L b) ^ ce :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hj.le ht' hce.le) hCe.le
    _ = Ce * (c₀⁻¹) ^ ce * flowLambda L b ^ ce := by
      rw [Real.mul_rpow (by positivity) h.lam.le, mul_assoc]
    _ ≤ _ := h.weaken (le_trans (by positivity) hD) hD hp

theorem Data.finish (H : Data L R T p D) [NeZero r] (hr : 2 ≤ r) (hrR : r ≤ R)
    (b : ℝ≥0) (hb : Post L T b) (m : Fin 3 → Fin r) (hm : 2 ≤ (Finset.univ.image m).card) :
    DifferentiableAt ℝ (val₃ L m) (b : ℝ) ∧
    |err L m b| ≤ gain R r * D * flowLambda L b ^ p ∧
    |val₃ L m b - aim m| ≤ gain R r * D * flowLambda L b ^ p := by
  obtain ⟨hf,he⟩ := H.ode b hb r hr hrR m hm
  have h := le_mul_of_one_le_left H.pos.le (gain_ge R r)
  exact ⟨hf, he.trans ((H.reg b hb).weaken (H.pos.le.trans h) h le_rfl),
    H.bound hr hrR m hm b hb⟩

end
end Auxiliary411
end Z6
