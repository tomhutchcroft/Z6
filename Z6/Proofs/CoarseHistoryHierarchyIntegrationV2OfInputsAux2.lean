module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.CoarseHistoryHierarchyIntegrationV2OfInputsAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux

/-! # Coarse-history normalized hierarchy integration: cycle descent and assembly -/

@[expose] public section

open Classical Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2843

noncomputable section

variable {r : ℕ}

def liftMarks (m : Fin 3 → Fin r) (l : Fin r) (V : Finset (Fin 3)) (z : Fin 3) : Fin (r+1) :=
  if m z < l then (m z).castSucc else if l < m z then (m z).succ
    else if z ∈ V then l.succ else l.castSucc

def fibre (m : Fin 3 → Fin r) (l : Fin r) := Finset.univ.filter (fun z => m z = l)

variable {m : Fin 3 → Fin r} {l : Fin r} {V : Finset (Fin 3)}

private theorem project (m : Fin 3 → Fin r) (l : Fin r) (V : Finset (Fin 3)) (z : Fin 3) :
    l.predAbove (liftMarks m l V z) = m z := by
  unfold liftMarks
  split_ifs with h h' h''
  · exact Fin.predAbove_castSucc_of_le _ _ h.le
  · exact Fin.predAbove_succ_of_le _ _ h'.le
  · rw [Fin.predAbove_succ_self]
    omega
  · rw [Fin.predAbove_castSucc_self]
    omega

private theorem lift_card (m : Fin 3 → Fin r) (l : Fin r) (V : Finset (Fin 3)) :
    (Finset.univ.image m).card ≤ (Finset.univ.image (liftMarks m l V)).card := by
  refine le_trans (b := ((Finset.univ.image (liftMarks m l V)).image l.predAbove).card)
    ?_ Finset.card_image_le
  rw [Finset.image_image]
  simp only [Function.comp_def, project, le_refl]

private theorem preserve (hV : V = ∅ ∨ V = fibre m l) :
    Function.Injective (liftMarks m l V) ↔ Function.Injective m := by
  constructor
  · intro h i j hij
    apply h
    rcases hV with rfl | rfl <;> simp [liftMarks, fibre, hij]
  · intro h i j hij
    apply h
    simpa only [project] using congrArg l.predAbove hij

private theorem fibre_le (hm : 2 ≤ (Finset.univ.image m).card) (l : Fin r) :
    (fibre m l).card ≤ 2 := by
  by_contra! h
  have h' : fibre m l = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp; omega)
  have he (z : Fin 3) : m z = l := by
    have : z ∈ fibre m l := h' ▸ Finset.mem_univ _
    simpa [fibre] using this
  simp [show m = fun _ => l from funext he, Finset.image_const Finset.univ_nonempty] at hm

private theorem separated (hm : 2 ≤ (Finset.univ.image m).card)
    (hV : V ⊆ fibre m l) (hne : V ≠ ∅) (hfull : V ≠ fibre m l) :
    Function.Injective (liftMarks m l V) := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨j, hj, hj'⟩ := Finset.exists_of_ssubset (show V ⊂ fibre m l from
    ⟨hV, fun h => hfull (Finset.Subset.antisymm hV h)⟩)
  have hi' : m i = l := (Finset.mem_filter.mp (hV hi)).2
  have hj₀ : m j = l := (Finset.mem_filter.mp hj).2
  obtain ⟨z, hz⟩ : ∃ z, m z ≠ l := by
    by_contra! h
    simp [show m = fun _ => l from funext h, Finset.image_const Finset.univ_nonempty] at hm
  let F := liftMarks m l V
  have hai : F i = l.succ := by simp [F, liftMarks, hi', hi]
  have haj : F j = l.castSucc := by simp [F, liftMarks, hj₀, hj']
  have hne' (k : Fin 3) (hk : m k = l) : F z ≠ F k := by
    intro h
    apply hz
    rw [← project m l V z, show liftMarks m l V z = liftMarks m l V k from h, project, hk]
  have h3 : 3 ≤ (Finset.univ.image F).card := by
    apply Finset.two_lt_card_iff.mpr
    exact ⟨F z, F i, F j, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), hne' i hi', hne' j hj₀,
      by rw [hai,haj]; exact ne_of_gt l.castSucc_lt_succ⟩
  have h := Finset.injOn_of_card_image_eq (s := Finset.univ) (f := F)
    (le_antisymm Finset.card_image_le (by simpa using h3))
  exact fun i j => h (Finset.mem_univ i) (Finset.mem_univ j)

private theorem split_here (hm : 2 ≤ (Finset.univ.image m).card) (l : Fin r) :
    let T := marked (r+1) (Function.Injective m)
    let D := threeMarkConstDistinct (r+1)
    let I : ℝ := if l ∈ Finset.univ.image m then 1 else 0
    (∑ V ∈ (fibre m l).powerset, target (liftMarks m l V)) =
      T + I*T + 2*((fibre m l).card - I)*D := by
  intro T D I
  have hf (V : Finset (Fin 3)) (hV : V = ∅ ∨ V = fibre m l) :
      target (liftMarks m l V) = T := by
    simp only [T, target, marked, preserve hV]
  by_cases hl : l ∈ Finset.univ.image m
  · have hn : (fibre m l).Nonempty := by
      obtain ⟨z, hz, h⟩ := Finset.mem_image.mp hl
      exact ⟨z, Finset.mem_filter.mpr ⟨hz,h⟩⟩
    have hi : I = 1 := by simp [I, hl]
    have he (V : Finset (Fin 3)) (hV : V ∈ (fibre m l).powerset) :
        target (liftMarks m l V) =
          D + (if ∅ = V then T-D else 0) + (if fibre m l = V then T-D else 0) := by
      by_cases h : V = ∅
      · subst V
        rw [hf ∅ (.inl rfl)]
        simp [hn.ne_empty]
      by_cases h' : V = fibre m l
      · subst V
        rw [hf _ (.inr rfl)]
        simp [Ne.symm hn.ne_empty]
      simp [Ne.symm h, Ne.symm h',target,marked,
        separated hm (Finset.mem_powerset.mp hV) h h',D]
    rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.card_powerset,
      nsmul_eq_mul, hi]
    have hn' := hn.card_pos
    have hle := fibre_le hm l
    rcases (by omega : (fibre m l).card = 1 ∨ (fibre m l).card = 2) with h|h <;>
      simp [h] <;> ring
  · have he : fibre m l = ∅ := by
      ext z
      simp [fibre, show m z ≠ l from fun h => hl (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,h⟩)]
    simp [he, I, hl, hf _ (.inl rfl)]

private theorem cycle_recur (hr : 2 ≤ r) :
    ((r : ℝ)-1)*cycleConst r = ((r : ℝ)+2)*cycleConst (r+1) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr₁ : (r : ℝ)-1 ≠ 0 := by linarith
  have hr₂ : (r : ℝ) ≠ 0 := by linarith
  unfold cycleConst
  push_cast
  rw [add_sub_cancel_right]
  field_simp
  ring

/-- Sum the stationary values over labelled splits. -/
theorem split_stationary (hr : 2 ≤ r) (hm : 2 ≤ (Finset.univ.image m).card) :
    (r : ℝ) * target m =
      (∑ l, ∑ V ∈ (fibre m l).powerset, target (liftMarks m l V)) +
        (if Function.Injective m then 0 else cycleConst r) := by
  have h1 := cycle_recur hr
  have h2 := cycle_recur (r := r+1) (by omega)
  push_cast at h2
  let I (l : Fin r) : ℝ := if l ∈ Finset.univ.image m then 1 else 0
  have hc : ∑ l, I l = ((Finset.univ.image m).card : ℝ) := by
    simp [I]
  have hf : ∑ l, ((fibre m l).card : ℝ) = 3 := by
    rw [← Nat.cast_sum]
    unfold fibre
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  have hsum :
      (∑ l, ∑ V ∈ (fibre m l).powerset, target (liftMarks m l V)) =
        (r : ℝ) * marked (r+1) (Function.Injective m) +
        (∑ l, I l) * marked (r+1) (Function.Injective m) +
        2 * ((∑ l, ((fibre m l).card : ℝ)) - ∑ l, I l) * threeMarkConstDistinct (r+1) := by
    rw [Finset.sum_congr rfl (fun l _ => split_here hm l)]
    simp only [I, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, hc, hf]
  by_cases h : Function.Injective m
  · simp only [target, marked, h, ↓reduceIte, threeMarkConstDistinct,
      Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]
    push_cast
    linarith only [h2]
  · have hlt := lt_of_le_of_ne (Finset.card_image_le (s := Finset.univ) (f := m)) (mt Finset.injOn_of_card_image_eq
      (show ¬ Set.InjOn m (↑(Finset.univ : Finset (Fin 3))) from
        fun h' => h (fun _ _ => h' (Finset.mem_univ _) (Finset.mem_univ _))))
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    simp only [target, marked, h, ↓reduceIte, threeMarkConstDistinct, threeMarkConstDoubled,
      show (Finset.univ.image m).card = 2 by omega]
    push_cast
    linarith only [h1, h2]

private theorem split_error {e : ℝ} (he : 0 ≤ e)
    (hm : 2 ≤ (Finset.univ.image m).card) (F : (Fin 3 → Fin (r+1)) → ℝ)
    (hf : ∀ m', 2 ≤ (Finset.univ.image m').card → |F m' - target m'| ≤ e) :
    |(∑ l, ∑ V ∈ (fibre m l).powerset, F (liftMarks m l V)) -
     (∑ l, ∑ V ∈ (fibre m l).powerset, target (liftMarks m l V))| ≤ (r : ℝ)*4*e := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _l : Fin r, 4 * e := by
      apply Finset.sum_le_sum
      intro l _
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (fun V _ => hf _ (hm.trans (lift_card m l V)))).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (pow_le_pow_right₀ (by decide : 1 ≤ 2) (fibre_le hm l))) he
    _ = _ := by simp [mul_assoc]

private theorem spatial_recur (hr : 2 ≤ r) (i : Fin r) :
    (r : ℝ) * spatialCycleConst r i.val =
      ((i.val : ℝ)+1)*spatialCycleConst (r+1) i.succ.val +
      ((r : ℝ)-i.val+1)*spatialCycleConst (r+1) i.castSucc.val + 2*cycleConst r := by
  have h := cycle_recur hr
  have h' : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hs : (r : ℝ) * spatialConst (r+2) = ((r : ℝ)+4)*spatialConst (r+1+2) := by
    unfold spatialConst
    push_cast
    rw [add_sub_cancel_right, add_sub_cancel_right ((r : ℝ)+1)]
    have : (r : ℝ)+2-1 ≠ 0 := by linarith
    have : (r : ℝ)+1+2-1 ≠ 0 := by linarith
    field_simp
    ring
  unfold spatialCycleConst
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  linear_combination 2 * h + ((i.val : ℝ)+1)*((r : ℝ)-i.val+1) * hs

variable {L N : ℕ} {s t : ℝ} {E : ℝ → ℝ}

private theorem cycleW_step (hr : r < N+3) {e : ℝ} (he : 0 ≤ e) :
    ((r : ℝ)*4 + 2) * (cycleW N (r+1) * e) + e ≤ cycleW N r * e / 8 := by
  have h := cycleW_one N (r+1)
  have h' : cycleW N r = 64 * ((N : ℝ)+4) * cycleW N (r+1) := by
    unfold cycleW
    rw [show N+3-r = N+3-(r+1)+1 by omega, pow_succ']
  rw [h']
  have hr' : (r : ℝ) ≤ N+3 := by exact_mod_cast hr.le
  have hh : e ≤ cycleW N (r+1) * e := le_mul_of_one_le_left he h
  linarith only [mul_le_mul_of_nonneg_right hr' (he.trans hh), hh, he,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (he.trans hh)]

/-- Rotation moves the two surviving marks of a doubled triple to a pair based at zero. -/
def Rotation (L N : ℕ) (x : ℝ) :=
  ∀ (r : ℕ) [NeZero r], 2 ≤ r → r < N + 3 →
    ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card → ¬ Function.Injective m →
    ∃ i : Fin r, i ≠ 0 ∧ Lower L x r m = C2 L x r i

private theorem centered {f : ℝ → ℝ} {x d a src u v : ℝ} (hx : 0 < x)
    (hf : DifferentiableAt ℝ f x) (hr : |timeDeriv L f x + d*f x - src| ≤ u)
    (hs : |src - d*a| ≤ v) :
    DifferentiableAt ℝ (fun y => f y - a) x ∧
      |timeDeriv L (fun y => f y - a) x + d*(f x - a)| ≤ u+v := by
  refine ⟨hf.sub_const _, ?_⟩
  have hd : timeDeriv L (fun y => f y - a) x = timeDeriv L f x := by
    simp only [timeDeriv, derivWithin_of_mem_nhds (Ici_mem_nhds hx), (hf.hasDerivAt.sub_const a).deriv]
  rw [hd, show timeDeriv L f x + d*(f x-a) =
    (timeDeriv L f x + d*f x - src) + (src - d*a) by ring]
  exact (abs_add_le _ _).trans (add_le_add hr hs)

private theorem split_two (i : Fin r) {a b f g e : ℝ} (hf : |f-a| ≤ e) (hg : |g-b| ≤ e) :
    |(((i.val : ℝ)+1)*f + ((r : ℝ)-i.val+1)*g) -
      (((i.val : ℝ)+1)*a + ((r : ℝ)-i.val+1)*b)| ≤ ((r : ℝ)+2)*e := by
  have h₁ : 0 ≤ (i.val : ℝ)+1 := by positivity
  have h₂ : 0 ≤ (r : ℝ)-i.val+1 := by
    linarith only [show (i.val : ℝ) ≤ r by exact_mod_cast i.isLt.le]
  rw [abs_le] at hf hg ⊢
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hf.1 h₁, mul_le_mul_of_nonneg_left hf.2 h₁,
    mul_le_mul_of_nonneg_left hg.1 h₂, mul_le_mul_of_nonneg_left hg.2 h₂]

private theorem pair_descent [NeZero r] (hr : 2 ≤ r) (hn : r < N+3)
    (hw : Window L s t E)
    (hinit : AtRank L r s (E s) (E s))
    (hrows : ∀ x ∈ Icc s t, ∃ w, CycleRows L N x w (E x))
    (ih : ∀ x ∈ Icc s t, AtRank L (r+1) x (cycleW N (r+1) * E x) (16 * (cycleW N (r+1) * E x))) :
    ∀ x ∈ Icc s t, Two L r x (cycleW N r * E x) := by
  intro y hy i hi
  have hd : 1 ≤ (r : ℝ)-1 := by linarith only [show (2 : ℝ) ≤ r by exact_mod_cast hr]
  have hw' := cycleW_one N r
  have he := hw.nonneg s ⟨le_rfl, hy.1.trans hy.2⟩
  have h0 := (hinit.1 i hi).trans (le_mul_of_one_le_left he hw')
  refine compare (f := fun x => C2 L x r i - cycleConst r) (B := 0) hw hd
    (zero_le_one.trans hw') (by simpa using h0) ?_ y hy |>.trans (by simp)
  intro x hx
  obtain ⟨w, h⟩ := hrows x hx
  obtain ⟨hf, _, _, hu⟩ := (h r hr hn.le).1 i hi
  have hr' := (le_add_of_nonneg_right (abs_nonneg _)).trans hu
  have hsucc := (ih x hx).1 i.succ (Fin.succ_ne_zero _)
  have hcast := (ih x hx).1 i.castSucc (by simpa using hi)
  have hs := split_two i hsucc hcast
  rw [show ((i.val : ℝ)+1)*cycleConst (r+1) + ((r : ℝ)-i.val+1)*cycleConst (r+1) =
    ((r : ℝ)-1)*cycleConst r by rw [cycle_recur hr]; ring] at hs
  have hc := centered (hw.pos x hx) hf hr' hs
  refine ⟨hc.1, hc.2.trans ?_⟩
  have he' := hw.nonneg x hx
  linarith only [cycleW_step hn he', mul_nonneg (zero_le_one.trans hw') he',
    mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
      (mul_nonneg (zero_le_one.trans (cycleW_one N (r+1))) he')]

private theorem cycle_step [NeZero r] (hr : 2 ≤ r) (hn : r < N+3)
    (hw : Window L s t E) (hinit : AtRank L r s (E s) (E s))
    (hrows : ∀ x ∈ Icc s t, ∃ w, CycleRows L N x w (E x))
    (hrot : ∀ x ∈ Icc s t, Rotation L N x)
    (ih : ∀ x ∈ Icc s t, AtRank L (r+1) x (cycleW N (r+1) * E x) (16 * (cycleW N (r+1) * E x))) :
    ∀ x ∈ Icc s t, AtRank L r x (cycleW N r * E x) (16 * (cycleW N r * E x)) := by
  have hpair := pair_descent hr hn hw hinit hrows ih
  intro y hy
  have hd : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hwr := cycleW_one N r
  have hw' : 1 ≤ 16 * cycleW N r := by linarith only [hwr]
  have h0 := le_mul_of_one_le_left (hw.nonneg s ⟨le_rfl, hy.1.trans hy.2⟩) hw'
  have bound (x : ℝ) (hx : x ∈ Icc s t) :
      E x + (((r : ℝ)*4+2)*(16*(cycleW N (r+1)*E x)) + 2*(cycleW N r * E x)) ≤
        r*0 + 16*cycleW N r * E x / 2 := by
    have he := hw.nonneg x hx
    linarith only [cycleW_step hn he, mul_nonneg (zero_le_one.trans hwr) he, he]
  refine ⟨hpair y hy, ?_, ?_⟩
  · intro i hi
    have hs := (hinit.2.1 i hi).trans h0
    refine (compare (f := fun x => CX L x r i - spatialCycleConst r i.val) (B := 0)
      hw hd (zero_le_one.trans hw') (by simpa using hs) ?_ y hy).trans (by simp [mul_assoc])
    intro x hx
    obtain ⟨w, h⟩ := hrows x hx
    obtain ⟨_, hf, _, hu⟩ := (h r hr hn.le).1 i hi
    have hr' := (le_add_of_nonneg_left (abs_nonneg _)).trans hu
    have h₁ := (ih x hx).2.1 i.succ (Fin.succ_ne_zero _)
    have h₂ := (ih x hx).2.1 i.castSucc (by simpa using hi)
    have hp := hpair x hx i hi
    have hs' := split_two i h₁ h₂
    have hadd : |2*C2 L x r i - 2*cycleConst r| ≤ 2*(cycleW N r * E x) := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left hp (by norm_num)
    have hs'' := (abs_add_le _ _).trans (add_le_add hs' hadd)
    rw [← add_sub_add_comm, ← spatial_recur hr i] at hs''
    have hc := centered (hw.pos x hx) hf hr' hs''
    refine ⟨hc.1, hc.2.trans (le_trans ?_ (bound x hx))⟩
    have hh := mul_nonneg (zero_le_one.trans (cycleW_one N (r+1))) (hw.nonneg x hx)
    gcongr
    linarith only [hd]
  · intro m hm
    have hs := (hinit.2.2 m hm).trans h0
    refine (compare (f := fun x => C3 L x r m - target m) (B := 0)
      hw hd (zero_le_one.trans hw') (by simpa using hs) ?_ y hy).trans (by simp [mul_assoc])
    intro x hx
    obtain ⟨w, h⟩ := hrows x hx
    obtain ⟨hf, _, hu⟩ := (h r hr hn.le).2 m hm
    have he := hw.nonneg x hx
    have hh := mul_nonneg (zero_le_one.trans (cycleW_one N (r+1))) he
    have h₁ := split_error (by positivity : 0 ≤ 16*(cycleW N (r+1)*E x)) hm
      (C3 L x (r+1)) (ih x hx).2.2
    have h₂ : |Lower L x r m - (if Function.Injective m then 0 else cycleConst r)| ≤
        cycleW N r * E x := by
      by_cases hi : Function.Injective m
      · simpa [Lower, hi] using mul_nonneg (zero_le_one.trans hwr) he
      obtain ⟨i, hi', hi''⟩ := hrot x hx r hr hn m hm hi
      rw [hi'']
      simpa [hi] using hpair x hx i hi'
    have hs' := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    rw [← add_sub_add_comm, ← split_stationary hr hm] at hs'
    have hc := centered (hw.pos x hx) hf hu hs'
    refine ⟨hc.1, hc.2.trans (le_trans ?_ (bound x hx))⟩
    linarith only [hh,mul_nonneg (zero_le_one.trans hwr) he]

/-- Downward transport from the even rank N+3. -/
theorem cycles (hw : Window L s t E)
    (htop : ∀ x ∈ Icc s t, AtRank L (N+3) x (E x) (E x))
    (hi : ∀ (r : ℕ) [NeZero r], 2 ≤ r → r < N+3 → AtRank L r s (E s) (E s))
    (hrows : ∀ x ∈ Icc s t, ∃ w, CycleRows L N x w (E x))
    (hrot : ∀ x ∈ Icc s t, Rotation L N x) :
    ∀ x ∈ Icc s t, CycleBound L N x (17 * cycleW N 0 * E x) := by
  have all (r : ℕ) (hr : r ≤ N+3) : ∀ [NeZero r], 2 ≤ r →
      ∀ x ∈ Icc s t, AtRank L r x (cycleW N r * E x) (16 * (cycleW N r * E x)) := by
    induction hr using Nat.decreasingInduction with
    | self =>
      intro _ _ x hx
      obtain ⟨h₂, hX, h₃⟩ := htop x hx
      have he : E x ≤ 16 * E x := by linarith only [hw.nonneg x hx]
      simp only [cycleW, Nat.sub_self, pow_zero, one_mul]
      exact ⟨h₂, fun i hi => (hX i hi).trans he, fun m hm => (h₃ m hm).trans he⟩
    | of_succ k hk ih =>
      intro _ hr
      exact cycle_step hr hk hw (hi k hr hk) hrows hrot (ih (by omega))
  intro x hx r inst hr hn
  have hl : cycleW N r ≤ cycleW N 0 :=
    pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α := ℝ) N]) (by omega : N+3-r ≤ N+3-0)
  have hle := mul_le_mul_of_nonneg_right hl (hw.nonneg x hx)
  obtain ⟨h₂, hX, h₃⟩ := all r hn hr x hx
  refine ⟨fun i h => (add_le_add (h₂ i h) (hX i h)).trans ?_, fun m h => (h₃ m h).trans ?_⟩
  · linarith only [hle]
  · linarith only [hle, mul_nonneg (zero_le_one.trans (cycleW_one N 0)) (hw.nonneg x hx)]

-- Work directly with a transport between two specified roots in one configuration.
abbrev Site := Fin 6 → ℤ
abbrev T (r : ℕ) := Fin r → Finset Site
private def rooted (x : Site) (A : Finset Site) : ℝ≥0∞ :=
  (A : Set Site).indicator (fun _ => (A.card : ℝ≥0∞)⁻¹) x

private def weight (L : ℕ) (a : Fin r → ℕ) (A : T r) :=
  cycleWeight L (fun i => (A i : Set Site)) * ∏ j, ((A j).card : ℝ≥0∞) ^ a j

private def tr (L : ℕ) (a : Fin r → ℕ) (i j : Fin r) (ω : Bond → Bool) (x y : Site) :=
  ∑' A : T r, if (∀ k, (A k : Set Site) ∈ clusters ω) ∧ Function.Injective A then
    rooted x (A i) * rooted y (A j) * weight L a A else 0

private theorem tr_meas (L : ℕ) (a : Fin r → ℕ) (i j : Fin r) (x y : Site) :
    Measurable fun ω => tr L a i j ω x y := by
  apply Measurable.tsum
  intro A
  apply Measurable.ite _ measurable_const measurable_const
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  change MeasurableSet {ω : Bond → Bool | ∃ v, cluster ω v = (A k : Set Site)}
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun x => measurableSet_cluster_eq x _

private theorem tr_shift (L : ℕ) (a : Fin r → ℕ) (i j : Fin r)
    (ω : Bond → Bool) (z x y : Site) :
    tr L a i j (shiftConfig z ω) (z+x) (z+y) = tr L a i j ω x y := by
  let e : Equiv.Perm (T r) := Equiv.piCongrRight fun _ => (Equiv.addRight z).finsetCongr
  have he (A : T r) (k : Fin r) : e A k = (A k).image (· + z) := by
    simp [e, Equiv.finsetCongr, Finset.map_eq_image]
  have hi := (add_left_injective z : Function.Injective (fun x : Site => x + z)).image_injective
  have hc (B : Set Site) : (· + z) '' B ∈ clusters (shiftConfig z ω) ↔ B ∈ clusters ω := by
    change (∃ x, cluster (shiftConfig z ω) x = (· + z) '' B) ↔ ∃ x, cluster ω x = B
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := (Equiv.addRight z).surjective x
      exact ⟨y, hi (by simpa only [Equiv.coe_addRight, cluster_shiftConfig] using hx)⟩
    · rintro ⟨x, hx⟩
      exact ⟨x+z, by rw [cluster_shiftConfig, hx]⟩
  unfold tr
  rw [← e.tsum_eq]
  apply tsum_congr
  intro A
  have hinj : Function.Injective (e A) ↔ Function.Injective A :=
    ((Equiv.addRight z).finsetCongr.injective.of_comp_iff A)
  simp only [hinj, add_comm z x, add_comm z y]
  simp only [he, Finset.coe_image, hc, rooted, Set.indicator_apply, Set.mem_image,
    add_left_injective z |>.eq_iff, exists_eq_right, weight, cycleWeight,
    Auxiliary45.mergeRate_shift, Finset.card_image_of_injective _ (add_left_injective z)]

private theorem tr_rotate [NeZero r] (L : ℕ) (a : Fin r → ℕ) (i : Fin r)
    (ω : Bond → Bool) (x y : Site) :
    tr L a 0 i ω x y = tr L (a ∘ Equiv.addRight i) 0 (-i) ω y x := by
  let p := Equiv.addRight i
  let e : Equiv.Perm (T r) := p.symm.arrowCongr (Equiv.refl _)
  have he (A : T r) : e A = A ∘ p := rfl
  unfold tr
  rw [← e.tsum_eq (fun A => if (∀ k, (A k : Set Site) ∈ clusters ω) ∧ Function.Injective A then
    rooted y (A 0) * rooted x (A (-i)) * weight L (a ∘ p) A else 0)]
  apply tsum_congr
  intro A
  have hrot (k : Fin r) : p (finRotate r k) = finRotate r (p k) := by
    simp only [finRotate_apply, p, Equiv.coe_addRight]
    abel
  have h1 : weight L (a ∘ p) (A ∘ p) = weight L a A := by
    unfold weight cycleWeight
    simp only [Function.comp_apply, hrot]
    exact congrArg₂ (· * ·) (Equiv.prod_comp p (fun k => mergeRate L (A k) (A (finRotate r k))))
      (Equiv.prod_comp p (fun k => ((A k).card : ℝ≥0∞) ^ a k))
  simp only [he,h1]
  have hinj : Function.Injective (A ∘ p) ↔ Function.Injective A :=
    ⟨fun h u v => by
      obtain ⟨u, rfl⟩ := p.surjective u
      obtain ⟨v, rfl⟩ := p.surjective v
      exact fun huv => congrArg p (h huv), fun h => h.comp p.injective⟩
  have hall : (∀ k, ((A ∘ p) k : Set Site) ∈ clusters ω) ↔ ∀ k, (A k : Set Site) ∈ clusters ω :=
    (p.surjective.forall (p := fun k => (A k : Set Site) ∈ clusters ω)).symm
  simp only [hinj, hall]
  simp [p,mul_comm]

private theorem tr_sum [NeZero r] (L : ℕ) (a : Fin r → ℕ) (i : Fin r)
    (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∫⁻ ω, ∑' y, tr L a 0 i ω 0 y ∂percolationMeasure L β) = cycleSum L β r a := by
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  let f : T r → Fin r → Set Site := fun A k => A k
  let S : Set (T r) := {A | f A ∈ cycleTuples r ω (cluster ω 0)}
  have hf : Function.Injective f := fun _ _ h => funext fun k => Finset.coe_injective (congrFun h k)
  have he : cycleTuples r ω (cluster ω 0) = f '' S := by
    refine Set.Subset.antisymm ?_ (by rintro _ ⟨A, ha, rfl⟩; exact ha)
    intro A hA
    have hh (k : Fin r) : (A k).Finite := by
      obtain ⟨v, hv⟩ := hA.1 k
      rw [← hv]
      exact hω v
    have ha : f (fun k => (hh k).toFinset) = A := by ext; simp [f]
    exact ⟨_, show f _ ∈ cycleTuples r ω (cluster ω 0) from ha.symm ▸ hA, ha⟩
  change _ = (∑' A : cycleTuples r ω (cluster ω 0), cycleWeight L A.val *
    ∏ k, ((A.val k).encard : ℝ≥0∞) ^ a k) / _
  rw [he, tsum_image (fun A => cycleWeight L A * ∏ k, ((A k).encard : ℝ≥0∞) ^ a k) hf.injOn,
    div_eq_mul_inv, ← ENNReal.tsum_mul_right, tsum_subtype S (fun A => cycleWeight L (f A) *
      (∏ k, ((f A k).encard : ℝ≥0∞) ^ a k) * ((cluster ω 0).encard : ℝ≥0∞)⁻¹)]
  unfold tr
  rw [tsum_comm]
  apply tsum_congr
  intro A
  have hi : Function.Injective (f A) ↔ Function.Injective A := Finset.coe_injective.of_comp_iff A
  have hm : A ∈ S ↔ ((∀ k, (A k : Set Site) ∈ clusters ω) ∧ Function.Injective A) ∧ 0 ∈ A 0 := by
    constructor
    · rintro ⟨h,h',h0⟩
      exact ⟨⟨h,hi.mp h'⟩, show 0 ∈ f A 0 by rw [h0]; exact mem_cluster_self ω 0⟩
    · rintro ⟨⟨h,h'⟩,h0⟩
      obtain ⟨v,hv⟩ := h 0
      exact ⟨h,hi.mpr h',hv.symm.trans (cluster_eq_of_mem (hv.symm ▸ Finset.mem_coe.mpr h0)).symm⟩
  by_cases hA : (∀ k, (A k : Set Site) ∈ clusters ω) ∧ Function.Injective A
  · obtain ⟨v,hv⟩ := hA.1 i
    have hp : (A i).Nonempty := ⟨v, Finset.mem_coe.mp (hv ▸ mem_cluster_self ω v)⟩
    have hsum : ∑' y, rooted y (A i) = 1 := by
      unfold rooted
      rw [← tsum_subtype, ENNReal.tsum_set_const, Set.encard_coe_eq_coe_finsetCard,
        ENat.toENNReal_coe, ENNReal.mul_inv_cancel (by exact_mod_cast hp.card_ne_zero)
          (ENNReal.natCast_ne_top _)]
    simp only [hA, forall_const, and_self, ite_true]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hsum, mul_one]
    by_cases h0 : 0 ∈ A 0
    · have h := hm.mpr ⟨hA, h0⟩
      have h' : (A 0 : Set Site) = cluster ω 0 := h.2.2
      simp [Set.indicator_of_mem h, rooted, h0, ← h', f, weight, mul_comm]
    · simp [Set.indicator_of_notMem (mt hm.mp (fun h => h0 h.2)), rooted, h0]
  · simp [hA, Set.indicator_of_notMem (mt hm.mp (fun h => hA h.1))]

theorem rotate_cycle [NeZero r] (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin r → ℕ) (i : Fin r) :
    normalizedCycleSum L β r a = normalizedCycleSum L β r (a ∘ Equiv.addRight i) := by
  have h' : cycleSum L β r a = cycleSum L β r (a ∘ Equiv.addRight i) := by
    rw [← tr_sum L a i β hβ, ← tr_sum L _ (-i) β hβ,
      lintegral_tsum (fun y => (tr_meas L a 0 i 0 y).aemeasurable),
      lintegral_tsum (fun y => (tr_meas L _ 0 (-i) 0 y).aemeasurable)]
    refine (Equiv.neg Site).tsum_eq (fun y => ∫⁻ ω,
      tr L a 0 i ω 0 y ∂percolationMeasure L β) |>.symm.trans ?_
    apply tsum_congr
    intro y
    refine Eq.trans ?_ ((measurePreserving_shiftConfig L β y).lintegral_comp_emb
      (shiftConfig y).measurableEmbedding _)
    apply lintegral_congr
    intro ω
    rw [← tr_shift L a 0 i ω y 0 ((Equiv.neg Site) y)]
    simp only [Equiv.neg_apply, add_zero, add_neg_cancel, tr_rotate L a i]
  unfold normalizedCycleSum
  rw [h']
  simp only [Function.comp_apply, Equiv.sum_comp]

theorem rotation (N : ℕ) {x : ℝ} (h : ENNReal.ofReal x < criticalIntensity L) :
    Rotation L N x := by
  intro r inst hr hn m hm hi
  have hlt := lt_of_le_of_ne (Finset.card_image_le (s := Finset.univ) (f := m))
    (mt Finset.injOn_of_card_image_eq (fun h' => hi (fun _ _ => h' (Finset.mem_univ _) (Finset.mem_univ _))))
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  obtain ⟨i,j,hij,himg⟩ := Finset.card_eq_two.mp
    (show (Finset.univ.image m).card = 2 by omega)
  have hn' : j-i ≠ 0 := sub_ne_zero.mpr hij.symm
  refine ⟨j-i, hn', ?_⟩
  simp only [Lower, hi, ↓reduceIte, C2]
  rw [rotate_cycle L x.toNNReal h _ i]
  congr 1
  funext k
  have he : 0 < markVector (List.ofFn m) (k+i) ↔ k = 0 ∨ k = j-i := by
    rw [markVector, List.count_pos_iff, List.mem_ofFn]
    have : (k+i) ∈ Finset.univ.image m ↔ k = 0 ∨ k = j-i := by
      rw [himg, Finset.mem_insert, Finset.mem_singleton, eq_sub_iff_add_eq]
      simp
    simpa [Set.mem_range] using this
  simp only [Function.comp_apply, Equiv.coe_addRight, he]
  simp only [markVector, List.count_cons,
    List.count_nil]
  by_cases hk : k = 0
  · subst k
    simp [hn']
  by_cases hk' : k = j-i
  · subst k
    simp [Ne.symm hn']
  simp [hk, hk', Ne.symm hk, Ne.symm hk']

/-- Uniform coefficient needed for transport from the even cycle boundary. -/
def cycleScale (N : ℕ) (D ν : ℝ) := 17 * cycleW N 0 * (D + cycleCap N + ν)

theorem cycle_transport {ν a b aStar j c Csrc D : ℝ}
    (hν : 0 < ν) (hj : 0 < j) (hj' : j ≤ 1) (hs : 0 < Csrc) (hD : cycleScale N Csrc ν ≤ D)
    (βa : ℝ≥0) (ha : OnHistory L a b βa) (hta : flowTime L βa = a)
    (hstart : a < aStar)
    (hpos : ∀ y, OnHistory L a b y → 0 < (y : ℝ) ∧ 0 < flowG L y)
    (hdata : ∀ y, OnHistory L a b y → aStar ≤ flowTime L y →
      CycleRows L N y (Csrc * j ^ (-ν)) (Csrc * j ^ c) ∧
      AtRank L (N+3) y (Csrc * j ^ c) (Csrc * j ^ c))
    (β : ℝ≥0) (hβ : OnHistory L a b β) (ht : aStar ≤ flowTime L β) :
    CycleBound L N β (err L aStar j c D β) := by
  let R := Csrc + cycleCap N + ν
  have ho := cycleCap_nonneg N
  have hR : 0 < R := by unfold R; positivity
  have hw' : 1 ≤ 17 * cycleW N 0 := by linarith only [cycleW_one N 0]
  have hRD : R ≤ D := (le_mul_of_one_le_left hR.le hw').trans hD
  obtain ⟨s, hsβ, hts, hw, hist⟩ := history_window hR hj ha hta hβ hstart ht hpos c
  let F := err L aStar j c R
  have data (x : ℝ) (hx : x ∈ Icc s β) :
      CycleRows L N x (Csrc * j ^ (-ν)) (Csrc * j ^ c) ∧
      AtRank L (N+3) x (Csrc * j ^ c) (Csrc * j ^ c) := by
    have hh := hdata _ (hist x hx).1
    rwa [Real.coe_toNNReal _ (hw.pos x hx).le, imp_iff_right (hist x hx).2.1] at hh
  have hle (x : ℝ) : Csrc * j ^ c ≤ F x :=
    (mul_le_mul_of_nonneg_right (show Csrc ≤ R by unfold R; linarith only [hν,ho])
      (Real.rpow_nonneg hj.le c)).trans (le_add_of_nonneg_right (by positivity))
  have hi := initial_scale hj hj' hts hν ho hs le_rfl c
  have htop (x : ℝ) (hx : x ∈ Icc s β) : AtRank L (N+3) x (F x) (F x) := by
    obtain ⟨h₂,hX,h₃⟩ := (data x hx).2
    exact ⟨fun i hi => (h₂ i hi).trans (hle x), fun i hi => (hX i hi).trans (hle x),
      fun m hm => (h₃ m hm).trans (hle x)⟩
  have hh := cycles hw htop
    (fun _ _ hr hn => first_rank_bounds (data s ⟨le_rfl, hsβ⟩).1 hr hn.le hi)
    (fun x hx => ⟨_, cycleRows_mono (data x hx).1 (hle x)⟩)
    (fun x hx => rotation N (hist x hx).1.1) β ⟨hsβ, le_rfl⟩
  have hm := dominate (L := L) (x := β) (a := aStar) (c := c) hj hj' (zero_le_one.trans hw')
    hR.le hD hRD
  intro r inst hr hn
  have h := hh r hr hn
  exact ⟨fun i hi => (h.1 i hi).trans hm, fun m ht => (h.2 m ht).trans hm⟩

/-- At fixed constants, combine the uniform local estimates with the descent. -/
theorem integrate {L N : ℕ} (hN : 2701 ≤ N) {ν a b aStar j c Csrc C₀ D : ℝ}
    (hν : 0 < ν) (hj : 0 < j) (hj' : j ≤ 1) (hs : 0 < Csrc) (hd : 0 < D)
    (hC : ((N : ℝ) + 3) * C₀ ≤ D) (hD : cycleScale N Csrc ν ≤ D)
    (stat : ∀ n, 1 ≤ n → Stationary n)
    (βa : ℝ≥0) (ha : OnHistory L a b βa) (hta : flowTime L βa = a)
    (hstart : a < aStar)
    (hpos : ∀ y, OnHistory L a b y → 0 < (y : ℝ) ∧ 0 < flowG L y)
    (hcoeff : ∀ y, OnHistory L a b y → |gRate L y| + |vRate L y| + |uRate L y| +
      |timeDeriv L (flowLambda L) y / flowLambda L y| ≤ C₀ * j)
    (hdata : ∀ y, OnHistory L a b y → aStar ≤ flowTime L y →
      Raw L N y (Csrc * j ^ (-ν)) (Csrc * j ^ c) ∧
      CycleRows L N y (Csrc * j ^ (-ν)) (Csrc * j ^ c) ∧
      AtRank L (N+3) y (Csrc * j ^ c) (Csrc * j ^ c))
    (β : ℝ≥0) (hβ : OnHistory L a b β) (ht : aStar ≤ flowTime L β) :
        let C := total N Csrc D ν
        let S := OnHistory L a b
        let h (x : ℝ) (n : ℕ) [NeZero n] := normalizedPathDeficit L x.toNNReal n
        let hA (x : ℝ) (n : ℕ) [NeZero n] := normalizedMarkedPathDeficit L x.toNNReal n
        let hK (x : ℝ) (n : ℕ) [NeZero n] := normalizedSecondMomentPathDeficit L x.toNNReal n
        let hξ (x : ℝ) (n : ℕ) [NeZero n] := spatialPathDeficitCoeff L x.toNNReal n
        let c₂ (x : ℝ) (r : ℕ) [NeZero r] (i : Fin r) :=
          normalizedCycleSum L x.toNNReal r (markVector [0, i])
        let c₃ (x : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) :=
          normalizedCycleSum L x.toNNReal r (markVector (List.ofFn m))
        let cξ (x : ℝ) (r : ℕ) [NeZero r] := spatialCycleCoeff L x.toNNReal r
        let lam := flowLambda L β
        let θ (r : ℕ) := (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        (∀ (n : ℕ) [NeZero n], n ≤ N + 2 →
          |θ (n + 1)| + |vRate L β| + |uRate L β| ≤ C * j ∧
          ∀ i : Fin n,
            let next := (n : ℝ) + 2
            let splitA := ((i.val : ℝ) + 2) * hA β (n + 1) i.succ +
              ((n : ℝ) - i.val + 1) * hA β (n + 1) i.castSucc
            let e := timeDeriv L (fun x => h x n) β + (n : ℝ) * h β n -
              (next * h β (n + 1) + c₂ β (n + 2) 1)
            let eA := timeDeriv L (fun x => hA x n i) β + ((n : ℝ) + 1) * hA β n i -
              (splitA + c₃ β (n + 2) ![0, 1, i.succ.succ])
            let eK := timeDeriv L (fun x => hK x n) β + ((n : ℝ) + 1) * hK β n -
              (next * hK β (n + 1) + 2 * hA β (n + 1) (Fin.last n) + c₃ β (n + 2) ![0, 1, 1] + h β n)
            let eξ := timeDeriv L (fun x => hξ x n) β + ((n : ℝ) + 1) * hξ β n -
              (next * hξ β (n + 1) + cξ β (n + 2) 1 + 2 * h β n)
            DifferentiableAt ℝ (fun x => h x n) (β : ℝ) ∧
            DifferentiableAt ℝ (fun x => hA x n i) (β : ℝ) ∧
            DifferentiableAt ℝ (fun x => hK x n) (β : ℝ) ∧
            DifferentiableAt ℝ (fun x => hξ x n) (β : ℝ) ∧
            |h β n| + |hA β n i| + |hK β n| + |hξ β n| ≤ Csrc * j ^ (-ν) ∧
            |e| + |eA| + |eK| + |eξ| ≤ Csrc * j ^ c) ∧
        (∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ N + 3 →
          |θ r| + |vRate L β| + |uRate L β| ≤ C * j ∧
          (∀ i : Fin r, i ≠ 0 →
            let split (f g : ℝ) := ((i.val : ℝ) + 1) * f + ((r : ℝ) - i.val + 1) * g
            let e := timeDeriv L (fun x => c₂ x r i) β + ((r : ℝ) - 1) * c₂ β r i -
              split (c₂ β (r + 1) i.succ) (c₂ β (r + 1) i.castSucc)
            let eξ := timeDeriv L (fun x => cξ x r i) β + (r : ℝ) * cξ β r i -
              (split (cξ β (r + 1) i.succ) (cξ β (r + 1) i.castSucc) + 2 * c₂ β r i)
            DifferentiableAt ℝ (fun x => c₂ x r i) (β : ℝ) ∧
            DifferentiableAt ℝ (fun x => cξ x r i) (β : ℝ) ∧
            |c₂ β r i| + |cξ β r i| ≤ Csrc * j ^ (-ν) ∧ |e| + |eξ| ≤ Csrc * j ^ c) ∧
          ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
            let marks := markVector (List.ofFn m)
            let split := ∑ l : Fin r, ∑ V ∈ (Finset.univ.filter (fun z => m z = l)).powerset,
              c₃ β (r + 1) (fun z => if m z < l then (m z).castSucc
                else if l < m z then (m z).succ else if z ∈ V then l.succ else l.castSucc)
            let lower := if Function.Injective m then 0 else
              normalizedCycleSum L β r (fun i => if 0 < marks i then 1 else 0)
            let e := timeDeriv L (fun x => c₃ x r m) β + r * c₃ β r m - (split + lower)
            DifferentiableAt ℝ (fun x => c₃ x r m) (β : ℝ) ∧
            |c₃ β r m| ≤ Csrc * j ^ (-ν) ∧ |e| ≤ Csrc * j ^ c) ∧
        let error := C * j ^ c + C * Real.exp (-(flowTime L β - aStar) / 2) * j ^ (-C)
        (∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ N + 3 →
          (∀ i : Fin r, i ≠ 0 →
            |c₂ β r i - cycleConst r| + |cξ β r i - spatialCycleConst r i.val| ≤ error) ∧
          ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
            let target := if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
            |c₃ β r m - target| ≤ error) ∧
        let _ : NeZero N := ⟨by omega⟩
        let eH (x : ℝ) (n : ℕ) [NeZero n] := h x n - cycleConst (n + 1)
        let eA (x : ℝ) (n : ℕ) [NeZero n] (i : Fin n) := hA x n i - cycleConst (n + 2)
        let eK (x : ℝ) (n : ℕ) [NeZero n] :=
          hK x n - cycleConst (n + 1) - 2 * cycleConst (n + 2)
        let eSpatial (x : ℝ) (n : ℕ) [NeZero n] :=
          hξ x n - (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))
        let QH (n : ℕ) := (N : ℝ) * ((N : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1))
        let QA (n : ℕ) :=
          ((N : ℝ) + 1) * ((N : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2))
        let QK (n : ℕ) := ((N : ℝ) + 1) / ((n : ℝ) + 1)
        ∀ B ≥ (0 : ℝ),
          (∀ β' : ℝ≥0, S β' → aStar ≤ flowTime L β' → flowTime L β' ≤ flowTime L β →
            ∀ i : Fin N,
              max (max |eH β' N| |eA β' N i|) (max |eK β' N| |eSpatial β' N|) ≤ B) →
          ∀ (n : ℕ) [NeZero n], n ≤ N →
            |eH β n| ≤ QH n * B + error ∧
            (∀ i : Fin n, |eA β n i| ≤ QA n * B + error) ∧
            |eK β n| ≤ QK n * B +
              (∑ r ∈ Finset.Ico n N, (2 * QA (r + 1) + QH r) * B) / ((n : ℝ) + 1) + error ∧
            |eSpatial β n| ≤ QK n * B +
              (∑ r ∈ Finset.Ico n N, 2 * QH r * B) / ((n : ℝ) + 1) + error := by
  let _ : NeZero N := ⟨by omega⟩
  have hle := total_le N hs.le hd.le hν.le
  have hrate := fun (r : ℕ) (hr : r ≤ N + 3) =>
    rate_bound hr hj (hC.trans hle) (hcoeff β hβ)
  have hcyc := cycle_transport hν hj hj' hs hD βa ha hta hstart hpos
    (fun y hy hu => (hdata y hy hu).2)
  obtain ⟨hp, hc, _⟩ := hdata β hβ ht
  refine ⟨fun n _ hn => ⟨hrate (n+1) (by omega), hp n hn⟩, ?_, ?_, ?_⟩
  · intro r inst hr hr'
    refine ⟨hrate r hr', ?_⟩
    simpa only [Real.toNNReal_coe] using hc r hr hr'
  · intro r inst hr hr'
    have h := hcyc β hβ ht r hr hr'
    have hmono := err_mono (L := L) (x := β) (a := aStar) (c := c) hj hj' hd.le hle
    exact ⟨fun i hi => (h.1 i hi).trans hmono, fun m hm => (h.2 m hm).trans hmono⟩
  · intro _ _ _ _ _ _ _ _ B hB hbd n inst hn
    exact transfer hν hs hd stat hj hj' ha hta hβ hstart ht hpos
      (fun y hy hu => ⟨(hdata y hy hu).1, hcyc y hy hu⟩) hB hbd n hn

end

end Auxiliary2843

end Z6
