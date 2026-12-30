/-
Parts of this file are adapted, with changes, from:
* lean/Z6/Window/ExplorationScoreProof.lean (perclib_research)
  Author: Yujin H. Kim.
* lean/Z6/Window/StoppedScoreIncrement.lean (perclib_research)
  Author: Yujin H. Kim.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters

/-!
# Variance of the exploration score

The score calculation uses the fact that the spread-out interaction has one nonzero rate. The
derivative identity for bounded transcript observables then converts the second moment to a
one-bond scalar estimate.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private def aux20Run (next : List (Bond × Bool) → Option Bond) (ω : Bond → Bool)
    (m : ℕ) : List (Bond × Bool) :=
  (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, ω e)])^[m] []

private def aux20Disc (r : Fin 6 → ℤ) (T : List (Bond × Bool)) : Set (Fin 6 → ℤ) :=
  insert r {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}

private noncomputable def aux20Score (L : ℕ) (b : ℝ) (T : List (Bond × Bool)) : ℝ :=
  (T.map fun p => if p.2 = true then
      bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
        (1 - Real.exp (-(b * bondRate L p.1)))
    else -bondRate L p.1).sum

private noncomputable def aux20Active (L : ℕ) (p : Bond × Bool) : Bool :=
  decide (bondRate L p.1 ≠ 0)

private noncomputable def aux20Open (L : ℕ) (T : List (Bond × Bool)) : ℕ :=
  T.countP (fun p => p.2 && aux20Active L p)

private noncomputable def aux20Closed (L : ℕ) (T : List (Bond × Bool)) : ℕ :=
  T.countP (fun p => !p.2 && aux20Active L p)

private theorem aux20Rate_cases (L : ℕ) (e : Bond) :
    bondRate L e = 0 ∨ bondRate L e = entryJ L := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change interaction L (y - x) = 0 ∨ interaction L (y - x) = entryJ L
    rw [interaction_eq_ite]
    split_ifs <;> simp

private theorem aux20J_nonneg (L : ℕ) : 0 ≤ entryJ L := by
  unfold entryJ
  positivity

private theorem aux20Run_length (next : List (Bond × Bool) → Option Bond)
    (ω : Bond → Bool) (m : ℕ) : (aux20Run next ω m).length ≤ m := by
  induction m with
  | zero => simp [aux20Run]
  | succ m ih =>
    rw [aux20Run, Function.iterate_succ_apply']
    change ((next (aux20Run next ω m)).elim (aux20Run next ω m)
      fun e => aux20Run next ω m ++ [(e, ω e)]).length ≤ m + 1
    cases h : next (aux20Run next ω m) with
    | none => simpa [h] using ih.trans (Nat.le_succ m)
    | some e => simpa [h] using Nat.succ_le_succ ih

private theorem aux20Disc_finite (r : Fin 6 → ℤ) (T : List (Bond × Bool)) :
    (aux20Disc r T).Finite := by
  induction T with
  | nil => simp [aux20Disc]
  | cons q T ih =>
    have hsub : aux20Disc r (q :: T) ⊆ insert r
        ({v | v ∈ q.1.1} ∪ aux20Disc r T) := by
      intro v hv
      simp only [aux20Disc, Set.mem_insert_iff, Set.mem_ofPred_eq] at hv ⊢
      rcases hv with rfl | ⟨p, hp, hb, he⟩
      · exact Or.inl rfl
      · rcases List.mem_cons.mp hp with hq | ht
        · subst p
          exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr (Or.inr ⟨p, ht, hb, he⟩))
    have hq : ({v | v ∈ q.1.1} : Set (Fin 6 → ℤ)).Finite := by
      rcases q with ⟨⟨e, he⟩, bit⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hset : ({v | v ∈ s(x, y)} : Set (Fin 6 → ℤ)) = insert x {y} := by
          ext v
          simp [Sym2.mem_iff]
        rw [hset]
        exact Set.finite_insert.mpr (Set.finite_singleton y)
    exact (Set.finite_insert.mpr (hq.union ih)).subset hsub

private theorem aux20Disc_append_false (r : Fin 6 → ℤ) (T : List (Bond × Bool))
    (e : Bond) : aux20Disc r (T ++ [(e, false)]) = aux20Disc r T := by
  ext v
  simp [aux20Disc, List.mem_append]

private theorem aux20Disc_append_true (r : Fin 6 → ℤ) (T : List (Bond × Bool))
    (a b : Fin 6 → ℤ) (e : Bond) (he : e.1 = s(a, b))
    (ha : a ∈ aux20Disc r T) :
    aux20Disc r (T ++ [(e, true)]) = insert b (aux20Disc r T) := by
  ext v
  simp only [aux20Disc, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_append,
    List.mem_singleton]
  constructor
  · intro hv
    rcases hv with rfl | ⟨p, hp, hbit, hmem⟩
    · exact Or.inr (Or.inl rfl)
    · rcases hp with hp | hp
      · exact Or.inr (Or.inr ⟨p, hp, hbit, hmem⟩)
      · obtain ⟨rfl, rfl⟩ := hp
        rw [he] at hmem
        rcases (Sym2.mem_iff.mp hmem) with rfl | rfl
        · rcases ha with rfl | htail
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr htail)
        · exact Or.inl rfl
  · intro hv
    rcases hv with rfl | hv
    · exact Or.inr ⟨(e, true), Or.inr rfl, rfl, by rw [he]; simp⟩
    · rcases hv with rfl | ⟨p, hp, hb, hm⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨p, Or.inl hp, hb, hm⟩

private theorem aux20Disc_count (r : Fin 6 → ℤ)
    (next : List (Bond × Bool) → Option Bond)
    (hdisc : ∀ ω m e, next (aux20Run next ω m) = some e →
      ∃ a b, (e : Bond).1 = s(a, b) ∧
        a ∈ aux20Disc r (aux20Run next ω m) ∧ b ∉ aux20Disc r (aux20Run next ω m))
    (ω : Bond → Bool) (m : ℕ) :
    (aux20Disc r (aux20Run next ω m)).ncard =
      1 + (aux20Run next ω m).countP Prod.snd := by
  induction m with
  | zero => simp [aux20Run, aux20Disc]
  | succ m ih =>
    have hrun : aux20Run next ω (m + 1) =
        (next (aux20Run next ω m)).elim (aux20Run next ω m)
          fun e => aux20Run next ω m ++ [(e, ω e)] := by
      rw [aux20Run, Function.iterate_succ_apply']
      rfl
    rw [hrun]
    cases he : next (aux20Run next ω m) with
    | none => simpa [he] using ih
    | some e =>
      obtain ⟨a, b, hab, ha, hb⟩ := hdisc ω m e he
      cases hbit : ω e with
      | false =>
        simpa [he, hbit, aux20Disc_append_false] using ih
      | true =>
        rw [show (Option.some e).elim (aux20Run next ω m)
            (fun e => aux20Run next ω m ++ [(e, ω e)]) =
            aux20Run next ω m ++ [(e, true)] from by simp [hbit]]
        rw [aux20Disc_append_true r _ a b e hab ha,
          Set.ncard_insert_of_notMem hb (aux20Disc_finite r _), ih]
        simp [List.countP_append]
        omega

private noncomputable def aux20G (L : ℕ) (b : ℝ) : ℝ :=
  entryJ L * Real.exp (-(b * entryJ L)) /
    (1 - Real.exp (-(b * entryJ L)))

private theorem aux20Score_formula (L : ℕ) (b : ℝ) (T : List (Bond × Bool)) :
    aux20Score L b T = aux20G L b * aux20Open L T - entryJ L * aux20Closed L T := by
  induction T with
  | nil => simp [aux20Score, aux20Open, aux20Closed]
  | cons q T ih =>
    rcases q with ⟨e, bit⟩
    calc
      aux20Score L b ((e, bit) :: T) =
          (if bit = true then bondRate L e * Real.exp (-(b * bondRate L e)) /
              (1 - Real.exp (-(b * bondRate L e))) else -bondRate L e) +
            aux20Score L b T := rfl
      _ = (if bit = true then bondRate L e * Real.exp (-(b * bondRate L e)) /
              (1 - Real.exp (-(b * bondRate L e))) else -bondRate L e) +
            (aux20G L b * aux20Open L T - entryJ L * aux20Closed L T) := by rw [ih]
      _ = _ := by
        rcases aux20Rate_cases L e with he | he
        · cases bit <;>
            simp [aux20Open, aux20Closed, aux20Active, he]
        · by_cases hj : entryJ L = 0
          · cases bit <;>
              simp [aux20Open, aux20Closed, aux20Active, he, hj]
          · cases bit <;>
              simp [aux20Open, aux20Closed, aux20Active, aux20G, he, hj] <;> ring

private theorem aux20Open_le_count (L : ℕ) (T : List (Bond × Bool)) :
    aux20Open L T ≤ T.countP Prod.snd := by
  induction T with
  | nil => simp [aux20Open]
  | cons q T ih =>
    rcases q with ⟨e, bit⟩
    cases bit
    · simpa [aux20Open] using ih
    · by_cases h : aux20Active L (e, true)
      · simpa [aux20Open, h] using Nat.succ_le_succ ih
      · simpa [aux20Open, h] using ih.trans (Nat.le_succ _)

private theorem aux20Open_le_length (L : ℕ) (T : List (Bond × Bool)) :
    aux20Open L T ≤ T.length :=
  (aux20Open_le_count L T).trans (List.countP_le_length)

private theorem aux20Closed_le_length (L : ℕ) (T : List (Bond × Bool)) :
    aux20Closed L T ≤ T.length := List.countP_le_length

private theorem aux20Open_take_le (L N : ℕ) (T : List (Bond × Bool)) :
    aux20Open L (T.take N) ≤ N :=
  (aux20Open_le_length L (T.take N)).trans (List.length_take_le _ _)

private theorem aux20Closed_take_le (L N : ℕ) (T : List (Bond × Bool)) :
    aux20Closed L (T.take N) ≤ N :=
  (aux20Closed_le_length L (T.take N)).trans (List.length_take_le _ _)

private theorem aux20G_deriv (L : ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (aux20G L)
      (-(entryJ L ^ 2 * Real.exp (-(β * entryJ L)) /
        (1 - Real.exp (-(β * entryJ L))) ^ 2)) β := by
  let j := entryJ L
  by_cases hj : j = 0
  · have hzero : aux20G L = fun _ => 0 := by
      funext b
      simp [aux20G, hj, j]
    simpa [hzero, hj, j] using (hasDerivAt_const β (0 : ℝ))
  · have hjpos : 0 < j := lt_of_le_of_ne (aux20J_nonneg L) (Ne.symm hj)
    have hp : 0 < 1 - Real.exp (-(β * j)) := by
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hβ hjpos)))
    have hexp : HasDerivAt (fun b : ℝ => Real.exp (-(b * j)))
        (Real.exp (-(β * j)) * -j) β := by
      simpa only [id_eq, Pi.neg_apply, one_mul] using
        ((((hasDerivAt_id β).mul_const j).neg).exp)
    have hnum : HasDerivAt (fun b : ℝ => j * Real.exp (-(b * j)))
        (j * (Real.exp (-(β * j)) * -j)) β := hexp.const_mul j
    have hden : HasDerivAt (fun b : ℝ => 1 - Real.exp (-(b * j)))
        (-(Real.exp (-(β * j)) * -j)) β := by
      convert (hasDerivAt_const β (1 : ℝ)).sub hexp using 1; ring
    have h := hnum.div hden hp.ne'
    apply h.congr_deriv
    dsimp [aux20G, j]
    field_simp
    ring

private theorem aux20Velocity_le (L : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    β * entryJ L * Real.exp (-(β * entryJ L / 2)) ≤
      1 - Real.exp (-(β * entryJ L)) := by
  let x : ℝ := β * entryJ L / 2
  have hx : 0 ≤ x := by
    have hj := aux20J_nonneg L
    dsimp [x]
    positivity
  have hh : x ≤ Real.sinh x := Real.self_le_sinh_iff.mpr hx
  have he : (2 * Real.sinh x) * Real.exp (-x) =
      1 - Real.exp (-(β * entryJ L)) := by
    rw [Real.sinh_eq]
    have h₀ : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h₂ : Real.exp (-x) * Real.exp (-x) =
        Real.exp (-(β * entryJ L)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [x]
      ring
    calc
      _ = Real.exp x * Real.exp (-x) - Real.exp (-x) * Real.exp (-x) := by ring
      _ = _ := by rw [h₀, h₂]
  rw [← he]
  have hx' : β * entryJ L = 2 * x := by dsimp [x]; ring
  change β * entryJ L * Real.exp (-x) ≤ _
  rw [hx']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num))
    (Real.exp_pos _).le

private theorem aux20Slope_le (L : ℕ) {β : ℝ} (hβ : 0 < β) :
    entryJ L ^ 2 * Real.exp (-(β * entryJ L)) /
      (1 - Real.exp (-(β * entryJ L))) ^ 2 ≤ β⁻¹ ^ 2 := by
  let j := entryJ L
  by_cases hj : j = 0
  · simp [hj, j, sq_nonneg]
  · have hjpos : 0 < j := lt_of_le_of_ne (aux20J_nonneg L) (Ne.symm hj)
    let q := Real.exp (-(β * j))
    let p := 1 - q
    have hp : 0 < p := by
      dsimp [p, q]
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hβ hjpos)))
    have hq : Real.exp (-(β * j / 2)) ^ 2 = q := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hs := sq_le_sq₀
      (show 0 ≤ β * j * Real.exp (-(β * j / 2)) from by positivity)
      hp.le |>.mpr (aux20Velocity_le L hβ.le)
    rw [mul_pow, mul_pow, hq] at hs
    change j ^ 2 * q / p ^ 2 ≤ β⁻¹ ^ 2
    rw [inv_pow, div_le_iff₀ (pow_pos hp 2)]
    rw [mul_comm ((β ^ 2)⁻¹) (p ^ 2), ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos hβ 2)]
    nlinarith [hs]

private def aux20RunFrom (next : List (Bond × Bool) → Option Bond) (ω : Bond → Bool) :
    ℕ → List (Bond × Bool) → List (Bond × Bool)
  | 0, T => T
  | n + 1, T =>
      (next T).elim T fun e => aux20RunFrom next ω n (T ++ [(e, ω e)])

private theorem aux20RunFrom_eq_iter (next : List (Bond × Bool) → Option Bond)
    (ω : Bond → Bool) (n : ℕ) (T : List (Bond × Bool)) :
    aux20RunFrom next ω n T =
      (fun S : List (Bond × Bool) => (next S).elim S fun e => S ++ [(e, ω e)])^[n] T := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    simp only [aux20RunFrom, Function.iterate_succ_apply]
    cases h : next T with
    | none =>
      simpa [h] using (Function.iterate_fixed (f := fun S : List (Bond × Bool) =>
        (next S).elim S fun e => S ++ [(e, ω e)]) (by simp [h]) n).symm
    | some e => simpa [h] using ih (T ++ [(e, ω e)])

private theorem aux20Integrable_runFrom (L : ℕ) (β : ℝ≥0)
    (next : List (Bond × Bool) → Option Bond)
    (Y : List (Bond × Bool) → ℝ) (n : ℕ) (T : List (Bond × Bool)) :
    Integrable (fun ω => Y (aux20RunFrom next ω n T)) (percolationMeasure L β) := by
  induction n generalizing T with
  | zero => simp [aux20RunFrom]
  | succ n ih =>
    cases he : next T with
    | none => simp [aux20RunFrom, he]
    | some e =>
      let E : Set (Bond → Bool) := {ω | ω e = true}
      have hm : MeasurableSet E := by
        apply measurableSet_of_dependsOn ({e} : Finset Bond)
        intro ω η hagree
        change (ω e = true) ↔ (η e = true)
        rw [hagree e (by simp)]
      have h := Integrable.piecewise hm.nullMeasurableSet
        (ih (T ++ [(e, true)])).integrableOn
        (ih (T ++ [(e, false)])).integrableOn
      convert h using 1
      funext ω
      cases hb : ω e <;> simp [aux20RunFrom, he, E, piecewise, hb]

private theorem aux20Integrable_run (L : ℕ) (β : ℝ≥0)
    (next : List (Bond × Bool) → Option Bond)
    (Y : List (Bond × Bool) → ℝ) (n : ℕ) :
    Integrable (fun ω => Y (aux20Run next ω n)) (percolationMeasure L β) := by
  simpa only [aux20Run, ← aux20RunFrom_eq_iter] using
    aux20Integrable_runFrom L β next Y n []

private noncomputable def aux20A (L N : ℕ) (T : List (Bond × Bool)) : ℝ :=
  (aux20Open L (T.take N) : ℝ)

private noncomputable def aux20C (L N : ℕ) (T : List (Bond × Bool)) : ℝ :=
  (aux20Closed L (T.take N) : ℝ)

private noncomputable def aux20Y (L N : ℕ) (β : ℝ) (T : List (Bond × Bool)) : ℝ :=
  aux20G L β * aux20A L N T - entryJ L * aux20C L N T

private theorem aux20A_bounded (L N : ℕ) :
    ∀ T : List (Bond × Bool), |aux20A L N T| ≤ (N : ℝ) := by
  intro T
  have hnonneg : 0 ≤ aux20A L N T := by unfold aux20A; positivity
  rw [abs_of_nonneg hnonneg]
  unfold aux20A
  exact_mod_cast aux20Open_take_le L N T

private theorem aux20C_bounded (L N : ℕ) :
    ∀ T : List (Bond × Bool), |aux20C L N T| ≤ (N : ℝ) := by
  intro T
  have hnonneg : 0 ≤ aux20C L N T := by unfold aux20C; positivity
  rw [abs_of_nonneg hnonneg]
  unfold aux20C
  exact_mod_cast aux20Closed_take_le L N T

private theorem aux20Y_bounded (L N : ℕ) (β : ℝ) :
    ∃ B : ℝ, ∀ T : List (Bond × Bool), |aux20Y L N β T| ≤ B := by
  refine ⟨(|aux20G L β| + |entryJ L|) * N, ?_⟩
  intro T
  calc
    |aux20Y L N β T| ≤ |aux20G L β * aux20A L N T| +
        |entryJ L * aux20C L N T| := by
          simpa [aux20Y] using abs_sub_le (aux20G L β * aux20A L N T) 0
            (entryJ L * aux20C L N T)
    _ ≤ |aux20G L β| * N + |entryJ L| * N := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (aux20A_bounded L N T) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (aux20C_bounded L N T) (abs_nonneg _))
    _ = _ := by ring

private theorem aux20Y_run_eq_score (L N : ℕ) (β : ℝ)
    (next : List (Bond × Bool) → Option Bond) (ω : Bond → Bool) :
    aux20Y L N β (aux20Run next ω N) = aux20Score L β (aux20Run next ω N) := by
  have hlen := aux20Run_length next ω N
  simp only [aux20Y, aux20A, aux20C, List.take_of_length_le hlen]
  exact (aux20Score_formula L β _).symm

private theorem aux20_calculus (A C g : ℝ → ℝ) (j β a c d : ℝ)
    (hzero : ∀ b : ℝ, 0 < b → g b * A b - j * C b = 0)
    (hA : HasDerivAt A a β) (hC : HasDerivAt C c β)
    (hg : HasDerivAt g d β) (hβ : 0 < β) :
    g β * a - j * c = -d * A β := by
  have h := (hg.mul hA).sub (hC.const_mul j)
  have hev : (fun b : ℝ => g b * A b - j * C b) =ᶠ[𝓝 β]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_gt_nhds hβ] with b hb
    exact hzero b hb
  have hz := h.congr_of_eventuallyEq hev.symm
  have heq := hz.deriv
  simp only [deriv_const] at heq
  linarith

private theorem aux20IntegralY (L N : ℕ)
    (next : List (Bond × Bool) → Option Bond) (β b : ℝ) :
    (∫ ω, aux20Y L N β (aux20Run next ω N) ∂percolationMeasure L b.toNNReal) =
      aux20G L β *
        (∫ ω, aux20A L N (aux20Run next ω N) ∂percolationMeasure L b.toNNReal) -
      entryJ L *
        (∫ ω, aux20C L N (aux20Run next ω N) ∂percolationMeasure L b.toNNReal) := by
  have hA := aux20Integrable_run L b.toNNReal next (aux20A L N) N
  have hC := aux20Integrable_run L b.toNNReal next (aux20C L N) N
  simp only [aux20Y]
  rw [integral_sub (hA.const_mul _) (hC.const_mul _),
    integral_const_mul, integral_const_mul]

theorem exploration_score_variance_of_inputs
    (h_exploration_score_derivative :
      ∀ (L : ℕ) (r : Fin 6 → ℤ)
        (next : List (Bond × Bool) → Option Bond) (N : ℕ)
        (Y : List (Bond × Bool) → ℝ),
        let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
          (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, ω e)])^[m] []
        let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
          insert r {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
        let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
          (T.map fun p => if p.2 = true then
              bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
                (1 - Real.exp (-(b * bondRate L p.1)))
            else -bondRate L p.1).sum
        (∀ ω, next (run ω N) = none) →
        (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
        (∀ ω m e, next (run ω m) = some e →
          ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
        (∃ C, ∀ T, |Y T| ≤ C) →
        ∀ β : ℝ, 0 < β →
          HasDerivAt (fun b : ℝ => ∫ ω, Y (run ω N) ∂percolationMeasure L b.toNNReal)
            (∫ ω, Y (run ω N) * score β (run ω N)
              ∂percolationMeasure L β.toNNReal) β ∧
          ∫ ω, score β (run ω N) ∂percolationMeasure L β.toNNReal = 0)
    (L : ℕ) (r : Fin 6 → ℤ)
    (next : List (Bond × Bool) → Option Bond) (N : ℕ) :
    let run : (Bond → Bool) → ℕ → List (Bond × Bool) := fun ω m =>
      (fun T : List (Bond × Bool) => (next T).elim T fun e => T ++ [(e, ω e)])^[m] []
    let disc : List (Bond × Bool) → Set (Fin 6 → ℤ) := fun T =>
      insert r {v | ∃ p ∈ T, p.2 = true ∧ v ∈ p.1.1}
    let score : ℝ → List (Bond × Bool) → ℝ := fun b T =>
      (T.map fun p => if p.2 = true then
          bondRate L p.1 * Real.exp (-(b * bondRate L p.1)) /
            (1 - Real.exp (-(b * bondRate L p.1)))
        else -bondRate L p.1).sum
    (∀ ω, next (run ω N) = none) →
    (∀ ω m e, next (run ω m) = some e → e ∉ (run ω m).map Prod.fst) →
    (∀ ω m e, next (run ω m) = some e →
      ∃ a b, (e : Bond).1 = s(a, b) ∧ a ∈ disc (run ω m) ∧ b ∉ disc (run ω m)) →
    ∀ β : ℝ, 0 < β →
      ∫ ω, score β (run ω N) ^ 2 ∂percolationMeasure L β.toNNReal ≤
        β⁻¹ ^ 2 * ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1)
          ∂percolationMeasure L β.toNNReal := by
  intro run disc score hstop hfresh hdisc β hβ
  let A : ℝ → ℝ := fun b =>
    ∫ ω, aux20A L N (aux20Run next ω N) ∂percolationMeasure L b.toNNReal
  let C : ℝ → ℝ := fun b =>
    ∫ ω, aux20C L N (aux20Run next ω N) ∂percolationMeasure L b.toNNReal
  let a : ℝ := ∫ ω, aux20A L N (aux20Run next ω N) *
    aux20Score L β (aux20Run next ω N) ∂percolationMeasure L β.toNNReal
  let c : ℝ := ∫ ω, aux20C L N (aux20Run next ω N) *
    aux20Score L β (aux20Run next ω N) ∂percolationMeasure L β.toNNReal
  have hA : HasDerivAt A a β := by
    simpa only [A, a, aux20Run, aux20Score] using
      (h_exploration_score_derivative L r next N (aux20A L N)
        hstop hfresh hdisc ⟨N, aux20A_bounded L N⟩ β hβ).1
  have hC : HasDerivAt C c β := by
    simpa only [C, c, aux20Run, aux20Score] using
      (h_exploration_score_derivative L r next N (aux20C L N)
        hstop hfresh hdisc ⟨N, aux20C_bounded L N⟩ β hβ).1
  have hzero (b : ℝ) (hb : 0 < b) :
      aux20G L b * A b - entryJ L * C b = 0 := by
    have hz := (h_exploration_score_derivative L r next N (fun _ => 0)
      hstop hfresh hdisc ⟨0, by simp⟩ b hb).2
    rw [← aux20IntegralY L N next b b]
    simp_rw [aux20Y_run_eq_score]
    simpa only [aux20Run, aux20Score] using hz
  let d : ℝ := -(entryJ L ^ 2 * Real.exp (-(β * entryJ L)) /
    (1 - Real.exp (-(β * entryJ L))) ^ 2)
  have hcalc : aux20G L β * a - entryJ L * c = -d * A β :=
    aux20_calculus A C (aux20G L) (entryJ L) β a c d hzero hA hC
      (aux20G_deriv L hβ) hβ
  have hY : HasDerivAt
      (fun b : ℝ => ∫ ω, aux20Y L N β (aux20Run next ω N)
        ∂percolationMeasure L b.toNNReal)
      (∫ ω, aux20Score L β (aux20Run next ω N) ^ 2
        ∂percolationMeasure L β.toNNReal) β := by
    have hy := (h_exploration_score_derivative L r next N (aux20Y L N β)
      hstop hfresh hdisc (aux20Y_bounded L N β) β hβ).1
    convert hy using 1
    · rfl
    · congr 1
      funext ω
      change aux20Score L β (aux20Run next ω N) ^ 2 =
        aux20Y L N β (aux20Run next ω N) * aux20Score L β (aux20Run next ω N)
      rw [aux20Y_run_eq_score]
      ring
  have hcombo : HasDerivAt (fun b => aux20G L β * A b - entryJ L * C b)
      (aux20G L β * a - entryJ L * c) β := by
    convert ((hA.const_mul (aux20G L β)).sub (hC.const_mul (entryJ L))) using 1
  have hYeq : (fun b : ℝ => ∫ ω, aux20Y L N β (aux20Run next ω N)
        ∂percolationMeasure L b.toNNReal) =
      fun b => aux20G L β * A b - entryJ L * C b := by
    funext b
    exact aux20IntegralY L N next β b
  have hmoment :
      (∫ ω, aux20Score L β (aux20Run next ω N) ^ 2
        ∂percolationMeasure L β.toNNReal) = -d * A β := by
    rw [hYeq] at hY
    exact (hY.unique hcombo).trans hcalc
  have hA_nonneg : 0 ≤ A β := by
    dsimp [A]
    apply integral_nonneg
    intro ω
    unfold aux20A
    positivity
  have hA_count : A β ≤
      ∫ ω, ((aux20Run next ω N).countP Prod.snd : ℝ)
        ∂percolationMeasure L β.toNNReal := by
    dsimp [A]
    apply integral_mono
      (aux20Integrable_run L β.toNNReal next (aux20A L N) N)
      (aux20Integrable_run L β.toNNReal next
        (fun T => (T.countP Prod.snd : ℝ)) N)
    intro ω
    have hlen := aux20Run_length next ω N
    dsimp [aux20A]
    rw [List.take_of_length_le hlen]
    exact_mod_cast aux20Open_le_count L (aux20Run next ω N)
  have hslope := aux20Slope_le L hβ
  have hcoeff : 0 ≤ β⁻¹ ^ 2 := sq_nonneg _
  calc
    (∫ ω, score β (run ω N) ^ 2 ∂percolationMeasure L β.toNNReal) =
        -d * A β := by simpa only [aux20Run, aux20Score] using hmoment
    _ ≤ β⁻¹ ^ 2 * A β := by
      apply mul_le_mul_of_nonneg_right _ hA_nonneg
      simpa only [d, neg_neg] using hslope
    _ ≤ β⁻¹ ^ 2 *
        (∫ ω, ((aux20Run next ω N).countP Prod.snd : ℝ)
          ∂percolationMeasure L β.toNNReal) :=
      mul_le_mul_of_nonneg_left hA_count hcoeff
    _ = β⁻¹ ^ 2 * ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1)
          ∂percolationMeasure L β.toNNReal := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ω
      have hcount := aux20Disc_count r next (by
        intro η m e he
        simpa only [aux20Run, aux20Disc] using hdisc η m e he) ω N
      have hreal : ((aux20Disc r (aux20Run next ω N)).ncard : ℝ) - 1 =
          ((aux20Run next ω N).countP Prod.snd : ℝ) := by
        rw [hcount]
        push_cast
        ring
      simpa only [aux20Run, aux20Disc] using hreal.symm

end Z6

end
