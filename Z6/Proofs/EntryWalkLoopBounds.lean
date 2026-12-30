module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8

/-!
# Walk-series loop bounds

Conditional on the heat-kernel bound for the walk powers, the convolutions `J * U * (U * U)` and
`J * (U * U) * (U * U)` of the walk series `U` are bounded by writing `U` as a power series in the
iterated convolutions of `J` and counting the coefficients of `J^(n+1)`.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

namespace Auxiliary516

/-- Convolution as a series over the first coordinate. -/
private theorem conv_eq_tsum (f g : (Fin 6 → ℤ) → ℝ≥0∞) (x : Fin 6 → ℤ) :
    (f ⋆ᵣ₊ g) x = ∑' y, f y * g (-y + x) := by
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : (Fin 6 → ℤ) ≃ DiscreteConvolution.addFiber x :=
    { toFun := fun y => ⟨(y, -y + x), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab => ab.1.1
      left_inv := fun y => rfl
      right_inv := fun ab => by
        obtain ⟨⟨a, b⟩, hab⟩ := ab
        have h : a + b = x := DiscreteConvolution.mem_addFiber.1 hab
        subst h
        simp }
  exact (e.tsum_eq fun ab => f ab.1.1 * g ab.1.2).symm

private theorem conv_assoc (f g h : (Fin 6 → ℤ) → ℝ≥0∞) (x : Fin 6 → ℤ) :
    ((f ⋆ᵣ₊ g) ⋆ᵣ₊ h) x = (f ⋆ᵣ₊ (g ⋆ᵣ₊ h)) x := by
  simp only [conv_eq_tsum]
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← (Equiv.addLeft y).tsum_eq]
  refine tsum_congr fun w => ?_
  simp only [Equiv.coe_addLeft, neg_add_cancel_left, neg_add_rev, add_assoc, mul_assoc]

private noncomputable def atm : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0

private noncomputable def itp (K : (Fin 6 → ℤ) → ℝ≥0∞) (n : ℕ) : (Fin 6 → ℤ) → ℝ≥0∞ :=
  ((fun f => K ⋆ᵣ₊ f)^[n]) atm

private theorem atm_conv (f : (Fin 6 → ℤ) → ℝ≥0∞) (x : Fin 6 → ℤ) : (atm ⋆ᵣ₊ f) x = f x := by
  rw [conv_eq_tsum, tsum_eq_single 0]
  · simp [atm]
  · intro y hy
    simp [atm, hy]

private theorem itp_succ (K : (Fin 6 → ℤ) → ℝ≥0∞) (n : ℕ) :
    itp K (n + 1) = K ⋆ᵣ₊ itp K n := by
  unfold itp
  rw [Function.iterate_succ_apply']

private theorem itp_add (K : (Fin 6 → ℤ) → ℝ≥0∞) (n m : ℕ) :
    itp K n ⋆ᵣ₊ itp K m = itp K (n + m) := by
  induction n with
  | zero =>
    funext x
    have h0 : itp K 0 = atm := rfl
    rw [h0, atm_conv]
    simp
  | succ n ih =>
    funext x
    rw [itp_succ, conv_assoc, ih, show n + 1 + m = (n + m) + 1 by omega, itp_succ]

/-- A power series in the convolution powers. -/
private noncomputable def Sp (K : (Fin 6 → ℤ) → ℝ≥0∞) (a : ℕ → ℝ≥0∞) : (Fin 6 → ℤ) → ℝ≥0∞ :=
  fun x => ∑' k, a k * itp K k x

private theorem conv_S_left (K : (Fin 6 → ℤ) → ℝ≥0∞) (a : ℕ → ℝ≥0∞)
    (g : (Fin 6 → ℤ) → ℝ≥0∞) (x : Fin 6 → ℤ) :
    (Sp K a ⋆ᵣ₊ g) x = ∑' k, a k * (itp K k ⋆ᵣ₊ g) x := by
  simp only [conv_eq_tsum, Sp]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun k => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => mul_assoc _ _ _

private theorem conv_S_right (K : (Fin 6 → ℤ) → ℝ≥0∞) (b : ℕ → ℝ≥0∞)
    (f : (Fin 6 → ℤ) → ℝ≥0∞) (x : Fin 6 → ℤ) :
    (f ⋆ᵣ₊ Sp K b) x = ∑' m, b m * (f ⋆ᵣ₊ itp K m) x := by
  simp only [conv_eq_tsum, Sp]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun m => ?_
  exact tsum_congr fun y => mul_left_comm _ _ _

/-- The Cauchy product of coefficient sequences. -/
private noncomputable def cau (a b : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2

private theorem S_conv_S (K : (Fin 6 → ℤ) → ℝ≥0∞) (a b : ℕ → ℝ≥0∞) :
    Sp K a ⋆ᵣ₊ Sp K b = Sp K (cau a b) := by
  funext x
  rw [conv_S_left]
  have h1 : ∀ k, (itp K k ⋆ᵣ₊ Sp K b) x = ∑' m, b m * itp K (k + m) x := by
    intro k
    rw [conv_S_right]
    exact tsum_congr fun m => by rw [itp_add]
  simp_rw [h1, ← ENNReal.tsum_mul_left]
  rw [← tsum_prod (f := fun k m => a k * (b m * itp K (k + m) x))]
  have h2 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq
    (fun q : ℕ × ℕ => a q.1 * (b q.2 * itp K (q.1 + q.2) x))
  rw [← h2, tsum_sigma']
  unfold Sp cau
  refine tsum_congr fun n => ?_
  rw [Finset.sum_mul, ← Finset.tsum_subtype]
  refine tsum_congr fun p => ?_
  have hp : p.1.1 + p.1.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
  simp [hp, mul_assoc]

private theorem J_conv_S (K : (Fin 6 → ℤ) → ℝ≥0∞) (c : ℕ → ℝ≥0∞) (x : Fin 6 → ℤ) :
    (K ⋆ᵣ₊ Sp K c) x = ∑' k, c k * itp K (k + 1) x := by
  rw [conv_S_right]
  exact tsum_congr fun k => by rw [itp_succ]

/-- Integer Cauchy product. -/
private def pcN (p q : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, p x.1 * q x.2

private theorem cau_pow (β : ℝ≥0∞) (p q : ℕ → ℕ) (k : ℕ) :
    cau (fun i => β ^ i * (p i : ℝ≥0∞)) (fun j => β ^ j * (q j : ℝ≥0∞)) k =
      β ^ k * (pcN p q k : ℝ≥0∞) := by
  unfold cau pcN
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [← h, pow_add]
  ring

private theorem pcN_le (p q : ℕ → ℕ) (k A B : ℕ) (hp : ∀ i ≤ k, p i ≤ A)
    (hq : ∀ j ≤ k, q j ≤ B) : pcN p q k ≤ (k + 1) * (A * B) := by
  unfold pcN
  have h := Finset.sum_le_card_nsmul (Finset.HasAntidiagonal.antidiagonal k)
    (fun x : ℕ × ℕ => p x.1 * q x.2) (A * B) (fun x hx => by
      have h : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      exact Nat.mul_le_mul (hp _ (by omega)) (hq _ (by omega)))
  simpa using h

private def p1 : ℕ → ℕ := fun _ => 1

private theorem p2_le (k : ℕ) : pcN p1 p1 k ≤ k + 1 := by
  simpa using pcN_le p1 p1 k 1 1 (fun _ _ => le_rfl) (fun _ _ => le_rfl)

private theorem p3_le (k : ℕ) : pcN p1 (pcN p1 p1) k ≤ (k + 1) ^ 2 := by
  have := pcN_le p1 (pcN p1 p1) k 1 (k + 1) (fun _ _ => le_rfl)
    (fun j hj => (p2_le j).trans (by omega))
  nlinarith

private theorem p4_le (k : ℕ) : pcN (pcN p1 p1) (pcN p1 p1) k ≤ (k + 1) ^ 3 := by
  have := pcN_le (pcN p1 p1) (pcN p1 p1) k (k + 1) (k + 1)
    (fun j hj => (p2_le j).trans (by omega)) (fun j hj => (p2_le j).trans (by omega))
  nlinarith

private theorem J_conv_S_le (K : (Fin 6 → ℤ) → ℝ≥0∞) (β : ℝ≥0) (p : ℕ → ℕ) (c : ℝ)
    (hP : ∀ n : ℕ, 1 ≤ n → ∀ x, itp K n x ≤ ENNReal.ofReal (c / (n : ℝ) ^ 3))
    (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hws : Summable w)
    (hw : ∀ k : ℕ, (β : ℝ) ^ k * (p k : ℝ) * (c / ((k : ℝ) + 1) ^ 3) ≤ w k) (x : Fin 6 → ℤ) :
    (K ⋆ᵣ₊ Sp K (fun k => (β : ℝ≥0∞) ^ k * (p k : ℝ≥0∞))) x ≤ ENNReal.ofReal (∑' k, w k) := by
  rw [J_conv_S, ENNReal.ofReal_tsum_of_nonneg hw0 hws]
  refine tsum_le_tsum fun k => ?_
  have h1 := hP (k + 1) (by omega) x
  push_cast at h1
  calc (β : ℝ≥0∞) ^ k * (p k : ℝ≥0∞) * itp K (k + 1) x
      ≤ (β : ℝ≥0∞) ^ k * (p k : ℝ≥0∞) * ENNReal.ofReal (c / ((k : ℝ) + 1) ^ 3) := by gcongr
    _ = ENNReal.ofReal ((β : ℝ) ^ k * (p k : ℝ) * (c / ((k : ℝ) + 1) ^ 3)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow β.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (w k) := ENNReal.ofReal_le_ofReal (hw k)

private theorem sum_inv_succ_le (β : ℝ) (h0 : 0 ≤ β) (h1 : β < 1) :
    Summable (fun k : ℕ => β ^ k / ((k : ℝ) + 1)) ∧
      ∑' k : ℕ, β ^ k / ((k : ℝ) + 1) ≤ 1 + Real.log (1 - β)⁻¹ := by
  have hg : Summable (fun k : ℕ => β ^ k) := summable_geometric_of_lt_one h0 h1
  have hs : Summable (fun k : ℕ => β ^ k / ((k : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) (fun k => by
      calc β ^ k / ((k : ℝ) + 1) ≤ β ^ k / 1 := by gcongr; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
        _ = β ^ k := div_one _) hg
  refine ⟨hs, ?_⟩
  have hl := Real.hasSum_pow_div_log_of_abs_lt_one (x := β) (by rw [abs_lt]; constructor <;> linarith)
  have e : Real.log (1 - β)⁻¹ = ∑' n : ℕ, β ^ (n + 1) / ((n : ℝ) + 1) := by
    rw [Real.log_inv, ← hl.tsum_eq]
  have hs' : Summable (fun n : ℕ => β ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + 1)) :=
    hs.comp_injective (add_left_injective 1)
  have hle : ∑' n : ℕ, β ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + 1) ≤
      ∑' n : ℕ, β ^ (n + 1) / ((n : ℝ) + 1) :=
    Summable.tsum_le_tsum (fun n => by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      have hb : 0 ≤ β ^ (n + 1) := by positivity
      push_cast
      exact div_le_div_of_nonneg_left hb (by positivity) (by linarith)) hs' hl.summable
  rw [hs.tsum_eq_zero_add, e]
  simp only [pow_zero, Nat.cast_zero, zero_add, div_one]
  linarith

end Auxiliary516

open Auxiliary516 in
/-- Conditional form of `entry_walk_loop_bounds`: the heat-kernel input is a premise. It supplies
the sup bounds on the walk powers `J^(n+1)`, used with the coefficient count of the series. -/
theorem entry_walk_loop_bounds_of_inputs
    (h_entry_walk_heat_kernel :
      ∃ C c radius : ℝ, 0 < C ∧ 0 < c ∧ 0 < radius ∧
        ∀ L : ℕ, 1 ≤ L →
          let J := fun z => ENNReal.ofReal (interaction L z)
          let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
          let Jpow (n : ℕ) := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
          let Jhat (θ : UnitAddTorus (Fin 6)) := ∑' z, (interaction L z : ℂ) * mFourier z θ
          let d θ := 1 - (Jhat θ).re
          (∀ n : ℕ, 1 ≤ n → (⨆ z, Jpow n z) ≤
            ENNReal.ofReal (C * entryJ L / (n : ℝ) ^ 3)) ∧
          Integrable (fun θ => ‖Jhat θ‖) volume ∧
          (∫ θ, ‖Jhat θ‖) ≤ C * entryJ L * entryR L ^ 6 ∧
          (∀ θ, torusFreqNorm θ ≤ radius / L →
            c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d θ ∧
            d θ ≤ C * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) ∧
          (∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ d θ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, β < 1 →
      let J := fun z => ENNReal.ofReal (interaction L z)
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let U z := ∑' n : ℕ, (β : ℝ≥0∞) ^ n * (((fun f => J ⋆ᵣ₊ f)^[n]) atom) z
      let U2 := U ⋆ᵣ₊ U
      (⨆ z, (J ⋆ᵣ₊ (U ⋆ᵣ₊ U2)) z) ≤
        ENNReal.ofReal (C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))) ∧
      (⨆ z, (J ⋆ᵣ₊ (U2 ⋆ᵣ₊ U2)) z) ≤
        ENNReal.ofReal (C * entryJ L * (1 - (β : ℝ))⁻¹) := by
  obtain ⟨C, c, radius, hC, -, -, H⟩ := h_entry_walk_heat_kernel
  refine ⟨C, hC, ?_⟩
  intro L hL β hβ J atom U U2
  have hP : ∀ n : ℕ, 1 ≤ n → ∀ x, itp J n x ≤ ENNReal.ofReal (C * entryJ L / (n : ℝ) ^ 3) :=
    fun n hn x => le_trans (le_iSup (fun z => itp J n z) x) ((H L hL).1 n hn)
  have hE : 0 ≤ C * entryJ L := by
    have : 0 ≤ entryJ L := by unfold entryJ; positivity
    positivity
  have hβ0 : (0 : ℝ) ≤ β := β.coe_nonneg
  have hβ1 : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hU : U = Sp J (fun k => (β : ℝ≥0∞) ^ k * (p1 k : ℝ≥0∞)) := by
    funext z
    simp only [U, Sp, itp, p1, Nat.cast_one, mul_one]
    rfl
  have hU2 : U2 = Sp J (fun k => (β : ℝ≥0∞) ^ k * (pcN p1 p1 k : ℝ≥0∞)) := by
    show U ⋆ᵣ₊ U = _
    rw [hU, S_conv_S]
    exact congrArg (Sp J) (funext fun k => cau_pow _ _ _ k)
  have hU3 : U ⋆ᵣ₊ U2 = Sp J (fun k => (β : ℝ≥0∞) ^ k * (pcN p1 (pcN p1 p1) k : ℝ≥0∞)) := by
    rw [hU2, hU, S_conv_S]
    exact congrArg (Sp J) (funext fun k => cau_pow _ _ _ k)
  have hU4 : U2 ⋆ᵣ₊ U2 =
      Sp J (fun k => (β : ℝ≥0∞) ^ k * (pcN (pcN p1 p1) (pcN p1 p1) k : ℝ≥0∞)) := by
    rw [hU2, S_conv_S]
    exact congrArg (Sp J) (funext fun k => cau_pow _ _ _ k)
  have hsum := sum_inv_succ_le β hβ0 hβ1
  have hgeo : Summable (fun k : ℕ => (β : ℝ) ^ k) := summable_geometric_of_lt_one hβ0 hβ1
  constructor
  · rw [hU3]
    refine iSup_le fun x => ?_
    refine (J_conv_S_le J β _ (C * entryJ L) hP (fun k => C * entryJ L * ((β : ℝ) ^ k / ((k : ℝ) + 1)))
      (fun k => by positivity) (hsum.1.mul_left _) (fun k => ?_) x).trans ?_
    · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h3 : (pcN p1 (pcN p1 p1) k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by exact_mod_cast p3_le k
      calc (β : ℝ) ^ k * (pcN p1 (pcN p1 p1) k : ℝ) * (C * entryJ L / ((k : ℝ) + 1) ^ 3)
          ≤ (β : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * (C * entryJ L / ((k : ℝ) + 1) ^ 3) := by gcongr
        _ = C * entryJ L * ((β : ℝ) ^ k / ((k : ℝ) + 1)) := by field_simp
    · rw [tsum_mul_left]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact hsum.2)
  · rw [hU4]
    refine iSup_le fun x => ?_
    refine (J_conv_S_le J β _ (C * entryJ L) hP (fun k => C * entryJ L * (β : ℝ) ^ k)
      (fun k => by positivity) (hgeo.mul_left _) (fun k => ?_) x).trans ?_
    · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h4 : (pcN (pcN p1 p1) (pcN p1 p1) k : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := by
        exact_mod_cast p4_le k
      calc (β : ℝ) ^ k * (pcN (pcN p1 p1) (pcN p1 p1) k : ℝ) *
            (C * entryJ L / ((k : ℝ) + 1) ^ 3)
          ≤ (β : ℝ) ^ k * ((k : ℝ) + 1) ^ 3 * (C * entryJ L / ((k : ℝ) + 1) ^ 3) := by gcongr
        _ = C * entryJ L * (β : ℝ) ^ k := by field_simp
    · rw [tsum_mul_left, tsum_geometric_of_lt_one hβ0 hβ1]

end Z6
