module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Foundations.TwoPoint
import Z6.Bridge.Law
import PercLib.Percolation.Bond.ConvolutionBound

/-!
# Path domination of the two-point function by the walk Green function

Summing the pointwise bound over sites gives the susceptibility bound.
-/

@[expose] public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

namespace Auxiliary485

open PercLib.Percolation.Bond

/-- The kernel `J` as an extended nonnegative function. -/
noncomputable def Jk (L : ℕ) : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (interaction L z)

noncomputable def atomk : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0

noncomputable def itk (L : ℕ) (n : ℕ) : (Fin 6 → ℤ) → ℝ≥0∞ :=
  ((fun f => Jk L ⋆ᵣ₊ f)^[n]) atomk

/-- The first-coordinate parametrisation of the additive convolution fibre. -/
theorem conv_eq_tsum (f g : (Fin 6 → ℤ) → ℝ≥0∞) (x : Fin 6 → ℤ) :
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

theorem itk_succ (L n : ℕ) (d : Fin 6 → ℤ) :
    itk L (n + 1) d = ∑' u, Jk L u * itk L n (-u + d) := by
  unfold itk
  rw [Function.iterate_succ_apply']
  exact conv_eq_tsum _ _ _

theorem tsum_Jk_le_one (L : ℕ) : ∑' z, Jk L z ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have : ∀ z, Jk 0 z = 0 := by
      intro z
      simp only [Jk, interaction]
      split_ifs with h
      · exfalso
        apply h.1
        funext i
        have := h.2 i
        simp only [Nat.cast_zero] at this
        simpa using this
      · simp
    simp [this]
  · have hs : ∑' z, PercLib.Analysis.boxStep 6 L z = 1 := PercLib.Analysis.tsum_boxStep (by norm_num) hL
    have hsum : Summable fun z => PercLib.Analysis.boxStep 6 L z := by
      by_contra h
      rw [tsum_eq_zero_of_not_summable h] at hs
      exact zero_ne_one hs
    have : Jk L = fun z => ENNReal.ofReal (PercLib.Analysis.boxStep 6 L z) := by
      funext z
      simp only [Jk, Bridge.interaction_eq_boxStep]
    rw [this, ← ENNReal.ofReal_tsum_of_nonneg (fun z => PercLib.Analysis.boxStep_nonneg 6 L z) hsum,
      hs]
    simp

theorem tsum_itk_le_one (L n : ℕ) : ∑' x, itk L n x ≤ 1 := by
  induction n with
  | zero =>
    simp only [itk, Function.iterate_zero, id_eq, atomk]
    rw [tsum_ite_eq]
  | succ n ih =>
    simp_rw [itk_succ]
    rw [tsum_comm]
    have : ∀ u, ∑' x, Jk L u * itk L n (-u + x) = Jk L u * ∑' x, itk L n x := by
      intro u
      rw [ENNReal.tsum_mul_left]
      congr 1
      exact (Equiv.addLeft (-u)).tsum_eq (itk L n)
    simp_rw [this]
    rw [ENNReal.tsum_mul_right]
    calc (∑' u, Jk L u) * ∑' x, itk L n x ≤ 1 * 1 := by
          gcongr
          exact tsum_Jk_le_one L
      _ = 1 := one_mul 1

/-- The bond kernel of the dominating walk. -/
noncomputable def bk (L : ℕ) (β : ℝ≥0) (v w : Fin 6 → ℤ) : ℝ≥0∞ := (β : ℝ≥0∞) * Jk L (w - v)

open Classical in
/-- Walk weights from `z` ending at `y`. -/
noncomputable def Fk (L : ℕ) (β : ℝ≥0) (n : ℕ) (z y : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' p : Fin n → (Fin 6 → ℤ),
    if (List.ofFn p).getLastD z = y then walkWeight (bk L β) z p else 0

theorem Fk_le (L : ℕ) (β : ℝ≥0) (n : ℕ) :
    ∀ z y, Fk L β n z y ≤ (β : ℝ≥0∞) ^ n * itk L n (y - z) := by
  classical
  induction n with
  | zero =>
    intro z y
    simp only [Fk, itk, Function.iterate_zero, id_eq, atomk, pow_zero, one_mul]
    by_cases hzy : z = y
    · simp [hzy]
    · have : y - z ≠ 0 := fun h' => hzy (sub_eq_zero.1 h').symm
      simp [hzy, this]
  | succ n ih =>
    intro z y
    have h := tsum_walkWeight_end_succ (bk L β) n z y
    have h' : Fk L β (n + 1) z y = ∑' w, bk L β z w * Fk L β n w y := by
      unfold Fk
      convert h
    rw [h', itk_succ, ← ENNReal.tsum_mul_left]
    rw [← (Equiv.addLeft z).tsum_eq]
    refine tsum_le_tsum fun u => ?_
    calc bk L β z (z + u) * Fk L β n (z + u) y
        ≤ (β * Jk L u) * ((β : ℝ≥0∞) ^ n * itk L n (y - (z + u))) := by
          unfold bk
          simp only [add_sub_cancel_left]
          gcongr
          exact ih _ _
      _ = (β : ℝ≥0∞) ^ (n + 1) * (Jk L u * itk L n (-u + (y - z))) := by
          have : y - (z + u) = -u + (y - z) := by abel
          rw [this, pow_succ]
          ring

theorem bq_le (L : ℕ) (β : ℝ≥0) (v w : Fin 6 → ℤ) :
    offDiagonal (fun v w : Fin 6 → ℤ => (unitInterval.toNNReal
      (intensityProfile (Bridge.boxKernel L) β s(v, w)) : ℝ≥0∞)) v w ≤ bk L β v w := by
  classical
  rw [offDiagonal_apply]
  split_ifs with h
  · exact zero_le
  · have hq : ((unitInterval.toNNReal
        (intensityProfile (Bridge.boxKernel L) β s(v, w)) : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (1 - Real.exp (-(β : ℝ) * (interaction L (w - v)))) := by
      rw [ENNReal.ofReal, unitInterval.toNNReal]
      congr 1
      simp only [intensityProfile, Bridge.coe_boxKernel_mk]
      rw [Real.toNNReal_of_nonneg (by
        have := (intensityProfile (Bridge.boxKernel L) β s(v, w)).2.1
        simpa [intensityProfile, Bridge.coe_boxKernel_mk] using this)]
      rfl
    rw [hq, bk, Jk, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul β.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.one_sub_le_exp_neg ((β : ℝ) * interaction L (w - v))
    rw [neg_mul]
    linarith

/-- Path domination, pointwise, with the helper kernels. -/
theorem twoPoint_le_tsum_itk (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) :
    twoPoint L β x ≤ ∑' n : ℕ, (β : ℝ≥0∞) ^ n * itk L n x := by
  classical
  set q := intensityProfile (Bridge.boxKernel L) β with hq
  have hm : MeasurableSet {η : Bond → Bool | x ∈ Z6.cluster η 0} :=
    (Bridge.measurable_cluster 0) (measurableSet_mem x)
  have htau : twoPoint L β x = tau q 0 x := by
    unfold twoPoint
    rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig hm]
    unfold PercLib.Percolation.Bond.tau
    congr 1
    ext η
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, PercLib.Percolation.Bond.conn]
    rw [Bridge.cluster_toBondConfig]
    rfl
  rw [htau]
  calc tau q 0 x
      ≤ ∑' p : (⊤ : SimpleGraph (Fin 6 → ℤ)).Path 0 x,
          ∏ e ∈ p.1.edges.toFinset, (unitInterval.toNNReal (q e) : ℝ≥0∞) :=
        by convert tau_le_tsum_paths q 0 x
    _ = ∑' p : (⊤ : SimpleGraph (Fin 6 → ℤ)).Path 0 x, walkWeight (offDiagonal
          (fun v w : Fin 6 → ℤ => (unitInterval.toNNReal (q s(v, w)) : ℝ≥0∞)))
          0 p.1.support.tail.get := by
        refine tsum_congr fun p => ?_
        convert path_prod_eq_weight q p
    _ ≤ ∑' p : (⊤ : SimpleGraph (Fin 6 → ℤ)).Path 0 x,
          walkWeight (bk L β) 0 p.1.support.tail.get :=
        tsum_le_tsum fun p => Finset.prod_le_prod fun i _ => bq_le L β _ _
    _ ≤ ∑' n, Fk L β n 0 x := by
        refine (tsum_path_weight_le (bk L β) 0 x).trans_eq (tsum_congr fun n => ?_)
        unfold Fk
        convert rfl
    _ ≤ ∑' n : ℕ, (β : ℝ≥0∞) ^ n * itk L n x :=
        tsum_le_tsum fun n => by simpa using Fk_le L β n 0 x

end Auxiliary485

/-- The pointwise bound also gives the susceptibility bound. -/
theorem entry_walk_path_domination (L : ℕ) (β : ℝ≥0) (hβ : β < 1) :
    let J := fun z => ENNReal.ofReal (interaction L z)
    let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let U z := ∑' n : ℕ, (β : ℝ≥0∞) ^ n * (((fun f => J ⋆ᵣ₊ f)^[n]) atom) z
    (∀ z, twoPoint L β z ≤ U z) ∧
      susceptibility L β ≤ ENNReal.ofReal ((1 - (β : ℝ))⁻¹) ∧ susceptibility L β < ⊤ := by
  intro J atom U
  have hU : ∀ z, U z = ∑' n : ℕ, (β : ℝ≥0∞) ^ n * Auxiliary485.itk L n z := fun z => rfl
  have h1 : ∀ z, twoPoint L β z ≤ U z := fun z => by
    rw [hU]; exact Auxiliary485.twoPoint_le_tsum_itk L β z
  have hgeo : (1 - (β : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((1 - (β : ℝ))⁻¹) := by
    have hpos : (0 : ℝ) < 1 - (β : ℝ) := by
      have : (β : ℝ) < 1 := by exact_mod_cast hβ
      linarith
    rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_sub 1 β.coe_nonneg]
    simp
  have h2 : susceptibility L β ≤ ENNReal.ofReal ((1 - (β : ℝ))⁻¹) := by
    rw [← tsum_twoPoint, ← hgeo, ← ENNReal.tsum_geometric]
    calc ∑' x, twoPoint L β x ≤ ∑' x, ∑' n : ℕ, (β : ℝ≥0∞) ^ n * Auxiliary485.itk L n x :=
          tsum_le_tsum fun x => Auxiliary485.twoPoint_le_tsum_itk L β x
      _ = ∑' n : ℕ, (β : ℝ≥0∞) ^ n * ∑' x, Auxiliary485.itk L n x := by
          rw [tsum_comm]
          exact tsum_congr fun n => ENNReal.tsum_mul_left
      _ ≤ ∑' n : ℕ, (β : ℝ≥0∞) ^ n := by
          refine tsum_le_tsum fun n => ?_
          calc (β : ℝ≥0∞) ^ n * ∑' x, Auxiliary485.itk L n x ≤ (β : ℝ≥0∞) ^ n * 1 := by
                gcongr
                exact Auxiliary485.tsum_itk_le_one L n
            _ = _ := mul_one _
  exact ⟨h1, h2, h2.trans_lt ENNReal.ofReal_lt_top⟩

end Z6
