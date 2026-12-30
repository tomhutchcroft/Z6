module

public import Z6.Statements.Susceptibility
import Z6.Bridge.Critical
import PercLib.Models.Planar.KestenBound

/-!
# The supercritical phase

Route: embed `ℤ²` into `ℤ⁶` by padding with zeros. Nearest-neighbour bonds of `ℤ²` are bonds of
the box model with `J = 1 / D_L`, so for `β ≥ D_L log 2` the box model dominates nearest-neighbour
percolation at intensity `log 2`, whose susceptibility is infinite (PercLib, Kesten's bound), and
susceptibility is monotone under embedding and domination.
-/

public section

open scoped NNReal ENNReal

namespace Z6

open PercLib.Percolation.Bond PercLib.Models.Site

/-- The padding embedding `ℤ² ↪ ℤ⁶`. -/
private def padEmb : (Fin 2 → ℤ) ↪ (Fin 6 → ℤ) where
  toFun x j := if h : (j : ℕ) < 2 then x ⟨j, h⟩ else 0
  inj' x y h := by
    funext i
    have := congrFun h ⟨i, by omega⟩
    have hi : (i : ℕ) ≤ 1 := by omega
    simpa [hi] using this

private theorem padEmb_apply (x : Fin 2 → ℤ) (j : Fin 6) :
    padEmb x j = if h : (j : ℕ) < 2 then x ⟨j, h⟩ else 0 := rfl

private theorem interaction_pad {L : ℕ} (hL : 1 ≤ L) {x y : Fin 2 → ℤ}
    (h : (zdGraph 2).Adj x y) :
    interaction L (padEmb y - padEmb x) = (((2 * L + 1) ^ 6 - 1 : ℕ) : ℝ)⁻¹ := by
  rw [zdGraph_adj_iff] at h
  have hle : ∀ i, |y i - x i| ≤ 1 := fun i => by
    rw [← h]
    exact Finset.single_le_sum (f := fun i => |y i - x i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have hne : ∃ i, y i - x i ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at h
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have hcond : padEmb y - padEmb x ≠ 0 ∧ ∀ j, |(padEmb y - padEmb x) j| ≤ (L : ℤ) := by
    refine ⟨?_, fun j => ?_⟩
    · obtain ⟨i, hi⟩ := hne
      intro h0
      have := congrFun h0 ⟨i, by omega⟩
      have hi' : (i : ℕ) ≤ 1 := by omega
      simp only [Pi.sub_apply, padEmb_apply, i.isLt, dite_true, Fin.eta,
        Pi.zero_apply] at this
      exact hi this
    · by_cases hj : (j : ℕ) < 2
      · have := hle ⟨j, hj⟩
        simp only [Pi.sub_apply, padEmb_apply, hj, dite_true]
        exact this.trans hL'
      · simp only [Pi.sub_apply, padEmb_apply, hj, dite_false, sub_self, abs_zero]
        omega
  unfold interaction
  rw [ite_eq_left_iff]
  exact fun h => absurd hcond h

private theorem dom_pad {L : ℕ} (hL : 1 ≤ L) (t β : ℝ≥0)
    (hβ : (((2 * L + 1) ^ 6 - 1 : ℕ) : ℝ≥0) * t ≤ β) :
    ∀ e : Sym2 (Fin 2 → ℤ), ¬ e.IsDiag →
      intensityProfile ((zdGraph 2).edgeSet.indicator 1) t e ≤
        intensityProfile (Bridge.boxKernel L) β (Sym2.map padEmb e) := by
  have hD : (0 : ℝ) < (((2 * L + 1) ^ 6 - 1 : ℕ) : ℝ) := by
    have : 1 < (2 * L + 1) ^ 6 := Nat.one_lt_pow (by norm_num) (by omega)
    exact_mod_cast Nat.sub_pos_of_lt this
  intro e _
  induction e using Sym2.ind with
  | _ x y =>
    rw [← Subtype.coe_le_coe]
    by_cases hadj : (zdGraph 2).Adj x y
    · change 1 - Real.exp (-(t : ℝ) * (((zdGraph 2).edgeSet.indicator
          (1 : Sym2 (Fin 2 → ℤ) → ℝ≥0) s(x, y) : ℝ≥0) : ℝ)) ≤
        1 - Real.exp (-(β : ℝ) * ((Bridge.boxKernel L s(padEmb x, padEmb y) : ℝ≥0) : ℝ))
      rw [Bridge.coe_boxKernel_mk, interaction_pad hL hadj,
        Set.indicator_of_mem ((SimpleGraph.mem_edgeSet _).2 hadj)]
      have hβ' : (((2 * L + 1) ^ 6 - 1 : ℕ) : ℝ) * t ≤ β := by
        have := NNReal.coe_le_coe.2 hβ
        rwa [NNReal.coe_mul, NNReal.coe_natCast] at this
      have h1 : (t : ℝ) ≤ β * (((2 * L + 1) ^ 6 - 1 : ℕ) : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hD]
        linarith
      have h2 : Real.exp (-(β : ℝ) * (((2 * L + 1) ^ 6 - 1 : ℕ) : ℝ)⁻¹) ≤
          Real.exp (-(t : ℝ) * (((1 : Sym2 (Fin 2 → ℤ) → ℝ≥0) s(x, y) : ℝ≥0) : ℝ)) := by
        apply Real.exp_le_exp.2
        simp only [Pi.one_apply, NNReal.coe_one, mul_one]
        linarith
      linarith
    · have hq : (intensityProfile ((zdGraph 2).edgeSet.indicator 1) t s(x, y) : ℝ) = 0 := by
        change 1 - Real.exp (-(t : ℝ) * _) = 0
        rw [Set.indicator_of_notMem (fun h => hadj ((SimpleGraph.mem_edgeSet _).1 h))]
        simp
      rw [hq]
      exact (intensityProfile (Bridge.boxKernel L) β _).2.1

private theorem padEmb_zero : padEmb 0 = 0 := by funext j; simp [padEmb_apply]

/-- For every `L ≥ 1` there is a finite `β₁` such that for every `β ≥ β₁`, `P_β(|K| = ∞) > 0` and
`χ(β) = ∞`. -/
theorem exists_susceptibility_eq_top (L : ℕ) (hL : 1 ≤ L) :
    ∃ β₁ : ℝ≥0, ∀ β : ℝ≥0, β₁ ≤ β →
      0 < percolationMeasure L β {ω | (cluster ω 0).encard = ⊤} ∧ susceptibility L β = ⊤ := by
  set D : ℝ≥0 := (((2 * L + 1) ^ 6 - 1 : ℕ) : ℝ≥0) with hDdef
  have hlog : Real.log 2 < ((Real.log 2).toNNReal + 1 : ℝ≥0) := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ (Real.log_nonneg one_le_two)]
    simp
  refine ⟨D * ((Real.log 2).toNNReal + 1), fun β hβ => ⟨?_, ?_⟩⟩
  · rw [Bridge.percolationMeasure_cluster_encard_eq_top]
    have hdom := dom_pad hL ((Real.log 2).toNNReal + 1) β hβ
    refine lt_of_lt_of_le
      (PercLib.Models.Planar.law_cluster_infinite_indicator_edgeSet_pos_of_log_two_lt hlog 0) ?_
    have := law_cluster_infinite_le_of_embedding (q := intensityProfile
      ((zdGraph 2).edgeSet.indicator 1) ((Real.log 2).toNNReal + 1))
      (q' := intensityProfile (Bridge.boxKernel L) β) padEmb hdom 0
    rwa [padEmb_zero] at this
  · rw [Bridge.susceptibility_eq_chi]
    refine top_unique ?_
    have hβ' : D * (Real.log 2).toNNReal ≤ β :=
      le_trans (mul_le_mul_right (le_self_add) D) hβ
    have h := chi_le_of_embedding (q := intensityProfile ((zdGraph 2).edgeSet.indicator 1)
      (Real.log 2).toNNReal) (q' := intensityProfile (Bridge.boxKernel L) β) padEmb
      (dom_pad hL _ β hβ') 0
    rw [PercLib.Models.Planar.chi_intensityProfile_indicator_edgeSet_log_two_eq_top] at h
    rwa [padEmb_zero] at h

end Z6

end
