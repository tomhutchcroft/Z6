module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Bridge.Critical
import Z6.Bridge.Law
import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint

/-! # Mass, height and moments of the interaction and of convolution powers -/

@[expose] public section

open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

namespace Auxiliary523

/-- The interaction as an `ℝ≥0∞` kernel. -/
noncomputable def JE (L : ℕ) : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (interaction L z)

theorem tsum_JE {L : ℕ} (hL : 1 ≤ L) : ∑' z, JE L z = 1 := by
  unfold JE
  rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
    (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]

theorem JE_le (L : ℕ) (z : Fin 6 → ℤ) : JE L z ≤ ENNReal.ofReal (entryJ L) := by
  unfold JE
  refine ENNReal.ofReal_le_ofReal ?_
  rw [interaction_eq_ite]
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.2 (Nat.cast_nonneg _)

theorem iSup_JE_le (L : ℕ) : (⨆ z, JE L z) ≤ ENNReal.ofReal (entryJ L) := iSup_le (JE_le L)

theorem norm_sq_latticeEuclid (x : Fin 6 → ℤ) :
    ‖latticeEuclid x‖ ^ 2 = ∑ i, ((x i : ℤ) : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [latticeEuclid]

theorem entryQJ_nonneg (L : ℕ) : 0 ≤ entryQJ L := by
  unfold entryQJ
  exact tsum_nonneg fun x => mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
    (Bridge.interaction_nonneg L x)

theorem sq_le_entryQJ {L : ℕ} (hL : 1 ≤ L) : (L : ℝ) ^ 2 ≤ entryQJ L := by
  rw [entryQJ_eq]
  have hpos : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hj : (1 : ℝ) ≤ (2 * L + 1) ^ 6 * entryJ L := by
    unfold entryJ
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul, rangeCount_cast]
    linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  calc (L : ℝ) ^ 2 ≤ 2 * L * (L + 1) * 1 := by nlinarith
    _ ≤ 2 * L * (L + 1) * ((2 * L + 1) ^ 6 * entryJ L) := by gcongr
    _ = _ := by ring

theorem mom_JE {L : ℕ} (hL : 1 ≤ L) : mom 2 (JE L) ≤ ENNReal.ofReal (6 * entryQJ L ^ 2) := by
  set g : (Fin 6 → ℤ) → ℝ := fun x => (∑ i, ((x i : ℤ) : ℝ) ^ 2) * interaction L x with hg
  have hgs : Summable g := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ)))
      fun z hz => ?_
    simp only [hg, Bridge.interaction_eq_zero_of_notMem L z hz, mul_zero]
  have hg0 : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Bridge.interaction_nonneg L x)
  have hpt : ∀ x, wt 2 x * JE L x ≤ ENNReal.ofReal (6 * (L : ℝ) ^ 2 * g x) := by
    intro x
    unfold wt JE
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx : interaction L x = 0
    · simp [hx, hg]
    · have hbox : x ≠ 0 ∧ ∀ i, |x i| ≤ (L : ℤ) := by
        by_contra hcon
        exact hx (by rw [interaction_eq_ite]; simp [hcon])
      have hs : ∑ i, ((x i : ℤ) : ℝ) ^ 2 ≤ 6 * (L : ℝ) ^ 2 := by
        calc ∑ i, ((x i : ℤ) : ℝ) ^ 2 ≤ ∑ _i : Fin 6, (L : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have := hbox.2 i
              have h' : |((x i : ℤ) : ℝ)| ≤ (L : ℝ) := by exact_mod_cast this
              exact sq_le_sq' (by linarith [abs_nonneg ((x i : ℤ) : ℝ), neg_abs_le ((x i : ℤ) : ℝ)])
                (le_trans (le_abs_self _) h')
          _ = 6 * (L : ℝ) ^ 2 := by simp
      have e : ‖latticeEuclid x‖ ^ (2 * 2) = (∑ i, ((x i : ℤ) : ℝ) ^ 2) ^ 2 := by
        rw [← norm_sq_latticeEuclid]; ring
      rw [e, hg]
      have hi := Bridge.interaction_nonneg L x
      have h0 : (0 : ℝ) ≤ ∑ i, ((x i : ℤ) : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith [mul_nonneg h0 hi]
  calc mom 2 (JE L) ≤ ∑' x, ENNReal.ofReal (6 * (L : ℝ) ^ 2 * g x) := tsum_le_tsum hpt
    _ = ENNReal.ofReal (∑' x, 6 * (L : ℝ) ^ 2 * g x) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun x => by have := hg0 x; positivity)
          (hgs.mul_left _)).symm
    _ = ENNReal.ofReal (6 * (L : ℝ) ^ 2 * entryQJ L) := by
        rw [tsum_mul_left]; rfl
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := sq_le_entryQJ hL
        have h0 := entryQJ_nonneg L
        nlinarith

/-- Moments of convolution powers. -/
theorem mom_cp_le (K : (Fin 6 → ℤ) → ℝ≥0∞) (n : ℕ) :
    mom 2 (cp K (n + 1)) ≤ 16 ^ (n + 1) * mom 2 K * (∑' z, K z) ^ n := by
  induction n with
  | zero => simp only [cp_one, zero_add, pow_one, pow_zero, mul_one]; exact le_mul_of_one_le_left (zero_le) (by norm_num)
  | succ n ih =>
    rw [cp_succ]
    refine (mom_conv_le 2 (by norm_num) le_rfl _ _).trans ?_
    rw [tsum_cp]
    calc 8 * (mom 2 K * (∑' z, K z) ^ (n + 1) + (∑' z, K z) * mom 2 (cp K (n + 1))) ≤
          8 * (mom 2 K * (∑' z, K z) ^ (n + 1) + (∑' z, K z) *
            (16 ^ (n + 1) * mom 2 K * (∑' z, K z) ^ n)) := by gcongr
      _ = 8 * (1 + 16 ^ (n + 1)) * (mom 2 K * (∑' z, K z) ^ (n + 1)) := by ring
      _ ≤ 16 ^ (n + 1 + 1) * (mom 2 K * (∑' z, K z) ^ (n + 1)) := by
          gcongr
          have : (8 : ℕ) * (1 + 16 ^ (n + 1)) ≤ 16 ^ (n + 1 + 1) := by
            rw [pow_succ 16 (n + 1)]
            have := Nat.one_le_pow (n + 1) 16 (by norm_num)
            omega
          exact_mod_cast this
      _ = _ := by ring

theorem tsum_twoPoint_ofReal {L : ℕ} {γ : ℝ≥0} (hγ : (γ : ℝ≥0∞) < criticalIntensity L) :
    ∑' z, twoPoint L γ z = ENNReal.ofReal (chiReal L γ) := by
  rw [tsum_twoPoint, chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hγ).ne]

theorem mom_twoPoint {L : ℕ} {γ : ℝ≥0} (hγ : (γ : ℝ≥0∞) < criticalIntensity L)
    (hs : Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z)) :
    mom 2 (twoPoint L γ) = ENNReal.ofReal (chiReal L γ * twoPointMoment L γ 4) := by
  have hχ : 0 < chiReal L γ := chiReal_pos (L := L) (by simpa using hγ)
  have hpt : ∀ z, wt 2 z * twoPoint L γ z =
      ENNReal.ofReal (chiReal L γ * (‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z)) := by
    intro z
    unfold wt
    rw [← ENNReal.ofReal_toReal (twoPoint_ne_top L γ z), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show 2 * 2 = 4 by norm_num]
    have : (twoPoint L γ z).toReal = chiReal L γ * normalizedTwoPoint L γ z := by
      unfold normalizedTwoPoint; field_simp
    rw [this]; ring
  unfold mom twoPointMoment
  simp_rw [hpt]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg hχ.le
    (mul_nonneg (by positivity) (normalizedTwoPoint_nonneg L γ z))) (hs.mul_left _), tsum_mul_left]

theorem ofReal_16_pow (k : ℕ) : (16 : ℝ≥0∞) ^ k = ENNReal.ofReal (16 ^ k) := by
  rw [ENNReal.ofReal_pow (by norm_num)]; norm_num

/-- Mass, height and weighted moment of the convolution of the k-fold power of J with the fourfold power of τ. -/
theorem B_bounds {L : ℕ} (hL : 1 ≤ L) {γ : ℝ≥0} (hγ : (γ : ℝ≥0∞) < criticalIntensity L)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (k : ℕ) (hk : 1 ≤ k) (hχ1 : 1 ≤ chiReal L γ)
    (hm : mom 2 (twoPoint L γ) ≤
      ENNReal.ofReal (C₀ * entryQJ L ^ 2 * chiReal L γ ^ 3))
    (hsup : (⨆ z, (JE L ⋆ᵣ₊ cp (twoPoint L γ) 4) z) ≤
      ENNReal.ofReal (C₀ * entryJ L * chiReal L γ)) :
    (∑' z, (cp (JE L) k ⋆ᵣ₊ cp (twoPoint L γ) 4) z = ENNReal.ofReal (chiReal L γ ^ 4)) ∧
    ((⨆ z, (cp (JE L) k ⋆ᵣ₊ cp (twoPoint L γ) 4) z) ≤
      ENNReal.ofReal (C₀ * entryJ L * chiReal L γ)) ∧
    mom 2 (cp (JE L) k ⋆ᵣ₊ cp (twoPoint L γ) 4) ≤
      ENNReal.ofReal ((8 * (16 ^ k * 6 + 16 ^ 4 * C₀)) * entryQJ L ^ 2 * chiReal L γ ^ 6) := by
  have hJ1 := tsum_JE hL
  have hT1 := tsum_twoPoint_ofReal hγ
  have hχ0 : 0 ≤ chiReal L γ := by linarith
  have hq0 := entryQJ_nonneg L
  have hJk : ∑' z, cp (JE L) k z = 1 := by rw [tsum_cp, hJ1, one_pow]
  have hTm : ∑' z, cp (twoPoint L γ) 4 z = ENNReal.ofReal (chiReal L γ ^ 4) := by
    rw [tsum_cp, hT1, ENNReal.ofReal_pow hχ0]
  refine ⟨by rw [tsum_conv, hJk, hTm, one_mul], ?_, ?_⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hmass : ∑' z, cp (JE L) k' z = 1 := by rw [tsum_cp, hJ1, one_pow]
    have e : cp (JE L) (k' + 1) ⋆ᵣ₊ cp (twoPoint L γ) 4 =
        cp (JE L) k' ⋆ᵣ₊ (JE L ⋆ᵣ₊ cp (twoPoint L γ) 4) := by
      have h := cp_add (JE L) k' 1
      rw [cp_one] at h
      rw [← h, conv_assoc]
    rw [e]
    refine iSup_le fun z => ?_
    refine (iSup_conv_le _ _ z).trans ?_
    rw [hmass, one_mul]
    exact hsup
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine (mom_conv_le 2 (by norm_num) le_rfl _ _).trans ?_
    rw [hJk, hTm, one_mul]
    have hq2 : 0 ≤ entryQJ L ^ 2 := by positivity
    have h1 : mom 2 (cp (JE L) (k' + 1)) ≤ ENNReal.ofReal (16 ^ (k' + 1) * (6 * entryQJ L ^ 2)) := by
      have := mom_cp_le (JE L) k'
      rw [hJ1, one_pow, mul_one, ofReal_16_pow] at this
      refine this.trans ?_
      calc ENNReal.ofReal (16 ^ (k' + 1)) * mom 2 (JE L) ≤
            ENNReal.ofReal (16 ^ (k' + 1)) * ENNReal.ofReal (6 * entryQJ L ^ 2) :=
            mul_le_mul_right (mom_JE hL) _
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
    have h2 : mom 2 (cp (twoPoint L γ) 4) ≤
        ENNReal.ofReal (16 ^ 4 * (C₀ * entryQJ L ^ 2 * chiReal L γ ^ 3) * chiReal L γ ^ 3) := by
      have := mom_cp_le (twoPoint L γ) 3
      rw [hT1, ← ENNReal.ofReal_pow hχ0, ofReal_16_pow] at this
      refine this.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      norm_num
      gcongr
    have h3 : 8 * (mom 2 (cp (JE L) (k' + 1)) * ENNReal.ofReal (chiReal L γ ^ 4) +
        mom 2 (cp (twoPoint L γ) 4)) ≤ ENNReal.ofReal (8 * (16 ^ (k' + 1) * (6 * entryQJ L ^ 2) *
          chiReal L γ ^ 4 + 16 ^ 4 * (C₀ * entryQJ L ^ 2 * chiReal L γ ^ 3) * chiReal L γ ^ 3)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      simp only [ENNReal.ofReal_ofNat]
      gcongr
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    have hp : chiReal L γ ^ 4 ≤ chiReal L γ ^ 6 := pow_le_pow_right₀ hχ1 (by norm_num)
    have e1 : chiReal L γ ^ 3 * chiReal L γ ^ 3 = chiReal L γ ^ 6 := by ring
    have h16 : (0 : ℝ) ≤ 16 ^ (k' + 1) * (6 * entryQJ L ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hp h16]

end Auxiliary523

end Z6

end
