module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.External.Prokhorov
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Statements.IsISELaw
import Z6.Proofs.ClusterSizeBandIntensityDerivativeBoundAux
import Z6.Model.Monotonicity

/-!
# Cluster size band: intensity derivative bound

The helper lemmas live in `Z6.Proofs.ClusterSizeBandIntensityDerivativeBoundAux`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary797

/-- Conditional form of the score bound for cluster-size band tests below criticality: the exploration
score and the critical truncated-cluster bounds are the two input hypotheses. -/
theorem cluster_size_band_intensity_derivative_bound_of_inputs
    (h_exploration_score : ∀ (L : ℕ) (_hL : 1 ≤ L),
    (∀ (r : Fin 6 → ℤ) (next : List (Bond × Bool) → Option Bond) (N : ℕ)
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
          (∫ ω, Y (run ω N) * score β (run ω N) ∂percolationMeasure L β.toNNReal) β ∧
        ∫ ω, score β (run ω N) ∂percolationMeasure L β.toNNReal = 0 ∧
        ∫ ω, score β (run ω N) ^ 2 ∂percolationMeasure L β.toNNReal ≤
          β⁻¹ ^ 2 *
            ∫ ω, (((disc (run ω N)).ncard : ℝ) - 1) ∂percolationMeasure L β.toNNReal) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → (β : ℝ) ≤ flowB L β)
    (h_critical_truncated_cluster_mean_and_tail_upper_bounds :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ C > (0 : ℝ), ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m ≥ m₀,
        let ell := (Real.log m / 2) ^ (2 / 7 : ℝ)
        (∫ ω, ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
            ∂percolationMeasure L βc) ≤ C * Real.sqrt m * ell ∧
        percolationMeasure L βc {ω | (m : ℕ∞) ≤ (cluster ω 0).encard} ≤
          ENNReal.ofReal (C * ell / Real.sqrt m)) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
      ∀ (s A : ℝ), 0 < s → s < A →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < βc ∧ ∃ C > (0 : ℝ), ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∀ β : ℝ≥0, (β : ℝ) ∈ Set.Icc ((βc : ℝ) - ρ) βc →
      ∀ F : Finset (Fin 6 → ℤ) → ℝ, (∀ S, |F S| ≤ 1) →
        let m := ⌊A * n⌋₊ + 1
        let X := fun ω : Bond → Bool => ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
        let test := fun ω : Bond → Bool =>
          finLift (fun S => if s * n ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ A * n then F S else 0)
            (cluster ω 0)
        let mean := fun b : ℝ => ∫ ω, test ω ∂percolationMeasure L b.toNNReal
        let tail := percolationMeasure L β {ω | ((⌈s * n⌉₊ : ℕ) : ℕ∞) ≤ (cluster ω 0).encard}
        let rhs := (β : ℝ)⁻¹ * Real.sqrt (tail.toReal * ∫ ω, X ω ∂percolationMeasure L β)
        Integrable test (percolationMeasure L β) ∧ DifferentiableAt ℝ mean (β : ℝ) ∧
          |deriv mean (β : ℝ)| ≤ rhs ∧ rhs ≤ C * (Real.log n / 2) ^ (2 / 7 : ℝ) := by
  obtain ⟨L₁, hL₁⟩ := h_critical_truncated_cluster_mean_and_tail_upper_bounds
  refine ⟨max L₁ 1, fun L hL βc hβc hβpos s A hs hsA => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨βc', hc', _, C₁, hC₁, m₀, hm₀, hbd⟩ := hL₁ L (le_trans (le_max_left _ _) hL)
  have hβeq : βc' = βc := ENNReal.coe_inj.1 (hc'.symm.trans hβc)
  subst hβeq
  have hβpos' : (0 : ℝ) < βc' := by exact_mod_cast hβpos
  set Q : ℝ := (A + 1) / s with hQdef
  have hQ : 0 ≤ Q := div_nonneg (by linarith) hs.le
  refine ⟨(βc' : ℝ) / 2, by positivity, by linarith, 4 * C₁ * (Q + 1) / βc', by positivity,
    max (max 2 m₀) (max ⌈(m₀ : ℝ) / s⌉₊ ⌈A + 1⌉₊), le_trans (le_max_left _ _)
      (le_max_left _ _), ?_⟩
  intro n hn β hβ F hF m X test mean tail rhs
  have hn' : max (max 2 m₀) (max ⌈(m₀ : ℝ) / s⌉₊ ⌈A + 1⌉₊) ≤ n := hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn'
  have hnA : A + 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn'))
  have hnms : (m₀ : ℝ) / s ≤ n := (Nat.le_ceil _).trans (by
    exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn'))
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hm₀R : (2 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hsn0 : 0 ≤ s * n := by positivity
  have hk1 : s * n ≤ (⌈s * n⌉₊ : ℝ) := Nat.le_ceil _
  have hk2 : (⌈s * n⌉₊ : ℝ) < s * n + 1 := Nat.ceil_lt_add_one hsn0
  have hmgt : A * n < (m : ℝ) := by
    have := Nat.lt_floor_add_one (A * n)
    exact_mod_cast this
  have hmle : (m : ℝ) ≤ A * n + 1 := by
    have := Nat.floor_le (show 0 ≤ A * n by nlinarith)
    have h2 : (m : ℝ) = (⌊A * n⌋₊ : ℝ) + 1 := by simp [m]
    linarith
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hm₀k : m₀ ≤ ⌈s * n⌉₊ := by
    have : (m₀ : ℝ) ≤ s * n := by
      have := (div_le_iff₀ hs).1 hnms
      linarith
    exact_mod_cast this.trans hk1
  have hkm : ⌈s * n⌉₊ ≤ m := by
    refine Nat.ceil_le.2 (le_of_lt ?_)
    have : s * (n : ℝ) < A * n := by nlinarith
    linarith
  let G : Finset (Fin 6 → ℤ) → ℝ := fun S =>
    if s * n ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ A * n then F S else 0
  have hG : ∀ S, |G S| ≤ 1 := fun S => by
    simp only [G]
    split_ifs
    · exact hF S
    · simp
  have hG0 : ∀ S : Finset (Fin 6 → ℤ), m ≤ S.card → G S = 0 := by
    intro S hS
    simp only [G]
    split_ifs with h
    · exfalso
      have : (m : ℝ) ≤ S.card := by exact_mod_cast hS
      linarith [h.2]
    · rfl
  have hGk : ∀ S : Finset (Fin 6 → ℤ), G S ≠ 0 → ⌈s * n⌉₊ ≤ S.card := by
    intro S hne
    simp only [G] at hne
    split_ifs at hne with h
    · exact Nat.ceil_le.2 h.1
    · exact absurd rfl hne
  have hsc := score_inst hL1 m hm1 G hG (h_exploration_score L hL1).1
  have hβ1 := hβ.1
  have hβ2 := hβ.2
  have hβpos2 : 0 < (β : ℝ) := by linarith
  have core := band_core hL1 hm1 hG hG0 hGk hsc β hβpos2
  refine ⟨core.1, core.2.1, core.2.2, ?_⟩
  have hβle : β ≤ βc' := NNReal.coe_le_coe.1 hβ2
  obtain ⟨hE, -⟩ := hbd m (hm₀k.trans hkm)
  obtain ⟨-, hT⟩ := hbd ⌈s * n⌉₊ hm₀k
  have hkR : (2 : ℝ) ≤ (⌈s * n⌉₊ : ℝ) := le_trans hm₀R (by exact_mod_cast hm₀k)
  have hmR : (2 : ℝ) ≤ (m : ℝ) := le_trans hm₀R (by exact_mod_cast hm₀k.trans hkm)
  have hnn : (A + 1) * n ≤ (n : ℝ) ^ 2 := by nlinarith
  have ht : tail.toReal ≤ C₁ * ell (⌈s * n⌉₊ : ℝ) / Real.sqrt (⌈s * n⌉₊ : ℝ) := by
    refine ENNReal.toReal_le_of_le_ofReal (by
      have := ell_nonneg (show (1 : ℝ) ≤ (⌈s * n⌉₊ : ℝ) by linarith)
      positivity) ?_
    exact (percolationMeasure_tail_mono L hβle _).trans hT
  have he : (∫ ω, X ω ∂percolationMeasure L β) ≤ C₁ * Real.sqrt (m : ℝ) * ell (m : ℝ) :=
    (integral_Xf_mono L m hβle).trans hE
  have he0 : 0 ≤ ∫ ω, X ω ∂percolationMeasure L β :=
    integral_nonneg fun ω => Xf_nonneg m ω
  exact final_bound hC₁ hQ hβpos' (by linarith) (by linarith) hkR hmR
    (by nlinarith) (by nlinarith) (by
      calc (m : ℝ) ≤ A * n + 1 := hmle
        _ ≤ (A + 1) * n := by nlinarith
        _ = Q * (s * n) := by rw [hQdef]; field_simp
        _ ≤ Q * (⌈s * n⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hk1 hQ) he0 ht he

end Z6
