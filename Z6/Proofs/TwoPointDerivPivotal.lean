module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Proofs.TwoPointDerivPivotalAux

/-!
# The pivotal formula for the derivative of the two-point function

The truncated two-point functions (bonds with an endpoint outside the box `Λ_n` closed) are
differentiated by Russo's formula; the closed-pivotal series converge uniformly on `[0, γ]`, `γ <
β_c` (BK domination of the terms, uniform exponential radius tails for the truncation error), so the
derivative passes to the limit. The box-to-lattice transfer is proved here from the uniform tails.
The hypothesis `h_subcritical_uniform_integrability` supplies the tails; the other two hypotheses
are not needed.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- **Pivotal formula.** Below `β_c`, `∂_β τ(x) = ∑_e J(e) P(e closed and pivotal for 0 ↔ x)`
(summable; `J(e) = j` on the bonds in range, `0` otherwise). -/
theorem twoPoint_deriv_pivotal_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (instF : Fintype Λ) (instD : DecidableEq Λ)
    (J : Sym2 Λ → ℝ) (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (hβ : 0 ≤ β),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_box_truncation : ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)))
    (h_subcritical_uniform_integrability :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
        (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
        (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
          susceptibility L β ≤ ENNReal.ofReal C ∧
          (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
            ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
          (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
            ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
        (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
              ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
        (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
            ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
                ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
              ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
              ∂percolationMeasure L β) atTop (𝓝 0)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Fin 6 → ℤ) :
    Summable (fun e : Bond => bondRate L e *
      (percolationMeasure L β (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal) ∧
    HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
      (∑' e : Bond, bondRate L e *
        (percolationMeasure L β (PivotalEvent {ω | x ∈ cluster ω 0} e ∩ {ω | ω e = false})).toReal)
      (Set.Ici 0) β := by
  obtain ⟨γ, hβγ, hγ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hβ
  have hβγ' : β < γ := ENNReal.coe_lt_coe.1 hβγ
  obtain ⟨⟨c, hc, C, hC⟩, -, -⟩ := h_subcritical_uniform_integrability L hL γ hγ
  have h3 : ∀ β' : ℝ≥0, β' ≤ γ → ∀ n : ℕ,
      percolationMeasure L β' {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (max C 0 * Real.exp (-(c * n))) := fun β' hb n =>
    ((hC β' hb).2.2 n).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  obtain ⟨N0, hN0⟩ := Auxiliary817.exists_nat_bound x
  have hunif := Auxiliary817.uniform_g hL hγ x hc (le_max_right C 0) h3 N0 hN0
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun e => mul_nonneg (Auxiliary817.bondRate_nonneg L e)
      ENNReal.toReal_nonneg) (fun e => ?_) (Auxiliary817.summable_Mfun hL hγ x)
    exact Auxiliary817.term_le L hβγ'.le x (Auxiliary817.Pv x) (fun a c hac => Auxiliary817.pv_sub_D x a c hac) e
  · have h := Auxiliary817.hasDerivWithinAt_of_uniform
      (fun m => Auxiliary817.fT L x (m + N0)) (fun m => Auxiliary817.gT L x (m + N0))
      (fun t => (twoPoint L t.toNNReal x).toReal) (Auxiliary817.gL L x)
      (γ := (γ : ℝ)) (β := (β : ℝ)) β.2 (NNReal.coe_lt_coe.2 hβγ')
      (fun m b hb => Auxiliary817.russo_trunc L x (m + N0) hb)
      (fun b _ => Auxiliary817.tendsto_fT L x N0 b) hunif
    unfold Auxiliary817.gL at h
    rw [Real.toNNReal_coe] at h
    exact h

end Z6
