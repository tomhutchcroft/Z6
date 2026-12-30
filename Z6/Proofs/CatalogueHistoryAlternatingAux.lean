module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.AlternatingCycleSmallVolumeMassAux
import all Z6.Proofs.AlternatingCycleSmallVolumeMass
import Z6.Proofs.FourierVarianceThresholds

/-!
# Small alternating clusters at one history point

The stopped growth lower bound is replaced by `c * x ≤ G`, and the small-seed probability by a
bound `C * x ^ cs`.
-/

public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2838
open Auxiliary170 Auxiliary1034

/-- Pointwise small alternating-cluster mass, by the argument of
`alternating_cycle_small_volume_mass_of_inputs` at one point. -/
theorem point {m : ℕ} [NeZero m] (a : Fin (2 * m) → ℕ) (hn : (∑ i, a i) ≤ 4)
    (hm : 706 ≤ m) {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β)
    {x c s cs γ Cs C₁ C₂ C₃ Ct Cb : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (hc : 0 < c)
    (hG : c * x ≤ flowG L β) (hs : 0 < s) (hs₁ : s ≤ 0.000002) (hscs : s ≤ cs)
    (hCs : 0 ≤ Cs) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCt : 0 ≤ Ct) (hCb : 0 ≤ Cb)
    {Q : ℕ} (hQ : 2 * (m : ℝ) + 1 ≤ s / 40 * Q)
    (H₁ : ∀ θ, (∀ A P, Summable (term L β θ 0 (fun _ => 1) A P)) ∧
      energy L β (kernel L β 0 0 (fun _ => 1) θ) ≤ ENNReal.ofReal (C₁ * flowG L β ^ (-(3 : ℤ))))
    (H₂ : ∀ θ, (∀ A P, Summable (term L β θ 0 (fun _ => 1) A P)) ∧
      energy L β (kernel L β (Q + 4) 0 (fun _ => 1) θ) ≤
        ENNReal.ofReal (C₂ * flowG L β ^ (-(3 : ℤ))))
    (H₃ : ∀ θ, (∀ A P, Summable (term L β θ (Q + 4) (fun _ => 1) A P)) ∧
      energy L β (kernel L β 0 (Q + 4) (fun _ => 1) θ) ≤
        ENNReal.ofReal (C₃ * flowG L β ^ (-(3 : ℤ))))
    (hsite : ∀ f : Finset Site → ℝ≥0∞, (∀ A, f A ≤ 1) → (∀ A (t : Site), f (t +ᵥ A) = f A) →
      ∀ i : Fin (2 * m), normalizedMass L β (fun A => f (A i)) ≤ ENNReal.ofReal Ct *
        ((∑' A : Shape, prob L β A * f A.val) + ENNReal.ofReal (x ^ (0.000002 : ℝ))))
    (hsite₀ : ∀ f : Finset Site → ℝ≥0∞, (∀ A, f A ≤ 1) → (∀ A (t : Site), f (t +ᵥ A) = f A) →
      ∀ i : Fin (2 * 704), normalizedMass L β (fun A => f (A i)) ≤ ENNReal.ofReal Cb *
        ((∑' A : Shape, prob L β A * f A.val) + ENNReal.ofReal (x ^ (0.000002 : ℝ))))
    (hp : volumeBiased L β (fun A => if normalizedVolume L β A < x ^ γ then 1 else 0) ≤
      ENNReal.ofReal (Cs * x ^ cs)) :
    exposureIe L β (ContactGraph.cycle m) (even 0) a
        (fun _ A _ _ => if ∃ i, normalizedVolume L β (A i) < x ^ γ then 1 else 0) ≤
      ((2 * m : ℕ) : ℝ) * (Ct * (Cs + 1) +
        Real.sqrt ((C₁ + C₂ + C₃) * c⁻¹ ^ 3) ^ (m - 704) * (2 * Cb)) * x ^ (s / 8) := by
  classical
  have hν : 0 < s / 40 := by positivity
  have : NeZero 704 := ⟨by decide⟩
  have : NeZero (352 + 352) := ⟨by decide⟩
  let B := C₁ + C₂ + C₃
  let D₀ := Real.sqrt (B * c⁻¹ ^ 3)
  have hD₀ : 0 ≤ D₀ := Real.sqrt_nonneg _
  let Ccut := Ct * (Cs + 1)
  let Ctail := D₀ ^ (m - 704) * (2 * Cb)
  have hcut : 0 ≤ Ccut := by positivity
  have htail : 0 ≤ Ctail := by positivity
  let N : ℝ := (2 * m : ℕ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < 2 * m by omega)
  show _ ≤ N * (Ccut + Ctail) * x ^ (s / 8)
  let D := D₀ * x ^ (-2 : ℝ)
  have hD : 0 ≤ D := mul_nonneg hD₀ (Real.rpow_nonneg hx.le _)
  have mkBounds (u v : ℕ) (C : ℝ) (hC : 0 ≤ C) (hCB : C ≤ B)
      (h : ∀ θ, (∀ A P, Summable (term L β θ v (fun _ => 1) A P)) ∧
        energy L β (kernel L β u v (fun _ => 1) θ) ≤
          ENNReal.ofReal (C * flowG L β ^ (-(3 : ℤ)))) : Bounds L β u v D :=
    ⟨(h 0).1, fun θ => (h θ).2.trans (ENNReal.ofReal_le_ofReal (energy_scale hC hCB hc hx hx₁ hG))⟩
  have hzero : Bounds L β 0 0 D := mkBounds 0 0 C₁ hC₁ (by dsimp [B]; linarith) H₁
  have heven : Bounds L β (Q + 4) 0 D := mkBounds (Q + 4) 0 C₂ hC₂ (by dsimp [B]; linarith) H₂
  have hodd : Bounds L β 0 (Q + 4) D := mkBounds 0 (Q + 4) C₃ hC₃ (by dsimp [B]; linarith) H₃
  have hprob : (∑' A : Shape, prob L β A) = 1 := by
    simpa only [prob_eval hb, mul_one] using Auxiliary265.volumeBiased_one hb
  -- The constant shape test bounds the unmarked rank 1408 trace.
  have hbase : vol (m := 704) L β 0 0 ≤ ENNReal.ofReal (2 * Cb) := by
    have h := hsite₀ (fun _ => 1) (fun _ => le_rfl) (fun _ _ => rfl) (even 0)
    rw [unmarked_normalized (m := 704) L β]
    simp only [ENNReal.coe_one, mul_one, ite_self, Finset.prod_const_one]
    refine h.trans ?_
    simp only [mul_one]
    rw [hprob, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hx.le _),
      ← ENNReal.ofReal_mul hCb]
    refine ENNReal.ofReal_le_ofReal ?_
    have : x ^ (0.000002 : ℝ) ≤ 1 := Real.rpow_le_one hx.le hx₁ (by norm_num)
    nlinarith
  have hScaledTail (haPos : 0 < ∑ i, a i) (i : Fin (2 * m)) :
      ENNReal.ofReal (x ^ (s / 40 * Q)) * normalizedMass L β (fun A => volumeMark L β (Q + 4) (A i)) ≤
        ENNReal.ofReal (Ctail * x) := by
    have hm' : 352 + 352 + 2 ≤ m := by omega
    have hw := bound_site_moment (k := 352) hm' hL hb hD hzero heven hodd i
    have hQN : 1 ≤ s / 40 * Q - 2 * (↑(m - 704) : ℝ) := by
      have hle : (↑(m - 704) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 704
      linarith
    have hcoef : normalizedMass L β (fun A => volumeMark L β (Q + 4) (A i)) ≤
        ENNReal.ofReal (D ^ (m - 704) * (2 * Cb)) := hw.trans (by
      rw [ENNReal.ofReal_mul (pow_nonneg hD _)]
      exact mul_le_mul_right hbase _)
    refine (mul_le_mul_right hcoef _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
    exact ENNReal.ofReal_le_ofReal (tail_scale hx hx₁ hD₀ (by positivity) hQN)
  have hest := cap_estimate L β a hn hx hx₁ hν.le Q hScaledTail
  have hden := denom_pos hL hb hl a
  have heq (F : Tuple m → ℝ≥0∞) :
      exposureIe L β (ContactGraph.cycle m) (even 0) a (fun _ A _ _ => F A) =
        (normalizedMass L β (fun A => marks L β a A * F A)).toReal := by
    rw [ie_eq, ← normalized_marks hb, ENNReal.toReal_div, ENNReal.toReal_ofReal hden.le]
  let f (A : Finset Site) : ℝ≥0∞ := if normalizedVolume L β A < x ^ γ then 1 else 0
  let F (A : Tuple m) : ℝ≥0∞ := if ∃ i, normalizedVolume L β (A i) < x ^ γ then 1 else 0
  have hprobSmall : ∑' A : Shape, prob L β A * f A.val ≤ ENNReal.ofReal (Cs * x ^ s) := by
    have hp' := hp
    rw [prob_eval hb] at hp'
    refine hp'.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx₁ hscs) hCs
  have hshift (A : Finset Site) (t : Site) : f (t +ᵥ A) = f A := by
    simp only [f, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ← image_eq_vadd,
      Finset.card_image_of_injective _ (add_left_injective t)]
  have hF (A : Tuple m) : F A ≤ 1 ∧ F A ≤ ∑ i, f (A i) := by
    by_cases h : ∃ i, normalizedVolume L β (A i) < x ^ γ
    · have hFA : F A = 1 := ite_eq_left h
      obtain ⟨i, hi⟩ := h
      have he : f (A i) = 1 := by simp [f, hi]
      refine ⟨hFA.le, ?_⟩
      rw [hFA, ← he]
      exact Finset.single_le_sum (f := fun j => f (A j)) (fun _ _ => zero_le) (Finset.mem_univ i)
    · simp [F, h]
  have hsbound (i : Fin (2 * m)) :
      normalizedMass L β (fun A => f (A i)) ≤ ENNReal.ofReal (Ccut * x ^ s) := by
    refine (hsite f (fun A => by unfold f; split_ifs <;> simp) hshift i).trans ?_
    have htailExp := Real.rpow_le_rpow_of_exponent_ge hx hx₁ hs₁
    refine (mul_le_mul_right (add_le_add hprobSmall (ENNReal.ofReal_le_ofReal htailExp)) _).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (Real.rpow_nonneg hx.le _), ← ENNReal.ofReal_mul hCt]
    congr 1
    dsimp [Ccut]
    ring
  change exposureIe L β (ContactGraph.cycle m) (even 0) a (fun _ A _ _ => F A) ≤ _
  rw [heq]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine (hest F f _ hF hsbound).trans ?_
  have hcast : (((2 * m : ℕ) : ℝ≥0∞)) = ENNReal.ofReal N := by simp [N]
  rw [hcast, ← ENNReal.ofReal_mul hN.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = N * Ccut * x ^ (s - 4 * (s / 40)) + N * Ctail * x := by
      rw [show s - 4 * (s / 40) = -4 * (s / 40) + s by ring, Real.rpow_add hx]
      ring
    _ ≤ N * Ccut * x ^ (s / 8) + N * Ctail * x ^ (s / 8) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by linarith)) (by positivity)
      · exact mul_le_mul_of_nonneg_left
          (by simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hx hx₁ (show s / 8 ≤ 1 by linarith)) (by positivity)
    _ = _ := by ring

end Auxiliary2838
end Z6
