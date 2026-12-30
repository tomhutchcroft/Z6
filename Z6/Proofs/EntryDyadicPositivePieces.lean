module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.EntryDyadicPositivePiecesAux2
import Z6.Proofs.EntryDyadicPositivePiecesAux3
import Z6.Proofs.EntryDyadicPositivePiecesAux4
import Z6.Proofs.EntryDyadicPositivePiecesAux5
import Z6.Proofs.EntryDyadicPositivePiecesAux6
import Z6.Proofs.EntryDyadicPositivePiecesAux7
import Z6.Proofs.EntryDyadicPositivePiecesAux8
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Foundations.EntryParameters

/-!
# Positive dyadic pieces for the convolution of the a-fold power of J with the r-fold power of τ

The intensity interval is cut at the dyadic susceptibilities 2^k; the pivotal inequality is
integrated three times along the cut by the mean-value inequality (one-sided derivatives), the
window lengths being bounded by the lower bound of the flow constant G.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

set_option linter.unusedVariables false in
/-- Pull back 1 ≤ y ≤ x to subcritical intensities using χ. The dyadic index n represents Y = 2ⁿ.
Conditional on the pivotal pointwise inequalities. -/
theorem entry_dyadic_positive_pieces_of_inputs
    (h_entry_pivotal_pointwise_inequalities :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let J := interaction L
    let χ := chiReal L β
    let G := flowG L β
    let atom : (Fin 6 → ℤ) → ℝ := fun z => if z = 0 then 1 else 0
    let convPow (K : (Fin 6 → ℤ) → ℝ) : ℕ → (Fin 6 → ℤ) → ℝ
      | 0 => atom
      | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
    let τ (b : ℝ) z := (twoPoint L b.toNNReal z).toReal
    let μ := normalizedTwoPoint L β
    0 < G ∧
    DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
    (∀ n : ℕ, Summable (convPow J n) ∧ Summable (convPow (τ β) n)) ∧
    (∀ z, let f := fun b => τ b z
      let fμ := fun b : ℝ => normalizedTwoPoint L b.toNNReal z
      DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ fμ (Set.Ici 0) β ∧
      Summable (fun w => τ β w * τ β (z - w)) ∧
      Summable (fun w => μ w * μ (z - w)) ∧
      Summable (fun w => J w * (τ β ⋆ᵣ₊ τ β) (z - w)) ∧
      Summable (fun w => J w * (μ ⋆ᵣ₊ μ) (z - w)) ∧
      derivWithin f (Set.Ici 0) β ≤ (J ⋆ᵣ₊ (τ β ⋆ᵣ₊ τ β)) z ∧
      sigmaLaw L β z ≤ G⁻¹ * (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z ∧
      timeDeriv L fμ β ≤ G⁻¹ * (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) z - μ z) ∧
    (∀ a r : ℕ, 1 ≤ r → ∀ z,
      let f := fun b => (convPow J a ⋆ᵣ₊ convPow (τ b) r) z
      DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
      Summable (fun w => convPow J (a + 1) w * convPow (τ β) (r + 1) (z - w)) ∧
      derivWithin f (Set.Ici 0) β / (G * χ ^ 2) ≤
        ((r : ℝ) / G) * (χ ^ 2)⁻¹ * (convPow J (a + 1) ⋆ᵣ₊ convPow (τ β) (r + 1)) z))
    (c C₀ : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀)
    (a r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 3) :
    ∃ C : ℝ, 0 < C ∧
    ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let χ := chiReal L β
    let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
    let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
      | 0 => atom
      | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
    (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
      1 ≤ chiReal L γ → chiReal L γ ≤ χ →
      c ≤ flowG L γ ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
      twoPointMoment L γ 4 ≤ C₀ * (entryQJ L * chiReal L γ) ^ 2 ∧
      (let τγ := twoPoint L γ
       let τγ2 := τγ ⋆ᵣ₊ τγ
       (⨆ z, (J ⋆ᵣ₊ (τγ2 ⋆ᵣ₊ τγ2)) z) ≤
         ENNReal.ofReal (C₀ * entryJ L * chiReal L γ))) →
    (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
        (if a = 0 then atom z else 0) +
          ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
      ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
        let Y := (2 : ℝ) ^ n
        (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Y ^ r) ∧
        (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * entryJ L * Y ^ r / Y ^ 3) ∧
        ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
            ENNReal.ofReal (C * Y ^ r * (entryQJ L * Y) ^ m')) := by
  classical
  set θ : ℝ≥0 := (3 / c).toNNReal with hθ
  set ν : ℝ≥0 := Auxiliary523.nuS θ (3 - r) with hν
  set κ : ℝ≥0 := Auxiliary523.kaS θ (3 - r) with hκ
  set Cm : ℝ := 8 * (16 ^ (a + (4 - r)) * 6 + 16 ^ 4 * C₀) with hCm
  have hCm0 : 0 ≤ Cm := by positivity
  refine ⟨Auxiliary523.Cconst a ν κ C₀ Cm, ?_, ?_⟩
  · unfold Auxiliary523.Cconst
    positivity
  intro L hL β hβ J τ χ atom convPow H
  have hcp : convPow = Auxiliary523.cp := by funext K n; cases n <;> rfl
  have hJ : J = Auxiliary523.JE L := rfl
  have hτ : τ = twoPoint L β := rfl
  have hχ : χ = chiReal L β := rfl
  have hatom : atom = Auxiliary523.atm := rfl
  clear_value convPow atom τ J χ
  subst hcp hJ hτ hχ hatom
  have hβ0 : (0 : ℝ) ≤ β := β.coe_nonneg
  have hcrit' : ∀ x ∈ Set.Icc (0 : ℝ) β, (x.toNNReal : ℝ≥0∞) < criticalIntensity L := fun x hx =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hx.2)) hβ
  have hχmono : ∀ x ∈ Set.Icc (0 : ℝ) β, ∀ y ∈ Set.Icc (0 : ℝ) β, x ≤ y →
      chiReal L x ≤ chiReal L y := by
    intro x hx y hy hxy
    exact ENNReal.toReal_mono (susceptibility_lt_top (hcrit' y hy)).ne
      (susceptibility_mono L (Real.toNNReal_le_toNNReal hxy))
  have hχ1 : ∀ x ∈ Set.Icc (0 : ℝ) β, 1 ≤ chiReal L x := fun x hx =>
    one_le_chiReal (L := L) (hcrit' x hx)
  have hχle : ∀ x ∈ Set.Icc (0 : ℝ) β, chiReal L x ≤ chiReal L β := fun x hx =>
    hχmono x hx β ⟨hβ0, le_rfl⟩ hx.2
  have hH : ∀ x ∈ Set.Icc (0 : ℝ) β, c ≤ flowG L x ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L x.toNNReal z) ∧
      twoPointMoment L x.toNNReal 4 ≤ C₀ * (entryQJ L * chiReal L x) ^ 2 ∧
      (⨆ z, (Auxiliary523.JE L ⋆ᵣ₊ ((twoPoint L x.toNNReal ⋆ᵣ₊ twoPoint L x.toNNReal) ⋆ᵣ₊
        (twoPoint L x.toNNReal ⋆ᵣ₊ twoPoint L x.toNNReal))) z) ≤
        ENNReal.ofReal (C₀ * entryJ L * chiReal L x) := by
    intro x hx
    have e : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx.1
    have := H x.toNNReal (hcrit' x hx) (by rw [e]; exact hχ1 x hx) (by rw [e]; exact hχle x hx)
    rw [e] at this
    exact this
  have hP : ∀ b ∈ Set.Icc (0 : ℝ) β, Auxiliary523.PtPkg L b := by
    intro b hb
    have e : ((b.toNNReal : ℝ≥0) : ℝ) = b := Real.coe_toNNReal b hb.1
    have hpk := h_entry_pivotal_pointwise_inequalities L hL b.toNNReal (hcrit' b hb)
    rw [e] at hpk
    obtain ⟨hG0, hχd, -, hsum, -, hrec⟩ := hpk
    refine ⟨fun n => ⟨(hsum n).1, (hsum n).2⟩, hχd, fun a' r' hr1 z => ?_⟩
    obtain ⟨hfd, -, hd⟩ := hrec a' r' hr1 z
    refine ⟨hfd, ?_⟩
    have hχp : 0 < chiReal L b := zero_lt_one.trans_le (hχ1 b hb)
    have hGχ : 0 < flowG L b * chiReal L b ^ 2 := mul_pos hG0 (by positivity)
    rw [div_le_iff₀ hGχ] at hd
    refine hd.trans (le_of_eq ?_)
    show (r' : ℝ) / flowG L b * (chiReal L b ^ 2)⁻¹ *
      (Auxiliary523.cpR (interaction L) (a' + 1) ⋆ᵣ₊ Auxiliary523.cpR (Auxiliary523.τR L b) (r' + 1)) z *
        (flowG L b * chiReal L b ^ 2) = r' * Auxiliary523.fR L (a' + 1) (r' + 1) z b
    unfold Auxiliary523.fR
    field_simp
  obtain ⟨N, t, hN1, hN2, ht, hmain⟩ :=
    Auxiliary523.chain_main hc hβ hP (fun b hb => (hH b hb).1) a r hr hr'
  have hS : r + (4 - r) = 4 := by omega
  let Bk : ℕ → (Fin 6 → ℤ) → ℝ≥0∞ := fun n z =>
    (Auxiliary523.cp (Auxiliary523.JE L) (a + (4 - r)) ⋆ᵣ₊ Auxiliary523.cp (twoPoint L (t (n + 1)).toNNReal) 4) z
  have hsub : ∀ n : ℕ, (2 : ℝ) ^ n ≤ chiReal L β ↔ n ≤ N := by
    intro n
    constructor
    · intro h
      by_contra hn
      have h1 : N + 1 ≤ n := by omega
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
      linarith
    · intro h
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h).trans hN1
  refine ⟨fun n z => Auxiliary523.piece L a (4 - r) ν κ n (Bk n) z, ?_, ?_⟩
  · intro z
    refine (hmain z).trans (le_of_eq ?_)
    have hpiece : ∀ n z, Auxiliary523.piece L a (4 - r) ν κ n (Bk n) z =
        (if n = 0 then Auxiliary523.Xinit L a ν z else 0) +
          (κ : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ ((4 - r) * n) * Bk n z) := by
      intro n z
      unfold Auxiliary523.piece
      congr 1
      rw [← mul_assoc]
      congr 1
      rw [div_eq_mul_inv, ENNReal.ofReal_mul κ.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← pow_mul,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.inv_pow, mul_comm n (4 - r)]
    have e1 : ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ chiReal L β},
        Auxiliary523.piece L a (4 - r) ν κ n.1 (Bk n.1) z =
        ∑ n ∈ Finset.range (N + 1), Auxiliary523.piece L a (4 - r) ν κ n (Bk n) z := by
      calc _ = ∑' n : {n : ℕ // n ∈ Finset.range (N + 1)},
            Auxiliary523.piece L a (4 - r) ν κ n.1 (Bk n.1) z :=
            (Equiv.subtypeEquivRight (fun n => by rw [hsub, Finset.mem_range]; omega)).tsum_eq
              (fun n => Auxiliary523.piece L a (4 - r) ν κ n.1 (Bk n.1) z)
        _ = _ := Finset.tsum_subtype (Finset.range (N + 1))
              (fun n => Auxiliary523.piece L a (4 - r) ν κ n (Bk n) z)
    have hX : Auxiliary523.cp (Auxiliary523.JE L) a z + ν * ∑ s ∈ Finset.Icc 1 3, Auxiliary523.cp (Auxiliary523.JE L) (a + s) z =
        (if a = 0 then Auxiliary523.atm z else 0) + Auxiliary523.Xinit L a ν z := by
      unfold Auxiliary523.Xinit
      by_cases ha : a = 0
      · subst ha
        simp only [ite_true, zero_add]
        rfl
      · simp [ha]
    rw [e1]
    simp only [hpiece]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : ∑ n ∈ Finset.range (N + 1), (if n = 0 then Auxiliary523.Xinit L a ν z else 0) =
        Auxiliary523.Xinit L a ν z := by
      rw [Finset.sum_ite_eq']
      simp
    rw [h0, ← add_assoc _ (Auxiliary523.Xinit L a ν z), ← hX]
  · intro n hn
    have hnN := (hsub n).1 hn
    obtain ⟨hmem, hc1, hc2⟩ := ht n hnN
    obtain ⟨-, hsm, hM4, hsup⟩ := hH _ hmem
    have e : (((t (n + 1)).toNNReal : ℝ≥0) : ℝ) = t (n + 1) := Real.coe_toNNReal _ hmem.1
    have hγ : ((t (n + 1)).toNNReal : ℝ≥0∞) < criticalIntensity L := hcrit' _ hmem
    have hc1' : 1 ≤ chiReal L ((t (n + 1)).toNNReal : ℝ) := by rw [e]; exact hc1
    have hm2 : Auxiliary523.mom 2 (twoPoint L (t (n + 1)).toNNReal) ≤
        ENNReal.ofReal (C₀ * entryQJ L ^ 2 * chiReal L ((t (n + 1)).toNNReal : ℝ) ^ 3) := by
      rw [Auxiliary523.mom_twoPoint hγ hsm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [e]
      have := mul_le_mul_of_nonneg_left hM4 (by linarith : (0 : ℝ) ≤ chiReal L (t (n + 1)))
      nlinarith
    have hsup' : (⨆ z, (Auxiliary523.JE L ⋆ᵣ₊ Auxiliary523.cp (twoPoint L (t (n + 1)).toNNReal) 4) z) ≤
        ENNReal.ofReal (C₀ * entryJ L * chiReal L ((t (n + 1)).toNNReal : ℝ)) := by
      rw [e]
      have e4 : Auxiliary523.cp (twoPoint L (t (n + 1)).toNNReal) 4 =
          (twoPoint L (t (n + 1)).toNNReal ⋆ᵣ₊ twoPoint L (t (n + 1)).toNNReal) ⋆ᵣ₊
            (twoPoint L (t (n + 1)).toNNReal ⋆ᵣ₊ twoPoint L (t (n + 1)).toNNReal) := by
        have h2 : Auxiliary523.cp (twoPoint L (t (n + 1)).toNNReal) 2 =
            twoPoint L (t (n + 1)).toNNReal ⋆ᵣ₊ twoPoint L (t (n + 1)).toNNReal := by
          rw [Auxiliary523.cp_succ, Auxiliary523.cp_one]
        have := Auxiliary523.cp_add (twoPoint L (t (n + 1)).toNNReal) 2 2
        rw [h2] at this
        exact this.symm
      rw [e4]
      exact hsup
    obtain ⟨hB1, hB2, hB3⟩ := Auxiliary523.B_bounds hL hγ hC₀ (a + (4 - r)) (by omega) hc1' hm2 hsup'
    rw [e] at hB1 hB2 hB3
    have hc2' : chiReal L (t (n + 1)) ≤ 2 * (2 : ℝ) ^ n := by
      have := hc2; rw [pow_succ] at this; linarith
    exact Auxiliary523.piece_bounds hL hS ν κ hC₀ hCm0 n (Bk n) hc1 hc2' hB1 hB2 hB3

end Z6

end
