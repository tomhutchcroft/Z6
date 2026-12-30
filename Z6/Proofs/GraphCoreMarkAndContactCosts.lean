module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Proofs.TripleContactPairMoments

/-! # Graph core: mark and contact costs -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary2975.GraphCoreMarkAndContactCosts

theorem rpow_mul_rpow {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    x ^ a * x ^ b = x ^ (a + b) := (Real.rpow_add hx a b).symm

theorem rpow_le_of_ge {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) {a b : ℝ} (h : b ≤ a) :
    x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_ge hx h1 h

end Auxiliary2975.GraphCoreMarkAndContactCosts

theorem graph_core_mark_and_contact_costs_of_inputs
    (h_genuine_graph_leaf_sums_and_truncation :
      ∀ (v s : ℕ) (_ : 0 < s) (u w : Fin s → Fin v) (root : Fin v)
      (_ : ∀ j, u j ≠ w j)
      (_ : ∀ i j, Relation.ReflTransGen
        (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
      (a : Fin v → ℕ) (_ : 2 ≤ ∑ i, a i) (_ : (∑ i, a i) ≤ 4)
      (γ P : ℝ) (_ : 0 < γ) (_ : 0 < P) (k : ℕ) (_ : 1 ≤ k)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
          let lam := flowLambda L β
          let Gχ := flowG L β * chiReal L β
          let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
          let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
            (∃ i, lam ^ (-γ) < Z (A i)) ∨
            (∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
            ∃ j, ENNReal.ofReal (Gχ * lam ^ (-γ)) < mergeRate L (A (u j)) (A (w j))
          let event := fun odd => withCutoff L β (graph odd) a γ
            (fun _ A _ _ => if bad A then 1 else 0)
          exposureG L β (graph (fun _ => false)) root a (event (fun _ => false)) ≤ C * lam ^ P ∧
          ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
            (∑' y, ENNReal.ofReal (attachWeight L A y) *
              percolationMeasure L β {ω | y ∉ A ∧ ENNReal.ofReal (lam ^ γ * zetaReal L β) ≤
                ((clusterOff A ω y).encard : ℝ≥0∞)}) ≤
                  ENNReal.ofReal (Gχ * lam ^ (-γ) * Z A * attachRate L β 1 A) ∧
            attachMoment L β A k ≤ ENNReal.ofReal (C * Gχ * zetaReal L β ^ k * Z A / flowG L β))
    (h_minimal_cycle_graph_masses :
      ∀ (v s : ℕ) (u w : Fin s → Fin v) (root : Fin v) (_loopless : ∀ j, u j ≠ w j)
    (_connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (i j : Fin v) (_hij : i ≠ j) (ν : ℝ) (_hν : 0 < ν) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph : ContactGraph := ⟨v, s, fun k => (u k, w k), fun _ => false, false⟩
        let total := exposureG L β graph root (markVector [i, j]) (fun _ _ _ _ => 1)
        let bound := fun (ex : ℝ) => C * flowLambda L β ^ ex
        let deg := fun i => (Finset.univ.filter fun k => u k = i ∨ w k = i).card
        let onCycle := fun j => Relation.ReflTransGen
          (fun a b => ∃ k, k ≠ j ∧ ((u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a))) (u j) (w j)
        let away := fun c a b => Relation.ReflTransGen (fun x y => x ≠ c ∧ y ≠ c ∧
          ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) a b
        ((∀ k, deg k = 2) → total ≤ bound (1 - ν)) ∧
        ((∀ k, onCycle k) → deg i = 3 → deg j = 3 → (∀ k, k ≠ i → k ≠ j → deg k = 2) →
          total ≤ bound (1 + 1 / 250 - ν)) ∧
        (∀ c, c ≠ i → c ≠ j → deg c = 4 → (∀ k, k ≠ c → deg k = 2) →
          (∀ k, onCycle k) → ¬ away c i j → total ≤ bound (1 + 1 / 2000 - ν)) )
    (s d : ℕ) (hs : 1 ≤ s) (_hd : 2 ≤ d) (hd' : d ≤ 4) (γ ν : ℝ) (hγ : 0 < γ) (hν : 0 < ν)
    (hν' : ν ≤ s * γ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let lam := flowLambda L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let good := fun A => lam ^ γ ≤ Z A ∧ Z A ≤ lam ^ (-γ) ∧
          max (attachRate L β 1 A) (attachRate L β 2 A) ≤ lam ^ (-3 * γ)
        let Gχ := flowG L β * chiReal L β
        (∀ A B : Fin d → Finset (Fin 6 → ℤ), (∀ i, good (A i) ∧ good (B i)) →
          (∏ i, ((A i).card : ℝ)) ≤ lam ^ (-8 * γ) * ∏ i, ((B i).card : ℝ)) ∧
        (∀ A, good A →
          (∑' y, ENNReal.ofReal (attachWeight L A y) *
            percolationMeasure L β {ω | y ∉ A ∧ ENNReal.ofReal (lam ^ γ * zetaReal L β) ≤
              ((clusterOff A ω y).encard : ℝ≥0∞)}) ≤ ENNReal.ofReal (Gχ * lam ^ (-5 * γ))) ∧
        (∀ A B : Finset (Fin 6 → ℤ), mergeRate L A B ≤ ENNReal.ofReal (Gχ * lam ^ (-γ)) →
          mergeRate L A B ≤ ENNReal.ofReal (Gχ * lam ^ (-5 * γ))) ∧
        ∀ m ≤ s, lam ^ (-8 * γ) * (lam ^ (-5 * γ)) ^ m ≤ lam ^ (-(5 * s + 8 : ℝ) * γ) ∧
          lam ^ (-(5 * s + 8 : ℝ) * γ) * lam ^ (-ν) ≤ lam ^ (-30 * s * γ) := by
  have _unused := h_minimal_cycle_graph_masses
  refine ⟨1, one_pos, ?_⟩
  intro τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, L₁, hL₁⟩ := h_genuine_graph_leaf_sums_and_truncation 2 1 one_pos
    (fun _ => 0) (fun _ => 1) 0 (by intro j; simp)
    (by
      intro i j
      have h01 : Relation.ReflTransGen
          (fun a b : Fin 2 => ∃ k : Fin 1, ((fun _ => (0 : Fin 2)) k = a ∧ (fun _ => (1 : Fin 2)) k = b) ∨
            ((fun _ => (0 : Fin 2)) k = b ∧ (fun _ => (1 : Fin 2)) k = a)) 0 1 :=
        Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      have h10 : Relation.ReflTransGen
          (fun a b : Fin 2 => ∃ k : Fin 1, ((fun _ => (0 : Fin 2)) k = a ∧ (fun _ => (1 : Fin 2)) k = b) ∨
            ((fun _ => (0 : Fin 2)) k = b ∧ (fun _ => (1 : Fin 2)) k = a)) 1 0 :=
        Relation.ReflTransGen.single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
      fin_cases i <;> fin_cases j <;> first | exact Relation.ReflTransGen.refl | exact h01 | exact h10)
    (fun i => if i = 0 then 2 else 0) (by simp) (by simp)
    γ 1 hγ one_pos 1 le_rfl δ M c₀ K K' hc₀ hc₁
  refine ⟨max (max L₁ 1) ⌈c₀⁻¹⌉₊, ?_⟩
  intro L hL T hSt β hβ hs0 hT
  have hEH := hSt.1
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
  have hL₁' : L₁ ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨hlam0, hlam1⟩ := Auxiliary242.lambda_le_one hL1 hLc hEH hβ hs0 hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hζ : 1 ≤ zetaReal L (β : ℝ) := one_le_zetaReal hβ'
  have hζpos : 0 < zetaReal L (β : ℝ) := lt_of_lt_of_le one_pos hζ
  have hGχ : 0 ≤ flowG L β * chiReal L β :=
    mul_nonneg (flowG_nonneg hβ') (chiReal_pos hβ').le
  have hmain := hL₁ L hL₁' T hEH β hβ hs0 hT
  intro lam Z good Gχ
  have hcard : ∀ A : Finset (Fin 6 → ℤ), (A.card : ℝ) = Z A * zetaReal L β := by
    intro A
    show (A.card : ℝ) = normalizedVolume L β (A : Set (Fin 6 → ℤ)) * zetaReal L β
    unfold normalizedVolume
    rw [Set.encard_coe_eq_coe_finsetCard, div_mul_cancel₀ _ hζpos.ne']
    simp
  have hZ0 : ∀ A : Finset (Fin 6 → ℤ), 0 ≤ Z A := by
    intro A
    exact div_nonneg ENNReal.toReal_nonneg hζpos.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B hAB
    have hA : ∏ i, ((A i).card : ℝ) = (∏ i, Z (A i)) * zetaReal L β ^ d := by
      simp only [hcard, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hB : ∏ i, ((B i).card : ℝ) = (∏ i, Z (B i)) * zetaReal L β ^ d := by
      simp only [hcard, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have h1 : ∏ i, Z (A i) ≤ (lam ^ (-γ)) ^ d := by
      calc ∏ i, Z (A i) ≤ ∏ _i : Fin d, lam ^ (-γ) :=
            Finset.prod_le_prod₀ (fun i _ => hZ0 _) (fun i _ => (hAB i).1.2.1)
        _ = _ := by simp
    have h2 : (lam ^ γ) ^ d ≤ ∏ i, Z (B i) := by
      calc (lam ^ γ) ^ d = ∏ _i : Fin d, lam ^ γ := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => (Real.rpow_pos_of_pos hlam0 _).le)
            (fun i _ => (hAB i).2.1)
    have hd4 : (d : ℝ) ≤ 4 := by exact_mod_cast hd'
    have e1 : (lam ^ (-γ)) ^ d = lam ^ (-γ * d) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]
    have e2 : (lam ^ γ) ^ d = lam ^ (γ * d) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]
    have key : lam ^ (-γ * d) ≤ lam ^ (-8 * γ) * lam ^ (γ * d) := by
      rw [Auxiliary2975.GraphCoreMarkAndContactCosts.rpow_mul_rpow hlam0]
      apply Auxiliary2975.GraphCoreMarkAndContactCosts.rpow_le_of_ge hlam0 hlam1
      nlinarith
    have hzd : 0 ≤ zetaReal L β ^ d := (pow_pos hζpos d).le
    rw [hA, hB]
    have : ∏ i, Z (A i) ≤ lam ^ (-8 * γ) * ∏ i, Z (B i) := by
      calc ∏ i, Z (A i) ≤ lam ^ (-γ * d) := h1.trans e1.le
        _ ≤ lam ^ (-8 * γ) * lam ^ (γ * d) := key
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hlam0 _).le
          exact e2.symm.le.trans h2
    nlinarith [mul_le_mul_of_nonneg_right this hzd]
  · intro A hA
    have hne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have h0 : Z A = 0 := by
        have := hcard A
        rw [h] at this
        simp at this
        rcases this with h' | h'
        · rw [h]; exact h'
        · exact absurd h' hζpos.ne'
      have := hA.1
      rw [h0] at this
      exact absurd this (not_le.mpr (Real.rpow_pos_of_pos hlam0 _))
    refine (hmain.2 A hne).1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hr : attachRate L β 1 A ≤ lam ^ (-3 * γ) := le_trans (le_max_left _ _) hA.2.2
    have hp : 0 < lam ^ (-γ) := Real.rpow_pos_of_pos hlam0 _
    have h3 : Z A * attachRate L β 1 A ≤ lam ^ (-γ) * lam ^ (-3 * γ) :=
      (mul_le_mul_of_nonneg_left hr (hZ0 A)).trans
        (mul_le_mul_of_nonneg_right hA.2.1 (Real.rpow_pos_of_pos hlam0 _).le)
    have e : Gχ * lam ^ (-γ) * (lam ^ (-γ) * lam ^ (-3 * γ)) = Gχ * lam ^ (-5 * γ) := by
      rw [Auxiliary2975.GraphCoreMarkAndContactCosts.rpow_mul_rpow hlam0, mul_assoc, Auxiliary2975.GraphCoreMarkAndContactCosts.rpow_mul_rpow hlam0]
      congr 2; ring
    rw [mul_assoc, ← e]
    exact mul_le_mul_of_nonneg_left h3 (mul_nonneg hGχ hp.le)
  · intro A B h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Auxiliary2975.GraphCoreMarkAndContactCosts.rpow_le_of_ge hlam0 hlam1 (by nlinarith)) hGχ
  · intro m hm
    have hm' : (m : ℝ) ≤ s := by exact_mod_cast hm
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have e : (lam ^ (-5 * γ)) ^ m = lam ^ (-5 * γ * m) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]
    have hsγ : 0 ≤ γ * (s - m : ℝ) := mul_nonneg hγ.le (by linarith)
    constructor
    · rw [e, Auxiliary2975.GraphCoreMarkAndContactCosts.rpow_mul_rpow hlam0]
      apply Auxiliary2975.GraphCoreMarkAndContactCosts.rpow_le_of_ge hlam0 hlam1
      nlinarith
    · rw [Auxiliary2975.GraphCoreMarkAndContactCosts.rpow_mul_rpow hlam0]
      apply Auxiliary2975.GraphCoreMarkAndContactCosts.rpow_le_of_ge hlam0 hlam1
      nlinarith [mul_le_mul_of_nonneg_left hs' hγ.le]

end Z6

end
