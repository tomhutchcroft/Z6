module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
public import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux
public import Z6.Proofs.OddFirstCycleTailAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.OddFirstCycleTailAux2
import Z6.Proofs.OddFirstPairSumBound
import Z6.Proofs.ClusterGraphTruncationBoundsOnHistoryOfInputsAux
import Z6.Proofs.ClusterGraphTruncationBoundsOnHistoryOfInputsAux2

/-!
# Cluster graph truncation on the history window: odd-first tails on even cycles

`hist_odd_tail` joins paths and cycles.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2701

open Aux5Split

set_option linter.unusedVariables false in

theorem hist_cycle_tail {v s : ℕ} (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v)
    (hl : ∀ j, u j ≠ w j)
    (conn : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (hnoleaf : ¬ ∃ i : Fin v, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4) {γ₀ P M cg : ℝ}
    (hγ₀ : 0 < γ₀) (hP : 0 < P) (hM : 2 ≤ M) (hcg : 0 < cg) :
    ∃ N : ℕ, ∀ {B : ℝ}, 0 < B → ∃ C > (0 : ℝ),
      ∀ {L : ℕ} {β : ℝ≥0} {γ X X3 : ℝ}, 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β:ℝ) → (β:ℝ) ≤ 2 → 1 ≤ flowTime L β →
      flowB L β ≤ M →
      (∀ k : ℕ, 1 ≤ k → k ≤ N →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ B) →
      0 < flowLambda L β → flowLambda L β ≤ 1 → 8 * M ≤ flowLambda L β ^ (-γ) →
      γ₀ / 2 ≤ γ → γ ≤ 2 * γ₀ → cg * flowLambda L β ≤ flowG L β →
      flowLambda L β ^ (-γ) = X → flowLambda L β ^ (-3 * γ) = X3 →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, X < Z (A i)) ∨
          (∃ i, X3 < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ j, ENNReal.ofReal (Gχ * X) < mergeRate L (A (u j)) (A (w j))
        let event := fun odd => withCutoff L β (graph odd) a γ
          (fun _ A _ _ => if bad A then 1 else 0)
        let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
        ∀ odd, (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) →
          exposureJo L β (graph odd) root a (event odd) ≤ C * lam ^ P := by
  by_cases hdeg : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2
  swap
  · refine ⟨0, fun {B} _ => ⟨1, one_pos, fun {L β γ X X3} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_⟩⟩
    intro graph lam Gχ Z bad event degree odd _ hd2
    exact absurd hd2 hdeg
  have h2 := Auxiliary2113.degree_eq_two hs u w conn hdeg hnoleaf
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · have h1 := Finset.card_filter_le Finset.univ (fun j : Fin (0 + 1) => u j = u 0 ∨ w j = u 0)
      rw [Finset.card_univ, Fintype.card_fin, h2] at h1
      omega
    · exact h
  have hdp (e : Fin (t + 1)) (i : Fin v) :
      (Finset.univ.filter fun j : Fin t => u (e.succAbove j) = i ∨ w (e.succAbove j) = i).card ≤
        2 := by
    have h₁ := ctl_deg_split u w e i
    have h₂ := hdeg i
    omega
  have hleaf (e : Fin (t + 1)) : ∃ i : Fin v,
      (Finset.univ.filter fun j : Fin t => u (e.succAbove j) = i ∨ w (e.succAbove j) = i).card =
        1 := by
    refine ⟨u e, ?_⟩
    have h := ctl_deg_split u w e (u e)
    rw [h2, ite_eq_left (Or.inl rfl)] at h
    omega
  have hconn := ctl_conn u w hl conn h2
  have hPT (e : Fin (t + 1)) := hist_path_tail ht (fun j => u (e.succAbove j))
    (fun j => w (e.succAbove j)) root (fun j => hl _) (hconn e) (hleaf e) a hd hd' hγ₀
    (show 0 < P + 2 * γ₀ by linarith) hM hcg
  choose N1 hPT' using hPT
  obtain ⟨p, hp⟩ := exists_nat_ge ((P + ((t : ℝ) + 1) + 6 * v * (2 * γ₀)) / (γ₀ / 2))
  have hp1 := (div_le_iff₀ (by positivity)).mp hp
  refine ⟨max (4 * (p + 9) + 5) (Finset.univ.sup N1), fun {B} hB => ?_⟩
  choose C1 hC1 hL1 using fun e => hPT' e hB
  obtain ⟨W, hW, R, hR, S, hS, hset⟩ := hist_setup p 9 (by omega) hM hB
  let B' := max B 1
  have hB' : 1 ≤ B' := le_max_right _ _
  have hD : 0 ≤ W * B' ^ v / cg ^ (t + 1) := by positivity
  refine ⟨∑ e, C1 e + ((t + 1 : ℕ) : ℝ) * (W * B' ^ v / cg ^ (t + 1)), ?_,
    fun {L β γ X X3} hL hβ hb12 hb2 hft hBf hmom hl0 hl1 hx hg1' hg2' hglo hX hX3 => ?_⟩
  · have : 0 < ∑ e, C1 e := Finset.sum_pos (fun e _ => hC1 e) Finset.univ_nonempty
    positivity
  subst hX hX3
  intro graph lam Gχ Z bad event degree odd hbip _
  have hmom1 : ∀ k : ℕ, 1 ≤ k → k ≤ 4 * (p + 9) + 5 →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ B :=
    fun k hk hk' => hmom k hk (le_max_of_le_left hk')
  have hmomN (e : Fin (t + 1)) : ∀ k : ℕ, 1 ≤ k → k ≤ N1 e →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ B :=
    fun k hk hk' => hmom k hk (le_max_of_le_right
      (hk'.trans (Finset.le_sup (f := N1) (Finset.mem_univ e))))
  obtain ⟨hv, hpair, -⟩ := hset hL hβ hb12 hb2 hft hBf hmom1 hx
  have hvB : volumeBiased L β (fun K => ENNReal.ofReal (normalizedVolume L β K) ^ 4) ≤
      ENNReal.ofReal B' := (hv 4 (by omega)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hx2 : 2 ≤ flowLambda L β ^ (-γ) := by linarith
  have hp' : P + ((t : ℝ) + 1) + 6 * v * γ ≤ p * γ := by
    have h2 : 6 * (v:ℝ) * γ ≤ 6 * v * (2 * γ₀) :=
      mul_le_mul_of_nonneg_left hg2' (by positivity)
    have h3 : (p:ℝ) * (γ₀ / 2) ≤ p * γ := mul_le_mul_of_nonneg_left hg1' (Nat.cast_nonneg p)
    linarith
  have ha (j : Fin v) : a j ≤ 4 :=
    (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hd'
  refine ctl_cycle_step hL hβ hl0 hD ht u w odd root a
    (fun A => ∃ i, lam ^ (-γ) < Z (A i))
    (fun A => ∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i)))
    bad _ _ _ hconn C1 (fun e => le_trans (hL1 e hL hβ hb12 hb2 hft hBf (hmomN e) hl0 hl1 hx hg1'
      hg2' hglo rfl rfl odd (fun j => hbip _) (hdp e)) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hl0 hl1 (by linarith)) (hC1 e).le))
    (fun A => Iff.rfl) (fun e A => Iff.rfl) (fun e => ?_)
  · have hps := pair_sum_bound L hL β hβ v t (fun j => u (e.succAbove j))
      (fun j => w (e.succAbove j)) root (fun j => hl _) (hconn e) a γ odd (fun j => hbip _)
      (hdp e) (hleaf e) ⟨0, ht⟩ (ctlH (ENNReal.ofReal (flowG L β * chiReal L β))
        (ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)))) (ctlH_mono _ _)
    rw [← ctl_sum_law]
    refine le_trans hps ?_
    exact ctl_pair_step hL hβ hl0 hl1 hx2 hcg hglo hvB hB' hW hpair hp' _ _
      (by beta_reduce; have := hdp e (u (e.succAbove ⟨0, ht⟩)); have := ha (u (e.succAbove ⟨0, ht⟩)); omega)
      (by beta_reduce; have := hdp e (w (e.succAbove ⟨0, ht⟩)); have := ha (w (e.succAbove ⟨0, ht⟩)); omega)
      _ (fun j => by beta_reduce; have := hdp e j; have := ha j; omega) _ (by
        simp only [exposureUnit, cycleUnitT, Bool.false_eq_true, ite_false]
        have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
        have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hb')
        have hχ := chiReal_pos hb'
        have hg := Auxiliary243.flowG_pos hL hβ
        positivity)

/-- Odd-first tails on paths and even cycles, on local hypotheses. -/
theorem hist_odd_tail {v s : ℕ} (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v)
    (hl : ∀ j, u j ≠ w j)
    (conn : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4) {γ₀ P M cg : ℝ}
    (hγ₀ : 0 < γ₀) (hP : 0 < P) (hM : 2 ≤ M) (hcg : 0 < cg) :
    ∃ N : ℕ, ∀ {B : ℝ}, 0 < B → ∃ C > (0 : ℝ),
      ∀ {L : ℕ} {β : ℝ≥0} {γ X X3 : ℝ}, 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β:ℝ) → (β:ℝ) ≤ 2 → 1 ≤ flowTime L β →
      flowB L β ≤ M →
      (∀ k : ℕ, 1 ≤ k → k ≤ N →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ B) →
      0 < flowLambda L β → flowLambda L β ≤ 1 → 8 * M ≤ flowLambda L β ^ (-γ) →
      γ₀ / 2 ≤ γ → γ ≤ 2 * γ₀ → cg * flowLambda L β ≤ flowG L β →
      flowLambda L β ^ (-γ) = X → flowLambda L β ^ (-3 * γ) = X3 →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, X < Z (A i)) ∨
          (∃ i, X3 < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ j, ENNReal.ofReal (Gχ * X) < mergeRate L (A (u j)) (A (w j))
        let event := fun odd => withCutoff L β (graph odd) a γ
          (fun _ A _ _ => if bad A then 1 else 0)
        let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
        ∀ odd, (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) →
          exposureJo L β (graph odd) root a (event odd) ≤ C * lam ^ P := by
  by_cases hleaf : ∃ i : Fin v, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1
  · exact hist_path_tail hs u w root hl conn hleaf a hd hd' hγ₀ hP hM hcg
  · exact hist_cycle_tail hs u w root hl conn hleaf a hd hd' hγ₀ hP hM hcg

end Auxiliary2701
end Z6
