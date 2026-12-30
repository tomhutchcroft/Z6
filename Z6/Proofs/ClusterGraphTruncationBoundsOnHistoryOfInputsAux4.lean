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
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.ClusterGraphTruncationBoundsAux
public import Z6.Proofs.ClusterGraphTruncationBoundsAux2
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
import Z6.Proofs.ClusterGraphTruncationBoundsOnHistoryOfInputsAux2

/-! # Cluster graph truncation on the history window: the loop estimates -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2701

open Z6.Auxiliary2975.ClusterGraphTruncationBounds (spanning rewire parallel_core exponent_step core_transfer
  core contact pairMass exception connectedAt good cycle_card)

/-- The loop estimates on local hypotheses. -/
theorem hist_full {v s : ℕ} (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v)
    (loopless : ∀ j, u j ≠ w j)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4) {γ₀ M cg R : ℝ}
    (hγ₀ : 0 < γ₀) (hM : 2 ≤ M) (hcg : 0 < cg) (hR : 1 ≤ R) :
    ∃ N : ℕ, ∀ {B : ℝ}, 0 < B → ∃ C > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0} {γ : ℝ}, 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 1/2 ≤ (β:ℝ) → (β:ℝ) ≤ 2 → 1 ≤ flowTime L β →
      flowB L β ≤ M →
      (∀ k : ℕ, 1 ≤ k → k ≤ N →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ B) →
      0 < flowLambda L β → flowLambda L β ≤ 1 → 8 * M ≤ flowLambda L β ^ (-γ) →
      γ₀ / 2 ≤ γ → γ ≤ 2 * γ₀ → cg * flowLambda L β ≤ flowG L β →
      pairMass L β 1 ≤ ENNReal.ofReal (R * flowLambda L β) →
      pairMass L β 2 ≤ ENNReal.ofReal (R * flowLambda L β ^ (1 + 1/2000 : ℝ)) →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let onCycle := fun j => Relation.ReflTransGen
          (fun a b => ∃ k, k ≠ j ∧ ((u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a))) (u j) (w j)
        let full := exposureG L β (graph (fun _ => false)) root a
          (withCutoff L β (graph (fun _ => false)) a γ fun _ _ _ _ => 1)
        ((∃ j, onCycle j) → full ≤ C * lam ^ (1 - 30 * s * γ)) ∧
        ((∀ j, onCycle j) → v + 1 ≤ s → full ≤ C * lam ^ (1 + 1 / 2000 - 30 * s * γ)) := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hR' := zero_lt_one.trans_le hR
  choose f hf hfix hcard using spanning u w loopless connected
  let G := fun e => contact (u ∘ f e) (w ∘ f e)
  have hgen (e : Fin s) := hist_genuine hs (u := u ∘ f e) (w := w ∘ f e) (fun j => loopless _)
    (hf e) a hd hγ₀ (show (0 : ℝ) < 1 + 2 by norm_num) hM hcg
  choose NG hG0 using hgen
  refine ⟨Finset.univ.sup NG, fun {B} hB => ?_⟩
  choose CG hCG hG using fun e => hG0 e hB
  let D := ∑ e, CG e
  have hCD (e : Fin s) : CG e ≤ D :=
    Finset.single_le_sum (f := CG) (fun e _ => (hCG e).le) (Finset.mem_univ e)
  have hD : 0 < D := (hCG ⟨0, hs⟩).trans_le (hCD _)
  refine ⟨s * (D + R), by positivity,
    fun {L β γ} hL hb hb12 hb2 hft hBf hmom hl hl' hx hg1' hg2' hglo hpair hpair2 => ?_⟩
  intro graph lam onCycle full
  have hγ : 0 < γ := by linarith
  have hflow := Auxiliary243.flowG_pos hL hb
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hmomN (e : Fin s) : ∀ k : ℕ, 1 ≤ k → k ≤ NG e →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ B :=
    fun k hk hk' => hmom k hk (hk'.trans (Finset.le_sup (f := NG) (Finset.mem_univ e)))
  have htG (e : Fin s) (p : Fin v) : exposureG L β (G e) p a (withCutoff L β (G e) a γ
      (fun _ A _ _ => if exception (G e) L β γ A then 1 else 0)) ≤ D * lam ^ (1 + 2 : ℝ) := by
    refine le_trans (le_of_eq ?_) ((hG e p hL hb hb12 hb2 hft hBf (hmomN e) hl hl' hx hg1' hg2'
      hglo rfl rfl).trans (mul_le_mul_of_nonneg_right (hCD e) (Real.rpow_nonneg hl.le _)))
    congr 2
    funext η A ℓ t
    split_ifs with h h' h' <;> first | rfl | exact (h' h).elim | exact (h h').elim
  have hleaf : ∀ A, good L β γ A →
      (∑' y, ENNReal.ofReal (attachWeight L A y) *
        percolationMeasure L β {ω | y ∉ A ∧ ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤
          ((clusterOff A ω y).encard : ℝ≥0∞)}) ≤
          ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * γ)) := by
    intro A hA
    obtain ⟨h1, h2, h3⟩ := hA
    have hne : A.Nonempty := by
      rcases Finset.eq_empty_or_nonempty A with rfl | h
      · have : normalizedVolume L β (∅ : Finset (Fin 6 → ℤ)) = 0 := by
          simp [normalizedVolume]
        have := Real.rpow_pos_of_pos hl γ
        linarith
      · exact h
    refine (Auxiliary1205.unmarked hb hflow hl γ A hne).trans (ENNReal.ofReal_le_ofReal ?_)
    have hZ0 : 0 ≤ normalizedVolume L β A := by
      unfold normalizedVolume; positivity
    have hD0 : 0 ≤ attachRate L β 1 A := by
      unfold attachRate
      exact div_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (mul_nonneg hflow.le (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
    have hD1 : attachRate L β 1 A ≤ flowLambda L β ^ (-3 * γ) := (le_max_left _ _).trans h3
    have he : flowLambda L β ^ (-5 * γ) = flowLambda L β ^ (-γ) * flowLambda L β ^ (-γ) *
        flowLambda L β ^ (-3 * γ) := by
      rw [← Real.rpow_add hl, ← Real.rpow_add hl]; congr 1; ring
    rw [he]
    have hgc := mul_pos hflow hχ
    have hlg := Real.rpow_pos_of_pos hl (-γ)
    calc flowG L β * chiReal L β * flowLambda L β ^ (-γ) * normalizedVolume L β A *
          attachRate L β 1 A
        ≤ flowG L β * chiReal L β * flowLambda L β ^ (-γ) * flowLambda L β ^ (-γ) *
          flowLambda L β ^ (-3 * γ) := by gcongr
      _ = _ := by ring
  have hedge : ∀ A B : Finset (Fin 6 → ℤ),
      mergeRate L A B ≤ ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)) →
      mergeRate L A B ≤ ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * γ)) :=
    fun A B h => h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hl hl' (by linarith)) (by positivity)))
  have hcost : lam ^ (-8 * γ) * (lam ^ (-5 * γ)) ^ s ≤ lam ^ (-(5 * s + 8 : ℝ) * γ) := by
    apply le_of_eq
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_add hl]
    congr 1; ring
  have h (k : ℕ) (q : ℝ) (hq : q ≤ 2) (hk : v + (k + 1) ≤ s + 2)
      (hp : pairMass L β k ≤ ENNReal.ofReal (R * lam ^ (q - (25 * s - 8) * γ))) :
      full ≤ s * (D + R) * lam ^ (q - 30 * s * γ) := by
    refine (rewire u w hs a root f hfix hf hb hflow γ).trans ?_
    rw [mul_assoc, show (s : ℝ) * ((D + R) * lam ^ (q - 30 * s * γ)) =
      ∑ _ : Fin s, (D + R) * lam ^ (q - 30 * s * γ) by simp]
    apply Finset.sum_le_sum
    intro e _
    have hc : core (G e) L β γ (R * lam ^ (q - (25 * s - 8) * γ)) := by
      let J : Finset (Fin s) := Finset.univ.filter fun j => f e j = e
      have hk' : k + 1 ≤ J.card := Nat.le_of_add_le_add_left (hk.trans (hcard e))
      refine parallel_core (G e) (u e) (w e) (loopless e) hl hl' hz hγ J ?_ hk' hp hflow hχ hedge
      intro j hj
      change Fin s at j
      have hj' : f e j = e := (Finset.mem_filter.mp (show j ∈ J from hj)).2
      exact congrArg (fun i => (u i, w i)) hj'
    apply exponent_step hl hl' hγ one_pos hD hq hR hcost
    exact core_transfer (G e) rfl (hf e) root a hd' hb hγ hl hl' hflow
      hleaf hedge (htG e) (mul_nonneg hR'.le (Real.rpow_nonneg hl.le _)) hc
  have hbudget : 0 ≤ (25 * (s : ℝ) - 8) * γ := mul_nonneg (by linarith) hγ.le
  have widen {k : ℕ} {q q' : ℝ} (hb : q' - (25 * (s : ℝ) - 8) * γ ≤ q)
      (hp : pairMass L β k ≤ ENNReal.ofReal (R * lam ^ q)) :
      pairMass L β k ≤ ENNReal.ofReal (R * lam ^ (q' - (25 * (s : ℝ) - 8) * γ)) :=
    hp.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hl hl' hb) hR'.le))
  refine ⟨fun hcy => h 1 1 (by norm_num) (by have := cycle_card u w loopless connected hcy; omega)
    (widen (sub_le_self _ hbudget) (by simpa only [Real.rpow_one] using hpair)), ?_⟩
  intro _ hv
  exact h 2 _ (by norm_num) (by omega) (widen (sub_le_self _ hbudget) hpair2)

end Auxiliary2701
end Z6
