module

public import Mathlib
public import Z6.Proofs.GenuineGraphLeafSumsAndTruncation
public import Z6.Assembly.JoiningPairMomentsAndPowerTails
public import Z6.Assembly.AttachmentShellAndPairRowTails
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Foundations.ClusterConditioning
public import Z6.Assembly.AttachmentRowMarginalAndLossBounds

/-! # Assembly of the genuine graph leaf sums and truncation -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The edge index distinguishes parallel contacts. The actual leaf cluster sum is evaluated off its
parent; prior deletions can only decrease it. -/
theorem genuine_graph_leaf_sums_and_truncation (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v)
    (loopless : ∀ j, u j ≠ w j)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4)
    (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P) (k : ℕ) (hk : 1 ≤ k)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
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
          attachMoment L β A k ≤ ENNReal.ofReal (C * Gχ * zetaReal L β ^ k * Z A / flowG L β) := by
  exact genuine_graph_leaf_sums_and_truncation_of_inputs
    joining_pair_moments_and_power_tails
    attachment_shell_and_pair_row_tails
    stopped_normalized_volume_moments
    (fun L β A x E hE => cluster_conditioning_indep L β A x hE)
    attachment_row_marginal_and_loss_bounds
    v s hs u w root loopless connected a hd hd' γ P hγ hP k hk δ M c₀ K K' hc₀ hc₁

end Z6
