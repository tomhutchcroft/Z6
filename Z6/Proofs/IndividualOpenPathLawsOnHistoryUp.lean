module

public import Mathlib
public import Z6.Proofs.IndividualOpenPathLawsOnHistoryOfInputsAux
public import Z6.Proofs.IndividualOpenPathLawsOnHistoryUpAux
import Z6.Proofs.IndividualOpenPathLawsOnHistoryUpAux2
import Z6.Proofs.IndividualOpenPathLawsOnHistoryUpAux3

/-!
# Alternating and marked-path upper bounds on a history window

* `alt_fam`: the upper bounds of the alternating open-path masses on the window, from the
  Hilbert-Schmidt hypothesis at powers `0, 0, 1`, the moment generator and the marked attachment
  means, with the block clauses `c₀ ≤ G`, `eta1 ≤ C₀ j`, `|vRate| ≤ C₀ j`.
* `up_fam`: the upper bound of each marked path on the window, from `alt_fam`, the positive
  sandwich, the shared-boundary bound at `Γ = gam n` and the small-piece bound `SmallPrem` at `Γ =
  gam n`.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2787

set_option linter.unusedVariables false in
/-- The upper bounds of the alternating open-path masses on the window. -/
theorem alt_fam
    (h_scale_window_comparisons_on_history : Auxiliary2787.WindowPrem)
    (h_alternating_volume_block_hilbert_schmidt_on_history : Auxiliary2787.HSPrem)
    (h_moment_generator : Auxiliary2787.MomentGenPrem)
    (h_marked_attachment_means : Auxiliary2787.MarkedMeansPrem)
    (n : ℕ) (hn : 2 ≤ n) (heven : Even n) {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2787.AltQ n) := by
  intro M
  obtain ⟨J, hJ, K₁, hK₁, CH, hCH, j₀, hj₀, H⟩ :=
    h_alternating_volume_block_hilbert_schmidt_on_history K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair
      Csmall Cpiv 0 0 1 18 le_rfl (by decide) M
  have hC1 : 0 < 1 / (C₀ + 1) := by positivity
  refine ⟨J, hJ, K₁, hK₁,
    (1 + (6 + CH) * (1 + c₀⁻¹)) ^ (n + 4) * (C₀ + 1) ^ (2e-5 / 4 : ℝ), by positivity,
    min j₀ (1 / (C₀ + 1)), ⟨lt_min hj₀.1 hC1, (min_le_left _ _).trans_lt hj₀.2⟩, ?_⟩
  rintro L a b j β hL hjj ⟨hab, hj, h1b, blk, small, ⟨βa, hβa, hf⟩, hβ, hwin⟩
  have hHS := H L hL a b j hab hj (hjj.trans_le (min_le_left _ _)) h1b blk small βa hβa hf β
    hβ hwin
  obtain ⟨-, -, hcG, -, -, -, -, hrate, heta, -⟩ := blk β hβ
  have hvr : |vRate L β| ≤ C₀ * j := by
    have := abs_nonneg (gRate L β)
    have := abs_nonneg (uRate L β)
    have := abs_nonneg (timeDeriv L (flowLambda L) β / flowLambda L β)
    linarith
  have heta' : eta1 L β ≤ ENNReal.ofReal (C₀ * j) := (le_self_add.trans le_self_add).trans heta
  have hs := (hHS.2 0 (fun _ => 1) (fun _ => le_rfl)).2.2.2
  exact alt_point h_moment_generator h_marked_attachment_means n hn heven hL hβ.1 hc₀ hC₀ hCH
    hj (hjj.le.trans (min_le_right _ _)) hcG heta' hvr
    (by simpa only [Nat.mul_zero, Nat.mul_one, pow_zero, one_mul, ENNReal.ofReal_one] using hs)

set_option linter.unusedVariables false in
/-- The upper bound of each marked path on the window. -/
theorem up_fam
    (h_small_cluster_seeded_cycle_and_path_on_history : Auxiliary2787.SmallPrem)
    (h_odd_first_path_shared_boundary_bound_on_history : Auxiliary2787.BoundaryPrem)
    (h_scale_window_comparisons_on_history : Auxiliary2787.WindowPrem)
    (h_cutoff_cycle_positive_sandwich : Auxiliary2787.SandwichPrem)
    (n : ℕ) (hn : 2 ≤ n) (heven : Even n) {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (halt : Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2787.AltQ n)) :
    Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2762.UpQ n) := by
  have hbd : Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (BdQ n) := by
    intro M
    obtain ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, H⟩ :=
      h_odd_first_path_shared_boundary_bound_on_history n hn (Auxiliary2762.gam n) (Auxiliary2762.gam_pos n)
        le_rfl K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall Cpiv M
    refine ⟨J, hJ, K₁, hK, C, hC, j₀, hj₀, ?_⟩
    rintro L a b j β hL hjj ⟨hab, hj, h1b, blk, small, ⟨βa, hβa, hf⟩, hβ, hwin⟩
    exact H L hL a b j hab hj hjj h1b blk small βa hβa hf β hβ hwin
  have hsm : Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2762.SmallQ 3 n (Auxiliary2762.gam n)) :=
    Auxiliary2721.fam_to_fam' (h_small_cluster_seeded_cycle_and_path_on_history 3 n ⟨by decide⟩
      (by decide) (by omega) (Auxiliary2762.gam n) (Auxiliary2762.gam_pos n) (Auxiliary2762.gam_le_one n) K₀ c₀ C₀ hK₀
      hc₀ hC₀ Cmom Cpair Csmall Cpiv)
  intro M
  obtain ⟨J, hJ, K₁, hK₁, j₀, hj₀, hj₀1, Cf, hCf, H⟩ := Auxiliary2721.fam_uniform
    (fun i : Option Bool => match i with
      | none => AltQ n
      | some true => BdQ n
      | some false => Auxiliary2762.SmallQ 3 n (Auxiliary2762.gam n))
    (fun i => by rcases i with _ | _ | _ <;> assumption) M
  have hC1 : 0 < 1 / (C₀ + 1) := by positivity
  refine ⟨J, hJ, K₁, hK₁, Cf (some false) + Cf none + Cf (some true) / Real.sqrt c₀, by
      have := hCf none
      have := hCf (some true)
      have := hCf (some false)
      positivity,
    min j₀ (1 / (C₀ + 1)), ⟨lt_min hj₀ hC1, (min_le_left _ _).trans_lt hj₀1⟩, ?_⟩
  intro L a b j β hL hjj ctx
  obtain ⟨hj, hj1, hl, hl1, hG, hβ⟩ :=
    Auxiliary2747.good_of_ctx hc₀ hC₀ (hjj.trans_le (min_le_right _ _)) ctx
  have h := H L a b j β hL (hjj.trans_le (min_le_left _ _)) ctx
  have hcG : c₀ ≤ flowG L β := by
    obtain ⟨-, -, -, blk, -, -, hS, -⟩ := ctx
    obtain ⟨-, -, hcG, -⟩ := blk β hS
    exact hcG
  exact up_point h_cutoff_cycle_positive_sandwich n hL hc₀ (hCf _) (hCf _) (hCf _) hj hj1 hl hl1
    hβ hcG (h none) (h (some true)) (h (some false))

end Auxiliary2787
end Z6
