module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Contact.Smooth
public import Z6.TwoPoint.Switching
public import Z6.TwoPoint.Gauss

/-!
# The upper bound by the independent smoothing
Source: `tp:smooth`, step 3.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Contact

/-- The rare term at one time. Source: `eq:tp-paid`. -/
theorem rare_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : Subcritical L β) (hξ : 0 < corrLength L β)
    (hG : 0 < flowG L β) {h B δ D : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hD : 0 < D)
    (hp : ∀ u, 0 ≤ rarePiece L β h u ∧ rarePiece L β h u ≤ normalizedTwoPoint L β u)
    (hps : (∑' u, rarePiece L β h u) ≤ δ)
    (hw : WeakBound (corrLength L β ^ 6) B (normalizedTwoPoint L β)) {x : Pt}
    (hx : 3 * Real.sqrt 6 * L < rad x) (hm : ∀ u, rad x / 3 ≤ rad u → scaledMu L β u ≤ D) :
    rareTerm L β h x ≤ 2 * (flowG L β)⁻¹ * (D*δ + (1+B) * D^(3/4 : ℝ) * δ^(1/4 : ℝ)) := by
  set K := D*δ + (1+B) * D^(3/4 : ℝ) * δ^(1/4 : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hμ := hasSum_mu hb
  have h0 := normalizedTwoPoint_nonneg L β
  have hr : 0 < rad x := lt_of_le_of_lt (by positivity) hx
  have hJ0 : ∀ v, 0 ≤ interaction L v := Bridge.interaction_nonneg L
  have hJs : Summable (interaction L) := Bridge.summable_interaction L
  have hJ1 : ∑' v, interaction L v = 1 := tsum_interaction_real hL
  have hstep : ∀ v, interaction L v * (corrLength L β ^ 6 *
      latticeConv (rarePiece L β h) (normalizedTwoPoint L β) (x - v)) ≤ interaction L v * K := by
    intro v
    by_cases hv : interaction L v = 0
    · rw [hv, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hJ0 v)
    refine (longLeg (normalizedTwoPoint L β) (rarePiece L β h) h0 hμ hp (corrLength L β ^ 6) B
      (rad x) D δ 1 (by positivity) hB hD hδ one_pos hw hps hm ?_ (x - v) ?_).1
    · rw [← hμ.tsum_eq]
      refine Summable.tsum_le_tsum (fun u => ?_) ?_ hμ.summable
      · split_ifs; exacts [le_rfl, h0 u]
      · refine Summable.of_nonneg_of_le (fun u => ?_) (fun u => ?_) hμ.summable
        · split_ifs; exacts [h0 u, le_rfl]
        · split_ifs; exacts [le_rfl, h0 u]
    · have a1 := rad_step hv
      have a2 := rad_le_add x v
      linarith
  have hc0 : ∀ y, 0 ≤ latticeConv (rarePiece L β h) (normalizedTwoPoint L β) y := fun y =>
    tsum_nonneg fun u => mul_nonneg (hp u).1 (h0 _)
  have hsumK : Summable fun v => interaction L v * K := hJs.mul_right K
  have hsum := hsumK.of_nonneg_of_le (fun v => mul_nonneg (hJ0 v)
    (mul_nonneg (by positivity) (hc0 (x - v)))) hstep
  have h1 := hsum.tsum_le_tsum hstep hsumK
  rw [tsum_mul_right, hJ1, one_mul] at h1
  have h2 : corrLength L β ^ 6 * latticeConv (interaction L)
      (latticeConv (rarePiece L β h) (normalizedTwoPoint L β)) x ≤ K := by
    refine le_trans (le_of_eq ?_) h1
    rw [latticeConv, ← tsum_mul_left]
    exact tsum_congr fun v => by ring
  rw [rareTerm, mul_assoc (2 * (flowG L β)⁻¹)]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

end Z6.TwoPoint.Contact
end
