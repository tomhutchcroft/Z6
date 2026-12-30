module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import all Z6.Proofs.SmallClusterDoubleMarkedCycle
import all Z6.Proofs.DoubleMarkedCycleSeededRegionV2
import Z6.Proofs.DoubleMarkCycleSwitching
import Z6.Proofs.CatalogueHistoryUnseededAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.LastVisitExitWeightBounds
import Z6.Proofs.DeletedPivotalScaledShellMomentsAux

/-! # The doubly marked cycle at one point of a coarse history -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary2836

open Auxiliary1037 Auxiliary2486

private noncomputable def reassoc :
    (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin 1 → ℝ≥0∞) ≃ᵐ ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodAssoc)

/-- Large region: `Z_A > j ^ (-ν)`, `Z_H ≥ j ^ ν`, from the all-power tail. -/
private theorem large_part {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {r : ℕ} [NeZero r] (hr : 6 ≤ r)
    {j ν c₀ Ct : ℝ} (hj : 0 < j) (hb1 : 1 / 2 ≤ (b : ℝ)) (hc₀ : 0 < c₀)
    (hCt : 0 ≤ Ct) (hlo : c₀ * j ≤ flowLambda L b)
    (htail : ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞)),
      (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
        Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
        (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) =
          rootBracket L b (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b))
                  (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b))
                  (mergeRate L A C / ENNReal.ofReal (flowG L b * chiReal L b))) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)) →
      (∀ (i : Fin 1) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
        (∫⁻ p, F (p.2.2.2 i) ∂μ) =
          rootBracket L b (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) *
                ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                  ENNReal.ofReal (interaction L (x.1 - u.1)) *
                    ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) /
                      (flowG L b * chiReal L b /
                        (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)))))) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)) →
      (∫⁻ p in {p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) |
          ENNReal.ofReal (j ^ (-ν)) < 1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i},
        (1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i) ^ (((r - 2 + 1 : ℕ) : ℝ)) *
          p.2.2.1 ^ (1 : ℝ) * ENNReal.ofReal (flowG L b ^ (-(0 : ℝ))) ∂μ) ≤
        ENNReal.ofReal (Ct * j ^ (2 : ℝ))) :
    cyc L b (0 : Fin r) (test (large L b (j ^ ν))) ≤
      ENNReal.ofReal ((2 ^ (r - 2) * 2 * Ct / c₀) * j ^ (1 - ν)) := by
  let k := r - 2
  have hl : 0 < flowLambda L b := (mul_pos hc₀ hj).trans_le hlo
  have hG : 0 < flowG L b := Auxiliary226.flow_pos hL hb
  have hχ := Auxiliary214.chiReal_pos' hb
  have hz := Auxiliary214.zetaReal_pos' hb
  have hb0' : 0 < (b : ℝ) := by linarith
  have hb0 : 0 < b := by exact_mod_cast hb0'
  have hn : 0 < clockScale L b :=
    div_pos (mul_pos hG hχ) (Auxiliary529.switchingFactor_pos L b hL hb0')
  have hd : 0 < j ^ ν := Real.rpow_pos_of_pos hj ν
  obtain ⟨μ, hμ⟩ := joint (L := L) hb
  have htail' : (∫⁻ p, Auxiliary1037.tail k (ENNReal.ofReal (j ^ ν)⁻¹) (flowG L b) p ∂μ) ≤
      ENNReal.ofReal (Ct * j ^ (2 : ℝ)) := by
    have h := htail (μ.map reassoc) (fun F _ => by
        rw [lintegral_map_equiv]
        exact (hμ _).trans (shape_marginal L b fun A B =>
          F ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b))
            ((B.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b))
            (mergeRate L A B / ENNReal.ofReal (flowG L b * chiReal L b))))
      (fun i F _ => by
        rw [lintegral_map_equiv]
        exact hμ _)
    refine le_trans (le_of_eq ?_) ((lintegral_indicator_le _ _).trans h)
    rw [lintegral_map_equiv]
    refine lintegral_congr fun p => ?_
    have e1 : (j ^ ν)⁻¹ = j ^ (-ν) := (Real.rpow_neg hj.le ν).symm
    simp only [Auxiliary1037.tail, e1, Set.indicator_apply, Set.mem_ofPred_eq, neg_zero, Real.rpow_zero]
    rfl
  rw [show cyc L b (0 : Fin r) (test (large L b (j ^ ν))) =
      (ENNReal.ofReal (flowLambda L b))⁻¹ * two L b (switched L b k (large L b (j ^ ν))) from
    double_mark_cycle_switching L hL b hb0 hb r (by omega) _]
  refine le_trans (mul_le_mul' le_rfl ((large_bound hn hz k hd).trans (mul_le_mul' le_rfl
    ((two_tail hG hχ hn k _ μ hμ).trans (mul_le_mul' le_rfl htail'))))) ?_
  have h2 : (2 : ℝ≥0∞) ^ k * 2 = ENNReal.ofReal ((2 : ℝ) ^ k * 2) := by
    simp [ENNReal.ofReal_mul, ENNReal.ofReal_pow]
  rw [h2, ← ENNReal.ofReal_inv_of_pos hl, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hli : (flowLambda L b)⁻¹ ≤ (c₀ * j)⁻¹ := inv_anti₀ (by positivity) hlo
  calc
    _ ≤ (c₀ * j)⁻¹ * ((j ^ ν)⁻¹ * ((2 : ℝ) ^ k * 2 * (Ct * j ^ (2 : ℝ)))) :=
      mul_le_mul_of_nonneg_right hli (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hj, Real.rpow_one, Real.rpow_two]
      field_simp
      exact mul_comm _ _

/-- Middle region: `Z_H ≥ j ^ ν`, `Z_A ≤ j ^ (-ν)`, resolved into seeded cycles. -/
private theorem middle_part {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {r : ℕ} [NeZero r] {j γ C7 : ℝ} (hj : 0 < j)
    (hseed : ∀ jj : Fin r, jj ≠ 0 →
      rootBracket L b (fun ω K => ∑' q : cycleTuples r ω K, cycleWeight L q.val *
          (∏ jp, ((q.val jp).encard : ℝ≥0∞) ^ markVector [0, jj] jp) *
          (if ∃ i, normalizedVolume L b (q.val i) < j ^ γ then 1 else 0)) /
        ENNReal.ofReal (cycleUnitU L b r *
          zetaReal L b ^ (((∑ jp, markVector [0, jj] jp : ℕ) : ℤ) - 2)) ≤
      ENNReal.ofReal (C7 * j ^ (γ / 16))) :
    cyc L b (0 : Fin r) (middle L b (j ^ γ) (j ^ (γ / 64))) ≤
      ENNReal.ofReal ((Fintype.card {jj : Fin r // jj ≠ 0} : ℝ) * C7 * j ^ (γ / 32)) := by
  have hz := Auxiliary214.zetaReal_pos' hb
  have point (q : Fin r → Set (Fin 6 → ℤ))
      (hq : j ^ (γ / 64) ≤ normalizedVolume L b (rest q) ∧
        normalizedVolume L b (q 0) ≤ j ^ (-(γ / 64))) :=
    volume_comparison (q 0) (rest q) hj hz hq.1 hq.2
  let f := fun jj : {jj : Fin r // jj ≠ 0} =>
    rootBracket L b (fun ω K => ∑' q : cycleTuples r ω K, cycleWeight L q.val *
        (∏ jp, ((q.val jp).encard : ℝ≥0∞) ^ markVector [0, jj.val] jp) *
        (if ∃ i, normalizedVolume L b (q.val i) < j ^ γ then 1 else 0)) /
      ENNReal.ofReal (cycleUnitU L b r *
        zetaReal L b ^ (((∑ jp, markVector [0, jj.val] jp : ℕ) : ℤ) - 2))
  calc
    _ ≤ ENNReal.ofReal (j ^ (-(γ / 64) - γ / 64)) * ∑ jj, f jj := by
      unfold cyc middle f
      rw [← Real.rpow_neg hj.le]
      simp only [sum_markVector, List.length_cons, List.length_nil]
      exact bracket_bound (r := r) hb _ _ ENNReal.ofReal_ne_top
        (fun q => cycleWeight L q * (∏ i, ((q i).encard : ℝ≥0∞) ^ markVector [0, 0] i) *
          (if (∃ i, normalizedVolume L b (q i) < j ^ γ) ∧
            (j ^ (γ / 64) ≤ normalizedVolume L b (rest q) ∧
              normalizedVolume L b (q 0) ≤ j ^ (-(γ / 64))) then 1 else 0))
        (fun (jj : {jj : Fin r // jj ≠ 0}) q => cycleWeight L q *
          (∏ i, ((q i).encard : ℝ≥0∞) ^ markVector [0, jj.val] i) *
          (if ∃ i, normalizedVolume L b (q i) < j ^ γ then 1 else 0))
        (fun q => split_tuple L q _ _ _ (point q))
    _ ≤ _ := scale_seeded hj f fun jj => hseed jj.val jj.property

/-- cyc:small-unseeded at one point of the coarse history: the cycle with both marks at one position,
on the event that some piece has `Z < j ^ γ`, is at most `C j ^ (γ / 320)` in cycle units. The
caller supplies, at the point, the block facts, the pair moments `E_p Y²` and `E_p Z ^ m`, the
two-distinct-mark estimate (cyc:small-genuine#on-history) and the all-power tail
(cyc:pair-tails#on-history). -/
theorem double_point (r : ℕ) [NeZero r] (hr : 6 ≤ r) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (K M c₀ D₁ D₂ C7 Ct : ℝ) (m : ℕ) (hm : 4 * (128 / γ) ≤ m) (hK : 0 ≤ K) (hc₀ : 0 < c₀)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hC7 : 0 ≤ C7) (hCt : 0 ≤ Ct) :
    ∃ C > (0 : ℝ), ∀ (L : ℕ), 1 ≤ L → ∀ (b : ℝ≥0), (b : ℝ≥0∞) < criticalIntensity L →
      ∀ j : ℝ, 0 < j → j ≤ 1 → 1 / 2 ≤ (b : ℝ) → c₀ * j ≤ flowLambda L b →
      c₀ ≤ flowG L b → flowB L b ≤ M → lossP L b < ⊤ →
      ((lossP L b).toReal + lossQ L b) / (flowG L b ^ 2 * chiReal L b ^ 3) ≤ K * j →
      Auxiliary415.pairNum L b (fun A C =>
          (mergeRate L A C / ENNReal.ofReal (flowG L b * chiReal L b)) ^ 2) /
        ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤ ENNReal.ofReal D₁ →
      Auxiliary415.pairNum L b (fun A C =>
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ (m : ℝ) +
          ((C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ (m : ℝ)) /
        ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤ ENNReal.ofReal D₂ →
      (∀ jj : Fin r, jj ≠ 0 →
        rootBracket L b (fun ω K => ∑' q : cycleTuples r ω K, cycleWeight L q.val *
            (∏ jp, ((q.val jp).encard : ℝ≥0∞) ^ markVector [0, jj] jp) *
            (if ∃ i, normalizedVolume L b (q.val i) < j ^ γ then 1 else 0)) /
          ENNReal.ofReal (cycleUnitU L b r *
            zetaReal L b ^ (((∑ jp, markVector [0, jj] jp : ℕ) : ℤ) - 2)) ≤
        ENNReal.ofReal (C7 * j ^ (γ / 16))) →
      (∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞)),
        (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
          Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
          (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) =
            rootBracket L b (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                  mergeRate L A C * F ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b))
                    (((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b))
                    (mergeRate L A C / ENNReal.ofReal (flowG L b * chiReal L b))) /
              ENNReal.ofReal (flowG L b * chiReal L b ^ 2)) →
        (∀ (i : Fin 1) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
          (∫⁻ p, F (p.2.2.2 i) ∂μ) =
            rootBracket L b (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) *
                  ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                    ENNReal.ofReal (interaction L (x.1 - u.1)) *
                      ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) /
                        (flowG L b * chiReal L b /
                          (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)))))) /
              ENNReal.ofReal (flowG L b * chiReal L b ^ 2)) →
        (∫⁻ p in {p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin 1 → ℝ≥0∞) |
            ENNReal.ofReal (j ^ (-(γ / 64))) < 1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i},
          (1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i) ^ (((r - 2 + 1 : ℕ) : ℝ)) *
            p.2.2.1 ^ (1 : ℝ) * ENNReal.ofReal (flowG L b ^ (-(0 : ℝ))) ∂μ) ≤
          ENNReal.ofReal (Ct * j ^ (2 : ℝ))) →
      ∀ i : Fin r,
        rootBracket L b (fun ω K => ∑' q : cycleTuples r ω K, cycleWeight L q.val *
            (∏ jp, ((q.val jp).encard : ℝ≥0∞) ^ markVector [i, i] jp) *
            (if ∃ i, normalizedVolume L b (q.val i) < j ^ γ then 1 else 0)) /
          ENNReal.ofReal (cycleUnitU L b r *
            zetaReal L b ^ (((∑ jp, markVector [i, i] jp : ℕ) : ℤ) - 2)) ≤
        ENNReal.ofReal (C * j ^ (γ / 320)) := by
  have hν : 0 < γ / 64 := by positivity
  have hp1 : 1 ≤ 128 / γ := by rw [le_div_iff₀ hγ]; linarith
  have hpν : 2 / (γ / 64) ≤ 128 / γ := le_of_eq (by field_simp; ring)
  obtain ⟨Cs, hCs, hsh⟩ := shell_sum r hr (128 / γ) (γ / 64) K M c₀ D₁ D₂ m hp1 hm hpν hν
    hK hc₀ hD₁ hD₂
  let k := r - 2
  let N := (Fintype.card {jj : Fin r // jj ≠ 0} : ℝ)
  refine ⟨N * C7 + 2 ^ k * 2 * Ct / c₀ + Cs + 1, by positivity, ?_⟩
  intro L hL b hb j hj hj1 hb1 hlo hG0 hM hP hQ hY2 hZ hseed htail i
  have hl : 0 < flowLambda L b := (mul_pos hc₀ hj).trans_le hlo
  have hG : 0 < flowG L b := Auxiliary226.flow_pos hL hb
  have hχ := Auxiliary214.chiReal_pos' hb
  have hz := Auxiliary214.zetaReal_pos' hb
  have hb0' : 0 < (b : ℝ) := by linarith
  have hb0 : 0 < b := by exact_mod_cast hb0'
  have hn : 0 < clockScale L b :=
    div_pos (mul_pos hG hχ) (Auxiliary529.switchingFactor_pos L b hL hb0')
  have hsmall : (∑' t, cyc L b (0 : Fin r) (test (band L b (dyad (j ^ (γ / 64)) t)))) ≤
      ENNReal.ofReal (Cs * j ^ (γ / 64 / 2)) := by
    refine le_trans (le_of_eq (tsum_congr fun t => ?_))
      (hsh L hL b hb j hj hj1 hb1 hlo hG0 hM hP hQ hY2 hZ)
    exact (double_mark_cycle_switching L hL b hb0 hb r (by omega) _).trans
      (band_eq hl hn k (dyad (j ^ (γ / 64)) t))
  have hmid := middle_part hb hj hseed
  have hlar := large_part hL hb hr hj hb1 hc₀ hCt hlo htail
  change cyc L b i (small L b (j ^ γ)) ≤ _
  rw [rotate hb]
  refine (split_cycle hr hb hz (j ^ γ) (j ^ (γ / 64))).trans ?_
  have p1 : j ^ (γ / 32) ≤ j ^ (γ / 320) := Real.rpow_le_rpow_of_exponent_ge hj hj1 (by linarith)
  have p2 : j ^ (1 - γ / 64) ≤ j ^ (γ / 320) :=
    Real.rpow_le_rpow_of_exponent_ge hj hj1 (by linarith)
  have p3 : j ^ (γ / 64 / 2) ≤ j ^ (γ / 320) := Real.rpow_le_rpow_of_exponent_ge hj hj1 (by linarith)
  have hjp : 0 < j ^ (γ / 320) := Real.rpow_pos_of_pos hj _
  have hN : 0 ≤ N := by positivity
  calc
    _ ≤ ENNReal.ofReal (N * C7 * j ^ (γ / 32)) +
        ENNReal.ofReal ((2 ^ (r - 2) * 2 * Ct / c₀) * j ^ (1 - γ / 64)) +
        ENNReal.ofReal (Cs * j ^ (γ / 64 / 2)) := add_le_add (add_le_add hmid hlar) hsmall
    _ ≤ ENNReal.ofReal (N * C7 * j ^ (γ / 320)) +
        ENNReal.ofReal ((2 ^ (r - 2) * 2 * Ct / c₀) * j ^ (γ / 320)) +
        ENNReal.ofReal (Cs * j ^ (γ / 320)) := by
      gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith

end Auxiliary2836

end Z6
