module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Statements.IsISELaw
public import Z6.Proofs.IndividualOpenPathLawsOnHistoryOfInputsAux2
public import Z6.Proofs.IndividualOpenPathLawsOnHistoryThinAux
public import Z6.Proofs.IndividualOpenPathLawsOnHistoryThinAux3
import Z6.Assembly.DeficitPositivity
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Foundations.FlowVariables

/-!
# Thinned transforms of the open path on a history window

Proof. At a window point the history block gives the rates, the variance, the positive loss, the
moments, the clock inverse bound and `1/2 ≤ β` at every window parameter, and the window comparisons
(`h_scale_window_comparisons_on_history` with `W = 1`) give the look-back points on two units of
time together with the ratios of `G` and `ζ`. These are the look-back data `Look` of `thin_point`
(IndividualOpenPathLawsOnHistoryThinAux3), which applies the argument of
`open_path_thinned_pivotal_transforms_of_inputs` at that point with the pivotal moment bound
(`h_pivotal_volume_moment_bound`) and the future volume transport (`h_future_volume_transport`) at
that point.
-/

@[expose] public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2786

/-- The thinned transforms of order `k` on the history window. -/
theorem thin_fam
    (h_scale_window_comparisons_on_history : Auxiliary2786.WindowPrem)
    (h_future_volume_transport : Auxiliary2786.FuturePrem)
    (h_pivotal_volume_moment_bound : Auxiliary2786.PivPrem)
    (k : ℕ) {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2762.ThinQ k) := by
  intro M
  obtain ⟨Jw, hJw, Kw, hKw, Cw, hCw, jw, hjw, Hw⟩ :=
    h_scale_window_comparisons_on_history 1 zero_le_one K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair Csmall
      Cpiv M
  obtain ⟨D, hD⟩ := h_pivotal_volume_moment_bound (2 * (k + 1)) (by omega)
  obtain ⟨Cf, -, hf⟩ := h_future_volume_transport (1 / 2) (by norm_num)
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = 1 + ∑ i ∈ Finset.range (2 * (k + 1) + 3), |Cmom i| :=
    ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [hB_def]
    have := Finset.sum_nonneg (s := Finset.range (2 * (k + 1) + 3))
      (fun i _ => abs_nonneg (Cmom i))
    linarith
  have hBi : ∀ i < 2 * (k + 1) + 3, Cmom i ≤ B := by
    intro i hi
    rw [hB_def]
    have := Finset.single_le_sum (f := fun i => |Cmom i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 hi)
    linarith [le_abs_self (Cmom i)]
  have hC1 : (0 : ℝ) < C₀ + 1 := by linarith
  have hp2 : (0 : ℝ) < 100 * (C₀ + 1) := mul_pos (by norm_num) hC1
  have hp3 : (0 : ℝ) < (18 * C₀ + 2) * (C₀ + 1) := mul_pos (by linarith) hC1
  have hp4 : (0 : ℝ) < (C₀ + 1) ^ 2 := pow_pos hC1 2
  have hp6 : (0 : ℝ) < 4 * Cw ^ 2 := mul_pos (by norm_num) (pow_pos hCw 2)
  have hCpos : 0 < thinC k C₀ Cw (max 2 M) B D := by
    have hX : 0 ≤ (6 * B + 4 * (18 * C₀ + 2) + 4 + 2 * (2 * Cw)) * (C₀ + 1) :=
      mul_nonneg (by linarith) hC1.le
    have hY : 0 ≤ |D| * (2 * max 2 M) ^ (2 * (k + 1)) * Real.sqrt (1 + B) := by
      have : 0 ≤ 2 * max 2 M := by linarith [le_max_left 2 M]
      positivity
    simp only [thinC]
    linarith
  refine ⟨max Jw (2 * (k + 1) + 2), le_trans hJw (le_max_left _ _), Kw + 3, by linarith,
    thinC k C₀ Cw (max 2 M) B D, hCpos,
    min jw (min (Real.exp (-3)) (min (1 / (100 * (C₀ + 1)))
      (min (1 / ((18 * C₀ + 2) * (C₀ + 1))) (min (1 / (C₀ + 1) ^ 2) (1 / (4 * Cw ^ 2)))))),
    ⟨?_, ?_⟩, ?_⟩
  · exact lt_min hjw.1 (lt_min (Real.exp_pos _) (lt_min (one_div_pos.mpr hp2)
      (lt_min (one_div_pos.mpr hp3) (lt_min (one_div_pos.mpr hp4) (one_div_pos.mpr hp6)))))
  · exact lt_of_le_of_lt (min_le_left _ _) hjw.2
  intro L a b j β hL hjj ctx
  obtain ⟨hab, hj, h1b, blk, small, ⟨βa, hSa, hta⟩, hS, hwin⟩ := ctx
  -- smallness of j
  have hjw' : j < jw := lt_of_lt_of_le hjj (min_le_left _ _)
  have hje : j ≤ Real.exp (-3) :=
    hjj.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hj2 : j * (100 * (C₀ + 1)) ≤ 1 := (le_div_iff₀ hp2).mp
    (hjj.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hj3 : j * ((18 * C₀ + 2) * (C₀ + 1)) ≤ 1 := (le_div_iff₀ hp3).mp
    (hjj.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hj4 : j * (C₀ + 1) ^ 2 ≤ 1 := (le_div_iff₀ hp4).mp
    (hjj.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hj6 : j * (4 * Cw ^ 2) ≤ 1 := (le_div_iff₀ hp6).mp
    (hjj.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have hj1 : j < 1 := hjw'.trans hjw.2
  have hlog3 : 3 ≤ Real.log (1 / j) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hj]
    calc Real.exp 3 * j ≤ Real.exp 3 * Real.exp (-3) :=
          mul_le_mul_of_nonneg_left hje (Real.exp_pos 3).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hε : Cw * j * Real.log (1 / j) ≤ 1 := by
    have hsq := Auxiliary624.log_coupling_bound hj
    have hs : Real.sqrt j ^ 2 = j := Real.sq_sqrt hj.le
    have hx2 : (2 * Cw * Real.sqrt j) ^ 2 ≤ 1 := by
      rw [mul_pow, hs]; nlinarith
    have h2 : 2 * Cw * Real.sqrt j ≤ 1 := by
      nlinarith [sq_nonneg (2 * Cw * Real.sqrt j - 1)]
    calc Cw * j * Real.log (1 / j) = Cw * (j * Real.log (1 / j)) := by ring
      _ ≤ Cw * (2 * Real.sqrt j) := mul_le_mul_of_nonneg_left hsq hCw.le
      _ = 2 * Cw * Real.sqrt j := by ring
      _ ≤ 1 := h2
  -- the window point
  have ha0 : 0 ≤ a := by
    rw [← hta]; exact flowTime_nonneg (by simpa using hSa.1)
  have hKw3 : 0 < Kw + 3 := by linarith
  have hKw' : a + Kw * Real.log (1 / j) ≤ flowTime L β := le_trans (by nlinarith) hwin
  have ht : 2 < flowTime L β := by
    nlinarith [mul_le_mul_of_nonneg_left hlog3 hKw3.le]
  have hJw' : Jw ≤ max Jw (2 * (k + 1) + 2) := le_max_left _ _
  obtain ⟨hlook, -, -, -⟩ := Hw L hL a b j hab hj hjw' h1b
    (fun β' hS' => Auxiliary2721.blkAt_mono hJw' (blk β' hS')) small βa hSa hta β hS hKw'
  have hGβ := Auxiliary243.flowG_pos hL hS.1
  have look : Look C₀ Cw j L β := by
    intro b' hb' htb
    have hlb : flowTime L β - flowTime L b' ≤ 1 * Real.log (1 / j) := by linarith
    obtain ⟨hSb, -, hGr, -, hζ⟩ := hlook b' hb' hlb
    obtain ⟨-, -, -, -, -, -, -, h8, h9, -, h11, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -⟩ := blk b' hSb
    have hb'r : ENNReal.ofReal (b' : ℝ) < criticalIntensity L := by simpa using hSb.1
    have hGb := Auxiliary243.flowG_pos hL hSb.1
    have hχb := chiReal_pos hb'r
    have hQ := (deficit_positivity hL hSb.1).2.2.2.2.2.2.2.2
    have hv := abs_nonneg (vRate L b')
    have hu := abs_nonneg (uRate L b')
    have hg := abs_nonneg (gRate L b')
    have hd := abs_nonneg (timeDeriv L (flowLambda L) b' / flowLambda L b')
    refine ⟨by linarith, by linarith, (le_self_add.trans le_self_add).trans h9, ?_, ?_, ?_⟩
    · have hpos : 0 < flowG L b' ^ 2 * chiReal L b' ^ 3 := by positivity
      rw [div_le_iff₀ hpos] at h11
      linarith
    · have h' : flowG L b' / flowG L β ≤ 2 := by linarith [(abs_le.mp hGr).2]
      rw [div_le_iff₀ hGβ] at h'
      linarith
    · calc _ ≤ Cw * j * Real.log (1 / j) := hζ
        _ = Cw * (j * Real.log (1 / j)) := by ring
  obtain ⟨-, -, -, -, -, -, hflowB, -, -, -, -, h12, -, -, h15, h16, -, -, -, -, -, -, -, -, -,
    -, -⟩ := blk β hS
  have hinv : (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ j := by
    have hj20 : j ^ 20 ≤ j := pow_le_of_le_one hj.le hj1.le (by norm_num)
    have e : (entryJ L)⁻¹ = (rangeCount L : ℝ) := by simp [entryJ]
    rw [e] at h15
    linarith
  have hvol : ∀ i ≤ 2 * (k + 1) + 1, volumeBiased L β (fun A =>
      ENNReal.ofReal (normalizedVolume L β A) ^ i) ≤ ENNReal.ofReal B := by
    intro i hi
    rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hS.1 i]
    apply ENNReal.ofReal_le_ofReal
    have h := (h16 (i + 1) (by omega)
      ((show i + 1 ≤ 2 * (k + 1) + 2 by omega).trans (le_max_right _ _))).2.1
    simp only [Nat.add_sub_cancel] at h
    exact h.trans (hBi (i + 1) (by omega))
  have hβ0 : 0 < β := NNReal.coe_pos.mp (by linarith)
  exact thin_point k hL hS.1 h12 hC₀ hCw (le_max_left 2 M) hB hj hj2 hj3 hj4 ht hinv
    (hflowB.trans (le_max_right 2 M)) look hvol (hD L hL β hβ0 ∅ 0 hS.1)
    (fun s hs hsl => ⟨(((hf L hL s β hs hS.1).2.2.2.2.2 hsl).2.2).1,
      (((hf L hL s β hs hS.1).2.2.2.2.2 hsl).2.2).2.1⟩)

end Auxiliary2786
end Z6
