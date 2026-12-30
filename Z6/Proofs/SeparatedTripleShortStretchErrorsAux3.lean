module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux

/-!
# Entry-history monotonicity and volume moments for the separated-triple errors

The provisional slope signs on `[s₀/2, T]` make `G` and `V = ζ/χ²` nonincreasing along the
intensity interval, and the normalized volume moments are written as volume moments.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary2366

theorem flowTime_mono' {L : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a ≤ flowTime L b :=
  Real.log_le_log (chiReal_pos ((ENNReal.ofReal_le_ofReal hab).trans_lt hb))
    (ENNReal.toReal_mono (susceptibility_lt_top hb).ne
      (susceptibility_mono L (Real.toNNReal_le_toNNReal hab)))

theorem antitone_of_slope {L : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a)
    (hClock : ∀ x ∈ Icc a b, 0 < derivWithin (flowTime L) (Ici 0) x)
    (hSlope : ∀ x ∈ Icc a b, timeDeriv L f x < 0) :
    AntitoneOn f (Icc a b) := by
  have hDeriv (x : ℝ) (hx : x ∈ Icc a b) : deriv f x < 0 := by
    have h := (div_lt_iff₀ (hClock x hx)).mp (hSlope x hx)
    rwa [zero_mul, derivWithin_of_mem_nhds (Ici_mem_nhds (ha.trans_le hx.1))] at h
  have hDiff (x : ℝ) (hx : x ∈ Icc a b) : DifferentiableAt ℝ f x :=
    differentiableAt_of_deriv_ne_zero (hDeriv x hx).ne
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx => (hDiff x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hDiff x (interior_subset hx)).differentiableWithinAt)
    (fun x hx => (hDeriv x (interior_subset hx)).le)

/-- On the entry history, `G` and `V` are nonincreasing in the intensity, and `G > 0`. -/
theorem entry_antitone {L : ℕ} (hL : 1 ≤ L) {δ M T : ℝ}
    (hPB : ProvisionalBounds L δ M (entryS0 L / 2) T)
    {βs βt : ℝ≥0} (hst : βs ≤ βt) (hs0 : 0 < (βs : ℝ))
    (ht : (βt : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L / 2 ≤ flowTime L βs) (htT : flowTime L βt ≤ T) :
    0 < flowG L βs ∧ flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs := by
  obtain ⟨_, hδ, _, hPB⟩ := hPB
  have ht' : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  let I := Icc (βs : ℝ) (βt : ℝ)
  have hPos (x : ℝ) (hx : x ∈ I) : 0 < x := hs0.trans_le hx.1
  have hSub (x : ℝ) (hx : x ∈ I) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht'
  have hSlopes (x : ℝ) (hx : x ∈ I) : gRate L x < 0 ∧ vRate L x < 0 := by
    have hlam : 0 < flowLambda L x := flowLambda_pos hL (hPos x hx) (hSub x hx)
    obtain ⟨hg, hv, _⟩ := hPB x (hPos x hx).le (hSub x hx)
      (hs.trans (flowTime_mono' hx.1 (hSub x hx)))
      ((flowTime_mono' hx.2 ht').trans htT)
    have hg' := (abs_le.mp hg).2
    have hv' := (abs_le.mp hv).2
    constructor
    · have : gRate L x / flowLambda L x < 0 := by linarith
      exact (div_neg_iff.mp this).elim (fun h => absurd hlam (not_lt.mpr h.2.le)) (fun h => h.1)
    · have : vRate L x / flowLambda L x < 0 := by linarith
      exact (div_neg_iff.mp this).elim (fun h => absurd hlam (not_lt.mpr h.2.le)) (fun h => h.1)
  have hG (x : ℝ) (hx : x ∈ I) : 0 < flowG L x := by
    refine lt_of_le_of_ne (flowG_nonneg (hSub x hx)) ?_
    intro hz
    have hg := (hSlopes x hx).1
    rw [gRate, timeDeriv_eq _ (hPos x hx).le (hSub x hx), ← hz, zero_mul, div_zero] at hg
    exact (lt_irrefl 0) hg
  have hClock (x : ℝ) (hx : x ∈ I) : 0 < derivWithin (flowTime L) (Ici 0) x := by
    rw [derivWithin_flowTime (hPos x hx).le (hSub x hx)]
    exact mul_pos (hG x hx) (chiReal_pos (hSub x hx))
  have hsMem : (βs : ℝ) ∈ I := ⟨le_rfl, hst⟩
  have htMem : (βt : ℝ) ∈ I := ⟨hst, le_rfl⟩
  have hLog {f : ℝ → ℝ} (hf : ∀ x ∈ I, 0 < f x)
      (hf' : ∀ x ∈ I, timeDeriv L (fun y => Real.log (f y)) x < 0) :
      f βt ≤ f βs :=
    (Real.log_le_log_iff (hf βt htMem) (hf βs hsMem)).mp
      (antitone_of_slope hs0 hClock hf' hsMem htMem hst)
  exact ⟨hG _ hsMem, hLog hG (fun x hx => (hSlopes x hx).1),
    hLog (fun x hx => flowV_pos (hSub x hx)) (fun x hx => (hSlopes x hx).2)⟩

/-- The normalized volume moment as a volume moment. -/
theorem volumeBiased_Z_pow {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (j : ℕ) :
    volumeBiased L b (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ j) =
      ENNReal.ofReal ((volumeMoment L b (j + 1)).toReal / (chiReal L b * zetaReal L b ^ j)) := by
  rw [← Auxiliary2967.volumeBiased_normalizedVolume_pow hb j]
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hζ : 0 < zetaReal L b := zero_lt_one.trans_le (one_le_zetaReal hb')
  unfold volumeBiased
  congr 1
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω hω => ?_)
  simp only [normalizedVolume]
  rw [ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_toReal hω]
end Auxiliary2366

end Z6
