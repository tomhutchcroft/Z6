module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
import all Z6.Proofs.GenuineOpenPathSwitchingCounts
import all Z6.Proofs.PivotalShortStretchBoundAux
import all Z6.Spatial.PivotalPathSwitchingAux
import all Z6.Proofs.EndpointMarkedPathPivotalCutsAux
import all Z6.Proofs.EndpointMarkedPathPivotalCuts
import all Z6.Evolution.StoppedNormalizedVolumeMoments
import Z6.Proofs.CycleLongStretchSmallPieceMassAux
import Z6.Proofs.PivotalShortStretchBoundAlt
import Z6.Assembly.SwitchingLemma
import Z6.Assembly.PivotalVolumeMomentBound

/-!
# Endpoint-marked paths with a small piece on a history window

History version of the small-piece part of cyc:small-genuine#path-case. The EntryHistory facts
used there (λ small, G ≥ cλ^0.287, the bound on B, the bound on 1/nχ, the normalized volume
moments and the long-stretch taper) are replaced by pointwise hypotheses supplied by the history
block; the taper is recomputed from `floor_scale` and `taper_exponent`. The scale `lam` is free;
the small-piece threshold `b` is at most `lam ^ γ`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
open Auxiliary1026 Auxiliary159 Auxiliary374
namespace Auxiliary2709

/-- Small pieces in endpoint-marked paths: pointwise form, scale `lam`, threshold `b`. -/
theorem path_mass (n : ℕ) (hn : 1 ≤ n) {γ M c₀ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hM : 2 ≤ M) (hc₀ : 0 < c₀) (Cmom : ℕ → ℝ) :
    ∃ K : ℕ, ∃ F > (0 : ℝ), ∀ (L : ℕ) (β : ℝ≥0) (lam b : ℝ), 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 1 / 2 ≤ (β : ℝ) →
      0 < lam → lam ≤ 1 → lam ≤ (16 * 1)⁻¹ → 0 < b → b ≤ lam ^ γ →
      c₀ ≤ flowG L β → flowB L β ≤ M →
      (flowG L β * chiReal L β / (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)))⁻¹ ≤
        1 * lam ^ (2 : ℝ) →
      (∀ i : ℕ, 1 ≤ i → i ≤ K →
        (volumeMoment L β i).toReal / (chiReal L β * zetaReal L β ^ (i - 1)) ≤ Cmom i) →
        let path := fun (n : ℕ) (a : Fin (n + 1) → ℕ)
                (test : (Fin (n + 1) → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              ENNReal.ofReal (exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) a
                (fun _ A _ _ => test (fun jp => A jp)))
        let rawPath := fun (a : Fin (n + 1) → ℕ) =>
          exposureSum L β (ContactGraph.path n false) (0 : Fin (n + 1))
            (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        let small := fun q : Fin (n + 1) → Set (Fin 6 → ℤ) =>
          if ∃ i, normalizedVolume L β (q i) < b then (1 : ℝ≥0∞) else 0
        let a := fun jp : Fin (n + 1) => if jp = 0 ∨ jp = Fin.last n then 1 else 0
        rawPath a < ⊤ ∧ (∀ i, rawPath (fun jp => a jp + (if jp = i then 1 else 0)) < ⊤) ∧
        path n a small ≤ ENNReal.ofReal (F * lam ^ (γ / 16)) ∧
        ∀ i, path n (fun jp => a jp + (if jp = i then 1 else 0)) small ≤
          ENNReal.ofReal (F * lam ^ (γ / 32)) := by
  obtain ⟨q,hq'⟩ := exists_nat_gt ((2 : ℝ)/(γ/32))
  have hq₂ := (div_lt_iff₀ (by positivity : 0 < γ/32)).mp hq'
  have hq : 4 ≤ q := by
    by_contra! h
    have : (q:ℝ) < 4 := by exact_mod_cast h
    nlinarith only [this, hγ₁, hq₂]
  let k := n+1+q
  obtain ⟨C,hp⟩ := pivotal_volume_moment_bound k (by unfold k; omega)
  let D : ℝ := 1 + ∑ i ∈ Finset.range (k + 3), |Cmom i|
  have hD : 0 < D := by unfold D; positivity
  let g := c₀
  let c : ℝ := 1 / 128
  let d : ℝ := 1 / 256
  have hc : 0 < c := by norm_num
  have hd : 0 < d := by norm_num
  have hM' : 0 < M := by linarith only [hM]
  let Ca : ℝ := 1
  have hCa : 0 < Ca := one_pos
  let A := 1 + |C| * (2*M)^k * (1+D) ^ (1/2 : ℝ) + D
  let B := stretchC (d*M⁻¹/(16*c)) g (n+5+q)
  let F := (1 + shortC n Ca)*A + B
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B stretchC decay; positivity
  have hshort : 0 < shortC n Ca := by unfold shortC; positivity
  have hFA : A ≤ F := by unfold F; nlinarith only [hB, mul_pos hshort hA]
  refine ⟨k + 2, F, hA.trans_le hFA, ?_⟩
  intro L β l b hL' hβ hβh hl hl' hls hb0 hbl hGc hBM hinv hmom
  have hb : 0 < (β:ℝ) := by linarith only [hβh]
  have hb' := NNReal.coe_pos.mp hb
  have ha : 0 < coeff L β := div_pos (entryJ_pos hL')
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb (entryJ_pos hL'))))
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hG : 0 < flowG L β := lt_of_lt_of_le hc₀ hGc
  have hu : 0 < scale L β := div_pos (mul_pos hG hχ) ha
  have hvol (j : ℕ) (hj : j ≤ k+1) :
      volumeBiased L β (fun S => ENNReal.ofReal (normalizedVolume L β S) ^ j) ≤
        ENNReal.ofReal D := by
    rw [volumeBiased_normalizedVolume_pow hβ j]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hmom (j + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h1
    refine h1.trans ((le_abs_self _).trans ?_)
    have hs : |Cmom (j + 1)| ≤ ∑ i ∈ Finset.range (k + 3), |Cmom i| :=
      Finset.single_le_sum (f := fun i => |Cmom i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    unfold D
    linarith only [hs]
  have hp' := hp L hL' β hb' ∅ 0 hβ
  have off : clusterOff ∅ = cluster := funext fun ω => funext (empty_off ω)
  rw [off] at hp'
  simp only [empty_close] at hp'
  have hx := X_bound hD hM hβ hβh ha hG hBM (hvol (k+1) le_rfl) hp'
  have hW : avg L β (fun ω z => ENNReal.ofReal (major k L β ω z)) ≤ ENNReal.ofReal A :=
    avg_major hβ hu hζ hx hD (by positivity) (hvol k (by omega))
  -- In units of t the gap scale is t^4 and the additional mark is capped at 1/t.
  let t := l ^ (γ/32)
  have ht : 0 < t := Real.rpow_pos_of_pos hl _
  have ht' : t ≤ 1 := Real.rpow_le_one hl.le hl' (by positivity)
  have htq : t^q ≤ l^(2:ℕ) := by
    unfold t
    rw [← Real.rpow_mul_natCast hl.le,mul_comm (γ/32), ← Real.rpow_natCast l 2]
    exact Real.rpow_le_rpow_of_exponent_ge hl hl' (by simpa using hq₂.le)
  have ht₄ : l^(γ/8) = t^4 := by
    unfold t
    rw [← Real.rpow_mul_natCast hl.le]; congr 1; norm_num; ring
  have ht₂ : l^(γ/16) = t^2 := by
    unfold t
    rw [← Real.rpow_mul_natCast hl.le]; congr 1; norm_num; ring
  have hinv' : (scale L β)⁻¹ ≤ Ca * l ^ 2 := by
    rw [Real.rpow_two] at hinv
    exact hinv
  have hl8 : l ^ 2 ≤ l ^ (γ/8) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hl hl' (by linarith only [hγ₁])
  have hi : (scale L β)⁻¹ ≤ Ca*t^4 := by
    rw [← ht₄]
    exact hinv'.trans (by unfold Ca; linarith only [hl8])
  let m := ⌊scale L β * t^4⌋₊
  let Z := b * zetaReal L β
  have hB' : Real.sqrt (zetaReal L β) / (flowG L β * chiReal L β) ≤ M := by
    simpa only [flowB, flowV, Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le,
      div_div, mul_comm (chiReal L β)] using hBM
  -- A long piece gives a stretch of length m+8, even when m is small.
  have he : avg L β (fun ω z => if bad m Z ω z then 1 else 0) ≤ ENNReal.ofReal (B*t^(n+5)) := by
    by_cases hz : 2 ≤ Z
    · have hst := pivotal_short_stretch_bound L hL' β hb' ∅ 0 (m+8) Z (by omega) hz
      rw [off] at hst
      simp only [empty_close] at hst
      simp only [bad,hz,true_and]
      refine hst.trans ?_
      have hscale : chiReal L β * g * l ≤ coeff L β * (m+8 : ℕ) := by
        have hfloor : scale L β * l^(γ/8) ≤ ((m+8 : ℕ):ℝ) := by
          rw [ht₄]
          have h : scale L β * t^4 < (m:ℝ)+1 := Nat.lt_floor_add_one _
          push_cast
          linarith only [h]
        have hl₁ : l ≤ l^(γ/8) := by
          nth_rw 1 [← Real.rpow_one l]
          exact Real.rpow_le_rpow_of_exponent_ge hl hl' (by linarith only [hγ₁])
        calc
          _ ≤ chiReal L β * flowG L β * l^(γ/8) := by
              have := mul_le_mul_of_nonneg_left hGc hχ.le
              gcongr
          _ = coeff L β * (scale L β * l^(γ/8)) := by unfold scale; field_simp
          _ ≤ _ := by gcongr
      have htaper' : Real.exp (-c * coeff L β * m / Real.sqrt Z) ≤
          Real.exp (-d * M⁻¹ * l ^ (-3 * γ/8)) := by
        obtain ⟨-, hfl⟩ := floor_scale hu hl hl' hγ₁ hCa hls hinv'
        have hm : ⌊scale L β * l^(γ/8)⌋₊ = m := by rw [ht₄]
        rw [hm] at hfl
        have hh := taper_exponent hG hχ ha hζ hl hM' hB' hfl
        have hRle : Real.sqrt Z ≤ Real.sqrt (l ^ γ * zetaReal L β) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hbl hζ.le)
        have hRpos : 0 < Real.sqrt Z := Real.sqrt_pos.mpr (mul_pos hb0 hζ)
        have hXX : coeff L β * m / Real.sqrt (l ^ γ * zetaReal L β) ≤
            coeff L β * m / Real.sqrt Z :=
          div_le_div_of_nonneg_left (by positivity) hRpos hRle
        rw [Real.exp_le_exp]
        have e1 : -c * coeff L β * m / Real.sqrt Z = -((coeff L β * m / Real.sqrt Z) / 128) := by
          unfold c; ring
        have e2 : -d * M⁻¹ * l ^ (-3 * γ/8) = -(((M⁻¹ / 2) * l ^ (-3 * γ / 8)) / 128) := by
          unfold d; ring
        rw [e1, e2]
        linarith only [hh.trans hXX]
      have hz' : 0 < Z := by linarith only [hz]
      have had : 0 < coeff L β * ((m+8 : ℕ):ℝ) := by positivity
      erw [← chi_eq hβ, ← ENNReal.ofReal_div_of_pos had,
        ← ENNReal.ofReal_pow (div_pos hχ had).le,← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (decay_bound hM ha hc₀ hc hd hβh hχ hz' hl hl'
        hγ rfl htq m n hscale htaper')
    · simp [avg,total,bad,hz]
  have hsw : Switch L β := fun R hR G hG => ((switching_lemma hL' hb' hβ).1 R hR G hG).2
  have hbase := base hsw hβ ha hG n
  intro pathFn rawFn small a
  have heq : a = marks none := (marks_eq hn).1
  have hmark (i : Fin (n+1)) : (fun j => a j + (if j = i then 1 else 0)) = marks (some i) := by
    rw [heq]; exact (marks_eq hn).2 _
  have hh (j : Pos n) : pathFn n (marks j) small ≤ ENNReal.ofReal (F*t^2) :=
    (tested_bound hsw hβ ha hG b j m).trans
      (path_est hA hB hn hCa ht ht' hu hζ hi hq rfl Z hW he j)
  refine ⟨by rw [heq]; exact hbase.1, fun i => ?_, ?_, fun i => ?_⟩
  · rw [hmark]; exact hbase.2.1 i
  · rw [heq,ht₂]; exact hh none
  · rw [hmark]
    exact (hh (some i)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right ht.le ht' : t^2 ≤ t)
        (hA.trans_le hFA).le))

end Auxiliary2709
end Z6

end
