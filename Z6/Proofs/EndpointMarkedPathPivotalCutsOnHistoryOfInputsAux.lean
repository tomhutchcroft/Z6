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

/-!
# Endpoint-marked paths and cuts of pivotal bonds on a history window: pointwise form

History version of cyc:small-genuine#path-case, at an arbitrary scale `l`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
open Auxiliary1026 Auxiliary159 Auxiliary374
namespace Auxiliary2760

set_option linter.unusedVariables false in
/-- Pointwise form of the endpoint-marked path and cut estimates at scale `l`, with the
small-piece threshold `l ^ γ`. -/
private theorem cuts_mass (n : ℕ) (hn : 1 ≤ n) {γ P M c₀ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hP : 0 < P) (hM : 2 ≤ M) (hc₀ : 0 < c₀) (Cmom : ℕ → ℝ)
    (hpiv : ∀ (j : ℕ) (hj : 1 ≤ j),
      ∃ C : ℝ,
        ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
        ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let z := volumeBiased L β (fun A =>
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
        (∫⁻ ω, ∑' v : clusterOff U ω u,
            ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
              ∂percolationMeasure L β) ≤
          ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
            (1 + z) ^ (1 / 2 : ℝ)) :
    ∃ K : ℕ, ∃ F > (0 : ℝ), ∀ (L : ℕ) (β : ℝ≥0) (l : ℝ), 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → Switch L β → 1 / 2 ≤ (β : ℝ) →
      0 < l → l ≤ 1 → l ≤ (16 * 1)⁻¹ →
      c₀ ≤ flowG L β → flowB L β ≤ M →
      (flowG L β * chiReal L β / (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)))⁻¹ ≤
        1 * l ^ (2 : ℝ) →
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
        let nχ := flowG L β * chiReal L β /
              (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        let m := ⌊nχ * l ^ (γ / 8)⌋₊
        let short := fun N : ℕ =>
          (((Finset.Icc 1 N).powersetCard n).filter fun b =>
            let a := insert 0 (insert (N + 1) b)
            ∃ i ∈ a, ∃ jp ∈ a, i < jp ∧ jp - i ≤ m + 8 ∧ ∀ k ∈ a, k ≤ i ∨ jp ≤ k).card
        let bullet := fun (f : (Bond → Bool) → (Fin 6 → ℤ) → ℝ≥0∞) =>
          (∫⁻ ω, ∑' z : cluster ω 0, f ω z ∂percolationMeasure L β) /
            (susceptibility L β * ENNReal.ofReal (nχ ^ n))
        let cuts := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) =>
          {b : Finset Bond | b.card = n ∧ (b : Set Bond) ⊆ pivotalBonds ω 0 z}
        let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
          cluster (fun e => if e ∈ b then false else ω e) x
        let shortPiece := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) (b : Finset Bond) =>
          ∃ x ∈ cluster ω 0, ({e ∈ pivotalBonds ω 0 z |
            ∀ u ∈ e.1, u ∈ piece ω b x} : Set Bond).ncard < m + 8
        let stretch := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) =>
          ∃ p : (TreeWitnesses.openGraph ω).Walk 0 z, p.IsPath ∧
            ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω 0 z ∧ e₂ ∈ pivotalBonds ω 0 z ∧
              p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
              m ≤ ({e ∈ pivotalBonds ω 0 z | p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
              ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) 0 ∧
                ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                  ℝ≥0∞) ≤ ENNReal.ofReal (l ^ γ * zetaReal L β)
        let a := fun jp : Fin (n + 1) => if jp = 0 ∨ jp = Fin.last n then 1 else 0
        rawPath a < ⊤ ∧ (∀ i, rawPath (fun jp => a jp + (if jp = i then 1 else 0)) < ⊤) ∧
        path n a (fun _ => 1) = bullet (fun ω z => (pivotalDist ω 0 z).choose n) ∧
        (∀ N : ℕ, short N ≤ (n + 1) * (m + 8) * (N + 1) ^ (n - 1)) ∧
        (∀ ω z, z ∈ cluster ω 0 → (cluster ω 0).Finite →
          {b ∈ cuts ω z | shortPiece ω z b}.ncard = short (pivotalDist ω 0 z) ∧
          ∀ b ∈ cuts ω z, ¬ shortPiece ω z b →
            (∃ x ∈ cluster ω 0, normalizedVolume L β (piece ω b x) < l ^ γ) →
            stretch ω z) ∧
        bullet (fun ω z => short (pivotalDist ω 0 z)) ≤ ENNReal.ofReal (F * l ^ (γ / 8)) ∧
        bullet (fun ω z => if l ^ (-γ / 32) < normalizedVolume L β (cluster ω 0) then
          (pivotalDist ω 0 z).choose n * ENNReal.ofReal (normalizedVolume L β (cluster ω 0))
          else 0) ≤ ENNReal.ofReal (F * l ^ P) ∧
        (let small := fun q : Fin (n + 1) → Set (Fin 6 → ℤ) =>
           if ∃ jp, normalizedVolume L β (q jp) < l ^ γ then (1 : ℝ≥0∞) else 0
         path n a small ≤ ENNReal.ofReal (F * l ^ (γ / 16)) ∧
         ∀ i, path n (fun jp => a jp + (if jp = i then 1 else 0)) small ≤
           ENNReal.ofReal (F * l ^ (γ / 32))) := by
  obtain ⟨q,hq'⟩ := exists_nat_gt ((max P 2)/(γ/32))
  have hq₁ := (div_lt_iff₀ (by positivity : 0 < γ/32)).mp hq'
  have hqP := (le_max_left P 2).trans hq₁.le
  have hq₂ := (le_max_right P 2).trans hq₁.le
  have hq : 4 ≤ q := by
    by_contra! h
    have : (q:ℝ) < 4 := by exact_mod_cast h
    nlinarith only [this, hγ₁, hq₂]
  let k := n+1+q
  obtain ⟨C,hp⟩ := hpiv k (by unfold k; omega)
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
  intro L β l hL' hβ hsw hβh hl hl' hls hGc hBM hinv hmom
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
  let t := l ^ (γ/32)
  have ht : 0 < t := Real.rpow_pos_of_pos hl _
  have ht' : t ≤ 1 := Real.rpow_le_one hl.le hl' (by positivity)
  have htq : t^q ≤ l^P ∧ t^q ≤ l^(2:ℕ) := by
    unfold t
    rw [← Real.rpow_mul_natCast hl.le,mul_comm (γ/32), ← Real.rpow_natCast l 2]
    exact ⟨Real.rpow_le_rpow_of_exponent_ge hl hl' hqP,
      Real.rpow_le_rpow_of_exponent_ge hl hl' (by simpa using hq₂)⟩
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
  let Z := l ^ γ * zetaReal L β
  have hB' : Real.sqrt (zetaReal L β) / (flowG L β * chiReal L β) ≤ M := by
    simpa only [flowB, flowV, Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le,
      div_div, mul_comm (chiReal L β)] using hBM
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
        rw [Real.exp_le_exp]
        have e1 : -c * coeff L β * m / Real.sqrt Z = -((coeff L β * m / Real.sqrt Z) / 128) := by
          unfold c; ring
        have e2 : -d * M⁻¹ * l ^ (-3 * γ/8) = -(((M⁻¹ / 2) * l ^ (-3 * γ / 8)) / 128) := by
          unfold d; ring
        rw [e1, e2]
        linarith only [hh]
      have hz' : 0 < Z := by linarith only [hz]
      have had : 0 < coeff L β * ((m+8 : ℕ):ℝ) := by positivity
      erw [← chi_eq hβ, ← ENNReal.ofReal_div_of_pos had,
        ← ENNReal.ofReal_pow (div_pos hχ had).le,← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (decay_bound hM ha hc₀ hc hd hβh hχ hz' hl hl'
        hγ rfl htq.2 m n hscale htaper')
    · simp [avg,total,bad,hz]
  have hbase := base hsw hβ ha hG n
  intro pathFn rawFn u m' short bullet cutSets pieces sp st a
  have hm' : m' = m := by change ⌊scale L β * l^(γ/8)⌋₊ = _; rw [ht₄]
  have heq : a = marks none := (marks_eq hn).1
  have hmark (i : Fin (n+1)) : (fun j => a j + (if j = i then 1 else 0)) = marks (some i) := by
    rw [heq]; exact (marks_eq hn).2 _
  refine ⟨by rw [heq]; exact hbase.1, fun i => ?_, ?_, short_bound hn m', ?_, ?_, ?_, ?_⟩
  · rw [hmark]; exact hbase.2.1 i
  · rw [heq]; exact hbase.2.2
  · intro ω z hz hfin
    obtain ⟨p,hp₀⟩ := (Auxiliary108.reachable_cluster.mpr hz).exists_isPath
    obtain ⟨R⟩ := ranking hz p
    exact ⟨R.count hp₀ n m', fun b hb₀ h hsmall =>
      (long_piece hζ hz hfin hb₀ h hsmall).2 m' (by omega)⟩
  · change total L β (fun ω z => short (pivotalDist ω 0 z)) /
      (susceptibility L β * ENNReal.ofReal (scale L β ^ n)) ≤ _
    unfold short
    rw [hm',ht₄,bullet_eq hu]
    refine (avg_mono (fun ω z => (point hn hCa ht ht' hu hζ hi hq rfl Z ω z).1)).trans ?_
    rw [avg_mul]
    refine (mul_le_mul_right hW _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),mul_right_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le)
      (by positivity))
  · change total L β (fun ω z => if l^(-γ/32) < Y L β ω then
        (pivotalDist ω 0 z).choose n * ENNReal.ofReal (Y L β ω) else 0) /
      (susceptibility L β * ENNReal.ofReal (scale L β ^ n)) ≤ _
    have htneg : l^(-γ/32) = t⁻¹ := by rw [neg_div,Real.rpow_neg hl.le]
    rw [htneg,bullet_eq hu]
    refine (avg_mono (fun ω z => (point hn hCa ht ht' hu hζ hi hq rfl Z ω z).2.1)).trans ?_
    rw [avg_mul]
    refine (mul_le_mul_right hW _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),mul_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hFA htq.1 (by positivity) (hA.trans_le hFA).le)
  · intro test
    have hh (j : Pos n) : pathFn n (marks j) test ≤ ENNReal.ofReal (F*t^2) :=
      (tested_bound hsw hβ ha hG (l^γ) j m).trans
        (path_est hA hB hn hCa ht ht' hu hζ hi hq rfl Z hW he j)
    constructor
    · rw [heq,ht₂]; exact hh none
    · intro i
      rw [hmark]
      exact (hh (some i)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right ht.le ht' : t^2 ≤ t) (hA.trans_le hFA).le))

end Auxiliary2760
end Z6

end
