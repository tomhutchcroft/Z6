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
public import Z6.Proofs.OddFirstCycleSmallRateBoundaryAux
public import Z6.Proofs.OddFirstCycleLargeRatesBoundaryAux2
import all Z6.Proofs.OddFirstLongCycleBoundaryBound
import Z6.Proofs.EvenOverlapBoundaryFormula
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Foundations.FlowVariables

/-!
# Boundary error of a cycle at one history point

The cutoff is `u = γ log j / log λ`, so `λ ^ (c u) = j ^ (c γ)`, and `c₀ j ≤ λ ≤ C₀ j` turns the
powers of `λ` into powers of `j`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2840
open Auxiliary1033 Auxiliary164 Auxiliary164.Ex

variable {L : ℕ} {β : ℝ≥0}

/-- The leaf-free part of a path of rank `s + 1`. -/
abbrev keep (s : ℕ) : Fin (s + 1) → Fin (s + 1 + 1) := fun i => ⟨0 + i.val, by omega⟩

/-- Powers of `λ` at a multiple of the history cutoff are powers of `j`. -/
theorem cut_rpow {j lam γ : ℝ} (hj : 0 < j) (hl : 0 < lam) (hlog : Real.log lam ≠ 0)
    (c : ℝ) : lam ^ (c * (γ * Real.log j / Real.log lam)) = j ^ (c * γ) := by
  rw [Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hj]
  congr 1
  field_simp

/-- The normalized odd-first exposure is monotone in a test bounded by one. -/
theorem J_mono (hβ : (β : ℝ≥0∞) < criticalIntensity L) {g : ContactGraph}
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (γ : ℝ) (r : Fin g.n) (a : Fin g.n → ℕ) (f f' : Test g) (h : ∀ A, f A ≤ f' A)
    (h1 : ∀ A, f' A ≤ 1) : J L β γ g r a f ≤ J L β γ g r a f' := by
  change (exposureSum L β g r (joLaw g) (joEta g) a _).toReal / _ ≤
    (exposureSum L β g r (joLaw g) (joEta g) a _).toReal / _
  refine div_le_div_of_nonneg_right (ENNReal.toReal_mono (jo_finite hβ g hg r a _
    (withCutoff_le_one L β g a γ _ fun _ A _ _ => h1 A)).ne ?_) (exposureUnit_nonneg hβ g a)
  exact exposure_mono L β g r _ _ a _ _ fun _ A _ _ => mul_le_mul' le_rfl (h A)

/-- The bad-shape test of the flattened cycle, written with the history thresholds. -/
theorem tail_of {k : ℕ} {j γ u Ct : ℝ}
    (P1 : flowLambda L β ^ (-u) = j ^ (-γ)) (P3 : flowLambda L β ^ (-3 * u) = j ^ (-3 * γ))
    (r : Fin (2 * k)) (a : Fin (2 * k) → ℕ)
    (h : exposureJo L β (flat (ContactGraph.cycle k)) r a
      (withCutoff L β (flat (ContactGraph.cycle k)) a u fun _ A _ _ =>
        if (∃ i, j ^ (-γ) < normalizedVolume L β (A i)) ∨
          (∃ i, j ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ e, ENNReal.ofReal (flowG L β * chiReal L β * j ^ (-γ)) <
            mergeRate L (A e) (A (finRotate (2 * k) e)) then 1 else 0) ≤ Ct) :
    J L β u (flat (ContactGraph.cycle k)) r a
      (badTest L β (flat (ContactGraph.cycle k)) u) ≤ Ct := by
  simp only [J, badTest, badShape, P1, P3]
  exact h

/-- Small-contact mass at one history point: cut the small contact, remove the unmarked leaf (input
`hprune`) and bound the path boundary (input `hpath`). -/
theorem small_point (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {k s : ℕ} (hks : s + 2 = 2 * k)
    {j γ u c₀ C₀ Ct Cp Cl : ℝ} (hj : 0 < j) (hj1 : j < 1) (hc₀ : 0 < c₀)
    (hlo : c₀ * j ≤ flowLambda L β) (hl1 : flowLambda L β < 1) (hGC : flowG L β ≤ C₀)
    (hγ : 0 < γ) (hγs : 60 * (k : ℝ) * γ ≤ 1 / 80)
    (hu : u = γ * Real.log j / Real.log (flowLambda L β))
    (hCt : 0 ≤ Ct) (hCp : 0 ≤ Cp) (hCl : 0 ≤ Cl)
    (a : Fin (2 * k) → ℕ) (ha3 : (∑ i, a i) ≤ 3)
    (htail : ∀ H : Fin (2 * k), J L β u (flat (ContactGraph.cycle k)) H a
      (badTest L β (flat (ContactGraph.cycle k)) u) ≤ Ct * j ^ (2 : ℝ))
    (hpath : boundaryError L β (ContactGraph.path s true) (first s)
      (markVector [first s, Fin.last s]) u ≤
        Cp * j ^ (1 - (30 * (s : ℝ) + 35) * γ) / Real.sqrt (flowG L β))
    (hprune : ∀ o e d : Fin (s + 1), (ContactGraph.path s true).odd o = true →
      (ContactGraph.path s true).odd e = false → (ContactGraph.path s true).odd d = false →
      J L β u (ContactGraph.path (s + 1) true) (first (s + 1))
          (markVector [keep s (first s), keep s (Fin.last s)])
          (fun A => F L β (ContactGraph.path s true) o e d (A ∘ keep s)) ≤
        j ^ (-5 * γ * (((s + 1 : ℕ) : ℝ) - s)) *
          J L β u (ContactGraph.path s true) (first s) (markVector [first s, Fin.last s])
            (F L β (ContactGraph.path s true) o e d) + Cl * j ^ (2 : ℝ))
    (O E E' : Fin (2 * k)) (hO : (ContactGraph.cycle k).odd O = true)
    (hE : (ContactGraph.cycle k).odd E = false) (hE' : (ContactGraph.cycle k).odd E' = false)
    (hnE : E ≠ E') (B H : Fin (2 * k)) (hB : (ContactGraph.cycle k).odd B = false)
    (hnBE : B ≠ E) (hnBE' : B ≠ E')
    (hadj : ∃ e, (ContactGraph.cycle k).ends e = (B, H) ∨ (ContactGraph.cycle k).ends e = (H, B))
    (r : Fin (2 * k)) :
    J L β u (ContactGraph.cycle k) r a
      (small L β (ContactGraph.cycle k) B H O E E'
        (Real.sqrt (flowG L β) * j ^ (1 / 40 : ℝ) * flowG L β * chiReal L β)) ≤
      (Ct + Cp + Real.sqrt C₀ * Cl) / c₀ * j ^ (1 / 80 : ℝ) := by
  let g := ContactGraph.cycle k
  have hl : 0 < flowLambda L β := (mul_pos hc₀ hj).trans_le hlo
  have hlog : Real.log (flowLambda L β) ≠ 0 := (Real.log_neg hl hl1).ne
  have hu0 : 0 < u := hu ▸ div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hγ (Real.log_neg hj hj1))
    (Real.log_neg hl hl1)
  have hG : 0 < flowG L β := (scales hL hβ).1
  have hχ : 0 < chiReal L β := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  have P6 : flowLambda L β ^ (-6 * u) = j ^ (-6 * γ) := by
    rw [hu]; exact cut_rpow hj hl hlog (-6)
  have hAdj : finRotate (2 * k) B = H ∨ finRotate (2 * k) H = B := by
    rcases hadj with ⟨j, hj | hj⟩
    · have hfst : j = B := congrArg Prod.fst hj
      have hsnd : finRotate (2 * k) j = H := congrArg Prod.snd hj
      exact Or.inl (hfst ▸ hsnd)
    · have hfst : j = H := congrArg Prod.fst hj
      have hsnd : finRotate (2 * k) j = B := congrArg Prod.snd hj
      exact Or.inr (hfst ▸ hsnd)
  obtain ⟨σ, τ, hσ₀, hσlast, hσ, hτ⟩ := layout k (s + 1) (by omega) B H hB hAdj
  let p := ContactGraph.path (s + 1) true
  let q := ContactGraph.path s true
  have hkeep : Function.Injective (keep s) := by
    intro x y h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg (fun i : Fin (s + 1 + 1) => i.val) h)
  have hnotlast (i : Fin g.n) (hh : i ≠ B) : σ.symm i ≠ Fin.last (s + 1) := by
    intro h
    have hi : σ (σ.symm i) = B := (congrArg (fun v => σ v) h).trans hσlast
    exact hh ((σ.apply_symm_apply i).symm.trans hi)
  have hsurv (i : Fin g.n) (hh : i ≠ B) : ∃ v : Fin (s + 1), keep s v = σ.symm i :=
    ⟨⟨(σ.symm i).val, Fin.val_lt_last (hnotlast i hh)⟩, Fin.ext (Nat.zero_add _)⟩
  have hnOB : O ≠ B := fun h => by rw [h, hB] at hO; contradiction
  obtain ⟨o, ho⟩ := hsurv O hnOB
  obtain ⟨e, he⟩ := hsurv E hnBE.symm
  obtain ⟨d, hd⟩ := hsurv E' hnBE'.symm
  have hpar (v : Fin (s + 1)) : q.odd v = g.odd (σ (keep s v)) := by
    calc
      _ = p.odd (keep s v) := by
        change ((v.val % 2 == 1) != true) = (((0 + v.val) % 2 == 1) != true)
        rw [Nat.zero_add]
      _ = _ := (hσ (keep s v)).symm
  have hback {i : Fin g.n} {v : Fin (s + 1)} (hv : keep s v = σ.symm i) : q.odd v = g.odd i :=
    (hpar v).trans (congrArg g.odd ((congrArg (fun w => σ w) hv).trans (σ.apply_symm_apply i)))
  have ho' : q.odd o = true := (hback ho).trans hO
  have he' : q.odd e = false := (hback he).trans hE
  have hd' : q.odd d = false := (hback hd).trans hE'
  have hne' : e ≠ d := by
    intro h
    apply hnE
    exact σ.symm.injective (he.symm.trans ((congrArg (keep s) h).trans hd))
  let mq := markVector [first s, Fin.last s]
  let mp := markVector [keep s (first s), keep s (Fin.last s)]
  have hmp : (∑ i, mp i) = 2 := sum_markVector _
  let t := Real.sqrt (flowG L β) * j ^ (1 / 40 : ℝ) * flowG L β * chiReal L β
  have ht : 0 ≤ t := by positivity
  have hcut := J_cut (g := g) (p := p) hβ hG hl hl1.le hu0 ⟨k, rfl⟩ ⟨s + 1, rfl⟩
    (by change 2 * k = s + 1 + 1; omega) σ hσ
    (first (s + 1)) a mp ha3 hmp B H O E E' t ht (keep s (Fin.last s))
    (cycle_prod B H σ τ hσ₀ hσlast hτ)
  have hcap : J L β u p (first (s + 1)) mp
      (capped L β u (keep s (Fin.last s)) (σ.symm O) (σ.symm E) (σ.symm E')) ≤
      J L β u p (first (s + 1)) mp (fun A => F L β q o e d (A ∘ keep s)) := by
    rw [← ho, ← he, ← hd]
    refine J_mono hβ (.inr ⟨s + 1, true, rfl⟩) u _ mp _ _ (fun A => ?_) (fun A => damp_le _ _)
    unfold capped
    split_ifs
    · exact le_rfl
    · exact zero_le
  have hpr := hprune o e d ho' he' hd'
  have hpathF : J L β u q (first s) mq (F L β q o e d) ≤
      Cp * j ^ (1 - (30 * (s : ℝ) + 35) * γ) / Real.sqrt (flowG L β) :=
    (path_error (g := q) hβ ⟨s, true, rfl⟩ (first s) o e d mq u ho' he' hd' hne').trans hpath
  have htail' : J L β u g (σ (first (s + 1))) a (badTest L β g u) ≤ Ct / c₀ * j := by
    have hct : J L β u g (σ (first (s + 1))) a (badTest L β g u) =
        J L β u (flat g) (σ (first (s + 1))) a (badTest L β (flat g) u) / flowLambda L β :=
      cycle_tail g rfl _ a
    rw [hct, hσ₀, div_le_iff₀ hl]
    calc _ ≤ Ct * j ^ (2 : ℝ) := htail H
      _ = Ct / c₀ * j * (c₀ * j) := by rw [Real.rpow_two]; field_simp
      _ ≤ Ct / c₀ * j * flowLambda L β := by gcongr
  have hcast : (((s + 1 : ℕ) : ℝ) - s) = 1 := by push_cast; ring
  have hmass : J L β u g r a (small L β g B H O E E' t) ≤ Ct / c₀ * j +
      (t * flowLambda L β ^ (-6 * u) / (flowG L β * chiReal L β * flowLambda L β)) *
        (j ^ (-5 * γ * (((s + 1 : ℕ) : ℝ) - s)) *
          (Cp * j ^ (1 - (30 * (s : ℝ) + 35) * γ) / Real.sqrt (flowG L β)) +
          Cl * j ^ (2 : ℝ)) := by
    calc
      _ = J L β u g (σ (first (s + 1))) a (small L β g B H O E E' t) := by
        rw [hσ₀]; exact reroot_small (g := g) hβ hl u r B H O E E' a t
      _ ≤ _ := hcut
      _ ≤ _ := add_le_add htail' (mul_le_mul_of_nonneg_left
          (hcap.trans (hpr.trans (add_le_add
            (mul_le_mul_of_nonneg_left hpathF (by positivity)) le_rfl))) (by positivity))
  refine hmass.trans ?_
  rw [P6, hcast, mul_one]
  have hsR : (s : ℝ) = 2 * k - 2 := by
    have : ((s + 2 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by rw [hks]
    push_cast at this
    linarith
  have hw : (1 / 80 : ℝ) ≤ 1 / 40 - (30 * (s : ℝ) + 46) * γ := by
    rw [hsR]; nlinarith
  have hjw := Real.rpow_le_rpow_of_exponent_ge hj hj1.le hw
  have hj80 : j ≤ j ^ (1 / 80 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hj hj1.le (by norm_num : (1 / 80 : ℝ) ≤ 1)
  have hjl : j / flowLambda L β ≤ 1 / c₀ := by
    rw [div_le_div_iff₀ hl hc₀]; linarith
  have hsq : Real.sqrt (flowG L β) ≠ 0 := (Real.sqrt_pos.2 hG).ne'
  have e2 : t * j ^ (-6 * γ) / (flowG L β * chiReal L β * flowLambda L β) *
      (j ^ (-5 * γ) * (Cp * j ^ (1 - (30 * (s : ℝ) + 35) * γ) / Real.sqrt (flowG L β))) =
      Cp * j ^ (1 / 40 - (30 * (s : ℝ) + 46) * γ) * (j / flowLambda L β) := by
    have hp : j ^ (1 / 40 : ℝ) * j ^ (-6 * γ) * j ^ (-5 * γ) *
        j ^ (1 - (30 * (s : ℝ) + 35) * γ) = j * j ^ (1 / 40 - (30 * (s : ℝ) + 46) * γ) := by
      rw [← Real.rpow_add hj, ← Real.rpow_add hj, ← Real.rpow_add hj]
      rw [show j * j ^ (1 / 40 - (30 * (s : ℝ) + 46) * γ) =
        j ^ (1 + (1 / 40 - (30 * (s : ℝ) + 46) * γ)) by rw [Real.rpow_add hj, Real.rpow_one]]
      congr 1; ring
    calc _ = Cp * (j ^ (1 / 40 : ℝ) * j ^ (-6 * γ) * j ^ (-5 * γ) *
          j ^ (1 - (30 * (s : ℝ) + 35) * γ)) / flowLambda L β := by
          simp only [t]; field_simp
      _ = _ := by rw [hp]; ring
  have e3 : t * j ^ (-6 * γ) / (flowG L β * chiReal L β * flowLambda L β) * (Cl * j ^ (2 : ℝ)) =
      Real.sqrt (flowG L β) * Cl * j ^ (1 + 1 / 40 - 6 * γ) * (j / flowLambda L β) := by
    have hp : j ^ (1 / 40 : ℝ) * j ^ (-6 * γ) * j ^ (2 : ℝ) = j * j ^ (1 + 1 / 40 - 6 * γ) := by
      rw [← Real.rpow_add hj, ← Real.rpow_add hj]
      rw [show j * j ^ (1 + 1 / 40 - 6 * γ) = j ^ (1 + (1 + 1 / 40 - 6 * γ)) by
        rw [Real.rpow_add hj, Real.rpow_one]]
      congr 1; ring
    calc _ = Real.sqrt (flowG L β) * Cl *
          (j ^ (1 / 40 : ℝ) * j ^ (-6 * γ) * j ^ (2 : ℝ)) / flowLambda L β := by
          simp only [t]; field_simp
      _ = _ := by rw [hp]; ring
  have hw3 : (1 / 80 : ℝ) ≤ 1 + 1 / 40 - 6 * γ := by
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have hjw3 := Real.rpow_le_rpow_of_exponent_ge hj hj1.le hw3
  have hsG : Real.sqrt (flowG L β) ≤ Real.sqrt C₀ := Real.sqrt_le_sqrt hGC
  rw [mul_add, e2, e3]
  have h1 : Ct / c₀ * j ≤ Ct / c₀ * j ^ (1 / 80 : ℝ) := by gcongr
  have h2 : Cp * j ^ (1 / 40 - (30 * (s : ℝ) + 46) * γ) * (j / flowLambda L β) ≤
      Cp / c₀ * j ^ (1 / 80 : ℝ) := by
    calc _ ≤ Cp * j ^ (1 / 80 : ℝ) * (1 / c₀) := by gcongr
      _ = _ := by ring
  have h3 : Real.sqrt (flowG L β) * Cl * j ^ (1 + 1 / 40 - 6 * γ) * (j / flowLambda L β) ≤
      Real.sqrt C₀ * Cl / c₀ * j ^ (1 / 80 : ℝ) := by
    calc _ ≤ Real.sqrt C₀ * Cl * j ^ (1 / 80 : ℝ) * (1 / c₀) := by gcongr
      _ = _ := by ring
  calc _ ≤ Ct / c₀ * j ^ (1 / 80 : ℝ) + (Cp / c₀ * j ^ (1 / 80 : ℝ) +
        Real.sqrt C₀ * Cl / c₀ * j ^ (1 / 80 : ℝ)) := add_le_add h1 (add_le_add h2 h3)
    _ = _ := by ring

theorem large_point (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {k : ℕ} (hk : 90 ≤ 2 * k)
    {j γ u c₀ C₀ Ct Ch : ℝ} (hj : 0 < j) (hj1 : j < 1) (hc₀ : 0 < c₀)
    (hlo : c₀ * j ≤ flowLambda L β) (hhi : flowLambda L β ≤ C₀ * j) (hl1 : flowLambda L β < 1)
    (hG0 : c₀ ≤ flowG L β) (hγ : 0 < γ) (hγs : 7 * γ ≤ 1 / 2)
    (hu : u = γ * Real.log j / Real.log (flowLambda L β))
    (hCt : 0 ≤ Ct) (hCh : 0 ≤ Ch)
    (a : Fin (2 * k) → ℕ) (ha3 : (∑ i, a i) ≤ 3)
    (htail : ∀ H : Fin (2 * k), J L β u (flat (ContactGraph.cycle k)) H a
      (badTest L β (flat (ContactGraph.cycle k)) u) ≤ Ct * j ^ (2 : ℝ))
    (hHS : volumeBiased L β (fun A => volumeBiased L β (fun D =>
      ((∑' x : Fin 6 → ℤ, let W := mergeRate L A ((· + x) '' D)
        if ENNReal.ofReal (Real.sqrt (flowG L β) * j ^ (1 / 40 : ℝ) * flowG L β *
          chiReal L β) < W then W else 0) /
        (ENNReal.ofReal (flowG L β) * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))) ^ 2)) ≤
      ENNReal.ofReal (Ch * j ^ (1 / 10 : ℝ)))
    (O E E' : Fin (2 * k)) (hE : (ContactGraph.cycle k).odd E = false) (r : Fin (2 * k)) :
    J L β u (ContactGraph.cycle k) r a (fun A =>
      if Auxiliary1413.large L (ContactGraph.cycle k) E E'
        (Real.sqrt (flowG L β) * j ^ (1 / 40 : ℝ) * flowG L β * chiReal L β) A
      then F L β (ContactGraph.cycle k) O E E' A else 0) ≤
      (Ct / c₀ + (1 + Ch / c₀ ^ (1 / 10 : ℝ)) ^ (2 * k - 1) * c₀ ^ (-3 : ℝ) * C₀) *
        j ^ (1 / 80 : ℝ) := by
  let g := ContactGraph.cycle k
  have hl : 0 < flowLambda L β := (mul_pos hc₀ hj).trans_le hlo
  have hlog : Real.log (flowLambda L β) ≠ 0 := (Real.log_neg hl hl1).ne
  have hu0 : 0 < u := hu ▸ div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hγ (Real.log_neg hj hj1))
    (Real.log_neg hl hl1)
  have hG : 0 < flowG L β := (scales hL hβ).1
  have hχ : 0 < chiReal L β := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hC₀ : 0 ≤ C₀ := by
    by_contra h
    push Not at h
    nlinarith
  have P7 : flowLambda L β ^ (-7 * u) = j ^ (-7 * γ) := by
    rw [hu]; exact cut_rpow hj hl hlog (-7)
  let t := Real.sqrt (flowG L β) * j ^ (1 / 40 : ℝ) * flowG L β * chiReal L β
  have ht : 0 ≤ t := by positivity
  let B := 1 + Ch / c₀ ^ (1 / 10 : ℝ)
  have hx : 0 ≤ Ch / c₀ ^ (1 / 10 : ℝ) := by positivity
  have hB : 1 ≤ B := le_add_of_nonneg_right hx
  have hest : Auxiliary1413.hsValue L β (ENNReal.ofReal t) ≤
      ENNReal.ofReal (B ^ 2 * flowLambda L β ^ (1 / 10 : ℝ)) := by
    rw [Auxiliary1413.hs_eq hβ]
    refine hHS.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : j ^ (1 / 10 : ℝ) ≤ (flowLambda L β / c₀) ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow hj.le (by rw [le_div_iff₀ hc₀]; linarith) (by norm_num)
    rw [Real.div_rpow hl.le hc₀.le] at h1
    have hBB : Ch / c₀ ^ (1 / 10 : ℝ) ≤ B ^ 2 := by
      change _ ≤ (1 + Ch / c₀ ^ (1 / 10 : ℝ)) ^ 2
      nlinarith
    calc Ch * j ^ (1 / 10 : ℝ) ≤ Ch * (flowLambda L β ^ (1 / 10 : ℝ) / c₀ ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hCh
      _ = Ch / c₀ ^ (1 / 10 : ℝ) * flowLambda L β ^ (1 / 10 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBB (by positivity)
  have hn : 2 * k - 1 + 1 = 2 * k := by omega
  have hmass := Auxiliary1413.large_mass (k := k) (n := 2 * k - 1) hL hβ hl hl1.le hu0 ht a ha3 E E' r hE
    (F L β g O E E') (fun _ => damp_le _ _) hn hB hest
  refine hmass.trans ?_
  have hct : J L β u g r a (badTest L β g u) =
      J L β u (flat g) r a (badTest L β (flat g) u) / flowLambda L β := cycle_tail g rfl _ a
  have htail' : J L β u g r a (badTest L β g u) ≤ Ct / c₀ * j := by
    rw [hct, div_le_iff₀ hl]
    calc _ ≤ Ct * j ^ (2 : ℝ) := htail r
      _ = Ct / c₀ * j * (c₀ * j) := by rw [Real.rpow_two]; field_simp
      _ ≤ Ct / c₀ * j * flowLambda L β := by gcongr
  have hj80 : j ≤ j ^ (1 / 80 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hj hj1.le (by norm_num : (1 / 80 : ℝ) ≤ 1)
  have hres : Auxiliary1413.resultFactor (flowLambda L β) (flowG L β) u B (2 * k - 1) ≤
      B ^ (2 * k - 1) * c₀ ^ (-3 : ℝ) * C₀ * j ^ (1 / 80 : ℝ) := by
    unfold Auxiliary1413.resultFactor
    have hsplit : flowLambda L β ^ (-1 - 7 * u) =
        flowLambda L β ^ (-1 : ℝ) * j ^ (-7 * γ) := by
      rw [show -1 - 7 * u = -1 + -7 * u by ring, Real.rpow_add hl, P7]
    have hG3 : flowG L β ^ (-3 : ℝ) ≤ c₀ ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hc₀ hG0 (by norm_num)
    have hp20 : (flowLambda L β ^ (1 / 20 : ℝ)) ^ (2 * k - 1 - 3) ≤
        (flowLambda L β ^ (1 / 20 : ℝ)) ^ 40 :=
      pow_le_pow_of_le_one (by positivity) (Real.rpow_le_one hl.le hl1.le (by norm_num))
        (by omega)
    have h40 : (flowLambda L β ^ (1 / 20 : ℝ)) ^ 40 = flowLambda L β ^ (2 : ℝ) := by
      rw [← Real.rpow_mul_natCast hl.le]; norm_num
    have hl2 : flowLambda L β ^ (-1 : ℝ) * flowLambda L β ^ (2 : ℝ) = flowLambda L β := by
      rw [← Real.rpow_add hl]; norm_num
    have hj7 : j ^ (-7 * γ) * j = j ^ (1 - 7 * γ) := by
      rw [show 1 - 7 * γ = -7 * γ + 1 by ring, Real.rpow_add hj, Real.rpow_one]
    have hw : j ^ (1 - 7 * γ) ≤ j ^ (1 / 80 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hj hj1.le (by linarith)
    rw [hsplit]
    calc _ ≤ flowLambda L β ^ (-1 : ℝ) * j ^ (-7 * γ) *
          (B ^ (2 * k - 1) * (c₀ ^ (-3 : ℝ) * flowLambda L β ^ (2 : ℝ))) := by
          rw [← h40]; gcongr
      _ = B ^ (2 * k - 1) * c₀ ^ (-3 : ℝ) * j ^ (-7 * γ) *
          (flowLambda L β ^ (-1 : ℝ) * flowLambda L β ^ (2 : ℝ)) := by ring
      _ = B ^ (2 * k - 1) * c₀ ^ (-3 : ℝ) * j ^ (-7 * γ) * flowLambda L β := by rw [hl2]
      _ ≤ B ^ (2 * k - 1) * c₀ ^ (-3 : ℝ) * j ^ (-7 * γ) * (C₀ * j) := by gcongr
      _ = B ^ (2 * k - 1) * c₀ ^ (-3 : ℝ) * C₀ * (j ^ (-7 * γ) * j) := by ring
      _ ≤ _ := by rw [hj7]; gcongr
  calc _ ≤ Ct / c₀ * j + B ^ (2 * k - 1) * c₀ ^ (-3 : ℝ) * C₀ * j ^ (1 / 80 : ℝ) :=
        add_le_add htail' hres
    _ ≤ Ct / c₀ * j ^ (1 / 80 : ℝ) + B ^ (2 * k - 1) * c₀ ^ (-3 : ℝ) * C₀ * j ^ (1 / 80 : ℝ) := by
        gcongr
    _ = _ := by ring

theorem boundary_point (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {k s : ℕ} (hks : s + 2 = 2 * k) (hk : 90 ≤ 2 * k)
    {j γ u c₀ C₀ Ct Cp Cl Ch : ℝ} (hj : 0 < j) (hj1 : j < 1) (hc₀ : 0 < c₀)
    (hlo : c₀ * j ≤ flowLambda L β) (hhi : flowLambda L β ≤ C₀ * j) (hl1 : flowLambda L β < 1)
    (hG0 : c₀ ≤ flowG L β) (hGC : flowG L β ≤ C₀)
    (hγ : 0 < γ) (hγs : 60 * (k : ℝ) * γ ≤ 1 / 80)
    (hu : u = γ * Real.log j / Real.log (flowLambda L β))
    (hCt : 0 ≤ Ct) (hCp : 0 ≤ Cp) (hCl : 0 ≤ Cl) (hCh : 0 ≤ Ch)
    (a : Fin (2 * k) → ℕ) (ha3 : (∑ i, a i) ≤ 3)
    (htail : ∀ H : Fin (2 * k), J L β u (flat (ContactGraph.cycle k)) H a
      (badTest L β (flat (ContactGraph.cycle k)) u) ≤ Ct * j ^ (2 : ℝ))
    (hpath : boundaryError L β (ContactGraph.path s true) (first s)
      (markVector [first s, Fin.last s]) u ≤
        Cp * j ^ (1 - (30 * (s : ℝ) + 35) * γ) / Real.sqrt (flowG L β))
    (hprune : ∀ o e d : Fin (s + 1), (ContactGraph.path s true).odd o = true →
      (ContactGraph.path s true).odd e = false → (ContactGraph.path s true).odd d = false →
      J L β u (ContactGraph.path (s + 1) true) (first (s + 1))
          (markVector [keep s (first s), keep s (Fin.last s)])
          (fun A => F L β (ContactGraph.path s true) o e d (A ∘ keep s)) ≤
        j ^ (-5 * γ * (((s + 1 : ℕ) : ℝ) - s)) *
          J L β u (ContactGraph.path s true) (first s) (markVector [first s, Fin.last s])
            (F L β (ContactGraph.path s true) o e d) + Cl * j ^ (2 : ℝ))
    (hHS : volumeBiased L β (fun A => volumeBiased L β (fun D =>
      ((∑' x : Fin 6 → ℤ, let W := mergeRate L A ((· + x) '' D)
        if ENNReal.ofReal (Real.sqrt (flowG L β) * j ^ (1 / 40 : ℝ) * flowG L β *
          chiReal L β) < W then W else 0) /
        (ENNReal.ofReal (flowG L β) * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))) ^ 2)) ≤
      ENNReal.ofReal (Ch * j ^ (1 / 10 : ℝ)))
    (r : Fin (2 * k)) :
    boundaryError L β (ContactGraph.cycle k) r a u ≤
      (2 * k : ℝ) ^ 3 * ((Ct / c₀ + (1 + Ch / c₀ ^ (1 / 10 : ℝ)) ^ (2 * k - 1) * c₀ ^ (-3 : ℝ) * C₀) +
        (2 * k : ℝ) ^ 2 * ((Ct + Cp + Real.sqrt C₀ * Cl) / c₀)) * j ^ (1 / 80 : ℝ) := by
  have hg : ∃ m, ContactGraph.cycle k = ContactGraph.cycle m := ⟨k, rfl⟩
  have hγ7 : 7 * γ ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith
  have hC₀ : 0 ≤ C₀ := by
    have hl : 0 < flowLambda L β := (mul_pos hc₀ hj).trans_le hlo
    by_contra h
    push Not at h
    nlinarith
  let Clg := Ct / c₀ + (1 + Ch / c₀ ^ (1 / 10 : ℝ)) ^ (2 * k - 1) * c₀ ^ (-3 : ℝ) * C₀
  let Csm := (Ct + Cp + Real.sqrt C₀ * Cl) / c₀
  have hClg : 0 ≤ Clg := by positivity
  have hCsm : 0 ≤ Csm := by positivity
  let t := Real.sqrt (flowG L β) * j ^ (1 / 40 : ℝ) * flowG L β * chiReal L β
  have hb := Auxiliary1470.boundary_of_triples (γ := u) (Γ := u) hβ hg r a (fun _ => le_rfl)
    (fun A => (even_overlap_boundary_formula L _ A).2.2.2)
    (Clg * j ^ (1 / 80 : ℝ) + ((ContactGraph.cycle k).n : ℝ) ^ 2 * (Csm * j ^ (1 / 80 : ℝ)))
    (by positivity) (fun O E E' hO hE hE' hne => ?_)
  · refine hb.trans (le_of_eq ?_)
    change ((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) * (Clg * j ^ (1 / 80 : ℝ) +
      ((2 * k : ℕ) : ℝ) ^ 2 * (Csm * j ^ (1 / 80 : ℝ))))) = _
    push_cast
    ring
  refine Auxiliary1470.J_contacts hβ hg r a E E' t _ (fun _ => Auxiliary1470.loss_le_one _ _)
    (Csm * j ^ (1 / 80 : ℝ)) (Clg * j ^ (1 / 80 : ℝ)) (by positivity) ?_ ?_
  · intro B H hB hBE hBE' he
    exact small_point hL hβ hks hj hj1 hc₀ hlo hl1 hGC hγ hγs hu hCt hCp hCl a ha3 htail hpath
      hprune O E E' hO hE hE' hne B H hB hBE hBE' he r
  · refine le_of_eq_of_le ?_ (large_point hL hβ hk hj hj1 hc₀ hlo hhi hl1 hG0 hγ hγ7 hu hCt hCh a
      ha3 htail hHS O E E' hE r)
    unfold Auxiliary1470.J Auxiliary1033.J
    congr 2
    funext A x y
    dsimp only
    split_ifs <;> rfl

end Auxiliary2840
end Z6
