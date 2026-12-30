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
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.NormalizedScalarPathDeficitEquationsAux
import Z6.Assembly.ExactPositiveDeficitPathHierarchy

/-!
# Marked and second-moment path errors of the coarse-history substitution

The exact positive deficit path hierarchy supplies the derivatives of the marked and second-moment
path deficits. The uniform path estimate at frequency zero bounds the joint remainder.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2673

private theorem abs_eq_of_deriv {f : ℝ → ℝ} {x X b t s : ℝ} (h : deriv f x = X + b)
    (hY : X = t + s) : |deriv f x - t - s| = |b| := by
  rw [h, hY]
  congr 1
  ring

private theorem fin_bound {R a b u z B B' : ℝ} (hu : 0 < u) (hz : 0 < z) (hR : 0 ≤ R)
    (h : R / u + a / (u * z) + b / (u * z) ≤ B) (hB : B ≤ B') : a + b ≤ B' * u * z := by
  have h1 : a / (u * z) + b / (u * z) ≤ B := by
    have := div_nonneg hR hu.le
    linarith
  rw [← add_div, div_le_iff₀ (by positivity)] at h1
  calc a + b ≤ B * (u * z) := h1
    _ ≤ B' * (u * z) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = B' * u * z := by ring

set_option linter.unusedVariables false in
/-- The marked and second-moment path errors `EA`, `EK` at one rank `n`. -/
theorem sub7_marked_second (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβ0 : 1 / 2 ≤ (β : ℝ))
    (rankMax n : ℕ) [NeZero n] (hn : n ≤ rankMax)
    (j Cun cun C c : ℝ) (hj : 0 < j) (hj1 : j < 1)
    (hCun : 0 < Cun) (hCunC : Cun ≤ C) (hcun : c ≤ cun)
    (hun :
      let Site := Fin 6 → ℤ
      let Space := EuclideanSpace ℝ (Fin 6)
      let G := flowG L β
      let χ := chiReal L β
      let gx := G * χ
      let ζ := zetaReal L β
      let μ := percolationMeasure L β
      let θ (k : Space) : UnitAddTorus (Fin 6) := fun e =>
        ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
      let d (k : Space) (U : Finset Site) (u v : Site) :=
        ∑' z : Site, ∑' y : Site, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)
      let q (m : ℕ+) (U : Finset Site) (u v : Site) := (offDeficit L β U 1 m u v : ℂ)
      let rH (k : Space) (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
        finLift (fun B =>
          let del := (∑' x : Site, (attachWeight L B x : ℂ) *
            phasedDeletionIncrement L β B U x (-k)) / (gx * B.card : ℝ)
          (B.card : ℂ) * (markResidual L β (θ (-k)) B - del) *
            phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
      let r (p m : ℕ+) (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
        finLift (fun B => (((B.card : ℝ) ^ (p : ℕ) * contactResidual L β 1 B U *
          momentDeletionIncrement L β U B m v : ℝ) : ℂ)) (clusterOff U ω u)
      let r₂ (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
        finLift (fun B => ((ζ * B.card * contactResidual L β 2 B U *
          momentDeletionIncrement L β U B 1 v : ℝ) : ℂ)) (clusterOff U ω u)
      let change (take : ℂ → ℂ) (U : Finset Site) (f : Finset Site → ℂ)
          (rate : Set Site → ℝ) :=
        ∫ ω, ∑' Y : clustersOff U ω, (rate Y.val : ℂ) *
          finLift (fun B => take (f (U ∪ B) - f U)) Y ∂μ
      let normTerm : ℂ → ℂ := fun z => (‖z‖ : ℂ)
      let bound := Cun * j ^ cun
      0 < gx ∧ 0 < ζ ∧
      clockRhoH L β / (gx * cycleUnitU L β 2) +
        clockRhoM L β / (gx * cycleUnitU L β 2 * ζ) ≤ bound ∧
      ∀ (n : ℕ) [NeZero n], n ≤ rankMax →
        let internal (U : Finset Site) (ω : Bond → Bool) := fun e : Bond =>
          if ∀ x ∈ e.val, x ∈ U then ω e else false
        let kernel (i : Fin n) (k : Space) (take : ℂ → ℂ) (chord : Bool)
            (w : (Bond → Bool) → Finset Site → Site → Site → Site → Site → ℝ≥0)
            (ω : Bond → Bool) (A : Fin n → Finset Site) : ℂ × ℂ × ℂ :=
          let U := pathUnion A
          let a := (A i).card
          let W (Y : Set Site) := (mergeRate L U Y).toReal
          let Wmk (Y : Set Site) := (mergeRate L (A i) Y).toReal * (Y.encard : ℝ≥0∞).toReal
          let cut := if chord then
              ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
            else 0
          let rule (u v : Site) : ℂ × ℂ × ℂ :=
            let first := (gx : ℂ) * (∫ η, take (rH k U u v η) + take (rH (-k) U v u η) ∂μ) +
              change take U (fun D => d k D u v) W - (cut : ℂ) * d k U u v
            let marked := (a : ℂ) * ((gx : ℂ) *
              (∫ η, take (r 1 1 U u v η) + take (r 1 1 U v u η) ∂μ) +
              change take U (fun D => q 1 D u v) W - (cut : ℂ) * q 1 U u v) +
              (gx * a : ℝ) * take ((contactResidual L β 1 (A i) (otherClustersUnion A i) : ℂ) * q 1 U u v) +
              change take U (fun D => q 1 D u v) Wmk
            let second := (gx : ℂ) * (∫ η, take (r 1 2 U u v η) + 2 * take (r 2 1 U v u η) +
              take (r₂ U v u η) ∂μ) + change take U (fun D => q 2 D u v) W -
              (cut : ℂ) * q 2 U u v
            (first, marked, second)
          ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0),
          ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
            (interaction L (u.val - b) * interaction L (v.val - c) * (w (internal U ω) U b c u v : ℝ)) •
              rule u v
        let terms (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) (ω : Bond → Bool) :=
          fun A : {A : Fin n → Finset Site //
              (fun j => (A j : Set Site)) ∈ cycleTuples n ω (cluster ω 0)} =>
            (pathWeight L A.val).toReal • kern ω A.val
        let integrand (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) :=
          fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal)⁻¹ • ∑' A, terms kern ω A
        let normalized (e : ℂ × ℂ × ℂ) :=
          let unit := gx * cycleUnitU L β (n + 1)
          ‖e.1‖ / unit + ‖e.2.1‖ / (unit * ζ) + ‖e.2.2‖ / (unit * ζ)
        let estimate (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) :=
          (∀ᵐ ω ∂μ, Summable (terms kern ω)) ∧ Integrable (integrand kern) μ ∧
            normalized (∫ ω, integrand kern ω ∂μ) ≤ bound
        0 < cycleUnitU L β (n + 1) ∧
        ∀ (k : Space) (i : Fin n), ‖k‖ * corrLength L β ≤ 1 →
          estimate (kernel i k id true (fun _ _ _ _ _ _ => 1)) ∧
          estimate (kernel i k normTerm false (fun _ _ _ _ _ _ => 1)) ∧
          (n = 1 →
            ∀ w : (Bond → Bool) → Finset Site → Site → Site → Site → Site → ℝ≥0,
              (∀ F b c u v, Measurable fun ω => w ω F b c u v) →
              (∀ ω F b c u v, w ω F b c u v ≤ 1) →
              estimate (kernel i k id false w) ∧ estimate (kernel i k normTerm false w))
      ) :
    let G := flowG L β
    let χ := chiReal L β
    let unit := G * χ * cycleUnitU L β (n + 1)
    let A (x : ℝ) (r : ℕ) [NeZero r] := markedPathDeficit L x.toNNReal r
    let K (x : ℝ) (r : ℕ) [NeZero r] := secondMomentPathDeficit L x.toNNReal r
    let ζ := zetaReal L β
    let c₃ (l : Fin (n + 2)) := cycleSum L β (n + 2) (markVector [0, 1, l])
    let EK := deriv (fun x => K x n) β - 3 * G * χ * K β n -
      ((n + 2 : ℕ) * K β (n + 1) + 2 * A β (n + 1) (Fin.last n) +
        (c₃ 1).toReal + G * χ * ζ * (1 + vRate L β / 3) * pathDeficit L β n)
    DifferentiableAt ℝ (fun x => K x n) (β : ℝ) ∧ c₃ 1 < ⊤ ∧
    ∀ i : Fin n,
      let EA := deriv (fun x => A x n i) β - 3 * G * χ * A β n i -
        (((i.val : ℝ) + 2) * A β (n + 1) i.succ +
          ((n : ℝ) - i.val + 1) * A β (n + 1) i.castSucc + (c₃ i.succ.succ).toReal)
      DifferentiableAt ℝ (fun x => A x n i) (β : ℝ) ∧ c₃ i.succ.succ < ⊤ ∧
      |EA| + |EK| ≤ C * j ^ c * unit * ζ := by
  have hx : 0 < (β : ℝ) := by linarith
  obtain ⟨hg, hz, -, hrank⟩ := hun
  obtain ⟨hu, hk⟩ := hrank n hn
  obtain ⟨hh, ha, hfin, hiK, hdK⟩ := exact_positive_deficit_path_hierarchy L hL β hβ n
  obtain ⟨hiR, hiC, hiD, -⟩ := hh 0
  have hbd : Cun * j ^ cun ≤ C * j ^ c := by
    have h1 : j ^ cun ≤ j ^ c := Real.rpow_le_rpow_of_exponent_ge hj hj1.le hcun
    have h2 : 0 ≤ j ^ cun := Real.rpow_nonneg hj.le _
    calc Cun * j ^ cun ≤ C * j ^ cun := mul_le_mul_of_nonneg_right hCunC h2
      _ ≤ C * j ^ c := mul_le_mul_of_nonneg_left h1 (hCun.le.trans hCunC)
  dsimp only
  have hKd := hdK.hasDerivAt (Ici_mem_nhds hx)
  refine ⟨hKd.differentiableAt, hfin, ?_⟩
  intro i
  obtain ⟨hc3, hiA, hdA⟩ := ha i
  have hAd := hdA.hasDerivAt (Ici_mem_nhds hx)
  refine ⟨hAd.differentiableAt, hc3, ?_⟩
  obtain ⟨_, hi, he⟩ := (hk 0 i (by simp)).1
  let θ (k : EuclideanSpace ℝ (Fin 6)) : UnitAddTorus (Fin 6) :=
    fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
  let g := flowG L β * chiReal L β
  let rh (k : EuclideanSpace ℝ (Fin 6)) (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ)
      (ω : Bond → Bool) :=
    finLift (fun S =>
      let del := (∑' x : Fin 6 → ℤ, (attachWeight L S x : ℂ) *
        phasedDeletionIncrement L β S U x (-k)) / (g * S.card : ℝ)
      (S.card : ℂ) * (markResidual L β (θ (-k)) S - del) *
        phasedDeletionIncrement L β U S v k) (clusterOff U ω u)
  let H (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) :=
    ∫ ω, rh 0 U u v ω + rh (-0) U v u ω ∂percolationMeasure L β
  let t' (a : Auxiliary564.Path n) :=
    ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (a j) (a l)).toReal
  let c' (a : Auxiliary564.Path n) := contactResidual L β 1 (a i) (otherClustersUnion a i)
  let ker (_ : Auxiliary564.Ω) (a : Auxiliary564.Path n) := Auxiliary564.raw L β (a 0) (a (Fin.rev 0)) (pathUnion a)
    (a i) g (t' a) (c' a) (H (pathUnion a))
  have eq := Auxiliary564.transfer (f := ker) hL hβ hiR hiC hiD hiA hiK hi (fun _ a =>
    Auxiliary564.raw_eq hL hβ (a 0) (a (Fin.rev 0)) (pathUnion a) (a i) g (t' a) (c' a)
      (H (pathUnion a)))
  let u := g * cycleUnitU L β (n + 1)
  let normed (e : Auxiliary564.E) :=
    ‖e.1‖ / u + ‖e.2.1‖ / (u * zetaReal L β) + ‖e.2.2‖ / (u * zetaReal L β)
  have hb := le_trans (congrArg normed eq).symm.le he
  simp only [normed, Complex.norm_real, Real.norm_eq_abs] at hb
  rw [abs_eq_of_deriv hAd.deriv ?_, abs_eq_of_deriv hKd.deriv ?_]
  · exact fin_bound (mul_pos hg hu) hz (norm_nonneg _) hb hbd
  · simp only [Real.toNNReal_coe]
    push_cast
    ring
  · simp only [Real.toNNReal_coe]
    ring

end Auxiliary2673
end Z6
