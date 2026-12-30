module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import all Z6.Proofs.PhasedPathRemainderCurvatureBoundAux
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import all Z6.Proofs.GenuineCycleTopRankProfileCurvature
import all Z6.Proofs.ClockRankOneAttachmentAndPairErrors
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Proofs.NormalizedScalarPathDeficitEquationsAux
import Z6.Analysis.Interpolation

/-!
# Curvature of the phased path remainder

The path-error input fixes the smallness exponent. We then choose a sufficiently high order in the
term-derivative input and interpolate along the six rescaled coordinate lines.
-/

public section
open Classical Filter MeasureTheory UnitAddTorus
open Classical MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary659
open Auxiliary580

private theorem curvature {j : ℕ} (hj : 2 ≤ j) :
    ∃ C > (0 : ℝ), ∀ (F : Space → ℂ) (ξ U ε K : ℝ), 0 ≤ ξ → 0 < U → 0 ≤ ε → 0 ≤ K →
    (∀ k, ‖k‖ * ξ ≤ 1 → ‖F k‖ / U ≤ ε) →
    (∀ k, ‖k‖ * ξ ≤ 1 → ContDiffAt ℝ (2 * j : ℕ) F k ∧
      ∀ e : Fin 6, ‖iteratedDeriv (2 * j) (fun u : ℝ =>
        F (k + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤ K * ξ ^ (2 * j) * U) →
    ContDiffAt ℝ 2 F 0 ∧ ‖Laplacian.laplacian F 0‖ / (U * ξ ^ 2) ≤
      C * (ε + ε ^ (1 - 1 / (j : ℝ)) * K ^ (1 / (j : ℝ))) := by
  obtain ⟨C, hC⟩ := interpolation_bound.{0} hj
  refine ⟨6 * (|C| + 1), by positivity, ?_⟩
  intro F ξ U ε K hξ hU hε hK hs hd
  have hF := (hd 0 (by simp)).1
  have hF2 : ContDiffAt ℝ 2 F 0 := hF.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * j))
  refine ⟨hF2, ?_⟩
  rcases hξ.eq_or_lt with h|hξ
  · subst ξ
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,div_zero]
    positivity
  let B := ε + ε ^ (1 - 1 / (j : ℝ)) * K ^ (1 / (j : ℝ))
  have hB : 0 ≤ B := by unfold B; positivity
  have hline (e : Fin 6) :
      ‖iteratedDeriv 2 (fun u : ℝ => F (0 + u • EuclideanSpace.single e (1 : ℝ))) 0‖ /
        (U * ξ ^ 2) ≤ (|C| + 1) * B := by
    let v := EuclideanSpace.single e (1 : ℝ)
    let f := fun t : ℝ => F (ξ⁻¹ • (t • v)) / (U : ℂ)
    have hk (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ‖ξ⁻¹ • (t • v)‖ * ξ ≤ 1 := by
      have ht' := abs_le.mpr ht
      simp only [norm_smul, show ‖v‖ = 1 by simp [v], mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hξ)]
      field_simp
      exact ht'
    have hf (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ (2 * j : ℕ) f t := by
      have hlin : ContDiffAt ℝ (2 * j : ℕ) (fun t : ℝ => ξ⁻¹ • (t • v)) t := by fun_prop
      exact ((hd _ (hk t ht)).1.comp t hlin).div_const _
    have hsmall (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ‖f t‖ ≤ ε := by
      unfold f
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hU.le]
      exact hs _ (hk t ht)
    have hhigh (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
        ‖iteratedDerivWithin (2 * j) f (Icc (-1 : ℝ) 1) t‖ ≤ K := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) (hf t ht) ht]
      have hshift : iteratedDeriv (2 * j) f t = iteratedDeriv (2 * j) (fun s => f (t + s)) 0 := by
        simpa using (congrFun (iteratedDeriv_comp_const_add (2 * j) f t) 0).symm
      have he : (fun s => f (t + s)) = fun s : ℝ => F (ξ⁻¹ • (t • v + s • v)) / (U : ℂ) := by
        funext s; simp only [f, add_smul]
      have h := hd _ (hk t ht)
      rw [hshift, he, Auxiliary861.line_scale F ξ U (t • v) e h.1, norm_smul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hU.le, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h.2 e) hU.le)
        (by positivity : 0 ≤ ξ⁻¹ ^ (2 * j))).trans_eq ?_
      rw [inv_pow]
      field_simp
    have hi := hC ℂ f ε K (fun t ht => (hf t ht).contDiffWithinAt) hsmall hhigh
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h2 : ContDiffAt ℝ (2 : ℕ) f 0 :=
      (hf 0 h0).of_le (by exact_mod_cast (by omega : 2 ≤ 2 * j))
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) h2 h0] at hi
    have he := Auxiliary861.line_scale (n := 2) F ξ U 0 e (by simpa using hF2)
    simp only [smul_zero, zero_add] at he
    simp only [f, v, he, norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hU.le,
      inv_pow, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ξ))] at hi
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) hB)
    refine le_trans (le_of_eq ?_) hi
    simp only [zero_add]
    field_simp
  rw [Auxiliary861.laplacian_eq_sum_lines F 0 hF2]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum (fun e _ => hline e)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B]
  push_cast
  ring

private theorem order_choice {a : ℝ} (ha : 0 < a) :
    ∃ j : ℕ, 2 ≤ j ∧ 0 < a * (1 - 1 / (j : ℝ)) - 2 / (j : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 + 2 / a)
  let j := max 2 m
  have hj : 2 ≤ j := le_max_left _ _
  have h : 1 + 2 / a < (j : ℝ) := hm.trans_le (by exact_mod_cast le_max_right 2 m)
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hl : 2 / a < (j : ℝ) - 1 := by linarith
  rw [div_lt_iff₀ ha] at hl
  refine ⟨j, hj, ?_⟩
  field_simp
  linarith

private theorem curvature_power {j : ℕ} (hj : 2 ≤ j) {a A D : ℝ} (ha : 0 < a)
    (hA : 0 < A) (hD : 0 < D) :
    ∃ C > (0 : ℝ), ∀ (F : Space → ℂ) (ξ U lam : ℝ),
    0 ≤ ξ → 0 < U → 0 < lam → lam ≤ 1 →
    (∀ k, ‖k‖ * ξ ≤ 1 → ‖F k‖ / U ≤ A * lam ^ a) →
    (∀ k, ‖k‖ * ξ ≤ 1 → ContDiffAt ℝ (2 * j : ℕ) F k ∧
      ∀ e : Fin 6, ‖iteratedDeriv (2 * j) (fun u : ℝ =>
        F (k + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤ D * U * ξ ^ (2 * j) * lam ^ (-(2 : ℤ))) →
    ContDiffAt ℝ 2 F 0 ∧ ‖Laplacian.laplacian F 0‖ / (U * ξ ^ 2) ≤
      C * lam ^ (a * (1 - 1 / (j : ℝ)) - 2 / (j : ℝ)) := by
  obtain ⟨I,hI,hi⟩ := curvature hj
  refine ⟨I * (A + A ^ (1 - 1 / (j : ℝ)) * D ^ (1 / (j : ℝ))), by positivity, ?_⟩
  intro F ξ U lam hξ hU hl hl1 hs hd
  have h := hi F ξ U (A * lam ^ a) (D * lam ^ (-2 : ℝ)) hξ hU (by positivity) (by positivity) hs
    (fun k hk => ⟨(hd k hk).1, fun e => ((hd k hk).2 e).trans_eq (by
      rw [← Real.rpow_intCast]; push_cast; ring)⟩)
  have hp := Auxiliary861.power_bound hj ha hA.le hD.le (le_refl 0) hl hl1 rfl
  simp only [add_zero] at hp
  rw [mul_assoc I]
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left hp hI.le)⟩

private noncomputable def lifted {n : ℕ} [NeZero n] (L : ℕ) (β : ℝ≥0)
    (w : Config → Weight n) (k : Space) :=
  inside L β w (fun _ u v => att L β k u v) +
  inside L β w (fun A u v => ∫ ω, labelledRootAttachment L β (pathUnion A) ω v u
    (fun z => F16.latticePhase k (-z)) ∂μ L β) -
  center L β k * inside L β w (fun A u v => vol L β (pathUnion A) u v k) -
  inside L β w (fun A u v => vol L β (pathUnion A) u v k *
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), ((mergeRate L (A i) (A j)).toReal : ℂ))) -
  inside L β w (fun A u v => loss L β k (pathUnion A) u v)

private theorem lifted_eq {n : ℕ} [NeZero n] (L : ℕ) (β : ℝ≥0) (w : Config → Weight n) :
    lifted L β w = err L β w := by
  funext k
  simp only [lifted, err, inside_eq]

private noncomputable def signedRule {n : ℕ} [NeZero n] (L : ℕ) (β : ℝ≥0) (k : Space)
    (chord : Bool) (A : T n) (u v : Out (pathUnion A)) : Triple :=
  let t := if chord then rate L A else 0
  let U := pathUnion A
  ((gx L β : ℂ) * (∫ ω, rh L β k u v ω + rh L β (-k) v u ω ∂μ L β) +
    domain L β k U u v - (t : ℂ) * vol L β U u v k,
   (Auxiliary564.rule L β U (A 0) (gx L β) t (contactResidual L β 1 (A 0) (otherClustersUnion A 0))
      (fun _ _ => 0) u v).2)

private noncomputable def packed {n : ℕ} [NeZero n] (L : ℕ) (β : ℝ≥0) (k : Space)
    (chord : Bool) (q : Weight n) (_ : Config) (A : T n) : Triple :=
  ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ∑' u : Out (pathUnion A), ∑' v : Out (pathUnion A),
    (interaction L (u.val - b) * interaction L (v.val - c) * (q A b c : ℝ)) •
      signedRule L β k chord A u v

private theorem packed_one {n : ℕ} [NeZero n] (L : ℕ) (β : ℝ≥0) (k : Space) (hn : n = 1)
    (q : Weight n) (ω : Config) (A : T n) :
    (packed L β k false (fun B => q (fun _ => pathUnion B)) ω A).1 = total L q (first L β k) A := by
  refine project_kernel L A (signedRule L β k false A) (q (fun _ => pathUnion A)) q
    (first L β k) ?_ ?_
  · intro b c
    rw [constant_tuple hn A]
  · intro u v
    rw [first, rate_one hn]
    rfl

private theorem packed_all {n : ℕ} [NeZero n] (L : ℕ) (β : ℝ≥0) (k : Space)
    (ω : Config) (A : T n) :
    (packed L β k true (fun _ _ _ => 1) ω A).1 = total L (fun _ _ _ => 1) (first L β k) A :=
  project_kernel L A (signedRule L β k true A) (fun _ _ => 1) (fun _ _ _ => 1)
    (first L β k) (fun _ _ => rfl) (fun _ _ => rfl)

end Auxiliary659
open Auxiliary659

set_option linter.unusedVariables false in
/-- The first premise gives smallness with fixed seed labels. The second premise controls the high
derivatives in physical frequencies. -/
theorem phased_path_remainder_curvature_bound_of_inputs
    (h_uniform_deficit_path_error_reduction : ∀ (rankMax : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Space := EuclideanSpace ℝ (Fin 6)
        let G := flowG L β
        let χ := chiReal L β
        let gx := G * χ
        let ζ := zetaReal L β
        let μ := percolationMeasure L β
        let lam := flowLambda L β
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
        let bound := C * lam ^ c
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
                estimate (kernel i k id false w) ∧ estimate (kernel i k normTerm false w)))
    (h_phased_path_remainder_term_derivative_bounds : ∀ (n : ℕ) (_inst : NeZero n) (j : ℕ) (hj : 1 ≤ j)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let lam := flowLambda L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (w η A.val b c u.val v.val : ℂ) *
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
        let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
          X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
            Ch w (phased k) - DD w (phased k)
        let line := fun (k : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) (z : ℝ) =>
          k + z • EuclideanSpace.single e (1 : ℝ)

        let B := flowB L β
        let unit := G * χ * cycleUnitU L β (n + 1)
        ∀ w : LabelWeight, (∀ η A b c u v, w η A b c u v ≤ 1) →
          (∀ A b c u v, Measurable (fun η => w η A b c u v)) → (n ≠ 1 → w = one) →
          let terms : Fin 5 → EuclideanSpace ℝ (Fin 6) → ℂ := ![
            (fun k => X w (phased k)), (fun k => Y w (phased k)),
            (fun k => (2 * G * χ : ℝ) * r k * H w (phased k)),
            (fun k => Ch w (phased k)), (fun k => DD w (phased k))]
          ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ContDiffAt ℝ (2 * j : ℕ) r k ∧
            (∀ i, ContDiffAt ℝ (2 * j : ℕ) (terms i) k) ∧ ContDiffAt ℝ (2 * j : ℕ) (E w) k ∧
            ∀ e : Fin 6,
              (∀ l : ℕ, l ≤ 2 * j →
                ‖iteratedDeriv l (fun z => r (line k e z)) 0‖ ≤ C * ξ ^ l) ∧
              (∀ i, ‖iteratedDeriv (2 * j) (fun z => terms i (line k e z)) 0‖ ≤
                C * ξ ^ (2 * j) * χ ^ (n + 3) * G ^ (n - 1) * B ^ n) ∧
              ‖iteratedDeriv (2 * j) (fun z => E w (line k e z)) 0‖ ≤
                C * unit * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)))
    (n : ℕ) [NeZero n] (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let lam := flowLambda L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
        let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
          X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
            Ch w (phased k) - DD w (phased k)
        ∀ w : LabelWeight, (∀ η A b c, w η A b c ≤ 1) →
          (∀ A b c, Measurable (fun η => w η A b c)) → (n ≠ 1 → w = one) →
          ContDiffAt ℝ 2 (E w) 0 ∧
          ‖Laplacian.laplacian (E w) 0‖ / (G * χ * cycleUnitU L β (n + 1) * ξ ^ 2) ≤ C * lam ^ c := by
  obtain ⟨a,ha,hs⟩ := h_uniform_deficit_path_error_reduction n Cb CopAbs δ c₀ K K'
    hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨j,hj,hc⟩ := order_choice ha
  refine ⟨_,hc,fun M => ?_⟩
  obtain ⟨τ,hτ,hs⟩ := hs M
  obtain ⟨D,hD,Ld,hd⟩ := h_phased_path_remainder_term_derivative_bounds n inferInstance
    j (by omega) δ c₀ K K' hδ hc₀ hc₀₁ M
  refine ⟨τ,hτ,?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨A,hA,Ls,hs⟩ := hs τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨C,hC,hi⟩ := curvature_power hj ha hA hD
  obtain ⟨Lx,hx⟩ := Auxiliary269.exists_entryJ_small hc₀ one_pos
  refine ⟨C,hC,max (max Ls Ld) (max Lx 1),?_⟩
  intro L hL T hE β hb h₀ hT
  simp only [max_le_iff] at hL
  have hL1 := hL.2.2
  obtain ⟨hl,hl1⟩ := rankOne_stopped_lambda_bounds hL1 (hx L hL.2.1 hL1) hE.1 hb h₀ hT
  obtain ⟨hg,hz,_,hr⟩ := hs L hL.1.1 T hE β hb h₀ hT
  obtain ⟨hu,hr⟩ := hr n le_rfl
  have hd' := hd L hL.1.2 T hE.1 β hb h₀ hT
  intro Site Shape Tuple Test LabelWeight one G χ ξ lam U path phased r d H X Y Ch DD E
    w hw hm h1
  let unit := G * χ * cycleUnitU L β (n + 1)
  have hunit : 0 < unit := mul_pos hg hu
  refine hi (err L β w) ξ unit lam (corrLength_nonneg L β) hunit hl hl1 ?_ ?_
  · intro k hk
    have h := hr k 0 hk
    by_cases hn : n = 1
    · -- Average over configurations realizing each tuple. At rank one the union
      -- identifies the tuple, so the new weight can ignore the internal bonds.
      obtain ⟨q,hq,hrep⟩ := average L β hw hm
      let z := fun (_ : Bond → Bool) (F : Shape) (b c _ _ : Site) => q (fun _ => F) b c
      have hz' := (h.2.2 hn z (fun _ _ _ _ _ => measurable_const)
        (fun _ _ _ _ _ _ => hq _ _ _)).1
      exact from_estimate hL1 hb hrep hq hw hm k hunit hz
        (packed L β k false (fun B => q (fun _ => pathUnion B))) hz' (packed_one L β k hn q)
    · have ho : Represents L β w (fun _ _ _ => 1) := by
        rw [h1 hn]
        exact rep_const L β _
      exact from_estimate hL1 hb ho (fun _ _ _ => le_rfl) hw hm k hunit hz
        (packed (n := n) L β k true (fun _ _ _ => 1)) h.1 (packed_all L β k)
  · intro k hk
    -- Extend the label weight constantly in the two exterior vertices.
    let w' := fun (ω : Bond → Bool) (B : Tuple) (b c _ _ : Site) => w ω B b c
    have hw' (hn : n ≠ 1) : w' = fun _ _ _ _ _ _ => 1 := by
      unfold w'
      rw [h1 hn]
    have h := hd' w' (fun _ _ _ _ _ _ => hw _ _ _ _)
      (fun _ _ _ _ _ => hm _ _ _) hw' k hk
    rw [← lifted_eq]
    exact ⟨h.2.2.1,fun e => (h.2.2.2 e).2.2⟩

end Z6
