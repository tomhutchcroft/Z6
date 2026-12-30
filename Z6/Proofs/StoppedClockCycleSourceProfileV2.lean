module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvature
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvatureAux
import all Z6.Proofs.ClockPairBridgePolynomialCycleCoefficientsAux
import all Z6.Proofs.ClockStationaryProfileEquations
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Proofs.ClockRadialProfilePushforwardIntegral
import Z6.Proofs.ClockStoppedScaleConsequencesAlt

/-!
# Stopped cycle source profile

The spatial cut identity at zero frequency gives the two-mark coefficients and the tested even
cycle.
-/

public section

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate

namespace Z6

section Helpers

open Filter Set
open scoped BigOperators
namespace Auxiliary2315

noncomputable section

private lemma lower {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (h : ∀ i, 0 < f i) :
    ∃ m > (0 : ℝ), ∀ i, m ≤ f i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨f i, h i, fun j => hi j (Finset.mem_univ _)⟩

private lemma enlarge {lam a A p q x : ℝ} (hlam : 0 < lam) (h₁ : lam ≤ 1)
    (ha : 0 < a) (hA : a ≤ A) (hp : p ≤ q) (hx : x ≤ a * lam ^ q) :
    x ≤ A * lam ^ p :=
  hx.trans (mul_le_mul hA (Real.rpow_le_rpow_of_exponent_ge hlam h₁ hp)
    (Real.rpow_nonneg hlam.le _) (ha.le.trans hA))

private noncomputable def positiveArg (x : ℝ) := if 0 < x then x else 1

private lemma arg_pos (x : ℝ) : 0 < positiveArg x := by
  unfold positiveArg
  split <;> first | assumption | exact zero_lt_one

private lemma early {L R : ℕ} (hL : 1 ≤ L) (hR : 2 ≤ R) {B γ c C : ℝ}
    (hf : EntryFixedRank B R (1 / 2) γ c 1 C L) (b : ℝ≥0)
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L / 8 ≤ flowTime L b) (ht : flowTime L b ≤ entryS0 L) :
    F20b.EarlyCycleSystem R (1 / 2) (positiveArg c) 1 (positiveArg C) L b := by
  have he := (hf.2.2.2.2 b hb hs ht).2.1
  -- A nonpositive C would force the rank-two normalized mass to be both zero and one.
  have hC : 0 < C := by
    by_contra! hn
    obtain ⟨_, _, _, _, hsize, herr, _⟩ := (he.2 2 le_rfl hR).2.2.1 1 (by decide)
    have hj := (entryJ_pos hL).le
    have hh := hsize.trans (mul_nonpos_of_nonpos_of_nonneg hn (Real.rpow_nonneg hj _))
    have he' := herr.trans (mul_nonpos_of_nonpos_of_nonneg hn (Real.rpow_nonneg hj _))
    have hz := (abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans hh)).2
    have ho := (abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans he')).1
    rw [show cycleConst 2 = 1 by norm_num [cycleConst]] at ho
    linarith only [hz, ho]
  rwa [positiveArg, ite_eq_left hf.2.1, positiveArg, ite_eq_left hC]

private lemma source_at_zero (L : ℕ) (β : ℝ≥0) (t : ℕ → ℝ)
    (h : Integrable (Auxiliary752.osc 0 t) (F18.sourceLaw L β)) :
    (Auxiliary752.Φ L β t 0).re = clockCycleSource L β t := by
  change Complex.reCLM (∫ p, Auxiliary752.osc 0 t p ∂F18.sourceLaw L β) = _
  rw [← Complex.reCLM.integral_comp_comm h]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by simp [Auxiliary752.osc, F16.latticePhase]

private lemma projected (L : ℕ) (β : ℝ≥0) (t : ℕ → ℝ)
    (h : Integrable (Auxiliary752.osc 0 t) (F18.sourceLaw L β)) :
    Integrable (fun p => t p.1) (F18.sourceLaw L β) := by
  simpa [Function.comp_def, Auxiliary752.osc, F16.latticePhase] using Complex.reCLM.integrable_comp h

private lemma unit_pos {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (r : ℕ) : 0 < cycleUnitU L β r := by
  have hg := Auxiliary243.flowG_pos hL hβ
  have hχ := chiReal_pos (show ENNReal.ofReal (β : ℝ) < criticalIntensity L by simpa using hβ)
  have hl := flowLambda_pos hL (NNReal.coe_pos.mpr hβ0) (by simpa using hβ)
  unfold cycleUnitU
  positivity

private lemma polynomial {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hb : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hn : 0 < clockScale L β) (d : ℕ) :
    clockCycleSource L β (Auxiliary752.poly (clockScale L β) d) =
      normalizedCycleSum L β (d + 3) (markVector [0, 1]) := by
  have h := Auxiliary752.law hL hb hβ hn (unit_pos hL hb hβ 3) d (fun _ => 1)
    (by simp) (by simp) 0
  have he := h.2.2 Complex.reCLM
  change (Auxiliary752.Φ L β (Auxiliary752.poly (clockScale L β) d) 0).re = _ at he
  rw [source_at_zero L β _ h.1] at he
  rw [he]
  simp only [ENNReal.ofReal_one]
  have hp : Auxiliary752.atom 0 Complex.reCLM = fun _ => 1 := by
    funext x
    simp [Auxiliary752.atom, F16.latticePhase]
  have hzero : Auxiliary752.atom 0 (-Complex.reCLM) = fun _ => 0 := by
    funext x
    simp [Auxiliary752.atom, F16.latticePhase]
  rw [hp, hzero, Auxiliary752.plain, Auxiliary752.plain]
  have h0 : Auxiliary574.anchored L β (0 : Fin (d+3))
      (fun D => cycleWeight L (Auxiliary574.shapes D) * Auxiliary752.marks (fun _ => 0) (D 0) (D 1)) = 0 := by
    simp [Auxiliary574.anchored, Auxiliary752.marks]
  rw [h0, ENNReal.toReal_zero, sub_zero, normalizedCycleSum_two_marks,
    Auxiliary711.two (d := d+2) hβ]
  congr 3
  funext D
  simp [Auxiliary752.marks, Auxiliary711.weight, nsmul_eq_mul]

private abbrev terminalMarks (m : ℕ) (hm : 3 < m) : Fin m → ℕ :=
  markVector [⟨0, by omega⟩, ⟨m-1, by omega⟩]

private abbrev terminalTest (m : ℕ) (hm : 3 < m) (t : ℕ → ℝ) :
    LabelledTest (Auxiliary752.graph m) (terminalMarks m hm) :=
  fun η _ ℓ _ =>
    ENNReal.ofReal (t (pivotalDist (η ⟨3, hm⟩)
      (ℓ ((finRotate m).symm ⟨3, hm⟩)).2 (ℓ ⟨3, hm⟩).1))

private lemma terminal_zero {L m : ℕ} {β : ℝ≥0} (hm : 3 < m) (t : ℕ → ℝ)
    (ht : ∀ j, 0 ≤ t j) :
    (Auxiliary752.gen L β m hm t 0).re =
      exposureG L β (Auxiliary752.graph m) ⟨0, by change 0 < m; omega⟩ (terminalMarks m hm) (terminalTest m hm t) := by
  classical
  have h0 : terminalMarks m hm ⟨0, by omega⟩ = 1 := by
    have hn : (⟨m-1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    simp [terminalMarks, markVector, hn]
  have hlast : terminalMarks m hm ⟨m-1, by omega⟩ = 1 := by
    have hn : (⟨0, by omega⟩ : Fin m) ≠ ⟨m-1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    simp [terminalMarks, markVector, hn]
  have hv (v : (i : Fin m) → Fin (terminalMarks m hm i) → Site) :
      (∑ s : Fin (terminalMarks m hm ⟨0, by omega⟩),
        ∑ r : Fin (terminalMarks m hm ⟨m-1, by omega⟩),
          F16.latticePhase (0 : EuclideanSpace ℝ (Fin 6))
            (v ⟨m-1, by omega⟩ r - v ⟨0, by omega⟩ s)) = 1 := by
    simp [F16.latticePhase, h0, hlast]
  unfold Auxiliary752.gen
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  change exposureG L β (Auxiliary752.graph m) _ (terminalMarks m hm) _ - _ = _
  simp only [hv, mul_one, neg_apply, Complex.reCLM_apply,
    Complex.ofReal_re]
  have hz : (fun (η : Fin m → Bond → Bool) (_ : Fin m → Finset Site)
      (ℓ : Fin m → Site × Site) (_ : (i : Fin m) → Fin (terminalMarks m hm i) → Site) =>
        ENNReal.ofReal (-t (pivotalDist (η ⟨3,hm⟩) (ℓ ((finRotate m).symm ⟨3,hm⟩)).2
          (ℓ ⟨3,hm⟩).1))) = fun _ _ _ _ => 0 := by
    funext η A ℓ v
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (ht _))
  rw [hz]
  simp [exposureG, exposureSum, labelledWeight, terminalTest]

private lemma terminal {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hb : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hn : 0 < clockScale L β)
    (d m : ℕ) (hd : 3 ≤ d) (he : m = d+3) (hm : 3 < m) (t : ℕ → ℝ)
    (ht : ∀ j, 0 ≤ t j) (ht' : ∀ j, t j ≤ 1) :
    clockCycleSource L β (Auxiliary752.coeff (clockScale L β) d t) =
      exposureG L β (Auxiliary752.graph m) ⟨0, by change 0 < m; omega⟩ (terminalMarks m hm) (terminalTest m hm t) := by
  have h := Auxiliary752.law hL hb hβ hn (unit_pos hL hb hβ 3) d t ht ht' 0
  rw [← source_at_zero L β _ h.1,
    ← Auxiliary752.tested hL hb hβ hn (unit_pos hL hb hβ 3) hd m hm he t ht ht']
  exact terminal_zero hm t ht

private lemma scalar_cut {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hb : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hn : 0 < clockScale L β) (d : ℕ) (z : ℝ)
    (ht : ∀ j, 0 ≤ clockTest (clockScale L β) z j)
    (ht' : ∀ j, clockTest (clockScale L β) z j ≤ 1)
    (hcut : ∀ j, clockTest (clockScale L β) z j =
      (∑ i ∈ Finset.range d, (-z)^i * Auxiliary752.poly (clockScale L β) i j) +
      (-z)^d * Auxiliary752.coeff (clockScale L β) d (clockTest (clockScale L β) z) j) :
    Integrable (fun p => clockTest (clockScale L β) z p.1) (F18.sourceLaw L β) ∧
    clockCycleSource L β (clockTest (clockScale L β) z) =
      (∑ i ∈ Finset.range d, (-z)^i * clockCycleSource L β (Auxiliary752.poly (clockScale L β) i)) +
      (-z)^d * clockCycleSource L β
        (Auxiliary752.coeff (clockScale L β) d (clockTest (clockScale L β) z)) := by
  let n := clockScale L β
  let f (i : ℕ) (p : ℕ × ℕ × Site) := (-z)^i * Auxiliary752.poly n i p.1
  let g (p : ℕ × ℕ × Site) := (-z)^d * Auxiliary752.coeff n d (clockTest n z) p.1
  have hf (i : ℕ) (_ : i ∈ Finset.range d) : Integrable (f i) (F18.sourceLaw L β) :=
    (projected L β _ ((Auxiliary752.law hL hb hβ hn (unit_pos hL hb hβ 3) i (fun _ => 1)
      (by simp) (by simp) 0).1)).const_mul _
  have hg : Integrable g (F18.sourceLaw L β) :=
    (projected L β _ ((Auxiliary752.law hL hb hβ hn (unit_pos hL hb hβ 3) d (clockTest n z)
      ht ht' 0).1)).const_mul _
  have hfg := (integrable_finsetSum _ hf).add hg
  have he : (fun p : ℕ × ℕ × Site => clockTest n z p.1) =
      fun p => (∑ i ∈ Finset.range d, f i p) + g p := funext fun p => hcut p.1
  refine ⟨he ▸ hfg, ?_⟩
  unfold clockCycleSource
  rw [he, integral_add (integrable_finsetSum _ hf) hg, integral_finsetSum _ hf]
  simp only [f, g, integral_const_mul]
  rfl

private abbrev model (d : ℕ) (z : ℝ) (r : ℝ) := r ^ (d+1) * clockRadialKernel z r

private lemma model_integrable (d : ℕ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) (1/2)) :
    Integrable (model d z) clockRadialMeasure := by
  have h : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hz.1]; linarith [hz.2]
  simpa only [model, RCLike.ofReal_real_eq_id, id_eq, pow_one] using
    Auxiliary666.integrable_term h (d+1) 1

private lemma model_zero (d : ℕ) :
    (∫ r, model d 0 r ∂clockRadialMeasure) = cycleConst (d+3) := by
  have h (j : ℕ) : IntervalIntegrable (fun r : ℝ => r ^ (j+1)) volume 0 1 :=
    (continuous_id.pow _).intervalIntegrable _ _
  rw [Auxiliary666.int_eq]
  have he (r : ℝ) : (3 * (1-r)^2) • model d 0 r =
      3 * (r^(d+1) - 2 * r^(d+1+1) + r^(d+1+2)) := by
    simp [model, clockRadialKernel, smul_eq_mul, pow_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((h d).sub ((h (d+1)).const_mul _)) (h (d+2)),
    intervalIntegral.integral_sub (h d) ((h (d+1)).const_mul _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, cycleConst, Nat.cast_add, Nat.cast_one]
  push_cast
  ring_nf
  field_simp
  ring

private lemma model_cut (d : ℕ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) (1/2)) :
    (∑ i ∈ Finset.range d, (-z)^i * cycleConst (i+3)) +
      (-z)^d * (∫ r, model d z r ∂clockRadialMeasure) = clockCycleProfile z := by
  induction d with
  | zero => simp [model, clockCycleProfile]
  | succ d ih =>
    have he : (∫ r, model d z r ∂clockRadialMeasure) =
        cycleConst (d+3) + (-z) * (∫ r, model (d+1) z r ∂clockRadialMeasure) := by
      rw [← model_zero, ← integral_const_mul, ← integral_add
        (model_integrable d 0 (by norm_num)) ((model_integrable (d+1) z hz).const_mul _)]
      apply integral_congr_ae
      filter_upwards [Auxiliary666.radial_ae_mem] with r hr
      have hp : 0 < 1 + z*r := by linarith [mul_nonneg hz.1 hr.1.le]
      change r^(d+1) * (1+z*r)⁻¹ =
        r^(d+1) * (1+0*r)⁻¹ + (-z) * (r^(d+1+1) * (1+z*r)⁻¹)
      rw [zero_mul, add_zero, inv_one, mul_one, pow_succ r (d+1)]
      field_simp [hp.ne']
      ring
    rw [Finset.sum_range_succ, pow_succ, ← ih, he]
    ring

private lemma terminalMarks_apply {m : ℕ} (hm : 3 < m) (i : Fin m) :
    terminalMarks m hm i =
      (if i = ⟨0, by omega⟩ then 1 else 0) + (if i = ⟨m-1, by omega⟩ then 1 else 0) := by
  simp only [terminalMarks, markVector, List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

private lemma terminalMarks_prod {m : ℕ} (hm : 3 < m)
    (ha : ∀ i, terminalMarks m hm i ≤ 2) (r : ℝ) :
    (∏ i, clockMarkWeight ⟨terminalMarks m hm i, Nat.lt_succ_of_le (ha i)⟩ r) = r ^ 2 := by
  classical
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨m-1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have he := congrArg Fin.val h
    change 0 = m-1 at he
    omega
  have h (i : Fin m) :
      clockMarkWeight ⟨terminalMarks m hm i, Nat.lt_succ_of_le (ha i)⟩ r =
        (if i = i₀ then r else 1) * (if i = i₁ then r else 1) := by
    have hv := terminalMarks_apply hm i
    change terminalMarks m hm i = (if i = i₀ then 1 else 0) + (if i = i₁ then 1 else 0) at hv
    by_cases h0 : i = i₀ <;> by_cases h1 : i = i₁
    · exact (hne (h0.symm.trans h1)).elim
    · have he : (⟨terminalMarks m hm i, Nat.lt_succ_of_le (ha i)⟩ : Fin 3) = ⟨1, by decide⟩ :=
        Fin.ext (by simpa only [ite_eq_left h0, ite_eq_right h1, add_zero] using hv)
      rw [he, ite_eq_left h0, ite_eq_right h1, mul_one]
      rfl
    · have he : (⟨terminalMarks m hm i, Nat.lt_succ_of_le (ha i)⟩ : Fin 3) = ⟨1, by decide⟩ :=
        Fin.ext (by simpa only [ite_eq_right h0, ite_eq_left h1, zero_add] using hv)
      rw [he, ite_eq_right h0, ite_eq_left h1, one_mul]
      rfl
    · have he : (⟨terminalMarks m hm i, Nat.lt_succ_of_le (ha i)⟩ : Fin 3) = ⟨0, by decide⟩ :=
        Fin.ext (by simpa only [ite_eq_right h0, ite_eq_right h1, add_zero] using hv)
      rw [he, ite_eq_right h0, ite_eq_right h1, one_mul]
      rfl
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  simp [pow_two]

private lemma terminalMarks_near {m : ℕ} (hm : 6 < m)
    (j : Fin m) (hj : j.val = 2 ∨ j.val = 3 ∨ j.val = 4) :
    terminalMarks m (by omega) j = 0 := by
  rw [terminalMarks_apply]
  have h0 : j ≠ (⟨0, by omega⟩ : Fin m) := by simp [Fin.ext_iff]; omega
  have h1 : j ≠ (⟨m-1, by omega⟩ : Fin m) := by simp [Fin.ext_iff]; omega
  simp [h0, h1]

private lemma near_three {k : ℕ} (hm : 6 < 2*k) (e j : Fin (2*k))
    (h : (ContactGraph.cycle k).ends e = (⟨3, by change 3 < 2*k; omega⟩, j) ∨
      (ContactGraph.cycle k).ends e = (j, ⟨3, by change 3 < 2*k; omega⟩)) :
    j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by
  change (e, finRotate _ e) = (_, j) ∨ (e, finRotate _ e) = (j, _) at h
  have rot : (finRotate (2*k) e).val = (e.val+1) % (2*k) := by
    let _ := e.neZero
    rw [finRotate_apply, Fin.add_def]
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2*k)]
  rcases h with h | h
  · have h₁ := congrArg (fun p : Fin (2*k) × Fin (2*k) => p.1.val) h
    have h₂ := congrArg (fun p : Fin (2*k) × Fin (2*k) => p.2.val) h
    dsimp at h₁ h₂
    rw [h₁, Nat.mod_eq_of_lt (by omega)] at rot
    exact Or.inr (Or.inr (h₂.symm.trans rot))
  · have h₁ := congrArg (fun p : Fin (2*k) × Fin (2*k) => p.1.val) h
    have h₂ := congrArg (fun p : Fin (2*k) × Fin (2*k) => p.2.val) h
    dsimp at h₁ h₂
    have hc := e.isLt
    have hs : e.val+1 < 2*k := by
      by_contra! ht
      have he : e.val+1 = 2*k := by omega
      rw [he, Nat.mod_self] at rot
      omega
    rw [Nat.mod_eq_of_lt hs] at rot
    omega

private lemma weighted_error {d : ℕ} {z E : ℝ} (hz : z ∈ Icc (0 : ℝ) (1/2)) (hE : 0 ≤ E)
    (x y : ℕ → ℝ) (hx : ∀ i < d, |x i - y i| ≤ E) :
    |(∑ i ∈ Finset.range d, (-z)^i * x i) -
      (∑ i ∈ Finset.range d, (-z)^i * y i)| ≤ d * E := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range d, E := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_of_nonneg hz.1]
      exact (mul_le_mul_of_nonneg_left (hx i (Finset.mem_range.mp hi)) (pow_nonneg hz.1 _)).trans
        (mul_le_of_le_one_left hE (pow_le_one₀ hz.1 (by linarith [hz.2])))
    _ = d * E := by simp

end
end Auxiliary2315

end Helpers

open Auxiliary2315

set_option linter.unusedVariables false in
theorem stopped_clock_cycle_source_profile_of_inputs_v2
    (h_clock_geometric_finite_cut : ∀ (n z : ℝ) (hn : 0 < n) (hz : z ∈ Set.Icc 0 n)
    (N q h : ℕ) (hq : 1 ≤ q) (hh : h ≤ q),
    let R (q h : ℕ) :=
      (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
        clockTest n z (((Finset.range N).filter fun i =>
          i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
    clockTest n z N =
      (∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
        (-z) ^ q * R q h ∧
    ∀ g ≤ q, R q h = R q g)
    (h_clock_ordered_contact_switching : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (allowed : Set Bond) (hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
    (x y : Site),
    open Classical in
    let R := Finset.univ.map r
    let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
    let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
      Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
      x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
      ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
    let orderedCut (ω : Bond → Bool) :=
      y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
        StrictMono (fun i => p.edges.idxOf (r i).val)
    let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
    (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
      chain ω A →
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
    (∀ ω : Bond → Bool, orderedCut ω →
      (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
    (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (entryJ L ^ j) *
        (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
          then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ j) *
        (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β)))
    (h_fixed_rank_scalar_cycle_laws : ∀ (r : ℕ) (_ : NeZero r) (hr : 2 ≤ r) (R : ℕ) (hR : max r 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
        let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
          if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
        (∀ (i : Fin r), i ≠ 0 → ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          |c₂ β r i - cycleConst r| + |c₃ β r m - target r m| ≤ C * lam ^ (c ce)) ∧
        (2700 ≤ r → Even r →
          |c₂ β r 0 - (cycleConst (r - 1) + 2 * cycleConst r)| ≤ C * lam ^ (c ce)))
    (h_clock_geometric_cut_remainder_recursion : ∀    (n z : ℝ) (hn : 0 < n) (hz : z ∈ Set.Icc 0 n)
    (N q h h' : ℕ) (hq : 1 ≤ q) (hh : h ≤ q) (hh' : h' ≤ q + 1),
    let R (q h : ℕ) :=
      (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
        clockTest n z (((Finset.range N).filter fun i =>
          i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
    R q h = (n ^ q)⁻¹ * (N.choose q : ℝ) - z * R (q + 1) h')
    (h_decorated_cycle_clock_law : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        EntryStrictVariance Ce L →
        EntryPositiveLosses L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
          ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
            (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
            (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
            let n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let alternating := exposureIe L β g root a
            let density (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let clockProduct (z : Fin d → ℝ) (v : Fin d → ℕ) :=
              ∏ i, clockTest n (z i) (v i)
            let claim (insert : LabelledTest g a → LabelledTest g a)
                (m : Measure (EuclideanSpace ℝ (Fin 6)))
                (density' : EuclideanSpace ℝ (Fin 6) → ℝ) :=
              ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
                let h (v : Fin d → ℕ) := ENNReal.ofReal (clockProduct z v)
                let model (w : EuclideanSpace ℝ (Fin 6)) :=
                  density' w * ∏ i, clockRadialKernel (z i) (profilePsi w)
                Integrable model m ∧
                |genuine (insert (readTest (fun _ _ => 1) h)) - (∫ w, model w ∂m)| ≤
                  C * flowLambda L β ^ c ∧
                ∀ b : (Fin g.m → Site × Site) →
                    ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
                  (∀ ℓ v, b ℓ v ≤ 1) →
                  let F := insert (readTest b h)
                  |genuine F - alternating F| ≤ C * flowLambda L β ^ c
            let one : LabelledTest g a := fun _ _ _ _ => 1
            let massG := exposureSum L β g root
              (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
              (fun ω _ _ => ω none) a one
            let massA := exposureSum L β g root
              (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
                ∀ i, g.odd i = true →
                  (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
              (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
                else ω (some i)) a one
            massG < ⊤ ∧ massA < ⊤ ∧
            claim id omegaMeasure density ∧
            (∀ (l : Fin g.n), g.odd l = false → 0 < a l →
              ∀ cap : Finset Site → (Fin (a l) → Site) → ℝ≥0,
                (∀ A v, cap A v ≤ 1) →
                (∀ A v t, cap (t +ᵥ A) (fun j => t + v j) = cap A v) →
                (∀ A B v, A ⊆ B → (∀ j, v j ∈ A) → cap A v ≤ cap B v) →
              let insertCap (F : LabelledTest g a) : LabelledTest g a := fun η A ℓ v =>
                (cap (A l) (v l) : ℝ≥0∞) * F η A ℓ v
              let diagonal (w : EuclideanSpace ℝ (Fin 6)) :=
                let θ : UnitAddTorus (Fin 6) :=
                  fun i => ((w i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
                let u := normalizedMark L β θ
                let f := finLift fun A : Finset Site =>
                  (∑ v : Fin (a l) → A, (cap A (fun j => (v j).val) : ℝ)) /
                    zetaReal L β ^ (a l)
                (clusterInner L β u (fun A => (f A : ℂ) * u A)).re
              let domDensity (w : EuclideanSpace ℝ (Fin 6)) :=
                profilePsi w ^ (2 * k) * diagonal w *
                  ∏ i ∈ Finset.univ.erase l, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
              let Ω := flowLambda L β ^ (-(1 / 1000000 : ℝ))
              claim insertCap (omegaMeasure.restrict {w | ‖w‖ ≤ Ω}) domDensity))
    (h_clock_radial_profile_pushforward_integral : ∀    (𝕜 : Type*) (_ : RCLike 𝕜) (Φ : ℝ → 𝕜)
    (hΦ : Measurable Φ) (hInt : Integrable Φ clockRadialMeasure),
    Integrable (fun w => Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ)) omegaMeasure ∧
    (∫ w, Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ) ∂omegaMeasure) =
      ∫ r, Φ r ∂clockRadialMeasure)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Ce : ℝ) (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        let test := clockTest (clockScale L β) z
        Integrable (fun p => test p.1) (F18.sourceLaw L β) ∧
        |clockCycleSource L β test - clockCycleProfile z| ≤ C * flowLambda L β ^ c := by
  classical

  let d := q+1
  let r (i : Fin d) := i.val+3
  have hq' := hq.2.1
  have hd : 3 ≤ d := by dsimp [d]; omega
  obtain ⟨j, hj⟩ := hq.1
  let k := j+2
  have hk : 2*k = d+3 := by dsimp [k, d]; omega
  have hbig : 2700 ≤ 2*k := by dsimp [d] at hk; omega
  have hm : 6 < 2*k := by omega
  have hkMax : 2*k ≤ 3*q+6 := by dsimp [d] at hk; omega
  have hEven : Even (clockMaxRank q) := ⟨3*j+4, by unfold clockMaxRank; omega⟩
  have hr (i : Fin d) : max (r i) 2700 ≤ clockMaxRank q := by
    have hi := i.isLt
    unfold clockMaxRank r
    dsimp [d] at hi
    omega
  have laws (i : Fin d) := h_fixed_rank_scalar_cycle_laws (r i) ⟨by dsimp [r]; omega⟩
    (by dsimp [r]; omega) (clockMaxRank q) (hr i) hEven Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  choose exp hExp laws using laws
  choose τ hτ data using fun i => laws i (max 2 M_B)
  obtain ⟨τP, hτP, hτmin⟩ := lower τ hτ
  obtain ⟨cD, hcD, τD, hτD, dec⟩ := h_decorated_cycle_clock_law Cb CopAbs δ M_B c₀ K K'
    hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τP τD, lt_min hτP hτD, ?_⟩
  intro τe hτe hτe' earlyCut earlyErr Cfixed
  let ce := positiveArg earlyErr
  obtain ⟨cP, hcP, hcmin⟩ := lower (fun i => exp i ce)
    (fun i => hExp i ce (arg_pos _))
  let c := min cP cD
  refine ⟨c, lt_min hcP hcD, ?_⟩
  intro Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hpo
  have pData (i : Fin d) := data i τe hτe
    ((hτe'.trans (min_le_left _ _)).trans (hτmin i))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo ce (positiveArg Cfixed) (arg_pos _) (arg_pos _)
  choose A hA N poly using pData
  obtain ⟨CP, hCP⟩ := Finite.exists_le A
  obtain ⟨NP, hNP⟩ := Finite.exists_le N
  have hCPpos : 0 < CP := (hA ⟨0, by dsimp [d]; omega⟩).trans_le (hCP _)
  obtain ⟨CD, hCD, ND, terminalLaw⟩ :=
    dec τe hτe (hτe'.trans (min_le_right _ _)) Klook rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst profileOrder hpo
  obtain ⟨_, _, scaleN, scales⟩ := Auxiliary663.scales δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  obtain ⟨_, _, _, _, stopScale⟩ := clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨_, _, stopN, hScale⟩ := stopScale 0
  refine ⟨d*CP + CD, by positivity, max 1 (max (max NP ND) (max scaleN stopN)), ?_⟩
  intro L hL T hEntry hStop hVar hLoss hFixed β hβ hs ht z hz
  have hL' : 1 ≤ L := by omega
  have hb : 0 < β := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (Auxiliary269.lambda_le_of_stopped hL' hEntry.1 hβ hs ht).1)
  obtain ⟨_, hl1, hn, _⟩ := scales L (by omega) T hEntry.1 β hβ hs ht
  obtain ⟨_, _, _, _, hl, hn', _⟩ := hScale L (by omega) T hEntry.1 hStop β hβ hs ht
  let n := clockScale L β
  let t := clockTest n z
  have hz' : z ∈ Set.Icc (0 : ℝ) n := ⟨hz.1, by linarith [hz.2]⟩
  have ht0 : 0 ≤ 1 - z/n := sub_nonneg.mpr ((div_le_one hn').mpr hz'.2)
  have ht1 : 1-z/n ≤ 1 := sub_le_self _ (div_nonneg hz.1 hn'.le)
  have ht_nonneg (i : ℕ) : 0 ≤ t i := pow_nonneg ht0 _
  have ht_le (i : ℕ) : t i ≤ 1 := pow_le_one₀ ht0 ht1
  have hcut (m : ℕ) : t m =
      (∑ i ∈ Finset.range d, (-z)^i * Auxiliary752.poly n i m) + (-z)^d * Auxiliary752.coeff n d t m := by
    have h := (h_clock_geometric_finite_cut n z hn' hz' m q 2 (by omega) (by omega)).1
    have h' := h_clock_geometric_cut_remainder_recursion n z hn' hz' m q 2 2
      (by omega) (by omega) (by omega)
    dsimp only at h h'
    rw [h'] at h
    unfold t
    rw [h]
    simp only [Auxiliary752.poly, Auxiliary752.coeff, ite_eq_left hd, Auxiliary650.gapSet, Finset.sum_const,
      nsmul_eq_mul, Finset.card_powersetCard, Finset.card_range, mul_one, d, Finset.sum_range_succ, pow_succ]
    ring_nf
  obtain ⟨hInt, hSum⟩ :=
    scalar_cut hL' hb hβ hn' d z ht_nonneg ht_le hcut
  refine ⟨hInt, ?_⟩
  have early := early hL' (show 2 ≤ clockMaxRank q by unfold clockMaxRank; omega) hFixed
  have hP (i : ℕ) (hi : i < d) :
      |clockCycleSource L β (Auxiliary752.poly n i) - cycleConst (i+3)| ≤
        CP * flowLambda L β ^ c := by
    let a : Fin d := ⟨i, hi⟩
    let u : Fin (i+3) := 1
    let marks : Fin 3 → Fin (i+3) := ![0, u, u]
    have hu : u ≠ 0 := by simp [u]
    have hmarks : 2 ≤ (Finset.univ.image marks).card := by
      have h0 : (0 : Fin (i+3)) ∈ Finset.univ.image marks :=
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      have h1 : u ∈ Finset.univ.image marks :=
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
      have hsub : ({0, u} : Finset (Fin (i+3))) ⊆ Finset.univ.image marks :=
        Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h1)
      simpa [Ne.symm hu] using Finset.card_le_card hsub
    have hh := (poly a L (by have := hNP a; omega) T hEntry early β hβ hs ht).1 u hu marks hmarks
    have hterm := (le_add_of_nonneg_right (abs_nonneg _)).trans hh
    rw [polynomial hL' hb hβ hn' i]
    refine enlarge hl hl1 (hA a) (hCP a) ((min_le_left _ _).trans (hcmin a)) ?_
    simpa only [Real.toNNReal_coe, u, r, a] using hterm
  let _ : NeZero k := ⟨by omega⟩
  let a := terminalMarks (2*k) (by omega)
  have ha (i) : a i ≤ 2 := by
    dsimp only [a]
    rw [terminalMarks_apply]
    split_ifs <;> omega
  have htotal : ∑ i, a i = 2 := sum_markVector _
  let pos : Fin 1 ↪ Fin (2*k) := ⟨fun _ => ⟨3, by omega⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  have hpos (i) : (ContactGraph.cycle k).odd (pos i) = true ∧ a (pos i) = 0 :=
    ⟨by change ((3 : ℕ) % 2 == 1) = true; decide,
      terminalMarks_near hm (pos i) (Or.inr (Or.inl rfl))⟩
  have hnear (i e l) (h : (ContactGraph.cycle k).ends e = (pos i, l) ∨
      (ContactGraph.cycle k).ends e = (l, pos i)) : a l = 0 :=
    terminalMarks_near hm l (near_three hm e l h)
  have hSep (i l : Fin 1) (h : i ≠ l) :
      pos l ≠ finRotate (2*k) (finRotate (2*k) (pos i)) :=
    (h (Subsingleton.elim _ _)).elim
  have H := terminalLaw L (by omega) T hEntry hStop hVar hLoss β hβ hs ht k
    hbig hkMax a ha htotal.ge (htotal.le.trans (by decide)) 1 pos (by decide) hpos hnear hSep
  have hG := (H.2.2.1 (fun _ => z) (fun _ => hz)).2.1
  simp only [Fin.prod_univ_one, id_eq, one_mul] at hG
  change |exposureG L β (ContactGraph.cycle k) ⟨0, _⟩ a (terminalTest (2*k) _ t) -
    (∫ w, profilePsi w ^ (2*k) *
      (∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)) *
      clockRadialKernel z (profilePsi w) ∂omegaMeasure)| ≤ CD * flowLambda L β ^ cD at hG
  have hRad := (clock_radial_profile_pushforward_integral (model d z)
    (by unfold model clockRadialKernel; fun_prop) (model_integrable d z hz)).2
  have hRad' : ∫ w, profilePsi w ^ (2*k) *
      (∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)) *
      clockRadialKernel z (profilePsi w) ∂omegaMeasure =
      ∫ r, model d z r ∂clockRadialMeasure := by
    rw [← hRad]
    apply integral_congr_ae
    refine ae_of_all _ fun w => ?_
    change profilePsi w ^ (2*k) *
      (∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)) *
      clockRadialKernel z (profilePsi w) =
      (profilePsi w ^ (d+1) * clockRadialKernel z (profilePsi w)) * profilePsi w ^ 4
    rw [terminalMarks_prod (m := 2*k) (by omega) ha, hk,
      show d+3 = (d+1)+2 by omega, pow_add]
    ring
  rw [hRad'] at hG
  have hR : |clockCycleSource L β (Auxiliary752.coeff n d t) -
      (∫ r, model d z r ∂clockRadialMeasure)| ≤ CD * flowLambda L β ^ c := by
    rw [terminal hL' hb hβ hn' d (2*k) hd hk (by omega) t ht_nonneg ht_le]
    exact enlarge hl hl1 hCD le_rfl (min_le_right _ _) hG
  rw [hSum, ← model_cut d z hz, add_sub_add_comm, ← mul_sub, add_mul, mul_assoc (d : ℝ)]
  refine (abs_add_le _ _).trans (add_le_add (weighted_error hz (by positivity) _ _ hP) ?_)
  · rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hz.1]
    exact (mul_le_mul_of_nonneg_left hR (pow_nonneg hz.1 _)).trans
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hz.1 (by linarith [hz.2])))

end Z6
