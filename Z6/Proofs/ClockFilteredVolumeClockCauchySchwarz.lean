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
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Cauchy–Schwarz for the filtered volume-clock discrepancy

The moment estimate is used at the given positive profile order.
-/

public section

open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators ContDiff Pointwise Topology

namespace Z6

private theorem aux36_weighted_clock_cauchy_schwarz {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d w : α → ℝ} (hd : Measurable d) (hw : Measurable w)
    (hw₀ : ∀ x, 0 ≤ w x) (hiw : Integrable w μ)
    (hid : Integrable (fun x => d x ^ 2 * w x) μ) :
    Integrable (fun x => d x * w x) μ ∧
      |∫ x, d x * w x ∂μ| ≤ Real.sqrt ((∫ x, w x ∂μ) * ∫ x, d x ^ 2 * w x ∂μ) := by
  let a := fun x => Real.sqrt (w x)
  let b := fun x => d x * a x
  have ha₂ (x : α) : a x ^ 2 = w x := Real.sq_sqrt (hw₀ x)
  have hb₂ (x : α) : b x ^ 2 = d x ^ 2 * w x := by
    dsimp only [b]
    rw [mul_pow, ha₂]
  have hab (x : α) : a x * b x = d x * w x := by
    rw [← ha₂ x]
    dsimp only [b]
    ring
  have ha : MemLp a 2 μ := (memLp_two_iff_integrable_sq hw.sqrt.aestronglyMeasurable).2 (by
    change Integrable (fun x => a x ^ 2) μ
    simpa only [ha₂] using hiw)
  have hb : MemLp b 2 μ :=
    (memLp_two_iff_integrable_sq (hd.mul hw.sqrt).aestronglyMeasurable).2 (by
      change Integrable (fun x => b x ^ 2) μ
      simpa only [hb₂] using hid)
  refine ⟨?_, abs_integral_le_integral_abs.trans ?_⟩
  · rw [← show a * b = (fun x => d x * w x) from funext hab]
    exact ha.integrable_mul hb
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := a) (g := b) (by simpa using ha) (by simpa using hb)
  rw [Real.sqrt_mul (integral_nonneg hw₀)]
  simpa only [Real.norm_eq_abs, ← abs_mul, hab, Real.rpow_ofNat, sq_abs,
    ha₂, hb₂, ← Real.sqrt_eq_rpow] using h

private theorem aux36_clock_variance_of_lintegral_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {v : α → ℝ} (hv : Measurable v) (hv₀ : ∀ x, 0 ≤ v x)
    (hν : Integrable v ν)
    (h : (∫⁻ x, ENNReal.ofReal (v x) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (v x) ∂ν) :
    Integrable v μ ∧ (∫ x, v x ∂μ) ≤ ∫ x, v x ∂ν := by
  have hν' := (lintegral_ofReal_ne_top_iff_integrable hv.aestronglyMeasurable
    (ae_of_all ν hv₀)).2 hν
  have hμ := (lintegral_ofReal_ne_top_iff_integrable hv.aestronglyMeasurable
    (ae_of_all μ hv₀)).1 (ne_top_of_le_ne_top hν' h)
  refine ⟨hμ, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hv₀)).1 ?_⟩
  simpa only [ofReal_integral_eq_lintegral_ofReal hμ (ae_of_all μ hv₀),
    ofReal_integral_eq_lintegral_ofReal hν (ae_of_all ν hv₀)] using h

private abbrev aux36_clock_error_shape (e : ClockErrorTerm) :
    ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ) :=
  (e.power, e.base, e.exponent)

private def aux36_clock_unit_error (p : ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)) :
    ClockErrorTerm :=
  ⟨1, p.1, p.2.1, p.2.2⟩

private def aux36_clock_rescale_error (c : Set.Ioi (0 : ℝ)) (r : ℝ) (e : ClockErrorTerm) :
    ClockErrorTerm :=
  { e with coefficient := r * max 0 e.coefficient, exponent := c }

private theorem aux36_clock_error_nonneg (E : List ClockErrorTerm) (m : ℕ) {x : ℝ} (hx : 0 < x)
    (hE : ∀ e ∈ E, 0 ≤ e.coefficient) : 0 ≤ clockAdmissibleError E m x := by
  apply List.sum_nonneg
  intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  have := hE a ha
  have : 0 ≤ (a.base : ℝ) := zero_le_one.trans a.base.property
  positivity

private theorem aux36_clock_error_le_unit_error (E : List ClockErrorTerm) (m : ℕ) {x R : ℝ}
    (hx : 0 < x) (hR : ∀ e ∈ E, e.coefficient ≤ R) :
    clockAdmissibleError E m x ≤
      R * clockAdmissibleError (E.map (aux36_clock_unit_error ∘ aux36_clock_error_shape)) m x := by
  induction E with
  | nil => simp [clockAdmissibleError]
  | cons e E ih =>
    simp only [List.map_cons, clockAdmissibleError, List.sum_cons] at ih ⊢
    rw [mul_add]
    refine add_le_add ?_ (ih (fun a ha => hR a (List.mem_cons_of_mem _ ha)))
    change e.coefficient * (m : ℝ) ^ (e.power : ℝ) * (e.base : ℝ) ^ m * x ^ (e.exponent : ℝ) ≤
      R * (1 * (m : ℝ) ^ (e.power : ℝ) * (e.base : ℝ) ^ m * x ^ (e.exponent : ℝ))
    have : 0 ≤ (e.base : ℝ) := zero_le_one.trans e.base.property
    rw [one_mul, ← mul_assoc, ← mul_assoc]
    gcongr
    exact hR e (by simp)

private theorem aux36_clock_error_le_rescale (E : List ClockErrorTerm) (m : ℕ) {x r : ℝ}
    (hx : 0 < x) (hx₁ : x ≤ 1) (hr : 0 ≤ r) (c : Set.Ioi (0 : ℝ))
    (hc : ∀ e ∈ E, (c : ℝ) ≤ e.exponent) :
    r * clockAdmissibleError E m x ≤
      clockAdmissibleError (E.map (aux36_clock_rescale_error c r)) m x := by
  induction E with
  | nil => simp [clockAdmissibleError]
  | cons e E ih =>
    simp only [List.map_cons, clockAdmissibleError, List.sum_cons] at ih ⊢
    rw [mul_add]
    refine add_le_add ?_ (ih (fun a ha => hc a (List.mem_cons_of_mem _ ha)))
    change r * (e.coefficient * (m : ℝ) ^ (e.power : ℝ) * (e.base : ℝ) ^ m *
        x ^ (e.exponent : ℝ)) ≤
      r * max 0 e.coefficient * (m : ℝ) ^ (e.power : ℝ) * (e.base : ℝ) ^ m * x ^ (c : ℝ)
    have : 0 ≤ (e.base : ℝ) := zero_le_one.trans e.base.property
    calc
      _ = r * e.coefficient * (m : ℝ) ^ (e.power : ℝ) * (e.base : ℝ) ^ m *
          x ^ (e.exponent : ℝ) := by ring
      _ ≤ r * max 0 e.coefficient * (m : ℝ) ^ (e.power : ℝ) * (e.base : ℝ) ^ m *
          x ^ (e.exponent : ℝ) := by gcongr; exact le_max_right _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx₁ (hc e (by simp))) (by positivity)

private theorem aux36_exists_clock_error_exponent (E : List ClockErrorTerm)
    (c : Set.Ioi (0 : ℝ)) :
    ∃ η : Set.Ioi (0 : ℝ), (η : ℝ) ≤ c ∧ ∀ e ∈ E, (η : ℝ) ≤ e.exponent := by
  induction E with
  | nil => exact ⟨c, le_rfl, by simp⟩
  | cons e E ih =>
    obtain ⟨η, hη, hE⟩ := ih
    refine ⟨⟨min (η : ℝ) (e.exponent : ℝ), lt_min η.property e.exponent.property⟩,
      (min_le_left _ _).trans hη, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hE a ha)

private theorem aux36_clock_kernel_bounds (m : ℕ) : 0 ≤ clockFilterKernel m 1 ∧ clockFilterKernel m 1 ≤ 1 := by
  rw [clockFilterKernel_one]
  constructor
  · positivity
  · have hp : (1 / 5 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc
      _ ≤ (4 / 5 : ℝ) := mul_le_of_le_one_right (by norm_num) hp
      _ ≤ 1 := by norm_num

private theorem aux36_sqrt_clock_moment_bound (m : ℕ) (hm : 1 ≤ m) {C H V err : ℝ}
    (hC : 0 ≤ C) (hV : 0 ≤ V) (he : 0 ≤ err)
    (h₁ : H ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3 + err)
    (h₂ : V ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 2 + err) :
    Real.sqrt (H * V) ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ (5 / 2 : ℝ) +
      (err + Real.sqrt (2 * C) * Real.sqrt err) := by
  obtain ⟨hk₀, hk₁⟩ := aux36_clock_kernel_bounds m
  let X := C * clockFilterKernel m 1
  let A := X / (m : ℝ) ^ 3
  let B := X / (m : ℝ) ^ 2
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : 0 ≤ (m : ℝ) := by positivity
  have hX : 0 ≤ X := mul_nonneg hC hk₀
  have hXC : X ≤ C := mul_le_of_le_one_right hC hk₁
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAC : A ≤ C := (div_le_self hX (one_le_pow₀ hm₁)).trans hXC
  have hBC : B ≤ C := (div_le_self hX (one_le_pow₀ hm₁)).trans hXC
  have hmain : Real.sqrt (A * B) = X / (m : ℝ) ^ (5 / 2 : ℝ) := by
    have hpow : (m : ℝ) ^ 3 * (m : ℝ) ^ 2 = (m : ℝ) ^ (5 : ℕ) := by ring
    have hroot : Real.sqrt ((m : ℝ) ^ (5 : ℕ)) = (m : ℝ) ^ (5 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm₀]
      norm_num
    dsimp only [A, B]
    rw [div_mul_div_comm, hpow, Real.sqrt_div (mul_nonneg hX hX),
      Real.sqrt_mul_self hX, hroot]
  calc
    _ ≤ Real.sqrt ((A + err) * (B + err)) :=
      Real.sqrt_le_sqrt (mul_le_mul h₁ h₂ hV (add_nonneg hA he))
    _ ≤ Real.sqrt (A * B) + (err + Real.sqrt (2 * C * err)) := by
      apply (Real.sqrt_le_left (by positivity)).2
      have hab := Real.sq_sqrt (mul_nonneg hA hB)
      have hce := Real.sq_sqrt (mul_nonneg (by positivity : 0 ≤ 2 * C) he)
      have hcross := mul_le_mul_of_nonneg_right
        (show A + B ≤ 2 * C by linarith) he
      nlinarith only [hab, hce, hcross,
        mul_nonneg (Real.sqrt_nonneg (A * B)) he,
        mul_nonneg (Real.sqrt_nonneg (A * B)) (Real.sqrt_nonneg (2 * C * err)),
        mul_nonneg he (Real.sqrt_nonneg (2 * C * err))]
    _ = _ := by rw [hmain, Real.sqrt_mul (by positivity : 0 ≤ 2 * C)]

theorem clock_filtered_volume_clock_cauchy_schwarz_of_inputs
    (h_clock_filtered_scalar_mass_and_volume_clock_variance :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
      (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c > (0 : ℝ),
      ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∀ profileOrder : ℕ, 1 ≤ profileOrder →
        ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
        E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
        (∀ e ∈ E, 0 ≤ e.coefficient) ∧
        (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
        ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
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
          ∀ m ≥ 3 * q + 10,
            let lam := flowLambda L β
            let n := clockScale L β
            let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
            let H := ∫ N, W N ∂clockH L β
            let V (Z : ℝ) (N : ℕ) := (Z - scaledClock n N) ^ 2 * W N
            Integrable W (clockH L β) ∧
            Integrable (fun p : Finset Site × ℕ =>
              V (normalizedVolume L β p.1) p.2) (clockClosureMeasure L β) ∧
            H ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3 + clockAdmissibleError E m lam ∧
            clockClosure L β V ≤
              C * clockFilterKernel m 1 / (m : ℝ) ^ 2 + clockAdmissibleError E m lam)
    (h_clock_seed_H_le_positive_closure :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ₀ : 0 < β) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (φ : ℝ → ℕ → ℝ≥0∞),
      let f := fun p : Finset Site × ℕ => φ (normalizedVolume L β p.1) p.2
      (∫⁻ p, f p ∂(ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockSeedH L β)) ≤
        ∫⁻ p, f p ∂clockClosureMeasure L β)
    (h_clock_geometric_filter_binomial_mass :
      ∀ (n : ℝ) (hn : 1 ≤ n) (m N : ℕ) (hm : 1 ≤ m),
      let p : Set.Icc (0 : ℝ) 1 := ⟨(4 * n)⁻¹, by
        constructor
        · exact inv_nonneg.mpr (by linarith)
        · exact inv_le_one_of_one_le₀ (by linarith)⟩
      let f (z : ℝ) := clockTest n z N
      let W := clockFilter m f
      ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧
      W = (N.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (N - m) ∧
      W = (ProbabilityTheory.binomial N p).real {m} ∧
      (N < m → W = 0) ∧ 0 ≤ W ∧ W ≤ 1)
    (h_clock_admissible_error_operations :
      ∀ (e e' : List ClockErrorTerm)
      (p : ℝ≥0) (A : Set.Ici (1 : ℝ)),
      ∃ eAdd ePow eExp eSqrt : List ClockErrorTerm,
        ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, 0 < x →
          let E := clockAdmissibleError e m x
          let E' := clockAdmissibleError e' m x
          E + E' ≤ clockAdmissibleError eAdd m x ∧
          (m : ℝ) ^ (p : ℝ) * E ≤ clockAdmissibleError ePow m x ∧
          (A : ℝ) ^ m * E ≤ clockAdmissibleError eExp m x ∧
          (0 ≤ E → Real.sqrt E ≤ clockAdmissibleError eSqrt m x))
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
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
        ∀ m ≥ 3 * q + 10,
          let lam := flowLambda L β
          let n := clockScale L β
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
          let H := ∫ N, W N ∂clockH L β
          let V (Z : ℝ) (N : ℕ) := (Z - scaledClock n N) ^ 2 * W N
          let f (p : Finset Site × ℕ) := (normalizedVolume L β p.1 - scaledClock n p.2) * W p.2
          let μ := ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockSeedH L β
          Integrable f μ ∧ Integrable W (clockH L β) ∧
          Integrable (fun p : Finset Site × ℕ =>
            V (normalizedVolume L β p.1) p.2) (clockClosureMeasure L β) ∧
          |∫ p, f p ∂μ| ≤ Real.sqrt (H * clockClosure L β V) ∧
          Real.sqrt (H * clockClosure L β V) ≤
            C * clockFilterKernel m 1 / (m : ℝ) ^ (5 / 2 : ℝ) + clockAdmissibleError E m lam := by
  obtain ⟨c, hc, powers, τe₀, hτe₀, hmoment⟩ :=
    h_clock_filtered_scalar_mass_and_volume_clock_variance Cb CopAbs δ M_B c₀ K K' hδ hc₀
      hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  -- Take the square-root majorant before the late coefficients become available.
  let units := powers.map aux36_clock_unit_error
  obtain ⟨_, _, _, Esqrt, hEsqrt⟩ :=
    h_clock_admissible_error_operations units [] 0 ⟨1, le_rfl⟩
  obtain ⟨η, hηc, hηsqrt⟩ := aux36_exists_clock_error_exponent Esqrt ⟨c, hc⟩
  let shapes := fun p : ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ) => (p.1, p.2.1, η)
  obtain ⟨_, _, N₀, hscales⟩ := Auxiliary663.scales δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  refine ⟨η, η.property, powers.map shapes ++ Esqrt.map (shapes ∘ aux36_clock_error_shape),
    τe₀, hτe₀, ?_⟩
  intro τe hτe hτele Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hprofile
  obtain ⟨C, hC, E, hEpowers, hEcoef, hEexp, L₀, hE⟩ :=
    hmoment τe hτe hτele Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
      rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
      rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hprofile
  let R := (E.map ClockErrorTerm.coefficient).sum
  have hR' (r : ℝ) (hr : r ∈ E.map ClockErrorTerm.coefficient) : 0 ≤ r := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact hEcoef a ha
  have hR : 0 ≤ R := List.sum_nonneg hR'
  let S := Real.sqrt (2 * C) * Real.sqrt R
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let F := E.map (aux36_clock_rescale_error η 1) ++ Esqrt.map (aux36_clock_rescale_error η S)
  refine ⟨C, hC, F, ?_, ?_, ?_, max N₀ (max L₀ 1), ?_⟩
  · have hEpowers' : E.map aux36_clock_error_shape = powers := hEpowers
    simp only [F, List.map_append, List.map_map, ← hEpowers']
    rfl
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact mul_nonneg zero_le_one (le_max_left _ _)
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact mul_nonneg hS (le_max_left _ _)
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      rfl
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      rfl
  intro L hL T hStanding hStopped hVar hLoss β hβ hs ht m hm
  have hL₁ : 1 ≤ L := by omega
  have hm₁ : 1 ≤ m := by omega
  obtain ⟨hlam, hlam₁, hn, _⟩ := hscales L (by omega) T hStanding.1 β hβ hs ht
  obtain ⟨hβhalf, _⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hStanding.1 hβ hs ht
  have hβ₀ : 0 < β := NNReal.coe_pos.mp (by linarith : 0 < (β : ℝ))
  obtain ⟨hiW, hiV, hmass, hvariance⟩ :=
    hE L (by omega) T hStanding hStopped hVar hLoss β hβ hs ht m hm
  dsimp only
  let lam := flowLambda L β
  change 0 < lam at hlam
  change lam ≤ 1 at hlam₁
  let n := clockScale L β
  let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
  let H := ∫ N, W N ∂clockH L β
  let V (Z : ℝ) (N : ℕ) := (Z - scaledClock n N) ^ 2 * W N
  let μ := ENNReal.ofReal ((cycleUnitU L β 2)⁻¹) • clockSeedH L β
  let d := fun p : Finset Site × ℕ => normalizedVolume L β p.1 - scaledClock n p.2
  let w := fun p : Finset Site × ℕ => W p.2
  let v := fun p : Finset Site × ℕ => V (normalizedVolume L β p.1) p.2
  have hW₀ (N : ℕ) : 0 ≤ W N :=
    (h_clock_geometric_filter_binomial_mass n hn m N hm₁).2.2.2.2.1
  have hv₀ (p : Finset Site × ℕ) : 0 ≤ v p := mul_nonneg (sq_nonneg _) (hW₀ _)
  have hmap : μ.map Prod.snd = clockH L β := by
    exact Measure.map_smul _ measurable_snd.aemeasurable
  have hw : Integrable w μ := (integrable_map_measure
    (measurable_of_countable W).aestronglyMeasurable measurable_snd.aemeasurable).1
      (hmap.symm ▸ hiW)
  have hw_int : (∫ p, w p ∂μ) = H := by
    rw [← integral_map measurable_snd.aemeasurable
      (measurable_of_countable W).aestronglyMeasurable, hmap]
  have hv_closure := h_clock_seed_H_le_positive_closure L hL₁ β hβ₀ hβ
    (fun Z N => ENNReal.ofReal (V Z N))
  obtain ⟨hiv, hv_int⟩ := aux36_clock_variance_of_lintegral_le (v := v) (measurable_of_countable v)
    hv₀ hiV hv_closure
  obtain ⟨hif, habs⟩ := aux36_weighted_clock_cauchy_schwarz (d := d) (w := w)
    (measurable_of_countable d) (measurable_of_countable w) (fun p => hW₀ p.2) hw hiv
  have hH : 0 ≤ H := integral_nonneg hW₀
  have hV : 0 ≤ clockClosure L β V := integral_nonneg hv₀
  refine ⟨hif, hiW, hiV, habs.trans ?_, ?_⟩
  · rw [hw_int]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv_int hH)
  have he := aux36_clock_error_nonneg E m hlam hEcoef
  have hunit : 0 ≤ clockAdmissibleError units m lam :=
    aux36_clock_error_nonneg units m hlam (by
      intro a ha
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
      exact zero_le_one)
  have heR : clockAdmissibleError E m lam ≤ R * clockAdmissibleError units m lam := by
    have hEpowers' : E.map aux36_clock_error_shape = powers := hEpowers
    rw [show units = E.map (aux36_clock_unit_error ∘ aux36_clock_error_shape) by
      simp only [units, ← hEpowers', List.map_map]]
    exact aux36_clock_error_le_unit_error E m hlam (fun a ha =>
      List.single_le_sum hR' _ (List.mem_map_of_mem ha))
  have hroot := (hEsqrt m hm₁ lam hlam).2.2.2 hunit
  have hsqrt : Real.sqrt (2 * C) * Real.sqrt (clockAdmissibleError E m lam) ≤
      S * clockAdmissibleError Esqrt m lam := by
    calc
      _ ≤ Real.sqrt (2 * C) * Real.sqrt (R * clockAdmissibleError units m lam) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt heR) (Real.sqrt_nonneg _)
      _ = S * Real.sqrt (clockAdmissibleError units m lam) := by
        rw [Real.sqrt_mul hR, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hroot hS
  have hErr := aux36_clock_error_le_rescale E m hlam hlam₁ zero_le_one η
    (fun a ha => hηc.trans_eq (hEexp a ha).symm)
  have hSqrtErr := aux36_clock_error_le_rescale Esqrt m hlam hlam₁ hS η hηsqrt
  exact (aux36_sqrt_clock_moment_bound m hm₁ hC.le hV he hmass hvariance).trans <|
    add_le_add le_rfl (calc
      _ ≤ _ := add_le_add (by simpa only [one_mul] using hErr) (hsqrt.trans hSqrtErr)
      _ = clockAdmissibleError F m lam := by
        simp only [F, clockAdmissibleError, List.map_append, List.sum_append])

end Z6
