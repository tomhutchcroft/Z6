module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.SmoothedEndpointWeakFeedbackAux
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.LatticeWeakConvolutionAndPositiveMixture

/-!
# Weak endpoint feedback
ana:endpoint-feedback-eq
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
open Auxiliary1212

set_option linter.unusedVariables false in
/-- The suprema start at one fixed entry time. The additional premises spell out the coarse norm and
early scale data. -/
theorem smoothed_endpoint_weak_feedback_of_inputs
    (h_smoothed_pivotal_good_part_bound : ∀ (cut : ℝ) (hcut : 0 < cut),
    ∃ C > (0 : ℝ), ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
      (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
        Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
    let good := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) =>
      ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
        ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ pv U u v ω ≤ (cut * Real.log (1 / flowLambda L β))},
          ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
            zetaReal L β) * pv U u v ω) ∂percolationMeasure L β
    let G := fun x : (Fin 6 → ℤ) => (good ∅ 0 x).toReal
    let F := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y))
    let Q := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * markedKernel L β (x - y))
    (∀ (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)),
      good U u v ≤ ENNReal.ofReal (C * M * (Real.log (1 / flowLambda L β)) *
        Real.sqrt ((twoPointOff L β U u v).toReal / chiReal L β * markedKernel L β (v - u)))) ∧
    (∀ x : (Fin 6 → ℤ), (∑' y : Fin 6 → ℤ, interaction L y * G (x - y)) ≤
      C * M * (Real.log (1 / flowLambda L β)) * Real.sqrt (F x * Q x)) ∧
    ∀ A : ℝ≥0∞, weakN (ENNReal.ofReal ((corrLength L β ^ 6)⁻¹) • Measure.count)
          (3 / 2) (fun x : (Fin 6 → ℤ) => corrLength L β ^ 6 * F x) ≤ A →
      weakN (ENNReal.ofReal ((corrLength L β ^ 6)⁻¹) • Measure.count)
          (12 / 7) (fun x : (Fin 6 → ℤ) => corrLength L β ^ 6 * Real.sqrt (F x * Q x)) ≤
        ENNReal.ofReal C * A ^ (1 / 2 : ℝ) *
          ENNReal.ofReal ((markedSquareIntegral L β) ^ (1 / 4 : ℝ)))
    (h_smoothed_pivotal_bad_part_bound : ∀ (P : ℝ) (hP : 0 < P) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ cut > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
      (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
        Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
    let bad := fun v : (Fin 6 → ℤ) => (ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
        ∫⁻ ω in {ω | v ∈ clusterOff (∅ : Finset (Fin 6 → ℤ)) ω 0 ∧ cut * Real.log (1 / flowLambda L β) < pv (∅ : Finset (Fin 6 → ℤ)) 0 v ω},
          ENNReal.ofReal (Real.sqrt (((clusterOff (∅ : Finset (Fin 6 → ℤ)) ω 0).encard : ℝ≥0∞).toReal /
            zetaReal L β) * pv (∅ : Finset (Fin 6 → ℤ)) 0 v ω) ∂percolationMeasure L β).toReal
    let F := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y))
    let Jbad := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * bad (x - y))
    Summable bad ∧
    (∀ x, Jbad x ≤ (flowG L β)⁻¹ * (∑' y : Fin 6 → ℤ, F y * F (x - y))) ∧
    ∀ A : ℝ≥0∞, latticeWeakNorm L β (3 / 2) F ≤ A →
      scaledNorm L β 2 Jbad ≤ ENNReal.ofReal (C / flowG L β) * A ^ (3 / 2 : ℝ) ∧
      scaledNorm L β (ENNReal.ofReal (12 / 7)) Jbad ≤
        ENNReal.ofReal (C * flowLambda L β ^ P) * A ^ (5 / 4 : ℝ))
    (h_lattice_weak_convolution_and_positive_mixture :
    (∃ C > (0 : ℝ), ∀ (a : ℝ), 0 < a →
      let m : Measure (Fin 6 → ℤ) := ENNReal.ofReal a • Measure.count
      ∀ f : (Fin 6 → ℤ) → ℝ, MemLp f 1 m → weakK m (3 / 2) f < ⊤ →
        let M := eLpNorm f 1 m
        let K := weakK m (3 / 2) f
        let conv := fun g => convolution f g (ContinuousLinearMap.mul ℝ ℝ) m
        let pow := fun j : ℕ => (conv^[j - 1]) f
        eLpNorm (pow 2) 2 m ^ 2 + eLpNorm (pow 4) ⊤ m ≤ ENNReal.ofReal C * M * K ^ 3 ∧
        ∀ j : ℕ, 4 ≤ j →
          eLpNorm (pow j) ⊤ m ≤ ENNReal.ofReal C * M ^ (j - 3) * K ^ 3) ∧
    ∀ A > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x₀ x : ℝ, 0 < x₀ → x₀ ≤ x →
      ∀ (ξ : ℝ → ℝ) (F H : ℝ → (Fin 6 → ℤ) → ℝ) (K : ℝ≥0∞), K < ⊤ →
        let weak := fun y p (f : (Fin 6 → ℤ) → ℝ) =>
          weakN (ENNReal.ofReal ((ξ y ^ 6)⁻¹) • Measure.count) p (fun z => ξ y ^ 6 * f z)
        (∀ y ∈ Set.Icc x₀ x, 0 < ξ y ∧ ξ x / ξ y ≤ A * Real.sqrt (x / y)) →
        (∀ y ∈ Set.Icc x₀ x, (∀ z, 0 ≤ F y z ∧ 0 ≤ H y z) ∧
          (∑' z, ENNReal.ofReal (F y z)) = 1 ∧ (∑' z, ENNReal.ofReal (H y z)) = 1 ∧
          weak y (12 / 7) (H y) ≤ K) →
        (∀ z, IntervalIntegrable (fun y => H y z) volume x₀ x) →
        (∀ y ∈ Set.Icc x₀ x, ∀ z, F y z = (x₀ / y) * F x₀ z +
          y⁻¹ * ∫ v in x₀..y, H v z) →
        weak x (3 / 2) (F x) ≤
          ENNReal.ofReal C * weak x₀ (3 / 2) (F x₀) + ENNReal.ofReal C * K ^ (4 / 5 : ℝ))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (Cb Ce : ℝ) (hCe : 0 < Ce)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      EntryEarlyG Cb L → EntryWeakThreeHalves Cb Ce L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ βe : ℝ≥0, βe ≤ β → entryS0 L / 4 ≤ flowTime L βe →
      flowTime L βe ≤ entryS0 L →
      (∀ b₁ b₂ : ℝ≥0, βe ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ β → flowTime L b₂ ≤ entryS0 L →
        flowS L b₂ ≤ flowS L b₁) →
      (∀ b : ℝ≥0, βe ≤ b → b ≤ β → flowTime L b ≤ entryS0 L →
        1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ce / flowLambda L b ∧
        c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L) →
    let Past := {b : ℝ≥0 // βe ≤ b ∧ b ≤ β}
      let J := 1 + ⨆ b : Past, ENNReal.ofReal (markedSquareIntegral L b.1)
      let H := Real.log (1 / flowLambda L β)
      (⨆ b : Past, (latticeWeakNorm L b.1 (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L b.1 (x - y))) ^ 3) ≤
        ENNReal.ofReal C * (1 + ENNReal.ofReal (H ^ 4) * J) := by
  -- Take a common cut, using the exceptional estimate with P = 1.
  obtain ⟨cut, hcut, R, hR, Lr, bad⟩ :=
    h_smoothed_pivotal_bad_part_bound 1 one_pos δ M c₀ K K' hc₀ hc₀1
  obtain ⟨U, hU, good⟩ := h_smoothed_pivotal_good_part_bound cut hcut
  obtain ⟨Lu, good⟩ := good δ M c₀ K K' hc₀ hc₀1
  obtain ⟨C, hC, mix⟩ := h_lattice_weak_convolution_and_positive_mixture.2 1 one_pos
  obtain ⟨_, _, _, _, _, _, _, _, Lw, win⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀1
  let e := (1 / (2 * C)) ^ (5/4:ℝ) / 2
  have he : 0 < e := by unfold e; positivity
  have heq : 2 * e = (1 / (2 * C)) ^ (5/4:ℝ) := by unfold e; ring
  have hdlim : Tendsto (fun L => c₀⁻¹ * entryJ L) atTop (𝓝 0) := by
    simpa only [mul_zero] using Auxiliary603.tendsto_entryJ.const_mul c₀⁻¹
  refine ⟨(Ce + 2*C*Ce)^3 + (U*M*U/e)^4, by positivity, eventually_atTop.1 ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop Lr, eventually_ge_atTop Lu,
    eventually_ge_atTop Lw, Auxiliary603.tendsto_entryR.eventually (eventually_ge_atTop (4 * Cb)),
    hdlim.eventually (gt_mem_nhds one_pos), hdlim.eventually (ge_mem_nhds (div_pos he hR))]
    with L hL hLr hLu hLw hbig hd1 hsmall
  intro T hist _earlyG weak β hβ hs hT βe heb helo hehi _earlyS _earlyData
  have hM : 0 ≤ M := le_trans (by norm_num) hist.1.2.2.1
  have hR0 := one_le_entryR hL
  have hs0 : 0 < entryS0 L := sq_pos_of_pos (zero_lt_one.trans_le hR0)
  have hhalf : entryS0 L / 2 ≤ entryS0 L := half_le_self hs0.le
  -- Start the positive mixture at the exact entry time. Everything before
  -- this point is covered by the supplied coarse weak norm.
  obtain ⟨x, hx, hx'⟩ := Auxiliary774.exists_time hL βe.coe_nonneg
    (NNReal.coe_le_coe.mpr heb) (sub hβ) hehi hs
  let a : ℝ≥0 := ⟨x, βe.coe_nonneg.trans hx.1⟩
  have ha : flowTime L a = entryS0 L := hx'
  have hea : βe ≤ a := hx.1
  have hab : a ≤ β := hx.2
  have ha0 : 0 < a := by
    by_contra! hn
    rw [le_antisymm hn bot_le, NNReal.coe_zero, Auxiliary774.flowTime_zero] at ha
    exact hs0.ne ha
  have hearly (t : ℝ≥0) (ht : t ∈ Set.Icc βe a) :
      latticeWeakNorm L t (3/2) (F L t) ≤ ENNReal.ofReal Ce := by
    have htβ := earlier hβ (ht.2.trans hab)
    refine weak t htβ (le_trans ?_ (Auxiliary774.flowTime_le_of_le hL βe.coe_nonneg ht.1 (sub htβ)))
      ((Auxiliary774.flowTime_le_of_le hL t.coe_nonneg ht.2 (sub (earlier hβ hab))).trans_eq ha)
    refine le_trans ?_ helo
    unfold entryS0
    nlinarith only [mul_le_mul_of_nonneg_right hbig (zero_le_one.trans hR0)]
  have htime (t : ℝ≥0) (ht : t ∈ Set.Icc a β) :
      entryS0 L ≤ flowTime L t ∧ flowTime L t ≤ T :=
    ⟨ha.ge.trans (Auxiliary774.flowTime_le_of_le hL a.coe_nonneg ht.1 (sub (earlier hβ ht.2))),
      (Auxiliary774.flowTime_le_of_le hL t.coe_nonneg ht.2 (sub hβ)).trans hT⟩
  -- The stopped window supplies both scale monotonicities on the entire
  -- post-entry interval.
  have mono (t : ℝ≥0) (ht : t ∈ Set.Icc a β) (u : ℝ≥0) (hu : u ∈ Set.Icc a t) :
      flowS L t ≤ flowS L u ∧ flowLambda L t ≤ flowLambda L u :=
    (((win L hLw T hist).2.1 t (earlier hβ ht.2)
      (htime t ht).1 (htime t ht).2).2.2.1 u hu.2
      (htime u ⟨hu.1, hu.2.trans ht.2⟩).1).2.2
  let d := c₀⁻¹ * entryJ L
  have hd : 0 < d := mul_pos (inv_pos.mpr hc₀) (entryJ_pos hL)
  have hd' (t : ℝ≥0) (ht : t ∈ Set.Icc a β) : flowLambda L t ≤ d :=
    (mono t ht a ⟨le_rfl, ht.1⟩).2.trans
      (hist.2 a (earlier hβ hab) (hhalf.trans ha.ge) ha.le).2.2.1
  have hp (t : ℝ≥0) (ht : t ∈ Set.Icc a β) : 0 < flowLambda L t :=
    flowLambda_pos hL (NNReal.coe_pos.mpr (ha0.trans_le ht.1)) (sub (earlier hβ ht.2))
  have hlog (t : ℝ≥0) (ht : t ∈ Set.Icc a β) : 0 < Real.log (1 / flowLambda L t) :=
    Real.log_pos ((one_lt_div (hp t ht)).mpr ((hd' t ht).trans_lt hd1))
  have hβ' : β ∈ Set.Icc a β := ⟨hab,le_rfl⟩
  have hlog' (t : ℝ≥0) (ht : t ∈ Set.Icc a β) :
      Real.log (1 / flowLambda L t) ≤ Real.log (1 / flowLambda L β) :=
    Real.log_le_log (one_div_pos.mpr (hp t ht))
      (one_div_le_one_div_of_le (hp β hβ') (mono β hβ' t ht).2)
  refine feedback hL ha0 hea hβ hC hCe (show 0 ≤ U * M * U by positivity)
    (show 0 ≤ R * d by positivity) (hlog β hβ') he heq
    ((mul_comm R d).le.trans ((le_div_iff₀ hR).mp hsmall))
    (fun t ht => (mono t ht a ⟨le_rfl,ht.1⟩).1) hearly ?_
  intro A J hA hJ hweak henergy t ht
  have hH := hlog β hβ'
  refine apply_mixture hL ha0 ht.1 (earlier hβ ht.2) hC hCe (by positivity)
    (hearly a ⟨hea, le_rfl⟩) (fun u hu => (mono t ht u hu).1) ?_ mix
  intro u hu
  have hu' : u ∈ Set.Icc a β := ⟨hu.1, hu.2.trans ht.2⟩
  have huβ := earlier hβ hu'.2
  have hus := hhalf.trans (htime u hu').1
  have hut := (htime u hu').2
  have hg := good L hLu T hist u huβ hus hut
  have hb := bad L hLr T hist u huβ hus hut
  exact source_bound hL (ha0.trans_le hu.1) huβ cut hA hU hM hR
    (henergy u hu') (hd' u hu') (hlog u hu').le (hlog' u hu')
    hg.2.1 (hg.2.2 _ (hweak u hu')) (hb.2.2 _ (hweak u hu')).2

end Z6
