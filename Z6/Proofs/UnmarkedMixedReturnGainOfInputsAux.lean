module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint
import Z6.Foundations.CovarianceSign
import Z6.Foundations.TreeGraph
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.SmoothedEndpointWeakFeedbackAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.DeletedTwoPointPositiveSourceDecompositionAux

/-! # Arm decomposition of the exploration norm -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2110

theorem exploration_eq_sourceRow {L : ℕ} {β : ℝ≥0}
    (g : (Fin 6 → ℤ) → ℝ≥0∞) (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    explorationRateNorm L β β g C w =
      sourceRowRate L β (fun A a x => twoPointOff L β A a x / susceptibility L β) g C w := by
  classical
  by_cases hf : C.Finite
  · lift C to Finset (Fin 6 → ℤ) using hf
    have hout :
        (∑' a : {a : Fin 6 → ℤ // a ∉ C}, ENNReal.ofReal (attachWeight L C a) *
            ∑' x, twoPointOff L β C a x * g (x - w)) =
        ∑' a, ENNReal.ofReal (attachWeight L C a) *
            ∑' x, twoPointOff L β C a x * g (x - w) := by
      change (∑' a : ↥({a : Fin 6 → ℤ | a ∉ C} : Set (Fin 6 → ℤ)), _) = _
      rw [tsum_subtype {a : Fin 6 → ℤ | a ∉ C}
        (fun a => ENNReal.ofReal (attachWeight L C a) * ∑' x, twoPointOff L β C a x * g (x - w))]
      refine tsum_congr fun a => ?_
      by_cases ha : a ∈ C
      · simp [Set.indicator, ha, twoPointOff, clusterOff_of_mem ha]
      · simp [Set.indicator, ha]
    have hnorm :
        (∑' a, ∑' x, ENNReal.ofReal (attachWeight L C a) *
            (twoPointOff L β C a x / susceptibility L β) * g (x - w)) =
        (∑' a, ENNReal.ofReal (attachWeight L C a) * ∑' x, twoPointOff L β C a x * g (x - w)) /
          susceptibility L β := by
      simp only [div_eq_mul_inv]
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun a => ?_
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun x => by ac_rfl
    simp only [explorationRateNorm, explorationRate, sourceRowRate, finLift_coe, hout]
    rw [hnorm]
    simp only [div_eq_mul_inv, ENNReal.inv_pow]
    rw [show (susceptibility L β)⁻¹ ^ 3 = (susceptibility L β)⁻¹ ^ 2 *
      (susceptibility L β)⁻¹ from pow_succ _ 2]
    ac_rfl
  · simp [explorationRateNorm, explorationRate, sourceRowRate, finLift, hf]

theorem sourceRow_le_sum {L : ℕ} {β : ℝ≥0} {ι κ : Type*}
    (s : Finset ι) (t : Finset κ)
    {ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞}
    (rows : ι → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    {g : (Fin 6 → ℤ) → ℝ≥0∞} (tests : κ → (Fin 6 → ℤ) → ℝ≥0∞)
    (hρ : ∀ A a x, ρ A a x ≤ ∑ i ∈ s, rows i A a x)
    (hg : ∀ x, g x ≤ ∑ j ∈ t, tests j x)
    (A : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    sourceRowRate L β ρ g A w ≤ ∑ i ∈ s, ∑ j ∈ t, sourceRowRate L β (rows i) (tests j) A w := by
  classical
  by_cases hf : A.Finite
  · lift A to Finset (Fin 6 → ℤ) using hf
    let F (i : ι) (j : κ) (a x : Fin 6 → ℤ) : ℝ≥0∞ :=
      ENNReal.ofReal (attachWeight L A a) * rows i A a x * tests j (x - w)
    have hsum :
        (∑' a : Fin 6 → ℤ, ∑' x : Fin 6 → ℤ, ∑ i ∈ s, ∑ j ∈ t, F i j a x) =
        ∑ i ∈ s, ∑ j ∈ t, ∑' a : Fin 6 → ℤ, ∑' x : Fin 6 → ℤ, F i j a x := by
      simp only [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    simp only [sourceRowRate, finLift_coe, ← Finset.mul_sum]
    change _ ≤ (ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2) * _
    rw [← hsum]
    gcongr with a x
    calc
      _ ≤ ENNReal.ofReal (attachWeight L A a) * (∑ i ∈ s, rows i A a x) *
            (∑ j ∈ t, tests j (x - w)) := by gcongr <;> first | exact hρ _ _ _ | exact hg _
      _ = _ := by
        simp only [F, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm
  · simp [sourceRowRate, finLift, hf]

theorem rootedNorm_le_sum {L : ℕ} {β : ℝ≥0} {m : ℝ} (hm : 1 ≤ m)
    {ι : Type*} (s : Finset ι)
    {f : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞}
    (fᵢ : ι → Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞)
    (hf : ∀ p, f p ≤ ∑ i ∈ s, fᵢ i p) :
    (∫⁻ p, (f p) ^ m ∂rootedLaw L β) ^ (1 / m) ≤
      ∑ i ∈ s, (∫⁻ p, (fᵢ i p) ^ m ∂rootedLaw L β) ^ (1 / m) := by
  have hm' : 0 < m := zero_lt_one.trans_le hm
  let μ := rootedLaw L β
  have normEq (g : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞) :
      eLpNorm g (ENNReal.ofReal m) μ = (∫⁻ p, (g p) ^ m ∂μ) ^ (1 / m) :=
    Auxiliary343.eLpNorm_enn_eq g (Auxiliary343.aestronglyMeasurable_rootedLaw L β g) hm'
  change (∫⁻ p, (f p) ^ m ∂μ) ^ (1 / m) ≤
      ∑ i ∈ s, (∫⁻ p, (fᵢ i p) ^ m ∂μ) ^ (1 / m)
  calc
    _ ≤ (∫⁻ p, ((∑ i ∈ s, fᵢ i) p) ^ m ∂μ) ^ (1 / m) := by
      refine ENNReal.rpow_le_rpow (lintegral_mono fun p => ?_) (by positivity)
      exact ENNReal.rpow_le_rpow (by simpa only [Finset.sum_apply] using hf p) hm'.le
    _ ≤ _ := by
      simp_rw [← normEq]
      apply eLpNorm_sum_le
      simpa using ENNReal.ofReal_le_ofReal hm

theorem sourceRowNorm_le_sum {L : ℕ} {β : ℝ≥0} {m : ℝ} (hm : 1 ≤ m)
    {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞}
    (rows : ι → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    {g : (Fin 6 → ℤ) → ℝ≥0∞} (tests : κ → (Fin 6 → ℤ) → ℝ≥0∞)
    (hρ : ∀ A a x, ρ A a x ≤ ∑ i ∈ s, rows i A a x)
    (hg : ∀ x, g x ≤ ∑ j ∈ t, tests j x) :
    (∫⁻ p, (sourceRowRate L β ρ g p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m) ≤
      ∑ i ∈ s, ∑ j ∈ t,
        (∫⁻ p, (sourceRowRate L β (rows i) (tests j) p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m) := by
  classical
  simp_rw [← Finset.sum_product']
  apply rootedNorm_le_sum hm
  intro p
  rw [Finset.sum_product]
  exact sourceRow_le_sum s t rows tests hρ hg p.1 p.2

theorem incomingTest_le_sum {L : ℕ} {β : ℝ≥0} {ι : Type*}
    (s : Finset ι)
    (rows : ι → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hrows : ∀ A a x, twoPointOff L β A a x / susceptibility L β ≤ ∑ i ∈ s, rows i A a x)
    (x : Fin 6 → ℤ) :
    (∑' z, ENNReal.ofReal (interaction L z) * ENNReal.ofReal (normalizedTwoPoint L β (x - z))) ≤
      ∑ i ∈ s, ∑' z, ENNReal.ofReal (interaction L z) * rows i ∅ 0 (x - z) := by
  have he (y : Fin 6 → ℤ) : twoPointOff L β ∅ 0 y = twoPoint L β y := by
    have hclose (ω : Bond → Bool) : closeAt ∅ ω = ω := by
      funext e
      simp [closeAt]
    simp [twoPointOff, twoPoint, clusterOff, hclose]
  have ht (y : Fin 6 → ℤ) : ENNReal.ofReal (normalizedTwoPoint L β y) =
      twoPointOff L β ∅ 0 y / susceptibility L β := by
    rw [he, normalizedTwoPoint, chiReal_coe, ← ENNReal.toReal_div, ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (ENNReal.div_le_of_le_mul (by simpa using (twoPoint_le_one L β y).trans (one_le_susceptibility L β)))
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact tsum_le_tsum fun z => by
    rw [ht, ← Finset.mul_sum]
    gcongr
    exact hrows ∅ 0 (x - z)

theorem explorationNorm_le_armNorms {L : ℕ} {β : ℝ≥0} {m : ℝ} (hm : 1 ≤ m)
    {ι : Type*} (s : Finset ι)
    (arm : ι → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hArm : ∀ A a x, twoPointOff L β A a x / susceptibility L β ≤ ∑ i ∈ s, arm i A a x) :
    let g (x : Fin 6 → ℤ) :=
      ∑' z, ENNReal.ofReal (interaction L z) * ENNReal.ofReal (normalizedTwoPoint L β (x - z))
    let tested (i j : ι) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
      sourceRowRate L β (arm i) (fun x => ∑' z, ENNReal.ofReal (interaction L z) *
        arm j ∅ 0 (x - z)) p.1 p.2
    (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m) ≤
      ∑ i ∈ s, ∑ j ∈ s, (∫⁻ p, (tested i j p) ^ m ∂rootedLaw L β) ^ (1 / m) := by
  dsimp only
  simp_rw [exploration_eq_sourceRow]
  exact sourceRowNorm_le_sum hm s s arm _ hArm (incomingTest_le_sum s arm hArm)

/-- `ofReal ∫ f ≤ ∫⁻ ofReal f` for an integrable real function. -/
theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  calc
    _ ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂μ) :=
      ENNReal.ofReal_le_ofReal (integral_mono hf hf.pos_part fun x => le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun x => le_max_right _ _)
    _ = _ := lintegral_congr fun x => by
      rcases le_total (f x) 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
      · rw [max_eq_left h]

/-- Pointwise split of the Duhamel source between the good and the exceptional majorant. -/
theorem source_split_le {E b g e χ : ℝ} (hχ : 0 < χ) (hE : 0 ≤ E) (hb : b ≤ g + e) :
    ENNReal.ofReal (E * b / χ) ≤ ENNReal.ofReal (E * b * g / ((g + e) * χ)) +
      ENNReal.ofReal (E * b * e / ((g + e) * χ)) := by
  by_cases h0 : g + e = 0
  · have : E * b / χ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hE (by linarith)) hχ.le
    rw [ENNReal.ofReal_of_nonpos this]
    exact bot_le
  · have heq : E * b / χ = E * b * g / ((g + e) * χ) + E * b * e / ((g + e) * χ) := by
      field_simp
    rw [heq]
    exact ENNReal.ofReal_add_le

/-- The Duhamel formula `τ(χ) = E(x₀) τ(x₀) + ∫ E b` bounds `τ(χ)/χ` by the entry arm, the good arm
and the exceptional arm. -/
theorem duhamel_le_arms {x₀ χ τχ E₀τ₀ : ℝ} (hχ : 0 < χ) (hle : x₀ ≤ χ) {E b g e : ℝ → ℝ}
    (hint : IntervalIntegrable (fun y => E y * b y) volume x₀ χ)
    (hduh : τχ = E₀τ₀ + ∫ y in x₀..χ, E y * b y)
    (hE : ∀ y ∈ Icc x₀ χ, 0 ≤ E y)
    (hb : ∀ y ∈ Icc x₀ χ, b y ≤ g y + e y)
    (hmeas : AEMeasurable (fun y => ENNReal.ofReal (E y * b y * e y / ((g y + e y) * χ)))
      (volume.restrict (Icc x₀ χ))) :
    ENNReal.ofReal (τχ / χ) ≤ ENNReal.ofReal (E₀τ₀ / χ) +
      ((∫⁻ y in Icc x₀ χ, ENNReal.ofReal (E y * b y * g y / ((g y + e y) * χ))) +
        ∫⁻ y in Icc x₀ χ, ENNReal.ofReal (E y * b y * e y / ((g y + e y) * χ))) := by
  have hI : IntegrableOn (fun y => E y * b y / χ) (Ioc x₀ χ) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hint).div_const χ
  have hsplit : τχ / χ = E₀τ₀ / χ + ∫ y in Ioc x₀ χ, E y * b y / χ := by
    rw [hduh, add_div, intervalIntegral.integral_of_le hle, integral_div]
  rw [hsplit]
  refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∫⁻ y in Ioc x₀ χ, ENNReal.ofReal (E y * b y / χ) :=
      ofReal_integral_le_lintegral hI
    _ ≤ ∫⁻ y in Icc x₀ χ, ENNReal.ofReal (E y * b y / χ) :=
      lintegral_mono_set Ioc_subset_Icc_self
    _ ≤ ∫⁻ y in Icc x₀ χ, (ENNReal.ofReal (E y * b y * g y / ((g y + e y) * χ)) +
          ENNReal.ofReal (E y * b y * e y / ((g y + e y) * χ))) := by
      refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
      exact source_split_le hχ (hE y hy) (hb y hy)
    _ = _ := lintegral_add_right' _ hmeas

/-- The incoming arm `τ^A_β(a, x)/χ` is covered by the three arms of the baseline, on a chart `B` of
the susceptibility carrying the Duhamel formula of `ana:positive-source#variation`. -/
theorem arm_cover {L : ℕ} {β : ℝ≥0} {x₀ : ℝ} (hx₀ : x₀ ≤ chiReal L β)
    (hχ : 0 < chiReal L β) (B : ℝ → ℝ≥0) (hBχ : B (chiReal L β) = β)
    (hBc : ContinuousOn B (Icc x₀ (chiReal L β))) (cSrc : ℝ)
    (err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ) :
    let χ := chiReal L β
    let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
      let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
        flowLambda L b ^ (-(1/8) : ℝ)}
      let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
      if i = 0 then low else markedKernel L b x - low
    let H (s : ℝ) := Real.log (1 / flowLambda L (B s))
    let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      (twoPointOff L (B s) A x y).toReal
    let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      if τ s A x y = 0 then 0 else min ((H s ^ 2)⁻¹)
        (s * sigmaOff L (B s) A x y / τ s A x y)
    let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      sigmaOff L (B s) A x y - coeff s A x y * τ s A x y / s
    let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      Real.exp (∫ r in s..χ, coeff r A x y / r)
    let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H s ^ 4 * qPart i (B s) x
    (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
    (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
      source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
    (∀ A x y, IntervalIntegrable (fun s => factor s A x y * source s A x y) volume x₀ χ ∧
      τ χ A x y = factor x₀ A x y * τ x₀ A x y + ∫ s in x₀..χ, factor s A x y * source s A x y) →
    let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
      if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
      else ∫⁻ s in Set.Icc x₀ χ,
        let g := good 0 s (y-x) + good 1 s (y-x)
        let e := err s A x y
        ENNReal.ofReal (factor s A x y * source s A x y *
          (if i = 1 then g else e) / ((g+e) * χ))
    ∀ A a x, twoPointOff L β A a x / susceptibility L β ≤ ∑ i : Fin 3, arm i A a x := by
  intro χ qPart H τ coeff source factor good herrm hsrc hduh arm A a x
  have hgood (s : ℝ) (z : Fin 6 → ℤ) :
      good 0 s z + good 1 s z = cSrc * H s ^ 4 * markedKernel L (B s) z := by
    simp only [good, qPart]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  have hgm : AEMeasurable (fun s => good 0 s (x - a) + good 1 s (x - a))
      (volume.restrict (Icc x₀ χ)) := by
    simp_rw [hgood]
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact Auxiliary351.major_meas hBc L cSrc (x - a)
  obtain ⟨hint, hd⟩ := hduh A a x
  have hEb : AEMeasurable (fun s => factor s A a x * source s A a x)
      (volume.restrict (Icc x₀ χ)) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀).mp hint).aemeasurable
  have hmeas : AEMeasurable (fun s => ENNReal.ofReal (factor s A a x * source s A a x *
      err s A a x / ((good 0 s (x - a) + good 1 s (x - a) + err s A a x) * χ)))
      (volume.restrict (Icc x₀ χ)) :=
    (((hEb.mul (herrm A a x)).div ((hgm.add (herrm A a x)).mul_const χ))).ennreal_ofReal
  have hcov := duhamel_le_arms (g := fun s => good 0 s (x - a) + good 1 s (x - a))
    (e := fun s => err s A a x) hχ hx₀ hint hd
    (fun s _ => (Real.exp_pos _).le) (fun s hs => (hsrc s hs A a x).2) hmeas
  have hconv : twoPointOff L β A a x / susceptibility L β =
      ENNReal.ofReal (τ χ A a x / χ) := by
    have h1 : twoPointOff L β A a x ≤ 1 := prob_le_one
    have h2 : twoPointOff L β A a x ≤ 1 * susceptibility L β := by
      rw [one_mul]
      exact h1.trans (one_le_susceptibility L β)
    have hne : twoPointOff L β A a x / susceptibility L β ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.div_le_of_le_mul h2)
    simp only [τ, χ, hBχ]
    rw [chiReal_coe, ← ENNReal.toReal_div, ENNReal.ofReal_toReal hne]
  rw [hconv, Fin.sum_univ_three]
  simpa [arm, add_assoc] using hcov

/-- The exploration norm of `J * μ` is at most the masked arm-pair sum of the baseline plus the
good-good arm pair. -/
theorem explorationNorm_le_masked_add {L : ℕ} {β : ℝ≥0} {m : ℝ} (hm : 1 ≤ m)
    (arm : Fin 3 → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hArm : ∀ A a x, twoPointOff L β A a x / susceptibility L β ≤ ∑ i : Fin 3, arm i A a x) :
    let g (x : Fin 6 → ℤ) :=
      ∑' z, ENNReal.ofReal (interaction L z) * ENNReal.ofReal (normalizedTwoPoint L β (x - z))
    let tested (i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
      sourceRowRate L β (arm i) (fun x => ∑' z, ENNReal.ofReal (interaction L z) *
        arm j ∅ 0 (x - z)) p.1 p.2
    (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m) ≤
      (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else
        (∫⁻ p, (tested i j p) ^ m ∂rootedLaw L β) ^ (1 / m)) +
      (∫⁻ p, (tested 1 1 p) ^ m ∂rootedLaw L β) ^ (1 / m) := by
  intro g tested
  refine (explorationNorm_le_armNorms hm Finset.univ arm hArm).trans_eq ?_
  simp only [Fin.sum_univ_three, Fin.isValue]
  norm_num
  ring

theorem polynomialTestBounds {μ g : (Fin 6 → ℤ) → ℝ}
    (hμ : ∀ x, μ x ≤ 1) (hg : ∀ x, 0 ≤ g x) (hmass : (∑' x, ENNReal.ofReal (g x)) ≤ 1) :
    ((∑' x, ENNReal.ofReal (g x)) + eLpNorm g 2 Measure.count +
      (∑' x, ENNReal.ofReal (μ x * g x))) ≤ 3 := by
  have h1 (x : Fin 6 → ℤ) : ENNReal.ofReal (g x) ≤ 1 :=
    (le_tsum _ x).trans hmass
  have hNorm : eLpNorm g 2 Measure.count ≤ 1 := by
    have hmeas : AEStronglyMeasurable g Measure.count := (measurable_of_countable g).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hmeas, lintegral_count]
    refine (ENNReal.rpow_le_rpow (tsum_le_tsum (fun x => ?_) |>.trans hmass) (by positivity)).trans_eq ?_
    · rw [← ofReal_norm, Real.norm_of_nonneg (hg x)]
      exact ENNReal.rpow_le_self_of_le_one (h1 x) (by norm_num)
    · exact ENNReal.one_rpow _
  have hPair : (∑' x, ENNReal.ofReal (μ x * g x)) ≤ 1 :=
    (tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hg x) (hμ x))).trans hmass
  calc
    _ ≤ 1 + 1 + 1 := add_le_add (add_le_add hmass hNorm) hPair
    _ = 3 := by norm_num

theorem balanceRows {A B a u : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 ≤ a) (hu : 0 < u) {Y E : ℝ≥0∞}
    (h₁ : Y ≤ ENNReal.ofReal (A * u ^ (-a)))
    (h₂ : Y ≤ ENNReal.ofReal (B * u) + E) :
    Y ≤ ENNReal.ofReal (A ^ (1 / (1 + a)) * B ^ (a / (1 + a))) + E := by
  have hden : 0 < 1 + a := by linarith
  have hr : 0 < 1 / (1 + a) := by positivity
  have hs : 0 ≤ a / (1 + a) := by positivity
  have hsum : 1 / (1 + a) + a / (1 + a) = 1 := by field_simp
  have hcancel : -a * (1 / (1 + a)) + a / (1 + a) = 0 := by ring
  have hleft := (tsub_le_iff_right.mpr (h₁.trans le_self_add) :
    Y - E ≤ ENNReal.ofReal (A * u ^ (-a)))
  have hright := tsub_le_iff_right.mpr h₂
  have hfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hleft
  have hbound :
      (Y - E).toReal ≤ A ^ (1 / (1 + a)) * B ^ (a / (1 + a)) := by
    by_cases hY : (Y - E).toReal = 0
    · rw [hY]
      positivity
    have hpos : 0 < (Y - E).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hY)
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hleft
    have hr' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hright
    rw [ENNReal.toReal_ofReal (mul_nonneg hA (Real.rpow_nonneg hu.le _))] at hl
    rw [ENNReal.toReal_ofReal (mul_nonneg hB hu.le)] at hr'
    calc
      _ = (Y - E).toReal ^ (1 / (1 + a)) * (Y - E).toReal ^ (a / (1 + a)) := by
        rw [← Real.rpow_add hpos, hsum, Real.rpow_one]
      _ ≤ (A * u ^ (-a)) ^ (1 / (1 + a)) * (B * u) ^ (a / (1 + a)) :=
        mul_le_mul (Real.rpow_le_rpow hpos.le hl hr.le) (Real.rpow_le_rpow hpos.le hr' hs)
          (Real.rpow_nonneg hpos.le _) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hA (Real.rpow_nonneg hu.le _), Real.mul_rpow hB hu.le,
          ← Real.rpow_mul hu.le]
        rw [mul_mul_mul_comm, ← Real.rpow_add hu, hcancel, Real.rpow_zero, mul_one]
  exact tsub_le_iff_right.mp
    ((ENNReal.ofReal_toReal hfinite).symm.trans_le (ENNReal.ofReal_le_ofReal hbound))

theorem scaledNormOne {L : ℕ} {β : ℝ≥0} {g : (Fin 6 → ℤ) → ℝ}
    (hg : ∀ x, 0 ≤ g x) :
    scaledNorm L β 1 g = ∑' x, ENNReal.ofReal (g x) := by
  rw [scaledNorm]
  simp only [ENNReal.toReal_one, inv_one, sub_self, mul_zero, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul]
  rw [eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable g).aestronglyMeasurable,
    lintegral_count]
  exact tsum_congr fun x => by rw [← ofReal_norm, Real.norm_of_nonneg (hg x)]

theorem normalizedTwoPoint_le_one' {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Fin 6 → ℤ) :
    normalizedTwoPoint L β x ≤ 1 := by
  rw [← tsum_normalizedTwoPoint hβ]
  exact (summable_normalizedTwoPoint hβ).le_tsum x fun y _ => normalizedTwoPoint_nonneg L β y

theorem highTestPolynomialBound {L : ℕ} {β : ℝ≥0} {g : (Fin 6 → ℤ) → ℝ}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hg : ∀ x, 0 ≤ g x)
    (hmass : scaledNorm L β 1 g ≤ 1) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 3) :
    ((∑' x, ENNReal.ofReal (g x)) + eLpNorm g 2 Measure.count +
      (∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * g x))) ≤ ENNReal.ofReal (d ^ (-1 : ℝ)) := by
  rw [scaledNormOne hg] at hmass
  refine (polynomialTestBounds (normalizedTwoPoint_le_one' hβ) hg hmass).trans ?_
  rw [← ENNReal.ofReal_ofNat, Real.rpow_neg_one]
  exact ENNReal.ofReal_le_ofReal ((le_inv_comm₀ (by norm_num) hd).mpr (by norm_num; exact hd'))

/-- A row norm at moment `m` is subadditive in a pointwise split of the test. -/
theorem normRow_le_add {L : ℕ} {β : ℝ≥0} {m : ℕ} (hm : 1 ≤ m)
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    {f g₁ g₂ : (Fin 6 → ℤ) → ℝ} (h : ∀ x, f x ≤ g₁ x + g₂ x) (h₁ : ∀ x, 0 ≤ g₁ x)
    (h₂ : ∀ x, 0 ≤ g₂ x) :
    (∫⁻ p, (sourceRowRate L β ρ (fun x => ENNReal.ofReal (f x)) p.1 p.2) ^ m
      ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
    (∫⁻ p, (sourceRowRate L β ρ (fun x => ENNReal.ofReal (g₁ x)) p.1 p.2) ^ m
      ∂rootedLaw L β) ^ (1 / (m : ℝ)) +
    (∫⁻ p, (sourceRowRate L β ρ (fun x => ENNReal.ofReal (g₂ x)) p.1 p.2) ^ m
      ∂rootedLaw L β) ^ (1 / (m : ℝ)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let test (j : Fin 2) (x : Fin 6 → ℤ) : ℝ≥0∞ := ENNReal.ofReal (if j = 0 then g₁ x else g₂ x)
  have hpt (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :
      sourceRowRate L β ρ (fun x => ENNReal.ofReal (f x)) p.1 p.2 ≤
        ∑ j ∈ (Finset.univ : Finset (Fin 2)), sourceRowRate L β ρ (test j) p.1 p.2 := by
    have := sourceRow_le_sum (L := L) (β := β) ({0} : Finset (Fin 1))
      (Finset.univ : Finset (Fin 2)) (fun _ => ρ) test (g := fun x => ENNReal.ofReal (f x))
      (fun A a x => by rw [Finset.sum_singleton])
      (fun x => by
        simp only [test, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
        rw [← ENNReal.ofReal_add (h₁ x) (h₂ x)]
        exact ENNReal.ofReal_le_ofReal (h x)) p.1 p.2
    rwa [Finset.sum_singleton] at this
  have key := rootedNorm_le_sum (L := L) (β := β) hm' (Finset.univ : Finset (Fin 2))
    (fun j p => sourceRowRate L β ρ (test j) p.1 p.2) hpt
  simp only [ENNReal.rpow_natCast, Fin.sum_univ_two, Fin.isValue, test, ↓reduceIte,
    one_ne_zero] at key
  exact key

/-- Logarithms are absorbed by the power `λ^(-1/1000)`. -/
theorem log_absorb {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    (2 * Real.log (1 / d)) ^ 4 * (48 * Real.log (1 / d) + 1) ^ 2 ≤
      16 * 6000 ^ 4 * (49 * 6000) ^ 2 * d ^ (-(1 / 1000) : ℝ) := by
  set t := 1 / d with ht
  have ht1 : 1 ≤ t := by rw [ht]; exact one_le_one_div hd hd1
  set w := t ^ (1 / 6000 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow ht1 (by norm_num)
  have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hl : Real.log t ≤ 6000 * w := by
    have := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ t) (by norm_num : (0 : ℝ) < 1 / 6000)
    rw [hw]
    calc Real.log t ≤ t ^ (1 / 6000 : ℝ) / (1 / 6000) := this
      _ = _ := by ring
  have hpow : d ^ (-(1 / 1000) : ℝ) = w ^ (6 : ℕ) := by
    have h6 : (1 / d) ^ ((1 / 6000 : ℝ) * ((6 : ℕ) : ℝ)) = d ^ (-(1 / 1000) : ℝ) := by
      rw [one_div, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le]
      norm_num
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ht, h6]
  rw [hpow]
  have h1 : 2 * Real.log t ≤ 2 * 6000 * w := by linarith
  have h2 : 48 * Real.log t + 1 ≤ 49 * 6000 * w := by nlinarith
  calc (2 * Real.log t) ^ 4 * (48 * Real.log t + 1) ^ 2
      ≤ (2 * 6000 * w) ^ 4 * (49 * 6000 * w) ^ 2 := by gcongr
    _ = 16 * 6000 ^ 4 * (49 * 6000) ^ 2 * w ^ 6 := by ring

/-- `explorationNorm_le_masked_add` with the moment as a natural number on the arm pairs. -/
theorem explorationNorm_le_masked_add_nat {L : ℕ} {β : ℝ≥0} {m : ℕ} (hm : 1 ≤ m)
    (arm : Fin 3 → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hArm : ∀ A a x, twoPointOff L β A a x / susceptibility L β ≤ ∑ i : Fin 3, arm i A a x) :
    let g (x : Fin 6 → ℤ) :=
      ∑' z, ENNReal.ofReal (interaction L z) * ENNReal.ofReal (normalizedTwoPoint L β (x - z))
    let tested (i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
      sourceRowRate L β (arm i) (fun z => ∑' x, ENNReal.ofReal (interaction L x) *
        arm j ∅ 0 (z - x)) p.1 p.2
    (∫⁻ p, (explorationRateNorm L β β g p.1 p.2) ^ (m : ℝ) ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
      (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else
        (∫⁻ p, (tested i j p) ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ))) +
      (∫⁻ p, (tested 1 1 p) ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) := by
  intro g tested
  have h := explorationNorm_le_masked_add (L := L) (β := β) (m := (m : ℝ))
    (by exact_mod_cast hm) arm hArm
  simp only [ENNReal.rpow_natCast] at h ⊢
  exact h

end Auxiliary2110

end Z6
