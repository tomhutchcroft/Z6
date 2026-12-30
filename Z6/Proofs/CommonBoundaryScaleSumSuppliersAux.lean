module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.RootedLaw
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import all Z6.Proofs.SigmaOffEqPivotalWeight
import Z6.Assembly.BoxTruncation
import Z6.Assembly.SigmaOffLeInteractionMuConvolution
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-! # Auxiliary estimates for the common-boundary scale sum, part 1 -/

public section
open Classical MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary2474
private theorem scale_geometric_le {x y z t : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hz : x ≤ z)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x ≤ y ^ t * z ^ (1 - t) := by
  calc
    x = x ^ t * x ^ (1 - t) := by
      rw [← Real.rpow_add_of_nonneg hx ht.1 (sub_nonneg.mpr ht.2)]
      simp
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hx hy ht.1)
      (Real.rpow_le_rpow hx hz (sub_nonneg.mpr ht.2))
      (Real.rpow_nonneg hx _) (Real.rpow_nonneg (hx.trans hy) _)

private theorem scale_interpolation {X E h G V u v a b : ℝ}
    (hE : 0 ≤ E) (hh : 0 < h) (hG : 0 < G) (hV : 0 < V)
    (hu : 0 < u) (hv : 0 < v) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hab : a ≤ b * (1 + a))
    (hfirst : X ≤ h * V ^ ((1 + a) / 2) * u ^ (-a) * v ^ (b - 1))
    (hsecond : X ≤ h * V ^ (a / 2) * u ^ (-a) * v ^ b)
    (hearly : u ≤ 1 / 2 → X ≤ G * u * v ^ (b - 1) + E) :
    X ≤ h ^ (1 / (1 + a)) * G ^ (a / (1 + a)) * V ^ (b / 2) +
      2 * (h * V ^ ((a + b) / 2)) + E := by
  have ha₀ := ha.1
  have hb₀ := hb.1
  have ha₁ : 0 < 1 + a := by linarith
  by_cases hXE : X ≤ E
  · exact hXE.trans (le_add_of_nonneg_left (by positivity))
  have hX : 0 ≤ X - E := sub_nonneg.mpr (le_of_not_ge hXE)
  let S := h * V ^ ((a + b) / 2) * u ^ (-a)
  have hS : 0 < S := by unfold S; positivity
  have hspatial : X - E ≤ S := by
    refine (scale_geometric_le
      (y := h * V ^ ((1 + a) / 2) * u ^ (-a) * v ^ (b - 1))
      (z := h * V ^ (a / 2) * u ^ (-a) * v ^ b)
      hX (by linarith only [hE, hfirst])
      (by linarith only [hE, hsecond]) ⟨hb₀.le, hb.2⟩).trans_eq ?_
    apply Real.strictMonoOn_log.injOn (show 0 < _ by positivity) hS
    unfold S
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
    ring
  by_cases hu₂ : u ≤ 1 / 2
  · let A := h ^ (1 - b) * G ^ b * V ^ (a * (1 - b) / 2) * u ^ (b * (1 + a) - a)
    have hA : 0 < A := by unfold A; positivity
    have hrow : X - E ≤ A := by
      refine (scale_geometric_le (y := G * u * v ^ (b - 1))
        (z := h * V ^ (a / 2) * u ^ (-a) * v ^ b)
        hX (by linarith only [hearly hu₂])
        (by linarith only [hE, hsecond]) ⟨hb₀.le, hb.2⟩).trans_eq ?_
      apply Real.strictMonoOn_log.injOn (show 0 < _ by positivity) hA
      unfold A
      simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
      ring
    let t := a / (b * (1 + a))
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ha₀.le (mul_nonneg hb₀.le ha₁.le), (div_le_one (mul_pos hb₀ ha₁)).2 hab⟩
    have hmain : X - E ≤ h ^ (1 / (1 + a)) * G ^ (a / (1 + a)) * V ^ (b / 2) := by
      refine (scale_geometric_le hX hrow hspatial ht).trans_eq ?_
      apply Real.strictMonoOn_log.injOn (show 0 < _ by positivity) (show 0 < _ by positivity)
      unfold A S t
      simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
      field_simp
      ring
    linarith only [hmain, show 0 ≤ 2 * (h * V ^ ((a + b) / 2)) by positivity]
  · have hu' : (1 / 2 : ℝ) ≤ u := le_of_not_ge hu₂
    have hpower : u ^ (-a) ≤ 2 := by
      rw [Real.rpow_neg hu.le, ← Real.inv_rpow hu.le]
      have huinv : u⁻¹ ≤ (2 : ℝ) := by
        simpa using (inv_le_inv₀ hu (by norm_num : 0 < (1 / 2 : ℝ))).2 hu'
      calc
        u⁻¹ ^ a ≤ (2 : ℝ) ^ a :=
          Real.rpow_le_rpow (inv_nonneg.mpr hu.le) huinv ha₀.le
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha.2
        _ = 2 := Real.rpow_one _
    have hbig : S ≤ 2 * (h * V ^ ((a + b) / 2)) := by
      unfold S
      rw [mul_comm 2]
      gcongr
    linarith only [hspatial, hbig,
      show 0 ≤ h ^ (1 / (1 + a)) * G ^ (a / (1 + a)) * V ^ (b / 2) by positivity]

/-- The terminal susceptibility interval is covered by whole dyadic blocks and one truncated block. -/
private theorem scale_cover {x₀ χ : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ χ) :
    let N := ⌊Real.log (χ / x₀) / Real.log 2⌋₊ + 1
    let z (j : Fin N) := χ / (2 : ℝ) ^ (j : ℕ)
    (∀ j, z j ∈ Set.Icc x₀ χ) ∧
    Set.Icc x₀ χ ⊆ ⋃ j, Set.Icc (max x₀ (z j / 2)) (z j) ∧
    (N : ℝ) ≤ Real.log (χ / x₀) / Real.log 2 + 1 := by
  intro N z
  have hχ := hx₀.trans_le hx
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f (s : ℝ) := Real.log (χ / s) / Real.log 2
  have hf₀ (s) (hs : s ∈ Set.Icc x₀ χ) : 0 ≤ f s :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ (hx₀.trans_le hs.1)).2 (by simpa using hs.2)))
      hlog₂.le
  have hf (s) (hs : s ∈ Set.Icc x₀ χ) : f s ≤ f x₀ :=
    div_le_div_of_nonneg_right (Real.log_le_log (div_pos hχ (hx₀.trans_le hs.1))
      (div_le_div_of_nonneg_left hχ.le hx₀ hs.1)) hlog₂.le
  have hleft (s) (hs : 0 < s) (j : ℕ) (hj : (j : ℝ) ≤ f s) :
      s ≤ χ / (2 : ℝ) ^ j := by
    have hpow : (2 : ℝ) ^ j ≤ χ / s :=
      (Real.pow_le_iff_le_log (by norm_num) (div_pos hχ hs)).2 ((le_div_iff₀ hlog₂).1 hj)
    exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using (le_div_iff₀ hs).1 hpow)
  refine ⟨fun j => ⟨?_, ?_⟩, ?_, ?_⟩
  · apply hleft x₀ hx₀
    apply (Nat.le_floor_iff (hf₀ x₀ ⟨le_rfl, hx⟩)).1
    exact Nat.le_of_lt_succ j.isLt
  · exact div_le_self hχ.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  · intro s hs
    let j := ⌊f s⌋₊
    have hj : j < N := Nat.lt_succ_of_le (Nat.floor_mono (hf s hs))
    have hj₁ : (j : ℝ) ≤ f s := Nat.floor_le (hf₀ s hs)
    have hj₂ : f s < ((j + 1 : ℕ) : ℝ) := Nat.lt_of_floor_lt (Nat.lt_succ_self j)
    have hspos := hx₀.trans_le hs.1
    have hstep : χ / (2 : ℝ) ^ (j + 1) < s := by
      have hpow : χ / s < (2 : ℝ) ^ (j + 1) := by
        apply (Real.lt_pow_iff_log_lt (div_pos hχ hspos) (by norm_num : (0 : ℝ) < 2)).2
        exact (div_lt_iff₀ hlog₂).1 hj₂
      exact (div_lt_iff₀ (by positivity)).2
        (by simpa only [mul_comm] using (div_lt_iff₀ hspos).1 hpow)
    refine Set.mem_iUnion.2 ⟨⟨j, hj⟩, ⟨max_le hs.1 ?_, hleft s hspos j hj₁⟩⟩
    simpa only [z, pow_succ, div_div] using hstep.le
  · simp only [N, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (hf₀ x₀ ⟨le_rfl, hx⟩)) le_rfl

/-- Variation of constants for the split source, allowing a merely integrable coefficient. -/
private theorem scale_variation {a b : ℝ} {f α source : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hα : IntervalIntegrable α volume a b)
    (hsource : ∀ᵐ s, s ∈ Set.uIoc a b → deriv f s - α s * f s = source s) :
    let E (s : ℝ) := Real.exp (∫ r in s..b, α r)
    IntervalIntegrable (fun s => E s * source s) volume a b ∧
      f b = E a * f a + ∫ s in a..b, E s * source s := by
  intro E
  let I (s : ℝ) := -(∫ r in b..s, α r)
  have hI : AbsolutelyContinuousOnInterval I a b :=
    (hα.absolutelyContinuousOnInterval_intervalIntegral (c := b) (by simp)).fun_neg
  have hEI : E = Real.exp ∘ I := by
    funext s
    simp only [E, I, Function.comp_apply, intervalIntegral.integral_symm b s]
  obtain ⟨lo, hlo⟩ := isCompact_uIcc.bddBelow_image hI.continuousOn
  obtain ⟨hi, hhi⟩ := isCompact_uIcc.bddAbove_image hI.continuousOn
  obtain ⟨_, hLip⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc lo hi) isCompact_Icc
  have hE : AbsolutelyContinuousOnInterval E a b := by
    rw [hEI]
    exact hLip.comp_absolutelyContinuousOnInterval (fun s hs => ⟨hlo ⟨s, hs, rfl⟩,
      hhi ⟨s, hs, rfl⟩⟩) hI
  have hEq : ∀ᵐ s ∂volume.restrict (Set.uIoc a b),
      deriv (fun r => E r * f r) s = E s * source s := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hα.ae_hasDerivAt_integral, hf.ae_differentiableAt, hsource] with s hαs hfs hs
    intro hIs
    have hm := Set.uIoc_subset_uIcc hIs
    have hD : HasDerivAt E (-α s * E s) s := by
      rw [hEI]
      exact ((hαs hm b (by simp)).neg.exp).congr_deriv (mul_comm _ _)
    calc
      _ = (-α s * E s) * f s + E s * deriv f s := (hD.mul (hfs hm).hasDerivAt).deriv
      _ = _ := by rw [← hs hIs]; ring
  have hEf := hE.fun_mul hf
  refine ⟨intervalIntegrable_iff.2 ((intervalIntegrable_iff.1 hEf.intervalIntegrable_deriv).congr hEq),
    ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict hEq, hEf.integral_deriv_eq_sub]
  simp [E]

private abbrev ScaleSite := Fin 6 → ℤ

private noncomputable def scale_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, f x ^ (100 : ℝ) ∂μ) ^ (1 / 100 : ℝ)

private theorem scale_moment_mono {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : ∀ x, f x ≤ g x) :
    scale_moment μ f ≤ scale_moment μ g :=
  ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hf x) (by norm_num))
    (by norm_num)

private theorem scale_moment_sum_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    scale_moment μ (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, scale_moment μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scale_moment]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hm : Measurable (fun x => ∑ k ∈ s, f k x) :=
      Finset.measurable_sum _ fun j hj => hf j (Finset.mem_insert_of_mem hj)
    refine (ENNReal.lintegral_Lp_add_le (p := 100)
      (hf i (Finset.mem_insert_self ..)).aemeasurable hm.aemeasurable (by norm_num)).trans ?_
    exact add_le_add_right (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) _

private theorem scale_source_measurable (L : ℕ) (β : ℝ≥0)
    (ρ : Finset ScaleSite → ScaleSite → ScaleSite → ℝ≥0∞) (g : ScaleSite → ℝ≥0∞) :
    Measurable (fun p : Set ScaleSite × ScaleSite => sourceRowRate L β ρ g p.1 p.2) := by
  let F (w : ScaleSite) (p : Set ScaleSite × ScaleSite) := sourceRowRate L β ρ g p.1 w
  have hF (w : ScaleSite) : Measurable (F w) :=
    (Auxiliary52.meas_finLift _).comp measurable_fst
  let s (w : ScaleSite) := {p : Set ScaleSite × ScaleSite | p.2 = w}
  have hm : Measurable (fun p => ∑' w, (s w).indicator (F w) p) :=
    Measurable.tsum fun w => (hF w).indicator (measurable_snd (measurableSet_singleton w))
  convert hm using 1
  funext p
  rw [tsum_eq_single p.2]
  · simp [s, F]
  · intro w hw
    simp [s, Ne.symm hw]

private theorem scale_sum_tsum {ι κ : Type*} [Fintype ι] (F : ι → κ → ℝ≥0∞) :
    (∑' x, ∑ i, F i x) = ∑ i, ∑' x, F i x := by
  calc
    _ = ∑' x, ∑' i, F i x := tsum_congr fun x => (tsum_fintype (F · x)).symm
    _ = ∑' i, ∑' x, F i x := tsum_comm
    _ = _ := tsum_fintype _

private theorem scale_source_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : ℕ) (β : ℝ≥0) (ρ : ι → Finset ScaleSite → ScaleSite → ScaleSite → ℝ≥0∞)
    (g : κ → ScaleSite → ℝ≥0∞) (A : Set ScaleSite) (w : ScaleSite) :
    sourceRowRate L β (fun B a x => ∑ t, ρ t B a x) (fun x => ∑ i, g i x) A w =
      ∑ t, ∑ i, sourceRowRate L β (ρ t) (g i) A w := by
  by_cases hA : A.Finite
  · rw [← hA.coe_toFinset]
    simp only [sourceRowRate, finLift_coe]
    simp_rw [Finset.mul_sum, Finset.sum_mul, scale_sum_tsum, Finset.mul_sum]
    exact Finset.sum_comm
  · simp [sourceRowRate, finLift, hA]

private theorem scale_exploration_le (L : ℕ) (β : ℝ≥0)
    (ρ : Finset ScaleSite → ScaleSite → ScaleSite → ℝ≥0∞) (g : ScaleSite → ℝ≥0∞)
    (hρ : ∀ A a x, twoPointOff L β A a x / susceptibility L β ≤ ρ A a x)
    (A : Set ScaleSite) (w : ScaleSite) :
    explorationRateNorm L β β g A w ≤ sourceRowRate L β ρ g A w := by
  by_cases hA : A.Finite
  · rw [← hA.coe_toFinset]
    simp only [explorationRateNorm, explorationRate, sourceRowRate, finLift_coe]
    let U := hA.toFinset
    let χ := susceptibility L β
    let F (a : ScaleSite) :=
      ENNReal.ofReal (attachWeight L U a) * ∑' x, twoPointOff L β U a x * g (x - w)
    have hsum : (∑' a : {a : ScaleSite // a ∉ U}, F a) = ∑' a, F a := by
      let S : Set ScaleSite := {a | a ∉ U}
      change (∑' a : S, F a) = _
      rw [tsum_subtype S F]
      apply tsum_congr
      intro a
      by_cases ha : a ∈ U
      · have hzero (x : ScaleSite) : twoPointOff L β U a x = 0 := by
          simp [twoPointOff, clusterOff, ha]
        simp [S, ha, F, hzero]
      · simp [S, ha]
    change _ / χ ^ 3 * (∑' a : {a : ScaleSite // a ∉ U}, F a) ≤ _ / χ ^ 2 * _
    rw [hsum]
    have hχ : χ ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    calc
      _ = ENNReal.ofReal (corrLength L β ^ 6) / χ ^ 2 *
          (∑' a, ∑' x, ENNReal.ofReal (attachWeight L U a) *
            (twoPointOff L β U a x / χ) * g (x - w)) := by
        have he (a x : ScaleSite) :
            ENNReal.ofReal (attachWeight L U a) * (twoPointOff L β U a x / χ) * g (x - w) =
              χ⁻¹ * (ENNReal.ofReal (attachWeight L U a) *
                (twoPointOff L β U a x * g (x - w))) := by rw [div_eq_mul_inv]; ac_rfl
        simp_rw [he, ENNReal.tsum_mul_left, F]
        simp only [div_eq_mul_inv, pow_succ χ 2,
          ENNReal.mul_inv (Or.inl (pow_ne_zero 2 hχ)) (Or.inr hχ)]
        ac_rfl
      _ ≤ _ := by gcongr with a x; exact hρ U a x
  · simp [explorationRateNorm, explorationRate, sourceRowRate, finLift, hA]

private theorem scale_expand (L : ℕ) (β : ℝ≥0)
    (arm : Fin 3 → Finset ScaleSite → ScaleSite → ScaleSite → ℝ≥0∞)
    (hrow : ∀ A a x, twoPointOff L β A a x / susceptibility L β ≤ ∑ t, arm t A a x)
    (hinc : ∀ x, ENNReal.ofReal (normalizedTwoPoint L β x) ≤ ∑ t, arm t ∅ 0 x) :
    let Jμ (x : ScaleSite) := ∑' z, ENNReal.ofReal (interaction L z) *
      ENNReal.ofReal (normalizedTwoPoint L β (x - z))
    let Φ (x : ScaleSite) := ENNReal.ofReal (corrLength L β ^ 6) * Jμ x *
      ∑' z, Jμ z * ENNReal.ofReal (markedKernel L β (x - z))
    let smoothed (i : Fin 3) (x : ScaleSite) :=
      ∑' z, ENNReal.ofReal (interaction L z) * arm i ∅ 0 (x - z)
    let test (i j : Fin 3) (x : ScaleSite) :=
      ENNReal.ofReal (corrLength L β ^ 6) * smoothed i x *
      ∑' z, smoothed j z * ENNReal.ofReal (markedKernel L β (x - z))
    scale_moment (rootedLaw L β) (fun p => explorationRateNorm L β β Φ p.1 p.2) ≤
      ∑ t, ∑ i, ∑ j, scale_moment (rootedLaw L β)
        (fun p => sourceRowRate L β (arm t) (test i j) p.1 p.2) := by
  intro Jμ Φ smoothed test
  let ρ := fun A a x => ∑ t, arm t A a x
  have hJ (x : ScaleSite) : Jμ x ≤ ∑ t, smoothed t x := by
    unfold Jμ smoothed
    rw [← scale_sum_tsum]
    simp_rw [← Finset.mul_sum]
    gcongr with z
    exact hinc (x - z)
  have hΦ (x : ScaleSite) : Φ x ≤ ∑ i, ∑ j, test i j x := by
    unfold Φ test
    conv_rhs => simp only [← Finset.mul_sum, ← Finset.sum_mul, ← scale_sum_tsum]
    gcongr with z
    all_goals apply hJ
  let g (k : Fin 3 × Fin 3) := test k.1 k.2
  have hg (x : ScaleSite) : Φ x ≤ ∑ k, g k x := by
    rw [Fintype.sum_prod_type]
    exact hΦ x
  let rate (t : Fin 3) (k : Fin 3 × Fin 3) (p : Set ScaleSite × ScaleSite) :=
    sourceRowRate L β (arm t) (g k) p.1 p.2
  have hm (t k) : Measurable (rate t k) := scale_source_measurable ..
  refine (scale_moment_mono (g := fun p => ∑ t, ∑ k, rate t k p) ?_).trans ?_
  · intro p
    simp only [rate]
    rw [← scale_source_sum L β arm g p.1 p.2]
    refine (scale_exploration_le L β ρ Φ hrow p.1 p.2).trans ?_
    by_cases hA : p.1.Finite
    · rw [← hA.coe_toFinset]
      simp only [sourceRowRate, finLift_coe]
      gcongr with a x
      exact hg (x - p.2)
    · simp [sourceRowRate, finLift, hA]
  · refine (scale_moment_sum_le _ (fun t _ => Finset.measurable_sum _ fun k _ => hm t k)).trans ?_
    apply Finset.sum_le_sum
    intro t _
    exact (scale_moment_sum_le _ (fun k _ => hm t k)).trans_eq (Fintype.sum_prod_type _)

private theorem scale_ennreal_interpolation {X : ℝ≥0∞} {F E h G V u v a b : ℝ}
    (hF : 0 < F) (hE : 0 ≤ E) (hh : 0 < h) (hG : 0 < G) (hV : 0 < V)
    (hu : 0 < u) (hv : 0 < v) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hab : a ≤ b * (1 + a))
    (hfirst : X ≤ ENNReal.ofReal (F * (h * V ^ ((1 + a) / 2) * u ^ (-a) * v ^ (b - 1))))
    (hsecond : X ≤ ENNReal.ofReal (F * (h * V ^ (a / 2) * u ^ (-a) * v ^ b)))
    (hearly : u ≤ 1 / 2 → X ≤ ENNReal.ofReal (F * (G * u * v ^ (b - 1)) + E)) :
    X ≤ ENNReal.ofReal (F * (h ^ (1 / (1 + a)) * G ^ (a / (1 + a)) * V ^ (b / 2) +
      2 * (h * V ^ ((a + b) / 2))) + E) := by
  have hX : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfirst
  have hreal {c : ℝ} (hc : 0 ≤ c) (hle : X ≤ ENNReal.ofReal c) : X.toReal ≤ c := by
    simpa only [ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hbound := scale_interpolation (X := X.toReal / F) (E := E / F)
    (div_nonneg hE hF.le) hh hG hV hu hv ha hb hab
    ((div_le_iff₀ hF).2 (by simpa only [mul_comm] using hreal (by positivity) hfirst))
    ((div_le_iff₀ hF).2 (by simpa only [mul_comm] using hreal (by positivity) hsecond))
    (fun hsmall => (div_le_iff₀ hF).2 (by
      rw [add_mul, div_mul_cancel₀ E hF.ne', mul_comm _ F]
      exact hreal (by positivity) (hearly hsmall)))
  rw [← ENNReal.ofReal_toReal hX]
  apply ENNReal.ofReal_le_ofReal
  have hx := (div_le_iff₀ hF).1 hbound
  rwa [add_mul, div_mul_cancel₀ E hF.ne', mul_comm _ F] at hx

/-- The arm's counting mass controls all three terms of the polynomial test condition. -/
private theorem scale_polynomial_test {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ScaleSite → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑' x, ENNReal.ofReal (g x)) + eLpNorm g 2 Measure.count +
      ∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * g x) ≤
      3 * scaledNorm L β 1 g := by
  let m := ∑' x, ENNReal.ofReal (g x)
  have hpoint (x) : ENNReal.ofReal (g x) ≤ m := le_tsum (fun y => ENNReal.ofReal (g y)) x
  have he (x) : ‖g x‖ₑ = ENNReal.ofReal (g x) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg x)]
  have hone : scaledNorm L β 1 g = m := by
    simp only [scaledNorm, ENNReal.toReal_one, inv_one, sub_self, mul_zero, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
    rw [eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable g).aestronglyMeasurable,
      lintegral_count]
    exact tsum_congr he
  have htwo : eLpNorm g 2 Measure.count ≤ m := by
    rw [eLpNorm_count_eq_tsum (by norm_num) (by norm_num)]
    norm_num only [ENNReal.toReal_ofNat]
    simp_rw [he, ENNReal.rpow_ofNat]
    calc
      _ ≤ (m ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        rw [pow_two, ← ENNReal.tsum_mul_left]
        apply tsum_le_tsum
        intro x
        change ENNReal.ofReal (g x) ^ 2 ≤ m * ENNReal.ofReal (g x)
        rw [pow_two]
        gcongr
        exact hpoint x
      _ = _ := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
  have hweighted : (∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * g x)) ≤ m := by
    apply tsum_le_tsum
    intro x
    have hx : normalizedTwoPoint L β x ≤ 1 := by
      rw [← tsum_normalizedTwoPoint hβ]
      exact (summable_normalizedTwoPoint hβ).le_tsum x fun y _ => normalizedTwoPoint_nonneg L β y
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hg x) hx)
  rw [hone]
  calc
    _ ≤ m + m + m := add_le_add (add_le_add le_rfl htwo) hweighted
    _ = _ := by ring

end Z6.Auxiliary2474
end
