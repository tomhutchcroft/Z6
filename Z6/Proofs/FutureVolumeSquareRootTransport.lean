module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.FutureVolumePairMomentUpperAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux

/-!
# Square-root future-volume transport

Weighted Cauchy–Schwarz bounds the derivative of the square root. Finite sums over the earlier
cluster shapes then give the integrated bound under the volume-biased law.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ

private theorem time_mono {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    flowTime L s ≤ flowTime L t := by
  apply Auxiliary269.flowTime_mono_real s.coe_nonneg (show (s : ℝ) ≤ t from hst)
  rwa [ENNReal.ofReal_coe_nnreal]

private theorem measurable_later (A : Finset Site) : Measurable (Auxiliary52.later A) :=
  Measurable.of_mem fun v => measurableSet_setOfPred.1 (Auxiliary57.measurableSet_mem_later A v)

private theorem seed_zero_pos {L : ℕ} {s t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty) :
    0 < seedSpatialMoment L s t 0 A := by
  have hcard : 0 < (A.card : ℝ≥0∞) := by exact_mod_cast hA.card_pos
  rw [Auxiliary57.seedSpatialMoment_zero_eq_exterior L s t A hA]
  apply ENNReal.mul_pos
  · exact (ENNReal.div_pos (zero_lt_one.trans_le (one_le_susceptibility L s)).ne'
      (ENNReal.mul_ne_top (susceptibility_lt_top ht).ne (ENNReal.natCast_ne_top _))).ne'
  · exact (hcard.trans_le le_self_add).ne'

private theorem weighted_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : Ω → ℝ≥0∞} {f : Ω → ℝ} (hm : Measurable m) (hf : Measurable f)
    (hm_fin : (∫⁻ q, m q ∂μ) ≠ ⊤) (B : ℝ) (hB : ∀ q, |f q| ≤ B) :
    let V := ∫⁻ q, m q * ENNReal.ofReal (f q ^ 2) ∂μ
    V < ⊤ ∧ (∫ q, (m q).toReal * f q ∂μ) ^ 2 ≤
      (∫⁻ q, m q ∂μ).toReal * V.toReal := by
  let g (q : Ω) := ENNReal.ofReal |f q|
  have hg : Measurable g := hf.abs.ennreal_ofReal
  have hg_sq (q : Ω) : g q ^ 2 = ENNReal.ofReal (f q ^ 2) := by
    change (ENNReal.ofReal |f q|) ^ 2 = _
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  let M := ∫⁻ q, m q ∂μ
  let V := ∫⁻ q, m q * ENNReal.ofReal (f q ^ 2) ∂μ
  have hV : V < ⊤ := by
    calc
      _ ≤ ∫⁻ q, ENNReal.ofReal (B ^ 2) * m q ∂μ := by
        apply lintegral_mono
        intro q
        change m q * ENNReal.ofReal (f q ^ 2) ≤ ENNReal.ofReal (B ^ 2) * m q
        rw [mul_comm (ENNReal.ofReal (B ^ 2))]
        exact mul_le_mul_right
          (ENNReal.ofReal_le_ofReal (sq_le_sq.mpr ((hB q).trans (le_abs_self B)))) _
      _ = ENNReal.ofReal (B ^ 2) * M := lintegral_const_mul _ hm
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm_fin.lt_top
  have hcs := Auxiliary214.cs_two (μ.withDensity m) (f := fun _ => 1) (g := g)
    aemeasurable_const hg.aemeasurable
  simp only [one_mul, one_pow] at hcs
  rw [lintegral_withDensity_eq_lintegral_mul μ hm measurable_const,
    lintegral_withDensity_eq_lintegral_mul μ hm hg,
    lintegral_withDensity_eq_lintegral_mul μ hm (hg.pow_const 2)] at hcs
  simp only [Pi.mul_apply, mul_one, hg_sq] at hcs
  have hnorm : ENNReal.ofReal |∫ q, (m q).toReal * f q ∂μ| ≤
      ∫⁻ q, m q * g q ∂μ := by
    rw [← Real.norm_eq_abs, ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr_ae ?_)
    filter_upwards [ae_lt_top hm hm_fin] with q hq
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hq.ne]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hm_fin hV.ne)
    ((pow_le_pow_left₀ bot_le hnorm 2).trans hcs)
  refine ⟨hV, ?_⟩
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (abs_nonneg _), sq_abs, ENNReal.toReal_mul] at h

private theorem transport_cs {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L t)
    {A : Finset Site} (hA : A.Nonempty) :
    let err := finLift (fun C => attachRate L t 1 C - 1)
    let f := finLift (fun C => ENNReal.ofReal ((attachRate L t 1 C - 1) ^ 2))
    let P := (chiReal L s / (chiReal L t * A.card)) •
      ∫ q, (Auxiliary52.mass (Auxiliary52.later A q)).toReal • err (Auxiliary52.later A q) ∂Auxiliary52.seedLaw L s t
    Auxiliary52.posOp L s t f A < ⊤ ∧
      P ^ 2 ≤ (seedSpatialMoment L s t 0 A).toReal * (Auxiliary52.posOp L s t f A).toReal := by
  let p := susceptibility L s / (susceptibility L t * (A.card : ℝ≥0∞))
  let m := fun q => Auxiliary52.mass (Auxiliary52.later A q)
  let err := finLift (fun C => attachRate L t 1 C - 1)
  let f := finLift (fun C => ENNReal.ofReal ((attachRate L t 1 C - 1) ^ 2))
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hp : p ≠ 0 := (ENNReal.div_pos (zero_lt_one.trans_le (one_le_susceptibility L s)).ne'
    (ENNReal.mul_ne_top (susceptibility_lt_top ht).ne (ENNReal.natCast_ne_top _))).ne'
  have hmass : seedSpatialMoment L s t 0 A = p * ∫⁻ q, m q ∂Auxiliary52.seedLaw L s t := by
    rw [← Auxiliary52.posOp_one L s t hA]
    simp only [Auxiliary52.posOp, Pi.one_apply, mul_one, p, m]
  have hm_fin : (∫⁻ q, m q ∂Auxiliary52.seedLaw L s t) ≠ ⊤ := by
    have hD := (Auxiliary64.seed_zero_lt_top hL hst ht hA).ne
    intro h
    rw [hmass, h, ENNReal.mul_top hp] at hD
    exact hD rfl
  have hp_fin : p ≠ ⊤ := ENNReal.div_ne_top (susceptibility_lt_top hs).ne
    (mul_ne_zero (zero_lt_one.trans_le (one_le_susceptibility L t)).ne'
      (by exact_mod_cast hA.card_pos.ne'))
  have herr (C : Set Site) : |err C| ≤ (flowG L t)⁻¹ + 1 := by
    by_cases hC : C.Finite
    · rw [← hC.coe_toFinset]
      change |finLift (fun C => attachRate L t 1 C - 1) ↑hC.toFinset| ≤ _
      rw [finLift_coe]
      have h := Auxiliary49.finLift_attachRate_one_bounds hL ht hG C
      rw [← hC.coe_toFinset, finLift_coe] at h
      exact abs_le.mpr ⟨by linarith [inv_nonneg.mpr hG.le], by linarith⟩
    · simpa [err, finLift, hC] using (show 0 ≤ (flowG L t)⁻¹ + 1 by positivity)
  obtain ⟨hV, hcs⟩ := weighted_integral_sq
    (μ := Auxiliary52.seedLaw L s t) (f := fun q => err (Auxiliary52.later A q))
    (Bridge.measurable_coe_encard.comp (measurable_later A))
    ((Auxiliary52.meas_finLift _).comp (measurable_later A)) hm_fin _ (fun q => herr (Auxiliary52.later A q))
  have hf (C : Set Site) : ENNReal.ofReal (err C ^ 2) = f C := by
    by_cases h : C.Finite <;> simp [err, f, finLift, h]
  simp only [hf] at hV hcs
  change p * (∫⁻ q, m q * f (Auxiliary52.later A q) ∂Auxiliary52.seedLaw L s t) < ⊤ ∧ _
  refine ⟨ENNReal.mul_lt_top hp_fin.lt_top hV, ?_⟩
  rw [hmass]
  change ((chiReal L s / (chiReal L t * A.card)) *
    ∫ q, (m q).toReal * err (Auxiliary52.later A q) ∂Auxiliary52.seedLaw L s t) ^ 2 ≤
    (p * (∫⁻ q, m q ∂Auxiliary52.seedLaw L s t)).toReal *
    (p * (∫⁻ q, m q * f (Auxiliary52.later A q) ∂Auxiliary52.seedLaw L s t)).toReal
  have hp_real : p.toReal = chiReal L s / (chiReal L t * A.card) := by
    simp [p, ENNReal.toReal_div, ENNReal.toReal_mul, chiReal_coe]
  rw [← hp_real, mul_pow, ENNReal.toReal_mul, ENNReal.toReal_mul, mul_mul_mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)

/-- Integrate a finite Euclidean norm bound by testing the curve in its final direction. -/
private theorem finite_curve_sq {ι : Type*} (S : Finset ι) {a b : ℝ} (hab : a ≤ b)
    (v v' : ℝ → ι → ℝ) (j : ℝ → ℝ)
    (hstart : ∀ i ∈ S, v a i = 0)
    (hderiv : ∀ x ∈ Icc a b, ∀ i ∈ S,
      HasDerivWithinAt (fun y => v y i) (v' x i) (Ici a) x)
    (hj : IntervalIntegrable j volume a b)
    (hj₀ : ∀ x ∈ Icc a b, 0 ≤ j x)
    (hbound : ∀ x ∈ Icc a b, ∑ i ∈ S, v' x i ^ 2 ≤ j x ^ 2) :
    ∑ i ∈ S, v b i ^ 2 ≤ (∫ x in a..b, j x) ^ 2 := by
  let N := ∑ i ∈ S, v b i ^ 2
  let g (x : ℝ) := ∑ i ∈ S, v b i * v x i
  let g' (x : ℝ) := ∑ i ∈ S, v b i * v' x i
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivWithinAt g (g' x) (Ici a) x :=
    HasDerivWithinAt.fun_sum fun i hi => (hderiv x hx i hi).const_mul _
  have hcont : ContinuousOn g (Icc a b) := fun x hx =>
    (hd x hx).continuousWithinAt.mono (fun _ hy => hy.1)
  have hcomparison : g b - g a ≤ ∫ x in a..b, Real.sqrt N * j x := by
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico hab hcont
    · exact fun x hx => (hd x ⟨hx.1, hx.2.le⟩).mono (fun _ hy => hx.1.trans hy.le)
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hj.const_mul _)
    · intro x hx
      have hx' : x ∈ Icc a b := ⟨hx.1, hx.2.le⟩
      calc
        _ ≤ Real.sqrt N * Real.sqrt (∑ i ∈ S, v' x i ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt S (v b) (v' x)
        _ ≤ Real.sqrt N * j x := by
          rw [← Real.sqrt_sq (hj₀ x hx')]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hbound x hx')) (Real.sqrt_nonneg _)
  have hga : g a = 0 := by
    simp [g, Finset.sum_congr rfl (fun i hi => show v b i * v a i = 0 by rw [hstart i hi, mul_zero])]
  have hgb : g b = N := by simp only [g, N, pow_two]
  rw [hgb, hga, sub_zero, intervalIntegral.integral_const_mul] at hcomparison
  change N ≤ _
  by_cases hzero : N = 0
  · rw [hzero]
    positivity
  · have hsqrt := Real.sqrt_pos.2 (lt_of_le_of_ne hN (Ne.symm hzero))
    have hsq := Real.sq_sqrt hN
    have h := (mul_le_mul_iff_of_pos_left hsqrt).mp (show Real.sqrt N * Real.sqrt N ≤
        Real.sqrt N * (∫ x in a..b, j x) by rwa [← pow_two, hsq])
    simpa only [hsq] using pow_le_pow_left₀ hsqrt.le h 2

private theorem square_root_bound {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hG : ∀ b : ℝ≥0, s ≤ b → b ≤ t → 0 < flowG L b)
    (hη : ∀ b : ℝ≥0, s ≤ b → b ≤ t → eta1 L b < ⊤)
    (hpres : ∀ b : ℝ≥0, s ≤ b → b ≤ t →
      let f := finLift (fun A => ENNReal.ofReal ((attachRate L b 1 A - 1) ^ 2))
      volumeBiased L s (finLift (Auxiliary52.posOp L s b f)) = eta1 L b)
    (hstart : ∀ A : Finset Site, A.Nonempty → (seedSpatialMoment L s s 0 A).toReal = 1)
    (hder : ∀ b : ℝ≥0, s ≤ b → b ≤ t → ∀ A : Finset Site, A.Nonempty →
      let err := finLift (fun C => attachRate L b 1 C - 1)
      let P := (chiReal L s / (chiReal L b * A.card)) •
        ∫ q, (Auxiliary52.mass (Auxiliary52.later A q)).toReal • err (Auxiliary52.later A q) ∂Auxiliary52.seedLaw L s b
      HasDerivWithinAt (fun x : ℝ => (seedSpatialMoment L s x.toNNReal 0 A).toReal)
        (flowG L b * chiReal L b * P) (Ici (s : ℝ)) (b : ℝ))
    (J : ℝ → ℝ)
    (hJ : J = fun x => Real.sqrt (eta1 L x.toNNReal).toReal * (flowG L x * chiReal L x))
    (hJint : IntervalIntegrable J volume (s : ℝ) (t : ℝ)) :
    (volumeBiased L s (finLift fun A => ENNReal.ofReal
      ((Real.sqrt (seedSpatialMoment L s t 0 A).toReal - 1) ^ 2))) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((1 / 2) * ∫ x in (s : ℝ)..(t : ℝ), J x) := by
  let w := Auxiliary214.wt L s
  let a (A : Finset Site) := Real.sqrt (w A).toReal
  let d (x : ℝ) (A : Finset Site) := (seedSpatialMoment L s x.toNNReal 0 A).toReal
  let k (x : ℝ) := flowG L x * chiReal L x
  let j (x : ℝ) := (1 / 2) * J x
  let v (x : ℝ) (A : Finset Site) := a A * (Real.sqrt (d x A) - 1)
  let err (b : ℝ≥0) := finLift (fun C => attachRate L b 1 C - 1)
  let f (b : ℝ≥0) := finLift (fun C => ENNReal.ofReal ((attachRate L b 1 C - 1) ^ 2))
  let P (b : ℝ≥0) (A : Finset Site) := (chiReal L s / (chiReal L b * A.card)) •
    ∫ q, (Auxiliary52.mass (Auxiliary52.later A q)).toReal • err b (Auxiliary52.later A q) ∂Auxiliary52.seedLaw L s b
  let v' (x : ℝ) (A : Finset Site) :=
    a A * (k x * P x.toNNReal A / (2 * Real.sqrt (d x A)))
  have sub {b : ℝ≥0} (hbt : b ≤ t) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
  have hw_sum : ∑' A : Finset Site, w A = 1 := by
    have h := Auxiliary214.volumeBiased_eq_tsum (sub hst) (fun _ => 1)
    simp only [mul_one] at h
    rw [← h, volumeBiased]
    simp only [mul_one]
    exact ENNReal.div_self (zero_lt_one.trans_le (one_le_susceptibility L s)).ne'
      (susceptibility_lt_top (sub hst)).ne
  have hw (A : Finset Site) : w A ≠ ⊤ := by
    have h : w A ≤ ∑' B : Finset Site, w B := le_tsum w A
    rw [hw_sum] at h
    exact (h.trans_lt ENNReal.one_lt_top).ne
  have hw_empty : w ∅ = 0 := by
    let F : Set Site → ℝ≥0∞ := fun C => if C = ∅ then 1 else 0
    have hne (q : Bond → Bool) : cluster q (0 : Site) ≠ ∅ :=
      fun h => (h ▸ mem_cluster_self q (0 : Site) : (0 : Site) ∈ (∅ : Set Site)).elim
    have hzero : volumeBiased L s F = 0 := by simp [volumeBiased, F, hne]
    have h := Auxiliary214.volumeBiased_eq_tsum (sub hst) F
    have hle : w ∅ ≤ ∑' A : Finset Site, w A * F (A : Set Site) := by
      calc
        _ = w ∅ * F (∅ : Finset Site) := by simp [F]
        _ ≤ _ := le_tsum (fun A : Finset Site => w A * F (A : Set Site)) ∅
    rw [← h, hzero] at hle
    exact le_antisymm hle bot_le
  have hWt (S : Finset (Finset Site)) (hS : ∀ A ∈ S, A.Nonempty)
      {b : ℝ≥0} (hsb : s ≤ b) (hbt : b ≤ t) :
      ∑ A ∈ S, (w A).toReal * (Auxiliary52.posOp L s b (f b) A).toReal ≤ (eta1 L b).toReal := by
    have hsum : ∑ A ∈ S, w A * Auxiliary52.posOp L s b (f b) A ≤ eta1 L b := by
      rw [← hpres b hsb hbt, Auxiliary214.volumeBiased_eq_tsum (sub hst)]
      simp only [finLift_coe]
      exact sum_le_tsum S
    have h := ENNReal.toReal_mono (hη b hsb hbt).ne hsum
    rw [ENNReal.toReal_sum (fun A hA =>
      ENNReal.mul_ne_top (hw A) (transport_cs hL hsb (sub hbt) (hG b hsb hbt) (hS A hA)).1.ne)] at h
    simpa only [ENNReal.toReal_mul] using h
  have hj₀ (x : ℝ) (hx : x ∈ Icc (s : ℝ) (t : ℝ)) : 0 ≤ j x := by
    have hsub : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using ht)
    have hG₀ := flowG_nonneg hsub
    have hχ := (chiReal_pos hsub).le
    change 0 ≤ (1 / 2 : ℝ) * J x
    rw [hJ]
    positivity
  have hfin (S : Finset (Finset Site)) (hS : ∀ A ∈ S, A.Nonempty) :
      ∑ A ∈ S, v t A ^ 2 ≤ (∫ x in (s : ℝ)..(t : ℝ), j x) ^ 2 := by
    apply finite_curve_sq S (show (s : ℝ) ≤ t from hst) v v' j
    · intro A hA
      simp [v, d, hstart A (hS A hA)]
    · intro x hx A hA
      let b : ℝ≥0 := ⟨x, s.coe_nonneg.trans hx.1⟩
      have hsb : s ≤ b := hx.1
      have hbt : b ≤ t := hx.2
      have hpos := ENNReal.toReal_pos (seed_zero_pos (sub hbt) (hS A hA)).ne'
        (Auxiliary64.seed_zero_lt_top hL hsb (sub hbt) (hS A hA)).ne
      have h := ((hder b hsb hbt A (hS A hA)).sqrt
        (by simpa only [Real.toNNReal_coe] using hpos.ne')).sub_const 1
      change HasDerivWithinAt (fun y => v y A) (v' (b : ℝ) A) (Ici (s : ℝ)) (b : ℝ)
      simpa only [v, v', d, k, P, err, Real.toNNReal_coe] using h.const_mul (a A)
    · exact hJint.const_mul _
    · exact hj₀
    · intro x hx
      let b : ℝ≥0 := ⟨x, s.coe_nonneg.trans hx.1⟩
      have hsb : s ≤ b := hx.1
      have hbt : b ≤ t := hx.2
      change ∑ A ∈ S, v' (b : ℝ) A ^ 2 ≤ j (b : ℝ) ^ 2
      calc
        _ ≤ ∑ A ∈ S, (k b ^ 2 / 4) * ((w A).toReal * (Auxiliary52.posOp L s b (f b) A).toReal) := by
          apply Finset.sum_le_sum
          intro A hA
          have ha : a A ^ 2 = (w A).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
          have hpos : 0 < d b A := by
            simpa only [d, Real.toNNReal_coe] using
              (ENNReal.toReal_pos (seed_zero_pos (sub hbt) (hS A hA)).ne'
                (Auxiliary64.seed_zero_lt_top hL hsb (sub hbt) (hS A hA)).ne)
          have hcs : P b A ^ 2 ≤ d b A * (Auxiliary52.posOp L s b (f b) A).toReal := by
            simpa only [d, Real.toNNReal_coe] using
              (transport_cs hL hsb (sub hbt) (hG b hsb hbt) (hS A hA)).2
          have hbnd : (k b * P b A / (2 * Real.sqrt (d b A))) ^ 2 ≤
              k b ^ 2 / 4 * (Auxiliary52.posOp L s b (f b) A).toReal := by
            simp only [div_pow, mul_pow, Real.sq_sqrt hpos.le]
            rw [div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ 2 * d b A)]
            calc
              _ ≤ k b ^ 2 * (d b A * (Auxiliary52.posOp L s b (f b) A).toReal) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
              _ = _ := by ring
          simp only [v', Real.toNNReal_coe]
          rw [mul_pow, ha]
          exact (mul_le_mul_of_nonneg_left hbnd ENNReal.toReal_nonneg).trans_eq (by ring)
        _ ≤ k b ^ 2 / 4 * (eta1 L b).toReal := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hWt S hS hsb hbt) (by positivity)
        _ = j b ^ 2 := by
          simp only [j, hJ, k, Real.toNNReal_coe, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
          ring
  have hj_nonneg := intervalIntegral.integral_nonneg (μ := volume)
    (show (s : ℝ) ≤ t from hst) hj₀
  have htotal : (∑' A : Finset Site, w A * ENNReal.ofReal
      ((Real.sqrt (d t A) - 1) ^ 2)) ≤ ENNReal.ofReal ((∫ x in (s : ℝ)..(t : ℝ), j x) ^ 2) := by
    rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro S
    have hfilter (A : Finset Site) (hA : ¬ A.Nonempty) :
        w A * ENNReal.ofReal ((Real.sqrt (d t A) - 1) ^ 2) = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      rw [hw_empty, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not S Finset.Nonempty, Finset.sum_eq_zero
      (fun A hA => hfilter A (Finset.mem_filter.mp hA).2), add_zero]
    have h := ENNReal.ofReal_le_ofReal
      (hfin (S.filter Finset.Nonempty) fun _ hA => (Finset.mem_filter.mp hA).2)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h
    have hterm (A : Finset Site) :
        ENNReal.ofReal (v t A ^ 2) = w A * ENNReal.ofReal ((Real.sqrt (d t A) - 1) ^ 2) := by
      change ENNReal.ofReal ((Real.sqrt (w A).toReal * (Real.sqrt (d t A) - 1)) ^ 2) = _
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hw A)]
    simpa only [hterm] using h
  rw [Auxiliary214.volumeBiased_eq_tsum (sub hst)]
  simp only [finLift_coe]
  have h := ENNReal.rpow_le_rpow htotal (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hj_nonneg, intervalIntegral.integral_const_mul] at h
  simpa only [d, Real.toNNReal_coe, j] using h

/-- The paper integrates in log-susceptibility time. The integral is pulled back to intensity with
the Jacobian `G χ`, retaining the full available history. -/
theorem future_volume_square_root_transport_of_inputs
    (h_future_volume_transport : ∀
    (κ : ℝ) (_hκ : κ < 1),
    ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
      let Site := Fin 6 → ℤ
      let seedLaw := fun (b c : ℝ≥0) =>
        (percolationMeasure L c).prod (percolationMeasure L (c - b))
      let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
      let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
        susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
          ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
      let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
        (chiReal L b / (chiReal L c * A.card)) •
          ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
      let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
        (chiReal L b / (chiReal L c * A.card)) •
          ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
      let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
      (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
      (∀ f : Set Site → ℝ≥0∞, Measurable f →
        (∀ A : Finset Site, A.Nonempty →
          Ppos βs βt 0 A = 0 ∧
          (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
          ∀ g : Set Site → ℝ≥0∞, Measurable g →
            Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
        (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
          Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
        volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
      (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
        Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
        (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
          ∫ q, f q.1 ∂rootedLaw L βt) ∧
      (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
        MemLp (fun q => f q.1) p (rootedLaw L βt) →
        (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
          Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
            (seedLaw βs βt)) ∧
        eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
          Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)) ∧
      (∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
        let X := fourierMark θ
        let J := fun b : ℝ =>
          (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
            Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
        (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
          Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
            (seedLaw βs b)) ∧
        IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
        Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
          ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
      ((∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
        Dinf ≤ ENNReal.ofReal (C / flowG L βs) ∧
        (let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
        ∀ A : Finset Site, A.Nonempty →
          Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
            (seedLaw βs βt) ∧
          HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
            (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
          let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
          IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
          D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
        (let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
        let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
        IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
        eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
        eLpNorm e 2 (rootedLaw L βs) ≤
          ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))))
    (h_stopped_scale_window : ∀
    (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
        let integrand (b : ℝ) :=
          Real.sqrt (eta1 L b.toNNReal).toReal * (flowG L b * chiReal L b)
        let D := seedSpatialMoment L βs βt 0
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → D A < ⊤) ∧
        IntervalIntegrable integrand volume (βs : ℝ) (βt : ℝ) ∧
        (volumeBiased L βs (finLift fun A => ENNReal.ofReal ((Real.sqrt (D A).toReal - 1) ^ 2))) ^
            (1 / 2 : ℝ) ≤
          ENNReal.ofReal ((1 / 2) * ∫ b in (βs : ℝ)..(βt : ℝ), integrand b) := by
  classical
  obtain ⟨_, _, Ct, hCt, _, _, _, _, Lw, hw⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Ls, hLs⟩ := eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (16 * Ct + 1))
  obtain ⟨_, _, hvol⟩ := h_future_volume_transport (1 / 2) (by norm_num)
  refine ⟨max 1 (max Ls Lw), ?_⟩
  intro L hL T hist s t hst ht hsTime htTime
  have hL1 : 1 ≤ L := by omega
  have hlarge : 8 * Ct < entryS0 L / 2 := by
    have hlog := hLs L (by omega)
    rw [entryS0_eq]
    nlinarith [sq_nonneg (Real.log (rangeCount L)), hCt]
  have sub {b : ℝ≥0} (hbt : b ≤ t) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
  have hhistory (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) :
      entryS0 L / 2 ≤ flowTime L b ∧ flowTime L b ≤ T :=
    ⟨hsTime.trans (time_mono hsb (sub hbt)), (time_mono hbt ht).trans htTime⟩
  have hpB (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) :=
    hist.1.2.2.2 (b : ℝ) b.coe_nonneg (by simpa using sub hbt)
      (hhistory b hsb hbt).1 (hhistory b hsb hbt).2
  have hwindow := (hw L (by omega) T hist).2.2
  have hLambda (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) :
      0 < flowLambda L b ∧ flowLambda L b ≤ 1 / 8 := by
    have h := hhistory b hsb hbt
    have win := hwindow b (sub hbt) h.1 h.2
    have hpos := flowLambda_pos hL1 (by linarith [win.1] : 0 < (b : ℝ))
      (by simpa using sub hbt)
    refine ⟨hpos, ?_⟩
    have hprod := (le_div_iff₀ hpos).mp win.2.2.1
    have hlt := mul_lt_mul_of_pos_right (hlarge.trans_le h.1) hpos
    nlinarith [hCt]
  have hslope (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) : |gRate L b| ≤ 1 / 2 := by
    obtain ⟨hpos, hsmall⟩ := hLambda b hsb hbt
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hpB b hsb hbt).1
    have hglo := (le_div_iff₀ hpos).mp (show -4 ≤ gRate L b / flowLambda L b by linarith)
    have hghi := (div_le_iff₀ hpos).mp (show gRate L b / flowLambda L b ≤ 4 by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hG (b : ℝ≥0) (_hsb : s ≤ b) (hbt : b ≤ t) : 0 < flowG L b :=
    Auxiliary49.flowG_pos_of_mean_one (sub hbt) (Auxiliary415.hmean_of hL1 (sub hbt))
  have hη (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) : eta1 L b < ⊤ := by
    have hp := (hpB b hsb hbt).2.2.2.1
    rw [Real.toNNReal_coe] at hp
    exact lt_of_le_of_lt ((le_self_add.trans le_self_add).trans hp) ENNReal.ofReal_lt_top
  have htransport (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) := hvol L hL1 s b hsb (sub hbt)
  have hlocal (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) :=
    (htransport b hsb hbt).2.2.2.2.2 (fun u hsu hub => hslope u hsu (hub.trans hbt))
  dsimp only
  let J (x : ℝ) := Real.sqrt (eta1 L x.toNNReal).toReal * (flowG L x * chiReal L x)
  have hJint : IntervalIntegrable J volume (s : ℝ) (t : ℝ) := by
    simpa only [J, mul_comm (Real.sqrt _)] using (hlocal t hst le_rfl).2.2.1
  refine ⟨fun A hA => Auxiliary64.seed_zero_lt_top hL1 hst ht hA, hJint, ?_⟩
  apply square_root_bound hL1 hst ht hG hη _ _ _ J rfl hJint
  · intro b hsb hbt
    let f := finLift (fun A => ENNReal.ofReal ((attachRate L b 1 A - 1) ^ 2))
    change volumeBiased L s (finLift (Auxiliary52.posOp L s b f)) = eta1 L b
    rw [eta1, Auxiliary415.hmean_of hL1 (sub hbt)]
    exact ((htransport b hsb hbt).2.1 f (Auxiliary52.meas_finLift _)).2.2
  · intro A hA
    have h := ((hlocal s le_rfl hst).2.1 A hA).2.2.2
    rw [intervalIntegral.integral_same, sub_eq_zero] at h
    exact h
  · intro b hsb hbt A hA
    exact ((hlocal b hsb hbt).2.1 A hA).2.1

end Z6

end
