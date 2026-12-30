module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.AlternatingVolumeBlockHilbertSchmidt
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux3
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.CappedCycleExcludedEvenShapesAux
import Z6.Proofs.CappedCycleExcludedEvenShapesAltAux
import all Z6.Proofs.PolynomialAttachmentOnInitialHistory
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux

/-! # Marked cycle trace and volume truncation from finite moments -/

public section

open MeasureTheory UnitAddTorus Classical
open scoped ENNReal NNReal BigOperators Pointwise Topology

namespace Z6.Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory.Trace

private abbrev momentOrder : ℕ := 16 * (2 + 28800) + 1

private theorem normalized_moment {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (Cmom : ℕ → ℝ)
    (h : ∀ k, 1 ≤ k → k ≤ momentOrder →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom k)
    (k : ℕ) (hk : k + 1 ≤ momentOrder) :
    volumeBiased L β (Auxiliary1207.V L β k) ≤
      ENNReal.ofReal (1 + ∑ n ∈ Finset.Icc 1 momentOrder, |Cmom n|) := by
  let C := 1 + ∑ n ∈ Finset.Icc 1 momentOrder, |Cmom n|
  have hc : Cmom (k+1) ≤ C :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun n => |Cmom n|)
      (fun n _ => abs_nonneg (Cmom n)) (Finset.mem_Icc.mpr ⟨by omega, hk⟩)).trans
      (le_add_of_nonneg_left zero_le_one))
  have he : Auxiliary1207.V L β k = fun A => ENNReal.ofReal (normalizedVolume L β A) ^ k := by
    funext A
    exact ENNReal.ofReal_pow (Auxiliary1207.vol_nn L β A) k
  rw [he]
  apply Auxiliary140.normalize_moment hb k C (by unfold C; positivity)
  rw [← ENNReal.ofReal_toReal (volumeMoment_lt_top hb (k+1)).ne]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  apply (div_le_iff₀ (mul_pos (Auxiliary214.chiReal_pos' hb) (pow_pos (Auxiliary214.zetaReal_pos' hb) _))).mp
  simpa using (h (k+1) (by omega) hk).trans hc

open Auxiliary170 Auxiliary1207 in
private theorem fixed_volume {m L : ℕ} [NeZero m] {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hβ : (1/2 : ℝ) ≤ β)
    (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) (ht : ∀ i n, t i n ≤ 1)
    (hdeg : ∀ i, a i ≤ 2 + 28800 ∧ b i ≤ 2 + 28800)
    {C : ℝ} (hC : 0 < C) (hη : eta1 L β ≤ 1)
    (hvol : ∀ k, k+1 ≤ momentOrder → volumeBiased L β (V L β k) ≤ ENNReal.ofReal C) :
    (∀ i A B, Summable (Auxiliary170.term L β 0 (b i) (t i) A B)) ∧
      Summable (word L β a b t 0) ∧
      volumeMass L β a b t < ⊤ ∧
      alternatingCycleMeasure L β m (degrees a b) (fun i n => t (half i) n) =
        (volumeMass L β a b t).toReal ∧
      ((volumeMass L β a b t).toReal : ℂ) =
        (∫ θ, ∑' A, word L β a b t θ A ∂nuMeasure L β) / (continuumC4 : ℂ) ∧
      ∀ θ i, energy L β (kernel L β (a i) (b i) (t i) θ) ≤
        ENNReal.ofReal ((C * (4 + 2*C)) * flowG L β ^ (-(3 : ℤ))) := by
  have hg := Auxiliary243.flowG_pos hL hb
  have hunit : volumeBiased L β (fun _ => 1) = 1 := by
    rw [Auxiliary1208.volume_sum hb]
    simpa only [mul_one] using Auxiliary1208.prob_total hb
  let R (i : Fin m) (A : Shape) := attachmentRow L β
    (fun _ E => ENNReal.ofReal (normalizedVolume L β E ^ b i)) A.val
  let r (i : Fin m) (A : Shape) := ENNReal.ofReal (normalizedVolume L β A.val ^ a i) *
    ENNReal.ofReal (flowG L β)⁻¹ * R i A
  have hsq (i : Fin m) := scale hg hC (hvol 0 (by decide))
    (row_average hL hb (a i) (b i))
    (pair_bound hL hb hη (a i) (b i) hC
      (hvol _ (by have := (hdeg i).1; unfold momentOrder; omega))
      (hvol _ (by have := (hdeg i).2; unfold momentOrder; omega)))
  have hrow (i : Fin m) : (∑' A, Auxiliary170.prob L β A * (r i A)^2) < ⊤ := by
    have heq (A : Shape) : Auxiliary170.prob L β A * (r i A)^2 =
        ENNReal.ofReal (flowG L β ^ (-(2 : ℤ))) *
          (Auxiliary170.prob L β A * ENNReal.ofReal (normalizedVolume L β A.val ^ (2 * a i)) * R i A ^ 2) := by
      simp only [r, mul_pow, zpow_neg]
      change _ = ENNReal.ofReal ((flowG L β ^ (2 : ℕ))⁻¹) * _
      rw [← inv_pow, mul_comm 2 (a i), pow_mul,
        ENNReal.ofReal_pow (pow_nonneg (vol_nn L β _) _),
        ENNReal.ofReal_pow (inv_nonneg.mpr hg.le)]
      ring
    simp_rw [heq, ENNReal.tsum_mul_left]
    have hh := (hsq i).1.trans_lt ((hsq i).2.trans_lt ENNReal.ofReal_lt_top)
    have hzero : volumeBiased L β (V L β 0) = 1 := by
      change volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 0)) = 1
      simpa only [pow_zero, ENNReal.ofReal_one] using hunit
    simpa only [hzero, mul_one, R, Auxiliary1207.R, V, Auxiliary1207.prob, Auxiliary170.prob] using hh
  have ht' (θ : UnitAddTorus (Fin 6)) (i : Fin m) :=
    block_bound hL hb θ (b i) (t i) (ht i)
  have hblock (θ : UnitAddTorus (Fin 6)) (i : Fin m) (A B : Shape) :
      ‖∑' z, Auxiliary170.term L β θ (b i) (t i) A B z‖ₑ ≤ ENNReal.ofReal (flowG L β)⁻¹ * R i A := by
    apply le_trans _ (ht' θ i A B).2.2
    simp only [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (ht' θ i A B).2.1
  have hbound (θ : UnitAddTorus (Fin 6)) (i : Fin m) (A B : Shape) :
      ‖kernel L β (a i) (b i) (t i) θ A B‖ₑ ≤ r i A := by
    rw [show kernel L β (a i) (b i) (t i) θ A B = _ from rfl, eNorm_mul, norm_volume]
    dsimp only [r]
    rw [mul_assoc]
    exact mul_le_mul_right (hblock θ i A B) _
  have hcont (i : Fin m) (A B : Shape) :
      Continuous fun θ => kernel L β (a i) (b i) (t i) θ A B := by
    apply continuous_const.mul
    let v (z : Auxiliary170.Site) := markedContactKernel L β
      (fun η E x y => finLift (fun A => (normalizedVolume L β A : ℂ) ^ b i) E *
        (t i (pivotalDist η x y) : ℂ)) A.val (z +ᵥ B.val) /
        ((flowG L β ^ 2 * chiReal L β * A.val.card * B.val.card : ℝ) : ℂ)
    have he (θ : UnitAddTorus (Fin 6)) :
        (fun z => mFourier z θ * v z) = Auxiliary170.term L β θ (b i) (t i) A B := by
      funext z
      exact (mul_div_assoc _ _ _).symm
    have hs : Summable (fun z => mFourier z 0 * v z) := (he 0).symm ▸ (ht' 0 i A B).1
    simpa only [he] using continuous_block v hs
  have hs₀ (i : Fin m) (A B : Shape) : Summable (Auxiliary170.term L β 0 (b i) (t i) A B) :=
    (ht' 0 i A B).1
  have hprob : ∑' A, Auxiliary170.prob L β A = 1 := Auxiliary1208.prob_total hb
  have hword := continuous_cycle_word hprob hcont r hrow hbound
  obtain ⟨hfin, hord, htrace⟩ := fixed_trace hL hb hβ a b t ht hs₀ (hword.1 0)
  refine ⟨hs₀, hword.1 0, hfin, hord, htrace, ?_⟩
  intro θ i
  have hh := hilbert hL hb (a i) (b i) 0
    (fun A B => ∑' z, Auxiliary170.term L β θ (b i) (t i) A B z) (hblock θ i)
  have hh' := hh.trans ((hsq i).1.trans (hsq i).2)
  simpa only [energy, kernel, pow_zero, mul_one, R, V, Auxiliary170.prob, Auxiliary1207.prob] using hh'

open Auxiliary170 in
private theorem uniform_mass {m L : ℕ} [NeZero m] {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (a b : Fin m → ℕ)
    (t : Fin m → ℕ → ℝ≥0) (i k : Fin m) (hik : i ≠ k)
    (hi : a i = 0 ∧ b i = 0 ∧ ∀ n, t i n = 1)
    (hk : a k = 0 ∧ b k = 0 ∧ ∀ n, t k n = 1)
    {c C H : ℝ} (hc : 0 < c) (hG : c ≤ flowG L β) (hC : 0 < C) (hH : 0 < H)
    (hhs : (∫⁻ θ, bareEnergy L β θ ∂nuMeasure L β) ≤
      ENNReal.ofReal (H * flowG L β ^ (-(4 : ℤ))))
    (hB : ∀ θ l, energy L β (kernel L β (a l) (b l) (t l) θ) ≤
      ENNReal.ofReal (C * flowG L β ^ (-(3 : ℤ))))
    (hf : volumeMass L β a b t < ⊤)
    (hid : ((volumeMass L β a b t).toReal : ℂ) =
      (∫ θ, ∑' A, word L β a b t θ A ∂nuMeasure L β) / (continuumC4 : ℂ)) :
    volumeMass L β a b t ≤
      ENNReal.ofReal (((C * c ^ (-(3 : ℤ))) ^ (1/2 : ℝ)) ^ (m-2) *
        (H * c ^ (-(4 : ℤ))) / continuumC4) := by
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hcG (n : ℕ) : flowG L β ^ (-(n : ℤ)) ≤ c ^ (-(n : ℤ)) := by
    simp only [zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos hc n) (pow_le_pow_left₀ hc.le hG n)
  have he := two_ordinary_bound hb a b t i k hik hi hk
    (ENNReal.ofReal (C * c ^ (-(3 : ℤ)))) ENNReal.ofReal_ne_top
    (fun θ l => (hB θ l).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hcG 3) hC.le)))
  have h := (eNorm_integral_le_lintegral_eNorm _).trans
    (he.trans (mul_le_mul_right (hhs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hcG 4) hH.le))) _))
  have hc4 : ‖(continuumC4 : ℂ)‖ₑ = ENNReal.ofReal continuumC4 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h4.le]
  rw [← Auxiliary93.enorm_real _ hf.ne, hid, div_eq_mul_inv, eNorm_mul, eNorm_inv (by exact_mod_cast h4.ne'), hc4]
  apply (mul_le_mul_left h _).trans
  rw [halfPow, ENNReal.ofReal_rpow_of_pos (mul_pos hC (zpow_pos hc _)),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos h4]
  rfl

open Auxiliary170 in
private theorem uniform_volume_tail {m L : ℕ} [NeZero m] {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hβ : (1/2 : ℝ) ≤ β)
    (hd : 0 < flowLambda L β)
    (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) (ht : ∀ i n, t i n ≤ 1)
    (hdeg : ∀ i, a i ≤ 2 ∧ b i ≤ 2)
    (i k : Fin m) (hik : i ≠ k)
    (hi : a i = 0 ∧ b i = 0 ∧ ∀ n, t i n = 1)
    (hk : a k = 0 ∧ b k = 0 ∧ ∀ n, t k n = 1)
    {c C H : ℝ} (hc : 0 < c) (hG : c ≤ flowG L β)
    (hC : 0 < C) (hH : 0 < H)
    (hη : eta1 L β ≤ 1)
    (hvol : ∀ k, k+1 ≤ momentOrder → volumeBiased L β (Auxiliary1207.V L β k) ≤ ENNReal.ofReal C)
    (hhs : (∫⁻ θ, bareEnergy L β θ ∂nuMeasure L β) ≤
      ENNReal.ofReal (H * flowG L β ^ (-(4 : ℤ)))) :
    let d := degrees a b
    let U := ((((C * (4 + 2*C)) * c ^ (-(3 : ℤ))) ^ (1/2 : ℝ)) ^ (m-2) *
      (H * c ^ (-(4 : ℤ))) / continuumC4)
    massOf L β (fun l => volumeMark L β (d l)) t -
      massOf L β (cutMark L β (1 / 28800) d) t ≤
        ENNReal.ofReal (((2*m : ℕ) : ℝ) * U * flowLambda L β) := by
  intro d U
  let D := fun l => bump d 28800 l
  have hu : 0 ≤ U := by
    have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
    unfold U; positivity
  have hboost (l : Fin (2*m)) : massOf L β (fun o => volumeMark L β (D l o)) t ≤ ENNReal.ofReal U := by
    let A := D l ∘ even
    let B := D l ∘ odd
    have hdeg' (j : Fin m) : A j ≤ 2 + 28800 ∧ B j ≤ 2 + 28800 := by
      simp only [A, B, Function.comp_apply, D, bump, d, degrees_even, degrees_odd]
      split_ifs <;> have := hdeg j <;> omega
    have hg j (hj : a j = 0 ∧ b j = 0 ∧ ∀ n, t j n = 1) :
        A j = 0 ∧ B j = 0 ∧ ∀ n, t j n = 1 := by
      simp [A, B, D, bump, d, degrees_even, degrees_odd, hj]
    obtain ⟨_, _, hf, _, htr, hhs'⟩ :=
      fixed_volume hL hb hβ A B t ht hdeg' hC hη hvol
    have hh := uniform_mass hb A B t i k hik (hg i hi) (hg k hk) hc hG
      (show 0 < C * (4 + 2*C) by positivity) hH hhs hhs' hf htr
    simpa only [volumeMass, massOf, A, B, reconstruct, U] using hh
  refine (mass_tail L β hd d (1/28800) 28800 t).trans ?_
  apply (mul_le_mul_right (Finset.sum_le_sum (fun l _ => hboost l)) _).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  norm_num only [Nat.cast_ofNat, show (1/28800 : ℝ) * 28800 = 1 by norm_num, Real.rpow_one]
  rw [← ENNReal.ofReal_mul hd.le, mul_comm]

open Auxiliary170 Auxiliary1283 in
private theorem full_rows {m L : ℕ} [NeZero m] (β : ℝ≥0)
    (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) :
    pairMass L β (fun i => volumeMark L β (a i)) (fun i => volumeMark L β (b i)) t =
      volumeMass L β a b t := by
  have he : pairMark (fun i => volumeMark L β (a i)) (fun i => volumeMark L β (b i)) =
      fun i => volumeMark L β (degrees a b i) := by
    funext i
    unfold pairMark degrees
    split_ifs <;> rfl
  simp only [pairMass, he, volumeMass]

open Auxiliary170 Auxiliary1283 Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary2974.WideBallTraceWordExpansion in
private theorem trace_of_capped_rows {m L : ℕ} [NeZero m] {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hβ : (1/2 : ℝ) ≤ β)
    (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) (ht : ∀ i n, t i n ≤ 1)
    (hs : ∀ i A B, Summable (Auxiliary170.term L β 0 (b i) (t i) A B))
    (hw : Summable (Auxiliary170.word L β a b t 0))
    (fe fo : Fin m → Finset Site → ℝ≥0∞)
    (he : ∀ i A, fe i A ≤ volumeMark L β (a i) A)
    (ho : ∀ i A, fo i A ≤ volumeMark L β (b i) A)
    (hse : ∀ i A (z : Site), fe i (z +ᵥ A) = fe i A)
    (hso : ∀ i A (z : Site), fo i (z +ᵥ A) = fo i A) :
    let e := fun i A => if goodShape L β A then capped L β (a i) (fe i) A else 0
    let o := fun i => capped L β (b i) (fo i)
    ((pairMass L β e o t).toReal : ℂ) =
      (∫ θ, cappedTrace L β a b fe fo t θ ∂nuMeasure L β) / (continuumC4 : ℂ) := by
  classical
  intro e o
  have he' i A : e i A ≤ fe i A := by
    unfold e capped
    split_ifs <;> simp
  have ho' i A : o i A ≤ fo i A := by
    unfold o capped
    split_ifs <;> simp
  have heZ i A (z : Site) : e i (z +ᵥ A) = e i A := by
    simp only [e, Auxiliary1283.good_shift, capped_shift (hse i)]
  have hoZ i A (z : Site) : o i (z +ᵥ A) = o i A := capped_shift (hso i) A z
  have htr := weighted_trace_eq hL hb hβ e o t a b
    (fun i A => (he' i A).trans (he i A)) (fun i A => (ho' i A).trans (ho i A)) heZ hoZ ht hs hw
  refine htr.trans (congrArg (fun v : ℂ => v / (continuumC4 : ℂ)) (integral_congr_ae ?_))
  refine ae_of_all _ fun θ => tsum_congr fun A => ?_
  by_cases hA : ∀ i, goodShape L β (A i : Auxiliary170.Shape).val
  · have hc i (A C : Finset Site) := Auxiliary2975.AlternatingMarkedTraceProfiles.weighted_contact_eq hL hb
      (o i) (b i) (fun D => (ho' i D).trans (ho i D)) (t i) (ht i) A C
    simp only [terms, hc, tsum_div_const]
    unfold mask sandwich
    have hg (i : Fin m) : boundaryOverlapWeight L β (A i).val ≤ ENNReal.ofReal
        (flowLambda L β ^ (1/100 : ℝ)) := hA i
    simp only [e, hA, hg, and_self, ite_true]
    rfl
  · obtain ⟨i, hi⟩ := not_forall.mp hA
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e, hi])]
    unfold terms
    apply (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    unfold mask sandwich
    have hh : ¬ (boundaryOverlapWeight L β (A i).val ≤ ENNReal.ofReal
        (flowLambda L β ^ (1/100 : ℝ)) ∧ boundaryOverlapWeight L β (A (i+1)).val ≤
        ENNReal.ofReal (flowLambda L β ^ (1/100 : ℝ))) := fun h => hi h.1
    simp only [hh, ite_false, mul_zero]

open Auxiliary170 Auxiliary1283 Auxiliary2975.AlternatingMarkedTraceProfiles in
private theorem physical_comparison {m L : ℕ} [NeZero m] {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hβ : (1/2 : ℝ) ≤ β)
    (hd : 0 < flowLambda L β)
    (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) (ht : ∀ i n, t i n ≤ 1)
    (hs : ∀ i A B, Summable (Auxiliary170.term L β 0 (b i) (t i) A B))
    (hw : Summable (Auxiliary170.word L β a b t 0))
    (hfin : volumeMass L β a b t < ⊤) {B : ℝ} (hB : 0 ≤ B)
    (hcut : volumeMass L β a b t -
      massOf L β (cutMark L β (1/28800) (degrees a b)) t ≤ ENNReal.ofReal (B * flowLambda L β))
    (hbad : let e i := capped L β (a i) (volumeMark L β (a i))
      let o i := capped L β (b i) (volumeMark L β (b i))
      pairMass L β e o t - pairMass L β (fun i A => if goodShape L β A then e i A else 0) o t ≤
        ENNReal.ofReal (B * flowLambda L β ^ (1/100 : ℝ)))
    (fe fo : Fin m → Finset Site → ℝ≥0∞)
    (he : ∀ i A, fe i A ≤ volumeMark L β (a i) A)
    (ho : ∀ i A, fo i A ≤ volumeMark L β (b i) A)
    (hse : ∀ i A (z : Site), fe i (z +ᵥ A) = fe i A)
    (hso : ∀ i A (z : Site), fo i (z +ᵥ A) = fo i A) :
    pairMass L β fe fo t < ⊤ ∧
      ‖((pairMass L β fe fo t).toReal : ℂ) -
        (∫ θ, cappedTrace L β a b fe fo t θ ∂nuMeasure L β) / (continuumC4 : ℂ)‖ ≤
        B * flowLambda L β + B * flowLambda L β ^ (1/100 : ℝ) := by
  classical
  let E i := volumeMark L β (a i)
  let O i := volumeMark L β (b i)
  let M e o := pairMass L β e o t
  have hmono {e e' o o'} (he : ∀ i A, e i A ≤ e' i A) (ho : ∀ i A, o i A ≤ o' i A) :
      M e o ≤ M e' o' := by
    apply ENNReal.div_le_div_right
    rw [raw_atomic, raw_atomic]
    refine tsum_le_tsum fun A => mul_le_mul_right (Finset.prod_le_prod fun i _ => ?_) _
    simp only [pow_zero, one_mul, pairMark]
    split_ifs
    · exact ho _ _
    · exact he _ _
  have hfin' : M E O < ⊤ := (full_rows β a b t).trans_lt hfin
  have hf := (hmono he ho).trans_lt hfin'
  refine ⟨hf, ?_⟩
  let e i := capped L β (a i) (E i)
  let o i := capped L β (b i) (O i)
  let pe i (A : Finset Site) := decide (goodShape L β A ∧ (a i = 0 ∨ normalizedVolume L β A ≤ radius L β))
  let po i (A : Finset Site) := decide (b i = 0 ∨ normalizedVolume L β A ≤ radius L β)
  let ce (g : Fin m → Finset Site → ℝ≥0∞) i A := if pe i A then g i A else 0
  let co (g : Fin m → Finset Site → ℝ≥0∞) i A := if po i A then g i A else 0
  have heq g i A : ce g i A = if goodShape L β A then capped L β (a i) (g i) A else 0 := by
    simp only [ce, pe, decide_eq_true_eq, ite_and, capped, radius]
  have hoq g : co g = fun i => capped L β (b i) (g i) := by
    funext i A
    simp only [co, po, capped, decide_eq_true_eq]
  have hcut' : M E O - M e o ≤ ENNReal.ofReal (B * flowLambda L β) := by
    change pairMass L β _ _ t - pairMass L β _ _ t ≤ _
    rw [full_rows]
    have hx : pairMark e o = cutMark L β (1/28800) (degrees a b) := by
      funext i A
      simp only [pairMark, cutMark, degrees, e, o, E, O,
        show (-(1/28800) : ℝ) = -1/28800 by ring]
      split_ifs <;> rfl
    simpa only [pairMass, massOf, hx] using hcut
  have hcutLe : M e o ≤ M E O :=
    hmono (fun i A => by unfold e capped; split_ifs <;> simp)
      (fun i A => by unfold o capped; split_ifs <;> simp)
  have hgoodLe : M (ce E) (co O) ≤ M e o := by
    refine hmono (fun i A => ?_) (fun i A => by rw [hoq])
    rw [heq]
    split_ifs <;> simp [e]
  have hloss : M fe fo - M (ce fe) (co fo) ≤
      ENNReal.ofReal (B * flowLambda L β) + ENNReal.ofReal (B * flowLambda L β ^ (1/100 : ℝ)) := by
    refine (alternating_row_loss L β t _ pe po fe fo E O he ho hfin'.ne).trans ?_
    rw [← tsub_add_tsub_cancel hcutLe hgoodLe]
    refine add_le_add hcut' ?_
    have heq' : ce E = fun i A => if goodShape L β A then e i A else 0 :=
      funext₂ (heq E)
    rw [heq', hoq]
    exact hbad
  have htr := trace_of_capped_rows hL hb hβ a b t ht hs hw fe fo he ho hse hso
  have htr' : ((M (ce fe) (co fo)).toReal : ℂ) =
      (∫ θ, cappedTrace L β a b fe fo t θ ∂nuMeasure L β) / (continuumC4 : ℂ) := by
    have heq' : ce fe = fun i A => if goodShape L β A then capped L β (a i) (fe i) A else 0 :=
      funext₂ (heq fe)
    rw [heq', hoq]
    exact htr
  have hle : M (ce fe) (co fo) ≤ M fe fo :=
    hmono (fun i A => by unfold ce; split_ifs <;> simp)
      (fun i A => by unfold co; split_ifs <;> simp)
  rw [← htr', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hf.ne hle)),
    ← ENNReal.toReal_sub_of_le hle hf.ne]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact hloss

end Z6.Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory.Trace
end
