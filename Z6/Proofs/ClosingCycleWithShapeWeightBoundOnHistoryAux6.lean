module

public import Mathlib
public import Z6.Defs.Sec6
import all Z6.Proofs.UnmarkedRunFrequencyIntegralAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux6
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux7
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux8
import Z6.Assembly.PhiBounds
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CappedAlternatingTraceExterior
import all Z6.Proofs.CappedAlternatingTraceExteriorAux
import all Z6.Proofs.CappedCycleExcludedEvenShapesAux
import Z6.Proofs.CappedCycleExcludedEvenShapesAltAux
import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.WideBallTraceWordExpansionAux

/-! # Frequency bounds at a point of the coarse history -/

public section

open MeasureTheory UnitAddTorus Classical Set
open scoped ENNReal NNReal BigOperators Topology Pointwise

namespace Z6.Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory.Trace

private abbrev Freq := UnitAddTorus (Fin 6)

private noncomputable abbrev rescaled (L : ℕ) (β : ℝ≥0) (θ : Freq) :=
  torusFreqNorm θ * corrLength L β

private noncomputable abbrev innerBall (L : ℕ) (β : ℝ≥0) (j : ℝ) :=
  {θ : Freq | rescaled L β θ ≤ j ^ (-0.000001 : ℝ)}

open Auxiliary2974.UnmarkedRunFrequencyIntegral in
private structure OperatorBounds (L : ℕ) (β : ℝ≥0) (j A : ℝ) : Prop where
  near : ∀ θ, rescaled L β θ ≤ 2 * j ^ (-1/128 : ℝ) →
    F22.operatorProfileError L β θ ≤ ENNReal.ofReal (A * j ^ (1/288 : ℝ))
  far : ∀ θ, j ^ (-1/128 : ℝ) < rescaled L β θ →
    blockNorm L β θ ≤ ENNReal.ofReal (A * j ^ (1/288 : ℝ))
  global : ∀ θ, blockNorm L β θ ≤ 33 / 32
  square : (∫⁻ θ, Auxiliary170.bareEnergy L β θ ∂nuMeasure L β) ≤
    ENNReal.ofReal (A * flowG L β ^ (-(4 : ℤ)))

open Auxiliary2974.UnmarkedRunFrequencyIntegral in
private theorem OperatorBounds.outside_inner {L : ℕ} {β : ℝ≥0} {j A : ℝ}
    (h : OperatorBounds L β j A) (hL : 1 ≤ L) (hβ : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hj : 0 < j) (hj₁ : j ≤ 1)
    (hA : 0 ≤ A) (θ : Freq) (hθ : θ ∉ innerBall L β j) :
    blockNorm L β θ ≤ ENNReal.ofReal ((144 + A) * j ^ (0.000004 : ℝ)) := by
  have he := Real.rpow_le_rpow_of_exponent_ge hj hj₁
    (by norm_num : (0.000004 : ℝ) ≤ 1/288)
  by_cases hx : rescaled L β θ ≤ j ^ (-1/128 : ℝ)
  · have hnear := profile_norm_le hL hβ hb θ (mul_nonneg hA (by positivity))
      (h.near θ (hx.trans (le_mul_of_one_le_left (by positivity) (by norm_num))))
    refine hnear.trans (ENNReal.ofReal_le_ofReal ?_)
    have hR : j ^ (-0.000001 : ℝ) ≤ rescaled L β θ := (lt_of_not_ge hθ).le
    have hp : F22.psiAtFrequency L β θ ≤ 12 * j ^ (0.000002 : ℝ) := by
      rw [F22.psiAtFrequency, Auxiliary460.psi_eq, inv_le_iff_one_le_mul₀ (by positivity)]
      have hx := pow_le_pow_left₀ (Real.rpow_nonneg hj.le _) hR 2
      rw [← Real.rpow_mul_natCast hj.le, show (-0.000001 : ℝ) * (2 : ℕ) = -0.000002 by norm_num] at hx
      calc
        1 = j ^ (-0.000002 : ℝ) * j ^ (0.000002 : ℝ) := by rw [← Real.rpow_add hj]; norm_num
        _ ≤ rescaled L β θ ^ 2 * j ^ (0.000002 : ℝ) := mul_le_mul_of_nonneg_right hx (by positivity)
        _ ≤ _ := by nlinarith [Real.rpow_nonneg hj.le (0.000002 : ℝ)]
    have hp₀ : 0 ≤ F22.psiAtFrequency L β θ := by rw [F22.psiAtFrequency, Auxiliary460.psi_eq]; positivity
    have hp' := pow_le_pow_left₀ hp₀ hp 2
    rw [mul_pow, ← Real.rpow_mul_natCast hj.le, show (0.000002 : ℝ) * (2 : ℕ) = 0.000004 by norm_num] at hp'
    rw [add_mul]
    exact add_le_add (by norm_num at hp' ⊢; exact hp') (mul_le_mul_of_nonneg_left he hA)
  · exact (h.far θ (lt_of_not_ge hx)).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left he hA).trans (by gcongr; linarith)))

open Auxiliary2974.UnmarkedRunFrequencyIntegral in
private theorem OperatorBounds.integrated_power {m L : ℕ} {β : ℝ≥0} {j A c : ℝ}
    (h : OperatorBounds L β j A) (hm : 704 ≤ m) (hL : 1 ≤ L) (hβ : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    (hj : 0 < j) (hj₁ : j ≤ 1) (hA : 0 < A) (hc : 0 < c) (hG : c ≤ flowG L β) :
    (∫⁻ θ, Auxiliary1283.op L β θ ^ (m-2) ∂nuMeasure L β) ≤
      ENNReal.ofReal ((2*(1+A)) ^ (m-2) * ((576*216 : ℝ)^2+1) +
        A * A ^ (m-4) * c ^ (-(4 : ℤ))) := by
  let q := m-2
  let D := 2*(1+A)
  have hD : 0 < D := by unfold D; positivity
  have hq : 2 ≤ q := by unfold q; omega
  have hop : Auxiliary1283.op L β = blockNorm L β := by
    funext θ
    unfold Auxiliary1283.op blockNorm F22.clusterOperatorNorm
    congr with v
    exact iSup_congr_Prop (unit_ball_iff _).symm fun _ => rfl
  rw [hop]
  have hin := inside_integral hξ hj hD.le (q := q) (blockNorm L β) fun θ hθ => by
    apply inside_bound hD
    have hn := profile_norm_le hL hβ hb θ (show 0 ≤ A*j^(1/288:ℝ) by positivity)
      (h.near θ (hθ.trans (le_mul_of_one_le_left (by positivity) (by norm_num))))
    by_cases hs : F22.psiAtFrequency L β θ ^ 2 ≤ A * j ^ (1/288 : ℝ)
    · exact Or.inl (hn.trans (ENNReal.ofReal_le_ofReal (by unfold D; nlinarith [Real.rpow_nonneg hj.le (1/288 : ℝ)])))
    · refine Or.inr ?_
      have hh := hn.trans (ENNReal.ofReal_le_ofReal (show _ ≤ D * F22.psiAtFrequency L β θ ^ 2 by
        unfold D
        nlinarith [lt_of_not_ge hs, sq_nonneg (F22.psiAtFrequency L β θ),
          mul_nonneg hA.le (sq_nonneg (F22.psiAtFrequency L β θ))]))
      rw [ENNReal.ofReal_mul hD.le] at hh
      have hy : ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2) ≤ 1 := by
        apply ENNReal.ofReal_le_one.mpr
        exact Auxiliary2974.WideBallTraceWordExpansion.psi_le L β θ
      exact (pow_le_pow_left' hh q).trans (by rw [mul_pow]; exact mul_le_mul_right (pow_le_pow_right_of_le_one' hy hq) _)
  have hs θ : blockNorm L β θ ^ 2 ≤ Auxiliary170.bareEnergy L β θ := by
    let p : Auxiliary386.Point L := (⟨β, hβ, hb⟩, θ)
    exact (hs_square_le hL p).trans_eq (hs_square_eq hb θ)
  have hhs : (∫⁻ θ, Auxiliary170.bareEnergy L β θ ∂nuMeasure L β) ≤
      ENNReal.ofReal (A / flowG L β ^ 4) := by simpa only [zpow_neg, zpow_ofNat, div_eq_mul_inv] using h.square
  have hout := outside_integral hq hj hA.le (blockNorm L β) (Auxiliary170.bareEnergy L β) h.far hs hhs
  have hqR : (702 : ℝ) ≤ q := by exact_mod_cast (show 702 ≤ q by unfold q; omega)
  have hp₁ : j ^ ((q : ℝ)/288 - 6/128) ≤ 1 := Real.rpow_le_one hj.le hj₁ (by linarith)
  have hp₂ : j ^ (((q : ℝ)-2)/288) ≤ 1 := Real.rpow_le_one hj.le hj₁ (by linarith)
  have hg : flowG L β ^ (-(4 : ℤ)) ≤ c ^ (-(4 : ℤ)) := by
    simp only [zpow_neg, zpow_ofNat]
    exact inv_anti₀ (pow_pos hc 4) (pow_le_pow_left₀ hc.le hG 4)
  rw [← lintegral_add_compl _ (radius_measurable (corrLength L β) (j ^ (-1/128 : ℝ)))]
  refine (add_le_add hin hout).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [q, Nat.sub_sub, show (2+2 : ℕ) = 4 by decide]
  apply add_le_add
  · gcongr
  · refine (mul_le_of_le_one_right (by positivity) hp₂).trans ?_
    gcongr

open Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary2974.WideBallTraceWordExpansion in
private theorem ordinary_cut_bound {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq)
    {D : ℝ} (_hD : 0 ≤ D)
    (h : Auxiliary2974.UnmarkedRunFrequencyIntegral.blockNorm L β θ ≤ ENNReal.ofReal D) :
    Op L β θ (ordinaryCut L β θ) D := by
  intro v hv hn hs
  have hm := Auxiliary2974.WideBallTraceWordExpansion.sandwich_square
    (fun A => boundaryOverlapWeight L β A.val ≤ cutLevel L β) (good_shift L β _) (fun _ => 1)
    (ordinaryBlock L β θ) zero_le_one (fun _ => by simp)
    (fun u hu ⟨N, hN, hNb⟩ huS =>
      Auxiliary2975.CappedAlternatingTraceExterior.block_square hL hβ hb θ h u hu hN hNb huS)
    v hv hn hs
  simpa only [ordinaryCut, mask, ENNReal.ofReal_one, one_mul] using hm

open Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary2974.WideBallTraceWordExpansion in
private theorem history_exterior {m L : ℕ} [NeZero m] {β : ℝ≥0}
    (W : WordData L β m) (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ : 0 < β) {j A c : ℝ} (hj : 0 < j) (hj₁ : j ≤ 1)
    (hA : 0 < A) (hc : 0 < c)
    (hdlo : c*j ≤ flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    (hG : c ≤ flowG L β)
    (h : OperatorBounds L β j A) (hq₁ : (144+A)*j^(0.000004:ℝ) ≤ 1)
    (h0 : Op L β 0 (ordinaryCut L β 0) 2) :
    (∫⁻ θ in (innerBall L β j)ᶜ, ‖W.trace θ‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (c ^ (-4/28800 : ℝ) * 2^(m-2) * (144+A)^690 *
        (A*c^(-(4:ℤ))) * j ^ (0.000002:ℝ)) := by
  let d := flowLambda L β
  let n := ∑ i, (W.a i+W.b i)
  let q := (144+A)*j^(0.000004:ℝ)
  let K := radius L β ^ n * 2^(m-2) * q^690
  have hd : 0 < d := (mul_pos hc hj).trans_le hdlo
  have hq : 0 ≤ q := by unfold q; positivity
  have hK : 0 ≤ K := by unfold K radius; positivity
  have hB (θ : Freq) : energy L β (ordinaryBlock L β θ) = Auxiliary170.bareEnergy L β θ :=
    Auxiliary2975.CappedAlternatingTraceExterior.ordinaryEnergy_eq hL hb θ
  have hpw : flowG L β ^ (-(4 : ℤ)) ≤ c ^ (-(4 : ℤ)) := by
    simp only [zpow_neg, zpow_ofNat]
    exact inv_anti₀ (pow_pos hc 4) (pow_le_pow_left₀ hc.le hG 4)
  have hhs := h.square.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpw hA.le))
  calc
    _ ≤ ∫⁻ θ in (innerBall L β j)ᶜ, ENNReal.ofReal K * Auxiliary170.bareEnergy L β θ ∂nuMeasure L β := by
      refine setLIntegral_mono' (Auxiliary2974.UnmarkedRunFrequencyIntegral.radius_measurable ..).compl fun θ hθ => ?_
      rw [← hB]
      have hop := ordinary_cut_bound hL hβ hb θ hq (h.outside_inner hL hβ hb hj hj₁ hA.le θ hθ)
      exact W.out hL hb hd h0 θ hq hq₁ (hop.mono (le_mul_of_one_le_left hq (by norm_num)))
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (A*c^(-(4:ℤ))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans hhs) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul hK]
      apply ENNReal.ofReal_le_ofReal
      have hn : (n : ℝ) ≤ 4 := by exact_mod_cast W.hn
      have hc' : radius L β ^ n ≤ c ^ (-4/28800 : ℝ) * j ^ (-4/28800 : ℝ) := by
        rw [radius, ← Real.rpow_mul_natCast hd.le, ← Real.mul_rpow hc.le hj.le]
        calc
          _ ≤ d ^ (-4/28800 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
          _ ≤ _ := Real.rpow_le_rpow_of_nonpos (mul_pos hc hj) hdlo (by norm_num)
      have hpower : j ^ (-4/28800 : ℝ) * (j ^ (0.000004 : ℝ))^690 ≤
          j ^ (0.000002 : ℝ) := by
        rw [← Real.rpow_mul_natCast hj.le, ← Real.rpow_add hj]
        exact Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num)
      unfold K q
      rw [mul_pow]
      calc
        _ ≤ (c^(-4/28800:ℝ)*j^(-4/28800:ℝ)) * 2^(m-2) *
            ((144+A)^690*(j^(0.000004:ℝ))^690) * (A*c^(-(4:ℤ))) := by
          gcongr
        _ = (c^(-4/28800:ℝ)*2^(m-2)*(144+A)^690*(A*c^(-(4:ℤ)))) *
            (j^(-4/28800:ℝ)*(j^(0.000004:ℝ))^690) := by ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)

open Auxiliary1283 Auxiliary2975.AlternatingMarkedTraceProfiles in
private theorem badProb_eq (L : ℕ) (β : ℝ≥0) :
    badProb L β = ∑' X : Auxiliary170.Shape, if goodShape L β X.val then 0 else Auxiliary1208.prob L β X := by
  unfold badProb
  refine tsum_congr fun X => ?_
  by_cases hx : goodShape L β X.val
  · have hx' : boundaryOverlapWeight L β X.val ≤ cutLevel L β := hx
    simp only [hx, hx', ite_true]
  · have hx' : ¬boundaryOverlapWeight L β X.val ≤ cutLevel L β := hx
    simp only [hx, hx', ite_false]

open Auxiliary1283 Auxiliary2975.AlternatingMarkedTraceProfiles in
private theorem bad_probability {L : ℕ} {β : ℝ≥0} {j A c : ℝ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hj : 0 < j) (hA : 0 < A) (hc : 0 < c)
    (hdlo : c*j ≤ flowLambda L β)
    (h : boundaryMass L β ≤ ENNReal.ofReal (A*j^(3/5:ℝ))) :
    badProb L β ≤ ENNReal.ofReal ((A * (c⁻¹)^(3/5:ℝ))*flowLambda L β ^ (59/100:ℝ)) := by
  have hd := (mul_pos hc hj).trans_le hdlo
  rw [badProb_eq]
  apply prob_bad hb hd (by positivity)
  rw [show volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β by
    unfold boundaryMass
    simpa only [mul_one, one_mul, overlapFactor] using
      volumeBiased_boundaryOverlapWeight_mul hb (fun _ => 1) (fun _ _ => rfl)]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc, ← Real.mul_rpow (by positivity) hd.le]
  apply mul_le_mul_of_nonneg_left _ hA.le
  rw [← div_eq_inv_mul]
  exact Real.rpow_le_rpow hj.le ((le_div_iff₀ hc).mpr (by simpa [mul_comm] using hdlo)) (by norm_num)

open Auxiliary170 Auxiliary1283 Auxiliary2975.AlternatingMarkedTraceProfiles in
private theorem exclude_shapes {m L : ℕ} [NeZero m] {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hβ : (1/2 : ℝ) ≤ β)
    (hη : eta1 L β ≤ 1) (hd : 0 < flowLambda L β) (hd₁ : flowLambda L β ≤ 1)
    {c P U : ℝ} (hc : 0 < c) (hP : 0 < P) (hU : 0 < U) (hG : c ≤ flowG L β)
    (hp : badProb L β ≤ ENNReal.ofReal (P*flowLambda L β^(59/100:ℝ)))
    (hm : 2 ≤ m) (hint : (∫⁻ θ, Auxiliary1283.op L β θ ^ (m-2) ∂nuMeasure L β) ≤ ENNReal.ofReal U)
    (hglob : ∀ θ, Auxiliary2974.UnmarkedRunFrequencyIntegral.blockNorm L β θ ≤ 33/32)
    (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) (ht : ∀ i n, t i n ≤ 1)
    (hn : (∑ i, (a i + b i)) ≤ 4) :
    let e i := capped L β (a i) (volumeMark L β (a i))
    let o i := capped L β (b i) (volumeMark L β (b i))
    pairMass L β e o t - pairMass L β (fun i A => if goodShape L β A then e i A else 0) o t ≤
      ENNReal.ofReal ((m* (P*(c⁻¹^2*4)*U/continuumC4)) * flowLambda L β ^ (1/100 : ℝ)) := by
  intro e o
  have hbare A B := Auxiliary2975.PositiveTwoContactKernelAndBoundary.sharp hL hb (hc.trans_le hG) A B
  have hg := (mul_le_of_le_one_right hc.le (Real.rpow_le_one hd.le hd₁ (by norm_num : (0:ℝ) ≤ 0.287))).trans hG
  have ho θ := Auxiliary1449.op_finite θ (hglob θ)
  have hp' := hp
  rw [badProb_eq] at hp'
  have hsingle := single_bound hL hb hβ hη hbare ho hd hd₁ hc hP hU hg hp' hm hint hn
  have heq (k : Fin m → ℕ) (i : Fin m) (A : Finset Site) :
      ENNReal.ofReal (if k i = 0 ∨ normalizedVolume L β A ≤ radius L β then
        (normalizedVolume L β A : ℂ) ^ k i else 0).re =
        capped L β (k i) (volumeMark L β (k i)) A := by
    unfold capped volumeMark
    split_ifs <;> simp [← Complex.ofReal_pow]
  simpa only [heq, e, o] using
    Auxiliary1449.global_exclusion hd le_rfl a b t ht hsingle

private theorem rpow_rescale {x y c a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c)
    (h : c*x ≤ y) (ha : 0 ≤ a) : x^a ≤ (c⁻¹)^a * y^a := by
  rw [← Real.mul_rpow (inv_nonneg.mpr hc.le) hy, ← div_eq_inv_mul]
  exact Real.rpow_le_rpow hx ((le_div_iff₀ hc).mpr (by rwa [mul_comm])) ha

private theorem choose_small {A e : ℝ} (hA : 0 < A) (he : 0 < e) :
    ∃ j₀ ∈ Ioo (0:ℝ) 1, ∀ j, 0 < j → j < j₀ → A*j^e ≤ 1 := by
  let j₀ := (1+A) ^ (-e⁻¹)
  have hj₀ : 0 < j₀ := Real.rpow_pos_of_pos (by positivity) _
  have hj₁ : j₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (show 1 < 1+A by linarith) (neg_neg_of_pos (inv_pos.mpr he))
  refine ⟨j₀, ⟨hj₀,hj₁⟩, fun j hj hs => ?_⟩
  have heq : j₀ ^ e = (1+A)⁻¹ := by
    change ((1+A) ^ (-e⁻¹)) ^ e = _
    rw [← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ he.ne', Real.rpow_neg_one]
  calc
    _ ≤ (1+A)*j₀^e := mul_le_mul (by linarith) (Real.rpow_le_rpow hj.le hs.le he.le)
      (by positivity) (by positivity)
    _ = 1 := by rw [heq, mul_inv_cancel₀ (by positivity)]

open Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary2974.WideBallTraceWordExpansion in
private noncomputable abbrev contactCost (c A : ℝ) :=
  8*(A*(c⁻¹)^(1/288:ℝ)) + 4 +
    12 * (2+A^(0.000002:ℝ)) *
      (1 + A*(c⁻¹)^(3/5:ℝ) + A*(c⁻¹)^(3/5-4/1000000:ℝ))

open Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary2974.WideBallTraceWordExpansion in
private noncomputable abbrev compressionCost (c A : ℝ) :=
  2 + A*(c⁻¹)^(1/288:ℝ) + 4*cpCost (contactCost c A)

open Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary2974.WideBallTraceWordExpansion in
private theorem contact_from_inverse {L : ℕ} {β : ℝ≥0} {θ : Freq} {D F B : ℝ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    (hD : 0 < D) (hF : 0 < F) (hB : 0 < B)
    (hinv : (phi L β θ)⁻¹ ≤ 2*F*flowLambda L β ^ (-0.000002:ℝ))
    (herror : F22.operatorProfileError L β θ ≤ ENNReal.ofReal (D*flowLambda L β^(1/288:ℝ)))
    (hMass : volumeBiased L β (boundaryOverlapWeight L β) ≤
      ENNReal.ofReal (B*flowLambda L β^(1/100:ℝ)))
    (hvar : markVariance L β θ ≤ ENNReal.ofReal (B*flowLambda L β^(1/100:ℝ))) :
    ContactAt L β θ ((8*D+4+12*F*B)*flowLambda L β^(1/576:ℝ)) := by
  have hφ := (phi_bounds hL hb θ).2.2.1.trans_le (phi_bounds hL hb θ).2.2.2
  have hop := Contact.block_of_bounds hb
    (show 0 ≤ D*flowLambda L β^(1/288:ℝ) by positivity) (.inr herror)
  intro v hmem
  have hq := Auxiliary1208.cut_le (L := L) (β := β) (cutLevel L β) v
  have hx := Contact.compress hL hb ⟨Auxiliary1208.cut_cov (cutLevel L β) hmem.1, hq.trans_lt hmem.2⟩
    hφ hop (t := cutLevel L β) (fun _ h => ite_eq_right h)
  rw [mul_pow, ← Real.rpow_mul_natCast hd.le,
    show (1/576:ℝ) * (2:ℕ) = 1/288 by norm_num]
  have hr := Contact.rates hd hd1 hF hB hD hinv hMass hvar
  have heq : 8*D+4+8*F*B+4*F*B = 8*D+4+12*F*B := by ring
  dsimp only at hr
  rw [heq] at hr
  exact hx.trans (mul_le_mul' hr hq)

open Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary2974.WideBallTraceWordExpansion in
private theorem history_compression {L : ℕ} {β : ℝ≥0} {j A c : ℝ}
    (hL : 1 ≤ L) (hβ : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (hj : 0 < j) (hA : 0 < A) (hc : 0 < c)
    (hdlo : c*j ≤ flowLambda L β) (hdhi : flowLambda L β ≤ A*j)
    (hd1 : flowLambda L β ≤ 1)
    (hop : ∀ θ ∈ innerBall L β j, F22.operatorProfileError L β θ ≤
      ENNReal.ofReal (A*j^(1/288:ℝ)))
    (hφ : ∀ θ ∈ innerBall L β j, |(phi L β θ)⁻¹ - 1 - rescaled L β θ ^ 2/12| ≤ 1)
    (hv : ∀ θ ∈ innerBall L β j, markVariance L β θ ≤
      ENNReal.ofReal (A*j^(3/5-4/1000000:ℝ)))
    (hm : boundaryMass L β ≤ ENNReal.ofReal (A*j^(3/5:ℝ))) :
    ∀ θ ∈ innerBall L β j, Compression L β θ (cutLevel L β)
      (compressionCost c A * flowLambda L β ^ (1/576:ℝ)) := by
  let d := flowLambda L β
  let D := A*(c⁻¹)^(1/288:ℝ)
  let F := 2+A^(0.000002:ℝ)
  let B := 1 + A*(c⁻¹)^(3/5:ℝ) + A*(c⁻¹)^(3/5-4/1000000:ℝ)
  let N := contactCost c A
  have hd : 0 < d := (mul_pos hc hj).trans_le hdlo
  have hD : 0 < D := by unfold D; positivity
  have hF : 0 < F := by unfold F; positivity
  have hB : 0 < B := by unfold B; positivity
  have hN : 0 < N := by unfold N contactCost; positivity
  have hP : 0 < cpCost N := by unfold cpCost; positivity
  have hpower {a : ℝ} (ha : 0 ≤ a) :
      A*j^a ≤ (A*(c⁻¹)^a)*d^a :=
    (mul_le_mul_of_nonneg_left (rpow_rescale hj.le hd.le hc hdlo ha) hA.le).trans_eq (by ring)
  have herr (θ : Freq) (hθ : θ ∈ innerBall L β j) : F22.operatorProfileError L β θ ≤ ENNReal.ofReal (D*d^(1/288:ℝ)) :=
    (hop θ hθ).trans (ENNReal.ofReal_le_ofReal (hpower (a := 1/288) (by norm_num)))
  have hbmass : volumeBiased L β (boundaryOverlapWeight L β) ≤ ENNReal.ofReal (B*d^(1/100:ℝ)) := by
    have hmass : volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β := by
      unfold boundaryMass
      simpa only [mul_one, one_mul, overlapFactor] using
        volumeBiased_boundaryOverlapWeight_mul hb (fun _ => 1) (fun _ _ => rfl)
    rw [hmass]
    refine hm.trans (ENNReal.ofReal_le_ofReal ((hpower (a := 3/5) (by norm_num)).trans ?_))
    have hB' : A*(c⁻¹)^(3/5:ℝ) ≤ B :=
      (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul hB' 
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) (by positivity) hB.le
  have hvar (θ : Freq) (hθ : θ ∈ innerBall L β j) : markVariance L β θ ≤ ENNReal.ofReal (B*d^(1/100:ℝ)) := by
    refine (hv θ hθ).trans (ENNReal.ofReal_le_ofReal ((hpower (a := 3/5-4/1000000) (by norm_num)).trans ?_))
    exact mul_le_mul (by unfold B; exact le_add_of_nonneg_left (by positivity))
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) (by positivity) hB.le
  have hinv θ (hθ : θ ∈ innerBall L β j) : (phi L β θ)⁻¹ ≤ 2*F*d^(-0.000002:ℝ) := by
    have hr : 0 ≤ rescaled L β θ := by unfold rescaled torusFreqNorm; positivity
    have hx := pow_le_pow_left₀ hr hθ 2
    change rescaled L β θ ^ 2 ≤ (j^(-0.000001:ℝ))^2 at hx
    rw [← Real.rpow_mul_natCast hj.le, show (-0.000001:ℝ)*(2:ℕ) = -0.000002 by norm_num] at hx
    have hy : j ^ (-0.000002:ℝ) ≤ A ^ (0.000002:ℝ)*d^(-0.000002:ℝ) := by
      have h := Real.rpow_le_rpow_of_nonpos hd hdhi (by norm_num : (-0.000002:ℝ) ≤ 0)
      rw [Real.mul_rpow hA.le hj.le, Real.rpow_neg hA.le] at h
      rw [← div_eq_inv_mul] at h
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hA _)).mp h |>.trans_eq (mul_comm ..)
    have hz := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1
      (show (-0.000002:ℝ) ≤ 0 by norm_num)
    unfold F
    nlinarith [(abs_le.mp (hφ θ hθ)).2, hx.trans hy]
  have hcontact (θ : Freq) (hθ : θ ∈ innerBall L β j) :
      ContactAt L β θ (N*d^(1/576:ℝ)) :=
    contact_from_inverse hL hb hd hd1 hD hF hB (hinv θ hθ) (herr θ hθ) hbmass (hvar θ hθ)
  have hzero : (0 : Freq) ∈ innerBall L β j := by
    change rescaled L β 0 ≤ _
    simp only [rescaled, show torusFreqNorm 0 = 0 by simp [torusFreqNorm], zero_mul]
    positivity
  have hNC : D ≤ cpCost N := by
    have hDN : D ≤ N := by
      change D ≤ 8*D+4+12*F*B
      nlinarith [mul_nonneg hF.le hB.le]
    exact hDN.trans (le_mul_of_one_le_left hN.le (by linarith))
  intro θ hθ
  have hz := compression hL hβ hb hN (by positivity) (Real.rpow_le_one hd.le hd1 (by norm_num))
    (hcontact 0 hzero) (hcontact θ hθ) ((herr 0 hzero).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul hNC (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) (by positivity) hP.le)))
  intro f b hf hn v hv
  refine (hz f b hf hn v hv).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 4*cpCost N ≤ compressionCost c A by
      unfold compressionCost; exact le_add_of_nonneg_left (by positivity)) (by positivity)) b.coe_nonneg

private theorem inner_le_wide {d j A : ℝ} (hd : 0 < d) (hj : 0 < j) (hA : 0 < A)
    (hda : d ≤ A*j) (h : A ^ (1/128:ℝ)*j^(1/128-0.000001:ℝ) ≤ 1) :
    j ^ (-0.000001:ℝ) ≤ d ^ (-1/128:ℝ) := by
  refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hd hda (by norm_num))
  have he : (A*j)^(-1/128:ℝ) = (A^(1/128:ℝ)*j^(1/128:ℝ))⁻¹ := by
    rw [show (-1/128:ℝ) = -(1/128) by ring, Real.rpow_neg (mul_nonneg hA.le hj.le), Real.mul_rpow hA.le hj.le]
  rw [he, ← one_div, le_div_iff₀ (by positivity)]
  rw [mul_left_comm (j ^ (-0.000001:ℝ)), ← Real.rpow_add hj, add_comm (-0.000001:ℝ)]
  exact h

open Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary2974.WideBallTraceWordExpansion in
private noncomputable abbrev exteriorCost (m : ℕ) (c A : ℝ) :=
  c ^ (-4/28800 : ℝ) * 2^(m-2) * (144+A)^690 * (A*c^(-(4:ℤ)))

open Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary2974.WideBallTraceWordExpansion in
private noncomputable abbrev traceCost (m : ℕ) (c A : ℝ) :=
  exteriorCost m c A + wordCost m (compressionCost c A) (Xcost c) * A^(0.000002:ℝ) * 12^6

open Auxiliary2975.AlternatingMarkedTraceProfiles Auxiliary2974.WideBallTraceWordExpansion in
private theorem history_comparison {m L : ℕ} [NeZero m] {β : ℝ≥0}
    (W : WordData L β m) (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ : 0 < β) (hξ : 0 < corrLength L β)
    {j A c : ℝ} (hj : 0 < j) (hj₁ : j ≤ 1) (hA : 0 < A) (hc : 0 < c)
    (hdlo : c*j ≤ flowLambda L β) (hdhi : flowLambda L β ≤ A*j)
    (hd1 : flowLambda L β ≤ 1) (hG : c ≤ flowG L β)
    (h : OperatorBounds L β j A) (hq₁ : (144+A)*j^(0.000004:ℝ) ≤ 1)
    (hchart : j ^ (-0.000001:ℝ) ≤ flowLambda L β ^ (-1/128:ℝ))
    (h0 : Op L β 0 (ordinaryCut L β 0) 2)
    (hop : ∀ θ ∈ innerBall L β j,
      F22.operatorProfileError L β θ ≤ ENNReal.ofReal
        (compressionCost c A * flowLambda L β^(1/288:ℝ)))
    (hcomp : ∀ θ ∈ innerBall L β j, Compression L β θ (cutLevel L β)
      (compressionCost c A * flowLambda L β ^ (1/576:ℝ)))
    (G : Finset (Fin m)) (hG' : W.S ⊆ G)
    (ho : ∀ i ∈ G, i ∉ W.S → (∀ A, W.o i A ≤ Auxiliary170.volumeMark L β (W.b i) A) ∧ (∀ n, W.t i n = 1))
    (g : Freq → ℂ) (hi : IntegrableOn g (innerBall L β j) (nuMeasure L β))
    (E : Freq → ℝ≥0∞) (a : ℝ) (ha : 0 ≤ a)
    (hE : ∀ θ ∈ innerBall L β j, ‖W.main θ G - g θ‖ₑ ≤ E θ)
    (hI : (∫⁻ θ in innerBall L β j, E θ ∂nuMeasure L β) ≤ ENNReal.ofReal a) :
    ‖(∫ θ, W.trace θ ∂nuMeasure L β) - ∫ θ in innerBall L β j, g θ ∂nuMeasure L β‖ ≤
      traceCost m c A * j^(0.000002:ℝ) + a := by
  let d := flowLambda L β
  let C := compressionCost c A
  let X := Xcost c
  let K := wordCost m C X * A^(0.000002:ℝ)
  let s := j^(0.000002:ℝ)
  let I := innerBall L β j
  have hd : 0 < d := (mul_pos hc hj).trans_le hdlo
  have hm : MeasurableSet I := Auxiliary2974.UnmarkedRunFrequencyIntegral.radius_measurable ..
  have hC : 2 ≤ C := by
    unfold C compressionCost
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by unfold cpCost contactCost; positivity))
  have hC₀ : 0 < C := lt_of_lt_of_le (by norm_num) hC
  have hX : 1 ≤ X := le_add_of_nonneg_right (by positivity)
  have hK : 0 ≤ K := by unfold K wordCost; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have hg : 1 / flowG L β^2 ≤ X * d^(-0.574:ℝ) := by
    rw [one_div]
    exact (inv_anti₀ (pow_pos hc 2) (pow_le_pow_left₀ hc.le hG 2)).trans
      ((show (c^2)⁻¹ ≤ X from le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_right (by unfold X Xcost; positivity)
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num))))
  have hr : d^(0.001:ℝ) ≤ A^(0.000002:ℝ)*s := by
    refine (Real.rpow_le_rpow_of_exponent_ge hd hd1
      (show (0.000002:ℝ) ≤ 0.001 by norm_num)).trans ?_
    simpa only [Real.mul_rpow hA.le hj.le, s] using Real.rpow_le_rpow hd.le hdhi
      (show (0:ℝ) ≤ 0.000002 by norm_num)
  have hnear (θ : Freq) (hθ : θ ∈ I) : ‖W.trace θ - W.main θ G‖ ≤ K*s*major L β θ := by
    have hw : θ ∈ Auxiliary2974.WideBallTraceWordExpansion.ball L β := hθ.trans hchart
    have hv : W.Valid θ G (C*d^(1/576:ℝ)) :=
      ⟨hG',fun i hi hs => ⟨(ho i hi hs).1,(ho i hi hs).2,hcomp θ hθ⟩⟩
    refine (W.approx hL hβ hb hξ hd hd1 hC hX hg h0 θ hw (hop θ hθ) hv).trans ?_
    rw [show K*s = wordCost m C X * (A^(0.000002:ℝ)*s) by unfold K; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by unfold wordCost; positivity))
      (by unfold major Auxiliary344.profile; positivity)
  have hnear' : (∫⁻ θ in I, ‖W.trace θ - g θ‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (K*s*12^6+a) := by
    have hmeas := (Auxiliary344.continuous_profile (corrLength L β) (-5) hξ.le).measurable
    calc
      _ ≤ ∫⁻ θ in I, ENNReal.ofReal (K*s*major L β θ) + E θ ∂nuMeasure L β := by
        refine setLIntegral_mono' hm fun θ hθ => ?_
        rw [← sub_add_sub_cancel (W.trace θ) (W.main θ G) (g θ)]
        exact eNorm_add_le_of_le ((ofReal_norm _).symm.le.trans
          (ENNReal.ofReal_le_ofReal (hnear θ hθ))) (hE θ hθ)
      _ ≤ _ := by
        erw [lintegral_add_left ((hmeas.const_mul (K*s)).ennreal_ofReal) _,
          ENNReal.ofReal_add (by positivity) ha]
        exact add_le_add (major_bound hξ (by positivity) _) hI
  have hfar := history_exterior W hL hb hβ hj hj₁ hA hc hdlo hd1 hG h hq₁ h0
  have hnonneg : 0 ≤ exteriorCost m c A * s := by unfold exteriorCost s; positivity
  have hbound := trace_integral_error hm hm (Set.Subset.refl I) (∅ : Finset ℕ)
    W.trace W.trace W.trace g (fun _ _ => 0) W.meas W.meas W.meas (by simp) hi (by simp)
    (exteriorCost m c A*s) 0 0 (K*s*12^6+a) 0 hfar (by simp) (by simp) hnear' (by simp)
    ⟨hnonneg, le_rfl, le_rfl, by positivity, le_rfl⟩
  refine hbound.trans_eq ?_
  change exteriorCost m c A*s + 0 + 0 + (K*s*12^6+a)+0 =
    (exteriorCost m c A + K*12^6)*s + a
  simp only [add_zero, add_mul]
  ac_rfl

end Z6.Auxiliary2990.ClosingCycleWithShapeWeightBoundOnHistory.Trace
end
