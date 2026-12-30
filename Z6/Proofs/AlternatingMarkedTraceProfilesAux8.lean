module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux3
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux7
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import Z6.Proofs.TripleContactPairMoments
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.PhiBounds
import Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Evolution.StoppedGrowthLowerBound
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Assembly.PhiBounds
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux

/-! # Isolating an even multiplier in the leading word -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2975.AlternatingMarkedTraceProfiles

open Auxiliary2974.WideBallTraceWordExpansion

open Auxiliary1208
variable {L m : ℕ} [NeZero m] {β : ℝ≥0}
private theorem tsum_vertex_factor {ι X : Type*} [DecidableEq ι] (l : ι)
    (f : X → ℂ) (g : ({i : ι // i ≠ l} → X) → ℂ)
    (hs : Summable fun A : ι → X => f (A l) * g (fun i => A i)) :
    (∑' A : ι → X, f (A l) * g (fun i => A i)) = (∑' x, f x) * ∑' B, g B := by
  let e := Equiv.funSplitAt l X
  let F (B : X × ({i : ι // i ≠ l} → X)) := f B.1 * g B.2
  have hf : Summable F := e.summable_iff.mp hs
  change (∑' A, F (e A)) = _
  rw [e.tsum_eq, hf.tsum_prod' fun x => hf.prod_factor x]
  simp only [F, tsum_mul_left, tsum_mul_right]

private theorem scalar_replace {s sf full v ε κ : ℝ} {x y : ℂ}
    (hsf : 0 ≤ sf) (hle : sf ≤ s) (hfull : |sf - full| ≤ κ) (hv : |s - v| ≤ κ)
    (herror : ‖(s : ℂ) * x - (v : ℂ) * y‖ ≤ ε) :
    ‖(sf : ℂ) * x - (full : ℂ) * y‖ ≤ ε + 2 * κ * ‖y‖ := by
  let t := sf / s
  have hp : 0 ≤ s := hsf.trans hle
  have ht0 : 0 ≤ t := div_nonneg hsf hp
  have ht1 : t ≤ 1 := by
    rcases hp.eq_or_lt with h | h
    · simp [t, ← h]
    · exact (div_le_one h).mpr hle
  have hts : t * s = sf := by
    rcases hp.eq_or_lt with h | h
    · have hsf0 : sf = 0 := le_antisymm (hle.trans_eq h.symm) hsf
      simp [← h, hsf0]
    · exact div_mul_cancel₀ _ h.ne'
  have heq : (sf : ℂ) * x - (full : ℂ) * y =
      (t : ℂ) * ((s : ℂ) * x - (v : ℂ) * y) +
        (((sf - full : ℝ) : ℂ) + (t : ℂ) * ((v - s : ℝ) : ℂ)) * y := by
    push_cast
    have htC : (t : ℂ) * (s : ℂ) = (sf : ℂ) := by exact_mod_cast hts
    linear_combination (y - x) * htC
  have hk : |v - s| ≤ κ := by rwa [abs_sub_comm]
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa [Real.norm_of_nonneg ht0] using ht1)).trans herror
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, two_mul]
    exact add_le_add hfull ((mul_le_of_le_one_left (abs_nonneg _) (by simpa [Real.norm_of_nonneg ht0] using ht1)).trans hk)

private theorem weighted_scalar_eq {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (f : Finset Site → ℝ≥0∞) (hf : ∀ A, f A ≠ ⊤) :
    let u := normalizedMark L β θ
    clusterInner L β u (fun K => ((finLift f K).toReal : ℂ) * u K) =
      ((∑' A : Auxiliary170.Shape, Auxiliary170.prob L β A * f A.val * ‖u A.val‖ₑ ^ 2).toReal : ℂ) := by
  intro u
  let F := fun (K : Set Site) => (finLift f K).toReal * ‖u K‖^2
  have hF (K : Set Site) : 0 ≤ F K := mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have heq (K : Set Site) : conj (u K) * (↑(finLift f K).toReal * u K) = (F K : ℂ) := by
    dsimp only [F]
    rw [mul_left_comm, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  unfold clusterInner
  simp_rw [heq]
  rw [volumeBiasedComplex_ofReal, Auxiliary49.volumeBiasedReal_eq_toReal hb F hF, Auxiliary170.prob_eval hb]
  congr 2
  refine tsum_congr fun A => ?_
  have hf0 := ENNReal.toReal_nonneg (a := f A.val)
  simp only [F, finLift_coe, ENNReal.ofReal_mul hf0, ENNReal.ofReal_toReal (hf A.val),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_assoc]

private noncomputable abbrev vol (L : ℕ) (β : ℝ≥0) (k : ℕ) := Auxiliary170.volumeMark L β k
private noncomputable abbrev poly (k : ℕ) (x : ℝ) := if k = 0 then 1 else if k = 1 then x else x+2*x^2
private noncomputable abbrev keep (L : ℕ) (β : ℝ≥0) (k : ℕ) (f : Finset Site → ℝ≥0∞)
    (A : Finset Site) := if boundaryOverlapWeight L β A ≤ cutLevel L β then capped L β k f A else 0
private noncomputable abbrev badProb (L : ℕ) (β : ℝ≥0) :=
  ∑' A : Shape, if boundaryOverlapWeight L β A.val ≤ cutLevel L β then 0 else prob L β A
private theorem score_finite (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq)
    {k : ℕ} {f : Finset Site → ℝ≥0∞} (hf : ∀ A, f A ≤ vol L β k A) :
    score L β θ f < ⊤ := by
  let T := 1 / Real.sqrt (phi L β θ)
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (scalar_fweight_finite hb k f hf)
    (ENNReal.ofReal_lt_top (r:=T^2)))
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun A => mul_le_mul_right ?_ _
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal; apply pow_le_pow_left₀ (norm_nonneg _)
  rw [normalizedMark,norm_div,Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (Auxiliary265.norm_fourierMark_le ..) (Real.sqrt_nonneg _)

private theorem score_eq (_hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) {f : Finset Site → ℝ≥0∞} (h : score L β θ f < ⊤) :
    bracket L β θ f = ((score L β θ f).toReal : ℂ) := by
  rw [score,ENNReal.tsum_toReal_eq (fun A => (le_tsum _ A).trans_lt h |>.ne),Complex.ofReal_tsum]
  refine tsum_congr fun A => ?_
  simp only [wt, ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (norm_nonneg _),Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul']
  ring

private theorem cut_loss {k : ℕ} {f : Finset Site → ℝ≥0∞} (hf : ∀ A, f A ≤ vol L β k A)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    let s := fun g => (score L β θ g).toReal
    let q := fun g => s (keep L β k g)
    q f ≤ q (vol L β k) ∧ q f ≤ s f ∧ s f - q f ≤ s (vol L β k) - q (vol L β k) := by
  intro s q
  let v := vol L β k
  let J (A : Finset Site) := boundaryOverlapWeight L β A ≤ cutLevel L β ∧
    (k = 0 ∨ normalizedVolume L β A ≤ radius L β)
  let loss (g : Finset Site → ℝ≥0∞) A := if J A then 0 else g A
  have hkeep (g : Finset Site → ℝ≥0∞) (A) : keep L β k g A = if J A then g A else 0 := by
    by_cases h : boundaryOverlapWeight L β A ≤ cutLevel L β <;> simp [keep,J,capped,h]
  have hle (g : Finset Site → ℝ≥0∞) A : keep L β k g A ≤ g A := by rw [hkeep];split_ifs <;> simp
  have hm {g g' : Finset Site → ℝ≥0∞} (hg : ∀ A, g A ≤ g' A) (hg' : ∀ A, g' A ≤ v A) : s g ≤ s g' :=
    ENNReal.toReal_mono (score_finite hb θ hg').ne
      (tsum_le_tsum fun A => mul_le_mul_left (mul_le_mul_right (hg A.1) _) _)
  have hdiff (g : Finset Site → ℝ≥0∞) (hg : ∀ A, g A ≤ v A) : s g - q g = s (loss g) := by
    have he : score L β θ g = score L β θ (loss g) + score L β θ (keep L β k g) := by
      unfold score; rw [← tsum_add]; refine tsum_congr fun A => ?_
      rw [hkeep]; dsimp [loss]; split_ifs <;> simp
    unfold q s
    rw [he, ENNReal.toReal_add (score_finite hb θ (f:=loss g) (k:=k) (by
      intro A; unfold loss; split_ifs; exact bot_le; exact hg A)).ne
      (score_finite hb θ (fun A => (hle g A).trans (hg A))).ne,add_sub_cancel_right]
  refine ⟨hm (fun A => by rw [hkeep,hkeep];split_ifs; exact hf A; exact le_rfl) (hle v),
    hm (hle f) hf, ?_⟩
  rw [hdiff f hf,hdiff v (fun _ => le_rfl)]
  exact hm (fun A => by unfold loss;split_ifs;exact le_rfl;exact hf A)
    (fun A => by unfold loss;split_ifs;exact bot_le;exact le_rfl)

private theorem volume_score (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) (k : ℕ) :
    let u := normalizedMark L β θ
    clusterInner L β u (fun A => (normalizedVolume L β A ^ k : ℂ) * u A) =
      ((score L β θ (vol L β k)).toReal : ℂ) := by
  intro u
  refine Eq.trans ?_ (weighted_scalar_eq hb θ (vol L β k) (fun _ => ENNReal.ofReal_ne_top))
  unfold clusterInner volumeBiasedComplex
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω => Auxiliary257.enc_mul_eq fun h => ?_
  simp only [finLift,h,dite_true,vol,Auxiliary170.volumeMark,h.coe_toFinset, u,
    ENNReal.toReal_ofReal (pow_nonneg (Auxiliary214.normalizedVolume_nonneg hb _) _), Complex.ofReal_pow]

private theorem vol_bracket (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) (k : ℕ) :
    (∑' A : Shape, (wt L β A : ℂ) * conj (normalizedMark L β θ A.1) *
      (normalizedVolume L β A.1 : ℂ)^k * normalizedMark L β θ A.1) =
      ((score L β θ (vol L β k)).toReal : ℂ) := by
  rw [← score_eq hb θ (score_finite hb θ (k:=k) (f:=vol L β k) (fun _ => le_rfl))]
  simp only [bracket,vol,Auxiliary170.volumeMark,
    ENNReal.toReal_ofReal (pow_nonneg (Auxiliary214.normalizedVolume_nonneg hb _) _),Complex.ofReal_pow]

private theorem cap_bracket (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) (k : ℕ) :
    scalar L β θ (radius L β) k =
      ((score L β θ (capWeight L β (radius L β) k)).toReal : ℂ) := by
  have h (A) : capWeight L β (radius L β) k A ≤ vol L β k A := by
    unfold capWeight;split_ifs;exact le_rfl;exact bot_le
  rw [← score_eq hb θ (score_finite hb θ h)]
  simp only [bracket,scalar,cm,capWeight_cast]

private theorem score_removed (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    {B : ℝ} (hB : 0 < B) (hbad : badProb L β ≤ ENNReal.ofReal (B * flowLambda L β ^ (59/100:ℝ)))
    (hφ : (phi L β θ)⁻¹ ≤ 2*2*flowLambda L β ^ (-0.000002:ℝ)) {k : ℕ} (hk : k ≤ 2) :
    (score L β θ (capWeight L β (radius L β) k)).toReal -
      (score L β θ (keep L β k (vol L β k))).toReal ≤ 4*B*flowLambda L β ^ (0.00002:ℝ) := by
  let d := flowLambda L β
  let v := vol L β k
  let w := capWeight L β (radius L β) k
  have hv (A) : keep L β k v A ≤ v A := by unfold keep capped;split_ifs <;> simp
  have hvf := score_finite hb θ hv
  let R := radius L β ^ k
  let M := 2*2*d ^ (-0.000002:ℝ)
  have hr : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  have hu (A : Shape) : ‖normalizedMark L β θ A.1‖ₑ^2 ≤ ENNReal.ofReal M := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : 0 < phi L β θ
    · refine le_trans ?_ hφ
      rw [normalizedMark,norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow,Real.sq_sqrt h.le,← one_div]
      exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (norm_nonneg _) (Auxiliary265.norm_fourierMark_le θ (A.1 : Set Site)) 2) h.le
    · simp [normalizedMark, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h),M,d]; positivity
  have hh : score L β θ w ≤ score L β θ (keep L β k v) +
      badProb L β * (ENNReal.ofReal R * ENNReal.ofReal M) := by
    unfold score badProb
    rw [← ENNReal.tsum_mul_right, ← tsum_add]
    refine tsum_le_tsum fun A => ?_
    by_cases ha : boundaryOverlapWeight L β A.val ≤ cutLevel L β
    · rw [ite_eq_left ha, keep, ite_eq_left ha]
      exact le_add_right le_rfl
    rw [ite_eq_right ha, mul_assoc]
    exact le_add_left (mul_le_mul_right (mul_le_mul' (capWeight_le hr _ _) (hu A)) _)
  have hM : 0 ≤ M := by unfold M d; positivity
  have hR : 0 ≤ R := pow_nonneg hr _
  have hi := hh.trans (add_le_add le_rfl (mul_le_mul_left hbad _))
  rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul (by positivity)] at hi
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hvf.ne,ENNReal.ofReal_ne_top⟩) hi
  rw [ENNReal.toReal_add hvf.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at ht
  refine (sub_le_iff_le_add'.mpr ht).trans ?_
  unfold R radius M d
  rw [← Real.rpow_mul_natCast hd.le,show ∀ x y a b : ℝ, x*y*(a*(2*2*b)) = 4*x*(y*a*b) by intros;ring,
    ← Real.rpow_add hd,← Real.rpow_add hd]
  have hk' : (k:ℝ) ≤ 2 := by exact_mod_cast hk
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)) (by positivity)

private def MomentEstimate (L : ℕ) (β : ℝ≥0) (θ : Freq) (P : ℝ) :=
  let u := normalizedMark L β θ
  let y := F22.psiAtFrequency L β θ
  let s (k : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ k : ℂ) * u A)
  ‖s 1 - (y:ℂ)‖ + ‖s 2 - ((y*(1+2*y) : ℝ):ℂ)‖ ≤ P * flowLambda L β ^ (0.00002:ℝ)

private def CapEstimate (L : ℕ) (β : ℝ≥0) (θ : Freq) (M : ℝ) :=
  ∀ k : ℕ, k ≤ 2 → ‖scalar L β θ (radius L β) k -
    (∑' A : Shape, (wt L β A : ℂ) * conj (normalizedMark L β θ A.1) *
      (normalizedVolume L β A.1 : ℂ)^k * normalizedMark L β θ A.1)‖ ≤
        M * flowLambda L β ^ (1:ℝ)

private noncomputable abbrev scalarCost (B M P : ℝ) := 4*B + M + P

private theorem swap_scalar {X C H B M P : ℝ} (h : Setup L β m X C H)
    (hB : 0 < B) (hM : 0 < M) (hP : 0 < P)
    (hbad : badProb L β ≤ ENNReal.ofReal (B * flowLambda L β ^ (59/100:ℝ)))
    (θ : Freq) (hθ : θ ∈ smallBall L β) (hn : Near L β P)
    (hv : MomentEstimate L β θ P) (hc : CapEstimate L β θ M)
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ 2)
    {f : Finset Site → ℝ≥0∞} (hf : ∀ A, f A ≤ vol L β k A) (x y : ℂ) :
    let s := fun g => (score L β θ (keep L β k g)).toReal
    let v := poly k (F22.psiAtFrequency L β θ)
    ‖(s f:ℂ)*x - ((score L β θ f).toReal:ℂ)*y‖ ≤
      ‖(s (vol L β k):ℂ)*x - (v:ℂ)*y‖ +
        2*(scalarCost B M P * flowLambda L β ^ (0.00002:ℝ))*‖y‖ := by
  intro s v
  have hξ := h.hξ
  have hd := h.hd
  have hd1 := h.hd1
  have hu : 1 ≤ flowLambda L β ^ (-0.000002:ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num)
  have hs := pow_le_pow_left₀ (show 0 ≤ torusFreqNorm θ * corrLength L β by unfold torusFreqNorm; positivity)
    (show torusFreqNorm θ * corrLength L β ≤ flowLambda L β ^ (-0.000001:ℝ) from hθ) 2
  rw [← Real.rpow_mul_natCast hd.le] at hs
  norm_num only [Nat.cast_ofNat,show (-0.000001:ℝ)*2 = -0.000002 by norm_num] at hs
  have hr := score_removed h.hb θ hd hd1 hB hbad (by linarith only [hu,hs,(abs_le.mp (hn θ hθ).1).2]) hk'
  have ht := hc k hk'
  rw [cap_bracket h.hb, vol_bracket h.hb,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at ht
  have hd' := (abs_le.mp ht).1
  have hmo : |(score L β θ (vol L β k)).toReal - v| ≤ P * flowLambda L β ^ (0.00002:ℝ) := by
    unfold MomentEstimate at hv
    dsimp only at hv
    rw [volume_score h.hb θ 1,volume_score h.hb θ 2, ← Complex.ofReal_sub,← Complex.ofReal_sub,
      Complex.norm_real,Complex.norm_real, Real.norm_eq_abs,Real.norm_eq_abs] at hv
    rcases (by omega : k=1 ∨ k=2) with rfl|rfl
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans hv
    · have he : v = F22.psiAtFrequency L β θ * (1+2*F22.psiAtFrequency L β θ) := by
        simp [v,poly]; ring
      rw [he]; exact (le_add_of_nonneg_left (abs_nonneg _)).trans hv
  obtain ⟨h₁,h₂,h₃⟩ := cut_loss hf h.hb θ
  have h₄ := (cut_loss (k:=k) (f:=vol L β k) (fun _ => le_rfl) h.hb θ).2.1
  have h₅ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num : (0.00002:ℝ) ≤ 1)) hM.le
  apply scalar_replace ENNReal.toReal_nonneg h₁ _ _ le_rfl
  · rw [abs_le]; unfold scalarCost
    constructor <;> linarith only [h₂,h₃,hr,hd',h₅,mul_pos hP (Real.rpow_pos_of_pos hd (0.00002:ℝ))]
  · rw [abs_le]; unfold scalarCost
    constructor <;> linarith only [h₄,hr,hd',h₅,(abs_le.mp hmo).1,(abs_le.mp hmo).2]

private noncomputable abbrev vertexK (L : ℕ) (β : ℝ≥0) (θ : Freq) (G : Finset (Fin m))
    (c : Fin m → ℂ) (K : Fin m → Kernel) (a : Fin m → ℕ)
    (e : Fin m → Finset Site → ℝ≥0∞) (i : Fin m) :=
  mask L β (cutLevel L β) (fun A => ((capped L β (a i) (e i) A.val).toReal : ℂ))
    (if i ∈ G then rk L β θ (c i) else K i)
private theorem vertex (hm : 2 ≤ m) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (G : Finset (Fin m)) (c : Fin m → ℂ) (K : Fin m → Kernel)
    (a : Fin m → ℕ) (l : Fin m) (hl : l ∈ G) (hp : ∀ i : Fin m, i+1=l → i ∈ G) :
    ∃ x : ℂ, ∀ e : Fin m → Finset Site → ℝ≥0∞, (∀ i, i ≠ l → e i = vol L β (a i)) →
      (∀ A, e l A ≤ vol L β (a l) A) →
      Summable (terms L β (vertexK L β θ G c K a e)) →
      (∑' A, terms L β (vertexK L β θ G c K a e) A) =
        ((score L β θ (keep L β (a l) (e l))).toReal:ℂ)*x := by
  let Y := {i : Fin m // i ≠ l} → Shape
  let good (A : Shape) := boundaryOverlapWeight L β A.val ≤ cutLevel L β
  let u (A : Shape) := normalizedMark L β θ A.val
  let X (i : Fin m) (B : Y) : Shape := if hi : i = l then ⟨{0},by simp⟩ else B ⟨i,hi⟩
  let out (i : Fin m) (A : Shape) := if i=l then 1 else
    (wt L β A : ℂ) * ((capped L β (a i) (vol L β (a i)) A.val).toReal : ℂ)
  let part (i : Fin m) (A : Shape) := if i=l then 1 else u A
  let rest (B : Y) i :=
    let A := X i B
    let C := X (i+1) B
    if (i=l ∨ good A) ∧ (i+1=l ∨ good C) then out i A *
      (if i ∈ G then c i * part i A * conj (part (i+1) C) else K i A C) else 0
  let R (B : Y) := ∏ i, rest B i
  refine ⟨∑' B, R B, ?_⟩
  intro e he hel hs
  let q := keep L β (a l) (e l)
  let left A := (wt L β A : ℂ) * ((q A.val).toReal : ℂ) * u A
  let right A := if good A then conj (u A) else 0
  let F A := left A * right A
  have hA (A : Fin m → Shape) :
      terms L β (vertexK L β θ G c K a e) A = F (A l) * R (fun i => A i) := by
    let B : Y := fun i => A i
    have hi (i : Fin m) :
        (wt L β (A i) : ℂ) * vertexK L β θ G c K a e i (A i) (A (i+1)) =
          ((if i = l then left (A i) else 1) * (if i+1 = l then right (A (i+1)) else 1)) * rest B i := by
      have hx (j : Fin m) (hj : j ≠ l) : X j B = A j := dite_eq_right hj
      by_cases h : i = l
      · subst i
        have hj : l+1 ≠ l := by
          intro h
          have hz : (1 : Fin m) = 0 := add_left_cancel (a := l) (by simpa only [add_zero] using h)
          have := congrArg Fin.val hz
          simp [Nat.mod_eq_of_lt (show 1 < m by omega)] at this
        by_cases ha : good (A l) <;> by_cases hc : good (A (l+1)) <;>
          simp [vertexK,hl,mask,sandwich,rk,left,right,q,keep,rest,out,part,hx _ hj,hj,← show
            ∀ A, good A = (boundaryOverlapWeight L β A.val ≤ cutLevel L β) from fun _ => rfl,ha,hc,u]; ring
      by_cases hj : i+1 = l
      · by_cases ha : good (A i) <;> by_cases hc : good (A l) <;>
          simp [vertexK,hp i hj,mask,sandwich,rk,right,rest,out,part,hx _ h,hj,h,he i h,← show
            ∀ A, good A = (boundaryOverlapWeight L β A.val ≤ cutLevel L β) from fun _ => rfl,ha,hc,u]; ring
      simp only [vertexK,mask,sandwich,rest,out,part,hx _ h,hx _ hj,hj,h,false_or,ite_false,good,u,he i h]
      split_ifs <;> ring
    simp only [terms,hi,Finset.prod_mul_distrib]
    have hh := Equiv.prod_comp (Equiv.addRight (1 : Fin m)) (fun i => if i = l then right (A i) else 1)
    simp only [Equiv.coe_addRight] at hh
    erw [hh]
    simp [F,R,B]
  rw [funext hA] at hs
  simp_rw [hA]
  rw [tsum_vertex_factor l F R hs]
  congr 1
  have hq A : q A ≤ vol L β (a l) A := by
    unfold q keep capped; split_ifs; exact hel A; all_goals exact bot_le
  refine Eq.trans ?_ (score_eq hb θ (score_finite hb θ hq))
  refine tsum_congr fun A => ?_
  by_cases h : boundaryOverlapWeight L β A.val ≤ cutLevel L β <;>
    simp only [F,left,right,good,u,q,keep,h,ite_true,ite_false,ENNReal.toReal_zero,Complex.ofReal_zero] <;> ring

private structure Rows (m : ℕ) [NeZero m] where
  a : Fin m → ℕ
  b : Fin m → ℕ
  J : Finset (Fin m)
  t : Fin m → ℕ → ℝ≥0
  hab : ∀ i, a i ≤ 2 ∧ b i ≤ 2
  hn : (∑ i, (a i + b i)) ≤ 4
  hr : 4 * (∑ i, (a i + b i)) + 1408 ≤ 2*m
  hJ : J.card ≤ 3
  sep : ∀ i ∈ J, a i = 0 ∧ a (i+1) = 0 ∧ b i = 0 ∧ i+1 ∉ J
  ht : ∀ i n, t i n ≤ 1
  hout : ∀ i ∉ J, ∀ n, t i n = 1

private noncomputable abbrev Rows.co (R : Rows m) (L : ℕ) (β : ℝ≥0) (θ : Freq) i :=
  if R.b i = 0 then (psi L β θ:ℂ) else markRayleigh L β θ ^ 2 * scalar L β θ (radius L β) (R.b i)

private noncomputable abbrev Rows.headK (R : Rows m) (L : ℕ) (β : ℝ≥0)
    (θ : Freq) (e : Fin m → Finset Site → ℝ≥0∞) :=
  vertexK L β θ R.Jᶜ (R.co L β θ)
    (fun i => act L β θ (radius L β) (R.b i) (R.t i)) R.a e
private noncomputable abbrev Rows.parent (R : Rows m) (L : ℕ) (β : ℝ≥0) (θ : Freq) :=
  ∑' A, terms L β (R.headK L β θ (fun i => vol L β (R.a i))) A

private theorem Rows.summable (R : Rows m) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hL : 1 ≤ L)
    (hd : 0 < flowLambda L β) (θ : Freq) (e : Fin m → Finset Site → ℝ≥0∞)
    (he : ∀ i A, e i A ≤ vol L β (R.a i) A) :
    Summable (terms L β (R.headK L β θ e)) := by
  have hr : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  have hk (i : Fin m) : Bdd (R.headK L β θ e i) := by
    apply Bdd.masked _ _ (pow_nonneg hr (R.a i))
    · intro A
      rw [Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg hr _) ((capped_le (he i) _).trans (capWeight_le hr _ _))
    split_ifs
    · exact rk_bdd ..
    · exact act_bdd hL hb θ hr _ _ (R.ht i)
  choose D hD h using hk
  exact (bounded_cycle_summable (wt L β) (fun _ => ENNReal.toReal_nonneg) (shapeWeight_sum hb).summable
    (R.headK L β θ e) (∑ i, D i) (fun i x y => (h i x y).trans
      (Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ _)))).of_norm

private theorem Rows.main_eq (R : Rows m) (hd : 0 < flowLambda L β)
    (e : Fin m → Finset Site → ℝ≥0∞) (he : ∀ i A, e i A ≤ vol L β (R.a i) A)
    (he' : ∀ i A (z : Site), e i (z +ᵥ A) = e i A) :
    ∃ W : WordData L β m,
      W.trace = cappedTrace L β R.a R.b e (fun i => vol L β (R.b i)) R.t ∧
      W.S ⊆ R.Jᶜ ∧
      (∀ i ∈ R.Jᶜ, i ∉ W.S → (∀ A, W.o i A ≤ vol L β (W.b i) A) ∧ (∀ n, W.t i n = 1)) ∧
      ∀ θ, W.main θ R.Jᶜ = ∑' A, terms L β (R.headK L β θ e) A := by
  let W := mkWord hd R.a R.b R.J e (fun i => vol L β (R.b i)) R.t R.hr R.hJ R.hn he
    (fun _ _ => le_rfl) R.ht R.hout
    (fun i hi _ A => by simp [vol,Auxiliary170.volumeMark,hi]) he'
    (fun i A z => by simp [vol,Auxiliary170.volumeMark,normalizedVolume])
  have hs (i) : i ∈ W.S ↔ R.b i = 0 ∧ i ∉ R.J := by
    change i ∈ Finset.univ.filter (fun j => R.b j = 0 ∧ j ∉ R.J) ↔ _
    simp
  refine ⟨W,rfl,fun i hi => Finset.mem_compl.mpr ((hs i).mp hi).2,
    fun i hi _ => ⟨?_,R.hout i (Finset.mem_compl.mp hi)⟩,?_⟩
  · intro A
    change capWeight L β (radius L β) (R.b i) A ≤ vol L β (R.b i) A
    unfold capWeight;split_ifs;exact le_rfl;exact bot_le
  intro θ
  have heq : W.mainK θ R.Jᶜ = R.headK L β θ e := by
    funext i
    rw [WordData.mainK, Rows.headK,vertexK]
    split_ifs with h
    · have hco : W.coeff θ i = R.co L β θ i := by
        have ho : W.o i = capWeight L β (radius L β) (R.b i) := rfl
        simp only [WordData.coeff,Rows.co,hs,Finset.mem_compl.mp h,not_false_eq_true,and_true,ho,bracket,scalar,
          capWeight_cast,cm]
      rw [WordData.leadK,hco];rfl
    rfl
  rw [WordData.main,heq]

private theorem Rows.draft_eq (R : Rows m) (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) :
    let mark := cm L β (radius L β)
    let u (A : Shape) := normalizedMark L β θ A.1
    let good (A : Shape) := boundaryOverlapWeight L β A.1 ≤ cutLevel L β
    let actual (i : Fin m) (A C : Shape) := ∑' z : Site, mFourier z θ * markedContactKernel L β
      (fun η E x y => finLift (mark (R.b i)) E * (R.t i (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
        ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
    let lead (i : Fin m) (A C : Shape) :=
      if i ∈ R.J then actual i A C else
        (if R.b i = 0 then ((profilePsi (Auxiliary727.freq L β θ)^2:ℝ):ℂ)
         else markRayleigh L β θ ^ 2 * scalar L β θ (radius L β) (R.b i)) * u A * conj (u C)
    R.parent L β θ = ∑' A, terms L β (fun i X Y =>
      if good X ∧ good Y then mark (R.a i) X.1 * lead i X Y else 0) A := by
  intro mark u good actual lead
  have hcast i (A : Shape) : ((capped L β (R.a i) (vol L β (R.a i)) A.1).toReal : ℂ) =
      mark (R.a i) A.1 := capWeight_cast ..
  have hact i (A C : Shape) : act L β θ (radius L β) (R.b i) (R.t i) A C = actual i A C :=
    cappedBlock_eq hL hb _ _ _ (R.ht i) _ _ _
  refine tsum_congr fun A => Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ R.J <;>
    simp only [Rows.headK,vertexK, Finset.mem_compl, hi, not_true_eq_false, not_false_eq_true,
      ite_true,ite_false, mask,sandwich, hcast, hact,good,lead,Rows.co,psi,Auxiliary727.psi_eq,rk,u]

private abbrev Profiles (m : ℕ) := Fin m → Vec → ℝ
private def Rows.ProfilesOK (R : Rows m) (p : Profiles m) :=
  ∀ i ∈ R.J, Measurable (p i) ∧ ∀ z, 0 ≤ p i z ∧ p i z ≤ 1

private noncomputable abbrev Rows.model (R : Rows m) (p : Profiles m) (z : Vec) :=
  profilePsi z ^ (2*m) * (∏ i, poly (R.a i) (profilePsi z) * poly (R.b i) (profilePsi z)) *
    ∏ i ∈ R.J, p i z
private noncomputable abbrev Rows.other (R : Rows m) (l : Fin m) (p : Profiles m) (z : Vec) :=
  profilePsi z ^ (2*m) * (∏ i ∈ Finset.univ.erase l, poly (R.a i) (profilePsi z)) *
    (∏ i, poly (R.b i) (profilePsi z)) * ∏ i ∈ R.J, p i z
private theorem Rows.model_eq (R : Rows m) (l : Fin m) (p : Profiles m) (z : Vec) :
    R.model p z = poly (R.a l) (profilePsi z) * R.other l p z := by
  unfold Rows.model Rows.other
  rw [Finset.prod_mul_distrib,← Finset.mul_prod_erase _ (fun i => poly (R.a i) (profilePsi z)) (Finset.mem_univ l)]
  ring
private theorem Rows.other_bound (R : Rows m) (l : Fin m) (p : Profiles m) (hp : R.ProfilesOK p) :
    Measurable (R.other l p) ∧ ∀ z, ‖R.other l p z‖ ≤ profilePsi z ^ (2*m) * 9^m := by
  let a i := if i = l then 0 else R.a i
  have he (z : Vec) : (∏ i, poly (a i) (profilePsi z)) =
      (∏ i ∈ Finset.univ.erase l, poly (R.a i) (profilePsi z)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), show poly (a l) (profilePsi z) = 1 by simp [a,poly],one_mul]
    exact Finset.prod_congr rfl fun i hi => by simp [a,(Finset.mem_erase.mp hi).1]
  have hh := model_bounds a R.b R.J p hp
  change Measurable (fun z => profilePsi z ^ (2*m) *
    (∏ i, poly (a i) (profilePsi z) * poly (R.b i) (profilePsi z)) * ∏ i ∈ R.J, p i z) ∧
    ∀ z, ‖profilePsi z ^ (2*m) * (∏ i, poly (a i) (profilePsi z) * poly (R.b i) (profilePsi z)) *
      ∏ i ∈ R.J, p i z‖ ≤ profilePsi z ^ (2*m) * 9^m at hh
  simpa only [Rows.other,Finset.prod_mul_distrib,he,← mul_assoc] using hh

private noncomputable abbrev shaped (L : ℕ) (β : ℝ≥0) (f : Finset Site → ℝ≥0∞)
    (y : Vec → ℝ) (θ : Freq) : ℂ := ((score L β θ f).toReal * y (Auxiliary727.freq L β θ) : ℝ)
private noncomputable abbrev transferCost (m : ℕ) (B M P : ℝ) :=
  2*scalarCost B M P * 9^m * 24^4

private theorem Rows.transfer (R : Rows m) {X C H B M P : ℝ} (h : Setup L β m X C H)
    (hB : 0 < B) (hM : 0 < M) (hP : 0 < P)
    (hbad : badProb L β ≤ ENNReal.ofReal (B * flowLambda L β ^ (59/100:ℝ)))
    (θ : Freq) (hθ : θ ∈ smallBall L β) (hn : Near L β P)
    (hv : MomentEstimate L β θ P) (hc : CapEstimate L β θ M)
    (p : Profiles m) (hp : R.ProfilesOK p) (l : Fin m) (hl : 0 < R.a l)
    (f : Finset Site → ℝ≥0∞) (hf : ∀ A, f A ≤ vol L β (R.a l) A) :
    let e i := if i = l then f else vol L β (R.a i)
    ‖(∑' A, terms L β (R.headK L β θ e) A) - shaped L β f (R.other l p) θ‖ ≤
      ‖R.parent L β θ - (R.model p (Auxiliary727.freq L β θ) : ℂ)‖ +
        transferCost m B M P * flowLambda L β ^ (0.00002:ℝ) * major L β θ := by
  intro e
  have he i A : e i A ≤ vol L β (R.a i) A := by unfold e; split_ifs with h;exact h ▸ hf A;exact le_rfl
  have hne : l ∈ R.Jᶜ := Finset.mem_compl.mpr (fun hi => hl.ne' (R.sep l hi).1)
  have hprev (i : Fin m) (hi : i+1=l) : i ∈ R.Jᶜ := Finset.mem_compl.mpr (fun h => hl.ne' (hi ▸ (R.sep i h).2.1))
  have hm : 704 ≤ m := by have := R.hr;omega
  obtain ⟨x,hx⟩ := vertex (by omega : 2 ≤ m) h.hb θ _ (R.co L β θ)
    (fun i => act L β θ (radius L β) (R.b i) (R.t i)) R.a l hne hprev
  have hf' := hx e (fun i hi => by simp [e,hi]) (he l) (R.summable h.hb h.hL h.hd θ e he)
  rw [show e l = f by simp [e]] at hf'
  have hfull := hx (fun i => vol L β (R.a i)) (fun _ _ => rfl) (fun _ => le_rfl)
    (R.summable h.hb h.hL h.hd θ _ (fun _ _ => le_rfl))
  let z := Auxiliary727.freq L β θ
  have hh := swap_scalar h hB hM hP hbad θ hθ hn hv hc hl (R.hab l).1 hf x (R.other l p z)
  rw [show (∑' A, terms L β (R.headK L β θ e) A) = _ from hf',
    show R.parent L β θ = _ from hfull, R.model_eq l p,shaped,Complex.ofReal_mul (score L β θ f).toReal _,Complex.ofReal_mul (poly _ _) _]
  rw [Auxiliary727.psi_eq] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  have ht : 0 ≤ scalarCost B M P := by unfold scalarCost;positivity
  have hd := h.hd
  rw [Complex.norm_real]
  have hy : profilePsi z ^ (2*m) ≤ 24^4 * major L β θ := by
    have hy := psi_major h.hξ θ
    rw [psi, Auxiliary727.psi_eq, ← pow_mul] at hy
    exact (pow_le_pow_of_le_one (by unfold profilePsi;positivity)
      (by unfold profilePsi;rw [div_le_one (by positivity)];linarith [sq_nonneg ‖z‖]) (by omega : 2*2 ≤ 2*m)).trans hy
  exact (mul_le_mul_of_nonneg_left (((R.other_bound l p hp).2 z).trans
    (mul_le_mul_of_nonneg_right hy (by positivity))) (by positivity : 0 ≤ 2*(scalarCost B M P * flowLambda L β ^ (0.00002:ℝ)))).trans_eq
      (by unfold transferCost;ring)

private theorem Near.inv_le {P : ℝ} (hn : Near L β P) (θ : Freq) (hθ : θ ∈ smallBall L β) :
    (phi L β θ)⁻¹ ≤ 2 / profilePsi (Auxiliary727.freq L β θ) := by
  rw [← Auxiliary727.psi_eq,F22.psiAtFrequency,Auxiliary460.psi_eq,div_inv_eq_mul]
  linarith only [(abs_le.mp (hn θ hθ).1).2,sq_nonneg (torusFreqNorm θ * corrLength L β)]

private theorem measurable_freq (L : ℕ) (β : ℝ≥0) : Measurable (Auxiliary727.freq L β) := by
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_const.mul (measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc 1 (-(1 / 2))).measurable.comp (measurable_pi_apply i)))

private theorem Rows.shaped_integrable (R : Rows m) {P : ℝ} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : Near L β P) (l : Fin m) (p : Profiles m) (hp : R.ProfilesOK p)
    (f : Finset Site → ℝ≥0∞) (hf : ∀ A, f A ≤ vol L β (R.a l) A) :
    IntegrableOn (shaped L β f (R.other l p)) (smallBall L β) (nuMeasure L β) := by
  let E := ∑' A : Shape, prob L β A * f A.val
  have hE : E ≠ ⊤ := (scalar_fweight_finite hb (R.a l) f hf).ne
  have hother := R.other_bound l p hp
  have mi : MeasurableSet (smallBall L β) := measurableSet_le (Auxiliary386.freq_cont.measurable.mul_const _) measurable_const
  refine (integrable_const (2 * E.toReal * 9^m : ℝ)).mono' ?_ ?_
  · have hs : Measurable (fun θ => score L β θ f) := Measurable.tsum fun A =>
      ((measurable_u hb A.1).eNorm.pow_const (2:ℕ)).const_mul _
    exact (Complex.continuous_ofReal.measurable.comp
      (hs.ennreal_toReal.mul (hother.1.comp (measurable_freq L β)))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := nuMeasure L β) mi] with θ hθ
  let z := Auxiliary727.freq L β θ
  have hy : 0 < profilePsi z := by unfold profilePsi;positivity
  have hy' : profilePsi z ≤ 1 := by unfold profilePsi;rw [div_le_one (by positivity)];nlinarith
  have hs := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.mul_ne_top (by norm_num) hE)
    (ENNReal.ofReal_pos.mpr hy).ne') (pf_bound θ z (prob L β) (fun A => f A.val) (hn.inv_le θ hθ))
  rw [ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_ofReal hy.le,ENNReal.toReal_ofNat] at hs
  rw [shaped,Complex.norm_real,norm_mul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine (mul_le_mul hs (hother.2 z) (norm_nonneg _) (by positivity)).trans ?_
  have hpw : profilePsi z ^ (2*m) ≤ profilePsi z := by
    simpa using pow_le_pow_of_le_one hy.le hy' (show 1 ≤ 2*m by have := NeZero.pos m;omega)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left hpw (by positivity : 0 ≤ 2 * E.toReal / profilePsi z)).trans_eq (div_mul_cancel₀ _ hy.ne')

private noncomputable abbrev Rows.dom (R : Rows m) (L : ℕ) (β : ℝ≥0) (l : Fin m)
    (p : Profiles m) (f : Finset Site → ℝ≥0∞) (z : Vec) :=
  let θw : Freq := fun i => ((z i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
  profilePsi z ^ (2*m) * (score L β θw f).toReal *
    (∏ i ∈ Finset.univ.erase l, poly (R.a i) (profilePsi z)) *
    (∏ i, poly (R.b i) (profilePsi z)) * ∏ i ∈ R.J, p i z

private theorem Rows.shaped_integral (R : Rows m) {X C H : ℝ} (h : Setup L β m X C H)
    (hid : flowLambda L β = continuumC4 * (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6)))
    (l : Fin m) (p : Profiles m) (f : Finset Site → ℝ≥0∞) :
    (∫ θ in smallBall L β, shaped L β f (R.other l p) θ ∂nuMeasure L β) / (continuumC4 : ℂ) =
      ((∫ z in {z | ‖z‖ ≤ flowLambda L β ^ (-0.000001:ℝ)}, R.dom L β l p f z ∂omegaMeasure : ℝ) : ℂ) := by
  have hj := integral_inner_ball h.hξ _ (inner_ball_in_chart h.hb h.hξ h.hd h.hd1 hid) (R.dom L β l p f)
  have he : shaped L β f (R.other l p) = fun θ => (R.dom L β l p f (Auxiliary727.freq L β θ) : ℂ) := by
    funext θ
    have hh : (fun i => ((Auxiliary727.freq L β θ i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)) = θ := by
      funext i
      have hξ := h.hξ
      simp [Auxiliary727.freq,mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi * corrLength L β ≠ 0), AddCircle.coe_equivIoc]
    dsimp only [shaped,Rows.dom,Rows.other]
    rw [hh]
    congr 1
    ring
  rw [he,integral_complex_ofReal,← Complex.ofReal_div]
  exact congrArg Complex.ofReal hj

private noncomputable abbrev Rows.draft (R : Rows m) (L : ℕ) (β : ℝ≥0) (θ : Freq) :=
    let mark := cm L β (radius L β)
    let u (A : Shape) := normalizedMark L β θ A.1
    let good (A : Shape) := boundaryOverlapWeight L β A.1 ≤ cutLevel L β
    let actual (i : Fin m) (A C : Shape) := ∑' z : Site, mFourier z θ * markedContactKernel L β
      (fun η E x y => finLift (mark (R.b i)) E * (R.t i (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
        ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
    let lead (i : Fin m) (A C : Shape) :=
      if i ∈ R.J then actual i A C else
        (if R.b i = 0 then ((profilePsi (Auxiliary727.freq L β θ)^2:ℝ):ℂ)
         else markRayleigh L β θ ^ 2 * scalar L β θ (radius L β) (R.b i)) * u A * conj (u C)
    ∑' A, terms L β (fun i X Y =>
      if good X ∧ good Y then mark (R.a i) X.1 * lead i X Y else 0) A

private noncomputable abbrev Rows.leading (R : Rows m) (L : ℕ) (β : ℝ≥0) (θ : Freq) :=
  ∏ i, scalar L β θ (radius L β) (R.a i) *
    (if i ∈ R.J then clusterInner L β (normalizedMark L β θ)
      (markedBlock L β (fun η _ x y => (R.t i (pivotalDist η x y) : ℂ)) (normalizedMark L β θ))
     else if R.b i = 0 then ((profilePsi (Auxiliary727.freq L β θ) ^ 2 : ℝ):ℂ)
     else markRayleigh L β θ ^ 2 * scalar L β θ (radius L β) (R.b i))

private theorem Rows.parent_error (R : Rows m) {X C H M ε : ℝ} (h : Setup L β m X C H)
    (hM : 0 < M) (hε : 0 ≤ ε) (p : Profiles m) (hp : R.ProfilesOK p)
    (hq : (∫⁻ θ in ball L β, ‖R.draft L β θ - R.leading L β θ‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (M * flowLambda L β ^ (59/200-7/128-((∑ i, (R.a i + R.b i) : ℕ):ℝ)/28800)))
    (hi : (∫⁻ θ in smallBall L β, ‖R.leading L β θ - (R.model p (Auxiliary727.freq L β θ):ℂ)‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (M * (ε + flowLambda L β ^ (0.00002:ℝ)))) :
    (∫⁻ θ in smallBall L β, ‖R.parent L β θ - (R.model p (Auxiliary727.freq L β θ):ℂ)‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (2*M*(ε + tol L β)) := by
  have mw := measurable_freq L β
  have mp : Measurable (fun θ => profilePsi (Auxiliary727.freq L β θ)) := by unfold profilePsi;fun_prop
  have ml : Measurable (R.leading L β) := by
    have ms k : Measurable fun θ => scalar L β θ (radius L β) k := Measurable.tsum fun A =>
      (((measurable_const.mul (Complex.continuous_conj.measurable.comp (measurable_u h.hb A.1))).mul_const _).mul
        (measurable_u h.hb A.1))
    refine Finset.measurable_prod _ fun i _ => (ms _).mul ?_
    split_ifs
    · exact measurable_me h.hb _
    · exact Complex.continuous_ofReal.measurable.comp (mp.pow_const _)
    · exact ((measurable_rayleigh h.hL h.hb).pow_const _).mul (ms _)
  have mm : Measurable (fun θ => (R.model p (Auxiliary727.freq L β θ):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((model_bounds R.a R.b R.J p hp).1.comp mw)
  have hd := h.hd
  refine (lintegral_mono (μ := (nuMeasure L β).restrict (smallBall L β)) (fun θ =>
    show ‖R.parent L β θ - (R.model p (Auxiliary727.freq L β θ):ℂ)‖ₑ ≤ ‖R.draft L β θ - R.leading L β θ‖ₑ +
      ‖R.leading L β θ - (R.model p (Auxiliary727.freq L β θ):ℂ)‖ₑ from by
        rw [show R.parent L β θ = R.draft L β θ from R.draft_eq h.hL h.hb θ,
          ← sub_add_sub_cancel (R.draft L β θ) (R.leading L β θ) ((R.model p (Auxiliary727.freq L β θ)):ℂ)]
        exact eNorm_add_le ..)).trans ?_
  erw [lintegral_add_right _ (ml.sub mm).eNorm]
  refine (add_le_add ((lintegral_mono_set (μ := nuMeasure L β) (f:=fun θ =>
    ‖R.draft L β θ - R.leading L β θ‖ₑ) (inside_wide hd h.hd1)).trans hq) hi).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hn : ((∑ i, (R.a i + R.b i) : ℕ):ℝ) ≤ 4 := by exact_mod_cast R.hn
  rw [two_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le hε
    (Real.rpow_le_rpow_of_exponent_ge hd h.hd1 (by linarith only [hn]))) hM.le)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Real.rpow_le_rpow_of_exponent_ge hd h.hd1 (by norm_num))) hM.le)

end Auxiliary2975.AlternatingMarkedTraceProfiles
end Z6
end
