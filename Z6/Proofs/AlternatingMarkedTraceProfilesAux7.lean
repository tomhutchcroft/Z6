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
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux4
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux6
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import Z6.Assembly.PhiBounds

/-! # Rank expansion with dominated multipliers -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2975.AlternatingMarkedTraceProfiles

open Auxiliary2974.WideBallTraceWordExpansion

open Auxiliary1208
variable {L m : ℕ} [NeZero m] {β : ℝ≥0}

private def ContactAt (L : ℕ) (β : ℝ≥0) (θ : Freq) (r : ℝ) :=
  ∀ w ∈ clusterHilbert L β θ, sq L β (fun A =>
    contactOperator L β (cut L β (cutLevel L β) w) A - rankRight L β (cutLevel L β) θ w A) ≤
    ENNReal.ofReal (r^2) * sq L β w

private noncomputable abbrev cpCost (c : ℝ) := ((2 * (c+1)) + 2 * (2 * (c+1) + c)) * c

private theorem compression (hL : 1 ≤ L) (hb₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : Freq} {c e : ℝ} (hc : 0 < c) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hz : ContactAt L β 0 (c*e)) (ht : ContactAt L β θ (c*e))
    (hw : F22.operatorProfileError L β 0 ≤ ENNReal.ofReal (cpCost c * e)) :
    Compression L β θ (cutLevel L β) (4 * cpCost c * e) := by
  let a := cutLevel L β
  let r := cpCost c * e
  have hr : 0 ≤ r := by unfold r cpCost; positivity
  have hP (k : Freq) (hk : ContactAt L β k (c*e)) {f : Mark} {b : ℝ≥0}
      (hf : ∀ A : Shape, ‖f A.1‖ ≤ b) (hfc : IsCovariant (k-k) f)
      (v : Mark) (hv : v ∈ clusterHilbert L β k) :
      let u := normalizedMark L β k
      let s := markRayleigh L β k * markRayleigh L β k * clusterInner L β u (fun E => f E * u E)
      sq L β (fun A => cut L β a (contactOperator L β (fun E => f E * contactOperator L β (cut L β a v) E)) A -
        s * cut L β a u A * clusterInner L β (cut L β a u) v) ≤ ENNReal.ofReal ((b*r)^2) * sq L β v := by
    intro u s
    have h := product_compression hL hβ (a:=a) (D:=2*(c+1)) (by positivity) (mul_nonneg hc.le he)
      (fun _ hv => uniform_contact hL hβ hc.le he he1 hz hv) hk hk hc.le
      (mul_le_of_le_one_right hc.le he1) hf hfc hv
    rw [show (b:ℝ)*r = (2*(c+1)+2*(2*(c+1)+c))*b*(c*e) by unfold r cpCost;ring]
    exact h
  have hzero := zero_gap hL hb₀ hβ (a:=a) hr hw (by
    intro w hw'
    have hφ := (phi_bounds hL hβ (0 : Freq)).2.2.1.trans_le (phi_bounds hL hβ (0 : Freq)).2.2.2
    simpa only [one_mul, mul_one, NNReal.coe_one, zero_rayleigh hL hβ,
      Auxiliary265.inner_normalizedMark_self hβ 0 hφ] using hP 0 hz (b:=1) (f:=fun _ => 1)
        (fun _ => by simp) (fun _ _ _ => by simp [mFourier_zero_at]) w hw')
  intro f b hfc hf v hv
  let Q := cut L β a
  let u := normalizedMark L β
  let B (g : Mark) := Q (markedBlock L β (fun _ E _ _ => f E) (Q g))
  let P (g : Mark) := Q (contactOperator L β (fun A => f A * contactOperator L β (Q g) A))
  let R (g : Mark) : Mark := fun A =>
    markRayleigh L β θ * markRayleigh L β θ * clusterInner L β (u θ) (fun E => f E * u θ E) *
      Q (u θ) A * clusterInner L β (Q (u θ)) g
  have hf' (A : Shape) := hf A.1 A.2
  have hbounded (w : Mark) (hw' : w ∈ clusterHilbert L β θ) (m : ℝ≥0)
      (hwm : ∀ A : Shape, ‖Q w A.1‖ ≤ m) :
      sq L β (fun A => B w A - R w A) ≤ ENNReal.ofReal (((4 * cpCost c * e)*b)^2) * sq L β w := by
    have hy := gap_bound hL hβ (by positivity) hzero hw' hf' hwm
    have heq : cut L β a (Path.gap L β f (Q w)) = fun A => P w A - B w A := by
      funext A; simp only [Path.gap,Q,B,P,cut]; split_ifs <;> simp
    rw [heq] at hy
    have rev (x y : Mark) : sq L β (fun A => x A - y A) = sq L β (fun A => y A - x A) := by
      simp only [Auxiliary1208.sq, ← ofReal_norm, norm_sub_rev (x _) (y _)]
    rw [rev] at hy
    have hp := hP θ ht hf' hfc w hw'
    rw [show 4*cpCost c*e*b = 2*(b*(2*r)) by unfold r; ring]
    refine join_sq hβ (by positivity) hy ?_
    rw [rev]
    exact hp.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (by positivity) (mul_le_mul_of_nonneg_left (by linarith : r ≤ 2*r) b.coe_nonneg) 2)) _)
  change sq L β (fun A => B v A - R v A) ≤ ENNReal.ofReal (((4 * cpCost c * e)*b)^2) * sq L β v
  have hclip (k : ℕ) : sq L β (clip k v) ≤ sq L β v := by
    apply Auxiliary265.volumeBiased_mono'
    intro A
    apply pow_le_pow_left' _ 2
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (clip_le k v A)
  have hQc (k : ℕ) : Q (clip k v) = clip k (Q v) := by
    funext A
    by_cases h : boundaryOverlapWeight L β A ≤ a <;> simp only [Q, cut, clip_apply, h, ite_true, ite_false, norm_zero, Nat.cast_nonneg]
  have hQv : sq L β (Q v) < ⊤ := (cut_le a v).trans_lt hv.2
  apply sq_limit hβ (v := fun k A => B (clip k v) A - R (clip k v) A)
  · intro A _
    have hBl : Tendsto (fun k => B (clip k v) A.1) atTop (𝓝 (B v A.1)) := by
      change Tendsto (fun k => if boundaryOverlapWeight L β A.1 ≤ a then
        markedBlock L β (fun _ E _ _ => f E) (Q (clip k v)) A.1 else 0) atTop
        (𝓝 (if boundaryOverlapWeight L β A.1 ≤ a then
          markedBlock L β (fun _ E _ _ => f E) (Q v) A.1 else 0))
      by_cases h : boundaryOverlapWeight L β A.1 ≤ a
      · simp only [h, ite_true, hQc]
        exact block_clip_tendsto hL hβ hf' (cut_cov a hv.1) hQv A
      · simp [h]
    have hRl : Tendsto (fun k => R (clip k v) A.1) atTop (𝓝 (R v A.1)) :=
      tendsto_const_nhds.mul (clip_inner hβ
        ((cut_le a (u θ)).trans_lt ((mark_fin hβ θ).trans_lt ENNReal.one_lt_top)) hv.2)
    exact hBl.sub hRl
  · intro k
    refine (hbounded (clip k v) ⟨clip_cov hv.1 k, (hclip k).trans_lt hv.2⟩ (k : ℝ≥0) ?_).trans ?_
    · intro A
      by_cases h : boundaryOverlapWeight L β A.1 ≤ a
      · simpa [Q, cut, h] using clip_bound k v A.1
      · simp [Q, cut, h]
    · exact mul_le_mul_right (hclip k) _

private noncomputable abbrev bracket (L : ℕ) (β : ℝ≥0) (θ : Freq)
    (o : Finset Site → ℝ≥0∞) :=
  ∑' A : Shape, (wt L β A : ℂ) * conj (normalizedMark L β θ A.1) *
    ((o A.1).toReal : ℂ) * normalizedMark L β θ A.1

private noncomputable abbrev WordData.coeff (W : WordData L β m) (θ : Freq) (i : Fin m) :=
  if i ∈ W.S then (psi L β θ : ℂ)
  else markRayleigh L β θ ^ 2 * bracket L β θ (W.o i)

private noncomputable abbrev WordData.leadK (W : WordData L β m) (θ : Freq) (i : Fin m) :=
  mask L β (cutLevel L β) (W.e i) (rk L β θ (W.coeff θ i))

private theorem WordData.lead_data (W : WordData L β m) (hd : 0 < flowLambda L β)
    (θ : Freq) (i : Fin m) : Bdd (W.leadK θ i) ∧ Cov θ (W.leadK θ i) := by
  refine ⟨(rk_bdd ..).masked _ (pow_nonneg (Real.rpow_nonneg hd.le _) _) (W.he i), ?_⟩
  intro A z C
  have hu : normalizedMark L β θ (shiftShape A z).val = mFourier z θ * normalizedMark L β θ A.val := by
    rw [shiftShape,Finset.coe_vadd_finset]; exact mark_cov θ _ A.1.finite_toSet z
  simp only [WordData.leadK,mask,sandwich,rk,good_shift,W.hse,hu]
  split_ifs <;> ring

private theorem WordData.ordinary_rank (W : WordData L β m) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < flowLambda L β) (θ : Freq) {i : Fin m} (hi : i ∈ W.S) :
    energy L β (W.leadK θ i) ≤ ENNReal.ofReal (W.D i * psi L β θ)^2 := by
  have h := (mask_energy (L:=L) (β:=β) (pow_nonneg (Real.rpow_nonneg hd.le _) _) (W.he i)
    (cutLevel L β) _).trans (mul_le_mul_right (rank_energy hb θ (W.coeff θ i)) _)
  rw [WordData.coeff,ite_eq_left hi, ← ofReal_norm,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),← mul_pow,← ENNReal.ofReal_mul (by positivity)] at h
  rw [WordData.D,(W.plain i hi).1,add_zero]
  simpa only [WordData.leadK, WordData.coeff, hi,ite_true] using h

private theorem WordData.marked_diff (W : WordData L β m) (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 < flowLambda L β)
    {θ : Freq} {r : ℝ} (hr : 0 ≤ r) (h : Compression L β θ (cutLevel L β) r)
    {i : Fin m} (hi : i ∉ W.S) (ho : ∀ A, W.o i A ≤ Auxiliary170.volumeMark L β (W.b i) A)
    (ht : ∀ n, W.t i n = 1) :
    Op L β θ (W.K θ i - W.leadK θ i) (W.D i * r) := by
  let o := W.o i
  let f := finLift fun A => ((o A).toReal : ℂ)
  have hR : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  let b : ℝ≥0 := ⟨_,pow_nonneg hR (W.b i)⟩
  have hf (A : Shape) : ‖f A.1‖ ≤ (b:ℝ) := by
    rw [show f A.val = _ from finLift_coe _ _, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal b.coe_nonneg (W.ho i _)
  have hc : IsCovariant (θ-θ) f := by
    intro A hA z
    rw [sub_self,mFourier_zero_at,one_mul,← hA.coe_toFinset,← Finset.coe_vadd_finset]
    simp only [f,o,finLift_coe,W.hso]
  let K := weightedBlock L β θ o (fun _ => 1)
  have he : K = coef L β θ f := by
    funext A C
    simp only [K,weightedBlock,coef,f]
    congr 1
    refine tsum_congr fun z => congrArg _ ?_
    simpa only [NNReal.coe_one, Complex.ofReal_one,mul_one,o] using
      (Auxiliary2974.WideBallTraceWordExpansion.weighted_contact_eq hL hb o (W.b i) ho
        (fun _ => 1) (fun _ => le_rfl) A.1 (z +ᵥ C.1)).symm
  have hk : Bdd K := by
    rw [he]
    refine ⟨b / flowG L β ^ 2,by positivity,fun A C => ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ b / flowG L β ^ 2), ofReal_norm]
    exact coef_bound hL hb θ _ _ hf _ _
  let u := normalizedMark L β θ
  have hu := (mark_fin hb θ).trans_lt ENNReal.one_lt_top
  have hs : bracket L β θ o = clusterInner L β u (fun E => f E * u E) := by
    rw [inner_sum hb hu ((size_bound hb b.coe_nonneg hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu))]
    exact tsum_congr fun A => by simp only [wt,f,finLift_coe,mul_assoc]
  have h' := error_op hL hb hk hf he _ (mul_nonneg hr b.coe_nonneg)
    (h f b hc (fun A ha => hf ⟨A,ha⟩)) (pow_nonneg hR _) (W.he i)
  rw [WordData.D,pow_add,show radius L β ^ W.a i * radius L β ^ W.b i * r =
    radius L β ^ W.a i * (r*b) by change _ * (b:ℝ) * r = _;ring]
  dsimp only [u,o] at hs
  convert h' using 1
  funext A C
  simp only [WordData.K,WordData.leadK,WordData.coeff,ite_eq_right hi,cell,mask,sandwich,
    Pi.sub_apply,show W.t i = fun _ => 1 from funext ht, K,hs,o,pow_two]
  split_ifs <;> ring

private noncomputable abbrev WordData.mainK (W : WordData L β m) (θ : Freq) (G : Finset (Fin m)) (i : Fin m) :=
  if i ∈ G then W.leadK θ i else W.K θ i
private noncomputable abbrev WordData.word (W : WordData L β m) (θ : Freq) (G S : Finset (Fin m)) (i : Fin m) :=
  if i ∈ S then W.K θ i - W.mainK θ G i else W.mainK θ G i
private noncomputable abbrev WordData.main (W : WordData L β m) (θ : Freq) (G : Finset (Fin m)) :=
  ∑' A, terms L β (W.mainK θ G) A
private def WordData.Valid (W : WordData L β m) (θ : Freq) (G : Finset (Fin m)) (r : ℝ) :=
  W.S ⊆ G ∧ ∀ i ∈ G, i ∉ W.S →
    (∀ A, W.o i A ≤ Auxiliary170.volumeMark L β (W.b i) A) ∧ (∀ n, W.t i n = 1) ∧ Compression L β θ (cutLevel L β) r
private theorem WordData.word_data (W : WordData L β m) (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 < flowLambda L β)
    (h0 : Op L β 0 (ordinaryCut L β 0) 2) (θ : Freq) (G S : Finset (Fin m)) (i : Fin m) :
    Bdd (W.word θ G S i) ∧ Cov θ (W.word θ G S i) := by
  obtain ⟨ha,hc,-⟩ := W.data hL hb hd h0 θ i
  have hk : Bdd (W.mainK θ G i) ∧ Cov θ (W.mainK θ G i) := by
    unfold WordData.mainK; split_ifs; exact W.lead_data hd θ i; exact ⟨ha,hc⟩
  unfold WordData.word
  split_ifs
  · refine ⟨ha.sub hk.1, fun A z C => ?_⟩
    rw [Pi.sub_apply,Pi.sub_apply,hc,hk.2,← mul_sub]; rfl
  exact hk

private theorem WordData.word_op (W : WordData L β m) (hL : 1 ≤ L) (hb₀ : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hd : 0 < flowLambda L β)
    (h0 : Op L β 0 (ordinaryCut L β 0) 2) {θ : Freq} {G : Finset (Fin m)}
    {C e U : ℝ} (hC : 2 ≤ C) (he : 0 ≤ e) (he1 : e ≤ 1) (hu : 1 ≤ U)
    (hg : 1/flowG L β^2 ≤ U) (hp : F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C*e^2))
    (hv : W.Valid θ G (C*e)) (S : Finset (Fin m)) (i : Fin m) :
    let D := 2*C*W.D i
    Op L β θ (W.word θ G S i) (D * rate e (i ∈ W.S) (i ∈ S)) ∧
      (i ∈ W.S → energy L β (W.word θ G S i) ≤ ENNReal.ofReal (D * if i ∈ S then U else psi L β θ)^2) := by
  intro D
  have hc : 0 ≤ C := by linarith
  have hr : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  have hi : 0 ≤ W.D i := pow_nonneg hr _
  have hD : C*W.D i ≤ D := by dsimp [D]; nlinarith [mul_nonneg hc hi]
  have hd' : W.D i ≤ D := (le_mul_of_one_le_left hi (by linarith : 1 ≤ C)).trans hD
  obtain ⟨hk,_,ha⟩ := W.data hL hb hd h0 θ i
  by_cases hs : i ∈ W.S
  · have hm := W.ordinary_rank hb hd θ hs
    have hd₂ : W.D i = radius L β ^ W.a i := by rw [WordData.D,(W.plain i hs).1,add_zero]
    simp only [WordData.word, WordData.mainK, hv.1 hs, ite_true, rate, hs]
    have hl := (psi_le L β θ).trans hu
    split_ifs with h
    · have eq : W.K θ i - W.leadK θ i = mask L β (cutLevel L β) (W.e i)
          (ordinaryBlock L β θ - rk L β θ (psi L β θ)) := by
        funext A B
        simp only [WordData.K,cell,WordData.leadK,WordData.coeff,hs,ite_true,(W.plain i hs).2.1,
          (W.plain i hs).2.2,ordinaryBlock,mask,sandwich,Pi.sub_apply]; split_ifs <;> ring
      rw [eq]
      refine ⟨(ordinary_err hL hb₀ hb (by positivity) hp _ (pow_nonneg hr _) (W.he i)).mono ?_, fun _ => ?_⟩
      · rw [← hd₂,mul_left_comm,← mul_assoc]; gcongr
      have hψ := rank_energy hb θ (psi L β θ)
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hψ
      refine (mask_energy (pow_nonneg hr _) (W.he i) _ _).trans ((mul_le_mul_right (en_diff
        ((bare_energy hL hb θ).trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hg) _))
        (hψ.trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hl) _))) _).trans ?_)
      rw [← mul_pow, ← ENNReal.ofReal_mul (pow_nonneg hr _), ← hd₂,mul_left_comm,← mul_assoc]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hC hi).trans hD) (by linarith))) _
    · rw [mul_one]
      have h' := hm.trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hd' (sq_nonneg _))) _)
      exact ⟨(from_energy h').mono (mul_le_of_le_one_right (hi.trans hd') (psi_le ..)),fun _ => h'⟩
  have he' : Op L β θ (W.K θ i - W.mainK θ G i) (C*W.D i*e) := by
    unfold WordData.mainK
    split_ifs with hg'
    · obtain ⟨ho,ht,hc'⟩ := hv.2 i hg' hs
      rw [mul_comm C, mul_assoc]
      exact W.marked_diff hL hb hd (by positivity) hc' hs ho ht
    · rw [sub_self]
      intro v _ _ _
      simp [Auxiliary77.operate,squareSize]
  simp only [WordData.word,rate,hs,ite_false,false_implies,and_true]
  split_ifs
  · exact he'.mono (mul_le_mul_of_nonneg_right hD he)
  rw [mul_one]
  have hm := (W.word_data hL hb hd h0 θ G ∅ i).1
  simp only [WordData.word,Finset.notMem_empty,ite_false] at hm
  have hx := Op.diff hb (mul_nonneg hc hi) hk (hk.sub hm) (ha.mono (mul_le_mul_of_nonneg_right hC hi))
    (he'.mono (mul_le_of_le_one_right (mul_nonneg hc hi) he1))
  rw [sub_sub_cancel] at hx
  rw [show D = 2*(C*W.D i) by unfold D; ring]; exact hx

private noncomputable abbrev wordCost (m : ℕ) (C X : ℝ) :=
  2^m * (2*C)^m * (24^4+X^2*2^7)
private theorem WordData.approx (W : WordData L β m) (hL : 1 ≤ L) (hb₀ : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    {C X : ℝ} (hC : 2 ≤ C) (hx : 1 ≤ X) (hg : 1 / flowG L β^2 ≤ X * flowLambda L β^(-0.574:ℝ))
    (h0 : Op L β 0 (ordinaryCut L β 0) 2) (θ : Freq) (hθ : θ ∈ ball L β)
    (hp : F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C*flowLambda L β^(1/288:ℝ)))
    {G : Finset (Fin m)} (hv : W.Valid θ G (C*flowLambda L β^(1/576:ℝ))) :
    ‖W.trace θ - W.main θ G‖ ≤ wordCost m C X * flowLambda L β ^ (0.001:ℝ) * major L β θ := by
  let d := flowLambda L β; let R := d^(-1/28800:ℝ); let e := d^(1/576:ℝ); let U := X*d^(-0.574:ℝ)
  have hR : 0 ≤ R := Real.rpow_nonneg hd.le _
  have he : 0 ≤ e := Real.rpow_nonneg hd.le _
  have he1 : e ≤ 1 := Real.rpow_le_one hd.le hd1 (by norm_num)
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le hx
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num))
  have hc : 0 ≤ C := by linarith

  have hh S := cyclic hb θ (le_trans (by decide : 2 ≤ 704) W.hm) _ (W.word_data hL hb hd h0 θ G S)
  have hp' : F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C*e^2) := by
    unfold e d; rw [← Real.rpow_mul_natCast hd.le]; norm_num; exact hp
  let D i := 2*C*W.D i
  have hD i : 0 ≤ D i := by unfold D WordData.D radius; positivity
  let I := (Finset.univ \ (∅ : Finset (Fin m))).powerset
  let F S := ∑' A, terms L β (W.word θ G S) A
  have heq : W.trace θ - W.main θ G = ∑ S ∈ I.erase ∅, F S := by
    have hq : W.trace θ = ∑ S ∈ I, F S :=
      expand ∅ _ (W.mainK θ G) (W.word θ G) (by simp) (fun S i A B => by
        unfold WordData.word; split_ifs <;> rfl) (fun S _ => (hh S).1)
    rw [hq, Finset.sum_erase_eq_sub (by simp [I] : ∅ ∈ I)]
    rw [show F ∅ = W.main θ G by
      have heq : W.word θ G ∅ = W.mainK θ G := funext fun i => by simp [WordData.word]
      unfold F; rw [heq]]
  let M := (2*C)^m * (24^4 + X^2 * 2^7) * d^(0.001:ℝ) * major L β θ
  have hm : 0 ≤ major L β θ := by unfold major Auxiliary344.profile; positivity
  rw [heq]
  refine (norm_sum_le ..).trans (le_trans (b := ∑ _S ∈ I.erase ∅, M) (Finset.sum_le_sum ?_) ?_)
  · intro S hS
    have h := (hh S).2 W.S S W.hS (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
      D e U (psi L β θ) hD he he1 hu (sq_nonneg _) (psi_le ..) (W.word_op hL hb₀ hb hd h0 hC he he1 hu hg hp' hv S)
    rw [← ENNReal.ofReal_le_ofReal_iff (by unfold M d; positivity),ofReal_norm]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left (decay (X:=X) hξ hd hd1 θ hθ)
      (Finset.prod_nonneg (s := Finset.univ) (f := D) fun i _ => hD i)).trans ?_
    simp only [D,WordData.D,Finset.prod_mul_distrib,Finset.prod_const, Finset.card_fin,
      Finset.prod_pow_eq_pow_sum,radius,M,d]
    rw [← Real.rpow_mul_natCast hd.le,mul_mul_mul_comm,← mul_assoc,← mul_assoc,
      mul_assoc _ (flowLambda L β ^ (1/576:ℝ)), ← Real.rpow_add hd, ← mul_pow]
    have hn : ((∑ i, (W.a i+W.b i) : ℕ):ℝ) ≤ 4 := by exact_mod_cast W.hn
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith only [hn])) (by positivity)) hm
  · have hcard : (I.erase ∅).card ≤ 2^m :=
      (Finset.card_le_card (Finset.erase_subset ..)).trans (by simp [I])
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (show ((I.erase ∅).card:ℝ) ≤ 2^m by exact_mod_cast hcard)
      (by unfold M d; positivity : 0 ≤ M)).trans_eq ?_
    unfold M wordCost d; ring

private theorem trace_norm (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq)
    (hm : 2 ≤ m) (K : Fin m → Kernel) (hk : ∀ i, Bdd (K i) ∧ Cov θ (K i))
    (D : Fin m → ℝ) (hD : ∀ i, 0 ≤ D i) (ho : ∀ i, Op L β θ (K i) (D i))
    (j : Fin m) (h : energy L β (K j) ≤ ENNReal.ofReal (D j)^2)
    (h' : energy L β (K (j+1)) ≤ ENNReal.ofReal (D (j+1))^2) :
    ‖∑' A, terms L β K A‖ ≤ ∏ i, D i := by
  choose B hB hK using fun i => (hk i).1
  have hr (i x y) : ‖K i x y‖ ≤ ∑ i, B i := (hK i x y).trans (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ _))
  let w := wt L β
  have hn (A) : 0 ≤ w A := ENNReal.toReal_nonneg
  have hw : HasSum w 1 := shapeWeight_sum hb
  have hc (J H : Kernel) (h : Cov θ J) : Cov θ (kernelCompose w J H) := by
    intro A z C; rw [kernelCompose, ← tsum_mul_left]
    exact tsum_congr fun X => by rw [h]; ring

  have hs {i} (hi : energy L β (K i) ≤ ENNReal.ofReal (D i)^2) :
      Auxiliary170.halfPow (energy L β (K i)) ≤ ENNReal.ofReal (D i) :=
    (ENNReal.rpow_le_rpow hi (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
      (by rw [← ENNReal.rpow_natCast_mul]; norm_num)
  have hd : j+1 ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨by
    intro hf
    have hz : (1 : Fin m) = 0 := add_left_cancel (a := j) (by simpa only [add_zero] using hf)
    have := congrArg Fin.val hz
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)] at this, Finset.mem_univ _⟩

  have hh := adjacent_trace hm w hn hw (Cov θ) (ShapeCovariant θ) hc (fun _ hc C A z => hc A z C)
    K (fun i => (hk i).2) _ (Finset.sum_nonneg fun i _ => hB i) hr j
    (fun i => ENNReal.ofReal (D i)) (fun _ => ENNReal.ofReal_ne_top) ho
    (h.trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i _ => hD i),ofReal_norm]
  refine hh.trans ((mul_le_mul_left (mul_le_mul' (hs h') (hs h)) _).trans_eq ?_)
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hD i),← Finset.prod_erase_mul _ (fun i => ENNReal.ofReal (D i))
    (Finset.mem_univ j), ← Finset.prod_erase_mul _ (fun i => ENNReal.ofReal (D i)) hd]
  ac_rfl

private theorem psi_major (hξ : 0 < corrLength L β) (θ : Freq) :
    psi L β θ ^ 2 ≤ 24^4 * major L β θ := by
  let r := torusFreqNorm θ * corrLength L β
  have hr : 0 ≤ r := by unfold r torusFreqNorm; positivity
  have hrad : ((1+r)^7)⁻¹ ≤ major L β θ := by
    have h := Auxiliary344.radial_le_profile _ (-5) hξ.le (by norm_num) θ
    rw [show (-2 + -5 : ℝ) = -((7 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by unfold torusFreqNorm; positivity),Real.rpow_natCast] at h
    exact h
  have hψ : F22.psiAtFrequency L β θ ≤ 24 / (1+r)^2 := by
    rw [F22.psiAtFrequency,Auxiliary460.psi_eq,← one_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by unfold r; nlinarith [sq_nonneg (r-1)])
  show psi L β θ ^ 2 ≤ 24^4 * major L β θ
  exact by
    have hψ₀ : 0 ≤ F22.psiAtFrequency L β θ := by rw [F22.psiAtFrequency,Auxiliary460.psi_eq]; positivity
    rw [psi, ← pow_mul]
    refine (pow_le_pow_left₀ hψ₀ hψ 4).trans ?_
    rw [div_pow, ← pow_mul,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+r) (by decide : 7 ≤ 2*4))).trans hrad) (by norm_num)

private noncomputable abbrev tailCost (m : ℕ) := (2:ℝ)^m * 12^1000 * 24^4
private theorem WordData.annulus (W : WordData L β m) (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    (h0 : Op L β 0 (ordinaryCut L β 0) 2) (θ : Freq)
    (hθ : flowLambda L β ^ (-0.000001:ℝ) < torusFreqNorm θ * corrLength L β) :
    ‖W.main θ W.S‖ ≤ tailCost m * flowLambda L β ^ (0.001:ℝ) * major L β θ := by
  let d := flowLambda L β
  let y := psi L β θ
  have hy : 0 ≤ y := sq_nonneg _
  have hr : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  let D i := 2*W.D i * (if i ∈ W.S then y else 1)
  have hD i : 0 ≤ D i := by dsimp only [D,WordData.D]; split_ifs <;> positivity
  have he (i) (hi : i ∈ W.S) : energy L β (W.mainK θ W.S i) ≤ ENNReal.ofReal (D i)^2 := by
    simp only [WordData.mainK,D,hi,ite_true]
    exact (W.ordinary_rank hb hd θ hi).trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (pow_nonneg hr _) one_le_two) hy)) _)
  have hm := W.hm
  have hs := W.hS
  obtain ⟨j,hj,hj'⟩ := adjacent W.S (by omega)
  have hk i := W.word_data hL hb hd h0 θ W.S ∅ i
  simp only [WordData.word,Finset.notMem_empty,ite_false] at hk
  have ho (i) : Op L β θ (W.mainK θ W.S i) (D i) := by
    by_cases hi : i ∈ W.S
    · exact from_energy (he i hi)
    simp only [WordData.mainK,D,hi,ite_false,mul_one]
    exact (W.data hL hb hd h0 θ i).2.2
  refine (trace_norm hb θ (by omega) _ hk D hD ho j (he j hj) (he _ hj')).trans ?_
  have hprod : (∏ i, D i) = 2^m * radius L β ^ (∑ i, (W.a i + W.b i)) * y^W.S.card := by
    simp only [D,Finset.prod_mul_distrib,WordData.D,← Finset.prod_filter,Finset.prod_const,Finset.card_fin,
      Finset.prod_pow_eq_pow_sum,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have hp : F22.psiAtFrequency L β θ ≤ 12 * d^(0.000002:ℝ) := by
    rw [F22.psiAtFrequency,Auxiliary460.psi_eq]
    refine (inv_anti₀ (by unfold d; positivity : 0 < (d^(-0.000001:ℝ))^2 / 12)
      (le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hθ.le 2) (by norm_num))
        (le_add_of_nonneg_left zero_le_one))).trans_eq ?_
    rw [inv_div,div_eq_mul_inv,← Real.rpow_mul_natCast hd.le, ← Real.rpow_neg hd.le]
    norm_num [d]
  have hψ : 0 ≤ F22.psiAtFrequency L β θ := by rw [F22.psiAtFrequency,Auxiliary460.psi_eq]; positivity
  have hq : y^W.S.card ≤ (12*d^(0.000002:ℝ))^1000 * (24^4 * major L β θ) := by
    refine (pow_le_pow_of_le_one hy (psi_le ..) (by omega : 500+2 ≤ W.S.card)).trans ?_
    rw [pow_add]
    refine mul_le_mul ?_ (psi_major hξ θ) (by positivity) (by unfold d; positivity)
    unfold y psi
    rw [← pow_mul]
    exact pow_le_pow_left₀ hψ hp _
  rw [hprod]
  refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_
  have hn : ((∑ i, (W.a i+W.b i) : ℕ):ℝ) ≤ 4 := by exact_mod_cast W.hn
  have hmj : 0 ≤ major L β θ := by unfold major Auxiliary344.profile; positivity
  have hpow : radius L β ^ (∑ i, (W.a i + W.b i)) * (d ^ (0.000002:ℝ))^1000 ≤ d^(0.001:ℝ) := by
    unfold radius d
    rw [← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast hd.le,← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num only [Nat.cast_ofNat]; linarith only [hn])
  rw [mul_pow]
  exact le_trans (le_of_eq (show _ = tailCost m * (radius L β ^ (∑ i, (W.a i + W.b i)) *
    (d^(0.000002:ℝ))^1000) * major L β θ by unfold tailCost; exact (show ∀ x a b c z t : ℝ, x*a*(b*c*(z*t)) = x*b*z*(a*c)*t by intros; ring) _ _ _ _ _ _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by unfold tailCost;positivity)) hmj)

private noncomputable abbrev smallBall (L : ℕ) (β : ℝ≥0) :=
  {θ : Freq | torusFreqNorm θ * corrLength L β ≤ flowLambda L β ^ (-0.000001:ℝ)}
private noncomputable abbrev tol (L : ℕ) (β : ℝ≥0) := flowLambda L β ^ (0.000002:ℝ)
private noncomputable abbrev uniformCost (m : ℕ) (X C H : ℝ) :=
  H + (wordCost m C X + tailCost m)*12^6 + wordCost m C X*12^6

private structure Setup (L : ℕ) (β : ℝ≥0) (m : ℕ) [NeZero m] (X C H : ℝ) : Prop where
  hL : 1 ≤ L
  hb₀ : 0 < β
  hb : (β : ℝ≥0∞) < criticalIntensity L
  hξ : 0 < corrLength L β
  hd : 0 < flowLambda L β
  hd1 : flowLambda L β ≤ 1
  hC : 2 ≤ C
  hx : 1 ≤ X
  hh : 0 < H
  hg : 1 / flowG L β^2 ≤ X * flowLambda L β^(-0.574:ℝ)
  h0 : Op L β 0 (ordinaryCut L β 0) 2
  hp : ∀ θ ∈ ball L β, F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C*flowLambda L β^(1/288:ℝ))
  hcomp : ∀ θ ∈ smallBall L β, Compression L β θ (cutLevel L β) (C*flowLambda L β^(1/576:ℝ))
  ext : ∀ W : WordData L β m, (∫⁻ θ in (ball L β)ᶜ, ‖W.trace θ‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (H * flowLambda L β ^ (1/100:ℝ))

private theorem major_bound (hξ : 0 < corrLength L β) {a : ℝ} (ha : 0 ≤ a) (I : Set Freq) :
    (∫⁻ θ in I, ENNReal.ofReal (a * major L β θ) ∂nuMeasure L β) ≤ ENNReal.ofReal (a*12^6) := by
  simp only [ENNReal.ofReal_mul ha]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans (major_integral hξ)) _

private theorem inside_wide (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1) :
    smallBall L β ⊆ ball L β := fun _ h => le_trans h (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num))

private theorem WordData.meas (W : WordData L β m) : Measurable W.trace := by
  apply Measurable.tsum
  intro A
  apply Finset.measurable_prod
  intro i _
  apply Measurable.const_mul
  unfold WordData.K cell mask sandwich
  split_ifs
  · apply Measurable.const_mul
    exact (Measurable.tsum fun z => (mFourier z).continuous.measurable.mul_const _).div_const _
  · exact measurable_const

private theorem WordData.comparison (W : WordData L β m)
    {X C H : ℝ} (h : Setup L β m X C H) (G : Finset (Fin m)) (hG : W.S ⊆ G)
    (ho : ∀ i ∈ G, i ∉ W.S → (∀ A, W.o i A ≤ Auxiliary170.volumeMark L β (W.b i) A) ∧ (∀ n, W.t i n = 1))
    (g : Freq → ℂ) (hi : IntegrableOn g (smallBall L β) (nuMeasure L β))
    (E : Freq → ℝ≥0∞) (a : ℝ) (ha : 0 ≤ a)
    (hE : ∀ θ ∈ smallBall L β, ‖W.main θ G - g θ‖ₑ ≤ E θ)
    (hI : (∫⁻ θ in smallBall L β, E θ ∂nuMeasure L β) ≤ ENNReal.ofReal a) :
    ‖(∫ θ, W.trace θ ∂nuMeasure L β) - ∫ θ in smallBall L β, g θ ∂nuMeasure L β‖ ≤
      uniformCost m X C H * tol L β + a := by
  have hξ := h.hξ
  have hd := h.hd
  have hc : 0 < C := by linarith [h.hC]
  have hw : 0 < wordCost m C X := by unfold wordCost; positivity
  have ht : 0 < tailCost m := by unfold tailCost; positivity
  have hh := h.hh
  let b := tol L β
  have hb : 0 < b := Real.rpow_pos_of_pos hd _
  let r := wordCost m C X
  let t := tailCost m
  have mb : MeasurableSet (ball L β) := measurableSet_le (Auxiliary386.freq_cont.measurable.mul_const _) measurable_const
  have mi : MeasurableSet (smallBall L β) := measurableSet_le (Auxiliary386.freq_cont.measurable.mul_const _) measurable_const
  have sub := inside_wide hd h.hd1
  have hs : flowLambda L β ^ (0.001:ℝ) ≤ b :=
    Real.rpow_le_rpow_of_exponent_ge hd h.hd1 (by norm_num)
  have hA (θ : Freq) (hθ : θ ∈ ball L β) {J} (hv : W.Valid θ J (C*flowLambda L β^(1/576:ℝ))) :
      ‖W.trace θ - W.main θ J‖ ≤ r*b * major L β θ :=
    (W.approx h.hL h.hb₀ h.hb h.hξ hd h.hd1 h.hC h.hx h.hg h.h0 θ hθ (h.hp θ hθ) hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hw.le) (by unfold major Auxiliary344.profile;positivity))
  have h₁ : (∫⁻ θ in smallBall L β, ‖W.trace θ - g θ‖ₑ ∂nuMeasure L β) ≤ ENNReal.ofReal (r*b*12^6+a) := by
    have hm := (Auxiliary344.continuous_profile (corrLength L β) (-5) h.hξ.le).measurable
    calc
      _ ≤ ∫⁻ θ in smallBall L β, ENNReal.ofReal (r*b * major L β θ) + E θ ∂nuMeasure L β := by
        refine setLIntegral_mono' mi fun θ hθ => ?_
        have hv : W.Valid θ G (C*flowLambda L β^(1/576:ℝ)) :=
          ⟨hG,fun i hgi hs => ⟨(ho i hgi hs).1,(ho i hgi hs).2,h.hcomp θ hθ⟩⟩
        rw [← sub_add_sub_cancel (W.trace θ) (W.main θ G) (g θ)]
        exact eNorm_add_le_of_le ((ofReal_norm _).symm.le.trans
          (ENNReal.ofReal_le_ofReal (hA θ (sub hθ) hv))) (hE θ hθ)
      _ ≤ _ := by
        erw [lintegral_add_left ((hm.const_mul (r*b)).ennreal_ofReal) _,
          ENNReal.ofReal_add (by unfold r; positivity) ha]
        exact add_le_add (major_bound h.hξ (mul_nonneg hw.le hb.le) _) hI
  have h₂ : (∫⁻ θ in ball L β \ smallBall L β, ‖W.trace θ‖ₑ ∂nuMeasure L β) ≤ ENNReal.ofReal ((r+t)*b*12^6) := by
    refine le_trans ?_ (major_bound h.hξ (mul_nonneg (add_nonneg hw.le ht.le) hb.le) (ball L β \ smallBall L β))
    refine setLIntegral_mono' (mb.diff mi) fun θ hθ => ?_
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have hT := W.annulus h.hL h.hb h.hξ hd h.hd1 h.h0 θ (lt_of_not_ge hθ.2)
    rw [add_mul,add_mul]
    exact (norm_le_norm_sub_add (W.trace θ) (W.main θ W.S)).trans
      (add_le_add (hA θ hθ.1 ⟨Finset.Subset.refl _, fun _ hi hn => (hn hi).elim⟩)
        (hT.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs ht.le)
          (by unfold major Auxiliary344.profile;positivity))))
  refine (trace_integral_error mb mi sub (∅ : Finset ℕ) W.trace W.trace W.trace g (fun _ _ => 0)
    W.meas W.meas W.meas (by simp) hi (by simp) (H*b) 0 0 _ _ ((h.ext W).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hd h.hd1 (by norm_num)) hh.le)))
    (by simp) (by simp) h₁ h₂ (by unfold r t; exact ⟨by positivity,le_rfl,le_rfl,by positivity,by positivity⟩)).trans_eq ?_
  unfold uniformCost r t b; generalize tailCost m = x; ring

private noncomputable abbrev Xcost (c : ℝ) := 1 + (c^2)⁻¹
private noncomputable abbrev Ccost (c B D P : ℝ) :=
  2 + D + 4*cpCost (Contact.cost (1+(c^2)⁻¹*B + P) D)
private noncomputable abbrev Hcost (m : ℕ) (c X P : ℝ) :=
  outsideCost m c X (continuumC4 * (1+P))
private def Near (L : ℕ) (β : ℝ≥0) (P : ℝ) :=
  ∀ θ ∈ smallBall L β, |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β)^2 / 12| ≤ 1 ∧
    markVariance L β θ ≤ ENNReal.ofReal (P * flowLambda L β ^ (3 / 5 - 4 / 1000000 : ℝ))

private theorem setup {c B D P X : ℝ} (hc : 0 < c) (hB : 0 < B) (hD : 0 < D)
    (hP : 0 < P) (hX : 0 < X) (hL : 1 ≤ L) (hb₀ : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    (hg : c * flowLambda L β ^ (0.287:ℝ) ≤ flowG L β)
    (hsmall : D * flowLambda L β ^ (1/288:ℝ) ≤ 1)
    (hp : (∑' A : Shape, if boundaryOverlapWeight L β A.val ≤ cutLevel L β then 0 else prob L β A)
      ≤ ENNReal.ofReal (B * flowLambda L β ^ (59/100:ℝ)))
    (hw : ∀ θ ∈ ball L β, F22.operatorProfileError L β θ ≤ ENNReal.ofReal (D*flowLambda L β^(1/288:ℝ)))
    (hn : Near L β P)
    (hφ : (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal (continuumC4 * (1+P)))
    (hh : (∫⁻ θ in (ball L β)ᶜ, high L β θ ∂nuMeasure L β) ≤
      ENNReal.ofReal (X * flowG L β ^ (-(4:ℤ)) * flowLambda L β ^ (((4096:ℝ) - 2)/288))) :
    Setup L β m (Xcost c) (Ccost c B D P) (Hcost m c X P) := by
  let A := 1+(c^2)⁻¹*B+P
  let N := Contact.cost A D
  let C := Ccost c B D P
  have ha : 0 < A := by unfold A; positivity
  have hN : 0 < N := by unfold N Contact.cost; positivity
  have hcp : 0 < cpCost N := by unfold cpCost; positivity
  have hC : C = 2+D+4*cpCost N := rfl
  have h0' : (0 : Freq) ∈ smallBall L β := by
    change torusFreqNorm 0 * corrLength L β ≤ _
    rw [show torusFreqNorm 0 = 0 by simp [torusFreqNorm],zero_mul]
    positivity
  have hsub := inside_wide hd hd1
  have h0 := at_zero hL hb₀ hb ((hw 0 (hsub h0')).trans (ENNReal.ofReal_le_ofReal hsmall))
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hm := ((excluded_bound hL hb).trans (Contact.mass_rate hd hd1 hc hB hg hp)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hP.le)
      (by positivity)))
  have he θ (hθ : θ ∈ smallBall L β) : ContactAt L β θ (N * flowLambda L β ^ (1/576:ℝ)) := by
    apply Contact.at_frequency hL hb hd hd1 hξ ha hD hm _ (hw θ (hsub hθ)) hθ (hn θ hθ).1
    exact (hn θ hθ).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul
      (le_add_of_nonneg_left (by positivity : 0 ≤ 1 + (c^2)⁻¹*B))
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) (by positivity) ha.le))
  refine ⟨hL,hb₀,hb,hξ,hd,hd1,show 2 ≤ C by linarith,le_add_of_nonneg_right (by positivity),
    by unfold Hcost outsideCost; positivity,?_,h0,?_,?_,
    fun W => W.exterior hL hb hd hd1 h0 hc hX (by positivity) hg hφ hh⟩
  · rw [one_div]
    refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hg 2)).trans ?_
    rw [mul_pow,mul_inv,← Real.rpow_mul_natCast hd.le,← Real.rpow_neg hd.le]
    norm_num
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  · intro θ hθ
    exact (hw θ hθ).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (show D ≤ C by linarith) (by positivity)))
  intro θ hθ
  have hnc : D ≤ cpCost N := by
    have h₁ : D ≤ N := by unfold N Contact.cost; linarith only [hD,ha]
    exact h₁.trans (le_mul_of_one_le_left hN.le (by linarith))
  have ht := compression hL hb₀ hb hN (by positivity) (Real.rpow_le_one hd.le hd1 (by norm_num))
    (he 0 h0') (he θ hθ) ((hw 0 (hsub h0')).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul hnc (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) (by positivity) hcp.le)))
  intro f b hf hn' v hv
  refine (ht f b hf hn' v hv).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 4*cpCost N ≤ C by linarith) (by positivity)) b.coe_nonneg) _

private noncomputable abbrev score (L : ℕ) (β : ℝ≥0) (θ : Freq) (f : Finset Site → ℝ≥0∞) :=
  ∑' A : Shape, prob L β A * f A.1 * ‖normalizedMark L β θ A.1‖ₑ ^ 2
private noncomputable abbrev WordData.scoreE (W : WordData L β m) (θ : Freq) (i : Fin m) :=
  ∑' A : Shape, prob L β A * ‖W.e i A‖ₑ * ‖normalizedMark L β θ A.1‖ₑ ^ 2
private theorem bracket_bound (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq)
    (f : Finset Site → ℝ≥0∞) :
    ‖bracket L β θ f‖ₑ ≤ score L β θ f := by
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun A => ?_)
  simp only [eNorm_mul,Auxiliary140.enorm_conj, ← ofReal_norm (↑(_ : ℝ) : ℂ),Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg,wt,ENNReal.ofReal_toReal (prob_ne_top hb A)]
  rw [pow_two, mul_mul_mul_comm, ← mul_assoc]
  exact (mul_le_mul_left (mul_le_mul_right ENNReal.ofReal_toReal_le _) _)

private theorem WordData.rank_norm (W : WordData L β m) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) :
    ‖W.main θ Finset.univ‖ₑ ≤ ∏ i, ‖W.coeff θ i‖ₑ * W.scoreE θ i := by
  let u (A : Shape) := normalizedMark L β θ A.val
  simp only [WordData.scoreE, ← ENNReal.tsum_mul_left, ← Auxiliary170.prod_tsum_weights]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun A => ?_)
  rw [terms, Auxiliary170.phase_eNorm_prod]
  calc
    _ ≤ ∏ i, ‖W.coeff θ i‖ₑ * (prob L β (A i) * ‖W.e i (A i)‖ₑ * (‖u (A i)‖ₑ * ‖u (A (i+1))‖ₑ)) := by
      refine Finset.prod_le_prod fun i _ => ?_
      simp only [WordData.mainK,Finset.mem_univ,ite_true,WordData.leadK,mask,sandwich]
      split_ifs
      · simp only [rk,eNorm_mul,Auxiliary140.enorm_conj, ← ofReal_norm (↑(wt L β _) : ℂ),Complex.norm_real,
          Real.norm_of_nonneg ENNReal.toReal_nonneg,real_prob hb,u]
        exact le_of_eq (by ring)
      · simp
    _ = _ := by
      have he := Equiv.prod_comp (Equiv.addRight (1 : Fin m)) (fun i => ‖u (A i)‖ₑ)
      simp only [Equiv.coe_addRight] at he
      simp only [Finset.prod_mul_distrib,he,pow_two,u]

private theorem WordData.score_one (W : WordData L β m) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (i : Fin m) (he : W.a i = 0) : W.scoreE θ i ≤ 1 := by
  have h := mark_fin hb θ
  rw [sq_sum hb] at h
  refine le_trans (tsum_le_tsum fun A => mul_le_mul_left (mul_le_of_le_one_right' ?_) _) h
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.mpr (by simpa only [he,pow_zero] using W.he i A)

private theorem WordData.single (W : WordData L β m) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (θ : Freq) (l : Fin m) (f : Finset Site → ℝ≥0∞)
    (ho : ∀ i, i ≠ l → i ∈ W.S) (hz : ∀ i, W.a i = 0)
    (hl : ‖W.coeff θ l‖ₑ * W.scoreE θ l ≤ 4 * score L β θ f)
    (hp : (phi L β θ)⁻¹ ≤ 2 / profilePsi (Auxiliary727.freq L β θ)) :
    ‖W.main θ Finset.univ‖ₑ ≤ ENNReal.ofReal (8*24^4 * major L β θ) *
      ∑' A : Shape, prob L β A * f A.val := by
  let y := F22.psiAtFrequency L β θ
  have hy : 0 < y := by rw [show y = _ from Auxiliary727.psi_eq L β θ]; unfold profilePsi; positivity
  have h := W.rank_norm hb θ
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)] at h
  have hs := pf_bound (L:=L) (β:=β) θ _ (prob L β) (fun A => f A.val) hp
  rw [← Auxiliary727.psi_eq] at hs
  refine h.trans ((mul_le_mul' (hl.trans (mul_le_mul_right hs 4))
    (show (∏ i ∈ Finset.univ.erase l, ‖W.coeff θ i‖ₑ * W.scoreE θ i) ≤ ENNReal.ofReal y ^ 6 from ?_)).trans ?_)
  · refine (Finset.prod_le_prod (g:=fun _ => ENNReal.ofReal (psi L β θ)) fun i hi =>
      (mul_le_of_le_one_right' (W.score_one hb θ i (hz i))).trans_eq ?_).trans ?_
    · rw [WordData.coeff,ite_eq_left (ho i (Finset.mem_erase.mp hi).1), ← ofReal_norm,Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
    rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ l),Finset.card_fin]
    have hm := W.hm
    refine (pow_le_pow_right_of_le_one' (ENNReal.ofReal_le_one.mpr (psi_le ..)) (by omega : 3 ≤ m-1)).trans_eq ?_
    rw [psi,ENNReal.ofReal_pow hy.le, ← pow_mul]
  · have hm : 0 ≤ major L β θ := by unfold major Auxiliary344.profile; positivity
    have hc := ENNReal.ofReal_le_ofReal (psi_major hξ θ)
    rw [psi, ← pow_mul, ENNReal.ofReal_pow hy.le] at hc
    have h1 : y ≤ 1 := by rw [show y = _ from Auxiliary727.psi_eq L β θ, profilePsi,div_le_one (by positivity)]; nlinarith
    rw [div_eq_mul_inv, show ENNReal.ofReal y ^ 6 = ENNReal.ofReal y * ENNReal.ofReal y ^ 5 by ring,
      show ∀ a b c d : ℝ≥0∞, 4 * (2*a*b) * (c*d) = 8*(b*c)*d*a by intros;ring,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hy).ne' ENNReal.ofReal_ne_top,mul_one,
      mul_assoc (8:ℝ),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat]
    exact mul_le_mul_left (mul_le_mul_right ((pow_le_pow_right_of_le_one'
      (ENNReal.ofReal_le_one.mpr h1) (by decide : 2*2 ≤ 5)).trans hc) _) _

end Auxiliary2975.AlternatingMarkedTraceProfiles
end Z6
end
