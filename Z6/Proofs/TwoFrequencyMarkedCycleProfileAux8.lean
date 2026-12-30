module

public import Mathlib
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux7
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux5
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux4
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.ShiftedRunFrequencyTailsAlt
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.MixedContactTranslationKernelBound
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.LeadingMarkedTraceWordAux
import all Z6.Proofs.LeadingMarkedTraceWordAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Defs.Sec6
public import Z6.Proofs.TwoFrequencyMarkedCycleProfileAux6
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux6

/-!
# Splitting the model comparison

The normalized torus integral of a trace is compared with a continuum model integral by splitting
both at the coefficient ball and changing variables on the ball.
-/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal

namespace Z6.Auxiliary2984.TwoFrequencyMarkedCycleProfile

theorem model_split {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β) (R : ℝ)
    (hR : R < Real.pi * corrLength L β)
    (f : UnitAddTorus (Fin 6) → ℂ) (hf : Integrable f (nuMeasure L β))
    (F : Vec → ℝ) (hF : Integrable F omegaMeasure) (c : ℝ) :
    let w := fun θ : UnitAddTorus (Fin 6) => WithLp.toLp 2 (fun i => 2 * Real.pi *
      corrLength L β * ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
    let s := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L β ≤ R}
    IntegrableOn (fun θ => F (w θ)) s (nuMeasure L β) →
    ‖(∫ θ, f θ ∂nuMeasure L β) / (continuumC4 : ℂ) - ((c * ∫ z, F z ∂omegaMeasure : ℝ) : ℂ)‖ ≤
      (∫ θ in s, ‖f θ - ((c * F (w θ) : ℝ) : ℂ)‖ ∂nuMeasure L β) / continuumC4 +
      (∫ θ in sᶜ, ‖f θ‖ ∂nuMeasure L β) / continuumC4 +
      |c| * ∫ z in {z : Vec | ‖z‖ ≤ R}ᶜ, |F z| ∂omegaMeasure := by
  intro w s hFw
  let B := {z : Vec | ‖z‖ ≤ R}
  have hs : MeasurableSet s := by
    refine measurableSet_le ?_ measurable_const
    dsimp [torusFreqNorm]
    fun_prop
  have hB : MeasurableSet B := measurableSet_le measurable_norm measurable_const
  have hC : 0 < continuumC4 := by unfold continuumC4; positivity
  have hCc : (continuumC4 : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have hin := integral_inner_ball hξ R hR F
  change (∫ θ in s, F (w θ) ∂nuMeasure L β) / continuumC4 = ∫ z in B, F z ∂omegaMeasure at hin
  have hsplit := (integral_add_compl hs hf).symm
  have hFsplit := (integral_add_compl hB hF).symm
  set X := ∫ θ in s, f θ ∂nuMeasure L β
  set Y := ∫ θ in sᶜ, f θ ∂nuMeasure L β
  set I := ∫ θ in s, F (w θ) ∂nuMeasure L β
  set J := ∫ z in Bᶜ, F z ∂omegaMeasure
  have hX : X - ((c * I : ℝ) : ℂ) = ∫ θ in s, (f θ - ((c * F (w θ) : ℝ) : ℂ)) ∂nuMeasure L β := by
    have hg : IntegrableOn (fun θ => ((c * F (w θ) : ℝ) : ℂ)) s (nuMeasure L β) :=
      (hFw.const_mul c).ofReal
    rw [integral_sub hf.integrableOn hg, integral_complex_ofReal, integral_const_mul]
  have heq : (∫ θ, f θ ∂nuMeasure L β) / (continuumC4 : ℂ) - ((c * ∫ z, F z ∂omegaMeasure : ℝ) : ℂ) =
      (X - ((c * I : ℝ) : ℂ)) / (continuumC4 : ℂ) + Y / (continuumC4 : ℂ) - ((c * J : ℝ) : ℂ) := by
    rw [hsplit, hFsplit, ← hin]
    push_cast
    field_simp
    ring
  rw [heq]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_div, hX, Complex.norm_real, Real.norm_of_nonneg hC.le]
    exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) hC.le
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hC.le]
    exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) hC.le
  · rw [Complex.norm_real, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
      (by simp only [Real.norm_eq_abs]; rfl)) (abs_nonneg c)

open Auxiliary1208 (Freq Shape Mark)
open Auxiliary2974.WideBallTraceWordExpansion (Cov Op Bdd Kernel wt mask sandwich psi rate energy terms major
  cm rk mask_energy from_energy rank_energy en_diff psi_le)
open Classical
open scoped ComplexConjugate Pointwise
variable {m L : ℕ} [NeZero m] {β : ℝ≥0}
noncomputable section

private structure RowEstimate (L : ℕ) (β : ℝ≥0) (α γ : Freq) (K B : Kernel)
    (D e U y : ℝ) (ordinary : Prop) : Prop where
  bk : Bdd K
  bb : Bdd B
  ck : Cov α K
  cb : Cov α B
  main : Op L β γ B D
  err : Op L β γ (K-B) (D * if ordinary then e^2 else e)
  hs : ordinary → energy L β B ≤ ENNReal.ofReal (D*y)^2
  he : ordinary → energy L β (K-B) ≤ ENNReal.ofReal (D*U)^2

private theorem compare_rows (hb : (β : ℝ≥0∞) < criticalIntensity L) (hm : 2 ≤ m)
    (θ : Fin m → Freq) (K B : Fin m → Kernel) (D : Fin m → ℝ) (P : Finset (Fin m))
    (hp : m + 698 ≤ 2*P.card) (hD : ∀ i, 0 ≤ D i)
    {e U y : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hu : 1 ≤ U) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (h : ∀ j, RowEstimate L β (θ j) (θ (j+1)) (K j) (B j) (D j) e U y (j ∈ P)) :
    ‖(∑' A, terms L β K A) - ∑' A, terms L β B A‖ₑ ≤
      ENNReal.ofReal ((2:ℝ)^m * ((∏ i, D i) * (y^2*e + U^2*(e^2)^347))) := by
  let W (S : Finset (Fin m)) (i : Fin m) := if i ∈ S then K i - B i else B i
  have hw S i : Bdd (W S i) ∧ Cov (θ i) (W S i) := by
    unfold W
    split_ifs
    · refine ⟨Auxiliary2974.WideBallTraceWordExpansion.Bdd.sub (h i).bk (h i).bb, ?_⟩
      intro A z C
      simp only [Pi.sub_apply,(h i).ck A z C,(h i).cb A z C,mul_sub]
    · exact ⟨(h i).bb,(h i).cb⟩
  have hh S := mixed_cyclic hb θ hm (W S) (hw S)
  let T := (Finset.univ : Finset (Fin m)).powerset
  have hexp : (∑' A, terms L β K A) = ∑ S ∈ T, ∑' A, terms L β (W S) A := by
    simpa only [Finset.sdiff_empty,T] using Auxiliary2974.WideBallTraceWordExpansion.expand
      (L:=L) (β:=β) ∅ K B W (by simp) (by intros; unfold W; split_ifs <;> rfl) (fun S _ => (hh S).1)
  have hem : ∅ ∈ T := by simp [T]
  have hwe : W ∅ = B := by funext i; simp [W]
  rw [hexp,← Finset.sum_erase_add _ _ hem,hwe,add_sub_cancel_right]
  let V := (∏ i, D i) * (y^2*e + U^2*(e^2)^347)
  have hv : 0 ≤ V := mul_nonneg (Finset.prod_nonneg (fun i _ => hD i)) (by positivity)
  refine (eNorm_sum_le ..).trans ((Finset.sum_le_sum (g:=fun _ => ENNReal.ofReal V) ?_).trans ?_)
  · intro S hS
    have hs := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    refine (hh S).2 P S hp hs D e U y hD he he1 hu hy hy1 ?_
    intro i
    by_cases hi : i ∈ S
    · simp only [W,hi,ite_true,rate]
      exact ⟨(h i).err,(h i).he⟩
    simp only [W,hi,ite_false,rate,mul_one]
    exact ⟨(h i).main,(h i).hs⟩
  · rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^m)]
    apply mul_le_mul_left
    rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
    have hc : (T.erase ∅).card ≤ 2^m := (Finset.card_erase_le ..).trans_eq (by simp [T])
    exact_mod_cast hc

open Auxiliary1208 (coef cut cut_le inner_cut inner_sum sq_sum mark_fin block_sum cut_cov)
open Auxiliary2974.WideBallTraceWordExpansion (row_sum real_prob square_le)
private abbrev mixedRank (L : ℕ) (β : ℝ≥0) (η θ : Freq) (c : ℂ) : Kernel :=
  fun A C => c * normalizedMark L β η A.val * conj (normalizedMark L β θ C.val)

private theorem mixedRank_bdd (L : ℕ) (β : ℝ≥0) (η θ : Freq) (c : ℂ) :
    Bdd (mixedRank L β η θ c) := by
  obtain ⟨h₁,u⟩ := shape_mark_bounded L β η
  obtain ⟨h₂,v⟩ := shape_mark_bounded L β θ
  refine ⟨‖c‖ * (Real.sqrt (phi L β η))⁻¹ * (Real.sqrt (phi L β θ))⁻¹, by positivity, fun A C => ?_⟩
  simp only [mixedRank,norm_mul,Complex.norm_conj]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (u _) (norm_nonneg _)) (v _) (norm_nonneg _) (by positivity)

private theorem mixed_error_op (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {θ η : Freq} {a : ℝ≥0∞} {K : Kernel} (hk : Bdd K) {f : Mark} {b : ℝ≥0} (hf : ∀ A : Shape, ‖f A.1‖ ≤ b) (he : K = coef L β θ f)
    (c : ℂ) {d : ℝ} (hd : 0 ≤ d) (h : ∀ v ∈ clusterHilbert L β θ, let Q := cut L β a
      let u := normalizedMark L β θ
      Auxiliary1208.sq L β (fun A => Q (markedBlock L β (fun _ E _ _ => f E) (Q v)) A -
        c * Q (normalizedMark L β η) A * clusterInner L β (Q u) v) ≤ ENNReal.ofReal (d^2) * Auxiliary1208.sq L β v)
    {M : Shape → ℂ} {D : ℝ} (hD : 0 ≤ D) (hm : ∀ A, ‖M A‖ ≤ D) : Op L β θ (mask L β a M (K - mixedRank L β η θ c)) (D*d) := by
  intro v hv hn hs
  let V := liftShape v; let Q := cut L β a; let u := normalizedMark L β θ
  have hvf : Auxiliary1208.sq L β V < ⊤ := (liftShape_square hb v).trans_lt hs
  have hvq := (cut_le a V).trans_lt hvf
  let g (A : Shape) := Q V A.val
  have hgn : ∃ N ≥ (0 : ℝ), ∀ A, ‖g A‖ ≤ N := by
    obtain ⟨N,hN,hn⟩ := hn
    refine ⟨N,hN,fun A => ?_⟩
    simp only [g,Q,cut,V,liftShape_apply]; split_ifs <;> simp [hn,hN]
  let F := markedBlock L β (fun _ E _ _ => f E) (Q V)
  let Y := fun A => Q F A - c * Q (normalizedMark L β η) A * clusterInner L β (Q u) V
  have hy : Auxiliary1208.sq L β Y ≤ ENNReal.ofReal (d^2) * Auxiliary1208.sq L β V := h V ⟨liftShape_covariant hv,hvf⟩
  let w := wt L β
  have hx (A : Shape) : Auxiliary77.operate w (mask L β a M (K-mixedRank L β η θ c)) v A = M A * Y A.val := by
    have hr : Auxiliary77.operate w (mixedRank L β η θ c) g A = c * normalizedMark L β η A.val * clusterInner L β (Q u) V := by
      have hu := (mark_fin hb θ).trans_lt ENNReal.one_lt_top
      rw [← inner_cut hb a hu hvf, inner_sum hb hu hvq, ← tsum_mul_left]
      exact tsum_congr fun C => by dsimp only [mixedRank, w,wt,g,Q,u]; ring
    have hF : Auxiliary77.operate w K g A = F A.val := by
      rw [he]; exact (block_sum hL hb hf (cut_cov a (liftShape_covariant hv)) hvq A).symm
    by_cases ha : boundaryOverlapWeight L β A.val ≤ a
    · have hh : Auxiliary77.operate w (mask L β a M (K-mixedRank L β η θ c)) v A = M A * Auxiliary77.operate w (K-mixedRank L β η θ c) g A := by
        rw [Auxiliary77.operate, Auxiliary77.operate, ← tsum_mul_left]
        refine tsum_congr fun C => ?_
        simp only [mask,sandwich,ha,true_and,g,Q,cut,V,liftShape_apply]
        split_ifs <;> simp; ring
      rw [hh, show Auxiliary77.operate w (K-mixedRank L β η θ c) g A = _ from
        Auxiliary120.operate_sub w g K _ A (row_sum hb hk hgn A) (row_sum hb (mixedRank_bdd ..) hgn A), hF, hr]
      simp [Y,Q,cut,ha]
    · simp [Auxiliary77.operate,mask,sandwich,ha,Y,Q,cut]
  rw [ENNReal.ofReal_mul hD,mul_pow,mul_assoc]
  rw [ENNReal.ofReal_pow hd, show Auxiliary1208.sq L β V = squareSize w v from liftShape_square hb v] at hy
  refine (square_le w _ (fun A => Y A.val) hD (fun A => by rw [hx,norm_mul]; gcongr; exact hm _)).trans ?_
  rw [sq_sum hb] at hy
  exact mul_le_mul_right (by simpa only [Auxiliary2974.WideBallTraceWordExpansion.squareSize, squareSize, w, real_prob hb] using hy) _

private theorem masked_mixed_cov (D : ℝ≥0∞) (R : ℝ) (a : Fin m → ℕ) (i : Fin (2*m))
    (p k : Freq) (j : Fin m) (c : ℂ) :
    let θ := arc i p k j
    Cov (incoming i p k j) (mask L β D (evenAmp L β R a i k j)
      (mixedRank L β (delta i k j + θ) θ c)) := by
  intro θ A z C
  have hx := Auxiliary2986.LeadingMarkedTraceWord.vec_cov L β (delta i k j + θ) A z
  have he := evenAmp_cov (L:=L) (β:=β) R a i p k j A z
  change evenAmp L β R a i k j (Auxiliary2974.WideBallTraceWordExpansion.shiftShape A z) *
    mFourier z (delta i k j + θ) = _ at he
  unfold Auxiliary2986.LeadingMarkedTraceWord.vec at hx
  simp only [mask,sandwich,mixedRank,Auxiliary2974.WideBallTraceWordExpansion.good_shift,hx]
  split_ifs
  · rw [← mul_assoc, mul_left_comm c, ← mul_assoc, he]; ring
  · rw [mul_zero]

private theorem ordinary_error (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (a : ℝ≥0∞) {M : Shape → ℂ} {D d : ℝ}
    (hD : 0 ≤ D) (hm : ∀ A, ‖M A‖ ≤ D) (hd : 0 ≤ d)
    (hprof : ∀ v ∈ clusterHilbert L β θ,
      Auxiliary1208.sq L β (fun A => markedBlock L β (fun _ _ _ _ => 1) v A -
        (psi L β θ : ℂ) * markProjection L β θ v A) ≤ ENNReal.ofReal (d^2) * Auxiliary1208.sq L β v) :
    Op L β θ (mask L β a M (Auxiliary77.kernel L β θ - rk L β θ (psi L β θ))) (D*d) := by
  have hk : Bdd (Auxiliary77.kernel L β θ) := by
    refine ⟨1/flowG L β^2,by positivity,fun A C => ?_⟩
    rw [← shapeBlock_one hb]
    exact (shapeBlock_domination hL hb θ A C _ _ (fun _ => le_rfl) zero_le_one (fun _ => by simp)).2
  have he : Auxiliary77.kernel L β θ = coef L β θ (fun _ => 1) := by
    funext A C
    rw [← shapeBlock_one hb]
    simp only [shapeBlock, NNReal.coe_one, Complex.ofReal_one, mul_one,coef,tsum_div_const]
    congr 1
    exact tsum_congr fun z => by
      have hu := marked_kernel_lift hb (fun _ => (1:ℂ)) (fun _ => 1) A.val (z +ᵥ C.val)
      simp only [NNReal.coe_one, Complex.ofReal_one, mul_one] at hu
      rw [hu]
  apply mixed_error_op hL hb (η:=θ) hk (b:=1) (fun _ => by simp) he _ hd _ hD hm
  intro v hv Q u
  have hx := hprof (Q v) ⟨cut_cov a hv.1, (cut_le a v).trans_lt hv.2⟩
  refine le_trans ?_ (hx.trans (mul_le_mul_right (cut_le a v) _))
  apply Auxiliary265.volumeBiased_mono'; intro A
  rw [← inner_cut hb a ((mark_fin hb θ).trans_lt ENNReal.one_lt_top) hv.2]
  by_cases h : boundaryOverlapWeight L β A ≤ a
  · simp only [Q, cut, h, ite_true, markProjection]
    rw [mul_assoc, mul_comm (normalizedMark ..)]
  · simp [Q,cut,h]

private theorem mask_sub (L : ℕ) (β : ℝ≥0) (a : ℝ≥0∞) (M : Shape → ℂ) (K H : Kernel) :
    mask L β a M K - mask L β a M H = mask L β a M (K-H) := by
  funext A C
  simp only [mask,sandwich,Pi.sub_apply]
  split_ifs <;> simp [mul_sub]

private def normalError (L : ℕ) (β : ℝ≥0) (a : ℝ≥0∞) (θ : Freq) (d : ℝ) :=
  ∀ {M : Shape → ℂ} {D : ℝ}, 0 ≤ D → (∀ A, ‖M A‖ ≤ D) →
    Op L β θ (mask L β a M (Auxiliary77.kernel L β θ - rk L β θ (psi L β θ))) (D*d)

private theorem ordinary_estimate (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {D : ℝ≥0∞} {R : ℝ} (hR : 0 ≤ R) (a b : Fin m → ℕ) (i : Fin (2*m)) (k p : Freq)
    (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j n, t j n ≤ 1) (j : Fin m)
    (hj : ¬(j = Auxiliary170.half i ∧ (ContactGraph.cycle m).odd i = true))
    (hbj : b j = 0) (htj : ∀ n, t j n = 1)
    {C e U y : ℝ} (hC : 2 ≤ C) (hu : 1 ≤ U) (hg : 1 / flowG L β^2 ≤ U)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hc : psi L β (arc i p k j) ≤ C*y)
    (hp : normalError L β D (arc i p k j) (C*e^2)) :
    let θ := arc i p k j
    let M := evenAmp L β R a i k j
    let B := mask L β D M (rk L β θ (psi L β θ))
    RowEstimate L β (incoming i p k j) θ (rows L β D R a b i k t p j) B
      (2*C*R^(a j+b j)) e U y True := by
  intro θ M B
  have hC' : 0 ≤ C := by linarith
  have hr := pow_nonneg hR (a j)
  have hM : ∀ A, ‖M A‖ ≤ R^a j := evenAmp_le hR a i k j
  have he : rows L β D R a b i k t p j = mask L β D M (Auxiliary77.kernel L β θ) := by
    have hx : oddAmp L β R b i k j = fun _ => 1 := by funext E; simp [oddAmp,hj,cm,hbj]
    rw [rows,hx,show t j = fun _ => 1 from funext htj,
      show shapeBlock L β (arc i p k j) (fun _ => 1) (fun _ => 1) = Auxiliary77.kernel L β θ
        from funext fun A => funext fun C => shapeBlock_one hb _ A C]
  have hco : Cov (incoming i p k j) B := by
    have hh := masked_mixed_cov (L:=L) (β:=β) D R a i p k j (psi L β θ)
    simpa only [delta,ite_eq_right hj,zero_add] using hh
  have hE := rank_energy hb θ (psi L β θ)
  rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hE
  have hB : energy L β B ≤ ENNReal.ofReal (2*C*R^(a j+b j)*y)^2 := by
    refine (mask_energy hr hM D _).trans ((mul_le_mul_right hE _).trans ?_)
    rw [← mul_pow, ← ENNReal.ofReal_mul hr,hbj,Nat.add_zero]
    apply pow_le_pow_left'; apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hc hr).trans (by nlinarith [show 0 ≤ C*R^a j*y by positivity])
  refine ⟨rows_bdd hL hb D hR a b i p k t ht j,
    Auxiliary2974.WideBallTraceWordExpansion.Bdd.masked (Auxiliary2974.WideBallTraceWordExpansion.rk_bdd ..) D hr hM,
    rows_cov hL hb D hR a b i p k t ht j,hco,
    (from_energy hB).mono (mul_le_of_le_one_right (by positivity) hy1), ?_, fun _ => hB, fun _ => ?_⟩
  · unfold B
    rw [he,mask_sub,ite_true,hbj,Nat.add_zero]
    exact (hp hr hM).mono (by nlinarith only [show 0 ≤ C*R^a j*e^2 by positivity])
  · unfold B
    rw [he,mask_sub,hbj,Nat.add_zero]
    refine (mask_energy hr hM D _).trans ((mul_le_mul_right (en_diff
      ((ker_finite hL hb θ).trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hg) _))
      (hE.trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal ((psi_le ..).trans hu)) _))) _).trans ?_)
    rw [← mul_pow,← ENNReal.ofReal_mul hr]
    apply pow_le_pow_left'; apply ENNReal.ofReal_le_ofReal
    have ht' := mul_nonneg hr (zero_le_one.trans hu)
    nlinarith only [ht',mul_le_mul_of_nonneg_right hC ht']

private def bridge (L : ℕ) (β : ℝ≥0) (η θ : Freq) (f : Mark) :=
  markRayleigh L β η * markRayleigh L β θ * clusterInner L β (normalizedMark L β η)
    (fun A => f A * normalizedMark L β θ A)

private def Cross (L : ℕ) (β : ℝ≥0) (a : ℝ≥0∞) (η θ : Freq) (d : ℝ) :=
  ∀ (f : Mark) (b : ℝ≥0), IsCovariant (η - θ) f → (∀ A : Finset Site, A.Nonempty → ‖f A‖ ≤ b) →
    ∀ v ∈ clusterHilbert L β θ, let Q := cut L β a
      let u := normalizedMark L β
      Auxiliary1208.sq L β (fun A => Q (markedBlock L β (fun _ E _ _ => f E) (Q v)) A -
        bridge L β η θ f * Q (u η) A * clusterInner L β (Q (u θ)) v) ≤
        ENNReal.ofReal ((d*b)^2) * Auxiliary1208.sq L β v

private theorem marked_estimate (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {D : ℝ≥0∞} {R : ℝ} (hR : 0 ≤ R) (a b : Fin m → ℕ) (i : Fin (2*m)) (k p : Freq)
    (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j n, t j n ≤ 1) (j : Fin m) (htj : ∀ n, t j n = 1)
    {C e U y : ℝ} (hC : 2 ≤ C) (he : 0 ≤ e) (he1 : e ≤ 1)
    (h0 : Op L β 0 (mask L β D (fun _ => 1) (Auxiliary77.kernel L β 0)) C)
    (hp : Cross L β D (delta i k j + arc i p k j) (arc i p k j) (C*e)) :
    let θ := arc i p k j
    let η := delta i k j + θ
    let M := evenAmp L β R a i k j
    let f := finLift (oddAmp L β R b i k j)
    let B := mask L β D M (mixedRank L β η θ (bridge L β η θ f))
    RowEstimate L β (incoming i p k j) θ (rows L β D R a b i k t p j) B
      (2*C*R^(a j+b j)) e U y False := by
  intro θ η M f B
  let r : ℝ≥0 := ⟨R^b j,pow_nonneg hR _⟩
  have hf (A : Shape) : ‖f A.val‖ ≤ (r:ℝ) := by
    unfold f; rw [finLift_coe]; exact oddAmp_le hR b i k j _
  have hc : IsCovariant (η-θ) f := by
    intro A hA z
    unfold η f
    rw [add_sub_cancel_right,← hA.coe_toFinset, ← Finset.coe_vadd_finset, finLift_coe,finLift_coe]
    exact oddAmp_cov R b i k j _ _
  let K := shapeBlock L β θ (oddAmp L β R b i k j) (t j)
  have hKb : Bdd K := ⟨R^b j / flowG L β ^ 2, by positivity, fun A C =>
    (shapeBlock_domination hL hb θ A C _ _ (ht j) (pow_nonneg hR _) (oddAmp_le hR b i k j)).2⟩
  have hK : K = coef L β θ f := by
    funext A C
    simp only [K,htj,NNReal.coe_one,Complex.ofReal_one,mul_one,coef,tsum_div_const,f]
  have hr := pow_nonneg hR (a j)
  have hM : ∀ A, ‖M A‖ ≤ R^a j := evenAmp_le hR a i k j
  have hcp : 0 ≤ C := by linarith
  have hB : Bdd B := Auxiliary2974.WideBallTraceWordExpansion.Bdd.masked (mixedRank_bdd ..) D hr hM
  have hA := rows_bdd hL hb D hR a b i p k t ht j
  let H := rows L β D R a b i k t p j
  have hE : Op L β θ (H - B) (C*R^(a j+b j)*e) := by
    have hx := mixed_error_op hL hb (η:=η) (a:=D) hKb hf hK (bridge L β η θ f)
      (mul_nonneg (mul_nonneg hcp he) r.coe_nonneg) (hp f r hc (fun A h => hf ⟨A,h⟩)) hr hM
    rw [show H = mask L β D M K from rfl, show B = _ from
      (rfl : B = mask L β D M (mixedRank L β η θ (bridge L β η θ f))),mask_sub]
    convert hx using 1
    change _ = _ * (_ * R^b j)
    rw [pow_add]; ring
  refine ⟨hA,hB,rows_cov hL hb D hR a b i p k t ht j,masked_mixed_cov D R a i p k j _,
    ?_,?_,False.elim,False.elim⟩
  · have hact : Op L β θ H (C*R^(a j+b j)) := by
      rw [mul_comm C]
      exact rows_op hL hb D hR a b i p k t ht j h0
    have hh := Auxiliary2974.WideBallTraceWordExpansion.Op.diff hb (by positivity : 0 ≤ C*R^(a j+b j))
      hA (Auxiliary2974.WideBallTraceWordExpansion.Bdd.sub hA hB) hact
      (hE.mono (mul_le_of_le_one_right (by positivity) he1))
    rwa [show H - (H-B) = B by abel, ← mul_assoc] at hh
  · rw [ite_false]
    exact hE.mono (by nlinarith only [show 0 ≤ C*R^(a j+b j)*e by positivity])

private def isOddMark (i : Fin (2*m)) (j : Fin m) :=
  j = Auxiliary170.half i ∧ (ContactGraph.cycle m).odd i = true

private def plain (i : Fin (2*m)) (J : Finset (Fin m)) :=
  Finset.univ.filter fun j => j ∉ J ∧ ¬ isOddMark i j

omit [NeZero m] in
private theorem plain_many (i : Fin (2*m)) (J : Finset (Fin m)) (hJ : J.card ≤ 1)
    (hm : 1424 ≤ 2*m) : m + 698 ≤ 2*(plain i J).card := by
  have hl : (insert (Auxiliary170.half i) J)ᶜ ⊆ plain i J := by
    intro j hj
    simp only [Finset.mem_compl, Finset.mem_insert,not_or] at hj
    simp [plain,isOddMark,hj.1,hj.2]
  have h := Finset.card_le_card hl
  have ht := Finset.card_compl_add_card (insert (Auxiliary170.half i) J)
  rw [Fintype.card_fin] at ht
  have hc := Finset.card_insert_le (Auxiliary170.half i) J
  omega

private def coeffAt (L : ℕ) (β : ℝ≥0) (R : ℝ) (b : Fin m → ℕ) (i : Fin (2*m))
    (p k : Freq) (j : Fin m) : ℂ :=
  let θ := arc i p k j
  if isOddMark i j then bridge L β (delta i k j + θ) θ (finLift (oddAmp L β R b i k j))
  else (psi L β θ : ℂ)

private def leading (L : ℕ) (β : ℝ≥0) (D : ℝ≥0∞) (R : ℝ) (a b : Fin m → ℕ)
    (i : Fin (2*m)) (k : Freq) (t : Fin m → ℕ → ℝ≥0) (J : Finset (Fin m)) (p : Freq) (j : Fin m) :=
  if j ∈ J then rows L β D R a b i k t p j else
    mask L β D (evenAmp L β R a i k j)
      (mixedRank L β (delta i k j + arc i p k j) (arc i p k j) (coeffAt L β R b i p k j))

private theorem row_estimate (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {D : ℝ≥0∞} {R : ℝ} (hR : 0 ≤ R) (a b : Fin m → ℕ) (i : Fin (2*m)) (k p : Freq)
    (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j n, t j n ≤ 1) (J : Finset (Fin m))
    (hout : ∀ j ∉ J, ∀ n, t j n = 1) (hbo : ∀ j, ¬isOddMark i j → b j = 0) (j : Fin m)
    {C e U y : ℝ} (hC : 2 ≤ C) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hu : 1 ≤ U) (hg : 1 / flowG L β^2 ≤ U) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hc : psi L β (arc i p k j) ≤ C*y)
    (hp : normalError L β D (arc i p k j) (C*e^2))
    (h0 : Op L β 0 (mask L β D (fun _ => 1) (Auxiliary77.kernel L β 0)) C)
    (hx : Cross L β D (p+k) p (C*e)) :
    RowEstimate L β (incoming i p k j) (incoming i p k (j+1)) (rows L β D R a b i k t p j)
      (leading L β D R a b i k t J p j) (2*C*R^(a j+b j)) e U y (j ∈ plain i J) := by
  rw [incoming_next]
  by_cases hj : j ∈ J
  · rw [leading,ite_eq_left hj,show (j ∈ plain i J) = False by simp [plain,hj]]
    have hB := rows_bdd hL hb D hR a b i p k t ht j
    have hco := rows_cov hL hb D hR a b i p k t ht j
    refine ⟨hB,hB,hco,hco,(rows_op hL hb D hR a b i p k t ht j h0).mono ?_,?_,False.elim,False.elim⟩
    · rw [mul_comm _ C]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [sub_self]
    intro v _ _ _
    simp [Auxiliary2974.WideBallTraceWordExpansion.squareSize,Auxiliary77.operate]
  rw [leading,ite_eq_right hj]
  by_cases ho : isOddMark i j
  · have hθ : arc i p k j = p := by simp [arc,ho.1]
    have hδ : delta i k j = k := ite_eq_left ho
    have hh : Cross L β D (delta i k j + arc i p k j) (arc i p k j) (C*e) := by
      rw [hδ,hθ,add_comm]; exact hx
    rw [show (j ∈ plain i J) = False by simp [plain,ho]]
    simp only [coeffAt,ite_eq_left ho]
    exact marked_estimate hL hb hR a b i k p t ht j (hout j hj) hC he he1 h0 hh
  have hδ : delta i k j = 0 := ite_eq_right ho
  rw [show (j ∈ plain i J) = True by simp [plain,ho,hj]]
  simp only [coeffAt,ite_eq_right ho,hδ,zero_add]
  exact ordinary_estimate hL hb hR a b i k p t ht j ho (hbo j ho) (hout j hj)
    hC hu hg hy hy1 hc hp

private theorem leading_bound (hb : (β : ℝ≥0∞) < criticalIntensity L) (hm : 1424 ≤ 2*m)
    (θ : Fin m → Freq) (K B : Fin m → Kernel) (D : Fin m → ℝ) (P : Finset (Fin m))
    (hp : m + 698 ≤ 2*P.card) (hD : ∀ i, 0 ≤ D i)
    {e U y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (h : ∀ j, RowEstimate L β (θ j) (θ (j+1)) (K j) (B j) (D j) e U y (j ∈ P)) :
    ‖∑' A, terms L β B A‖ₑ ≤ ENNReal.ofReal ((∏ i, D i) * (y^2 * y^40)) := by
  obtain ⟨j,hj,hn⟩ := Auxiliary2974.WideBallTraceWordExpansion.adjacent P (by omega)
  let r i := if i ∈ P then ENNReal.ofReal y else 1
  have hr i : r i ≠ ⊤ := by unfold r; split_ifs <;> simp
  let S := (Finset.univ.erase j).erase (j+1)
  have hprod : (∏ i ∈ S, r i) ≤ ENNReal.ofReal y ^ 40 := by
    let E := S.filter (· ∈ P)
    have hcard : 40 ≤ E.card := by
      rw [show E = (P.erase j).erase (j+1) by ext; simp [E,S,and_assoc]]
      simp only [Finset.card_erase_eq_ite]
      split_ifs <;> omega
    rw [show (∏ i ∈ S, r i) = (ENNReal.ofReal y) ^ E.card by simp [E,Finset.prod_filter,r,
      ← Finset.prod_const]]
    exact pow_le_pow_right_of_le_one' (ENNReal.ofReal_le_one.mpr hy1) hcard
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hD i), ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow hy,ENNReal.ofReal_pow hy,pow_two]
  refine (product_trace hb (by omega) θ B (fun l => ⟨(h l).bb,(h l).cb⟩) j D hD r
    (fun _ => ENNReal.ofReal y) hr ?_ ?_).trans (mul_le_mul_right (mul_le_mul_right hprod _) _)
  · intro i
    by_cases hi : i ∈ P
    · rw [show r i = ENNReal.ofReal y from ite_eq_left hi, ← ENNReal.ofReal_mul (hD _)]
      exact from_energy ((h i).hs hi)
    rw [show r i = 1 from ite_eq_right hi,mul_one]
    exact (h i).main
  · intro i hi
    have hi' : i ∈ P := by simp only [Finset.mem_insert,Finset.mem_singleton] at hi; rcases hi with rfl|rfl <;> assumption
    have hs := (h i).hs hi'
    refine ⟨hs.trans_lt (by finiteness), (ENNReal.rpow_le_rpow hs (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_⟩
    rw [← ENNReal.rpow_natCast_mul,ENNReal.ofReal_mul (hD _)]
    norm_num

open Auxiliary2975.AlternatingMarkedTraceProfiles (cutLevel radius)
private abbrev innerScale (L : ℕ) (β : ℝ≥0) := flowLambda L β ^ (-0.000001:ℝ) / 2
private abbrev wideScale (L : ℕ) (β : ℝ≥0) := flowLambda L β ^ (-1/128:ℝ)
private abbrev position (L : ℕ) (β : ℝ≥0) (p : Freq) := torusFreqNorm p * corrLength L β
private abbrev cost (m : ℕ) (C X : ℝ) := 2^m * (2*C)^m * (24^4+X^2*2^7)
private abbrev outerCost (m : ℕ) (C : ℝ) := (2*C)^m * (24^4 * 2304^40)

private theorem major_bound (hξ : 0 < corrLength L β) (hd : 0 < flowLambda L β)
    (hd1 : flowLambda L β ≤ 1) (p : Freq) (hp : position L β p ≤ wideScale L β) :
    psi L β p ^ 2 ≤ 24^4 * major L β p := by
  have h := Auxiliary2974.WideBallTraceWordExpansion.decay (X:=0) hξ hd hd1 p hp
  simp only [show (0:ℝ)^2 = 0 by norm_num,zero_mul,add_zero] at h
  exact le_of_mul_le_mul_right (h.trans_eq (by ring)) (Real.rpow_pos_of_pos hd _)

private theorem psi_annulus (hd : 0 < flowLambda L β) (p : Freq)
    (hp : innerScale L β ≤ position L β p) :
    psi L β p ≤ 2304 * flowLambda L β ^ (0.000004:ℝ) := by
  let d := flowLambda L β
  let x := position L β p
  have h : 1 / (1 + x ^ 2 / 12) ≤ 48 / (d ^ (-0.000001 : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by unfold d; positivity)]
    have hh := pow_le_pow_left₀ (by unfold innerScale; positivity) hp 2
    change (d ^ (-0.000001 : ℝ) / 2)^2 ≤ x^2 at hh
    nlinarith
  rw [psi,F22.psiAtFrequency,Auxiliary460.psi_eq,← one_div]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
  rw [div_pow,← pow_mul,← Real.rpow_mul_natCast hd.le,div_eq_mul_inv,← Real.rpow_neg hd.le]
  norm_num [d]

omit [NeZero m] in
private theorem psi_arc (hξ : 0 < corrLength L β) (i : Fin (2*m)) (p k : Freq)
    (hk : position L β k ≤ 1) (j : Fin m) {C : ℝ} (hC : 4 ≤ C) :
    psi L β (arc i p k j) ≤ C * psi L β p := by
  unfold arc
  split_ifs
  · have hh := (Auxiliary2988.ShiftedRunFrequencyTails.freq_shift hξ p k hk).2
    have hn : 0 ≤ torusFreqNorm p * corrLength L β := by unfold torusFreqNorm; positivity
    have h : F22.psiAtFrequency L β (p+k) ≤ 2 * F22.psiAtFrequency L β p := by
      rw [F22.psiAtFrequency,F22.psiAtFrequency,Auxiliary460.psi_eq,Auxiliary460.psi_eq,← one_div,← one_div,← mul_div_assoc]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_left₀ hn hh 2,sq_nonneg (torusFreqNorm (p+k) * corrLength L β - 1)]
    have hn' : 0 ≤ F22.psiAtFrequency L β (p+k) := by rw [F22.psiAtFrequency,Auxiliary460.psi_eq]; positivity
    refine (pow_le_pow_left₀ hn' h 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)

private theorem compare_decay (m : ℕ) {C X : ℝ} (hC : 0 ≤ C) (hξ : 0 < corrLength L β)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1) (p : Freq)
    (hp : position L β p ≤ wideScale L β) :
    let e := flowLambda L β ^ (1/576:ℝ)
    let U := X * flowLambda L β ^ (-0.574:ℝ)
    2^m * ((2*C)^m * radius L β ^ 2 * (psi L β p ^ 2 * e + U^2 * (e^2)^347)) ≤
      cost m C X * flowLambda L β ^ (0.000002:ℝ) * major L β p := by
  intro e U
  have hM := (sq_nonneg _).trans (major_bound hξ hd hd1 p hp)
  have hn : 0 ≤ major L β p := nonneg_of_mul_nonneg_right hM (by norm_num)
  have h := Auxiliary2974.WideBallTraceWordExpansion.decay (X:=X) hξ hd hd1 p hp
  have hpow : radius L β ^ 2 * e ≤ flowLambda L β ^ (0.000002:ℝ) := by
    unfold radius e
    rw [← Real.rpow_mul_natCast hd.le,← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity : (0:ℝ) ≤ 2^m)).trans ?_
  rw [show (2:ℝ)^m * ((2*C)^m * radius L β ^ 2 * ((24^4+X^2*2^7)*e*major L β p)) =
    cost m C X * (radius L β ^ 2 * e) * major L β p by unfold cost; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by unfold cost; positivity)) hn

private theorem outer_decay (m : ℕ) {C : ℝ} (hC : 0 ≤ C) (hξ : 0 < corrLength L β)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1) (p : Freq)
    (hp : position L β p ≤ wideScale L β) (hs : innerScale L β ≤ position L β p) :
    (2*C)^m * radius L β ^ 2 * (psi L β p ^ 2 * psi L β p ^ 40) ≤
      outerCost m C * flowLambda L β ^ (0.000002:ℝ) * major L β p := by
  have hy := major_bound hξ hd hd1 p hp
  have hn : 0 ≤ major L β p := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hy) (by norm_num)
  have hpow : radius L β ^ 2 * (flowLambda L β ^ (0.000004:ℝ))^40 ≤ flowLambda L β ^ (0.000002:ℝ) := by
    unfold radius
    rw [← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast hd.le,← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  have hq := pow_le_pow_left₀ (sq_nonneg _) (psi_annulus hd p hs) 40
  rw [mul_pow] at hq
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hy hq (by positivity) (by positivity))
    (show 0 ≤ (2*C)^m * radius L β ^ 2 by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (show 0 ≤ outerCost m C by unfold outerCost; positivity)) hn)
  unfold outerCost
  ring

private abbrev exactTrace (L : ℕ) (β : ℝ≥0) (a b : Fin m → ℕ) (i : Fin (2*m))
    (k : Freq) (t : Fin m → ℕ → ℝ≥0) (p : Freq) :=
  ∑' A, terms L β (rows L β (cutLevel L β) (radius L β) a b i k t p) A

private abbrev mainTrace (L : ℕ) (β : ℝ≥0) (a b : Fin m → ℕ) (i : Fin (2*m))
    (k : Freq) (t : Fin m → ℕ → ℝ≥0) (J : Finset (Fin m)) (p : Freq) :=
  ∑' A, terms L β (leading L β (cutLevel L β) (radius L β) a b i k t J p) A

private structure Wide (L : ℕ) (β : ℝ≥0) (C X : ℝ) : Prop where
  hL : 1 ≤ L
  hb : (β : ℝ≥0∞) < criticalIntensity L
  hd : 0 < flowLambda L β
  hd1 : flowLambda L β ≤ 1
  hξ : 0 < corrLength L β
  hC : 4 ≤ C
  hX : 1 ≤ X
  hg : 1 / flowG L β ^ 2 ≤ X * flowLambda L β ^ (-0.574:ℝ)
  zero : Op L β 0 (mask L β (cutLevel L β) (fun _ => 1) (Auxiliary77.kernel L β 0)) C
  normal : ∀ p, normalError L β (cutLevel L β) p (C * (flowLambda L β ^ (1/576:ℝ))^2)
  cross : ∀ η θ, position L β η ≤ 2 * wideScale L β → position L β θ ≤ 2 * wideScale L β →
    Cross L β (cutLevel L β) η θ (C * flowLambda L β ^ (1/576:ℝ))

private theorem Wide.bound {C X : ℝ} (w : Wide L β C X) (hm : 1424 ≤ 2*m)
    (a b : Fin m → ℕ) (hdeg : ∑ j, (a j + b j) = 2) (i : Fin (2*m))
    (hbo : ∀ j, ¬ isOddMark i j → b j = 0) (k : Freq) (hk : position L β k ≤ 1)
    (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j n, t j n ≤ 1) (J : Finset (Fin m)) (hJ : J.card ≤ 1)
    (hout : ∀ j ∉ J, ∀ n, t j n = 1) (p : Freq) (hp : position L β p ≤ wideScale L β) :
    let d := flowLambda L β
    let f := exactTrace L β a b i k t p
    let g := mainTrace L β a b i k t J p
    ‖f-g‖ₑ ≤ ENNReal.ofReal (cost m C X * d ^ (0.000002:ℝ) * major L β p) ∧
    (innerScale L β ≤ position L β p →
      ‖g‖ₑ ≤ ENNReal.ofReal (outerCost m C * d ^ (0.000002:ℝ) * major L β p)) := by
  intro d f g
  let R := radius L β
  let e := d ^ (1/576:ℝ)
  let U := X * d ^ (-0.574:ℝ)
  let D j := 2*C*R^(a j+b j)
  have hd := w.hd
  have hC := w.hC
  have hc : 0 ≤ C := by linarith
  have hr : 0 ≤ R := Real.rpow_nonneg hd.le _
  have he : 0 ≤ e := Real.rpow_nonneg hd.le _
  have he1 : e ≤ 1 := Real.rpow_le_one hd.le w.hd1 (by norm_num)
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le w.hX
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd w.hd1 (by norm_num))
  have hwide : 1 ≤ wideScale L β := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd w.hd1 (by norm_num)
  have hshift : position L β (p+k) ≤ position L β p + 1 :=
    (Auxiliary2988.ShiftedRunFrequencyTails.freq_shift w.hξ p k hk).1
  have hx := w.cross (p+k) p (by linarith) (by linarith)
  have h (j : Fin m) := row_estimate w.hL w.hb hr a b i k p t ht J hout hbo j
    (by linarith : 2 ≤ C) he he1 hu w.hg (sq_nonneg _) (psi_le L β p)
    (psi_arc w.hξ i p k hk j hC) (w.normal _) w.zero hx
  have hP := plain_many i J hJ hm
  have hD (j : Fin m) : 0 ≤ D j := by unfold D; positivity
  have hprod : (∏ j, D j) = (2*C)^m * R^2 := by
    unfold D
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin,Finset.prod_pow_eq_pow_sum,hdeg]
  constructor
  · have hh := compare_rows w.hb (by omega) (incoming i p k) _ _ D _ hP hD he he1 hu (sq_nonneg _) (psi_le L β p) h
    rw [hprod] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (compare_decay m hc w.hξ hd w.hd1 p hp))
  intro hs
  have hh := leading_bound w.hb hm (incoming i p k) _ _ D _ hP hD (sq_nonneg _) (psi_le L β p) h
  rw [hprod] at hh
  exact hh.trans (ENNReal.ofReal_le_ofReal (outer_decay m hc w.hξ hd w.hd1 p hp hs))

private theorem major_nonneg (hξ : 0 < corrLength L β) (p : Freq) : 0 ≤ major L β p :=
  Auxiliary344.profile_nonneg _ _ hξ.le p

private theorem major_integrate (hξ : 0 < corrLength L β) {A : ℝ} (hA : 0 ≤ A)
    {s : Set Freq} (hs : MeasurableSet s) {f : Freq → ℂ}
    (h : ∀ p ∈ s, ‖f p‖ₑ ≤ ENNReal.ofReal (A * major L β p)) :
    (∫⁻ p in s, ‖f p‖ₑ ∂nuMeasure L β) ≤ ENNReal.ofReal (A * 12^6) := by
  rw [ENNReal.ofReal_mul hA]
  refine le_trans ?_ (mul_le_mul_right ((setLIntegral_le_lintegral s _).trans
    (Auxiliary2974.WideBallTraceWordExpansion.major_integral hξ)) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' hs fun p hp => (h p hp).trans_eq (ENNReal.ofReal_mul hA)

private theorem integral_of_bound (μ : Measure Freq) (f : Freq → ℂ) {B : ℝ} (hb : 0 ≤ B)
    (h : (∫⁻ p, ‖f p‖ₑ ∂μ) ≤ ENNReal.ofReal B) : (∫ p, ‖f p‖ ∂μ) ≤ B := by
  have hh := eNorm_integral_le_lintegral_eNorm (μ:=μ) (fun p => ‖f p‖)
  simp only [eNorm_norm] at hh
  rw [← ofReal_norm,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff hb).mp (hh.trans h)

private abbrev totalCost (m : ℕ) (C X A Ct : ℝ) :=
  ((cost m C X + A + outerCost m C) * 12^6 + C^m * Ct) / continuumC4

private theorem Wide.reduce {C X : ℝ} (w : Wide L β C X) (hm : 1424 ≤ 2*m)
    (a b : Fin m → ℕ) (hdeg : ∑ j, (a j + b j) = 2) (i : Fin (2*m))
    (hbo : ∀ j, ¬ isOddMark i j → b j = 0) (k : Freq) (hk : position L β k ≤ 1)
    (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j n, t j n ≤ 1) (J : Finset (Fin m)) (hJ : J.card ≤ 1)
    (hout : ∀ j ∉ J, ∀ n, t j n = 1) (f g : Freq → ℂ)
    (hf : ∀ p, f p = exactTrace L β a b i k t p) {A Ct ε : ℝ} (hA : 0 ≤ A)
    (hCt : 0 ≤ Ct) (hε : 0 ≤ ε)
    (hinner : ∀ p, position L β p ≤ innerScale L β →
      ‖mainTrace L β a b i k t J p - g p‖ ≤ A * (ε + flowLambda L β ^ (0.000002:ℝ)) * major L β p)
    (hext : (∫⁻ p in {p | wideScale L β < position L β p}, ‖f p‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (C^m * (Ct * flowLambda L β ^ (1/100:ℝ)))) :
    let s := {p | position L β p ≤ innerScale L β}
    let B := totalCost m C X A Ct
    let x := flowLambda L β ^ (0.000002:ℝ)
    (∫ p in s, ‖f p - g p‖ ∂nuMeasure L β) / continuumC4 ≤ B * (ε + x) ∧
    (∫ p in sᶜ, ‖f p‖ ∂nuMeasure L β) / continuumC4 ≤ B * x := by
  intro s B x
  have hC : 0 ≤ C := le_trans (by norm_num) w.hC
  have hd := w.hd
  have hx : 0 ≤ x := Real.rpow_nonneg hd.le _
  have hc : 0 < continuumC4 := by unfold continuumC4; positivity
  have hm' : Measurable (position L β) := by unfold position torusFreqNorm; fun_prop
  have hs : MeasurableSet s := measurableSet_le hm' measurable_const
  have hw := w.bound hm a b hdeg i hbo k hk t ht J hJ hout
  have hq : innerScale L β ≤ wideScale L β :=
    (half_le_self (Real.rpow_nonneg hd.le _)).trans (Real.rpow_le_rpow_of_exponent_ge hd w.hd1 (by norm_num))
  have hu : 0 ≤ cost m C X := by unfold cost; positivity
  have hv : 0 ≤ outerCost m C := by unfold outerCost; positivity
  let Z := cost m C X + A + outerCost m C
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hc' (z : ℝ) (hz' : 0 ≤ z) (F : Freq → ℂ) (S : Set Freq)
      (h : (∫⁻ p in S, ‖F p‖ₑ ∂nuMeasure L β) ≤ ENNReal.ofReal ((Z*z)*12^6) +
        ENNReal.ofReal (C^m*(Ct*z))) :
      (∫ p in S, ‖F p‖ ∂nuMeasure L β) / continuumC4 ≤ B*z := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    refine (div_le_div_of_nonneg_right (integral_of_bound _ F (by positivity) h) hc.le).trans_eq ?_
    change _ = ((Z * 12^6 + C^m * Ct) / continuumC4)*z
    ring
  constructor
  · refine hc' _ (by positivity) (fun p => f p-g p) s ((major_integrate w.hξ
      (by positivity : 0 ≤ Z*(ε+x)) hs ?_).trans (le_add_of_nonneg_right bot_le))
    intro p hp
    have h := (hw p (le_trans hp hq)).1
    rw [← hf p,← ofReal_norm] at h
    have hm := major_nonneg w.hξ p
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ cost m C X*x*major L β p)).mp h
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mainTrace L β a b i k t J p) _).trans
      ((add_le_add h1 (hinner p hp)).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hm
    change cost m C X*x + A*(ε+x) ≤ Z*(ε+x)
    unfold Z; nlinarith [mul_nonneg hu hε,mul_nonneg hv (add_nonneg hε hx)]
  let T := sᶜ ∩ {p | position L β p ≤ wideScale L β}
  let U := {p | wideScale L β < position L β p}
  have hsub : sᶜ ⊆ T ∪ U := fun p hp => (le_or_gt (position L β p) _).imp (fun h => ⟨hp,h⟩) id
  refine hc' x hx f sᶜ ((lintegral_mono_set hsub).trans ((lintegral_union_le _ T U).trans (add_le_add
    (major_integrate w.hξ (mul_nonneg hz hx) (hs.compl.inter (measurableSet_le hm' measurable_const)) ?_)
    (hext.trans (ENNReal.ofReal_le_ofReal ?_)))))
  · rintro p ⟨hp,hpw⟩
    have hh := hw p hpw
    have hm := major_nonneg w.hξ p
    have ht := hh.2 (le_of_not_ge hp)
    rw [hf p,← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [← ofReal_norm] at ht
    have he := hh.1
    rw [← ofReal_norm] at he
    refine (norm_le_norm_sub_add _ (mainTrace L β a b i k t J p)).trans
      ((add_le_add ((ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ cost m C X*x*major L β p)).mp he)
        ((ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ outerCost m C*x*major L β p)).mp ht)).trans ?_)
    rw [← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold Z; linarith) hx) hm
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd w.hd1 (by norm_num)) hCt) (by positivity)

end
end Z6.Auxiliary2984.TwoFrequencyMarkedCycleProfile
