module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec10
import Z6.Analysis.Interpolation
import Z6.Assembly.MomentGenerator
import Z6.Assembly.SigmaTransformEqRayleigh
import Z6.Foundations.SmallFrequency
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import Z6.Spatial.MarkProfileDerivativeBoundsAux

/-!
# Fourier derivative estimates for the phased path remainder

The pointwise spatial moment bounds control derivatives in physical frequencies on the unit
frequency ball.
-/

@[expose] public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory

noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 6)
private abbrev Site := Fin 6 → ℤ

variable {m : ℕ} {ξ B C : ℝ}

private def W (ξ : ℝ) (m : ℕ) (z : Site) := ENNReal.ofReal ((max 1 (‖latticeEuclid z‖ / ξ)) ^ m)
def Ctrl (m : ℕ) (ξ : ℝ) (f : Space → ℂ) (a : ℝ≥0∞) : Prop :=
  a ≠ ⊤ → ContDiff ℝ m f ∧ ∀ k : ℕ, k ≤ m → ∀ x,
    ‖iteratedFDeriv ℝ k f x‖ₑ ≤ a * ENNReal.ofReal (ξ ^ k)
private theorem Ctrl.mono {f : Space → ℂ} {a b : ℝ≥0∞} (hf : Ctrl m ξ f a) (hab : a ≤ b) : Ctrl m ξ f b := by
  intro hb
  obtain ⟨h,h'⟩ := hf (ne_top_of_le_ne_top hb hab)
  exact ⟨h, fun k hk x => (h' k hk x).trans (mul_le_mul_left hab _)⟩
private theorem Ctrl.scale {f : Space → ℂ} {a : ℝ≥0∞} (hf : Ctrl m ξ f a) (t : ℝ≥0∞) :
    Ctrl m ξ (fun x => (t.toReal : ℂ) * f x) (t * a) := by
  intro h
  by_cases ht : t = 0
  · simp only [ht, ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul]
    exact ⟨contDiff_const, fun k _ x => by simp⟩
  have ha : a ≠ ⊤ := by rintro rfl; exact h (ENNReal.mul_top ht)
  obtain ⟨hd,hm⟩ := hf ha
  refine ⟨contDiff_const.mul hd, fun k hk x => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun u : Space => (t.toReal : ℂ) • f u) x‖ₑ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (i := k) (hd.contDiffAt.of_le (by exact_mod_cast hk)), eNorm_smul,
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_assoc]
  exact mul_le_mul' ENNReal.ofReal_toReal_le (hm k hk x)
private theorem ctrl_sum {ι : Type*} {g : ι → Space → ℂ} {u : ι → ℝ≥0∞}
    (h : ∀ i, Ctrl m ξ (g i) (u i)) : Ctrl m ξ (fun x => ∑' i, g i x) (∑' i, u i) := by
  intro ht
  have hi (i) := h i (ENNReal.lt_top_of_tsum_ne_top ht i).ne
  have hd (i) : ContDiff ℝ ((m : ℕ∞) : WithTop ℕ∞) (g i) := (hi i).1
  let v (k : ℕ) (i : ι) := (u i * ENNReal.ofReal (ξ^k)).toReal
  have hs (k : ℕ) (_ : (k : ℕ∞) ≤ m) : Summable (v k) := by
    unfold v
    exact ENNReal.summable_toReal (by rw [ENNReal.tsum_mul_right]; exact ENNReal.mul_ne_top ht ENNReal.ofReal_ne_top)
  have hm (k : ℕ) (i : ι) (x : Space) (hk : (k : ℕ∞) ≤ m) :
      ‖iteratedFDeriv ℝ k (g i) x‖ ≤ v k i := by
    simpa only [toReal_eNorm] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.lt_top_of_tsum_ne_top ht i).ne ENNReal.ofReal_ne_top)
      ((hi i).2 k (by exact_mod_cast hk) x)
  refine ⟨contDiff_tsum hd hs hm, fun k hk x => ?_⟩
  rw [iteratedFDeriv_tsum_apply hd hs hm (by exact_mod_cast hk), ← ENNReal.tsum_mul_right]
  exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun i => (hi i).2 k hk x)
private theorem phase (hξ : 0 < ξ) (m : ℕ) (z : Site) :
    Ctrl m ξ (fun x => F16.latticePhase x z) (W ξ m z) := by
  let v := latticeEuclid z
  let l : Space →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM.comp (innerSL ℝ v)
  let g := fun x => Complex.exp (l x)
  have he : (fun x => F16.latticePhase x z) = g := by
    funext x; simp [g, l, v, F16.latticePhase, real_inner_comm x]
  let t := (ContinuousLinearMap.toSpanSingleton ℂ l).restrictScalars ℝ
  have hl : ‖l‖ ≤ ‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x; simpa [l] using norm_inner_le_norm (𝕜 := ℝ) v x
  have ht : ‖t‖ ≤ ‖v‖ := by simpa [t] using hl
  have hd : fderiv ℝ g = t ∘ g := funext fun x => (l.hasFDerivAt.cexp).fderiv
  have hg : ContDiff ℝ ⊤ g := l.contDiff.cexp
  have hb (k : ℕ) (x : Space) : ‖iteratedFDeriv ℝ k g x‖ ≤ ‖v‖ ^ k := by
    induction k with
    | zero => simp [g, l, Complex.norm_exp]
    | succ k ih =>
      rw [← norm_iteratedFDeriv_fderiv, hd, pow_succ']
      exact (t.norm_iteratedFDeriv_comp_left hg.contDiffAt le_top).trans
        (mul_le_mul ht ih (norm_nonneg _) (norm_nonneg _))
  rw [he]
  intro _
  refine ⟨hg.of_le le_top, fun k hk x => ?_⟩
  rw [← ofReal_norm, W, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (hb k x).trans ((le_of_eq (show ‖v‖^k = (‖v‖/ξ)^k * ξ^k by rw [← mul_pow, div_mul_cancel₀ _ hξ.ne'])).trans ?_)
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (le_max_right 1 _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hk)) (by positivity)

def line (w : Space) (e : Fin 6) (t : ℝ) := w + t • EuclideanSpace.single e (1 : ℝ)
structure Jet (m : ℕ) (ξ : ℝ) (w : Space) (f : Space → ℂ) (B : ℝ) : Prop where
  hd : ContDiffAt ℝ m f w
  bd : ∀ e, ∀ i : ℕ, i ≤ m → ‖iteratedDeriv i (f ∘ line w e) 0‖ ≤ B * ξ^i
private theorem Ctrl.jet {f : Space → ℂ} {w : Space} (hf : Ctrl m ξ f (ENNReal.ofReal B)) (hB : 0 ≤ B) (hx : 0 < ξ) :
    Jet m ξ w f B := by
  obtain ⟨hd,hu⟩ := hf ENNReal.ofReal_ne_top
  refine ⟨hd.contDiffAt, fun e i hi => ?_⟩
  unfold Function.comp line
  rw [Auxiliary861.iteratedDeriv_line i f w (EuclideanSpace.single e 1) (hd.contDiffAt.of_le (by exact_mod_cast hi))]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simpa [ENNReal.toReal_ofReal hB, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hx.le _)]
    using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hu i hi w)
private theorem cd {f : Space → ℂ} {w : Space} (hf : ContDiffAt ℝ m f w) (e : Fin 6) :
    ContDiffAt ℝ m (f ∘ line w e) (0 : ℝ) :=
  ContDiffAt.comp (0 : ℝ) (by simpa [line] using hf : ContDiffAt ℝ m f (line w e 0)) (by unfold line; fun_prop)
theorem Jet.plus {f g : Space → ℂ} {w : Space} {D : ℝ} (hf : Jet m ξ w f B) (hg : Jet m ξ w g D)
    (c : ℂ) : Jet m ξ w (fun x => f x + c * g x) (B + ‖c‖ * D) := by
  refine ⟨hf.hd.add (contDiffAt_const.mul hg.hd), fun e i hi => ?_⟩
  have hi' : (i : WithTop ℕ∞) ≤ m := by exact_mod_cast hi
  change ‖iteratedDeriv i ((f ∘ line w e) + fun u => c * (g ∘ line w e) u) 0‖ ≤ _
  rw [iteratedDeriv_add ((cd hf.hd e).of_le hi')
    ((contDiffAt_const.mul (cd hg.hd e)).of_le hi'), iteratedDeriv_const_mul_field]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, add_mul, mul_assoc]
  exact add_le_add (hf.bd e i hi) (mul_le_mul_of_nonneg_left (hg.bd e i hi) (norm_nonneg _))

private theorem conv {u v : ℝ → ℂ} {k j : ℕ} (hj : j ≤ k+1) (hk : k ≤ m)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : 0 < ξ)
    (hu : ∀ i, i < j → ‖iteratedDeriv i u 0‖ ≤ B * ξ^i)
    (hv : ∀ i, i ≤ m → ‖iteratedDeriv i v 0‖ ≤ C * ξ^i) :
    ‖∑ i ∈ Finset.range j, (k.choose i : ℂ) * iteratedDeriv i u 0 * iteratedDeriv (k-i) v 0‖ ≤
      2^m * (B*C*ξ^k) := by
  refine (norm_sum_le _ _).trans ?_
  have h : (∑ i ∈ Finset.range j, (k.choose i : ℝ)) ≤ 2^m := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
      (fun i _ _ => Nat.cast_nonneg _)).trans ?_
    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij := Finset.mem_range.mp hi
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hu i hij) (by positivity))
    (hv _ (by omega)) (norm_nonneg _) (by positivity)).trans_eq ?_
  calc
    _ = (k.choose i : ℝ) * (B*C*(ξ^i * ξ^(k-i))) := by ring
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le (by omega)]

def amp (m : ℕ) (C : ℝ) := 1 + 4 * 2^m * C
-- Isolate the top derivative of q in the Leibniz rule for q * g = f * h.
private theorem quotient {f g h q : Space → ℂ} {w : Space} (hf : Jet m ξ w f B) (hg : Jet m ξ w g C) (hh : Jet m ξ w h C)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : 0 < ξ) (hn : 1/2 ≤ ‖g w‖)
    (he : ∀ x, q x * g x = f x * h x) :
    Jet m ξ w q (amp m C ^ (m+1) * B) := by
  have hn' : g w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd : ContDiffAt ℝ m q w := by
    refine ((hf.hd.mul hh.hd).mul (hg.hd.inv hn')).congr_of_eventuallyEq ?_
    filter_upwards [hg.hd.continuousAt.eventually_ne hn'] with x hx'
    exact (eq_div_iff hx').mpr (he x) |>.trans (div_eq_mul_inv _ _)
  refine ⟨hd, fun e k hk => ?_⟩
  let A := amp m C
  have ha : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hp : 0 < A := by linarith
  suffices ‖iteratedDeriv k (q ∘ line w e) 0‖ ≤ A^(k+1)*B*ξ^k from
    this.trans (by change _ ≤ A^(m+1)*B*ξ^k; gcongr)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk' : (k : WithTop ℕ∞) ≤ m := by exact_mod_cast hk
    have eq : (q ∘ line w e) * (g ∘ line w e) = (f ∘ line w e) * (h ∘ line w e) :=
      funext fun t => he _
    have hv := congrArg (fun a : ℝ → ℂ => iteratedDeriv k a (0 : ℝ)) eq
    rw [iteratedDeriv_mul ((cd hd e).of_le hk') ((cd hg.hd e).of_le hk'),
      iteratedDeriv_mul ((cd hf.hd e).of_le hk') ((cd hh.hd e).of_le hk'),
      Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      iteratedDeriv_zero, Function.comp_apply, show line w e 0 = w by simp [line]] at hv
    have hu (i : ℕ) (hi : i < k) : ‖iteratedDeriv i (q ∘ line w e) 0‖ ≤ A^k * B * ξ^i :=
      (ih i hi (by omega)).trans (by gcongr; exact hi)
    have hh' := (norm_sub_le _ _).trans (add_le_add
      (conv le_rfl hk hB hC hx (fun i hi => hf.bd e i (by omega)) (hh.bd e))
      (conv (Nat.le_succ k) hk (mul_nonneg (pow_nonneg hp.le _) hB) hC hx hu (hg.bd e)))
    rw [← eq_sub_of_add_eq' hv, norm_mul] at hh'
    have ht := (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans hh'
    have hl := mul_le_mul_of_nonneg_right (one_le_pow₀ ha (n := k))
      (show 0 ≤ 2^m * (B*C*ξ^k) by positivity)
    rw [pow_succ, show A^k * A = A^k * (1 + 4 * 2^m * C) from rfl]
    linarith [show 0 ≤ A^k*B*ξ^k by positivity]

private theorem W_bound {p : ℕ} {C : ℝ} (hξ : 0 < ξ) (hC : 0 ≤ C) (hm : m ≤ p)
    {f : Site → ℝ} (hf : ∀ z, 0 ≤ f z) (h1 : ∑' z, ENNReal.ofReal (f z) = 1)
    (hs : Summable (fun z => ‖latticeEuclid z‖ ^ p * f z))
    (h : (∑' z, ‖latticeEuclid z‖ ^ p * f z) ≤ C * ξ ^ p) :
    ∑' z, ENNReal.ofReal (f z) * W ξ m z ≤ ENNReal.ofReal (1+C) := by
  rw [ENNReal.ofReal_add zero_le_one hC, ENNReal.ofReal_one, ← h1]
  have hx : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ p * f z / ξ ^ p)) ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => by have := hf z; positivity) (hs.div_const _),
      tsum_div_const]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mpr h)
  refine le_trans ?_ (add_le_add le_rfl hx)
  rw [← tsum_add]
  refine tsum_le_tsum fun z => ?_
  have hfz := hf z
  rw [W, ← ENNReal.ofReal_mul hfz, ← ENNReal.ofReal_add hfz (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total (‖latticeEuclid z‖ / ξ) 1 with hh|hh
  · rw [max_eq_left hh, one_pow, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  rw [max_eq_right hh, mul_comm _ (f z), mul_div_assoc, ← div_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh hm) hfz).trans (le_add_of_nonneg_left hfz)

private def transform (p : Site → ℝ) (k : Space) :=
  ∑' z, (p z : ℂ) • mFourier z (F19.rescaledTorusFrequency 1 k)

private theorem transform_control (hξ : 0 < ξ) {p : Site → ℝ} (hp : ∀ z, 0 ≤ p z)
    (ht : ∑' z, ENNReal.ofReal (p z) * W ξ m z ≤ ENNReal.ofReal C) :
    Ctrl m ξ (transform p) (ENNReal.ofReal C) := by
  have h := (ctrl_sum fun z => (phase hξ m z).scale (ENNReal.ofReal (p z))).mono ht
  have he (k : Space) (z : Site) : mFourier z (F19.rescaledTorusFrequency 1 k) =
      F16.latticePhase k z := by rw [Auxiliary855.phase_eq, F16.latticePhase]
  unfold transform
  simpa only [he, smul_eq_mul, ENNReal.toReal_ofReal (hp _)] using h

theorem rayleigh_mul {L : ℕ} {β : ℝ≥0} {k : Space} {f : Space → ℂ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hξ : 0 < corrLength L β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hk : ‖k‖ * corrLength L β ≤ 1)
    (hmom : twoPointMoment L β m + sigmaMoment L β m ≤ C * corrLength L β ^ m)
    (hf : Jet m (corrLength L β) k f B) :
    Jet m (corrLength L β) k (fun x => markRayleigh L β (F19.rescaledTorusFrequency 1 x) * f x)
      (amp m (1 + C) ^ (m + 1) * B) := by
  have hmean := (moment_generator hL hb).2.1
  have hp := normalizedTwoPoint_nonneg L β
  have hq := Auxiliary103.sigma_nonneg hL hb hG hmean
  have hs₁ : Summable (fun z => ‖latticeEuclid z‖ ^ m * normalizedTwoPoint L β z) := by
    have h := ENNReal.summable_toReal (Auxiliary103.twoPoint_weighted hL hb m).ne
    simpa only [Auxiliary103.radial, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _), ENNReal.toReal_ofReal (hp _)] using h
  have hs₂ : Summable (fun z => ‖latticeEuclid z‖ ^ m * sigmaLaw L β z) := by
    have h := ENNReal.summable_toReal (Auxiliary103.sigma_radial_lt_top hL hb hG hmean m).ne
    simpa only [Auxiliary103.radial, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _), ENNReal.toReal_ofReal (hq _)] using h
  have hm₁ : 0 ≤ twoPointMoment L β m := tsum_nonneg fun z => mul_nonneg (by positivity) (hp z)
  have hm₂ : 0 ≤ sigmaMoment L β m := tsum_nonneg fun z => mul_nonneg (by positivity) (hq z)
  have hp₁ : (∑' z, ENNReal.ofReal (normalizedTwoPoint L β z)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hp (summable_normalizedTwoPoint hb), tsum_normalizedTwoPoint hb,
      ENNReal.ofReal_one]
  have hμ := W_bound (m := m) hξ hC le_rfl hp hp₁ hs₁ (by linarith :
    twoPointMoment L β m ≤ C * corrLength L β ^ m)
  have hσ := W_bound (m := m) hξ hC le_rfl hq (Auxiliary103.sigma_mass hL hb hG hmean) hs₂
    (by linarith : sigmaMoment L β m ≤ C * corrLength L β ^ m)
  refine quotient hf ((transform_control hξ hp hμ).jet (by positivity) hξ)
    ((transform_control hξ hq hσ).jet (by positivity) hξ) hB (by positivity) hξ ?_ ?_
  · let θ := F19.rescaledTorusFrequency 1 k
    have ht : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
    have hq : torusFreqNorm θ ^ 2 * xiSqReal L β ≤ 1 := by
      rw [← corrLength_sq, ← mul_pow]
      exact pow_le_one₀ (by positivity)
        ((mul_le_mul_of_nonneg_right (Auxiliary855.torusFreqNorm_le k) hξ.le).trans hk)
    change 1 / 2 ≤ ‖phiHat L β θ‖
    rw [phiHat_eq_ofReal_phi, Complex.norm_real, Real.norm_eq_abs]
    exact (by linarith [one_sub_phi_le hL hb θ] : 1 / 2 ≤ phi L β θ).trans (le_abs_self _)
  · intro x
    let θ := F19.rescaledTorusFrequency 1 x
    change (markRayleigh L β θ * f x) * phiHat L β θ = f x * transform (sigmaLaw L β) x
    obtain ⟨_, h₁, h₂⟩ := sigma_transform_eq_rayleigh hb θ
    rw [show transform (sigmaLaw L β) x = markRayleigh L β θ * (phi L β θ : ℂ) from h₁.trans h₂,
      phiHat_eq_ofReal_phi]
    ring

end

private theorem aux36_line_scale {n : ℕ} (F : EuclideanSpace ℝ (Fin 6) → ℂ) (ξ : ℝ) (U : ℂ)
    (w : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) (hF : ContDiffAt ℝ n F (ξ⁻¹ • w)) :
    iteratedDeriv n (fun s : ℝ => F (ξ⁻¹ • (w + s • EuclideanSpace.single e (1 : ℝ))) / U) 0 =
      ξ⁻¹ ^ n • (iteratedDeriv n (fun u : ℝ =>
        F (ξ⁻¹ • w + u • EuclideanSpace.single e (1 : ℝ))) 0 / U) := by
  have h1 : (fun s : ℝ => F (ξ⁻¹ • (w + s • EuclideanSpace.single e (1 : ℝ))) / U) =
      fun s : ℝ => F (ξ⁻¹ • w + s • (ξ⁻¹ • EuclideanSpace.single e (1 : ℝ))) / U := by
    funext s; rw [smul_add, smul_comm]
  rw [h1, iteratedDeriv_div_const, Auxiliary861.iteratedDeriv_line n F _ _ hF, Auxiliary861.iteratedDeriv_line n F _ _ hF]
  have := (iteratedFDeriv ℝ n F (ξ⁻¹ • w)).map_smul_univ (fun _ => ξ⁻¹)
    (fun _ => EuclideanSpace.single e (1 : ℝ))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [this, smul_div_assoc]

private theorem aux36_power_bound {m : ℕ} (hm : 2 ≤ m) {c1 C1 Cm KP lam c : ℝ} (hc1 : 0 < c1)
    (hC1 : 0 ≤ C1) (hCm : 0 ≤ Cm) (hKP : 0 ≤ KP) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hc : c = c1 * (1 - 1 / (m : ℝ)) - 2 / (m : ℝ)) :
    C1 * lam ^ c1 + (C1 * lam ^ c1) ^ (1 - 1 / (m : ℝ)) *
        ((Cm * lam ^ (-2 : ℝ)) + KP) ^ (1 / (m : ℝ)) ≤
      (C1 + C1 ^ (1 - 1 / (m : ℝ)) * (Cm + KP) ^ (1 / (m : ℝ))) * lam ^ c := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ0 : 0 < 1 / (m : ℝ) := by positivity
  have hθ1 : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm0]; exact_mod_cast (by omega : 1 ≤ m)
  have hcle : c ≤ c1 := by
    rw [hc]
    have : 0 ≤ c1 * (1 / (m : ℝ)) := by positivity
    have h2 : 0 ≤ 2 / (m : ℝ) := by positivity
    nlinarith [mul_one_div c1 (m : ℝ)]
  have t1 : C1 * lam ^ c1 ≤ C1 * lam ^ c :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam hlam1 hcle) hC1
  have hl2 : 1 ≤ lam ^ (-2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1 (by norm_num)
  have hl2p : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlam _
  have h3 : (Cm * lam ^ (-2 : ℝ)) + KP ≤ (Cm + KP) * lam ^ (-2 : ℝ) := by nlinarith
  have h4 : ((Cm * lam ^ (-2 : ℝ)) + KP) ^ (1 / (m : ℝ)) ≤
      ((Cm + KP) * lam ^ (-2 : ℝ)) ^ (1 / (m : ℝ)) :=
    Real.rpow_le_rpow (by positivity) h3 hθ0.le
  have h5 : ((Cm + KP) * lam ^ (-2 : ℝ)) ^ (1 / (m : ℝ)) =
      (Cm + KP) ^ (1 / (m : ℝ)) * lam ^ (-2 * (1 / (m : ℝ))) := by
    rw [Real.mul_rpow (by positivity) hl2p.le, ← Real.rpow_mul hlam.le]
  have h6 : (C1 * lam ^ c1) ^ (1 - 1 / (m : ℝ)) =
      C1 ^ (1 - 1 / (m : ℝ)) * lam ^ (c1 * (1 - 1 / (m : ℝ))) := by
    rw [Real.mul_rpow hC1 (by positivity), ← Real.rpow_mul hlam.le]
  have h7 : lam ^ (c1 * (1 - 1 / (m : ℝ))) * lam ^ (-2 * (1 / (m : ℝ))) = lam ^ c := by
    rw [← Real.rpow_add hlam, hc]
    congr 1
    ring
  have hA : 0 ≤ C1 ^ (1 - 1 / (m : ℝ)) := Real.rpow_nonneg hC1 _
  have hB : 0 ≤ lam ^ (c1 * (1 - 1 / (m : ℝ))) := (Real.rpow_pos_of_pos hlam _).le
  calc C1 * lam ^ c1 + (C1 * lam ^ c1) ^ (1 - 1 / (m : ℝ)) *
        ((Cm * lam ^ (-2 : ℝ)) + KP) ^ (1 / (m : ℝ))
      ≤ C1 * lam ^ c + (C1 * lam ^ c1) ^ (1 - 1 / (m : ℝ)) *
          ((Cm + KP) ^ (1 / (m : ℝ)) * lam ^ (-2 * (1 / (m : ℝ)))) := by
        rw [← h5]
        gcongr
    _ = (C1 + C1 ^ (1 - 1 / (m : ℝ)) * (Cm + KP) ^ (1 / (m : ℝ))) * lam ^ c := by
        rw [h6, ← h7]
        ring

private theorem aux36_curvature {j : ℕ} (hj : 2 ≤ j) :
    ∃ C > (0 : ℝ), ∀ (F : Space → ℂ) (ξ U ε K : ℝ), 0 ≤ ξ → 0 < U → 0 ≤ ε → 0 ≤ K →
    (∀ k, ‖k‖ * ξ ≤ 1 → ‖F k‖ / U ≤ ε) →
    (∀ k, ‖k‖ * ξ ≤ 1 → ContDiffAt ℝ (2 * j : ℕ) F k ∧
      ∀ e : Fin 6, ‖iteratedDeriv (2 * j) (fun u : ℝ =>
        F (k + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤ K * ξ ^ (2 * j) * U) →
    ContDiffAt ℝ 2 F 0 ∧ ‖Laplacian.laplacian F 0‖ / (U * ξ ^ 2) ≤
      C * (ε + ε ^ (1 - 1 / (j : ℝ)) * K ^ (1 / (j : ℝ))) := by
  obtain ⟨C, hC⟩ := interpolation_bound.{0} hj
  refine ⟨6 * (|C| + 1), by positivity, ?_⟩
  intro F ξ U ε K hξ hU hε hK hs hd
  have hF := (hd 0 (by simp)).1
  have hF2 : ContDiffAt ℝ 2 F 0 := hF.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * j))
  refine ⟨hF2, ?_⟩
  rcases hξ.eq_or_lt with h|hξ
  · subst ξ
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,div_zero]
    positivity
  let B := ε + ε ^ (1 - 1 / (j : ℝ)) * K ^ (1 / (j : ℝ))
  have hB : 0 ≤ B := by unfold B; positivity
  have hline (e : Fin 6) :
      ‖iteratedDeriv 2 (fun u : ℝ => F (0 + u • EuclideanSpace.single e (1 : ℝ))) 0‖ /
        (U * ξ ^ 2) ≤ (|C| + 1) * B := by
    let v := EuclideanSpace.single e (1 : ℝ)
    let f := fun t : ℝ => F (ξ⁻¹ • (t • v)) / (U : ℂ)
    have hk (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ‖ξ⁻¹ • (t • v)‖ * ξ ≤ 1 := by
      have ht' := abs_le.mpr ht
      simp only [norm_smul, show ‖v‖ = 1 by simp [v], mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hξ)]
      field_simp
      exact ht'
    have hf (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ (2 * j : ℕ) f t := by
      have hlin : ContDiffAt ℝ (2 * j : ℕ) (fun t : ℝ => ξ⁻¹ • (t • v)) t := by fun_prop
      exact ((hd _ (hk t ht)).1.comp t hlin).div_const _
    have hsmall (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ‖f t‖ ≤ ε := by
      unfold f
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hU.le]
      exact hs _ (hk t ht)
    have hhigh (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
        ‖iteratedDerivWithin (2 * j) f (Icc (-1 : ℝ) 1) t‖ ≤ K := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) (hf t ht) ht]
      have hshift : iteratedDeriv (2 * j) f t = iteratedDeriv (2 * j) (fun s => f (t + s)) 0 := by
        simpa using (congrFun (iteratedDeriv_comp_const_add (2 * j) f t) 0).symm
      have he : (fun s => f (t + s)) = fun s : ℝ => F (ξ⁻¹ • (t • v + s • v)) / (U : ℂ) := by
        funext s; simp only [f, add_smul]
      have h := hd _ (hk t ht)
      rw [hshift, he, aux36_line_scale F ξ U (t • v) e h.1, norm_smul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hU.le, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h.2 e) hU.le)
        (by positivity : 0 ≤ ξ⁻¹ ^ (2 * j))).trans_eq ?_
      rw [inv_pow]
      field_simp
    have hi := hC ℂ f ε K (fun t ht => (hf t ht).contDiffWithinAt) hsmall hhigh
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h2 : ContDiffAt ℝ (2 : ℕ) f 0 :=
      (hf 0 h0).of_le (by exact_mod_cast (by omega : 2 ≤ 2 * j))
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) h2 h0] at hi
    have he := aux36_line_scale (n := 2) F ξ U 0 e (by simpa using hF2)
    simp only [smul_zero, zero_add] at he
    simp only [f, v, he, norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hU.le,
      inv_pow, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ξ))] at hi
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) hB)
    refine le_trans (le_of_eq ?_) hi
    simp only [zero_add]
    field_simp
  rw [Auxiliary861.laplacian_eq_sum_lines F 0 hF2]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum (fun e _ => hline e)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B]
  push_cast
  ring

theorem aux36_order_choice {a : ℝ} (ha : 0 < a) :
    ∃ j : ℕ, 2 ≤ j ∧ 0 < a * (1 - 1 / (j : ℝ)) - 2 / (j : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 + 2 / a)
  let j := max 2 m
  have hj : 2 ≤ j := le_max_left _ _
  have h : 1 + 2 / a < (j : ℝ) := hm.trans_le (by exact_mod_cast le_max_right 2 m)
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hl : 2 / a < (j : ℝ) - 1 := by linarith
  rw [div_lt_iff₀ ha] at hl
  refine ⟨j, hj, ?_⟩
  field_simp
  linarith

theorem aux36_curvature_power {j : ℕ} (hj : 2 ≤ j) {a A D : ℝ} (ha : 0 < a)
    (hA : 0 < A) (hD : 0 < D) :
    ∃ C > (0 : ℝ), ∀ (F : Space → ℂ) (ξ U lam : ℝ),
    0 ≤ ξ → 0 < U → 0 < lam → lam ≤ 1 →
    (∀ k, ‖k‖ * ξ ≤ 1 → ‖F k‖ / U ≤ A * lam ^ a) →
    (∀ k, ‖k‖ * ξ ≤ 1 → ContDiffAt ℝ (2 * j : ℕ) F k ∧
      ∀ e : Fin 6, ‖iteratedDeriv (2 * j) (fun u : ℝ =>
        F (k + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤ D * U * ξ ^ (2 * j) * lam ^ (-(2 : ℤ))) →
    ContDiffAt ℝ 2 F 0 ∧ ‖Laplacian.laplacian F 0‖ / (U * ξ ^ 2) ≤
      C * lam ^ (a * (1 - 1 / (j : ℝ)) - 2 / (j : ℝ)) := by
  obtain ⟨I,hI,hi⟩ := aux36_curvature hj
  refine ⟨I * (A + A ^ (1 - 1 / (j : ℝ)) * D ^ (1 / (j : ℝ))), by positivity, ?_⟩
  intro F ξ U lam hξ hU hl hl1 hs hd
  have h := hi F ξ U (A * lam ^ a) (D * lam ^ (-2 : ℝ)) hξ hU (by positivity) (by positivity) hs
    (fun k hk => ⟨(hd k hk).1, fun e => ((hd k hk).2 e).trans_eq (by
      rw [← Real.rpow_intCast]; push_cast; ring)⟩)
  have hp := aux36_power_bound hj ha hA.le hD.le (le_refl 0) hl hl1 rfl
  simp only [add_zero] at hp
  rw [mul_assoc I]
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left hp hI.le)⟩

end Z6.Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory
