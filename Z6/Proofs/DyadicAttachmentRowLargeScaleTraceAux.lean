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
public import Z6.Defs.EntryStanding
public import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Assembly.AttachmentNormalization
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.DeficitPositivity

/-!
# Large-scale attachment trace

We cut at the height corresponding to u / √G even for u below √G, where the original mass estimate
suffices for the high part.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary358
open Auxiliary214

noncomputable def highRow (L : ℕ) (k : Site → ℝ) (A : Finset Site) (v : Site) :=
  ∑' i : Site, ENNReal.ofReal (attachWeight L A i) * ENNReal.ofReal (k (v-i))

noncomputable def hat (k : Site → ℝ) (θ : UnitAddTorus (Fin 6)) :=
  ∑' x, (k x : ℂ) • mFourier x θ

theorem weight_hat {L : ℕ} (hL : 1 ≤ L) (A : Finset Site) (θ : UnitAddTorus (Fin 6)) :
    ‖∑' i, (attachWeight L A i : ℂ) * mFourier i θ‖ ≤
      (A.card : ℝ) * ‖fourierMark θ A‖ := by
  have hs (a : Site) : Summable fun i => (interaction L (i-a) : ℂ) * mFourier i θ := by
    refine Summable.of_norm_bounded (summable_J L a) fun i => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Bridge.interaction_nonneg _ _)]
    exact mul_le_of_le_one_right (Bridge.interaction_nonneg _ _) (Auxiliary23.norm_mFourier_apply_le θ _)
  have e (a : Site) : ∑' i, (interaction L (i-a) : ℂ) * mFourier i θ =
      mFourier a θ * ∑' i, (interaction L i : ℂ) * mFourier i θ := by
    rw [← (Equiv.addRight a).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, mFourier_add]
    ring
  simp only [attachWeight, Complex.ofReal_sum, Finset.sum_mul,
    Summable.tsum_finsetSum (fun a _ => hs a), e]
  rw [← Finset.sum_mul]
  rw [norm_mul, fourierMark_coe, norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
  by_cases h : A = ∅
  · simp [h]
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_Jhat_le hL θ)

theorem single_high {L : ℕ} (hL : 1 ≤ L) (A : Finset Site) {k : Site → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hs : Summable k) :
    (A.card : ℝ≥0∞)⁻¹ * ∑' v, highRow L k A v ^ 2 ≤
      (A.card : ℝ≥0∞) * ∫⁻ θ, ENNReal.ofReal (‖fourierMark θ A‖ ^ 2 * ‖hat k θ‖ ^ 2) := by
  let f := fun i => (attachWeight L A i : ℂ)
  let g := fun i => (k (-i) : ℂ)
  have hw : Summable (attachWeight L A) := summable_sum fun a _ => summable_J L a
  have hf : Summable fun i => ‖f i‖ := summable_norm_ofReal hw (attachWeight_nonneg L A)
  have hg : Summable fun i => ‖g i‖ :=
    (Equiv.neg Site).summable_iff.mpr (summable_norm_ofReal hs hk)
  let c := fun v => ∑' i, f i * g (i-v)
  have he (v : Site) : highRow L k A v = ‖c v‖ₑ := by
    have hp : Summable fun i => attachWeight L A i * k (v-i) :=
      .of_nonneg_of_le (fun i => mul_nonneg (attachWeight_nonneg _ _ _) (hk _))
        (fun i => mul_le_mul_of_nonneg_left (hs.le_tsum (v-i) (fun j _ => hk j))
          (attachWeight_nonneg _ _ _)) (hw.mul_right _)
    have hc : c v = ((∑' i, attachWeight L A i * k (v-i) : ℝ) : ℂ) := by
      simp [c, f, g, Complex.ofReal_tsum]
    rw [hc, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg
      fun i => mul_nonneg (attachWeight_nonneg _ _ _) (hk _)),
      ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (attachWeight_nonneg _ _ _) (hk _)) hp]
    simp only [highRow, ENNReal.ofReal_mul (attachWeight_nonneg _ _ _)]
  have h := hy_dual c (conv_transform f g hf hg 0).1
  simp_rw [he]
  refine (mul_le_mul_right h _).trans ?_
  have hc : (A.card : ℝ≥0∞)⁻¹ * (A.card : ℝ≥0∞) ^ 2 ≤ A.card := by
    rw [sq, ← mul_assoc]
    exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)
  refine le_trans (b := (A.card : ℝ≥0∞)⁻¹ * ((A.card : ℝ≥0∞) ^ 2 *
    ∫⁻ θ, ENNReal.ofReal (‖fourierMark θ A‖ ^ 2 * ‖hat k θ‖ ^ 2))) ?_
    (by rw [← mul_assoc]; gcongr)
  apply mul_le_mul_right
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun θ => ?_
  have hhat : ∑' i, g i * mFourier (-i) θ = hat k θ :=
    (Equiv.neg Site).tsum_eq (fun i => (k i : ℂ) * mFourier i θ)
  simp only [← ofReal_norm_sq, smul_eq_mul, c, (conv_transform f g hf hg θ).2,
    hhat, norm_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc, ← mul_pow, ← mul_pow]
  gcongr
  exact weight_hat hL A θ

theorem high_trace {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {k : Site → ℝ} (hk : ∀ i, 0 ≤ k i) (hs : Summable k)
    (hi : Integrable (fun θ => (markedKernelHat L β θ).re * ‖hat k θ‖ ^ 2) (nuMeasure L β)) :
    ENNReal.ofReal (corrLength L β ^ 6) *
      volumeBiased L β (finLift fun A => (A.card : ℝ≥0∞)⁻¹ * ∑' v, highRow L k A v ^ 2) ≤
    ENNReal.ofReal (zetaReal L β) *
      ENNReal.ofReal (∫ θ, (markedKernelHat L β θ).re * ‖hat k θ‖ ^ 2 ∂nuMeasure L β) := by
  have hz := zetaReal_pos' hb
  have hm := fun θ => mark_residual_and_kernel_identities_of_inputs
    (fun _ hl _ hb => attachment_normalization hl hb)
    (fun _ _ hb θ => fourier_mark_norm hb θ) hL hb θ
  have hq (θ) : 0 ≤ (markedKernelHat L β θ).re := by
    rw [(hm θ).2.2.2.2.1, Complex.ofReal_re]
    exact div_nonneg (integral_nonneg fun ω => mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (normalizedVolume_nonneg hb _) (sq_nonneg _))) (chiReal_pos' hb).le
  let F := fun (A : Finset Site) θ => ENNReal.ofReal (‖fourierMark θ A‖ ^ 2 * ‖hat k θ‖ ^ 2)
  have hf (A) : Measurable (F A) :=
    (((continuous_X A).norm.pow 2).mul
      ((continuous_hat _ (summable_norm_ofReal hs hk)).norm.pow 2)).measurable.ennreal_ofReal
  have e (θ) : ENNReal.ofReal (zetaReal L β) *
      ENNReal.ofReal ((markedKernelHat L β θ).re * ‖hat k θ‖ ^ 2) =
      ∑' A : Finset Site, wt L β A * (A.card * F A θ) := by
    rw [ENNReal.ofReal_mul (hq θ), ← volumeBiased_mark_eq hb θ (hm θ).2.2.2.1
      (hm θ).2.2.2.2.1, Auxiliary214.volumeBiased_eq_tsum hb, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun A => ?_
    have ha : 0 ≤ (A.card : ℝ) / zetaReal L β := by positivity
    simp only [normalizedVolume, encard_toReal_coe, ENNReal.ofReal_mul ha, F,
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_div_of_pos hz,
      ENNReal.ofReal_natCast]
    simp only [div_eq_mul_inv]
    have h1 := ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hz).ne' ENNReal.ofReal_ne_top
    rw [show ∀ w a b c : ℝ≥0∞, ∀ z : ℝ≥0∞, z * (w * (a * z⁻¹ * b) * c) =
      (z * z⁻¹) * (w * (a * (b * c))) by intros; ring, h1, one_mul]
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun θ =>
    mul_nonneg (hq θ) (sq_nonneg _)), nuMeasure, lintegral_smul_measure, smul_eq_mul,
    mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Auxiliary214.volumeBiased_eq_tsum hb]
  apply mul_le_mul_right
  simp_rw [e]
  rw [lintegral_tsum fun A => (((hf A).const_mul _).const_mul _).aemeasurable]
  refine tsum_le_tsum fun A => ?_
  rw [finLift_coe, lintegral_const_mul _ ((hf A).const_mul _), lintegral_const_mul _ (hf A)]
  exact mul_le_mul_right (single_high hL A hk hs) _

theorem weighted_sq {ι : Type} [Countable ι] (w f : ι → ℝ≥0∞) :
    (∑' i, w i * f i) ^ 2 ≤ (∑' i, w i) * ∑' i, w i * f i ^ 2 := by
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let g := fun i => w i ^ (1/2 : ℝ)
  have e (i) : g i ^ 2 = w i := by
    unfold g
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h := cs_two (Measure.count : Measure ι) (f := g) (g := fun i => g i * f i)
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
  simp only [lintegral_count, ← mul_assoc, ← sq, mul_pow, e] at h
  exact h

theorem add_sq_le (x y : ℝ≥0∞) : (x+y)^2 ≤ 2 * (x^2 + y^2) := by
  rcases le_total x y with h | h
  · obtain ⟨z, rfl⟩ := exists_add_of_le h
    calc _ ≤ (x + (x + z))^2 + z^2 := le_self_add
         _ = _ := by ring
  · obtain ⟨z, rfl⟩ := exists_add_of_le h
    calc _ ≤ (y + z + y)^2 + z^2 := le_self_add
         _ = _ := by ring

theorem point_split {s a c r : ℝ≥0∞} (h : s ≤ a + c + r) :
    s ^ 2 ≤ 2 * a * s + 4 * (c^2 + r^2) := by
  rw [add_assoc] at h
  rcases le_total s (c+r) with h1|h1
  · exact le_add_left ((pow_le_pow_left' h1 2).trans ((add_sq_le c r).trans
      (by gcongr; norm_num)))
  calc
    s ^ 2 ≤ (a + (c+r)) * s := by rw [sq]; gcongr
    _ = a*s + s*(c+r) := by ring
    _ ≤ a*s + (a + (c+r))*(c+r) := by gcongr
    _ = a*s + a*(c+r) + (c+r)^2 := by ring
    _ ≤ a*s + a*s + (2*(c^2+r^2) + 2*(c^2+r^2)) := by
      gcongr
      exact (add_sq_le c r).trans le_self_add
    _ = _ := by ring

theorem trace_split {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {s : Finset Site → Site → ℝ≥0∞} {k : Site → ℝ} {a R : ℝ≥0∞}
    (h : ∀ A : Finset Site, ∃ r : {i : Site // i ∉ A} → Site → ℝ≥0∞,
      (∀ i, ∑' v, r i v ^ 2 ≤ R) ∧ ∀ v, s A v ≤ A.card * a + highRow L k A v +
        ∑' i, ENNReal.ofReal (attachWeight L A i.val) * r i v) :
    volumeBiased L β (finLift fun A => (A.card : ℝ≥0∞)⁻¹ * ∑' v, s A v ^ 2) ≤
      2 * a * volumeBiased L β (finLift fun A => ∑' v, s A v) +
      4 * (volumeBiased L β (finLift fun A => (A.card : ℝ≥0∞)⁻¹ * ∑' v, highRow L k A v ^ 2) +
        ENNReal.ofReal (zetaReal L β) * R) := by
  have hv : volumeBiased L β (fun A => (A.encard : ℝ≥0∞)) = ENNReal.ofReal (zetaReal L β) := by
    rw [volumeBiased]
    simp_rw [← sq]
    change volumeMoment L β 2 / susceptibility L β = _
    rw [zetaReal, ENNReal.ofReal_div_of_pos (chiReal_pos' hb), chiReal_coe, Real.toNNReal_coe,
      volumeMoment_two, ENNReal.ofReal_toReal (show volumeSecondMoment L β ≠ ⊤ by
        simpa only [volumeMoment_two] using (volumeMoment_lt_top hb 2).ne),
      ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  rw [← hv]
  simp only [Auxiliary214.volumeBiased_eq_tsum hb, finLift_coe, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe]
  rw [← ENNReal.tsum_mul_right, ← tsum_add, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun A => ?_
  obtain ⟨r,hr,hs⟩ := h A
  let w := fun i : {i : Site // i ∉ A} => ENNReal.ofReal (attachWeight L A i.val)
  have hw : ∑' i, w i ≤ A.card := Auxiliary47.attachWeight_tsum_le_card hL A
  have he : ∑' v, (∑' i, w i * r i v)^2 ≤ (A.card : ℝ≥0∞) * (A.card * R) := by
    refine (tsum_le_tsum fun v => weighted_sq w (fun i => r i v)).trans ?_
    rw [ENNReal.tsum_mul_left, tsum_comm (f := fun v i => w i * r i v ^ 2)]
    simp_rw [ENNReal.tsum_mul_left]
    apply mul_le_mul' hw
    refine le_trans (b := (∑' i, w i) * R) ?_ (by gcongr)
    rw [← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun i => mul_le_mul_right (hr i) _
  have hp := tsum_le_tsum fun v => point_split (hs v)
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_add] at hp
  refine (mul_le_mul_right (mul_le_mul_right hp _) _).trans ?_
  let n : ℝ≥0∞ := A.card
  have hc : n⁻¹ * (n * (n * R)) ≤ n * R := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)
  have he' : n⁻¹ * (∑' v, (∑' i, w i * r i v)^2) ≤ n * R :=
    (mul_le_mul_right he _).trans hc
  have hlow : n⁻¹ * (2 * (n * a) * ∑' v, s A v) ≤ 2 * a * ∑' v, s A v := by
    rw [show ∀ b : ℝ≥0∞, n⁻¹ * (2 * (n * a) * b) = n⁻¹ * n * (2*a*b) by intros; ring]
    exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)
  rw [mul_add, mul_left_comm n⁻¹ 4, mul_add n⁻¹]
  refine le_trans (mul_le_mul_right (add_le_add hlow (mul_le_mul_right
    (add_le_add le_rfl he') 4)) _) ?_
  dsimp [n]
  exact le_of_eq (by ring)

theorem scaled_sq (L : ℕ) (β : ℝ≥0) (k : Site → ℝ) :
    scaledNorm L β 2 k ^ 2 =
    ENNReal.ofReal (corrLength L β ^ 6) * ∑' v, ENNReal.ofReal (k v ^ 2) := by
  have h : 0 ≤ corrLength L β := Real.sqrt_nonneg _
  rw [scaledNorm, eLpNorm_count_eq_tsum (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
    show (6 : ℝ)*(1-(2:ℝ)⁻¹) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast, mul_pow,
    ← ENNReal.ofReal_pow (by positivity), ← pow_mul,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  simp only [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem sq_bound {L : ℕ} {β : ℝ≥0} {k : Site → ℝ} {B : ℝ}
    (hR : 0 < corrLength L β ^ 6) (hB : 0 ≤ B)
    (h : scaledNorm L β 2 k ≤ ENNReal.ofReal B) :
    Summable (fun v => k v ^ 2) ∧ (∑' v, k v ^ 2) ≤ B^2 / corrLength L β ^ 6 := by
  have h1 := pow_le_pow_left' h 2
  rw [scaled_sq, ← ENNReal.ofReal_pow hB] at h1
  have h2 : ∑' v, ENNReal.ofReal (k v ^ 2) ≤ ENNReal.ofReal (B^2 / corrLength L β ^ 6) := by
    rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hR.le, mul_div_cancel₀ _ hR.ne']
    exact h1
  have hs : Summable (fun v => k v ^ 2) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun v => sq_nonneg _) hs,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  exact ⟨hs,h2⟩

theorem integral_sq {l z x B : ℝ} (hl : 0 ≤ l) (hlz : l ≤ z) (hz : z ≤ x)
    (hB : 0 ≤ B) (f : Site → ℝ → ℝ) (hi : ∀ v, IntervalIntegrable (f v) volume l z)
    (hb : ∀ y ∈ Set.Icc l z, ∀ S : Finset Site, ∑ v ∈ S, f v y ^ 2 ≤ B) :
    ∑' v, ENNReal.ofReal (∫ y in l..z, f v y) ^ 2 ≤ ENNReal.ofReal (x^2 * B) := by
  refine tsum_le_of_sum_le' zero_le fun S => ?_
  let c := fun v => ∫ y in l..z, f v y
  let D := ∑ v ∈ S, c v ^ 2
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : (∫ y in l..z, ∑ v ∈ S, c v * f v y) = D := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i).const_mul (c i))]
    simp only [D, intervalIntegral.integral_const_mul, sq, c]
  have ht : D ≤ Real.sqrt (D*B) * x := by
    calc D = ‖∫ y in l..z, ∑ v ∈ S, c v * f v y‖ := by rw [he, Real.norm_of_nonneg hD]
         _ ≤ Real.sqrt (D*B) * |z-l| := by
           apply intervalIntegral.norm_integral_le_of_norm_le_const
           intro y hy
           rw [Set.uIoc_of_le hlz] at hy
           rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
           exact Real.sqrt_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq S c (fun i => f i y)).trans
             (mul_le_mul_of_nonneg_left (hb y ⟨hy.1.le,hy.2⟩ S) hD))
         _ ≤ _ := by rw [abs_of_nonneg (sub_nonneg.mpr hlz)]; gcongr; linarith
  have hd : D ≤ x^2*B := by
    rcases hD.eq_or_lt with h|h
    · rw [← h]; positivity
    have h2 := pow_le_pow_left₀ hD ht 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    apply le_of_mul_le_mul_left _ h
    linarith only [h2]
  refine le_trans (b := ENNReal.ofReal D) ?_ (ENNReal.ofReal_le_ofReal hd)
  unfold D
  rw [ ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  refine Finset.sum_le_sum fun v _ => ?_
  change ENNReal.ofReal (c v) ^ 2 ≤ _
  rw [← sq_abs (c v), ENNReal.ofReal_pow (abs_nonneg _)]
  gcongr
  exact le_abs_self _

theorem exp_control {x y d : ℝ} (hd : 0 < d) (hx : 0 < x)
    (hy : d^2*x ≤ y) (hyx : y ≤ x) (f : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc y x, f t ≤ 1) :
    Real.exp (∫ t in y..x, f t / t) ≤ (d^2)⁻¹ := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hu : 0 ∉ Set.uIcc y x := by rw [Set.uIcc_of_le hyx]; exact fun h => hy0.not_ge h.1
  have h : (∫ t in y..x, f t / t) ≤ Real.log (x/y) := by
    by_cases hi : IntervalIntegrable (fun t => f t / t) volume y x
    · rw [← integral_one_div hu]
      exact intervalIntegral.integral_mono_on hyx hi
        ((continuousOn_const.div continuousOn_id (fun _ h e => hu (e ▸ h))).intervalIntegrable)
        (fun t ht => div_le_div_of_nonneg_right (hf t ht) (hy0.le.trans ht.1))
    · rw [intervalIntegral.integral_undef hi]
      exact Real.log_nonneg ((one_le_div hy0).mpr hyx)
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [Real.exp_log (by positivity)]
  field_simp
  rwa [mul_comm]

theorem bad_point {b m r E : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (h : b ≤ m + r) (he : 0 ≤ E) :
    |E*b - E*(b*(m/(m+r)))| ≤ E*r := by
  rw [← mul_sub, abs_mul, abs_of_nonneg he]
  apply mul_le_mul_of_nonneg_left _ he
  rcases (add_nonneg hm hr).eq_or_lt with hz|hz
  · have : b = 0 := by linarith
    simp [this, hr]
  rw [show b - b*(m/(m+r)) = b*r/(m+r) by field_simp; ring, abs_of_nonneg (by positivity)]
  rw [div_le_iff₀ hz, mul_comm r]
  gcongr

theorem bad_sum {L : ℕ} {β : ℝ≥0} {d R : ℝ} (hd : 0 < d) (hR : 0 < R)
    (hRy : d^7 * R ≤ corrLength L β ^ 6) {f err : Site → ℝ}
    (he : scaledNorm L β 2 err ≤ ENNReal.ofReal (d^6))
    (hf : ∀ v, |f v| ≤ (d^2)⁻¹ * err v) (S : Finset Site) :
    ∑ v ∈ S, f v ^ 2 ≤ d/R := by
  have hy : 0 < corrLength L β ^ 6 := lt_of_lt_of_le (by positivity) hRy
  obtain ⟨hs,hb⟩ := sq_bound hy (by positivity) he
  calc _ ≤ ∑ v ∈ S, ((d^2)⁻¹ * err v)^2 := Finset.sum_le_sum fun v _ => by
          rw [← sq_abs (f v)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf v) _
       _ = ((d^2)⁻¹)^2 * ∑ v ∈ S, err v ^ 2 := by simp_rw [mul_pow, Finset.mul_sum]
       _ ≤ ((d^2)⁻¹)^2 * ((d^6)^2 / (d^7*R)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact (hs.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans
            (hb.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hRy))
       _ = _ := by field_simp

theorem split_row {L : ℕ} (hL : 1 ≤ L) {l z d R x a : ℝ}
    (hl : 0 ≤ l) (hlz : l ≤ z) (hz : z ≤ x) (hd : 0 < d) (hR : 0 < R)
    (A : Finset Site) (k : Site → ℝ)
    (F G : {i : Site // i ∉ A} → Site → ℝ → ℝ)
    (hi : ∀ i v, IntervalIntegrable (F i v) volume l z ∧
      IntervalIntegrable (G i v) volume l z ∧ (∫ y in l..z, G i v y) ≤ a + k (v-i.val))
    (hs : ∀ i y, y ∈ Set.Icc l z → ∀ S : Finset Site, ∑ v ∈ S, (F i v y - G i v y)^2 ≤ d/R) :
    ∃ r : {i : Site // i ∉ A} → Site → ℝ≥0∞,
      (∀ i, ∑' v, r i v ^ 2 ≤ ENNReal.ofReal (x^2 * (d/R))) ∧ ∀ v,
        (∑' i, ENNReal.ofReal (attachWeight L A i.val) * ENNReal.ofReal (∫ y in l..z, F i v y)) ≤
        A.card * ENNReal.ofReal a + highRow L k A v +
        ∑' i, ENNReal.ofReal (attachWeight L A i.val) * r i v := by
  let w := fun i : {i : Site // i ∉ A} => ENNReal.ofReal (attachWeight L A i.val)
  let r := fun i v => ENNReal.ofReal (∫ y in l..z, F i v y - G i v y)
  refine ⟨r, fun i => integral_sq hl hlz hz (by positivity)
    (fun v y => F i v y - G i v y) (fun v => (hi i v).1.sub (hi i v).2.1) (hs i), fun v => ?_⟩
  refine le_trans (b := ∑' i, w i * (ENNReal.ofReal a + ENNReal.ofReal (k (v-i.val)) + r i v))
    (tsum_le_tsum fun i => mul_le_mul_right ?_ _) ?_
  · unfold r
    rw [intervalIntegral.integral_sub (hi i v).1 (hi i v).2.1]
    refine (ENNReal.ofReal_le_ofReal (show (∫ y in l..z, F i v y) ≤
      a + k (v-i.val) + ((∫ y in l..z, F i v y) - ∫ y in l..z, G i v y) by
        linarith only [(hi i v).2.2])).trans ?_
    exact (ENNReal.ofReal_add_le).trans (add_le_add (ENNReal.ofReal_add_le) le_rfl)
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right]
  apply add_le_add_left
  exact add_le_add (mul_le_mul_left (Auxiliary47.attachWeight_tsum_le_card hL A) _)
    (tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun i => i ∉ A))
      (fun i => ENNReal.ofReal (attachWeight L A i) * ENNReal.ofReal (k (v-i))))

theorem cut {L : ℕ} {β γ : ℝ≥0} {k : Site → ℝ} {u x D g : ℝ}
    (hu : 0 < u) (hx : 0 < x) (hD : 1 ≤ D) (hg : 0 < g)
    (hR : 0 < corrLength L β ^ 6)
    (hRy : u^3 * corrLength L β ^ 6 / 8 ≤ corrLength L γ ^ 6)
    (hk : ∀ v, 0 ≤ k v)
    (hb : eLpNorm k 1 Measure.count + scaledNorm L γ 2 k ≤ ENNReal.ofReal (D*u*x)) :
    let a := x / (u * Real.sqrt g * corrLength L β ^ 6)
    ∃ j : Site → ℝ, (∀ v, 0 ≤ j v) ∧ (∀ v, k v ≤ a + j v) ∧
      Summable j ∧ Summable (fun v => j v ^ 2) ∧
      (∑' v, |j v|) ≤ 8*D^2*x*min u (Real.sqrt g) ∧
      (scaledNorm L β 2 j).toReal ≤ 8*D^2*x/Real.sqrt u := by
  intro a
  have hD0 : 0 < D := by linarith
  have ha : 0 < a := by unfold a; positivity
  let j := fun v => if a < k v then k v else 0
  have hj (v) : 0 ≤ j v := by unfold j; split <;> simp [hk]
  have hjk (v) : j v ≤ k v := by unfold j; split <;> simp [hk]
  have hj2 (v) : j v ^ 2 ≤ k v ^ 2 := pow_le_pow_left₀ (hj _) (hjk _) _
  have hγ : 0 < corrLength L γ ^ 6 := lt_of_lt_of_le (by positivity) hRy
  obtain ⟨hs,h2⟩ := sq_bound hγ (by positivity) (le_trans le_add_self hb)
  have h1 : eLpNorm k 1 Measure.count ≤ ENNReal.ofReal (D*u*x) := le_trans le_self_add hb
  rw [eLpNorm_count_eq_tsum (by norm_num) (by norm_num)] at h1
  simp only [ENNReal.toReal_one, one_div, inv_one, ENNReal.rpow_one, ← ofReal_norm,
    Real.norm_eq_abs, abs_of_nonneg (hk _)] at h1
  have hk1 : Summable k := by
    simpa only [ENNReal.toReal_ofReal (hk _)] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
  rw [← ENNReal.ofReal_tsum_of_nonneg hk hk1, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hjs := Summable.of_nonneg_of_le hj hjk hk1
  have hjs2 := Summable.of_nonneg_of_le (fun v => sq_nonneg _) hj2 hs
  have h3 : (∑' v, k v ^ 2) ≤ 8 * D^2 * x^2 / (u * corrLength L β ^ 6) := by
    refine h2.trans ((div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hRy).trans ?_)
    exact le_of_eq (by field_simp)
  have hDD : D ≤ D^2 := by nlinarith
  refine ⟨j, hj, fun v => ?_, hjs, hjs2, ?_, ?_⟩
  · unfold j; split <;> linarith
  · simp only [abs_of_nonneg (hj _)]
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ((hjs.tsum_le_tsum hjk hk1).trans (h1.trans ?_)) ?_
    · nlinarith only [mul_le_mul_of_nonneg_right (show D ≤ 8*D^2 by linarith)
        (show 0 ≤ u*x by positivity)]
    have hh : a * (∑' v, j v) ≤ ∑' v, k v ^ 2 := by
      rw [← tsum_mul_left]
      refine (hjs.mul_left a).tsum_le_tsum (fun v => ?_) hs
      unfold j
      split
      · rw [sq]; gcongr
        exact hk _
      · rw [mul_zero]; exact sq_nonneg _
    apply le_of_mul_le_mul_left _ ha
    exact hh.trans (h3.trans (le_of_eq (by unfold a; field_simp)))
  · have h := congrArg ENNReal.toReal (scaled_sq L β j)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hjs2,
      ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)] at h
    apply le_of_sq_le_sq _ (by positivity)
    rw [h, div_pow, Real.sq_sqrt hu.le]
    refine (mul_le_mul_of_nonneg_left ((hjs2.tsum_le_tsum hj2 hs).trans h3) hR.le).trans ?_
    have hξ : 0 < corrLength L β := lt_of_le_of_ne (Real.sqrt_nonneg _) (fun e => by simp [← e] at hR)
    field_simp
    nlinarith

theorem interpolation_cost {d η g u x C m N : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hη : 0 < η) (hη1 : η < 1/10) (hx : 0 < x)
    (hg : d ^ (1/3 : ℝ) ≤ g) (hu : g ≤ u) (hu1 : u ≤ 1)
    (hc1 : C ≤ d ^ (-η)) (hm : 0 ≤ m) (hn : 0 ≤ N)
    (hm1 : m ≤ 8*(d ^ (-η))^2*x*min u (Real.sqrt g))
    (hn1 : N ≤ 8*(d ^ (-η))^2*x/Real.sqrt u) :
    C*m^((4-η)/3)*N^((2+η)/3) + C*d^(3/5-η)*N^2 ≤
      128*(d ^ (-η))^6*x^2*Real.sqrt g := by
  have hdg : d ≤ g := by
    refine le_trans ?_ hg
    simpa using Real.rpow_le_rpow_of_exponent_ge hd hd1 (show (1:ℝ)/3 ≤ 1 by norm_num)
  have hg0 := hd.trans_le hdg
  have hu0 := hg0.trans_le hu
  let b := min u (Real.sqrt g)
  have hb : 0 < b := by unfold b; positivity
  have hbu : b ≤ u := min_le_left _ _
  have hbg : b ≤ Real.sqrt g := min_le_right _ _
  have hdb : d ≤ b := le_min (hdg.trans hu)
    (hdg.trans (Real.le_sqrt_of_sq_le (by nlinarith [hu.trans hu1])))
  let D := d ^ (-η)
  let Q := 8*D^2*x
  have hp : 0 < Q := by unfold Q D; positivity
  have hl (a : ℝ) (h : d ≤ a) : η * Real.log d ≤ η * Real.log a :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hd h) hη.le
  have h1 : (Q*b)^((4-η)/3) * (Q / Real.sqrt u)^((2+η)/3) ≤ D*Q^2*Real.sqrt g := by
    apply (Real.log_le_log_iff (by positivity) (by unfold D; positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_rpow (by positivity), Real.log_mul hp.ne' hb.ne', Real.log_div hp.ne' (by positivity),
      Real.log_mul (x := D * Q^2) (by unfold D; positivity) (by positivity),
      Real.log_mul (x := D) (by unfold D; positivity) (by positivity), Real.log_pow Q, Real.log_sqrt hu0.le,
      Real.log_sqrt hg0.le, show Real.log D = -η * Real.log d from Real.log_rpow hd _]
    have h := Real.log_le_log hb hbg
    rw [Real.log_sqrt hg0.le] at h
    norm_num
    linarith only [h, Real.log_le_log hb hbu, hl _ hdb, hl _ (hdg.trans hu),
      mul_nonpos_of_nonneg_of_nonpos hη.le (Real.log_nonpos hd.le hd1)]
  have h2 : d^(3/5-η) * (Q/Real.sqrt u)^2 ≤ D*Q^2*Real.sqrt g := by
    apply (Real.log_le_log_iff (by positivity) (by unfold D; positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_pow,
      Real.log_div hp.ne' (by positivity), Real.log_mul (x := D * Q^2) (by unfold D; positivity) (by positivity),
      Real.log_mul (x := D) (by unfold D; positivity) (by positivity), Real.log_pow Q, Real.log_sqrt hu0.le,
      Real.log_sqrt hg0.le, show Real.log D = -η * Real.log d from Real.log_rpow hd _]
    have h := Real.log_le_log (by positivity) hg
    rw [Real.log_rpow hd] at h
    norm_num
    linarith only [h, Real.log_le_log hg0 hu, Real.log_nonpos hd.le hd1]
  rw [mul_assoc C, mul_assoc C]
  have hD0 : 0 < D := by unfold D; positivity
  calc _ ≤ D * (D*Q^2*Real.sqrt g) + D * (D*Q^2*Real.sqrt g) := by
          apply add_le_add
          · apply mul_le_mul hc1 _ (by positivity) hD0.le
            refine le_trans ?_ h1
            gcongr; linarith
          · apply mul_le_mul hc1 _ (by positivity) hD0.le
            refine le_trans ?_ h2
            gcongr
       _ = _ := by unfold Q D; ring

theorem normalize {d g R x Z u D : ℝ} (hd : 0 < d) (hdg : d ≤ g) (hg : g ≤ 1)
    (hR : 0 < R) (hx : 0 < x) (hZ : 0 < Z) (hu : 0 < u) (hD : 1 ≤ D)
    {t m H : ℝ≥0∞}
    (ht : t ≤ 2 * ENNReal.ofReal (x/(u*Real.sqrt g*R)) * m +
      4 * (H + ENNReal.ofReal Z * ENNReal.ofReal (x^2*(d/R))))
    (hm : m ≤ ENNReal.ofReal (D^2*g*(u*x)*Z))
    (hh : ENNReal.ofReal R * H ≤ ENNReal.ofReal Z *
      ENNReal.ofReal (128*D^6*x^2*Real.sqrt g)) :
    ENNReal.ofReal (R/(g^2*x^2*Z)) * t ≤ ENNReal.ofReal (518*D^6*g^(-3/2 : ℝ)) := by
  have hg0 := hd.trans_le hdg
  have hD0 : 0 < D := by linarith
  have hH : H ≤ ENNReal.ofReal (Z*(128*D^6*x^2*Real.sqrt g)/R) := by
    rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hR.le, mul_div_cancel₀ _ hR.ne', ENNReal.ofReal_mul hZ.le]
    exact hh
  refine le_trans (mul_le_mul_right (ht.trans (add_le_add (mul_le_mul_right hm _)
    (mul_le_mul_right (add_le_add hH le_rfl) _))) _) ?_
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
  repeat first | rw [← ENNReal.ofReal_mul (by positivity)] | rw [← ENNReal.ofReal_add
    (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hsq := Real.sq_sqrt hg0.le
  have hpow : g^(-3/2 : ℝ) = Real.sqrt g / g^2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hg0]; norm_num
  rw [hpow]
  have hd1 := hdg.trans (Real.le_sqrt_of_sq_le (by nlinarith : g^2 ≤ g))
  have h1 := pow_le_pow_right₀ hD (by decide : 2 ≤ 6)
  have h2 := one_le_pow₀ (n := 6) hD
  calc _ ≤ R/(g^2*x^2*Z) * (2 * (x/(u*Real.sqrt g*R)) * (D^6*g*(u*x)*Z) +
          4 * (Z*(128*D^6*x^2*Real.sqrt g)/R + Z*(x^2*((D^6*Real.sqrt g)/R)))) := by
          have : d ≤ D^6*Real.sqrt g := hd1.trans (le_mul_of_one_le_left (by positivity) h2)
          gcongr
       _ = _ := by field_simp; nlinarith

theorem small {η θ c : ℝ} (hη : 0 < η) (hθ : θ < 1/3) (hc : 0 < c)
    (Ct Cw Cm Cf Cs : ℝ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ d : ℝ, 0 < d → entryS0 L ≤ Ct / d →
      d ≤ 1/8 ∧ 2*d ≤ Real.exp (-1) ∧ Cw*d*Real.log (1/d) ≤ 1/2 ∧
      Cm ≤ d^(-η) ∧ Cf ≤ d^(-η) ∧ Cs*(Real.log (1/d))^4 ≤ d^(-η) ∧
      Cs*(2*d)^7 ≤ d^6 ∧ d^(1/3 : ℝ) ≤ c*d^θ := by
  have hp (r : ℝ) (hr : 0 < r) : Tendsto (fun d : ℝ => d ^ r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hr.ne'] using
      (Real.continuousAt_rpow_const 0 r (.inr hr.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hs {f : ℝ → ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 0)) (C b : ℝ) (hb : 0 < b) :
      ∀ᶠ d in 𝓝[>] (0:ℝ), C * f d ≤ b :=
    ((show Tendsto (fun d => C * f d) (𝓝[>] 0) (𝓝 0) by
      simpa using h.const_mul C).eventually (ge_mem_nhds hb))
  have h0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h4 : Tendsto (fun d : ℝ => (Real.log d * d^(η/4))^4) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_log_mul_rpow_nhdsGT_zero (show 0 < η/4 by positivity)).pow 4
  have he := ((h0.eventually (ge_mem_nhds (show (0:ℝ) < 1/8 by norm_num))).and
    ((hs h0 2 _ (Real.exp_pos (-1))).and
    ((hs (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one) (-Cw) (1/2) (by norm_num)).and
    ((hs (hp _ hη) Cm 1 zero_lt_one).and ((hs (hp _ hη) Cf 1 zero_lt_one).and
    ((hs h4 Cs 1 zero_lt_one).and ((hs h0 (Cs*2^7) 1 zero_lt_one).and
    ((hp (1/3-θ) (by linarith)).eventually (ge_mem_nhds hc)))))))))
  obtain ⟨a, ha, h⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp he
  have ht : Tendsto entryS0 atTop atTop := by
    simp_rw [show entryS0 = (fun L => (1 + Real.log (rangeCount L)) ^ 2) from funext entryS0_eq]
    refine tendsto_atTop_mono (fun L => ?_) tendsto_log_rangeCount
    nlinarith [sq_nonneg (Real.log (rangeCount L) + 1/2)]
  obtain ⟨L₀,hL⟩ := eventually_atTop.1 (ht.eventually_gt_atTop (max 0 (Ct/a)))
  refine ⟨L₀, fun L hL' d hd hCt => ?_⟩
  obtain ⟨hpos,hlt⟩ := max_lt_iff.mp (hL L hL')
  have hda : d < a := lt_of_mul_lt_mul_left (by
    nlinarith only [(div_lt_iff₀ ha).mp hlt, (le_div_iff₀ hd).mp hCt] :
    entryS0 L * d < entryS0 L * a) hpos.le
  obtain ⟨h1,h2,h3,h5,h6,h7,h8,h9⟩ := h (show d ∈ Set.Ioo 0 a from ⟨hd,hda⟩)
  rw [Real.rpow_one] at h3
  rw [mul_pow, ← Real.rpow_mul_natCast hd.le, show η/4 * ↑(4:ℕ) = η by norm_num] at h7
  rw [Real.rpow_sub hd, div_le_iff₀ (by positivity)] at h9
  rw [one_div d, Real.log_inv, Real.rpow_neg hd.le, ← one_div (d^η), show (-Real.log d)^4 = (Real.log d)^4 by ring]
  refine ⟨h1,h2,by linarith only [h3], (le_div_iff₀ (by positivity)).mpr h5,
    (le_div_iff₀ (by positivity)).mpr h6, (le_div_iff₀ (by positivity)).mpr ?_, ?_, h9⟩
  · linarith only [h7]
  · nlinarith only [mul_le_mul_of_nonneg_right h8 (show 0 ≤ d^6 by positivity)]

theorem length_pos {L : ℕ} {β : ℝ≥0} (hd : 0 < flowLambda L β) :
    0 < corrLength L β ^ 6 := by
  have h : xiSqReal L β ≠ 0 := fun he => by simp [flowLambda, flowS, he] at hd
  have hp : 0 < xiSqReal L β := lt_of_le_of_ne
    (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) h.symm
  exact pow_pos (Real.sqrt_pos.mpr hp) _

theorem length_window {L : ℕ} {β γ : ℝ≥0} {d : ℝ}
    (hd : 0 < d) (hx : 0 < chiReal L β) (hy : 0 < chiReal L γ)
    (hR : 0 < corrLength L β ^ 6)
    (hw : flowTime L β - flowTime L γ ≤ 48*Real.log (1/d) →
      flowLambda L γ ≤ 2*d ∧
      |xiSqReal L γ / (xiSqReal L β * Real.exp (-(flowTime L β - flowTime L γ))) - 1| ≤ 1/2)
    (hyx : d ^ (48:ℝ)*chiReal L β ≤ chiReal L γ) :
    flowLambda L γ ≤ 2*d ∧
    (chiReal L γ / chiReal L β)^3 * corrLength L β ^ 6 / 8 ≤ corrLength L γ ^ 6 := by
  have h := Real.log_le_log (by positivity) hyx
  rw [Real.log_mul (by positivity) hx.ne', Real.log_rpow hd] at h
  obtain ⟨h1,h2⟩ := hw (by rw [one_div, Real.log_inv]; unfold flowTime; linarith)
  refine ⟨h1, ?_⟩
  have hx0 : 0 < xiSqReal L β := by
    by_contra! he
    simp [corrLength, Real.sqrt_eq_zero_of_nonpos he] at hR
  have hy0 : 0 ≤ xiSqReal L γ := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [flowTime, flowTime, neg_sub, Real.exp_sub, Real.exp_log hy, Real.exp_log hx] at h2
  have hp : 1/2 ≤ xiSqReal L γ / (xiSqReal L β * (chiReal L γ / chiReal L β)) :=
    by linarith [(abs_le.mp h2).1]
  rw [le_div_iff₀ (by positivity)] at hp
  unfold corrLength
  rw [show ∀ a : ℝ, a^6 = (a^2)^3 from fun a => pow_mul a 2 3,
    show (Real.sqrt (xiSqReal L γ))^6 = ((Real.sqrt (xiSqReal L γ))^2)^3 from pow_mul _ 2 3, Real.sq_sqrt hx0.le, Real.sq_sqrt hy0]
  linarith only [pow_le_pow_left₀ (by positivity) hp 3]

theorem combine {L : ℕ} (hL : 1 ≤ L) {β γ : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {x d g u η C : ℝ} (hx : 0 < x) (hd : 0 < d) (hd1 : d ≤ 1)
    (hg : d^(1/3 : ℝ) ≤ g) (hu : g ≤ u) (hu1 : u ≤ 1)
    (hη : 0 < η) (hη1 : η < 1/10) (hc : C ≤ d^(-η))
    (hR : 0 < corrLength L β ^ 6)
    (hRy : u^3 * corrLength L β ^ 6 / 8 ≤ corrLength L γ ^ 6)
    {k : Site → ℝ} (hk : ∀ v, 0 ≤ k v)
    (hbnd : eLpNorm k 1 Measure.count + scaledNorm L γ 2 k ≤ ENNReal.ofReal (d^(-η)*u*x))
    {s : Finset Site → Site → ℝ≥0∞}
    (hm : volumeBiased L β (finLift fun A => ∑' v, s A v) ≤
      ENNReal.ofReal ((d^(-η))^2*g*(u*x)*zetaReal L β))
    (hf : ∀ j : Site → ℝ, Summable (fun v => |j v|) → Summable (fun v => j v^2) →
      let N := (scaledNorm L β 2 j).toReal
      let f := fun θ => (markedKernelHat L β θ).re * ‖hat j θ‖ ^ 2
      Integrable f (nuMeasure L β) ∧ (∫ θ, f θ ∂nuMeasure L β) ≤
        C*(∑' v, |j v|)^((4-η)/3)*N^((2+η)/3) + C*d^(3/5-η)*N^2)
    (hs : let a := x / (u * Real.sqrt g * corrLength L β ^ 6)
      ∀ j : Site → ℝ, (∀ v, k v ≤ a + j v) →
      ∀ A : Finset Site, ∃ r : {i : Site // i ∉ A} → Site → ℝ≥0∞,
      (∀ i, ∑' v, r i v ^ 2 ≤ ENNReal.ofReal (x^2 * (d / corrLength L β ^ 6))) ∧
      ∀ v, s A v ≤ A.card * ENNReal.ofReal a + highRow L j A v +
        ∑' i, ENNReal.ofReal (attachWeight L A i.val) * r i v) :
    ENNReal.ofReal (corrLength L β ^ 6 / (g^2*x^2*zetaReal L β)) *
      volumeBiased L β (finLift fun A => (A.card : ℝ≥0∞)⁻¹ * ∑' v, s A v^2) ≤
        ENNReal.ofReal (518*(d^(-η))^6*g^(-3/2 : ℝ)) := by
  have hdg : d ≤ g := by
    refine le_trans ?_ hg
    simpa using Real.rpow_le_rpow_of_exponent_ge hd hd1 (show (1:ℝ)/3 ≤ 1 by norm_num)
  have hD := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (neg_nonpos.mpr hη.le)
  have hu0 := (hd.trans_le hdg).trans_le hu
  obtain ⟨j,hj,hkj,hjs,hjs2,hjm,hjn⟩ :=
    cut hu0 hx hD (hd.trans_le hdg) hR hRy hk hbnd
  obtain ⟨hi,hi'⟩ := hf j hjs.abs hjs2
  apply normalize hd hdg (hu.trans hu1) hR hx (zetaReal_pos' hb) hu0 hD
    (trace_split hL hb (hs j hkj)) hm
  exact (high_trace hL hb hj hjs hi).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (hi'.trans (interpolation_cost hd hd1 hη hη1 hx hg hu hu1 hc
      (tsum_nonneg fun _ => abs_nonneg _) ENNReal.toReal_nonneg hjm hjn))) _)

theorem finish {d η ε g u θ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hη : 6*η ≤ ε) (hg : 0 < g) (hu : 0 < u) {t : ℝ≥0∞}
    (ht : t ≤ ENNReal.ofReal (518*(d^(-η))^6*g^(-3/2 : ℝ))) :
    let height := max 1 (u / Real.sqrt g)
    t ≤ ENNReal.ofReal (518*d^(-ε)*(g^(-3/2 : ℝ) + g⁻¹ ^ 2 *
      (u*height^(-4/3 : ℝ) + d^(3/5 : ℝ)*u⁻¹))) ∧
    t ≤ ENNReal.ofReal (518*g^(-3/2 : ℝ)*(d^(-ε) + d^(3/5-3*θ/2-ε))) := by
  intro height
  have h : (d^(-η))^6 ≤ d^(-ε) := by
    rw [← Real.rpow_mul_natCast hd.le]
    apply Real.rpow_le_rpow_of_exponent_ge hd hd1
    norm_num; linarith
  have hh : 0 < height := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  constructor
  · refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_right_comm]
    gcongr
    exact h.trans (le_add_of_nonneg_right (by positivity))

theorem inverse_unique {L : ℕ} (hL : 1 ≤ L) {β b c : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hb' : b ≤ β) (hc' : c ≤ β)
    (he : chiReal L b = chiReal L c) : b = c := by
  apply NNReal.coe_injective
  exact (Auxiliary745.chi_strictMonoOn hL).1.injOn
    (Auxiliary745.coe_mem hL (lt_of_le_of_lt (by exact_mod_cast hb') hb))
    (Auxiliary745.coe_mem hL (lt_of_le_of_lt (by exact_mod_cast hc') hb)) he

theorem block_scale {x d u y R S : ℝ} (hx : 0 < x) (hd : 0 < d) (hd1 : d ≤ 1/8)
    (hu : d ≤ u) (hy : u*x/2 ≤ y) (hR : 0 < R)
    (hs : (y/x)^3*R/8 ≤ S) : d^2*x ≤ y ∧ d^7*R ≤ S := by
  have hdy : d^2*x ≤ y := by
    have hdd : d^2 ≤ u/2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hdd hx.le,hy]
  refine ⟨hdy, le_trans ?_ hs⟩
  have h : d^2 ≤ y/x := (le_div_iff₀ hx).mpr hdy
  calc d^7*R ≤ (d^2)^3*R/8 := by
          nlinarith only [mul_le_mul_of_nonneg_right hd1 (show 0 ≤ d^6*R by positivity)]
       _ ≤ _ := by gcongr

end Auxiliary358
end Z6
