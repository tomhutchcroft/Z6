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
public import Z6.Defs.EntryStanding
public import Z6.Proofs.MarkedRowCrudeSquareBound
public import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.IncomingTwoPointPositiveMixture
import Z6.Proofs.EntryDyadicKernelNormsAux
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux2
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.BetaLeFlowB
import Z6.Assembly.LambdaFlow
import Z6.Evolution.StoppedScalarRatios
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.Brackets
import Z6.Foundations.TwoPoint

/-!
# A coarse square diagram from the deleted source estimates
For the initial piece it suffices to have a polynomial bound. We iterate the positive
decomposition on the empty deletion set, starting from the fourth-power estimate in the entry
profiles.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped DiscreteConvolution

namespace Z6
namespace Auxiliary352
open Set
open ENNReal (ofReal)
noncomputable section

abbrev X := Fin 6 → ℤ
abbrev Kernel := X → ℝ≥0∞
def mass2 (f : Kernel) := ∑' i, f i ^ 2
def cv (f g : Kernel) (z : X) := ∑' y, f y * g (z - y)
def diag (f : Kernel) := mass2 (cv f f)

theorem cs {ι : Type} [Countable ι] (f g : ι → ℝ≥0∞) :
    (∑' i, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * (∑' i, g i ^ 2) := by
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  simpa only [lintegral_count] using Auxiliary214.cs_two Measure.count
    (measurable_of_countable f).aemeasurable (measurable_of_countable g).aemeasurable

theorem sq_add (a b : ℝ≥0∞) : (a+b)^2 ≤ 2 * (a^2 + b^2) := by
  simpa only [tsum_fintype, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, one_pow, one_add_one_eq_two] using cs (ι := Fin 2) (fun _ => 1) ![a,b]

theorem mass_add (f g : Kernel) : mass2 (f + g) ≤ 2 * (mass2 f + mass2 g) := by
  unfold mass2
  simp only [Pi.add_apply, ← tsum_add, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i => sq_add _ _

theorem mass_mono {f g : Kernel} (h : ∀ i, f i ≤ g i) : mass2 f ≤ mass2 g :=
  tsum_le_tsum fun _ => ENNReal.pow_le_pow_left (h _)

theorem mass_mul (c : ℝ≥0∞) (f : Kernel) : mass2 (fun x => c * f x) = c^2 * mass2 f := by
  simp only [mass2, mul_pow, ENNReal.tsum_mul_left]

theorem cv_comm (f g : Kernel) : cv f g = cv g f := by
  ext z
  rw [cv, cv, ← (Equiv.subLeft z).tsum_eq (fun y => f y * g (z-y))]
  simp [mul_comm]

theorem cv_assoc (f g h : Kernel) : cv (cv f g) h = cv f (cv g h) := by
  ext z
  simp only [cv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun i => ?_
  rw [← (Equiv.addRight i).tsum_eq (fun j => f i * g (j-i) * h (z-j))]
  simp [sub_add_eq_sub_sub_swap, mul_assoc]

theorem young (f g : Kernel) : mass2 (cv f g) ≤ (∑' i, f i)^2 * mass2 g := by
  have hp (a : ℝ≥0∞) : (a ^ (1/2 : ℝ)) ^ 2 = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hs (z : X) := cs (fun i => f i ^ (1/2 : ℝ))
    (fun i => f i ^ (1/2 : ℝ) * g (z-i))
  simp only [← mul_assoc, ← sq, mul_pow, hp] at hs
  refine (tsum_le_tsum hs).trans_eq ?_
  rw [ENNReal.tsum_mul_left, tsum_comm]
  simp only [ENNReal.tsum_mul_left]
  have ht (i : X) : ∑' z, g (z-i)^2 = mass2 g := (Equiv.subRight i).tsum_eq (fun j => g j^2)
  simp_rw [ht, ENNReal.tsum_mul_right, sq, mul_assoc]

theorem mixed {f g : Kernel} (hf : ∀ i, f (-i) = f i) (hg : ∀ i, g (-i) = g i) :
    mass2 (cv f g) ^ 2 ≤ diag f * diag g := by
  have sym (i : X) : cv f g (-i) = cv f g i := by
    rw [cv, cv, ← (Equiv.neg X).tsum_eq (fun j => f j * g (-i-j))]
    refine tsum_congr fun j => ?_
    simp only [Equiv.neg_apply, hf, hg, show -i - -j = -(i-j) by abel]
  have dot (a : Kernel) (ha : ∀ i, a (-i) = a i) (b : Kernel) :
      cv b a 0 = ∑' i, b i * a i := by simp [cv, ha]
  have hg' (i : X) : cv g g (-i) = cv g g i := by
    rw [cv, cv, ← (Equiv.neg X).tsum_eq (fun j => g j * g (-i-j))]
    refine tsum_congr fun j => ?_
    simp only [Equiv.neg_apply, hg, show -i - -j = -(i-j) by abel]
  have eq : mass2 (cv f g) = ∑' i, cv f f i * cv g g i := by
    simp only [mass2, sq]
    rw [← dot _ sym, ← dot _ hg', cv_assoc f g, ← cv_assoc g f, cv_comm g f,
      cv_assoc f f, cv_assoc f g]
  rw [eq]
  exact cs _ _

theorem sum_sq {ι : Type} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, f i^2 := by
  have h := cs (ι := s) (fun _ => 1) (fun i => f i)
  simp only [one_mul, one_pow, Finset.tsum_subtype s f, Finset.tsum_subtype s (fun i => f i ^ 2)] at h
  simpa using h

theorem sum_tsum {ι κ : Type} (s : Finset ι) (f : ι → κ → ℝ≥0∞) :
    (∑ i ∈ s, ∑' j, f i j) = ∑' j, ∑ i ∈ s, f i j := by
  rw [← Finset.tsum_subtype s (fun i => ∑' j, f i j), tsum_comm]
  exact tsum_congr fun j => Finset.tsum_subtype s (fun i => f i j)

theorem dyadic {x d : ℝ} (hx : 0 < x) (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ (N : ℕ) (a : ℕ → ℝ), a 0 = d*x ∧ a N = x ∧
      (N : ℝ) ≤ 1 + 2 * Real.log (1/d) ∧
      ∀ i, a (i+1) ∈ Icc (d*x) x ∧ a i ∈ Icc (max (d*x) (a (i+1)/2)) (a (i+1)) := by
  obtain ⟨N, hn, hn'⟩ := Auxiliary525.exists_M (1/d)
  have hN := (hn 0).mp (by rw [pow_zero, le_div_iff₀ hd, one_mul]; exact hd1)
  have hp : x ≤ 2^N * (d*x) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hx.le ((div_le_iff₀ hd).mp (le_of_not_gt
      fun h => (lt_irrefl N) ((hn N).mp h.le)))
  let a (i : ℕ) := min x (2^i * (d*x))
  have hlo (i : ℕ) : d*x ≤ a i :=
    le_min (mul_le_of_le_one_left hx.le hd1)
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  refine ⟨N, a, by simp [a, min_eq_right (mul_le_of_le_one_left hx.le hd1)],
    min_eq_left hp, (hn' hN).2.2, fun i => ⟨⟨hlo _, min_le_left _ _⟩, ?_, ?_⟩⟩
  · refine max_le (hlo _) (le_min ?_ ?_)
    · linarith [show a (i+1) ≤ x from min_le_left _ _]
    · have h : a (i+1) ≤ 2^(i+1) * (d*x) := min_le_right _ _
      rw [pow_succ] at h; linarith
  · exact min_le_min le_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) (by positivity))

theorem cv_split {f g r : Kernel} (h : ∀ i, f i ≤ 2 * g i + r i) (u : Kernel) :
    mass2 (cv u f) ≤ 2 * (2^2 * mass2 (cv u g) + (∑' i, u i)^2 * mass2 r) := by
  have hm (z : X) : cv u f z ≤ 2 * cv u g z + cv u r z := by
    simp only [cv, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun i => (mul_le_mul_right (h _) _).trans_eq ?_
    ring
  exact (mass_mono (g := (fun z => 2 * cv u g z) + cv u r) hm).trans
    ((mass_add _ _).trans (by rw [mass_mul]; gcongr; exact young _ _))

theorem diag_step {f g r : Kernel} {D x y : ℝ} (hD : 1000 ≤ D) (hx : 0 < x)
    (hy : 0 < y) (hyx : y ≤ x/1000) (hf : ∑' i, f i = ofReal x)
    (hg : ∑' i, g i = ofReal y) (h : ∀ i, f i ≤ 2 * g i + r i)
    (hr : mass2 r ≤ ofReal (D^11/x)) (hq : diag g ≤ ofReal (D^13*y)) :
    diag f ≤ ofReal (D^13*x) := by
  have hd : 0 < D := by linarith
  have my : ofReal y ≤ ofReal x := ENNReal.ofReal_le_ofReal (by linarith)
  have hc := cv_split h g
  rw [hg, cv_comm] at hc
  refine (cv_split h f).trans ?_
  rw [hf]
  unfold diag at hq
  refine (show _ ≤ 2 * (2^2 * (2 * (2^2 * ofReal (D^13*y) +
      ofReal x ^ 2 * ofReal (D^11/x))) + ofReal x ^ 2 * ofReal (D^11/x)) from ?_).trans ?_
  · have hb := hc.trans (show _ ≤ 2 * (2^2 * ofReal (D^13*y) +
        ofReal x ^ 2 * ofReal (D^11/x)) by gcongr)
    gcongr
  · have hr' : 2 * (2^2 * (2 * (2^2 * (D^13*y) + x ^ 2 * (D^11/x))) +
        x ^ 2 * (D^11/x)) ≤ D^13*x := by
      rw [show x^2*(D^11/x) = D^11*x by field_simp]
      have hh : 100 * (D^11*x) ≤ D^13*x := by
        rw [show D^13 = D^2 * D^11 by ring, ← mul_assoc]
        gcongr; nlinarith
      linarith only [show 0 ≤ D^13*x by positivity, hh, mul_le_mul_of_nonneg_left hyx (by positivity : 0 ≤ D^13)]
    simpa (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_pow,
      ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hr'

theorem xi6 {L : ℕ} {b : ℝ≥0} (hx : 0 < chiReal L b) :
    corrLength L b ^ 6 = flowS L b ^ 3 * chiReal L b ^ 3 := by
  rw [show (6 : ℕ) = 2*3 from rfl, pow_mul, corrLength_sq, flowS, div_pow]
  field_simp

theorem entry_diag {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {C D : ℝ} (hD : 1000 ≤ D) (hc : C ≤ D)
    (hs : chiReal L b ^ 3 / D^5 ≤ corrLength L b ^ 6)
    (he : (∫⁻ θ, ofReal (phi L b θ ^ 4) ∂nuMeasure L b) ≤ ofReal C) :
    diag (twoPoint L b) ≤ ofReal (D^13 * chiReal L b) := by
  let f := fun i => (twoPoint L b i).toReal
  have hx := Auxiliary214.chiReal_pos' hb
  have hd : 0 < D := by linarith
  obtain ⟨h0, hsum, hneg⟩ := Auxiliary501.tau_facts L hb
  have eq : ∀ i, ofReal (((f ⋆ᵣ₊ f) i)^2) = cv (twoPoint L b) (twoPoint L b) i ^ 2 := by
      intro i
      rw [ENNReal.ofReal_pow (Auxiliary501.conv_nonneg h0 h0 i), Auxiliary501.ofReal_conv h0 h0 hsum hsum,
        Auxiliary501.conv_eq]
      simp only [ENNReal.ofReal_toReal (twoPoint_ne_top L b _), cv]
  unfold diag mass2
  simp_rw [← eq]
  rw [Auxiliary501.parseval_real (Auxiliary501.conv_summable h0 h0 hsum hsum)]
  have key (θ : UnitAddTorus (Fin 6)) :
      ‖(∑' i, (f i : ℂ) • mFourier i θ) * ∑' i, (f i : ℂ) • mFourier i θ‖ₑ ^ 2 =
        ofReal (chiReal L b ^ 4) * ofReal (phi L b θ ^ 4) := by
    unfold f
    rw [← Auxiliary501.f_eq_tsum L hb, phiHat_eq_ofReal_phi, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Auxiliary501.enorm_ofReal_sq', ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  unfold f at key
  simp_rw [Auxiliary501.conv_hat hsum hsum hneg, key]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [nuMeasure, lintegral_smul_measure, smul_eq_mul] at he
  have hs0 : 0 < corrLength L b ^ 6 := lt_of_lt_of_le (by positivity) hs
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top).mp
  rw [mul_left_comm]
  refine (mul_le_mul_right (he.trans (ENNReal.ofReal_le_ofReal hc)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hs0.le]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ D^13*chiReal L b))
  rw [show chiReal L b ^ 3 / D ^ 5 * (D ^ 13 * chiReal L b) =
    chiReal L b ^ 4 * D ^ 8 by field_simp]
  gcongr
  exact le_self_pow₀ (by linarith) (by norm_num)

theorem mass_est {L : ℕ} {b : ℝ≥0} {D x z : ℝ} (hD : 1000 ≤ D)
    (hx : 0 < x) (hz : 0 < z) (hzx : x ≤ D*z)
    (hs : z^3 / D^5 ≤ corrLength L b ^ 6) {k : X → ℝ}
    (hk : scaledNorm L b 2 k ≤ ofReal (D*z)) :
    mass2 (fun i => ofReal (k i)) ≤ ofReal (D^8/x) := by
  have hd : 0 < D := by linarith
  have hc : 0 < corrLength L b ^ 6 := lt_of_lt_of_le (by positivity) hs
  have h3 : 0 ≤ corrLength L b ^ 3 := pow_nonneg (Real.sqrt_nonneg _) _
  rw [Auxiliary350.scaled_two] at hk
  have h := ENNReal.pow_le_pow_left (n := 2) hk
  rw [mul_pow, ← ENNReal.ofReal_pow h3, ← pow_mul, Auxiliary350.norm_sq, ← ENNReal.ofReal_pow
    (by positivity)] at h
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp
  refine le_trans (mul_le_mul_right (show _ ≤ ∑' i, ‖k i‖ₑ ^ 2 from ?_) _) ?_
  · exact mass_mono (fun i => by rw [Real.eNorm_eq_ofReal_abs]
                                 exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  · refine h.trans ?_
    rw [← ENNReal.ofReal_mul hc.le]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ D^8/x))
    field_simp
    linarith

theorem residual {D x : ℝ} {N : ℕ} (hD : 1000 ≤ D) (hx : 0 < x)
    (hn : (N : ℝ) ≤ D) {e : Kernel} {k : ℕ → Kernel}
    (he : mass2 e ≤ ofReal (D^8/x))
    (hk : ∀ i, mass2 (k i) ≤ ofReal (D^8/x)) :
    mass2 (e + fun v => ∑ i ∈ Finset.range N, k i v) ≤ ofReal (D^11/x) := by
  have hd : 0 < D := by linarith
  have hn' : (N : ℝ≥0∞) ≤ ofReal D := by simpa using ENNReal.ofReal_le_ofReal hn
  have hsum : mass2 (fun v => ∑ i ∈ Finset.range N, k i v) ≤ ofReal D *
      (ofReal D * ofReal (D^8/x)) := by
    refine (tsum_le_tsum (fun v => sum_sq (Finset.range N) (fun i => k i v))).trans ?_
    rw [ENNReal.tsum_mul_left, ← sum_tsum _ (fun i v => k i v ^ 2), Finset.card_range]
    refine mul_le_mul' hn' ?_
    refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => hk i).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    exact mul_le_mul_left hn' _
  refine (mass_add _ _).trans ((mul_le_mul_right (add_le_add he hsum) 2).trans ?_)
  have hh : 2 * (D^8/x + D * (D * (D^8/x))) ≤ D^11/x := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ D-3 by linarith) (sq_nonneg D)]
  simpa (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add,
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hh

theorem source_short {L : ℕ} {β : ℝ≥0} {B : ℝ → ℝ≥0}
    {D x d C : ℝ} (hD : 1000 ≤ D) (hx : 0 < x) (hd : 0 < d) (hd1 : d ≤ 1)
    (hdD : 1/d ≤ D) (hnD : 1 + 2 * Real.log (1/d) ≤ D)
    (hc : C * Real.log (1/d)^4 ≤ D)
    (hs : ∀ z ∈ Icc (d*x) x, z^3/D^5 ≤ corrLength L (B z) ^ 6)
    (hsx : x^3/D^5 ≤ corrLength L β ^ 6)
    (E b e m : X → ℝ → ℝ)
    (hE : ∀ v y, y ∈ Icc (d*x) x → 1 ≤ E v y ∧ E v y ≤ 2)
    (he : ∀ v y, y ∈ Icc (d*x) x → 0 ≤ e v y)
    (hm : ∀ v y, 0 ≤ m v y)
    (hb : ∀ v y, y ∈ Icc (d*x) x → b v y ≤ m v y + e v y)
    (hf : ∀ v, (twoPoint L β v).toReal = E v (d*x) *
      (twoPoint L (B (d*x)) v).toReal + ∫ y in d*x..x, E v y * b v y)
    (hk : ∀ z ∈ Icc (d*x) x, ∃ k : X → ℝ, scaledNorm L (B z) 2 k ≤
      ofReal (C * Real.log (1/d)^4 * z) ∧
      ∀ l ∈ Icc (max (d*x) (z/2)) z, ∀ v,
        let g := fun y => b v y * (m v y / (m v y + e v y))
        IntervalIntegrable (fun y => E v y * b v y) volume l z ∧
        IntervalIntegrable (fun y => E v y * g y) volume l z ∧
        (∫ y in l..z, E v y * g y) ≤ k v)
    (hi : ∀ v, IntervalIntegrable (fun y => E v y * e v y) volume (d*x) x)
    (herr : scaledNorm L β 2 (fun v => x⁻¹ * ∫ y in d*x..x, E v y * e v y) ≤ ofReal D) :
    ∃ r : Kernel, mass2 r ≤ ofReal (D^11/x) ∧
      ∀ v, twoPoint L β v ≤ 2 * twoPoint L (B (d*x)) v + r v := by
  have hax := mul_le_of_le_one_left hx.le hd1
  have hdp := mul_pos hd hx
  have hDp : 0 < D := by linarith
  obtain ⟨N,a,ha,ha',hn,haI⟩ := dyadic hx hd hd1
  choose k hk' using fun i => hk (a (i+1)) (haI i).1
  let u := fun v => ∫ y in d*x..x, E v y * e v y
  have hu : scaledNorm L β 2 u ≤ ofReal (D*x) := by
    have eq : u = x • (fun v => x⁻¹ * u v) := by
      ext v; simp [mul_inv_cancel_left₀ hx.ne']
    rw [eq, Auxiliary350.scaled_two, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hx,
      mul_left_comm, ← Auxiliary350.scaled_two, mul_comm D, ENNReal.ofReal_mul hx.le]
    exact mul_le_mul_right herr _
  refine ⟨(fun i => ofReal (u i)) + fun v => ∑ i ∈ Finset.range N, ofReal (k i v),
    residual (k := fun i v => ofReal (k i v)) hD hx (hn.trans hnD)
    (mass_est hD hx hx (le_mul_of_one_le_left hx.le (by linarith)) hsx hu) ?_, fun v => ?_⟩
  · intro i
    have hz := (haI i).1
    have hp := hdp.trans_le hz.1
    have hzx : x ≤ D * a (i+1) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hz.1 hDp.le)
      rw [← mul_assoc]
      exact le_mul_of_one_le_left hx.le ((div_le_iff₀ hd).mp hdD)
    exact mass_est hD hx hp hzx (hs _ hz) ((hk' i).1.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc hp.le)))
  · let F := fun y => E v y * b v y - E v y * e v y
    have step (i : ℕ) : IntervalIntegrable F volume (a i) (a (i+1)) ∧
        (∫ y in a i..a (i+1), F y) ≤ k i v := by
      obtain ⟨hz, hl, hlz⟩ := haI i
      have sub := Icc_subset_Icc ((le_max_left _ _).trans hl) hz.2
      have ei := (hi v).mono_set (c := a i) (d := a (i+1)) (by simpa [uIcc_of_le hlz, uIcc_of_le hax] using sub)
      obtain ⟨bi, gi, gk⟩ := (hk' i).2 _ (haI i).2 v
      refine ⟨bi.sub ei, le_trans (intervalIntegral.integral_mono_on hlz (bi.sub ei) gi ?_) gk⟩
      intro y hy
      have hy' := sub hy
      dsimp only [F]
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (hE _ _ hy').1)
      have ep := he v y hy'
      have bp := hb v y hy'
      rcases (add_nonneg (hm v y) ep).eq_or_lt with h|h
      · rw [← h, div_zero, mul_zero]; linarith
      rw [← mul_div_assoc, le_div_iff₀ h]
      nlinarith
    have su := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N)
      (fun i _ => (step i).1)
    rw [ha, ha'] at su
    have fi : IntervalIntegrable F volume (d*x) x := by
      rw [← ha, ← ha']
      exact IntervalIntegrable.trans_iterate (fun i _ => (step i).1)
    have bf : IntervalIntegrable (fun y => E v y * b v y) volume (d*x) x := by
      simpa only [F, sub_add_cancel] using fi.add (hi v)
    unfold F at su
    rw [intervalIntegral.integral_sub bf (hi v)] at su
    have le := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => (step i).2
    have t := mul_le_mul_of_nonneg_right (hE v _ (left_mem_Icc.mpr hax)).2
      (show 0 ≤ (twoPoint L (B (d*x)) v).toReal from ENNReal.toReal_nonneg)
    have bd : (twoPoint L β v).toReal ≤ 2 * (twoPoint L (B (d*x)) v).toReal +
        (u v + ∑ i ∈ Finset.range N, k i v) := by
      unfold u; linarith only [hf v, t, le, su]
    rw [← ENNReal.ofReal_toReal (twoPoint_ne_top L β v)]
    refine (ENNReal.ofReal_le_ofReal bd).trans (ENNReal.ofReal_add_le.trans ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal (twoPoint_ne_top L _ _)]
    refine add_le_add le_rfl (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
    refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ =>
      le_max_left (k i v) 0)).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)]
    simp

theorem scale_lower {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hb0 : 1 / 2 ≤ (b : ℝ)) {D : ℝ} (hd : 0 < D)
    (hg : 2/D ≤ flowG L b) (hc : continuumC4⁻¹ ≤ D) (hl : flowLambda L b ≤ 1) :
    1/D^2 ≤ flowV L b ∧ chiReal L b ^ 3 / D^5 ≤ corrLength L b ^ 6 := by
  have hx := Auxiliary214.chiReal_pos' hb
  have hc0 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hs := flowS_pos hL (by linarith : 0 < (b : ℝ)) (by simpa using hb)
  obtain ⟨hg0, _, hv0, _⟩ := flowG_flowV_bounds hL hb
  have hV : 1/D^2 ≤ flowV L b := by
    have hsqrt : 1/D ≤ Real.sqrt (flowV L b) :=
      calc
        _ = (1/2) * (2/D) := by ring
        _ ≤ (b : ℝ) * flowG L b := by gcongr
        _ ≤ _ := (le_div_iff₀ hg0).mp (beta_le_flowB hL hb)
    simpa [div_pow, Real.sq_sqrt hv0.le] using pow_le_pow_left₀ (by positivity) hsqrt 2
  have hl' : continuumC4 * flowV L b ^ 2 ≤ flowS L b ^ 3 := by
    rw [flowLambda, ← mul_div_assoc, div_le_one (by positivity)] at hl
    exact hl
  refine ⟨hV, ?_⟩
  rw [xi6 hx, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans ?_ hl'
  have hcc : 1 / D ≤ continuumC4 := by simpa using one_div_le_one_div_of_le (inv_pos.mpr hc0) hc
  rw [show (D^5)⁻¹ = (1/D) * (1/D^2)^2 by ring]
  gcongr

structure Scale (L : ℕ) (β : ℝ≥0) (D C A : ℝ) : Prop where
  big : 1000 ≤ D
  cap : A ≤ D
  cap' : C ≤ D
  lower : ∀ b : ℝ≥0, b ≤ β → entryS0 L / 2 ≤ flowTime L b →
    chiReal L b ^ 3 / D^5 ≤ corrLength L b ^ 6
  late : ∀ b : ℝ≥0, b ≤ β → entryS0 L ≤ flowTime L b →
    let d := flowLambda L b
    0 < d ∧ d ≤ 1/1000 ∧ 1/d ≤ D ∧ 1+2*Real.log (1/d) ≤ D ∧ C*Real.log (1/d)^4 ≤ D
  g : 2/D ≤ flowG L β
  v : 1/D^2 ≤ flowV L β
  upper : corrLength L β ^ 6 ≤ D^2 * chiReal L β^3

theorem log_loss (C : ℝ) (hc : 0 < C) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ D : ℝ in atTop, C * Real.log D ^ 4 ≤ D ^ p := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop 4 hp).bound (inv_pos.mpr hc)),
    eventually_ge_atTop (1 : ℝ)] with D h hd
  have hD : 0 < D := by linarith
  have := Real.log_nonneg hd
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_ofNat] at h
  exact (le_inv_mul_iff₀ hc).mp h

theorem scales {δ M c₀ C A R : ℝ} {K K' : ℕ → ℝ}
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hC : 0 < C) :
    ∃ n : ℕ, ∀ L ≥ n, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        1 ≤ L ∧ R ≤ 1/flowLambda L β ∧ Scale L β (1/flowLambda L β) C A := by
  obtain ⟨c,hc,n,hg⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₁
  obtain ⟨m,hm⟩ := stopped_scalar_ratios_of_inputs @lambda_flow δ M c₀ K K' hc₀ hc₁
  have hc4 : 0 < continuumC4 := by unfold continuumC4; positivity
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((log_loss C hC one_pos).and
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).bound (by norm_num : (0:ℝ) < 1/4)))
  obtain ⟨Q,hQ⟩ := (eventually_atTop.mp (show ∀ᶠ q : ℝ in atTop,
      1000 ≤ q ∧ R ≤ q ∧ C ≤ q ∧ A ≤ q ∧ r ≤ q ∧ continuumC4⁻¹ ≤ q ∧
        continuumC4 ≤ q ∧ (2/c)^2 ≤ q from by
    exact (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _)))))))))
  have hQ0 : 0 < Q := by linarith [(hQ Q le_rfl).1]
  obtain ⟨l,hl⟩ := Auxiliary269.exists_entryJ_small hc₀ (one_div_pos.mpr hQ0)
  refine ⟨max (max n m) (max l 1), fun L hL T H β hb hs ht => ?_⟩
  have h1 : 1 ≤ L := by omega
  let d := flowLambda L β
  let D := 1/d
  have hx := Auxiliary214.chiReal_pos' hb
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  obtain ⟨hβ0,hlam⟩ := Auxiliary269.lambda_le_of_stopped h1 H hb hs ht
  have hd : 0 < d := flowLambda_pos h1 (by linarith) hsub
  have hD : 0 < D := by unfold D; positivity
  have hsmall := hl L (by omega) h1
  have hbig : Q ≤ D := by rw [show D = 1/d from rfl, le_div_iff₀ hd, mul_comm]
                          exact (le_div_iff₀ hQ0).mp (hlam.trans hsmall)
  obtain ⟨h100,hR,hCD,hA,hrr,hc4',hc4D,hcD⟩ := hQ D hbig
  have hS : c₀⁻¹ * entryJ L ≤ 1/1000 :=
    hsmall.trans (one_div_le_one_div_of_le (by norm_num) (hQ Q le_rfl).1)
  obtain ⟨b, hb0, hle, he⟩ := Auxiliary269.exists_entry_time h1 hb hs
  let b₀ : ℝ≥0 := ⟨b, by linarith⟩
  have hbc : (b₀ : ℝ≥0∞) < criticalIntensity L := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_le_ofReal hle).trans_lt hsub
  have hG : 2/D ≤ flowG L β := by
    have hsd : d ≤ 1 := by linarith [show d ≤ 1/1000 from hlam.trans hS]
    have hsq : 2 * Real.sqrt d ≤ c := by
      have h : 2^2 * d ≤ c^2 := by
        unfold D at hcD; field_simp at hcD; linarith
      nlinarith [Real.sqrt_nonneg d, Real.sq_sqrt hd.le, sq_nonneg (2*Real.sqrt d-c)]
    refine le_trans ?_ (hg L (by omega) T H b₀ hbc he β hb hs ht).2.2
    calc
      2/D = 2 * Real.sqrt d * Real.sqrt d := by rw [mul_assoc, Real.mul_self_sqrt hd.le]; unfold D; simp only [one_div, div_inv_eq_mul]
      _ ≤ c * d ^ (0.287 : ℝ) := mul_le_mul hsq (by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hd hsd (by norm_num))
        (Real.sqrt_nonneg _) hc.le
  have hV := (scale_lower h1 hb hβ0 hD hG hc4' (by linarith [hlam.trans hS])).1
  refine ⟨h1,hR,h100,hA,hCD,?_,?_,hG,hV,?_⟩
  · intro t htβ hhalf
    have htc := (ENNReal.coe_le_coe.mpr htβ).trans_lt hb
    rcases le_total (flowTime L t) (entryS0 L) with h | h
    · obtain ⟨gt, _, dt, bt, _⟩ := H.2 t htc hhalf h
      exact (scale_lower h1 htc bt hD ((div_le_iff₀ hD).mpr (by nlinarith))
        hc4' (by linarith [dt.trans hS])).2
    · obtain ⟨bt,dt⟩ := Auxiliary269.lambda_le_of_stopped h1 H htc h
        ((Auxiliary269.time_mono htβ (susceptibility_lt_top hb).ne).trans ht)
      exact (scale_lower h1 htc bt hD (hG.trans
        ((hm L (by omega) T H β hb hs ht).2.2 t htβ h).1) hc4' (by linarith [dt.trans hS])).2
  · intro t htβ h
    have htc := (ENNReal.coe_le_coe.mpr htβ).trans_lt hb
    have dt := (Auxiliary269.lambda_le_of_stopped h1 H htc h
        ((Auxiliary269.time_mono htβ (susceptibility_lt_top hb).ne).trans ht)).2.trans hS
    have hdt : d ≤ flowLambda L t := ((hm L (by omega) T H β hb hs ht).2.2 t htβ h).2.2.2
    have hp := hd.trans_le hdt
    have hq := one_div_le_one_div_of_le hd hdt
    have hw : 1 ≤ 1/flowLambda L t := by rw [le_div_iff₀ hp]; linarith
    have hl' := Real.log_le_log (one_div_pos.mpr hp) hq
    obtain ⟨hC',hlog⟩ := hr D hrr
    rw [Real.rpow_one] at hC'
    rw [Real.rpow_one, Real.norm_of_nonneg hD.le] at hlog
    change Real.log (1/flowLambda L t) ≤ Real.log D at hl'
    rw [Real.norm_eq_abs] at hlog
    have hn : 1 + 2 * Real.log (1/flowLambda L t) ≤ D := by
      linarith only [h100, hl', hlog, le_abs_self (Real.log D)]
    exact ⟨hp,dt,hq,hn,
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hw) hl' 4) hC.le) hC'⟩
  · have hp := flowS_pos h1 (by linarith) hsub
    have hv := (flowG_flowV_bounds h1 hb).2.2
    rw [xi6 hx]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ = (continuumC4 * flowV L β ^ 2) * D := by
        have hv0 := hv.1
        unfold D d flowLambda; field_simp
      _ ≤ (D * (1:ℝ)^2) * D := by gcongr; exact hv.1.le; exact hv.2
      _ = D^2 := by ring

theorem iterate {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {D C A Cb Kl Cop : ℝ} (S : Scale L β D C A)
    (H : EntryOperatorProfiles Cb A Kl Cop L)
    (step : ∀ t : ℝ≥0, t ≤ β → entryS0 L ≤ flowTime L t →
      ∃ s : ℝ≥0, s ≤ β ∧ entryS0 L / 2 ≤ flowTime L s ∧
        chiReal L s ≤ chiReal L t / 1000 ∧
        ∃ r : Kernel, mass2 r ≤ ofReal (D^11/chiReal L t) ∧
          ∀ v, twoPoint L t v ≤ 2 * twoPoint L s v + r v) :
    ∀ t : ℝ≥0, t ≤ β → entryS0 L / 2 ≤ flowTime L t →
      diag (twoPoint L t) ≤ ofReal (D^13 * chiReal L t) := by
  suffices aux : ∀ n : ℕ, ∀ t : ℝ≥0, t ≤ β → entryS0 L / 2 ≤ flowTime L t →
      chiReal L t ≤ n → diag (twoPoint L t) ≤ ofReal (D^13 * chiReal L t) by
    exact fun t ht he => aux _ t ht he (Nat.le_ceil _)
  intro n
  induction n with
  | zero =>
    intro t ht _ h
    have := Auxiliary214.chiReal_pos' ((ENNReal.coe_le_coe.mpr ht).trans_lt hb)
    simp only [Nat.cast_zero] at h; linarith
  | succ n ih =>
    intro t ht he hn
    have ht' := (ENNReal.coe_le_coe.mpr ht).trans_lt hb
    rcases le_total (flowTime L t) (entryS0 L) with h|h
    · have he' : entryS0 L / 32 ≤ flowTime L t := by
        linarith [show 0 ≤ entryS0 L from sq_nonneg _]
      exact entry_diag ht' S.big S.cap (S.lower t ht he)
        (H t ht' he' h).2.2.2.2.2.2.2
    obtain ⟨s,hs,hf,hy,r,hr,h⟩ := step t ht h
    have hs' := (ENNReal.coe_le_coe.mpr hs).trans_lt hb
    have hy1 := one_le_chiReal (L := L) (β := (s : ℝ)) (by simpa using hs')
    push_cast at hn
    exact diag_step S.big (Auxiliary214.chiReal_pos' ht') (Auxiliary214.chiReal_pos' hs') hy
      ((tsum_twoPoint _ _).trans (Auxiliary214.ofReal_chiReal ht').symm)
      ((tsum_twoPoint _ _).trans (Auxiliary214.ofReal_chiReal hs').symm) h hr (ih s hs hf (by linarith))

theorem empty (L : ℕ) (b : ℝ≥0) (v : X) :
    twoPointOff L b ∅ 0 v = twoPoint L b v := by
  have hcl (ω : Bond → Bool) : closeAt ∅ ω = ω := by ext; simp [closeAt]
  unfold twoPointOff
  simp_rw [clusterOff_of_notMem (Finset.notMem_empty (0:X)), hcl]
  rfl

abbrev Row := Finset X → Kernel
def traceRaw (L : ℕ) (β : ℝ≥0) (F : Row) :=
  volumeBiased L β (finLift fun A => (A.card : ℝ≥0∞)⁻¹ * mass2 (F A))
def spread (k : Kernel) (A : Finset X) (v : X) := ∑ a ∈ A, k (v-a)
def jump (L : ℕ) (i : X) := ofReal (interaction L i)

theorem tree_site {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Kernel) (v : X) :
    ∑' A : Finset X, percolationMeasure L β {ω | cluster ω 0 = (A : Set X)} *
      spread k A v ^ 2 ≤
    ∑' w, twoPoint L β w * cv (twoPoint L β) k (v-w) ^ 2 := by
  classical
  let G := fun A : Set X => (∑' a : A, k (v-a)) ^ 2
  let ev := fun a b : X => {ω : Bond → Bool | a ∈ cluster ω 0 ∧ b ∈ cluster ω 0}
  have hm (a b : X) : MeasurableSet (ev a b) :=
    (measurableSet_mem_cluster a).inter (measurableSet_mem_cluster b)
  have heq (ω : Bond → Bool) : G (cluster ω 0) =
      ∑' a, ∑' b, (ev a b).indicator (fun _ => k (v-a) * k (v-b)) ω := by
    rw [show G (cluster ω 0) = (∑' a, (cluster ω 0).indicator (fun a => k (v-a)) a)^2
      from congrArg (· ^ 2) (tsum_subtype _ (fun a => k (v-a)))]
    rw [sq, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    by_cases ha : a ∈ cluster ω 0 <;> simp [indicator, ev, ha]
  have he : ∀ A : Finset X, G A = spread k A v ^ 2 := fun A => by
    simp only [G, spread, tsum_fintype, ← Finset.sum_finset_coe (fun a => k (v-a)) A]
  simp_rw [← he]
  rw [← lintegral_comp_cluster_eq_tsum hb G]
  simp_rw [heq]
  rw [lintegral_tsum (fun a => (Measurable.tsum fun b =>
    measurable_const.indicator (hm a b)).aemeasurable)]
  have tr := (tree_graph_bounds L β ∅).2.1
  have hcl (ω : Bond → Bool) : closeAt ∅ ω = ω := by ext; simp [closeAt]
  simp only [hcl] at tr
  let t := twoPoint L β
  let g := fun (w a : X) => t (w-a) * k (v-a)
  have hf (w : X) : cv t k (v-w) = ∑' a, g w a := by
    rw [cv, ← (Equiv.subRight w).tsum_eq (fun i => t i * k (v-w-i))]
    refine tsum_congr fun a => ?_
    simp only [Equiv.subRight_apply, g, show v-w-(a-w) = v-a by abel]
    rw [← neg_sub, show ∀ i, t (-i) = t i from twoPoint_neg L β]
  calc
    _ ≤ ∑' a, ∑' b, ∑' w, t w * g w a * g w b := by
      refine tsum_le_tsum fun a => ?_
      rw [lintegral_tsum (fun b => (measurable_const.indicator (hm a b)).aemeasurable)]
      refine tsum_le_tsum fun b => ?_
      rw [lintegral_indicator_const (hm a b)]
      refine (mul_le_mul_right (tr 0 a b) _).trans_eq ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun w => ?_
      simp only [sub_zero, g, t]
      ring
    _ = _ := by
      have swap (a : X) : ∑' b, ∑' w, t w * g w a * g w b =
          ∑' w, ∑' b, t w * g w a * g w b := tsum_comm
      simp_rw [swap]
      rw [tsum_comm]
      refine tsum_congr fun w => ?_
      change _ = t w * cv t k (v-w) ^ 2
      rw [hf, sq]
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, mul_assoc]

theorem tree {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (k : Kernel) : traceRaw L β (spread k) ≤ mass2 (cv (twoPoint L β) k) := by
  let p := fun A : Finset X => percolationMeasure L β {ω | cluster ω 0 = (A : Set X)}
  let x := susceptibility L β
  have hxp : x ≠ 0 := by
    rw [show x = _ from (Auxiliary214.ofReal_chiReal hb).symm]
    exact (ENNReal.ofReal_pos.mpr (Auxiliary214.chiReal_pos' hb)).ne'
  have hxf : x ≠ ⊤ := (susceptibility_lt_top hb).ne
  apply (ENNReal.mul_le_mul_iff_right hxp hxf).mp
  rw [traceRaw, volumeBiased, ENNReal.mul_div_cancel hxp hxf,
    lintegral_comp_cluster_eq_tsum hb (fun A => (A.encard : ℝ≥0∞) *
      finLift (fun B => (B.card : ℝ≥0∞)⁻¹ * mass2 (spread k B)) A)]
  simp only [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  calc
    _ ≤ ∑' A, p A * mass2 (spread k A) := by
      refine tsum_le_tsum fun A => ?_
      apply mul_le_mul_right
      rw [← mul_assoc]
      by_cases h : (A.card : ℝ≥0∞) = 0
      · simp [h]
      rw [ENNReal.mul_inv_cancel h (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ ∑' v, ∑' w, twoPoint L β w * cv (twoPoint L β) k (v-w)^2 := by
      simp only [mass2, ← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      exact tsum_le_tsum (tree_site hb k)
    _ = _ := by
      rw [tsum_comm]
      change _ = susceptibility L β * _
      rw [← tsum_twoPoint, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun w => ?_
      rw [ENNReal.tsum_mul_left]
      exact congrArg _ ((Equiv.subRight w).tsum_eq (fun i => cv (twoPoint L β) k i ^ 2))

theorem early {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (b : ℝ≥0) :
    traceRaw L β (spread (cv (jump L) (twoPoint L b))) ^ 2 ≤
      diag (twoPoint L β) * diag (twoPoint L b) := by
  have hj : ∑' i, jump L i = 1 := by
    unfold jump
    rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]
  refine (ENNReal.pow_le_pow_left (tree hb _)).trans ?_
  rw [← cv_assoc, cv_comm (twoPoint L β), cv_assoc]
  have hy := young (jump L) (cv (twoPoint L β) (twoPoint L b))
  rw [hj, one_pow, one_mul] at hy
  exact (ENNReal.pow_le_pow_left hy).trans (mixed (twoPoint_neg L β) (twoPoint_neg L b))

def coeff (L : ℕ) (β : ℝ≥0) := corrLength L β ^ 6 /
  (flowG L β ^ 2 * chiReal L β ^ 2 * zetaReal L β)
def tr (L : ℕ) (β : ℝ≥0) (F : Row) := ofReal (coeff L β) * traceRaw L β F

theorem early_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {C A : ℝ} (S : Scale L β (1/flowLambda L β) C A)
    {b : ℝ≥0} (hy : chiReal L b = flowLambda L β ^ (48:ℝ) * chiReal L β)
    (hq : ∀ t ∈ ({β,b} : Set ℝ≥0), diag (twoPoint L t) ≤
      ofReal ((1/flowLambda L β)^13 * chiReal L t)) :
    tr L β (spread (cv (jump L) (twoPoint L b))) ≤ 1 := by
  let D := 1 / flowLambda L β
  let x := chiReal L β
  have hx : 0 < x := Auxiliary214.chiReal_pos' hb
  have hD : 1000 ≤ D := S.big
  have hd : 0 < D := by linarith
  have hy' : chiReal L b = x/D^48 := by
    rw [hy, Real.rpow_ofNat]
    unfold D x
    simp [div_eq_mul_inv, mul_comm]
  have hp : coeff L β ≤ D^6/x := by
    have hz := Auxiliary214.zetaReal_pos' hb
    have hG := (flowG_flowV_bounds hL hb).1
    have hv : x^2 / D^2 ≤ zetaReal L β := by
      have h := S.v
      rw [flowV, le_div_iff₀ (by positivity)] at h
      simpa [D, x, one_div, div_eq_inv_mul] using h
    have hg : 1/D ≤ flowG L β := le_trans (by gcongr; norm_num : 1/D ≤ 2/D) S.g
    rw [coeff, div_le_iff₀ (by positivity)]
    refine S.upper.trans ?_
    calc
      _ = D^6/x * ((1/D)^2 * x^2 * (x^2/D^2)) := by change D^2*x^3 = _; field_simp
      _ ≤ _ := by gcongr
  have hraw : traceRaw L β (spread (cv (jump L) (twoPoint L b))) ≤ ofReal (x/D^6) := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
    rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
    refine (early hL hb b).trans ((mul_le_mul' (hq β (by simp)) (hq b (by simp))).trans ?_)
    change ofReal (D^13*x) * ofReal (D^13 * chiReal L b) ≤ _
    rw [← ENNReal.ofReal_mul (by positivity), hy']
    apply ENNReal.ofReal_le_ofReal
    field_simp
    exact one_le_pow₀ (by linarith)
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hp) hraw).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), show D^6/x * (x/D^6) = 1 by field_simp,
    ENNReal.ofReal_one]

theorem tr_sum {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Row) (B : ℕ → Row) (s : Finset ℕ)
    (h : ∀ A v, F A v ≤ 2 * G A v + ∑ i ∈ s, B i A v) :
    tr L β F ≤ 2 * (2^2 * tr L β G + s.card * ∑ i ∈ s, tr L β (B i)) := by
  have hp (A : Finset X) : mass2 (F A) ≤
      2 * (2^2 * mass2 (G A) + s.card * ∑ i ∈ s, mass2 (B i A)) := by
    refine (mass_mono (g := (fun v => 2 * G A v) + fun v => ∑ i ∈ s, B i A v)
      (h A)).trans ((mass_add _ _).trans ?_)
    rw [mass_mul]
    refine mul_le_mul_right (add_le_add le_rfl ?_) _
    unfold mass2
    rw [sum_tsum s (fun i v => B i A v ^ 2), ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun v => sum_sq s (fun i => B i A v)
  let w (A : Finset X) := ofReal (coeff L β) * (Auxiliary214.wt L β A * (A.card : ℝ≥0∞)⁻¹)
  have eq (U : Row) : tr L β U = ∑' A, w A * mass2 (U A) := by
    rw [tr, traceRaw, Auxiliary214.volumeBiased_eq_tsum hb, ← ENNReal.tsum_mul_left]
    simp only [finLift_coe, w, mul_assoc]
  simp_rw [eq]
  rw [sum_tsum s (fun i A => w A * mass2 (B i A)), ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => (mul_le_mul_right (hp A) _).trans_eq ?_
  rw [← Finset.mul_sum]
  ring

end
end Auxiliary352
end Z6
