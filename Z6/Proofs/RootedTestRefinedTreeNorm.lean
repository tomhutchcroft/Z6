module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import Z6.Assembly.PhiBounds
import Z6.Concentration.FourierTree
import Z6.Proofs.RootedTestRefinedTreeNormAux
import Z6.Proofs.RefinedBranchDiagramThreePointFactors
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Proofs.EarlierClusterAttachmentException
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Monomial

/-!
# Refined rooted tested tree norm

The three-point multiplier contributes one gain per retained branch. Removing the free leaf leaves
the branches that enter the supplied Fourier estimate along the path to the root.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

universe u
namespace Z6
namespace Auxiliary344
private theorem eval_merge_density (Q : C(Torus × Torus, ℂ)) (a b : C(Torus, ℂ)) (z : Site) :
    eval (merge Q (.inr a) (.inr b)) z =
      ∫ k : Torus, ∫ l : Torus, Q (k, l) * (a k * char z k) * (b l * char z l) := by
  simp only [merge, eval, ContinuousMap.coe_mk]
  have c : Continuous (fun p : Torus × Torus =>
      Q (p.2, p.1 - p.2) * a p.2 * b (p.1 - p.2) * char z p.1) := by
    have hz := continuous_char z
    fun_prop
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap (f := fun k l : Torus => Q (l, k - l) * a l * b (k - l) * char z k)
    (compact_integrable c)]
  apply integral_congr_ae
  filter_upwards with k
  have h := integral_add_left_eq_self (μ := (volume : Measure Torus))
    (fun l : Torus => Q (k, l) * (a k * char z k) * (b l * char z l)) (-k)
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  simp only [← sub_eq_neg_add]
  rw [show char z l = char z k * char z (l - k) by
    rw [← char_add_freq, add_comm k, sub_add_cancel]]
  ring
private theorem swap_series_integral {ι X : Type*} [Countable ι] [TopologicalSpace X] [CompactSpace X]
    [MeasureSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {W : ι → ℝ≥0∞} (hW : ∑' p, W p ≠ ⊤) {F : ι → X → ℂ} (hF : ∀ p, Continuous (F p))
    {g : X → ℂ} (hg : Continuous g) (hbound : ∀ p x, ‖F p x‖ ≤ (W p).toReal * ‖g x‖) :
    (∫ x, (∑' p, F p x) ∂μ) = ∑' p, ∫ x, F p x ∂μ := by
  symm
  refine integral_tsum_of_summable_integral_norm (fun p => compact_integrable (μ := μ) (hF p)) ?_
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    (Summable.mul_right (∫ x, ‖g x‖ ∂μ) (ENNReal.summable_toReal hW))
  intro p
  rw [← integral_const_mul]
  exact integral_mono ((compact_integrable (μ := μ) (hF p)).norm)
    (((compact_integrable (μ := μ) hg).norm).const_mul _) (hbound p)
private theorem eval_bounded (a : Spectrum ℂ) : ∃ M ≥ (0 : ℝ), ∀ z, ‖eval a z‖ ≤ M := by
  cases a with
  | inl a => exact ⟨‖a‖, norm_nonneg _, fun _ => le_rfl⟩
  | inr a =>
    refine ⟨∫ k, ‖a k‖, integral_nonneg fun _ => norm_nonneg _, fun z => ?_⟩
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
      (Eventually.of_forall fun k => by simp [norm_char]))

private theorem eval_merge_symbol {ι : Type*} [Countable ι] {W : ι → ℝ≥0∞} (hW : ∑' p, W p ≠ ⊤)
    (x y : ι → Site) (a b : Spectrum ℂ) (z : Site) :
    eval (merge (symbol W x y hW) a b) z =
      ∑' p, ((W p).toReal : ℂ) * (eval a (z + x p) * eval b (z + y p)) := by
  cases a with
  | inl a =>
    cases b with
    | inl b => simp [merge, eval, symbol, char, mFourier, mul_assoc, tsum_mul_right]
    | inr b =>
      simp only [merge, eval, symbol, ContinuousMap.coe_mk]
      have hc0 (p : ι) : char (x p) 0 = 1 := by simp [char, mFourier]
      simp_rw [hc0, mul_one, ← tsum_mul_right]
      rw [swap_series_integral hW (g := fun k => a * b k)]
      · refine tsum_congr fun p => ?_
        rw [← mul_assoc, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun k => ?_)
        simp only [char_add_site]
        ring
      · intro p
        exact (((continuous_char (y p)).const_mul _ |>.mul_const a).mul b.continuous).mul
          (continuous_char _)
      · exact b.continuous.const_mul _
      · intro p k
        simp [norm_char, mul_assoc]
  | inr a =>
    cases b with
    | inl b =>
      simp only [merge, eval, symbol, ContinuousMap.coe_mk]
      have hc0 (p : ι) : char (y p) 0 = 1 := by simp [char, mFourier]
      simp_rw [hc0, mul_one, ← tsum_mul_right]
      rw [swap_series_integral hW (g := fun k => a k * b)]
      · refine tsum_congr fun p => ?_
        rw [mul_comm (∫ k, _), ← mul_assoc, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun k => ?_)
        simp only [char_add_site]
        ring
      · intro p
        exact ((((continuous_char (x p)).const_mul _).mul a.continuous).mul_const b).mul
          (continuous_char _)
      · exact a.continuous.mul_const b
      · intro p k
        simp [norm_char, mul_assoc]
    | inr b =>
      rw [eval_merge_density]
      simp only [symbol, ContinuousMap.coe_mk, eval]
      let F (p : ι) (kl : Torus × Torus) :=
        ((W p).toReal : ℂ) * ((a kl.1 * char (z + x p) kl.1) * (b kl.2 * char (z + y p) kl.2))
      have hcont (p : ι) : Continuous (F p) := by
        dsimp only [F]
        exact ((((a.continuous.mul (continuous_char _)).comp continuous_fst).mul
          ((b.continuous.mul (continuous_char _)).comp continuous_snd)).const_mul _)
      have hEq (k l : Torus) :
          (∑' p, ((W p).toReal : ℂ) * char (x p) k * char (y p) l) *
            (a k * char z k) * (b l * char z l) = ∑' p, F p (k, l) := by
        rw [← tsum_mul_right, ← tsum_mul_right]
        refine tsum_congr fun p => ?_
        simp only [F, char_add_site]
        ring
      simp_rw [hEq]
      rw [← integral_prod (fun kl : Torus × Torus => ∑' p, F p kl)]
      · have hswap := swap_series_integral (μ := (volume : Measure Torus).prod volume) hW hcont (g := fun kl => a kl.1 * b kl.2)
          (a.continuous.comp continuous_fst |>.mul (b.continuous.comp continuous_snd)) (by
            intro p kl; simp [F, norm_char, mul_assoc])
        rw [hswap]
        refine tsum_congr fun p => ?_
        have he : F p = fun kl => ((W p).toReal : ℂ) *
            ((a kl.1 * char (z + x p) kl.1) * (b kl.2 * char (z + y p) kl.2)) := rfl
        rw [he, integral_const_mul, integral_prod_mul
          (fun k => a k * char (z + x p) k) (fun k => b k * char (z + y p) k)]
      · have h : Continuous (fun kl : Torus × Torus => symbol W x y hW kl *
            (a kl.1 * char z kl.1) * (b kl.2 * char z kl.2)) :=
          ((symbol W x y hW).continuous.mul ((a.continuous.mul (continuous_char _)).comp continuous_fst)).mul
            ((b.continuous.mul (continuous_char _)).comp continuous_snd)
        exact compact_integrable (h.congr fun ⟨k, l⟩ => hEq k l)
private theorem eval_kernel {ι : Type*} [Countable ι] {W : ι → ℝ≥0∞} (hW : ∑' p, W p ≠ ⊤)
    (x y : ι → Site) (a b : Spectrum ℂ) {f g : Site → ℝ≥0∞}
    (ha : ∀ z, f z ≠ ⊤ ∧ eval a z = ((f z).toReal : ℂ))
    (hb : ∀ z, g z ≠ ⊤ ∧ eval b z = ((g z).toReal : ℂ)) (z : Site) :
    let v := ∑' p, W p * (f (z + x p) * g (z + y p))
    v ≠ ⊤ ∧ eval (merge (symbol W x y hW) a b) z = (v.toReal : ℂ) := by
  obtain ⟨A, hA, hAb⟩ := eval_bounded a
  obtain ⟨B, hB, hBb⟩ := eval_bounded b
  have hm (p : ι) : f (z + x p) ≤ ENNReal.ofReal A ∧ g (z + y p) ≤ ENNReal.ofReal B := by
    constructor
    · rw [← ENNReal.ofReal_toReal (ha _).1]
      apply ENNReal.ofReal_le_ofReal
      simpa [ (ha _).2, Real.norm_of_nonneg ENNReal.toReal_nonneg] using hAb (z + x p)
    · rw [← ENNReal.ofReal_toReal (hb _).1]
      apply ENNReal.ofReal_le_ofReal
      simpa [ (hb _).2, Real.norm_of_nonneg ENNReal.toReal_nonneg] using hBb (z + y p)
  refine ⟨?_, ?_⟩
  · apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hW
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    rw [← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun p => mul_le_mul' le_rfl (mul_le_mul' (hm p).1 (hm p).2)
  · rw [eval_merge_symbol hW, ENNReal.tsum_toReal_eq, Complex.ofReal_tsum]
    · exact tsum_congr fun p => by simp [(ha _).2, (hb _).2, ENNReal.toReal_mul]
    · intro p
      exact ENNReal.mul_ne_top (ne_top_of_tsum_ne_top hW _) (ENNReal.mul_ne_top (ha _).1 (hb _).1)
private theorem eval_extend {τ : Site → ℝ≥0∞} (hτ : ∑' p, τ p ≠ ⊤)
    (a : Spectrum ℂ) {f : Site → ℝ≥0∞}
    (ha : ∀ z, f z ≠ ⊤ ∧ eval a z = ((f z).toReal : ℂ)) (z : Site) :
    extend τ f z ≠ ⊤ ∧ eval (multiplier (edgeSymbol τ hτ) a) z = ((extend τ f z).toReal : ℂ) := by
  have h := eval_kernel hτ id (fun _ => 0) a (.inl 1) ha
    (g := fun _ => 1) (fun _ => by simp [eval]) z
  have he : merge (symbol τ id (fun _ => 0) hτ) a (.inl 1) =
      multiplier (edgeSymbol τ hτ) a := by
    cases a <;> simp [merge, multiplier, edgeSymbol]; rfl
  simpa only [he, id_eq, mul_one, extend] using h
private theorem eval_product (a b : Spectrum ℂ) {f g : Site → ℝ≥0∞}
    (ha : ∀ z, f z ≠ ⊤ ∧ eval a z = ((f z).toReal : ℂ))
    (hb : ∀ z, g z ≠ ⊤ ∧ eval b z = ((g z).toReal : ℂ)) (z : Site) :
    f z * g z ≠ ⊤ ∧ eval (merge 1 a b) z = (((f z * g z).toReal : ℝ) : ℂ) := by
  have hW : ∑' _ : PUnit.{1}, (1 : ℝ≥0∞) ≠ ⊤ := by simp
  have he : symbol (fun _ : PUnit.{1} => (1 : ℝ≥0∞)) (fun _ => 0) (fun _ => 0) hW = 1 := by
    ext; simp [symbol, char_zero_site]
  simpa [he, tsum_fintype] using
    eval_kernel hW (fun _ => 0) (fun _ => 0) a b ha hb z
private noncomputable def spectral {ι : Type*} (A : C(Torus, ℂ)) (Q : C(Torus × Torus, ℂ))
    (G : ι → Spectrum ℂ) : FreeMagma ι → Phase → Spectrum ℂ
  | .of i, .tail => G i
  | .of i, .ordinary => multiplier A (G i)
  | .of i, .retained => multiplier A (G i)
  | .mul l r, .tail => merge 1 (spectral A Q G l .retained) (spectral A Q G r .retained)
  | .mul l r, .ordinary => multiplier A (merge 1 (spectral A Q G l .retained) (spectral A Q G r .retained))
  | .mul l r, .retained => merge Q (spectral A Q G l .tail) (spectral A Q G r .tail)
private theorem spectral_eval {ι : Type*} {τ : Site → ℝ≥0∞} (hτ : ∑' p, τ p ≠ ⊤)
    {W : Site × Site → ℝ≥0∞} (hW : ∑' p, W p ≠ ⊤) {G : ι → Spectrum ℂ}
    {g : ι → Site → ℝ≥0∞} (hg : ∀ i z, g i z ≠ ⊤ ∧ eval (G i) z = ((g i z).toReal : ℂ))
    (t : FreeMagma ι) (b : Phase) (z : Site) :
    diagram τ W g t b z ≠ ⊤ ∧
      eval (spectral (edgeSymbol τ hτ) (symbol W Prod.fst Prod.snd hW) G t b) z =
        ((diagram τ W g t b z).toReal : ℂ) := by
  induction t generalizing b z with
  | ih1 i =>
    cases b
    · exact hg i z
    · exact eval_extend hτ _ (hg i) z
    · exact eval_extend hτ _ (hg i) z
  | ih2 l r hl hr =>
    have hp x := eval_product _ _ (hl .retained) (hr .retained) x
    cases b
    · exact hp z
    · exact eval_extend hτ _ hp z
    · exact eval_kernel hW Prod.fst Prod.snd _ _ (hl .tail) (hr .tail) z
private theorem mult_band {𝕜 : Type*} [RCLike 𝕜] {ξ r : ℝ} (Q : C(Torus, 𝕜))
    {a : Spectrum 𝕜} (ha : Band ξ r a) : Band ξ r (multiplier Q a) := by
  cases a <;> simp [Band, multiplier] at ha ⊢
  intro k hk
  exact Or.inr (ha k hk)
private theorem merge_band {𝕜 : Type*} [RCLike 𝕜] {ξ r s : ℝ}
    (hξ : 0 ≤ ξ) (hr : 0 ≤ r) (hs : 0 ≤ s) (Q : C(Torus × Torus, 𝕜))
    {a b : Spectrum 𝕜} (ha : Band ξ r a) (hb : Band ξ s b) :
    Band ξ (r + s) (merge Q a b) := by
  cases a <;> cases b <;> simp only [merge, Band, ContinuousMap.coe_mk] at ha hb ⊢
  · intro k hk
    rw [hb k (by linarith), mul_zero]
  · intro k hk
    rw [ha k (by linarith), mul_zero, zero_mul]
  · intro k hk
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun l => ?_
    dsimp only
    have h := radius_add hξ l (k - l)
    rw [add_comm l, sub_add_cancel] at h
    by_cases hl : r < radius ξ l
    · rw [ha _ hl, mul_zero, zero_mul]; rfl
    · rw [hb _ (by linarith [le_of_not_gt hl]), mul_zero]; rfl
private theorem mult_major {ξ r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    {a : Spectrum ℂ} {A : Spectrum ℝ} (ha : Major s a A) (hf : Band ξ r a)
    (Q : C(Torus, ℂ)) (P : C(Torus, ℝ)) (hP : ∀ k, 0 ≤ P k)
    (hQ : ∀ k, radius ξ k ≤ r → ‖Q k‖ ≤ P k) :
    Major s (multiplier Q a) (multiplier P A) := by
  cases a <;> cases A <;> simp only [Major, multiplier, Band, ContinuousMap.mul_apply] at ha hf ⊢
  · exact ⟨mul_nonneg (hP _) ha.1, by
      rw [norm_mul]
      simpa only [mul_left_comm] using mul_le_mul (hQ 0 (by simpa [radius_zero])) ha.2
        (norm_nonneg _) (hP _)⟩
  · refine ⟨fun k => mul_nonneg (hP k) (ha.1 k), fun k => ?_⟩
    by_cases hk : radius ξ k ≤ r
    · rw [norm_mul]
      simpa only [mul_left_comm] using mul_le_mul (hQ _ hk) (ha.2 k) (norm_nonneg _) (hP k)
    · rw [hf k (lt_of_not_ge hk), mul_zero, norm_zero]
      exact mul_nonneg hs (mul_nonneg (hP k) (ha.1 k))

private theorem merge_major {ξ r t s v c : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hc : 0 ≤ c) {a b : Spectrum ℂ} {A B : Spectrum ℝ}
    (ha : Major s a A) (hb : Major v b B) (hfa : Band ξ r a) (hfb : Band ξ t b)
    (Q : C(Torus × Torus, ℂ)) (P : C(Torus × Torus, ℝ)) (hP : ∀ k, 0 ≤ P k)
    (hQ : ∀ k l, radius ξ k ≤ r → radius ξ l ≤ t → ‖Q (k, l)‖ ≤ c * P (k, l)) :
    Major (c * s * v) (merge Q a b) (merge P A B) := by
  have h0r : radius ξ 0 ≤ r := by simpa only [radius_zero] using hr
  have h0t : radius ξ 0 ≤ t := by simpa only [radius_zero] using ht
  have point (k l : Torus) (a b : ℂ) (A B : ℝ)
      (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ‖a‖ ≤ s * A) (hb : ‖b‖ ≤ v * B)
      (hka : r < radius ξ k → a = 0) (hlb : t < radius ξ l → b = 0) :
      ‖Q (k, l) * a * b‖ ≤ (c * s * v) * (P (k, l) * A * B) := by
    have hp := hP (k, l)
    by_cases hk : radius ξ k ≤ r
    · by_cases hl : radius ξ l ≤ t
      · rw [norm_mul, norm_mul]
        calc
          _ ≤ (c * P (k, l) * (s * A)) * (v * B) :=
            mul_le_mul (mul_le_mul (hQ k l hk hl) ha (norm_nonneg _) (mul_nonneg hc hp))
              hb (norm_nonneg _) (mul_nonneg (mul_nonneg hc hp) (mul_nonneg hs hA))
          _ = _ := by ring
      · rw [hlb (lt_of_not_ge hl), mul_zero, norm_zero]; positivity
    · rw [hka (lt_of_not_ge hk), mul_zero, zero_mul, norm_zero]; positivity
  cases a <;> cases A <;> cases b <;> cases B <;>
    simp only [Major, merge, Band, ContinuousMap.coe_mk] at ha hb hfa hfb ⊢
  · exact ⟨mul_nonneg (mul_nonneg (hP _) ha.1) hb.1, point 0 0 _ _ _ _ ha.1 hb.1 ha.2 hb.2
      (fun h => (not_lt_of_ge h0r h).elim) (fun h => (not_lt_of_ge h0t h).elim)⟩
  · exact ⟨fun k => mul_nonneg (mul_nonneg (hP _) ha.1) (hb.1 k), fun k => point 0 k _ _ _ _ ha.1 (hb.1 _) ha.2 (hb.2 _)
      (fun h => (not_lt_of_ge h0r h).elim) (hfb _)⟩
  · exact ⟨fun k => mul_nonneg (mul_nonneg (hP _) (ha.1 k)) hb.1, fun k => point k 0 _ _ _ _ (ha.1 _) hb.1 (ha.2 _) hb.2
      (hfa _) (fun h => (not_lt_of_ge h0t h).elim)⟩
  · refine ⟨fun k => integral_nonneg fun l => mul_nonneg (mul_nonneg (hP _) (ha.1 l)) (hb.1 _), fun k => ?_⟩
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (compact_integrable (by fun_prop)) (Eventually.of_forall fun l => ?_)
    exact point l (k - l) _ _ _ _ (ha.1 _) (hb.1 _) (ha.2 _) (hb.2 _) (hfa _) (hfb _)
private noncomputable def majorant {ι : Type*} (E : C(Torus, ℝ)) (F : ι → Spectrum ℝ) :
    FreeMagma ι → Spectrum ℝ
  | .of i => F i
  | .mul l r => merge 1 (multiplier E (majorant E F l)) (multiplier E (majorant E F r))
private noncomputable def phaseMajor {ι : Type*} (E : C(Torus, ℝ)) (F : ι → Spectrum ℝ)
    (t : FreeMagma ι) : Phase → Spectrum ℝ
  | .tail => majorant E F t
  | .ordinary => multiplier E (majorant E F t)
  | .retained => multiplier E (majorant E F t)
private theorem triple_major_eq (E : C(Torus, ℝ)) (A B : Spectrum ℝ) :
    merge ⟨fun kl => E (kl.1 + kl.2) * E kl.1 * E kl.2, by fun_prop⟩ A B =
      multiplier E (merge 1 (multiplier E A) (multiplier E B)) := by
  cases A <;> cases B <;> simp only [merge, multiplier, ContinuousMap.coe_mk,
    ContinuousMap.one_apply, ContinuousMap.mul_apply, zero_add, add_zero, one_mul]
  · congr 1; ring
  · congr 1; ext k; simp; ring
  · congr 1; ext k; simp; ring
  · congr 1; ext k
    simp only [ContinuousMap.mul_apply, ContinuousMap.coe_mk, add_sub_cancel]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun l => by ring)

private theorem spectral_bound {ι : Type*} {ξ R gain : ℝ} {n : ℕ}
    (hξ : 0 ≤ ξ) (hR : 0 ≤ R) (hg : 0 ≤ gain) (test : ι → Bool)
    (E : C(Torus, ℝ)) (hE : ∀ k, 0 ≤ E k)
    (A : C(Torus, ℂ)) (Q : C(Torus × Torus, ℂ))
    (hA : ∀ k, radius ξ k ≤ (n : ℝ) * R → ‖A k‖ ≤ E k)
    (hQ : ∀ k l, radius ξ k ≤ (n : ℝ) * R → radius ξ l ≤ (n : ℝ) * R →
      radius ξ (k + l) ≤ (n : ℝ) * R → ‖Q (k, l)‖ ≤ gain * (E (k + l) * E k * E l))
    (G : ι → Spectrum ℂ) (F : ι → Spectrum ℝ)
    (hG : ∀ i, Band ξ ((if test i then 1 else 0) * R) (G i) ∧ Major 1 (G i) (F i))
    (t : FreeMagma ι) (ht : testedCount test t ≤ n) (b : Phase) :
    Band ξ (testedCount test t * R) (spectral A Q G t b) ∧
      Major (gain ^ retainedCount t b) (spectral A Q G t b) (phaseMajor E F t b) := by
  induction t generalizing b with
  | ih1 i =>
    have hh : ∀ k, radius ξ k ≤ testedCount test (.of i) * R → ‖A k‖ ≤ E k :=
      fun k hk => hA k (hk.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ht) hR))
    have hn₀ : (0 : ℝ) ≤ (testedCount test (.of i) : ℝ) * R := by positivity
    have hb : Band ξ (testedCount test (.of i) * R) (G i) := by simpa [testedCount] using (hG i).1
    cases b
    · exact ⟨hb, by simpa [retainedCount, spectral, phaseMajor, majorant] using (hG i).2⟩
    · exact ⟨mult_band A hb, by
        simpa [retainedCount, spectral, phaseMajor, majorant] using mult_major hn₀ zero_le_one (hG i).2 hb A E hE hh⟩
    · exact ⟨mult_band A hb, by
        simpa [retainedCount, spectral, phaseMajor, majorant] using mult_major hn₀ zero_le_one (hG i).2 hb A E hE hh⟩
  | ih2 l r hl hr =>
    let ru : ℝ := testedCount test l * R
    let rv : ℝ := testedCount test r * R
    have hu : 0 ≤ ru := by dsimp [ru]; positivity
    have hv : 0 ≤ rv := by dsimp [rv]; positivity
    have hrt : ru + rv = testedCount test (.mul l r) * R := by
      simp only [ru, rv, testedCount, Nat.cast_add, add_mul]
    have hN : ru + rv ≤ n * R := hrt.le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ht) hR)
    have hl₀ : testedCount test l ≤ n := le_trans (Nat.le_add_right ..) ht
    have hr₀ : testedCount test r ≤ n := le_trans (Nat.le_add_left ..) ht
    have hL := hl hl₀ .retained
    have hR' := hr hr₀ .retained
    have hband := merge_band hξ hu hv 1 hL.1 hR'.1
    have hmaj := merge_major hu hv (pow_nonneg hg _) (pow_nonneg hg _) zero_le_one
      hL.2 hR'.2 hL.1 hR'.1 1 1 (by simp) (by simp)
    rw [one_mul, ← pow_add] at hmaj
    cases b
    · exact ⟨hrt ▸ hband, hmaj⟩
    · exact ⟨hrt ▸ mult_band A hband, mult_major (add_nonneg hu hv) (pow_nonneg hg _)
        hmaj hband A E hE (fun k hk => hA k (hk.trans hN))⟩
    · have hLt := hl hl₀ .tail
      have hRt := hr hr₀ .tail
      have hM := merge_major hu hv (pow_nonneg hg _) (pow_nonneg hg _) hg
        hLt.2 hRt.2 hLt.1 hRt.1 Q
        ⟨fun kl => E (kl.1 + kl.2) * E kl.1 * E kl.2, by fun_prop⟩
        (fun kl => mul_nonneg (mul_nonneg (hE _) (hE _)) (hE _)) (fun k l hk hl => hQ k l
          (hk.trans (le_add_of_nonneg_right hv |>.trans hN))
          (hl.trans (le_add_of_nonneg_left hu |>.trans hN))
          ((radius_add hξ k l).trans ((add_le_add hk hl).trans hN)))
      rw [triple_major_eq, show gain * gain ^ retainedCount l .tail * gain ^ retainedCount r .tail =
        gain ^ (1 + retainedCount l .tail + retainedCount r .tail) by simp only [pow_add, pow_one]]
        at hM
      exact ⟨hrt ▸ merge_band hξ hu hv Q hLt.1 hRt.1, hM⟩
private noncomputable def branchC (E F : C(Torus, ℝ)) (t : FreeMagma PUnit.{u+1}) : C(Torus, ℝ) :=
  ⟨branchTransform E (fun _ => F) t, by
    induction t with
    | ih1 => exact (E * F).continuous
    | ih2 l r hl hr =>
      rw [Auxiliary25.branchTransform_mul]
      exact E.continuous.mul ((convC ⟨_, hl⟩ ⟨_, hr⟩).continuous)⟩
private noncomputable def spineStep (E F : C(Torus, ℝ)) (A : Spectrum ℝ) (t : FreeMagma PUnit.{u+1}) :
    Spectrum ℝ := multiplier E (merge 1 A (.inr (branchC E F t)))
private noncomputable def spine (E F : C(Torus, ℝ)) (xs : List (FreeMagma PUnit.{u+1})) : Spectrum ℝ :=
  xs.foldl (spineStep E F) (.inl (E 0))
private theorem spine_density (E F : C(Torus, ℝ)) (x : FreeMagma PUnit.{u+1})
    (xs : List (FreeMagma PUnit.{u+1})) :
    ∃ p : C(Torus, ℝ), spine E F (x :: xs) = .inr p ∧
      (p : Torus → ℝ) = xs.foldl
        (fun p x => E * convolution p (branchTransform E (fun _ => F) x)
          (ContinuousLinearMap.mul ℝ ℝ) volume)
        (fun k => E 0 * E k * branchTransform E (fun _ => F) x k) := by
  have h (p : C(Torus, ℝ)) : ∃ q : C(Torus, ℝ),
      xs.foldl (spineStep E F) (.inr p) = .inr q ∧
      (q : Torus → ℝ) = xs.foldl (fun p x => E * convolution p (branchC E F x)
        (ContinuousLinearMap.mul ℝ ℝ) volume) p := by
    induction xs generalizing p with
    | nil => exact ⟨p, rfl, rfl⟩
    | cons y ys ih =>
      simp only [List.foldl_cons, spineStep, merge_density, multiplier]
      exact ih (E * convC p (branchC E F y))
  let p : C(Torus, ℝ) := ⟨fun k => E 0 * E k * branchC E F x k, by fun_prop⟩
  have hp : spineStep E F (.inl (E 0)) x = .inr p := by
    simp only [spineStep, merge, multiplier, ContinuousMap.one_apply, one_mul, Sum.inr.injEq]
    ext k
    simp [p, mul_comm, mul_left_comm]
  obtain ⟨q, hq, hval⟩ := h p
  exact ⟨q, by simpa only [spine, List.foldl_cons, hp] using hq, hval⟩

private theorem majorant_shape {ι : Type*} (test : ι → Bool) (E F : C(Torus, ℝ))
    (t : FreeMagma ι) (ht : t.length ≤ testedCount test t + 1) :
    let P := multiplier E (majorant E (fun i => if test i then .inr F else .inl 1) t)
    (t.length = testedCount test t ∧
      ∃ v : FreeMagma PUnit.{u+1}, v.length = testedCount test t ∧ P = .inr (branchC E F v)) ∨
    (t.length = testedCount test t + 1 ∧
      ∃ xs : List (FreeMagma PUnit.{u+1}), (xs.map FreeMagma.length).sum = testedCount test t ∧
        P = spine E F xs) := by
  induction t with
  | ih1 i =>
    cases h : test i
    · exact Or.inr ⟨by simp [testedCount, h, FreeMagma.length], [], by simp [testedCount, h],
        by simp [majorant, h, multiplier, spine]⟩
    · exact Or.inl ⟨by simp [testedCount, h, FreeMagma.length], .of PUnit.unit,
        by simp [testedCount, h, FreeMagma.length], by simp [majorant, h, multiplier, branchC]; rfl⟩
  | ih2 l r hl hr =>
    have hbound (t : FreeMagma ι) : testedCount test t ≤ t.length := by
      induction t with
      | ih1 i => cases h : test i <;> simp [testedCount, FreeMagma.length, h]
      | ih2 a b ha hb => exact Nat.add_le_add ha hb
    have hlen : l.length + r.length ≤ testedCount test l + testedCount test r + 1 := ht
    have hbl := hbound l
    have hbr := hbound r
    have hl' := hl (by omega)
    have hr' := hr (by omega)
    dsimp only at hl' hr' ⊢
    rw [← FreeMagma.mul_eq]
    simp only [majorant, FreeMagma.length, testedCount]
    rcases hl' with ⟨hl', a, ha, ea⟩ | ⟨hl', a, ha, ea⟩ <;>
      rcases hr' with ⟨hr', b, hb, eb⟩ | ⟨hr', b, hb, eb⟩ <;> rw [ea, eb]
    · exact Or.inl ⟨by omega, .mul a b, by simp [FreeMagma.length, ha, hb],
        by rw [merge_density]; rfl⟩
    · refine Or.inr ⟨by omega, b ++ [a], by simp [ha, hb, add_comm], ?_⟩
      rw [merge_comm]
      simp [spine, List.foldl_append, spineStep]
    · refine Or.inr ⟨by omega, a ++ [b], by simp [ha, hb], ?_⟩
      simp [spine, List.foldl_append, spineStep]
    · omega

end Auxiliary344

set_option linter.unusedVariables false in
/-- The spatial kernel is summable so its Fourier series represents its transform. -/
theorem rooted_test_refined_tree_norm_of_inputs
    (h_rooted_moment_tree_bound : ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (g : (Fin 6 → ℤ) → ℝ≥0∞) (n : ℕ),
      ∫⁻ p, (∑' v : p.1, g ((v : Fin 6 → ℤ) - p.2)) ^ n ∂rootedLaw L β ≤
        (susceptibility L β)⁻¹ *
          ∑' (x : Fin 6 → ℤ) (v : Fin n → Fin 6 → ℤ), (∏ i, g (v i)) *
            ∑' H : ↥(binaryHierarchies (n + 1)),
              ∑' zH : {zH : ↥H.1 → Fin 6 → ℤ //
                  ∀ i, zH ⟨{i}, TreeGraph.sing_mem H i⟩ = (Fin.cons x v : Fin (n + 1) → Fin 6 → ℤ) i},
                ∏ A : ↥H.1, twoPoint L β (zH.1 A - (TreeGraph.parOf H.1 A).elim 0 zH.1))
    (h_fourier_tree_estimate : ∀ (ι : Type u) (q₀ : ℝ) (hq₀ : 2 < q₀) (hq₀' : q₀ ≤ 4)
      (E : UnitAddTorus (Fin 6) → ℝ) (hE : ∀ k, 0 ≤ E k) (hEm : AEStronglyMeasurable E volume)
      (F : ι → UnitAddTorus (Fin 6) → ℝ) (hF : ∀ i k, 0 ≤ F i k)
      (hFm : ∀ i, AEStronglyMeasurable (F i) volume),
      (∀ T : FreeMagma ι,
        eLpNorm (branchTransform E F T) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume ≤
          eLpNorm E (ENNReal.ofReal q₀) volume ^ (T.length - 1) *
            FreeMagma.lift (fun i => eLpNorm (E * F i) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume)
              T) ∧
      (∀ (x₁ : FreeMagma ι) (xs : List (FreeMagma ι)),
        ∫⁻ k, ENNReal.ofReal
            (xs.foldl
              (fun p x => E * convolution p (branchTransform E F x) (ContinuousLinearMap.mul ℝ ℝ)
                volume)
              (fun k => E 0 * E k * branchTransform E F x₁ k) k) ≤
          ENNReal.ofReal (E 0) *
            ((x₁ :: xs).map fun x =>
              eLpNorm E (ENNReal.ofReal q₀) volume ^ x.length *
                FreeMagma.lift
                  (fun i => eLpNorm (E * F i) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume) x).prod))
    (n : ℕ) (hn : 1 ≤ n) (q₀ ε Cₑ : ℝ) (hq₂ : 2 < q₀) (hq₄ : q₀ ≤ 4)
    (hε : 0 < ε) (hCₑ : 0 < Cₑ) (hdecay : 6 < q₀ * (2 - ε)) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ (R : ℝ), 1 ≤ R → flowV L β * R ^ 2 ≤ 1 →
      (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ (n : ℝ) * R →
        phi L β θ ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L β) ^ (-2 + ε) ∧
        (markedKernelHat L β θ).re ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L β) ^ (-4 + 2 * ε)) →
      ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) → Summable (fun x => (g x).toReal) →
      (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * corrLength L β → (∑' x : Fin 6 → ℤ, ((g x).toReal : ℂ) • mFourier x θ) = 0) →
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      eLpNorm Hg (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤
        ENNReal.ofReal (C * Real.sqrt (flowV L β * R ^ 2) *
          chiReal L β ^ 2 / corrLength L β ^ 6) *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) := by
  classical
  have hq : 0 < q₀ := by linarith
  obtain ⟨C₃, hC₃, L₃, hthree⟩ :=
    refined_branch_diagram_three_point_factors_of_inputs h_fourier_tree_estimate
      n hn q₀ ε Cₑ hq₂ hq₄ hε hCₑ hdecay δ M c₀ K K' hc₀ hc₀1
  let N := (Auxiliary344.goodTrees (n + 1)).card
  let D : ℝ := 1 + Cₑ + C₃ * ((n : ℝ) + 1) ^ 2
  let J : ℝ := (2 / (q₀ * (2 - ε) / 6 - 1)) ^ (6 / q₀)
  have hCD : 0 ≤ C₃ * ((n : ℝ) + 1) ^ 2 := mul_nonneg hC₃.le (sq_nonneg _)
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hJ : 0 < J := by
    dsimp [J]
    exact Real.rpow_pos_of_pos (div_pos (by norm_num) (by linarith)) _
  refine ⟨((N : ℝ) + 1) * D * (D * J) ^ 2, by positivity, max 1 L₃, ?_⟩
  intro L hL T hT β hβ htime ht R hR hVR hprof g hgf hg hsupp
  dsimp only
  have hL₁ : 1 ≤ L := (le_max_left ..).trans hL
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hβ₀ : 0 < (β : ℝ) := by
    by_contra! hb
    have he : β = 0 := NNReal.coe_eq_zero.1 (le_antisymm hb β.coe_nonneg)
    rw [he, NNReal.coe_zero, flowTime, Auxiliary297.chiReal_zero, Real.log_one] at htime
    have := one_le_entryR hL₁
    rw [entryS0] at htime
    nlinarith only [this, htime]
  have hξ := Auxiliary92.corrLength_pos hL₁ hβ₀ hβ
  have hχ := chiReal_pos hβ'
  have hχtop := (susceptibility_lt_top hβ).ne
  have hχe : ENNReal.ofReal (chiReal L β) = susceptibility L β := by
    rw [show chiReal L β = (susceptibility L β).toReal by simp [chiReal], ENNReal.ofReal_toReal hχtop]
  have hV := flowV_pos hβ'
  have hε₂ : ε ≤ 2 := by nlinarith
  have hCₑD : Cₑ ≤ D := by dsimp [D]; linarith
  let χ := chiReal L β
  let ξ := corrLength L β
  let B := flowV L β * R ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let τ := twoPoint L β
  have hτ : ∑' p, τ p ≠ ⊤ := (tsum_twoPoint L β).trans_ne hχtop
  let W := Auxiliary344.tripleKernel L β
  have hW : ∑' p, W p ≠ ⊤ := by
    have he := TreeGraph.volumeMoment_eq_tsum L β 2
    rw [← (finTwoArrowEquiv Auxiliary344.Site).symm.tsum_eq] at he
    have hmass : volumeMoment L β 2 = ∑' p, W p := he.trans (tsum_congr fun p => by
      congr 1
      ext ω
      simp [Fin.forall_fin_two, finTwoArrowEquiv])
    exact hmass.symm.trans_ne (volumeMoment_lt_top hβ 2).ne
  have hthree' := (hthree L ((le_max_right ..).trans hL) T hT β hβ htime ht R hR hVR hprof
    (fun x => (g x).toReal) (fun _ => ENNReal.toReal_nonneg) hg hsupp).2
  let E : C(Auxiliary344.Torus, ℝ) := ⟨fun k => D * χ * Auxiliary344.profile ξ ε k,
    (Auxiliary344.continuous_profile ξ ε hξ.le).const_mul _⟩
  have hE (k : Auxiliary344.Torus) : 0 ≤ E k := mul_nonneg (by positivity) (Auxiliary344.profile_nonneg ξ ε hξ.le k)
  have hE₀ : E 0 = D * χ := by simp [E, Auxiliary344.profile]
  have hA (k : Auxiliary344.Torus) (hk : Auxiliary344.radius ξ k ≤ (n : ℝ) * R) :
      ‖Auxiliary344.edgeSymbol τ hτ k‖ ≤ E k := by
    have he : Auxiliary344.edgeSymbol τ hτ k = (χ : ℂ) * phiHat L β (-k) := by
      simp only [Auxiliary344.edgeSymbol, Auxiliary344.symbol, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        id_eq, Auxiliary344.char_zero_site, mul_one, phiHat, ← tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [normalizedTwoPoint, Complex.ofReal_div, smul_eq_mul, ← mul_assoc,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hχ.ne')]
      congr 1
      simp [Auxiliary344.char, mFourier]
    rw [he, norm_mul, phiHat_eq_ofReal_phi, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hχ.le, Real.norm_of_nonneg (phi_bounds hL₁ hβ _).1]
    have hk' : Auxiliary344.radius ξ (-k) ≤ (n : ℝ) * R := (Auxiliary344.radius_neg ξ k).trans_le hk
    have hp := (hprof (-k) hk').1
    change phi L β (-k) ≤ Cₑ * (1 + Auxiliary344.radius ξ (-k)) ^ (-2 + ε) at hp
    rw [Auxiliary344.radius_neg] at hp
    exact (mul_le_mul_of_nonneg_left hp hχ.le).trans (by
      unfold E
      calc _ = (Cₑ * χ) * (1 + Auxiliary344.radius ξ k) ^ (-2 + ε) := by ring
           _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hCₑD hχ.le)
              (Auxiliary344.radial_le_profile ξ ε hξ.le hε₂ k) (Real.rpow_nonneg (by
                unfold Auxiliary344.radius torusFreqNorm; positivity) _) (by positivity))
  have hQ (k l : Auxiliary344.Torus) (hk : Auxiliary344.radius ξ k ≤ (n : ℝ) * R)
      (hl : Auxiliary344.radius ξ l ≤ (n : ℝ) * R) (hkl : Auxiliary344.radius ξ (k + l) ≤ (n : ℝ) * R) :
      ‖Auxiliary344.symbol W Prod.fst Prod.snd hW (k, l)‖ ≤ B * (E (k + l) * E k * E l) := by
    let a : Fin 3 → Auxiliary344.Torus := ![k + l, -k, -l]
    have hsum : ∑ i, a i = 0 := by simp [a, Fin.sum_univ_three]
    have hband (i : Fin 3) : Auxiliary344.radius ξ (a i) ≤ (n : ℝ) * R := by
      fin_cases i
      · exact hkl
      · simpa [a, Auxiliary344.radius_neg] using hk
      · simpa [a, Auxiliary344.radius_neg] using hl
    have hchar (p : Auxiliary344.Site) (s : Auxiliary344.Torus) : Auxiliary344.char p s = mFourier p (-s) := by
      simp [Auxiliary344.char, mFourier]
    let Q (s : Auxiliary344.Torus) := (1 + Auxiliary344.radius ξ s) ^ (-2 + ε)
    have hthree'' := (hthree' a hsum hband).2
    simp only [a, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      at hthree''
    change _ ≤ C₃ * flowV L β * (1 + (n : ℝ) * R) ^ 2 * (χ * Q (k + l) * (χ * Q (-k)) * (χ * Q (-l)))
      at hthree''
    have hneg s : Q (-s) = Q s := by simp only [Q, Auxiliary344.radius_neg]
    rw [hneg, hneg] at hthree''
    change ‖∑' p, ((W p).toReal : ℂ) * Auxiliary344.char p.1 k * Auxiliary344.char p.2 l‖ ≤ _
    simp_rw [hchar]
    apply hthree''.trans
    have hs : (1 + (n : ℝ) * R) ^ 2 ≤ (((n : ℝ) + 1) * R) ^ 2 := by
      gcongr
      nlinarith
    have hD₃ : C₃ * ((n : ℝ) + 1) ^ 2 ≤ D ^ 3 := by
      have hDD : D ≤ D ^ 3 := by simpa using pow_le_pow_right₀ hD (show 1 ≤ (3 : ℕ) by decide)
      exact le_trans (by dsimp [D]; linarith) hDD
    have hfac : C₃ * flowV L β * (1 + (n : ℝ) * R) ^ 2 ≤ B * D ^ 3 := by
      calc _ ≤ C₃ * flowV L β * (((n : ℝ) + 1) * R) ^ 2 := by gcongr
           _ = B * (C₃ * ((n : ℝ) + 1) ^ 2) := by dsimp [B]; ring
           _ ≤ _ := by gcongr
    let P := Auxiliary344.profile ξ ε
    have hpp (s : Auxiliary344.Torus) : χ * Q s ≤ χ * P s :=
      mul_le_mul_of_nonneg_left (Auxiliary344.radial_le_profile ξ ε hξ.le hε₂ s) hχ.le
    have hqn (s : Auxiliary344.Torus) : 0 ≤ χ * Q s := mul_nonneg hχ.le
      (Real.rpow_nonneg (by unfold Auxiliary344.radius torusFreqNorm; positivity) _)
    have hpn (s : Auxiliary344.Torus) := (hqn s).trans (hpp s)
    calc
      _ ≤ B * D ^ 3 * (χ * P (k + l) * (χ * P k) * (χ * P l)) := by
        exact mul_le_mul hfac (mul_le_mul
          (mul_le_mul (hpp (k + l)) (hpp k) (hqn k) (hpn _)) (hpp l) (hqn l)
          (mul_nonneg (hpn _) (hpn _))) (mul_nonneg (mul_nonneg (hqn _) (hqn _)) (hqn _))
          (by positivity)
      _ = _ := by dsimp [E, P]; ring
  let f : C(Auxiliary344.Torus, ℂ) := ⟨fun k => ∑' x, ((g x).toReal : ℂ) • mFourier x k,
    continuous_tsum (fun x => (mFourier x).continuous.const_smul ((g x).toReal : ℂ)) hg
      (fun x k => by simp)⟩
  let F : C(Auxiliary344.Torus, ℝ) := ⟨fun k => ‖f k‖, f.continuous.norm⟩
  let test (i : Fin (n + 1)) : Bool := decide (i ≠ 0)
  let G (i : Fin (n + 1)) : Auxiliary344.Spectrum ℂ := if test i then .inr f else .inl 1
  let H (i : Fin (n + 1)) : Auxiliary344.Spectrum ℝ := if test i then .inr F else .inl 1
  let g' : Fin (n + 1) → Auxiliary344.Site → ℝ≥0∞ := Fin.cons 1 fun _ => g
  have hG i : Auxiliary344.Band ξ ((if test i then 1 else 0) * R) (G i) ∧ Auxiliary344.Major 1 (G i) (H i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [test, G, H, Auxiliary344.Band, Auxiliary344.Major]
    · simpa [test, G, H, Auxiliary344.Band, Auxiliary344.Major, Auxiliary344.radius, F, f] using hsupp
  have hGreal i z : g' i z ≠ ⊤ ∧ Auxiliary344.eval (G i) z = ((g' i z).toReal : ℂ) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [g', G, test, Auxiliary344.eval]
    · refine ⟨(hgf _).ne, ?_⟩
      have h := TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier
        (c := fun x : Auxiliary344.Site => ((g x).toReal : ℂ)) (by simpa using hg) z
      simpa [g', G, test, Auxiliary344.eval, Auxiliary344.char, f, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        smul_eq_mul, mul_comm] using h
  let X := eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal (q₀ / 2)) Measure.count
  let A := ENNReal.ofReal (D * χ * (J * ξ ^ (-6 / q₀)))
  have heA : eLpNorm E (ENNReal.ofReal q₀) volume ≤ A := by
    change eLpNorm ((D * χ) • Auxiliary344.profile ξ ε) (ENNReal.ofReal q₀) volume ≤
      ENNReal.ofReal (D * χ * (J * ξ ^ (-6 / q₀)))
    rw [ENNReal.ofReal_mul (by positivity)]
    refine eLpNorm_const_smul_le.trans ?_
    rw [Real.eNorm_eq_ofReal (by positivity : 0 ≤ D * χ)]
    exact mul_le_mul' le_rfl (Auxiliary344.profile_norm ξ ε q₀ hξ hq hdecay)
  have hleaf := (Auxiliary344.leaf_holder hq₂ hq₄ E hg (f := f) (fun _ => rfl)).trans
    (mul_le_mul' heA (le_refl X))
  let S := ENNReal.ofReal (Real.sqrt B)
  let phase (t : FreeMagma (Fin (n + 1))) :=
    if n ≤ 2 * Auxiliary344.retainedCount t .retained then Auxiliary344.Phase.retained else .ordinary
  have hphase t : phase t = .ordinary ∨ phase t = .retained := by unfold phase; split_ifs <;> simp
  have hdiagram (t : FreeMagma (Fin (n + 1))) (ht : t ∈ Auxiliary344.goodTrees (n + 1)) :
      Auxiliary344.diagram τ W g' t (phase t) 0 ≤ ENNReal.ofReal (D * χ) * (S * (A ^ 2 * X)) ^ n := by
    let e := Equiv.ofBijective (Auxiliary344.labels t) (Auxiliary344.goodTree_bij ht)
    have hlen : t.length = n + 1 := by simpa using Fintype.card_congr e
    have hnT : Auxiliary344.testedCount test t = n := by
      rw [Auxiliary344.testedCount_eq]
      calc
        _ = ∑ i : Fin (n + 1), if test i then 1 else 0 := Fintype.sum_equiv e _ _ fun _ => rfl
        _ = _ := by rw [Fin.sum_univ_succ]; simp [test]
    have hr : n ≤ 2 * Auxiliary344.retainedCount t (phase t) := by
      have hc := (Auxiliary344.retained_total t).2
      rw [hlen, Nat.add_sub_cancel] at hc
      unfold phase
      split_ifs <;> omega
    have hpow : ENNReal.ofReal (B ^ Auxiliary344.retainedCount t (phase t)) ≤ S ^ n := by
      have hS : S ≤ 1 := ENNReal.ofReal_le_one.2 (Real.sqrt_le_one.2 hVR)
      calc
        _ = S ^ (2 * Auxiliary344.retainedCount t (phase t)) := by
          rw [pow_mul, ENNReal.ofReal_pow hB, show S ^ 2 = ENNReal.ofReal B by
            rw [show S = ENNReal.ofReal (Real.sqrt B) from rfl, ← ENNReal.ofReal_pow (Real.sqrt_nonneg B),
              Real.sq_sqrt hB]]
        _ ≤ _ := pow_le_pow_right_of_le_one' hS hr
    have hs := Auxiliary344.spectral_eval hτ hW hGreal t (phase t) 0
    have hb := (Auxiliary344.spectral_bound hξ.le (by linarith) hB test E hE
      (Auxiliary344.edgeSymbol τ hτ) (Auxiliary344.symbol W Prod.fst Prod.snd hW) hA hQ G H hG t hnT.le (phase t)).2
    have hshape := Auxiliary344.majorant_shape.{u} test E F t (by rw [hlen, hnT])
    rw [hlen, hnT] at hshape
    obtain ⟨_, xs, hxs, hspec⟩ := hshape.resolve_left (by omega)
    have hnil : xs ≠ [] := fun h => by rw [h] at hxs; simp at hxs; omega
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hnil
    obtain ⟨p, hp, hval⟩ := Auxiliary344.spine_density E F x xs
    rw [hp] at hspec
    have hsp : ∫⁻ k, ENNReal.ofReal (p k) ≤ ENNReal.ofReal (D * χ) * (A ^ 2 * X) ^ n := by
      have hh := (h_fourier_tree_estimate PUnit.{u+1} q₀ hq₂ hq₄ E hE E.continuous.aestronglyMeasurable
        (fun _ => F) (fun _ k => show 0 ≤ ‖f k‖ from norm_nonneg _) (fun _ => F.continuous.aestronglyMeasurable)).2 x xs
      rw [← hval, hE₀] at hh
      refine hh.trans (mul_le_mul' le_rfl ?_)
      let w := eLpNorm ((E : Auxiliary344.Torus → ℝ) * (F : Auxiliary344.Torus → ℝ)) (ENNReal.ofReal (q₀ / (q₀ - 1))) volume
      have lift (t : FreeMagma PUnit.{u+1}) :
          FreeMagma.lift (fun _ => w) t = w ^ t.length := by
        induction t with
        | ih1 i => simp
        | ih2 a b ha hb => simp [ha, hb, pow_add]
      change ((x :: xs).map fun t => eLpNorm E (ENNReal.ofReal q₀) volume ^ t.length *
        FreeMagma.lift (fun _ => w) t).prod ≤ _
      simp_rw [lift, ← mul_pow]
      have hprod (ys : List (FreeMagma PUnit.{u+1})) (z : ℝ≥0∞) :
          (ys.map (fun t => z ^ t.length)).prod = z ^ (ys.map FreeMagma.length).sum := by
        induction ys with
        | nil => simp
        | cons y ys ih => simp [ih, pow_add]
      rw [hprod, hxs]
      exact pow_le_pow_left' (by simpa only [w, F, ContinuousMap.coe_mk, pow_two, mul_assoc] using mul_le_mul' heA hleaf) _
    have hspec' : Auxiliary344.phaseMajor E H t (phase t) = .inr p := by
      rcases hphase t with he | he <;> rw [he] <;> exact hspec
    rw [hspec'] at hb
    cases hs' : Auxiliary344.spectral (Auxiliary344.edgeSymbol τ hτ) (Auxiliary344.symbol W Prod.fst Prod.snd hW) G t (phase t) with
    | inl c => simp [hs', Auxiliary344.Major] at hb
    | inr a =>
      rw [hs'] at hs hb
      have ha (k : Auxiliary344.Torus) : ‖a k‖ ≤ B ^ Auxiliary344.retainedCount t (phase t) * p k := hb.2 k
      have hval' : (∫ k, a k) = ((Auxiliary344.diagram τ W g' t (phase t) 0).toReal : ℂ) := by
        simpa [Auxiliary344.eval, Auxiliary344.char_zero_site] using hs.2
      calc
        _ = ‖∫ k, a k‖ₑ := by rw [hval', ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hs.1]
        _ ≤ ∫⁻ k, ‖a k‖ₑ := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ENNReal.ofReal (B ^ Auxiliary344.retainedCount t (phase t)) * ∫⁻ k, ENNReal.ofReal (p k) := by
          rw [← lintegral_const_mul _ (p.continuous.measurable.ennreal_ofReal)]
          refine lintegral_mono fun k => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (ha k)
        _ ≤ _ := by simpa only [mul_pow, mul_left_comm, mul_assoc] using mul_le_mul' hpow hsp
  have hχzero : susceptibility L β ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hND : (1 : ℝ) ≤ ((N : ℝ) + 1) * D :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) hD
  let U := ENNReal.ofReal (((N : ℝ) + 1) * D)
  have hmoment : ∫⁻ p, testedSum g p.1 p.2 ^ n ∂rootedLaw L β ≤
      (U * (S * (A ^ 2 * X))) ^ n := by
    refine (Auxiliary344.rooted_diagrams_le hβ g n phase hphase).trans ?_
    calc
      _ ≤ (susceptibility L β)⁻¹ *
          ∑ _t ∈ Auxiliary344.goodTrees (n + 1), ENNReal.ofReal (D * χ) * (S * (A ^ 2 * X)) ^ n :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun t ht => hdiagram t ht)
      _ = ((N : ℝ≥0∞) * ENNReal.ofReal D) * (S * (A ^ 2 * X)) ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), hχe,
          show (susceptibility L β)⁻¹ * ((N : ℝ≥0∞) *
            (ENNReal.ofReal D * susceptibility L β * (S * (A ^ 2 * X)) ^ n)) =
              (susceptibility L β)⁻¹ * susceptibility L β *
              ((N : ℝ≥0∞) * ENNReal.ofReal D) * (S * (A ^ 2 * X)) ^ n by ac_rfl,
          ENNReal.inv_mul_cancel hχzero hχtop, one_mul]
      _ ≤ _ := by
        rw [mul_pow U]
        refine mul_le_mul' (?_ : (N : ℝ≥0∞) * ENNReal.ofReal D ≤ U ^ n) le_rfl
        have hu : 1 ≤ U := by simpa [U] using ENNReal.ofReal_le_ofReal hND
        exact (by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by gcongr; linarith) :
          (N : ℝ≥0∞) * ENNReal.ofReal D ≤ U).trans (by simpa using pow_le_pow_right₀ hu hn)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnorm : eLpNorm (fun p : Set Auxiliary344.Site × Auxiliary344.Site => testedSum g p.1 p.2)
      (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ U * (S * (A ^ 2 * X)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hn').ne'
      ENNReal.ofReal_ne_top (Auxiliary344.testedSum_measurable g).aestronglyMeasurable,
      ENNReal.toReal_ofReal hn'.le]
    simp only [ENNReal.rpow_natCast, eNorm_eq_self, one_div]
    exact (ENNReal.rpow_le_rpow hmoment (inv_nonneg.2 hn'.le)).trans_eq
      (ENNReal.pow_rpow_inv_natCast (by omega : n ≠ 0) _)
  refine hnorm.trans_eq ?_
  have hξexp : (ξ ^ (-6 / q₀)) ^ 2 =
      (ξ ^ (6 * (1 - (q₀ / 2)⁻¹))) / ξ ^ 6 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hξ.le, ← Real.rpow_natCast,
      ← Real.rpow_sub hξ]
    congr 1
    field_simp
    ring
  unfold U S A scaledNorm
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ q₀ / 2), ← ENNReal.ofReal_pow (by positivity)]
  simp only [← mul_assoc]
  apply congrArg (· * X)
  rw [← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul] <;> try positivity
  congr 1
  rw [mul_pow, mul_pow, mul_pow, hξexp]
  change _ = ((N : ℝ) + 1) * D * (D * J) ^ 2 * Real.sqrt B * χ ^ 2 / ξ ^ 6 *
    ξ ^ (6 * (1 - (q₀ / 2)⁻¹))
  ring

end Z6
