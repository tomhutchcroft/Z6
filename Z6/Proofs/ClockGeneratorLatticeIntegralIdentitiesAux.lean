module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import Z6.Proofs.ExteriorDeficitByRootExposure
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FourierResidualEstimatesAux2
import all Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux
public import Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import Z6.Proofs.ClockGeneratorInternalBondBoundAux8
import Z6.Proofs.PhasedOuterIntegrabilityAux2
import Z6.Proofs.ClockFiniteOpenBondExpectationDerivative
import Z6.Assembly.TwoPointDerivPivotal
import Z6.Evolution.SwitchingLemma
import Z6.Evolution.Generator

/-! # Polynomially marked clock regularity -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary1049

noncomputable section

open Auxiliary545
open Classical

variable {L : ℕ} {b t : ℝ≥0}

private structure Controlled {ι : Type*} (l : Filter ι) (f : ι → ℂ) (z : ℂ) (C : ℝ) : Prop where
  tendsto : Tendsto f l (𝓝 z)
  bound : ∀ᶠ i in l, ‖f i‖ ≤ C
  bound_limit : ‖z‖ ≤ C
private theorem Controlled.add {ι : Type*} {l : Filter ι}
    {f g : ι → ℂ} {z w : ℂ} {C D : ℝ} (h : Controlled l f z C)
    (hg : Controlled l g w D) : Controlled l (fun i => f i + g i) (z + w) (C+D) :=
  ⟨h.tendsto.add hg.tendsto, (h.bound.and hg.bound).mono fun _ hi =>
    (norm_add_le ..).trans (add_le_add hi.1 hi.2),
    (norm_add_le ..).trans (add_le_add h.bound_limit hg.bound_limit)⟩
private theorem Controlled.sub {ι : Type*} {l : Filter ι}
    {f g : ι → ℂ} {z w : ℂ} {C D : ℝ} (h : Controlled l f z C)
    (hg : Controlled l g w D) : Controlled l (fun i => f i - g i) (z - w) (C+D) :=
  ⟨h.tendsto.sub hg.tendsto, (h.bound.and hg.bound).mono fun _ hi =>
    (norm_sub_le ..).trans (add_le_add hi.1 hi.2),
    (norm_sub_le ..).trans (add_le_add h.bound_limit hg.bound_limit)⟩
-- The eventual estimate is uniform in the tested finite cluster.
private theorem controlledT {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {v : ι → ℝ≥0}
    (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (hv : Tendsto v l (𝓝 b)) (hvt : ∀ᶠ i in l, v i ≤ t) (U A : Block)
    {f : ι → Test} {g : Test} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hf : ∀ᶠ i in l, ∀ X, ‖f i X‖ ≤ C * sz X ^ k)
    (hg : ∀ X, ‖g X‖ ≤ C * sz X ^ k)
    (he : ∀ X, Tendsto (fun i => f i X) l (𝓝 (g X))) :
    Controlled l (fun i => T L (v i) U A (f i)) (T L b U A g) (C * (sz A * M L t k)) :=
  ⟨vary ht hbt hv hvt U A hC hf hg he, (hvt.and hf).mono fun _ hi =>
    (series hL ht hi.1 U A hC hi.2).2, (series hL ht hbt U A hC hg).2⟩
private theorem sz_nonneg (A : Block) : 0 ≤ sz A := Nat.cast_nonneg _
private theorem sz_union_le (X Y : Block) : sz (X ∪ Y) ≤ sz X + sz Y := by
  unfold sz
  exact_mod_cast Finset.card_union_le X Y

private theorem diffBound {f : Test} {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ X, ‖f X‖ ≤ C * sz X ^ k) (X Y : Block) :
    ‖f (X ∪ Y) - f X‖ ≤ C * ((sz X + 1) ^ k + sz X ^ k) * sz Y ^ k := by
  by_cases hY : Y.Nonempty
  · have hy : 1 ≤ sz Y := by exact_mod_cast hY.card_pos
    have hxy : sz (X ∪ Y) ≤ (sz X + 1) * sz Y := by
      nlinarith [sz_union_le X Y, mul_nonneg (sz_nonneg X) (sub_nonneg.mpr hy)]
    have hx : sz X ≤ sz X * sz Y := le_mul_of_one_le_right (sz_nonneg _) hy
    calc
      _ ≤ C * (sz (X ∪ Y) ^ k + sz X ^ k) := by
        rw [mul_add]
        exact (norm_sub_le ..).trans (add_le_add (hf _) (hf _))
      _ ≤ C * (((sz X + 1) * sz Y) ^ k + (sz X * sz Y) ^ k) := by
        gcongr
      _ = _ := by rw [mul_pow, mul_pow]; ring
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hY, Finset.union_empty, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hC (add_nonneg (pow_nonneg (by linarith [sz_nonneg X]) _) (pow_nonneg (sz_nonneg _) _))) (pow_nonneg (sz_nonneg _) _)

private theorem insideBound (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U : Block) {f : Test} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hf : ∀ X, ‖f X‖ ≤ C * sz X ^ k) (X : Block) :
    ‖inside L b U f X‖ ≤ (C * (2 ^ k + 1) * M L t k) * sz X ^ (k+1) := by
  have h₀ : 0 ≤ sz X + 1 := by linarith [sz_nonneg X]
  have hb := (series hL ht hbt (U ∪ X) X
    (mul_nonneg hC (add_nonneg (pow_nonneg h₀ _) (pow_nonneg (sz_nonneg _) _)))
    (diffBound hC hf X)).2
  refine hb.trans ?_
  by_cases hx : X.Nonempty
  · have h : 1 ≤ sz X := by exact_mod_cast hx.card_pos
    calc
      _ ≤ C * ((2 * sz X) ^ k + sz X ^ k) * (sz X * M L t k) := by
        gcongr
        · exact mul_nonneg (sz_nonneg _) (mp L t k)
        · linarith
      _ = _ := by rw [mul_pow, pow_succ]; ring
  · simp [Finset.not_nonempty_iff_eq_empty.mp hx, sz]

private theorem genControlled {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {v : ι → ℝ≥0}
    (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (hv : Tendsto v l (𝓝 b)) (hvt : ∀ᶠ i in l, v i ≤ t) (U A : Block)
    {f : ι → Test} {g : Test} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hf : ∀ᶠ i in l, ∀ X, ‖f i X‖ ≤ C * sz X ^ k)
    (hg : ∀ X, ‖g X‖ ≤ C * sz X ^ k)
    (he : ∀ X, Tendsto (fun i => f i X) l (𝓝 (g X))) :
    Controlled l (fun i => gen L (v i) U A (f i)) (gen L b U A g)
      ((C * (2 ^ k + 1) * M L t k) * (sz A * M L t (k+1))) := by
  have hn : 0 ≤ C * (2 ^ k + 1) * M L t k := by have := mp L t k; positivity
  refine controlledT hL ht hbt hv hvt U A hn ((hvt.and hf).mono fun _ hi =>
    insideBound hL ht hi.1 U hC hi.2) (insideBound hL ht hbt U hC hg) fun X => ?_
  have hn' : 0 ≤ C * ((sz X + 1)^k + sz X^k) := by
    have := sz_nonneg X
    positivity
  exact vary ht hbt hv hvt (U ∪ X) X hn' (hf.mono fun _ hi => diffBound hC hi X)
    (diffBound hC hg X) fun Y => (he (X ∪ Y)).sub (he X)

private theorem clipBound (s : Finset Block) {f : Test} {C : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hf : ∀ X, ‖f X‖ ≤ C * sz X ^ k) (X : Block) :
    ‖clip s f X‖ ≤ C * sz X ^ k := by
  unfold clip
  split
  · exact hf X
  rw [norm_zero]
  exact mul_nonneg hC (pow_nonneg (sz_nonneg _) _)

private theorem clipOne (s : Finset Block) {f : Test} {k : ℕ}
    (hf : ∀ X, ‖f X‖ ≤ sz X ^ k) (X : Block) : ‖clip s f X‖ ≤ sz X ^ k := by
  have h (Y : Block) : ‖f Y‖ ≤ 1 * sz Y ^ k := by simpa using hf Y
  simpa only [one_mul] using clipBound s zero_le_one h X

-- The shape-series differentiation works for polynomial tests on either cluster.
private theorem polynomialF {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {v : ι → ℝ≥0} {S : ι → Finset Block}
    (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (hv : Tendsto v l (𝓝 b)) (hvt : ∀ᶠ i in l, v i ≤ t) (hS : Tendsto S l atTop)
    (U A B : Block) {f g : Test} {j k : ℕ}
    (hf : ∀ X, ‖f X‖ ≤ sz X ^ j) (hg : ∀ X, ‖g X‖ ≤ sz X ^ k) :
    Tendsto (fun i => F L (v i) U A B (clip (S i) f) (clip (S i) g)) l (𝓝 (F L b U A B f g)) ∧
    Controlled l (fun i => dF L (v i) U A B (clip (S i) f) (clip (S i) g)) (dF L b U A B f g)
      ((2 * (sz B * M L t k) * (2 ^ j + 1) * M L t j * (sz A * M L t (j+1)) +
        2 * (sz A * M L t j) * (2 ^ k + 1) * M L t k * (sz B * M L t (k+1))) +
        (sz B * M L t k) * (sz A * M L t (j+1))) := by
  have hc {r : ℕ} {e : Test} (he : ∀ X, ‖e X‖ ≤ sz X ^ r) (X : Block) :
      Controlled l (fun i => clip (S i) e X) (e X) (sz X ^ r) :=
    ⟨cl hS _ X, Eventually.of_forall fun i => by
      have hn (Y : Block) : ‖e Y‖ ≤ 1 * sz Y ^ r := by simpa using he Y
      simpa only [one_mul] using clipBound (S i) zero_le_one hn X, he X⟩
  have hrow {r : ℕ} {e : Test} (he : ∀ X, ‖e X‖ ≤ sz X ^ r) (V H : Block) :
      Controlled l (fun i => T L (v i) V H (clip (S i) e)) (T L b V H e) (sz H * M L t r) := by
    simpa only [one_mul] using controlledT hL ht hbt hv hvt V H zero_le_one
      (Eventually.of_forall fun i => clipBound (S i) zero_le_one (fun Y => by simpa using he Y))
      (fun Y => by simpa using he Y) (cl hS e)
  have testBound (a : ℝ≥0) (ha : a ≤ t) (H : Block) {e e' : Test} {r s : ℕ}
      (he : ∀ X, ‖e X‖ ≤ sz X ^ r) (he' : ∀ X, ‖e' X‖ ≤ sz X ^ s) (X : Block) :
      ‖test L a U H e e' X‖ ≤ 2 * (sz H * M L t s) * sz X ^ r := by
    have he'' (Y) : ‖e' Y‖ ≤ 1 * sz Y ^ s := by simpa using he' Y
    have hV (V : Block) := (series hL ht ha V H zero_le_one he'').2
    refine (norm_mul ..).trans_le ((mul_le_mul (he X)
      ((norm_sub_le ..).trans (add_le_add (hV U) (hV (U ∪ X)))) (norm_nonneg _)
      (pow_nonneg (sz_nonneg _) _)).trans_eq ?_)
    ring
  have testLimit (H : Block) {e e' : Test} {r s : ℕ}
      (he : ∀ X, ‖e X‖ ≤ sz X ^ r) (he' : ∀ X, ‖e' X‖ ≤ sz X ^ s) (X : Block) :
      Tendsto (fun i => test L (v i) U H (clip (S i) e) (clip (S i) e') X) l
        (𝓝 (test L b U H e e' X)) :=
    (hc he X).tendsto.mul ((hrow he' U H).tendsto.sub (hrow he' (U ∪ X) H).tendsto)
  have hevent (H : Block) {e e' : Test} {r s : ℕ}
      (he : ∀ X, ‖e X‖ ≤ sz X ^ r) (he' : ∀ X, ‖e' X‖ ≤ sz X ^ s) :
      ∀ᶠ i in l, ∀ X, ‖test L (v i) U H (clip (S i) e) (clip (S i) e') X‖ ≤
        2 * (sz H * M L t s) * sz X ^ r :=
    hvt.mono fun i hi => testBound _ hi H (clipOne (S i) he) (clipOne (S i) he')
  have hC (H : Block) (s : ℕ) : 0 ≤ 2 * (sz H * M L t s) := by
    have := sz_nonneg H
    have := mp L t s
    positivity
  refine ⟨(controlledT hL ht hbt hv hvt U A (hC B k) (hevent B hf hg)
    (testBound b hbt B hf hg) (testLimit B hf hg)).tendsto, ?_⟩
  have hgen (V H : Block) {e e' : Test} {r s : ℕ}
      (he : ∀ X, ‖e X‖ ≤ sz X ^ r) (he' : ∀ X, ‖e' X‖ ≤ sz X ^ s) :=
    genControlled hL ht hbt hv hvt U V (hC H s) (hevent H he he')
      (testBound b hbt H he he') (testLimit H he he')
  have hW (X : Block) {e : Test} {r : ℕ} (he : ∀ Y, ‖e Y‖ ≤ sz Y ^ r) (Y : Block) :
      ‖(w L X Y : ℂ) * e Y‖ ≤ sz X * sz Y ^ r :=
    (norm_mul ..).trans_le (mul_le_mul (wl hL X Y) (he Y) (norm_nonneg _) (sz_nonneg _))
  have hlast (X : Block) :
      Tendsto (fun i => lastRow L (v i) U B (clip (S i) f) (clip (S i) g) X) l
        (𝓝 (lastRow L b U B f g X)) :=
    (hc hf X).tendsto.mul (vary ht hbt hv hvt (U ∪ X) B (sz_nonneg X)
      (Eventually.of_forall fun i => hW X (clipOne (S i) hg))
      (hW X hg) fun Y => (hc hg Y).tendsto.const_mul (w L X Y : ℂ))
  have hlastBound (a : ℝ≥0) (ha : a ≤ t) {e e' : Test}
      (he : ∀ X, ‖e X‖ ≤ sz X ^ j) (he' : ∀ Y, ‖e' Y‖ ≤ sz Y ^ k) (X : Block) :
      ‖lastRow L a U B e e' X‖ ≤ (sz B * M L t k) * sz X ^ (j+1) :=
    (norm_mul ..).trans_le ((mul_le_mul (he X)
      (series hL ht ha (U ∪ X) B (sz_nonneg X) (hW X he')).2
      (norm_nonneg _) (pow_nonneg (sz_nonneg _) _)).trans_eq (by rw [pow_succ]; ring))
  exact ((hgen A B hf hg).add (hgen B A hg hf)).sub
    (controlledT hL ht hbt hv hvt U A (mul_nonneg (sz_nonneg B) (mp L t k))
      (hvt.mono fun i hi => hlastBound _ hi (clipOne (S i) hf) (clipOne (S i) hg))
      (hlastBound b hbt hf hg) hlast)

private theorem derivePolynomialF (hL : 1 ≤ L) (hp : 0 < b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block)
    {f g : Test} {j k : ℕ} (hf : ∀ X, ‖f X‖ ≤ sz X ^ j) (hg : ∀ X, ‖g X‖ ≤ sz X ^ k) :
    HasDerivAt (fun x : ℝ => F L x.toNNReal U A B f g) (dF L b U A B f g) (b : ℝ) := by
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hb₀ : 0 < (b : ℝ) := NNReal.coe_pos.mpr hp
  have hbt' : (b : ℝ) < t := by exact_mod_cast hbt
  let I := Ioo (0 : ℝ) (t : ℝ)
  have hi (x : ℝ) (hx : x ∈ I) : x.toNNReal ≤ t := by
    simpa using Real.toNNReal_le_toNNReal (show x < (t : ℝ) from hx.2).le
  refine HasDerivWithinAt.hasDerivAt (s := I) ?_ (Ioo_mem_nhds hb₀ hbt')
  refine Auxiliary875.derivative_limit (l := atTop) I (convex_Ioo ..) _ ⟨hb₀,hbt'⟩
    (fun S x => F L x.toNNReal U A B (clip S f) (clip S g))
    (fun S x => dF L x.toNNReal U A B (clip S f) (clip S g)) _ _ ?_ ?_ ?_
  · intro S x hx
    have h := finiteD (subcrit (hi _ hx) ht) U A B S f g
    rw [Real.coe_toNNReal x hx.1.le] at h
    exact h.mono (fun _ hy => hy.1.le)
  · intro x hx
    exact (polynomialF (v := fun _ => x.toNNReal) hL ht (hi _ hx) tendsto_const_nhds
      (Eventually.of_forall fun _ => hi _ hx) tendsto_id U A B hf hg).1
  · have hv : Tendsto (fun i : Finset Block × ℝ => i.2.toNNReal) (atTop ×ˢ 𝓝[I] (b:ℝ)) (𝓝 b) := by
      simpa [Function.comp_def] using (continuous_real_toNNReal.tendsto (b:ℝ)).comp
        (tendsto_snd.mono_right nhdsWithin_le_nhds)
    exact (polynomialF hL ht (le_of_lt (show b < t by exact_mod_cast hbt)) hv
      (tendsto_snd.eventually (Filter.Eventually.mono self_mem_nhdsWithin hi)) tendsto_fst U A B hf hg).2.tendsto

private def volumeTest (k : ℕ) (X : Block) : ℂ := (sz X ^ k : ℝ)

private theorem volumeTest_bound (k : ℕ) (X : Block) : ‖volumeTest k X‖ ≤ sz X ^ k := by
  rw [volumeTest, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (sz_nonneg _) _)]

private theorem integral_offMoment (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Block) (k : ℕ+) (x : Site) :
    (∫ ω, finLift (volumeTest k) (clusterOff U ω x) ∂percolationMeasure L b) =
      ((offMoment L b U k x).toReal : ℂ) := by
  have hm := ((Bridge.measurable_coe_encard.comp
    (Auxiliary47.measurable_clusterOff' U x)).pow_const (k : ℕ))
  erw [offMoment, ← integral_toReal hm.aemeasurable
    (ae_lt_top hm (Auxiliary47.offMoment_lt_top hb U k x).ne), ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases h : (clusterOff U ω x).Finite
  · obtain ⟨X, hX⟩ := h.exists_finset_coe
    simp [← hX, finLift_coe, volumeTest, sz]
  · simp [finLift, h, Set.Infinite.encard_eq h, k.ne_zero]

private theorem T_volume (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U A : Block) (k : ℕ+) :
    T L b U A (volumeTest k) = ∑ x ∈ Auxiliary47.attachCandidates L A,
      (attachWeight L A x : ℂ) * ((offMoment L b U k x).toReal : ℂ) := by
  rw [siteT hb U A _ (fun x _ => lint hb zero_le_one
    (fun X => by simpa only [one_mul] using volumeTest_bound (k : ℕ) X) U x)]
  simp_rw [integral_offMoment hb]
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro x hx hn
  have hu : x ∈ U := by simpa [sites, hx] using hn
  simp [offMoment_of_mem L b hu k.ne_zero]

private theorem inc_volume (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U A X : Block) (k : ℕ+) :
    inc L b U A (volumeTest k) X = ∑ x ∈ sites L U A,
      (attachWeight L A x : ℂ) * (momentDeletionIncrement L b U X k x : ℂ) := by
  simp only [inc, T_volume hb, ← Finset.sum_sub_distrib, ← mul_sub,
    momentDeletionIncrement, Complex.ofReal_sub]
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro x hx hn
  have hu : x ∈ U := by simpa [sites, hx] using hn
  simp [offMoment_of_mem L b hu k.ne_zero,
    offMoment_of_mem L b (Finset.mem_union_left X hu) k.ne_zero]

private theorem sites_tsum {E : Type} [AddCommMonoid E] [TopologicalSpace E] [T2Space E]
    (L : ℕ) (U A : Block) (f : Site → E) (hf : ∀ x, attachWeight L A x = 0 → f x = 0) :
    (∑ x ∈ sites L U A, f x) = ∑' x : {x : Site // x ∉ U}, f x := by
  refine Eq.trans ?_ (tsum_subtype {x | x ∉ U} f).symm
  rw [sites, Finset.sum_filter]
  symm
  refine tsum_eq_sum (s := Auxiliary47.attachCandidates L A) (fun x hx => ?_) |>.trans ?_
  · simp [indicator_apply, hf _ (Auxiliary47.attachWeight_zero_of_notMem _ _ _ hx)]
  simp [indicator_apply]

private theorem deficit_eq (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Block) (a c : Site) (k : ℕ+) :
    F L b U {a} {c} (volumeTest 1) (volumeTest k) = (clockDeficit L b U 1 k a c : ℂ) := by
  have hbound (X : Block) : ‖test L b U {c} (volumeTest 1) (volumeTest k) X‖ ≤
      (2 * (sz ({c} : Block) * M L b k)) * sz X ^ 1 := by
    have hT (V : Block) := (series hL hb le_rfl V {c} zero_le_one
      (fun Y => by simpa only [one_mul] using volumeTest_bound (k : ℕ) Y)).2
    have h := mul_le_mul (volumeTest_bound 1 X)
      ((norm_sub_le ..).trans (add_le_add (hT U) (hT (U ∪ X)))) (norm_nonneg _)
      (pow_nonneg (sz_nonneg _) _)
    rw [test, norm_mul]
    exact h.trans_eq (by ring)
  rw [F, siteT hb U {a} _ (fun x _ => lint hb
    (by have := mp L b k; have := sz_nonneg ({c} : Block); positivity) hbound U x)]
  unfold clockDeficit F18.contactSum
  rw [sites_tsum L U {a} _ (fun x hx => by simp [hx]), Complex.ofReal_tsum]
  refine tsum_congr fun x => ?_
  have hsum := sites_tsum L U {c}
    (fun y => attachWeight L {a} x * attachWeight L {c} y * offDeficit L b U 1 k x y)
    (fun y hy => by simp [hy])
  have hcontact (u y : Site) : attachWeight L {u} y = interaction L (y - u) := by
    simp [attachWeight]
  simp only [hcontact] at hsum
  simp only [show (↑(1 : ℕ+) : ℕ) = 1 from rfl]
  rw [← hsum]
  have ho (y : Site) := exterior_deficit_by_root_exposure_of_inputs cluster_conditioning_indep
    L b hb U x y k 0
  have hm (y : Site) : (offDeficit L b U 1 k x y : ℂ) =
      ∫ ω, finLift (fun X => volumeTest 1 X *
        (momentDeletionIncrement L b U X k y : ℂ)) (clusterOff U ω x) ∂percolationMeasure L b := by
    rw [ho y |>.2.2.2.2.1, ← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun ω => by
      by_cases h : (clusterOff U ω x).Finite
      · obtain ⟨X, hX⟩ := h.exists_finset_coe
        simp [← hX, finLift_coe, volumeTest, sz]
      · simp [finLift, h])
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, hm, hcontact]
  congr 1
  have he : (fun ω => finLift (test L b U {c} (volumeTest 1) (volumeTest k))
      (clusterOff U ω x)) = fun ω => ∑ y ∈ sites L U {c},
        (attachWeight L {c} y : ℂ) * finLift (fun X => volumeTest 1 X *
          (momentDeletionIncrement L b U X k y : ℂ)) (clusterOff U ω x) := by
    funext ω
    by_cases h : (clusterOff U ω x).Finite
    · obtain ⟨X, hX⟩ := h.exists_finset_coe
      rw [← hX]
      simp [finLift_coe, test, inc_volume hb, Finset.mul_sum, mul_left_comm]
    · simp [finLift, h]
  rw [he, integral_finsetSum]
  · simp [integral_const_mul, attachWeight]
  · intro y _
    have hi := (ho y).2.1
    refine (hi.ofReal.const_mul (attachWeight L {c} y : ℂ)).congr (ae_of_all _ fun ω => ?_)
    by_cases h : (clusterOff U ω x).Finite
    · obtain ⟨X, hX⟩ := h.exists_finset_coe
      simp [← hX, finLift_coe, volumeTest, sz]
    · simp [finLift, h]

open Auxiliary629 Auxiliary671
open TreeWitnesses (toBonds mem_toBonds)

variable {β : ℝ≥0}

private theorem weighted_meas (T : Finset Site → Config → ℝ) (hT : ∀ F, Measurable (T F)) :
    Measurable (weighted (fun ω => finLift (fun F => T F ω))) := by
  have hp := Auxiliary631.measurable_finLift_cluster (fun F ω => ENNReal.ofReal (T F ω))
    (fun F => (hT F).ennreal_ofReal)
  have hn := Auxiliary631.measurable_finLift_cluster (fun F ω => ENNReal.ofReal (-T F ω))
    (fun F => (hT F).neg.ennreal_ofReal)
  unfold weighted
  refine Measurable.div ?_ measurable_encard_cluster.ennreal_toReal
  convert hp.ennreal_toReal.sub hn.ennreal_toReal using 1
  funext ω
  by_cases h : (cluster ω 0).Finite
  · simp only [finLift, h, dite_true, Pi.sub_apply]
    exact (pos_sub (fun _ => T h.toFinset ω) 0).symm
  · simp [finLift, h]

@[expose] def seedObservable (g : Block → Site → Site → ℝ) (φ : ℕ → ℝ) := weighted (fun ω => finLift fun U => ∑ a ∈ U, ∑ c ∈ U, g U a c * φ (pivotalDist ω a c))
private def jump (f : Config → ℝ) (ω : Config) (e : Bond) := if ω e then f ω - f (Function.update ω e false) else 0
private def jumps (f : Config → ℝ) (ω : Config) := ∑' e, jump f ω e
theorem obs_meas (g : Block → Site → Site → ℝ) (φ : ℕ → ℝ) : Measurable (seedObservable g φ) :=
  weighted_meas _ fun _U => Finset.measurable_fun_sum _ fun a _ =>
    Finset.measurable_fun_sum _ fun c _ => (Auxiliary631.measurable_phi_pivotalDist φ a c).const_mul _
private theorem jumps_meas {f : Config → ℝ} (hf : Measurable f) : Measurable (jumps f) := Measurable.tsum fun e => Measurable.ite (Auxiliary631.ms_open e)
    (hf.sub (hf.comp (Auxiliary631.measurable_update_const e false))) measurable_const
private def extend (S : Finset Bond) (w : S → Bool) (e : Bond) : Bool := if h : e ∈ S then w ⟨e,h⟩ else false
private theorem jumps_ext (f : Config → ℝ) (S : Finset Bond) (w : S → Bool) : jumps f (extend S w) = ∑ e : S, if w e then
      f (extend S w) - f (extend S (Function.update w e false)) else 0 := by
  rw [jumps, tsum_eq_sum (s := S) (fun e he => by simp [jump,extend,he]), ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : Function.update (extend S w) e.val false = extend S (Function.update w e false) := by
    funext d; by_cases hd : d = e.val
    · subst d; simp [extend]
    simp only [Function.update_of_ne hd,extend]; split
    · rw [Function.update_of_ne (by exact fun h => hd (congrArg Subtype.val h))]
    rfl
  simp [jump,h,extend,e.property]
private theorem finite_formula (S : Finset Bond) (hs : ∀ e ∈ S, bondRate L e = entryJ L) (f : Config → ℝ) (x : ℝ) (hx : 0 ≤ x) :
    (∫ ω, f (extend S (S.restrict ω)) ∂percolationMeasure L x.toNNReal) = ∑ w : S → Bool, (∏ e : S, if w e then 1 - Real.exp (-(x * entryJ L))
        else Real.exp (-(x * entryJ L))) * f (extend S w) := by
  have he := Auxiliary877.finite_projection_expectation (Function.Embedding.subtype (· ∈ S)) L x hx (fun w => f (extend S w))
  refine he.trans ?_
  simp only [PercLib.Probability.FiniteProfile.expectation, PercLib.Probability.FiniteProfile.weight,
    Function.Embedding.subtype_apply, fun e : S => hs e e.property, neg_mul, sub_sub_cancel]
  exact Finset.sum_congr (by ext; simp) fun _ _ => mul_comm _ _

-- Differentiate the finite law with the mark fixed, then add the derivative of the mark.
private theorem finite_derivative (hL : 1 ≤ L) (hp : 0 < β) (S : Finset Bond) (hs : ∀ e ∈ S, bondRate L e = entryJ L)
    (f df : ℝ → Config → ℝ) (hf : ∀ ω, HasDerivAt (fun x => f x ω) (df β ω) (β : ℝ)) :
    HasDerivAt (fun x : ℝ => ∫ ω, f x (extend S (S.restrict ω)) ∂percolationMeasure L x.toNNReal)
      (∫ ω, (df β + switchingFactor L β • jumps (f β)) (extend S (S.restrict ω)) ∂percolationMeasure L β) (β : ℝ) := by
  let W (x : ℝ) (w : S → Bool) : ℝ :=
    ∏ e : S, if w e then 1 - Real.exp (-(x * entryJ L)) else Real.exp (-(x * entryJ L))
  let a := switchingFactor L β; let V := fun x : ℝ => ∑ w, W x w * f β (extend S w)
  have hV : HasDerivAt V (a * ∑ w, W β w * jumps (f β) (extend S w)) (β : ℝ) := by
    have h := clock_finite_open_bond_expectation_derivative_of_inputs.{0} (fun _ _ _ J hJ F _ h => merger_generator_deriv J hJ F h)
      (fun _ hL _ h₀ hb => switching_lemma_of_inputs (fun _ h _ hx z => twoPoint_deriv_pivotal h hx z) hL h₀ hb)
      hL S hs (fun w => f β (extend S w)) hp
    refine h.congr_deriv ?_; rw [Finset.sum_comm]; simp only [jumps_ext, Finset.mul_sum, a, W]
  have hd (w : S → Bool) : DifferentiableAt ℝ (fun x => W x w) (β : ℝ) := by
    unfold W; apply DifferentiableAt.fun_finsetProd; intro e _; split <;> fun_prop
  have hd' := HasDerivAt.fun_sum (u := Finset.univ) fun w _ =>
    (hd w).hasDerivAt.mul ((hf (extend S w)).sub_const (f β (extend S w)))
  refine ((hV.add hd').congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds (NNReal.coe_pos.mpr hp)] with x hx
    rw [finite_formula S hs _ x hx.le]; simp only [V, W, Pi.mul_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  · have he := finite_formula S hs (df β + a • jumps (f β)) β β.coe_nonneg
    rw [Real.toNNReal_coe] at he; rw [he,Finset.mul_sum,← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,W]; ring

-- Agreement is needed only on the induced graph of the dominating cluster.
private def Agree (q f g : Config) : Prop := ∀ a ∈ cluster q 0, ∀ c ∈ cluster q 0, ∀ h : a ≠ c,
    f ⟨s(a,c),Sym2.mk_isDiag_iff.not.mpr h⟩ = g ⟨s(a,c),Sym2.mk_isDiag_iff.not.mpr h⟩
private theorem obs_eq {f g q : Config} (hf : f ≤ q) (hg : g ≤ q) (ha : Agree q f g)
    (k : Block → Site → Site → ℝ) (φ : ℕ → ℝ) : seedObservable k φ f = seedObservable k φ g := by
  rw [seedObservable,weighted,weighted,cluster_agree hf hg 0 ha]; by_cases h : (cluster g 0).Finite
  · obtain ⟨F,hF⟩ := h.exists_finset_coe
    rw [← hF,finLift_coe,finLift_coe]; congr 1; refine Finset.sum_congr rfl fun a ha' => Finset.sum_congr rfl fun c _ => ?_
    have hm : a ∈ cluster q 0 := cluster_mono hg _ (hF ▸ (show a ∈ (F : Set Site) from ha'))
    rw [pivotal_agree hf hg a c (by rw [cluster_eq_of_mem hm]; exact ha)]
  simp [finLift,h]
private theorem update_le (f : Config) (e : Bond) : Function.update f e false ≤ f := by
  intro d; by_cases h : d = e <;> simp [h]
private theorem jumps_eq {q f : Config} (hf : f ≤ q) {U : Block} (hu : cluster q 0 = ↑U) (k : Block → Site → Site → ℝ) (φ : ℕ → ℝ) :
    jumps (seedObservable k φ) f = ∑ e ∈ toBonds U.sym2, jump (seedObservable k φ) f e := by
  refine tsum_eq_sum fun e he => ?_
  have ha : Agree q f (Function.update f e false) := by
    intro a ha c hc h
    symm
    apply Function.update_of_ne; intro he'; subst e; rw [hu] at ha hc; exact he (mem_toBonds.mpr (Finset.mk_mem_sym2_iff.mpr ⟨ha,hc⟩))
  simp [jump,obs_eq hf ((update_le f e).trans hf) ha k φ]

private theorem card_pos_of_cluster {q : Config} {U : Block} (hu : cluster q 0 = ↑U) :
    1 ≤ sz U := by
  exact_mod_cast Finset.card_pos.mpr (show U.Nonempty from
    ⟨0, by rw [← Finset.mem_coe, ← hu]; exact mem_cluster_self ..⟩)

theorem obs_bound {q f : Config} (hf : f ≤ q) {U : Block} (hu : cluster q 0 = ↑U)
    {w : Block → Site → Site → ℝ} {ψ : ℕ → ℝ} {C D : ℝ} {d j : ℕ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hw : ∀ F a c, |w F a c| ≤ C * sz F ^ d)
    (hψ : ∀ n, |ψ n| ≤ D * (n : ℝ) ^ j) :
    ‖seedObservable w ψ f‖ ≤ sz U ^ (d+j+1) * (C*D) := by
  have hsub := cluster_mono hf 0
  rw [hu] at hsub
  obtain ⟨F,hF⟩ := (U.finite_toSet.subset hsub).exists_finset_coe
  have hp : 0 < sz F := lt_of_lt_of_le zero_lt_one (card_pos_of_cluster hF.symm)
  have hFU : sz F ≤ sz U := Nat.cast_le.mpr
    (Finset.card_le_card (by rw [← Finset.coe_subset,hF]; exact hsub))
  rw [seedObservable, weighted, ← hF, finLift_coe, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, ENNReal.toReal_natCast, norm_div, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _a ∈ F, ∑ _c ∈ F, ((C * sz F ^ d) * (D * sz F ^ j)) := by
      refine Finset.sum_le_sum fun a ha => (norm_sum_le ..).trans (Finset.sum_le_sum fun c hc => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hw ..) ((hψ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast pivotal_le_card hF.symm ha hc) _) hD))
        (abs_nonneg _) (mul_nonneg hC (pow_nonneg hp.le _))
    _ = (sz F ^ (d+j+1) * (C*D)) * sz F := by simp [sz, pow_add]; ring
    _ ≤ _ := by gcongr
private theorem jumps_bound {q f : Config} (hf : f ≤ q) {U : Block} (hu : cluster q 0 = ↑U)
    {w : Block → Site → Site → ℝ} {ψ : ℕ → ℝ} {C D : ℝ} {d j : ℕ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hw : ∀ F a c, |w F a c| ≤ C * sz F ^ d)
    (hψ : ∀ n, |ψ n| ≤ D * (n : ℝ) ^ j) :
    ‖jumps (seedObservable w ψ) f‖ ≤ sz U ^ (d+j+3) * (2*C*D) := by
  rw [jumps_eq hf hu]
  refine (norm_sum_le ..).trans ?_
  have hb := obs_bound hf hu hC hD hw hψ
  have hn := sz_nonneg U
  calc
    _ ≤ ∑ _e ∈ toBonds U.sym2, 2 * (sz U ^ (d+j+1) * (C*D)) := by
      refine Finset.sum_le_sum fun e _ => ?_
      unfold jump
      split
      · rw [two_mul]
        exact (norm_sub_le ..).trans (add_le_add hb (obs_bound ((update_le f e).trans hf) hu hC hD hw hψ))
      rw [norm_zero]
      positivity
    _ ≤ sz U ^ 2 * (2 * (sz U ^ (d+j+1) * (C*D))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      rw [toBonds, Finset.card_subtype, sz, ← Nat.cast_pow]
      exact Nat.cast_le.mpr ((Finset.card_filter_le ..).trans (by
        rw [Finset.sym2_eq_image, pow_two, ← Finset.card_product]
        exact Finset.card_image_le))
    _ = _ := by rw [show d+j+3 = 2+(d+j+1) by omega, pow_add]; ring

private def active (L : ℕ) (S : Finset Bond) := S.filter (fun e => bondRate L e = entryJ L)
private def mask (S : Finset Bond) (ω : Config) := extend S (S.restrict ω)
private theorem projector (S : Finset Bond) : Measurable (mask S) := by
  refine measurable_pi_iff.mpr fun e => ?_; by_cases h : e ∈ S
  · simpa [mask,extend,h,Finset.restrict] using (measurable_pi_apply (X := fun _ : Bond => Bool) e)
  simp only [mask,extend,h,dite_false]; exact measurable_const
private theorem obs_limit {ι : Type} {l : Filter ι} {v : ι → ℝ≥0} {q g : Config} {f : ι → Config}
    (hg : g ≤ q) (hf : ∀ᶠ i in l, f i ≤ q) (ha : ∀ e, ∀ᶠ i in l, f i e = g e)
    (hfin : (cluster q 0).Finite) {k : ℝ≥0 → Block → Site → Site → ℝ}
    (hk : ∀ U a c, Tendsto (fun i => k (v i) U a c) l (𝓝 (k β U a c))) (φ : ℕ → ℝ) :
    Tendsto (fun i => seedObservable (k (v i)) φ (f i)) l (𝓝 (seedObservable (k β) φ g)) := by
  have h : Tendsto (fun i => seedObservable (k (v i)) φ g) l (𝓝 (seedObservable (k β) φ g)) := by
    obtain ⟨U,hu⟩ := (hfin.subset (cluster_mono hg 0)).exists_finset_coe; simp only [seedObservable,weighted,← hu,finLift_coe]
    exact (tendsto_finsetSum _ (fun a _ => tendsto_finsetSum _ (fun c _ =>
      (hk U a c).mul_const _))).div_const _
  refine h.congr' ?_; filter_upwards [hf,eventually_agree hfin ha] with i hi ha'; exact (obs_eq hi hg ha' _ _).symm
private theorem jumps_limit {ι : Type} {l : Filter ι} {v : ι → ℝ≥0} {q g : Config} {f : ι → Config}
    (hg : g ≤ q) (hf : ∀ᶠ i in l, f i ≤ q) (ha : ∀ e, ∀ᶠ i in l, f i e = g e)
    (hfin : (cluster q 0).Finite) {k : ℝ≥0 → Block → Site → Site → ℝ}
    (hk : ∀ U a c, Tendsto (fun i => k (v i) U a c) l (𝓝 (k β U a c))) (φ : ℕ → ℝ) :
    Tendsto (fun i => jumps (seedObservable (k (v i)) φ) (f i)) l (𝓝 (jumps (seedObservable (k β) φ) g)) := by
  obtain ⟨U,hu⟩ := hfin.exists_finset_coe; rw [jumps_eq hg hu.symm]
  refine Tendsto.congr' (f₁ := fun i => ∑ e ∈ toBonds U.sym2, jump (seedObservable (k (v i)) φ) (f i) e)
    (hf.mono fun i hi => (jumps_eq hi hu.symm _ _).symm) (tendsto_finsetSum _ fun e _ => ?_)
  have hl := obs_limit hg hf ha hfin hk φ
  have hr := obs_limit (f := fun i => Function.update (f i) e false) ((update_le g e).trans hg) (hf.mono fun i hi => (update_le _ _).trans hi)
    (fun d => (ha d).mono fun i hi => by by_cases h : d = e <;> simp [h, hi]) hfin hk φ
  by_cases h : g e = true
  · rw [jump, ite_eq_left h]
    exact (hl.sub hr).congr' ((ha e).mono fun i hi => by simp [jump,hi,h])
  simp only [jump, h]; exact tendsto_const_nhds.congr' ((ha e).mono fun i hi => by simp [hi,h])

-- The common threshold coupling stabilizes each bond as the finite set increases.
private theorem cut_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {v : ι → ℝ≥0} {S : ι → Finset Bond} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : β ≤ t)
    (hv : Tendsto v l (𝓝 β)) (hvt : ∀ᶠ i in l, v i ≤ t) (hs : Tendsto S l atTop)
    (F : ℝ≥0 → Config → ℝ) (hm : ∀ b, Measurable (F b)) (C : ℝ) (k : ℕ)
    (hb : ∀ᶠ i in l, ∀ q f : Config, f ≤ q → ∀ U : Block, cluster q 0 = ↑U → ‖F (v i) f‖ ≤ sz U ^ k * C)
    (hc : ∀ q g : Config, ∀ f : ι → Config, g ≤ q → (∀ᶠ i in l, f i ≤ q) → (∀ e, ∀ᶠ i in l, f i e = g e) → (cluster q 0).Finite →
      Tendsto (fun i => F (v i) (f i)) l (𝓝 (F β g))) :
    Tendsto (fun i => ∫ ω, F (v i) (mask (active L (S i)) ω) ∂percolationMeasure L (v i)) l (𝓝 (∫ ω, F β ω ∂percolationMeasure L β)) := by
  have he (b : ℝ≥0) (B : Config → ℝ) (h : Measurable B) :
      (∫ ω, B ω ∂percolationMeasure L b) = ∫ u, B (threshold L b u) ∂clockLaw := by
    rw [← (threshold_law L b).map_eq]; exact integral_map (threshold_law L b).measurable.aemeasurable h.aestronglyMeasurable
  simp_rw [he β _ (hm β),fun i => he (v i) (fun ω => F (v i) (mask (active L (S i)) ω)) ((hm (v i)).comp (projector (active L (S i))))]
  have hq (u : Clocks) : ∀ᶠ i in l,
      mask (active L (S i)) (threshold L (v i) u) ≤ threshold L t u := by
    filter_upwards [hvt] with i hi e; simp only [mask,extend]; split
    · exact threshold_mono L hi u e
    exact Bool.false_le _
  have ha := (threshold_law L t).quasiMeasurePreserving.ae (Auxiliary45.ae_all_clusters_finite ht)
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ((cluster (threshold L t u) 0).encard : ℝ≥0∞).toReal ^ k * C)
  · exact Eventually.of_forall fun i =>
      ((hm _).comp ((projector _).comp (threshold_law L _).measurable)).aestronglyMeasurable
  · filter_upwards [hb,hvt] with i hi hi'
    filter_upwards [ha] with u hu; obtain ⟨U,hU⟩ := (hu 0).exists_finset_coe
    have hle : mask (active L (S i)) (threshold L (v i) u) ≤ threshold L t u := by
      intro e; simp only [mask,extend]; split
      · exact threshold_mono L hi' u e
      exact Bool.false_le _
    simpa [← hU, sz] using hi _ _ hle U hU.symm
  · have h := integrable_toReal_of_lintegral_ne_top (measurable_encard_cluster.pow_const k).aemeasurable (volumeMoment_lt_top ht k).ne
    simpa [Function.comp_def] using ((threshold_law L t).integrable_comp_of_integrable h).mul_const C
  · have hr : ∀ᵐ ω ∂percolationMeasure L β, ∀ e, bondRate L e ≠ entryJ L → ω e = false := by
      rw [ae_all_iff]; intro e; rw [ae_all_iff]; exact Auxiliary631.ae_closed_of_rate_ne e
    filter_upwards [ha, clocks_ne L β, (threshold_law L β).quasiMeasurePreserving.ae hr] with u hu hn hr
    refine hc _ _ _ (threshold_mono L hbt u) (hq u) (fun e => ?_) (hu 0)
    filter_upwards [hs.eventually (eventually_ge_atTop {e}),threshold_stable hv L (hn e)] with i hi hi'
    have he : e ∈ S i := hi (Finset.mem_singleton_self _)
    by_cases h : bondRate L e = entryJ L <;> simp [mask,extend,active,he,h,Finset.restrict,hi',hr e]

private theorem removeCut {ι α E : Type} [PseudoMetricSpace E]
    {l : Filter ι} [l.NeBot] {m : Filter α} {F : ι → α → E} {g : α → E} {z : E}
    (h : Tendsto (fun p : ι × α => F p.1 p.2) (l ×ˢ m) (𝓝 z))
    (hg : ∀ᶠ a in m, Tendsto (fun i => F i a) l (𝓝 (g a))) :
    Tendsto g m (𝓝 z) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp (h (ε/2) (half_pos hε))
  filter_upwards [hB, hg] with x hx hgx
  have hd : ∀ᶠ i in l, dist (F i x) z ≤ ε/2 :=
    Filter.Eventually.mono (show ∀ᶠ i in l, i ∈ A from hA) fun i hi => (hAB (show (i,x) ∈ A ×ˢ B from ⟨hi,hx⟩)).le
  exact (le_of_tendsto (((continuous_id.dist continuous_const : Continuous fun x : E => dist x z).tendsto (g x)).comp hgx) hd).trans_lt (half_lt_self hε)

private theorem polynomialF_deriv_regular (hL : 1 ≤ L)
    (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (U A B : Block) {f g : Test} {j k : ℕ}
    (hf : ∀ X, ‖f X‖ ≤ sz X ^ j) (hg : ∀ X, ‖g X‖ ≤ sz X ^ k) :
    ContinuousOn (fun v => dF L v U A B f g) (Iic t) ∧
      ∀ b ≤ t, ‖dF L b U A B f g‖ ≤
        ((2 * (sz B * M L t k) * (2 ^ j + 1) * M L t j * (sz A * M L t (j+1)) +
          2 * (sz A * M L t j) * (2 ^ k + 1) * M L t k * (sz B * M L t (k+1))) +
          (sz B * M L t k) * (sz A * M L t (j+1))) := by
  have hh (v : ℝ≥0) (hv : v ≤ t) :=
    (polynomialF (v := fun _ => v) hL ht hv tendsto_const_nhds
      (Eventually.of_forall fun _ => hv) tendsto_id U A B hf hg).2
  refine ⟨fun b hb => ?_, fun b hb => (hh b hb).bound_limit⟩
  refine removeCut (ι := Finset Block) (l := atTop) ?_
    (Filter.Eventually.mono self_mem_nhdsWithin fun v hv => (hh v hv).tendsto)
  exact (polynomialF (v := Prod.snd) hL ht hb (tendsto_snd.mono_right nhdsWithin_le_nhds)
    (tendsto_snd.eventually self_mem_nhdsWithin) tendsto_fst U A B hf hg).2.tendsto
-- The real derivative kernel is continuous and uniformly bounded up to a subcritical ceiling.
theorem deficitRegular (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (k : ℕ+) :
    ∃ (C : ℝ) (D : ℝ≥0 → Block → Site → Site → ℝ), 0 ≤ C ∧
      (∀ U a c, ContinuousOn (fun b => D b U a c) (Iic t)) ∧
      (∀ b ≤ t, ∀ U a c, |D b U a c| ≤ C) ∧
      ∀ b ≤ t, 0 < b → ∀ U a c,
        HasDerivAt (fun x : ℝ => clockDeficit L x.toNNReal U 1 k a c) (D b U a c) (b : ℝ) := by
  let R (b : ℝ≥0) (U : Block) (a c : Site) :=
    dF L b U {a} {c} (volumeTest 1) (volumeTest k)
  let C := 2 * (1 * M L t k) * (2 ^ (1 : ℕ) + 1) * M L t 1 * (1 * M L t 2) +
    2 * (1 * M L t 1) * (2 ^ (k : ℕ) + 1) * M L t k * (1 * M L t ((k : ℕ)+1)) +
    (1 * M L t k) * (1 * M L t 2)
  have hR U (a c : Site) := polynomialF_deriv_regular hL ht U {a} {c}
    (volumeTest_bound 1) (volumeTest_bound (k : ℕ))
  refine ⟨C, fun b U a c => (R b U a c).re, ?_, fun U a c =>
    Complex.continuous_re.comp_continuousOn (hR U a c).1, fun b hb U a c => ?_, ?_⟩
  · have := mp L t 1
    have := mp L t 2
    have := mp L t k
    have := mp L t ((k : ℕ)+1)
    unfold C
    positivity
  · exact (Complex.abs_re_le_norm _).trans (by simpa only [C, R, sz, Finset.card_singleton, Nat.cast_one, show 1 + 1 = (2 : ℕ) from rfl]
      using ((hR U a c).2 b hb))
  · intro b hb hp U a c
    have h := derivePolynomialF hL hp (subcrit hb ht) U {a} {c} (volumeTest_bound 1) (volumeTest_bound (k : ℕ))
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h).congr_of_eventuallyEq ?_
    have hnb : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using subcrit hb ht
    filter_upwards [(ENNReal.continuous_ofReal.tendsto (b : ℝ)).eventually (gt_mem_nhds hnb)] with x hx
    simp [deficit_eq hL (show (x.toNNReal : ℝ≥0∞) < criticalIntensity L from hx)]

theorem deficit_nonneg (hb : (b : ℝ≥0∞) < criticalIntensity L) (U : Block)
    (a c : Site) (k : ℕ+) : 0 ≤ clockDeficit L b U 1 k a c := by
  unfold clockDeficit F18.contactSum
  exact tsum_nonneg fun x => tsum_nonneg fun y => mul_nonneg
    (mul_nonneg (Bridge.interaction_nonneg L _) (Bridge.interaction_nonneg L _))
    (Auxiliary47.offDeficit_nonneg hb U _ _ (by simp) k.pos x y)
-- Bochner integrals of continuous marked seed weights converge as the cut is removed.
private theorem obsCut {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {v : ι → ℝ≥0} {S : ι → Finset Bond} (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hbt : b ≤ t) (hv : Tendsto v l (𝓝 b)) (hvt : ∀ᶠ i in l, v i ≤ t) (hS : Tendsto S l atTop)
    {w : ℝ≥0 → Block → Site → Site → ℝ} {ψ : ℕ → ℝ} {C D : ℝ} {d j : ℕ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hw : ∀ a ≤ t, ∀ F x y, |w a F x y| ≤ C * sz F ^ d)
    (hc : ∀ F x y, Tendsto (fun i => w (v i) F x y) l (𝓝 (w b F x y)))
    (hψ : ∀ n, |ψ n| ≤ D * (n : ℝ) ^ j) :
    Tendsto (fun i => ∫ ω, seedObservable (w (v i)) ψ (mask (active L (S i)) ω)
      ∂percolationMeasure L (v i)) l
      (𝓝 (∫ ω, seedObservable (w b) ψ ω ∂percolationMeasure L b)) :=
  cut_limit ht hbt hv hvt hS _ (fun _ => obs_meas ..) (C*D) (d+j+1)
    (hvt.mono fun _ hi _ _ hf _ hu => obs_bound hf hu hC hD (hw _ hi) hψ)
    fun _ _ _ hg hf ha hfin => obs_limit hg hf ha hfin hc ψ

theorem seedContinuous (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {w : ℝ≥0 → Block → Site → Site → ℝ} {ψ : ℕ → ℝ} {C D : ℝ} {d j : ℕ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hw : ∀ a ≤ t, ∀ F x y, |w a F x y| ≤ C * sz F ^ d)
    (hc : ∀ F x y, ContinuousOn (fun a => w a F x y) (Iic t))
    (hψ : ∀ n, |ψ n| ≤ D * (n : ℝ) ^ j) :
    ContinuousOn (fun a => ∫ ω, seedObservable (w a) ψ ω ∂percolationMeasure L a) (Iic t) := by
  intro b hb
  have hh (a : ℝ≥0) (ha : a ≤ t) := obsCut (v := fun _ => a) ht ha tendsto_const_nhds
    (Eventually.of_forall fun _ => ha) tendsto_id hC hD hw (fun _ _ _ => tendsto_const_nhds) hψ
  refine removeCut (ι := Finset Bond) (l := atTop) ?_
    (Filter.Eventually.mono self_mem_nhdsWithin fun a ha => hh a ha)
  exact obsCut ht hb (tendsto_snd.mono_right nhdsWithin_le_nhds)
    (tendsto_snd.eventually self_mem_nhdsWithin) tendsto_fst hC hD hw
    (fun F x y => (hc F x y b hb).tendsto.comp tendsto_snd) hψ
private def seedRate (L : ℕ) (ψ : ℕ → ℝ) (w dw : ℝ≥0 → Block → Site → Site → ℝ)
    (a : ℝ≥0) : Config → ℝ :=
  seedObservable (dw a) ψ + switchingFactor L a • jumps (seedObservable (w a) ψ)

private theorem rateCut {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {v : ι → ℝ≥0} {S : ι → Finset Bond} (hL : 1 ≤ L) (hp : 0 < b)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (hv : Tendsto v l (𝓝 b)) (hvt : ∀ᶠ i in l, v i ≤ t) (hS : Tendsto S l atTop)
    {w dw : ℝ≥0 → Block → Site → Site → ℝ} {ψ : ℕ → ℝ} {C C' D : ℝ} {d j : ℕ}
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hD : 0 ≤ D)
    (hw : ∀ a ≤ t, ∀ F x y, |w a F x y| ≤ C * sz F ^ d)
    (hdw : ∀ a ≤ t, ∀ F x y, |dw a F x y| ≤ C' * sz F ^ d)
    (hc : ∀ F x y, Tendsto (fun i => w (v i) F x y) l (𝓝 (w b F x y)))
    (hdc : ∀ F x y, Tendsto (fun i => dw (v i) F x y) l (𝓝 (dw b F x y)))
    (hψ : ∀ n, |ψ n| ≤ D * (n : ℝ) ^ j) :
    Tendsto (fun i => ∫ ω, seedRate L ψ w dw (v i) (mask (active L (S i)) ω)
      ∂percolationMeasure L (v i)) l (𝓝 (∫ ω, seedRate L ψ w dw b ω ∂percolationMeasure L b)) := by
  have ha : Tendsto (fun i => switchingFactor L (v i)) l (𝓝 (switchingFactor L b)) :=
    tendsto_const_nhds.div (((((NNReal.continuous_coe.tendsto _).comp hv).mul_const (entryJ L)).rexp).sub_const _)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hp) (entryJ_pos hL)))).ne'
  let A := ‖switchingFactor L b‖ + 1
  refine cut_limit ht hbt hv hvt hS (seedRate L ψ w dw) (fun _ => (obs_meas ..).add
    ((jumps_meas (obs_meas ..)).const_smul _)) (C'*D + A*(2*C*D)) (d+j+3) ?_ ?_
  · filter_upwards [hvt, ha.norm.eventually (gt_mem_nhds (show ‖switchingFactor L b‖ < A by
      unfold A; linarith))] with i hi hi' q f hf U hu
    have h1 := card_pos_of_cluster hu
    have hexp : d+j+1 ≤ d+j+3 := by omega
    rw [seedRate, Pi.add_apply, Pi.smul_apply, mul_add, mul_left_comm _ A]
    refine (norm_add_le ..).trans (add_le_add ((obs_bound hf hu hC' hD (hdw _ hi) hψ).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hexp) (mul_nonneg hC' hD))) ?_)
    rw [norm_smul]
    exact mul_le_mul hi'.le (jumps_bound hf hu hC hD (hw _ hi) hψ)
      (norm_nonneg _) ((norm_nonneg _).trans hi'.le)
  · intro q g f hg hf hh hfin
    exact (obs_limit hg hf hh hfin hdc ψ).add (ha.smul (jumps_limit hg hf hh hfin hc ψ))

private theorem seedRateContinuous (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {w dw : ℝ≥0 → Block → Site → Site → ℝ} {ψ : ℕ → ℝ} {C C' D : ℝ} {d j : ℕ}
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hD : 0 ≤ D)
    (hw : ∀ a ≤ t, ∀ F x y, |w a F x y| ≤ C * sz F ^ d)
    (hdw : ∀ a ≤ t, ∀ F x y, |dw a F x y| ≤ C' * sz F ^ d)
    (hc : ∀ F x y, ContinuousOn (fun a => w a F x y) (Iic t))
    (hdc : ∀ F x y, ContinuousOn (fun a => dw a F x y) (Iic t))
    (hψ : ∀ n, |ψ n| ≤ D * (n : ℝ) ^ j) :
    ContinuousOn (fun a : ℝ => ∫ ω, seedRate L ψ w dw a.toNNReal ω
      ∂percolationMeasure L a.toNNReal) (Ioo 0 (t : ℝ)) := by
  let I := Ioo (0 : ℝ) (t : ℝ)
  have hi (x : ℝ) (hx : x ∈ I) : x.toNNReal ≤ t := by
    simpa using Real.toNNReal_le_toNNReal (show x < (t : ℝ) from hx.2).le
  intro a ha
  have hx (x : ℝ) (hx : x ∈ I) :=
    rateCut (v := fun _ => x.toNNReal) hL (Real.toNNReal_pos.mpr hx.1) ht (hi x hx)
      tendsto_const_nhds (Eventually.of_forall fun _ => hi x hx) tendsto_id
      hC hC' hD hw hdw (fun _ _ _ => tendsto_const_nhds) (fun _ _ _ => tendsto_const_nhds) hψ
  refine removeCut (ι := Finset Bond) (l := atTop) ?_
    (Filter.Eventually.mono self_mem_nhdsWithin hx)
  have hv : Tendsto (fun i : Finset Bond × ℝ => i.2.toNNReal) (atTop ×ˢ 𝓝[I] a) (𝓝 a.toNNReal) :=
    (continuous_real_toNNReal.tendsto a).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
  have hvt : ∀ᶠ i : Finset Bond × ℝ in atTop ×ˢ 𝓝[I] a, i.2.toNNReal ≤ t :=
      tendsto_snd.eventually (Filter.Eventually.mono self_mem_nhdsWithin hi)
  exact rateCut hL (Real.toNNReal_pos.mpr ha.1) ht (hi a ha) hv hvt tendsto_fst hC hC' hD hw hdw
    (fun F x y => (hc F x y _ (hi a ha)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hv,hvt⟩))
    (fun F x y => (hdc F x y _ (hi a ha)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hv,hvt⟩)) hψ

theorem seedDifferentiable (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {w dw : ℝ≥0 → Block → Site → Site → ℝ} {ψ : ℕ → ℝ} {C C' D : ℝ} {d j : ℕ}
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hD : 0 ≤ D)
    (hw : ∀ a ≤ t, ∀ F x y, |w a F x y| ≤ C * sz F ^ d)
    (hdw : ∀ a ≤ t, ∀ F x y, |dw a F x y| ≤ C' * sz F ^ d)
    (hc : ∀ F x y, ContinuousOn (fun a => w a F x y) (Iic t))
    (hdc : ∀ F x y, ContinuousOn (fun a => dw a F x y) (Iic t))
    (hder : ∀ a ≤ t, 0 < a → ∀ F x y,
      HasDerivAt (fun z : ℝ => w z.toNNReal F x y) (dw a F x y) (a : ℝ))
    (hψ : ∀ n, |ψ n| ≤ D * (n : ℝ) ^ j) :
    let Q := fun z : ℝ => ∫ ω, seedObservable (w z.toNNReal) ψ ω ∂percolationMeasure L z.toNNReal
    (∀ a ∈ Ioo (0 : ℝ) (t : ℝ), DifferentiableAt ℝ Q a) ∧
      ContinuousOn (deriv Q) (Ioo 0 (t : ℝ)) := by
  intro Q
  let I := Ioo (0 : ℝ) (t : ℝ)
  have hi (x : ℝ) (hx : x ∈ I) : x.toNNReal ≤ t := by
    simpa using Real.toNNReal_le_toNNReal (show x < (t : ℝ) from hx.2).le
  have hd (a : ℝ) (ha : a ∈ I) :
      HasDerivAt Q (∫ ω, seedRate L ψ w dw a.toNNReal ω ∂percolationMeasure L a.toNNReal) a := by
    let B (f : ℝ≥0 → Config → ℝ) (S : Finset Bond) (x : ℝ) :=
      ∫ ω, f x.toNNReal (mask (active L S) ω) ∂percolationMeasure L x.toNNReal
    refine HasDerivWithinAt.hasDerivAt (s := I) ?_ (Ioo_mem_nhds ha.1 ha.2)
    refine Auxiliary875.derivative_limit (l := atTop) I (convex_Ioo ..) a ha
      (B (fun z => seedObservable (w z) ψ)) (B (seedRate L ψ w dw)) _ _ ?_ ?_ ?_
    · intro S x hx
      have h₀ := Real.toNNReal_pos.mpr (show 0 < x from hx.1)
      have hmark (ω : Config) :
          HasDerivAt (fun x => seedObservable (w x.toNNReal) ψ ω)
            (seedObservable (dw x.toNNReal) ψ ω) (x.toNNReal : ℝ) := by
        by_cases h : (cluster ω 0).Finite
        · obtain ⟨F, hF⟩ := h.exists_finset_coe
          simp only [seedObservable, weighted, ← hF, finLift_coe]
          exact (HasDerivAt.fun_sum fun u _ => HasDerivAt.fun_sum fun v _ =>
            (hder _ (hi x hx) h₀ F u v).mul_const _).div_const _
        simp [seedObservable, weighted, finLift, h, hasDerivAt_const]
      have h := finite_derivative hL h₀ (active L S) (fun _ he => (Finset.mem_filter.mp he).2)
        (fun z => seedObservable (w z.toNNReal) ψ) (fun z => seedObservable (dw z.toNNReal) ψ)
        (by simpa only [Real.toNNReal_coe] using hmark)
      rw [Real.coe_toNNReal _ hx.1.le] at h
      exact h.hasDerivWithinAt
    · intro x hx
      exact obsCut (v := fun _ => x.toNNReal) ht (hi x hx) tendsto_const_nhds
        (Eventually.of_forall fun _ => hi x hx) tendsto_id hC hD hw (fun _ _ _ => tendsto_const_nhds) hψ
    · have hv : Tendsto (fun i : Finset Bond × ℝ => i.2.toNNReal) (atTop ×ˢ 𝓝[I] a) (𝓝 a.toNNReal) :=
        (continuous_real_toNNReal.tendsto a).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
      have hvt : ∀ᶠ i : Finset Bond × ℝ in atTop ×ˢ 𝓝[I] a, i.2.toNNReal ≤ t :=
      tendsto_snd.eventually (Filter.Eventually.mono self_mem_nhdsWithin hi)
      exact rateCut hL (Real.toNNReal_pos.mpr ha.1) ht (hi a ha) hv hvt tendsto_fst hC hC' hD hw hdw
        (fun F x y => (hc F x y _ (hi a ha)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hv,hvt⟩))
        (fun F x y => (hdc F x y _ (hi a ha)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hv,hvt⟩)) hψ
  exact ⟨fun a ha => (hd a ha).differentiableAt,
    (seedRateContinuous hL ht hC hC' hD hw hdw hc hdc hψ).congr fun a ha => (hd a ha).deriv⟩
