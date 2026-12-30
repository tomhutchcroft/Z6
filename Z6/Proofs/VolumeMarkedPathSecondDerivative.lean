module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.VolumeMarkedPathMarkedDerivative
import all Z6.Proofs.VolumeMarkedPathMarkedDerivative
import all Z6.Proofs.VolumeMarkedPathMarkedDerivativeAux
import all Z6.Proofs.PhasedOuterDerivativeLimitAux
import all Z6.Proofs.DeletedMeanPhasedAttachmentVolume
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivity
import all Z6.Proofs.PhasedDeficitPathInnerDerivative
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.DeletionLossAttachmentBounds
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Proofs.ExteriorDeficitByRootExposure
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.FourierResidualEstimatesAux2
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.UniformIntegrability
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.BoxTruncation
import Z6.Proofs.MomentGenerator
import Z6.Evolution.MarkedAttachmentMeans
import Z6.Evolution.SpatialMassIdentities
import Z6.Foundations.Rerooting
import all Z6.Proofs.AdditiveWeightedExteriorDomainChange
import all Z6.Proofs.VolumeMarkedPathFiniteness

/-!
# Differentiating the second exterior moment of a deficit path

Quadratic tests require a third moment bound on the generator. The extra product in the squared
increment yields a terminal volume mark and a retained attachment mean. Reversing the closed path
puts its doubled mark at position one.
-/
public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
namespace Z6
namespace Auxiliary891
noncomputable section
open Auxiliary545
variable {L n : ℕ} {b t : ℝ≥0} {f g : Test}

-- Extend the truncation argument of PhasedDeficitPathInnerDerivativeAux to quadratic tests.
private def Quad (f : Test) := ∀ X, ‖f X‖ ≤ sz X ^ 2
private theorem Quad.cut (hf : Quad f) (s : Finset Block) : Quad (clip s f) := by
  intro X; rw [clip]; split; exact hf _; simp

private theorem sz_le (X : Block) : sz X ≤ sz X ^ 2 := by
  unfold sz; exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) X.card

private theorem qT (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U A : Block) (hf : Quad f) : ‖T L b U A f‖ ≤ sz A * M L t 2 := by
  simpa only [one_mul] using (series hL ht hbt U A (f := f) (k := 2) zero_le_one
    (fun X => by simpa only [one_mul] using hf X)).2
private theorem qi (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U B X : Block) (hg : Quad g) : ‖inc L b U B g X‖ ≤ 2 * (sz B * M L t 2) :=
  (norm_sub_le ..).trans (by rw [two_mul];exact add_le_add (qT hL ht hbt _ _ hg) (qT hL ht hbt _ _ hg))
private theorem qt (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U B : Block) (hf : Quad f) (hg : Quad g) (X : Block) :
    ‖test L b U B f g X‖ ≤ 2 * (sz B * M L t 2) * sz X ^ 2 := by
  rw [test,norm_mul,mul_comm]
  exact mul_le_mul (qi hL ht hbt U B X hg) (hf X) (norm_nonneg _) (by unfold M sz;positivity)

private theorem diff_q {C : ℝ} (hc : 0 ≤ C) (hf : ∀ X, ‖f X‖ ≤ C * sz X ^ 2)
    (X Y : Block) : ‖f (X ∪ Y) - f X‖ ≤ C * (3 * sz X ^ 2 + 2) * sz Y ^ 2 := by
  obtain rfl|hy := Y.eq_empty_or_nonempty
  · simp [sz]
  refine ((norm_sub_le ..).trans (add_le_add (hf _) (hf _))).trans ?_
  rw [← mul_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  have h1 : (1:ℝ) ≤ sz Y := by exact_mod_cast hy.card_pos
  have h2 : sz (X ∪ Y) ≤ sz X + sz Y := by unfold sz;exact_mod_cast Finset.card_union_le X Y
  have h3 : sz (X ∪ Y) ^ 2 ≤ (sz X + sz Y) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
  nlinarith [sq_nonneg (sz X - sz Y),mul_le_mul_of_nonneg_left
    (one_le_pow₀ h1 (n := 2)) (sq_nonneg (sz X))]

private theorem inside_q (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U : Block) {C : ℝ} (hc : 0 ≤ C) (hf : ∀ X, ‖f X‖ ≤ C * sz X ^ 2) (X : Block) :
    ‖inside L b U f X‖ ≤ 5 * C * M L t 2 * sz X ^ 3 := by
  refine (series hL ht hbt (U ∪ X) X (by positivity) (diff_q hc hf X)).2.trans ?_
  have hs : sz X ≤ sz X ^ 3 := by unfold sz;exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) X.card
  linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hc (mp L t 2))]

private theorem wq (hL : 1 ≤ L) (hg : Quad g) (X Y : Block) :
    ‖(w L X Y : ℂ) * g Y‖ ≤ sz X * sz Y ^ 2 := by
  rw [norm_mul]; exact mul_le_mul (wl hL X Y) (hg Y) (norm_nonneg _) (Nat.cast_nonneg _)
private theorem last_q (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U B : Block) (hf : Quad f) (hg : Quad g) (X : Block) :
    ‖lastRow L b U B f g X‖ ≤ sz B * M L t 2 * sz X ^ 3 := by
  rw [lastRow,norm_mul]
  exact (mul_le_mul (hf X) (series hL ht hbt (U ∪ X) B (Nat.cast_nonneg _) (wq hL hg X)).2
    (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
private theorem dF_q (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (U A B : Block) (hf : Quad f) (hg : Quad g) :
    ‖dF L b U A B f g‖ ≤ (20 * M L t 2 + 1) * M L t 2 * M L t 3 * sz A * sz B := by
  have hm := mp L t 2
  have h (A B : Block) {f g : Test} (hf : Quad f) (hg : Quad g) :=
    (series hL ht hbt U A (by unfold sz; positivity)
      (inside_q hL ht hbt U (by unfold sz; positivity) (qt hL ht hbt U B hf hg))).2
  exact (norm_sub_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add (h A B hf hg) (h B A hg hf)))
    (series hL ht hbt U A (by unfold sz; positivity) (last_q hL ht hbt U B hf hg)).2).trans_eq (by ring))

section
variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {v : ι → ℝ≥0} {s : ι → Finset Block}
  (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
  (hv : Tendsto v l (𝓝 b)) (hvt : ∀ᶠ i in l, v i ≤ t) (hs : Tendsto s l atTop)
include ht hbt hv hvt hs in
private theorem vTq (U A : Block) (hf : Quad f) :
    Tendsto (fun i => T L (v i) U A (clip (s i) f)) l (𝓝 (T L b U A f)) :=
  vary ht hbt hv hvt U A (k := 2) zero_le_one
    (Eventually.of_forall fun i X => by simpa using hf.cut (s i) X)
    (fun X => by simpa using hf X) (cl hs _)
include ht hbt hv hvt hs in
private theorem vtestq (U B : Block) (_hf : Quad f) (hg : Quad g) (X : Block) :
    Tendsto (fun i => test L (v i) U B (clip (s i) f) (clip (s i) g) X) l
      (𝓝 (test L b U B f g X)) :=
  (cl hs f X).mul ((vTq ht hbt hv hvt hs U B hg).sub (vTq ht hbt hv hvt hs (U ∪ X) B hg))
include hL ht hbt hv hvt hs in
private theorem vgenq (U A B : Block) (hf : Quad f) (hg : Quad g) :
    Tendsto (fun i => gen L (v i) U A (test L (v i) U B (clip (s i) f) (clip (s i) g))) l
      (𝓝 (gen L b U A (test L b U B f g))) := by
  have hm := mp L t 2
  have hp : 0 ≤ 2 * (sz B * M L t 2) := by unfold sz;positivity
  have hi := hvt.mono fun i hi => qt hL ht hi U B (hf.cut (s i)) (hg.cut (s i))
  have he := qt hL ht hbt U B hf hg
  refine vary ht hbt hv hvt U A (by positivity)
    (by filter_upwards [hi,hvt] with i hh hi using inside_q hL ht hi U hp hh)
    (inside_q hL ht hbt U hp he) ?_
  intro X
  exact vary ht hbt hv hvt (U ∪ X) X (by unfold sz;positivity)
    (hi.mono fun i hh => diff_q hp hh X) (diff_q hp he X)
    (fun Y => (vtestq ht hbt hv hvt hs U B hf hg (X ∪ Y)).sub (vtestq ht hbt hv hvt hs U B hf hg X))
include hL ht hbt hv hvt hs in
private theorem vdFq (U A B : Block) (hf : Quad f) (hg : Quad g) :
    Tendsto (fun i => dF L (v i) U A B (clip (s i) f) (clip (s i) g)) l (𝓝 (dF L b U A B f g)) := by
  refine ((vgenq hL ht hbt hv hvt hs U A B hf hg).add (vgenq hL ht hbt hv hvt hs U B A hg hf)).sub ?_
  exact vary ht hbt hv hvt U A (mul_nonneg (Nat.cast_nonneg _) (mp ..))
    (hvt.mono fun i hi => last_q hL ht hi U B (hf.cut (s i)) (hg.cut (s i))) (last_q hL ht hbt U B hf hg)
    fun X => (cl hs f X).mul (vary ht hbt hv hvt (U ∪ X) B (Nat.cast_nonneg _)
      (Eventually.of_forall fun i => wq hL (hg.cut (s i)) X) (wq hL hg X) fun Y => (cl hs g Y).const_mul _)
end
private theorem vfq (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block)
    (hf : Quad f) (hg : Quad g) :
    Tendsto (fun s => F L b U A B (clip s f) (clip s g)) atTop (𝓝 (F L b U A B f g)) := by
  have hm := mp L b 2
  exact vary hb le_rfl (v := fun _ => b) tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)
    U A (by unfold sz;positivity) (Eventually.of_forall fun i => qt hL hb le_rfl U B (hf.cut i) (hg.cut i))
    (qt hL hb le_rfl U B hf hg) (vtestq hb le_rfl tendsto_const_nhds
      (Eventually.of_forall fun _ => le_rfl) tendsto_id U B hf hg)
private theorem deriveQ (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block)
    (hf : Quad f) (hg : Quad g) :
    HasDerivWithinAt (fun x : ℝ => F L x.toNNReal U A B f g) (dF L b U A B f g) (Ici 0) b := by
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have ht' : (b : ℝ) < t := by exact_mod_cast hbt
  let S := Ici (0:ℝ) ∩ Iio (t : ℝ)
  have he (x) (hx : x ∈ S) := subcrit (show x.toNNReal ≤ t by simpa using Real.toNNReal_le_toNNReal (show x < (t:ℝ) from hx.2).le) ht
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin (t := S) ?_
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht')))
  refine Auxiliary875.derivative_limit (l := atTop) S ((convex_Ici _).inter (convex_Iio _)) _ ⟨b.coe_nonneg,ht'⟩
    (fun s x => F L x.toNNReal U A B (clip s f) (clip s g)) (fun s x => dF L x.toNNReal U A B (clip s f) (clip s g))
    _ _ ?_ (fun x hx => vfq hL (he x hx) U A B hf hg) ?_
  · intro s x hx; have h := finiteD (he x hx) U A B s f g
    rw [Real.coe_toNNReal x hx.1] at h;exact h.mono inter_subset_left
  · have hv : Tendsto (fun i : Finset Block × ℝ => i.2.toNNReal) (atTop ×ˢ 𝓝[S] (b:ℝ)) (𝓝 b) := by
      simpa [Function.comp_def] using (continuous_real_toNNReal.tendsto (b:ℝ)).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
    have h : b < t := by exact_mod_cast hbt
    exact vdFq hL ht h.le hv ((hv.eventually (gt_mem_nhds h)).mono fun _ h => h.le) tendsto_fst U A B hf hg

private theorem flipQ (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block)
    (hf : Quad f) (hg : Quad g) : F L b U A B f g = F L b U B A g f := by
  refine tendsto_nhds_unique (vfq hL hb U A B hf hg)
    ((vfq hL hb U B A hg hf).congr (fun s => ?_))
  rw [ftrunc,ftrunc,Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  simp only [dq,mul_sub,pair L b U B A Y X,mul_comm (q L b U B Y) (q L b U A X),mul_comm (g Y)]

private def powerV (k : ℕ+) (X : Block) : ℂ := (X.card : ℂ) ^ (k : ℕ)
private abbrev lin := powerV 1
private abbrev quad := powerV 2
private theorem ql : Quad lin := by
  intro X; simpa [lin,powerV,sz] using sz_le X
private theorem qq : Quad quad := by
  intro X; simp [quad,powerV,sz]

private theorem mean (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A : Block) (k : ℕ+) :
    T L b U A (powerV k) = ∑ x ∈ Auxiliary47.attachCandidates L A, (attachWeight L A x : ℂ) *
      (offMoment L b U k x).toReal := by
  have eq (x : Site) : (fun ω => finLift (powerV k) (clusterOff U ω x)) =
      fun ω => (Auxiliary560.obs U x (Auxiliary560.power k) ω : ℂ) := by
    funext ω; unfold Auxiliary560.obs finLift; split <;> simp [powerV,Auxiliary560.power]
  rw [siteT hb U A _ (by intro x _; rw [eq]; exact (Auxiliary560.power_integrals hb U x k).1.ofReal)]
  simp_rw [eq,integral_complex_ofReal]
  have he (x) : (∫ ω, Auxiliary560.obs U x (Auxiliary560.power k) ω ∂percolationMeasure L b) =
      (offMoment L b U k x).toReal := (Auxiliary560.power_integrals hb U x k).2
  simp_rw [he]
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro x hx hn; have h : x ∈ U := by simpa [sites,hx] using hn
  simp [offMoment_of_mem L b h k.ne_zero]

private abbrev Δ (L : ℕ) (b : ℝ≥0) (U : Block) (k : ℕ+) (v : Site) (X : Block) : ℂ :=
  momentDeletionIncrement L b U X k v
private theorem del0 (L : ℕ) (b : ℝ≥0) {U : Block} (k : ℕ+) {v : Site} (hv : v ∈ U) (X : Block) :
    Δ L b U k v X = 0 := by
  simp [Δ,momentDeletionIncrement,offMoment_of_mem L b hv k.ne_zero,
    offMoment_of_mem L b (Finset.mem_union_left X hv) k.ne_zero]

private theorem inc_eq (hb : (b : ℝ≥0∞) < criticalIntensity L) (U B : Block) (k : ℕ+) (X : Block) :
    inc L b U B (powerV k) X =
      ∑ v ∈ sites L U B, (attachWeight L B v : ℂ) * Δ L b U k v X := by
  simp only [inc,mean hb,← Finset.sum_sub_distrib,← mul_sub]
  have aux : (∑ v ∈ sites L U B, (attachWeight L B v : ℂ) * Δ L b U k v X) =
      ∑ v ∈ Auxiliary47.attachCandidates L B, (attachWeight L B v : ℂ) * Δ L b U k v X := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro v hv hn; simp [del0 L b k (show v ∈ U by simpa [sites,hv] using hn)]
  rw [aux]; simp only [Δ,momentDeletionIncrement,Complex.ofReal_sub]

private def obs (L : ℕ) (b : ℝ≥0) (U : Block) (k : ℕ+) (f : Test) (u v : Site) ω :=
  finLift (fun X => f X * Δ L b U k v X) (clusterOff U ω u)

private theorem intObs (hb : (b : ℝ≥0∞) < criticalIntensity L) (U : Block) (k : ℕ+)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ X, ‖f X‖ ≤ C * sz X ^ 2) (u v : Site) :
    Integrable (obs L b U k f u v) (percolationMeasure L b) := by
  refine lint hb (mul_nonneg hc (mp L b k)) (k := 2) (fun X => ?_) U u
  rw [norm_mul,mul_right_comm C,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (hf X) (Auxiliary889.delta_bound hb k U X v) (abs_nonneg _) (by positivity)

private theorem exposeQ (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block) (k : ℕ+)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ X, ‖f X‖ ≤ C * sz X ^ 2) :
    F L b U A B f (powerV k) = ∑ u ∈ sites L U A, ∑ v ∈ sites L U B,
      ((attachWeight L A u * attachWeight L B v : ℝ) : ℂ) * ∫ ω, obs L b U k f u v ω ∂percolationMeasure L b := by
  have he u : (fun ω => finLift (test L b U B f (powerV k)) (clusterOff U ω u)) =
      fun ω => ∑ v ∈ sites L U B, (attachWeight L B v : ℂ) * obs L b U k f u v ω := by
    funext ω; unfold obs finLift; split <;> simp [test,inc_eq hb,Finset.mul_sum,mul_left_comm]
  have hi u v (_ : v ∈ sites L U B) := (intObs hb U k hc hf u v).const_mul (attachWeight L B v : ℂ)
  rw [F,siteT hb U A _ (by intro u _; rw [he]; exact integrable_finsetSum _ (hi u))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [he,integral_finsetSum _ (hi u)]
  simp [integral_const_mul,Finset.mul_sum,mul_assoc]

private theorem revealQ (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block) :
    F L b U A B lin quad = (pathEndDeficit L b A B U 1 2 : ℂ) := by
  have he (u v : Site) : (offDeficit L b U 1 2 u v : ℂ) =
      ∫ ω, obs L b U 2 lin u v ω ∂percolationMeasure L b := by
    have h := (exterior_deficit_by_root_exposure_of_inputs cluster_conditioning_indep L b hb U u v 2 0).2.2.2.2.1
    change offDeficit L b U 1 2 u v = _ at h
    rw [h,← integral_complex_ofReal]
    congr 1;funext ω;unfold obs finLift; split <;> simp [lin,powerV,Δ]
  rw [exposeQ hb U A B 2 zero_le_one (f := lin) (fun X => by simpa using ql X)]
  simp only [pathEndDeficit,Complex.ofReal_tsum,Complex.ofReal_mul,
    show ((1 : ℕ+) : ℕ) = 1 from rfl,show ((2 : ℕ+) : ℕ) = 2 from rfl,he]
  symm
  rw [tsum_eq_sum (s := sites L U A)]
  · refine Finset.sum_congr rfl fun u _ => tsum_eq_sum (s := sites L U B) ?_
    intro v hv; by_cases h : v ∈ U
    · simp [obs,del0 L b 2 h,finLift]
    simp [Auxiliary47.attachWeight_zero_of_notMem L B v (by simpa [sites,h] using hv)]
  intro u hu;by_cases h : u ∈ U
  · simp [obs,clusterOff_of_mem h,finLift,lin,powerV]
  simp [Auxiliary47.attachWeight_zero_of_notMem L A u (by simpa [sites,h] using hu)]

private theorem lin_eq : lin = V 0 := by
  funext X; rw [Auxiliary890.V0];simp [lin,powerV]

private theorem retain2 (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 2)) = 1 + vRate L b / 3) (U X : Block) :
    T L b (U ∪ X) X quad = ((Auxiliary890.gx L b * zetaReal L b * X.card *
      (1 + vRate L b / 3 + contactResidual L b 2 X U) : ℝ) : ℂ) := by
  have hT (S) : T L b S X quad =
      ((∑' y, attachWeight L X y * (offMoment L b S 2 y).toReal : ℝ) : ℂ) := by
    rw [mean hb S X 2,tsum_eq_sum (s := Auxiliary47.attachCandidates L X) (fun y hy => by
      simp [Auxiliary47.attachWeight_zero_of_notMem L X y hy]), Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.ofReal_mul];rfl
  obtain rfl|hn := X.eq_empty_or_nonempty
  · simp [hT,attachWeight]
  have hp := Auxiliary243.flowG_pos hL hb
  have hx : 0 < (X.card : ℝ) := by exact_mod_cast hn.card_pos
  have hv : 0 < (volumeMoment L b 2).toReal := by
    have ht : 1 ≤ volumeMoment L b 2 := by
      calc
        _ = ∫⁻ _ω, (1 : ℝ≥0∞) ∂percolationMeasure L b := by simp
        _ ≤ _ := lintegral_mono fun ω => one_le_pow₀ (one_le_encard_cluster ω)
    exact ENNReal.toReal_pos (zero_lt_one.trans_le ht).ne' (volumeMoment_lt_top hb _).ne
  have he : (attachMoment L b X 2).toReal =
      ∑' y, attachWeight L X y * (offMoment L b X 2 y).toReal := by
    rw [attachMoment,ENNReal.tsum_toReal_eq (fun y => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Auxiliary47.offMoment_lt_top hb _ _ _).ne)]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (attachWeight_nonneg ..)]
    refine tsum_subtype_eq_of_support_subset (s := {x | x ∉ X})
      (f := fun y => attachWeight L X y * (offMoment L b X 2 y).toReal) ?_
    exact fun x hx h => hx (by simp [offMoment_of_mem L b h (by decide : (2:ℕ) ≠ 0)])
  have hs (A) : Summable fun y => attachWeight L X y * (offMoment L b A 2 y).toReal :=
    summable_of_ne_finset_zero (s := Auxiliary47.attachCandidates L X) fun y hy => by
      simp [Auxiliary47.attachWeight_zero_of_notMem L X y hy]
  have hd := Aux7_denominator_eq hb 2 (Or.inr rfl) X
  simp only [Nat.add_one_sub_one,pow_one] at hd
  rw [Finset.union_comm U X,hT,contactResidual,hm,attachRate,he,contactLoss,contactLossNum]
  simp only [mul_sub,Nat.add_one_sub_one,pow_one,Auxiliary890.gx,hd]
  rw [(hs X).tsum_sub (hs _)]
  congr 1;field_simp;ring

-- The cross term of the squared increment has coefficient a = 2.
private def keep (L : ℕ) (b : ℝ≥0) (U : Block) (a c d : ℂ) (f : Test) (X : Block) :=
  T L b (U ∪ X) X f + a * lin X * T L b (U ∪ X) X lin - c * f X - d * lin X

private theorem keep_bound (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Block) (a c d : ℂ) (hf : Quad f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, ‖keep L b U a c d f X‖ ≤ C * sz X ^ 2 := by
  have hm := mp L b 2
  refine ⟨M L b 2 + ‖a‖ * M L b 2 + ‖c‖ + ‖d‖,by positivity,fun X => ?_⟩
  have hx : 0 ≤ sz X := Nat.cast_nonneg _
  have hl : ‖lin X‖ = sz X := by simp [lin,powerV,sz]
  rw [add_mul,add_mul,add_mul]
  refine (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · exact (qT hL hb le_rfl _ _ hf).trans (by rw [mul_comm];gcongr;exact sz_le _)
  · rw [norm_mul,norm_mul,hl]
    exact (mul_le_mul_of_nonneg_left (qT hL hb le_rfl _ _ ql) (by positivity)).trans_eq (by ring)
  · rw [norm_mul];exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
  · rw [norm_mul];exact mul_le_mul_of_nonneg_left (ql _) (norm_nonneg _)

private theorem firstQ (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block)
    (hg : Quad g) : F L b U A B unitTest g = T L b U B (fun Y => (w L A Y : ℂ) * g Y) := by
  rw [flipQ hL hb U A B (fun X => (smallOne X).trans (sz_le X)) hg]
  refine tsum_congr fun Y => ?_
  by_cases h : q L b U B Y = 0
  · simp [h]
  simp [test,inc,Tunit hb,Rsub L A (valid h).1,mul_comm]

private theorem insideQ (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U B X : Block)
    (a c d : ℂ) (hf : Quad f) (hg : Quad g)
    (ha : ∀ X Y, Disjoint X Y → f (X ∪ Y) = f X + f Y + a * lin X * lin Y) :
    inside L b U (test L b U B f g) X =
      F L b (U ∪ X) X B f g + a * lin X * F L b (U ∪ X) X B lin g +
      (keep L b U a c d f X + c * f X + d * lin X) * inc L b U B g X +
      lastRow L b U B f g X := by
  have hm := mp L b 2
  have hs (r : Test) (h : Quad r) := (series hL hb le_rfl (U ∪ X) X (by unfold sz; positivity)
    (qt hL hb le_rfl (U ∪ X) B h hg)).1
  have ht (r : Test) (h : Quad r) := (series hL hb le_rfl (U ∪ X) X (f := r) (k := 2)
    zero_le_one (fun Y => by simpa using h Y)).1
  rw [lastRow,← firstQ hL hb _ _ _ hg,keep,sub_add_eq_add_sub _ (d * lin X),sub_add_cancel,sub_add_cancel]
  have h1 := (hs f hf).add ((hs lin ql).mul_left (a * lin X))
  have h2 := ((ht f hf).add ((ht lin ql).mul_left (a * lin X))).mul_right (inc L b U B g X)
  refine (HasSum.congr_fun ((h1.add h2).add
    ((hs _ (fun Y => (smallOne Y).trans (sz_le Y))).mul_left (f X))) ?_).tsum_eq
  intro Y
  by_cases h : q L b (U ∪ X) X Y = 0
  · simp [h]
  simp only [test,ha X Y (Finset.disjoint_union_right.mp (valid h).1).2.symm,unitTest,
    ite_eq_left (valid h).2,inc,Finset.union_assoc];ring

private def extend (L : ℕ) (b : ℝ≥0) (U A B : Block) (f g : Test) :=
  T L b U A fun X => F L b (U ∪ X) X B f g

private def cross (L : ℕ) (b : ℝ≥0) (U A B : Block) (g : Test) :=
  T L b U A fun X => lin X * F L b (U ∪ X) X B lin g

private theorem splitQ (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U A B : Block)
    (a c d : ℂ) (hf : Quad f) (hg : Quad g)
    (ha : ∀ X Y, Disjoint X Y → f (X ∪ Y) = f X + f Y + a * lin X * lin Y) :
    gen L b U A (test L b U B f g) =
      extend L b U A B f g + a * cross L b U A B g +
      (F L b U A B (keep L b U a c d f) g + c * F L b U A B f g + d * F L b U A B lin g) +
      cyc L b U A B f g := by
  have hm := mp L b 2
  have hp : 0 ≤ 2 * (sz B * M L b 2) := by unfold sz; positivity
  have hs (r : Test) (hr : Quad r) := (series hL hb le_rfl U A hp (qt hL hb le_rfl U B hr hg)).1
  let K := 2 * (sz B * M L b 2) * M L b 2
  have hk := mul_nonneg hp hm
  have he (r : Test) (hr : Quad r) (X : Block) :
      ‖F L b (U ∪ X) X B r g‖ ≤ K * sz X :=
    (series hL hb le_rfl (U ∪ X) X hp (qt hL hb le_rfl _ B hr hg)).2.trans_eq (by unfold K;ring)
  have h₁ := (series hL hb le_rfl U A (k := 1) (f := fun X => F L b (U ∪ X) X B f g)
    hk (fun X => by simpa using he f hf X)).1
  have h₂ := (series hL hb le_rfl U A (k := 2) (f := fun X => lin X * F L b (U ∪ X) X B lin g)
    hk (fun X => by
      rw [norm_mul,show ‖lin X‖ = sz X by simp [lin,powerV,sz]]
      exact (mul_le_mul_of_nonneg_left (he lin ql X) (Nat.cast_nonneg _)).trans_eq (by unfold K; ring))).1
  obtain ⟨C,hC,hk'⟩ := keep_bound hL hb U a c d hf
  have h₃ := (series hL hb le_rfl U A (k := 2) (f := test L b U B (keep L b U a c d f) g)
    (mul_nonneg hC hp) (fun X => by
      rw [test,norm_mul]
      exact (mul_le_mul (hk' X) (qi hL hb le_rfl U B X hg)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))).1
  have h₄ := (series hL hb le_rfl U A (by unfold sz; positivity) (last_q hL hb le_rfl U B hf hg)).1
  have hr := (h₃.add ((hs f hf).mul_left c)).add ((hs lin ql).mul_left d)
  refine (HasSum.congr_fun (((h₁.add (h₂.mul_left a)).add hr).add h₄)
    (g := fun X => (q L b U A X : ℂ) * inside L b U (test L b U B f g) X) ?_).tsum_eq
  intro X; rw [insideQ hL hb U B X a c d hf hg ha]; simp only [test];ring

private abbrev G (L : ℕ) (b : ℝ≥0) := flowG L b * chiReal L b
private abbrev D₂ (L : ℕ) (b : ℝ≥0) := G L b * zetaReal L b * (1 + vRate L b / 3)

private def r₁ (L : ℕ) (b : ℝ≥0) (U : Block) (u v : Site) (ω : Bond → Bool) :=
  finLift (fun X => (X.card : ℝ) * contactResidual L b 1 X U *
    momentDeletionIncrement L b U X 2 v) (clusterOff U ω u)
private def r₂ (L : ℕ) (b : ℝ≥0) (U : Block) (u v : Site) (ω : Bond → Bool) :=
  finLift (fun X => (2 * (X.card : ℝ) ^ 2 * contactResidual L b 1 X U +
    zetaReal L b * X.card * contactResidual L b 2 X U) *
    momentDeletionIncrement L b U X 1 u) (clusterOff U ω v)
private def residual (L : ℕ) (b : ℝ≥0) [NeZero n] (A : Tuple n) :=
  let U := pathUnion A
  G L b * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
    attachWeight L (A 0) u * attachWeight L (last A) v *
      ∫ ω, r₁ L b U u v ω + r₂ L b U u v ω ∂percolationMeasure L b

private theorem retain1 (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U X : Block) :
    T L b (U ∪ X) X lin =
      ((G L b * X.card * (1 + contactResidual L b 1 X U) : ℝ) : ℂ) := by
  rw [lin_eq]; exact Auxiliary890.retained hL hb U X

private theorem roots (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 2)) = 1 + vRate L b / 3)
    (U : Block) (u v : Site) (ω : Bond → Bool) :
    obs L b U 2 (keep L b U 0 (G L b) 0 lin) u v ω +
      obs L b U 1 (keep L b U 2 (2 * (G L b : ℂ)) (D₂ L b) quad) v u ω =
      (G L b : ℂ) * ((r₁ L b U u v ω + r₂ L b U u v ω : ℝ) : ℂ) := by
  rw [Complex.ofReal_add,mul_add]
  congr 1
  · unfold obs r₁ finLift; split
    · dsimp only;rw [keep,retain1 hL hb];simp [lin,powerV,Δ];ring
    simp
  unfold obs r₂ finLift; split
  · dsimp only;rw [keep,retain1 hL hb,retain2 hL hb hm]
    simp [lin,quad,powerV,Δ,D₂,Auxiliary890.gx,G];ring
  simp

variable [NeZero n]
private theorem expose_residual (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 2)) = 1 + vRate L b / 3) (A : Tuple n) :
    F L b (pathUnion A) (A 0) (last A) (keep L b (pathUnion A) 0 (G L b) 0 lin) quad +
    F L b (pathUnion A) (last A) (A 0)
      (keep L b (pathUnion A) 2 (2 * (G L b : ℂ)) (D₂ L b) quad) lin = (residual L b A : ℂ) := by
  let U := pathUnion A
  let c := (G L b : ℂ)
  let z (u v : Site) := ((attachWeight L (A 0) u * attachWeight L (last A) v : ℝ) : ℂ) *
    ((∫ ω, r₁ L b U u v ω + r₂ L b U u v ω ∂percolationMeasure L b : ℝ) : ℂ)
  obtain ⟨C,hC,h₁⟩ := keep_bound hL hb U 0 c 0 ql
  obtain ⟨E,hE,h₂⟩ := keep_bound hL hb U 2 (2 * c) (D₂ L b) qq
  symm
  unfold residual
  rw [Complex.ofReal_mul]
  simp only [Complex.ofReal_tsum]
  simp_rw [Complex.ofReal_mul (attachWeight L (A 0) _ * _)]
  change c * (∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U}, z u v) = _
  rw [outside L U (A 0) (fun u => ∑' v : {x : Site // x ∉ U}, z u v) (fun x h => by simp [z,h]),
    exposeQ hb U _ _ 2 hC h₁,exposeQ hb U _ _ 1 hE h₂,Finset.sum_comm (s := sites L U (last A)),
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [outside L U (last A) (z u) (fun x h => by simp [z,h]),Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold z
  rw [mul_comm (attachWeight L (last A) v),← mul_add,← integral_add (intObs hb U 2 hC h₁ u v)
    (intObs hb U 1 hE h₂ v u),mul_left_comm c,← integral_complex_ofReal,← integral_const_mul]
  simp only [c,roots hL hb hm]

private def K (L : ℕ) (b : ℝ≥0) (A : Tuple n) := F L b (pathUnion A) (A 0) (last A) lin quad
private def dK (L : ℕ) (b : ℝ≥0) (A : Tuple n) := dF L b (pathUnion A) (A 0) (last A) lin quad
private def front (L : ℕ) (b : ℝ≥0) (A : Tuple n) := extend L b (pathUnion A) (A 0) (last A) lin quad
private def rear (L : ℕ) (b : ℝ≥0) (A : Tuple n) := extend L b (pathUnion A) (last A) (A 0) quad lin
private def extra (L : ℕ) (b : ℝ≥0) (A : Tuple n) := cross L b (pathUnion A) (last A) (A 0) lin
private def loopEnd (L : ℕ) (b : ℝ≥0) (A : Tuple n) := cyc L b (pathUnion A) (last A) (A 0) quad lin

private theorem separateQ (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 2)) = 1 + vRate L b / 3) (A : Tuple n) :
    dK L b A - (loopEnd L b A + (front L b A + rear L b A) + 2 * extra L b A +
      3 * (G L b : ℂ) * K L b A + (D₂ L b : ℂ) * H L b 0 A) = (residual L b A : ℂ) := by
  have hl (X Y : Block) (hd : Disjoint X Y) :
      lin (X ∪ Y) = lin X + lin Y + 0 * lin X * lin Y := by
    simp [lin,powerV,Finset.card_union_of_disjoint hd]
  have hq (X Y : Block) (hd : Disjoint X Y) :
      quad (X ∪ Y) = quad X + quad Y + 2 * lin X * lin Y := by
    simp [lin,quad,powerV,Finset.card_union_of_disjoint hd];ring
  unfold dK dF loopEnd front rear extra K H
  rw [← expose_residual hL hb hm,
    splitQ hL hb _ _ _ 0 (G L b) 0 ql qq hl,
    splitQ hL hb _ _ _ 2 (2 * (G L b : ℂ)) (D₂ L b) qq ql hq,
    flipQ hL hb (pathUnion A) (last A) (A 0) qq ql,
    flipQ hL hb (pathUnion A) (last A) (A 0) ql ql,neg_zero,← lin_eq]
  ring

private def valK (L : ℕ) (b : ℝ≥0) (A : Tuple n) :=
  pathEndDeficit L b (A 0) (last A) (pathUnion A) 1 2
private def frozen (L n : ℕ) [NeZero n] (b : ℝ≥0) (x : ℝ) :=
  rootBracketReal L x.toNNReal (F16.pathSum L n (valK L b))

private theorem valBound (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (Q : Block) (A : Tuple n) (ha : ∀ j, A j ⊆ Q) :
    |valK L b A| ≤ M L b 1 * M L b 2 * (Q.card : ℝ)^2 := by
  refine (Auxiliary890.deficit_bound hL hb 2 _ _ _).trans ?_
  rw [pow_two,mul_comm (_ * _ : ℝ) ((Q.card : ℝ) * _),mul_assoc]
  unfold M last
  rw [show ((2 : ℕ+) : ℕ) = 2 from rfl]
  gcongr <;> exact ha _

private theorem ksum (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    HasSum (term L b 0 (K (n := n) L b)) (secondMomentPathDeficit L b n : ℂ) := by
  have h := Auxiliary890.path_series hL hb (mul_nonneg (mp L b 1) (mp L b 2)) 2
    (fun A : Tuple n => (valK L b A : ℂ)) (fun Q A ha => by simpa using valBound hL hb Q A ha)
  rw [Auxiliary890.cast_bracket] at h
  refine h.congr_fun fun A => ?_
  rw [term,K,revealQ hb,Auxiliary890.mass_eq];rfl

-- Control the difference quotients up to a common subcritical intensity.
private theorem diag (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∃ y : ℂ, HasSum (term L b 0 (dK (n := n) L b)) y ∧
    HasDerivWithinAt (fun x : ℝ => secondMomentPathDeficit L x.toNNReal n - frozen L n b x)
      y.re (Ici 0) b := by
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hbt' := ENNReal.coe_lt_coe.mp hbt
  let f (x : ℝ) := valK (n := n) L x.toNNReal
  let df (x : ℝ) := dK (n := n) L x.toNNReal
  let C := (20 * M L t 2 + 1) * M L t 2 * M L t 3
  have hc : 0 ≤ C := by unfold C M;positivity
  have le (x : ℝ) (hx : x ∈ Icc (0 : ℝ) t) : x.toNNReal ≤ t := by
    simpa using Real.toNNReal_le_toNNReal hx.2
  have hd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) t) (A : Tuple n) :
      HasDerivWithinAt (fun y => (f y A : ℂ)) (df x A) (Ici 0) x := by
    have h := deriveQ hL (subcrit (le x hx) ht) (pathUnion A) (A 0) (last A) ql qq
    rw [Real.coe_toNNReal x hx.1] at h
    refine h.congr_of_eventuallyEq ?_ (revealQ (subcrit (le x hx) ht) _ _ _).symm
    obtain ⟨s,hts,hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
    have hxs : x.toNNReal < s := (le x hx).trans_lt (ENNReal.coe_lt_coe.mp hts)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((continuous_real_toNNReal.tendsto x).eventually
      (gt_mem_nhds hxs))] with y hy using (revealQ (subcrit hy.le hs) _ _ _).symm
  have hf (x : ℝ) (hx : x ∈ Icc (0 : ℝ) t) :
      ∃ D : ℝ, 0 ≤ D ∧ ∃ p : ℕ, ∀ Q : Block, ∀ A, (∀ j, A j ⊆ Q) → |f x A| ≤ D * (Q.card : ℝ)^p :=
    ⟨_,mul_nonneg (mp ..) (mp ..),2,valBound hL (subcrit (le x hx) ht)⟩
  have hdf (x : ℝ) (hx : x ∈ Icc (0 : ℝ) t) (Q : Block) (A : Tuple n) (ha : ∀ j, A j ⊆ Q) :
      ‖df x A‖ ≤ C * (Q.card : ℝ)^2 := by
    refine (dF_q hL ht (le x hx) (pathUnion A) (A 0) (last A) ql qq).trans ?_
    change C * sz (A 0) * sz (last A) ≤ _
    rw [pow_two,← mul_assoc]
    unfold sz last;gcongr <;> exact ha _
  have hv := Auxiliary890.diagonal hL ht hbt' f df hd hf hc 2 hdf
  have hp := hdf b ⟨b.coe_nonneg,hbt'.le⟩
  unfold f df at hv
  unfold df at hp
  rw [Real.toNNReal_coe] at hp
  have hs := Auxiliary890.path_series hL hb hc 2 _ hp
  simp only [Auxiliary890.mass_eq] at hs
  simp only [Real.toNNReal_coe] at hv
  exact ⟨_,hs,hv⟩

open Auxiliary155 (tupleEvent shiftTuple siteWeight markedWeight mass)
open Auxiliary890 (pathMass)

private theorem kshift (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : Site) (A : Tuple n) :
    K L b (shiftTuple z A) = K L b A := by
  rw [K,K,revealQ hb,revealQ hb,Auxiliary878.union_shift]
  exact congrArg Complex.ofReal (Auxiliary890.eshift L b 2 z A (pathUnion A))

private theorem ends (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    HasSum (term L b 0 (front (n := n) L b)) (secondMomentPathDeficit L b (n+1) : ℂ) ∧
    HasSum (term L b 0 (rear (n := n) L b)) (secondMomentPathDeficit L b (n+1) : ℂ) ∧
    HasSum (term L b 0 (extra (n := n) L b)) (markedPathDeficit L b (n+1) (Fin.last n) : ℂ) := by
  have hs := ksum (n := n+1) hL hb
  refine ⟨?_,(snocSum hs).congr_fun ?_,(snocSum (Auxiliary890.marked_sum hL hb (Fin.last n))).congr_fun ?_⟩
  · have hr := snocSum (Auxiliary545.reverse (kshift hb) hs)
    have hu {r : ℕ} (A : Tuple r) : pathUnion (revE r A) = pathUnion A := by
      ext; simp [pathUnion,revE];exact ⟨fun ⟨i,hi⟩ => ⟨_,hi⟩,fun ⟨i,hi⟩ => ⟨i.rev,by simpa⟩⟩
    refine (Auxiliary545.reverse ?_ hr).congr_fun ?_
    · intro z A
      rw [Auxiliary878.union_shift,← Auxiliary93.translate_apply,
        show last (shiftTuple z A) = Auxiliary93.translate z (last A) by rw [last,last,Auxiliary155.shiftTuple_apply,Auxiliary93.translate_apply],
        tshift]
      congr 1;funext X
      have hv : revE (n+1) (Fin.snoc (shiftTuple z A) (Auxiliary93.translate z X)) =
          shiftTuple z (revE (n+1) (Fin.snoc A X)) := by
        funext j; simp only [revE,Equiv.coe_fn_mk,Function.comp_apply,Auxiliary155.shiftTuple_apply]
        generalize j.rev = i
        cases i using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc,Auxiliary155.shiftTuple_apply,Auxiliary93.translate_apply]
      simp only [Function.comp_apply,hv,kshift hb]
    intro A
    simp only [term,Function.comp_apply,front,extend,K,hu,union_snoc]
    simp [revE,last]
  · intro A
    simp only [term,rear,extend,K,union_snoc,Fin.snoc_apply_zero]
    congr 2; funext X
    rw [flipQ hL hb _ _ _ ql qq];simp [last]
  intro A
  simp only [term,Auxiliary890.mark,H,union_snoc,Fin.snoc_apply_zero,Fin.snoc_last,extra,cross,neg_zero,← lin_eq]
  congr 2;funext X
  rw [flipQ hL hb _ _ _ ql ql];simp [last,lin,powerV]

-- Reverse the completed path before peeling its two last clusters, so the
-- vertex with two volume labels is the first of the two appended clusters.
private def loopWeight (L : ℕ) (A : Tuple (n+2)) : ℂ :=
  (w L (last A) (A 0) : ℂ) * (A 0).card * (A 1).card ^ 2

private theorem loop_sum (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    HasSum (term L b 0 (loopEnd (n := n) L b))
      ((cycleSum L b (n+2) (markVector [0,1,1])).toReal : ℂ) := by
  let a : Fin (n+2) → ℕ := markVector [0,1,1]
  have hc : Auxiliary878.Poly 1 4 (loopWeight (n := n) L) := by
    intro Q A hA
    simp only [loopWeight,norm_mul,norm_pow,Complex.norm_natCast,one_mul]
    have h (k) : ((A k).card : ℝ) ≤ Q.card := by exact_mod_cast Finset.card_le_card (hA k)
    have hw := (wl hL (last A) (A 0)).trans (h _)
    calc
      _ ≤ (Q.card : ℝ) * Q.card * Q.card ^ 2 := by unfold last at *;gcongr <;> exact hA _
      _ = _ := by ring
  have hs := Auxiliary890.sum_of_poly hL hb zero_le_one 4 _ hc
  rw [Auxiliary890.cyc_mass hb]
  have hfin (A : Tuple (n+2)) :
      percolationMeasure L b (tupleEvent A) * (siteWeight (A 0) 0 * markedWeight L a A) ≠ ⊤ := by
    have hw : cycleWeight L (fun k => (A k : Set Site)) ≠ ⊤ :=
      ENNReal.prod_ne_top fun k _ => ((Auxiliary243.mergeRate_le_card hL _ _).trans_lt (by finiteness)).ne
    have hr : siteWeight (A 0) 0 ≠ ⊤ := by
      unfold siteWeight;split
      · next h => simp [Finset.nonempty_iff_ne_empty.mp ⟨_,h⟩]
      simp
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.mul_ne_top hr
      (ENNReal.mul_ne_top hw (ENNReal.prod_ne_top fun k _ => ENNReal.pow_ne_top (by finiteness))))
  have hsum : HasSum (term L b 0 (loopWeight (n := n) L)) ((mass L b 0 (markedWeight L a)).toReal : ℂ) := by
    refine hs.summable.hasSum_iff.mpr ?_
    rw [mass,ENNReal.tsum_toReal_eq hfin,Complex.ofReal_tsum]
    refine tsum_congr fun A => ?_
    have hp : (∏ k, ((A k).card : ℝ) ^ a k) = (A 0).card * ((A 1).card : ℝ) ^ 2 := by
      have hd k : a k = (if 0 = k then 1 else 0) + (if 1 = k then 2 else 0) := by
        simp [a,markVector,List.count_cons];split_ifs <;> rfl
      simp only [hd,pow_add,Finset.prod_mul_distrib]
      simp [pow_ite]
    simp only [term,m,measureReal_def,ENNReal.toReal_mul,Auxiliary155.markedWeight_toReal,hp]
    rw [cycleWeight,← Finset.prod_erase_mul _ _ (Finset.mem_univ (Fin.rev (0 : Fin (n+2)))),
      pathWeight,Fin.rev_zero,finRotate_last,ENNReal.toReal_mul]
    simp only [loopWeight,w,last,Fin.rev_zero,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow];ring
  have hrev := Auxiliary545.reverse (fun z A => by
    simp only [loopWeight,last,w,Auxiliary155.shiftTuple_apply,Finset.coe_image,Auxiliary45.mergeRate_shift,
      Finset.card_image_of_injective _ (add_left_injective z)]) hsum
  refine (snocSum (snocSum hrev)).congr_fun fun A => ?_
  have h1 : (1 : Fin (n+2)).rev = (Fin.last n).castSucc := by
    rw [show (1 : Fin (n+2)) = (0 : Fin (n+1)).succ from rfl, Fin.rev_succ, Fin.rev_zero]
  simp only [term,loopEnd,cyc,T,loopWeight,union_snoc,last,Function.comp_apply,revE,Equiv.coe_fn_mk,
    h1,Fin.rev_zero,Fin.snoc_last,Fin.snoc_castSucc,← tsum_mul_left]
  apply tsum_congr;intro X;apply tsum_congr;intro Y
  simp only [q,lin,quad,powerV,Complex.ofReal_mul,ws L X Y,ws L (A 0) Y,Fin.rev_last,
    Fin.snoc_apply_zero,show ((2 : ℕ+) : ℕ) = 2 from rfl,show ((1 : ℕ+) : ℕ) = 1 from rfl]
  ring

private theorem residual_sum (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 2)) = 1 + vRate L b / 3)
    {y : ℂ} (hy : HasSum (term L b 0 (dK (n := n) L b)) y) :
    HasSum (fun A : Tuple n => pathMass L b A * residual L b A)
      (y.re - ((cycleSum L b (n+2) (markVector [0,1,1])).toReal +
        (secondMomentPathDeficit L b (n+1) + secondMomentPathDeficit L b (n+1)) +
        2 * markedPathDeficit L b (n+1) (Fin.last n) +
        3 * G L b * secondMomentPathDeficit L b n + D₂ L b * pathDeficit L b n)) := by
  have hh : HasSum (term L b 0 (H (n := n) L b 0)) (phasedPathDeficit L b n 0) := by
    change HasSum _ (rootBracketComplex L b (F16.pathSum L n (endF L b 0)))
    rw [reveal hb 0 (fun U u v => (exterior_deficit_by_root_exposure_of_inputs
      cluster_conditioning_indep L b hb U u v 1 0).2.2.2.2.2)]
    exact hsum hL hb 0 b hb
  obtain ⟨hf,hr,he⟩ := ends (n := n) hL hb
  have hp := ((loop_sum hL hb).add (hf.add hr)).add (he.mul_left 2)
  have hs := (hp.add ((ksum (n := n) hL hb).mul_left (3 * (G L b : ℂ)))).add (hh.mul_left (D₂ L b : ℂ))
  have h := (hy.sub hs).congr_fun (g := term L b 0 fun A => (residual L b A : ℂ)) (by
    intro A; simp only [term,← separateQ hL hb hm];ring)
  simpa [term,Auxiliary890.mass_eq,pathDeficit] using Complex.reCLM.hasSum h

private theorem kreal (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    HasSum (fun A : Tuple n => pathMass L b A * valK L b A) (secondMomentPathDeficit L b n) := by
  simpa [term,Auxiliary890.mass_eq,K,revealQ hb,valK] using Complex.reCLM.hasSum (ksum (n := n) hL hb)

private def domain (L : ℕ) (b : ℝ≥0) (A : Tuple n) :=
  let U := pathUnion A
  ∫ ω, ∑' Y : clustersOff U ω, (mergeRate L U Y).toReal *
    finLift (fun X => pathEndDeficit L b (A 0) (last A) (U ∪ X) 1 2 - valK L b A) Y ∂percolationMeasure L b

private def remainder (L : ℕ) (b : ℝ≥0) (A : Tuple n) :=
  residual L b A - Auxiliary878.chords L A * valK L b A + domain L b A

private theorem finish (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 2)) = 1 + vRate L b / 3) :
    HasDerivWithinAt (fun x : ℝ => secondMomentPathDeficit L x.toNNReal n)
      (3 * G L b * secondMomentPathDeficit L b n +
        ((n : ℝ) + 2) * secondMomentPathDeficit L b (n + 1) +
        2 * markedPathDeficit L b (n + 1) (Fin.last n) +
        (cycleSum L b (n+2) (markVector [0,1,1])).toReal +
        D₂ L b * pathDeficit L b n + rootBracketReal L b (F16.pathSum L n (remainder L b))) (Ici 0) b := by
  have ho := Auxiliary890.outer hL hb 2 (0 : Fin n) 1 0
  simp only [zero_mul,add_zero,mul_one,one_mul] at ho
  obtain ⟨a,c,e,ha,hc,he,ho⟩ := ho
  have hval := ha.unique (((kreal (n := n+1) hL hb).mul_left (n : ℝ)).congr_fun
    (by intro A; simp only [valK,last];ring))
  obtain ⟨y,hy,hd⟩ := diag (n := n) hL hb
  have hr := residual_sum hL hb hm hy
  have hch : HasSum (fun A : Tuple n => pathMass L b A * (valK L b A * Auxiliary878.chords L A)) c := hc
  have hg : HasSum (fun A : Tuple n => pathMass L b A * domain L b A) e := he
  have hbr := Auxiliary890.bracket_of_sum (f := remainder L b) (((hr.sub hch).add hg).congr_fun
    (by intro A; simp only [remainder];ring))
  have houter : HasDerivWithinAt (frozen L n b) (a - c + e) (Ici 0) b := ho
  have h := hd.add houter
  simp only [Pi.add_def,sub_add_cancel] at h
  apply h.congr_deriv
  rw [hval,hbr];ring
end
end Auxiliary891

set_option linter.unusedVariables false in
theorem volume_marked_deficit_path_derivatives_c4
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] :
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let chordRates (A : Fin n → Finset Site) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
    let ζ := zetaReal L β
    let Fr (m : ℕ+) (A : Fin n → Finset Site) (U : Finset Site) :=
      pathEndDeficit L β (A 0) (A (Fin.rev 0)) U 1 m
    let res₁ (m : ℕ+) (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (B.card : ℝ) * contactResidual L β 1 B U *
        momentDeletionIncrement L β U B m v) (clusterOff U ω u)
    let res₂ (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B U +
        ζ * B.card * contactResidual L β 2 B U) * momentDeletionIncrement L β U B 1 u)
        (clusterOff U ω v)
    let endSum (A : Fin n → Finset Site) (f : Site → Site → (Bond → Bool) → ℝ) :=
      let U := pathUnion A
      gx * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v * ∫ ω, f u v ω ∂μ
    let dm (m : ℕ+) (A : Fin n → Finset Site) (i : Option (Fin n)) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω,
        let weight := match i with
          | none => (mergeRate L U Y).toReal
          | some j => (mergeRate L (A j) Y).toReal * ((Y.val.encard : ℝ≥0∞).toReal)
        weight * finLift (fun Y' => Fr m A (U ∪ Y') - Fr m A U) Y ∂μ
    let rmk (i : Fin n) (A : Fin n → Finset Site) :=
      gx * (A i).card * contactResidual L β 1 (A i) (otherClustersUnion A i) * Fr 1 A (pathUnion A)
    let EA (i : Fin n) (A : Fin n → Finset Site) :=
      (A i).card * (endSum A (fun u v ω => res₁ 1 A u v ω + res₁ 1 A v u ω) -
        chordRates A * Fr 1 A (pathUnion A) + dm 1 A none) + rmk i A + dm 1 A (some i)
    let EK (A : Fin n → Finset Site) :=
      endSum A (fun u v ω => res₁ 2 A u v ω + res₂ A u v ω) -
        chordRates A * Fr 2 A (pathUnion A) + dm 2 A none
    let branch (f : (Fin n → Finset Site) → ℝ) := F16.pathSum L n f
    let br (f : (Fin n → Finset Site) → ℝ) := rootBracketReal L β (branch f)
    let integ (f : (Fin n → Finset Site) → ℝ) :=
      Integrable (fun ω => branch f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let Cthree (i : Fin (n + 2)) := cycleSum L β (n + 2) (markVector [0, 1, i])
    HasDerivWithinAt (fun b : ℝ => secondMomentPathDeficit L b.toNNReal n)
      (3 * gx * secondMomentPathDeficit L β n +
        ((n : ℝ) + 2) * secondMomentPathDeficit L β (n + 1) +
        2 * markedPathDeficit L β (n + 1) (Fin.last n) + (Cthree 1).toReal +
        gx * ζ * (1 + vRate L β / 3) * pathDeficit L β n + br EK) (Ici 0) (β : ℝ) := by
  intro Site Space μ gx chordRates ζ Fr res₁ res₂ endSum dm rmk EA EK branch br integ Cthree
  have gen := fun (l : ℕ) (hl : 1 ≤ l) (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity l) =>
    moment_generator_of_inputs.{0}
      (fun _ _ _ J hJ f _ h => merger_generator_deriv J hJ f h)
      (fun _ h _ hc => attachment_normalization h hc)
      box_truncation (fun _ h _ hc => subcritical_uniform_integrability h hc) hl hb
  have hm := marked_attachment_means_of_inputs gen cluster_conditioning_indep
    (fun _ _ hb => spatial_mass_identities_of_inputs gen hb) hL hβ
  exact Auxiliary891.finish hL hβ hm.2.1

end Z6
