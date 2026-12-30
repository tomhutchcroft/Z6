module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.EntryStanding
import all Z6.Proofs.StoppedSpatialClockMassEquationAux
import all Z6.Proofs.NormalizedSpatialPathDeficitEquation
import all Z6.Proofs.NormalizedSpatialPathDeficitEquationAux
import all Z6.Proofs.PhasedDeficitPathInnerDerivative
import all Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import all Z6.Proofs.ClusterShapeScoreDifference
import all Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux
import all Z6.Proofs.LabelledLatticeIntegrability
import all Z6.Proofs.ExteriorDeficitByRootExposure
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Foundations.ClusterConditioning
import Z6.Model.Monotonicity
import Z6.Bridge.Moments

/-!
# Differentiation of the tested spatial clock
Retain the internal bonds of the seed in the path expansion so the clock is fixed on each term.
The two exterior sums use the mixed differentiation estimates for spatial paths.
-/

public section
open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
namespace Z6
namespace Auxiliary782
noncomputable section
open Classical Set Auxiliary545 Auxiliary565 Auxiliary783 Laplacian
open TreeWitnesses (toBonds mem_toBonds)
open Auxiliary78.Domain
variable {L : ℕ} {β t : ℝ≥0} {a : ℝ}

private abbrev Seed := Block × Finset Bond

private def bonds (ω : Bond → Bool) (U : Block) := (toBonds U.sym2).filter (fun e => ω e = true)
private def seed (i : Seed) : Set (Bond → Bool) := {ω | cluster ω 0 = ↑i.1 ∧ bonds ω i.1 = i.2}
private theorem seed_meas' (i : Seed) : MeasurableSet (seed i) := by
  have h : seed i = {ω | cluster ω 0 = ↑i.1} ∩ ⋂ e : Bond,
      {ω : Bond → Bool | (e ∈ toBonds i.1.sym2 ∧ ω e = true) ↔ e ∈ i.2} := by
    ext ω; simp [seed,bonds,Finset.ext_iff]
  rw [h]; refine (measurableSet_cluster_eq ..).inter (MeasurableSet.iInter fun e => ?_)
  have hm : MeasurableSet {ω : Bond → Bool | e ∈ toBonds i.1.sym2 ∧ ω e = true} := by
    by_cases h : e ∈ toBonds i.1.sym2
    · simp only [h,true_and]; exact measurableSet_eq_fun (measurable_pi_apply e) measurable_const
    simp [h]
  by_cases he : e ∈ i.2
  · simpa only [he,iff_true] using hm
  simpa only [he,iff_false,Set.compl_ofPred] using hm.compl

private theorem seed_clock {i : Block × Finset Bond} {ω : Bond → Bool} (hw : ω ∈ seed i) {c : Site} (hc : c ∈ i.1) (b : Site) :
    pivotalDist ω c b = pivotalDist (fun e => decide (e ∈ i.2)) c b := by
  obtain ⟨hu,he⟩ := hw
  refine Auxiliary671.pivotal_agree (q := ω) le_rfl (fun e => ?_) c b ?_
  · rw [← he];simp [bonds,Bool.le_iff_imp]
  rw [cluster_eq_of_mem (show c ∈ cluster ω 0 by rw [hu];exact hc),hu,← he]
  intro x hx y hy hxy
  simp [bonds,mem_toBonds,Finset.mem_coe.mp hx,Finset.mem_coe.mp hy]

private abbrev Id := Σ i : Seed, i.1 × i.1
private def count (i : Id) := pivotalDist (fun e => decide (e ∈ i.1.2)) i.2.1 i.2.2
private def prob (L : ℕ) (i : Seed) (x : ℝ) := (percolationMeasure L x.toNNReal).real (seed i)
private def coeff (L : ℕ) (φ : ℕ → ℝ) (i : Id) (x : ℝ) :=
  prob L i.1 x * (φ (count i) / sz i.1.1)

private theorem seed_bound (hL : 1 ≤ L) {x : ℝ} (ha : 0 < a) (hx : a ≤ x)
    (i : Seed) :
    DifferentiableAt ℝ (prob L i) x ∧ |deriv (prob L i) x| ≤ score L a * sz i.1 * prob L i x := by
  let A := i.1
  have hfinite := Auxiliary218.finite_bonds L A.finite_toSet
  let F := hfinite.toFinset
  let ext (s : F → Bool) (e : Bond) : Bool := if he : e ∈ F then s ⟨e, he⟩ else false
  let S : Set (F → Bool) := {s | ext s ∈ seed i}
  have hshape (b : ℝ≥0) :
      percolationMeasure L b (seed i) = percolationMeasure L b (cylinder F S) := by
    apply measure_congr
    filter_upwards [ae_open_has_positive_rate L b] with ω hω
    have hl (e : Bond) (he : ∃ u ∈ e.1, u ∈ (A : Set Site)) :
        ω e = ext (F.restrict ω) e := by
      by_cases hf : e ∈ F
      · simp [ext, hf, Finset.restrict]
      · have hfalse : ω e = false := Bool.eq_false_of_not_eq_true fun ht =>
          hf (hfinite.mem_toFinset.mpr ⟨hω e ht, he⟩)
        simp [ext, hf, hfalse]
    have hh : bonds ω A = bonds (ext (F.restrict ω)) A := by
      refine Finset.filter_congr fun e he => ?_
      obtain ⟨⟨u,v⟩,h⟩ := Quot.exists_rep e.val
      have hu : u ∈ e.val := h ▸ Sym2.mem_mk_left ..
      rw [hl e ⟨u,hu,Finset.mem_sym2_iff.mp (TreeWitnesses.mem_toBonds.mp he) _ hu⟩]
    change cluster ω 0 = ↑A ∧ bonds ω A = i.2 ↔
      cluster (ext (F.restrict ω)) 0 = ↑A ∧ bonds (ext (F.restrict ω)) A = i.2
    rw [hh]
    exact and_congr_left' ⟨fun h => cluster_eq_of_incident_agreement h hl,
      fun h => cluster_eq_of_incident_agreement h fun e he => (hl e he).symm⟩
  let weight (b : ℝ) (e : Bond) (q : Bool) :=
    if q = true then 1 - Real.exp (-b * bondRate L e) else Real.exp (-b * bondRate L e)
  let T := S.toFinite.toFinset
  have hformula (b : ℝ) (hb : 0 ≤ b) :
      (percolationMeasure L b.toNNReal (seed i)).toReal =
        ∑ s ∈ T, ∏ e : F, weight b e (s e) := by
    let p := percolationProfile L b.toNNReal
    let μ (e : F) := ProbabilityTheory.bernoulliMeasure true false (p e)
    rw [hshape b.toNNReal]
    change (Measure.infinitePi (fun e : Bond =>
      ProbabilityTheory.bernoulliMeasure true false (p e)) (cylinder F S)).toReal = _
    rw [Measure.infinitePi_cylinder _ (S.toFinite.measurableSet)]
    change ((Measure.pi μ) S).toReal = _
    have hT : (T : Set (F → Bool)) = S := S.toFinite.coe_toFinset
    rw [← hT, ← sum_measure_singleton, ENNReal.toReal_sum (fun s _ => measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    simpa only [measureReal_def, weight, Real.coe_toNNReal _ hb] using
      bernoulli_singleton_real L b.toNNReal e (s e)
  let W (s : F → Bool) (b : ℝ) := ∏ e : F, wt L e (s e) b
  have he : prob L i =ᶠ[𝓝 x] fun b => ∑ s ∈ T, W s b := by
    filter_upwards [eventually_gt_nhds (ha.trans_le hx)] with b hb using hformula b hb.le
  have hw (s : F → Bool) (e : F) := wt_bound hL ha hx e (s e)
  have hd s := HasDerivAt.fun_finsetProd (u := Finset.univ) fun e _ => (hw s e).1.hasDerivAt
  have hd' := (HasDerivAt.fun_sum (u := T) fun s _ => hd s).congr_of_eventuallyEq he
  refine ⟨hd'.differentiableAt,?_⟩
  rw [hd'.deriv, he.eq_of_nhds, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans <| Finset.sum_le_sum fun s _ => ?_
  refine (Finset.abs_sum_le_sum_abs ..).trans <| le_trans (b :=
    ∑ _e : F, (a⁻¹ + entryJ L) * W s x) (Finset.sum_le_sum fun e _ => ?_) ?_
  · have hp := Finset.prod_nonneg (s := (Finset.univ.erase e)) (fun j _ => (hw s j).2.1)
    rw [smul_eq_mul,abs_mul,abs_of_nonneg hp]
    refine (mul_le_mul_of_nonneg_left (hw s e).2.2 hp).trans_eq ?_
    conv_rhs => unfold W; rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e)]
    ring
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,← mul_assoc]
  have hj := entryJ_pos hL
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun e _ => (hw s e).2.1)
  exact (mul_le_mul_of_nonneg_right (incident_bound L A) (by positivity : 0 ≤ a⁻¹ + entryJ L)).trans_eq
    (by unfold score; ring)

private theorem disj : Pairwise (Function.onFun Disjoint seed) := by
  rintro ⟨U,E⟩ ⟨V,F⟩ h
  refine Set.disjoint_left.mpr fun ω ⟨hu,he⟩ ⟨hv,hf⟩ => ?_
  have e : U = V := Finset.coe_inj.mp (hu.symm.trans hv)
  subst V
  exact h (Prod.ext rfl (he.symm.trans hf))

private theorem cover (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    (⋃ i, seed i) =ᵐ[percolationMeasure L β] Set.univ := by
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
  obtain ⟨U,hU⟩ := (hw 0).exists_finset_coe
  simp only [Set.mem_univ,iff_true,Set.mem_iUnion]
  exact ⟨(U,bonds ω U),hU.symm,rfl⟩

private theorem prob_sum (hb : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) :
    HasSum (fun i : Seed => (percolationMeasure L β).real (seed i) * sz i.1 ^ k) (M L β k) := by
  obtain ⟨hi,he⟩ := Auxiliary545.moment hb 0 k
  have hs := hasSum_integral_iUnion seed_meas' disj hi.integrableOn
  rw [setIntegral_congr_set (cover hb),setIntegral_univ,he] at hs
  refine hs.congr_fun fun i => ?_
  rw [← smul_eq_mul, ← setIntegral_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (seed_meas' i)] with ω hw
  change _ = ((cluster ω 0).encard : ℝ≥0∞).toReal ^ k
  rw [hw.1, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]

private theorem big (i : Id) : 1 ≤ sz i.1.1 := by
  exact_mod_cast Finset.card_pos.mpr (show i.1.1.Nonempty from ⟨_,i.2.1.2⟩)

variable {φ : ℕ → ℝ} {D : ℝ}

private theorem regular (hL : 1 ≤ L) (ha : 0 < a) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hφ : ∀ n, φ n ∈ Icc 0 D) :
    Regular L a t (coeff L φ) (fun i => sz i.1.1) := by
  have hD := (hφ 0).1.trans (hφ 0).2
  have hnn i := div_nonneg (hφ (count i)).1 (Nat.cast_nonneg (α := ℝ) i.1.1.card)
  have hp i x : 0 ≤ coeff L φ i x := mul_nonneg measureReal_nonneg (hnn i)
  refine ⟨fun _ => Nat.cast_nonneg _, hp, fun i _ _ => big i, ?_, ?_⟩
  · intro i x hx
    obtain ⟨hd,hs⟩ := seed_bound hL ha hx i.1
    refine ⟨hd.mul_const _,?_⟩
    unfold coeff
    rw [deriv_mul_const hd,abs_mul,abs_of_nonneg (hnn i),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (hnn i)
  intro k
  refine ⟨M L t (k+2) * D,fun x hx => ?_⟩
  have hb := subcrit hx ht
  let g (i : Id) := coeff L φ i x * sz i.1.1 ^ k
  have hg (i : Id) : 0 ≤ g i := mul_nonneg (hp ..) (pow_nonneg (Nat.cast_nonneg _) _)
  have hle (i : Seed) : ∑' j : i.1 × i.1, g ⟨i,j⟩ ≤ prob L i x * sz i.1 ^ (k+2) * D := by
    rw [tsum_fintype]
    refine (Finset.sum_le_sum (g := fun _ => prob L i x * D * sz i.1 ^ k) fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((div_le_self (hφ _).1 (big ⟨i,j⟩)).trans (hφ _).2) measureReal_nonneg)
        (pow_nonneg (Nat.cast_nonneg _) k)).trans_eq ?_
    simp [sz,pow_add]
    ring
  have hs := (prob_sum hb (k+2)).summable.mul_right D
  have h := Summable.of_nonneg_of_le (fun i => tsum_nonneg fun j => hg ⟨i,j⟩) hle hs
  have hg' := (summable_sigma_of_nonneg hg).mpr ⟨fun _ => (hasSum_fintype _).summable, h⟩
  refine ⟨hg',?_⟩
  change ∑' i, g i ≤ _
  rw [hg'.tsum_sigma]
  refine (h.tsum_le_tsum hle hs).trans ?_
  simp only [prob,tsum_mul_right,(prob_sum hb (k+2)).tsum_eq]
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (volumeMoment_lt_top ht _).ne
    (lintegral_cluster_mono L hx (Bridge.measurable_coe_encard.pow_const _)
      (fun _ _ h => pow_le_pow_left' (ENat.toENNReal_le.mpr (Set.encard_le_encard h)) _))) hD

private theorem fits {A : Id → Block} (h : ∀ i, A i ⊆ i.1.1) :
    Fits L (coeff L φ) (fun i => sz i.1.1) A := by
  intro i x hx
  have hμ := (mul_ne_zero_iff.mp hx).1
  have hm : percolationMeasure L x.toNNReal {ω | cluster ω 0 = ↑i.1.1} ≠ 0 := by
    intro he
    have hzero : percolationMeasure L x.toNNReal (seed i.1) = 0 :=
      measure_mono_null (fun _ hw => hw.1) he
    exact hμ (by simp [prob,measureReal_def,hzero])
  rw [Auxiliary93.rootProb_eq] at hm
  split_ifs at hm with h0
  · have hp : p L x.toNNReal ∅ i.1.1 ≠ 0 := ENNReal.toReal_ne_zero.mpr
      ⟨hm, by unfold Auxiliary93.shapeProb; finiteness⟩
    exact ⟨Nat.cast_le.mpr (Finset.card_le_card (h i)), fun z hz => by
      simpa using span_bound hp h0 (h i hz)⟩
  contradiction

private abbrev J := (Id × Block) × Block
private def leftB (i : Id) : Block := {i.2.1.val}
private def rightB (i : Id) : Block := {i.2.2.val}
private def base (i : Id) := i.1.1
private def u₁ (i : Id × Block) := base i.1
private def u₂ (i : Id × Block) := base i.1 ∪ i.2
private def sidesW (L : ℕ) (φ : ℕ → ℝ) (U : Id × Block → Block) :=
  extend L (extend L (coeff L φ) base leftB) U (fun i => rightB i.1)
private def wavesW (i : J) (k : Space) := V (-k) i.1.2 * V k i.2

private theorem smoothW (hL : 1 ≤ L) (ha : 0 < a) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hφ : ∀ n, φ n ∈ Icc 0 D) (U : Id × Block → Block) {x : ℝ} (hx : x ∈ Ioo a (t : ℝ)) :
    (∀ k, Summable (fun i => (sidesW L φ U i x : ℂ) * wavesW i k)) ∧
    Mixed (total (sidesW L φ U) wavesW) x := by
  have hr := regular hL ha ht hφ
  have hf := fits (L := L) (φ := φ) (A := leftB) fun i => Finset.singleton_subset_iff.mpr i.2.1.2
  have hg := fits (L := L) (φ := φ) (A := rightB) fun i => Finset.singleton_subset_iff.mpr i.2.2.2
  have h₁ := extend_reg hL ha ht hr base leftB hf
  have h₂ := extend_reg hL ha ht h₁ U (fun i => rightB i.1) (old_fit hr hg)
  exact series_data hL ha h₂ (G := wavesW) (k := 4) (C := 1 + 24 * (L : ℝ)^2)
    (by positivity) (fun i y h => waves (h₂.big i y h)
      (old_fit h₁ (ext_fit hr hf) i y h)
      (ext_fit h₁ (old_fit hr hg) i y h)) hx

private theorem contact (hb : (β : ℝ≥0∞) < criticalIntensity L) (k : Space) (U : Block)
    (b c : Auxiliary545.Site) :
    (∑' x : Auxiliary580.Out U, ∑' y : Auxiliary580.Out U, (interaction L (x.val - b) : ℂ) *
      (interaction L (y.val - c) : ℂ) * Auxiliary580.vol L β U x y k) =
      F L β U {b} {c} (V (-k)) (V k) := by
  have ep := Auxiliary580.pair_labels L {b} {c} (fun x y : Auxiliary580.Out U => Auxiliary580.vol L β U x y k)
  simp only [Finset.sum_singleton] at ep
  rw [ep, Auxiliary580.pair_vol L β _ _ _ _ (by rfl)]
  have he (u v) : Auxiliary547.kernel L β k U u v =
      ∫ ω, I L β U k (V (-k)) u v ω ∂percolationMeasure L β := (exterior_deficit_by_root_exposure_of_inputs
    (fun _ _ _ _ _ h => cluster_conditioning_indep _ _ _ _ h) L _ hb U u v 1 k).2.2.2.2.2
  change (∑' u, ∑' v, ((attachWeight L {b} u * attachWeight L {c} v : ℝ) : ℂ) *
    Auxiliary547.kernel L β k U u v) = _
  rw [expose hb _ _ _ k zero_le_one (fun X => by simpa using vs (-k) X)]
  simp_rw [he]
  rw [tsum_eq_sum (s := sites L U {b})]
  · refine Finset.sum_congr rfl fun u _ => tsum_eq_sum (s := sites L U {c}) ?_
    intro v hv; by_cases h : v ∈ U
    · simp [I,delZero hb k h,finLift]
    simp [Auxiliary47.attachWeight_zero_of_notMem L {c} v (by simpa [sites,h] using hv)]
  intro u hu; by_cases h : u ∈ U
  · simp [I,clusterOff_of_mem h,finLift,V,fourierVolume]
  simp [Auxiliary47.attachWeight_zero_of_notMem L {b} u (by simpa [sites,h] using hu)]

private theorem partition {g : (Bond → Bool) → ℂ} {w : Seed → ℂ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : ∀ i, ∀ ω ∈ seed i, g ω = w i)
    (hs : Summable fun i => ((percolationMeasure L β).real (seed i) : ℂ) * w i) :
    (∫ ω, g ω ∂percolationMeasure L β) = ∑' i, ((percolationMeasure L β).real (seed i) : ℂ) * w i := by
  let μ := percolationMeasure L β
  have he i : g =ᵐ[μ.restrict (seed i)] fun _ => w i :=
    (ae_restrict_mem (seed_meas' i)).mono (hg i)
  have hi : IntegrableOn g (⋃ i, seed i) μ := by
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun i => (integrable_const _).congr (he i).symm) (hs.norm.congr fun i => ?_)
    have hn : (fun x => ‖g x‖) =ᵐ[μ.restrict (seed i)] fun _ => ‖w i‖ := (he i).fun_comp norm
    rw [integral_congr_ae hn, setIntegral_const, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg measureReal_nonneg,smul_eq_mul]
  have h := integral_iUnion seed_meas' disj hi
  rw [setIntegral_congr_set (cover hb),setIntegral_univ] at h
  exact h.trans (tsum_congr fun i => by
    rw [integral_congr_ae (he i),setIntegral_const,Complex.real_smul])

private def weightW (L : ℕ) (φ : ℕ → ℝ) (x : ℝ) (k : Space) (i : Id) :=
  ((φ (count i) / sz i.1.1 : ℝ) : ℂ) *
    F L x.toNNReal (base i) (leftB i) (rightB i) (V (-k)) (V k)

private theorem expansion (hL : 1 ≤ L) (ha : 0 < a) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hφ : ∀ n, φ n ∈ Icc 0 D) {x : ℝ} (hx : x ∈ Ioo a (t : ℝ)) (k : Space) :
    labelledPhasedClockH L x.toNNReal (F19.rescaledTorusFrequency 1 k) (fun n => φ n) =
      total (sidesW L φ u₁) wavesW x k - total (sidesW L φ u₂) wavesW x k := by
  have hb := subcrit (show x.toNNReal ≤ t by simpa using Real.toNNReal_mono hx.2.le) ht
  have h₁ := (smoothW hL ha ht hφ u₁ hx).1 k
  have h₂ := (smoothW hL ha ht hφ u₂ hx).1 k
  let w := weightW L φ x k
  let v (i : Id) := (prob L i.1 x : ℂ) * w i
  have hv : HasSum v (total (sidesW L φ u₁) wavesW x k - total (sidesW L φ u₂) wavesW x k) := by
    have h := (h₁.hasSum.sub h₂.hasSum)
    have h' := h.prod_fiberwise fun i => ((h₁.sub h₂).prod_factor i).hasSum
    refine (h'.prod_fiberwise fun i => (h'.summable.prod_factor i).hasSum).congr_fun fun i => ?_
    have hs (U : Block) :=
      (series hL hb le_rfl U (rightB i) (k := 1) zero_le_one
        (f := V k) (fun Y => by simpa using vs k Y)).1.summable
    simp only [v,w,weightW,F,test,inc,T]
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun X => ?_
    rw [← (hs (base i)).tsum_sub (hs (base i ∪ X)),← tsum_mul_left,← tsum_mul_left,
      ← tsum_mul_left,← tsum_mul_left]
    refine tsum_congr fun Y => ?_
    simp only [sidesW,Auxiliary565.extend,u₁,u₂,wavesW,coeff,Complex.ofReal_mul]
    ring
  rw [← hv.tsum_eq,hv.summable.tsum_sigma]
  let W (i : Seed) := ∑' j : i.1 × i.1, w ⟨i,j⟩
  have hw (i : Seed) : ∑' j : i.1 × i.1, v ⟨i,j⟩ = (prob L i x : ℂ) * W i :=
    by simp only [v, W, tsum_mul_left]
  simp_rw [hw]
  unfold labelledPhasedClockH rootBracketComplex
  refine partition (w := W) hb ?_ (hv.summable.sigma.congr hw)
  intro i ω hω
  dsimp only
  rw [hω.1,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast]
  unfold W
  rw [tsum_fintype,Fintype.sum_prod_type, Finset.sum_div,← Finset.sum_attach]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_div,← Finset.sum_attach]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [seed_clock hω b.2, Auxiliary855.phase_eq, w, weightW, count, base, leftB, rightB, sz,
    Complex.ofReal_div,Complex.ofReal_natCast,div_mul_eq_mul_div]
  rw [← contact hb k]
  rfl

private theorem test_bdd (hφ : ∀ n, φ n ∈ Icc 0 D) :
    BddAbove (Set.range fun n => ‖(φ n : ℂ)‖) := by
  refine ⟨D,?_⟩
  rintro _ ⟨n,rfl⟩
  dsimp only
  rw [Complex.norm_real, Real.norm_of_nonneg (hφ n).1]
  exact (hφ n).2

private theorem tested_wave (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hφ : ∀ n, φ n ∈ Icc 0 D) (k : Space) :
    labelledPhasedClockH L β (F19.rescaledTorusFrequency 1 k) (fun n => φ n) =
      wave (clockLabelledMeasure L β) displacement (fun p => φ p.2.1) k := by
  rw [Auxiliary883.label_eq hb _ _ (Auxiliary883.label_integrable hb _ (test_bdd hφ) (by simp))]
  simp only [clockLabelledH,Auxiliary855.phase_eq,wave,displacement]

private theorem mixed (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) (hφ : ∀ n, φ n ∈ Icc 0 D) :
    ∃ A : Space → ℂ, ContDiff ℝ 2 A ∧
      (∀ k, HasDerivAt (fun b : ℝ =>
        labelledPhasedClockH L b.toNNReal (F19.rescaledTorusFrequency 1 k) (fun n => φ n))
        (A k) (β : ℝ)) ∧
      HasDerivAt (fun b : ℝ => clockLabelledH L b.toNNReal f φ) (-(laplacian A 0).re) (β : ℝ) := by
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  obtain ⟨a,ha,ha'⟩ := exists_between hx
  have hβ : (β : ℝ) ∈ Ioo a (t : ℝ) := ⟨ha',by exact_mod_cast hbt⟩
  let G U := total (sidesW L φ U) wavesW
  have hc U x (h : x ∈ Ioo a (t : ℝ)) : ContDiff ℝ 2 (G U x) :=
    (smoothW hL ha ht hφ U h).2.choose_spec.1
  obtain ⟨A,_,hA,hd,h₁⟩ := (smoothW hL ha ht hφ u₁ hβ).2
  obtain ⟨B,_,hB,he,h₂⟩ := (smoothW hL ha ht hφ u₂ hβ).2
  refine ⟨A-B,hA.sub hB,fun k => ?_,?_⟩
  · refine ((hd k).sub (he k)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hβ] with x h using expansion hL ha ht hφ h k
  rw [hA.contDiffAt.laplacian_sub hB.contDiffAt,Complex.sub_re]
  refine (h₁.sub h₂).neg.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hβ] with x h
  have hb' := subcrit (show x.toNNReal ≤ t by simpa using Real.toNNReal_mono h.2.le) ht
  have hw : wave (clockLabelledMeasure L x.toNNReal) displacement (fun p => φ p.2.1) =
      G u₁ x - G u₂ x := funext fun k => (tested_wave hb' hφ k).symm.trans (expansion hL ha ht hφ h k)
  have := label_finite hb'
  have hi : Integrable (fun p : Label => φ p.2.1) (clockLabelledMeasure L x.toNNReal) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable D (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (hφ _).1]; exact (hφ _).2)
  have hj := (path_moment hL hb' (by rw [Real.coe_toNNReal _ (ha.trans h.1).le]; exact ha.trans h.1)).1
  have hl := (curvature (v := displacement) hi (fun p => (hφ _).1)
    ((hj.mul_const D).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hφ _).1)]
        exact mul_le_mul_of_nonneg_left (hφ _).2 (sq_nonneg _)))).2
  rw [hw,(hc u₁ x h).contDiffAt.laplacian_sub (hc u₂ x h).contDiffAt,Complex.sub_re] at hl
  exact (neg_eq_iff_eq_neg.mpr hl).symm

private theorem clockLabelledMeasure_map_clock {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (clockLabelledMeasure L β).map (fun p : Label => p.2.1) = clockMuH L β := by
  ext A hA
  have hm : Measurable (fun p : Label => p.2.1) := by fun_prop
  rw [clockMuH, Measure.map_apply measurable_snd hA, Measure.map_apply hm hA]
  unfold clockLabelledMeasure clockSeedH F18.seedClockSum
  simp only [Measure.sum_apply _ (hA.preimage hm), Measure.sum_apply _ (hA.preimage measurable_snd),
    _root_.sum_apply,
    smul_apply, smul_eq_mul]
  refine tsum_congr fun F => Finset.sum_congr rfl fun E _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => tsum_congr fun N => ?_
  rw [Measure.map_apply (measurable_of_countable _) (hA.preimage hm)]
  by_cases hN : N ∈ A
  · have ha : (fun p : Site × Site => ((F, E), N, p)) ⁻¹'
        ((fun p : Label => p.2.1) ⁻¹' A) = univ := by ext p; simpa
    have hd : (F, N) ∈ (Prod.snd : Finset Site × ℕ → ℕ) ⁻¹' A := hN
    rw [ha, Auxiliary883.exteriorLabels_mass hβ, Measure.dirac_apply' _ (hA.preimage measurable_snd),
      Set.indicator_of_mem hd, Pi.one_apply, mul_one]
  · have ha : (fun p : Site × Site => ((F, E), N, p)) ⁻¹'
        ((fun p : Label => p.2.1) ⁻¹' A) = ∅ := by ext p; simpa
    have hd : (F, N) ∉ (Prod.snd : Finset Site × ℕ → ℕ) ⁻¹' A := hN
    rw [ha, measure_empty, Measure.dirac_apply' _ (hA.preimage measurable_snd),
      Set.indicator_of_notMem hd]
    simp

private theorem wave_zero (hb : (β : ℝ≥0∞) < criticalIntensity L) (hu : 0 < cycleUnitU L β 2)
    (z : ℝ) :
    (wave (clockLabelledMeasure L β) displacement
      (fun p => clockTest (clockScale L β) z p.2.1) 0).re =
      clockHTransform L β z * cycleUnitU L β 2 := by
  simp only [wave, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    integral_complex_ofReal,Complex.ofReal_re,clockHTransform,clockH,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hu.le),smul_eq_mul]
  rw [← clockLabelledMeasure_map_clock hb,integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  field_simp

private theorem raw_int (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) (hφ : ∀ n, φ n ∈ Icc 0 D) :
    Integrable (fun p : Label => ‖displacement p‖ ^ 2 * φ p.2.1) (clockLabelledMeasure L β) :=
  (((path_moment hL hb hx).1.mul_const D).mono' (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hφ _).1)]
      exact mul_le_mul_of_nonneg_left (hφ _).2 (sq_nonneg _)))

private theorem gen_cast (φ : ℕ → ℝ) :
    clockGeneratorTest (fun n => (φ n : ℂ)) = fun n => ((clockGeneratorTest φ n : ℝ) : ℂ) := by
  funext n
  simp [clockGeneratorTest]

-- The two nonnegative terms have finite curvature separately, by the

private theorem lap_test (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) (hu : 0 < cycleUnitU L β 2)
    (ha : ∀ i, ContDiffAt ℝ 2 (Auxiliary565.axis L β i) 0)
    (hs : -(∑ i, iteratedDeriv 2 (Auxiliary565.axis L β i) 0) = xiSqReal L β * (1 + uRate L β))
    {A R : E → ℂ} (hd : ContDiffAt ℝ 2 A 0) (hr : ContDiffAt ℝ 2 R 0)
    {a b c : ℝ} (hb' : 0 < b) (hc : 0 < c) (z : ℝ)
    (htest : φ = clockTest (clockScale L β) z) (hφ : ∀ n, φ n ∈ Icc 0 D)
    (he : ∀ᶠ k in 𝓝 (0:E), A k =
      (a : ℂ) * markRayleigh L β (Auxiliary580.θ k) *
        wave (clockLabelledMeasure L β) displacement (fun p => φ p.2.1) k +
      (b : ℂ) * wave (clockLabelledMeasure L β) displacement
        (fun p => clockGeneratorTest φ p.2.1) k +
      (c : ℂ) * clockPhasedSource L β (fun n => φ n) k + R k) :
    Integrable (fun p : ℕ × ℕ × Auxiliary545.Site => (1 + ‖sourceDisp p‖ ^ 2) * φ p.1) (F18.sourceLaw L β) ∧
    ContDiffAt ℝ 2 (clockPhasedSource L β (fun n => φ n)) 0 ∧
    -(laplacian A 0).re =
      a * (clockLabelledH L β f φ + xiSqReal L β * (1 + uRate L β) *
        (clockHTransform L β z * cycleUnitU L β 2)) +
      b * clockLabelledH L β f (clockGeneratorTest φ) -
      c * (laplacian (clockPhasedSource L β (fun n => φ n)) 0).re - (laplacian R 0).re := by
  let μ := clockLabelledMeasure L β
  let ν := F18.sourceLaw L β
  let H := wave μ displacement (fun p => φ p.2.1)
  let N := wave μ displacement (fun p => clockGeneratorTest φ p.2.1)
  let S := clockPhasedSource L β (fun n => φ n)
  let B := fun k => (A k).re - (R k).re - a * (markRayleigh L β (Auxiliary580.θ k)).re * (H k).re
  have : IsFiniteMeasure μ := label_finite hb
  have hi : Integrable (fun p : Label => φ p.2.1) μ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable D (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (hφ _).1]; exact (hφ _).2)
  obtain ⟨hH,hHl⟩ := curvature hi (fun p => (hφ _).1) (raw_int hL hb hx hφ)
  have hf (i : Fin 6) : ContDiffAt ℝ 2 (fun t => B (ray i t)) 0 := by
    have hax : ContDiffAt ℝ 2 (fun t => (markRayleigh L β (Auxiliary580.θ (ray i t))).re) 0 := by
      simp only [ray, Auxiliary565.axis_eq]
      exact ha i
    have re := Complex.reCLM.contDiff (n := (2 : WithTop ℕ∞))
    exact (((re.contDiffAt.comp 0 (along hd i)).sub (re.contDiffAt.comp 0 (along hr i))).sub
      ((contDiffAt_const.mul hax).mul (re.contDiffAt.comp 0 (along hH i))))
  have hn : Integrable (fun p : Label => clockGeneratorTest φ p.2.1) μ := by
    have hh := Auxiliary883.label_integrable hb (F19.rescaledTorusFrequency 1 0)
      (ψ := clockGeneratorTest (fun n => (φ n : ℂ))) (test_bdd hφ) (by simp)
    simp only [Auxiliary855.phase_eq,inner_zero_left,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
      one_mul, gen_cast] at hh
    exact hh.re
  have h0 (p : Label) : 0 ≤ clockGeneratorTest φ p.2.1 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hφ _).1)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => (hφ _).1))
  have h1 : Integrable (fun _ => (1:ℝ)) ν := by
    simpa using (Auxiliary883.source_integrable hb (fun _ => (1:ℂ)) (M := 1) (by simp)).re
  have : IsFiniteMeasure ν := (integrable_const_iff.mp h1).resolve_left one_ne_zero
  have hj : Integrable (fun p : ℕ × ℕ × Auxiliary545.Site => φ p.1) ν :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable D (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (hφ _).1]; exact (hφ _).2)
  have hh : ∀ᶠ k in 𝓝 (0:E), B k = b * (N k).re + c * (S k).re := by
    filter_upwards [he] with k hk
    unfold B
    rw [hk, ← Auxiliary565.real_ray hb k]
    simp only [H,N,S,μ,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_im]
    ring
  have hn' := Auxiliary783.moment (v := displacement) hn h0 (F := fun k => B k / b)
    (fun i => (hf i).div_const b) (by
      filter_upwards [hh] with k hk
      rw [← sub_div, le_div_iff₀ hb', hh.self_of_nhds, hk]
      have h : 0 ≤ (S 0).re - (S k).re := drop_nn (v := sourceDisp) hj (fun p => (hφ _).1) k
      change ((N 0).re - (N k).re) * b ≤ _
      linarith only [mul_nonneg hc.le h])
  have hj' := Auxiliary783.moment (v := sourceDisp) hj (fun p => (hφ _).1) (F := fun k => B k / c)
    (fun i => (hf i).div_const c) (by
      filter_upwards [hh] with k hk
      rw [← sub_div, le_div_iff₀ hc, hh.self_of_nhds, hk]
      have h : 0 ≤ (N 0).re - (N k).re := drop_nn (v := displacement) hn h0 k
      change ((S 0).re - (S k).re) * c ≤ _
      linarith only [mul_nonneg hb'.le h])
  obtain ⟨hnc,hnl⟩ := curvature hn h0 hn'
  have hsc : ContDiffAt ℝ 2 S 0 := (curvature hj (fun p => (hφ _).1) hj').1
  refine ⟨by simp only [add_mul,one_mul]; exact hj.add hj',hsc,?_⟩
  let G := fun k => (a : ℂ) * markRayleigh L β (Auxiliary580.θ k) * H k +
    (b : ℂ) * N k + (c • S) k + R k
  have heg : A =ᶠ[𝓝 0] G := by
    filter_upwards [he] with k hk
    simpa only [G,H,N,S,μ,Pi.smul_apply,Complex.real_smul] using hk
  have hcs : ContDiffAt ℝ 2 (c • S) 0 := contDiffAt_const.smul hsc
  have h := Auxiliary565.lap_equation hL hb ha hs a b (hd.congr_of_eventuallyEq heg.symm)
    hH hnc hcs hr (fun _ => rfl)
  have hw : (H 0).re = clockHTransform L β z * cycleUnitU L β 2 := by
    unfold H; rw [htest]; exact wave_zero hb hu z
  rw [← (InnerProductSpace.laplacian_congr_nhds heg).eq_of_nhds, hnl, hHl, hw,
    InnerProductSpace.laplacian_smul c hsc, Complex.smul_re, smul_eq_mul] at h
  change (laplacian A 0).re = a * (-clockLabelledH L β f φ - _) +
    b * -clockLabelledH L β f (clockGeneratorTest φ) + _ + _ at h
  rw [h]
  unfold S
  ring

-- Divided differences stay uniformly bounded for the geometric tests.
private def dd (q r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => q^n + r * dd q r n

private theorem dd_id (q r : ℝ) (n : ℕ) :
    r ^ n - q ^ n = (r-q) * dd q r n ∧ (n : ℝ) * q^n = q * dd q q n := by
  induction n with
  | zero => simp [dd]
  | succ n ih =>
    simp only [dd, pow_succ, Nat.cast_succ]
    constructor
    · linear_combination r * ih.1
    · linear_combination q * ih.2

private theorem dd_bound {q r s : ℝ} (hq : q ∈ Icc 0 s) (hr : r ∈ Icc 0 s) (hs : s < 1)
    (n : ℕ) : dd q r n ∈ Icc 0 (1-s)⁻¹ := by
  have h : 0 < 1-s := sub_pos.mpr hs
  induction n with
  | zero => exact ⟨le_rfl,inv_nonneg.mpr h.le⟩
  | succ n ih =>
    rw [dd]
    refine ⟨add_nonneg (pow_nonneg hq.1 _) (mul_nonneg hr.1 ih.1), ?_⟩
    refine (add_le_add (pow_le_one₀ hq.1 (hq.2.trans hs.le))
      (mul_le_mul hr.2 ih.2 ih.1 (hq.1.trans hq.2))).trans_eq ?_
    field_simp
    ring

private theorem dd_close {q r s : ℝ} (hq : q ∈ Icc 0 s) (hr : r ∈ Icc 0 s) (hs : s < 1)
    (n : ℕ) : |dd q r n - dd q q n| ≤ |r-q| * (1-s)⁻¹ ^ 2 := by
  have h : 0 < 1-s := sub_pos.mpr hs
  induction n with
  | zero => simp only [dd,sub_self,abs_zero]; positivity
  | succ n ih =>
    rw [dd,dd, show q^n + r * dd q r n - (q^n + q * dd q q n) =
      (r-q) * dd q r n + q * (dd q r n - dd q q n) by ring]
    refine (abs_add_le ..).trans ?_
    have h₁ := dd_bound hq hr hs n
    rw [abs_mul,abs_mul,abs_of_nonneg h₁.1,abs_of_nonneg hq.1]
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁.2 (abs_nonneg _))
      (mul_le_mul hq.2 ih (abs_nonneg _) (hq.1.trans hq.2))).trans_eq ?_
    field_simp
    ring

private theorem raw_cont (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) (hφ : ∀ n, φ n ∈ Icc 0 D) :
    ContinuousAt (fun b : ℝ => clockLabelledH L b.toNNReal f φ) (β : ℝ) :=
  (mixed hL hb hx hφ).choose_spec.2.2.continuousAt

private theorem moving (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) {x q v d : ℝ} {b r : ℝ → ℝ} (hb₀ : b x = (β : ℝ))
    (hbc : ContinuousAt b x) (hq : q ∈ Ioo 0 1) (hr₀ : r x = q) (hr : HasDerivAt r v x)
    (hd : HasDerivAt (fun y => clockLabelledH L (b y).toNNReal f (fun n => q^n)) d x) :
    HasDerivAt (fun y => clockLabelledH L (b y).toNNReal f (fun n => r y ^ n))
      (d + v * clockLabelledH L β f (dd q q)) x := by
  obtain ⟨s,hqs,hs⟩ := exists_between hq.2
  have hq' : q ∈ Icc 0 s := ⟨hq.1.le,hqs.le⟩
  have hc : ENNReal.ofReal (b x) < criticalIntensity L := by simpa [hb₀] using hb
  have he : ∀ᶠ y in 𝓝 x, r y ∈ Icc 0 s ∧ 0 < ((b y).toNNReal : ℝ) ∧
      ((b y).toNNReal : ℝ≥0∞) < criticalIntensity L := by
    filter_upwards [hr.continuousAt.eventually (Icc_mem_nhds (hr₀.symm ▸ hq.1) (hr₀.symm ▸ hqs)),
      hbc.eventually (lt_mem_nhds (show 0 < b x by rwa [hb₀])),
      (ENNReal.continuous_ofReal.continuousAt.comp hbc).eventually (gt_mem_nhds hc)] with y hy h hcrit
    exact ⟨hy,by rwa [Real.coe_toNNReal _ h.le],hcrit⟩
  let W (y : ℝ) (ψ : ℕ → ℝ) := clockLabelledH L (b y).toNNReal f ψ
  have hcont {ψ : ℕ → ℝ} {M} (hψ : ∀ n, ψ n ∈ Icc 0 M) :
      Tendsto (fun y => W y ψ) (𝓝 x) (𝓝 (clockLabelledH L β f ψ)) := by
    have h := raw_cont hL hb hx hψ
    rw [← hb₀] at h
    simpa only [ContinuousAt, Function.comp_def, hb₀, Real.toNNReal_coe] using h.comp hbc
  let g y := W y (dd q (r y))
  have hg : Tendsto g (𝓝 x) (𝓝 (clockLabelledH L β f (dd q q))) := by
    have h₁ := hcont (dd_bound hq' hq' hs)
    have h₂ := hcont (ψ := fun _ => 1) (M := 1) fun _ => ⟨zero_le_one,le_rfl⟩
    have hzero : Tendsto (fun y => W y (fun _ => 1) * (|r y-q| * (1-s)⁻¹ ^ 2)) (𝓝 x) (𝓝 0) := by
      simpa only [hr₀, sub_self, abs_zero, zero_mul, mul_zero] using h₂.mul ((hr.continuousAt.tendsto.sub_const q).abs.mul_const ((1-s)⁻¹ ^ 2))
    have hdiff : Tendsto (fun y => g y - W y (dd q q)) (𝓝 x) (𝓝 0) := by
      apply squeeze_zero_norm' _ hzero
      filter_upwards [he] with y hy
      obtain ⟨hy,hx',hb'⟩ := hy
      have h₃ := raw_int hL hb' hx' (dd_bound hq' hy hs)
      have h₄ := raw_int hL hb' hx' (dd_bound hq' hq' hs)
      have h₅ := raw_int hL hb' hx' (φ := fun _ => 1) (D := 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
      unfold g W clockLabelledH
      erw [← integral_sub h₃ h₄,← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans (integral_mono (h₃.sub h₄).norm
        (h₅.mul_const _) fun p => ?_)
      simp only [mul_one,← mul_sub,norm_mul,
        Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (dd_close hq' hy hs _) (sq_nonneg _)
    simpa using hdiff.add h₁
  rw [hasDerivAt_iff_tendsto_slope] at hd hr ⊢
  refine (hd.add (hr.mul (hg.mono_left nhdsWithin_le_nhds))).congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with y hy
  obtain ⟨hy,hx',hb'⟩ := hy
  have hp (n : ℕ) : q^n ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg hq.1.le _,pow_le_one₀ hq.1.le hq.2.le⟩
  have heq : W y (fun n => r y^n) = W y (fun n => q^n) + (r y-q) * g y := by
    unfold g W clockLabelledH
    rw [← integral_const_mul]
    erw [← integral_add (raw_int hL hb' hx' hp)
      ((raw_int hL hb' hx' (dd_bound hq' hy hs)).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [displacement,f]
    rw [sub_eq_iff_eq_add.mp (dd_id q (r y) p.2.1).1]
    ring
  simp only [slope_def_field,hr₀]
  unfold W at heq
  rw [heq]
  ring

set_option linter.unusedVariables false in
private theorem generator_eq
    (h_labelled_clock_generator_and_exact_remainder : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβpos : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)) (hk : ‖k‖ * corrLength L β ≤ 1)
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖)),
    let θ := F19.rescaledTorusFrequency 1 k
    let e : (Fin 6 → ℤ) → ℂ := fun z => mFourier z θ
    let μ (b : ℝ) := labelledPhasedClockH L b.toNNReal θ φ
    let logTau (b : ℝ) := Real.log (chiReal L b * phi L b.toNNReal θ)
    let U₃ := cycleUnitU L β 3
    let a := switchingFactor L β
    ∃ hθ : torusFreqNorm θ * corrLength L β ≤ 1,
      0 < chiReal L β * phi L β θ ∧ 0 < a ∧ 0 < U₃ ∧
      (∀ z, e z = Complex.exp (Complex.I * (inner ℝ k (latticeEuclid z) : ℝ))) ∧
      DifferentiableWithinAt ℝ logTau (Set.Ici 0) β ∧
      (∀ ψ ∈ [φ, clockGeneratorTest φ],
        (Integrable (fun p : (Finset (Fin 6 → ℤ) × Finset Bond) × ℕ ×
            (Fin 6 → ℤ) × (Fin 6 → ℤ) => e (p.2.2.2 - p.2.2.1) * ψ p.2.1)
          (clockLabelledMeasure L β)) ∧
        labelledPhasedClockH L β θ ψ = clockLabelledH L β e ψ) ∧
      Integrable (fun p : ℕ × ℕ × (Fin 6 → ℤ) =>
        Complex.exp (Complex.I * (inner ℝ k (latticeEuclid p.2.2) : ℝ)) * φ p.1)
        (F18.sourceLaw L β) ∧
      let Λ := (logTwoPointFourierDeriv L β θ hθ : ℂ)
      ∃ R : ℂ,
        HasDerivWithinAt μ
          (2 * Λ * μ β + (a : ℂ) * labelledPhasedClockH L β θ (clockGeneratorTest φ) +
            (U₃ : ℂ) * clockPhasedSource L β φ k + R) (Set.Ici 0) β ∧
        R = labelledAttachmentX L β e φ + labelledAttachmentY L β e φ -
          2 * Λ * clockLabelledH L β e φ - labelledDomainLoss L β e φ +
          labelledInternalOpening L β e φ)
    {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ))
    (hlog : ∀ θ : UnitAddTorus (Fin 6),
      HasDerivWithinAt (fun b : ℝ => Real.log (chiReal L b * phi L b.toNNReal θ))
        (flowG L β * chiReal L β * (markRayleigh L β θ).re) (Set.Ici 0) (β : ℝ))
    (hφ : ∀ n, φ n ∈ Icc 0 D)
    {A : E → ℂ} (hd' : ∀ k, HasDerivAt (fun b : ℝ => labelledPhasedClockH L b.toNNReal (F19.rescaledTorusFrequency 1 k) (fun n => φ n))
      (A k) (β : ℝ)) :
    let θ (k : EuclideanSpace ℝ (Fin 6)) := F19.rescaledTorusFrequency 1 k
    let phase (k : EuclideanSpace ℝ (Fin 6)) (d : Site) : ℂ := mFourier d (θ k)
    let logTau (k : EuclideanSpace ℝ (Fin 6)) (b : ℝ) :=
      Real.log (chiReal L b * phi L b.toNNReal (θ k))
    let Λ (k : EuclideanSpace ℝ (Fin 6)) := derivWithin (logTau k) (Set.Ici 0) β
    let R (φ : ℕ → ℂ) (k : EuclideanSpace ℝ (Fin 6)) :=
      labelledAttachmentX L β (phase k) φ + labelledAttachmentY L β (phase k) φ -
        (2 * Λ k : ℝ) * clockLabelledH L β (phase k) φ -
        labelledDomainLoss L β (phase k) φ + labelledInternalOpening L β (phase k) φ
    0 < switchingFactor L β ∧ 0 < cycleUnitU L β 3 ∧
    ∀ᶠ k in 𝓝 (0 : E), A k =
      ((2 * (flowG L β * chiReal L β) : ℝ) : ℂ) * markRayleigh L β (Auxiliary580.θ k) *
        wave (clockLabelledMeasure L β) displacement (fun p => φ p.2.1) k +
      (switchingFactor L β : ℂ) * wave (clockLabelledMeasure L β) displacement
        (fun p => clockGeneratorTest φ p.2.1) k +
      (cycleUnitU L β 3 : ℂ) * clockPhasedSource L β (fun n => (φ n : ℂ)) k + R (fun n => (φ n : ℂ)) k := by
  intro θ phase logTau Λ R
  have hgen := fun k hk => h_labelled_clock_generator_and_exact_remainder
    L hL1 β (NNReal.coe_pos.mp hx) hb k hk (fun n => (φ n : ℂ)) (test_bdd hφ)
  obtain ⟨_,_,ha,hc3,_⟩ := hgen 0 (by simp)
  refine ⟨ha,hc3,?_⟩
  have hnear : ∀ᶠ k in 𝓝 (0 : E), ‖k‖ * corrLength L β < 1 :=
    (continuous_norm.mul continuous_const).continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [hnear] with k hk
  obtain ⟨hθ,_,_,_,_,_,hi,_,r,hd₀,hr₀⟩ := hgen k hk.le
  have hr' : r = R (fun n => (φ n : ℂ)) k := by
    simp only [R, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact hr₀
  have hl' : logTwoPointFourierDeriv L β (F19.rescaledTorusFrequency 1 k) hθ =
      flowG L β * chiReal L β * (markRayleigh L β (Auxiliary580.θ k)).re := by
    have htθ : F19.rescaledTorusFrequency 1 k = Auxiliary580.θ k := by
      funext i; simp [F19.rescaledTorusFrequency, Auxiliary580.θ]
    exact ((hlog _).derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)).trans (by rw [htθ])
  have hw := (hi (clockGeneratorTest (fun n => (φ n : ℂ))) (by simp)).2
  have hi' : labelledPhasedClockH L β (F19.rescaledTorusFrequency 1 k)
      (clockGeneratorTest (fun n => (φ n : ℂ))) =
      wave (clockLabelledMeasure L β) displacement (fun p => clockGeneratorTest φ p.2.1) k := by
    rw [hw]
    simp only [gen_cast,clockLabelledH,Auxiliary855.phase_eq,wave,displacement]
  simp only [Real.toNNReal_coe, tested_wave hb hφ, hi', hr', hl', Complex.ofReal_mul,
    Auxiliary565.real_ray hb] at hd₀
  rw [(hd' k).unique (hd₀.hasDerivAt (Ici_mem_nhds hx))]
  push_cast
  ring

private theorem sum_test (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) {q : ℝ} (hq : q ∈ Ioo 0 1) :
    let W := clockLabelledH L β f
    let ψ (n : ℕ) := q ^ n
    let d := W (dd q q)
    0 ≤ d ∧ d ≤ W (fun _ => 1) * (1-q)⁻¹ ∧
    W (clockGeneratorTest ψ) = q * d + 2 / (1-q) * (W (fun _ => 1) - W ψ) := by
  intro W ψ d
  have hd := dd_bound (q := q) (s := q) (r := q) ⟨hq.1.le,le_rfl⟩ ⟨hq.1.le,le_rfl⟩ hq.2
  have hi := raw_int hL hb hx hd
  have h₁ := raw_int hL hb hx (φ := fun _ => 1) (D := 1) fun _ => ⟨zero_le_one,le_rfl⟩
  have h₂ := raw_int hL hb hx (φ := ψ) (D := 1) fun n =>
    ⟨pow_nonneg hq.1.le n,pow_le_one₀ hq.1.le hq.2.le⟩
  unfold d W clockLabelledH
  refine ⟨integral_nonneg fun p => mul_nonneg (sq_nonneg _) (hd _).1, ?_, ?_⟩
  · rw [← integral_mul_const]
    refine integral_mono hi (h₁.mul_const _) fun p => ?_
    simp only [mul_one]
    exact mul_le_mul_of_nonneg_left (hd _).2 (sq_nonneg _)
  erw [← integral_sub h₁ h₂, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul _) ((h₁.sub h₂).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have he (n : ℕ) : ∑ i ∈ Finset.range n, ψ i = (q^n - 1)/(q - 1) :=
    geom_sum_eq hq.2.ne _
  simp only [clockGeneratorTest, he, ψ, (dd_id q q _).2, f, displacement, Pi.sub_apply]
  have h : 0 < 1-q := sub_pos.mpr hq.2
  rw [show q-1 = -(1-q) by ring,div_neg]
  field_simp
  ring

end
end Auxiliary782
end Z6
