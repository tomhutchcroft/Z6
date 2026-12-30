module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec8
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import Z6.Bridge.Critical
import Z6.Bridge.Law
import PercLib.Percolation.Bond.Wiring.Collapse
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Proofs.EntryWalkHeatKernelAux
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3
import Z6.Proofs.TwoStageClusterExplorationTranscript

/-!
# Starting gap for the Fourier transform

We count two-vertex clusters directly in the two-point series. The crossing uses strict increase
of susceptibility and a uniform fourth-order remainder.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary2962

abbrev Site := Fin 6 → ℤ

theorem support {L : ℕ} {x : Site} (hx : 0 < interaction L x) :
    x ≠ 0 ∧ interaction L x = entryJ L := by
  rw [interaction_eq_ite] at hx ⊢
  split_ifs at hx ⊢ with h
  · exact ⟨h.1, rfl⟩
  · exact (lt_irrefl _ hx).elim

theorem pair_rate {L : ℕ} (hL : 1 ≤ L) {x : Site} (hx : 0 < interaction L x) :
    let A : Finset Site := {0, x}
    (mergeRate L A (A : Set Site)ᶜ).toReal = 2 - 2 * entryJ L := by
  intro A
  obtain ⟨hne, he⟩ := support hx
  have hzero : interaction L 0 = 0 := by simp [interaction_eq_ite]
  have split (a : Site) :
      ∑' b : ↥((A : Set Site)ᶜ), interaction L ((b : Site) - a) =
        1 - (interaction L (0 - a) + interaction L (x - a)) := by
    have hs : Summable fun b : Site => interaction L (b - a) :=
      (Equiv.subRight a).summable_iff.mpr (Bridge.summable_interaction L)
    have h := hs.sum_add_tsum_compl (s := A)
    have ht : ∑' b : Site, interaction L (b - a) = 1 :=
      ((Equiv.subRight a).tsum_eq (interaction L)).trans (Auxiliary269.tsum_interaction_eq_one hL)
    rw [ht, Finset.sum_pair hne.symm] at h
    linarith
  rw [Auxiliary57.mergeRate_toReal_eq_tsum, Finset.tsum_subtype A
    (fun a => ∑' b : ↥((A : Set Site)ᶜ), interaction L ((b : Site) - a)),
    Finset.sum_pair hne.symm, split, split, sub_zero, sub_zero, zero_sub, sub_self,
    Bridge.interaction_neg, hzero, he]
  ring

-- Use a specified family of bonds to keep the endpoints accessible.
theorem closed_probability (L : ℕ) (β : ℝ≥0) (A : Finset Site) (C : Set Site)
    (hd : Disjoint C (A : Set Site)) (f : A × C → Bond)
    (hf : ∀ p, (f p).1 = s((p.1 : Site), (p.2 : Site))) :
    let D := {ω : Bond → Bool | ¬ ∃ p, ω (f p) = true}
    MeasurableSet D ∧ percolationMeasure L β D =
      ENNReal.ofReal (Real.exp (-((β : ℝ) * (mergeRate L A C).toReal))) := by
  intro D
  have hm : MeasurableSet D := by
    have m : MeasurableSet {ω : Bond → Bool | ∃ p, ω (f p) = true} := by
      rw [ofPred_exists]
      exact MeasurableSet.iUnion fun p =>
        (measurableSet_singleton true).preimage (measurable_pi_apply (f p))
    exact m.compl
  refine ⟨hm, ?_⟩
  let g (p : A × C) := (f p).1
  have hi : Function.Injective g := by
    intro p q h
    exact Auxiliary57.boundary_pair_injective A C hd ((hf p).symm.trans (h.trans (hf q)))
  have hs : Summable (fun p => (Bridge.boxKernel L (g p) : ℝ)) := by
    apply (summable_prod_of_nonneg (fun p => NNReal.coe_nonneg _)).2
    refine ⟨fun a => ?_, Summable.of_finite⟩
    simpa only [g, hf, Bridge.coe_boxKernel_mk] using
      ((summable_subtype_and_compl (s := C)
          (f := fun b : Site => interaction L (b - (a : Site)))).mpr
        ((Equiv.subRight (a : Site)).summable_iff.mpr (Bridge.summable_interaction L))).1
  have hp : Bridge.toBondConfig ⁻¹' D =
      {η : PercLib.Percolation.Bond.Config Site | ∀ p, g p ∉ η} := by
    ext η
    change (¬ ∃ p, Bridge.toBondConfig η (f p) = true) ↔ _
    simp only [not_exists, Bridge.toBondConfig_apply, mem_ofPred_eq, g]
  have hsum : (∑' p, (Bridge.boxKernel L (g p) : ℝ)) = (mergeRate L A C).toReal := by
    rw [Auxiliary57.mergeRate_toReal_eq_tsum]
    simpa only [g, hf, Bridge.coe_boxKernel_mk] using hs.tsum_prod
  rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig hm,
    hp, PercLib.Percolation.Bond.law_all_closed_exponential g hi (Bridge.boxKernel L) β hs,
    hsum, neg_mul]

theorem pair_probability {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) {x : Site}
    (hx : 0 < interaction L x) :
    percolationMeasure L β {ω | cluster ω 0 = {0, x}} =
      ENNReal.ofReal ((1 - Real.exp (-(β : ℝ) * entryJ L)) *
        Real.exp (-(β : ℝ) * (2 - 2 * entryJ L))) := by
  obtain ⟨hne, he⟩ := support hx
  let A : Finset Site := {0, x}
  let e : Bond := ⟨s(0, x), Sym2.mk_isDiag_iff.not.mpr hne.symm⟩
  let C := (A : Set Site)ᶜ
  have hA : (A : Set Site) = {0, x} := by simp [A]
  have h0 : (0 : Site) ∈ A := by simp [A]
  have hxA : x ∈ A := by simp [A]
  let f (p : A × C) : Bond := ⟨s((p.1 : Site), (p.2 : Site)),
    Sym2.mk_isDiag_iff.not.mpr fun h => p.2.property (h ▸ p.1.property)⟩
  obtain ⟨hm, hp⟩ := closed_probability L β A C disjoint_compl_left f (fun _ => rfl)
  have event : {ω | cluster ω 0 = ({0, x} : Set Site)} =
      {ω | ω e = true} ∩ {ω | ¬ (∃ p, ω (f p) = true)} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, ← hA]
    constructor
    · intro h
      constructor
      · obtain ⟨a, ha, b, hb, hab, ho⟩ := Auxiliary218.exists_exit (D := {0})
          (mem_singleton (0 : Site)) (show x ∈ cluster ω 0 by rw [h]; exact hxA) hne
        obtain rfl : a = 0 := ha
        have hb' := Auxiliary218.mem_cluster_of_bond _ rfl (mem_cluster_self ω 0) ho
        rw [h, hA] at hb'
        obtain rfl : b = x := (mem_insert_iff.mp hb').resolve_left hb
        exact ho
      · rintro ⟨⟨a, b⟩, hopen⟩
        have ha : (a : Site) ∈ cluster ω 0 := by rw [h]; exact a.property
        have hb : (b : Site) ∈ cluster ω 0 :=
          Auxiliary218.mem_cluster_of_bond _ rfl ha hopen
        exact b.property (h ▸ hb)
    · rintro ⟨ho, hc⟩
      apply Subset.antisymm
      · intro y hy
        by_contra hn
        obtain ⟨a, ha, b, hb, _, hopen⟩ := Auxiliary218.exists_exit (D := A) h0 hy hn
        apply hc
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hopen⟩
      · rw [hA]
        exact insert_subset (mem_cluster_self ω 0)
          (singleton_subset_iff.mpr (Auxiliary218.mem_cluster_of_bond e rfl (mem_cluster_self ω 0) ho))
  have hdep (ω η : Bond → Bool) (h : ∀ f ∈ ({e} : Set Bond)ᶜ, ω f = η f) :
      (∃ p, ω (f p) = true) → (∃ p, η (f p) = true) := by
    rintro ⟨p, hopen⟩
    refine ⟨p, (h _ ?_).symm.trans hopen⟩
    intro heq
    have hv : s((p.1 : Site), (p.2 : Site)) = s((0 : Site), x) :=
      congrArg Subtype.val (show f p = e from heq)
    rcases Sym2.eq_iff.mp hv with ⟨_, hb⟩ | ⟨_, hb⟩
    · exact p.2.property (hb.symm ▸ hxA)
    · exact p.2.property (hb.symm ▸ h0)
  have hrate : bondRate L e = entryJ L := by
    change interaction L (x - 0) = _
    rwa [sub_zero]
  rw [event, Auxiliary218.indep_percolation L β (S := {e}) (U := {ω | ω e = true})
      disjoint_compl_right
      ((measurableSet_singleton true).preimage (measurable_pi_apply e))
      hm
      (fun ω η h => by change ω e = true ↔ η e = true; rw [h e rfl])
      (fun ω η h => not_congr ⟨hdep ω η h, hdep η ω fun f hf => (h f hf).symm⟩),
    Auxiliary218.percolation_eval_true, hrate, hp,
    pair_rate hL hx, ENNReal.ofReal_mul' (Real.exp_pos _).le, neg_mul, neg_mul]

theorem pair_lower {L : ℕ} (hL : 1 ≤ L) {x : Site} (hx : 0 < interaction L x)
    {c : ℝ} (hc : c ≤ Real.exp (-1) / 16) :
    ENNReal.ofReal (4 * c * entryJ L) ≤
      percolationMeasure L (1/2) {ω | cluster ω 0 = {0, x}} := by
  rw [pair_probability hL _ hx]
  apply ENNReal.ofReal_le_ofReal
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, neg_mul]
  have hj := entryJ_pos hL
  have h := Auxiliary1099.exp_neg_ge (1 / 2 * entryJ L) (by positivity)
    (by linarith [Auxiliary521.entryJ_lt_one hL])
  calc
    _ ≤ (1 / 2 * entryJ L / 2) * Real.exp (-1) := by
      linarith [mul_le_mul_of_nonneg_right hc hj.le]
    _ ≤ _ := mul_le_mul h (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      (le_trans (by positivity) h)

theorem gap_series (θ : UnitAddTorus (Fin 6)) (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : Summable f) (hm : ∑' x, f x = 1) :
    HasSum (fun x => f x * (1 - (mFourier x θ).re))
      (1 - (∑' x, (f x : ℂ) * mFourier x θ).re) := by
  have h : Summable (fun x => (f x : ℂ) * mFourier x θ) := by
    refine Summable.of_norm_bounded hs fun x => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf x)]
    exact mul_le_of_le_one_right (hf x) (Auxiliary23.norm_mFourier_apply_le θ x)
  have hr := Complex.hasSum_re h.hasSum
  simp only [Complex.re_ofReal_mul] at hr
  simpa only [hm, mul_sub, mul_one] using hs.hasSum.sub hr

theorem initial_gap {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hχ : chiReal L β ≤ 2)
    {c : ℝ} (hc : 0 < c)
    (hp : ∀ x : Site, 0 < interaction L x → ENNReal.ofReal (4 * c * entryJ L) ≤
      percolationMeasure L β {ω | cluster ω 0 = {0, x}})
    (θ : UnitAddTorus (Fin 6)) :
    2 * c * (1 - (∑' x, (interaction L x : ℂ) * mFourier x θ).re) ≤ 1 - phi L β θ := by
  have hj := gap_series θ _ (Bridge.interaction_nonneg L) (Bridge.summable_interaction L)
    (Auxiliary269.tsum_interaction_eq_one hL)
  have hμ := gap_series θ _ (normalizedTwoPoint_nonneg L β) (summable_normalizedTwoPoint hb)
    (tsum_normalizedTwoPoint hb)
  refine hasSum_le ?_ (hj.mul_left (2 * c)) hμ
  intro x
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr
    ((Complex.re_le_norm _).trans (Auxiliary23.norm_mFourier_apply_le θ x)))
  rcases (Bridge.interaction_nonneg L x).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact normalizedTwoPoint_nonneg L β x
  have hτ : ENNReal.ofReal (4 * c * entryJ L) ≤ twoPoint L β x :=
    (hp x h).trans (measure_mono (fun ω hw => by
      change x ∈ cluster ω 0
      rw [show cluster ω 0 = {0, x} from hw]
      simp))
  have ht := ENNReal.toReal_mono (twoPoint_ne_top L β x) hτ
  have hj0 := entryJ_pos hL
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  rw [normalizedTwoPoint, le_div_iff₀ (chiReal_pos (by simpa using hb)), (support h).2]
  linarith [mul_le_mul_of_nonneg_left hχ (by positivity : 0 ≤ 2 * c * entryJ L)]

theorem second_moment {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    Summable (fun z => ‖latticeEuclid z‖ ^ 2 * normalizedTwoPoint L β z) ∧
    twoPointMoment L β 2 = flowS L β * chiReal L β := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hs := spatialSecondMoment_lt_top hb
  rw [Auxiliary519.spatial_moment_series] at hs
  constructor
  · have h := (ENNReal.summable_toReal hs.ne).div_const (chiReal L β)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), normalizedTwoPoint,
      mul_div_assoc] using h
  · rw [flowS, div_mul_cancel₀ _ hχ.ne', xiSqReal, Real.toNNReal_coe, Auxiliary519.spatial_moment_real,
      twoPointMoment, ← tsum_div_const]
    exact tsum_congr fun z => by rw [normalizedTwoPoint, mul_div_assoc]

/-- At a crossing put x equal to the spatial scale times the squared frequency.
The smallness condition absorbs the fourth-order term into half the quadratic term. -/
theorem absorb {x y ρ a B k H D M c v m : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 < k) (hD : 0 < D) (hM : 0 < M)
    (hc : 0 < c) (hH : 0 < H)
    (hx₁ : a * y ≤ x) (hx₂ : x ≤ B * y) (hy₁ : k * y ≤ ρ) (hy₂ : ρ ≤ H * y)
    (hsmall : ρ ≤ k / (72 * D * M * B)) (hB : 0 < B)
    (hconst : c ≤ a / (24 * D * H))
    (hsecond : x ≤ D * m) (htaylor : v - 1 + m / 12 ≤ 3 * M * x ^ 2) :
    v ≤ 1 - c * ρ := by
  have hs : 72 * D * M * x ≤ 1 := by
    have hu := (le_div_iff₀ (by positivity)).mp (hy₁.trans hsmall)
    apply le_of_mul_le_mul_left _ hk
    linarith only [hu, mul_le_mul_of_nonneg_left hx₂
      (by positivity : 0 ≤ k * (72 * D * M))]
  have hl : 24 * D * c * ρ ≤ x := by
    have hu := (le_div_iff₀ (by positivity)).mp hconst
    linarith only [hx₁, mul_le_mul_of_nonneg_right hu hy,
      mul_le_mul_of_nonneg_left hy₂ (by positivity : 0 ≤ 24 * D * c)]
  apply le_of_mul_le_mul_left _ hD
  linarith only [hl, hsecond, mul_le_mul_of_nonneg_right hs hx,
    mul_le_mul_of_nonneg_left htaylor hD.le]

theorem crossing_gap {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {ρ a B k H D M c d r : ℝ}
    (hk : 0 < k) (hD : 0 < D) (hM : 0 < M) (hc : 0 < c) (hH : 0 < H) (hB : 0 < B)
    (hsmall : ρ ≤ k / (72 * D * M * B)) (hρ : ρ ≤ k / 2)
    (hconst : c ≤ a / (24 * D * H))
    (hq₁ : a * (L : ℝ) ^ 2 ≤ entryQJ L) (hq₂ : entryQJ L ≤ B * (L : ℝ) ^ 2)
    (hne : torusFreqNorm θ ≤ r →
      k * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d ∧
        d ≤ H * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2)
    (hfar : r ≤ torusFreqNorm θ → k ≤ d)
    (he : chiReal L β * d = ρ) (hs : entryQJ L ≤ D * flowS L β)
    (h4 : Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z))
    (hm : twoPointMoment L β 4 ≤ M * (entryQJ L * chiReal L β) ^ 2) :
    phi L β θ ≤ 1 - c * ρ := by
  have hχ : 1 ≤ chiReal L β := one_le_chiReal (by simpa using hb)
  have hχ0 : 0 < chiReal L β := by linarith
  have hq0 : 0 ≤ entryQJ L := by
    exact tsum_nonneg fun z => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Bridge.interaction_nonneg L z)
  have hr : torusFreqNorm θ ≤ r := by
    by_contra! ht
    have hd := hfar ht.le
    linarith [le_mul_of_one_le_left (hk.le.trans hd) hχ]
  obtain ⟨hsum, h2⟩ := second_moment hb
  have ht := (abs_le.mp (Auxiliary383.phi_taylor hb θ hsum h4)).2
  let w := torusFreqNorm θ ^ 2
  let χ := chiReal L β
  have hw : 0 ≤ w := sq_nonneg _
  have hχ' : 0 < χ := hχ0
  refine absorb (x := entryQJ L * χ * w) (y := (L : ℝ) ^ 2 * χ * w)
    (m := w * twoPointMoment L β 2) (by positivity) (by positivity) hk hD hM hc hH
    ?_ ?_ ?_ ?_ hsmall hB hconst ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right hq₁ (by positivity : 0 ≤ χ * w)]
  · linarith only [mul_le_mul_of_nonneg_right hq₂ (by positivity : 0 ≤ χ * w)]
  · unfold χ w
    linarith only [he, mul_le_mul_of_nonneg_left (hne hr).1 hχ0.le]
  · unfold χ w
    linarith only [he, mul_le_mul_of_nonneg_left (hne hr).2 hχ0.le]
  · rw [h2]
    change _ ≤ D * (w * (flowS L β * χ))
    linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ χ * w)]
  · unfold χ w
    linarith only [ht, mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ 3 * torusFreqNorm θ ^ 4)]

theorem exists_start {L : ℕ} (hL : 1 ≤ L) {s β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hs : s ≤ β)
    (θ : UnitAddTorus (Fin 6)) {c ρ d : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hχ : chiReal L s ≤ 2) (hgap : 2 * c * d ≤ 1 - phi L s θ)
    (hend : ρ ≤ chiReal L β * d)
    (hcross : ∀ b ∈ Icc s β, (b : ℝ≥0∞) < criticalIntensity L →
      flowTime L b ≤ flowTime L β → chiReal L b * d = ρ → phi L b θ ≤ 1 - c * ρ) :
    ∃ b ∈ Icc s β, phi L b θ ≤ 1 - c * ρ ∧
      (if ρ ≤ chiReal L s * d then b = s else
        chiReal L b * d = ρ ∧ ∀ a ∈ Ico s b, chiReal L a * d < ρ) := by
  have hd : 0 < d := pos_of_mul_pos_right (hρ.trans_le hend)
    (chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)).le
  by_cases h : ρ ≤ chiReal L s * d
  · refine ⟨s, ⟨le_rfl, hs⟩, ?_, by rw [ite_eq_left h]⟩
    have hu := h.trans (mul_le_mul_of_nonneg_right hχ hd.le)
    linarith only [hgap, mul_le_mul_of_nonneg_left hu hc.le]
  have hsub (a : ℝ≥0) (ha : a ≤ β) : (a : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast ha) hb
  have hmem (a : ℝ≥0) (ha : a ≤ β) := Auxiliary745.coe_mem hL (hsub a ha)
  obtain ⟨hmono, hcont⟩ := Auxiliary745.chi_strictMonoOn hL
  have hf : ContinuousOn (fun a : ℝ≥0 => chiReal L a * d) (Icc s β) :=
    (hcont.comp NNReal.continuous_coe.continuousOn
      (show MapsTo NNReal.toReal (Icc s β) _ from fun a ha => hmem a ha.2)).mul
      continuousOn_const
  obtain ⟨b, hsb, he⟩ := intermediate_value_Icc hs hf
    (show ρ ∈ Icc (chiReal L s * d) (chiReal L β * d) from ⟨(not_le.mp h).le, hend⟩)
  have ht := (Auxiliary745.flowTime_strictMonoOn hL).1.monotoneOn (hmem b hsb.2) (hmem β le_rfl)
    (NNReal.coe_le_coe.mpr hsb.2)
  refine ⟨b, hsb, hcross b hsb (hsub b hsb.2) ht he, ?_⟩
  rw [ite_eq_right h]
  refine ⟨he, fun a ha => ?_⟩
  exact (mul_lt_mul_of_pos_right (hmono (hmem a (ha.2.le.trans hsb.2))
    (hmem b hsb.2) (NNReal.coe_lt_coe.mpr ha.2)) hd).trans_eq he

end Auxiliary2962

open Auxiliary2962

-- The mark identity `h_fourier_mark_norm` is not used in the proof.
set_option linter.unusedVariables false in
/-- The crossing is required by any eligible evaluation time at which the threshold is reached. -/
theorem entry_fourier_gap_at_initial_time_or_crossing_of_inputs
    (h_entry_walk_heat_kernel :
      ∃ C c radius : ℝ, 0 < C ∧ 0 < c ∧ 0 < radius ∧
        ∀ L : ℕ, 1 ≤ L →
          let J := fun z => ENNReal.ofReal (interaction L z)
          let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
          let Jpow (n : ℕ) := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
          let Jhat (θ : UnitAddTorus (Fin 6)) := ∑' z, (interaction L z : ℂ) * mFourier z θ
          let d θ := 1 - (Jhat θ).re
          (∀ n : ℕ, 1 ≤ n → (⨆ z, Jpow n z) ≤
            ENNReal.ofReal (C * entryJ L / (n : ℝ) ^ 3)) ∧
          Integrable (fun θ => ‖Jhat θ‖) volume ∧
          (∫ θ, ‖Jhat θ‖) ≤ C * entryJ L * entryR L ^ 6 ∧
          (∀ θ, torusFreqNorm θ ≤ radius / L →
            c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d θ ∧
            d θ ≤ C * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) ∧
          (∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ d θ))
    (h_entry_initial_spatial_scale :
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        ∀ β : ℝ≥0, β ≤ βe →
          let t := flowTime L β
          let χ := chiReal L β
          let q := entryQJ L
          (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < flowG L β ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (flowS L) (Set.Ici 0) β ∧
          |timeDeriv L (flowS L) β - q / (flowG L β * χ)| ≤ C * entryJ L * q * (1 + t) ∧
          |flowS L β - q * β| ≤ C * entryJ L * q * (1 + t) ^ 2 ∧
          (1 / 2 ≤ (β : ℝ) →
            0 < flowS L β ∧
            DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
            |uRate L β| ≤ C * (χ⁻¹ + entryJ L * (1 + t))))
    (h_entry_stopped_volume_and_spatial_moments :
      ∃ εmax C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧ 0 < c ∧
      ∀ m k : ℕ, ∃ Cmk > (0 : ℝ),
      ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K4 := fun β : ℝ≥0 =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let stop₁ := fun β : ℝ≥0 =>
          |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
        let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
        let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
        let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
          stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
        ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
        (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
          te ≤ flowTime L b → flowTime L b ≤ T → good b) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
        flowTime L β ≤ T →
        let j := entryJ L
        let scale := entryQJ L * chiReal L β
        let μ := normalizedTwoPoint L β
        let Z := normalizedVolume L β
        let N4 (b : ℝ) := twoPointMoment L b.toNNReal 4 / (entryQJ L * chiReal L b) ^ 2
        let U (i : Fin 6) (n : ℕ) (b : ℝ) :=
          (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * normalizedTwoPoint L b.toNNReal z) /
            ((2 * n).factorial * (entryQJ L * chiReal L b) ^ n)
        let Ji (i : Fin 6) (n : ℕ) :=
          (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) /
            ((2 * n).factorial * scale ^ n)
        let spatial := finLift fun A : Finset (Fin 6 → ℤ) =>
          ((A.card : ℝ) ^ 2 * corrLength L β ^ (2 * m))⁻¹ *
            ∑ x ∈ A, ∑ y ∈ A, ‖latticeEuclid (x - y)‖ ^ (2 * m)
        0 < j ∧ 0 < scale ∧ 0 < zetaReal L β ∧ 0 < corrLength L β ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * μ z) ∧
        twoPointMoment L β 4 ≤ C * scale ^ 2 ∧
        DifferentiableWithinAt ℝ N4 (Set.Ici 0) β ∧
        timeDeriv L N4 β + (3 - 2 / flowG L β) * N4 β ≤ C ∧
        (∀ i : Fin 6,
          Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * m) * μ z) ∧
          U i m β ≤ Cmk ∧
          (1 ≤ m →
            U i m 0 = 0 ∧
            (∀ n ≤ m, Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * μ z) ∧
              Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) ∧ Ji i n ≤ C ^ n) ∧
            DifferentiableWithinAt ℝ (U i m) (Set.Ici 0) β ∧
            timeDeriv L (U i m) β + ((m : ℝ) + 1 - 2 / flowG L β) * U i m β ≤
              (flowG L β)⁻¹ * ∑ h ∈ Finset.range m, ∑ l ∈ Finset.range m,
                if h + l ≤ m then Ji i (m - h - l) * U i h β * U i l β else 0)) ∧
        (∑' z, ENNReal.ofReal (Real.exp (c * ‖latticeEuclid z‖ / Real.sqrt scale) * μ z)) ≤
          ENNReal.ofReal C ∧
        volumeBiased L β (fun A => ENNReal.ofReal (Real.exp (c * Z A))) ≤ ENNReal.ofReal C ∧
        (1 ≤ k → volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmk) ∧
        volumeBiased L β (fun A => ENNReal.ofReal (Z A ^ k * spatial A)) ≤ ENNReal.ofReal Cmk)
    (h_entry_coarse_bootstrap_setup :
      ∃ εmax Cg Cmin : ℝ, 0 < εmax ∧ εmax ≤ 1 / 2 ∧ 0 < Cg ∧ 0 < Cmin ∧
      ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ εmax →
      ∀ Cstar : ℝ, Cmin ≤ Cstar →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K4 := fun β : ℝ≥0 =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let stop₁ := fun β : ℝ≥0 =>
          |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
        let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
        let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
        let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
          stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
        let exits : Set ℝ := { t | te ≤ t ∧ t ≤ entryS0 L ∧
          ∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = t ∧ ¬ good β }
        let T := sInf (insert (entryS0 L) exits)
        (βe : ℝ≥0∞) < criticalIntensity L ∧ 0 < te ∧ te < T ∧ T ≤ entryS0 L ∧
        0 < entryQJ L ∧ 0 < flowG L βe ∧ 0 < flowV L βe ∧ 0 < flowS L βe ∧
        stop₁ βe < ε₀ ∧ stop₂ βe < ε₀ ∧
        stop₃ βe < ENNReal.ofReal (Cstar * entryJ L * chiReal L βe) ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe : ℝ) ∧
        |gRate L βe| ≤ Cg * entryJ L ∧
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          te ≤ flowTime L β → flowTime L β ≤ T → good β))
    (h_entry_walk_path_domination : ∀ (L : ℕ) (β : ℝ≥0) (hβ : β < 1),
      let J := fun z => ENNReal.ofReal (interaction L z)
      let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
      let U z := ∑' n : ℕ, (β : ℝ≥0∞) ^ n * (((fun f => J ⋆ᵣ₊ f)^[n]) atom) z
      (∀ z, twoPoint L β z ≤ U z) ∧
        susceptibility L β ≤ ENNReal.ofReal ((1 - (β : ℝ))⁻¹) ∧ susceptibility L β < ⊤)
    (h_fourier_mark_norm : ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
        (θ : UnitAddTorus (Fin 6)),
      volumeBiasedReal L β (fun A =>
          ‖(((A.encard : ℝ≥0∞).toReal : ℂ))⁻¹ * ∑' x : A, mFourier (x : Fin 6 → ℤ) θ‖ ^ 2) =
        phi L β θ)
    (h_entry_walk_initial_bounds :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        ∀ β : ℝ≥0, β ≤ βe →
          let χ := chiReal L β
          let J := fun z => ENNReal.ofReal (interaction L z)
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
          let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
          let logBound := C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))
          (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
          DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
          1 - (β : ℝ) ≤ χ⁻¹ ∧ χ⁻¹ ≤ 1 - (β : ℝ) + C * entryJ L ∧
          C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
          0 ≤ 1 - flowG L β ∧ K3 0 < ⊤ ∧ 1 - flowG L β ≤ (K3 0).toReal ∧
          (⨆ z, K3 z) ≤ ENNReal.ofReal logBound ∧
          (⨆ z, K4 z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2) :
    ∃ εmax ρmax c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < ρmax ∧ 0 < c ∧
    ∀ ρ ε₀ Cstar : ℝ, 0 < ρ → ρ ≤ ρmax → 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
      let d := fun θ => 1 - (Jhat θ).re
      let βstar : ℝ≥0 := 1 / 2
      let j := entryJ L
      (βstar : ℝ≥0∞) < criticalIntensity L ∧ chiReal L βstar ≤ 2 ∧
      (∀ x : Fin 6 → ℤ, 0 < interaction L x →
        percolationMeasure L βstar {ω | cluster ω 0 = {0, x}} =
          ENNReal.ofReal ((1 - Real.exp (-(βstar : ℝ) * j)) *
            Real.exp (-(βstar : ℝ) * (2 - 2 * j))) ∧
        ENNReal.ofReal (c * j) ≤ percolationMeasure L βstar {ω | cluster ω 0 = {0, x}}) ∧
      (∀ θ, c * d θ ≤ 1 - phi L βstar θ) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → βstar ≤ β → flowTime L β ≤ T →
        ∀ θ, ρ ≤ chiReal L β * d θ →
          ∃ b ∈ Set.Icc βstar β, phi L b θ ≤ 1 - c * ρ ∧
            (if ρ ≤ chiReal L βstar * d θ then b = βstar else
              chiReal L b * d θ = ρ ∧ ∀ a ∈ Set.Ico βstar b, chiReal L a * d θ < ρ) := by
  -- The two-point series already counts each two-vertex cluster at its other
  -- vertex, so the volume-biased representation is unnecessary here.
  clear h_fourier_mark_norm
  obtain ⟨H, k, r, hH, hk, _, hheat⟩ := h_entry_walk_heat_kernel
  obtain ⟨E, hE, hscale⟩ := h_entry_initial_spatial_scale
  obtain ⟨εmax, F, _, hεmax, hsmall, hF, _, hmoment⟩ :=
    h_entry_stopped_volume_and_spatial_moments
  obtain ⟨εb, _, Cmin, hεb, _, _, _, hsetup⟩ := h_entry_coarse_bootstrap_setup
  obtain ⟨W, hW, hwalk⟩ := h_entry_walk_initial_bounds
  obtain ⟨a, B, ha, hB, hq⟩ := entry_parameters.2
  -- D bounds the ratio q/S. M controls the fourth moment on both intervals.
  let D := 2 + 8 * E
  let M := max W F
  let c := min (Real.exp (-1) / 16) (a / (24 * D * H))
  have hD : 0 < D := by unfold D; positivity
  have hM : 0 < M := lt_of_lt_of_le hF (le_max_right _ _)
  have hc : 0 < c := by unfold c; positivity
  have hc₁ : c ≤ Real.exp (-1) / 16 := min_le_left _ _
  have hc₂ : c ≤ a / (24 * D * H) := min_le_right _ _
  refine ⟨εmax, min (k / 2) (k / (72 * D * M * B)), c, hεmax, hsmall, by positivity, hc, ?_⟩
  intro ρ ε₀ Cstar hρ hρmax hε hεle hCstar
  obtain ⟨hρ₁, hρ₂⟩ := le_min_iff.mp hρmax
  obtain ⟨_, _, hstop⟩ := hmoment 0 0
  obtain ⟨N, hN, hst⟩ := hstop ε₀ Cstar hε hεle hCstar
  -- Only subcriticality at entry and positivity of q are needed from setup.
  -- Use its own admissible parameters, independently of the supplied stop.
  obtain ⟨N₁, _, hboot⟩ := hsetup εb hεb le_rfl Cmin le_rfl
  obtain ⟨N₂, hhalf⟩ := eventually_atTop.1
    (Auxiliary521.tendsto_entryJ_rpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨max N (max N₁ N₂), hN.trans (le_max_left _ _), ?_⟩
  intro L hL₀ βe te J K4 stop₁ stop₂ stop₃ good T hte hT hgood Jhat d βstar j
  obtain ⟨hNL, hN₁L, hN₂L⟩ := (show N ≤ L ∧ N₁ ≤ L ∧ N₂ ≤ L by
    simpa only [max_le_iff] using hL₀)
  have hL := hN.trans hNL
  have hβe : (βe : ℝ≥0∞) < criticalIntensity L := (hboot L hN₁L).1
  have hq0 : 0 < entryQJ L := (hboot L hN₁L).2.2.2.2.1
  have hstar : (βstar : ℝ) = 1 / 2 := by norm_num [βstar]
  have hle : βstar ≤ βe := by
    rw [← NNReal.coe_le_coe, hstar]
    exact le_trans (by linarith only [show entryJ L ^ (1 / 100 : ℝ) < 1 / 2 from hhalf L hN₂L] :
      (1 : ℝ) / 2 ≤ 1 - entryJ L ^ (1 / 100 : ℝ)) (Real.le_coe_toNNReal _)
  have hsub : (βstar : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast hle) hβe
  have hχ : chiReal L βstar ≤ 2 := by
    have h := (h_entry_walk_path_domination L βstar (by norm_num [βstar])).2.1
    rw [chiReal_coe]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [hstar, ENNReal.toReal_ofReal (by norm_num)] at hh
    norm_num at hh
    exact hh
  have hp := fun x (hx : 0 < interaction L x) => pair_lower hL hx hc₁
  have hgap (θ) : 2 * c * d θ ≤ 1 - phi L βstar θ := initial_gap hL hsub hχ hc hp θ
  obtain ⟨_, _, _, hnear, hfar⟩ := hheat L hL
  refine ⟨hsub, hχ, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨pair_probability hL βstar hx, le_trans (ENNReal.ofReal_le_ofReal ?_) (hp x hx)⟩
    exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (entryJ_pos hL).le
  · intro θ
    have hd : 0 ≤ d θ := by
      rcases le_total (torusFreqNorm θ) (r / L) with h | h
      · exact le_trans (by positivity) (hnear θ h).1
      · exact hk.le.trans (hfar θ h)
    exact (mul_le_mul_of_nonneg_right (by linarith only [hc] : c ≤ 2 * c) hd).trans (hgap θ)
  intro β hβ hsβ hβT θ hend
  refine exists_start hL hβ hsβ θ hc hρ hχ (hgap θ) hend ?_
  intro b hsb hb hbt he
  have hbT := hbt.trans hβT
  -- The same second and fourth moment bounds hold on either side of entry.
  have hbounds : entryQJ L ≤ D * flowS L b ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L b z) ∧
      twoPointMoment L b 4 ≤ M * (entryQJ L * chiReal L b) ^ 2 := by
    rcases le_total b βe with h | h
    · have hw := hwalk L hL b h
      have hb0 : 1 / 2 ≤ (b : ℝ) := hstar ▸ NNReal.coe_le_coe.mpr hsb.1
      have hu := Auxiliary519.S_lower hL hb h hb0 hw.2.2.2.1 hE (hscale L hL b h).2.2.2.2.2.1
      have hf := hw.2.2.2.2.2.2.2.2.2.2.2.2
      exact ⟨hu, hf.1, hf.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
    · have ht : te ≤ flowTime L b := (Auxiliary745.flowTime_strictMonoOn hL).1.monotoneOn
        (Auxiliary745.coe_mem hL hβe) (Auxiliary745.coe_mem hL hb) (NNReal.coe_le_coe.mpr h)
      have hf := (hst L hNL T hte hT hgood b hb ht hbT).2.2.2.2
      have hg : stop₁ b ≤ ε₀ := (hgood b hb ht hbT).1
      have hl : 1 / 2 ≤ flowS L b / entryQJ L := by
        unfold stop₁ at hg
        linarith only [hg, hεle, hsmall, abs_nonneg (flowG L b - 1),
          abs_nonneg (flowV L b - 1), neg_le_abs (flowS L b / entryQJ L - 1)]
      have hu := (le_div_iff₀ hq0).mp hl
      refine ⟨?_, hf.1, hf.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
      exact le_trans (by linarith only [hu] : entryQJ L ≤ 2 * flowS L b)
        (mul_le_mul_of_nonneg_right (by unfold D; linarith only [hE]) (by linarith only [hu, hq0]))
  exact crossing_gap hb θ hk hD hM hc hH hB hρ₂ hρ₁ hc₂ (hq L hL).1 (hq L hL).2.1
    (hnear θ) (hfar θ) he hbounds.1 hbounds.2.1 hbounds.2.2

end Z6
