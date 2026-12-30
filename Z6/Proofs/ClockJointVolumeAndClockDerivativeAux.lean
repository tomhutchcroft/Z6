module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Proofs.TripleGeneratorFreeBoxLimitAux
import Z6.Proofs.TwoPointDerivPivotalAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Proofs.ClockHMassDominatesPairBridgeClosure
import Z6.Proofs.ClockHMassDominatesPairBridgeClosureAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Foundations.TreeGraphBounds
import Z6.Foundations.FlowVariables
import Z6.External.Harris
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Combinatorics.PivotalOrder
import Z6.External.BK
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Exponential bounds for the joint volume and clock derivative
For small intensities the filter disk can include geometric tests with base of norm above one. A
finite Bernoulli odds inequality, Harris and sumset growth give a lower bound on the clock scale.
BK for chains of selected pivotal bonds then gives the required exponential moment, with room to
insert the seed volume and differentiate even at the ends of the real window.
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal BigOperators ContDiff Topology Pointwise
open Z6.TreeWitnesses (Site)

namespace Z6
namespace Auxiliary704

noncomputable section
open Classical

open Auxiliary839 (thresh)

private def mean {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ w, (∏ i, if w i then p else 1 - p) * f w

private lemma split_mean {n : ℕ} (p : ℝ) (f : (Fin (n+1) → Bool) → ℝ) :
    mean p f = (1-p) * mean p (fun w => f (Fin.cons false w)) +
      p * mean p (fun w => f (Fin.cons true w)) := by
  unfold mean
  refine (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool))
    (fun w => (∏ i, if w i then p else 1 - p) * f w)).symm.trans ?_
  rw [Fintype.sum_prod_type]
  simp [Fin.prod_univ_succ, mul_assoc, Finset.mul_sum, add_comm]

private lemma mean_step {a b x y u v : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hxy : x ≤ y) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hx : (b-a)*x*(1-u) ≤ a*(1-b)*(u-x))
    (hy : (b-a)*y*(1-v) ≤ a*(1-b)*(v-y)) :
    (b-a)*((1-a)*x+a*y)*(1-((1-b)*u+b*v)) ≤
      a*(1-b)*(((1-b)*u+b*v)-((1-a)*x+a*y)) := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy))
    (add_nonneg (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hb)) hu)
      (mul_nonneg (mul_nonneg (ha.trans hab) (sub_nonneg.mpr (hab.trans hb))) (sub_nonneg.mpr hv)))
  linarith only [h, mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left hy (ha.trans hab)]

private lemma odds_fin {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (n : ℕ) (f : (Fin n → Bool) → ℝ) (hf : Monotone f) (hi : ∀ w, f w = 0 ∨ f w = 1) :
    0 ≤ mean b f ∧ mean b f ≤ 1 ∧
    (b-a)*mean a f*(1-mean b f) ≤ a*(1-b)*(mean b f-mean a f) := by
  induction n with
  | zero =>
    simp only [mean, Fintype.prod_empty, one_mul, Fintype.sum_unique]
    have hc (w) : f w = f default := congrArg f (Subsingleton.elim _ _)
    rcases hi default with h|h <;> simp [fun w => (hc w).trans h]
  | succ n ih =>
    let g := fun c : Bool => fun w : Fin n → Bool => f (Fin.cons c w)
    have hm (c) : Monotone (g c) := by
      intro w w' h
      apply hf
      intro i
      cases i using Fin.cases <;> simp [h _]
    have hx := ih (g false) (hm _) (fun _ => hi _)
    have hy := ih (g true) (hm _) (fun _ => hi _)
    have hxy : mean a (g false) ≤ mean a (g true) := by
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hf ?_) ?_
      · intro i
        cases i using Fin.cases <;> simp
      · exact Finset.prod_nonneg fun i _ => by split <;> linarith
    rw [split_mean, split_mean a]
    have hb0 := ha.trans hab
    have hb1 := sub_nonneg.mpr hb
    exact ⟨add_nonneg (mul_nonneg hb1 hx.1) (mul_nonneg hb0 hy.1),
      (add_le_add (mul_le_mul_of_nonneg_left hx.2.1 hb1)
        (mul_le_mul_of_nonneg_left hy.2.1 hb0)).trans (by linarith),
      mean_step ha hab hb hxy hx.1 hy.2.1 hx.2.2 hy.2.2⟩

private lemma odds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (hf : Monotone f)
    (hi : ∀ w, f w = 0 ∨ f w = 1) :
    (b-a)*mean a f*(1-mean b f) ≤ a*(1-b)*(mean b f-mean a f) := by
  let e := Fintype.equivFin ι
  let g := fun w : Fin (Fintype.card ι) → Bool => f (w ∘ e)
  have he (p : ℝ) : mean p g = mean p f := by
    unfold mean
    apply Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool))
    intro w
    change _ = (∏ i, if w (e i) then p else 1-p) * g w
    rw [e.prod_comp (fun j => if w j then p else 1-p)]
  rw [← he, ← he]
  exact (odds_fin ha hab hb _ g (fun _ _ h => hf (fun i => h (e i))) (fun _ => hi _)).2.2

variable {L : ℕ} {β : ℝ≥0}

private lemma thresh_pos (hL : 1 ≤ L) (hp : 0 < β) : 0 < thresh L β :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hp (entryJ_pos hL))))

private lemma twoPoint_comparison (hL : 1 ≤ L) (hp : 0 < β) {γ : ℝ≥0} (h : β < γ)
    (x : Site) :
    (thresh L γ - thresh L β) * (twoPoint L β x).toReal * (1-(twoPoint L γ x).toReal) ≤
      thresh L β * (1-thresh L γ) * ((twoPoint L γ x).toReal - (twoPoint L β x).toReal) := by
  let E := fun m => (Auxiliary817.inBox_finite m).toFinset.filter fun e => 0 < bondRate L e
  let σ₀ := fun m (w : E m → Bool) e => if he : e ∈ E m then w ⟨e,he⟩ else false
  let F (m : ℕ) (w : E m → Bool) : ℝ := if x ∈ cluster (σ₀ m w) 0 then 1 else 0
  have ht (b : ℝ≥0) : Tendsto (fun m => mean (thresh L b) (F m)) atTop
      (𝓝 (twoPoint L b x).toReal) := by
    have hh := Auxiliary817.tendsto_fT L x 0 b
    simp only [Nat.add_zero, Auxiliary817.fT, Real.toNNReal_coe] at hh
    refine hh.congr (fun m => ?_)
    let A := {w : E m → Bool | x ∈ cluster (σ₀ m w) 0}
    have ha : ∀ᵐ σ ∂percolationMeasure L b, ∀ e : Bond, σ e = true → 0 < bondRate L e := by
      refine ae_all_iff.mpr fun e => ?_
      by_cases he : 0 < bondRate L e
      · exact ae_of_all _ fun _ _ => he
      rw [ae_iff]
      simpa [he] using (show percolationMeasure L b {σ | σ e = true} = 0 by
        rw [Auxiliary218.percolation_eval_true, Auxiliary218.bondRate_eq_zero he]; simp)
    have he : {σ | x ∈ cluster (Auxiliary817.tr m σ) 0} =ᵐ[percolationMeasure L b]
        (E m).restrict ⁻¹' A := by
      filter_upwards [ha] with σ hw
      have he : Auxiliary817.tr m σ = σ₀ m ((E m).restrict σ) := by
        funext e
        by_cases hr : 0 < bondRate L e
        · by_cases hi : Auxiliary817.InBox m e <;>
            simp [σ₀, Auxiliary817.tr, E, hi, hr, Finset.restrict]
        · have ho := Bool.eq_false_iff.mpr (fun ht => hr (hw e ht))
          simp [σ₀, Auxiliary817.tr, E, hr, ho]
      simp [he, A]
    rw [Measure.real, measure_congr he, ← Measure.map_apply
      (Finset.measurable_restrict (E m) (X := fun _ => Bool)) (Set.toFinite A).measurableSet,
      ← Measure.real, ← integral_indicator_one (Set.toFinite A).measurableSet,
      integral_fintype .of_finite]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_eq_mul, Measure.real, percolationMeasure_eq_bernoulliPi, bernoulliPi_eq,
      Measure.infinitePi_map_restrict, Measure.pi_singleton, ENNReal.toReal_prod]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ => ?_) ?_
    · change (ProbabilityTheory.bernoulliMeasure true false (percolationProfile L b e)).real
        {w e} = _
      rw [ProbabilityTheory.bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
      cases w e <;> simp [unitInterval.symm, coe_percolationProfile,
        Auxiliary218.bondRate_eq_entryJ (Finset.mem_filter.mp e.property).2, thresh, neg_mul]
    · simp [F, A, Set.indicator]
  have hm (m : ℕ) : Monotone (F m) := by
    intro w w' hw
    have he : σ₀ m w ≤ σ₀ m w' := by
      intro e
      unfold σ₀
      split <;> [apply hw; exact le_rfl]
    unfold F
    split_ifs with hx hx' <;> norm_num
    exact hx' (cluster_mono he _ hx)
  have hab : thresh L β ≤ thresh L γ := by
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h.le) (entryJ_pos hL).le))) _
  have hb : thresh L γ ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  exact le_of_tendsto_of_tendsto'
    ((tendsto_const_nhds.mul (ht β)).mul (tendsto_const_nhds.sub (ht γ)))
    (tendsto_const_nhds.mul ((ht γ).sub (ht β)))
    (fun m => odds (thresh_pos hL hp).le hab hb
      (F m) (hm m) (fun w => by unfold F; split <;> simp))

private lemma square_aux (t : Site → ℝ) (ht : ∀ x, t x ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ x y, t x * t y ≤ t (x+y)) (s : Finset Site) (hs : s.Nonempty) :
    ∃ r ⊆ s+s, r.card = 2*s.card-1 ∧ 2 * ∑ x ∈ s, t x ^ 2 ≤ 1 + ∑ x ∈ r, t x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨a, ha, hmin⟩ := s.exists_min_image t hs
    have H (x) (hx : x ∈ s+s) : t a ^ 2 ≤ t x := by
      obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp hx
      rw [sq]
      exact (mul_le_mul (hmin b hb) (hmin c hc) (ht a).1 (ht b).1).trans (hm _ _)
    by_cases hs' : (s.erase a).Nonempty
    · obtain ⟨r,hr,hc,hl⟩ := ih _ (Finset.erase_ssubset ha) hs'
      have hsub : r ⊆ s+s := hr.trans (Finset.add_subset_add (Finset.erase_subset _ _)
        (Finset.erase_subset _ _))
      have hcard := cauchy_davenport_of_isAddTorsionFree hs hs
      have hn := Finset.card_pos.mpr hs'
      rw [Finset.card_erase_of_mem ha] at hn hc
      obtain ⟨d, hd, hd2⟩ := Finset.exists_subset_card_eq
        (show 2 ≤ ((s+s) \ r).card by rw [Finset.card_sdiff_of_subset hsub]; omega)
      have hd' := hd.trans Finset.sdiff_subset
      have hdis : Disjoint d r :=
        Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp (hd hx)).2
      refine ⟨d ∪ r, Finset.union_subset hd' hsub, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdis]; omega
      · have hi := Finset.sum_le_sum (s := d) (fun x hx => H x (hd' hx))
        rw [Finset.sum_const, hd2, two_smul] at hi
        rw [Finset.sum_union hdis, ← Finset.add_sum_erase s _ ha]
        linarith
    · have he := Finset.not_nonempty_iff_eq_empty.mp hs'
      have h1 := Finset.insert_erase ha
      rw [he, Finset.insert_empty] at h1
      subst s
      refine ⟨{a+a}, Finset.singleton_subset_iff.mpr (Finset.add_mem_add ha ha), by simp, ?_⟩
      simp only [Finset.sum_singleton]
      nlinarith [(ht a).1, (ht a).2, hm a a]

private lemma square_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    2 * ∑' x, (twoPoint L β x).toReal ^ 2 ≤ 1 + chiReal L β := by
  let t := fun x => (twoPoint L β x).toReal
  have ht (x) : t x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using twoPoint_le_one L β x)⟩
  have hm (x y) : t x * t y ≤ t (x+y) := by
    have h := percolationMeasure_harris_events L β (isUpperSet_connection 0 x)
      (isUpperSet_connection x (x+y)) (measurableSet_mem_cluster x)
      (Bridge.measurable_cluster x (measurableSet_mem _))
    have hh := h.trans (measureReal_mono (show _ ⊆ {σ | x+y ∈ cluster σ 0} from
      fun σ hσ => Relation.ReflTransGen.trans hσ.1 hσ.2))
    simp only [Measure.real, Auxiliary13.percolationMeasure_mem_cluster, sub_zero, add_sub_cancel_left] at hh
    exact hh
  rw [mul_comm, ← tsum_mul_right]
  refine tsum_le_of_sum_le' ?_ ?_
  · rw [chiReal_coe]; positivity
  intro s
  have h := square_aux t ht hm (insert 0 s) (Finset.insert_nonempty _ _)
  obtain ⟨r, -, -, hr⟩ := h
  have hb := (summable_twoPoint_toReal hβ).sum_le_tsum r (fun _ _ => ENNReal.toReal_nonneg)
  rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L β), tsum_twoPoint, ← chiReal_coe] at hb
  rw [← Finset.sum_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_insert (0 : Site) s) (fun _ _ _ => sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)).trans
    (hr.trans (add_le_add_right hb _))

private lemma chi_comparison (hL : 1 ≤ L) (hp : 0 < β) {γ : ℝ≥0} (h : β < γ)
    (hγ : (γ : ℝ≥0∞) < criticalIntensity L) :
    (thresh L γ - thresh L β) * (chiReal L β - 1) ≤
      2 * thresh L γ * (1-thresh L β) * (chiReal L γ - chiReal L β) := by
  have hβ := (ENNReal.coe_lt_coe.mpr h).trans hγ
  have hle : 0 ≤ thresh L γ - thresh L β := sub_nonneg.mpr
    (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h.le) (entryJ_pos hL).le))) _)
  have hs := summable_twoPoint_toReal hβ
  have hg := summable_twoPoint_toReal hγ
  have hs2 : Summable (fun x => (twoPoint L β x).toReal ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) hs
    exact pow_le_of_le_one ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using twoPoint_le_one L β i)) (by decide)
  have key (x : Site) :
      (thresh L γ - thresh L β) * ((twoPoint L β x).toReal - (twoPoint L β x).toReal ^ 2) ≤
      (thresh L γ * (1 - thresh L β)) * ((twoPoint L γ x).toReal - (twoPoint L β x).toReal) := by
    have hx := ENNReal.toReal_le_of_le_ofReal (a := twoPoint L β x) zero_le_one
      (by simpa using twoPoint_le_one L β x)
    have hy := ENNReal.toReal_mono (twoPoint_ne_top L γ x) (Auxiliary817.twoPoint_mono_intensity L h.le x)
    linarith only [twoPoint_comparison hL hp h x,
      mul_nonneg (mul_nonneg hle (sub_nonneg.mpr hy)) (sub_nonneg.mpr hx)]
  have hh := ((hs.sub hs2).mul_left _).tsum_le_tsum key ((hg.sub hs).mul_left _)
  simp only [tsum_mul_left, hs.tsum_sub hs2, hg.tsum_sub hs,
    ← ENNReal.tsum_toReal_eq (twoPoint_ne_top L β), ← ENNReal.tsum_toReal_eq (twoPoint_ne_top L γ),
    tsum_twoPoint, ← chiReal_coe] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left (square_bound hβ) hle]

theorem scale_lower (hL : 1 ≤ L) (hp : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    chiReal L β - 1 ≤ 2 * clockScale L β * chiReal L β := by
  have h0 := NNReal.coe_pos.mpr hp
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hd := (Auxiliary269.analyticOnNhd_chiReal L β ⟨h0,hβ'⟩).differentiableAt.hasDerivAt
  have hq : HasDerivAt (thresh L) (Real.exp (-((β : ℝ)*entryJ L)) * entryJ L) (β : ℝ) := by
    simpa [thresh] using (((hasDerivAt_id' (β : ℝ)).mul_const (entryJ L)).neg.exp.const_sub 1)
  have hk : Real.exp (-((β : ℝ)*entryJ L)) * entryJ L * (chiReal L β-1) ≤
      2 * thresh L β * (1-thresh L β) * deriv (chiReal L) β := by
    refine le_of_tendsto_of_tendsto
      ((hasDerivAt_iff_tendsto_slope_left_right.mp hq).2.mul_const _)
      (((hq.continuousAt.continuousWithinAt (s := Set.Ioi _)).tendsto.const_mul 2
        |>.mul_const _).mul (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2) ?_
    filter_upwards [self_mem_nhdsWithin, (ENNReal.continuous_ofReal.tendsto (β : ℝ) |>.eventually
      (gt_mem_nhds hβ')).filter_mono nhdsWithin_le_nhds] with b hb hb'
    have hlt : (β : ℝ) < b := hb
    have hb0 := Real.coe_toNNReal _ (h0.trans hlt).le
    have hh := chi_comparison hL hp (γ := b.toNNReal)
      (NNReal.coe_lt_coe.mp (by rwa [hb0])) hb'
    rw [hb0] at hh
    rw [slope_def_field, slope_def_field, div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hh (sub_nonneg.mpr hlt.le)
  have hχ := chiReal_pos hβ'
  have hj := entryJ_pos hL
  have he := Real.exp_pos ((β : ℝ)*entryJ L)
  have he1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos h0 hj))
  have heq : clockScale L β * chiReal L β =
      deriv (chiReal L) β * (Real.exp ((β : ℝ)*entryJ L) - 1) / entryJ L := by
    rw [clockScale, switchingFactor, flowG, derivWithin_of_mem_nhds (Ici_mem_nhds h0)]
    field_simp
  rw [mul_assoc, heq]
  unfold thresh at hk
  rw [sub_sub_cancel, Real.exp_neg] at hk
  field_simp at hk ⊢
  exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hj.le (by linarith : 1 ≤
    Real.exp ((β : ℝ)*entryJ L))) (sub_nonneg.mpr (one_le_chiReal hβ'))) hk

theorem room (hL : 1 ≤ L) (hp : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {𝕜 : Type} [RCLike 𝕜] {z : 𝕜}
    (hz : (∃ x ∈ Set.Icc (0 : ℝ) (clockScale L β), z = (x : 𝕜)) ∨
      ‖z - 1 / 4‖ ≤ 1 / 8) :
    ∃ r : ℝ, 0 < r ∧ ‖1 - z / (clockScale L β : 𝕜)‖ < 1 + r ∧
      r * (chiReal L β * (chiReal L β - 1)) < 1 := by
  set n := clockScale L β
  set c := chiReal L β
  have hn : 0 < n := Auxiliary710.clockScale_pos hL hp hβ
  have hc : 1 ≤ c := one_le_chiReal (by simpa using hβ)
  let q := ‖1 - z / (n : 𝕜)‖
  have hq : q ≤ 1 ∨ q ≤ 3 / 8 / n - 1 := by
    rcases hz with ⟨x,hx,rfl⟩|hz
    · left
      unfold q
      rw [← RCLike.ofReal_div, ← RCLike.ofReal_one (K := 𝕜), ← RCLike.ofReal_sub,
        RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hn).mpr hx.2))]
      exact sub_le_self _ (div_nonneg hx.1 hn.le)
    have h : q ≤ (|n - 1/4| + 1/8)/n := by
      have hn' : (n : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hn.ne'
      have he : ‖(n : 𝕜) - 1/4‖ = |n - 1/4| := by
        rw [show (n : 𝕜) - 1/4 = ((n-1/4 : ℝ) : 𝕜) by push_cast; rfl,
          RCLike.norm_ofReal]
      unfold q
      rw [show 1 - z / (n : 𝕜) = ((n : 𝕜)-z)/n by rw [sub_div, div_self hn'], norm_div, RCLike.norm_ofReal,
        abs_of_nonneg hn.le]
      exact div_le_div_of_nonneg_right ((norm_sub_le_norm_sub_add_norm_sub _ (1/4) _).trans
        (add_le_add he.le ((norm_sub_rev _ _).le.trans hz))) hn.le
    rcases le_total (1/4 : ℝ) n with h1|h1
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr h1)] at h
      exact h.trans ((div_le_one hn).mpr (by linarith))
    · right
      rw [abs_of_nonpos (sub_nonpos.mpr h1)] at h
      exact h.trans_eq (by field_simp; ring)
  let r := max 0 (q-1)
  have hl : r * (c * (c-1)) < 1 := by
    rcases le_total q 1 with h|h
    · simp [r, max_eq_left (sub_nonpos.mpr h)]
    rw [show r = q-1 from max_eq_right (sub_nonneg.mpr h)]
    rcases hq with hq|hq
    · rw [le_antisymm hq h]; norm_num
    have h1 : c - 1 ≤ 2 * n * c := scale_lower hL hp hβ
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ c))
    have h3 := (le_div_iff₀ hn).mp (by linarith : q+1 ≤ 3/8/n)
    nlinarith only [h2, mul_le_mul_of_nonneg_right h3 (sq_nonneg c),
      mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ c), sq_nonneg (c-1), hc]
  have hev : ∀ᶠ s in 𝓝[>] r, s * (c*(c-1)) < 1 :=
    ((continuous_id.mul continuous_const).continuousWithinAt).eventually (gt_mem_nhds hl)
  have hev' : ∀ᶠ s in 𝓝[>] r, r < s := self_mem_nhdsWithin
  obtain ⟨s, hsr, hs⟩ := (hev'.and hev).exists
  exact ⟨s, lt_of_le_of_lt (le_max_left _ _) hsr, by
    change q < _
    linarith [show q-1 < s from lt_of_le_of_lt (le_max_right _ _) hsr], hs⟩

open Auxiliary107

private def witnesses {ι : Type} (A : ι → Set Config) (s : Finset ι) : Set Config :=
  {σ | ∃ F : ι → Finset Bond, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (F i) (F j)) ∧
    (∀ i ∈ s, ∀ e ∈ F i, σ e = true) ∧
    ∀ i ∈ s, ∀ η : Config, (∀ e ∈ F i, η e = true) → η ∈ A i}

private lemma multi_bk {ι : Type} (L : ℕ) (β : ℝ≥0) (A : ι → Set Config)
    (h : ∀ i, IsUpperSet (A i)) (s : Finset ι) :
    percolationMeasure L β (witnesses A s) ≤ ∏ i ∈ s, percolationMeasure L β (A i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact prob_le_one
  | @insert i s hi ih =>
    have hu : IsUpperSet (witnesses A s) := by
      rintro σ η hση ⟨F,hd,ho,hf⟩
      exact ⟨F, hd, fun j hj e he => Bool.le_iff_imp.mp (hση e) (ho j hj e he), hf⟩
    rw [Finset.prod_insert hi]
    refine le_trans ?_ (mul_le_mul_right ih _)
    refine le_trans (measure_mono ?_) (percolationMeasure_bk L β (h i) hu)
    rintro σ ⟨F,hd,ho,hf⟩
    have hii := Finset.mem_insert_self i s
    have hs : s ⊆ insert i s := Finset.subset_insert _ _
    refine ⟨F i, s.biUnion F, (Finset.disjoint_biUnion_right ..).mpr
      (fun j hj => hd i hii j (hs hj) (by rintro rfl; contradiction)), ho i hii, ?_, hf i hii, ?_⟩
    · intro e he
      obtain ⟨j,hj,hje⟩ := Finset.mem_biUnion.mp he
      exact ho j (hs hj) e hje
    · exact fun η hη => ⟨F, fun j hj k hk => hd j (hs hj) k (hs hk),
        fun j hj e he => hη e (Finset.mem_biUnion.mpr ⟨j,hj,he⟩), fun j hj => hf j (hs hj)⟩

private lemma empty_off (σ : Config) (x : Site) : clusterOff ∅ σ x = cluster σ x := by
  rw [clusterOff_of_notMem (by simp)]
  have he : closeAt ∅ σ = σ := by ext e; simp [closeAt]
  rw [he]

private def edge (L : ℕ) (β : ℝ≥0) (x y : Site) :=
  if y = x then 0 else twoPoint L β (y - x)

private lemma chain_le (L : ℕ) (β : ℝ≥0) (u v : Site) {j : ℕ} (x y : Fin j → Site) :
    percolationMeasure L β (openChainEvent ∅ u v x y) ≤
      (∏ i, edge L β (x i) (y i)) *
      ∏ i, twoPoint L β (chainTarget x v i - chainRoot u y i) := by
  let A : Fin j ⊕ Fin (j+1) → Set Config := Sum.elim
    (fun i => {σ | y i ∈ cluster σ (x i)}) (fun i => {σ | chainTarget x v i ∈ cluster σ (chainRoot u y i)})
  by_cases hn : (openChainEvent ∅ u v x y).Nonempty
  case neg => rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty]; exact bot_le
  obtain ⟨σ₀,hσ₀⟩ := hn
  obtain ⟨hcard,hne⟩ := chainEvent_contacts hσ₀.2
  have hi : Function.Injective (fun i => contact (x i) (y i)) := by
    unfold contacts at hcard
    have hcard := hcard.trans (show j = (Finset.univ : Finset (Fin j)).card by simp)
    exact fun _ _ he => Finset.card_image_iff.mp hcard (Finset.mem_univ _) (Finset.mem_univ _) he
  have hu : ∀ i, IsUpperSet (A i) := by rintro (i|i) <;> exact isUpperSet_connection _ _
  have hbk := multi_bk L β A hu Finset.univ
  rw [Fintype.prod_sum_type] at hbk
  simp only [A, Sum.elim_inl, Sum.elim_inr, Auxiliary13.percolationMeasure_mem_cluster] at hbk
  have hedge (i) : edge L β (x i) (y i) = twoPoint L β (y i - x i) := by
    simp [edge, (hne i).symm]
  simp only [hedge]
  refine le_trans (measure_mono ?_) hbk
  intro σ hσ
  let η := setBonds (contacts x y) false σ
  have hchain : η ∈ chainEvent ∅ u v x y := hσ.2
  simp only [chainEvent, Set.mem_ofPred_eq, empty_off] at hchain
  choose F ho he hf using fun i => Auxiliary817.connection_witness (hchain.1 i)
  let B := fun i => contact (x i) (y i)
  have hB (i) : B i ∈ contacts x y := mem_contacts.mpr ⟨i,rfl⟩
  have hd (i k) : Disjoint ({B i} : Finset Bond) (F k) := by
    rw [Finset.disjoint_singleton_left]
    intro hki
    have hh := ho k _ hki
    simp [η, setBonds, hB] at hh
  refine ⟨Sum.elim (fun i => {B i}) F, ?_, ?_, ?_⟩
  · rintro (i|i) _ (k|k) _ hik
    · exact Finset.disjoint_singleton.mpr (fun h => hik (congrArg Sum.inl (hi h)))
    · exact hd i k
    · exact (hd k i).symm
    · refine Finset.disjoint_left.mpr fun e h₁ h₂ => ?_
      exact hchain.2 i k (fun h => hik (congrArg Sum.inr h))
        ((cluster_eq_of_mem (he i e h₁ _ (Sym2.out_fst_mem e.1))).symm.trans
          (cluster_eq_of_mem (he k e h₂ _ (Sym2.out_fst_mem e.1))))
  · rintro (i|i) _ e h
    · obtain rfl := Finset.mem_singleton.mp h
      exact hσ.1 _ (hB i)
    · have h' := ho i e h
      unfold η setBonds at h'
      split at h' <;> [contradiction; exact h']
  · rintro (i|i) _ τ hτ
    · have hb := hτ (B i) (Finset.mem_singleton_self _)
      simp only [B, contact, dite_eq_left (hne i)] at hb
      exact Relation.ReflTransGen.single ⟨hne i,hb⟩
    · exact hf i τ hτ

private lemma row (hβ : (β : ℝ≥0∞) < criticalIntensity L) (u : Site) :
    (∑' v, twoPoint L β (v-u)) = ENNReal.ofReal (chiReal L β) ∧
    (∑' v, edge L β u v) = ENNReal.ofReal (chiReal L β-1) := by
  have he := (Equiv.subRight u).tsum_eq (twoPoint L β)
  change (∑' v, twoPoint L β (v-u)) = _ at he
  rw [tsum_twoPoint, ← ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne, ← chiReal_coe] at he
  refine ⟨he, ?_⟩
  rw [tsum_eq_add_tsum_ite u, sub_self] at he
  have h0 : twoPoint L β 0 = 1 := by
    simp [twoPoint, mem_cluster_self]
  rw [h0] at he
  apply (ENNReal.add_right_inj (by simp : (1:ℝ≥0∞) ≠ ⊤)).mp
  refine Eq.trans ?_ (he.trans ?_)
  · congr 1
    refine tsum_congr fun v => ?_
    by_cases hv : v = u <;> simp [edge, hv]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
    (sub_nonneg.mpr (one_le_chiReal (by simpa using hβ))), add_sub_cancel]

private def chainTerm (L : ℕ) (β : ℝ≥0) (u v : Site) {j : ℕ} (x y : Fin j → Site) :=
  (∏ i, edge L β (x i) (y i)) * ∏ i, twoPoint L β (chainTarget x v i - chainRoot u y i)

private lemma chain_step (u v a b : Site) {j : ℕ} (x y : Fin j → Site) :
    chainTerm L β u v (Fin.cons a x) (Fin.cons b y) =
      twoPoint L β (a-u) * (edge L β a b * chainTerm L β b v x y) := by
  have he (i : Fin (j+1)) : chainTarget (Fin.cons a x) v i.succ = chainTarget x v i := by
    cases i using Fin.lastCases <;> simp [chainTarget, ← Fin.castSucc_succ]
  have hf (i : Fin (j+1)) : chainRoot u (Fin.cons b y) i.succ = chainRoot b y i := by
    cases i using Fin.cases <;> simp [chainRoot]
  have h0 : chainTarget (Fin.cons a x) v 0 = a := by
    rw [← Fin.castSucc_zero (n := j+1)]
    simp [chainTarget]
  unfold chainTerm
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (n := j+1)]
  simp only [he, hf, h0, Fin.cons_zero, Fin.cons_succ, show chainRoot u (Fin.cons b y) 0 = u by rfl]
  ring

private lemma chain_total (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : ℕ) (u : Site) :
    (∑' x : Fin j → Site, ∑' y : Fin j → Site, ∑' v, chainTerm L β u v x y) =
      (ENNReal.ofReal (chiReal L β) * ENNReal.ofReal (chiReal L β-1)) ^ j *
        ENNReal.ofReal (chiReal L β) := by
  induction j generalizing u with
  | zero =>
    have hz (x : Fin 0 → Site) (v : Site) : chainTarget x v 0 = v := by
      exact Fin.snoc_last (α := fun _ : Fin 1 => Site) v x
    simpa [chainTerm, chainRoot, hz] using (row hβ u).1
  | succ j ih =>
    let e := Fin.consEquiv (fun _ : Fin (j+1) => Site)
    rw [← e.tsum_eq, tsum_prod']
    simp_rw [← e.tsum_eq (fun y => ∑' v, chainTerm L β u v _ y)]
    simp only [e, tsum_prod', Fin.consEquiv_apply, chain_step, ENNReal.tsum_mul_left]
    let c := ENNReal.ofReal (chiReal L β)
    let d := ENNReal.ofReal (chiReal L β-1)
    refine Eq.trans (b := ∑' a, twoPoint L β (a-u) * (d * ((c*d)^j*c)))
      (tsum_congr fun a => ?_) ?_
    · rw [tsum_comm]
      simp only [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right, (row hβ a).2, c, d]
    · rw [ENNReal.tsum_mul_right, (row hβ u).1, pow_succ]
      unfold c d
      ring

private def moment (L : ℕ) (β : ℝ≥0) (f : ℕ → ℝ≥0∞) :=
  ∫⁻ σ, ∑' v : Site, if v ∈ cluster σ 0 then f (pivotalDist σ 0 v) else 0
    ∂percolationMeasure L β

private lemma moment_meas (f : ℕ → ℝ≥0∞) (v : Site) :
    Measurable fun σ => if v ∈ cluster σ 0 then f (pivotalDist σ 0 v) else 0 :=
  Measurable.ite (measurableSet_mem_cluster v)
    ((measurable_of_countable f).comp (pivotalDist_measurable 0 v)) measurable_const

private lemma choose_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : ℕ) :
    moment L β (fun n => n.choose j) ≤
      (ENNReal.ofReal (chiReal L β) * ENNReal.ofReal (chiReal L β-1)) ^ j *
        ENNReal.ofReal (chiReal L β) := by
  unfold moment
  rw [lintegral_tsum (fun v => (moment_meas (fun n => n.choose j) v).aemeasurable), ← chain_total hβ j 0]
  let S := fun v (p : (Fin j → Site) × (Fin j → Site)) => openChainEvent ∅ 0 v p.1 p.2
  have hs (v p) : MeasurableSet (S v p) := measurable_openChainEvent ..
  calc
    _ = ∑' v, ∑' p, percolationMeasure L β (S v p) := by
      refine tsum_congr fun v => ?_
      simp_rw [← lintegral_indicator_one (hs v _)]
      rw [← lintegral_tsum fun p => (measurable_one.indicator (hs v p)).aemeasurable]
      refine lintegral_congr fun σ => ?_
      have h := chain_count ∅ 0 v j σ (fun hv => (pivotal_path_order hv.2).1)
      have he : closeAt ∅ σ = σ := by ext e; simp [closeAt]
      simpa only [empty_off, he, S, Set.indicator_apply, Pi.one_apply] using h.symm
    _ ≤ _ := by
      rw [tsum_comm, tsum_prod']
      exact tsum_le_tsum fun x => tsum_le_tsum fun y => tsum_le_tsum fun v =>
        chain_le L β 0 v x y

theorem geometric (hβ : (β : ℝ≥0∞) < criticalIntensity L) {r : ℝ}
    (hr : 0 < r) (hc : r * (chiReal L β * (chiReal L β-1)) < 1) :
    (∫⁻ σ, ∑' v : Site, if v ∈ cluster σ 0 then
      ENNReal.ofReal (1+r) ^ pivotalDist σ 0 v else 0 ∂percolationMeasure L β) < ⊤ := by
  let t := ENNReal.ofReal r
  let c := ENNReal.ofReal (chiReal L β)
  let d := ENNReal.ofReal (chiReal L β-1)
  have hlt : t * (c*d) < 1 := by
    unfold t c d
    rw [← ENNReal.ofReal_mul (chiReal_pos (by simpa using hβ)).le,
      ← ENNReal.ofReal_mul hr.le, ENNReal.ofReal_lt_one]
    exact hc
  let w := fun (j : ℕ) (σ : Config) (v : Site) =>
    if v ∈ cluster σ 0 then ((pivotalDist σ 0 v).choose j : ℝ≥0∞) else 0
  have hw (j : ℕ) : Measurable fun σ => ∑' v, w j σ v :=
    Measurable.tsum (fun v => moment_meas (fun n => n.choose j) v)
  have hb (n : ℕ) : ENNReal.ofReal (1+r)^n =
      ∑' j : ℕ, t^j * (n.choose j : ℝ≥0∞) := by
    rw [add_comm, ENNReal.ofReal_add hr.le zero_le_one, ENNReal.ofReal_one, add_pow,
      tsum_eq_sum (s := Finset.range (n+1))]
    · simp [t]
    · intro j hj
      simp [Nat.choose_eq_zero_of_lt (show n < j by simp at hj; omega)]
  calc
    _ = ∫⁻ σ, ∑' j, t^j * ∑' v, w j σ v ∂percolationMeasure L β := by
      refine lintegral_congr fun σ => ?_
      simp_rw [← ENNReal.tsum_mul_left]
      rw [tsum_comm (f := fun j v => t^j * w j σ v)]
      refine tsum_congr fun v => ?_
      by_cases hv : v ∈ cluster σ 0 <;> simp [hv, w, hb]
    _ ≤ ∑' j : ℕ, (t * (c*d))^j * c := by
      rw [lintegral_tsum fun j => ((hw j).const_mul (t^j)).aemeasurable]
      refine tsum_le_tsum fun j => ?_
      rw [lintegral_const_mul _ (hw j), mul_pow, mul_assoc]
      exact mul_le_mul_right (choose_bound hβ j) _
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt)) ENNReal.ofReal_lt_top

private lemma absorb {s R : ℝ} (hs : 1 < s) (hr : s < R) :
    ∃ m : ℕ, ∀ (k N : ℕ), 1 ≤ k →
      (1 + (k : ℝ≥0∞)) * ENNReal.ofReal s ^ N ≤
        2 * ((k : ℝ≥0∞) ^ (m+1) + ENNReal.ofReal R ^ N) := by
  have hs0 := zero_lt_one.trans hs
  have hR := hs0.trans hr
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt s ((one_lt_div hs0).mpr hr)
  refine ⟨m, fun k N hk => ?_⟩
  have hk' : (1:ℝ≥0∞) ≤ k := by exact_mod_cast hk
  refine (mul_le_mul_left (add_le_add_left hk' _) _).trans ?_
  rw [← two_mul, mul_assoc]
  apply mul_le_mul_right
  rcases le_total (k : ℝ) ((R/s)^N) with h|h
  · apply le_add_left
    have h' := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_natCast] at h'
    refine (mul_le_mul_left h' _).trans_eq ?_
    rw [← ENNReal.ofReal_pow hs0.le, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      div_mul_cancel₀ _ hs0.ne', ENNReal.ofReal_pow (hs0.trans hr).le]
  · apply le_add_right
    rw [pow_succ', ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_pow (Nat.cast_nonneg k),
      ← ENNReal.ofReal_pow hs0.le]
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    refine (pow_le_pow_left₀ hs0.le hm.le N).trans ?_
    rw [← pow_mul, mul_comm m, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h m

theorem bracket_finite (hβ : (β : ℝ≥0∞) < criticalIntensity L) {r s : ℝ}
    (hr : 0 < r) (hc : r * (chiReal L β * (chiReal L β-1)) < 1)
    (hs : 1 < s) (hsr : s < 1+r) :
    rootBracket L β (fun σ => finLift fun F => ∑ b ∈ F, ∑ c ∈ F,
      (1 + (F.card : ℝ≥0∞)) * ENNReal.ofReal s ^ pivotalDist σ b c) < ⊤ := by
  obtain ⟨m,hm⟩ := absorb hs hsr
  let f := fun (σ : Config) (F : Finset Site) (b c : Site) =>
    (1 + (F.card : ℝ≥0∞)) * ENNReal.ofReal s ^ pivotalDist σ b c
  have hf (F b c) : Measurable fun σ => f σ F b c :=
    (measurable_of_countable (fun n : ℕ => (1 + (F.card : ℝ≥0∞)) * ENNReal.ofReal s ^ n)).comp
      (pivotalDist_measurable b c)
  have hcov (σ F b c z) :
      f (shiftConfig z σ) (F.image (· + z)) (b+z) (c+z) = f σ F b c := by
    simp only [f, Auxiliary533.pivotal_shift, Finset.card_image_of_injective _ (add_left_injective z)]
  unfold rootBracket
  rw [Auxiliary533.transport L β hf hcov]
  let g := fun (σ : Config) v => if v ∈ cluster σ 0 then
    ENNReal.ofReal (1+r) ^ pivotalDist σ 0 v else 0
  calc
    _ ≤ ∫⁻ σ, 2 * (((cluster σ 0).encard : ℝ≥0∞) ^ (m+2) + ∑' v, g σ v)
        ∂percolationMeasure L β := by
      refine lintegral_mono fun σ => ?_
      by_cases hK : (cluster σ 0).Finite
      case neg => simp [finLift, hK]
      obtain ⟨F,hF⟩ := hK.exists_finset_coe
      have h0 := mem_cluster_self σ 0
      rw [← hF] at h0
      have hg : (∑' v, g σ v) = ∑ v ∈ F, ENNReal.ofReal (1+r) ^ pivotalDist σ 0 v := by
        rw [tsum_eq_sum (s := F)]
        · exact Finset.sum_congr rfl (fun v hv => by simp [g, ← hF, hv])
        · intro v hv; simp [g, ← hF, hv]
      rw [hg, ← hF, finLift_coe, Set.encard_coe_eq_coe_finsetCard]
      refine (Finset.sum_le_sum (s := F) fun c _ => hm F.card (pivotalDist σ 0 c)
        (Finset.card_pos.mpr ⟨0,h0⟩)).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      simp [pow_succ']
    _ < ⊤ := by
      rw [lintegral_const_mul' _ _ (by simp),
        lintegral_add_left (measurable_encard_cluster.pow_const _)]
      exact ENNReal.mul_lt_top (by simp)
        (ENNReal.add_lt_top.mpr ⟨lintegral_encard_pow_lt_top hβ _, geometric hβ hr hc⟩)

theorem deficit_bound (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site) (b c : Site) (k : ℕ+) :
    ENNReal.ofReal (clockDeficit L β F 1 k b c) ≤ volumeMoment L β 1 * volumeMoment L β k := by
  let J := fun b x : Site => ENNReal.ofReal (interaction L (x-b))
  have hj (a : Site) : (∑' x : {x : Site // x ∉ F}, J a x) ≤ 1 := by
    refine (tsum_comp_le_tsum_of_injective Subtype.val_injective (J a)).trans_eq ?_
    rw [show (∑' x, J a x) = ∑' y, ENNReal.ofReal (interaction L y) from
      (Equiv.subRight a).tsum_eq (fun y => ENNReal.ofReal (interaction L y)),
      ← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
        (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]
  let C := volumeMoment L β 1 * volumeMoment L β k
  have hnn (x y : {x : Site // x ∉ F}) :
      0 ≤ interaction L (x.val - b) * interaction L (y.val - c) *
        offDeficit L β F (1 : ℕ+) k x y :=
    mul_nonneg (mul_nonneg (Bridge.interaction_nonneg _ _) (Bridge.interaction_nonneg _ _))
      (Auxiliary47.offDeficit_nonneg hβ F _ _ (1 : ℕ+).pos k.pos _ _)
  have hbound (x y : {x : Site // x ∉ F}) :
      ENNReal.ofReal (offDeficit L β F (1 : ℕ+) k x y) ≤ C := by
    unfold offDeficit
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Auxiliary47.offMoment_lt_top hβ _ _ _).ne,
      ENNReal.ofReal_toReal (Auxiliary47.offMoment_lt_top hβ _ _ _).ne]
    exact mul_le_mul' (Auxiliary49.offMoment_le_volumeMoment L β F _ _ x.2)
      (Auxiliary49.offMoment_le_volumeMoment L β F _ _ y.2)
  unfold clockDeficit F18.contactSum
  refine (Auxiliary710.ofReal_tsum_le_tsum_ofReal _ fun x => tsum_nonneg (hnn x)).trans ?_
  calc
    _ ≤ ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F}, J b x * (J c y * C) := by
      refine tsum_le_tsum fun x => (Auxiliary710.ofReal_tsum_le_tsum_ofReal _ (hnn x)).trans
        (tsum_le_tsum fun y => ?_)
      rw [ENNReal.ofReal_mul (mul_nonneg (Bridge.interaction_nonneg _ _)
        (Bridge.interaction_nonneg _ _)), ENNReal.ofReal_mul (Bridge.interaction_nonneg _ _),
        mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right (hbound x y) _) _
    _ ≤ C := by
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      exact (mul_le_mul' (hj b) (mul_le_mul_left (hj c) C)).trans_eq (by simp)

end
end Auxiliary704
end Z6
