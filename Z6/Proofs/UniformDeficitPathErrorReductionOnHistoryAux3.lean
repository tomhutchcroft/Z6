module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import all Z6.Proofs.DeficitPathExteriorRootPivotalTail
import all Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import all Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
import all Z6.Proofs.MarkedPathRootResidualAfterClosingAux
import all Z6.Proofs.PathErrorMajorantsAfterTruncationChoiceAltAux
import all Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import all Z6.Proofs.MarkedPathDomainChangeCapAndTailsAux
import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.PhasedAttachmentDeletionLossBound
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.SwitchingLemma
import all Z6.Proofs.CappedDeficitPathDomainChangeBounds
import all Z6.Proofs.CappedDeficitPathDomainChangeBoundsAux
import all Z6.Proofs.CollapsedPathDomainChangeTailBounds
import all Z6.Proofs.CollapsedPathDomainChangeTailBoundsAux
import Z6.Proofs.AdditiveWeightedExteriorDomainChange
import all Z6.Proofs.NormalizedRemovalPivotalMomentsOnHistoryAux
import all Z6.Proofs.MarkedPathDomainChangeCapAndTails
import Z6.Assembly.PathSwitchingCollapseIdentity
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux2
public import Z6.Proofs.UniformDeficitPathErrorReductionOnHistoryAux
import all Z6.Proofs.UniformDeficitPathErrorReductionOnHistoryAux2
import all Z6.Proofs.TwoEndDeficitAndPathChordBoundsOnHistory
import Z6.Proofs.TwoEndDeficitAndPathChordBoundsOnHistoryAux
import Z6.Proofs.TwoEndDeficitAndPathChordBoundsOnHistoryAux2
import all Z6.Proofs.VolumeWeightedTwoEndDeficitBound
import Z6.Proofs.SecondTwoEndDeficitPairMeanAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux
import Z6.Evolution.FirstSecondAttachRateBounds
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import all Z6.Proofs.JoiningPairRateMoment
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5

/-!
# Chord, root and domain contributions to the path majorants

Use the pointwise comparisons of the stopped path proofs, paid for by history contact moments.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2991.UniformDeficitPathErrorReductionOnHistory
noncomputable section

open Auxiliary2991.TwoEndDeficitAndPathChordBoundsOnHistory
open Auxiliary2977.PathErrorMajorantsAfterTruncationChoice (chordSize)

/-- Uniform chord control in the normalization used for the path majorants. -/
theorem chords (d : Params) (n : ℕ) [NeZero n] :
    ∃ J₀ : ℕ, ∃ E : ℝ, ∀ {J L : ℕ} {β : ℝ≥0} {j : ℝ},
      J₀ ≤ J → Data d J L β j →
      let unit := chordSize n L β E (1/4000)
      Auxiliary536.chordTotal L β 1 (fun _ : Fin n → Finset (Fin 6 → ℤ) => 1) ≤ ENNReal.ofReal unit ∧
      Auxiliary536.chordTotal L β 2 (fun _ : Fin n → Finset (Fin 6 → ℤ) => 1) ≤
        ENNReal.ofReal (unit * zetaReal L β) ∧
      ∀ i : Fin n, Auxiliary536.chordTotal L β 1 (fun A => (A i).card) ≤
        ENNReal.ofReal (unit * zetaReal L β) := by
  let c₀ := d.c₀
  let C₀ := d.C₀
  let Cmom := d.Cmom
  let Cpiv := d.Cpiv
  let M := d.M
  have hc₀ : 0 < c₀ := d.hc
  have hC₀ : 0 < C₀ := d.hC
  let α : ℝ := (1 / 4000) / ((n : ℝ) + 1)
  have hα : 0 < α := by unfold α; positivity
  have ha : α * (n - 2 : ℕ) ≤ 1 / 4000 := by
    rw [mul_comm, show α = (1 / 4000) / ((n : ℝ) + 1) from rfl, ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    have hn : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / α)
  have hk' : 2 ≤ α * (k : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hα).mp hk).le
  let r := 32000
  have hr : 1 ≤ eps * (r : ℝ) := by norm_num [r, eps]
  have hr' : 1 + 1 / 1000 ≤ eps * (r : ℝ) := by norm_num [r, eps]
  let q := 2 * (n - 2) + 2 + k
  let J := max (r + 3) (q + 2)
  let A := |Cpiv (1 + r)| * (2 * |M|) ^ (1 + r) * (1 + Cmom (1 + r + 2)) ^ (1 / 2 : ℝ)
  let P := C₀ + |A| / c₀ ^ 2
  let U := 1 + 2 * P + |Cmom (r + 2)| * c₀⁻¹ ^ 2
  let V := |2 * c₀⁻¹ * Cmom (r + 3)|
  let K := (c₀⁻¹ ^ 2 * C₀ * U) ^ (1 / 2 : ℝ)
  let Cp := 3 * K + c₀⁻¹ ^ 2 * (C₀ + 2 ^ (r + 2) * V)
  let E := |Cpiv q| * (2 * |M|) ^ q * (1 + Cmom (q + 2)) ^ (1 / 2 : ℝ)
  let D := 1 + |2 * c₀⁻¹ * Cmom (q + 1)| + |E| / c₀
  let B := chordCoeff n k c₀ Cp C₀ D
  let C := 1 + Cp + (n : ℝ) ^ 2 * B
  have hP : 0 ≤ P := by unfold P; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := abs_nonneg _
  have hK : 0 ≤ K := by unfold K; positivity
  have hCp : 0 ≤ Cp := by unfold Cp; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hB : 0 ≤ B := chordCoeff_nonneg n k hc₀ hCp hC₀.le hD
  have hC : 0 < C := by unfold C; positivity

  refine ⟨J, C * c₀⁻¹ ^ (1 / 4000 : ℝ), ?_⟩
  intro J' L β j hJ h unit
  have hL := h.hL
  have hβ := h.hb
  have hj := h.hj
  have hj₁ := h.hj1
  have hlam := h.low
  have hG := h.lower
  have hM := h.hB
  have hloss := h.losses
  have hhalf := h.half
  have hY := h.sq
  have hm : MomentBounds L β J Cmom Cpiv :=
    ⟨fun k hk hkj => (h.vol k hk (hkj.trans hJ)).2.1, fun q hq hqj => h.piv q hq (hqj.trans hJ)⟩
  have hβ₀ := h.hb0
  have hg := h.hg
  have hχ := h.hx
  have hLam := h.hl
  have hrJ : r + 3 ≤ J := le_max_left _ _
  have hqJ : q + 2 ≤ J := le_max_right _ _
  have hfirst : pair L β (Auxiliary536.pairDeficit L β 1) ≤ ENNReal.ofReal (P * j ^ (1 - eps)) := by
    refine (first_mean hL hβ hhalf hc₀ hG hM hj hj₁ (by norm_num [eps]) hr hrJ hC₀.le hloss hm).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (add_le_add_right (div_le_div_of_nonneg_right (le_abs_self A) (sq_nonneg c₀)) _) (by positivity))
  have hfirst' : pair L β (Auxiliary536.pairDeficit L β 1) ≤ ENNReal.ofReal (U * j ^ (1 - 2 * eps)) := by
    refine hfirst.trans (ENNReal.ofReal_le_ofReal ?_)
    have ht : 0 ≤ |Cmom (r + 2)| * c₀⁻¹ ^ 2 := by positivity
    have hPU : P ≤ U := by unfold U; linarith only [ht, hP]
    exact mul_le_mul hPU (Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num [eps]))
      (by positivity) hU
  have hsecond : pair L β (Auxiliary536.pairDeficit L β 2) ≤ ENNReal.ofReal (U * j ^ (1 - 2 * eps)) := by
    refine (second_mean_bound hL hβ hc₀ hG hP hj hj₁ hm r hr (by omega) hfirst).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by unfold U; linarith) (by positivity))
  have hV' : pair L β (fun A F => vol L β A ^ (r + 2) + vol L β F ^ (r + 2)) ≤ ENNReal.ofReal V :=
    (pair_volume hL hβ hc₀ hG hm (r + 2) hrJ).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  have hw : pair L β (Auxiliary536.weightedPair L β) ≤ ENNReal.ofReal (Cp * j ^ (1 + 1 / 1000 : ℝ)) :=
    weighted_bound hL hβ hc₀ hG hC₀.le hU hV hj hj₁ r hr' hY hV' hfirst' hsecond
  have hvolq : Auxiliary367.pairs L β (fun A F => Auxiliary367.Z (zetaReal L β) A ^ q +
      Auxiliary367.Z (zetaReal L β) F ^ q) ≤ ENNReal.ofReal D := by
    refine (pair_volume hL hβ hc₀ hG hm q (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hE : 0 ≤ |E| / c₀ := div_nonneg (abs_nonneg E) hc₀.le
    have hDE : |2 * c₀⁻¹ * Cmom (q + 1)| ≤ D := by unfold D; linarith only [hE]
    exact (le_abs_self _).trans hDE
  have hpivq : Auxiliary367.singlePow L β q ≤ ENNReal.ofReal D := by
    refine (single_pivotal hL hβ hhalf hg hM hm q (by unfold q; omega) hqJ).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h : E / flowG L β ≤ |E| / c₀ :=
      (div_le_div_of_nonneg_right (le_abs_self E) hg.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg E) hc₀ hG)
    exact h.trans (by unfold D; linarith [abs_nonneg (2 * c₀⁻¹ * Cmom (q + 1))])
  have hsw := (switching_lemma hL hβ₀ hβ).1
  have hpoint := chord_at_bound (n := n) hL hβ hβ₀ (fun R hR F hF => (hsw R hR F hF).2)
    hc₀ hCp hC₀.le hD hG hlam hj hj₁ hα.le ha k hk' hw hY hvolq hpivq
  let W := flowG L β * chiReal L β * cycleUnitU L β (n + 1) * j ^ (1 / 4000 : ℝ)
  have hW : 0 ≤ W := by unfold W cycleUnitU; positivity
  have hζ : 0 ≤ zetaReal L β := zero_le_one.trans (one_le_zetaReal
    (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L))
  have hch (m : ℕ+) (mark : Bool) (hmark : m = 1 ∨ m = 2 ∧ mark = false) (i : Fin n) :
      let f := if mark then (fun A : Fin n → Finset (Fin 6 → ℤ) => ((A i).card : ℝ≥0∞)) else fun _ => 1
      let z := zetaReal L β ^ ((m : ℕ) - 1) * if mark then zetaReal L β else 1
      Auxiliary536.chordTotal L β m f ≤ ENNReal.ofReal (C * W * z) := by
    intro f z
    have hz : 0 ≤ z := by unfold z; split <;> positivity
    have hpt (u v : Fin n) (huv : u < v) : Auxiliary536.chordAt L β u v m f ≤ ENNReal.ofReal (B * W * z) := by
      refine (hpoint m mark hmark u v i huv).trans_eq ?_
      congr 1
      unfold W B
      ring
    refine (Auxiliary536.chord_total_le L β m f _ hpt).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change (n : ℝ) ^ 2 * (B * W * z) ≤ C * W * z
    have hNC : (n : ℝ) ^ 2 * B ≤ C := le_add_of_nonneg_left (add_nonneg zero_le_one hCp)
    calc
      _ = ((n : ℝ) ^ 2 * B) * W * z := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNC hW) hz

  have hu : C * W ≤ unit := by
    have hw := h.convertPower (e := (1 / 4000 : ℝ)) (by norm_num)
    have hp : 0 ≤ cycleUnitU L β (n + 1) := by unfold cycleUnitU; positivity
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ flowG L β * chiReal L β * cycleUnitU L β (n + 1))) hC.le).trans_eq ?_
    unfold unit chordSize c₀
    ac_rfl
  have huz := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hu h.hz.le)
  refine ⟨le_trans ?_ (ENNReal.ofReal_le_ofReal hu), le_trans ?_ huz, fun i => le_trans ?_ huz⟩
  · simpa only [Bool.false_eq_true, ↓reduceIte, PNat.val_ofNat, Nat.reduceSub, pow_zero, mul_one] using
      (hch 1 false (Or.inl rfl) 0)
  · simpa only [Bool.false_eq_true, ↓reduceIte, PNat.val_ofNat, Nat.reduceSub, pow_one, mul_one] using
      (hch 2 false (Or.inr ⟨rfl, rfl⟩) 0)
  · simpa only [↓reduceIte, PNat.val_ofNat, Nat.reduceSub, pow_zero, one_mul] using
      (hch 1 true (Or.inl rfl) i)

end
end Auxiliary2991.UniformDeficitPathErrorReductionOnHistory
end Z6

namespace Z6
namespace Auxiliary2991.UniformDeficitPathErrorReductionOnHistory
noncomputable section

open Auxiliary2977.PathErrorMajorantsAfterTruncationChoice
variable {d : Params} {L J n s : ℕ} [NeZero n] {β : ℝ≥0} {j H c P : ℝ}

/-- Once the pair tests are controlled, the three exterior roots need
only the two-contact polynomial bound with the inverse-volume correction. -/
theorem exteriorRoots (d : Params) (n : ℕ) [NeZero n] (s : ℕ) :
    ∃ J₀ : ℕ, ∃ E : ℝ, ∀ {J L : ℕ} {β : ℝ≥0} {j H c P : ℝ},
      J₀ ≤ J → Data d J L β j → Rates n s H (flowLambda L β) c (flowG L β) →
      P ≤ H → PairBounds L β (testsBound L β P) → E ≤ H →
      (∀ k : Auxiliary541.Vec, ‖k‖ * corrLength L β ≤ 1 →
        splitCost L β n (alpha n) (waveTest L β k) ≤ 2 * pay n L β H c) ∧
      splitCost L β n (alpha n) (fun F b e => F.card * waveTest L β 0 F b e) ≤
        2 * payZ n L β H c ∧
      splitCost L β n (alpha n) (momentTest L β) ≤ 2 * payZ n L β H c := by
  obtain ⟨J₀, D, hD, hmom⟩ := polynomial d 2 (s + (n-1) + 1) (s + (n-1) + 2)
  refine ⟨J₀, 9 * D, ?_⟩
  intro J L β j H c P hJ h r hP tests he
  have hL := h.hL
  have hb := h.hb
  have hg := h.hg
  have hz := h.hz
  have hgx := mul_pos hg h.hx
  have hsw := Auxiliary1301.switch_le (n := n) (alpha n) h.hs
  have hm : Auxiliary1304.Moments L β := by
    intro F B hd m
    have hx := exterior_deletion_loss_nonneg hL hb F B hd m m.pos
    exact ⟨hx.1, hx.2.2.1⟩
  have hp : Auxiliary1304.PhaseBound L β := by
    intro B F hd hn k
    exact ((phased_attachment_deletion_loss_bound L hL β hb B F hd hn).2.2.1 k).2.1
  have ho : Auxiliary541.Order L β := fun F p q x y =>
    ((exterior_deficits_nonneg_and_domain_order L β hb F F (Finset.Subset.refl F)).1
      p q x y).2.2.2.2.2
  have htail := Auxiliary541.bound_all hb hg h.hx hz h.hl h.hs n (alpha n) s
    (by norm_num : (0 : ℝ) < 9) hD le_rfl (hmom hJ h).1
  have hd : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h₁ : (8 : ℝ) ≤ 9 := by norm_num
  have hc := h.hx
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hw := Auxiliary1304.normalize hb hg h.hl hsw hd zero_lt_one (Auxiliary1304.fourier hb hgx hz hm hp k)
    rw [mul_one] at hw
    refine wave_est hL hb r hP tests he k hk hw ?_
    have ht := htail 1 zero_lt_one (rawWave L β k) (fun F b e => by
      rw [mul_one]
      exact (Auxiliary541.boundH hL hb hg ho h₁ F b e k hk).trans
        (mul_le_mul_right (Auxiliary541.h_majorant hz F b e) _))
    rw [mul_one] at ht
    exact ht
  · refine volume_est hL hb r hP tests he (Auxiliary1304.normalize hb hg h.hl hsw hd hz
      (Auxiliary1304.marked hz (test := Auxiliary541.errH L β 0) (Auxiliary1304.fourier hb hgx hz hm hp 0))) ?_
    refine htail _ hz (rawVolume L β) fun F b e => ?_
    rw [rawVolume, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact (mul_le_mul_right (Auxiliary541.boundH hL hb hg ho h₁ F b e 0 (by simp)) _).trans
      (Auxiliary541.card_majorant hz hc (by norm_num) F b e)
  · have hx := Auxiliary1304.normalize hb hg h.hl hsw ENNReal.one_ne_top hz
      (Auxiliary1304.scalar hL hb hgx hz hm)
    rw [one_mul] at hx
    refine moment_est hL hb r hP tests he hx ?_
    exact htail _ hz (rawMoment L β) fun F b e =>
      (Auxiliary541.boundK hb hg hz ho one_pos h.row (by norm_num : 3 * ((1:ℝ)+2) ≤ 9) F b e).trans
        (Auxiliary541.k_majorant hz hc (by norm_num) F b e)

/-- Keep the marked path cluster intact while switching the complementary chain. -/
theorem retainedRoot (d : Params) (n : ℕ) [NeZero n] (s : ℕ) :
    ∃ J₀ : ℕ, ∃ E : ℝ, ∀ {J L : ℕ} {β : ℝ≥0} {j H c P : ℝ},
      J₀ ≤ J → Data d J L β j → Rates n s H (flowLambda L β) c (flowG L β) →
      P ≤ H → PairBounds L β (testsBound L β P) → E ≤ H →
      ∀ i : Fin n, retainedPath L β i ≤ 2 * payZ n L β H c := by
  obtain ⟨J₀, D, hD, hmom⟩ := polynomial d 0 (s+(n-1)+1) (s+(n-1))
  refine ⟨J₀, (2+1) * D, ?_⟩
  intro J L β j H c P hJ h r hP tests he i
  have hL := h.hL
  have hb := h.hb
  have hg := h.hg
  have hz := h.hz
  have hd : Auxiliary1302.MomentBound L β := by
    intro U u v
    have hx := (exterior_deficits_nonneg_and_domain_order L β hb U U
      (Finset.Subset.refl U)).1 1 1 u v
    exact ⟨hx.2.2.2.1, hx.2.2.2.2.2⟩
  have hsum : Auxiliary1302.LossSummable L β := by
    intro A C
    have hx := (exterior_deletion_loss_nonneg hL hb A (C \ A)
      Finset.disjoint_sdiff 1 le_rfl).2.2.1
    simpa only [Finset.union_sdiff_self_eq_union] using hx
  have hsw : Auxiliary556.Switch L β := by
    intro R hR f hf
    exact ((switching_lemma hL h.hb0 hb).1 R hR f hf).2
  have hpoly := (hmom hJ h).1.trans (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right hD.le (Real.rpow_le_one h.hl.le h.small (by norm_num))))
  have hle := mark_two h.row one_pos hg (flowG_flowV_bounds hL hb).2.1 hz h.hl
    h.hclock hb s n (alpha n)
  refine retained_est hL hb r hP tests he i (x := Auxiliary536.twoBracket L β (Auxiliary1302.totalTest L β n))
    ?_ ?_ (Auxiliary1302.cutoff hg h.hx h.hclock h.hl n (alpha n))
  · cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => exact Auxiliary1302.marked_le hL h.hb0 hb hg h.hx hz hsw hd hsum m i
  · refine hle.trans (add_le_add le_rfl ((mul_le_mul_right hpoly _).trans_eq ?_))
    rw [← ENNReal.ofReal_mul' hD.le]
    congr 1
    ring

end
end Auxiliary2991.UniformDeficitPathErrorReductionOnHistory
end Z6

/-!
# Domain changes with fixed labels

Apply the exposed-vertex identity before estimating each domain change.
-/

namespace Z6
namespace Auxiliary2991.UniformDeficitPathErrorReductionOnHistory
noncomputable section

open Auxiliary2977.PathErrorMajorantsAfterTruncationChoice
open Auxiliary1299

variable {d : Params} {J L : ℕ} {β : ℝ≥0} {j : ℝ}

private theorem domainCaps (h : Data d J L β j) (n : ℕ) [NeZero n] (α : ℝ) :
    let E := ENNReal.ofReal (1 : ℝ) * ENNReal.ofReal (flowLambda L β ^ (-((n-1 : ℕ) : ℝ) * α))
    let cap := Auxiliary1304.cap L β n α
    let D := Auxiliary1300.D L β
    cap (D 1) / ENNReal.ofReal (N n L β) ≤ E * Auxiliary1304.pair L β (unmarked L β) ∧
    cap (D 2) / ENNReal.ofReal (NZ n L β) ≤ E * Auxiliary1304.pair L β (second L β) ∧
    cap (fun F b c => F.card * D 1 F b c) / ENNReal.ofReal (NZ n L β) ≤
      E * Auxiliary1304.pair L β (fun A F => Auxiliary1304.Z L β A * unmarked L β A F) := by
  have hL1 := h.hL
  have hβ := h.hb
  have hl := h.hl
  have hc := Auxiliary1301.switch_le (n := n) α h.hs
  have hchange := additive_weighted_exterior_domain_change_of_inputs exposure
    exterior_deficits_nonneg_and_domain_order L β hβ
  let G := flowG L β
  let χ := chiReal L β
  let lam := flowLambda L β
  let pair := Auxiliary1304.pair L β
  let capped := Auxiliary1304.cap L β n α
  let ζ := zetaReal L β
  let N := N n L β
  let capFactor := ENNReal.ofReal (lam ^ (-((n - 1 : ℕ) : ℝ) * α))
  let scalar := Auxiliary1300.D L β
  let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
  let loss (m : ℕ) (A F : Set Site) := finLift
    (fun A' => finLift (fun F' => ENNReal.ofReal (contactLoss L β m A' F')) F) A
  let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
  let ratio (A F : Set Site) := (A.encard : ℝ≥0∞) / (F.encard : ℝ≥0∞)
  let unmarkedTest (A F : Set Site) := 2 * Y A F * loss 1 A F + ratio A F * loss 1 A F ^ 2
  let secondTest (A F : Set Site) := Y A F * loss 2 A F +
    Y A F * Z F * loss 1 A F + ratio A F * loss 1 A F * loss 2 A F
  have hg := h.hg
  have hx := h.hx
  have hz := h.hz
  let g := ENNReal.ofReal (G * χ)
  let z := ENNReal.ofReal ζ
  have hg0 : g ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hg hx)).ne'
  have hz0 : z ≠ 0 := (ENNReal.ofReal_pos.mpr hz).ne'
  have hZ (B : Block) : Z B = B.card / z := by
    simp only [Z, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, ENNReal.ofReal_div_of_pos (show 0 < zetaReal L β from hz), ENNReal.ofReal_natCast]
    rfl
  have hi (F B : Block) (hF : F.Nonempty) (hd : Disjoint F B) (m : ℕ+) :
      incSum L β F B m = g * z ^ ((m : ℕ) - 1) * F.card * loss m F B := by
    have h := exterior_deletion_loss_nonneg hL1 hβ F B hd m m.pos
    dsimp only [loss]
    rw [finLift_coe _ F, finLift_coe _ B]
    exact inc_eq (mul_pos hg hx) hz hF B m h.1 h.2.2.1
  have hsum (F : Block) (m : ℕ+) :
      (∑ b ∈ F, ∑ c ∈ F, scalar m F b c) ≤
        row L β F (fun B => mergeRate L F B * B.card * incSum L β F B m +
          mergeRate L F B * (B.card : ℝ≥0∞) ^ (m : ℕ) * incSum L β F B 1) := by
    let j (x : Pt) := (attachWeight L F x).toNNReal
    exact sum_scalar_le hβ F m ((hchange F j j j).1
      1 m).2.1
  have hnorm (s : ℝ) (hs' : 0 < s) (t : Block → Pt → Pt → ℝ≥0∞)
      (f : Set Pt → Set Pt → ℝ≥0∞)
      (hh : ∀ F : Block, F.Nonempty → (∑ b ∈ F, ∑ c ∈ F, t F b c) ≤
        g ^ 2 * ENNReal.ofReal s * F.card * row L β F (fun B => B.card * f F B)) :
      capped t / ENNReal.ofReal (N * s) ≤ capFactor * pair f :=
    Auxiliary1299.normalize n α hg hx hl hs' (cap_pair hβ n α _ _ t f hc hh)
  have hfirst (F : Block) (hF : F.Nonempty) :
      (∑ b ∈ F, ∑ c ∈ F, scalar 1 F b c) ≤
        g ^ 2 * ENNReal.ofReal 1 * F.card * row L β F (fun B => B.card * unmarkedTest F B) := by
    refine (hsum F 1).trans ?_
    rw [← one_mul (row L β F _)]
    apply row_mono
    intro B hd
    simp only [hi F B hF hd 1, PNat.val_ofNat, Nat.sub_self, pow_zero, mul_one,
      pow_one, one_mul, ENNReal.ofReal_one, unmarkedTest, ratio,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    exact Auxiliary1299.first F.card B.card (mergeRate L F B) g (loss 1 F B) hg0 ENNReal.ofReal_ne_top
  dsimp only
  rw [ENNReal.ofReal_one, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · have ht := hnorm 1 zero_lt_one (scalar 1) unmarkedTest hfirst
    rw [mul_one] at ht
    exact ht
  · apply hnorm ζ hz (scalar 2) secondTest
    intro F hF
    refine (hsum F 2).trans ?_
    rw [← one_mul (row L β F _)]
    apply row_mono
    intro B hd
    simp only [hi F B hF hd 1, hi F B hF hd 2, PNat.val_ofNat, Nat.sub_self, pow_zero, mul_one,
      Nat.reduceSub, pow_one, one_mul, secondTest, ratio, hZ,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    exact Auxiliary1299.second F.card B.card (mergeRate L F B) g z (loss 1 F B) (loss 2 F B)
      hg0 ENNReal.ofReal_ne_top hz0 ENNReal.ofReal_ne_top
  · apply hnorm ζ hz _ (fun A F => Z A * unmarkedTest A F)
    intro F hF
    simp only [← Finset.mul_sum]
    refine (mul_le_mul_right (hsum F 1) _).trans ?_
    apply row_mono
    intro B hd
    simp only [hi F B hF hd 1, PNat.val_ofNat, Nat.sub_self, pow_zero, mul_one,
      pow_one, unmarkedTest, ratio, hZ, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    exact Auxiliary1299.marked F.card B.card (mergeRate L F B) g z (loss 1 F B)
      hg0 ENNReal.ofReal_ne_top hz0 ENNReal.ofReal_ne_top

theorem domains (d : Params) (n : ℕ) [NeZero n] (s : ℕ) :
    ∃ J₀ : ℕ, ∃ E : ℝ, ∀ {J L : ℕ} {β : ℝ≥0} {j H c P : ℝ},
      J₀ ≤ J → Data d J L β j → Rates n s H (flowLambda L β) c (flowG L β) →
      P ≤ H → PairBounds L β (testsBound L β P) → E ≤ H →
      splitCost L β n (alpha n) (Auxiliary1300.D L β 1) ≤ 2 * pay n L β H c ∧
      splitCost L β n (alpha n) (fun F b e => F.card * Auxiliary1300.D L β 1 F b e) ≤
        2 * payZ n L β H c ∧
      splitCost L β n (alpha n) (Auxiliary1300.D L β 2) ≤ 2 * payZ n L β H c := by
  obtain ⟨J₀, D, hD, hmom⟩ := polynomial d 1 (s+(n-1)+1) (s+(n-1))
  refine ⟨J₀, 4 * D, ?_⟩
  intro J L β j H c P hJ h r hP tests he
  have hb := h.hb
  have hchange := additive_weighted_exterior_domain_change_of_inputs exposure
    exterior_deficits_nonneg_and_domain_order L β hb
  have hi : ∀ F b c, Auxiliary1300.Identity L β F b c := fun F b c p =>
    ((hchange F (Auxiliary1300.J L b) (Auxiliary1300.J L c) (Auxiliary1300.JF L F)).1 1 p).2.1
  obtain ⟨h₁, h₂, h₃⟩ := Auxiliary1300.majorants hb h.hz hi
  have hp' := (hmom hJ h).2
  have ht₁ := Auxiliary1300.bound_tail hb h.hg h.hx h.hz h.hl h.hs n (alpha n) s hD hp' zero_lt_one h₁
  have ht₂ := Auxiliary1300.bound_tail hb h.hg h.hx h.hz h.hl h.hs n (alpha n) s hD hp' h.hz h₂
  have ht₃ := Auxiliary1300.bound_tail hb h.hg h.hx h.hz h.hl h.hs n (alpha n) s hD hp' h.hz h₃
  rw [mul_one] at ht₁
  obtain ⟨hx, hy, hz⟩ := domainCaps h n (alpha n)
  have hu : 1 ≤ H := (by norm_num : (1:ℝ) ≤ 2).trans r.large
  have hN := Npos n h.hL hb
  have hZ := NZpos n h.hL hb
  exact ⟨domain_est r hP he hu hN tests.plain hx ht₁,
    domain_est_z r hP he hu hZ tests.extra hz ht₃,
    domain_est_z r hP he hu hZ tests.high hy ht₂⟩

end
end Auxiliary2991.UniformDeficitPathErrorReductionOnHistory
end Z6

/-!
# The marked domain and the positive path majorants

The extra mark uses a volume cutoff and a pivotal cutoff.
-/

namespace Z6
namespace Auxiliary2991.UniformDeficitPathErrorReductionOnHistory
noncomputable section

open Auxiliary2977.PathErrorMajorantsAfterTruncationChoice
section Marked
open Auxiliary1301

private theorem markMoment (d : Params) (r : ℕ) :
    ∃ E > (0 : ℝ), ∀ {J L : ℕ} {β : ℝ≥0} {j : ℝ}, r+1 ≤ J → 9 ≤ J →
      Data d J L β j → Auxiliary1301.pair L β (markTest L β r) ≤ ENNReal.ofReal E := by
  obtain ⟨A, hA⟩ := Auxiliary2991.NormalizedRemovalPivotalMomentsOnHistory.pair_rate 4 (by decide)
  let V (q : ℕ) := ENNReal.ofReal (2 * d.c₀⁻¹ * d.Cmom (q + 1))
  let D := ENNReal.ofReal (|A| * |d.M| ^ 4) *
    (1 + ENNReal.ofReal d.C₀) ^ (1 / 2 : ℝ) *
    (1 + ENNReal.ofReal (d.Cmom 9)) ^ (1 / 2 : ℝ)
  let E := V r + (D + V 4)
  have hE : E ≠ ⊤ := by unfold E D V; finiteness
  refine ⟨1 + E.toReal, by positivity, ?_⟩
  intro J L β j hr h9 h
  have hm : Auxiliary2991.TwoEndDeficitAndPathChordBoundsOnHistory.MomentBounds L β J d.Cmom d.Cpiv :=
    ⟨fun k hk hk' => (h.vol k hk hk').2.1, h.piv⟩
  have hv (q : ℕ) (hq : q+1 ≤ J) :
      Auxiliary1301.pair L β (fun _ B => Auxiliary1301.Z L β B ^ q) ≤ V q :=
    (Z6.pair_mono (fun _ _ => le_add_left le_rfl)).trans
      (Auxiliary2991.TwoEndDeficitAndPathChordBoundsOnHistory.pair_volume h.hL h.hb d.hc h.lower hm q hq)
  have hη : eta1 L β ≤ ENNReal.ofReal d.C₀ :=
    (le_trans le_self_add (le_trans le_self_add h.variance)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right d.hC.le h.hj1))
  have hB : 0 ≤ flowB L β := div_nonneg (Real.sqrt_nonneg _) h.hg.le
  have hy : Auxiliary1301.pair L β (fun A F => Auxiliary1301.Y L β A F ^ 4) ≤ D := by
    refine (hA L h.hL β h.hb h.half).trans ?_
    refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
      (ENNReal.rpow_le_rpow (add_le_add_right hη _) (by norm_num)))
      (ENNReal.rpow_le_rpow (add_le_add_right (Auxiliary2991.TwoEndDeficitAndPathChordBoundsOnHistory.volume_biased_bound h.hb hm 8 h9) _)
        (by norm_num))
    exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hB (h.hB.trans (le_abs_self _)) _)
      (pow_nonneg hB _) (abs_nonneg _)
  unfold markTest
  rw [Z6.pair_add h.hb, Z6.pair_add h.hb]
  refine (add_le_add (hv r hr) (add_le_add hy (hv 4 (by omega)))).trans ?_
  change E ≤ _
  exact (ENNReal.ofReal_toReal hE).symm.le.trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one))

private theorem markedPieces (d : Params) (n : ℕ) [NeZero n] (α γ : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) :
    ∃ J₀ : ℕ, ∃ C : ℝ, ∀ {J L : ℕ} {β : ℝ≥0} {j : ℝ},
      J₀ ≤ J → Data d J L β j →
      let norm := NZ n L β
      let lam := flowLambda L β
      let x := Auxiliary1301.collapse L β n (Auxiliary1301.good L β α) (Auxiliary1301.small L β γ)
      let y := Auxiliary1301.collapse L β n (Auxiliary1301.good L β α) (fun A => ¬ Auxiliary1301.small L β γ A)
      let z := Auxiliary1301.collapse L β n (fun ω b c => ¬ Auxiliary1301.good L β α ω b c) (fun _ => True)
      x ≤ ENNReal.ofReal (C * norm * lam ^ (-((n - 1 : ℕ) : ℝ) * α - γ)) *
        Auxiliary1301.pair L β (Auxiliary1301.pairTest L β) ∧
      y ≤ ENNReal.ofReal (C * norm * lam ^ (3 : ℝ)) ∧
      z ≤ ENNReal.ofReal (C * norm * lam ^ (3 : ℝ)) ∧
      ∀ i : Fin n, Auxiliary1301.actual L β n i ≤ x + y + z := by
  let q : ℝ := 3
  let a := ((n - 1 : ℕ) : ℝ) * α
  let p := q + a + 0.287
  let r := ⌈2 * p / γ⌉₊
  let s := ⌈(q + 1) / α⌉₊
  have hr : 2 * p ≤ (r : ℝ) * γ := (div_le_iff₀ hγ).mp (Nat.le_ceil _)
  have hs : q + 1 ≤ (s : ℝ) * α := (div_le_iff₀ hα).mp (Nat.le_ceil _)

  obtain ⟨B, hB, hmr⟩ := markMoment d r
  obtain ⟨Jp, P, hP, hp⟩ := polynomial d 2 (s + (n-1) + 1) (s + (n-1) + 2)
  let c := d.c₀
  have hc : 0 < c := d.hc
  let C := 2 + B / c + P / c
  have hC₂ : 2 ≤ C := by
    dsimp [C]
    linarith only [show 0 ≤ B / c by positivity, show 0 ≤ P / c by positivity]
  have hCrC : B / c ≤ C := by dsimp [C]; linarith only [show 0 ≤ P / c by positivity]
  have hPC : P / c ≤ C := by dsimp [C]; linarith only [show 0 ≤ B / c by positivity]

  refine ⟨max Jp (max (r + 1) 9), C, ?_⟩
  intro J L β j hJ h
  obtain ⟨hJp, hrJ, h9⟩ := (and_congr_right' max_le_iff).mp (max_le_iff.mp hJ)
  have hL := h.hL
  have hb := h.hb
  have hl := h.hl
  have hl₁ := h.small
  have hb₀ := h.hb0
  have hGrowth := h.growth
  have hg := h.hg
  have hχ := h.hx
  have hζ := h.hz
  have ha := h.hs
  have hswitch := Auxiliary1301.switch_le (n := n) α ha
  have ho : Auxiliary1301.Ordered L β := fun F B x y => sub_nonneg.mpr
    ((exterior_deficits_nonneg_and_domain_order L β hb F (F ∪ B)
      Finset.subset_union_left).1 1 1 x y).2.2.2.2.1
  have hcapE := cap_estimate hL hb ho (mul_pos hg hχ) γ
  have hmarkE := mark_estimate hL hb hg hχ hζ hl hl₁ γ p r hr

  have hMarkPair := hmr hrJ h9 h
  have hpiv := pivotal_estimate hL hb hg hχ hζ hl ha n α s hP (hp hJp h).1
  let G := flowG L β
  let χ := chiReal L β
  let ζ := zetaReal L β
  let lam := flowLambda L β
  let norm := G ^ (n + 2) * χ ^ (n + 3) * ζ
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Auxiliary1301.collapse L β n (Auxiliary1301.good L β α) (Auxiliary1301.small L β γ) ≤
      ENNReal.ofReal (C * norm * lam ^ (-((n - 1 : ℕ) : ℝ) * α - γ)) * Auxiliary1301.pair L β (Auxiliary1301.pairTest L β)
    rw [← ENNReal.ofReal_ofNat (n := 2)] at hcapE
    refine (cap_bound hb hg hχ hl hswitch (by norm_num) (by positivity) hcapE).trans ?_
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    rw [sub_eq_add_neg, Real.rpow_add hl]
    have he : -((n - 1 : ℕ) : ℝ) * α = -a := by unfold a; ring
    rw [he]
    change 2 * (G ^ (n + 2) * χ ^ (n + 3) * (lam ^ (-γ) * ζ)) * lam ^ (-a) ≤ _
    calc
      _ = 2 * norm * (lam ^ (-a) * lam ^ (-γ)) := by unfold norm; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ (by positivity)) (by positivity)
  · refine (cap_bound hb hg hχ hl hswitch (by positivity) hζ hmarkE).trans ?_
    refine (mul_le_mul_right hMarkPair _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : -((n - 1 : ℕ) : ℝ) * α = -a := by unfold a; ring
    rw [he]
    change (lam ^ p / G * norm * lam ^ (-a)) * B ≤ C * norm * lam ^ q
    calc
      _ = norm * (B * G⁻¹ * lam ^ (p - a)) := by
        rw [sub_eq_add_neg, Real.rpow_add hl p (-a), div_eq_mul_inv]
        ring
      _ ≤ norm * ((B / c) * lam ^ q) := mul_le_mul_of_nonneg_left
        (absorb_growth hl hl₁ hg hc hGrowth (by unfold p; linarith) (by positivity)) (by positivity)
      _ = (B / c) * norm * lam ^ q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCrC (by positivity)) (by positivity)
  · change Auxiliary1301.collapse L β n (fun ω b c' => ¬ Auxiliary1301.good L β α ω b c') (fun _ => True) ≤ _
    refine hpiv.trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : q + 0.287 ≤ ((s + 2 : ℕ) : ℝ) * α + 1 / 2 := by
      push_cast
      nlinarith only [hs, hα]
    change P * (G ^ (n + 2) * χ ^ (n + 3)) * G⁻¹ *
      lam ^ (((s + 2 : ℕ) : ℝ) * α + 1 / 2) * ζ ≤ C * norm * lam ^ q
    calc
      _ = norm * (P * G⁻¹ * lam ^ (((s + 2 : ℕ) : ℝ) * α + 1 / 2)) := by unfold norm; ring
      _ ≤ norm * ((P / c) * lam ^ q) := mul_le_mul_of_nonneg_left
        (absorb_growth hl hl₁ hg hc hGrowth hexp hP.le) (by positivity)
      _ = (P / c) * norm * lam ^ q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPC (by positivity)) (by positivity)
  · intro i
    change Auxiliary1301.actual L β n i ≤ Auxiliary1301.collapse L β n (Auxiliary1301.good L β α) (Auxiliary1301.small L β γ) +
      Auxiliary1301.collapse L β n (Auxiliary1301.good L β α) (fun A => ¬ Auxiliary1301.small L β γ A) +
      Auxiliary1301.collapse L β n (fun ω b c' => ¬ Auxiliary1301.good L β α ω b c') (fun _ => True)
    rw [← collapse_split hb]
    refine (actual_le_path hb i).trans_eq ?_
    rw [collapse_all]
    have hh := ((path_switching_collapse_identity L hL β hb₀ hb n).1
      (fun F b c' _ => Auxiliary1301.phi L β (fun _ => True) F b c')
      ⟨fun _ _ _ => measurable_const, fun F b c' _ x => phi_shift hb F b c' x⟩).1
    simpa only [mul_one] using hh

end Marked

/-- A single exponent works for every fixed positive rank. -/
abbrev gainPower : ℝ := ca / 2

theorem rankMajor (d : Params) (n : ℕ) [NeZero n] :
    ∃ J₀ : ℕ, ∃ C > (0 : ℝ), ∀ {J L : ℕ} {β : ℝ≥0} {j : ℝ},
      J₀ ≤ J → Data d J L β j →
      ∀ k : Auxiliary1100.Space, ‖k‖ * corrLength L β ≤ 1 →
      ∀ i : Fin n, Auxiliary1100.major L β i k (C * flowLambda L β ^ gainPower) := by
  obtain ⟨s, hs⟩ := exists_nat_ge (3 / alpha n)
  have hs' : 3 ≤ (s : ℝ) * alpha n := (div_le_iff₀ (alpha_pos n)).mp hs
  obtain ⟨J₁, E₁, h₁⟩ := exteriorRoots d n s
  obtain ⟨J₂, E₂, h₂⟩ := domains d n s
  obtain ⟨J₃, E₃, h₃⟩ := retainedRoot d n s
  obtain ⟨J₄, E₄, h₄⟩ := markedPieces d n (alpha n) gamma (alpha_pos n) (by norm_num [gamma, ca])
  obtain ⟨J₅, E₅, h₅⟩ := chords d n
  let P := 432 * ((1 + d.C₀) * |d.Cpair 3|) * d.c₀⁻¹ ^ (1 + ca)
  let H := max 2 (max d.c₀⁻¹ (max P (max E₁ (max E₂ (max E₃ (max E₄ E₅))))))
  have hH : max 2 (max d.c₀⁻¹ (max P (max E₁ (max E₂ (max E₃ (max E₄ E₅)))))) ≤ H := le_rfl
  simp only [max_le_iff] at hH
  obtain ⟨h2, hi, hP, a₁, a₂, a₃, a₄, a₅⟩ := hH
  have hp : 0 < H := zero_lt_two.trans_le h2
  refine ⟨max J₁ (max J₂ (max J₃ (max J₄ J₅))), 20 * scale H, by unfold scale; positivity, ?_⟩
  intro J L β j hJ h
  simp only [max_le_iff] at hJ
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hJ
  have r : Rates n s H (flowLambda L β) gainPower (flowG L β) :=
    rates_of_lower h2 h.hl h.small le_rfl hs' d.hc hi h.growth
  have tests : PairBounds L β (testsBound L β P) := test_bounds h
  obtain ⟨hw, hv, hm⟩ := h₁ b₁ h r hP tests a₁
  obtain ⟨hu, he, hh⟩ := h₂ b₂ h r hP tests a₂
  have hr := h₃ b₃ h r hP tests a₃
  obtain ⟨hx, hy, hz, ht⟩ := h₄ b₄ h
  have hd := extra_est h.hL h.hb r hP tests a₄ hx hy hz ht
  obtain ⟨hc, hc₂, hc₃⟩ := h₅ b₅ h
  have ch := chord_est h.hL h.hb r a₅
    (by norm_num [gainPower, ca] : gainPower ≤ (1 / 4000 : ℝ))
  have bounds : Bounds n L β H gainPower :=
    ⟨hw, hv, hm, hu, he, hh, hr, hd, hc.trans ch.1, fun i => (hc₃ i).trans ch.2, hc₂.trans ch.2⟩
  intro k hk i
  exact close h.hL h.hb0 h.hb hp h.hl bounds (fun _ _ _ _ => 1)
    (fun _ _ _ _ => le_rfl) k hk i

end
end Auxiliary2991.UniformDeficitPathErrorReductionOnHistory
end Z6
