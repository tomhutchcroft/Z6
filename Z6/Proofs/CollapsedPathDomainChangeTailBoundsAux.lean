module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.ExteriorDeficitDomainOrderOnLattice
public import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Proofs.ExteriorDeficitByRootExposureAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux2
import Z6.Proofs.ClockExteriorVolumeIncreasingCapSplit
import Z6.Proofs.PairFirstDeletionMeanIdentity
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables
import Z6.Foundations.CovarianceSign
public import Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux2
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux3
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Foundations.TwoPoint.Translation

/-! # Exterior conditioning and the domain-change row -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary1300
open Auxiliary270

variable {L : ℕ} {β : ℝ≥0}

noncomputable def row (L : ℕ) (β : ℝ≥0) (F : Finset Site) (f : Finset Site → ℝ≥0∞) :=
  ∫⁻ ω, ∑' C : clustersOff F ω, mergeRate L F C.val * finLift f C.val ∂percolationMeasure L β

noncomputable def W (L : ℕ) (b : Site) (C : Finset Site) :=
  ∑ v ∈ C, ENNReal.ofReal (interaction L (v - b))

noncomputable def ell (L : ℕ) (β : ℝ≥0) (F C : Finset Site) (p : ℕ+) (b : Site) :=
  ∑' v, ENNReal.ofReal (interaction L (v - b) * momentDeletionIncrement L β F C p v)

noncomputable def D (L : ℕ) (β : ℝ≥0) (p : ℕ+) (F : Finset Site) (b c : Site) :=
  row L β F fun C => ENNReal.ofReal |clockDeficit L β F 1 p b c -
    clockDeficit L β (F ∪ C) 1 p b c|

theorem row_mono (F : Finset Site) {f g : Finset Site → ℝ≥0∞} (h : ∀ C, f C ≤ g C) :
    row L β F f ≤ row L β F g := by
  refine lintegral_mono fun ω => tsum_le_tsum fun C => mul_le_mul_right ?_ _
  unfold finLift
  split
  · exact h _
  · exact le_rfl

theorem row_mul (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site)
    (r : ℝ≥0∞) (f : Finset Site → ℝ≥0∞) :
    row L β F (fun C => r * f C) = r * row L β F f := by
  simp only [row, lintegral_weighted_cluster_sum hβ, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  exact tsum_congr fun C => by ac_rfl

theorem row_add (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site)
    (f g : Finset Site → ℝ≥0∞) :
    row L β F (fun C => f C + g C) = row L β F f + row L β F g := by
  simp only [row, lintegral_weighted_cluster_sum hβ, mul_add, tsum_add]

theorem row_tsum (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site)
    (f : Site → Finset Site → ℝ≥0∞) :
    row L β F (fun C => ∑' v, f v C) = ∑' v, row L β F (f v) := by
  simp only [row, lintegral_weighted_cluster_sum hβ]
  conv_rhs => rw [tsum_comm]
  refine tsum_congr fun x => ?_
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm]

private theorem inc_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F C : Finset Site) (p : ℕ+) (v : Site) :
    ENNReal.ofReal (momentDeletionIncrement L β F C p v) =
      offMoment L β F p v - offMoment L β (F ∪ C) p v := by
  rw [momentDeletionIncrement, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Auxiliary47.offMoment_lt_top hβ F p v).ne,
    ENNReal.ofReal_toReal (Auxiliary47.offMoment_lt_top hβ (F ∪ C) p v).ne]

theorem ell_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F C : Finset Site) (p : ℕ+) (b : Site) :
    ell L β F C p b ≤ volumeMoment L β p := by
  have ht : ∑' v, ENNReal.ofReal (interaction L (v - b)) ≤ 1 :=
    ((Equiv.subRight b).tsum_eq (fun x => ENNReal.ofReal (interaction L x))).le.trans
      (Auxiliary631.tsum_ofReal_interaction_le_one L)
  calc
    _ ≤ ∑' v, ENNReal.ofReal (interaction L (v - b)) * volumeMoment L β p := by
      refine tsum_le_tsum fun v => ?_
      rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg ..), inc_eq hβ]
      exact mul_le_mul_right (tsub_le_self.trans
        (Auxiliary271.offMoment_le_vol β F p p.pos.ne' v)) _
    _ ≤ _ := by rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' ht

private theorem mean_inc (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hi : CondInd L β)
    (F : Finset Site) (w : {x : Site // x ∉ F}) (v : Site) :
    (∑' C : ExteriorSet F, prb L β F w C *
      ENNReal.ofReal (momentDeletionIncrement L β F C.val 1 v)) =
      ∑' C : ExteriorSet F, prb L β F w C * restoredVolume 1 C.val v := by
  let m (C : ExteriorSet F) := offMoment L β (F ∪ C.val) 1 v
  have hd := Auxiliary271.moment_decomp hβ hi F w 1 one_ne_zero v
  simp only [mul_add, tsum_add] at hd
  have hf : ∑' C, prb L β F w C * m C ≠ ⊤ := by
    exact (ENNReal.add_ne_top.mp (hd ▸ (Auxiliary47.offMoment_lt_top hβ F 1 v).ne)).2
  apply (ENNReal.add_left_inj hf).mp
  rw [← hd, ← tsum_add]
  simp only [inc_eq hβ, ← mul_add, m, show ((1 : ℕ+) : ℕ) = 1 from rfl,
    tsub_add_cancel_of_le (Auxiliary558.offMoment_union_le ..), ENNReal.tsum_mul_right,
    Auxiliary271.prb_sum_one hβ F w, one_mul]

private theorem sum_hit (L : ℕ) (b : Site) (C : Finset Site) (p : ℕ) :
    (∑' v, ENNReal.ofReal (interaction L (v - b)) * restoredVolume p C v) =
      W L b C * (C.card : ℝ≥0∞) ^ p := by
  rw [tsum_eq_sum (s := C) (fun v hv => by simp [restoredVolume, hv])]
  rw [W, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v hv => by simp [restoredVolume, hv]

theorem row_ell (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hi : CondInd L β)
    (F : Finset Site) (b : Site) :
    row L β F (fun A => ell L β F A 1 b) = row L β F (fun A => W L b A * A.card) := by
  have he (A : Finset Site) : W L b A * A.card =
      ∑' v, ENNReal.ofReal (interaction L (v - b)) * restoredVolume 1 A v := by
    rw [sum_hit, pow_one]
  simp only [row, lintegral_weighted_cluster_sum hβ, he, ell,
    ENNReal.ofReal_mul (Bridge.interaction_nonneg ..)]
  refine tsum_congr fun w => congrArg (_ * ·) ?_
  rw [tsum_weighted_swap, tsum_weighted_swap]
  exact tsum_congr fun v => congrArg (_ * ·) (mean_inc hβ hi F w v)

/-! ### Integrating the additive identity -/

noncomputable def J (L : ℕ) (b v : Site) : ℝ≥0 := (interaction L (v - b)).toNNReal

noncomputable def JF (L : ℕ) (F : Finset Site) (w : Site) : ℝ≥0 :=
  if w ∉ F then (attachWeight L F w).toNNReal else 0

noncomputable def summed (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site)
    (f : Finset Site → Site → Site → ℝ) :=
  ∑' u : Site, ∑' v : Site, ∑' w : Site,
    (J L b u : ℝ≥0∞) * (J L c v : ℝ≥0∞) * (JF L F w : ℝ≥0∞) *
      ∫⁻ ω, finLift (fun C => ENNReal.ofReal (f C u v)) (clusterOff F ω w)
        ∂percolationMeasure L β

private theorem row_JF (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site)
    (f : Finset Site → ℝ≥0∞) :
    row L β F f = ∑' w : Site, (JF L F w : ℝ≥0∞) *
      ∫⁻ ω, finLift f (clusterOff F ω w) ∂percolationMeasure L β := by
  rw [row, lintegral_weighted_cluster_sum hβ]
  refine Eq.trans ?_ (Auxiliary1018.tsum_subtype_all F _ (fun w hw => by simp [JF, hw]))
  refine tsum_congr fun w => ?_
  simp only [JF, ite_eq_left w.property, clusterOff_of_notMem w.property,
    lintegral_finLift_cluster hβ F w]
  rfl

noncomputable def testSum (L : ℕ) (b c : Site) (g : Site → Site → ℝ) :=
  ∑' u : Site, ∑' v : Site, ENNReal.ofReal (interaction L (u - b)) *
    ENNReal.ofReal (interaction L (v - c)) * ENNReal.ofReal (g u v)

private theorem summed_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site)
    (b c : Site) (f : Finset Site → Site → Site → ℝ) :
    summed L β F b c f = row L β F (fun C => testSum L b c (f C)) := by
  unfold summed testSum
  rw [row_tsum hβ F (fun u C => ∑' v, ENNReal.ofReal (interaction L (u - b)) *
    ENNReal.ofReal (interaction L (v - c)) * ENNReal.ofReal (f C u v))]
  refine tsum_congr fun u => ?_
  rw [row_tsum hβ F (fun v C => ENNReal.ofReal (interaction L (u - b)) *
    ENNReal.ofReal (interaction L (v - c)) * ENNReal.ofReal (f C u v))]
  refine tsum_congr fun v => ?_
  rw [row_mul hβ F _ (fun C => ENNReal.ofReal (f C u v)), row_JF hβ,
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun w => by rw [mul_assoc]; rfl

private theorem deficit_zero (L : ℕ) (β : ℝ≥0) (F : Finset Site) (p : ℕ+) (u v : Site)
    (h : u ∈ F ∨ v ∈ F) : offDeficit L β F 1 p u v = 0 := by
  rw [Auxiliary271.offDeficit_eq, Auxiliary271.Dis_eq]
  rcases h with h | h
  · rw [offMoment_of_mem L β h one_ne_zero]
    simp [clusterOff_of_mem h]
  · rw [offMoment_of_mem L β h p.pos.ne']
    simp [clusterOff_of_mem h, p.pos.ne']

private noncomputable def supp (L : ℕ) (b : Site) :=
  (Auxiliary701.interaction_support_finite L b).toFinset

private theorem outside {b v : Site} (hv : v ∉ supp L b) : interaction L (v - b) = 0 := by
  simpa [supp] using hv

private theorem clock_fin (L : ℕ) (β : ℝ≥0) (F : Finset Site) (p : ℕ+) (b c : Site) :
    clockDeficit L β F 1 p b c = ∑ u ∈ supp L b, ∑ v ∈ supp L c,
      interaction L (u - b) * interaction L (v - c) * offDeficit L β F 1 p u v := by
  let g (u v : Site) := interaction L (u - b) * interaction L (v - c) * offDeficit L β F 1 p u v
  have h (u : Site) : ∑' v : {v : Site // v ∉ F}, g u v = ∑' v, g u v :=
    Auxiliary1018.tsum_subtype_all F (g u) fun v hv => by
      simp [g, deficit_zero L β F p u v (Or.inr hv)]
  change (∑' u : {u : Site // u ∉ F}, ∑' v : {v : Site // v ∉ F}, g u v) = _
  simp only [h]
  rw [Auxiliary1018.tsum_subtype_all F (fun u => ∑' v, g u v) (fun u hu => by
    simp [g, deficit_zero L β F p u _ (Or.inl hu)]),
    tsum_eq_sum (s := supp L b) (fun u hu => by simp [g, outside hu])]
  exact Finset.sum_congr rfl fun u _ =>
    tsum_eq_sum (s := supp L c) (fun v hv => by simp [g, outside hv])

noncomputable def loss (L : ℕ) (β : ℝ≥0) (F : Finset Site) (p : ℕ+) (C : Finset Site)
    (u v : Site) :=
  offDeficit L β F 1 p u v - offDeficit L β (F ∪ C) 1 p u v

private theorem clock_loss (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F C : Finset Site) (p : ℕ+) (b c : Site) :
    ENNReal.ofReal |clockDeficit L β F 1 p b c - clockDeficit L β (F ∪ C) 1 p b c| =
      testSum L b c (loss L β F p C) := by
  have hn (u v : Site) : 0 ≤ loss L β F p C u v := sub_nonneg.mpr
    ((exterior_deficit_domain_order_on_lattice L β hβ F _ Finset.subset_union_left).1 1 p u v)
  have hw (u v : Site) := mul_nonneg (Bridge.interaction_nonneg L (u - b))
    (Bridge.interaction_nonneg L (v - c))
  have hp (u v : Site) := mul_nonneg (hw u v) (hn u v)
  unfold loss at hp
  rw [clock_fin, clock_fin]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  rw [abs_of_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hp u v),
    ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.sum_nonneg fun v _ => hp u v),
    testSum, tsum_eq_sum (s := supp L b) (fun u hu => by simp [outside hu])]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => hp u v),
    tsum_eq_sum (s := supp L c) (fun v hv => by simp [outside hv])]
  exact Finset.sum_congr rfl fun v _ => by
    rw [ENNReal.ofReal_mul (hw u v), ENNReal.ofReal_mul (Bridge.interaction_nonneg ..)]; rfl

noncomputable def positive (L : ℕ) (β : ℝ≥0) (F : Finset Site) (k p : ℕ+)
    (C : Finset Site) (u v : Site) :=
  (if u ∈ C then (C.card : ℝ) ^ (k : ℕ) else 0) * momentDeletionIncrement L β F C p v

private theorem positive_eq (L : ℕ) (β : ℝ≥0) (F C : Finset Site) (k p : ℕ+) (b c : Site) :
    testSum L b c (positive L β F k p C) =
      W L b C * (C.card : ℝ≥0∞) ^ (k : ℕ) * ell L β F C p c := by
  have he (u v : Site) :
      ENNReal.ofReal (interaction L (u - b)) * ENNReal.ofReal (interaction L (v - c)) *
        ENNReal.ofReal (positive L β F k p C u v) =
      ENNReal.ofReal (interaction L (u - b)) * restoredVolume k C u *
        ENNReal.ofReal (interaction L (v - c) * momentDeletionIncrement L β F C p v) := by
    by_cases hu : u ∈ C
    · simp only [positive, hu, ite_true, ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),
        ENNReal.ofReal_mul (Bridge.interaction_nonneg ..), ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, restoredVolume, Set.encard_coe_eq_coe_finsetCard,
        ENat.toENNReal_coe]
      ac_rfl
    · simp [positive, hu, restoredVolume]
  simp only [testSum, he, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sum_hit]
  rfl

def Identity (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b c : Site) : Prop :=
  ∀ p : ℕ+, summed L β F b c (loss L β F p) ≤
    summed L β F b c (positive L β F 1 p) +
    summed L β F b c (fun C u v => positive L β F p 1 C v u)

private theorem raw_bound (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F : Finset Site} {b c : Site} (hi : Identity L β F b c) (p : ℕ+) :
    D L β p F b c ≤ row L β F (fun C =>
      W L b C * C.card * volumeMoment L β p +
      W L c C * (C.card : ℝ≥0∞) ^ (p : ℕ) * volumeMoment L β 1) := by
  have rev (C : Finset Site) :
      testSum L b c (fun u v => positive L β F p 1 C v u) =
      testSum L c b (positive L β F p 1 C) := by
    unfold testSum
    rw [tsum_comm]
    exact tsum_congr fun v => tsum_congr fun u => by rw [mul_comm (ENNReal.ofReal (interaction ..))]
  have h := hi p
  simp only [summed_eq hβ, rev, positive_eq, show ((1 : ℕ+) : ℕ) = 1 from rfl, pow_one] at h
  simp only [D, clock_loss hβ]
  refine h.trans ?_
  rw [row_add hβ F (fun C => W L b C * C.card * volumeMoment L β p)
    (fun C => W L c C * (C.card : ℝ≥0∞) ^ (p : ℕ) * volumeMoment L β 1)]
  exact add_le_add (row_mono F fun C => mul_le_mul_right (ell_le hβ F C p c) _)
    (row_mono F fun C => mul_le_mul_right (ell_le hβ F C 1 b) _)

private theorem vol_one (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeMoment L β 1 = ENNReal.ofReal (chiReal L β) := by
  rw [volumeMoment_one, chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]

theorem ell_one (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F C : Finset Site) (b : Site) :
    ell L β F C 1 b ≤ ENNReal.ofReal (chiReal L β) :=
  (ell_le hβ F C 1 b).trans_eq (vol_one hβ)

theorem bound_one (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F : Finset Site} {b c : Site} (hi : Identity L β F b c) :
    D L β 1 F b c ≤ ENNReal.ofReal (2 * chiReal L β) *
      row L β F (fun A => A.card * (W L b A + W L c A)) := by
  have hc : 0 ≤ chiReal L β := by rw [chiReal_coe]; exact ENNReal.toReal_nonneg
  refine (raw_bound hβ hi 1).trans ?_
  rw [← row_mul hβ]
  refine row_mono F fun A => ?_
  rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, pow_one, vol_one hβ]
  exact le_trans (le_of_eq (show _ = ENNReal.ofReal (chiReal L β) *
    (A.card * (W L b A + W L c A)) from by ring))
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)

theorem volume_eq (hz : 0 < zetaReal L β) (A : Finset Site) :
    ENNReal.ofReal (zetaReal L β) * ENNReal.ofReal (1 + normalizedVolume L β A) =
      ENNReal.ofReal (zetaReal L β) + A.card := by
  have he : normalizedVolume L β A = (A.card : ℝ) / zetaReal L β := by simp [normalizedVolume]
  rw [← ENNReal.ofReal_mul hz.le, he, mul_add, mul_one, mul_div_cancel₀ _ hz.ne',
    ENNReal.ofReal_add hz.le (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem bound_two (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hz : 0 < zetaReal L β)
    {F : Finset Site} {b c : Site} (hi : Identity L β F b c) :
    D L β 2 F b c ≤ ENNReal.ofReal (2 * chiReal L β * zetaReal L β) *
      row L β F (fun A => A.card * ENNReal.ofReal (1 + normalizedVolume L β A) *
        (W L b A + W L c A)) := by
  have hc : 0 ≤ chiReal L β := by rw [chiReal_coe]; exact ENNReal.toReal_nonneg
  have hv : volumeMoment L β 2 = ENNReal.ofReal (chiReal L β) * ENNReal.ofReal (zetaReal L β) := by
    rw [← ENNReal.ofReal_mul hc, ← volumeSecondMoment_toReal_eq hβ, ← volumeMoment_two,
      ENNReal.ofReal_toReal (volumeMoment_lt_top hβ 2).ne]
  refine (raw_bound hβ hi 2).trans ?_
  rw [← row_mul hβ]
  refine row_mono F fun A => ?_
  rw [show ((2 : ℕ+) : ℕ) = 2 from rfl, hv, vol_one hβ,
    ENNReal.ofReal_mul (show 0 ≤ 2 * chiReal L β by positivity)]
  let x := ENNReal.ofReal (chiReal L β)
  let z := ENNReal.ofReal (zetaReal L β)
  let m : ℝ≥0∞ := A.card
  calc
    _ ≤ W L b A * m * (x * (z + m)) + W L c A * m * (z + m) * x := by
      rw [sq, ← mul_assoc (W L c A)]
      exact add_le_add (mul_le_mul_right (mul_le_mul_right le_self_add _) _)
        (mul_le_mul_left (mul_le_mul_right le_add_self _) _)
    _ = x * z * (m * ENNReal.ofReal (1 + normalizedVolume L β A) *
        (W L b A + W L c A)) := by
      unfold z m
      rw [← volume_eq hz A]
      ring
    _ ≤ _ := mul_le_mul_left (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (by linarith)) _) _

/-!
### Conditioning on the internal configuration and changing the root

Here a merger rate replaces the contact at the second vertex and one volume label.
-/

open Auxiliary538
open Auxiliary541 (test Ω)

noncomputable def vW (L : ℕ) (β : ℝ≥0) (b : Site) (A : Finset Site) :=
  (A.card : ℝ≥0∞) * ENNReal.ofReal (1 + normalizedVolume L β A) * W L b A

noncomputable def R (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b : Site) :=
  row L β F (vW L β b)

noncomputable def exterior (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b : Site) (ω : Ω) :=
  ∑' A : clustersOff F ω, mergeRate L F A.val * finLift (vW L β b) A.val

noncomputable def pair (L : ℕ) (β : ℝ≥0) (t : ℕ → ℕ → ℝ≥0∞) (ω : Ω) (A B : Set Site) :=
  finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
    test t ω F b c * (mergeRate L B A * finLift (vW L β b) A)) B

private theorem coe_shift (F : Finset Site) (z : Site) :
    ((· + z) '' (↑F : Set Site)) = ↑(F.map (Equiv.addLeft z).toEmbedding) := by
  ext y
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding,
    Equiv.coe_addLeft]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, add_comm z a⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, add_comm a z⟩

private theorem vW_shift (L : ℕ) (β : ℝ≥0) (z b : Site) (A : Set Site) :
    finLift (vW L β (z + b)) ((· + z) '' A) = finLift (vW L β b) A := by
  by_cases h : A.Finite
  · obtain ⟨S,rfl⟩ := h.exists_finset_coe
    rw [coe_shift, finLift_coe, finLift_coe]
    simp only [vW, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, Finset.card_map, W,
      Finset.sum_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft, add_sub_add_left_eq_sub]
  · have h' := mt (Set.finite_image_iff (add_left_injective z).injOn).mp h
    simp only [finLift, h, h', dite_false]

private theorem pair_shift (L : ℕ) (β : ℝ≥0) (t : ℕ → ℕ → ℝ≥0∞) (z : Site) (ω : Ω)
    (A B : Set Site) :
    pair L β t (shiftConfig z ω) ((· + z) '' A) ((· + z) '' B) = pair L β t ω A B := by
  unfold pair
  rw [Auxiliary45.mergeRate_shift]
  by_cases h : B.Finite
  · obtain ⟨F,rfl⟩ := h.exists_finset_coe
    rw [coe_shift, finLift_coe, finLift_coe, Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Equiv.coe_toEmbedding, Equiv.coe_addLeft, vW_shift, test, Finset.card_map]
    rw [add_comm z b, add_comm z c, Auxiliary533.pivotal_shift]
  · have h' := mt (Set.finite_image_iff (add_left_injective z).injOn).mp h
    simp only [finLift, h, h', dite_false]

private theorem meas_ext (L : ℕ) (β : ℝ≥0) (F : Finset Site) (b : Site) :
    Measurable (exterior L β F b) := by
  unfold exterior
  simp only [cluster_weight_eq_site]
  exact Measurable.tsum fun w => measurable_const.mul (measurable_finLift_exterior F w _)

private theorem sum_pair (L : ℕ) (β : ℝ≥0) (t : ℕ → ℕ → ℝ≥0∞)
    {F : Finset Site} {ω : Ω} (hc : cluster ω 0 = (F : Set Site)) :
    (∑' A : {A : Set Site // A ∈ clusters ω ∧ A ≠ (F : Set Site)}, pair L β t ω A F) =
      ∑ b ∈ F, ∑ c ∈ F, test t ω F b c * exterior L β F b ω := by
  simp only [pair, finLift_coe]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ENNReal.tsum_mul_left]
  exact congrArg (_ * ·) (tsum_congr_set_coe
    (fun A => mergeRate L F A * finLift (vW L β b) A) (clusters_ne_eq_clustersOff hc))

private theorem piv_open {ω : Ω} {F : Finset Site} {b : Site} (c : Site)
    (h : cluster ω b = (F : Set Site)) : pivotalDist (openAt F ω) b c = pivotalDist ω b c := by
  have ha : ∀ e, meets F e → ω e = openAt F ω e := fun e he => by simp [openAt, he]
  have hb := cluster_eq_of_agree ha h
  unfold pivotalDist
  congr 1
  ext e
  have hu : Function.update ω e false ≤ ω := by
    intro a
    by_cases he : a = e <;> simp [he]
  have hs : cluster (Function.update ω e false) b ⊆ (F : Set Site) :=
    (cluster_mono hu b).trans h.subset
  obtain ⟨S,hS⟩ := (F.finite_toSet.subset hs).exists_finset_coe
  have hd : cluster (Function.update (openAt F ω) e false) b = S := by
    refine cluster_eq_of_agree ?_ hS.symm
    rintro a ⟨x,hx,hxa⟩
    have hm : meets F a := ⟨x, hs (hS ▸ (show x ∈ (S : Set Site) from hx)), hxa⟩
    by_cases he : a = e <;> simp [he, openAt, hm]
  simp only [pivotalBonds, mem_ofPred_eq, hb, h, hd, hS]
  by_cases hm : meets F e
  · rw [ha e hm]
  have he : cluster (Function.update ω e false) b = F :=
    cluster_eq_of_agree (fun a ha' => (Function.update_of_ne (show a ≠ e from
      fun he => hm (he ▸ ha')) _ _).symm) h
  simp [he]

private theorem expand_root (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Ψ : Ω → Set Site → ℝ≥0∞) (P : Finset Site → Site → Site → Ω → ℝ≥0∞)
    (hm : ∀ F b c, Measurable (P F b c))
    (he : ∀ (ω : Ω) (F : Finset Site), cluster ω 0 = (F : Set Site) →
      Ψ ω F = ∑ b ∈ F, ∑ c ∈ F, P F b c ω) :
    rootBracket L β Ψ = ∑' F : Finset Site,
      (∑ b ∈ F, ∑ c ∈ F, ∫⁻ ω in {ω | cluster ω 0 = (F : Set Site)}, P F b c ω
        ∂percolationMeasure L β) / (F.card : ℝ≥0∞) := by
  let Q (F : Finset Site) (ω : Ω) := (∑ b ∈ F, ∑ c ∈ F, P F b c ω) / (F.card : ℝ≥0∞)
  have hm' (F : Finset Site) (b : Site) : Measurable (fun ω => ∑ c ∈ F, P F b c ω) :=
    Finset.measurable_sum _ fun c _ => hm F b c
  have hm'' (F : Finset Site) : Measurable (fun ω => ∑ b ∈ F, ∑ c ∈ F, P F b c ω) :=
    Finset.measurable_sum _ fun b _ => hm' F b
  have hQ (F : Finset Site) : Measurable (Q F) := (hm'' F).div_const _
  unfold rootBracket
  rw [lintegral_congr_ae (ae_eq_tsum_indicator_of_finite hβ
    (fun ω A => Ψ ω A / (A.encard : ℝ≥0∞)) Q (fun ω F hc _ => by simp [he ω F hc, Q])),
    lintegral_tsum fun F => ((hQ F).indicator (measurableSet_cluster_eq 0 _)).aemeasurable]
  refine tsum_congr fun F => ?_
  rw [lintegral_indicator (measurableSet_cluster_eq 0 _)]
  unfold Q
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (hm'' F), lintegral_finsetSum F fun b _ => hm' F b]
  exact congrArg (· * _) (Finset.sum_congr rfl fun b _ => lintegral_finsetSum F fun c _ => hm F b c)

theorem transport (hβ : (β : ℝ≥0∞) < criticalIntensity L) (t : ℕ → ℕ → ℝ≥0∞) :
    rootBracket L β (fun ω => finLift fun F =>
      ∑ b ∈ F, ∑ c ∈ F, test t ω F b c * R L β F b) =
    rootBracket L β (fun ω A => ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
      pair L β t ω A F) := by
  have hm (F : Finset Site) (b c : Site) : Measurable fun ω => test t ω F b c :=
    (measurable_of_countable (t F.card)).comp (Auxiliary107.pivotalDist_measurable b c)
  have hmt := pair_mt hβ (pair L β t) (pair_shift L β t) (by
    intro A B
    simp only [pair, finLift_coe]
    exact Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun c _ =>
      (hm B b c).mul_const _)
  conv_rhs => unfold rootBracket; rw [hmt]
  rw [expand_root hβ _ (fun F b c ω => test t ω F b c * R L β F b)
    (fun F b c => (hm F b c).mul_const _) (fun _ _ _ => finLift_coe ..)]
  change _ = rootBracket L β (fun ω A => ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
    pair L β t ω B A)
  rw [expand_root hβ _ (fun F b c ω => test t ω F b c * exterior L β F b ω)
    (fun F b c => (hm F b c).mul (meas_ext L β F b)) (fun _ _ hc => sum_pair L β t hc)]
  refine tsum_congr fun F => congrArg (· / _) (Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun c _ => ?_)
  let S := {ω : Ω | cluster ω 0 = (F : Set Site)}
  have hS : MeasurableSet S := measurableSet_cluster_eq 0 _
  have hi : ∀ ω, S.indicator (fun η => test t η F b c) ω =
      S.indicator (fun η => test t η F b c) (openAt F ω) := by
    intro ω
    have ha : ∀ e, meets F e → ω e = openAt F ω e := fun e he => by simp [openAt, he]
    have he : ω ∈ S ↔ openAt F ω ∈ S :=
      ⟨cluster_eq_of_agree ha, cluster_eq_of_agree fun e h => (ha e h).symm⟩
    by_cases h : ω ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (he.mp h)]
      have hc : cluster ω 0 = (F : Set Site) := h
      have hbc := (cluster_eq_of_mem (hc.symm ▸ (show b ∈ (F : Set Site) from hb) :
        b ∈ cluster ω 0)).trans hc
      simp only [test, piv_open c hbc]
    · simp [h, mt he.mpr h]
  have hj (ω : Ω) : exterior L β F b ω = exterior L β F b (closeAt F ω) := by
    exact tsum_congr_set_coe (fun A => mergeRate L F A * finLift (vW L β b) A)
      (show clustersOff F ω = clustersOff F (closeAt F ω) by
        unfold clustersOff; rw [closeAt_closeAt])
  have he : R L β F b = ∫⁻ ω, exterior L β F b ω ∂percolationMeasure L β := rfl
  rw [lintegral_mul_const _ (hm F b c), he,
    ← lintegral_indicator hS, ← lintegral_mul_separated L β F ((hm F b c).indicator hS)
      (meas_ext L β F b) hi hj, ← lintegral_indicator hS]
  exact lintegral_congr fun ω => by by_cases h : ω ∈ S <;> simp [h]

noncomputable def contact (L : ℕ) (A F : Set Site) (g : Site → Site → ℝ≥0∞) :=
  (A.encard : ℝ≥0∞) * ∑' x : A, ∑' b : F,
    ENNReal.ofReal (interaction L ((b : Site) - x)) * ∑' c : F, g b c

private theorem W_eq (L : ℕ) (b : Site) (A : Finset Site) :
    (∑' x : (A : Set Site), ENNReal.ofReal (interaction L (b - x.val))) = W L b A := by
  rw [Finset.tsum_subtype' A (fun x => ENNReal.ofReal (interaction L (b - x)))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Bridge.interaction_neg L (b - v), neg_sub]

theorem contact_eq (L : ℕ) (A F : Finset Site) (g : Site → Site → ℝ≥0∞) :
    contact L A F g = ∑ b ∈ F, ∑ c ∈ F, (A.card : ℝ≥0∞) * W L b A * g b c := by
  unfold contact
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_right, W_eq, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  have hs (b : Site) : ∑' c : (F : Set Site), g b c = ∑ c ∈ F, g b c :=
    Finset.tsum_subtype' F (g b)
  simp only [hs]
  rw [Finset.tsum_subtype' F (fun b => W L b A * ∑ c ∈ F, g b c)]
  simp only [Finset.mul_sum, mul_assoc]

theorem pair_le (L : ℕ) (β : ℝ≥0) (t : ℕ → ℕ → ℝ≥0∞) (ω : Ω) (A F : Finset Site)
    (g : Site → Site → ℝ≥0∞) (d u : ℝ≥0∞) (hu : u ≠ 0) (ht : u ≠ ⊤)
    (h : ∀ b c : Site, ENNReal.ofReal (1 + normalizedVolume L β A) * test t ω F b c ≤
      d * g b c) :
    pair L β t ω A F ≤ d * u * contact L A F (fun b c => mergeRate L A F / u * g b c) := by
  rw [contact_eq, pair, finLift_coe, Auxiliary45.mergeRate_symm]
  simp only [finLift_coe, vW, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
  let m := mergeRate L A F
  let x := (A.card : ℝ≥0∞) * W L b A
  calc
    _ = m * x * (ENNReal.ofReal (1 + normalizedVolume L β A) * test t ω F b c) := by
      unfold m x; ac_rfl
    _ ≤ m * x * (d * g b c) := mul_le_mul_right (h b c) _
    _ = u * (m / u) * x * (d * g b c) := by rw [ENNReal.mul_div_cancel hu ht]
    _ = _ := by unfold x m; ac_rfl

/-! ### Both endpoints and the additional volume mark -/

noncomputable def cutoff (L : ℕ) (β : ℝ≥0) (α : ℝ) (j m d : ℕ) :=
  if flowLambda L β ^ (-α) * clockScale L β < (d : ℝ) then
    ENNReal.ofReal (1 + (m : ℝ) / zetaReal L β) *
      (ENNReal.ofReal (switchingFactor L β ^ j) * (d.choose j : ℝ≥0∞))
  else 0

noncomputable def master (L : ℕ) (β : ℝ≥0) (α : ℝ) (j : ℕ) :=
  rootBracket L β (fun ω => finLift fun F =>
    ∑ b ∈ F, ∑ c ∈ F, test (cutoff L β α j) ω F b c * R L β F b)

noncomputable def tailSum (L : ℕ) (β : ℝ≥0) (α : ℝ) (j : ℕ)
    (f : Finset Site → Site → Site → ℝ≥0∞) :=
  rootBracket L β fun ω => finLift fun F =>
    ∑ b ∈ F, ∑ c ∈ F,
      if flowLambda L β ^ (-α) * clockScale L β < (pivotalDist ω b c : ℝ) then
        ENNReal.ofReal (switchingFactor L β ^ j) *
          ((pivotalDist ω b c).choose j : ℝ≥0∞) * f F b c
      else 0

private theorem reverse_dist (ω : Ω) (c b : Site) :
    pivotalDist ω c b = pivotalDist ω b c := by
  unfold pivotalDist
  congr 1
  ext e
  simp only [pivotalBonds, Set.mem_ofPred_eq]
  rw [mem_cluster_comm, mem_cluster_comm (ω := Function.update ω e false)]

private theorem both (F : Finset Site) (t : ℕ → ℕ → ℝ≥0∞) (ω : Ω) (r : Site → ℝ≥0∞) :
    (∑ b ∈ F, ∑ c ∈ F, test t ω F b c * (r b + r c)) =
      2 * ∑ b ∈ F, ∑ c ∈ F, test t ω F b c * r b := by
  simp only [mul_add, Finset.sum_add_distrib, two_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
    rw [test, test, reverse_dist]

def Majorant (L : ℕ) (β : ℝ≥0) (a : ℝ) (f : Finset Site → Site → Site → ℝ≥0∞) :=
  ∀ (F : Finset Site) (b c : Site), f F b c ≤ ENNReal.ofReal a *
    (ENNReal.ofReal (1 + (F.card : ℝ) / zetaReal L β) * (R L β F b + R L β F c))

theorem tail_le (L : ℕ) (β : ℝ≥0) (α : ℝ) (j : ℕ) (a : ℝ)
    (f : Finset Site → Site → Site → ℝ≥0∞) (hf : Majorant L β a f) :
    tailSum L β α j f ≤ ENNReal.ofReal a * 2 * master L β α j := by
  rw [tailSum, master, rootBracket, rootBracket, ← lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))]
  refine lintegral_mono fun ω => ?_
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  unfold finLift
  split
  · rw [mul_assoc, ← both]
    simp only [Finset.mul_sum, test, cutoff]
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    split
    · exact (mul_le_mul_right (hf _ b c) _).trans (le_of_eq (by ac_rfl))
    · simp
  · simp

private theorem row_R (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site) (b c : Site) :
    row L β F (fun A => A.card * ENNReal.ofReal (1 + normalizedVolume L β A) *
      (W L b A + W L c A)) = R L β F b + R L β F c := by
  simp only [mul_add]
  exact row_add hβ F (vW L β b) (vW L β c)

private theorem one_vol (hz : 0 < zetaReal L β) (F : Finset Site) :
    1 ≤ ENNReal.ofReal (1 + (F.card : ℝ) / zetaReal L β) := by
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  exact le_self_add

theorem plain_le (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hz : 0 < zetaReal L β)
    {F : Finset Site} {b c : Site} (hi : Identity L β F b c) :
    D L β 1 F b c ≤ ENNReal.ofReal (2 * chiReal L β) * (R L β F b + R L β F c) := by
  refine (bound_one hβ hi).trans (mul_le_mul_right ?_ _)
  rw [← row_R hβ]
  refine row_mono F fun A => mul_le_mul_left ?_ _
  have he : normalizedVolume L β A = (A.card : ℝ) / zetaReal L β := by simp [normalizedVolume]
  rw [he]
  exact le_mul_of_one_le_right' (one_vol hz A)

theorem majorants (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hz : 0 < zetaReal L β)
    (hi : ∀ F b c, Identity L β F b c) :
    Majorant L β (2 * chiReal L β * 1) (D L β 1) ∧
    Majorant L β (2 * chiReal L β * zetaReal L β) (D L β 2) ∧
    Majorant L β (2 * chiReal L β * zetaReal L β) (fun F b c => F.card * D L β 1 F b c) := by
  refine ⟨fun F b c => ?_, fun F b c => ?_, fun F b c => ?_⟩
  · rw [mul_one]
    exact (plain_le hβ hz (hi F b c)).trans
      (mul_le_mul_right (le_mul_of_one_le_left' (one_vol hz F)) _)
  · refine (bound_two hβ hz (hi F b c)).trans ?_
    rw [row_R hβ]
    exact mul_le_mul_right (le_mul_of_one_le_left' (one_vol hz F)) _
  · have hc : 0 ≤ chiReal L β := by rw [chiReal_coe]; exact ENNReal.toReal_nonneg
    have hv := volume_eq hz F
    have he : normalizedVolume L β F = (F.card : ℝ) / zetaReal L β := by simp [normalizedVolume]
    rw [he] at hv
    refine (mul_le_mul_right (plain_le hβ hz (hi F b c)) _).trans ?_
    rw [ENNReal.ofReal_mul (show 0 ≤ 2 * chiReal L β by positivity), mul_assoc,
      ← mul_assoc (ENNReal.ofReal (zetaReal L β)), hv, mul_left_comm]
    exact mul_le_mul_right (mul_le_mul_left le_add_self _) _

end Z6.Auxiliary1300
