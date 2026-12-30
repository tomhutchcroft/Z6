module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import all Z6.Proofs.AttachmentRowMarginalAndLossBounds
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.AttachmentDeletionCovarianceIdentityAux
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.PhasedAttachmentDeletionLossBound
import all Z6.Proofs.DeletedMeanPhasedAttachmentVolume
public import Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import Z6.Foundations.FourierMarkNorm

/-!
# Contraction of two directed exterior roots

Sum the two seed contacts before using the attachment row, and normalize the pivotal cap against
the pair law.
-/

public section

open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary1304
noncomputable section
open ENNReal (ofReal)

abbrev Pt := Fin 6 → ℤ
abbrev Block := Finset Pt
abbrev Vec := EuclideanSpace ℝ (Fin 6)
abbrev Test := Set Pt → Set Pt → ℝ≥0∞
variable {L : ℕ} {β : ℝ≥0}

abbrev Out (A : Block) := {x : Pt // x ∉ A}
abbrev Side := Block → Pt → ℝ

private theorem exchange {ι κ : Type} (s : Finset ι) (f : ι → κ → ℝ≥0∞) :
    (∑ i ∈ s, ∑' j, f i j) = ∑' j, ∑ i ∈ s, f i j := by
  rw [← Finset.tsum_subtype s (fun i => ∑' j, f i j), tsum_comm]
  exact tsum_congr fun j => Finset.tsum_subtype s (fun i => f i j)

private theorem sum_bound {ι : Type} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ofReal (∑' i, f i) ≤ ∑' i, ofReal (f i) := by
  by_cases h : Summable f
  · exact (ENNReal.ofReal_tsum_of_nonneg hf h).le
  · simp [tsum_eq_zero_of_not_summable h]

private theorem contacts (L : ℕ) (F : Block) (f : Pt → Pt → ℝ)
    (hf : ∀ u v, 0 ≤ f u v) (h : Pt → Pt → ℝ≥0∞)
    (hh : ∀ u v : Out F, ofReal (f u v) ≤ h u v) :
    (∑ b ∈ F, ∑ c ∈ F, ofReal (F18.contactSum L F b c f)) ≤
      ∑' u : Out F, ∑' v : Out F,
        ofReal (attachWeight L F u) * ofReal (attachWeight L F v) * h u v := by
  have hw (u v b c : Pt) := mul_nonneg (Bridge.interaction_nonneg L (u - b))
    (Bridge.interaction_nonneg L (v - c))
  calc
    _ ≤ ∑ b ∈ F, ∑ c ∈ F, ∑' u : Out F, ∑' v : Out F,
        ofReal (interaction L (u.val - b)) * ofReal (interaction L (v.val - c)) * h u v := by
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
      unfold F18.contactSum
      refine (sum_bound _ fun u => tsum_nonneg fun v => mul_nonneg (hw ..) (hf ..)).trans
        (tsum_le_tsum fun u => ?_)
      refine (sum_bound _ fun v => mul_nonneg (hw ..) (hf ..)).trans
        (tsum_le_tsum fun v => ?_)
      rw [ENNReal.ofReal_mul (hw ..), ENNReal.ofReal_mul (Bridge.interaction_nonneg ..)]
      exact mul_le_mul_right (hh u v) _
    _ = _ := by
      simp only [exchange]
      refine tsum_congr fun u => tsum_congr fun v => ?_
      simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
        Bridge.interaction_nonneg _ _), Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

private def term (F : Block) (f : Side) (u v : Pt) (ω : Bond → Bool) :=
  ofReal (finLift (fun B => f B v) (clusterOff F ω u))

private theorem meas (F : Block) (f : Side) (u : Out F) (v : Pt) :
    Measurable (term F f u v) := by
  have he (A : Set Pt) : ofReal (finLift (fun B => f B v) A) =
      finLift (fun B => ofReal (f B v)) A := by
    unfold finLift
    split <;> simp
  unfold term
  simp only [he, clusterOff_of_notMem u.property]
  exact Auxiliary270.measurable_finLift_exterior F u _

private def avg (β : ℝ≥0) (L : ℕ) (F : Block) (f : Side) (u v : Pt) :=
  ∫⁻ ω, term F f u v ω ∂percolationMeasure L β

private theorem directed (L : ℕ) (β : ℝ≥0) (F : Block) (f g : Side)
    (hf : ∀ B v, 0 ≤ f B v) (hg : ∀ B v, 0 ≤ g B v) :
    (∑ b ∈ F, ∑ c ∈ F, ofReal (F18.rootErrors L β F b c f g)) ≤
      ∑' u : Out F, ofReal (attachWeight L F u) *
        ∑' v : Out F, ofReal (attachWeight L F v) * (avg β L F f u v + avg β L F g u v) := by
  let H := fun (u v : Pt) ω => finLift (fun B => f B v) (clusterOff F ω u) +
    finLift (fun B => g B u) (clusterOff F ω v)
  have hn (u v : Pt) (ω) : 0 ≤ H u v ω := by
    unfold H finLift
    split_ifs <;> exact add_nonneg (by first | exact hf .. | exact le_rfl)
      (by first | exact hg .. | exact le_rfl)
  refine (contacts L F (fun u v => ∫ ω, H u v ω ∂percolationMeasure L β)
    (fun u v => integral_nonneg (hn u v)) (fun u v => avg β L F f u v + avg β L F g v u)
    ?_).trans (le_of_eq ?_)
  · intro u v
    unfold avg
    rw [← lintegral_add_left (meas F f u v)]
    by_cases hi : Integrable (H u v) (percolationMeasure L β)
    · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hn _ _))]
      exact lintegral_mono fun ω => ENNReal.ofReal_add_le
    · rw [integral_undef hi, ENNReal.ofReal_zero]
      exact bot_le
  · simp only [← ENNReal.tsum_mul_left, ← mul_assoc, mul_add, tsum_add]
    congr 1
    rw [tsum_comm]
    exact tsum_congr fun u => tsum_congr fun v => by rw [mul_comm (ofReal (attachWeight L F v))]

private theorem integral_contacts (L : ℕ) (β : ℝ≥0) (F : Block) (f g : Side) :
    (∑' u : Out F, ofReal (attachWeight L F u) *
        ∑' v : Out F, ofReal (attachWeight L F v) * (avg β L F f u v + avg β L F g u v)) =
      ∫⁻ ω, ∑' u : Out F, ofReal (attachWeight L F u) *
        ∑' v : Out F, ofReal (attachWeight L F v) * (term F f u v ω + term F g u v ω)
          ∂percolationMeasure L β := by
  have hm (u v : Out F) : Measurable fun ω => ofReal (attachWeight L F v) *
      (term F f u v ω + term F g u v ω) :=
    measurable_const.mul ((meas F f u v).add (meas F g u v))
  have hm' (u : Out F) : Measurable fun ω => ofReal (attachWeight L F u) *
      ∑' v : Out F, ofReal (attachWeight L F v) * (term F f u v ω + term F g u v ω) :=
    measurable_const.mul (Measurable.tsum (hm u))
  rw [lintegral_tsum fun u => (hm' u).aemeasurable]
  refine tsum_congr fun u => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_tsum fun v => (hm u v).aemeasurable]
  congr 1
  refine tsum_congr fun v => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (meas F f u v)]
  rfl

def row (L : ℕ) (β : ℝ≥0) (t : Test) (F : Block) :=
  ∫⁻ ω, ∑' B : clustersOff F ω,
    (B.val.encard : ℝ≥0∞) * mergeRate L F B * t F B ∂percolationMeasure L β

def weight (L : ℕ) (F : Block) (f : Pt → ℝ) :=
  ∑' v : Pt, ofReal (attachWeight L F v) * ofReal (f v)

theorem contract (L : ℕ) (β : ℝ≥0) (F : Block) (f g : Side)
    (hf : ∀ B v, 0 ≤ f B v) (hg : ∀ B v, 0 ≤ g B v)
    (C : ℝ≥0∞) (hc : C ≠ ⊤) (t : Test)
    (h : ∀ B : Block, B.Nonempty → Disjoint B F →
      weight L F (f B) + weight L F (g B) ≤ C * B.card * t F B) :
    (∑ b ∈ F, ∑ c ∈ F, ofReal (F18.rootErrors L β F b c f g)) ≤ C * row L β t F := by
  refine (directed L β F f g hf hg).trans ?_
  rw [integral_contacts]
  change _ ≤ C * ∫⁻ ω, Auxiliary1004.rowSum L t F ω ∂percolationMeasure L β
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun ω => ?_
  rw [Auxiliary1004.rowSum_eq, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun u => ?_
  simp only [term, clusterOff_of_notMem u.property]
  by_cases hb : (cluster (closeAt F ω) u).Finite
  · obtain ⟨B, he⟩ := hb.exists_finset_coe
    have hn : B.Nonempty := ⟨u, show u.val ∈ (B : Set Pt) from he.symm ▸ mem_cluster_self ..⟩
    have hd : Disjoint B F := Finset.disjoint_left.mpr fun x hx =>
      Auxiliary49.not_mem_of_mem_cluster_closeAt u.property (he ▸ (show x ∈ (B : Set Pt) from hx))
    simp only [← he, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    have hh := tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun x => x ∉ F))
      (fun v => ofReal (attachWeight L F v) * (ofReal (f B v) + ofReal (g B v)))
    simp only [mul_add, tsum_add] at hh ⊢
    rw [← mul_add]
    refine (mul_le_mul_right (hh.trans (h B hn hd)) _).trans_eq ?_
    ring
  · simp [finLift, hb]

def gx (L : ℕ) (β : ℝ≥0) := flowG L β * chiReal L β

def Estimate (L : ℕ) (β : ℝ≥0) (d : ℝ≥0∞) (z : ℝ)
    (test : Block → Pt → Pt → ℝ≥0∞) (t : Test) : Prop :=
  ∀ F : Block, F.Nonempty → (∑ b ∈ F, ∑ c ∈ F, test F b c) ≤
    d * ofReal (gx L β ^ 2 * z) * F.card * row L β t F

private theorem row_eq (hg : 0 < gx L β) (t : Test) (F : Block) (hn : F.Nonempty) :
    row L β t F = ofReal (gx L β) * (F.card * attachmentRow L β t F) := by
  have hcard : 0 < (F.card : ℝ) := by exact_mod_cast hn.card_pos
  unfold gx at hg ⊢
  rw [attachmentRow_coe, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hg.le, ENNReal.mul_div_cancel
      (ENNReal.ofReal_pos.mpr (mul_pos hg hcard)).ne' ENNReal.ofReal_ne_top]
  rfl

private theorem scaling {G χ lam z α : ℝ} (hg : 0 < G) (hx : 0 < χ)
    (hl : 0 < lam) (n : ℕ) [NeZero n] (d X : ℝ≥0∞) :
    ofReal ((G * χ * lam ^ (-α)) ^ (n - 1)) * d *
        ofReal ((G * χ) ^ 2 * z) * ofReal (G * χ) * X =
      d * ofReal (lam ^ (-((n - 1 : ℕ) : ℝ) * α)) * (X / ofReal χ) *
        ofReal (G ^ (n + 2) * χ ^ (n + 3) * z) := by
  have hw : lam ^ (-((n - 1 : ℕ) : ℝ) * α) = (lam ^ (-α)) ^ (n - 1) := by
    rw [show -((n - 1 : ℕ) : ℝ) * α = -α * ((n - 1 : ℕ) : ℝ) by ring,
      Real.rpow_mul_natCast hl.le]
  have hN : G ^ (n + 2) * χ ^ (n + 3) * z =
      χ * ((G * χ) ^ (n - 1) * (((G * χ) ^ 2 * z) * (G * χ))) := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => simp only [Nat.succ_sub_one, pow_succ, mul_pow]; ring
  rw [hw, hN, mul_pow, ENNReal.ofReal_mul (pow_nonneg (mul_pos hg hx).le (n - 1)),
    ENNReal.ofReal_mul hx.le, ENNReal.ofReal_mul (pow_nonneg (mul_pos hg hx).le (n - 1)),
    ENNReal.ofReal_mul' (mul_pos hg hx).le]
  conv_rhs =>
    rw [← mul_assoc, mul_assoc _ (X / ofReal χ) (ofReal χ),
      ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top]
  ring

def cap (L : ℕ) (β : ℝ≥0) (n : ℕ) (α : ℝ) (test : Block → Pt → Pt → ℝ≥0∞) :=
  rootBracket L β (fun ω => finLift fun F =>
    ofReal (switchingFactor L β ^ (n - 1)) *
      ∑ b ∈ F, ∑ c ∈ F,
        if (pivotalDist ω b c : ℝ) ≤ flowLambda L β ^ (-α) * clockScale L β then
          ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * test F b c else 0)

def pair (L : ℕ) (β : ℝ≥0) (t : Test) :=
  rootBracket L β (fun ω A =>
    ∑' B : {B : Set Pt // B ∈ clusters ω ∧ B ≠ A},
      (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * t A B) /
    ofReal (flowG L β * chiReal L β ^ 2)

def Switch (L : ℕ) (β : ℝ≥0) (n : ℕ) (α : ℝ) : Prop :=
  ∀ (ω : Bond → Bool) (b c : Pt), c ∈ cluster ω b →
    (pivotalDist ω b c : ℝ) ≤ flowLambda L β ^ (-α) * clockScale L β →
    switchingFactor L β ^ (n - 1) * ((pivotalDist ω b c).choose (n - 1) : ℝ) ≤
      (gx L β * flowLambda L β ^ (-α)) ^ (n - 1)

private theorem apply_switch {n : ℕ} {α : ℝ} (hs : Switch L β n α)
    {F : Block} {ω : Bond → Bool} (hF : cluster ω 0 = (F : Set Pt))
    (test : Block → Pt → Pt → ℝ≥0∞) :
    ofReal (switchingFactor L β ^ (n - 1)) *
      (∑ b ∈ F, ∑ c ∈ F,
        if (pivotalDist ω b c : ℝ) ≤ flowLambda L β ^ (-α) * clockScale L β then
          ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * test F b c else 0) ≤
    ofReal ((gx L β * flowLambda L β ^ (-α)) ^ (n - 1)) *
      (∑ b ∈ F, ∑ c ∈ F, test F b c) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc => ?_
  split
  · rename_i hp
    have hbc : c ∈ cluster ω b := by
      rw [cluster_eq_of_mem (show b ∈ cluster ω 0 by rw [hF]; exact hb), hF]
      exact hc
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (Nat.cast_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hs ω b c hbc hp)) _
  · simp

theorem normalize {n : ℕ} [NeZero n] {α z : ℝ} {d : ℝ≥0∞}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < flowG L β)
    (hl : 0 < flowLambda L β) (hs : Switch L β n α) (hd : d ≠ ⊤) (hz : 0 < z)
    {test : Block → Pt → Pt → ℝ≥0∞} {t : Test}
    (he : Estimate L β d z test t) :
    cap L β n α test / ofReal (flowG L β ^ (n + 2) * chiReal L β ^ (n + 3) * z) ≤
      d * ofReal (flowLambda L β ^ (-((n - 1 : ℕ) : ℝ) * α)) * pair L β t := by
  have hx := Auxiliary214.chiReal_pos' hb
  have hgx : 0 < gx L β := mul_pos hg hx
  have hp := Auxiliary1004.volumeBiased_attachmentRow hb hg.le
    (fun F _ h => cluster_conditioning_indep L β F 0 h) t
  unfold pair
  rw [← hp, ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr
    (mul_pos (mul_pos (pow_pos hg _) (pow_pos hx _)) hz)).ne' ENNReal.ofReal_ne_top,
    volumeBiased, ← Auxiliary214.ofReal_chiReal hb, ← scaling hg hx hl n]
  let W := ofReal ((gx L β * flowLambda L β ^ (-α)) ^ (n - 1))
  have hc : W * d * ofReal (gx L β ^ 2 * z) * ofReal (gx L β) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd)
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  unfold cap rootBracket
  rw [← lintegral_const_mul' _ _ (show ofReal ((flowG L β * chiReal L β *
      flowLambda L β ^ (-α)) ^ (n - 1)) * d * ofReal ((flowG L β * chiReal L β) ^ 2 * z) *
      ofReal (flowG L β * chiReal L β) ≠ ⊤ from hc)]
  refine lintegral_mono_ae ?_
  filter_upwards [Auxiliary2965.ae_finite_clusters hb] with ω hω
  obtain ⟨F, hF⟩ := (hω 0).exists_finset_coe
  have hn : F.Nonempty := ⟨0, show (0 : Pt) ∈ (F : Set Pt) by rw [hF]; exact mem_cluster_self ..⟩
  have h0 : (F.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  rw [← hF, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _)]
  refine (apply_switch hs hF.symm test).trans ((mul_le_mul_right (he F hn) _).trans_eq ?_)
  rw [row_eq hgx t F hn]
  unfold gx
  ring

/-- Just the two exterior moment properties used in the contraction. -/
def Moments (L : ℕ) (β : ℝ≥0) : Prop :=
  ∀ F B : Block, Disjoint F B → ∀ m : ℕ+,
    (∀ v, offMoment L β (F ∪ B) m v ≤ offMoment L β F m v ∧ offMoment L β F m v < ⊤) ∧
    Summable (fun v => attachWeight L F v * momentDeletionIncrement L β F B m v)

def loss (L : ℕ) (β : ℝ≥0) (m : ℕ) : Test :=
  fun A F => finLift (fun A' => finLift (fun F' => ofReal (contactLoss L β m A' F')) F) A

variable {F B : Block}

theorem first (hg : 0 < gx L β) (hn : F.Nonempty) :
    (∑' v, attachWeight L F v * momentDeletionIncrement L β F B 1 v) =
      gx L β * F.card * contactLoss L β 1 F B := by
  have hc : 0 < (F.card : ℝ) := by exact_mod_cast hn.card_pos
  rw [contactLoss, Nat.sub_self, pow_zero, mul_one]
  unfold gx at hg ⊢
  rw [mul_div_cancel₀ _ (mul_pos hg hc).ne']
  rfl

private theorem inc_nn (hm : Moments L β) (hd : Disjoint F B) (m : ℕ+) (v : Pt) :
    0 ≤ momentDeletionIncrement L β F B m v :=
  sub_nonneg.mpr (ENNReal.toReal_mono ((hm F B hd m).1 v).2.ne ((hm F B hd m).1 v).1)

private theorem loss_nn (hg : 0 < gx L β) (hz : 0 < zetaReal L β)
    (hm : Moments L β) (hd : Disjoint F B) (m : ℕ+) :
    0 ≤ contactLoss L β m F B := by
  unfold contactLoss contactLossNum
  refine div_nonneg (tsum_nonneg fun v =>
    mul_nonneg (attachWeight_nonneg ..) (inc_nn hm hd m v)) ?_
  exact mul_nonneg (mul_nonneg hg.le (pow_nonneg hz.le _)) (Nat.cast_nonneg _)

private theorem moment_weight (hg : 0 < gx L β) (hz : 0 < zetaReal L β)
    (hm : Moments L β) (hd : Disjoint F B) (hn : F.Nonempty) (m : ℕ+) :
    weight L F (momentDeletionIncrement L β F B m) =
      ofReal (gx L β) * ofReal (zetaReal L β) ^ (m.val - 1) * F.card * loss L β m F B := by
  have hc : 0 < (F.card : ℝ) := by exact_mod_cast hn.card_pos
  have hx := ENNReal.ofReal_tsum_of_nonneg
    (fun v => mul_nonneg (attachWeight_nonneg L F v) (inc_nn hm hd m v)) (hm F B hd m).2
  simp only [ENNReal.ofReal_mul (attachWeight_nonneg ..)] at hx
  have he : (∑' v, attachWeight L F v * momentDeletionIncrement L β F B m v) =
      gx L β * zetaReal L β ^ (m.val - 1) * F.card * contactLoss L β m F B := by
    unfold contactLoss gx
    unfold gx at hg
    rw [mul_div_cancel₀ _ (mul_pos (mul_pos hg (pow_pos hz _)) hc).ne']
    rfl
  rw [weight, ← hx, he, loss, finLift_coe, finLift_coe,
    ENNReal.ofReal_mul (mul_pos (mul_pos hg (pow_pos hz _)) hc).le,
    ENNReal.ofReal_mul (mul_pos hg (pow_pos hz _)).le, ENNReal.ofReal_mul hg.le,
    ENNReal.ofReal_pow hz.le, ENNReal.ofReal_natCast]

private theorem weight_le {f g : Pt → ℝ} {a : ℝ≥0∞}
    (hf : ∀ v, ofReal (f v) ≤ a * ofReal (g v)) :
    weight L F f ≤ a * weight L F g := by
  rw [weight, weight, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun v => ?_
  exact (mul_le_mul_right (hf v) _).trans_eq (mul_left_comm ..)

private theorem weight_add (L : ℕ) (F : Block) (f g : Pt → ℝ) :
    weight L F (fun v => f v + g v) ≤ weight L F f + weight L F g := by
  unfold weight
  rw [← tsum_add]
  refine tsum_le_tsum fun v => ?_
  rw [← mul_add]
  exact mul_le_mul_right ENNReal.ofReal_add_le _

private theorem estimate_of (hg : 0 < gx L β) {d : ℝ≥0∞} (hd : d ≠ ⊤) (z : ℝ)
    (t : Test) (f g : Block → Side)
    (hf : ∀ F B v, 0 ≤ f F B v) (hg' : ∀ F B v, 0 ≤ g F B v)
    (h : ∀ F B : Block, F.Nonempty → B.Nonempty → Disjoint B F →
      weight L F (f F B) + weight L F (g F B) ≤
        d * ofReal (gx L β) * ofReal z * F.card * B.card * t F B) :
    Estimate L β d z (fun F b c =>
      ofReal (gx L β * F18.rootErrors L β F b c (f F) (g F))) t := by
  intro F hn
  simp only [ENNReal.ofReal_mul hg.le, ← Finset.mul_sum]
  have hc : d * ofReal (gx L β) * ofReal z * F.card ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hd ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top _)
  refine (mul_le_mul_right (contract L β F _ _ (hf F) (hg' F) _ hc t
    (fun B => h F B hn)) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hg.le]
  ring

def Z (L : ℕ) (β : ℝ≥0) (A : Set Pt) := ofReal (normalizedVolume L β A)

private theorem scale_Z (hz : 0 < zetaReal L β) (B : Block) :
    ofReal (zetaReal L β) * Z L β B = (B.card : ℝ≥0∞) := by
  rw [Z, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, ENNReal.ofReal_div_of_pos hz,
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hz).ne' ENNReal.ofReal_ne_top,
    ENNReal.ofReal_natCast]

def D₁ (L : ℕ) (β : ℝ≥0) := finLift fun B => ofReal |attachRate L β 1 B - 1|
def D₂ (L : ℕ) (β : ℝ≥0) := finLift fun B =>
  ofReal |attachRate L β 2 B - volumeBiasedReal L β (finLift (attachRate L β 2))|

def kt (L : ℕ) (β : ℝ≥0) : Test := fun F B =>
  (D₁ L β B + loss L β 1 B F) * loss L β 2 F B +
  2 * Z L β B * (D₁ L β B + loss L β 1 B F) * loss L β 1 F B +
  (D₂ L β B + loss L β 2 B F) * loss L β 1 F B

private theorem residual {a b : ℝ} (hb : 0 ≤ b) :
    ofReal |a - b| ≤ ofReal |a| + ofReal b := by
  have he : |a - b| ≤ |a| + b := by
    rw [sub_eq_add_neg]
    simpa only [abs_neg, abs_of_nonneg hb] using abs_add_le a (-b)
  exact (ENNReal.ofReal_le_ofReal he).trans ENNReal.ofReal_add_le

private theorem scalar_weight (hm : Moments L β) (hd : Disjoint F B) (m : ℕ+)
    (a r : ℝ) (ha : 0 ≤ a) {R : ℝ≥0∞} (hr : ofReal |r| ≤ R) :
    weight L F (fun v => |a * r * momentDeletionIncrement L β F B m v|) ≤
      ofReal a * R * weight L F (momentDeletionIncrement L β F B m) := by
  apply weight_le
  intro v
  rw [abs_mul, abs_mul, abs_of_nonneg (inc_nn hm hd m v), abs_of_nonneg ha,
    ENNReal.ofReal_mul (mul_nonneg ha (abs_nonneg _)), ENNReal.ofReal_mul ha]
  exact mul_le_mul_left (mul_le_mul_right hr _) _

private theorem k_arith (x z f b u r s p q : ℝ≥0∞) (hu : z * u = b) :
    b * r * (x * z * f * q) +
      (2 * b ^ 2 * r * (x * f * p) + z * b * s * (x * f * p)) =
      1 * x * z * f * b * (r * q + 2 * u * r * p + s * p) := by
  rw [show b ^ 2 = b * (z * u) by rw [hu, sq]]
  ring

theorem scalar (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < gx L β) (hz : 0 < zetaReal L β) (hm : Moments L β) :
    Estimate L β 1 (zetaReal L β) (fun F b c => ofReal (Auxiliary541.errK L β F b c)) (kt L β) := by
  let f := fun F B : Block => fun y =>
    |(B.card : ℝ) * contactResidual L β 1 B F * momentDeletionIncrement L β F B 2 y|
  let g := fun F B : Block => fun x =>
    |2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B F * momentDeletionIncrement L β F B 1 x| +
    |zetaReal L β * B.card * contactResidual L β 2 B F * momentDeletionIncrement L β F B 1 x|
  refine estimate_of hg ENNReal.one_ne_top _ _ f g (fun _ _ _ => abs_nonneg _)
    (fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
  intro F B hn _ hd
  have h1 : ofReal |contactResidual L β 1 B F| ≤ D₁ L β B + loss L β 1 B F := by
    rw [contactResidual, (marked_attachment_means hL hb).2.2, D₁, finLift_coe, loss,
      finLift_coe, finLift_coe]
    exact residual (loss_nn hg hz hm hd 1)
  have h2 : ofReal |contactResidual L β 2 B F| ≤ D₂ L β B + loss L β 2 B F := by
    rw [contactResidual, D₂, finLift_coe, loss, finLift_coe, finLift_coe]
    exact residual (loss_nn hg hz hm hd 2)
  have ha := scalar_weight hm hd.symm 2 B.card _ (Nat.cast_nonneg _) h1
  have hb' := scalar_weight hm hd.symm 1 (2 * (B.card : ℝ)^2) _ (by positivity) h1
  have hc := scalar_weight hm hd.symm 1 (zetaReal L β * B.card) _ (by positivity) h2
  refine (add_le_add ha ((weight_add L F _ _).trans (add_le_add hb' hc))).trans_eq ?_
  rw [moment_weight hg hz hm hd.symm hn 2, moment_weight hg hz hm hd.symm hn 1,
    ENNReal.ofReal_mul hz.le, ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num),
    ENNReal.ofReal_pow (Nat.cast_nonneg _)]
  norm_num only [PNat.val_ofNat, Nat.reduceSub, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
    pow_one, pow_zero, mul_one]
  exact k_arith _ _ _ _ _ _ _ _ _ (scale_Z hz B)

private theorem mark_even (hb : (β : ℝ≥0∞) < criticalIntensity L) (k : Vec) (A : Set Pt) :
    ‖markResidual L β (Auxiliary541.angle (-k)) A‖ = ‖markResidual L β (Auxiliary541.angle k) A‖ := by
  have hp : phi L β (Auxiliary543.freq (-k)) = phi L β (Auxiliary543.freq k) := by
    rw [← fourier_mark_norm hb, ← fourier_mark_norm hb]
    change volumeBiasedReal L β (fun C => ‖fourierMark (Auxiliary543.freq (-k)) C‖ ^ 2) =
      volumeBiasedReal L β (fun C => ‖fourierMark (Auxiliary543.freq k) C‖ ^ 2)
    simp only [Auxiliary543.mark_neg, Complex.norm_conj]
  have hr : markRayleigh L β (Auxiliary543.freq (-k)) = conj (markRayleigh L β (Auxiliary543.freq k)) := by
    simp only [markRayleigh, hp, volumeBiasedComplex, map_div₀, Complex.conj_ofReal,
      ← integral_conj, map_mul, Auxiliary543.mark_neg, Auxiliary543.operator_neg]
  change ‖markResidual L β (Auxiliary543.freq (-k)) A‖ = ‖markResidual L β (Auxiliary543.freq k) A‖
  rw [markResidual, hr, Auxiliary543.mark_neg, Auxiliary543.operator_neg, ← map_mul, ← map_sub,
    Complex.norm_conj]
  rfl

def ht (L : ℕ) (β : ℝ≥0) (k : Vec) : Test := fun F B =>
  (‖markResidual L β (Auxiliary541.angle k) B‖ₑ + loss L β 1 B F) * loss L β 1 F B

def PhaseBound (L : ℕ) (β : ℝ≥0) : Prop :=
  ∀ B F : Block, Disjoint B F → B.Nonempty → ∀ k : Vec,
    ‖(∑' x, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B F x (-k)) /
      (gx L β * B.card : ℝ)‖ ≤ contactLoss L β 1 B F

private theorem diff_bound (hb : (β : ℝ≥0∞) < criticalIntensity L) (hp : PhaseBound L β)
    (hd : Disjoint B F) (hn : B.Nonempty) (k : Vec) :
    ofReal ‖Auxiliary541.diffMark L β F B k‖ ≤
      ‖markResidual L β (Auxiliary541.angle k) B‖ₑ + loss L β 1 B F := by
  unfold Auxiliary541.diffMark
  rw [loss, finLift_coe, finLift_coe]
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le ..)).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [mark_even hb, ofReal_norm]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hp B F hd hn k))

private def wave (L : ℕ) (β : ℝ≥0) (k : Vec) (F : Block) : Side := fun B v =>
  ‖(B.card : ℂ) * Auxiliary541.diffMark L β F B k * phasedDeletionIncrement L β F B v k‖

private theorem wave_weight (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < gx L β)
    (hz : 0 < zetaReal L β) (hm : Moments L β) (hp : PhaseBound L β)
    (hn : F.Nonempty) (hB : B.Nonempty) (hd : Disjoint B F) (k : Vec) :
    weight L F (wave L β k F B) ≤ ofReal (gx L β) * F.card * B.card * ht L β k F B := by
  have h := diff_bound hb hp hd hB k
  have hw (v : Pt) : ofReal (wave L β k F B v) ≤
      (B.card : ℝ≥0∞) * (‖markResidual L β (Auxiliary541.angle k) B‖ₑ + loss L β 1 B F) *
        ofReal (momentDeletionIncrement L β F B 1 v) := by
    have hi := (Auxiliary542.increment L β F B v ((hm F B hd.symm 1).1 v)).1 k
    rw [wave, norm_mul, norm_mul, Complex.norm_natCast,
      ENNReal.ofReal_mul' (norm_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    exact mul_le_mul' (mul_le_mul_right h _) (ENNReal.ofReal_le_ofReal hi)
  refine (weight_le hw).trans_eq ?_
  rw [moment_weight hg hz hm hd.symm hn 1, ht]
  simp only [PNat.val_ofNat, Nat.sub_self, pow_zero, mul_one]
  ring

theorem fourier (hb : (β : ℝ≥0∞) < criticalIntensity L) (hg : 0 < gx L β)
    (hz : 0 < zetaReal L β) (hm : Moments L β) (hp : PhaseBound L β) (k : Vec) :
    Estimate L β 2 1 (fun F b c => ofReal (Auxiliary541.errH L β k F b c)) (ht L β k) := by
  refine estimate_of hg (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) _ _ (wave L β k) (wave L β (-k))
    (fun _ _ _ => norm_nonneg _) (fun _ _ _ => norm_nonneg _) ?_
  intro F B hn hB hd
  have a := wave_weight hb hg hz hm hp hn hB hd k
  have b := wave_weight hb hg hz hm hp hn hB hd (-k)
  have he : ht L β (-k) F B = ht L β k F B := by
    unfold ht
    rw [← ofReal_norm, ← ofReal_norm, mark_even hb]
  rw [he] at b
  refine (add_le_add a b).trans_eq ?_
  rw [ENNReal.ofReal_one]
  ring

private theorem row_mark (L : ℕ) (β : ℝ≥0) (t : Test) (F : Block) :
    row L β (fun A B => Z L β A * t A B) F = Z L β F * row L β t F := by
  unfold row
  rw [← lintegral_const_mul' _ _ (show Z L β F ≠ ⊤ from ENNReal.ofReal_ne_top)]
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun B => mul_left_comm ..

theorem marked (hz : 0 < zetaReal L β) {test : Block → Pt → Pt → ℝ} {t : Test}
    (he : Estimate L β 2 1 (fun F b c => ofReal (test F b c)) t) :
    Estimate L β 2 (zetaReal L β) (fun F b c => ofReal ((F.card : ℝ) * test F b c))
      (fun A B => Z L β A * t A B) := by
  intro F hn
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← Finset.mul_sum]
  refine (mul_le_mul_right (he F hn) _).trans_eq ?_
  rw [mul_one, row_mark, ENNReal.ofReal_mul (sq_nonneg _)]
  calc
    _ = 2 * ofReal (gx L β ^ 2) * (ofReal (zetaReal L β) * Z L β F) *
        F.card * row L β t F := by rw [scale_Z hz]; ring
    _ = _ := by ring

end
end Auxiliary1304
end Z6
