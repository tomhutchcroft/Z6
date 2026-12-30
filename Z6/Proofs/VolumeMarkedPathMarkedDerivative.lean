module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.PhasedOuterIntegrabilityAux
import all Z6.Proofs.PhasedOuterIntegrabilityAux
import all Z6.Proofs.PhasedOuterIntegrabilityAux2
import all Z6.Proofs.PhasedOuterDerivativeLimitAux
import all Z6.Proofs.PhasedOuterDerivativeLimit
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.PhasedDeficitPathInnerDerivative
public import Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Assembly.BoxTruncation
import Z6.Evolution.Generator
import Z6.Evolution.DeficitPositivityAux
public import Z6.Proofs.VolumeMarkedPathMarkedDerivativeAux
import all Z6.Proofs.DeletedMeanPhasedAttachmentVolume
import all Z6.Proofs.ExteriorDeficitByRootExposure
import all Z6.Evolution.FourierAttachmentFixedSetDerivativeAux
import all Z6.Proofs.ExactPositiveDeficitPathHierarchy
import Z6.Assembly.AttachmentNormalization
import Z6.Foundations.Rerooting

/-! # Derivative of the deficit path with a single volume mark -/
public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
namespace Z6
namespace Auxiliary890
noncomputable section
open Auxiliary545
open Auxiliary155 (tupleEvent shiftTuple siteWeight)
variable {L n : ℕ} {b t : ℝ≥0} [NeZero n]
private theorem mass_eq (L : ℕ) (b : ℝ≥0) (A : Tuple n) : pathMass L b A = m L b 0 A := by
  by_cases h : 0 ∈ A 0
  · simp [pathMass,Auxiliary878.occ_iff,h,m,siteWeight,div_eq_mul_inv];ring
  simp [pathMass,Auxiliary878.occ_iff,h,m,siteWeight]

private theorem sum_of_poly (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {C : ℝ} (hC : 0 ≤ C) (p : ℕ) (f : Tuple n → ℂ) (hf : Auxiliary878.Poly C p f) :
    HasSum (term L b 0 f) (rootBracketComplex L b (F16.pathSum L n f)) := by
  simpa only [term,mass_eq] using path_series hL hb hC p f hf

private theorem end_eq (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Tuple n) :
    H L b 0 A = (pathEndDeficit L b (A 0) (last A) (pathUnion A) 1 1 : ℂ) := by
  have he := reveal (n := n) hb 0 (fun U u v => (exterior_deficit_by_root_exposure_of_inputs
    (fun l a X x _ h => cluster_conditioning_indep l a X x h) L b hb U u v 1 0).2.2.2.2.2)
  rw [← he,endF,phasedPathEndDeficit,pathEndDeficit,Complex.ofReal_tsum]
  refine tsum_congr fun u => ?_
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun v => ?_
  obtain ⟨hs,hu⟩ := Auxiliary47.offDeficit_one_eq_tsum_vertex hb (pathUnion A) u v
  rw [show ((1 : ℕ+) : ℕ) = 1 from rfl,hu,hs.tsum_prod]
  simp [F16.latticePhase,Complex.ofReal_tsum]

private def mark (i : Fin n) (f : Tuple n → ℂ) (A : Tuple n) : ℂ := (A i).card * f A
private theorem poly_mark {C : ℝ} (hC : 0 ≤ C) (i : Fin n) {f : Tuple n → ℂ}
    (h : ∀ A, ‖f A‖ ≤ C * sz (A 0) * sz (last A)) : Auxiliary878.Poly C 3 (mark i f) := by
  intro Q A ha
  rw [mark,norm_mul,Complex.norm_natCast]
  have hq (j) : sz (A j) ≤ (Q.card : ℝ) := by exact_mod_cast Finset.card_le_card (ha j)
  refine (mul_le_mul_of_nonneg_left (h A) (Nat.cast_nonneg _)).trans ?_
  change sz (A i) * (C * sz (A 0) * sz (A (Fin.rev 0))) ≤ _
  have hn (j) : 0 ≤ sz (A j) := Nat.cast_nonneg _
  calc
    _ ≤ (Q.card : ℝ) * (C * Q.card * Q.card) := by gcongr <;> apply hq
    _ = _ := by ring
private theorem marked_sum (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin n) :
    HasSum (term L b 0 (mark i (H L b 0))) (markedPathDeficit L b n i : ℂ) := by
  have h := sum_of_poly hL hb (by positivity : 0 ≤ 2 * M L b 1 ^ 2) 3 (mark i (H L b 0))
    (poly_mark (by positivity) i (fun A => (Fb hL hb _ _ _ (vs _) (vs _)).trans_eq (by ring)))
  refine h.trans_eq ?_
  rw [markedPathDeficit,← cast_bracket]
  apply congrArg nhds; apply congrArg (rootBracketComplex L b); apply congrArg (F16.pathSum L n); funext A; simp [mark,end_eq hb,last]

private theorem V0 (X : Block) : V 0 X = X.card := by simp [V,fourierVolume,F16.latticePhase]
private theorem mean0 (hb : (b : ℝ≥0∞) < criticalIntensity L) (U : Block) (x : Site) :
    (∫ ω, finLift (V 0) (clusterOff U ω x) ∂percolationMeasure L b) =
      ((offMoment L b U 1 x).toReal : ℂ) := by
  have ht := om hb U x
  rw [← (Auxiliary543.site_mean ht 0).2.tsum_eq,Auxiliary47.offMoment_one_eq_tsum_twoPointOff]
  rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff] at ht
  rw [ENNReal.tsum_toReal_eq (fun y => ((le_tsum _ y).trans_lt ht).ne),Complex.ofReal_tsum]
  simp [F16.latticePhase]
private theorem T0 (hb : (b : ℝ≥0∞) < criticalIntensity L) (U X : Block) :
    T L b U X (V 0) = ((∑' y, attachWeight L X y * (offMoment L b U 1 y).toReal : ℝ) : ℂ) := by
  rw [tmean hb,tsum_eq_sum (s := Auxiliary47.attachCandidates L X) (fun y hy => by
    simp [Auxiliary47.attachWeight_zero_of_notMem L X y hy]), Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [mean0 hb,Complex.ofReal_mul]
private abbrev gx (L : ℕ) (b : ℝ≥0) := flowG L b * chiReal L b
private theorem retained (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (U X : Block) :
    T L b (U ∪ X) X (V 0) =
      ((gx L b * X.card * (1 + contactResidual L b 1 X U) : ℝ) : ℂ) := by
  obtain rfl|hn := X.eq_empty_or_nonempty
  · simp [T0 hb,attachWeight]
  have hp := Auxiliary243.flowG_pos hL hb
  have hc := chiReal_pos (L := L) (β := (b:ℝ)) (by simpa using hb)
  have hx : 0 < (X.card : ℝ) := by exact_mod_cast hn.card_pos
  have he : (attachMoment L b X 1).toReal =
      ∑' y, attachWeight L X y * (offMoment L b X 1 y).toReal := by
    rw [attachMoment,ENNReal.tsum_toReal_eq (fun y => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (om hb _ _).ne)]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (attachWeight_nonneg ..)]
    refine tsum_subtype_eq_of_support_subset (s := {x | x ∉ X})
      (f := fun y => attachWeight L X y * (offMoment L b X 1 y).toReal) ?_
    exact fun x hx h => hx (by simp [offMoment_of_mem L b h one_ne_zero])
  have hs (A) : Summable fun y => attachWeight L X y * (offMoment L b A 1 y).toReal :=
    summable_of_ne_finset_zero (s := Auxiliary47.attachCandidates L X) fun y hy => by
      simp [Auxiliary47.attachWeight_zero_of_notMem L X y hy]
  have hv : (volumeMoment L b 1).toReal = chiReal L b := by simp [volumeMoment_one,chiReal]
  rw [Finset.union_comm U X,T0 hb,contactResidual,(attachment_normalization hL hb).2.2.2.1,
    attachRate,he,hv,contactLoss,contactLossNum]
  simp only [mul_sub, Nat.sub_self,pow_zero,mul_one,gx]
  rw [(hs X).tsum_sub (hs _)]
  congr 1;field_simp;ring

private def res0 (L : ℕ) (b : ℝ≥0) (U : Block) (u v : Site) (ω : Bond → Bool) :=
  finLift (fun X => (X.card : ℝ) * contactResidual L b 1 X U *
    momentDeletionIncrement L b U X 1 v) (clusterOff U ω u)
private def residual (L : ℕ) (b : ℝ≥0) (A : Tuple n) :=
  let U := pathUnion A
  gx L b * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
    attachWeight L (A 0) u * attachWeight L (last A) v *
      ∫ ω, res0 L b U u v ω + res0 L b U v u ω ∂percolationMeasure L b
private def closing (L : ℕ) (b : ℝ≥0) (A : Tuple n) :=
  cyc L b (pathUnion A) (last A) (A 0) (V 0) (V 0)
private theorem rootI (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Block) (u v : Site) (ω : Bond → Bool) :
    I L b U 0 (remTest L b U (gx L b : ℂ) (V 0)) u v ω =
      (gx L b : ℂ) * (res0 L b U u v ω : ℂ) := by
  unfold I res0 finLift
  split
  · dsimp only
    rw [remTest,retained hL hb,V0,delEq hb,mean0 hb,mean0 hb,momentDeletionIncrement]
    push_cast; ring
  simp

private theorem split_inner (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Tuple n) :
    dH L b 0 A - ((closing L b A + (app L b 0 A + back L b 0 A)) +
      2 * (gx L b : ℂ) * H L b 0 A) = (residual L b A : ℂ) := by
  have he := separate hL hb 0 (gx L b : ℂ) A
  simp only [neg_zero] at he
  refine he.trans ?_
  let U := pathUnion A
  let c := (gx L b : ℂ)
  let z (u v : Site) := ((attachWeight L (A 0) u * attachWeight L (last A) v : ℝ) : ℂ) *
    ((∫ ω, res0 L b U u v ω + res0 L b U v u ω ∂percolationMeasure L b : ℝ) : ℂ)
  have hm := rem_b hL hb U c (vs 0)
  have hp := add_nonneg (mp L b 1) (norm_nonneg c)
  symm
  unfold residual
  rw [Complex.ofReal_mul]
  simp only [Complex.ofReal_tsum]
  simp_rw [Complex.ofReal_mul (attachWeight L (A 0) _ * _)]
  change c * (∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U}, z u v) = _
  rw [outside L U (A 0) (fun u => ∑' v : {x : Site // x ∉ U}, z u v) (fun x h => by simp [z,h]),
    expose hb U _ _ 0 hp hm,expose hb U _ _ 0 hp hm,Finset.sum_comm (s := sites L U (last A)),
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [outside L U (last A) (z u) (fun x h => by simp [z,h]),Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold z
  rw [mul_comm (attachWeight L (last A) v),← mul_add,← integral_add (intI hb U 0 hp hm u v)
    (intI hb U 0 hp hm v u),mul_left_comm c,← integral_complex_ofReal,← integral_const_mul]
  simp only [rootI hL hb,Complex.ofReal_add,mul_add,c]

private theorem snoc_mark (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (i : Fin n) {a : ℂ} (h : HasSum (term L b 0 (mark i.castSucc (H L b 0))) a) :
    HasSum (term L b 0 (mark i (back L b 0))) a := by
  refine (snocSum h).congr_fun fun A => ?_
  simp only [term,mark,back,T,Fin.snoc_castSucc,← tsum_mul_left]
  apply tsum_congr;intro X
  rw [H,union_snoc,Fin.snoc_apply_zero,flipF hL hb _ _ _ (vs _) (vs _)]
  simp only [last,Fin.rev_zero,Fin.snoc_last,neg_zero];ring
private theorem cons_mark (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (i : Fin n) :
    HasSum (term L b 0 (mark i (app L b 0))) (markedPathDeficit L b (n+1) i.succ : ℂ) := by
  have hs := Auxiliary545.reverse (f := mark i.succ (H L b 0))
    (fun z A => by simp only [mark,hshift,Auxiliary155.shiftTuple_apply,Finset.card_image_of_injective _ (add_left_injective z)])
    (marked_sum hL hb i.succ)
  have h := snoc_mark hL hb i.rev (a := (markedPathDeficit L b (n+1) i.succ : ℂ))
    (hs.congr_fun fun A => by
      simp only [term,Function.comp_apply,mark,Auxiliary545.flip hL hb,neg_zero]
      simp [revE,Fin.rev_succ])
  have he : ∀ z A, back L b 0 (shiftTuple z A : Tuple n) = back L b 0 A := by
    have aux (A : Tuple n) : back L b 0 A =
        T L b (pathUnion A) (last A) (fun X => H L b 0 (Fin.snoc A X : Tuple (n+1))) := by
      unfold back;congr 1;funext X;rw [H,union_snoc,Fin.snoc_apply_zero,flipF hL hb _ _ _ (vs _) (vs _)];simp [last]
    intro z A;rw [aux,aux]
    have hu : pathUnion (shiftTuple z A) = Auxiliary93.translate z (pathUnion A) := by
      rw [Auxiliary93.translate_apply,Auxiliary878.union_shift]
    rw [hu,show last (shiftTuple z A) = Auxiliary93.translate z (last A) by rw [last,last,Auxiliary155.shiftTuple_apply,Auxiliary93.translate_apply],tshift]
    congr 1;funext X
    have hv : (Fin.snoc (shiftTuple z A) (Auxiliary93.translate z X) : Tuple (n+1)) = shiftTuple z (Fin.snoc A X) := by
      funext j; cases j using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc,Auxiliary155.shiftTuple_apply,Auxiliary93.translate_apply]
    rw [hv,hshift]
  refine (Auxiliary545.reverse (fun z A => by simp only [mark,he,Auxiliary155.shiftTuple_apply,
    Finset.card_image_of_injective _ (add_left_injective z)]) h).congr_fun fun A => ?_
  have hu : pathUnion (revE n A) = pathUnion A := by
    ext; simp [pathUnion,revE];exact ⟨fun ⟨j,hj⟩ => ⟨_,hj⟩,fun ⟨j,hj⟩ => ⟨j.rev,by simpa⟩⟩
  simp only [term,Function.comp_apply,mark,app,back,hu];simp [last,revE]

open Auxiliary155 (markedWeight mass rotate)
private theorem cyc_mass (hb : (b : ℝ≥0∞) < criticalIntensity L) (a : Fin n → ℕ) :
    cycleSum L b n a = mass L b 0 (markedWeight L a) := by
  rw [Auxiliary155.mass_eq_rootBracket]
  refine lintegral_congr_ae ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
  let S := {A : Tuple n // (fun i => (A i : Set Site)) ∈ cycleTuples n ω (cluster ω 0)}
  let e : S → cycleTuples n ω (cluster ω 0) := fun A => ⟨fun i => (A.1 i : Set Site),A.2⟩
  have he : Function.Bijective e := by
    refine ⟨fun _ _ h => Subtype.ext (funext fun i => Finset.coe_inj.mp (congrFun (congrArg Subtype.val h) i)),?_⟩
    rintro ⟨A,hA⟩
    have hf (i) : (A i).Finite := by obtain ⟨x,hx⟩ := hA.1 i;rw [← hx]; exact hw x
    choose X hX using fun i => (hf i).exists_finset_coe
    exact ⟨⟨X,by rw [funext hX];exact hA⟩,Subtype.ext (funext hX)⟩
  rw [← (Equiv.ofBijective e he).tsum_eq]
  congr 1
  apply tsum_congr;intro A
  simp [Equiv.ofBijective_apply,e,markedWeight]

private def cycEnd (L : ℕ) (i : Fin n) (A : Tuple (n+2)) : ℂ :=
  (w L (last A) (A 0) : ℂ) * (A (Fin.last n).castSucc).card *
    (last A).card * (A i.castSucc.castSucc).card
private theorem rotate_marks (i : Fin n) :
    markVector [0,1,i.succ.succ] ∘ rotate ((0 : Fin n).succ.succ) =
      markVector [(Fin.last n).castSucc,Fin.last (n+1),i.castSucc.castSucc] := by
  let j := (0 : Fin n).succ.succ
  have h (x y : Fin (n+2)) (h : x.val + 2 = y.val ∨ x.val + 2 = n+2+y.val) : rotate j x = y := by
    apply Fin.ext
    rw [rotate,Equiv.coe_addRight,Fin.val_add]
    simp only [j,Fin.val_succ,Fin.val_zero]
    rcases h with h|h
    · rw [h,Nat.mod_eq_of_lt y.isLt]
    rw [h,Nat.add_mod_left,Nat.mod_eq_of_lt y.isLt]
  have h0 := h (Fin.last n).castSucc 0 (Or.inr (by simp))
  have h1 := h (Fin.last (n+1)) 1 (Or.inr (by simp))
  have hi := h i.castSucc.castSucc i.succ.succ (Or.inl (by simp))
  funext x
  change ([0,1,i.succ.succ] : List (Fin (n+2))).count (rotate j x) = _
  rw [← h0,← h1,← hi]
  simp [markVector,List.count_cons]

private theorem cyclic (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin n) :
    HasSum (term L b 0 (mark i (closing L b)))
      ((cycleSum L b (n+2) (markVector [0,1,i.succ.succ])).toReal : ℂ) := by
  let a := markVector [0,1,i.succ.succ]
  let j := (0 : Fin n).succ.succ
  have hc : Auxiliary878.Poly 1 4 (cycEnd L i) := by
    intro Q A hA
    simp only [cycEnd,norm_mul,Complex.norm_natCast,one_mul]
    have h (k) : ((A k).card : ℝ) ≤ Q.card := by exact_mod_cast Finset.card_le_card (hA k)
    have hw := (wl hL (last A) (A 0)).trans (h _)
    calc
      _ ≤ (Q.card : ℝ) * Q.card * Q.card * Q.card := by unfold last at *;gcongr <;> exact hA _
      _ = _ := by ring
  have hs := sum_of_poly hL hb zero_le_one 4 _ hc
  have hm : mass L b 0 (markedWeight L a) = mass L b 0 (markedWeight L (a ∘ rotate j)) :=
    Auxiliary155.mass_rotate L b j _ _ (fun z A => Auxiliary155.markedWeight_shift L a A z)
      (Auxiliary155.markedWeight_rotate j L a)
  rw [cyc_mass hb,hm,rotate_marks]
  let d := markVector [(Fin.last n).castSucc,Fin.last (n+1),i.castSucc.castSucc]
  have hfin (A : Tuple (n+2)) :
      percolationMeasure L b (tupleEvent A) * (siteWeight (A 0) 0 * markedWeight L d A) ≠ ⊤ := by
    have hw : cycleWeight L (fun k => (A k : Set Site)) ≠ ⊤ :=
      ENNReal.prod_ne_top fun k _ => ((Auxiliary243.mergeRate_le_card hL _ _).trans_lt (by finiteness)).ne
    have hr : siteWeight (A 0) 0 ≠ ⊤ := by
      unfold siteWeight;split
      · next h => simp [Finset.nonempty_iff_ne_empty.mp ⟨_,h⟩]
      simp
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.mul_ne_top hr
      (ENNReal.mul_ne_top hw (ENNReal.prod_ne_top fun k _ => ENNReal.pow_ne_top (by finiteness))))
  have hsum : HasSum (term L b 0 (cycEnd L i)) ((mass L b 0 (markedWeight L d)).toReal : ℂ) := by
    refine hs.summable.hasSum_iff.mpr ?_
    rw [mass,ENNReal.tsum_toReal_eq hfin,Complex.ofReal_tsum]
    refine tsum_congr fun A => ?_
    have hp : (∏ k, ((A k).card : ℝ) ^ d k) =
        (A (Fin.last n).castSucc).card * ((last A).card : ℝ) * (A i.castSucc.castSucc).card := by
      have hd k : d k = (if (Fin.last n).castSucc = k then 1 else 0) +
          (if Fin.last (n+1) = k then 1 else 0) + (if i.castSucc.castSucc = k then 1 else 0) := by
        simp [d,markVector,List.count_cons];split_ifs <;> rfl
      simp only [hd,pow_add,Finset.prod_mul_distrib]
      simp [pow_ite,last]
    simp only [term,m,measureReal_def,ENNReal.toReal_mul,Auxiliary155.markedWeight_toReal,hp]
    rw [cycleWeight,← Finset.prod_erase_mul _ _ (Finset.mem_univ (Fin.rev (0 : Fin (n+2)))),
      pathWeight,Fin.rev_zero,finRotate_last,ENNReal.toReal_mul]
    simp only [cycEnd,w,last,Fin.rev_zero,Complex.ofReal_mul,Complex.ofReal_natCast];ring
  refine (snocSum (snocSum hsum)).congr_fun fun A => ?_
  simp only [term,mark,closing,cyc,T,cycEnd,union_snoc,V0,last,Fin.rev_zero,Fin.snoc_last,
    Fin.snoc_castSucc,Fin.snoc_apply_zero,← tsum_mul_left]
  apply tsum_congr;intro X;apply tsum_congr;intro Y
  simp only [q,Complex.ofReal_mul,ws L X Y,ws L Y (A 0)];ring

section
open Auxiliary78.Domain
open Auxiliary877 (good window windowBond windowPartition finiteTuples)
open Auxiliary878 (part row entry)
-- The good window is chosen at the dominating intensity, even for varying tests.
/-- Vary the outer law and a polynomially dominated tuple test simultaneously. -/
theorem vary_path {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {v : ι → ℝ≥0}
    (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t)
    (hv : Tendsto v l (𝓝 b)) (hvt : ∀ᶠ i in l, v i ≤ t)
    {f : ι → Tuple n → ℂ} {g : Tuple n → ℂ} {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    (hf : ∀ᶠ i in l, ∀ Q : Block, ∀ A, (∀ j, A j ⊆ Q) → ‖f i A‖ ≤ C * (Q.card : ℝ)^p)
    (he : ∀ A, Tendsto (fun i => f i A) l (𝓝 (g A))) :
    Tendsto (fun i => rootBracketComplex L (v i) (F16.pathSum L n (f i))) l
      (𝓝 (rootBracketComplex L b (F16.pathSum L n g))) := by
  have hm (a : ℝ≥0) (F : Tuple n → ℂ) : Measurable (row L F ∘ thresholds L a) :=
    (Auxiliary878.row_meas L (f := fun _ => F) (fun _ => measurable_const)).comp (thresholds_law L a).measurable
  have eq (a : ℝ≥0) (F : Tuple n → ℂ) : rootBracketComplex L a (F16.pathSum L n F) =
      ∫ u, row L F (thresholds L a u) ∂clockLaw := by
    simp_rw [Auxiliary878.row_eq]
    rw [rootBracketComplex,← (thresholds_law L a).map_eq,integral_map (thresholds_law L a).measurable.aemeasurable
      (Auxiliary877.measurable_path_row L F).aestronglyMeasurable]
  simp_rw [eq]
  obtain ⟨B,hB,hbound⟩ := Auxiliary878.envelope hL ht n (n+n+p) hC
  have hgood := (thresholds_law L t).quasiMeasurePreserving.ae hbound
  refine tendsto_integral_filter_of_dominated_convergence (B ∘ thresholds L t)
    (.of_forall fun i => (hm _ _).aestronglyMeasurable) ?_
    ((thresholds_law L t).integrable_comp_of_integrable hB) ?_
  · filter_upwards [hf,hvt] with i hi hi'
    filter_upwards [hgood] with u ⟨r,hr,hu⟩
    exact (Auxiliary878.bound_row hL hC hr (thresholds_mono L hi' u) hi).trans hu
  filter_upwards [hgood,clocks_ne L b] with u ⟨r,hr,_⟩ hu
  let D := window L n r
  let e := windowBond (D := D) (Equiv.refl _)
  have hp : ∀ᶠ i in l, part D (thresholds L (v i) u) = part D (thresholds L b u) := by
    filter_upwards [eventually_all.mpr (fun j => threshold_stable hv L (hu (e j)))] with i hi
    have h : thresholds L (v i) u ∘ e = thresholds L b u ∘ e := funext hi
    unfold part windowPartition; rw [h]
  let S := finiteTuples n (part D (thresholds L b u))
  have hrw (a : ℝ≥0) (ha : a ≤ t) (F : Tuple n → ℂ)
      (h : part D (thresholds L a u) = part D (thresholds L b u)) :
      row L F (thresholds L a u) = ∑ A ∈ S, if 0 ∈ A 0 then entry L F A else 0 := by
    rw [← Auxiliary878.row_local hr (thresholds_mono L ha u) (Finset.Subset.refl D)
      (fun _ _ => F) (by intros;rfl),← Auxiliary878.weighted_zero,Auxiliary878.weighted,h]
  rw [hrw b hbt g rfl]
  refine Tendsto.congr' (f₁ := fun i => ∑ A ∈ S, if 0 ∈ A 0 then entry L (f i) A else 0)
    (by filter_upwards [hp,hvt] with i hi hi' using (hrw _ hi' _ hi).symm) ?_
  refine tendsto_finsetSum _ fun A _ => ?_
  by_cases ha : 0 ∈ A 0
  · simp only [ha,ite_true,entry]
    exact ((he A).const_smul _).div_const _
  simp [ha]; exact tendsto_const_nhds
end

/-- Differentiate the inner weight on the diagonal by controlling its difference
quotients under the moving outer law. -/
theorem diagonal (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hbt : b < t)
    (f : ℝ → Tuple n → ℝ) (df : ℝ → Tuple n → ℂ)
    (hd : ∀ x ∈ Icc (0 : ℝ) t, ∀ A, HasDerivWithinAt (fun y => (f y A : ℂ)) (df x A) (Ici 0) x)
    (hf : ∀ x ∈ Icc (0 : ℝ) t, ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ Q : Block, ∀ A,
      (∀ j, A j ⊆ Q) → |f x A| ≤ C * (Q.card : ℝ)^p)
    {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    (hb : ∀ x ∈ Icc (0 : ℝ) t, ∀ Q : Block, ∀ A,
      (∀ j, A j ⊆ Q) → ‖df x A‖ ≤ C * (Q.card : ℝ)^p) :
    HasDerivWithinAt (fun x : ℝ => rootBracketReal L x.toNNReal (F16.pathSum L n (f x)) -
      rootBracketReal L x.toNNReal (F16.pathSum L n (f b)))
      (rootBracketComplex L b (F16.pathSum L n (df b))).re (Ici 0) b := by
  let S := Icc (0 : ℝ) (t : ℝ)
  let l := 𝓝[S \ {(b : ℝ)}] (b : ℝ)
  have hbt' : (b : ℝ) < t := hbt
  have hx : (b : ℝ) ∈ S := ⟨b.coe_nonneg,hbt'.le⟩
  have hv : Tendsto Real.toNNReal l (𝓝 b) := by
    simpa using (continuous_real_toNNReal.tendsto (b : ℝ)).mono_left
      (show l ≤ 𝓝 (b : ℝ) from nhdsWithin_le_nhds)
  let q (x : ℝ) (A : Tuple n) := slope (fun y => (f y A : ℂ)) (b : ℝ) x
  have hq (x : ℝ) (h : x ∈ S \ {(b : ℝ)}) (Q : Block) (A : Tuple n) (ha : ∀ j, A j ⊆ Q) :
      ‖q x A‖ ≤ C * (Q.card : ℝ)^p := by
    have hh := (convex_Icc (0 : ℝ) (t : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hd y hy A).mono Icc_subset_Ici_self) (fun y hy => hb y hy Q A ha) hx h.1
    unfold q
    rw [slope,vsub_eq_sub,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h.2))]
    exact hh.trans_eq (mul_comm ..)
  have lim := vary_path hL ht hbt.le hv ((hv.eventually (gt_mem_nhds hbt)).mono fun _ h => h.le)
    (f := q) (g := df b) hC p (by filter_upwards [self_mem_nhdsWithin] with x hx' using hq x hx')
    (fun A => hasDerivWithinAt_iff_tendsto_slope.mp ((hd b hx A).mono Icc_subset_Ici_self))
  apply HasDerivWithinAt.mono_of_mem_nhdsWithin (t := S) _ (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hbt')))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine ((Complex.continuous_re.tendsto _).comp lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx'
  have hxt : x.toNNReal ≤ t := by simpa using Real.toNNReal_le_toNNReal hx'.1.2
  have hs (y : ℝ) (hy : y ∈ S) : HasSum (term L x.toNNReal 0 (fun A => (f y A : ℂ)))
      (rootBracketReal L x.toNNReal (F16.pathSum L n (f y)) : ℂ) := by
    obtain ⟨D,hD,k,hk⟩ := hf y hy
    rw [← cast_bracket]
    exact sum_of_poly hL (subcrit hxt ht) hD k _ (fun Q A ha => by simpa using hk Q A ha)
  have h := sum_of_poly hL (subcrit hxt ht) hC p (q x) (hq x hx')
  have he := h.unique ((((hs x hx'.1).sub (hs b hx)).const_smul ((x - (b:ℝ))⁻¹)).congr_fun (g := term L x.toNNReal 0 (q x))
    (fun A => by simp only [term,q,slope,vsub_eq_sub,Complex.real_smul]; ring))
  simp only [Function.comp_apply,he,slope,vsub_eq_sub,Complex.smul_re,Complex.sub_re,Complex.ofReal_re,sub_self,sub_zero]

private theorem column (U : Block) (w : Set Site → ℝ) (hw : ∀ Y, 0 ≤ w Y)
    (hs : ∀ ω, Summable (fun Y : clustersOff U ω => w Y))
    (hi : Integrable (fun ω => ∑' Y : clustersOff U ω, w Y) (percolationMeasure L b))
    {C : ℝ} (hC : 0 ≤ C) {f : Block → ℝ} (hf : ∀ Y, |f Y| ≤ C) :
    (∀ ω, Summable (fun Y : clustersOff U ω => w Y * finLift f Y)) ∧
    Integrable (fun ω => ∑' Y : clustersOff U ω, w Y * finLift f Y) (percolationMeasure L b) := by
  have h (ω) (Y : clustersOff U ω) : ‖w Y * finLift f Y‖ ≤ w Y * C := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw _)]
    apply mul_le_mul_of_nonneg_left _ (hw _)
    unfold finLift;split
    · exact hf _
    simpa using hC
  have ht ω := ((hs ω).mul_right C).of_norm_bounded (h ω)
  refine ⟨ht,(hi.mul_const C).mono' ?_ (ae_of_all _ fun ω => ?_)⟩
  · have hm := Auxiliary45.measurable_tsum_clustersOff_complex U
      (fun Y => ((w Y * finLift f Y : ℝ) : ℂ)) (fun B hB => by simp [finLift,hB])
    have hr := Complex.measurable_re.comp hm
    simp only [← Complex.ofReal_tsum,Function.comp_def,Complex.ofReal_re] at hr
    exact hr.aestronglyMeasurable
  exact (norm_tsum_le_tsum_norm (ht ω).norm).trans
    (((ht ω).norm.tsum_le_tsum (h ω) ((hs ω).mul_right C)).trans_eq tsum_mul_right)

private theorem marked_column (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (X S : Block) :
    let U := X ∪ S
    let w (Y : Set Site) := (mergeRate L X Y).toReal * (Y.encard : ℝ≥0∞).toReal
    let F (ω) := ∑' Y : clustersOff U ω, w Y
    (∀ ω, Summable fun Y : clustersOff U ω => w Y) ∧ Integrable F (percolationMeasure L b) ∧
      (∫ ω, F ω ∂percolationMeasure L b) = gx L b * X.card * (1 + contactResidual L b 1 X S) := by
  intro U w F
  have hv (Y : Set Site) : finLift (fourierVolume 0) Y = (((Y.encard : ℝ≥0∞).toReal) : ℂ) := by
    unfold finLift;split
    · next h => rw [h.encard_eq_coe_toFinset_card]; simp [fourierVolume,F16.latticePhase]
    · next h => simp [Set.encard_eq_top_iff.mpr h]
  have ha := Auxiliary543.attachment_mean X U 0 (om hb U)
  dsimp only at ha
  rw [← tmean hb,show U = S ∪ X from Finset.union_comm ..,show T L b (S ∪ X) X (fourierVolume 0) = _ from retained hL hb S X] at ha
  rw [Finset.union_comm S X] at ha
  have hs ω := Complex.reCLM.summable ((Auxiliary543.partition L X U 0 ω).1)
  refine ⟨fun ω => ?_,?_,?_⟩
  · simpa only [hv,← Complex.ofReal_mul,Complex.reCLM_apply,Complex.ofReal_re,w] using hs ω
  · have hi := Complex.reCLM.integrable_comp ha.1
    simpa only [hv,← Complex.ofReal_mul,← Complex.ofReal_tsum,Complex.reCLM_apply,
      Complex.ofReal_re,Function.comp_def,U,F,w] using hi
  · apply Complex.ofReal_injective
    simpa only [hv,← Complex.ofReal_mul,← Complex.ofReal_tsum,integral_complex_ofReal,F,w,U] using ha.2

private def fr (L : ℕ) (b : ℝ≥0) (A : Tuple n) (U : Block) :=
  pathEndDeficit L b (A 0) (last A) U 1 1
private def wt (L : ℕ) (A : Tuple n) (i : Option (Fin n)) (Y : Set Site) :=
  match i with
  | none => (mergeRate L (pathUnion A) Y).toReal
  | some j => (mergeRate L (A j) Y).toReal * (Y.encard : ℝ≥0∞).toReal
private def changeDom (L : ℕ) (b : ℝ≥0) (A : Tuple n) (i : Option (Fin n)) :=
  let U := pathUnion A
  ∫ ω, ∑' Y : clustersOff U ω, wt L A i Y *
    finLift (fun B => fr L b A (U ∪ B) - fr L b A U) Y ∂percolationMeasure L b
private def changeMark (L : ℕ) (b : ℝ≥0) (i : Fin n) (A : Tuple n) :=
  gx L b * (A i).card * contactResidual L b 1 (A i) (otherClustersUnion A i) * fr L b A (pathUnion A)
private def growth (L : ℕ) (b : ℝ≥0) (i : Fin n) (A : Tuple n) :=
  let U := pathUnion A
  ∫ ω, ∑' Y : clustersOff U ω, (wt L A none Y *
    finLift (fun B => (A i).card * (fr L b A (U ∪ B) - fr L b A U)) Y +
    wt L A (some i) Y * finLift (fun B => fr L b A (U ∪ B)) Y) ∂percolationMeasure L b

private theorem same_side (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin n) (A : Tuple n) :
    growth L b i A = (A i).card * changeDom L b A none +
      gx L b * ((A i).card * fr L b A (pathUnion A)) +
      changeMark L b i A + changeDom L b A (some i) := by
  let U := pathUnion A
  let F := fr L b A
  let f (B) := F (U ∪ B) - F U
  have hu : A i ∪ otherClustersUnion A i = U := by
    ext x
    simp only [U,otherClustersUnion,pathUnion,Finset.mem_union,Finset.mem_biUnion,
      Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => h.elim (fun hx => ⟨i,hx⟩) (fun ⟨j,_,hj⟩ => ⟨j,hj⟩),
      fun ⟨j,hj⟩ => if h : j = i then Or.inl (h ▸ hj) else Or.inr ⟨j,h,hj⟩⟩
  have hm := marked_column hL hb (A i) (otherClustersUnion A i)
  dsimp only at hm
  rw [hu] at hm
  have he (D) := deficit_bound hL hb 1 (A 0) (last A) D
  let C := sz (A 0) * (sz (last A) * (M L b 1 * M L b 1))
  have hc : 0 ≤ C+C := by unfold C sz M; positivity
  have hf B : |f B| ≤ C+C := (abs_sub _ _).trans (add_le_add (he _) (he _))
  have hr := Auxiliary877.off_rate_sum_toReal hL U
  have hi : Integrable (fun ω => ∑' Y : clustersOff U ω, wt L A none Y) (percolationMeasure L b) := by
    have he (ω) : (∑' Y : clustersOff U ω, wt L A none Y) =
        (∑' x : {x : Site // x ∉ U}, ENNReal.ofReal (attachWeight L U x)).toReal := by
      change (∑' Y : clustersOff U ω, (mergeRate L U Y).toReal) = _
      rw [← ENNReal.tsum_toReal_eq (fun Y : clustersOff U ω => ((Auxiliary243.mergeRate_le_card hL U Y).trans_lt (by finiteness)).ne)]
      simp_rw [Auxiliary49.mergeRate_finite_left]
      rw [Auxiliary49.tsum_clustersOff_vertices U ω (fun _ x => ENNReal.ofReal (attachWeight L U x))]
    simp_rw [he]; exact integrable_const _
  have h₀ := column U (wt L A none) (fun _ => ENNReal.toReal_nonneg) (fun ω => (hr ω).1) hi hc hf
  have h₁ := column U (wt L A (some i)) (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    hm.1 hm.2.1 hc hf
  have hmid : gx L b * ((A i).card * F U) + changeMark L b i A =
      (∫ ω, ∑' Y : clustersOff U ω, wt L A (some i) Y ∂percolationMeasure L b) * F U := by
    simp only [wt,hm.2.2,changeMark,F,U];ring
  change _ = (A i).card * changeDom L b A none + gx L b * ((A i).card * F U) + _ + _
  rw [add_assoc (_ * changeDom ..),hmid,← integral_mul_const]
  unfold changeDom
  dsimp only
  erw [← integral_const_mul,← integral_add (h₀.2.const_mul (A i).card) (hm.2.1.mul_const (F U)),
    ← integral_add ((h₀.2.const_mul (A i).card).add (hm.2.1.mul_const (F U))) h₁.2]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply]
  erw [← tsum_mul_left,← tsum_mul_right,← ((h₀.1 ω).mul_left _).tsum_add ((hm.1 ω).mul_right _),
    ← (((h₀.1 ω).mul_left _).add ((hm.1 ω).mul_right _)).tsum_add (h₁.1 ω)]
  refine tsum_congr fun Y => ?_
  unfold finLift;split
  · simp only [wt,f,F,U];ring
  next h => simp [wt,Set.encard_eq_top_iff.mpr h]

private def marked (L : ℕ) (b : ℝ≥0) (i : Fin n) (A : Tuple n) :=
  (A i).card * fr L b A (pathUnion A)
private def frozen (L : ℕ) (b : ℝ≥0) (i : Fin n) (x : ℝ) :=
  rootBracketReal L x.toNNReal (F16.pathSum L n (marked L b i))
private theorem diag_marked (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin n) :
    ∃ y : ℂ, HasSum (term L b 0 (mark i (dH L b 0))) y ∧
    HasDerivWithinAt (fun x : ℝ => markedPathDeficit L x.toNNReal n i - frozen L b i x)
      y.re (Ici 0) b := by
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hbt' := ENNReal.coe_lt_coe.mp hbt
  let f (x : ℝ) := marked L x.toNNReal i
  let df (x : ℝ) := mark i (dH L x.toNNReal 0)
  let C := (12 * M L t 1 + 1) * M L t 1 * M L t 2
  have hc : 0 ≤ C := by unfold C M;positivity
  have le (x : ℝ) (hx : x ∈ Icc (0 : ℝ) t) : x.toNNReal ≤ t := by
    simpa using Real.toNNReal_le_toNNReal hx.2
  have hd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) t) (A : Tuple n) :
      HasDerivWithinAt (fun y => (f y A : ℂ)) (df x A) (Ici 0) x := by
    have h := (deriveF hL (subcrit (le x hx) ht) (pathUnion A) (A 0) (last A)
      (vs (-0)) (vs 0)).const_mul ((A i).card : ℂ)
    rw [Real.coe_toNNReal x hx.1] at h
    have he (y : ℝ) (hy : y.toNNReal ≤ t) : (f y A : ℂ) = (A i).card * H L y.toNNReal 0 A := by
      rw [end_eq (subcrit hy ht)]
      simp [f,marked,fr]
    refine h.congr_of_eventuallyEq ?_ (he x (le x hx))
    obtain ⟨s,hts,hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
    have hxs : x.toNNReal < s := (le x hx).trans_lt (ENNReal.coe_lt_coe.mp hts)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((continuous_real_toNNReal.tendsto x).eventually
      (gt_mem_nhds hxs))] with y hy
    change (f y A : ℂ) = (A i).card * H L y.toNNReal 0 A
    rw [end_eq (subcrit hy.le hs)]
    simp [f,marked,fr]
  have hf (x : ℝ) (hx : x ∈ Icc (0 : ℝ) t) :
      ∃ D : ℝ, 0 ≤ D ∧ ∃ p : ℕ, ∀ Q : Block, ∀ A, (∀ j, A j ⊆ Q) → |f x A| ≤ D * (Q.card : ℝ)^p := by
    have hx' := subcrit (le x hx) ht
    refine ⟨2 * M L x.toNNReal 1 ^ 2,by positivity,3,fun Q A ha => ?_⟩
    have h := poly_mark (by positivity : 0 ≤ 2 * M L x.toNNReal 1 ^ 2) i (f := H L x.toNNReal 0)
      (fun B => (Fb hL hx' _ _ _ (vs _) (vs _)).trans_eq (by ring)) Q A ha
    simpa [mark,end_eq hx',f,marked,fr] using h
  have hdf (x : ℝ) (hx : x ∈ Icc (0 : ℝ) t) : Auxiliary878.Poly C 3 (df x) :=
    poly_mark hc i (fun _ => dF_b hL ht (le x hx) _ _ _ (vs _) (vs _))
  have hv := diagonal hL ht hbt' f df hd hf hc 3 hdf
  have hp := hdf b ⟨b.coe_nonneg,hbt'.le⟩
  unfold f df at hv
  unfold df at hp
  rw [Real.toNNReal_coe] at hp
  refine ⟨_,sum_of_poly hL hb hc 3 _ hp,?_⟩
  simp only [Real.toNNReal_coe] at hv
  exact hv

private theorem marked_real (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin n) :
    HasSum (fun A => pathMass L b A * marked L b i A) (markedPathDeficit L b n i) := by
  have h := Complex.reCLM.hasSum (marked_sum hL hb i)
  simpa [term,mark,end_eq hb,marked,fr,mass_eq] using h

private theorem residual_sum (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (i : Fin n) {y : ℂ} (h : HasSum (term L b 0 (mark i (dH L b 0))) y) :
    HasSum (fun A => pathMass L b A * ((A i).card * residual L b A))
      (y.re - (((cycleSum L b (n+2) (markVector [0,1,i.succ.succ])).toReal +
      (markedPathDeficit L b (n+1) i.succ + markedPathDeficit L b (n+1) i.castSucc)) +
      2 * gx L b * markedPathDeficit L b n i)) := by
  have hp := (cyclic hL hb i).add ((cons_mark hL hb i).add (snoc_mark hL hb i (marked_sum hL hb i.castSucc)))
  have hh := h.sub (hp.add ((marked_sum hL hb i).mul_left (2 * (gx L b : ℂ))))
  have hr := hh.congr_fun (g := term L b 0 (mark i fun A => (residual L b A : ℂ))) (by
    intro A
    simp only [term,mark,← split_inner hL hb]; ring)
  simpa [term,mark,mass_eq] using Complex.reCLM.hasSum hr

private def remainder (L : ℕ) (b : ℝ≥0) (i : Fin n) (A : Tuple n) :=
  (A i).card * (residual L b A - Auxiliary878.chords L A * fr L b A (pathUnion A) +
    changeDom L b A none) + changeMark L b i A + changeDom L b A (some i)

private theorem bracket_of_sum {f : Tuple n → ℝ} {a : ℝ}
    (h : HasSum (fun A => pathMass L b A * f A) a) :
    rootBracketReal L b (F16.pathSum L n f) = a := by
  have hs : HasSum (term L b 0 (fun A => (f A : ℂ))) (a : ℂ) := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_mul,mass_eq,term] using Complex.ofRealCLM.hasSum h
  have he := (Auxiliary545.bracket hs.summable).2.unique hs
  rwa [cast_bracket,Complex.ofReal_inj] at he

private theorem finish (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (i : Fin n) :
    HasDerivWithinAt (fun x : ℝ => markedPathDeficit L x.toNNReal n i)
      (3 * gx L b * markedPathDeficit L b n i +
        ((i.val : ℝ) + 2) * markedPathDeficit L b (n + 1) i.succ +
        ((n : ℝ) - i.val + 1) * markedPathDeficit L b (n + 1) i.castSucc +
        (cycleSum L b (n+2) (markVector [0,1,i.succ.succ])).toReal +
        rootBracketReal L b (F16.pathSum L n (remainder L b i))) (Ici 0) b := by
  have ho := outer hL hb 1 i 0 1
  simp only [zero_add,one_mul,mul_zero] at ho
  obtain ⟨a,c,e,ha,hc,he,ho⟩ := ho
  have hadd := ((marked_real hL hb i.succ).mul_left ((i.val : ℝ) + 1)).add
    ((marked_real hL hb i.castSucc).mul_left ((n : ℝ) - i.val))
  have hval := ha.unique (hadd.congr_fun (by intro A; simp only [marked,fr,last];ring))
  obtain ⟨y,hy,hd⟩ := diag_marked hL hb i
  have hr := residual_sum hL hb i hy
  have hch : HasSum (fun A => pathMass L b A * (marked L b i A * Auxiliary878.chords L A)) c := hc
  have hg : HasSum (fun A => pathMass L b A * growth L b i A) e := he
  have herr := ((hr.sub hch).add hg).sub ((marked_real hL hb i).mul_left (gx L b))
  have hbr := bracket_of_sum (f := remainder L b i) (herr.congr_fun (by
    intro A
    simp only [remainder,same_side hL hb,marked]
    ring))
  have houter : HasDerivWithinAt (frozen L b i) (a - c + e) (Ici 0) b := ho
  have h := hd.add houter
  simp only [Pi.add_def,sub_add_cancel] at h
  apply h.congr_deriv
  rw [hval,hbr];ring

end
end Auxiliary890

set_option linter.unusedVariables false in
theorem volume_marked_deficit_path_derivatives_c1_3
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
    (∀ i : Fin n, HasDerivWithinAt (fun b : ℝ => markedPathDeficit L b.toNNReal n i)
        (3 * gx * markedPathDeficit L β n i +
          ((i.val : ℝ) + 2) * markedPathDeficit L β (n + 1) i.succ +
          ((n : ℝ) - i.val + 1) * markedPathDeficit L β (n + 1) i.castSucc +
          (Cthree i.succ.succ).toReal + br (EA i)) (Ici 0) (β : ℝ)) := by
  intro Site Space μ gx chordRates ζ Fr res₁ res₂ endSum dm rmk EA EK branch br integ Cthree i
  exact Auxiliary890.finish hL hβ i

end Z6
