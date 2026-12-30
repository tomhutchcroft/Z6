module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import all Z6.Proofs.StoppedClockVolumeSourceSeedMarkProfileAux
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvatureAux
import all Z6.Proofs.StoppedSpatialClockSourceFiniteCutCurvature
import all Z6.Proofs.ClockOrderedContactSwitching
import all Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import all Z6.Proofs.ClockPairBridgePolynomialCycleCoefficients
import all Z6.Proofs.ClockPairBridgePolynomialCycleCoefficientsAux
import all Z6.Proofs.ClockGeometricFiniteCut
import all Z6.Proofs.StoppedClockScalarSourcesProfile
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ClockRadialProfilePushforwardIntegral

/-! # The volume mark in the seed of the stopped clock -/

public section

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

section Helpers

open Filter Set
open scoped Pointwise BigOperators
open Auxiliary684
namespace Auxiliary2317
noncomputable section
variable {L d i j q : ℕ} {β : ℝ≥0} {n z ε : ℝ} {a b : Bool}
private lemma linear (L : ℕ) (β : ℝ≥0) (F G H : ℕ → ℕ → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (h : ∀ u v, F u v = G u v + c * H u v) : src2 L β F = src2 L β G + c * src2 L β H := by
  have hm (u v : Site) : Measurable (loadAt u v G) := by
    have he (ω) : loadAt u v G ω = ∑' x, (cluster ω u).indicator
        (fun x => G (left ω u v x) (pivotalDist ω u v - left ω u v x)) x :=
        tsum_subtype (cluster ω u) (fun x => G (left ω u v x) (pivotalDist ω u v - left ω u v x))
    change Measurable (fun ω => loadAt u v G ω)
    simp_rw [he]
    refine Measurable.tsum fun x => ?_
    have hl : Measurable (fun ω => left ω u v x) := by
      refine measurable_ncard.comp (Measurable.of_mem fun e => measurableSet_setOfPred.mp ?_)
      exact (Auxiliary652.measurable_pivotal u v e).inter ((Auxiliary652.measurable_connection u x).preimage
        (show Measurable (fun ω : Bond → Bool => Function.update ω e false) by fun_prop)).compl
    simp only [indicator_apply]
    exact (((measurable_of_countable (Function.uncurry G)).comp
      (hl.prodMk ((Auxiliary107.pivotalDist_measurable u v).sub hl))).ite (Auxiliary652.measurable_connection u x) measurable_const)
  simp only [src2,← ENNReal.tsum_mul_left,← tsum_add]
  refine tsum_congr fun A => tsum_congr fun B => tsum_congr fun u => tsum_congr fun v => ?_
  have hG : Measurable (fun ω => if v ∈ cluster ω u ∧ ω ∈ Auxiliary752.extEvt u A B then loadAt u v G ω else 0) :=
    (hm u v).ite ((Auxiliary652.measurable_connection u v).inter (Auxiliary752.out_meas (fun _ : Fin 1 => u) A B)) measurable_const
  simp only [← mul_assoc,← add_mul,← lintegral_const_mul' _ _ hc,← lintegral_add_left hG]
  congr 4
  refine lintegral_congr fun ω => ?_
  split <;> simp only [loadAt,h,tsum_add,ENNReal.tsum_mul_left,mul_zero,add_zero]
private def arc (n z : ℝ) (a : Bool) (i x : ℕ) :=
  if a then ENNReal.ofReal (Auxiliary650.tailQ (-(z/n)) x i) else (x.choose i : ℝ≥0∞)
private def test (n z : ℝ) (a : Bool) (x : ℕ) :=
  if a then ENNReal.ofReal (clockTest n z x) else 1
private lemma nonneg (hn : 1 ≤ n) (hz : z ∈ Icc (0:ℝ) (1/2)) (x : ℕ) :
    0 ≤ clockTest n z x := by
  simp only [clockTest,RCLike.ofReal_real_eq_id,id_eq]
  exact pow_nonneg (sub_nonneg.mpr ((div_le_one (by linarith : 0 < n)).mpr (by linarith [hz.2]))) _
private lemma arc_part (hn : 1 ≤ n) (hz : z ∈ Icc (0:ℝ) (1/2)) (t : ℕ)
    (ha : t+1 < i ∨ a = false) (x : ℕ) : arc n z a i x = part i t (test n z a) x := by
  cases a
  · simp [arc,part,test,Finset.card_powersetCard]
  simp only [arc,part,test,ite_true,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => nonneg hn hz _)]
  simp only [clockTest,RCLike.ofReal_real_eq_id,id_eq,sub_eq_add_neg,num,
    Auxiliary650.main_sum _ x i (t+1) (by simp at ha; omega)]
private lemma shift (hn : 1 ≤ n) (hz : z ∈ Icc (0:ℝ) (1/2)) (i x : ℕ) :
    arc n z false i x = arc n z true i x + ENNReal.ofReal (z/n) * arc n z true (i+1) x := by
  have hp : 0 < n := by linarith
  have h0 (k) : 0 ≤ Auxiliary650.tailQ (-(z/n)) x k := by
    rw [← Auxiliary650.main_sum _ x k 0 (Nat.zero_le _)]
    exact Finset.sum_nonneg fun _ _ => pow_nonneg (by rw [← sub_eq_add_neg]; exact sub_nonneg.mpr ((div_le_one hp).mpr (by linarith [hz.2]))) _
  have he := Auxiliary650.tailQ_shift (-(z/n)) x i
  simp only [arc,Bool.false_eq_true,ite_false,ite_true,← ENNReal.ofReal_mul (div_nonneg hz.1 hp.le),
    ← ENNReal.ofReal_add (h0 i) (mul_nonneg (div_nonneg hz.1 hp.le) (h0 _))]
  rw [show Auxiliary650.tailQ (-(z/n)) x i + z/n * Auxiliary650.tailQ (-(z/n)) x (i+1) = x.choose i by linarith]
  simp
private def W (n z : ℝ) (a b : Bool) (i j x y : ℕ) := arc n z a i x * arc n z b j y
private def U (L : ℕ) (β : ℝ≥0) (d : ℕ) := clockScale L β ^ d * (cycleUnitU L β 3 * zetaReal L β)
private def fac (z : ℝ) (a : Bool) (r : ℝ) := if a then clockRadialKernel z r else 1
private def model (z : ℝ) (a b : Bool) (d : ℕ) (r : ℝ) := r^(d+2) * fac z a r * fac z b r
private lemma mint (hz : 0 ≤ z) (a b : Bool) (d : ℕ) : Integrable (model z a b d) clockRadialMeasure := by
  unfold clockRadialMeasure
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp (disch := positivity) only [ENNReal.toReal_ofReal,smul_eq_mul]
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
  have h (e : Bool) : ContinuousOn (fac z e) (Icc (0:ℝ) 1) := by
    cases e
    · exact continuousOn_const
    change ContinuousOn (fun r : ℝ => (1 + z*r)⁻¹) _
    exact ContinuousOn.inv₀ (by fun_prop) (fun r hr => by have := hr.1; positivity)
  unfold model
  have := h a
  have := h b
  fun_prop
private def Good (L : ℕ) (β : ℝ≥0) (z : ℝ) (a b : Bool) (i j : ℕ) (ε : ℝ) :=
  let s := src2 L β (W (clockScale L β) z a b i j)
  s < ⊤ ∧ |s.toReal / U L β (i+j) - ∫ r, model z a b (i+j) r ∂clockRadialMeasure| ≤ ε

private lemma step (hn : 1 ≤ clockScale L β) (hz : z ∈ Icc (0:ℝ) (1/2))
    {a' b' : Bool} {i' j' : ℕ} (he : i'+j' = i+j+1)
    (hf : ∀ x y, W (clockScale L β) z a' b' i j x y = W (clockScale L β) z a b i j x y +
      ENNReal.ofReal (z / clockScale L β) * W (clockScale L β) z a b i' j' x y)
    (hm : ∀ r, 0 < r → model z a' b' (i+j) r = model z a b (i+j) r + z * model z a b (i'+j') r)
    (h₁ : Good L β z a' b' i j ε) (h₂ : Good L β z a b i' j' ε) : Good L β z a b i j (2 * ε) := by
  have hpos := zero_lt_one.trans_le hn
  have eq := linear L β _ _ _ _ ENNReal.ofReal_ne_top hf
  have fin := h₁.1; rw [eq] at fin
  have fin := lt_of_le_of_lt le_self_add fin
  have h := h₁.2
  have hh : (∫ r, model z a' b' (i+j) r ∂clockRadialMeasure) = (∫ r, model z a b (i+j) r ∂clockRadialMeasure)
      + z * ∫ r, model z a b (i'+j') r ∂clockRadialMeasure := by
    rw [← integral_const_mul,← integral_add (mint hz.1 ..) ((mint hz.1 ..).const_mul _)]
    have ha : ∀ᵐ r ∂clockRadialMeasure, r ∈ Ioo (0:ℝ) 1 := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
    exact integral_congr_ae (ha.mono fun r hr => hm r hr.1)
  rw [eq,ENNReal.toReal_add fin.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂.1.ne),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg hz.1 hpos.le),add_div,hh] at h
  have hu (v : ℝ) : z / clockScale L β * v / U L β (i+j) = z * (v / U L β (i'+j')) := by
    rw [he,U,U,pow_succ]; simp only [div_eq_mul_inv,mul_inv]; ring
  rw [hu] at h
  refine ⟨fin,?_⟩
  have hl := mul_le_mul_of_nonneg_left h₂.2 hz.1
  have hr := mul_le_of_le_one_left (le_trans (abs_nonneg _) h₂.2) (show z ≤ 1 by linarith [hz.2])
  rw [abs_le] at h ⊢
  have hv := hl.trans hr
  nth_rw 1 [← abs_of_nonneg hz.1] at hv
  rw [← abs_mul,abs_le] at hv
  constructor <;> linarith only [h.1,h.2,hv.1,hv.2]

private lemma recover (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 1 ≤ clockScale L β) (hz : z ∈ Icc (0:ℝ) (1/2))
    (ha : 2 < i ∨ a = false) (hb' : (1+i%2)+1 < j ∨ b = false)
    (hh : let w := two i (1+i%2) (test (clockScale L β) z a) (test (clockScale L β) z b)
          let m := mass2 L β (midIdx i j) w
          m < ⊤ ∧ |m.toReal / (cycleUnitU L β (i+j+3) * zetaReal L β) -
            ∫ r, model z a b (i+j) r ∂clockRadialMeasure| ≤ ε) : Good L β z a b i j ε := by
  have hs := Auxiliary631.switchingFactor_pos hL hb
  have hu : cycleUnitU L β (i+j+3) * zetaReal L β = switchingFactor L β ^ (i+j) * U L β (i+j) := by
    rw [U,← mul_assoc,← mul_pow,mul_comm (switchingFactor L β),clockScale,div_mul_cancel₀ _ hs.ne']
    simp only [cycleUnitU,pow_add]; ring
  have h : (2 < i ∨ test (clockScale L β) z a = 1) := ha.imp_right fun e => by rw [e]; rfl
  have h' : ((1+i%2)+1 < j ∨ test (clockScale L β) z b = 1) := hb'.imp_right fun e => by rw [e]; rfl
  dsimp only at hh
  rw [exposed2 _ _ (by unfold two; fun_prop (disch := exact measurable_of_countable _)),
    rawSwitch hL hb hβ i j _ h h',hu] at hh
  have hW : W (clockScale L β) z a b i j = _ := funext fun x => funext fun y =>
    congrArg₂ (· * ·) (arc_part hn hz 1 ha x) (arc_part hn hz _ hb' y)
  unfold Good; rw [hW]
  refine ⟨?_,?_⟩
  · by_contra! htop
    have e := hh.1
    rw [top_le_iff.mp htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hs _)).ne'] at e
    exact lt_irrefl _ e
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_pos hs _).le,mul_div_mul_left _ _ (pow_pos hs _).ne'] at hh
  exact hh.2
-- Each step drops an active test or increases one cut order. Once both active
-- orders are large enough, one extra cut suffices to reach an even cycle.
private lemma expand (hn : 1 ≤ clockScale L β) (hz : z ∈ Icc (0:ℝ) (1/2)) (hε : 0 ≤ ε)
    (hp : ∀ i j, i ≤ q → j ≤ q → Good L β z false false i j ε)
    (ht : ∀ (a b : Bool) i j, i+j ≤ 2*q+1 → (i+j)%2 = 1 → (a = true ∨ b = true) →
      (a = true → q ≤ i) → (b = true → q ≤ j) → Good L β z a b i j ε) :
    Good L β z true true 0 0 (2^(2*q+2) * ε) := by
  have aux (m : ℕ) (i j : ℕ) (a b : Bool) (hi : i ≤ q) (hj : j ≤ q)
      (hm : 2*q + a.toNat + b.toNat ≤ m + i+j) : Good L β z a b i j (2^m * ε) := by
    induction m generalizing i j a b with
    | zero =>
      cases a <;> cases b <;> simp at hm ⊢ <;> first | omega | exact hp i j hi hj
    | succ m ih =>
      have lift {i j a b} (h : Good L β z a b i j ε) (r : ℕ) : Good L β z a b i j (2^r * ε) :=
        ⟨h.1,h.2.trans (le_mul_of_one_le_left hε (one_le_pow₀ (by norm_num)))⟩
      by_cases hab : a = true ∨ b = true
      swap
      · simp at hab; rw [hab.1,hab.2]; exact lift (hp i j hi hj) _
      by_cases hd : (i+j)%2 = 1 ∧ (a = true → q ≤ i) ∧ (b = true → q ≤ j)
      · exact lift (ht a b i j (by omega) hd.1 hab hd.2.1 hd.2.2) _
      have hzn := hz.1
      rw [pow_succ',mul_assoc]
      by_cases ha : a = true ∧ (i < q ∨ (b = true → q ≤ j))
      · obtain ⟨rfl,ha⟩ := ha
        refine step hn hz (i' := i+1) (j' := j) (by omega) ?_ ?_
          (ih i j false b hi hj (by simp at hm ⊢; omega)) ?_
        · intro x y; unfold W; rw [shift hn hz i x,add_mul,mul_assoc]
        · intro r hr
          simp only [model,fac,Bool.false_eq_true,ite_false,ite_true,clockRadialKernel,RCLike.ofReal_real_eq_id,id_eq,
            show i+1+j+2 = i+j+2+1 by omega,pow_succ (n := i+j+2)]
          field_simp
        by_cases hl : i < q
        · exact ih _ _ _ _ hl hj (by omega)
        have hjq := ha.resolve_left hl
        have : (i+j)%2 ≠ 1 := fun h => hd ⟨h,fun _ => le_of_not_gt hl,hjq⟩
        exact lift (ht _ _ _ _ (by omega) (by omega) (.inl rfl) (by omega) hjq) _
      have hb : b = true := by tauto
      subst b
      refine step hn hz (i' := i) (j' := j+1) (by omega) ?_ ?_
        (ih i j a false hi hj (by simp at hm ⊢; omega)) ?_
      · intro x y; unfold W; rw [shift hn hz j y,mul_add,mul_left_comm]
      · intro r hr
        simp only [model,fac,Bool.false_eq_true,ite_false,ite_true,clockRadialKernel,RCLike.ofReal_real_eq_id,id_eq,
          show i+(j+1)+2 = i+j+2+1 by omega,pow_succ (n := i+j+2)]
        field_simp
      by_cases hl : j < q
      · exact ih _ _ _ _ hi hl (by omega)
      have hiq : a = true → q ≤ i := fun h => le_of_not_gt fun hi => ha ⟨h,.inl hi⟩
      have : (i+j)%2 ≠ 1 := fun h => hd ⟨h,hiq,fun _ => le_of_not_gt hl⟩
      exact lift (ht _ _ _ _ (by omega) (by omega) (.inr rfl) hiq (by omega)) _
  exact aux _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by simp)
open Auxiliary752 (graph)
private lemma bounded (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hn : 1 ≤ n) (hz : z ∈ Icc (0:ℝ) (1/2))
    (i j : ℕ) (a b : Bool) :
    mass2 L β (midIdx i j) (two i (1+i%2) (test n z a) (test n z b)) < ⊤ := by
  have ht (e : Bool) (k : ℕ) : test n z e k ≤ 1 := by
    cases e
    · exact le_rfl
    apply ENNReal.ofReal_le_one.mpr
    have h0 : 0 < n := by linarith
    apply pow_le_one₀ _ (sub_le_self _ (div_nonneg hz.1 h0.le))
    exact sub_nonneg.mpr ((div_le_one h0).mpr (by linarith [hz.2]))
  refine lt_of_le_of_lt ?_ ((plain2 hβ (midIdx i j)).trans_lt (Auxiliary711.finite_cycle hβ _))
  unfold mass2 exposureSum
  refine lintegral_mono fun ω => tsum_le_tsum fun A => ?_
  split
  · exact ENNReal.div_le_div_right (tsum_le_tsum fun ℓ => tsum_le_tsum fun v =>
      mul_le_mul_right (mul_le_one' (ht _ _) (ht _ _)) _) _
  exact le_rfl
private def Tested (L : ℕ) (β : ℝ≥0) (r : ℕ) (z ε : ℝ) :=
  ∀ (o : Fin r), o.val = 0 → ∀ (m : Fin r → ℕ) (ha : ∀ x, m x ≤ 2), (∑ x, m x) = 3 →
    ∀ (t : ℕ) (p : Fin t ↪ Fin r), t ≤ 3 → (∀ x, (p x).val%2 == 1 ∧ m (p x) = 0) →
    (∀ x e y, (e,finRotate r e) = (p x,y) ∨ (e,finRotate r e) = (y,p x) → m y = 0) →
    (∀ x y, x ≠ y → p y ≠ finRotate r (finRotate r (p x))) →
    |exposureG L β (graph r) o m (fun η _ ℓ _ => 1 * ENNReal.ofReal
      (∏ x, clockTest (clockScale L β) z (pivotalDist (η (p x))
        (ℓ ((finRotate r).symm (p x))).2 (ℓ (p x)).1))) -
      ∫ w, profilePsi w ^ r * (∏ x, clockMarkWeight ⟨m x,Nat.lt_succ_of_le (ha x)⟩ (profilePsi w)) *
        ∏ _x : Fin t, clockRadialKernel z (profilePsi w) ∂omegaMeasure| ≤ ε
-- Measured from the first internal slot, the left and right tests must
-- be odd, away from the three marks, and separated by more than two.
private lemma positions (hq : IsClockCutOrder q) (hab : a = true ∨ b = true)
    (ha : a = true → q ≤ i) (hb : b = true → q ≤ j) :
    ∃ (t : ℕ) (p : Fin t → ℕ), t ≤ 3 ∧
      (∀ x, p x % 2 = 1 ∧ p x + 1 < i+j ∧ (p x + 2 < i ∨ i < p x)) ∧
      (∀ x y, x ≠ y → p x + 2 < p y ∨ p y + 2 < p x) ∧
      (∀ f : ℕ → ℝ, (∏ x, f (p x)) = (if a then f 1 else 1) * (if b then f (i+(1+i%2)) else 1)) := by
  have := hq.2.2
  cases a <;> cases b <;> simp at ha hb hab
  · exact ⟨1,fun _ => i+(1+i%2),by decide,fun _ => by dsimp only; omega,fun _ _ h =>
      (h (Subsingleton.elim ..)).elim,fun f => by simp⟩
  · exact ⟨1,fun _ => 1,by decide,fun _ => by dsimp only; omega,fun _ _ h =>
      (h (Subsingleton.elim ..)).elim,fun f => by simp⟩
  refine ⟨2,![1,i+(1+i%2)],by decide,?_,?_,fun f => by simp [Fin.prod_univ_two]⟩
  · intro x; fin_cases x <;> simp <;> omega
  intro x y; fin_cases x <;> fin_cases y <;> simp <;> omega
private lemma evaluate (hL : 1 ≤ L) (hb0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 1 ≤ clockScale L β) (hz : z ∈ Icc (0:ℝ) (1/2)) (hq : IsClockCutOrder q)
    (hab : a = true ∨ b = true) (ha : a = true → q ≤ i) (hb : b = true → q ≤ j)
    (ht : Tested L β (i+j+3) z ε)
    (hr : (∫ w, model z a b (i+j) (profilePsi w) * profilePsi w ^ 4 ∂omegaMeasure) =
      ∫ r, model z a b (i+j) r ∂clockRadialMeasure) : Good L β z a b i j ε := by
  obtain ⟨t,p,ht',hp,hs,prodEq⟩ := positions hq hab ha hb
  let m := vec (midIdx i j)
  have h₁ : ∀ x, m x ≤ 1 := List.nodup_iff_count_le_one.mp (by
    simp [Fin.ext_iff,midIdx]; omega)
  have h₂ (x) := (h₁ x).trans (by decide : 1 ≤ 2)
  have hm : ∑ x, m x = 3 := sum_markVector _
  let P : Fin t ↪ Fin (i+j+3) := ⟨fun x => ⟨p x+2,by have := hp x; omega⟩, by
    intro x y h; by_contra he; have := hs x y he; simp at h; omega⟩
  have clearM (x) (y : Fin (i+j+3)) (h : p x+1 ≤ y.val ∧ y.val ≤ p x+3) : m y = 0 := by
    have := hp x
    unfold m vec markVector; rw [List.count_eq_zero]
    intro hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl <;> simp only [midIdx,Fin.val_succ,Fin.val_zero,Fin.val_last,Fin.val_castSucc] at h <;> omega
  have next (x) : (finRotate _ (P x)).val = p x+3 :=
    congrArg Fin.val (finRotate_of_lt (show p x+2 < i+j+2 by have := hp x; omega))
  have prev (x) : (finRotate _).symm (P x) = (lo (hp x).2.1).castSucc.castSucc.succ :=
    (Equiv.symm_apply_eq _).mpr (finRotate_of_lt (show p x+1 < i+j+2 by have := hp x; omega)).symm
  have hpos (x) : ((P x).val%2 == 1) = true ∧ m (P x) = 0 :=
    ⟨beq_iff_eq.mpr (by change (p x+2)%2 = 1; have := hp x; omega),clearM x _ (by change p x+1 ≤ p x+2 ∧ p x+2 ≤ _; omega)⟩
  have hnei (x e y) (h : (e,finRotate _ e) = (P x,y) ∨ (e,finRotate _ e) = (y,P x)) : m y = 0 := by
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,h⟩
    · exact clearM x _ (by rw [next]; omega)
    rw [← (Equiv.symm_apply_eq _).mpr h.symm,prev]
    exact clearM x _ (by simp [lo])
  have hsep (x y) (h : x ≠ y) : P y ≠ finRotate _ (finRotate _ (P x)) := by
    intro e
    have h' : (finRotate _).symm (P y) = finRotate _ (P x) := (Equiv.symm_apply_eq _).mpr e
    have he := congrArg Fin.val h'
    rw [prev,next] at he; change p y + 1 = _ at he; have := hs x y h; omega
  have h := ht 0 rfl m h₂ hm t P ht' hpos hnei hsep
  have hvec (r : ℝ) : (∏ x, clockMarkWeight ⟨m x,Nat.lt_succ_of_le (h₂ x)⟩ r) = r^3 := by
    trans ∏ x, r^(m x)
    · refine Finset.prod_congr rfl fun x _ => ?_
      have f (k : ℕ) (hk : k ≤ 1) (h : k < 3) : clockMarkWeight ⟨k,h⟩ r = r^k := by
        interval_cases k <;> simp [clockMarkWeight]
      exact f _ (h₁ x) _
    rw [Finset.prod_pow_eq_pow_sum,hm]
  have hd (r : ℝ) : r^(i+j+3) * r^3 * (∏ _x : Fin t, clockRadialKernel z r) =
      model z a b (i+j) r * r^4 := by
    rw [prodEq (fun _ => clockRadialKernel z r)]
    unfold model fac; ring
  let w := two i (1+i%2) (test (clockScale L β) z a) (test (clockScale L β) z b)
  have hw (η : Fin (i+j+3) → Bond → Bool) (ℓ : Fin (i+j+3) → Site × Site) :
      1 * ENNReal.ofReal (∏ x, clockTest (clockScale L β) z (pivotalDist (η (P x))
        (ℓ ((finRotate _).symm (P x))).2 (ℓ (P x)).1)) = w (labGap (i+j) η ℓ) := by
    have he (x) : pivotalDist (η (P x)) (ℓ ((finRotate _).symm (P x))).2 (ℓ (P x)).1 =
        labGap (i+j) η ℓ (p x) := by rw [prev,labGap,dite_eq_left (hp x).2.1]; rfl
    simp only [he,one_mul]
    rw [prodEq (fun l => clockTest (clockScale L β) z (labGap (i+j) η ℓ l))]
    cases a <;> cases b <;> simp [w,two,test,ENNReal.ofReal_mul (nonneg hn hz _)]
  have hq' := hq.2.2
  refine recover hL hb0 hβ hn hz (by by_cases he : a = false; exact .inr he; have := ha (Bool.eq_true_of_not_eq_false he); exact .inl (by omega))
    (by by_cases he : b = false; exact .inr he; have := hb (Bool.eq_true_of_not_eq_false he); exact .inl (by omega)) ?_
  refine ⟨bounded hβ hn hz ..,?_⟩
  simp only [exposureG,exposureUnit,graph,ite_true,hm,hvec,hd,hr,hw] at h
  norm_num only [Nat.cast_ofNat,show (3:ℤ)-2 = 1 by decide,zpow_one] at h
  exact h
private def loc (i j : ℕ) : Fin 3 → Fin (i+j+3) :=
  ![0,(midIdx i j).castSucc.succ,Fin.last (i+j+2)]
private lemma inj (i j : ℕ) : Function.Injective (loc i j) := by
  intro x y h; fin_cases x <;> fin_cases y <;> simp [loc,Fin.ext_iff,midIdx] at h ⊢ <;> omega
private lemma polynomial (hL : 1 ≤ L) (hb0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hn : 1 ≤ clockScale L β) (hz : z ∈ Icc (0:ℝ) (1/2))
    (h : |normalizedCycleSum L β (i+j+3) (markVector (List.ofFn (loc i j))) -
      threeMarkConstDistinct (i+j+3)| ≤ ε) : Good L β z false false i j ε := by
  refine recover hL hb0 hβ hn hz (.inr rfl) (.inr rfl) ?_
  have h1 : two i (1+i%2) (test (clockScale L β) z false) (test (clockScale L β) z false) = 1 :=
    funext fun _ => one_mul _
  dsimp only; rw [h1,plain2 hβ]
  refine ⟨Auxiliary711.finite_cycle hβ _,?_⟩
  have he : markVector (List.ofFn (loc i j)) = vec (midIdx i j) := by
    simp [List.ofFn_succ,loc,vec]
  rw [normalizedCycleSum, sum_markVector, List.length_ofFn, he] at h
  norm_num at h
  unfold threeMarkConstDistinct at h
  simpa only [model,fac,Bool.false_eq_true,ite_false,mul_one,(Auxiliary711.radial (i+j+2)).2] using h
private lemma finish (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hn : 1 ≤ clockScale L β)
    (hz : z ∈ Icc (0:ℝ) (1/2)) (h : Good L β z true true 0 0 ε) :
    Auxiliary682.raw L β Auxiliary682.seedMarks 1 < ⊤ ∧ Integrable (fun r => r^2 * clockRadialKernel z r ^ 2) clockRadialMeasure ∧
    |Auxiliary682.tested L β Auxiliary682.seedMarks (clockTest (clockScale L β) z) -
      ∫ r, r^2 * clockRadialKernel z r ^ 2 ∂clockRadialMeasure| ≤ ε := by
  have hm : Auxiliary682.raw L β Auxiliary682.seedMarks 1 = mass2 L β (midIdx 0 0) 1 := by
    have hv : vec (midIdx 0 0) = Auxiliary682.seedMarks := by funext i; fin_cases i <;> decide
    unfold mass2; rw [hv]; rfl
  refine ⟨hm.trans_lt ((plain2 hβ _).trans_lt (Auxiliary711.finite_cycle hβ _)),?_,?_⟩
  · have hi := mint hz.1 true true 0; unfold model at hi; simpa [fac,sq,mul_assoc] using hi
  rw [Auxiliary682.tested_eq _ _ _ (by decide),triangle hβ]
  have he : (fun a b => ENNReal.ofReal (clockTest (clockScale L β) z (a+b))) =
      W (clockScale L β) z true true 0 0 := by
    funext x y
    simp only [W,arc,ite_true,Auxiliary650.tailQ_zero,← ENNReal.ofReal_mul (by
      simpa [clockTest,sub_eq_add_neg] using nonneg hn hz x : 0 ≤ (1+ -(z/clockScale L β))^x),
      clockTest,RCLike.ofReal_real_eq_id,id_eq,sub_eq_add_neg,pow_add]
  rw [he]; simpa [model,fac,U,sq,mul_assoc] using h.2

end
end Auxiliary2317
end Helpers

open Auxiliary2317

-- directly. The decorated law already includes the catalogue conclusion used

set_option linter.unusedVariables false in
/-- The ordered cuts give two independent geometric expansions after resolving the extra volume label. -/
theorem stopped_clock_volume_source_seed_mark_profile_of_inputs_v2
    (h_clock_ordered_contact_switching : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (allowed : Set Bond) (hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
    (x y : Site),
    open Classical in
    let R := Finset.univ.map r
    let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
    let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
      Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
      x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
      ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
    let orderedCut (ω : Bond → Bool) :=
      y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
        StrictMono (fun i => p.edges.idxOf (r i).val)
    let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
    (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
      chain ω A →
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
    (∀ ω : Bond → Bool, orderedCut ω →
      (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
    (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (entryJ L ^ j) *
        (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
          then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ j) *
        (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β)))
    (h_clock_geometric_finite_cut : ∀ (n z : ℝ) (hn : 0 < n) (hz : z ∈ Set.Icc 0 n)
    (N q h : ℕ) (hq : 1 ≤ q) (hh : h ≤ q),
    let R (q h : ℕ) :=
      (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
        clockTest n z (((Finset.range N).filter fun i =>
          i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
    clockTest n z N =
      (∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
        (-z) ^ q * R q h ∧
    ∀ g ≤ q, R q h = R q g)
    (h_clock_geometric_cut_remainder_recursion : ∀ (n z : ℝ) (hn : 0 < n) (hz : z ∈ Set.Icc 0 n)
    (N q h h' : ℕ) (hq : 1 ≤ q) (hh : h ≤ q) (hh' : h' ≤ q + 1),
    let R (q h : ℕ) :=
      (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
        clockTest n z (((Finset.range N).filter fun i =>
          i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
    R q h = (n ^ q)⁻¹ * (N.choose q : ℝ) - z * R (q + 1) h')
    (h_fixed_rank_scalar_cycle_laws : ∀ (r : ℕ) (_ : NeZero r) (hr : 2 ≤ r) (R : ℕ) (hR : max r 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
        let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
          if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
        (∀ (i : Fin r), i ≠ 0 → ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          |c₂ β r i - cycleConst r| + |c₃ β r m - target r m| ≤ C * lam ^ (c ce)) ∧
        (2700 ≤ r → Even r →
          |c₂ β r 0 - (cycleConst (r - 1) + 2 * cycleConst r)| ≤ C * lam ^ (c ce)))
    (h_finite_decorated_cycle_catalogue_bounds : ∀ (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ γ₀ > (0 : ℝ), γ₀ ≤ γstar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        ∀ (k : ℕ) (hk : k ∈ ranks),
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
        let one : LabelledTest g a := fun _ _ _ _ => 1
        let small : LabelledTest g a :=
          fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
        exposureG L β g root a small ≤ C * lam ^ c ∧
        exposureIe L β g root a small ≤ C * lam ^ c ∧
        identificationError L β g root a γ ≤ C * lam ^ c ∧
        boundaryError L β g root a γ ≤ C * lam ^ c ∧
        deletionError L β g root a γ ≤ C * lam ^ c ∧
        exposureIe L β g root a one - C * lam ^ c ≤ exposureG L β g root a one ∧
        ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
          (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
          (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
        ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
        ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
            ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞,
          (∀ ℓ v, b ℓ v ≤ 1) →
        let test : LabelledTest g a := fun η _ ℓ v =>
          b ℓ v * F (fun j => pivotalDist (η (testPos j))
            (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
        exposureG L β g root a test ≤ exposureIe L β g root a test + C * lam ^ c)
    (h_decorated_cycle_clock_law : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        EntryStrictVariance Ce L →
        EntryPositiveLosses L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
          ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
            (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
            (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
            let n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let alternating := exposureIe L β g root a
            let density (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let clockProduct (z : Fin d → ℝ) (v : Fin d → ℕ) :=
              ∏ i, clockTest n (z i) (v i)
            let claim (insert : LabelledTest g a → LabelledTest g a)
                (m : Measure (EuclideanSpace ℝ (Fin 6)))
                (density' : EuclideanSpace ℝ (Fin 6) → ℝ) :=
              ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
                let h (v : Fin d → ℕ) := ENNReal.ofReal (clockProduct z v)
                let model (w : EuclideanSpace ℝ (Fin 6)) :=
                  density' w * ∏ i, clockRadialKernel (z i) (profilePsi w)
                Integrable model m ∧
                |genuine (insert (readTest (fun _ _ => 1) h)) - (∫ w, model w ∂m)| ≤
                  C * flowLambda L β ^ c ∧
                ∀ b : (Fin g.m → Site × Site) →
                    ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
                  (∀ ℓ v, b ℓ v ≤ 1) →
                  let F := insert (readTest b h)
                  |genuine F - alternating F| ≤ C * flowLambda L β ^ c
            let one : LabelledTest g a := fun _ _ _ _ => 1
            let massG := exposureSum L β g root
              (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
              (fun ω _ _ => ω none) a one
            let massA := exposureSum L β g root
              (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
                ∀ i, g.odd i = true →
                  (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
              (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
                else ω (some i)) a one
            massG < ⊤ ∧ massA < ⊤ ∧
            claim id omegaMeasure density ∧
            (∀ (l : Fin g.n), g.odd l = false → 0 < a l →
              ∀ cap : Finset Site → (Fin (a l) → Site) → ℝ≥0,
                (∀ A v, cap A v ≤ 1) →
                (∀ A v t, cap (t +ᵥ A) (fun j => t + v j) = cap A v) →
                (∀ A B v, A ⊆ B → (∀ j, v j ∈ A) → cap A v ≤ cap B v) →
              let insertCap (F : LabelledTest g a) : LabelledTest g a := fun η A ℓ v =>
                (cap (A l) (v l) : ℝ≥0∞) * F η A ℓ v
              let diagonal (w : EuclideanSpace ℝ (Fin 6)) :=
                let θ : UnitAddTorus (Fin 6) :=
                  fun i => ((w i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
                let u := normalizedMark L β θ
                let f := finLift fun A : Finset Site =>
                  (∑ v : Fin (a l) → A, (cap A (fun j => (v j).val) : ℝ)) /
                    zetaReal L β ^ (a l)
                (clusterInner L β u (fun A => (f A : ℂ) * u A)).re
              let domDensity (w : EuclideanSpace ℝ (Fin 6)) :=
                profilePsi w ^ (2 * k) * diagonal w *
                  ∏ i ∈ Finset.univ.erase l, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
              let Ω := flowLambda L β ^ (-(1 / 1000000 : ℝ))
              claim insertCap (omegaMeasure.restrict {w | ‖w‖ ≤ Ω}) domDensity))
    (h_clock_radial_profile_pushforward_integral : ∀ (𝕜 : Type*) (_ : RCLike 𝕜) (Φ : ℝ → 𝕜)
    (hΦ : Measurable Φ) (hInt : Integrable Φ clockRadialMeasure),
    Integrable (fun w => Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ)) omegaMeasure ∧
    (∫ w, Φ (profilePsi w) * (profilePsi w ^ 4 : ℝ) ∂omegaMeasure) =
      ∫ r, Φ r ∂clockRadialMeasure)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Ce : ℝ) (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        let test := clockTest (clockScale L β) z
        let g : ContactGraph :=
          ⟨3, 3, fun i => (i, finRotate 3 i), fun i => i.val % 2 == 1, true⟩
        let a : Fin g.n → ℕ := ![1, 1, 1]
        let model (r : ℝ) := r ^ 2 * clockRadialKernel z r ^ 2
        let seed := exposureG L β g (0 : Fin 3) a (fun η _ ℓ _ =>
          ENNReal.ofReal (test (pivotalDist (η 0) (ℓ 2).2 (ℓ 0).1)))
        let mass := exposureSum L β g (0 : Fin 3)
          (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
          (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        mass < ⊤ ∧ Integrable model clockRadialMeasure ∧
        |seed - ∫ r, model r ∂clockRadialMeasure| ≤ C * flowLambda L β ^ c := by
  obtain ⟨cd,hcd,td,htd,dec⟩ := h_decorated_cycle_clock_law Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁
    q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  let I := Fin (2*q+1)
  have hbig := hq.2.1
  have hr (i : I) : max (i.val+3) 2700 ≤ clockMaxRank q := by
    have := i.isLt
    unfold clockMaxRank; omega
  have heven : Even (clockMaxRank q) := by
    obtain ⟨k,hk⟩ := hq.1
    exact ⟨3*k + 4, by unfold clockMaxRank; omega⟩
  choose c hc laws using fun i : I =>
    h_fixed_rank_scalar_cycle_laws (i.val+3) inferInstance (by omega) (clockMaxRank q)
      (hr i) heven Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  choose τ hτ law using fun i : I => laws i (max 2 M_B)
  obtain ⟨s,_,hs⟩ := Finset.exists_min_image Finset.univ τ Finset.univ_nonempty
  refine ⟨min td (τ s),lt_min htd (hτ s),?_⟩
  intro τe hτe ht earlyCut earlyErr Cfixed
  -- The fallback values are irrelevant wherever H5 holds on the early interval.
  let ce := if 0 < earlyErr then earlyErr else 1
  let C₁ := if 0 < Cfixed then Cfixed else 1
  have hce : 0 < ce := by unfold ce; split <;> first | assumption | exact zero_lt_one
  have hC₁ : 0 < C₁ := by unfold C₁; split <;> first | assumption | exact zero_lt_one
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (fun i => c i ce) Finset.univ_nonempty
  let e := min cd (c k ce)
  refine ⟨e,lt_min hcd (hc k ce hce),?_⟩
  intro Klook p m n Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform
    cutC pairC tailC pivotalC sourceC traceC splitC envelopeC order horder
  obtain ⟨D,hD,Nd,HD⟩ := dec τe hτe (le_min_iff.mp ht).1 Klook p m n Re ae radius threshold cut
    CI Cweak Cop Cprofile Cmark Cform cutC pairC tailC pivotalC sourceC traceC splitC envelopeC order horder
  choose B hB N hN using fun i : I =>
    law i τe hτe ((le_min_iff.mp ht).2.trans (hs i (Finset.mem_univ i)))
      Klook order p m n Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform
      cutC pairC tailC pivotalC sourceC traceC splitC envelopeC horder ce C₁ hce hC₁
  obtain ⟨C,hC⟩ := Finite.exists_le B
  obtain ⟨L₀,hL₀⟩ := Finite.exists_le N
  obtain ⟨_,_,Ns,H⟩ := Auxiliary663.scales δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  have hmax : 0 < max D C := hD.trans_le (le_max_left _ _)
  refine ⟨2^(2*q+2) * max D C, by positivity, max (max Nd L₀) (max Ns 1),?_⟩
  intro L hL T hStanding hStop hvar hloss hFixed β hb hstart hend z hz
  have h1 : 1 ≤ L := by omega
  have hb0 : 0 < β := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num)
    (Auxiliary269.lambda_le_of_stopped h1 hStanding.1 hb hstart hend).1)
  obtain ⟨hl,hl1,hn,_⟩ := H L (by omega) T hStanding.1 β hb hstart hend
  have hearly : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 8 ≤ flowTime L b → flowTime L b ≤ entryS0 L →
      F20b.EarlyCycleSystem (clockMaxRank q) (1/2) ce 1 C₁ L b := by
    intro b hb' hs' ht'
    have he := (hFixed.2.2.2.2 b hb' hs' ht').2.1
    have hp := Auxiliary711.early_positive (by unfold clockMaxRank; omega) he
    rwa [show ce = earlyErr from ite_eq_left hFixed.2.1, show C₁ = Cfixed from ite_eq_left hp]
  let ε := max D C * flowLambda L β ^ e
  have relax {x v : ℝ} (hx : x ≤ max D C) (hv : e ≤ v) :
      x * flowLambda L β ^ v ≤ ε := mul_le_mul hx (Real.rpow_le_rpow_of_exponent_ge hl hl1 hv)
        (Real.rpow_nonneg hl.le _) hmax.le
  apply Auxiliary2317.finish hb hn hz
  rw [mul_assoc]
  refine Auxiliary2317.expand hn hz (show 0 ≤ ε by unfold ε; positivity) ?_ ?_
  · intro i j hi hj
    let u : I := ⟨i+j,by omega⟩
    have him : 2 ≤ (Finset.univ.image (loc i j)).card := by
      rw [Finset.card_image_of_injective _ (inj i j)]; simp
    have he := (hN u L ((hL₀ u).trans (by omega)) T hStanding hearly β hb hstart hend).1
      (Fin.last (i+j+2)) (by simp [Fin.ext_iff]) (loc i j) him
    refine polynomial h1 hb0 hb hn hz ?_
    have hy := (le_add_of_nonneg_left (abs_nonneg _)).trans he
    have hv : e ≤ c u ce := (min_le_right _ _).trans (hk u (Finset.mem_univ _))
    simpa only [Real.toNNReal_coe,ite_eq_left (inj i j)] using
      hy.trans (relax ((hC u).trans (le_max_right _ _)) hv)
  · intro a b i j hrank hodd hab ha hb'
    have hmin : 2700 ≤ i+j+3 := by rcases hab with h|h <;> [have := ha h; have := hb' h] <;> omega
    let l := (i+j+3)/2
    have heq : i+j+3 = 2*l := by unfold l; omega
    have htest : Tested L β (i+j+3) z ε := by
      rw [heq]
      intro o ho A hA hsum t pos ht' hp hnbr hsep
      have nz : NeZero l := ⟨by omega⟩
      have Ht := @HD L (by omega) T hStanding hStop hvar hloss β hb hstart hend l nz
        (by omega) (by omega) A hA ((by decide : 2 ≤ 3).trans hsum.ge)
        (hsum.le.trans (by decide : 3 ≤ 4)) t pos ht' hp hnbr hsep
      have ho' : o = ⟨0,by omega⟩ := Fin.ext ho
      rw [ho']
      exact ((Ht.2.2.1 (fun _ => z) (fun _ => hz)).2.1).trans
        (relax (le_max_left _ _) (min_le_left _ _))
    apply evaluate h1 hb0 hb hn hz hq hab ha hb' htest
    have hmeas : Measurable (Auxiliary2317.model z a b (i+j)) := by
      unfold Auxiliary2317.model fac; cases a <;> cases b <;> simp [clockRadialKernel] <;> fun_prop
    exact (clock_radial_profile_pushforward_integral _ hmeas (mint hz.1 ..)).2

end Z6
