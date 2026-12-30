module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import Z6.Assembly.PhiBounds
import all Z6.Proofs.ClockGenuineTwoContactPathIdentity
import all Z6.Proofs.ClockTwoPointIntensityDerivativeProfile
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.Brackets
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.PhiTimeDerivativeRayleighAux
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.TwoStageClusterExplorationTranscript
/-! # Dominated even marks on decorated cycles -/
public section
open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology BigOperators Pointwise ComplexConjugate
namespace Z6
namespace Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB

-- Both entry clauses persist when their tolerance is raised.
lemma relax {L h r N m : ℕ} {K K' Cform : ℕ → ℝ}
    {δ M c₀ T Cb CopAbs Klook Cop Cprofile Cmark CI Cweak τ τ' R a ε ς W P wide
      radius threshold cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv : ℝ}
    (H : EntryStanding L δ M c₀ K K' T Cb CopAbs Klook m Cop Cprofile Cmark Cform
      CI Cweak τ R a ε ς W P wide h r N radius threshold cut Ccut Cpair Ctail Cpiv
      Csrc Crow Csplit Cenv) (ht : τ ≤ τ') :
    EntryStanding L δ M c₀ K K' T Cb CopAbs Klook m Cop Cprofile Cmark Cform
      CI Cweak τ' R a ε ς W P wide h r N radius threshold cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv := by
  obtain ⟨hh, hg, he, hw, ho, ⟨ht₀, hR, ha, hth⟩, hr, hp⟩ := H
  refine ⟨hh,hg,he,hw,ho,⟨ht₀.trans_le ht,hR,ha,?_⟩,?_,hp⟩
  · exact fun β hb hs hu θ hθ hx => (hth β hb hs hu θ hθ hx).trans ht
  intro β hb hs hu; obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,rest⟩ := hr β hb hs hu
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,fun θ => ⟨?_,(h₇ θ).2⟩,rest⟩
  exact fun hθ hx => ((h₇ θ).1 hθ hx).trans ht

lemma decreasing {d : ℕ} {n : ℝ} (hn : 1 ≤ n) {z : Fin d → ℝ} (hz : ∀ i, z i ∈ Set.Icc 0 (1 / 2)) :
    let H := fun v : Fin d → ℕ => ENNReal.ofReal (∏ i, clockTest n (z i) (v i))
    Antitone H ∧ ∀ v, H v ≤ 1 := by
  have h (i) : 1 - z i / n ∈ Set.Icc (0 : ℝ) 1 := by
    have hpos := lt_of_lt_of_le one_pos hn
    exact ⟨sub_nonneg.mpr ((div_le_one hpos).mpr ((hz i).2.trans (by linarith))),
      sub_le_self _ (div_nonneg (hz i).1 hpos.le)⟩
  simp only [clockTest, RCLike.ofReal_real_eq_id, id_eq]
  refine ⟨fun v w hv => ENNReal.ofReal_le_ofReal ?_,fun v => ENNReal.ofReal_le_one.mpr ?_⟩
  · exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (h i).1 _)
      fun i _ => pow_le_pow_of_le_one (h i).1 (h i).2 (hv i)
  · exact Finset.prod_le_one₀ (fun i _ => pow_nonneg (h i).1 _)
      fun i _ => pow_le_one₀ (h i).1 (h i).2

lemma split {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {r : Fin g.n}
    {a : Fin g.n → ℕ} (law η) (hlaw : ∀ A, MeasurableSet {ω | law ω A}) (hη : ∀ A, Measurable (fun ω => η ω A))
    (hf : exposureSum L β g r law η a (fun _ _ _ _ => 1) < ⊤)
    {F H U : LabelledTest g a} (hm : ∀ A ℓ v, Measurable (fun ξ => F ξ A ℓ v))
    (h : ∀ ξ A ℓ v, F ξ A ℓ v + H ξ A ℓ v = U ξ A ℓ v) (hu : ∀ ξ A ℓ v, U ξ A ℓ v ≤ 1) :
    (exposureSum L β g r law η a F).toReal / exposureUnit L β g a +
    (exposureSum L β g r law η a H).toReal / exposureUnit L β g a =
    (exposureSum L β g r law η a U).toReal / exposureUnit L β g a := by
  have hfin := (Auxiliary164.exposure_mono L β g r law η a U _ hu).trans_lt hf
  have eq : exposureSum L β g r law η a F + exposureSum L β g r law η a H =
      exposureSum L β g r law η a U := by
    unfold exposureSum; rw [← lintegral_add_left]
    · refine lintegral_congr fun ω => ?_
      rw [← tsum_add]; refine tsum_congr fun A => ?_
      split_ifs
      · rw [← ENNReal.add_div]
        simp only [labelledWeight, ← tsum_add, ← mul_add, h]
      · simp
    · apply Measurable.tsum
      intro A; refine Measurable.ite ((hlaw A).inter (MeasurableSet.const _)) ?_ measurable_const
      exact (Measurable.tsum fun ℓ => Measurable.tsum fun v =>
        measurable_const.mul ((hm A ℓ v).comp (hη A))).div_const _
  rw [← eq] at hfin ⊢; obtain ⟨hf₁,hf₂⟩ := ENNReal.add_ne_top.mp hfin.ne
  rw [ENNReal.toReal_add hf₁ hf₂, add_div]

/-- A bound for the unit label test and a uniform upper bound for
arbitrary labels also control the lower bound, by complementing the labels. -/
private lemma labels_abs_bound {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {r : Fin g.n}
    {a : Fin g.n → ℕ} (V : LabelledTest g a)
    (hV : ∀ η A ℓ v, V η A ℓ v ≤ 1) (hVm : ∀ A ℓ v, Measurable (fun ξ => V ξ A ℓ v))
    (finG : exposureSum L β g r (Auxiliary457.common Function.Injective) (fun ω _ _ => ω none)
      a (fun _ _ _ _ => 1) < ⊤)
    (finI : exposureSum L β g r (Auxiliary457.alt g) (Auxiliary457.altEff g)
      a (fun _ _ _ _ => 1) < ⊤)
    {E D : ℝ} (hE : 0 ≤ E)
    (hlo : exposureIe L β g r a V - exposureG L β g r a V ≤ E)
    (hup : ∀ b : Auxiliary663.Contacts g → Auxiliary663.Marks a → ℝ≥0∞, (∀ ℓ v, b ℓ v ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b ℓ v * V η A ℓ v
      exposureG L β g r a F - exposureIe L β g r a F ≤ D)
    (b : Auxiliary663.Contacts g → Auxiliary663.Marks a → ℝ≥0∞) (hb : ∀ ℓ v, b ℓ v ≤ 1) :
    let F : LabelledTest g a := fun η A ℓ v => b ℓ v * V η A ℓ v
    |exposureG L β g r a F - exposureIe L β g r a F| ≤ E + D := by
  intro F
  let b' : Auxiliary663.Contacts g → Auxiliary663.Marks a → ℝ≥0∞ := fun ℓ v => 1 - b ℓ v
  let F' : LabelledTest g a := fun η A ℓ v => b' ℓ v * V η A ℓ v
  have hb' : ∀ ℓ v, b' ℓ v ≤ 1 := fun _ _ => tsub_le_self
  have hadd : ∀ η A ℓ v, F η A ℓ v + F' η A ℓ v = V η A ℓ v := by
    intro η A ℓ v
    simp only [F, F', b', ← add_mul, add_tsub_cancel_of_le (hb ℓ v), one_mul]
  have hm : ∀ A ℓ v, Measurable (fun ξ => F ξ A ℓ v) := fun A ℓ v =>
    measurable_const.mul (hVm A ℓ v)
  have hg : exposureG L β g r a F + exposureG L β g r a F' = exposureG L β g r a V :=
    split _ _ Auxiliary663.genuine_event (fun _ => Measurable.of_eval fun _ => measurable_pi_apply none)
      finG hm hadd hV
  have hi : exposureIe L β g r a F + exposureIe L β g r a F' = exposureIe L β g r a V := by
    apply split _ _ Auxiliary663.alternating_event _ finI hm hadd hV
    intro A
    apply Measurable.of_eval
    intro i
    unfold Auxiliary457.altEff
    split_ifs
    · exact (measurable_closeAt _).comp (measurable_pi_apply _)
    · exact measurable_pi_apply _
  exact abs_le.mpr ⟨by linarith only [hlo, hg, hi, hup b' hb'], (hup b hb).trans
    (le_add_of_nonneg_left hE)⟩

noncomputable section
open Auxiliary170 (even odd half)
variable {L k n d : ℕ} {β : ℝ≥0}
abbrev Cap (n : ℕ) := Finset Site → (Fin n → Site) → ℝ≥0
def mark (ζ : ℝ) (c : Cap n) (A : Finset Site) := (∑ v : Fin n → A, (c A (fun j => (v j).val) : ℝ)) / ζ ^ n
lemma mark_nonneg {ζ : ℝ} (hz : 0 < ζ) (c : Cap n) (A : Finset Site) :
    0 ≤ mark ζ c A := by unfold mark; positivity
lemma mark_bound {c : Cap n} (hc : ∀ A v, c A v ≤ 1) (hz : 0 < zetaReal L β) (A : Finset Site) :
    ENNReal.ofReal (mark (zetaReal L β) c A) ≤ ENNReal.ofReal (normalizedVolume L β A ^ n) := by
  apply ENNReal.ofReal_le_ofReal; simp only [mark,normalizedVolume,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,
    ENNReal.toReal_natCast,div_pow]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hz.le _)
  calc
    _ ≤ ∑ _v : Fin n → A, (1 : ℝ) := Finset.sum_le_sum fun v _ => by exact_mod_cast hc _ _
    _ = _ := by simp

lemma mark_shift {c : Cap n} (h : ∀ A v t, c (t +ᵥ A) (fun j => t + v j) = c A v)
    (ζ : ℝ) (A : Finset Site) (t : Site) : mark ζ c (t +ᵥ A) = mark ζ c A := by
  let e : A ≃ ↥(t +ᵥ A : Finset Site) := Equiv.ofBijective
    (fun x => ⟨t + x.val,Finset.mem_vadd_finset.mpr ⟨x.val,x.property,rfl⟩⟩) (by
      constructor
      · exact fun x y he => Subtype.ext (add_left_cancel (congrArg Subtype.val he))
      · rintro ⟨y,hy⟩; obtain ⟨x,hx,rfl⟩ := Finset.mem_vadd_finset.mp hy
        exact ⟨⟨x,hx⟩,rfl⟩)
  unfold mark; rw [← (Equiv.arrowCongr (Equiv.refl (Fin n)) e).sum_comp]
  exact congrArg (· / ζ ^ n) (Finset.sum_congr rfl fun v _ =>
    congrArg NNReal.toReal (h A (fun j => (v j).val) t))

open Auxiliary170 (prob prob_eval)

-- The shape sum in the trace is the real part of the normalized diagonal.
private lemma scalar (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (u : Set Site → ℂ) {f : Finset Site → ℝ} (hf : ∀ A, 0 ≤ f A) :
    (clusterInner L β u (fun A => ((finLift f A : ℝ) : ℂ) * u A)).re =
      (∑' A : Auxiliary170.Shape, prob L β A * ENNReal.ofReal (f A.val) * ‖u A.val‖ₑ ^ 2).toReal := by
  let F (A : Set Site) := finLift f A * ‖u A‖^2
  have pos (A) : 0 ≤ F A := by
    refine mul_nonneg ?_ (sq_nonneg _)
    unfold finLift; split
    · exact hf _
    · exact le_rfl
  have he (A) : conj (u A) * (↑(finLift f A) * u A) = (F A : ℂ) := by
    rw [mul_left_comm, Complex.conj_mul']; simp [F]
  unfold clusterInner; simp_rw [he]
  rw [volumeBiasedComplex_ofReal, Complex.ofReal_re, Auxiliary49.volumeBiasedReal_eq_toReal hb F pos,
    prob_eval hb]
  refine congrArg ENNReal.toReal (tsum_congr fun A => ?_)
  simp only [F, finLift_coe, ENNReal.ofReal_mul (hf _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, mul_assoc]
private def allowed (A : Finset Site) (v : Fin n → Site) : ℝ≥0∞ := ∏ j, if v j ∈ A then (1 : ℝ≥0∞) else 0
private lemma resolve (A : Finset Site) (c : Cap n) {ζ : ℝ} (_hz : 0 < ζ) :
    (∑' v : Fin n → Site, allowed A v * c A v) * ENNReal.ofReal (ζ⁻¹ ^ n) =
      ENNReal.ofReal (mark ζ c A) := by
  let ι (v : Fin n → A) := fun i => (v i).val
  have hi : Function.Injective ι := fun u v h => funext fun i => Subtype.ext (congrFun h i)
  rw [← hi.tsum_eq (fun v hv => by
    have h (i) : v i ∈ A := by
      by_contra he
      have h0 : allowed A v = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right he)
      exact hv (show allowed A v * c A v = 0 by rw [h0,zero_mul])
    exact ⟨fun i => ⟨v i,h i⟩,rfl⟩), tsum_fintype, mark, div_eq_mul_inv, ← inv_pow,
    ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => NNReal.coe_nonneg _)]
  simp [allowed,ι]
private lemma resolve_all {a : Fin k → ℕ} (A : Fin k → Finset Site)
    (C : (i : Fin k) → Cap (a i)) {ζ : ℝ} (hz : 0 < ζ) :
    (∑' v : (i : Fin k) → Fin (a i) → Site, (∏ i, allowed (A i) (v i)) *
        ∏ i, (C i (A i) (v i) : ℝ≥0∞)) * ENNReal.ofReal (ζ⁻¹ ^ ∑ i, a i) =
      ∏ i, ENNReal.ofReal (mark ζ (C i) (A i)) := by
  simp_rw [← Finset.prod_mul_distrib]; rw [Auxiliary170.prod_tsum_weights (fun i (v : Fin (a i) → Site) =>
    allowed (A i) v * C i (A i) v), ← Finset.prod_pow_eq_pow_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => resolve _ _ hz
private lemma resolve_weight (g : ContactGraph) (a : Fin g.n → ℕ) (C : (i : Fin g.n) → Cap (a i))
    (A : Fin g.n → Finset Site) (η : Fin g.n → Bond → Bool)
    (F : (Fin g.n → Bond → Bool) → (Fin g.m → Site × Site) → ℝ≥0∞) {ζ : ℝ} (hz : 0 < ζ) :
    labelledWeight L g a (fun e A ℓ v => (∏ i, (C i (A i) (v i) : ℝ≥0∞)) * F e ℓ) η A *
      ENNReal.ofReal (ζ⁻¹ ^ ∑ i, a i) =
    labelledWeight L g (fun _ => 0)
      (fun e A ℓ _ => (∏ i, ENNReal.ofReal (mark ζ (C i) (A i))) * F e ℓ) η A := by
  have e : labelledWeight L g (fun _ => 0)
      (fun e A ℓ _ => (∏ i, ENNReal.ofReal (mark ζ (C i) (A i))) * F e ℓ) η A =
      labelledWeight L g (fun _ => 0)
      (fun _ _ ℓ _ => (∏ i, ENNReal.ofReal (mark ζ (C i) (A i))) * F η ℓ) η A := rfl
  rw [e, Auxiliary170.label_integrand]; unfold labelledWeight
  rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun ℓ => ?_
  simp only [pow_zero, Finset.prod_const_one, mul_one, Auxiliary170.edgeWeight]
  simp_rw [← mul_assoc, ENNReal.tsum_mul_right, mul_assoc _ (∏ i, ∏ s, _)]
  have eq := resolve_all A C hz; unfold allowed at eq
  rw [ENNReal.tsum_mul_left, ← eq]; ac_rfl
private lemma resolve_sum (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (law η) (C : (i : Fin g.n) → Cap (a i)) (F : (Fin g.n → Bond → Bool) → (Fin g.m → Site × Site) → ℝ≥0∞)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hz : 0 < zetaReal L β) :
    (exposureSum L β g r law η a (fun e A ℓ v => (∏ i, (C i (A i) (v i) : ℝ≥0∞)) * F e ℓ)).toReal /
        exposureUnit L β g a =
    (exposureSum L β g r law η (fun _ => 0)
      (fun e A ℓ _ => (∏ i, ENNReal.ofReal (mark (zetaReal L β) (C i) (A i))) * F e ℓ) /
        ENNReal.ofReal (exposureUnit L β g (fun _ => 0))).toReal := by
  have eq : exposureSum L β g r law η a
        (fun e A ℓ v => (∏ i, (C i (A i) (v i) : ℝ≥0∞)) * F e ℓ) *
        ENNReal.ofReal ((zetaReal L β)⁻¹ ^ ∑ i, a i) =
      exposureSum L β g r law η (fun _ => 0)
        (fun e A ℓ _ => (∏ i, ENNReal.ofReal (mark (zetaReal L β) (C i) (A i))) * F e ℓ) := by
    unfold exposureSum; rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun A => ?_
    split_ifs
    · rw [div_eq_mul_inv,mul_right_comm,div_eq_mul_inv, resolve_weight g a C A _ _ hz]
    · rw [zero_mul]
  rw [← eq, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [ENNReal.toReal_ofReal (Auxiliary164.exposureUnit_nonneg hb _ _)]
  simp only [exposureUnit, Finset.sum_const_zero, Nat.cast_zero, zero_sub, zpow_sub₀ hz.ne',
    zpow_neg, zpow_natCast, inv_pow, div_eq_mul_inv, mul_inv_rev]
  ring

variable [NeZero k]
private def row (t : Fin k → ℕ → ℝ≥0)
    (η : Fin (2*k) → Bond → Bool) (ℓ : Fin (2*k) → Site × Site) : ℝ≥0∞ :=
  ∏ i, if (ContactGraph.cycle k).odd i then
    (t (half i) (pivotalDist (η i) (ℓ ((finRotate _).symm i)).2 (ℓ i).1) : ℝ≥0∞) else 1
private def scaled (L : ℕ) (β : ℝ≥0) (M : Fin (2*k) → Finset Site → ℝ≥0∞) (t : Fin k → ℕ → ℝ≥0) :=
  Auxiliary170.raw L β (fun _ => 0) M t /
    ENNReal.ofReal (exposureUnit L β (.cycle k) (fun _ => 0))
private lemma scale (hb : (β : ℝ≥0∞) < criticalIntensity L) (hz : 0 < zetaReal L β)
    (a : Fin (2*k) → ℕ) (C : (i : Fin (2*k)) → Cap (a i)) (t : Fin k → ℕ → ℝ≥0) :
    exposureIe L β (.cycle k) (0 : Fin (2*k)) a
      (fun e A ℓ v => (∏ i, (C i (A i) (v i) : ℝ≥0∞)) * row t e ℓ) =
    (scaled L β (fun i A => ENNReal.ofReal (mark (zetaReal L β) (C i) A)) t).toReal := by
  have hl (ω : Option (Fin (2*k)) → Auxiliary170.Config) (A : Auxiliary170.Tuple k) :
      ((∀ i, (ContactGraph.cycle k).odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
        ∀ i, (ContactGraph.cycle k).odd i = true → (A i : Set Site) ∈ clustersOff
          ((ContactGraph.cycle k).evenNeighbourUnion A i) (ω (some i))) =
      (∀ i, Auxiliary170.rowLaw A i (ω (some i))) := by
    apply propext; grind [Auxiliary170.rowLaw]
  unfold exposureIe scaled Auxiliary170.raw
  erw [resolve_sum (.cycle k) (0 : Fin (2*k)) a _ _ C (row t) hb hz]
  erw [funext (fun ω => funext (hl ω))]
  have h0 : even (0 : Fin k) = 0 := by simp [even]
  erw [h0]
  simp only [Auxiliary170.rowTest,Finset.prod_mul_distrib,row,Auxiliary170.effective]; rfl
private def family {a : Fin (2*k) → ℕ} (l : Fin (2*k)) (c : Cap (a l)) : (i : Fin (2*k)) → Cap (a i) :=
  Function.update (fun _ _ _ => 1) l c
omit [NeZero k] in
private lemma single {a : Fin (2*k) → ℕ} (l : Fin (2*k)) (c : Cap (a l))
    (A : Fin (2*k) → Finset Site) (v : (i : Fin (2*k)) → Fin (a i) → Site) :
    (∏ i, (family (a := a) l c i (A i) (v i) : ℝ≥0∞)) = c (A l) (v l) := by
  rw [Finset.prod_eq_single l]
  · simp [family]
  · intro i _ hi; simp [family,Function.update_of_ne hi]
  · simp
omit [NeZero k] in
private lemma moment {a : Fin (2*k) → ℕ} (l : Fin (2*k)) (c : Cap (a l))
    (i : Fin (2*k)) (hi : i ≠ l) (A : Finset Site) :
    ENNReal.ofReal (mark (zetaReal L β) (family (a := a) l c i) A) = Auxiliary170.volumeMark L β (a i) A := by
  simp [family, Function.update_of_ne hi, mark, Auxiliary170.volumeMark, normalizedVolume, div_pow]
omit [NeZero k] in
private lemma erased {R : Type*} [CommMonoid R] (f : Fin (2*k) → R) (l : Fin k) :
    ∏ i ∈ Finset.univ.erase (even l), f i =
      (∏ j ∈ Finset.univ.erase l, f (even j)) * ∏ j, f (odd j) := by
  have h (j : Fin k) : odd j ≠ even l := fun he => by
    have := congrArg Fin.val he; simp only [even,odd] at this; omega
  have hinj : Function.Injective (even (m := k)) := fun i j he => by
    have := congrArg Fin.val he
    apply Fin.ext; simp only [even] at this; omega
  have e {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (g : ι → R) :
      ∏ j ∈ Finset.univ.erase i, g j = ∏ j, if j = i then 1 else g j := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]; simp
    exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.mem_erase.mp hj).1).symm
  refine (e (even l) f).trans ?_; rw [Auxiliary170.prod_pairs, Finset.prod_mul_distrib]
  refine Eq.trans ?_ (congrArg (· * ∏ j, f (odd j)) (e l (fun j => f (even j))).symm)
  simp only [hinj.eq_iff,h,ite_false]
private def Trace (L : ℕ) (β : ℝ≥0) (m : ℕ) [NeZero m] (C₀ : ℝ) : Prop :=
  let prob := prob L β
  let graph := ContactGraph.cycle m
  let mass := fun (fe fo : Fin m → Finset Site → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) =>
    exposureSum L β graph (0 : Fin (2*m)) (fun ω A => ∀ i, Auxiliary170.rowLaw A i (ω (some i)))
      (fun ω A i => Auxiliary170.effective A i (ω (some i))) (fun _ => 0)
      (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
        (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
        else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
  let w := Auxiliary727.freq L β
  let θw := fun z : EuclideanSpace ℝ (Fin 6) =>
    (fun i => ((z i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle) :
      UnitAddTorus (Fin 6))
  let u := fun (θ : UnitAddTorus (Fin 6)) (A : Auxiliary170.Shape) =>
    normalizedMark L β θ A.val
  let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
    (fun η _ x y => (test (pivotalDist η x y) : ℂ))
  let me := fun θ test => clusterInner L β (normalizedMark L β θ)
    (tested test (normalizedMark L β θ))
  let volPoly := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
  let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
  let moment := Auxiliary170.volumeMark L β
  let err := fun (ε : ℝ) => C₀ * (ε + flowLambda L β ^ (0.000002 : ℝ))
  (∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
    let n := ∑ j, (a j + b j)
    (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
    (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
    (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) → ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
      0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
      (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
        ‖me θ (test j) - ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
      ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), 0 < a l → (∀ A, f A ≤ moment (a l) A) →
        (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
        let pf := fun z => ∑' A, prob A * f A * ‖u (θw z) A‖ₑ ^ 2
        let dom := fun z => profilePsi z ^ (2 * m) * (pf z).toReal *
          (∏ j ∈ Finset.univ.erase l, volPoly (a j) (profilePsi z)) *
          (∏ j, volPoly (b j) (profilePsi z)) * ∏ j ∈ J, profile j z
        let If := mass (fun j => if j = l then f else moment (a j)) (fun j => moment (b j)) test
        IntegrableOn dom {z | ‖z‖ ≤ Ω₀} omegaMeasure ∧ If < ⊤ ∧
        |If.toReal - ∫ z in {z | ‖z‖ ≤ Ω₀}, dom z ∂omegaMeasure| ≤ err ε ∧
        ∀ z, ‖z‖ ≤ Ω₀ → pf z ≤ (2 * ∑' A, prob A * f A) / ENNReal.ofReal (profilePsi z))

private abbrev Space := EuclideanSpace ℝ (Fin 6)
open Auxiliary727 (test kernel bounds test_one ker_one psi_bounds ker_bounds ker_meas Diag
  half_odd Sites paired prod_gap)
private def loc (L : ℕ) (β : ℝ≥0) (w : Space) : UnitAddTorus (Fin 6) :=
  fun i => ((w i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
private def density (L : ℕ) (β : ℝ≥0) {a : Fin (2*k) → ℕ} (ha : ∀ i, a i ≤ 2)
    (l : Fin (2*k)) (c : Cap (a l)) (w : Space) :=
  let u := normalizedMark L β (loc L β w)
  let f := finLift (mark (zetaReal L β) c)
  profilePsi w ^ (2*k) * (clusterInner L β u (fun A => (f A : ℂ) * u A)).re *
    ∏ i ∈ Finset.univ.erase l, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
private def weight (n : ℕ) (r : ℝ) := if n = 0 then 1 else if n = 1 then r else r + 2*r^2
private lemma weight_eq {n : ℕ} (h : n ≤ 2) (r : ℝ) :
    clockMarkWeight ⟨n,Nat.lt_succ_of_le h⟩ r = weight n r := by interval_cases n <;> rfl
omit [NeZero k] in
private lemma density_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (hζ : 0 < zetaReal L β)
    {a : Fin (2*k) → ℕ} (ha : ∀ i, a i ≤ 2) (j : Fin k) (c : Cap (a (even j))) (w : Space) :
    density L β ha (even j) c w =
      profilePsi w ^ (2*k) * (∑' A : Auxiliary170.Shape, prob L β A *
        ENNReal.ofReal (mark (zetaReal L β) c A.val) * ‖normalizedMark L β (loc L β w) A.val‖ₑ ^ 2).toReal *
        (∏ i ∈ Finset.univ.erase j, weight (a (even i)) (profilePsi w)) * ∏ i, weight (a (odd i)) (profilePsi w) := by
  simp only [density,scalar hb _ (mark_nonneg hζ c)]
  rw [erased (fun i => clockMarkWeight ⟨a i,Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)) j,
    ← mul_assoc]
  exact congrArg₂ (· * ·) (congrArg (fun b => _ * b)
    (Finset.prod_congr rfl fun i _ => weight_eq (ha (even i)) _))
      (Finset.prod_congr rfl fun i _ => weight_eq (ha (odd i)) _)

private lemma mass_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (hζ : 0 < zetaReal L β)
    {a : Fin (2*k) → ℕ} (j : Fin k) (c : Cap (a (even j))) (t : Fin k → ℕ → ℝ≥0) :
    let g := ContactGraph.cycle k
    let r : Fin (2*k) := 0
    let f := fun A => ENNReal.ofReal (mark (zetaReal L β) c A)
    exposureIe L β g r a (fun η A ℓ v => (c (A (even j)) (v (even j)) : ℝ≥0∞) * row t η ℓ) =
      (exposureSum L β g r (fun ω A => ∀ i, Auxiliary170.rowLaw A i (ω (some i)))
        (fun ω A i => Auxiliary170.effective A i (ω (some i))) (fun _ => 0)
        (fun η A ℓ _ => ∏ i, if g.odd i then Auxiliary170.volumeMark L β (a (odd (half i))) (A i) *
          (t (half i) (pivotalDist (η i) (ℓ ((finRotate (2*k)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
          else (if half i = j then f else Auxiliary170.volumeMark L β (a (even (half i)))) (A i)) /
        ENNReal.ofReal (exposureUnit L β g (fun _ => 0))).toReal := by
  intro g r f
  have h := scale hb hζ a (family (a := a) (even j) c) t
  have ht : (fun η A ℓ v => (∏ i, (family (a := a) (even j) c i (A i) (v i) : ℝ≥0∞)) *
      row t η ℓ : LabelledTest (.cycle k) a) = fun η A ℓ v => (c (A (even j)) (v (even j)) : ℝ≥0∞) * row t η ℓ := by
    funext η A ℓ v; rw [single (a := a) (even j) c A v]
  rw [ht] at h; refine h.trans ?_
  unfold scaled Auxiliary170.raw
  have h0 : even (0 : Fin k) = 0 := by simp [even]
  erw [h0]; congr 4; funext η A ℓ v; erw [Auxiliary170.prod_pairs (m := k), Auxiliary170.prod_pairs (m := k)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : odd i ≠ even j := fun e => by
    have := congrArg Fin.val e; simp only [even,odd] at this; omega
  have he : half (even i) = i := by ext; simp [half,even]
  have he' : g.odd (even i) = false := by simp [g,ContactGraph.cycle,even]
  have ho : g.odd (odd i) = true := by simp [g,ContactGraph.cycle,odd]
  simp only [ite_apply,Auxiliary170.rowTest,he',ho,
    show (ContactGraph.cycle k).odd (even i) = false from he',
    show (ContactGraph.cycle k).odd (odd i) = true from ho,he,half_odd,
    ite_true,Bool.false_eq_true,ite_false,mul_one,moment _ _ _ hi]
  by_cases hij : i = j
  · subst i; simp [family,f]
  · have hn : even i ≠ even j := fun h => hij (he.symm.trans ((congrArg half h).trans
      (show half (even j) = j by ext; simp [half,even])))
    rw [ite_eq_right hij, moment _ _ _ hn]

private lemma paired_trace {a : Fin (2*k) → ℕ} {C ε : ℝ}
    (H : Trace L β k C) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hζ : 0 < zetaReal L β)
    (hn : 1 ≤ clockScale L β) (hk : 2700 ≤ 2*k) (ha : ∀ i, a i ≤ 2) (hs : (∑ i, a i) ≤ 4)
    (J : Finset (Fin k)) (y : Fin k → ℝ) (hJ : J.card ≤ 3)
    (hadj : ∀ j ∈ J, a (even j) = 0 ∧ a (even (j+1)) = 0 ∧ a (odd j) = 0 ∧ j+1 ∉ J)
    (hy : ∀ j, Auxiliary727.Small (y j)) (hy0 : ∀ j ∉ J, y j = 0) (he : 0 ≤ ε) (hd : ∀ j ∈ J, Diag L β (y j) ε)
    (l : Fin (2*k)) (hl : (ContactGraph.cycle k).odd l = false) (ha' : 0 < a l)
    (c : Cap (a l)) (hc : ∀ A v, c A v ≤ 1) (htr : ∀ A v t, c (t +ᵥ A) (fun i => t + v i) = c A v) :
    let t := fun j => test (clockScale L β) (y j)
    let G := exposureIe L β (.cycle k) (0 : Fin (2*k)) a
    let R := flowLambda L β ^ (-0.000001 : ℝ)
    IntegrableOn (fun w => density L β ha l c w * ∏ i, kernel (y i) w) {w | ‖w‖ ≤ R} omegaMeasure ∧
    |G (fun e A ℓ v => (c (A l) (v l) : ℝ≥0∞) * row t e ℓ) -
      ∫ w in {w | ‖w‖ ≤ R}, density L β ha l c w * ∏ i, kernel (y i) w ∂omegaMeasure| ≤
        C * (ε + flowLambda L β ^ (0.000002 : ℝ)) := by
  have hex : ∃ j, l = even j := by
    refine ⟨half l, Fin.ext ?_⟩
    simp [ContactGraph.cycle] at hl; simp only [even,half]; omega
  obtain ⟨j,rfl⟩ := hex; intro t G R
  have hn' : (∑ j, (a (even j) + a (odd j))) ≤ 4 := by
    rw [← show (∑ i, a i) = ∑ j, (a (even j) + a (odd j)) by
      rw [← (Auxiliary170.parityEquiv k).sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]; rfl]
    exact hs
  have ht := H (a ∘ even) (a ∘ odd) J t (fun _ => ⟨ha _,ha _⟩) hn' (by
    change 4 * (∑ j, (a (even j) + a (odd j))) + 1408 ≤ 2*k
    omega) hJ hadj (fun i v => Real.toNNReal_le_one.mpr (bounds hn (hy i) v).2)
      (fun i hi v => by unfold t; rw [hy0 i hi, test_one]) ε
      (fun i => kernel (y i)) he (fun i _ => ⟨ker_meas _, ker_bounds (hy i).1⟩) hd
  have hs' := (ht j (fun A => ENNReal.ofReal (mark (zetaReal L β) c A))
    ha' (mark_bound hc hζ) (fun A s => by rw [mark_shift htr]))
  unfold G; rw [mass_eq hb hζ (a := a) j c t]
  have hx (w : Space) : (∏ i, kernel (y i) w) = ∏ i ∈ J, kernel (y i) w :=
    (Finset.prod_subset (Finset.subset_univ J) (fun i _ hi => by rw [hy0 i hi,ker_one])).symm
  simp_rw [density_eq hb hζ ha j c, hx]
  exact ⟨hs'.1,hs'.2.2.1⟩

-- Resolve the clock positions, omitting exactly those whose test is one.
private lemma trace {a : Fin (2*k) → ℕ} {C ε : ℝ}
    (H : Trace L β k C) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hζ : 0 < zetaReal L β)
    (hn : 1 ≤ clockScale L β) (hk : 2700 ≤ 2*k) (ha : ∀ i, a i ≤ 2) (hs : (∑ i, a i) ≤ 4)
    {pos : Fin d ↪ Fin (2*k)} (hd : d ≤ 3) (s : Sites a pos)
    (l : Fin (2*k)) (hl : (ContactGraph.cycle k).odd l = false) (ha' : 0 < a l)
    (c : Cap (a l)) (hc : ∀ A v, c A v ≤ 1) (htr : ∀ A v t, c (t +ᵥ A) (fun i => t + v i) = c A v)
    (z : Fin d → ℝ) (hz : ∀ i, Auxiliary727.Small (z i)) (he : 0 ≤ ε) (hdiag : ∀ i, z i ≠ 0 → Diag L β (z i) ε) :
    let G := exposureIe L β (.cycle k) (0 : Fin (2*k)) a
    let R := flowLambda L β ^ (-(1 / 1000000 : ℝ))
    IntegrableOn (fun w => density L β ha l c w * ∏ i, kernel (z i) w) {w | ‖w‖ ≤ R} omegaMeasure ∧
    |G (fun η A ℓ v => (c (A l) (v l) : ℝ≥0∞) *
      (1 * ENNReal.ofReal (∏ i, clockTest (clockScale L β) (z i)
        (pivotalDist (η (pos i)) (ℓ ((finRotate (2*k)).symm (pos i))).2 (ℓ (pos i)).1)))) -
      ∫ w in {w | ‖w‖ ≤ R}, density L β ha l c w * ∏ i, kernel (z i) w ∂omegaMeasure| ≤
        C * (ε + flowLambda L β ^ (0.000002 : ℝ)) := by
  obtain ⟨p,hp,hj⟩ := paired hk s
  let y := Function.extend p z (fun _ => 0)
  have hy : ∀ i, y (p i) = z i := p.injective.extend_apply z _
  have hy0 : ∀ j ∉ Finset.univ.map p, y j = 0 := by
    intro j h; exact Function.extend_apply' z _ j (by simpa using h)
  let J := (Finset.univ.map p).filter (fun j => y j ≠ 0)
  have sub : J ⊆ Finset.univ.map p := Finset.filter_subset _ _
  have hj0 : ∀ j ∉ J, y j = 0 := fun j e => by
    by_contra hne; exact e (Finset.mem_filter.mpr ⟨by by_contra hn'; exact hne (hy0 j hn'), hne⟩)
  have hy' (j) : Auxiliary727.Small (y j) := by
    by_cases hm' : j ∈ Finset.univ.map p
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hm'; rw [hy]; exact hz i
    · rw [hy0 _ hm']; exact ⟨le_rfl,by norm_num⟩
  have HT := paired_trace H hb hζ hn hk ha hs J y ((Finset.card_le_card sub).trans (by simpa using hd))
    (fun j hj' => ⟨(hj j (sub hj')).1, (hj j (sub hj')).2.1, (hj j (sub hj')).2.2.1,
      fun e => (hj j (sub hj')).2.2.2 (sub e)⟩) hy' hj0 he (by
        intro j hmem; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (sub hmem)
        have hne := (Finset.mem_filter.mp hmem).2
        rw [hy] at hne ⊢; exact hdiag i hne) l hl ha' c hc htr
  have hr (w : Space) : (∏ j, kernel (y j) w) = ∏ i, kernel (z i) w := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map p))
      (fun j _ hj' => by rw [hy0 j hj', ker_one]), Finset.prod_map]
    simp only [hy]
  have heq (η ℓ) : row (fun j => test (clockScale L β) (y j)) η ℓ =
        1 * ENNReal.ofReal (∏ i, clockTest (clockScale L β) (z i)
          (pivotalDist (η (pos i)) (ℓ ((finRotate (2*k)).symm (pos i))).2 (ℓ (pos i)).1)) := by
    unfold row; erw [Auxiliary170.prod_pairs (m := k)]
    have hev (j : Fin k) : (ContactGraph.cycle k).odd (even j) = false := by
      simp [ContactGraph.cycle,even]
    have hod (j : Fin k) : (ContactGraph.cycle k).odd (odd j) = true := by
      simp [ContactGraph.cycle,odd]
    simp only [hev, hod, Bool.false_eq_true, ite_false, ite_true, half_odd, one_mul]
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map p))
      (fun j _ hj' => by rw [hy0 j hj', test_one, ENNReal.coe_one]), Finset.prod_map,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => (bounds hn (hz i) _).1)]
    exact Finset.prod_congr rfl fun i _ => by rw [hy, hp]; rfl
  dsimp only at HT
  rw [show (-0.000001 : ℝ) = -(1 / 1000000 : ℝ) by norm_num] at HT
  simp_rw [hr] at HT; intro G R; refine ⟨HT.1,le_trans (le_of_eq (congrArg abs (congrArg₂ (· - ·) ?_ rfl))) HT.2⟩
  apply congrArg G; funext η A ℓ v
  exact congrArg _ (heq η ℓ).symm

private def radial (ρ : Space → ℝ) (x : Fin d → ℝ) (w : Space) := ρ w * ∏ i, kernel (x i) w
private lemma integrable_radial {ρ : Space → ℝ} {μ : Measure Space} (hi : Integrable (ρ) μ)
    {x : Fin d → ℝ} (hx : ∀ i, Auxiliary727.Small (x i)) : Integrable (radial ρ x) μ := by
  refine hi.mul_bdd (c := 1) (Finset.measurable_prod Finset.univ (fun i _ => ker_meas (x i))).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (ker_bounds (hx i).1 w).1)]
  exact Finset.prod_le_one₀ (fun i _ => (ker_bounds (hx i).1 w).1)
    (fun i _ => (ker_bounds (hx i).1 w).2)
private lemma integral_gap {ρ : Space → ℝ} {μ : Measure Space} {B t : ℝ}
    (hp : ∀ w, 0 ≤ ρ w) (hi : Integrable ρ μ) (hB : (∫ w, ρ w ∂μ) ≤ B) (hd : d ≤ 3) (ht : 0 ≤ t) {x y : Fin d → ℝ}
    (hx : ∀ i, Auxiliary727.Small (x i)) (hy : ∀ i, Auxiliary727.Small (y i)) (h : ∀ i, |x i - y i| ≤ t) :
    |(∫ w, radial ρ x w ∂μ) - ∫ w, radial ρ y w ∂μ| ≤ B * (3*t) := by
  have hix := integrable_radial hi hx
  have hiy := integrable_radial hi hy
  rw [← integral_sub hix hiy]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hix.sub hiy).abs
    (hi.mul_const (3*t)) ?_).trans ?_)
  · intro w; change |radial ρ x w - radial ρ y w| ≤ _
    rw [radial, radial, ← mul_sub, abs_mul, abs_of_nonneg (hp w)]
    refine mul_le_mul_of_nonneg_left ((prod_gap hx hy h w Finset.univ).trans ?_) (hp w)
    simp only [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) ht
  · rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hB (by positivity)
private lemma sandwich {ρ : Space → ℝ} {μ : Measure Space} {B E t : ℝ}
    {A : (Fin d → ℝ) → ℝ} (hm : ∀ u v, (∀ i, Auxiliary727.Small (u i)) → (∀ i, Auxiliary727.Small (v i)) →
      u ≤ v → A v ≤ A u)
    (hp : ∀ w, 0 ≤ ρ w) (hB : A 0 + E ≤ B) (hd : d ≤ 3) (ht : 0 < t) (ht1 : t ≤ 1/2)
    (H : ∀ x : Fin d → ℝ, (∀ i, Auxiliary727.Small (x i)) → (∀ i, x i ≠ 0 → t ≤ x i) →
      Integrable (radial ρ x) μ ∧ |A x - ∫ w, radial ρ x w ∂μ| ≤ E)
    (z : Fin d → ℝ) (hz : ∀ i, Auxiliary727.Small (z i)) : |A z - ∫ w, radial ρ z w ∂μ| ≤ E + B * (3*t) := by
  have hzero := H 0 (fun _ => ⟨le_rfl, by simp⟩) (fun _ hn => (hn rfl).elim)
  have h0 : radial ρ (0 : Fin d → ℝ) = ρ := by funext w; simp [radial,ker_one]
  rw [h0] at hzero; have hi := hzero.1
  have hI : (∫ w, ρ w ∂μ) ≤ B := by linarith only [hB,(abs_le.mp hzero.2).1]
  let x (i : Fin d) := if t ≤ z i then z i else 0
  let y (i : Fin d) := max t (z i)
  have hx (i) : Auxiliary727.Small (x i) := by unfold x; split; exact hz i; exact ⟨le_rfl,by norm_num⟩
  have hy (i) : Auxiliary727.Small (y i) := ⟨ht.le.trans (le_max_left _ _),max_le ht1 (hz i).2⟩
  have h₁ := (H x hx (by intro i; unfold x; split <;> simp_all only [ne_eq, not_true_eq_false,
    false_implies, implies_true])).2
  have h₂ := (H y hy (fun _ _ => le_max_left _ _)).2
  have h₃ := integral_gap hp hi hI hd ht.le hx hz (by
    intro i; unfold x; split <;> rw [abs_le] <;> grind [Auxiliary727.Small])
  have h₄ := integral_gap hp hi hI hd ht.le hy hz (by
    intro i; unfold y; rw [abs_le]; grind [Auxiliary727.Small])
  have h₅ := hm x z hx hz (by intro i; unfold x; split; exact le_rfl; exact (hz i).1)
  have h₆ := hm z y hz hy (fun _ => le_max_right _ _)
  rw [abs_le]; constructor
  · linarith only [h₆,(abs_le.mp h₂).1,(abs_le.mp h₄).1]
  · linarith only [h₅,(abs_le.mp h₁).2,(abs_le.mp h₃).2]

omit [NeZero k] in
private lemma dpos (hb : (β : ℝ≥0∞) < criticalIntensity L) (hζ : 0 < zetaReal L β)
    {a : Fin (2*k) → ℕ} (ha : ∀ i, a i ≤ 2) (l : Fin (2*k)) (c : Cap (a l)) (w : Space) :
    0 ≤ density L β ha l c w := by
  have hp := (psi_bounds w).1
  simp only [density, scalar hb _ (mark_nonneg hζ c)]
  refine mul_nonneg (mul_nonneg (pow_nonneg hp _) ENNReal.toReal_nonneg)
    (Finset.prod_nonneg fun i _ => ?_)
  rw [weight_eq (ha i)]
  unfold weight; split_ifs <;> positivity

section FiniteExposure

open Auxiliary164.Ex (records readMarks exists_records Internal weight_eq)

private abbrev RecordedShape := Finset Site × Finset Bond
private abbrev EN (g : ContactGraph) := Option (Fin g.n) → Bond → Bool
private abbrev Effective (g : ContactGraph) := Fin g.n → Bond → Bool

private def exposureAtom {g : ContactGraph}
    (law : EN g → (Fin g.n → Finset Site) → Prop)
    (η : EN g → (Fin g.n → Finset Site) → Effective g)
    (S : Fin g.n → RecordedShape) : Set (EN g) :=
  {ω | law ω (fun i => (S i).1) ∧ ∀ i, records (S i).1 (S i).2 (η ω (fun j => (S j).1) i)}

private def atomWeights {g : ContactGraph} {a : Fin g.n → ℕ} (L : ℕ) (r : Fin g.n)
    (F : LabelledTest g a) (ℓ : Auxiliary663.Contacts g) (v : Auxiliary663.Marks a)
    (S : Fin g.n → RecordedShape) : ℝ≥0∞ :=
  if (0 : Site) ∈ (S r).1 then
    ((∏ e, if (ℓ e).1 ∈ (S (g.ends e).1).1 ∧ (ℓ e).2 ∈ (S (g.ends e).2).1
        then ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) *
      (∏ i, ∏ j, if v i j ∈ (S i).1 then (1 : ℝ≥0∞) else 0) *
      F (readMarks (fun i => (S i).2)) (fun i => (S i).1) ℓ v) / ((S r).1.card : ℝ≥0∞)
  else 0

private lemma exposure_atoms {g : ContactGraph} {a : Fin g.n → ℕ} {r : Fin g.n}
    (law : EN g → (Fin g.n → Finset Site) → Prop)
    (η : EN g → (Fin g.n → Finset Site) → Effective g)
    (F : LabelledTest g a) (hF : Internal F)
    (hm : ∀ S, MeasurableSet (exposureAtom law η S)) :
    exposureSum L β g r law η a F =
      ∑' ℓ, ∑' v, ∑' S : Fin g.n → RecordedShape,
        (Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β) (exposureAtom law η S) *
          atomWeights L r F ℓ v S := by
  let μ := Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β
  let c (A : Fin g.n → Finset Site) (B : Fin g.n → Finset Bond) :=
    Auxiliary164.Ex.coeff L r F A B
  have hmass :
      exposureSum L β g r law η a F =
        ∑' A, ∑' B, μ (exposureAtom law η (fun i => (A i, B i))) * c A B := by
    unfold exposureSum
    have he (ω : EN g) (A : Fin g.n → Finset Site) :
        (if law ω A ∧ (0 : Site) ∈ A r then labelledWeight L g a F (η ω A) A /
          (A r).card else 0) =
        ∑' B, (exposureAtom law η (fun i => (A i, B i))).indicator (fun _ => c A B) ω := by
      choose B hB using fun i => exists_records (A i) (η ω A i)
      rw [tsum_eq_single B]
      · by_cases hl : law ω A
        · have ha : ω ∈ exposureAtom law η (fun i => (A i, B i)) := ⟨hl, hB⟩
          rw [Set.indicator_of_mem ha, Auxiliary164.Ex.weight_eq L F hF _ A B hB]
          simp [c, Auxiliary164.Ex.coeff, hl]
        · rw [Set.indicator_of_notMem (fun h : ω ∈ exposureAtom law η (fun i => (A i,B i)) =>
            hl h.1)]
          rw [ite_eq_right (fun h => hl h.1)]
      · intro C hC
        apply Set.indicator_of_notMem
        intro h
        apply hC
        funext i
        exact Finset.ext fun e => ((h.2 i) e).trans (hB i e).symm
    let f (A : Fin g.n → Finset Site) (B : Fin g.n → Finset Bond) :=
      (exposureAtom law η (fun i => (A i, B i))).indicator (fun _ => c A B)
    have hf (A B) : Measurable (f A B) := measurable_const.indicator (hm _)
    have he' :
        (∫⁻ ω, ∑' (A : Fin g.n → Finset Site),
          if law ω A ∧ (0 : Site) ∈ A r then labelledWeight L g a F (η ω A) A /
            (A r).card else 0 ∂μ) = ∫⁻ ω, ∑' A, ∑' B, f A B ω ∂μ :=
      lintegral_congr (fun ω => tsum_congr (he ω))
    change _ = ∑' A, ∑' B, μ (exposureAtom law η (fun i => (A i, B i))) * c A B
    rw [he', lintegral_tsum (fun A => (Measurable.tsum (hf A)).aemeasurable)]
    refine tsum_congr fun A => ?_
    rw [lintegral_tsum (fun B => (hf A B).aemeasurable)]
    exact tsum_congr fun B => by rw [lintegral_indicator_const (hm _) _, mul_comm]
  rw [hmass]
  have hc (A : Fin g.n → Finset Site) (B : Fin g.n → Finset Bond) :
      c A B = ∑' ℓ, ∑' v, atomWeights L r F ℓ v (fun i => (A i, B i)) := by
    by_cases h : (0 : Site) ∈ A r
    · simp only [c, Auxiliary164.Ex.coeff, atomWeights, h, ite_true, labelledWeight, div_eq_mul_inv,
        ← ENNReal.tsum_mul_right]
    · simp [c, Auxiliary164.Ex.coeff, atomWeights, h]
  let t (A : Fin g.n → Finset Site) (B : Fin g.n → Finset Bond) ℓ v :=
    μ (exposureAtom law η (fun i => (A i, B i))) * atomWeights L r F ℓ v (fun i => (A i, B i))
  simp_rw [hc, ← ENNReal.tsum_mul_left]
  change (∑' A, ∑' B, ∑' ℓ, ∑' v, t A B ℓ v) = _
  have hswap₁ (A : Fin g.n → Finset Site) :
      (∑' B, ∑' ℓ, ∑' v, t A B ℓ v) = ∑' ℓ, ∑' B, ∑' v, t A B ℓ v := tsum_comm
  have hswap₂ (ℓ : Auxiliary663.Contacts g) (A : Fin g.n → Finset Site) :
      (∑' B, ∑' v, t A B ℓ v) = ∑' v, ∑' B, t A B ℓ v := tsum_comm
  simp_rw [hswap₁, hswap₂]
  rw [tsum_comm]
  refine tsum_congr fun ℓ => ?_
  rw [tsum_comm]
  refine tsum_congr fun v => ?_
  let pair : ((Fin g.n → Finset Site) × (Fin g.n → Finset Bond)) ≃ (Fin g.n → RecordedShape) :=
    ⟨fun u i => (u.1 i, u.2 i), fun S => (fun i => (S i).1, fun i => (S i).2),
      fun _ => rfl, fun _ => rfl⟩
  rw [← pair.tsum_eq, tsum_prod']
  rfl
private lemma atomWeights_mono {g : ContactGraph} {a : Fin g.n → ℕ} {r : Fin g.n}
    (F : LabelledTest g a) (ℓ : Auxiliary663.Contacts g) (v : Auxiliary663.Marks a)
    {S T : Fin g.n → RecordedShape} (hST : S ≤ T) (hr : (S r).1 = (T r).1)
    (hF : (∀ i j, v i j ∈ (S i).1) →
      F (readMarks fun i => (S i).2) (fun i => (S i).1) ℓ v ≤
        F (readMarks fun i => (T i).2) (fun i => (T i).1) ℓ v) :
    atomWeights L r F ℓ v S ≤ atomWeights L r F ℓ v T := by
  by_cases hroot : (0 : Site) ∈ (S r).1
  · simp only [atomWeights, hroot, ← hr, ite_true]
    by_cases hm : ∀ i j, v i j ∈ (S i).1
    · have hm' (i j) : v i j ∈ (T i).1 := (hST i).1 (hm i j)
      simp only [hm, hm', ite_true, Finset.prod_const_one, mul_one]
      apply ENNReal.div_le_div_right
      refine mul_le_mul' (Finset.prod_le_prod fun i _ => ?_) (hF hm)
      split_ifs with hs ht ht
      · exact le_rfl
      · exact (ht ⟨(hST _).1 hs.1, (hST _).1 hs.2⟩).elim
      · exact zero_le
      · exact le_rfl
    · push Not at hm
      obtain ⟨i,j,h⟩ := hm
      rw [show (∏ i, ∏ j, if v i j ∈ (S i).1 then (1 : ℝ≥0∞) else 0) = 0 from
        Finset.prod_eq_zero (Finset.mem_univ i)
          (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right h))]
      simp
  · simpa only [atomWeights, hroot, ← hr, ite_false] using
      (le_rfl : (0 : ℝ≥0∞) ≤ 0)
private lemma atomWeights_contact {g : ContactGraph} {a : Fin g.n → ℕ} {r : Fin g.n}
    (F : LabelledTest g a) (ℓ : Auxiliary663.Contacts g) (v : Auxiliary663.Marks a)
    {S : Fin g.n → RecordedShape} (h : atomWeights L r F ℓ v S ≠ 0) (e : Fin g.m) :
    (ℓ e).1 ∈ (S (g.ends e).1).1 ∧ (ℓ e).2 ∈ (S (g.ends e).2).1 := by
  by_contra hn
  have hprod : (∏ j, if (ℓ j).1 ∈ (S (g.ends j).1).1 ∧ (ℓ j).2 ∈ (S (g.ends j).2).1
        then ENNReal.ofReal (interaction L ((ℓ j).2 - (ℓ j).1)) else 0) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right hn)
  apply h
  simp [atomWeights, hprod]
private def distinctCells {m : ℕ} (D : Set Site) (A : Fin m → RecordedShape) :
    Set (Bond → Bool) :=
  {ω | Function.Injective (fun i => (A i).1) ∧ ∀ i, ω ∈ Auxiliary164.Ex.cell D (A i).1 (A i).2}
private theorem measurable_distinctCells {m : ℕ} (D : Set Site) (A : Fin m → RecordedShape) :
    MeasurableSet (distinctCells D A) := by
  unfold distinctCells
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun i => Auxiliary164.Ex.meas_cell ..)

/-- The complete internal records of the first parity are independent of cluster exposures outside
their union. -/
private lemma independent_halves {m : ℕ} (B C : Fin m → RecordedShape) :
    let U := Finset.univ.biUnion fun i => (B i).1
    let μ := percolationMeasure L β
    μ (distinctCells Set.univ B ∩ distinctCells (Set.univ \ (U : Set Site)) C) =
      μ (distinctCells Set.univ B) * μ (distinctCells (Set.univ \ (U : Set Site)) C) := by
  intro U μ
  let touch : Set Bond := {e | ∃ x ∈ U, x ∈ e.1}
  refine Auxiliary218.indep_percolation L β (S := touch) (T := touchᶜ) disjoint_compl_right
    (measurable_distinctCells _ _) (measurable_distinctCells _ _) ?_ ?_
  · intro ω σ h
    have transfer (ω σ : Bond → Bool) (h : ∀ e ∈ touch, ω e = σ e) :
        ω ∈ distinctCells Set.univ B → σ ∈ distinctCells Set.univ B := by
      rintro ⟨hd, hc⟩
      refine ⟨hd, fun i => ?_⟩
      have hB : (B i).1 ⊆ U := Finset.subset_biUnion_of_mem (fun j => (B j).1) (Finset.mem_univ i)
      obtain ⟨-, hs, hm⟩ := hc i
      simp only [Auxiliary164.Ex.cut_all] at hs hm
      have hp : Auxiliary164.Ex.pick (B i).1 ∈ (B i).1 := by
        exact SetLike.mem_coe.mp (hs ▸ mem_cluster_self ω (Auxiliary164.Ex.pick (B i).1))
      have hcl := (Auxiliary59.cluster_eq_of_agree_touching (B i).1 (Auxiliary164.Ex.pick (B i).1) hp ω σ
        (fun e ⟨x, hx, hxe⟩ => h e ⟨x, hB hx, hxe⟩)).mp hs
      refine ⟨Set.mem_univ _, by rwa [Auxiliary164.Ex.cut_all], ?_⟩
      rw [Auxiliary164.Ex.cut_all]
      intro e
      rw [hm e]
      by_cases hi : ∀ x ∈ e.1, x ∈ (B i).1
      · obtain ⟨x, hx⟩ : ∃ x, x ∈ e.1 := Sym2.inductionOn e.1 fun x y => ⟨x, Sym2.mem_mk_left x y⟩
        rw [h e ⟨x, hB (hi x hx), hx⟩]
      · simp [hi]
    exact ⟨transfer _ _ h, transfer _ _ (fun e he => (h e he).symm)⟩
  · intro ω σ h
    have he : Auxiliary164.Ex.cut (Set.univ \ (U : Set Site)) ω =
        Auxiliary164.Ex.cut (Set.univ \ (U : Set Site)) σ := by
      funext e
      unfold Auxiliary164.Ex.cut
      split_ifs with he
      · exact h e (fun ⟨x, hx, hxe⟩ => (he x hxe).2 hx)
      · rfl
    simp only [distinctCells, Set.mem_ofPred_eq, Auxiliary164.Ex.cell, he]
end FiniteExposure
private lemma intensity {θ : UnitAddTorus (Fin 6)} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hp : 0 < (β : ℝ)) (hs : Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ)) :
    let τ := fun t : ℝ => chiReal L t * phi L t.toNNReal θ
    DifferentiableAt ℝ τ (β : ℝ) ∧ deriv τ (β : ℝ) / (flowG L β * chiReal L β ^ 2) =
      (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re := by
  intro τ
  have h := (Auxiliary825.hasDerivWithinAt_marked hL hβ (g := fun z => (mFourier z θ).re)
    (fun z => Auxiliary23.abs_re_mFourier_le θ z)).hasDerivAt (Ici_mem_nhds hp)
  have heq : τ =ᶠ[𝓝 (β : ℝ)] (fun t => ∑' z, (twoPoint L t.toNNReal z).toReal * (mFourier z θ).re) := by
    filter_upwards [(isOpen_lt (ENNReal.continuous_coe.comp continuous_real_toNNReal)
      continuous_const).mem_nhds (show (Real.toNNReal (β : ℝ) : ℝ≥0∞) < criticalIntensity L by simpa)] with t ht
    have hs' : ENNReal.ofReal t < criticalIntensity L := ht
    unfold τ; rw [Auxiliary23.phi_eq_tsum ht,chiReal_coe]; exact mul_div_cancel₀ _ (chiReal_pos hs').ne'
  have hτ := h.congr_of_eventuallyEq heq; refine ⟨hτ.differentiableAt,?_⟩
  rw [hτ.deriv, Complex.re_tsum hs, ← tsum_div_const]; refine tsum_congr fun z => ?_
  rw [smul_eq_mul, Complex.re_ofReal_mul, sigmaLaw, div_mul_eq_mul_div]; rfl
private lemma derivative_profile_at {θ : UnitAddTorus (Fin 6)}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hp : 0 < (β : ℝ))
    (hσ : Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ))
    {ε : ℝ} (hε : |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| +
      |(∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re / phi L β θ ^ 2 - 1| ≤ ε) :
    let τ := fun t : ℝ => chiReal L t * phi L t.toNNReal θ
    DifferentiableAt ℝ τ (β : ℝ) ∧
      |deriv τ (β : ℝ) / (flowG L β * chiReal L β ^ 2) - F22.psiAtFrequency L β θ ^ 2| ≤ 2 * ε := by
  obtain ⟨h₁,h₂⟩ := intensity hL hb hp hσ
  refine ⟨h₁, ?_⟩
  rw [h₂, F22.psiAtFrequency, Auxiliary138.point_profile]
  obtain ⟨_,hφ,h₀,h₃⟩ := phi_bounds hL hb θ
  have hw := attachment_profile_error (h₀.trans_le h₃) hφ
    (ψ := (1 + (torusFreqNorm θ * corrLength L β)^2/12)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
    (ω := (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re)
  simp only [inv_inv, sub_add_eq_sub_sub] at hw
  linarith only [hw,hε,abs_nonneg ((∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re / phi L β θ ^ 2 - 1)]

end
end Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB
end Z6
