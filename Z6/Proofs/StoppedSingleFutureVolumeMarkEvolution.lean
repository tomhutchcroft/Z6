module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Proofs.StoppedSingleFutureVolumeMarkEvolutionAux

/-! # Stopped single future volume mark evolution -/

public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
open Auxiliary1189

namespace Auxiliary1189
open Auxiliary52 (Site wgt)
noncomputable section

/-- Comparison with the exponential supersolution of the scalar evolution.
The strict margin comes from using three times the forcing bound. -/
private theorem barrier {a b q : ℝ} (hab : a ≤ b) (hq : 0 < q)
    (u r v τ J : ℝ → ℝ) (ha : u a ≤ 2)
    (ht : ∀ x ∈ Icc a b, HasDerivWithinAt τ (J x) (Ici a) x)
    (hu : ∀ x ∈ Icc a b, HasDerivWithinAt u
      (J x * (r x - (1 + v x) * u x)) (Ici a) x)
    (hb : ∀ x ∈ Icc a b, 0 < J x ∧ r x ≤ q ∧ |v x| ≤ 1/2) :
    u b ≤ 2 * Real.exp (-(τ b - τ a) / 2) + 3*q := by
  let B := fun x => 2 * Real.exp (-(τ x - τ a) / 2) + 3*q
  let B' := fun x => J x * (-Real.exp (-(τ x - τ a) / 2))
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivWithinAt B (B' x) (Ici a) x := by
    have h := (((((ht x hx).sub_const (τ a)).neg.div_const 2).exp).const_mul 2).add_const (3*q)
    apply h.congr_deriv
    simp only [B', Pi.neg_apply]
    ring
  have h0 : u a ≤ B a := by
    simp only [B, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
    linarith
  refine image_le_of_deriv_right_lt_deriv_boundary'
    (fun x hx => ((hu x hx).mono Icc_subset_Ici_self).continuousWithinAt)
    (fun x hx => (hu x (Ico_subset_Icc_self hx)).mono (Ici_subset_Ici.mpr hx.1))
    h0 (fun x hx => ((hd x hx).mono Icc_subset_Ici_self).continuousWithinAt)
    (fun x hx => (hd x (Ico_subset_Icc_self hx)).mono (Ici_subset_Ici.mpr hx.1))
    ?_ (right_mem_Icc.mpr hab)
  intro x hx he
  obtain ⟨hp, hr, hv⟩ := hb x (Ico_subset_Icc_self hx)
  dsimp only [B']
  rw [he]
  apply mul_lt_mul_of_pos_left _ hp
  have hn : 0 < B x := by unfold B; positivity
  have h := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1 + v x by linarith [(abs_le.mp hv).1]) hn.le
  dsimp only [B] at h ⊢
  linarith

private abbrev Shapes := Finset (Finset Site)
private abbrev test (S : Shapes) (w f : Finset Site → ℝ) := ∑ A ∈ S, w A * f A

variable {L : ℕ} {s t : ℝ≥0}

private theorem finite_norm (L : ℕ) (s : ℝ≥0) (S : Shapes) (f : Finset Site → ℝ) :
    (∑ A ∈ S, wgt L s A * ENNReal.ofReal |f A|) =
      ENNReal.ofReal (∑ A ∈ S, (wgt L s A).toReal * |f A|) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))]
  apply Finset.sum_congr rfl
  intro A _
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Auxiliary52.wgt_finite L s A)]

private theorem test_le (S : Shapes) {w : Finset Site → ℝ}
    (hw : ∀ A, |w A| ≤ (wgt L s A).toReal)
    (f : Finset Site → ℝ) {B : ℝ} (hB : 0 ≤ B) (hf : N L s f ≤ ENNReal.ofReal B) :
    test S w f ≤ B := by
  rw [norm_sum] at hf
  have h := (sum_le_tsum S).trans hf
  rw [finite_norm] at h
  refine le_trans (Finset.sum_le_sum fun A _ => ?_) ((ENNReal.ofReal_le_ofReal_iff hB).mp h)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hw A) (abs_nonneg _)

private theorem norm_of_tests (f : Finset Site → ℝ) (B : ℝ)
    (h : ∀ (S : Shapes) (w : Finset Site → ℝ), (∀ A, |w A| ≤ (wgt L s A).toReal) →
      test S w f ≤ B) : N L s f ≤ ENNReal.ofReal B := by
  rw [norm_sum, tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let w := fun A => if 0 ≤ f A then (wgt L s A).toReal else -(wgt L s A).toReal
  have hw (A) : |w A| ≤ (wgt L s A).toReal := by
    unfold w
    split <;> simp only [abs_neg, abs_of_nonneg ENNReal.toReal_nonneg, le_refl]
  rw [finite_norm]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (Finset.sum_le_sum fun A _ => ?_) (h S w hw)
  unfold w
  split
  · next hA => rw [abs_of_nonneg hA]
  · next hA => rw [abs_of_neg (not_le.mp hA), neg_mul, mul_neg]

private def deviation (L : ℕ) (s t : ℝ≥0) (A : Finset Site) := (U L s t A).toReal - 1
private def forcing (L : ℕ) (s t : ℝ≥0) (S : Shapes) (w : Finset Site → ℝ) :=
  test S w (fun A => D L s t A - 1) + test S w (P L s t (err L t)) +
    test S w (fun _ => -vRate L t)

private theorem test_derivative (hL : 1 ≤ L) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (S : Shapes) {w : Finset Site → ℝ}
    (hw : ∀ A, |w A| ≤ (wgt L s A).toReal) :
    HasDerivWithinAt (fun x : ℝ => test S w (deviation L s x.toNNReal))
      (flowG L t * chiReal L t * (forcing L s t S w -
        (1 + vRate L t) * test S w (deviation L s t))) (Ici (s : ℝ)) t := by
  let d := fun A => w A * (flowG L t * chiReal L t *
    (D L s t A + P L s t (err L t) A - (1 + vRate L t) * (U L s t A).toReal))
  have hd (A : Finset Site) (_ : A ∈ S) :
      HasDerivWithinAt (fun x : ℝ => w A * deviation L s x.toNNReal A) (d A) (Ici (s : ℝ)) t := by
    by_cases hA : wgt L s A = 0
    · have h0 := hw A
      rw [hA, ENNReal.toReal_zero, abs_nonpos_iff] at h0
      simp only [d, h0, zero_mul]
      exact hasDerivWithinAt_const _ _ _
    · exact (((derivative hL hst ht A (Auxiliary52.wgt_nonempty hA)).2.2).sub_const 1).const_mul _
  apply (HasDerivWithinAt.fun_sum hd).congr_deriv
  simp only [forcing, test, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A _
  dsimp only [d, deviation]
  ring

private theorem norm_const (hs : (s : ℝ≥0∞) < criticalIntensity L) (c : ℝ) :
    N L s (fun _ => c) ≤ ENNReal.ofReal |c| := by
  have h := Auxiliary2967.vb_one hs
  rw [vb_sum hs] at h
  simp only [mul_one] at h
  rw [norm_sum, ENNReal.tsum_mul_right, h, one_mul]

private theorem terminal (hL : 1 ≤ L) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {h r E : ℝ}
    (hh : flowTime L t - flowTime L s = h) (hr : 0 < r) (hE : 0 < E)
    (hb : ∀ b : ℝ≥0, s ≤ b → b ≤ t →
      |vRate L b| ≤ 1/2 ∧ |vRate L b| ≤ 14*r ∧
      N L s (fun A => D L s b A - 1) ≤ ENNReal.ofReal (2*h*r) ∧
      N L s (P L s b (err L b)) ≤ ENNReal.ofReal (E*r)) :
    N L s (fun A => (U L s t A).toReal - 1) ≤
      ENNReal.ofReal (2 * Real.exp (-h/2) + 3*(2*h*r + E*r + 14*r)) := by
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hh0 : 0 ≤ h := hh ▸ sub_nonneg.mpr (time_mono hst ht)
  apply norm_of_tests
  intro S w hw
  let u := fun x : ℝ => test S w (deviation L s x.toNNReal)
  let p := fun x : ℝ => forcing L s x.toNNReal S w
  let J := fun x => flowG L x * chiReal L x
  let q := 2*h*r + E*r + 14*r
  have h0 : u s ≤ 2 := by
    rw [show u s = test S w (deviation L s s) by simp only [u, Real.toNNReal_coe]]
    exact test_le S hw _ (by norm_num) (initial hs)
  have hd (x : ℝ) (hx : x ∈ Icc (s : ℝ) (t : ℝ)) :
      HasDerivWithinAt (flowTime L) (J x) (Ici (s : ℝ)) x ∧
      HasDerivWithinAt u (J x * (p x - (1 + vRate L x) * u x)) (Ici (s : ℝ)) x ∧
      0 < J x ∧ p x ≤ q ∧ |vRate L x| ≤ 1/2 := by
    obtain ⟨hsx, hxt, heq⟩ := intensity_mem hx
    have hxc := (ENNReal.coe_le_coe.mpr hxt).trans_lt ht
    obtain ⟨hv, hv', hD, hP⟩ := hb _ hsx hxt
    have hd := (scale_derivative hL hxc).2.mono (Ici_subset_Ici.mpr s.coe_nonneg)
    have hu := test_derivative hL hsx hxc S hw
    have hp := jacobian_pos hL hxc
    rw [heq] at hd hu hp hv
    refine ⟨hd, hu, hp, ?_, hv⟩
    have hc := test_le S hw _ (abs_nonneg _) (norm_const hs (-vRate L (x.toNNReal : ℝ)))
    rw [abs_neg] at hc
    exact add_le_add (add_le_add (test_le S hw _ (by positivity) hD)
      (test_le S hw _ (by positivity) hP)) (hc.trans hv')
  have h1 := barrier (a := (s : ℝ)) (b := (t : ℝ)) hst (show 0 < q by unfold q; positivity)
    u p (vRate L) (flowTime L) J h0 (fun x hx => (hd x hx).1)
    (fun x hx => (hd x hx).2.1) (fun x hx => (hd x hx).2.2)
  rw [hh] at h1
  simp only [u, Real.toNNReal_coe] at h1
  exact h1

private abbrev errConst (B : ℝ) := 6 * (1 + B) + 2
private abbrev finalConst (B : ℝ) := 3 * (errConst B + 16)

private theorem window (hL : 1 ≤ L) (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {h r B : ℝ} (hh : flowTime L t - flowTime L s = h) (hr : 0 < r) (hB : 0 < B)
    (hlocal : ∀ b : ℝ≥0, s ≤ b → b ≤ t →
      |gRate L b| ≤ 1/2 ∧ |vRate L b| ≤ 1/2 ∧ |vRate L b| ≤ 14*r ∧
      eta1 L b + eta2 L b ≤ ENNReal.ofReal (2*r^2) ∧
      (volumeMoment L b 3).toReal / (chiReal L b * zetaReal L b ^ 2) ≤ B)
    (hD : ∀ b : ℝ≥0, s ≤ b → b ≤ t →
      (∀ u : ℝ≥0, s ≤ u → u ≤ b → |gRate L u| ≤ 1/2) →
      IntervalIntegrable (dIntegrand L) volume (s : ℝ) (b : ℝ) ∧
      N L s (fun A => D L s b A - 1) ≤ ENNReal.ofReal
        (∫ x in (s : ℝ)..(b : ℝ), dIntegrand L x)) :
    (∀ b : ℝ≥0, s ≤ b → b ≤ t → N L s (P L s b (err L b)) ≤ ENNReal.ofReal (finalConst B * r)) ∧
    N L s (fun A => (U L s t A).toReal - 1) ≤
      ENNReal.ofReal (2 * Real.exp (-h / 2) + finalConst B * (1 + h) * r) ∧
    N L s (fun A => D L s t A - 1) ≤ ENNReal.ofReal (finalConst B * (1 + h) * r) := by
  have hh0 : 0 ≤ h := hh ▸ sub_nonneg.mpr (time_mono hst ht)
  have hE : 0 < errConst B := by unfold errConst; positivity
  have hb (b : ℝ≥0) (hsb : s ≤ b) (hbt : b ≤ t) :
      |vRate L b| ≤ 1/2 ∧ |vRate L b| ≤ 14*r ∧
      N L s (fun A => D L s b A - 1) ≤ ENNReal.ofReal (2*h*r) ∧
      N L s (P L s b (err L b)) ≤ ENNReal.ofReal (errConst B*r) := by
    have hbc := (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
    obtain ⟨_, hv, hv', he, hz⟩ := hlocal b hsb hbt
    obtain ⟨hi, hd⟩ := hD b hsb hbt fun u hsu hub => (hlocal u hsu (hub.trans hbt)).1
    refine ⟨hv, hv', D_bound hL hsb hbc hr ?_ ?_ hi hd,
      error_bound hL hsb hbc hr hv' he hz⟩
    · rw [← hh]
      exact sub_le_sub (time_mono hbt ht) le_rfl
    · intro u hsu hub
      exact (le_add_right le_rfl).trans (hlocal u hsu (hub.trans hbt)).2.2.2.1
  have hc : 3 * (2*h*r + errConst B*r + 14*r) ≤ finalConst B * (1 + h) * r := by
    unfold finalConst
    linarith [show 0 ≤ h*r by positivity, show 0 ≤ errConst B*h*r by positivity]
  refine ⟨?_, (terminal hL hst ht hh hr hE hb).trans
    (ENNReal.ofReal_le_ofReal (by linarith)), ?_⟩
  · intro b hsb hbt
    refine (hb b hsb hbt).2.2.2.trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_right _ hr.le
    unfold finalConst
    linarith
  · refine (hb t hst le_rfl).2.2.1.trans (ENNReal.ofReal_le_ofReal ?_)
    linarith [show 0 ≤ h*r by positivity, show 0 ≤ errConst B*r by positivity]

end
end Auxiliary1189

set_option linter.unusedVariables false in
/-- S is represented by its earlier intensity. The lookback length is 10(n+1) log(1/d), equivalent
to the paper's definition of y. The norms use the cluster marginal of rootedLaw. The terminal
derivative is expressed in intensity, right-sided at the initial time. -/
theorem stopped_single_future_volume_mark_evolution_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (_instF : Fintype Λ) (_instD : DecidableEq Λ) (J : Sym2 Λ → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (hβ : 0 ≤ β),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_future_volume_transport : ∀ (κ : ℝ) (hκ : κ < 1),
  ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
    let Site := Fin 6 → ℤ
    let seedLaw := fun (b c : ℝ≥0) =>
      (percolationMeasure L c).prod (percolationMeasure L (c - b))
    let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
    let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
    let Ppos := fun b c (f : Set Site → ℝ≥0∞) (A : Finset Site) =>
      susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
        ∫⁻ q, ((later A q).encard : ℝ≥0∞) * f (later A q) ∂seedLaw b c
    let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
      (chiReal L b / (chiReal L c * A.card)) •
        ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
    let Pc := fun (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) =>
      (chiReal L b / (chiReal L c * A.card)) •
        ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw b c
    let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
    (∀ A : Finset Site, A.Nonempty → Ppos βs βt 1 A = seedSpatialMoment L βs βt 0 A) ∧
    (∀ f : Set Site → ℝ≥0∞, Measurable f →
      (∀ A : Finset Site, A.Nonempty →
        Ppos βs βt 0 A = 0 ∧
        (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → Ppos βs βt f A ≤ Ppos βs βt g A) ∧
        ∀ g : Set Site → ℝ≥0∞, Measurable g →
          Ppos βs βt (f + g) A = Ppos βs βt f A + Ppos βs βt g A) ∧
      (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt → ∀ A : Finset Site, A.Nonempty →
        Ppos βs βl (finLift (Ppos βl βt f)) A = Ppos βs βt f A) ∧
      volumeBiased L βs (finLift (Ppos βs βt f)) = volumeBiased L βt f) ∧
    (∀ f : Set Site → ℂ, Integrable (fun q => f q.1) (rootedLaw L βt) →
      Integrable (fun q => finLift (Pc βs βt f) q.1) (rootedLaw L βs) ∧
      (∫ q, finLift (Pc βs βt f) q.1 ∂rootedLaw L βs) =
        ∫ q, f q.1 ∂rootedLaw L βt) ∧
    (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : Set Site → ℂ,
      MemLp (fun q => f q.1) p (rootedLaw L βt) →
      (∀ᵐ q ∂rootedLaw L βs, ∀ A : Finset Site, (A : Set Site) = q.1 →
        Integrable (fun w => ((later A w).encard : ℝ≥0∞).toReal • f (later A w))
          (seedLaw βs βt)) ∧
      eLpNorm (fun q => finLift (Pc βs βt f) q.1) p (rootedLaw L βs) ≤
        Dinf ^ (1 - (p⁻¹).toReal) * eLpNorm (fun q => f q.1) p (rootedLaw L βt)) ∧
    (∀ (θ : UnitAddTorus (Fin 6)) (A : Finset Site), A.Nonempty →
      let X := fourierMark θ
      let J := fun b : ℝ =>
        (flowG L b * chiReal L b * (phi L βt θ / phi L b.toNNReal θ)) •
          Pc βs b.toNNReal (markResidual L b.toNNReal θ) A
      Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • X (later A q)) (seedLaw βs βt) ∧
      (∀ b : ℝ≥0, βs ≤ b → b ≤ βt →
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • markResidual L b θ (later A q))
          (seedLaw βs b)) ∧
      IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
      Pc βs βt X A = (phi L βt θ / phi L βs θ) • X (A : Set Site) +
        ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
    ((∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
      Dinf ≤ ENNReal.ofReal (C / flowG L βs) ∧
      (let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
      ∀ A : Finset Site, A.Nonempty →
        Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • err βt (later A q))
          (seedLaw βs βt) ∧
        HasDerivWithinAt (fun b : ℝ => D βs b.toNNReal A)
          (flowG L βt * chiReal L βt * P βs βt (err βt) A) (Set.Ici (βs : ℝ)) (βt : ℝ) ∧
        let J := fun b : ℝ => flowG L b * chiReal L b * P βs b.toNNReal (err b.toNNReal) A
        IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
        D βs βt A - 1 = ∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
      (let J := fun b : ℝ => flowG L b * chiReal L b * Real.sqrt ((eta1 L b.toNNReal).toReal)
      let e := fun (p : Set Site × Site) => finLift (fun A => D βs βt A - 1) p.1
      IntervalIntegrable J volume (βs : ℝ) (βt : ℝ) ∧
      eLpNorm e 1 (rootedLaw L βs) ≤ ENNReal.ofReal (∫ b in (βs : ℝ)..(βt : ℝ), J b) ∧
      eLpNorm e 2 (rootedLaw L βs) ≤
        ENNReal.ofReal (C * (∫ b in (βs : ℝ)..(βt : ℝ), J b) / Real.sqrt (flowG L βs)))))
    (h_stopped_low_normalized_volume_moments : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 3 ≤ k → k ≤ 6 → z βt k ≤ C)
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_stopped_future_volume_marks : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let Site := Fin 6 → ℤ
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
      let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
        ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
      let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
        susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
          ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
      ∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧ flowTime L βs = s ∧
        chiReal L βs = d ^ (10 * (n + 1)) * chiReal L βt ∧
        ∀ i : ℕ,
          (∀ A : Finset Site, A.Nonempty →
            (∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw βs βt) < ⊤) ∧
          volumeBiased L βs (finLift (U βs βt i)) = ENNReal.ofReal (z βt (i + 1)))
    (h_box_truncation : ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)))
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0)
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
      susceptibility L β ≤ ENNReal.ofReal C ∧
      (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
      (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
          ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
          ∂percolationMeasure L β) atTop (𝓝 0)))
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      ∀ βs : ℝ≥0, flowTime L βs = s →
        let Site := Fin 6 → ℤ
        let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
        let D := fun (b c : ℝ≥0) => (seedSpatialMoment L b c 0)
        let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
          (chiReal L b / (chiReal L c * A.card)) *
            ∫ q, ((later A q).encard : ℝ≥0∞).toReal * f (later A q) ∂seedLaw b c
        let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 2 A - 1 +
          2 * normalizedVolume L b (A : Set Site) * (attachRate L b 1 A - 1))
        let U1 := fun c A => (U βs c 1 A).toReal
        let D0 := fun c A => (D βs c A).toReal
        (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt →
          (∀ A : Finset Site, A.Nonempty →
            U βs βl 1 A < ⊤ ∧
            Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal * err βl (later A q))
              (seedLaw βs βl) ∧
            HasDerivWithinAt (fun b : ℝ => U1 b.toNNReal A)
              (flowG L βl * chiReal L βl *
                (D0 βl A + P βs βl (err βl) A - (1 + vRate L βl) * U1 βl A))
              (Set.Ici (βs : ℝ)) (βl : ℝ)) ∧
          eLpNorm (fun q => finLift (P βs βl (err βl)) q.1) 1 (rootedLaw L βs) ≤
            ENNReal.ofReal (C * Real.sqrt d)) ∧
        eLpNorm (fun q => finLift (fun A => U1 βt A - 1) q.1) 1 (rootedLaw L βs) ≤
          ENNReal.ofReal (2 * Real.exp (-h / 2) + C * (1 + h) * Real.sqrt d) ∧
        eLpNorm (fun q => finLift (fun A => D0 βt A - 1) q.1) 1 (rootedLaw L βs) ≤
          ENNReal.ofReal (C * (1 + h) * Real.sqrt d) := by
  
  -- incorporate the finite generator and the box and tail arguments.
  clear h_merger_generator_deriv h_box_truncation h_subcritical_uniform_integrability
  let W := 10 * ((n : ℝ) + 1)
  obtain ⟨_, _, Ct, hCt, _, _, _, _, Lw, hwin⟩ :=
    h_stopped_scale_window W 1 (by unfold W; positivity) zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Cz, hCz, Lz, hlow⟩ := h_stopped_low_normalized_volume_moments δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Lm, hmarks⟩ := h_stopped_future_volume_marks n δ M c₀ K K' hc₀ hc₀1
  obtain ⟨_, _, htrans⟩ := h_future_volume_transport (1/2) (by norm_num)
  obtain ⟨La, hlarge⟩ := Auxiliary2967.eventually_entry_large (100*Ct)
  let B := max Cz (K' 3)
  have hB : 0 < B := hCz.trans_le (le_max_left _ _)
  refine ⟨finalConst B, by unfold finalConst errConst; positivity,
    max 1 (max Lw (max Lz (max Lm La))), ?_⟩
  intro L hLL T H βt ht ht0 htT d h s βs hs
  simp only [max_le_iff] at hLL
  obtain ⟨hL, hw, hz, hm, ha⟩ := hLL
  have hbig := hlarge L ha
  have hpos : 0 < entryS0 L / 2 := lt_of_lt_of_le (by positivity) hbig
  obtain ⟨b, hbt, hb0, hb, _⟩ := hmarks L hm T H βt ht ht0 htT
  have hs0 : entryS0 L / 2 ≤ flowTime L βs := hb0.trans (hb.trans hs.symm).le
  have hst : βs ≤ βt := by
    have he : βs = b := Auxiliary64.eq_of_flowTime_eq hL (fun _ hc => (moment_generator hL hc).2.1)
      ((ENNReal.coe_le_coe.mpr hbt).trans_lt ht) (hpos.trans_le hs0) (hs.trans hb.symm)
    exact he ▸ hbt
  have hh : flowTime L βt - flowTime L βs = h := by rw [hs]; exact sub_sub_cancel _ _
  obtain ⟨_, hw1, hw2⟩ := hwin L hw T H
  have hw3 := (hw1 βt ht ht0 htT).2.2.2.1
  have htHalf := hs0.trans (time_mono hst ht)
  have htBounds := hw2 βt ht htHalf htT
  have hd : 0 < d := flowLambda_pos hL (show 0 < (βt : ℝ) by linarith [htBounds.1])
    (by simpa using ht)
  have hd' : d ≤ 1/100 := by
    have hle : 100*Ct ≤ Ct/d := hbig.trans (htHalf.trans htBounds.2.2.1)
    rw [le_div_iff₀ hd] at hle
    apply (mul_le_mul_iff_right₀ hCt).mp
    linarith
  let r := Real.sqrt d
  have hr : 0 < r := Real.sqrt_pos.mpr hd
  have hr2 : r^2 = d := Real.sq_sqrt hd.le
  have hlocal (u : ℝ≥0) (hsu : βs ≤ u) (hut : u ≤ βt) :
      |gRate L u| ≤ 1/2 ∧ |vRate L u| ≤ 1/2 ∧ |vRate L u| ≤ 14*r ∧
      eta1 L u + eta2 L u ≤ ENNReal.ofReal (2*r^2) ∧
      (volumeMoment L u 3).toReal / (chiReal L u * zetaReal L u ^ 2) ≤ B := by
    have hu := (ENNReal.coe_le_coe.mpr hut).trans_lt ht
    have hsu' := time_mono hsu hu
    have hu0 := hs0.trans hsu'
    have huT := (time_mono hut ht).trans htT
    have hlen : flowTime L βt - flowTime L u ≤ h := by linarith
    have hl : flowLambda L u ≤ 2*r^2 := by
      rw [hr2]
      exact (hw3 u hut hlen).1
    obtain ⟨hg, hv, hv', he⟩ := slopes hL H hu (hw2 u hu hu0 huT).1 hu0 huT
      hr (hr2.le.trans hd') hl
    refine ⟨hg, hv, hv', he, ?_⟩
    rcases le_total (flowTime L u) (entryS0 L) with hentry | hpost
    · exact (Auxiliary2967.entry_volume_moment_le H hu hu0 hentry 3 (by decide)).trans (le_max_right _ _)
    · exact (hlow L hz T H u hu hpost huT 3 le_rfl (by decide)).trans (le_max_left _ _)
  have hwindow := window hL hst ht hh hr hB hlocal (by
    intro u hsu hut hg
    have hu := (ENNReal.coe_le_coe.mpr hut).trans_lt ht
    have hi := ((htrans L hL βs u hsu hu).2.2.2.2.2 hg).2.2
    exact ⟨hi.1, hi.2.1⟩)
  intro Site seedLaw later U D P err U1 D0
  refine ⟨?_, hwindow.2⟩
  intro u hsu hut
  exact ⟨derivative hL hsu ((ENNReal.coe_le_coe.mpr hut).trans_lt ht), hwindow.1 u hsu hut⟩

end Z6
