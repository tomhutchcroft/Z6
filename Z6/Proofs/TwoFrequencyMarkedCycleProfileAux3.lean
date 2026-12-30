module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Defs.Sec6
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.PhiBounds
import Z6.Proofs.TripleContactPairMoments
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CycleProfilesOnInitialHistoryAux
public import Z6.Evolution.AlternatingClusterKernelAux
import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux
import all Z6.Proofs.MixedContactTranslationKernelBound
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernel
import all Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.LeadingMarkedTraceWordAux
import all Z6.Proofs.LeadingMarkedTraceWordAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import Z6.Assembly.PhiBounds
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux4
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux

/-! # Weighted cyclic products -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary2984.TwoFrequencyMarkedCycleProfile

noncomputable abbrev kernelCompose {X : Type*} (w : X → ℝ)
    (K J : X → X → ℂ) (x z : X) :=
  ∑' y, (w y : ℂ) * K x y * J y z

noncomputable abbrev squareSize {X : Type*} (w : X → ℝ) (v : X → ℂ) :=
  ∑' x, ENNReal.ofReal (w x) * ‖v x‖ₑ ^ 2

noncomputable abbrev kernelEnergy {X : Type*} (w : X → ℝ) (K : X → X → ℂ) :=
  ∑' x, ∑' y, ENNReal.ofReal (w x) * ENNReal.ofReal (w y) * ‖K x y‖ₑ ^ 2

private theorem kernelEnergy_compose {X : Type*} (w : X → ℝ) (K J : X → X → ℂ)
    {R : ℝ≥0∞} {Q : (X → ℂ) → Prop}
    (h : ∀ v : X → ℂ, Q v → squareSize w v < ⊤ →
      squareSize w (Auxiliary77.operate w K v) ≤ R * squareSize w v)
    (hcol : ∀ y, Q (fun x => J x y)) (hJ : kernelEnergy w J < ⊤) : kernelEnergy w (kernelCompose w K J) ≤ R * kernelEnergy w J := by
  have by_column (A : X → X → ℂ) :
      kernelEnergy w A = ∑' y, ENNReal.ofReal (w y) * squareSize w (fun x => A x y) := by
    unfold kernelEnergy squareSize
    rw [tsum_comm]
    simp only [← ENNReal.tsum_mul_left]
    exact tsum_congr fun y => tsum_congr fun x => by ac_rfl
  rw [by_column, by_column, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y => ?_
  by_cases hy : ENNReal.ofReal (w y) = 0
  · simp [hy]
  have hf : squareSize w (fun x => J x y) < ⊤ := by
    rw [by_column] at hJ
    have hh := (le_tsum _ y).trans_lt hJ
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.mul_top hy] at hh
    exact lt_irrefl _ hh
  exact (mul_le_mul_right (h (fun x => J x y) (hcol y) hf) _).trans_eq (mul_left_comm ..)

theorem bounded_cycle_summable {X : Type*} {m : ℕ} [NeZero m]
    (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x) (hw : Summable w) (K : Fin m → X → X → ℂ) (R : ℝ)
    (hR : ∀ j x y, ‖K j x y‖ ≤ R) :
    Summable (fun A : Fin m → X => ‖∏ j, (w (A j) : ℂ) * K j (A j) (A (j+1))‖) := by
  have h : Summable (fun A : Fin m → X => ∏ j, w (A j) * R) := by
    apply Complex.summable_ofReal.mp
    simp only [Complex.ofReal_prod]
    exact (Auxiliary170.hasSum_prod_coeff (fun (_ : Fin m) x => ((w x * R : ℝ) : ℂ))
      (fun _ => Complex.summable_ofReal.mpr (hw.mul_right R))).summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun A => ?_) h
  simp only [norm_prod, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₀ _)]
  exact Finset.prod_le_prod₀ (fun j _ => mul_nonneg (hw₀ _) (norm_nonneg _)) fun j _ =>
    mul_le_mul_of_nonneg_left (hR j _ _) (hw₀ _)

private theorem cycle_word_snoc {X : Type*} {n : ℕ} (K : Fin (n+2) → X → X → ℂ)
    (A : Fin (n+1) → X) (x : X) :
    (∏ j, K j (Fin.snoc (α := fun _ => X) A x j) (Fin.snoc (α := fun _ => X) A x (j+1))) =
      (∏ j : Fin n, K j.castSucc.castSucc (A j.castSucc) (A j.succ)) *
        K (Fin.last n).castSucc (A (Fin.last n)) x * K (Fin.last (n+1)) x (A 0) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Auxiliary170.cast_next, Fin.snoc_castSucc, Fin.snoc_last, Fin.last_add_one, Fin.succ_last,
    ← Fin.castSucc_succ, ← Fin.castSucc_zero, Fin.snoc_castSucc]

private theorem cycle_contract_last_slice {X : Type*} {n : ℕ}
    (w : X → ℝ) (K : Fin (n+2) → X → X → ℂ) (A : Fin (n+1) → X) :
    let p := Fin.last n
    let q := Fin.last (n+1)
    let J := Fin.snoc (α := fun _ => X → X → ℂ) (fun i : Fin n => K i.castSucc.castSucc)
      (kernelCompose w (K p.castSucc) (K q))
    (∑' x : X, ∏ j, (w (Fin.snoc (α := fun _ => X) A x j) : ℂ) *
      K j (Fin.snoc (α := fun _ => X) A x j) (Fin.snoc (α := fun _ => X) A x (j+1))) =
      ∏ j, (w (A j) : ℂ) * J j (A j) (A (j+1)) := by
  intro p q J
  let c := (∏ j : Fin n, (w (A j.castSucc) : ℂ) * K j.castSucc.castSucc (A j.castSucc) (A j.succ)) *
    (w (A p) : ℂ)
  rw [Fin.prod_univ_castSucc (f := fun j => (w (A j) : ℂ) * J j (A j) (A (j+1)))]
  simp only [J, Fin.snoc_castSucc, Fin.snoc_last, Auxiliary170.cast_next, Fin.last_add_one, ← mul_assoc]
  change _ = c * kernelCompose w (K p.castSucc) (K q) (A p) (A 0)
  rw [kernelCompose, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [cycle_word_snoc (fun j x y => (w x : ℂ) * K j x y)]
  dsimp only [c, p, q]
  ring

private theorem tsum_snoc {X : Type*} {n : ℕ} (F : (Fin (n+2) → X) → ℂ) (hF : Summable F) :
    (∑' A, F A) = ∑' A : Fin (n+1) → X, ∑' x : X, F (Fin.snoc (α := fun _ => X) A x) := by
  let e := (Equiv.prodComm (Fin (n+1) → X) X).trans (Fin.snocEquiv (fun _ : Fin (n+2) => X))
  have hs : Summable (F ∘ e) := e.summable_iff.mpr hF
  calc
    _ = ∑' P, F (e P) := (e.tsum_eq F).symm
    _ = ∑' A, ∑' x, F (e (A, x)) := hs.tsum_prod' fun a => hs.prod_factor a

private theorem cycle_contract_last {X : Type*} {n : ℕ}
    (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x) (hw : Summable w) (K : Fin (n+2) → X → X → ℂ) (R : ℝ)
    (hR : ∀ j x y, ‖K j x y‖ ≤ R) :
    let p := Fin.last n
    let q := Fin.last (n+1)
    let J := Fin.snoc (α := fun _ => X → X → ℂ) (fun i : Fin n => K i.castSucc.castSucc)
      (kernelCompose w (K p.castSucc) (K q))
    (∑' A : Fin (n+2) → X, ∏ j, (w (A j) : ℂ) * K j (A j) (A (j+1))) =
      ∑' A : Fin (n+1) → X, ∏ j, (w (A j) : ℂ) * J j (A j) (A (j+1)) := by
  intro p q J
  let F (A : Fin (n+2) → X) := ∏ j, (w (A j) : ℂ) * K j (A j) (A (j+1))
  have hF : Summable F := (bounded_cycle_summable w hw₀ hw K R hR).of_norm
  change (∑' A, F A) = _
  rw [tsum_snoc F hF]
  exact tsum_congr (cycle_contract_last_slice w K)

private theorem kernelCompose_bound {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x) (hw : HasSum w 1)
    (K J : X → X → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hK : ∀ x y, ‖K x y‖ ≤ R) (hJ : ∀ x y, ‖J x y‖ ≤ R) (x z : X) :
    ‖kernelCompose w K J x z‖ ≤ R^2 := by
  have hb y : ‖(w y : ℂ) * K x y * J y z‖ ≤ w y * R^2 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₀ y), mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hK x y) (hJ y z) (norm_nonneg _) hR) (hw₀ y)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hw.mul_right (R^2)).summable
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum hb (hw.mul_right (R^2)).summable).trans_eq (by simp [(hw.mul_right (R^2)).tsum_eq]))

private theorem weighted_cycle_two_hs {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (K : Fin 2 → X → X → ℂ) :
    ‖∑' A : Fin 2 → X, ∏ j, (w (A j) : ℂ) * K j (A j) (A (j+1))‖ₑ ≤
      Auxiliary170.halfPow (kernelEnergy w (K 0)) * Auxiliary170.halfPow (kernelEnergy w (K 1)) := by
  let p x := ENNReal.ofReal (w x)
  let H j x y := Auxiliary170.halfPow (p x) * Auxiliary170.halfPow (p y) * ‖K j x y‖ₑ
  refine eNorm_tsum_le_tsum_eNorm.trans ((tsum_le_tsum fun A => le_of_eq ?_).trans
    ((Auxiliary170.cycle_hs 0 H).trans_eq ?_))
  · have he x : ‖(w x : ℂ)‖ₑ = p x := by rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hw₀ x)]
    simp only [Auxiliary170.phase_eNorm_prod, eNorm_mul, he, Finset.prod_mul_distrib, H]
    rw [show (∏ j : Fin 2, Auxiliary170.halfPow (p (A (j+1)))) = ∏ j : Fin 2, Auxiliary170.halfPow (p (A j)) from
      Equiv.prod_comp (Equiv.addRight (1 : Fin 2)) (fun j => Auxiliary170.halfPow (p (A j)))]
    rw [← sq, ← Finset.prod_pow]
    simp only [Auxiliary170.halfSq, p]
  · simp only [Auxiliary170.hsNorm, H, mul_pow, Auxiliary170.halfSq, p, kernelEnergy]
    rw [Fin.prod_univ_two]

theorem weighted_cycle_hs {X Γ : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (hw : HasSum w 1) (P : Γ → (X → X → ℂ) → Prop) (Q : Γ → (X → ℂ) → Prop)
    (hPcomp : ∀ γ J H, P γ J → P γ (kernelCompose w J H))
    (hPQ : ∀ γ J, P γ J → ∀ y, Q γ (fun x => J x y))
    (n : ℕ) (θ : Fin (n+2) → Γ) (K : Fin (n+2) → X → X → ℂ) (hP : ∀ j, P (θ j) (K j))
    (R : ℝ) (hR₀ : 0 ≤ R) (hR : ∀ j x y, ‖K j x y‖ ≤ R)
    (r : Fin n → ℝ≥0∞) (hr : ∀ i, r i ≠ ⊤)
    (hop : ∀ i v, Q (θ i.succ.succ) v → (∃ N ≥ (0 : ℝ), ∀ x, ‖v x‖ ≤ N) → squareSize w v < ⊤ →
      squareSize w (Auxiliary77.operate w (K i.succ.castSucc) v) ≤ (r i)^2 * squareSize w v)
    (hlast : kernelEnergy w (K (Fin.last (n+1))) < ⊤) :
    ‖∑' A : Fin (n+2) → X, ∏ j, (w (A j) : ℂ) * K j (A j) (A (j+1))‖ₑ ≤
      (kernelEnergy w (K 0)) ^ (1/2 : ℝ) * (kernelEnergy w (K (Fin.last (n+1)))) ^ (1/2 : ℝ) *
        ∏ i, r i := by
  change _ ≤ Auxiliary170.halfPow (kernelEnergy w (K 0)) * Auxiliary170.halfPow (kernelEnergy w (K (Fin.last (n+1)))) * ∏ i, r i
  induction n generalizing R with
  | zero => simpa using weighted_cycle_two_hs w hw₀ K
  | succ n ih =>
    let p := Fin.last n.succ
    let q := Fin.last (n.succ+1)
    let J := Fin.snoc (α := fun _ => X → X → ℂ) (fun i : Fin n.succ => K i.castSucc.castSucc)
      (kernelCompose w (K p.castSucc) (K q))
    have hJ j x y : ‖J j x y‖ ≤ R + R^2 := by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [J, Fin.snoc_last] using
          (kernelCompose_bound w hw₀ hw (K p.castSucc) (K q) hR₀ (hR _) (hR _) x y).trans
            (le_add_of_nonneg_left hR₀)
      · simpa only [J, Fin.snoc_castSucc] using (hR i.castSucc.castSucc x y).trans
          (le_add_of_nonneg_right (sq_nonneg R))
    have hsq : kernelEnergy w (J (Fin.last (n+1))) ≤ (r (Fin.last n))^2 * kernelEnergy w (K q) := by
      dsimp only [J]
      rw [Fin.snoc_last]
      apply kernelEnergy_compose (Q := fun v => Q (θ q) v ∧ ∃ N ≥ (0 : ℝ), ∀ x, ‖v x‖ ≤ N)
      · intro v hv hs
        simpa only [p, q, Fin.succ_last] using hop (Fin.last n) v hv.1 hv.2 hs
      · intro y
        exact ⟨hPQ _ _ (hP q) y, R, hR₀, fun x => hR q x y⟩
      · exact hlast
    have hsz : Auxiliary170.halfPow (kernelEnergy w (J (Fin.last (n+1)))) ≤
        r (Fin.last n) * Auxiliary170.halfPow (kernelEnergy w (K q)) := by
      apply (ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul]
      norm_num [Auxiliary170.halfPow]
    have hj0 : J 0 = K 0 := by dsimp only [J]; rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; rfl
    have hPJ j : P (θ j.castSucc) (J j) := by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [J, p, Fin.snoc_last] using hPcomp _ _ _ (hP p.castSucc)
      · simpa only [J, Fin.snoc_castSucc] using hP i.castSucc.castSucc
    have hjop (i : Fin n) v (hvQ : Q (θ i.succ.succ.castSucc) v)
        (hvN : ∃ N ≥ (0 : ℝ), ∀ x, ‖v x‖ ≤ N) (hv : squareSize w v < ⊤) :
        squareSize w (Auxiliary77.operate w (J i.succ.castSucc) v) ≤ (r i.castSucc)^2 * squareSize w v := by
      rw [show J i.succ.castSucc = K i.succ.castSucc.castSucc by simp only [J, Fin.snoc_castSucc]]
      simpa only [Fin.castSucc_succ] using hop i.castSucc v hvQ hvN hv
    have hjfi : kernelEnergy w (J (Fin.last (n+1))) < ⊤ :=
      hsq.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top (hr _).lt_top) hlast)
    rw [cycle_contract_last w hw₀ hw.summable K R hR]
    change ‖∑' A : Fin (n+2) → X, ∏ j, (w (A j) : ℂ) * J j (A j) (A (j+1))‖ₑ ≤ _
    refine (ih (θ := θ ∘ Fin.castSucc) (K := J) hPJ (R := R+R^2) (by positivity) hJ (fun i => r i.castSucc) (fun i => hr i.castSucc)
      hjop hjfi).trans ?_
    rw [hj0, Fin.prod_univ_castSucc (f := r)]
    calc
      _ ≤ Auxiliary170.halfPow (kernelEnergy w (K 0)) *
            (r (Fin.last n) * Auxiliary170.halfPow (kernelEnergy w (K q))) * ∏ i : Fin n, r i.castSucc :=
        mul_le_mul' (mul_le_mul' le_rfl hsz) le_rfl
      _ = _ := by ac_rfl

theorem adjacent_trace {X Γ : Type*} {m : ℕ} [NeZero m] (hm : 2 ≤ m) (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x) (hw : HasSum w 1)
    (P : Γ → (X → X → ℂ) → Prop) (Q : Γ → (X → ℂ) → Prop)
    (hcomp : ∀ γ J H, P γ J → P γ (kernelCompose w J H))
    (hcol : ∀ γ J, P γ J → ∀ y, Q γ (fun x => J x y))
    (θ : Fin m → Γ) (K : Fin m → X → X → ℂ) (hP : ∀ j, P (θ j) (K j))
    (R : ℝ) (hR₀ : 0 ≤ R) (hR : ∀ j x y, ‖K j x y‖ ≤ R) (j : Fin m) (r : Fin m → ℝ≥0∞) (hr : ∀ i, r i ≠ ⊤)
    (hop : ∀ i v, Q (θ (i+1)) v → (∃ N ≥ (0 : ℝ), ∀ x, ‖v x‖ ≤ N) → squareSize w v < ⊤ →
      squareSize w (Auxiliary77.operate w (K i) v) ≤ (r i)^2 * squareSize w v) (hj : kernelEnergy w (K j) < ⊤) :
    ‖∑' A : Fin m → X, ∏ i, (w (A i) : ℂ) * K i (A i) (A (i+1))‖ₑ ≤
      (kernelEnergy w (K (j+1))) ^ (1/2 : ℝ) * (kernelEnergy w (K j)) ^ (1/2 : ℝ) *
        ∏ i ∈ (Finset.univ.erase j).erase (j+1), r i := by
  obtain ⟨n, hn⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  subst m
  let e := Equiv.addRight (j + 1)
  have he (i : Fin (n + 2)) : e i + 1 = e (i + 1) := by simp only [e, Equiv.coe_addRight]; abel
  have h0 : e 0 = j + 1 := zero_add _
  have hlast : e (Fin.last (n+1)) = j := by
    change Fin.last (n+1) + (j + 1) = j
    rw [add_left_comm, Fin.last_add_one, add_zero]
  have hrot : (∑' A : Fin (n + 2) → X, ∏ i, (w (A i) : ℂ) * K i (A i) (A (i+1))) =
      ∑' A : Fin (n + 2) → X, ∏ i, (w (A i) : ℂ) * K (e i) (A i) (A (i+1)) := by
    rw [← (e.arrowCongr (Equiv.refl X)).tsum_eq]
    refine tsum_congr fun A => ?_
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [he, Equiv.arrowCongr_apply]
  let I (i : Fin n) := e i.succ.castSucc
  have hI : (Finset.univ.image I) = (Finset.univ.erase j).erase (j+1) := by
    ext i
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [← h0, ← hlast]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, I, e.injective.eq_iff, e.injective.ne_iff]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp
    · refine Fin.cases ?_ (fun l => ?_) k
      · simp [Fin.succ_ne_zero]
      · constructor
        · intro _
          exact ⟨by
            rw [← Fin.castSucc_zero]
            exact fun h => Fin.succ_ne_zero _ (Fin.castSucc_injective _ h),
          Fin.castSucc_ne_last _, trivial⟩
        · intro _
          exact ⟨l, rfl⟩
  have hprod : (∏ i : Fin n, r (I i)) = ∏ i ∈ (Finset.univ.erase j).erase (j+1), r i := by
    rw [← hI, Finset.prod_image]
    exact fun _ _ _ _ h => Fin.succ_injective _ (Fin.castSucc_injective _ (e.injective h))
  rw [hrot, ← hprod]
  have h := weighted_cycle_hs w hw₀ hw P Q hcomp hcol n (θ ∘ e) (K ∘ e) (fun _ => hP _) R hR₀
    (fun i => hR (e i)) (r ∘ I) (fun _ => hr _) (fun i => by
      have hn : i.succ.castSucc + 1 = i.succ.succ := by
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (show i.val + 2 < n + 2 by omega)]
      simpa only [Function.comp_apply, I, he, hn] using hop (I i))
    (show kernelEnergy w (K (e (Fin.last (n+1)))) < ⊤ by rwa [hlast])
  simpa only [Function.comp_apply, h0, hlast] using h

open Auxiliary2974.WideBallTraceWordExpansion (wt real_prob cm cm_le)
open Auxiliary2986.LeadingMarkedTraceWord (Bounded Close Size vec Q vec_bdd Q_data TestSeries yp y1)
open Auxiliary2975.AlternatingMarkedTraceProfiles (cutLevel radius)
open Auxiliary1208 (Freq Shape prob)
variable {L : ℕ} {β : ℝ≥0} {D : ℝ}
noncomputable section

private abbrev little (L : ℕ) (β : ℝ≥0) := flowLambda L β ^ (0.000002:ℝ)
private abbrev omega0 (L : ℕ) (β : ℝ≥0) := flowLambda L β ^ (-0.000001:ℝ)
private abbrev core (L : ℕ) (β : ℝ≥0) (θ : Freq) := torusFreqNorm θ * corrLength L β ≤ omega0 L β
private abbrev qvec (L : ℕ) (β : ℝ≥0) (θ : Freq) := Q L β (vec L β θ)
private abbrev allowed (D : ℝ) := 1 + (D+2)*D + (D+2)*D + D + 4*(D+2)
private abbrev vertex (L : ℕ) (β : ℝ≥0) (p k : Freq) :=
  F22.psiAtFrequency L β k * Real.sqrt (F22.psiAtFrequency L β p * F22.psiAtFrequency L β (p+k))
private abbrev fullVertex (L : ℕ) (β : ℝ≥0) (p k : Freq) :=
  clusterInner L β (normalizedMark L β (p+k))
    (fun A => (normalizedVolume L β A : ℂ) * fourierMark k A * normalizedMark L β p A)

private structure CoeffData (L : ℕ) (β : ℝ≥0) (D : ℝ) : Prop where
  hL : 1 ≤ L
  hb : (β : ℝ≥0∞) < criticalIntensity L
  hb₀ : 0 < β
  hd : 0 < flowLambda L β
  hd1 : flowLambda L β ≤ 1
  hD : 4 ≤ D
  series : TestSeries L β
  hop : F22.operatorProfileError L β 0 ≤ 1
  mom : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)^2) ≤ ENNReal.ofReal D
  bad : (∑' A : Shape, if boundaryOverlapWeight L β A.val ≤ cutLevel L β then 0 else prob L β A) ≤
    ENNReal.ofReal (D * flowLambda L β ^ (59/100:ℝ))
  rate : ∀ θ, core L β θ →
    |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β)^2 / 12| +
      |F22.scalarAttachmentRatio L β θ - 1| ≤ D * little L β
  vert : ∀ p k, core L β p → core L β k → core L β (p+k) →
    ‖fullVertex L β p k - (vertex L β p k : ℂ)‖ ≤ D * little L β

private theorem CoeffData.pos (h : CoeffData L β D) : 0 < D := by linarith [h.hD]
private theorem CoeffData.el (h : CoeffData L β D) : little L β ≤ 1 :=
  Real.rpow_le_one h.hd.le h.hd1 (by norm_num)
private theorem CoeffData.ep (h : CoeffData L β D) : 0 < little L β := Real.rpow_pos_of_pos h.hd _
private theorem CoeffData.ap (h : CoeffData L β D) : 4 ≤ allowed D := by
  unfold allowed; nlinarith [h.hD]
private theorem CoeffData.phi_pos (h : CoeffData L β D) (θ : Freq) : 0 < phi L β θ :=
  (phi_bounds h.hL h.hb θ).2.2.1.trans_le (phi_bounds h.hL h.hb θ).2.2.2

private theorem CoeffData.norm_sq (h : CoeffData L β D) {θ : Freq} (hθ : core L β θ) (A : Shape) :
    ‖vec L β θ A‖ ^ 2 ≤ (D+2) * omega0 L β ^ 2 := by
  have hp := h.phi_pos θ
  rw [vec,normalizedMark,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt hp.le]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (Auxiliary265.norm_fourierMark_le θ (A.1 : Set Site)) 2
  rw [one_pow] at h₁
  apply (div_le_div_of_nonneg_right h₁ hp.le).trans
  rw [one_div]
  have ht := (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (h.rate θ hθ))
  have hw : 1 ≤ omega0 L β := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.hd h.hd1 (by norm_num)
  have hq := pow_le_pow_left₀ zero_le_one hw 2
  have hn : 0 ≤ torusFreqNorm θ * corrLength L β := by
    unfold torusFreqNorm corrLength; positivity
  have hh := pow_le_pow_left₀ hn (show _ ≤ omega0 L β from hθ) 2
  nlinarith [mul_le_mul_of_nonneg_left h.el h.pos.le,mul_le_mul_of_nonneg_left hq h.pos.le]

private theorem CoeffData.vec_prod (h : CoeffData L β D) {θ η : Freq}
    (hθ : core L β θ) (hη : core L β η) (A : Shape) :
    ‖vec L β θ A‖ * ‖vec L β η A‖ ≤ (D+2)*omega0 L β ^ 2 := by
  nlinarith [h.norm_sq hθ A,h.norm_sq hη A,sq_nonneg (‖vec L β θ A‖ - ‖vec L β η A‖)]

private theorem CoeffData.mask_size (h : CoeffData L β D) {θ : Freq} (hθ : core L β θ) :
    Size L β (vec L β θ - qvec L β θ) ((D+2)*little L β) := by
  have hd := h.hd
  have hp := h.pos
  let U := (D+2)*omega0 L β ^ 2
  have hU : 0 ≤ U := by unfold U; positivity
  unfold Size Auxiliary2974.WideBallTraceWordExpansion.squareSize
  refine le_trans (b := ENNReal.ofReal U * ∑' A : Shape,
    if boundaryOverlapWeight L β A.val ≤ cutLevel L β then 0 else prob L β A) ?_ ?_
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    simp only [qvec,Q,Pi.sub_apply,real_prob h.hb]
    split_ifs
    · simp
    rw [sub_zero,mul_comm (ENNReal.ofReal U),← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (h.norm_sq hθ A)) _
  refine (mul_le_mul_right h.bad _).trans ?_
  rw [← ENNReal.ofReal_mul hU, ← ENNReal.ofReal_pow (by have := h.ep; positivity : 0 ≤ (D+2)*little L β)]
  apply ENNReal.ofReal_le_ofReal
  unfold U omega0 little
  rw [mul_pow,← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast hd.le,
    mul_mul_mul_comm, ← Real.rpow_add hd]
  exact mul_le_mul (by nlinarith) (Real.rpow_le_rpow_of_exponent_ge hd h.hd1 (by norm_num))
    (by positivity) (sq_nonneg _)

private theorem CoeffData.close (h : CoeffData L β D) {x y : ℂ} {A : ℝ} (hy : ‖y‖ ≤ 1)
    (hA : A+1 ≤ allowed D) (hd : ‖x-y‖ ≤ A*little L β) : Close x y (allowed D) (little L β) := by
  have hc : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hd) h.ep
  have hx := (norm_sub_le_norm_sub_add_norm_sub x y 0)
  rw [sub_zero,sub_zero] at hx
  exact ⟨hx.trans ((add_le_add (hd.trans (mul_le_of_le_one_right hc h.el)) hy).trans hA),
    hy.trans (by linarith),hd.trans (mul_le_mul_of_nonneg_right (by linarith) h.ep.le)⟩

private theorem CoeffData.ray (h : CoeffData L β D) {θ : Freq} (hθ : core L β θ) :
    Close (markRayleigh L β θ) (F22.psiAtFrequency L β θ : ℂ) (allowed D) (little L β) := by
  have hφ := h.phi_pos θ
  have hφ1 := (phi_bounds h.hL h.hb θ).2.1
  have hy := yp L β θ
  have h₁ := y1 L β θ
  refine h.close (A:=D) (by rw [Complex.norm_real,Real.norm_of_nonneg hy.le]; exact h₁)
    (by unfold allowed; nlinarith [h.hD]) ?_
  have hid : markRayleigh L β θ = ((F22.scalarAttachmentRatio L β θ * phi L β θ : ℝ) : ℂ) := by
    rw [F22.scalarAttachmentRatio,Complex.ofReal_mul,Complex.ofReal_div,(Auxiliary140.sigma_pairing h.hL h.hb θ).2,Complex.ofReal_pow]
    change _ / (phi L β θ : ℂ) = _
    field_simp
    rfl
  have hdiff : |phi L β θ - F22.psiAtFrequency L β θ| ≤
      |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β)^2/12| := by
    rw [abs_sub_comm]
    have hx : F22.psiAtFrequency L β θ - phi L β θ =
        ((phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β)^2/12) * (phi L β θ * F22.psiAtFrequency L β θ) := by
      rw [F22.psiAtFrequency,Auxiliary460.psi_eq]
      field_simp
      ring
    rw [hx,abs_mul,abs_of_pos (mul_pos hφ hy)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_left hy.le hφ1).trans h₁)
  rw [hid,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    show F22.scalarAttachmentRatio L β θ * phi L β θ - F22.psiAtFrequency L β θ =
      (phi L β θ-F22.psiAtFrequency L β θ) + (F22.scalarAttachmentRatio L β θ-1)*phi L β θ by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos hφ]
  exact (add_le_add hdiff (mul_le_of_le_one_right (abs_nonneg _) hφ1)).trans
    (h.rate θ hθ)

private abbrev clipX (L : ℕ) (β : ℝ≥0) (k : Freq) (A : Shape) :=
  cm L β (radius L β) 1 A.val * fourierMark k A.val

private theorem clipX_le (hd : 0 < flowLambda L β) (k : Freq) (A : Shape) :
    ‖clipX L β k A‖ ≤ radius L β := by
  unfold clipX
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Auxiliary265.norm_fourierMark_le ..)).trans
    ((cm_le (Real.rpow_nonneg hd.le _) _ A).trans_eq (pow_one _))

private theorem CoeffData.mask_diag (h : CoeffData L β D) {θ η : Freq}
    (hθ : core L β θ) (hη : core L β η)
    {M : Shape → ℂ} (hm : ∀ A, ‖M A‖ ≤ radius L β) :
    ‖diagPair L β (qvec L β θ) M (qvec L β η) - diagPair L β (vec L β θ) M (vec L β η)‖ ≤
      (D+2)*D * little L β := by
  have hd := h.hd
  have hD := h.pos
  have hr : 0 ≤ radius L β := Real.rpow_nonneg hd.le _
  have hM : Bounded M := ⟨_,hr,hm⟩
  have hs := diagPair_sum h.hb (Q_data h.hb θ).1 hM (Q_data h.hb η).1
  have ht := diagPair_sum h.hb (vec_bdd L β θ) hM (vec_bdd L β η)
  unfold diagPair
  rw [← hs.tsum_sub ht]
  let U := ((D+2)*omega0 L β ^ 2)*radius L β
  have hU : 0 ≤ U := by dsimp [U]; positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (by have := h.ep; positivity : 0 ≤ (D+2)*D * little L β),ofReal_norm]
  refine eNorm_tsum_le_tsum_eNorm.trans (le_trans (b := ENNReal.ofReal U *
    ∑' A : Shape, if boundaryOverlapWeight L β A.val ≤ cutLevel L β then 0 else prob L β A) ?_ ?_)
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    simp only [Q]
    split_ifs
    · simp
    simp only [map_zero,mul_zero,zero_mul,zero_sub,← ofReal_norm,norm_neg,norm_mul,
      Complex.norm_conj,Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ wt L β A from ENNReal.toReal_nonneg)]
    rw [← real_prob h.hb,← ENNReal.ofReal_mul hU]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul
      (h.vec_prod hθ hη A) (hm A) (norm_nonneg _) (by positivity)) (by exact ENNReal.toReal_nonneg))
    unfold wt; ring
  refine (mul_le_mul_right h.bad _).trans ?_
  rw [← ENNReal.ofReal_mul hU]
  apply ENNReal.ofReal_le_ofReal
  unfold U omega0 radius little
  rw [← Real.rpow_mul_natCast hd.le, mul_assoc (D+2),mul_mul_mul_comm,← Real.rpow_add hd,← Real.rpow_add hd]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd h.hd1 (by norm_num)) (by positivity)

private theorem CoeffData.full_sq (h : CoeffData L β D) {p : Freq}
    (hp : core L β p) (k : Freq) :
    Auxiliary1208.sq L β (fun A => (normalizedVolume L β A : ℂ) * fourierMark k A * normalizedMark L β p A) < ⊤ := by
  let U := (D+2)*omega0 L β ^ 2
  have hD := h.pos
  have hU : 0 ≤ U := by unfold U; positivity
  have hm := h.mom
  rw [Auxiliary1208.volume_sum h.hb] at hm
  rw [Auxiliary1208.sq_sum h.hb]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (hm.trans_lt ENNReal.ofReal_lt_top)
    (ENNReal.ofReal_lt_top (r:=U)))
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun A => ?_
  rw [mul_assoc (prob L β A)]
  apply mul_le_mul_right
  have hZ := Auxiliary214.normalizedVolume_nonneg h.hb A.val
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_pow hZ,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_mul,norm_mul,Complex.norm_real, Real.norm_of_nonneg hZ,mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right hZ (Auxiliary265.norm_fourierMark_le ..)) _) (h.norm_sq hp A) (sq_nonneg _) (sq_nonneg _)

private theorem CoeffData.clip_diag (h : CoeffData L β D) {p k : Freq}
    (hp : core L β p) (hq : core L β (p+k)) :
    ‖diagPair L β (vec L β (p+k)) (clipX L β k) (vec L β p) - fullVertex L β p k‖ ≤
      (D+2)*D * little L β := by
  have hd := h.hd
  have hD := h.pos
  let U := (D+2)*omega0 L β ^ 2
  have hU : 0 ≤ U := by unfold U; positivity
  have hr : 0 < radius L β := Real.rpow_pos_of_pos hd _
  let F (A : Shape) := (wt L β A : ℂ) * conj (vec L β (p+k) A) * clipX L β k A * vec L β p A
  let G (A : Shape) := (wt L β A : ℂ) * (conj (vec L β (p+k) A) *
    ((normalizedVolume L β A.val : ℂ) * fourierMark k A.val * vec L β p A))
  have hs : Summable F := diagPair_sum h.hb (vec_bdd ..) ⟨_,hr.le,clipX_le hd k⟩ (vec_bdd ..)
  have hsum : (∑' A, ‖F A-G A‖ₑ) ≤ ENNReal.ofReal (U * (radius L β)⁻¹) * ENNReal.ofReal D := by
    have hm := h.mom
    rw [Auxiliary1208.volume_sum h.hb] at hm
    refine le_trans ?_ (mul_le_mul_right hm _)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    have hZ := Auxiliary214.normalizedVolume_nonneg h.hb A.val
    by_cases hz : normalizedVolume L β A.val ≤ radius L β
    · have he : F A = G A := by simp [F,G,clipX,cm,hz,mul_assoc]
      simp [he]
    have he : F A = 0 := by simp [F,clipX,cm,hz]
    rw [he,zero_sub,← ofReal_norm,norm_neg,← real_prob h.hb,← ENNReal.ofReal_pow hZ,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [G,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg hZ,
      Real.norm_of_nonneg (show 0 ≤ wt L β A from ENNReal.toReal_nonneg)]
    have hz' : normalizedVolume L β A.val ≤ (radius L β)⁻¹ * normalizedVolume L β A.val ^ 2 := by
      rw [← div_eq_inv_mul,le_div_iff₀ hr,pow_two]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hz) hZ
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (mul_le_mul (h.vec_prod hq hp A)
      ((mul_le_of_le_one_right hZ (Auxiliary265.norm_fourierMark_le k A.val)).trans hz')
      (by positivity) (by positivity)) (show 0 ≤ wt L β A from ENNReal.toReal_nonneg)).trans_eq ?_)
    · ring
    · unfold U wt; ring
  have hsub : Summable (fun A => F A - G A) := Summable.of_eNorm
    (ne_top_of_le_ne_top (by finiteness) hsum)
  have hg : Summable G := (hs.sub hsub).congr fun A => sub_sub_cancel .. 
  unfold fullVertex
  rw [Auxiliary1208.inner_sum h.hb ((Auxiliary1208.mark_fin h.hb _).trans_lt ENNReal.one_lt_top) (h.full_sq hp k)]
  change ‖(∑' A, F A) - ∑' A, G A‖ ≤ _
  rw [← hs.tsum_sub hg, ← ENNReal.ofReal_le_ofReal_iff
    (by have := h.ep; positivity : 0 ≤ (D+2)*D * little L β),ofReal_norm]
  refine (eNorm_tsum_le_tsum_eNorm.trans hsum).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold U omega0 radius little
  rw [← Real.rpow_mul_natCast hd.le,← Real.rpow_neg hd.le,mul_assoc (D+2),← Real.rpow_add hd,mul_right_comm]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd h.hd1 (by norm_num)) (by positivity)

private theorem vertex_norm (L : ℕ) (β : ℝ≥0) (p k : Freq) : ‖(vertex L β p k : ℂ)‖ ≤ 1 := by
  have hp := yp L β p
  have hk := yp L β k
  have hq := yp L β (p+k)
  rw [vertex,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_right hk.le ?_).trans (y1 ..)
  exact Real.sqrt_le_one.mpr ((mul_le_of_le_one_left hq.le (y1 ..)).trans (y1 ..))

private theorem CoeffData.capped (h : CoeffData L β D) {p k : Freq}
    (hp : core L β p) (hk : core L β k) (hq : core L β (p+k)) :
    Close (diagPair L β (vec L β (p+k)) (clipX L β k) (vec L β p))
      (vertex L β p k : ℂ) (allowed D) (little L β) := by
  refine h.close (A:=(D+2)*D+D) (vertex_norm ..) (by unfold allowed; nlinarith [h.hD]) ?_
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (fullVertex L β p k) _).trans
    (add_le_add (h.clip_diag hp hq) (h.vert p k hp hk hq))

private theorem CoeffData.marked (h : CoeffData L β D) {p k : Freq}
    (hp : core L β p) (hk : core L β k) (hq : core L β (p+k)) :
    Close (diagPair L β (qvec L β (p+k)) (clipX L β k) (qvec L β p))
      (vertex L β p k : ℂ) (allowed D) (little L β) := by
  refine h.close (A:=(D+2)*D+((D+2)*D+D)) (vertex_norm ..) (by unfold allowed; nlinarith [h.hD]) ?_
  rw [add_mul,add_mul ((D+2)*D) D]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (h.mask_diag hq hp (clipX_le h.hd k)) ((norm_sub_le_norm_sub_add_norm_sub _ (fullVertex L β p k) _).trans
      (add_le_add (h.clip_diag hp hq) (h.vert p k hp hk hq))))

private theorem CoeffData.reverse_marked (h : CoeffData L β D) {p k : Freq}
    (hp : core L β p) (hk : core L β k) (hq : core L β (p+k)) :
    Close (diagPair L β (qvec L β p) (fun A => conj (clipX L β k A)) (qvec L β (p+k)))
      (vertex L β p k : ℂ) (allowed D) (little L β) := by
  have he : diagPair L β (qvec L β p) (fun A => conj (clipX L β k A)) (qvec L β (p+k)) =
      conj (diagPair L β (qvec L β (p+k)) (clipX L β k) (qvec L β p)) := by
    rw [diagPair,diagPair,Complex.conj_tsum]
    refine tsum_congr fun A => ?_
    simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply]; ring
  rw [he]
  have hh := h.marked hp hk hq
  refine ⟨by rw [Complex.norm_conj]; exact hh.left,hh.right,?_⟩
  simpa only [map_sub,Complex.conj_ofReal] using
    (Complex.norm_conj (_ - (vertex L β p k : ℂ))).trans_le hh.diff

private theorem CoeffData.unit (h : CoeffData L β D) {p : Freq} (hp : core L β p) :
    Close (diagPair L β (qvec L β p) (fun _ => 1) (qvec L β p)) 1 (allowed D) (little L β) := by
  have hr : 1 ≤ radius L β := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.hd h.hd1 (by norm_num)
  have hh := h.mask_diag hp hp (M:=fun _ => 1) (fun _ => norm_one.le.trans hr)
  have he : diagPair L β (vec L β p) (fun _ => 1) (vec L β p) = 1 := by
    simpa only [Auxiliary2974.WideBallTraceWordExpansion.scalar,cm,true_or,ite_true,pow_zero,mul_one,vec,diagPair]
      using Auxiliary2986.LeadingMarkedTraceWord.scalar_zero h.hb (h.phi_pos p)
  rw [he] at hh
  exact h.close norm_one.le (by unfold allowed; nlinarith [h.hD]) hh

open Auxiliary2986.LeadingMarkedTraceWord (elem tester)
private theorem CoeffData.test (h : CoeffData L β D) {p : Freq} (hp : core L β p)
    (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) {y : ℂ} (hy : ‖y‖ ≤ 1) {ε : ℝ} (he : 0 ≤ ε)
    (ha : ‖clusterInner L β (normalizedMark L β p)
      (markedBlock L β (fun η _ x y => (t (pivotalDist η x y) : ℂ)) (normalizedMark L β p)) - y‖ ≤ ε) :
    Close (elem L β p t (qvec L β p)) y (allowed D) (ε + little L β) := by
  have hOp := Auxiliary2986.LeadingMarkedTraceWord.test_op h.hL h.hb₀ h.hb h.hop p t ht
  obtain ⟨bq,cq,hv,hq,_⟩ := Q_data h.hb p
  have hj := Auxiliary2986.LeadingMarkedTraceWord.test_change h.hb
    (Auxiliary2974.WideBallTraceWordExpansion.act_bdd h.hL h.hb p (Real.rpow_nonneg h.hd.le _) 0 t ht)
    hOp hv hq (h.mask_size hp) (by have := h.pos; have := h.ep; positivity)
    (vec_bdd ..) bq (Auxiliary2986.LeadingMarkedTraceWord.vec_cov L β p) cq
  refine ⟨(hq.pair zero_le_one (hq.op cq bq hOp) (by norm_num)).trans (by linarith [h.ap]),
    hy.trans (by linarith [h.ap]),?_⟩
  rw [← Auxiliary2986.LeadingMarkedTraceWord.elem_eq h.hL h.hb h.series h.hd p t ht] at ha
  refine ((norm_sub_le_norm_sub_add_norm_sub _ (elem L β p t (vec L β p)) _).trans
    (add_le_add hj ha)).trans ?_
  rw [mul_add,add_comm _ ε,← mul_assoc]
  exact add_le_add (le_mul_of_one_le_left he (by linarith [h.ap]))
    (mul_le_mul_of_nonneg_right (by unfold allowed; nlinarith [h.hD]) h.ep.le)

variable {m : ℕ} [NeZero m]

private abbrev idealAt (i : Fin (2*m)) (J : Finset (Fin m)) (f : Fin m → ℝ)
    (x y s : ℝ) (j : Fin m) : ℝ :=
  (if j = 0 then s else 1) * (if j = Auxiliary170.half i then s else 1) *
  (if j = Auxiliary170.half i ∧ (ContactGraph.cycle m).odd i = true then y/x else 1) *
  (if j ∈ Finset.Iio (Auxiliary170.half i) then y^2 else x^2) *
  (if j ∈ J then f j else 1)

private theorem ideal_product (i : Fin (2*m)) (J : Finset (Fin m)) (f : Fin m → ℝ)
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∏ j, idealAt i J f x y (z * Real.sqrt (x*y)) j) =
      z^2 * (x^(2*m-i.val+1) * y^(i.val+1) * ∏ j ∈ J, f j) := by
  let H := Auxiliary170.half i
  have hH : H.val = i.val / 2 := rfl
  have ha : (∏ j : Fin m, if j ∈ Finset.Iio H then y^2 else x^2) =
      y^(2*H.val) * x^(2*(m-H.val)) := by
    let I := Finset.Iio H
    have hI : I.card = H.val := by simp [I]
    have hIc : Iᶜ.card = m-H.val := by rw [Finset.card_compl,hI,Fintype.card_fin]
    rw [← Finset.prod_mul_prod_compl I]
    have h₁ : (∏ j ∈ I, if j ∈ Finset.Iio H then y^2 else x^2) = ∏ _j ∈ I, y^2 :=
      Finset.prod_congr rfl (fun j hj => ite_eq_left hj)
    have h₂ : (∏ j ∈ Iᶜ, if j ∈ Finset.Iio H then y^2 else x^2) = ∏ _j ∈ Iᶜ, x^2 :=
      Finset.prod_congr rfl (fun j hj => ite_eq_right (Finset.mem_compl.mp hj))
    rw [h₁,h₂,Finset.prod_const, Finset.prod_const,hI,hIc,pow_mul,pow_mul]
  have hv : (z * Real.sqrt (x*y)) * (z * Real.sqrt (x*y)) = z^2*(x*y) := by
    rw [← pow_two,mul_pow,Real.sq_sqrt (by positivity)]
  simp only [idealAt,Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.univ_inter,
    Fintype.prod_ite_eq',hv]
  rw [ha]
  cases h : (ContactGraph.cycle m).odd i
  · have hi : i.val = 2*H.val := by simp [ContactGraph.cycle] at h; omega
    rw [show 2*m-i.val+1 = 2*(m-H.val)+1 by omega,hi,pow_succ x,pow_succ y]
    simp only [Bool.false_eq_true,and_false,ite_false,Finset.prod_const_one]
    ring
  · have hi : i.val = 2*H.val+1 := by simp [ContactGraph.cycle] at h; omega
    have hr : 2*(m-H.val) = 2*m-i.val+1 := by omega
    rw [hr,hi,pow_succ y,pow_succ y]
    simp only [and_true,Fintype.prod_ite_eq']
    field_simp

end
end Auxiliary2984.TwoFrequencyMarkedCycleProfile
end Z6
