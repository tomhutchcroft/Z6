module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import Z6.Proofs.RootedTestRefinedTreeNormAux
import Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.CommonBoundaryWeightForm
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.AlternatingCycleSmallVolumeMassAux
import Z6.Proofs.SeparatedTripleContactInitialValue
/-!
# Rank-one expansion on the wide ball
The powerset indexes only the untested positions.
-/
public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6.Auxiliary2974.WideBallTraceWordExpansion
open Auxiliary1208
variable {m L : ℕ} [NeZero m] {β : ℝ≥0}
omit [NeZero m] in
private theorem split_product (J : Finset (Fin m)) (A B : Fin m → ℂ) (h : ∀ j ∈ J, A j = B j) :
    (∏ j, A j) = ∑ S ∈ (Finset.univ \ J).powerset, ∏ j, if j ∈ S then A j - B j else B j := by
  let I := Finset.univ \ J
  have hJ := Finset.subset_univ J
  rw [← Finset.prod_sdiff hJ, Finset.prod_congr (s₁ := J) rfl h]
  have hs := Finset.prod_add (fun j => A j - B j) B I
  simp only [sub_add_cancel] at hs
  rw [hs, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hS
  have hi : S ⊆ I := Finset.mem_powerset.mp hS
  rw [← Finset.prod_sdiff hJ, ← Finset.prod_sdiff hi, mul_comm (∏ j ∈ S, _)]
  congr 1
  · congr 1
    · exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.mem_sdiff.mp hj).2).symm
    · exact Finset.prod_congr rfl fun j hj => (ite_eq_left hj).symm
  · exact Finset.prod_congr rfl fun j hj =>
      (ite_eq_right fun hj' => (Finset.mem_sdiff.mp (hi hj')).2 hj).symm
private noncomputable abbrev wt (L : ℕ) (β : ℝ≥0) (A : Shape) := (prob L β A).toReal
private abbrev Kernel := Shape → Shape → ℂ
private noncomputable abbrev terms (L : ℕ) (β : ℝ≥0) (K : Fin m → Kernel) (A : Fin m → Shape) :=
  ∏ j, (wt L β (A j) : ℂ) * K j (A j) (A (j+1))
private theorem expand (J : Finset (Fin m)) (H B : Fin m → Kernel)
    (W : Finset (Fin m) → Fin m → Kernel) (h : ∀ j ∈ J, H j = B j)
    (he : ∀ S j x y, W S j x y = if j ∈ S then H j x y - B j x y else B j x y)
    (hs : ∀ S ∈ (Finset.univ \ J).powerset, Summable (terms L β (W S))) :
    (∑' A, terms L β H A) = ∑ S ∈ (Finset.univ \ J).powerset, ∑' A, terms L β (W S) A := by
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun A => ?_
  rw [terms, split_product J _ (fun j => (wt L β (A j) : ℂ) * B j (A j) (A (j+1)))
    (fun j hj => by rw [h j hj])]
  refine Finset.sum_congr rfl fun S _ => Finset.prod_congr rfl fun j _ => ?_
  rw [he]
  split_ifs <;> simp [mul_sub]
open Auxiliary386 in
private theorem profile_square (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Auxiliary1208.Freq)
    {e : ℝ} (he : 0 ≤ e) (hp : F22.operatorProfileError L β θ ≤ ENNReal.ofReal e)
    (v : Auxiliary1208.Mark) (hv : v ∈ clusterHilbert L β θ) : Auxiliary1208.sq L β (fun A => markedBlock L β (fun _ _ _ _ => 1) v A -
      ((profilePsi (Auxiliary727.freq L β θ) ^ 2 : ℝ) : ℂ) * markProjection L β θ v A) ≤ ENNReal.ofReal (e ^ 2) * Auxiliary1208.sq L β v := by
  let p : Point L := (⟨β, hb, hβ⟩, θ)
  let a := F22.psiAtFrequency L β θ ^ 2
  let F := block L β v - a • markProjection L β θ v
  let U := blockOp hL p - a • projOp hL p
  have hs := front_sq (p := p) ⟨v, hv⟩
  let x := weightedVec p v hs
  have hx := weightedVec_agrees p v hs
  have hm : Moves p v := fun A z => Auxiliary120.eval_shift hv.1 A z
  have hmF : Moves p F := by
    intro A z
    have hB := block_moves hL p hv.1 hs
    change block L p.1 v (Auxiliary77.shift A z).1 - (a : ℂ) * markProjection L p.1 p.2 v (Auxiliary77.shift A z).1 =
      mFourier z p.2 * (block L p.1 v A.1 - (a : ℂ) * markProjection L p.1 p.2 v A.1)
    simp only [markProjection, hB A z, mark_moves p A z, unitMark]
    ring
  have hA : Agrees p F (U x) := by
    intro A hA
    change sqrtWeight L p.1 A * (block L p.1 v A.1 - (a : ℂ) * markProjection L p.1 p.2 v A.1) =
      blockOp hL p x A - (a : ℂ) * projOp hL p x A
    rw [mul_sub, mul_left_comm _ (a : ℂ), block_agrees hL p hv.1 hx A hA, proj_agrees hL p hm hx A hA]
  have hu : ‖U‖ ≤ e := by
    rw [← ENNReal.ofReal_le_ofReal_iff he, ofReal_norm, ← norm_error]
    exact hp
  have h : size p F ≤ ENNReal.ofReal e * size p v := by
    rw [(size_of_agrees hm hx).2 (weightedVec_support p v hs)]
    refine (size_of_agrees hmF hA).1.trans ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul he]
    exact ENNReal.ofReal_le_ofReal ((U.le_opNorm x).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
  rw [← Auxiliary727.psi_eq, ENNReal.ofReal_pow he]
  have hh := pow_le_pow_left' h 2
  rw [mul_pow, size, size, Auxiliary120.half_sq, Auxiliary120.half_sq] at hh
  exact hh

private noncomputable abbrev kernelCompose {X : Type*} (w : X → ℝ) (K J : X → X → ℂ) (x z : X) :=
  ∑' y, (w y : ℂ) * K x y * J y z
private noncomputable abbrev squareSize {X : Type*} (w : X → ℝ) (v : X → ℂ) := ∑' x, ENNReal.ofReal (w x) * ‖v x‖ₑ ^ 2
private noncomputable abbrev kernelEnergy {X : Type*} (w : X → ℝ) (K : X → X → ℂ) :=
  ∑' x, ∑' y, ENNReal.ofReal (w x) * ENNReal.ofReal (w y) * ‖K x y‖ₑ ^ 2
private theorem kernelEnergy_compose {X : Type*} (w : X → ℝ) (K J : X → X → ℂ) {R : ℝ≥0∞} {Q : (X → ℂ) → Prop}
    (h : ∀ v : X → ℂ, Q v → squareSize w v < ⊤ → squareSize w (Auxiliary77.operate w K v) ≤ R * squareSize w v)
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
private theorem bounded_cycle_summable {X : Type*} {m : ℕ} [NeZero m]
    (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x) (hw : Summable w) (K : Fin m → X → X → ℂ) (R : ℝ) (hR : ∀ j x y, ‖K j x y‖ ≤ R) :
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
private theorem cycle_word_snoc {X : Type*} {n : ℕ} (K : Fin (n+2) → X → X → ℂ) (A : Fin (n+1) → X) (x : X) :
    (∏ j, K j (Fin.snoc (α := fun _ => X) A x j) (Fin.snoc (α := fun _ => X) A x (j+1))) =
      (∏ j : Fin n, K j.castSucc.castSucc (A j.castSucc) (A j.succ)) *
        K (Fin.last n).castSucc (A (Fin.last n)) x * K (Fin.last (n+1)) x (A 0) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Auxiliary170.cast_next, Fin.snoc_castSucc, Fin.snoc_last, Fin.last_add_one, Fin.succ_last,
    ← Fin.castSucc_succ, ← Fin.castSucc_zero, Fin.snoc_castSucc]
private theorem cycle_contract_last_slice {X : Type*} {n : ℕ} (w : X → ℝ) (K : Fin (n+2) → X → X → ℂ) (A : Fin (n+1) → X) :
    let p := Fin.last n
    let q := Fin.last (n+1)
    let J := Fin.snoc (α := fun _ => X → X → ℂ) (fun i : Fin n => K i.castSucc.castSucc)
      (kernelCompose w (K p.castSucc) (K q))
    (∑' x : X, ∏ j, (w (Fin.snoc (α := fun _ => X) A x j) : ℂ) *
      K j (Fin.snoc (α := fun _ => X) A x j) (Fin.snoc (α := fun _ => X) A x (j+1))) =
      ∏ j, (w (A j) : ℂ) * J j (A j) (A (j+1)) := by
  intro p q J
  let c := (∏ j : Fin n, (w (A j.castSucc) : ℂ) * K j.castSucc.castSucc (A j.castSucc) (A j.succ)) * (w (A p) : ℂ)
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
    (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x) (hw : Summable w) (K : Fin (n+2) → X → X → ℂ) (R : ℝ) (hR : ∀ j x y, ‖K j x y‖ ≤ R) :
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
    (K J : X → X → ℂ) {R : ℝ} (hR : 0 ≤ R) (hK : ∀ x y, ‖K x y‖ ≤ R) (hJ : ∀ x y, ‖J x y‖ ≤ R) (x z : X) :
    ‖kernelCompose w K J x z‖ ≤ R^2 := by
  have hb y : ‖(w y : ℂ) * K x y * J y z‖ ≤ w y * R^2 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₀ y), mul_assoc, pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hK x y) (hJ y z) (norm_nonneg _) hR) (hw₀ y)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hw.mul_right (R^2)).summable
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum hb (hw.mul_right (R^2)).summable).trans_eq (by simp [(hw.mul_right (R^2)).tsum_eq]))
private theorem weighted_cycle_two_hs {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x) (K : Fin 2 → X → X → ℂ) :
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
    rw [← pow_two, ← Finset.prod_pow]
    simp only [Auxiliary170.halfSq, p]
  · simp only [Auxiliary170.hsNorm, H, mul_pow, Auxiliary170.halfSq, p, kernelEnergy]
    rw [Fin.prod_univ_two]
private theorem weighted_cycle_hs {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (hw : HasSum w 1) (P : (X → X → ℂ) → Prop) (Q : (X → ℂ) → Prop) (hPcomp : ∀ J H, P J → P (kernelCompose w J H))
    (hPQ : ∀ J, P J → ∀ y, Q (fun x => J x y)) (n : ℕ) (K : Fin (n+2) → X → X → ℂ) (hP : ∀ j, P (K j))
    (R : ℝ) (hR₀ : 0 ≤ R) (hR : ∀ j x y, ‖K j x y‖ ≤ R) (r : Fin n → ℝ≥0∞) (hr : ∀ i, r i ≠ ⊤)
    (hop : ∀ i v, Q v → (∃ N ≥ (0 : ℝ), ∀ x, ‖v x‖ ≤ N) → squareSize w v < ⊤ →
      squareSize w (Auxiliary77.operate w (K i.succ.castSucc) v) ≤ (r i)^2 * squareSize w v)
    (hlast : kernelEnergy w (K (Fin.last (n+1))) < ⊤) : ‖∑' A : Fin (n+2) → X, ∏ j, (w (A j) : ℂ) * K j (A j) (A (j+1))‖ₑ ≤
      Auxiliary170.halfPow (kernelEnergy w (K 0)) * Auxiliary170.halfPow (kernelEnergy w (K (Fin.last (n+1)))) * ∏ i, r i := by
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
      apply kernelEnergy_compose (Q := fun v => Q v ∧ ∃ N ≥ (0 : ℝ), ∀ x, ‖v x‖ ≤ N)
      · intro v hv hs
        simpa only [p, Fin.succ_last] using hop (Fin.last n) v hv.1 hv.2 hs
      · intro y
        exact ⟨hPQ _ (hP q) y, R, hR₀, fun x => hR q x y⟩
      · exact hlast
    have hsz : Auxiliary170.halfPow (kernelEnergy w (J (Fin.last (n+1)))) ≤ r (Fin.last n) * Auxiliary170.halfPow (kernelEnergy w (K q)) := by
      apply (ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul]
      norm_num [Auxiliary170.halfPow]
    have hj0 : J 0 = K 0 := by dsimp only [J]; rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; rfl
    have hPJ j : P (J j) := by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [J, Fin.snoc_last] using hPcomp _ _ (hP p.castSucc)
      · simpa only [J, Fin.snoc_castSucc] using hP i.castSucc.castSucc
    have hjop (i : Fin n) v (hvQ : Q v) (hvN : ∃ N ≥ (0 : ℝ), ∀ x, ‖v x‖ ≤ N) (hv : squareSize w v < ⊤) :
        squareSize w (Auxiliary77.operate w (J i.succ.castSucc) v) ≤ (r i.castSucc)^2 * squareSize w v := by
      rw [show J i.succ.castSucc = K i.succ.castSucc.castSucc by simp only [J, Fin.snoc_castSucc]]
      simpa only [Fin.castSucc_succ] using hop i.castSucc v hvQ hvN hv
    have hjfi : kernelEnergy w (J (Fin.last (n+1))) < ⊤ :=
      hsq.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top (hr _).lt_top) hlast)
    rw [cycle_contract_last w hw₀ hw.summable K R hR]
    change ‖∑' A : Fin (n+2) → X, ∏ j, (w (A j) : ℂ) * J j (A j) (A (j+1))‖ₑ ≤ _
    refine (ih (K := J) hPJ (R := R+R^2) (by positivity) hJ (fun i => r i.castSucc) (fun i => hr i.castSucc)
      hjop hjfi).trans ?_
    rw [hj0, Fin.prod_univ_castSucc (f := r)]
    calc
      _ ≤ Auxiliary170.halfPow (kernelEnergy w (K 0)) *
            (r (Fin.last n) * Auxiliary170.halfPow (kernelEnergy w (K q))) * ∏ i : Fin n, r i.castSucc :=
        mul_le_mul' (mul_le_mul' le_rfl hsz) le_rfl
      _ = _ := by ac_rfl
private theorem adjacent_trace {X : Type*} {m : ℕ} [NeZero m] (hm : 2 ≤ m) (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x) (hw : HasSum w 1)
    (P : (X → X → ℂ) → Prop) (Q : (X → ℂ) → Prop) (hcomp : ∀ J H, P J → P (kernelCompose w J H))
    (hcol : ∀ J, P J → ∀ y, Q (fun x => J x y)) (K : Fin m → X → X → ℂ) (hP : ∀ j, P (K j))
    (R : ℝ) (hR₀ : 0 ≤ R) (hR : ∀ j x y, ‖K j x y‖ ≤ R) (j : Fin m) (r : Fin m → ℝ≥0∞) (hr : ∀ i, r i ≠ ⊤)
    (hop : ∀ i v, Q v → (∃ N ≥ (0 : ℝ), ∀ x, ‖v x‖ ≤ N) → squareSize w v < ⊤ →
      squareSize w (Auxiliary77.operate w (K i) v) ≤ (r i)^2 * squareSize w v) (hj : kernelEnergy w (K j) < ⊤) :
    ‖∑' A : Fin m → X, ∏ i, (w (A i) : ℂ) * K i (A i) (A (i+1))‖ₑ ≤
      Auxiliary170.halfPow (kernelEnergy w (K (j+1))) * Auxiliary170.halfPow (kernelEnergy w (K j)) *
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
  have h := weighted_cycle_hs w hw₀ hw P Q hcomp hcol n (K ∘ e) (fun _ => hP _) R hR₀
    (fun i => hR (e i)) (r ∘ I) (fun _ => hr _) (fun i => hop (I i))
    (show kernelEnergy w (K (e (Fin.last (n+1)))) < ⊤ by rwa [hlast])
  simpa only [Function.comp_apply, h0, hlast] using h
private noncomputable def weightedContact (L : ℕ) (β : ℝ≥0) (f : Finset Site → ℝ≥0∞) (t : ℕ → ℝ≥0) (A C : Finset Site) :=
  ∑' E : Finset Site, f E * ∑' l, ∑' r, Auxiliary170.J L β A E C t l r
private theorem weighted_contact_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Finset Site → ℝ≥0∞) (n : ℕ) (hf : ∀ E, f E ≤ Auxiliary170.volumeMark L β n E)
    (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (A C : Finset Site) : markedContactKernel L β (fun η E x y =>
      finLift (fun D => ((f D).toReal : ℂ)) E * (t (pivotalDist η x y) : ℂ)) A C =
        ((weightedContact L β f t A C).toReal : ℂ) := by
  let V := f
  let w (x y : Site) := ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L C y)
  let T (E : Finset Site) (ω : Auxiliary170.Config) := V E * ∑ x ∈ E, ∑ y ∈ E, w x y * Auxiliary170.offTest (A ∪ C) E t x y ω
  have hT E : Measurable (T E) := measurable_const.mul (Finset.measurable_sum _ fun x _ =>
    Finset.measurable_sum _ fun y _ => (Auxiliary170.measurable_offTest _ _ _ _ _).const_mul _)
  have hpos : weightedContact L β f t A C = ∫⁻ ω, ∑' E, T E ω ∂percolationMeasure L β := by
    rw [lintegral_tsum (fun E => (hT E).aemeasurable)]
    refine tsum_congr fun E => ?_
    unfold Auxiliary170.J
    rw [Auxiliary170.sum_labels L A E C (fun x y => ∫⁻ ω, Auxiliary170.offTest (A ∪ C) E t x y ω ∂percolationMeasure L β)]
    simp only [T, w, V, lintegral_const_mul _ (Finset.measurable_sum _ fun x _ =>
      Finset.measurable_sum _ fun y _ => (Auxiliary170.measurable_offTest _ _ _ _ _).const_mul _)]
    congr 1
    rw [lintegral_finsetSum _ (fun x _ => (Finset.measurable_sum _ fun y _ =>
      (Auxiliary170.measurable_offTest _ _ _ _ _).const_mul _))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lintegral_finsetSum _ (fun y _ => (Auxiliary170.measurable_offTest _ _ _ x y).const_mul _)]
    exact Finset.sum_congr rfl fun y _ => (lintegral_const_mul _ (Auxiliary170.measurable_offTest _ _ _ x y)).symm
  have hfinite : weightedContact L β f t A C < ⊤ :=
    (tsum_le_tsum fun E => mul_le_mul_left (hf E) _).trans_lt (Auxiliary170.Kpos_finite hL hb n t ht A C)
  have hf' E : f E ≠ ⊤ := (hf E).trans_lt ENNReal.ofReal_lt_top |>.ne
  rw [hpos] at hfinite ⊢
  have hmeas : Measurable (fun ω => ∑' E, T E ω) := Measurable.tsum hT
  rw [← integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfinite.ne), ← integral_complex_ofReal]
  unfold markedContactKernel
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  let Vc := fun E : Set Site => finLift (fun D => ((f D).toReal : ℂ)) E
  let F := fun E : Set Site => ∑' (x : E) (y : E), (attachWeight L A x : ℂ) *
    (attachWeight L C y : ℂ) * (Vc E * (t (pivotalDist (closeAt (A ∪ C) ω) x y) : ℂ))
  change (∑' E : clustersOff (A ∪ C) ω, F E) = _
  rw [Auxiliary170.finite_cluster_tsum (A ∪ C) ω F (fun E hE => by simp [F, Vc, finLift, hE])]
  have hw (x y : Site) : w x y ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hxy E x y : w x y * Auxiliary170.offTest (A ∪ C) E t x y ω ≠ ⊤ :=
    ENNReal.mul_ne_top (hw _ _) (by unfold Auxiliary170.offTest; split_ifs <;> simp)
  have hx E x := ENNReal.sum_ne_top.mpr (fun y (_ : y ∈ E) => hxy E x y)
  have hne (E : Finset Site) : T E ω ≠ ⊤ := ENNReal.mul_ne_top (hf' E) (ENNReal.sum_ne_top.mpr (fun x _ => hx E x))
  change _ = ((∑' E, T E ω).toReal : ℂ)
  rw [ENNReal.tsum_toReal_eq hne, Complex.ofReal_tsum]
  refine tsum_congr fun E => ?_
  by_cases he : (E : Set Site) ∈ clustersOff (A ∪ C) ω
  · let q (x y : Site) := (attachWeight L A x : ℂ) * (attachWeight L C y : ℂ) *
        (((f E).toReal : ℂ) * (t (pivotalDist (closeAt (A ∪ C) ω) x y) : ℂ))
    simp only [he, ite_true, F, Vc, finLift_coe]
    change (∑' (x : (E : Set Site)) (y : (E : Set Site)), q x y) = _
    rw [Finset.tsum_subtype' E (fun x => ∑' y : (E : Set Site), q x y)]
    dsimp only [T]
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun x _ => hx E x)]
    simp_rw [ENNReal.toReal_sum (fun y _ => hxy E _ y)]
    simp only [V, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.tsum_subtype' E (q x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Auxiliary170.offTest, he, ite_true, w, q, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Auxiliary257.attachWeight_nonneg ..), ENNReal.coe_toReal, Complex.ofReal_mul]
    ring
  · simp [T, Auxiliary170.offTest, he]
private theorem kpos_one {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A B : Finset Site) : Auxiliary170.Kpos L β 0 (fun _ => 1) A B = Auxiliary93.kernel L β A B := by
  rw [Auxiliary93.kernel_expand hb]
  refine tsum_congr fun E => ?_
  have hTest x y : (∫⁻ ω, Auxiliary170.offTest (A ∪ B) E (fun _ => 1) x y ω ∂percolationMeasure L β) = Auxiliary93.shapeProb L β (A ∪ B) E := by
    unfold Auxiliary93.shapeProb
    rw [← lintegral_indicator_one (Auxiliary45.measurableSet_mem_clustersOff (A ∪ B) E)]
    simp [Auxiliary170.offTest, Set.indicator_apply]
  simp only [pow_zero, ENNReal.ofReal_one, one_mul, Auxiliary170.J, hTest, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right, Auxiliary170.sum_edge, Auxiliary45.mergeRate_symm L E, mul_comm]
private theorem kpos_test_le (L : ℕ) (β : ℝ≥0) (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1)
    (A B : Finset Site) : Auxiliary170.Kpos L β 0 t A B ≤ Auxiliary170.Kpos L β 0 (fun _ => 1) A B := by
  have hm E x y : (∫⁻ ω, Auxiliary170.offTest (A ∪ B) E t x y ω ∂percolationMeasure L β) ≤
      ∫⁻ ω, Auxiliary170.offTest (A ∪ B) E (fun _ => 1) x y ω ∂percolationMeasure L β := by
    apply lintegral_mono
    intro ω
    simp only [Auxiliary170.offTest, ENNReal.coe_one]
    split_ifs
    · exact_mod_cast ht _
    · rfl
  unfold Auxiliary170.Kpos
  refine tsum_le_tsum fun E => mul_le_mul_right ?_ (ENNReal.ofReal (normalizedVolume L β E ^ 0))
  refine tsum_le_tsum fun l => tsum_le_tsum fun r => ?_
  exact mul_le_mul_right (hm E l.2 r.1) (Auxiliary170.edgeWeight L A E l * Auxiliary170.edgeWeight L E B r)
private theorem weighted_contact_shift (L : ℕ) (β : ℝ≥0) (f : Finset Site → ℝ≥0∞) (hf : ∀ E (z : Site), f (z +ᵥ E) = f E)
    (t : ℕ → ℝ≥0) (A C : Finset Site) (z : Site) : weightedContact L β f t (z +ᵥ A) (z +ᵥ C) = weightedContact L β f t A C := by
  simp only [← Auxiliary170.image_eq_vadd]
  unfold weightedContact
  rw [← (Auxiliary93.translate z).tsum_eq]
  refine tsum_congr fun E => ?_
  rw [Auxiliary93.translate_apply, Auxiliary170.image_eq_vadd E z, hf, ← Auxiliary170.image_eq_vadd E z]
  congr 1
  let e := (Equiv.addRight z).prodCongr (Equiv.addRight z)
  rw [← e.tsum_eq]
  refine tsum_congr fun l => ?_
  rw [← e.tsum_eq]
  refine tsum_congr fun r => ?_
  have hedge (A C : Finset Site) (l : Auxiliary170.EdgeLabels) :
      Auxiliary170.edgeWeight L (A.image (·+z)) (C.image (·+z)) (e l) = Auxiliary170.edgeWeight L A C l := by
    simp [Auxiliary170.edgeWeight, e]
  unfold Auxiliary170.J
  rw [hedge, hedge, ← Finset.image_union]
  congr 1
  rw [← (measurePreserving_shiftConfig L β z).lintegral_comp (Auxiliary170.measurable_offTest ..)]
  exact lintegral_congr (fun ω => Auxiliary170.offTest_shift ..)
private theorem weighted_contact_le {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : Finset Site → ℝ≥0∞) {M : ℝ≥0∞}
    (hf : ∀ E, f E ≤ M) (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (A C : Finset Site) :
    weightedContact L β f t A C ≤ M * Auxiliary93.kernel L β A C := by
  calc
    _ ≤ ∑' E : Finset Site, M * ∑' l, ∑' r, Auxiliary170.J L β A E C t l r := tsum_le_tsum fun E => mul_le_mul_left (hf E) _
    _ = M * Auxiliary170.Kpos L β 0 t A C := by
      simp only [Auxiliary170.Kpos, pow_zero, ENNReal.ofReal_one, one_mul, ENNReal.tsum_mul_left]
    _ ≤ _ := mul_le_mul_right ((kpos_test_le L β t ht A C).trans_eq (kpos_one hb A C)) _
private noncomputable abbrev weightedBlock (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (f : Finset Site → ℝ≥0∞) (t : ℕ → ℝ≥0) (A C : Auxiliary170.Shape) :=
  (∑' z, mFourier z θ * ((weightedContact L β f t A.val (z +ᵥ C.val)).toReal : ℂ)) /
    ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
private noncomputable def shiftShape (A : Auxiliary170.Shape) (s : Site) : Auxiliary170.Shape :=
  ⟨s +ᵥ A.val, by rw [← Auxiliary170.image_eq_vadd]; exact A.property.image _⟩
private theorem weightedBlock_shift (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (f : Finset Site → ℝ≥0∞) (hf : ∀ E (z : Site), f (z +ᵥ E) = f E) (t : ℕ → ℝ≥0) (A C : Auxiliary170.Shape) (s r : Site) :
    weightedBlock L β θ f t (shiftShape A s) (shiftShape C r) = mFourier (s-r) θ * weightedBlock L β θ f t A C := by
  simp only [weightedBlock, shiftShape, Finset.card_vadd_finset, ← mul_div_assoc]
  congr 1
  rw [← (Equiv.addRight (s-r)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  simp only [Equiv.coe_addRight, mFourier_add, ← add_vadd]
  rw [show z + (s-r) + r = s + z by abel, add_vadd, weighted_contact_shift L β f hf t]
  ring
private theorem weightedBlock_norm_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f : Finset Site → ℝ≥0∞) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ E, f E ≤ ENNReal.ofReal M)
    (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (A C : Auxiliary170.Shape) :
    ‖weightedBlock L β θ f t A C‖ₑ ≤ ENNReal.ofReal (M / flowG L β ^ 2) := by
  have hG := Auxiliary243.flowG_pos hL hb
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hA := A.property.card_pos
  have hC := C.property.card_pos
  let D := flowG L β ^ 2 * chiReal L β * (A.val.card : ℝ) * C.val.card
  have hd : 0 < D := by dsimp only [D]; positivity
  have hle (z : Site) := weighted_contact_le hb f hf t ht A.val (z +ᵥ C.val)
  have hfin (z : Site) : Auxiliary93.kernel L β A.val (z +ᵥ C.val) ≠ ⊤ := by
    rw [← kpos_one hb]
    exact (Auxiliary170.Kpos_finite hL hb 0 (fun _ => 1) (fun _ => le_rfl) _ _).ne
  have hf' (z : Site) := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin z)) (hle z)
  have h (z : Site) : ‖mFourier z θ * ((weightedContact L β f t A.val (z +ᵥ C.val)).toReal : ℂ)‖ₑ ≤
      ENNReal.ofReal M * ‖((Auxiliary93.kernel L β A.val (C.val.image (· + z))).toReal : ℂ)‖ₑ := by
    rw [eNorm_mul, Auxiliary93.enorm_real _ (hf' z), Auxiliary170.image_eq_vadd, Auxiliary93.enorm_real _ (hfin z)]
    have hφ : ‖mFourier z θ‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr (Auxiliary23.norm_mFourier_apply_le θ z)
    exact (mul_le_of_le_one_left' hφ).trans (hle z)
  rw [weightedBlock, ← ofReal_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le,
    ENNReal.ofReal_div_of_pos hd, ofReal_norm]
  refine (ENNReal.div_le_div_right (eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum h)) _).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (ENNReal.div_le_div_right (mul_le_mul_right (Auxiliary93.kernel_shift_majorant hL hb A.val C.val) _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_div_of_pos hd]
  congr 1
  dsimp only [D]
  field_simp
private noncomputable abbrev shapeWeight (L : ℕ) (β : ℝ≥0) (A : Auxiliary170.Shape) := (Auxiliary1034.prob L β A).toReal
private theorem prob_ne_top (L : ℕ) (β : ℝ≥0) (A : Auxiliary170.Shape) : Auxiliary1034.prob L β A ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _))
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
private theorem shapeWeight_sum {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) : HasSum (shapeWeight L β) 1 := by
  have hp : (∑' A : Auxiliary170.Shape, Auxiliary1034.prob L β A) = 1 := by
    simpa only [Auxiliary1034.prob_eval hb, mul_one] using Auxiliary265.volumeBiased_one hb
  have ht := ENNReal.summable_toReal (hp ▸ ENNReal.one_ne_top)
  have hs := ENNReal.tsum_toReal_eq (prob_ne_top L β)
  rw [hp, ENNReal.toReal_one] at hs
  exact hs ▸ ht.hasSum
private def ShapeCovariant (θ : UnitAddTorus (Fin 6)) (v : Auxiliary170.Shape → ℂ) : Prop :=
  ∀ A s, v (shiftShape A s) = mFourier s θ * v A
private noncomputable abbrev liftShape (v : Auxiliary170.Shape → ℂ) :
    Set Site → ℂ := finLift fun A => if h : A.Nonempty then v ⟨A, h⟩ else 0
private theorem liftShape_apply (v : Auxiliary170.Shape → ℂ) (A : Auxiliary170.Shape) : liftShape v A.val = v A := by
  simp only [liftShape, finLift_coe, dite_eq_left A.property]
private theorem liftShape_covariant {θ : UnitAddTorus (Fin 6)} {v : Auxiliary170.Shape → ℂ}
    (h : ShapeCovariant θ v) : IsCovariant θ (liftShape v) := by
  intro A hA z
  rw [← hA.coe_toFinset, ← Finset.coe_vadd_finset]
  obtain h | hne := hA.toFinset.eq_empty_or_nonempty
  · rw [h, Finset.vadd_finset_empty]
    change liftShape v ((∅ : Finset Site) : Set Site) = mFourier z θ * liftShape v ((∅ : Finset Site) : Set Site)
    rw [liftShape, finLift_coe]
    simp
  · change liftShape v (shiftShape ⟨hA.toFinset, hne⟩ z).val = mFourier z θ * liftShape v (⟨hA.toFinset, hne⟩ : Auxiliary170.Shape).val
    rw [liftShape_apply, show liftShape v (hA.toFinset : Set Site) = v ⟨hA.toFinset, hne⟩
      from liftShape_apply v ⟨hA.toFinset, hne⟩]
    exact h ⟨hA.toFinset, hne⟩ z
private theorem liftShape_square {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) (v : Auxiliary170.Shape → ℂ) :
    volumeBiased L β (fun A => ‖liftShape v A‖ₑ ^ 2) = squareSize (shapeWeight L β) v := by
  have hp (A : Auxiliary170.Shape) : ENNReal.ofReal (shapeWeight L β A) = Auxiliary1034.prob L β A := ENNReal.ofReal_toReal (prob_ne_top L β A)
  simp only [squareSize, Auxiliary1034.prob_eval hb, liftShape_apply, hp]
private noncomputable abbrev ordinaryBlock (L : ℕ) (β : ℝ≥0) (θ : Freq) := weightedBlock L β θ (fun _ => 1) (fun _ => 1)
private theorem ordinary_coeff {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (A C : Shape) :
    ((weightedContact L β (fun _ => 1) (fun _ => 1) A.val C.val).toReal : ℂ) =
      markedContactKernel L β (fun _ _ _ _ => 1) A.val C.val := by
  rw [← weighted_contact_eq hL hb (fun _ => 1) 0 (fun _ => by simp [Auxiliary170.volumeMark])
    (fun _ => 1) (fun _ => le_rfl)]
  unfold markedContactKernel
  refine integral_congr_ae ((Auxiliary45.ae_all_clusters_finite hb).mono fun ω hω => tsum_congr fun E => ?_)
  have hE : E.val.Finite := by
    obtain ⟨x, _, hE⟩ := E.property
    rw [hE]
    exact (hω x).subset fun _ hy => isUpperSet_connection _ _
      (show closeAt (A.val ∪ C.val) ω ≤ ω by intro e; cases h : ω e <;> simp [closeAt, h]) hy
  simp only [ENNReal.toReal_one, Complex.ofReal_one, finLift, dite_eq_left hE, NNReal.coe_one, mul_one]
private theorem mFourier_zero_at (z : Site) : mFourier z (0 : Freq) = 1 := by
  simp [mFourier]
private theorem kernel_domination {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq)
    (f : Finset Site → ℝ≥0∞) {D : ℝ} (hD : 0 ≤ D) (hf : ∀ E, f E ≤ ENNReal.ofReal D)
    (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (A C : Shape) : ‖weightedBlock L β θ f t A C‖ ≤ D * (ordinaryBlock L β 0 A C).re ∧
      0 ≤ (ordinaryBlock L β 0 A C).re ∧ (ordinaryBlock L β 0 A C) = ((ordinaryBlock L β 0 A C).re : ℂ) := by
  let den : ℝ := flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card
  have hd : 0 < den := by
    have hG := Auxiliary243.flowG_pos hL hb
    have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
    have hA := A.property.card_pos
    have hC := C.property.card_pos
    dsimp only [den]
    positivity
  let K (z : Site) := (weightedContact L β (fun _ => 1) (fun _ => 1) A.val (z +ᵥ C.val)).toReal
  have hK (z : Site) : K z = Auxiliary77.contact L β A (shiftShape C z) := by
    exact Complex.ofReal_injective ((ordinary_coeff hL hb A (shiftShape C z)).trans (Auxiliary120.contact_eq ..))
  have hs : Summable K := by
    have h := (Auxiliary77.contact_fourier_summable hb 0 A C)
    apply Complex.summable_ofReal.mp
    refine h.congr fun z => ?_
    have he : Auxiliary77.shift C z = shiftShape C z := by
      apply Subtype.ext
      change C.val.map (Equiv.addRight z).toEmbedding = z +ᵥ C.val
      rw [Finset.map_eq_image]
      exact Auxiliary170.image_eq_vadd C.val z
    simp only [he, ← hK, mFourier_zero_at, one_mul]
  have hB : ordinaryBlock L β 0 A C = (((∑' z, K z) / den : ℝ) : ℂ) := by
    simp only [ordinaryBlock, weightedBlock, mFourier_zero_at, one_mul, K, den, Complex.ofReal_div, Complex.ofReal_tsum]
  have hdom (z : Site) : ‖mFourier z θ * ((weightedContact L β f t A.val (z +ᵥ C.val)).toReal : ℂ)‖ ≤ D * K z := by
    rw [norm_mul, Auxiliary77.phase_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have h := weighted_contact_le hb f hf t ht A.val (z +ᵥ C.val)
    have h0 : weightedContact L β (fun _ => 1) (fun _ => 1) A.val (z +ᵥ C.val) = Auxiliary93.kernel L β A.val (z +ᵥ C.val) := by
      simpa [weightedContact, Auxiliary170.Kpos] using kpos_one hb A.val (z +ᵥ C.val)
    rw [← h0] at h
    have hs0 : weightedContact L β (fun _ => 1) (fun _ => 1) A.val (z +ᵥ C.val) ≠ ⊤ := by
      rw [h0, ← kpos_one hb]
      exact (Auxiliary170.Kpos_finite hL hb 0 (fun _ => 1) (fun _ => le_rfl) _ _).ne
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs0) h).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD])
  have hs' := (hs.mul_left D).of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  rw [hB, Complex.ofReal_re]
  refine ⟨?_, div_nonneg (tsum_nonneg fun _ => ENNReal.toReal_nonneg) hd.le, rfl⟩
  rw [weightedBlock, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hdom (hs.mul_left D))
private theorem square_le {X : Type*} (w : X → ℝ) (u v : X → ℂ) {D : ℝ} (hD : 0 ≤ D) (h : ∀ A, ‖u A‖ ≤ D * ‖v A‖) :
    squareSize w u ≤ ENNReal.ofReal D ^ 2 * squareSize w v := by
  unfold squareSize
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [mul_left_comm, ← mul_pow]
  have hA : ‖u A‖ₑ ≤ ENNReal.ofReal D * ‖v A‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hD]
    exact ENNReal.ofReal_le_ofReal (h A)
  exact mul_le_mul_right (pow_le_pow_left' hA _) _
private noncomputable abbrev sandwich (good : Shape → Prop) (M : Shape → ℂ) (K : Shape → Shape → ℂ) : Shape → Shape → ℂ :=
  fun A C => if good A ∧ good C then M A * K A C else 0
private theorem sandwich_square {L : ℕ} {β : ℝ≥0} {θ : Freq} (good : Shape → Prop) (hg : ∀ A z, good (shiftShape A z) ↔ good A)
    (M : Shape → ℂ) (K : Shape → Shape → ℂ) {U : ℝ} (hU : 0 ≤ U) (hM : ∀ A, ‖M A‖ ≤ U) {D : ℝ≥0∞}
    (hK : ∀ (v : Shape → ℂ), ShapeCovariant θ v → (∃ N ≥ (0 : ℝ), ∀ A, ‖v A‖ ≤ N) → squareSize (shapeWeight L β) v < ⊤ →
      squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β) K v) ≤ D ^ 2 * squareSize (shapeWeight L β) v)
    (v : Shape → ℂ) (hv : ShapeCovariant θ v) (hvN : ∃ N ≥ (0 : ℝ), ∀ A, ‖v A‖ ≤ N)
    (hvfin : squareSize (shapeWeight L β) v < ⊤) :
    squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β) (sandwich good M K) v) ≤
      (ENNReal.ofReal U * D) ^ 2 * squareSize (shapeWeight L β) v := by
  let w := shapeWeight L β
  let cut A := if good A then v A else 0
  have hcut : ShapeCovariant θ cut := by
    intro A z
    simp only [cut, hg, hv A z]
    split_ifs <;> simp
  have cut_le (A : Shape) : ‖cut A‖ ≤ ‖v A‖ := by
    by_cases h : good A <;> simp [cut, h]
  have hcutN : ∃ N ≥ (0 : ℝ), ∀ A, ‖cut A‖ ≤ N := by
    obtain ⟨N, hN, hNv⟩ := hvN
    exact ⟨N, hN, fun A => (cut_le A).trans (hNv A)⟩
  have hcs : squareSize w cut ≤ squareSize w v := by
    simpa only [ENNReal.ofReal_one, one_pow, one_mul] using
      square_le w cut v zero_le_one (fun A => (cut_le A).trans_eq (one_mul _).symm)
  have hF := hK cut hcut hcutN (hcs.trans_lt hvfin)
  have he A : Auxiliary77.operate w (sandwich good M K) v A = (if good A then M A else 0) * Auxiliary77.operate w K cut A := by
    rw [Auxiliary77.operate, Auxiliary77.operate, ← tsum_mul_left]
    refine tsum_congr fun C => ?_
    by_cases hA : good A
    · by_cases hC : good C
      · simp only [sandwich, cut, hA, hC, and_self, ite_true]
        ring
      · simp [sandwich, cut, hA, hC]
    · simp [sandwich, hA]
  refine (square_le w _ (Auxiliary77.operate w K cut) hU ?_).trans ?_
  · intro A
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_right (by by_cases h : good A <;> simp [h, hM A, hU]) (norm_nonneg _)
  · rw [mul_pow, mul_assoc]
    exact mul_le_mul_right (hF.trans (mul_le_mul_right hcs (D ^ 2))) _
private noncomputable abbrev capWeight (L : ℕ) (β : ℝ≥0) (cap : ℝ) (k : ℕ) (A : Finset Site) : ℝ≥0∞ :=
  if k = 0 ∨ normalizedVolume L β A ≤ cap then Auxiliary170.volumeMark L β k A else 0
private theorem capWeight_le {L : ℕ} {β : ℝ≥0} {cap : ℝ} (_hc : 0 ≤ cap)
    (k : ℕ) (A : Finset Site) : capWeight L β cap k A ≤ ENNReal.ofReal (cap ^ k) := by
  by_cases hk : k = 0
  · simp [capWeight, Auxiliary170.volumeMark, hk]
  · simp only [capWeight, hk, false_or]
    split_ifs with h
    · exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (div_nonneg ENNReal.toReal_nonneg
          (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) h k)
    · exact bot_le
private theorem capWeight_shift (L : ℕ) (β : ℝ≥0) (cap : ℝ) (k : ℕ)
    (A : Finset Site) (z : Site) : capWeight L β cap k (z +ᵥ A) = capWeight L β cap k A := by
  simp only [capWeight, Auxiliary170.volumeMark, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, Finset.card_vadd_finset]
private theorem capWeight_cast (L : ℕ) (β : ℝ≥0) (cap : ℝ) (k : ℕ) (A : Finset Site) : ((capWeight L β cap k A).toReal : ℂ) =
      if k = 0 ∨ normalizedVolume L β A ≤ cap then (normalizedVolume L β A : ℂ) ^ k else 0 := by
  have hZ : 0 ≤ normalizedVolume L β A :=
    div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  simp only [capWeight, Auxiliary170.volumeMark]
  split_ifs <;> simp [ENNReal.toReal_ofReal (pow_nonneg hZ k)]
private theorem capWeight_norm {L : ℕ} {β : ℝ≥0} {cap : ℝ} (hc : 0 ≤ cap) (k : ℕ) (A : Shape) :
    ‖((capWeight L β cap k A.val).toReal : ℂ)‖ ≤ cap^k := by
  rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (capWeight_le hc k A.val)).trans_eq
    (ENNReal.toReal_ofReal (pow_nonneg hc k))
private theorem cappedBlock_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) (cap : ℝ) (k : ℕ)
    (t : ℕ → ℝ≥0) (ht : ∀ i, t i ≤ 1) (θ : Freq) (A C : Shape) : weightedBlock L β θ (capWeight L β cap k) t A C =
      ∑' z : Site, mFourier z θ * markedContactKernel L β
        (fun η E x y => finLift (fun U => if k = 0 ∨ normalizedVolume L β U ≤ cap then
          (normalizedVolume L β U : ℂ)^k else 0) E * (t (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
            ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ) := by
  have hle (U : Finset Site) : capWeight L β cap k U ≤ Auxiliary170.volumeMark L β k U := by
    unfold capWeight
    split_ifs <;> simp
  simp_rw [weightedBlock, ← tsum_div_const, ← weighted_contact_eq hL hb _ k hle t ht, capWeight_cast]
private theorem good_shift (L : ℕ) (β : ℝ≥0) (a : ℝ≥0∞) (A : Shape) (z : Site) :
    boundaryOverlapWeight L β (shiftShape A z).val ≤ a ↔ boundaryOverlapWeight L β A.val ≤ a := by
  simp only [shiftShape, Finset.coe_vadd_finset, boundaryOverlapWeight, translationClass_vadd]
private noncomputable abbrev ball (L : ℕ) (β : ℝ≥0) := {θ | torusFreqNorm θ * corrLength L β ≤ flowLambda L β ^ (-1/128:ℝ)}
private theorem marked_square {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) {D : ℝ≥0∞}
    (good : Shape → Prop)
    (hop : ∀ v, ShapeCovariant 0 v → (∃ N ≥ (0 : ℝ), ∀ A, ‖v A‖ ≤ N) → squareSize (shapeWeight L β) v < ⊤ →
      squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β) (sandwich good (fun _ => 1) (ordinaryBlock L β 0)) v) ≤
        D^2 * squareSize (shapeWeight L β) v) (f : Finset Site → ℝ≥0∞) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ E, f E ≤ ENNReal.ofReal M)
    (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (v : Shape → ℂ) (hv : ShapeCovariant θ v) {N : ℝ} (hN : 0 ≤ N) (hvN : ∀ A, ‖v A‖ ≤ N)
    (hvfin : squareSize (shapeWeight L β) v < ⊤) :
    squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β)
      (sandwich good (fun _ => 1) (weightedBlock L β θ f t)) v) ≤
      (ENNReal.ofReal M * D) ^ 2 * squareSize (shapeWeight L β) v := by
  let w := shapeWeight L β
  let Abs (A : Shape) := (‖v A‖ : ℂ)
  have hAbs (A : Shape) : ‖Abs A‖ = ‖v A‖ := by simp [Abs]
  have hAbsE (A : Shape) : ‖Abs A‖ₑ = ‖v A‖ₑ := by simp only [← ofReal_norm, hAbs]
  have hAbsS : squareSize w Abs = squareSize w v := by simp only [squareSize, hAbsE]
  have hcov : ShapeCovariant 0 Abs := by
    intro A z
    simp only [Abs, hv A z, mFourier_zero_at, one_mul, norm_mul, Auxiliary77.phase_norm]
  have hS := hop Abs hcov ⟨N, hN, fun A => (hAbs A).trans_le (hvN A)⟩ (hAbsS.symm ▸ hvfin)
  rw [hAbsS] at hS
  refine (square_le w _ _ hM ?_).trans ((mul_le_mul_right hS _).trans_eq (by rw [mul_pow, mul_assoc]))
  intro A
  let B := sandwich good (fun _ => 1) (ordinaryBlock L β 0)
  let K := sandwich good (fun _ => 1) (weightedBlock L β θ f t)
  have hB (C : Shape) : ‖K A C‖ ≤ M * (B A C).re ∧ 0 ≤ (B A C).re ∧
      B A C = ((B A C).re : ℂ) := by
    by_cases h : good A ∧ good C
    · simpa [B, K, sandwich, h] using kernel_domination hL hb θ f hM hf t ht A C
    · simp [B, K, sandwich, h]
  have hF (C : Shape) : 0 ≤ w C * (B A C).re * ‖v C‖ := mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hB C).2.1) (norm_nonneg _)
  have hbound (C : Shape) : w C * (B A C).re * ‖v C‖ ≤ w C * (flowG L β ^ 2)⁻¹ * N := by
    have h := weightedBlock_norm_le hL hb 0 (fun _ => 1) zero_le_one (fun _ => by simp)
      (fun _ => 1) (fun _ => le_rfl) A C
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 1 / flowG L β ^ 2)] at h
    have hcut : ‖B A C‖ ≤ (flowG L β ^ 2)⁻¹ := by
      by_cases hg : good A ∧ good C
      · simpa [B, sandwich, hg, ordinaryBlock, one_div] using h
      · simp [B, sandwich, hg]
        positivity
    have hh : ‖B A C‖ = (B A C).re := by
      rw [show ‖B A C‖ = ‖((B A C).re : ℂ)‖ from congrArg norm (hB C).2.2, Complex.norm_real, Real.norm_of_nonneg (hB C).2.1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hh ▸ hcut) ENNReal.toReal_nonneg)
      (hvN C) (norm_nonneg _) (by positivity)
  have hsum := ((shapeWeight_sum hb).summable.mul_right _ |>.mul_right N).of_nonneg_of_le hF hbound
  have hnorm (C : Shape) : ‖(w C : ℂ) * K A C * v C‖ ≤ M * (w C * (B A C).re * ‖v C‖) := by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ w C from ENNReal.toReal_nonneg)]
    calc
      _ ≤ w C * (M * (B A C).re) * ‖v C‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB C).1 ENNReal.toReal_nonneg) (norm_nonneg _)
      _ = _ := by ring
  have hsum' := (hsum.mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  have heq : Auxiliary77.operate w B Abs A = ((∑' C, w C * (B A C).re * ‖v C‖ : ℝ) : ℂ) := by
    rw [Auxiliary77.operate, Complex.ofReal_tsum]
    refine tsum_congr fun C => ?_
    simp only [Complex.ofReal_mul, Abs]
    rw [← (hB C).2.2]
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg hF), ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsum').trans (hsum'.tsum_le_tsum hnorm (hsum.mul_left M))
private noncomputable abbrev psi (L : ℕ) (β : ℝ≥0) (θ : Freq) := F22.psiAtFrequency L β θ ^ 2
private noncomputable abbrev major (L : ℕ) (β : ℝ≥0) (θ : Freq) := Auxiliary344.profile (corrLength L β) (-5) θ
private theorem major_integral (hξ : 0 < corrLength L β) :
    (∫⁻ θ, ENNReal.ofReal (major L β θ) ∂nuMeasure L β) ≤ ENNReal.ofReal (12^6) := by
  let ξ := corrLength L β
  have hp := Auxiliary344.profile_norm ξ (-5) 1 hξ one_pos (by norm_num)
  have h6 (x : ℝ) : x ^ (6 : ℝ) = x ^ (6 : ℕ) := by simp
  simp only [ENNReal.ofReal_one,div_one,one_mul,show (2 : ℝ) / ((2 - -5) / 6 - 1) = 12 by norm_num, h6] at hp
  rw [Real.rpow_neg (show 0 ≤ ξ from hξ.le), h6] at hp
  have hm := (Auxiliary344.continuous_profile ξ (-5) hξ.le).aestronglyMeasurable (μ := nuMeasure L β)
  change (∫⁻ θ, ENNReal.ofReal (Auxiliary344.profile ξ (-5) θ) ∂nuMeasure L β) ≤ _
  rw [lintegral_congr (fun θ => (Real.eNorm_eq_ofReal (Auxiliary344.profile_nonneg ξ (-5) hξ.le θ)).symm)]
  rw [← eLpNorm_one_eq_lintegral_eNorm hm,eLpNorm_nuMeasure hξ]
  refine (mul_le_mul_right hp _).trans_eq ?_
  simp only [ENNReal.toReal_one,inv_one,mul_one,h6,← ENNReal.ofReal_mul (pow_nonneg hξ.le _)]
  congr 1
  unfold ξ
  field_simp
private theorem decay (hξ : 0 < corrLength L β) {d X : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (θ : Freq) (ht : torusFreqNorm θ * corrLength L β ≤ d ^ (-1/128 : ℝ)) :
    let e := d ^ (1/576 : ℝ)
    let U := X*d ^ (-0.574 : ℝ)
    psi L β θ ^ 2 * e + U^2 * (e^2)^347 ≤ (24^4 + X^2 * 2^7) * e * major L β θ := by
  intro e U
  let r := torusFreqNorm θ * corrLength L β
  have hr : 0 ≤ r := by unfold r torusFreqNorm; positivity
  have hrad : ((1+r)^7)⁻¹ ≤ major L β θ := by
    have h := Auxiliary344.radial_le_profile _ (-5) hξ.le (by norm_num) θ
    rw [show (-2 + -5 : ℝ) = -((7 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by unfold torusFreqNorm; positivity),Real.rpow_natCast] at h
    exact h
  have hψ : F22.psiAtFrequency L β θ ≤ 24 / (1+r)^2 := by
    rw [F22.psiAtFrequency,Auxiliary460.psi_eq,← one_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by unfold r; nlinarith [sq_nonneg (r-1)])
  have hy : psi L β θ ^ 2 ≤ 24^4 * major L β θ := by
    have hψ₀ : 0 ≤ F22.psiAtFrequency L β θ := by rw [F22.psiAtFrequency,Auxiliary460.psi_eq]; positivity
    rw [psi, ← pow_mul]
    refine (pow_le_pow_left₀ hψ₀ hψ 4).trans ?_
    rw [div_pow, ← pow_mul,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+r) (by decide : 7 ≤ 2*4))).trans hrad) (by norm_num)
  have hz : d ^ (7/128 : ℝ) ≤ 2^7 * major L β θ := by
    have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num : (-1/128:ℝ) ≤ 0)
    have h : 1+r ≤ 2 * d^(-1/128:ℝ) := (add_le_add h1 ht).trans_eq (two_mul _).symm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hrad (by norm_num))
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 7) (by positivity)).trans_eq ?_
    rw [mul_pow, mul_left_comm, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_add hd]
    norm_num
  rw [add_mul,add_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ e)).trans_eq (by ring)) ?_
  calc
    _ = X^2 * d ^ ((-0.574:ℝ)*2 + (1/576)*2*347) := by
      unfold U e
      rw [mul_pow, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hd.le,
        mul_assoc, ← Real.rpow_add hd]
      norm_num
    _ ≤ X^2 * d ^ ((1/576:ℝ)+7/128) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) (sq_nonneg _)
    _ ≤ _ := by
      rw [Real.rpow_add hd]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ e))
        (sq_nonneg X)).trans_eq (by ring)
end Z6.Auxiliary2974.WideBallTraceWordExpansion
end
