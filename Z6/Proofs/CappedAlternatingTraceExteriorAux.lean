module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.AlternatingCycleSmallVolumeMassAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.MarkedRowCrudeSquareBound
import all Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Exterior frequencies of the capped alternating trace

Two ordinary factors provide a square-integral bound. The operator norms of the remaining factors
give the exterior power.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6.Auxiliary2975.CappedAlternatingTraceExterior

private abbrev Site := Fin 6 → ℤ

private noncomputable abbrev kernelCompose {X : Type*} (w : X → ℝ)
    (K J : X → X → ℂ) (x z : X) :=
  ∑' y, (w y : ℂ) * K x y * J y z

private noncomputable abbrev squareSize {X : Type*} (w : X → ℝ) (v : X → ℂ) :=
  ∑' x, ENNReal.ofReal (w x) * ‖v x‖ₑ ^ 2

private noncomputable abbrev kernelEnergy {X : Type*} (w : X → ℝ) (K : X → X → ℂ) :=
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

private theorem bounded_cycle_summable {X : Type*} {m : ℕ} [NeZero m]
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

private theorem weighted_cycle_hs {X : Type*} (w : X → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (hw : HasSum w 1) (P : (X → X → ℂ) → Prop) (Q : (X → ℂ) → Prop)
    (hPcomp : ∀ J H, P J → P (kernelCompose w J H))
    (hPQ : ∀ J, P J → ∀ y, Q (fun x => J x y))
    (n : ℕ) (K : Fin (n+2) → X → X → ℂ) (hP : ∀ j, P (K j))
    (R : ℝ) (hR₀ : 0 ≤ R) (hR : ∀ j x y, ‖K j x y‖ ≤ R)
    (r : Fin n → ℝ≥0∞) (hr : ∀ i, r i ≠ ⊤)
    (hop : ∀ i v, Q v → (∃ N ≥ (0 : ℝ), ∀ x, ‖v x‖ ≤ N) → squareSize w v < ⊤ →
      squareSize w (Auxiliary77.operate w (K i.succ.castSucc) v) ≤ (r i)^2 * squareSize w v)
    (hlast : kernelEnergy w (K (Fin.last (n+1))) < ⊤) :
    ‖∑' A : Fin (n+2) → X, ∏ j, (w (A j) : ℂ) * K j (A j) (A (j+1))‖ₑ ≤
      Auxiliary170.halfPow (kernelEnergy w (K 0)) * Auxiliary170.halfPow (kernelEnergy w (K (Fin.last (n+1)))) *
        ∏ i, r i := by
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
    have hsz : Auxiliary170.halfPow (kernelEnergy w (J (Fin.last (n+1)))) ≤
        r (Fin.last n) * Auxiliary170.halfPow (kernelEnergy w (K q)) := by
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

private theorem complex_shape_sum {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℂ)
    (M : ℝ) (hF : ∀ A : Auxiliary170.Shape, ‖F A.val‖ ≤ M) :
    volumeBiasedComplex L β (fun _ A => F A) =
      ∑' A : Auxiliary170.Shape, (Auxiliary1034.prob L β A).toReal * F A.val := by
  classical
  let s (A : Auxiliary170.Shape) := {ω : Bond → Bool | cluster ω 0 = (A.val : Set Site)}
  let V (A : Auxiliary170.Shape) := (s A).indicator (fun _ => (A.val.card : ℂ) * F A.val)
  have hm (A) : Measurable (V A) := measurable_const.indicator (measurableSet_cluster_eq 0 A.val)
  have hnorm : ∑' A, ∫⁻ ω, ‖V A ω‖ₑ ∂percolationMeasure L β ≠ ⊤ := by
    have hχ : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hb).ne
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hχ)
    have he A : (∫⁻ ω, ‖V A ω‖ₑ ∂percolationMeasure L β) =
        (percolationMeasure L β) (s A) * ‖(A.val.card : ℂ) * F A.val‖ₑ := by
      have hsA : MeasurableSet (s A) := measurableSet_cluster_eq 0 A.val
      simp only [V, eNorm_indicator_eq_indicator_eNorm]
      rw [lintegral_indicator_const hsA, mul_comm]
    have hs : (∑' A : Auxiliary170.Shape, Auxiliary1034.prob L β A) = 1 := by
      simpa only [Auxiliary1034.prob_eval hb, mul_one] using Auxiliary265.volumeBiased_one hb
    rw [← mul_one (ENNReal.ofReal M * susceptibility L β), ← hs, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => ?_
    rw [he, eNorm_mul, ← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
    have hval : (susceptibility L β) * Auxiliary1034.prob L β A =
        (percolationMeasure L β) (s A) * A.val.card := by
      rw [Auxiliary1034.prob, mul_comm, ENNReal.div_mul_cancel (zero_lt_one.trans_le (one_le_susceptibility L β)).ne' hχ, mul_comm]
    rw [mul_assoc, hval]
    calc
      _ = ENNReal.ofReal ‖F A.val‖ * ((percolationMeasure L β) (s A) * A.val.card) := by
        rw [ofReal_norm]
        ac_rfl
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (hF A)) _
  have he : (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)) =ᵐ[percolationMeasure L β]
      fun ω => ∑' A, V A ω := by
    filter_upwards [Auxiliary257.ae_cluster_finite hb] with ω hω
    let A := hω.toFinset
    have hA : (A : Set Site) = cluster ω 0 := hω.coe_toFinset
    have hne : A.Nonempty := ⟨0, by rw [← Finset.mem_coe, hA]; exact mem_cluster_self _ _⟩
    rw [← hA, tsum_eq_single ⟨A, hne⟩]
    · dsimp only [V]
      rw [Set.indicator_of_mem (show ω ∈ s ⟨A, hne⟩ from hA.symm)]
      simp only [Auxiliary214.encard_toReal_coe, Complex.ofReal_natCast]
    · intro B hB
      apply Set.indicator_of_notMem
      intro hmem
      exact hB (Subtype.ext (Finset.coe_injective ((hmem : cluster ω 0 = _).symm.trans hA.symm)))
  rw [volumeBiasedComplex, integral_congr_ae he, integral_tsum (fun A => (hm A).aestronglyMeasurable) hnorm,
    ← tsum_div_const]
  refine tsum_congr fun A => ?_
  rw [show V A = _ by rfl, integral_indicator_const _ (measurableSet_cluster_eq 0 A.val)]
  simp only [Auxiliary1034.prob, ENNReal.toReal_div, ENNReal.toReal_mul, Complex.ofReal_mul, Complex.ofReal_div,
    ENNReal.toReal_natCast, Complex.ofReal_natCast, Complex.real_smul, measureReal_def, chiReal_coe]
  ring

private noncomputable def weightedContact (L : ℕ) (β : ℝ≥0) (f : Finset Site → ℝ≥0∞)
    (t : ℕ → ℝ≥0) (A C : Finset Site) :=
  ∑' E : Finset Site, f E * ∑' l, ∑' r, Auxiliary170.J L β A E C t l r
private theorem weighted_contact_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Finset Site → ℝ≥0∞) (n : ℕ) (hf : ∀ E, f E ≤ Auxiliary170.volumeMark L β n E)
    (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (A C : Finset Site) :
    markedContactKernel L β (fun η E x y =>
      finLift (fun D => ((f D).toReal : ℂ)) E * (t (pivotalDist η x y) : ℂ)) A C =
        ((weightedContact L β f t A C).toReal : ℂ) := by
  let V := f
  let w (x y : Site) := ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal (attachWeight L C y)
  let T (E : Finset Site) (ω : Auxiliary170.Config) :=
    V E * ∑ x ∈ E, ∑ y ∈ E, w x y * Auxiliary170.offTest (A ∪ C) E t x y ω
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
  have hne (E : Finset Site) : T E ω ≠ ⊤ :=
    ENNReal.mul_ne_top (hf' E) (ENNReal.sum_ne_top.mpr (fun x _ => hx E x))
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
    simp only [Auxiliary170.offTest, he, ite_true, w, q, ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg ..), ENNReal.coe_toReal, Complex.ofReal_mul]
    ring
  · simp [T, Auxiliary170.offTest, he]

private theorem kpos_one {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A B : Finset Site) : Auxiliary170.Kpos L β 0 (fun _ => 1) A B = Auxiliary93.kernel L β A B := by
  rw [Auxiliary93.kernel_expand hb]
  refine tsum_congr fun E => ?_
  have hTest x y : (∫⁻ ω, Auxiliary170.offTest (A ∪ B) E (fun _ => 1) x y ω ∂percolationMeasure L β) =
      Auxiliary93.shapeProb L β (A ∪ B) E := by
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

private theorem weighted_contact_shift (L : ℕ) (β : ℝ≥0)
    (f : Finset Site → ℝ≥0∞) (hf : ∀ E (z : Site), f (z +ᵥ E) = f E)
    (t : ℕ → ℝ≥0) (A C : Finset Site) (z : Site) :
    weightedContact L β f t (z +ᵥ A) (z +ᵥ C) = weightedContact L β f t A C := by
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
    _ ≤ ∑' E : Finset Site, M * ∑' l, ∑' r, Auxiliary170.J L β A E C t l r :=
      tsum_le_tsum fun E => mul_le_mul_left (hf E) _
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
    (f : Finset Site → ℝ≥0∞) (hf : ∀ E (z : Site), f (z +ᵥ E) = f E)
    (t : ℕ → ℝ≥0) (A C : Auxiliary170.Shape) (s r : Site) :
    weightedBlock L β θ f t (shiftShape A s) (shiftShape C r) =
      mFourier (s-r) θ * weightedBlock L β θ f t A C := by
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

private theorem weightedBlock_action {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f : Finset Site → ℝ≥0∞) (n : ℕ) (hf : ∀ E, f E ≤ Auxiliary170.volumeMark L β n E)
    {M N : ℝ} (hM : 0 ≤ M) (_hN : 0 ≤ N) (hfM : ∀ E, f E ≤ ENNReal.ofReal M)
    (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (v : Set Site → ℂ)
    (hv : IsCovariant θ v) (hvN : ∀ A : Auxiliary170.Shape, ‖v A.val‖ ≤ N) (A : Auxiliary170.Shape) :
    markedBlock L β (fun η E x y => finLift (fun D => ((f D).toReal : ℂ)) E *
      (t (pivotalDist η x y) : ℂ)) v A.val =
      Auxiliary77.operate (fun A => (Auxiliary1034.prob L β A).toReal) (weightedBlock L β θ f t) (fun A : Auxiliary170.Shape => v A.val) A := by
  let g : ContactMultiplier := fun η E x y => finLift (fun D => ((f D).toReal : ℂ)) E * (t (pivotalDist η x y) : ℂ)
  let V (C : Finset Site) :=
    (∑' z : Site, markedContactKernel L β g A.val (z +ᵥ C) * v ((z +ᵥ C : Finset Site) : Set Site)) /
      ((flowG L β ^ 2 * chiReal L β * A.val.card * C.card : ℝ) : ℂ)
  have he (C : Auxiliary170.Shape) : finLift V C.val = weightedBlock L β θ f t A C * v C.val := by
    have ht' z := hv (C.val : Set Site) C.val.finite_toSet z
    rw [finLift_coe]
    simp only [V, Finset.coe_vadd_finset, ht', g, weighted_contact_eq hL hb f n hf t ht]
    rw [weightedBlock, div_mul_eq_mul_div, ← tsum_mul_right]
    congr 1
    exact tsum_congr fun _ => by ring
  have hV (C : Auxiliary170.Shape) : ‖finLift V C.val‖ ≤ (M / flowG L β ^ 2) * N := by
    have hM' : 0 ≤ M / flowG L β ^ 2 := div_nonneg hM (sq_nonneg _)
    rw [he, norm_mul]
    have hnorm := weightedBlock_norm_le hL hb θ f hM hfM t ht A C
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM'] at hnorm
    exact mul_le_mul hnorm (hvN C) (norm_nonneg _) hM'
  change markedBlock L β g v A.val = _
  rw [markedBlock, finLift_coe]
  change volumeBiasedComplex L β (fun _ C => finLift V C) = _
  rw [complex_shape_sum hb _ _ hV]
  simp only [he, Auxiliary77.operate, mul_assoc]

private theorem markedBlock_one_action {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (v : Set Site → ℂ) (hv : IsCovariant θ v) {N : ℝ} (hN : 0 ≤ N)
    (hvN : ∀ A : Auxiliary170.Shape, ‖v A.val‖ ≤ N) (A : Auxiliary170.Shape) :
    markedBlock L β (fun _ _ _ _ => 1) v A.val =
      Auxiliary77.operate (fun A => (Auxiliary1034.prob L β A).toReal)
        (weightedBlock L β θ (fun _ => 1) (fun _ => 1)) (fun C : Auxiliary170.Shape => v C.val) A := by
  let g : ContactMultiplier := fun _ E _ _ => finLift (fun _ => (1 : ℂ)) E
  have he (B : Finset Site) : markedContactKernel L β g A.val B =
      markedContactKernel L β (fun _ _ _ _ => 1) A.val B := by
    unfold markedContactKernel
    refine integral_congr_ae ((Auxiliary45.ae_all_clusters_finite hb).mono fun ω hω => tsum_congr fun E => ?_)
    have hE : E.val.Finite := by
      obtain ⟨x, _, hE⟩ := E.property
      rw [hE]
      exact (hω x).subset fun _ hy => isUpperSet_connection _ _
        (show closeAt (A.val ∪ B) ω ≤ ω by intro e; cases h : ω e <;> simp [closeAt, h]) hy
    simp only [g, finLift, dite_eq_left hE]
  suffices h : markedBlock L β (fun _ _ _ _ => 1) v A.val = markedBlock L β g v A.val by
    simp only [h]
    simpa only [g, ENNReal.toReal_one, Complex.ofReal_one, NNReal.coe_one, mul_one] using
      weightedBlock_action hL hb θ (fun _ => 1) 0 (fun _ => by simp [Auxiliary170.volumeMark])
      (by norm_num : 0 ≤ (1 : ℝ)) hN (fun _ => by simp) (fun _ => 1) (fun _ => le_rfl) v hv hvN A
  simp only [markedBlock, finLift_coe, he]

private noncomputable abbrev shapeWeight (L : ℕ) (β : ℝ≥0) (A : Auxiliary170.Shape) :=
  (Auxiliary1034.prob L β A).toReal

private theorem prob_ne_top (L : ℕ) (β : ℝ≥0) (A : Auxiliary170.Shape) : Auxiliary1034.prob L β A ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _))
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'

private theorem shapeWeight_sum {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    HasSum (shapeWeight L β) 1 := by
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
    change liftShape v ((∅ : Finset Site) : Set Site) =
      mFourier z θ * liftShape v ((∅ : Finset Site) : Set Site)
    rw [liftShape, finLift_coe]
    simp
  · change liftShape v (shiftShape ⟨hA.toFinset, hne⟩ z).val =
      mFourier z θ * liftShape v (⟨hA.toFinset, hne⟩ : Auxiliary170.Shape).val
    rw [liftShape_apply, show liftShape v (hA.toFinset : Set Site) = v ⟨hA.toFinset, hne⟩
      from liftShape_apply v ⟨hA.toFinset, hne⟩]
    exact h ⟨hA.toFinset, hne⟩ z

private theorem liftShape_square {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (v : Auxiliary170.Shape → ℂ) :
    volumeBiased L β (fun A => ‖liftShape v A‖ₑ ^ 2) = squareSize (shapeWeight L β) v := by
  have hp (A : Auxiliary170.Shape) : ENNReal.ofReal (shapeWeight L β A) = Auxiliary1034.prob L β A :=
    ENNReal.ofReal_toReal (prob_ne_top L β A)
  simp only [squareSize, Auxiliary1034.prob_eval hb, liftShape_apply, hp]

private abbrev Freq := UnitAddTorus (Fin 6)
private abbrev Shape := Auxiliary170.Shape

private noncomputable abbrev ordinaryBlock (L : ℕ) (β : ℝ≥0) (θ : Freq) :=
  weightedBlock L β θ (fun _ => 1) (fun _ => 1)

private theorem weight_ofReal {L : ℕ} {β : ℝ≥0} (A : Shape) :
    ENNReal.ofReal (shapeWeight L β A) = Auxiliary1034.prob L β A :=
  ENNReal.ofReal_toReal (prob_ne_top L β A)

private theorem block_square {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb₀ : 0 < β)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) {D : ℝ≥0∞}
    (hop : F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) ≤ D)
    (v : Shape → ℂ) (hv : ShapeCovariant θ v) {N : ℝ} (hN : 0 ≤ N) (hvN : ∀ A, ‖v A‖ ≤ N)
    (hvfin : squareSize (shapeWeight L β) v < ⊤) :
    squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β) (ordinaryBlock L β θ) v) ≤
      D ^ 2 * squareSize (shapeWeight L β) v := by
  let p : Auxiliary386.Point L := (⟨β, hb₀, hb⟩, θ)
  let f := liftShape v
  have hmem : f ∈ clusterHilbert L β θ := by
    refine ⟨liftShape_covariant hv, ?_⟩
    simpa only [← eNorm_eq_nnNorm, f, liftShape_square hb] using hvfin
  let fs : clusterHilbert L β θ := ⟨f, hmem⟩
  have hf := Auxiliary386.front_sq (p := p) fs
  let x := Auxiliary386.weightedVec p f hf
  have hx := Auxiliary386.weightedVec_agrees p f hf
  have hm : Auxiliary386.Moves p f := fun A z => Auxiliary120.eval_shift hmem.1 A z
  have hxi := (Auxiliary386.size_of_agrees hm hx).2 (Auxiliary386.weightedVec_support p f hf)
  have hxo := (Auxiliary386.size_of_agrees (Auxiliary386.block_moves hL p hmem.1 hf)
    (Auxiliary386.block_agrees hL p hmem.1 hx)).2 (Auxiliary386.block_support hL p x)
  have hnorm := (Auxiliary386.blockOp hL p).le_opNorm x
  have hreal := ENNReal.ofReal_le_ofReal hnorm
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm,
    ← Auxiliary386.norm_block hL p, ← hxi, ← hxo] at hreal
  have he (A : Shape) : Auxiliary386.block L β f A.val =
      Auxiliary77.operate (shapeWeight L β) (ordinaryBlock L β θ) v A := by
    rw [Auxiliary386.block, markedBlock_one_action hL hb θ f hmem.1 hN (fun A => by
      rw [show f A.val = v A from liftShape_apply v A]; exact hvN A),
      show (fun A : Shape => f A.val) = v from funext (liftShape_apply v)]
  have hs := pow_le_pow_left' hreal (2 : ℕ)
  simp only [mul_pow, Auxiliary386.size, Auxiliary120.half_sq] at hs
  rw [liftShape_square hb] at hs
  have hsp : volumeBiased L β (fun A => ‖Auxiliary386.block L β f A‖ₑ ^ 2) =
      squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β) (ordinaryBlock L β θ) v) := by
    simp only [Auxiliary1034.prob_eval hb, he, squareSize, weight_ofReal]
  rw [hsp] at hs
  change squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β) (ordinaryBlock L β θ) v) ≤
    (F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1))) ^ 2 *
      squareSize (shapeWeight L β) v at hs
  exact hs.trans (mul_le_mul_left (pow_le_pow_left' hop 2) _)

private theorem ordinary_coeff {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (A C : Shape) :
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

private theorem kernel_domination {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq)
    (f : Finset Site → ℝ≥0∞) {D : ℝ} (hD : 0 ≤ D) (hf : ∀ E, f E ≤ ENNReal.ofReal D)
    (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (A C : Shape) :
    ‖weightedBlock L β θ f t A C‖ ≤ D * (ordinaryBlock L β 0 A C).re ∧
      0 ≤ (ordinaryBlock L β 0 A C).re ∧
      (ordinaryBlock L β 0 A C) = ((ordinaryBlock L β 0 A C).re : ℂ) := by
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
    simp only [ordinaryBlock, weightedBlock, mFourier_zero_at, one_mul, K, den, Complex.ofReal_div,
      Complex.ofReal_tsum]
  have hdom (z : Site) : ‖mFourier z θ *
      ((weightedContact L β f t A.val (z +ᵥ C.val)).toReal : ℂ)‖ ≤ D * K z := by
    rw [norm_mul, Auxiliary77.phase_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have h := weighted_contact_le hb f hf t ht A.val (z +ᵥ C.val)
    have h0 : weightedContact L β (fun _ => 1) (fun _ => 1) A.val (z +ᵥ C.val) =
        Auxiliary93.kernel L β A.val (z +ᵥ C.val) := by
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

private theorem ordinary_count {m : ℕ} [NeZero m] (a b : Fin m → ℕ) (J : Finset (Fin m))
    (hr : 4 * (∑ j, (a j + b j)) + 1408 ≤ 2 * m) (hJ : J.card ≤ 3) :
    let P := Finset.univ.filter fun j => b j = 0 ∧ j ∉ J
    352 ≤ P.card ∧ ∃ j, j ∈ P ∧ j + 1 ∈ P ∧ j ≠ j + 1 := by
  classical
  intro P
  let B := Finset.univ.filter fun j => b j ≠ 0
  have hB : B.card ≤ ∑ j, (a j + b j) := by
    calc
      B.card = ∑ j ∈ B, 1 := by simp
      _ ≤ ∑ j ∈ B, (a j + b j) := by
        apply Finset.sum_le_sum
        intro j hj
        have h := (Finset.mem_filter.mp hj).2
        omega
      _ ≤ ∑ j, (a j + b j) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hP : Pᶜ = B ∪ J := by
    ext j
    by_cases hj : b j = 0 <;> simp [P, B, hj]
  have hsmall : Pᶜ.card ≤ (∑ j, (a j + b j)) + 3 := by
    rw [hP]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hB hJ)
  have hc : Pᶜ.card + P.card = m := by
    rw [Finset.card_compl_add_card, Fintype.card_fin]
  refine ⟨by omega, ?_⟩
  by_contra! hn
  have hne (j : Fin m) : j ≠ j + 1 := by
    intro he
    have hm : 1 < m := by omega
    have h : (0 : Fin m) = 1 := add_left_cancel (b := (0 : Fin m)) (by simpa only [add_zero] using he)
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt hm] at hv
  have hsub : P.image (fun j => j + 1) ⊆ Pᶜ := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    simpa only [Finset.mem_compl] using fun hij => hne i (hn i hi hij)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (add_left_injective 1)] at hle
  omega

private theorem scale_gain {d g c : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hc : 0 < c)
    (hg : c * d ^ (0.287 : ℝ) ≤ g) {p n : ℕ} (hp : 352 ≤ p) (hn : n ≤ 4) :
    (d ^ (-1 / 28800 : ℝ)) ^ n * g ^ (-(4 : ℤ)) * d ^ (((p : ℝ) - 2) / 288) ≤
      (c ^ 4)⁻¹ * d ^ (1 / 100 : ℝ) := by
  have hpos : 0 < c * d ^ (0.287 : ℝ) := by positivity
  have hG := pow_le_pow_left₀ hpos.le hg 4
  have hG' := inv_anti₀ (pow_pos hpos 4) hG
  rw [zpow_neg, zpow_ofNat, ← Real.rpow_mul_natCast hd.le]
  calc
    _ ≤ d ^ ((-1 / 28800 : ℝ) * n) * ((c * d ^ (0.287 : ℝ)) ^ 4)⁻¹ *
      d ^ (((p : ℝ) - 2) / 288) := by gcongr
    _ = (c ^ 4)⁻¹ * d ^ (((p : ℝ) - 2) / 288 - (0.287 : ℝ) * 4 + (-1 / 28800) * n) := by
      rw [mul_pow, mul_inv, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_neg hd.le]
      push_cast
      rw [show ((p : ℝ) - 2) / 288 - (0.287 : ℝ) * 4 + (-1 / 28800) * n =
          (-1 / 28800 : ℝ) * n + (-((0.287 : ℝ) * 4) + ((p : ℝ) - 2) / 288) by ring,
        Real.rpow_add hd, Real.rpow_add hd]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_ge hd hd₁
      have hp' : (352 : ℝ) ≤ p := by exact_mod_cast hp
      have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
      linarith

private theorem energy_le {X : Type*} (w : X → ℝ) (hn : ∀ x, 0 ≤ w x) (hw : HasSum w 1)
    (K : X → X → ℂ) {R : ℝ} (_hR₀ : 0 ≤ R) (hR : ∀ x y, ‖K x y‖ ≤ R) :
    kernelEnergy w K ≤ ENNReal.ofReal R ^ 2 := by
  have hw' : ∑' x, ENNReal.ofReal (w x) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hw.summable, hw.tsum_eq, ENNReal.ofReal_one]
  have hb (x y : X) : ‖K x y‖ₑ ≤ ENNReal.ofReal R := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hR x y)
  unfold kernelEnergy
  refine (tsum_le_tsum fun x => tsum_le_tsum fun y => mul_le_mul_right (pow_le_pow_left' (hb x y) 2) _).trans_eq ?_
  simp only [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hw', one_mul]

end Z6.Auxiliary2975.CappedAlternatingTraceExterior

end
