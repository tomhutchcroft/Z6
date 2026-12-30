module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Defs.Sec10
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Defs.Sec5
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.CommonBoundaryWeightForm
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.MarkedRowCrudeSquareBound

/-! # Two-frequency marked cycle profile -/
public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2984.TwoFrequencyMarkedCycleProfile

abbrev Vec := EuclideanSpace ℝ (Fin 6)

theorem profile_mem (p : Vec) : profilePsi p ∈ Set.Icc 0 1 := by
  refine ⟨by unfold profilePsi; positivity, ?_⟩
  unfold profilePsi
  rw [div_le_one (by positivity)]
  linarith [sq_nonneg ‖p‖]

theorem integrable_profile {m : ℕ} (i : Fin (2 * m)) (hi : 0 < i.val)
    (v : Vec) (J : Finset (Fin m)) (profile : Fin m → Vec → ℝ)
    (hp : ∀ j ∈ J, Measurable (profile j) ∧ ∀ p, 0 ≤ profile j p ∧ profile j p ≤ 1) :
    Integrable (fun p => profilePsi p ^ (2 * m - i.val + 1) *
      profilePsi (p + v) ^ (i.val + 1) * ∏ j ∈ J, profile j p) omegaMeasure := by
  have hf : Measurable profilePsi := by unfold profilePsi; fun_prop
  have ht := Finset.measurable_prod J fun j hj => (hp j hj).1
  have hmaj := integrable_twoFrequencyCycleProfile (2*m-i.val+1) (by omega) v
  refine hmaj.mono' ?_ (ae_of_all _ fun p => ?_)
  · exact (((hf.pow_const _).mul ((hf.comp (measurable_id.add_const v)).pow_const _)).mul
      ht).aestronglyMeasurable
  · have hprod := Finset.prod_le_one₀ (s := J) (f := fun j => profile j p)
        (fun j hj => ((hp j hj).2 p).1) (fun j hj => ((hp j hj).2 p).2)
    have hn := Finset.prod_nonneg (s := J) (f := fun j => profile j p)
        fun j hj => ((hp j hj).2 p).1
    have hshift : profilePsi (p + v) ^ (i.val + 1) ≤ profilePsi (p + v) ^ 2 :=
      pow_le_pow_of_le_one (profile_mem _).1 (profile_mem _).2 (by omega)
    have ha := pow_nonneg (profile_mem p).1 (2*m-i.val+1)
    have hb := pow_nonneg (profile_mem (p+v)).1 (i.val+1)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ha hb) hn)]
    exact (mul_le_of_le_one_right (mul_nonneg ha hb) hprod).trans
      (mul_le_mul_of_nonneg_left hshift ha)

abbrev Site := Fin 6 → ℤ

-- Dominate each tested sum over the two contact labels before taking the expectation.
private theorem kernel_le (L : ℕ) (β : ℝ≥0) (F : ContactMultiplier)
    (hF : ∀ η E x y, ‖F η E x y‖ ≤ 1) (A C : Auxiliary77.Shape) :
    ‖markedContactKernel L β F A.val C.val‖ ≤ Auxiliary77.contact L β A C := by
  classical
  let U := A.val ∪ C.val
  let a (x : Site) := ENNReal.ofReal (attachWeight L A.val x)
  let c (x : Site) := ENNReal.ofReal (attachWeight L C.val x)
  let S (ω : Bond → Bool) := ∑' u, a u * ∑' v : clusterOff U ω u, c v
  have hK (u : Site) (ω : Bond → Bool) : (∑' v : clusterOff U ω u, c v) =
      ∑' v, {ω' : Bond → Bool | v ∈ clusterOff U ω' u}.indicator (fun _ => c v) ω := by
    rw [tsum_subtype (clusterOff U ω u) c]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hm (u : Site) : Measurable fun ω : Bond → Bool => ∑' v : clusterOff U ω u, c v := by
    simp_rw [hK u]
    exact Measurable.tsum fun v => measurable_const.indicator (Auxiliary257.measurableSet_mem_clusterOff U u v)
  have h := eNorm_integral_le_lintegral_eNorm (μ := percolationMeasure L β)
    (fun ω => ∑' E : clustersOff U ω, ∑' x : (E : Set Site), ∑' y : (E : Set Site),
      (attachWeight L A.val x : ℂ) * (attachWeight L C.val y : ℂ) * F (closeAt U ω) E x y)
  change ‖markedContactKernel L β F A.val C.val‖ₑ ≤ _ at h
  have he : ‖markedContactKernel L β F A.val C.val‖ₑ ≤ ∫⁻ ω, S ω ∂percolationMeasure L β := by
    refine h.trans (lintegral_mono fun ω => ?_)
    dsimp only [S]
    rw [← Auxiliary257.tsum_clustersOff_eq U ω a c]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun E => ?_)
    rw [← ENNReal.tsum_mul_right]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun x => ?_)
    rw [← ENNReal.tsum_mul_left]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun y => ?_)
    rw [eNorm_mul, eNorm_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Auxiliary257.attachWeight_nonneg ..),
      Real.norm_of_nonneg (Auxiliary257.attachWeight_nonneg ..)]
    exact mul_le_of_le_one_right' ((ENNReal.ofReal_le_ofReal (hF _ _ _ _)).trans_eq (by simp))
  have hint : ∫⁻ ω, S ω ∂percolationMeasure L β =
      ∑' u, ∑' v, a u * twoPointOff L β U u v * c v := by
    rw [show S = _ from rfl, lintegral_tsum fun u => ((hm u).const_mul _).aemeasurable]
    refine tsum_congr fun u => ?_
    rw [lintegral_const_mul _ (hm u)]
    simp_rw [hK]
    rw [lintegral_tsum fun v => (measurable_const.indicator
      (Auxiliary257.measurableSet_mem_clusterOff U u v)).aemeasurable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    rw [lintegral_indicator_const (Auxiliary257.measurableSet_mem_clusterOff U u v), twoPointOff]
    ring
  rw [hint] at he
  have hpt (u v : Site) : twoPointOff L β U u v ≠ ⊤ := measure_ne_top _ _
  have hr := ENNReal.toReal_mono (Auxiliary154.weightedContact_finite L A C hpt) he
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hr
  exact hr.trans_eq (Auxiliary154.weightedContact_toReal L A C hpt)

private theorem lift_bound (f : Finset Site → ℂ) {d : ℝ} (hd : 0 ≤ d) (hf : ∀ A, ‖f A‖ ≤ d)
    (A : Set Site) : ‖finLift f A‖ ≤ d := by
  by_cases h : A.Finite
  · simpa [finLift, h] using hf h.toFinset
  · simpa [finLift, h] using hd

private theorem tested_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : ContactMultiplier) (hF : ∀ η E x y, ‖F η E x y‖ ≤ 1)
    (g : Set Site → ℂ) {d : ℝ} (hd : 0 ≤ d) (hg : ∀ A, ‖g A‖ ≤ d) (A : Set Site) :
    ‖markedBlock L β F g A‖ ≤ d / flowG L β ^ 2 := by
  classical
  let D := d / flowG L β ^ 2
  have hD : 0 ≤ D := div_nonneg hd (sq_nonneg _)
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  apply lift_bound _ hD _ A
  intro A
  let row (C : Finset Site) :=
    (∑' z : Site, markedContactKernel L β F A (z +ᵥ C) * g (z +ᵥ C : Finset Site)) /
      ((flowG L β ^ 2 * chiReal L β * A.card * C.card : ℝ) : ℂ)
  have hrow (C : Finset Site) : ‖row C‖ ≤ D := by
    obtain rfl | hA := A.eq_empty_or_nonempty
    · simpa [row] using hD
    obtain rfl | hC := C.eq_empty_or_nonempty
    · simpa [row] using hD
    let X : Auxiliary77.Shape := ⟨A,hA⟩
    let Y : Auxiliary77.Shape := ⟨C,hC⟩
    have hzs (z : Site) : z +ᵥ C = (Auxiliary77.shift Y z).val := by
      rw [Auxiliary257.finset_vadd_eq_image]
      ext x
      simp [Auxiliary77.shift, Y]
    have hs := (Auxiliary77.majorant_summable hb X Y).hasSum.mul_right d
    rw [Auxiliary77.majorant_total hL hb] at hs
    have hsum := tsum_of_norm_bounded hs (f := fun z : Site =>
      markedContactKernel L β F A (z +ᵥ C) * g (z +ᵥ C : Finset Site)) (fun z => by
        rw [norm_mul, hzs]
        exact mul_le_mul ((kernel_le L β F hF X _).trans (Auxiliary77.contact_shift_le L β X Y z))
          (hg _) (norm_nonneg _) ((Auxiliary77.contact_nonneg ..).trans (Auxiliary77.contact_shift_le L β X Y z)))
    have hG := Auxiliary243.flowG_pos hL hb
    have hA' : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hC' : 0 < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
    dsimp only [row, D]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    apply (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq
    dsimp only [X, Y]
    field_simp
  change ‖volumeBiasedComplex L β (fun _ => finLift row)‖ ≤ D
  have h := (Auxiliary214.ofReal_norm_volumeBiasedComplex_le hb (finLift row)).trans
    (Auxiliary265.volumeBiased_mono' (G := fun _ => ENNReal.ofReal D)
      (fun B => ENNReal.ofReal_le_ofReal (lift_bound row hD hrow B)))
  have hc := volumeBiased_const_mul hb (ENNReal.ofReal D) (fun _ => 1)
  simp only [mul_one, Auxiliary265.volumeBiased_one hb] at hc
  rw [hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff hD).mp h

theorem integrable_tested {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) :
    Integrable (fun ω : Bond → Bool =>
      let A := cluster ω 0
      ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
        markedBlock L β (fun η _ x y => (t (pivotalDist η x y) : ℂ)) (normalizedMark L β θ) A)
      (percolationMeasure L β) := by
  let d := (Real.sqrt (phi L β θ))⁻¹
  have hd : 0 ≤ d := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hu (A : Set Site) : ‖normalizedMark L β θ A‖ ≤ d := by
    rw [Auxiliary265.normalizedMark_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
    exact mul_le_of_le_one_right hd (Auxiliary265.norm_fourierMark_le θ A)
  have hbnd := tested_bound hL hb (fun η _ x y => (t (pivotalDist η x y) : ℂ))
    (fun η E x y => by simpa using ht (pivotalDist η x y)) (normalizedMark L β θ) hd hu
  have hs (f : Set Site → ℂ) (N : ℝ) (hf : ∀ A, ‖f A‖ ≤ N) : Auxiliary265.nsq L β f ≠ ⊤ := by
    apply (Auxiliary257.vb_lt_top hb _ (ENNReal.ofReal N ^ 2) (by finiteness) _).ne
    intro A
    apply pow_le_pow_left'
    rw [← eNorm_eq_nnNorm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hf A)
  simpa only [mul_assoc] using Auxiliary265.integrable_inner hb (hs _ d hu) (hs _ _ hbnd)

private theorem count_first {n : ℕ} (r i : Fin n) (h : r ≠ i) :
    markVector [r,i] r = 1 := by simp [markVector, h]
private theorem count_second {n : ℕ} (r i : Fin n) (h : r ≠ i) :
    markVector [r,i] i = 1 := by simp [markVector, h]
private def firstIndex {n : ℕ} (r i : Fin n) (h : r ≠ i) : Fin (markVector [r,i] r) :=
  ⟨0, by simp [count_first _ _ h]⟩
private def secondIndex {n : ℕ} (r i : Fin n) (h : r ≠ i) : Fin (markVector [r,i] i) :=
  ⟨0, by simp [count_second _ _ h]⟩
private def twoLabels {n : ℕ} (r i : Fin n) (h : r ≠ i) :
    ((j : Fin n) → Fin (markVector [r,i] j) → Site) ≃ Site × Site where
  toFun v := (v r (firstIndex r i h), v i (secondIndex r i h))
  invFun p j _ := if j = r then p.1 else p.2
  left_inv v := by
    funext j t
    have ht := t.isLt
    by_cases hr : j = r
    · subst j
      simp only [ite_true]; congr 1; apply Fin.ext
      simp only [count_first r i h] at ht
      exact (Nat.eq_zero_of_le_zero (by omega : t.val ≤ 0)).symm
    · by_cases hi : j = i
      · subst j
        simp only [ite_eq_right hr]; congr 1; apply Fin.ext
        simp only [count_second r i h] at ht
        exact (Nat.eq_zero_of_le_zero (by omega : t.val ≤ 0)).symm
      · simp [markVector, Ne.symm hr, Ne.symm hi] at ht
  right_inv p := by simp [h.symm]

private theorem single_sum {v : ℕ} (hv : v = 1) (j : Fin v) (f : Fin v → ℂ) :
    ∑ s, f s = f j := by
  subst v
  simp [Subsingleton.elim j 0]

-- Resolve the two labels before any projection or frequency truncation.
theorem sum_two_labels {n : ℕ} (r i : Fin n) (h : r ≠ i) (A : Fin n → Finset Site)
    (k : UnitAddTorus (Fin 6)) (part : ℂ → ℝ) :
    (∑' v : (j : Fin n) → Fin (markVector [r,i] j) → Site,
      (∏ j, ∏ s, if v j s ∈ A j then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (part (∑ s, ∑ t, mFourier (v i t - v r s) k))) =
      ∑ x ∈ A r, ∑ y ∈ A i, ENNReal.ofReal (part (mFourier (y - x) k)) := by
  classical
  let e := twoLabels r i h
  let H (p : Site × Site) := if p.1 ∈ A r ∧ p.2 ∈ A i then
    ENNReal.ofReal (part (mFourier (p.2 - p.1) k)) else 0
  calc
    _ = ∑' v, H (e v) := tsum_congr fun v => by
      rw [single_sum (count_first r i h) (firstIndex r i h),
        single_sum (count_second r i h) (secondIndex r i h)]
      have Q : (∀ j s, v j s ∈ A j) ↔
          (e v).1 ∈ A r ∧ (e v).2 ∈ A i := by
        refine ⟨fun hv => ⟨hv _ _, hv _ _⟩, ?_⟩
        rintro ⟨hx,hy⟩ j s
        have he := congrFun (congrFun (e.symm_apply_apply v) j) s
        change (if j = r then (e v).1 else (e v).2) = v j s at he
        rw [← he]
        by_cases hr : j = r
        · subst j
          simpa using hx
        · by_cases hi : j = i
          · subst j
            simpa [hr] using hy
          · have hs := s.isLt
            simp [markVector, Ne.symm hr, Ne.symm hi] at hs
      simp only [Fintype.prod_ite_zero,Finset.prod_const_one,Q,ite_mul,one_mul,zero_mul,H]
      rfl
    _ = ∑' p, H p := e.tsum_eq H
    _ = _ := by
      rw [tsum_eq_sum (s := (A r) ×ˢ (A i))]
      · rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        simp [H,hx,hy]
      · intro p hp
        simpa [H, Finset.mem_product] using (ite_eq_right (mt Finset.mem_product.mpr hp) :
          H p = 0)

theorem volume_label_product (A B : Finset Site) (k : UnitAddTorus (Fin 6)) :
    ∑ x ∈ A, ∑ y ∈ B, mFourier (y - x) k =
      ((A.card : ℂ) * conj (fourierMark k A)) * ((B.card : ℂ) * fourierMark k B) := by
  classical
  have mark (C : Finset Site) : (C.card : ℂ) * fourierMark k C = ∑ x ∈ C, mFourier x k := by
    rw [Auxiliary214.fourierMark_coe]
    obtain rfl | hC := C.eq_empty_or_nonempty
    · simp
    · push_cast
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hC.card_pos.ne'), one_mul]
  rw [← show conj ((A.card : ℂ) * fourierMark k A) = (A.card : ℂ) * conj (fourierMark k A) by simp, mark, mark, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sub_eq_add_neg, mFourier_add, mFourier_neg, mul_comm]

private theorem char_add (z : Site) (p k : UnitAddTorus (Fin 6)) :
    mFourier z (p + k) = mFourier z p * mFourier z k := by
  simp [mFourier, fourier_apply, smul_add, AddCircle.toCircle_add, Finset.prod_mul_distrib]

private theorem tsum_product {X : Type*} {m : ℕ} (f : Fin m → X → ℂ) (g : ℂ)
    (h : Summable fun v : Fin m → X => g * ∏ j, f j (v j)) :
    (∑' v : Fin m → X, g * ∏ j, f j (v j)) = g * ∏ j, ∑' x, f j x := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m+1) => X)
    let F (v : X × (Fin m → X)) := (g * f 0 v.1) * ∏ j, f j.succ (v.2 j)
    have he (v) : g * ∏ j, f j (e v j) = F v := by simp [e,F,Fin.prod_univ_succ,mul_assoc]
    have hs : Summable F := (e.summable_iff.mpr h).congr he
    rw [← e.tsum_eq,Fin.prod_univ_succ]
    simp only [he]
    rw [hs.tsum_prod' fun x => hs.prod_factor x]
    have hx (x : X) := ih (fun j => f j.succ) (g*f 0 x) (hs.prod_factor x)
    change (∑' x, ∑' v : Fin m → X, (g*f 0 x)*∏ j, f j.succ (v j)) = _
    refine (tsum_congr hx).trans ?_
    rw [tsum_mul_right,tsum_mul_left,mul_assoc]

/-- Inversion for an absolutely convergent two-frequency word. The zero-sum constraint retains the
character of the displacement along the selected arc. -/
theorem shifted_inversion {ι : Type*} [Countable ι] {m : ℕ}
    (c : ι → Fin m → Site → ℂ) (g : ι → ℂ) (arc : Finset (Fin m)) (k : UnitAddTorus (Fin 6))
    (ht : Summable (fun x : ι × (Fin m → Site) => ‖g x.1 * ∏ j, c x.1 j (x.2 j)‖)) :
    let row := fun (p : UnitAddTorus (Fin 6)) a => g a * ∏ j, ∑' z, c a j z *
      mFourier z (if j ∈ arc then p + k else p)
    (∀ p, Summable (row p)) ∧ Continuous (fun p => ∑' a, row p a) ∧ (∫ p, ∑' a, row p a) =
      ∑' a, ∑' d : Fin m → Site, if ∑ j, d j = 0 then
        (g a * ∏ j, c a j (d j)) * mFourier (∑ j ∈ arc, d j) k else 0 := by
  intro row
  let coeff (x : ι × (Fin m → Site)) := (g x.1 * ∏ j, c x.1 j (x.2 j)) * mFourier (∑ j ∈ arc, x.2 j) k
  let F (p : UnitAddTorus (Fin 6)) (x : ι × (Fin m → Site)) :=
    coeff x * mFourier (∑ j, x.2 j) p
  have hnorm (p) (x) : ‖F p x‖ = ‖g x.1 * ∏ j, c x.1 j (x.2 j)‖ := by
    simp only [F, coeff, norm_mul, Auxiliary77.phase_norm, mul_one]
  have heval (p) (x : ι × (Fin m → Site)) : F p x = g x.1 * ∏ j, c x.1 j (x.2 j) *
      mFourier (x.2 j) (if j ∈ arc then p + k else p) := by
    have hchar (j : Fin m) : mFourier (x.2 j) (if j ∈ arc then p + k else p) =
        (if j ∈ arc then mFourier (x.2 j) k else 1) * mFourier (x.2 j) p := by
      split_ifs <;> simp [char_add, mul_comm]
    simp only [hchar, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
      Auxiliary170.prod_phase, F, coeff, mul_assoc]
  have hsum (p) : Summable (F p) := ht.of_norm_bounded fun x => (hnorm p x).le
  have hrow p a : (∑' d, F p (a,d)) = row p a := by
    simp only [heval,row]
    exact tsum_product (fun j z => c a j z * mFourier z (if j ∈ arc then p+k else p)) (g a)
      (((hsum p).prod_factor a).congr fun d => heval p (a,d))
  have hident p : ∑' x, F p x = ∑' a, row p a :=
    ((hsum p).tsum_prod' fun a => (hsum p).prod_factor a).trans (tsum_congr (hrow p))
  refine ⟨fun p => (hsum p).prod.congr (hrow p), ?_, ?_⟩
  · simp_rw [← hident]
    exact continuous_tsum (fun x => continuous_const.mul (mFourier _).continuous) ht
      (fun x p => (hnorm p x).le)
  have hi (x) : Integrable (fun p => F p x) :=
    (continuous_const.mul (mFourier (∑ j, x.2 j)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmass : Summable (fun x => ∫ p, ‖F p x‖) := by
    simp_rw [hnorm, integral_const]
    simpa using ht
  simp_rw [← hident]
  rw [← integral_tsum_of_summable_integral_norm hi hmass]
  have hval (x) : ∫ p, F p x = if ∑ j, x.2 j = 0 then coeff x else 0 := by
    rw [show (fun p => F p x) = _ from rfl, integral_const_mul, Auxiliary22.integral_mFourier]
    split_ifs <;> simp
  simp_rw [hval]
  have hclosed : Summable (fun x : ι × (Fin m → Site) =>
      if ∑ j, x.2 j = 0 then coeff x else 0) := by
    apply ht.of_norm_bounded
    intro x
    split_ifs
    · simp only [coeff, norm_mul, Auxiliary77.phase_norm, mul_one, le_refl]
    · rw [norm_zero]
      exact norm_nonneg _
  exact hclosed.tsum_prod' fun a => hclosed.prod_factor a

private theorem arc_sum {m : ℕ} [NeZero m] (v : Fin m → Site) (t : Fin m) :
    (∑ j ∈ Finset.Iio t, (v (j+1) - v j)) = v t - v 0 := by
  have hs (n : ℕ) (hn : n < m) :
      (∑ j ∈ Finset.Iio (⟨n,hn⟩ : Fin m), (v (j+1) - v j)) = v ⟨n,hn⟩ - v 0 := by
    induction n with
    | zero =>
      have h0 : Finset.Iio (0 : Fin m) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
        Nat.not_lt_zero j.val (show j < (0 : Fin m) from Finset.mem_Iio.mp hj)
      change (∑ j ∈ Finset.Iio (0 : Fin m), _) = v 0 - v 0
      simp [h0]
    | succ n ih =>
      let j : Fin m := ⟨n,by omega⟩
      have he : Finset.Iio (⟨n+1,hn⟩ : Fin m) = insert j (Finset.Iio j) := by
        ext q
        simp only [Finset.mem_Iio,Finset.mem_insert,Fin.ext_iff, Fin.lt_def,j]
        omega
      have hj : j+1 = (⟨n+1,hn⟩ : Fin m) := by
        apply Fin.ext
        change (n + 1 % m) % m = n+1
        simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : 1 < m)]
      rw [he, Finset.sum_insert (by simp), ih, hj]
      abel
  exact hs t.val t.isLt

abbrev Config := Bond → Bool
abbrev Tuple (m : ℕ) := Fin (2*m) → Finset Site
abbrev Contacts (m : ℕ) := Fin (2*m) → Site × Site

private noncomputable def contacts {m : ℕ} (L : ℕ) (A : Tuple m) (ℓ : Contacts m) : ℝ≥0∞ :=
  let g := ContactGraph.cycle m
  ∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
    ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0

private noncomputable def testWeight {m : ℕ} (t : Fin m → ℕ → ℝ≥0) (η : Fin (2*m) → Config)
    (ℓ : Contacts m) : ℝ≥0∞ :=
  ∏ j : Fin (2*m), if (ContactGraph.cycle m).odd j then
    (t ⟨j.val / 2, by omega⟩ (pivotalDist (η j) (ℓ ((finRotate (2*m)).symm j)).2 (ℓ j).1) : ℝ≥0∞)
    else 1

private def law {m : ℕ} (ω : Option (Fin (2*m)) → Config) (A : Tuple m) : Prop :=
  let g := ContactGraph.cycle m
  (∀ j, g.odd j = false → (A j : Set Site) ∈ clusters (ω (some j))) ∧
    ∀ j, g.odd j = true → (A j : Set Site) ∈ clustersOff (g.evenNeighbourUnion A j) (ω (some j))

private noncomputable def effective {m : ℕ} (ω : Option (Fin (2*m)) → Config) (A : Tuple m)
    (j : Fin (2*m)) : Config :=
  let g := ContactGraph.cycle m
  if g.odd j then closeAt (g.evenNeighbourUnion A j) (ω (some j)) else ω (some j)

private noncomputable def siteDensity {m : ℕ} (L : ℕ) (r : Fin (2*m)) (t : Fin m → ℕ → ℝ≥0)
    (A : Tuple m) (ω : Option (Fin (2*m)) → Config) : ℝ≥0∞ :=
  if law ω A ∧ 0 ∈ A r then
    (∑' ℓ, contacts L A ℓ * testWeight t (effective ω A) ℓ) / (A r).card else 0

private theorem law_iff {m : ℕ} (ω : Option (Fin (2*m)) → Config) (A : Tuple m) :
    (∀ j, if (ContactGraph.cycle m).odd j then (A j : Set Site) ∈
        clustersOff ((ContactGraph.cycle m).evenNeighbourUnion A j) (ω (some j))
      else (A j : Set Site) ∈ clusters (ω (some j))) ↔ law ω A := by
  constructor
  · intro H
    exact ⟨fun j hj => by simpa [hj] using H j, fun j hj => by simpa [hj] using H j⟩
  · intro H j
    cases h : (ContactGraph.cycle m).odd j
    · exact H.1 j h
    · exact H.2 j h

private theorem measurable_siteDensity {m : ℕ} (L : ℕ) (r : Fin (2*m))
    (t : Fin m → ℕ → ℝ≥0) (A : Tuple m) : Measurable (siteDensity L r t A) := by
  classical
  have hrow (ℓ : Contacts m) (j : Fin (2*m)) : Measurable fun ω =>
      if (ContactGraph.cycle m).odd j then
        (t ⟨j.val / 2, by omega⟩ (pivotalDist (effective ω A j)
          (ℓ ((finRotate (2*m)).symm j)).2 (ℓ j).1) : ℝ≥0∞) else 1 := by
    cases he : (ContactGraph.cycle m).odd j
    · exact measurable_const
    · simp only [ite_true, effective, he]
      exact (measurable_of_countable (f := fun n => (t ⟨j.val/2, by omega⟩ n : ℝ≥0∞))).comp
        ((Auxiliary107.pivotalDist_measurable _ _).comp ((measurable_closeAt _).comp (measurable_pi_apply _)))
  have hlaw : MeasurableSet {ω | law ω A} := by
    simp_rw [← law_iff, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    change MeasurableSet ((fun ω : Option (Fin (2*m)) → Config => ω (some j)) ⁻¹' {η | Auxiliary170.rowLaw A j η})
    apply measurable_pi_apply (X := fun _ : Option (Fin (2*m)) => Config) (some j)
    unfold Auxiliary170.rowLaw
    split_ifs
    · exact Auxiliary45.measurableSet_mem_clustersOff _ _
    · simpa only [Auxiliary170.clustersOff_empty] using Auxiliary45.measurableSet_mem_clustersOff ∅ (A j)
  unfold siteDensity
  by_cases hr : (0 : Site) ∈ A r
  · simp only [hr, and_true]
    apply Measurable.ite hlaw
    · exact (Measurable.tsum (fun ℓ => (Finset.measurable_prod _ (fun j _ => hrow ℓ j)).const_mul _)).div_const _
    · exact measurable_const
  · simp only [hr, and_false, ite_false]
    exact measurable_const

noncomputable def testedAtom {m : ℕ} (L : ℕ) (β : ℝ≥0) (r : Fin (2*m)) (t : Fin m → ℕ → ℝ≥0)
    (A : Tuple m) : ℝ≥0∞ :=
  ∫⁻ ω, siteDensity L r t A ω ∂Measure.pi fun _ => percolationMeasure L β

-- The same positive shape weights occur in all four real components.
private theorem component_sum {m : ℕ} (L : ℕ) (β : ℝ≥0) (r i : Fin (2*m)) (h : r ≠ i)
    (t : Fin m → ℕ → ℝ≥0) (k : UnitAddTorus (Fin 6)) (part : ℂ → ℝ) :
    let g := ContactGraph.cycle m
    let a := markVector [r,i]
    exposureIe L β g r a (fun η _ ℓ v =>
      ENNReal.ofReal (part (∑ s : Fin (a r), ∑ u : Fin (a i), mFourier (v i u - v r s) k)) *
        testWeight t η ℓ) =
      (∑' A : Tuple m, testedAtom L β r t A *
        ∑ x ∈ A r, ∑ y ∈ A i, ENNReal.ofReal (part (mFourier (y - x) k))).toReal /
          exposureUnit L β g a := by
  dsimp only
  let W (A : Tuple m) := ∑ x ∈ A r, ∑ y ∈ A i, ENNReal.ofReal (part (mFourier (y-x) k))
  let μ := Measure.pi fun _ : Option (Fin (2*m)) => percolationMeasure L β
  unfold exposureIe
  congr 2
  change (∫⁻ ω, ∑' A : Tuple m, if law ω A ∧ 0 ∈ A r then _ else 0 ∂μ) = _
  have hr (ω : Option (Fin (2*m)) → Config) (A : Tuple m) :
      labelledWeight L (ContactGraph.cycle m) (markVector [r,i]) (fun η _ ℓ v => ENNReal.ofReal (part
        (∑ s : Fin (markVector [r,i] r), ∑ u : Fin (markVector [r,i] i), mFourier (v i u - v r s) k)) * testWeight t η ℓ)
        (effective ω A) A = (∑' ℓ, contacts L A ℓ * testWeight t (effective ω A) ℓ) * W A := by
    unfold labelledWeight
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun ℓ => ?_
    dsimp only [W]
    rw [← sum_two_labels r i h A k part, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    dsimp only [contacts]
    ac_rfl
  have he : (∫⁻ ω, ∑' A : Tuple m, siteDensity L r t A ω * W A ∂μ) =
      ∑' A : Tuple m, testedAtom L β r t A * W A := by
    rw [lintegral_tsum fun A => ((measurable_siteDensity L r t A).mul_const _).aemeasurable]
    exact tsum_congr fun A => lintegral_mul_const _ (measurable_siteDensity L r t A)
  refine Eq.trans (lintegral_congr fun ω => tsum_congr fun A => ?_) he
  dsimp only [siteDensity]
  split_ifs with hA
  · erw [hr ω A]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  · exact (zero_mul _).symm

private theorem signed_series {ι : Type*} (w : ι → ℝ≥0∞) (f : ι → ℂ)
    (hw : (∑' i, w i) ≠ ⊤) (hf : ∀ i, ‖f i‖ ≤ 1) :
    let comp := fun (part : ℂ → ℝ) => (∑' i, w i * ENNReal.ofReal (part (f i))).toReal
    ((comp Complex.re - comp (fun z => -z.re) : ℝ) : ℂ) +
        Complex.I * ((comp Complex.im - comp (fun z => -z.im) : ℝ) : ℂ) =
      ∑' i, ((w i).toReal : ℂ) * f i := by
  intro comp
  have hwi (i) := ne_top_of_le_ne_top hw (le_tsum w i)
  let g (part : ℂ → ℝ) (i : ι) := (w i).toReal * max (part (f i)) 0
  have hc part : comp part = ∑' i, g part i := by
    dsimp only [comp,g]
    rw [ENNReal.tsum_toReal_eq fun i => ENNReal.mul_ne_top (hwi i) ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal']
  have hgs part (h : ∀ i, part (f i) ≤ 1) : Summable (g part) :=
    (ENNReal.summable_toReal hw).of_nonneg_of_le
      (fun i => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
      (fun i => mul_le_of_le_one_right ENNReal.toReal_nonneg (max_le (h i) zero_le_one))
  have dcomp part (h : ∀ i, |part (f i)| ≤ 1) :
      comp part - comp (fun z => -part z) = ∑' i, (w i).toReal * part (f i) := by
    rw [hc part, hc (fun z => -part z), ← (hgs part (fun i => (le_abs_self _).trans (h i))).tsum_sub
      (hgs (fun z => -part z) fun i => (neg_le_abs _).trans (h i))]
    apply tsum_congr
    intro i
    dsimp [g]
    rw [← mul_sub]
    congr 1
    exact posPart_sub_negPart _
  rw [dcomp Complex.re (fun i => (Complex.abs_re_le_norm _).trans (hf i)),
    dcomp Complex.im (fun i => (Complex.abs_im_le_norm _).trans (hf i))]
  let z (i : ι) := ((w i).toReal : ℂ) * f i
  have hz : Summable z := (ENNReal.summable_toReal hw).of_norm_bounded fun i => by
    rw [show z i = _ from rfl, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hf i)
  have hre := Complex.reCLM.hasSum hz.hasSum
  have him := Complex.imCLM.hasSum hz.hasSum
  apply Complex.ext
  · simpa [z, Complex.mul_re] using hre.tsum_eq
  · simpa [z, Complex.mul_im] using him.tsum_eq

private theorem signed_push {X Y S : Type*} (a : X → ℝ≥0∞) (b : Y → ℝ≥0∞) (u : X → S) (v : Y → S)
    (h : ∀ t : S → ℝ≥0∞, (∑' x, a x * t (u x)) = ∑' y, b y * t (v y))
    (w : S → ℝ≥0∞) (F : S → ℂ) (hw : (∑' x, a x * w (u x)) ≠ ⊤) (hF : ∀ z, ‖F z‖ ≤ 1) :
    (∑' x, ((a x * w (u x)).toReal : ℂ) * F (u x)) =
    ∑' y, ((b y * w (v y)).toReal : ℂ) * F (v y) := by
  have eq (part : ℂ → ℝ) := congrArg ENNReal.toReal (h fun z => w z * ENNReal.ofReal (part (F z)))
  have h₁ := signed_series (fun x => a x * w (u x)) (fun x => F (u x)) hw (fun _ => hF _)
  have h₂ := signed_series (fun y => b y * w (v y)) (fun y => F (v y)) ((h w).symm ▸ hw) (fun _ => hF _)
  rw [← h₁, ← h₂]
  simp only [mul_assoc,eq Complex.re,eq Complex.im,eq (fun z => -z.re),eq (fun z => -z.im)]

private noncomputable def labelMass {m : ℕ} (r i : Fin (2*m)) (b : Tuple m → ℝ≥0∞) (p : Tuple m × Site × Site) :
    ℝ≥0∞ := if p.2.1 ∈ p.1 r ∧ p.2.2 ∈ p.1 i then b p.1 else 0

private theorem labelMass_sum {m : ℕ} (r i : Fin (2*m)) (b : Tuple m → ℝ≥0∞) (f : Site → Site → ℝ≥0∞) :
    (∑' p : Tuple m × Site × Site, labelMass r i b p * f p.2.1 p.2.2) =
      ∑' A : Tuple m, b A * ∑ x ∈ A r, ∑ y ∈ A i, f x y := by
  rw [tsum_prod']
  refine tsum_congr fun A => ?_
  rw [tsum_eq_sum (s := (A r) ×ˢ (A i)), Finset.sum_product, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy => by simp [labelMass,hx,hy]
  · intro p hp
    simp [labelMass, mt Finset.mem_product.mpr hp]

noncomputable def phasedSum {m : ℕ} (L : ℕ) (β : ℝ≥0) (r i : Fin (2*m))
    (k : UnitAddTorus (Fin 6)) (t : Fin m → ℕ → ℝ≥0) : ℂ :=
  let a := markVector [r,i]
  let comp (part : ℂ → ℝ) := exposureIe L β (ContactGraph.cycle m) r a (fun η _ ℓ v =>
      ENNReal.ofReal (part (∑ s : Fin (a r), ∑ u : Fin (a i), mFourier (v i u - v r s) k)) *
        testWeight t η ℓ)
  ((comp Complex.re - comp (fun z => -z.re) : ℝ) : ℂ) +
    Complex.I * ((comp Complex.im - comp (fun z => -z.im) : ℝ) : ℂ)

theorem phased_sum_eq {m : ℕ} (L : ℕ) (β : ℝ≥0) (r i : Fin (2*m)) (h : r ≠ i)
    (k : UnitAddTorus (Fin 6)) (t : Fin m → ℕ → ℝ≥0)
    (hw : (∑' A : Tuple m, testedAtom L β r t A * ((A r).card * (A i).card : ℝ≥0∞)) ≠ ⊤) :
    phasedSum L β r i k t =
      (∑' A : Tuple m, ((testedAtom L β r t A).toReal : ℂ) *
        (((A r).card : ℂ) * conj (fourierMark k (A r))) * (((A i).card : ℂ) * fourierMark k (A i))) /
        (exposureUnit L β (ContactGraph.cycle m) (markVector [r,i]) : ℂ) := by
  classical
  let b := testedAtom L β r t
  let W := labelMass r i b
  let F (p : Tuple m × Site × Site) := mFourier (p.2.2 - p.2.1) k
  have hW : (∑' p, W p) ≠ ⊤ := by
    have hsum := labelMass_sum r i b (fun _ _ => 1)
    refine Eq.trans_ne ?_ hw
    simpa [W,b] using hsum
  have hF (p) : ‖F p‖ = 1 := Auxiliary77.phase_norm .. 
  have hs := signed_series W F hW (fun p => (hF p).le)
  simp only at hs
  have absSum : Summable fun p => ((W p).toReal : ℂ) * F p :=
    (ENNReal.summable_toReal hW).of_norm_bounded fun p => by
      simp only [norm_mul, hF, mul_one, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, le_refl]
  have series : (∑' p, ((W p).toReal : ℂ) * F p) =
      ∑' A : Tuple m, ((b A).toReal : ℂ) *
        (((A r).card : ℂ) * conj (fourierMark k (A r))) * (((A i).card : ℂ) * fourierMark k (A i)) := by
    rw [absSum.tsum_prod' fun A => absSum.prod_factor A]
    refine tsum_congr fun A => ?_
    rw [mul_assoc, ← volume_label_product, Finset.mul_sum, tsum_eq_sum (s := (A r) ×ˢ (A i))]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y hy => by simp [W,labelMass,hx,hy,F]
    · intro p hp
      simp [W,labelMass,mt Finset.mem_product.mpr hp]
  let U := exposureUnit L β (ContactGraph.cycle m) (markVector [r,i])
  let comp (part : ℂ → ℝ) := exposureIe L β (ContactGraph.cycle m) r (markVector [r,i])
    (fun η _ ℓ v => ENNReal.ofReal (part (∑ s, ∑ u, mFourier (v i u - v r s) k)) * testWeight t η ℓ)
  have hcomp (part : ℂ → ℝ) : comp part =
      (∑' p, W p * ENNReal.ofReal (part (F p))).toReal / U := by
    dsimp only [comp]
    apply (component_sum L β r i h t k part).trans
    exact congrArg (fun q : ℝ≥0∞ => q.toReal / U)
      (labelMass_sum r i b (fun x y => ENNReal.ofReal (part (mFourier (y-x) k)))).symm
  change ((comp Complex.re - comp (fun z => -z.re) : ℝ) : ℂ) +
    Complex.I * ((comp Complex.im - comp (fun z => -z.im) : ℝ) : ℂ) = _
  rw [hcomp Complex.re, hcomp (fun z => -z.re), hcomp Complex.im, hcomp (fun z => -z.im),
    ← sub_div, ← sub_div, Complex.ofReal_div, Complex.ofReal_div, ← series, ← hs]
  dsimp only [U]
  ring

-- Resolve the unlabelled positive mass against the very same tested shape atoms.
private theorem recover_position {m : ℕ} (j : Fin (2*m)) :
    (if (ContactGraph.cycle m).odd j then Auxiliary170.odd (Auxiliary170.half j) else Auxiliary170.even (Auxiliary170.half j)) = j := by
  simp only [ContactGraph.cycle, beq_iff_eq]
  split_ifs <;> apply Fin.ext <;> dsimp [Auxiliary170.even,Auxiliary170.odd,Auxiliary170.half] <;> omega

private theorem raw_density {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (t : Fin m → ℕ → ℝ≥0)
    (f : Fin (2*m) → Finset Site → ℝ≥0∞) :
    Auxiliary170.raw L β (fun _ => 0) f t = ∑' A, testedAtom L β 0 t A * ∏ j, f j (A j) := by
  let μ := Measure.pi fun _ : Option (Fin (2*m)) => percolationMeasure L β
  let M (A : Tuple m) := ∏ j, f j (A j)
  have he : (∫⁻ ω, ∑' A : Tuple m, siteDensity L 0 t A ω * M A ∂μ) = _ :=
    (lintegral_tsum (fun A => ((measurable_siteDensity L 0 t A).mul_const _).aemeasurable)).trans
      (tsum_congr (fun A => lintegral_mul_const (M A) (measurable_siteDensity L 0 t A)))
  refine Eq.trans ?_ he
  unfold Auxiliary170.raw exposureSum
  refine lintegral_congr fun ω => tsum_congr fun A => ?_
  have hr (ℓ : Contacts m) : (∏ j, Auxiliary170.rowTest f t (effective ω A) A ℓ j) =
      testWeight t (effective ω A) ℓ * M A := by
    simp only [Auxiliary170.rowTest, Finset.prod_mul_distrib, M, testWeight]
    exact mul_comm .. 
  by_cases hA : law ω A ∧ 0 ∈ A (0 : Fin (2*m))
  · have hl := And.intro ((law_iff ω A).mpr hA.1) hA.2
    unfold siteDensity
    erw [ite_eq_left hl, ite_eq_left hA]
    unfold labelledWeight
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one, mul_one, tsum_fintype]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    congr 1
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun ℓ => ?_
    erw [hr ℓ]
    simp [mul_assoc,contacts]
  · have hl := mt (And.imp_left (law_iff ω A).mp) hA
    unfold siteDensity
    erw [ite_eq_right hl, ite_eq_right hA, zero_mul]

private theorem atom_factorization {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (t : Fin m → ℕ → ℝ≥0)
    (A : Tuple m) : testedAtom L β 0 t A = Auxiliary170.atomWeight L β t A := by
  classical
  let f (j : Fin (2*m)) (D : Finset Site) : ℝ≥0∞ := if D = A j then 1 else 0
  have select (B : Tuple m) : ∏ j, f j (B j) = if B = A then 1 else 0 := by
    split_ifs with h
    · simp [h, f]
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  have collapse (b : Tuple m → ℝ≥0∞) : (∑' B, b B * ∏ j, f j (B j)) = b A := by
    simp only [select, mul_ite, mul_one, mul_zero]
    exact tsum_eq_single A (fun B hB => ite_eq_right hB) |>.trans (ite_eq_left rfl)
  have hr := Auxiliary170.raw_atomic L β (fun _ : Fin (2*m) => 0) f t
  simp only [pow_zero, one_mul, collapse] at hr
  exact ((collapse _).symm.trans (raw_density L β t f).symm).trans hr

private abbrev PairShape := Auxiliary170.Shape × Finset Site
private def shiftPair (z : Site) : PairShape ≃ PairShape :=
  (Auxiliary170.shiftedShape z).prodCongr (Auxiliary93.translate z)

private noncomputable def rowFactor (L : ℕ) (β : ℝ≥0) (A E C : Finset Site) (t : ℕ → ℝ≥0) :=
  Auxiliary93.shapeProb L β ∅ A * ∑' l, ∑' r, Auxiliary170.J L β A E C t l r

private theorem paired_mass {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (t : Fin m → ℕ → ℝ≥0)
    (W : (Fin m → Finset Site) → (Fin m → Finset Site) → ℝ≥0∞) :
    (∑' A : Tuple m, testedAtom L β 0 t A *
      W (fun j => A (Auxiliary170.even j)) (fun j => A (Auxiliary170.odd j))) =
    ∑' B : Fin m → PairShape, Auxiliary170.rootWeight (B 0).1 0 *
      ((∏ j, rowFactor L β (B j).1.val (B j).2 (B (j+1)).1.val (t j)) *
        W (fun j => (B j).1.val) (fun j => (B j).2)) := by
  classical
  let H (b o : Fin m → Finset Site) := ∏ j, rowFactor L β (b j) (o j) (b (j+1)) (t j)
  let F (b o : Fin m → Finset Site) := (if 0 ∈ b 0 then H b o / (b 0).card else 0) * W b o
  simp_rw [atom_factorization]
  change (∑' A : Tuple m, F (fun j => A (Auxiliary170.even j)) (fun j => A (Auxiliary170.odd j))) = _
  rw [Auxiliary170.tsum_twoRows, Auxiliary170.tsum_shape (fun b => ∑' o, F b o)]
  · let e := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Auxiliary170.Shape) (fun _ => Finset Site)
    rw [← tsum_prod' (f := fun x : (Fin m → Auxiliary170.Shape) × (Fin m → Finset Site) =>
      F (fun j => (x.1 j).val) x.2), ← e.tsum_eq]
    refine tsum_congr fun B => ?_
    change (if 0 ∈ (B 0).1.val then _ / _ else 0) * _ = Auxiliary170.rootWeight _ _ * _
    unfold Auxiliary170.rootWeight
    split_ifs <;> simp [div_eq_mul_inv,H,mul_left_comm,mul_comm]
    rfl
  · intro b j hj
    have hz (o : Fin m → Finset Site) : H b o = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
      (by simp [rowFactor,hj])
    simp [F,hz]

-- Re-root the even shapes without averaging away the multiplier of the odd shapes.
private theorem reroot_pairs {n : ℕ} (W : (Fin (n+1) → PairShape) → ℝ≥0∞) :
    (∑' B, Auxiliary170.rootWeight (B 0).1 0 * W B) =
    ∑' A : Fin (n+1) → PairShape, ∑' d : {d : Fin (n+1) → Site // ∑ j, d j = 0},
      (∏ j, Auxiliary170.rootWeight (A j).1 0) *
        W (fun j => shiftPair (Auxiliary170.based ((Auxiliary170.incEquiv n).symm d) j) (A j)) := by
  classical
  let G (A : Fin (n+1) → PairShape) (s : Fin n → Site) :=
    (∏ j, Auxiliary170.rootWeight (A j).1 0) * W (fun j => shiftPair (Auxiliary170.based s j) (A j))
  have hr (A) : (∑' s, G A s) = ∑' d, G A ((Auxiliary170.incEquiv n).symm d) :=
    (Auxiliary170.incEquiv n).symm.tsum_eq (G A) |>.symm
  change _ = ∑' A, ∑' d, G A ((Auxiliary170.incEquiv n).symm d)
  simp_rw [← hr]
  rw [tsum_comm (f := G)]
  have hs (s : Fin n → Site) : (∑' A, G A s) =
      ∑' B, (∏ j, Auxiliary170.rootWeight (B j).1 (Auxiliary170.based s j)) * W B := by
    let e := Equiv.piCongrRight (fun j => (shiftPair (Auxiliary170.based s j)).symm)
    rw [← e.tsum_eq]
    refine tsum_congr fun B => ?_
    change (∏ j, Auxiliary170.rootWeight (Auxiliary170.shiftedShape (-(Auxiliary170.based s j)) (B j).1) 0) *
      W (fun j => shiftPair _ ((shiftPair _).symm (B j))) = _
    simp only [Equiv.apply_symm_apply, Auxiliary170.rootWeight_shift]
  simp_rw [hs]
  rw [tsum_comm]
  refine tsum_congr fun B => ?_
  simp only [ENNReal.tsum_mul_right, Fin.prod_univ_succ, Auxiliary170.based, Fin.cons_zero, Fin.cons_succ,
    ENNReal.tsum_mul_left, Auxiliary170.prod_tsum_weights (fun j u => Auxiliary170.rootWeight (B j.succ).1 u),
    Auxiliary170.sum_rootWeight, Finset.prod_const_one, mul_one]

private theorem rowFactor_shift (L : ℕ) (β : ℝ≥0) (A E C : Finset Site) (t : ℕ → ℝ≥0) (z : Site) :
    rowFactor L β (z +ᵥ A) (z +ᵥ E) (z +ᵥ C) t = rowFactor L β A E C t := by
  simp only [rowFactor, ← Auxiliary170.image_eq_vadd]
  have hp := Auxiliary93.shapeProb_shift L β ∅ A z
  rw [Finset.image_empty] at hp
  rw [hp]
  congr 1
  let e := (Equiv.addRight z).prodCongr (Equiv.addRight z)
  rw [← e.tsum_eq]
  refine tsum_congr fun l => ?_
  rw [← e.tsum_eq]
  refine tsum_congr fun r => ?_
  have hedge (D B : Finset Site) (v : Site × Site) :
      Auxiliary170.edgeWeight L (D.image (·+z)) (B.image (·+z)) (e v) = Auxiliary170.edgeWeight L D B v := by
    simp [Auxiliary170.edgeWeight,e]
  unfold Auxiliary170.J
  rw [hedge,hedge,← Finset.image_union]
  congr 1
  rw [← (measurePreserving_shiftConfig L β z).lintegral_comp (Auxiliary170.measurable_offTest ..)]
  exact lintegral_congr fun ω => Auxiliary170.offTest_shift .. 

private theorem marks_product {n : ℕ} {R : Type*} [CommMonoid R] (f : Fin n → R) (r i : Fin n) :
    ∏ j, f j ^ markVector [r,i] j = f r * f i := by
  classical
  have h j : markVector [r,i] j = (if j = r then 1 else 0) + (if j = i then 1 else 0) := by
    by_cases h₁ : r = j <;> by_cases h₂ : i = j <;>
      simp [markVector, h₁, h₂, eq_comm (a := j)]
  simp only [h,pow_add, Finset.prod_mul_distrib]
  simp

private theorem mark_unit {m : ℕ} (L : ℕ) (β : ℝ≥0) (r i : Fin (2*m)) :
    exposureUnit L β (ContactGraph.cycle m) (markVector [r,i]) = cycleUnitU L β (2*m) := by
  change cycleUnitU L β (2*m) * zetaReal L β ^ (((∑ j : Fin (2*m), markVector [r,i] j : ℕ) : ℤ) - 2) = _
  rw [sum_markVector]
  norm_num

private theorem trace_scale {m : ℕ} {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hβ : (1/2 : ℝ) ≤ β) :
    (ENNReal.ofReal ((flowG L β * chiReal L β)^2)^m /
      ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))).toReal =
      corrLength L β ^ 6 / continuumC4 := by
  obtain ⟨hχ,hlam,hξ,hid⟩ := Auxiliary269.stopped_facts hL hb hβ
  have hG := Auxiliary243.flowG_pos hL hb
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hC : 0 < continuumC4 := by unfold continuumC4; positivity
  have hU : 0 ≤ exposureUnit L β (ContactGraph.cycle m) (fun _ => 0) := by
    change 0 ≤ cycleUnitU L β (2*m) * _
    unfold cycleUnitU; positivity
  rw [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal hU]
  simp only [exposureUnit,ContactGraph.cycle,ite_true,cycleUnitU,hid,
    Finset.sum_const_zero,Nat.cast_zero,zero_sub,zpow_neg,zpow_ofNat,← pow_mul]
  field_simp

end Auxiliary2984.TwoFrequencyMarkedCycleProfile
end Z6
