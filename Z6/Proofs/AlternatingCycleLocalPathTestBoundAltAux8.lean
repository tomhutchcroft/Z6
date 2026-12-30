module

public import Mathlib
public import Z6.Defs.Sec6
import all Z6.Proofs.AlternatingCycleSeparatedPathIntersectionAux
import all Z6.Proofs.AlternatingCycleSmallVolumeMass
import all Z6.Proofs.AlternatingCycleSmallVolumeMassAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.AlternatingCycleNearDeletionChargeAux
import Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux4

/-!
# Volume tails on the local cycle
The truncation uses a high moment at a single site, with the remaining unmarked factors providing
the trace bound.
-/

public section
open MeasureTheory UnitAddTorus Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2984.AlternatingCycleLocalPathTestBound
noncomputable section

private theorem aux29_cycle_unit_identity {L : ℕ} {β : ℝ≥0}
    (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β) (hξ : 0 < corrLength L β)
    (hlam : flowLambda L β = continuumC4 * (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6))) :
    chiReal L β * flowLambda L β * zetaReal L β ^ (-(2 : ℤ)) =
      continuumC4 / corrLength L β ^ 6 := by
  rw [hlam, zpow_neg, zpow_ofNat]
  field_simp

private theorem aux29_high_moment {k : ℕ} [NeZero k] (hk : 450 ≤ k) {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {Q : ℕ}
    {c E R D : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hx : 0 < flowLambda L β) (hx1 : flowLambda L β ≤ 1)
    (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β) (hξ : 0 < corrLength L β)
    (hlam : flowLambda L β = continuumC4 * (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6)))
    (hsp : Auxiliary1294.spatial L β 447 (ENNReal.ofReal (D / corrLength L β ^ 6)))
    (hrow : (∑' A, Auxiliary1034.prob L β A * Auxiliary1294.row L β A ^ 2) ≤ ENNReal.ofReal R)
    (hν : 0 < c) (hQ : (2 * (k : ℝ) + 1) / c ≤ Q)
    (h0 : Auxiliary1034.Bounds L β 0 0 (E * flowLambda L β ^ (-2 : ℝ)))
    (h1 : Auxiliary1034.Bounds L β (Q+4) 0 (E * flowLambda L β ^ (-2 : ℝ)))
    (h2 : Auxiliary1034.Bounds L β 0 (Q+4) (E * flowLambda L β ^ (-2 : ℝ)))
    (p : Fin (2*k)) :
    (ENNReal.ofReal (flowLambda L β ^ (-c)) ^ Q)⁻¹ *
      Auxiliary1034.normalizedMass L β (fun A => Auxiliary170.volumeMark L β (Q+4) (A p)) ≤
      ENNReal.ofReal ((E^(k-448) * (D * R / continuumC4)) * flowLambda L β) := by
  have hvol : Auxiliary1034.vol (m := 448) L β 0 0 ≤ ENNReal.ofReal (D * R / continuumC4) := by
    refine (Auxiliary1294.vol_bound hL hb 447 hsp hrow).trans_eq ?_
    have hu := aux29_cycle_unit_identity hχ hζ hξ hlam
    have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
    unfold Auxiliary1294.unit
    rw [hu, ← ENNReal.ofReal_mul (div_nonneg hD (by positivity)),
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  have hEx : 0 ≤ E * flowLambda L β ^ (-2 : ℝ) := mul_nonneg hE (Real.rpow_nonneg hx.le _)
  refine (mul_le_mul_right ((Z6.bound_site_moment (k := 224) (by omega) hL hb hEx h0 h1 h2 p).trans
    (mul_le_mul_right hvol _)) _).trans ?_
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hx.le _),
    ← ENNReal.ofReal_inv_of_pos (pow_pos (Real.rpow_pos_of_pos hx _) _),
    ← Real.rpow_mul_natCast hx.le, ← Real.rpow_neg hx.le, neg_mul, neg_neg,
    ← ENNReal.ofReal_mul (pow_nonneg hEx _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
  refine ENNReal.ofReal_le_ofReal (Z6.tail_scale (C := D * R / continuumC4) hx hx1 hE
    (div_nonneg (mul_nonneg hD hR) (by unfold continuumC4; positivity)) ?_)
  have hq := (div_le_iff₀ hν).mp hQ
  have hle : ((k-(224+224):ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le k _
  linarith

private theorem aux29_volume_tail {k : ℕ} [NeZero k] {L : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hx : 0 < flowLambda L β)
    (hx1 : flowLambda L β ≤ 1) {ν B : ℝ} (hν : 0 < ν) (hB : 0 ≤ B) (Q : ℕ)
    (hm : ∀ i : Fin (2*k), (ENNReal.ofReal (flowLambda L β ^ (-ν)) ^ Q)⁻¹ *
        Auxiliary1034.normalizedMass L β (fun A => Auxiliary170.volumeMark L β (Q+4) (A i)) ≤
      ENNReal.ofReal (B * flowLambda L β))
    (a : Fin (2*k) → ℕ) (ha : ∑ i, a i ≤ 4) :
    exposureIe L β (ContactGraph.cycle k) (Auxiliary170.even 0) a
      (fun _ A _ _ => 1 - capInd L β a (flowLambda L β ^ (-ν)) A) ≤
      (2*k : ℕ) * B * flowLambda L β := by
  let x := flowLambda L β
  let small (A : Auxiliary170.Tuple k) := (1 : ℝ≥0∞) - capInd L β a (x ^ (-ν)) A
  erw [Auxiliary1034.ie_eq L β a small]
  have hu := Auxiliary1034.denom_pos hL hb hx a
  rw [← ENNReal.toReal_ofReal hu.le, ← ENNReal.toReal_div]
  erw [Auxiliary1034.normalized_marks hb a small]
  have hsmall (A : Auxiliary170.Tuple k) : Auxiliary1034.marks L β a A * small A ≤
      (ENNReal.ofReal (x ^ (-ν)) ^ Q)⁻¹ *
        ∑ i, Auxiliary170.volumeMark L β (Q+4) (A i) := by
    by_cases hall : ∀ i, a i = 0 ∨ normalizedVolume L β (A i) ≤ x ^ (-ν)
    · simp [small, capInd, hall]
    · have hh : capInd L β a (x ^ (-ν)) A = 0 := by
        push Not at hall
        obtain ⟨i, hi, hvol⟩ := hall
        unfold capInd
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [hi, hvol.not_ge]
      have hbad : ∃ i, x ^ (-ν) < normalizedVolume L β (A i) := by
        push Not at hall
        obtain ⟨i, _, h⟩ := hall
        exact ⟨i,h⟩
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
        (Finset.univ_nonempty : (Finset.univ : Finset (Fin (2*k))).Nonempty)
        (fun j => normalizedVolume L β (A j))
      let b := normalizedVolume L β (A i)
      have hmax (j : Fin (2*k)) : normalizedVolume L β (A j) ≤ b := by
        change _ ≤ normalizedVolume L β (A i)
        rw [← hi]
        exact Finset.le_sup' (fun l => normalizedVolume L β (A l)) (Finset.mem_univ j)
      have hbcap : x ^ (-ν) < b := hbad.elim fun j hj => hj.trans_le (hmax j)
      have hcap1 : 1 ≤ x ^ (-ν) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (neg_nonpos.mpr hν.le)
      have hb1 : 1 ≤ b := hcap1.trans hbcap.le
      have hprod : Auxiliary1034.marks L β a A ≤ ENNReal.ofReal (b ^ 4) := by
        unfold Auxiliary1034.marks
        calc
          _ ≤ ∏ i, ENNReal.ofReal b ^ a i := Finset.prod_le_prod fun j _ => by
            rw [Auxiliary170.volumeMark, ← ENNReal.ofReal_pow (zero_le_one.trans hb1)]
            apply ENNReal.ofReal_le_ofReal
            exact pow_le_pow_left₀ (div_nonneg ENNReal.toReal_nonneg
              (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) (hmax _) _
          _ ≤ _ := by
            rw [Finset.prod_pow_eq_pow_sum, ← ENNReal.ofReal_pow (zero_le_one.trans hb1)]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb1 ha)
      simp only [small, hh, tsub_zero, mul_one]
      refine hprod.trans ((show ENNReal.ofReal (b ^ 4) ≤ _ from ?_).trans (mul_le_mul_right (Finset.single_le_sum
        (f := fun j => Auxiliary170.volumeMark L β (Q+4) (A j)) (fun _ _ => zero_le) (Finset.mem_univ i)) _))
      rw [Auxiliary170.volumeMark, ← ENNReal.ofReal_pow (Real.rpow_nonneg hx.le _),
        ← ENNReal.ofReal_inv_of_pos (pow_pos (Real.rpow_pos_of_pos hx _) _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
      apply ENNReal.ofReal_le_ofReal
      change b ^ 4 ≤ ((x ^ (-ν)) ^ Q)⁻¹ * b ^ (Q+4)
      rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hx _) _), pow_add, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg hx.le _) hbcap.le _) (by positivity)
  have hh := Auxiliary1034.normalized_le L β (fun A => Auxiliary1034.marks L β a A * small A)
    0 (ENNReal.ofReal (x ^ (-ν)) ^ Q)⁻¹ (fun _ _ => 0)
    (fun i A => Auxiliary170.volumeMark L β (Q+4) (A i)) (by intro A; simpa only [zero_mul, zero_add] using hsmall A)
  simp only [Finset.mul_sum, zero_mul, Finset.sum_const_zero, zero_add] at hh
  have hsum := hh.trans (Finset.sum_le_sum fun i _ => hm i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans_eq (by
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring)

private theorem aux29_even_site_normalized {k : ℕ} [NeZero k] (L : ℕ) (β : ℝ≥0)
    (j : Fin k) (f : Finset Auxiliary170.Site → ℝ≥0∞) :
    Auxiliary170.raw L β (fun _ => 0)
        (fun i => if (ContactGraph.cycle k).odd i then fun _ => 1
          else if Auxiliary170.half i = j then f else fun _ => 1) (fun _ _ => 1) /
        Auxiliary1034.units L β k =
      Auxiliary1034.normalizedMass L β (fun A => f (A (Auxiliary170.even j))) := by
  let fn (i : Fin (2*k)) := if (ContactGraph.cycle k).odd i then fun _ => (1 : ℝ≥0∞)
    else if Auxiliary170.half i = j then f else fun _ => 1
  have hprod (A : Auxiliary170.Tuple k) : (∏ i, fn i (A i)) = f (A (Auxiliary170.even j)) := by
    have he (i : Fin (2*k)) : fn i (A i) = if i = Auxiliary170.even j then f (A i) else 1 := by
      have h := (Auxiliary1034.split_test j i).1
      unfold fn
      split_ifs at h ⊢ <;> simp_all
    simp_rw [he]
    exact Fintype.prod_ite_eq' _ _
  have hF : (fun A : Auxiliary170.Tuple k => f (A (Auxiliary170.even j))) = fun A => ∏ i, fn i (A i) :=
    funext fun A => (hprod A).symm
  rw [hF]
  exact (Auxiliary1034.normalized_prod L β fn).symm

private theorem aux29_even_site_bound {k : ℕ} [NeZero k] (L : ℕ) (β : ℝ≥0)
    (hunit : 0 ≤ exposureUnit L β (ContactGraph.cycle k) (fun _ => 0))
    (j : Fin k) (f : Finset Auxiliary170.Site → ℝ≥0∞) {R : ℝ}
    (h : Auxiliary1034.normalizedMass L β (fun A => f (A (Auxiliary170.even j))) ≤ ENNReal.ofReal R) :
    exposureIe L β (ContactGraph.cycle k) (Auxiliary170.even 0) (fun _ => 0)
      (fun _ A _ _ => f (A (Auxiliary170.even j))) ≤ max R 0 := by
  erw [Auxiliary1034.ie_eq, ← ENNReal.toReal_ofReal hunit, ← ENNReal.toReal_div]
  change (Auxiliary1034.normalizedMass L β (fun A => f (A (Auxiliary170.even j)))).toReal ≤ _
  simpa only [ENNReal.toReal_ofReal'] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

end
end Z6.Auxiliary2984.AlternatingCycleLocalPathTestBound
