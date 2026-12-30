module

public import Z6.Proofs.AlternatingOpenPathMassUpperAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Evolution.FutureFourierMarkTransportAux

/-!
# Alternating path expansion at frequency zero

Sum out the contact labels, then condition on the first shape. Peeling two edges preserves the
even starting colour.
-/

@[expose] public section
noncomputable section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6.Auxiliary2985.AlternatingOpenPathMassUpper
open Auxiliary93
variable {L : ℕ} {b : ℝ≥0} {n : ℕ} {f g : V}

abbrev Tup (n : ℕ) := Fin (n+1) → X
def zone (o : Bool) (A : Tup n) (i : Fin (n+1)) :=
  if (ContactGraph.path n o).odd i then (ContactGraph.path n o).evenNeighbourUnion A i else ∅

theorem zone_mem (o : Bool) (A : Tup n) (i : Fin (n+1)) (x : Site) :
    x ∈ zone o A i ↔ (ContactGraph.path n o).odd i = true ∧
      ∃ k : Fin (n+1), (k.val + 1 = i.val ∨ i.val + 1 = k.val) ∧ x ∈ A k := by
  unfold zone
  split_ifs with h
  · rw [and_iff_right h]
    simp only [ContactGraph.evenNeighbourUnion, Finset.mem_biUnion, Finset.mem_filter,
      ContactGraph.path, Prod.mk.injEq, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
    constructor
    · rintro ⟨k, ⟨_, _, e, he⟩, hx⟩
      exact ⟨k, by omega, hx⟩
    rintro ⟨k, hk, hx⟩
    refine ⟨k, ⟨Finset.mem_univ _, ?_, ?_⟩, hx⟩
    · cases o <;> simp [ContactGraph.path] at h ⊢ <;> omega
    · rcases hk with h' | h'
      · exact ⟨⟨k, by omega⟩, Or.inr ⟨rfl, h'⟩⟩
      · exact ⟨⟨i, by omega⟩, Or.inl ⟨rfl, h'⟩⟩
  · simp [h]

def push (a : X) (A : Tup n) : Tup (n+1) := Fin.cons a A

theorem zone_head (a : X) (A : Tup n) : zone true (push a A) 0 = A 0 := by
  ext x
  rw [zone_mem]
  constructor
  · rintro ⟨_, k, hk, hx⟩
    have : k = Fin.succ (0 : Fin (n+1)) := Fin.ext (by simp only [Fin.val_zero, Fin.val_succ] at *; omega)
    simpa only [this, push, Fin.cons_succ] using hx
  · intro hx; exact ⟨by simp [ContactGraph.path], (0 : Fin (n+1)).succ, Or.inr rfl, by simpa [push]⟩

theorem zone_tail (o : Bool) (a : X) (A : Tup n) (i : Fin (n+1)) (hi : o = true ∨ i ≠ 0) :
    zone o (push a A) i.succ = zone (!o) A i := by
  have he : (ContactGraph.path (n+1) o).odd i.succ = (ContactGraph.path n (!o)).odd i := by
    apply Bool.eq_iff_iff.mpr
    cases o <;> simp [ContactGraph.path] <;> omega
  ext x
  rw [zone_mem, zone_mem, he]
  refine and_congr_right fun ho => ?_
  constructor
  · rintro ⟨k,hk,hx⟩
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x := k) (by
      intro hk0
      subst k
      have hz : i = 0 := Fin.ext (by simp only [Fin.val_zero, Fin.val_succ] at *; omega)
      subst i
      simp [show o = true by tauto, ContactGraph.path] at ho)
    exact ⟨k, by simp only [Fin.val_succ] at *; omega, by simpa only [push, Fin.cons_succ] using hx⟩
  · rintro ⟨k,hk,hx⟩
    exact ⟨k.succ, by simp only [Fin.val_succ]; omega, by simpa only [push, Fin.cons_succ]⟩

theorem zone_mid (a e : X) (A : Tup n) :
    zone false (push a (push e A)) (Fin.succ 0) = a ∪ A 0 := by
  ext x
  rw [zone_mem, Finset.mem_union]
  constructor
  · rintro ⟨_, k, hk, hx⟩
    have : k = 0 ∨ k = (0 : Fin (n+1)).succ.succ := by
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_zero] at *
      omega
    rcases this with rfl|rfl <;> simp [push] at hx <;> tauto
  · intro hx
    refine ⟨by simp [ContactGraph.path], ?_⟩
    rcases hx with h|h
    · exact ⟨0, Or.inl rfl, by simpa [push]⟩
    · exact ⟨(0 : Fin (n+1)).succ.succ, Or.inr rfl, by simpa [push]⟩

def W (L : ℕ) (b : ℝ≥0) (o : Bool) (u : ℕ → ℕ) (A : Tup n) : ℝ≥0∞ :=
  (∏ i : Fin n, mergeRate L (A i.castSucc) (A i.succ)) *
    (∏ i, shapeProb L b (zone o A i) (A i) * z L b (A i) ^ u i) * (A (Fin.last n)).card

def tailU (u : ℕ → ℕ) (i : ℕ) := u (i+1)

theorem W_odd (a : X) (A : Tup n) (u : ℕ → ℕ) :
    W L b true u (push a A) =
      (shapeProb L b (A 0) a * mergeRate L (A 0) a * z L b a ^ u 0) *
        W L b false (tailU u) A := by
  have he (i : Fin (n+1)) := zone_tail true a A i (.inl rfl)
  simp only [Bool.not_true] at he
  have hp (i : Fin (n+1)) : push a A i.succ = A i := by simp [push]
  have hz : push a A 0 = a := by simp [push]
  simp only [W, Fin.prod_univ_succ, zone_head, he, Fin.castSucc_zero,
    ← Fin.succ_last, hp, hz, Fin.val_zero, Fin.val_succ, tailU]
  rw [Auxiliary45.mergeRate_symm L (a : Set Site) (A 0)]
  ac_rfl

theorem W_pair (a e : X) (A : Tup n) (u : ℕ → ℕ) (hu : u 0 = 0) :
    W L b false u (push a (push e A)) =
      shapeProb L b ∅ a *
        (z L b e ^ u 1 * (mergeRate L a e * mergeRate L e (A 0) *
          shapeProb L b (a ∪ A 0) e)) * W L b false (tailU (tailU u)) A := by
  have he (i : Fin (n+1)) : zone false (push a (push e A)) i.succ.succ = zone false A i := by
    rw [zone_tail false a _ _ (.inr (Fin.succ_ne_zero _))]
    exact zone_tail true e A i (.inl rfl)
  have hz : zone false (push a (push e A)) 0 = ∅ := by simp [zone, ContactGraph.path]
  have hp (i : Fin (n+1)) : push a (push e A) i.succ.succ = A i := by simp [push]
  have h0 : push a (push e A) 0 = a := by simp [push]
  have h1 : push a (push e A) (Fin.succ 0) = e := by simp [push]
  simp only [W, Fin.prod_univ_succ, hz, zone_mid, he, Fin.castSucc_zero,
    ← Fin.succ_last, hp, h0, h1, Fin.val_zero, Fin.val_succ, tailU, hu, pow_zero, mul_one]
  ac_rfl

def Eval (L : ℕ) (b : ℝ≥0) (n : ℕ) (u : ℕ → ℕ) (f : V) :=
  ∀ a : X, (∑' A : Fin n → X, W L b false u (Fin.cons a A : Tup n)) =
    shapeProb L b ∅ a * (r L b ^ n * a.card * f a)
def total (L : ℕ) (b : ℝ≥0) (n : ℕ) (o : Bool) (u : ℕ → ℕ) :=
  ∑' A : Tup n, if 0 ∈ A 0 then W L b o u A else 0

variable {u : ℕ → ℕ}
theorem ev0 (hu : u 0 = 0) : Eval L b 0 u 1 := by
  intro a
  rw [tsum_eq_single (fun i : Fin 0 => Fin.elim0 i) (fun _ he => (he (Subsingleton.elim _ _)).elim)]
  simp [W, zone, ContactGraph.path, hu]

variable (h : Valid L b)
include h

theorem ev1 (hu : u 0 = 0) (hj : u 1 ≤ 1) : Eval L b 1 u (D L b (u 1)) := by
  intro a
  rw [← (Fin.consEquiv (fun _ : Fin (0+1) => X)).tsum_eq, tsum_prod', pow_one,
    ← Dr h hj, tm h, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun e => ?_
  rw [tsum_eq_single (fun i : Fin 0 => Fin.elim0 i) (fun _ he => (he (Subsingleton.elim _ _)).elim)]
  have he (A : Tup 1) : zone false A (Fin.succ 0) = A 0 := by
    ext x
    rw [zone_mem]
    constructor
    · rintro ⟨_, k, hk, hx⟩
      have : k = 0 := Fin.ext (by simp only [Fin.val_zero, Fin.val_succ] at *; omega)
      rwa [this] at hx
    · intro hx; exact ⟨by simp [ContactGraph.path], 0, Or.inl rfl, hx⟩
  have hz (A : Tup 1) : zone false A 0 = ∅ := by simp [zone, ContactGraph.path]
  simp only [W, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, he, hz,
    Fin.consEquiv_apply, Fin.castSucc_zero, ← Fin.succ_last, Fin.last_zero,
    Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, hu, pow_zero, Pi.pow_apply, edge]
  ac_rfl

theorem ev2 (hu : u 0 = 0) (ht : Eval L b n (tailU (tailU u)) f) :
    Eval L b (n+2) u (B L b (u 1) f) := by
  intro a
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => X)).tsum_eq, tsum_prod']
  simp only [Fin.consEquiv_apply]
  change (∑' e, ∑' A : Tup n, W L b false u (push a (push e A))) = _
  simp_rw [W_pair _ _ _ _ hu]
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ← expandK]
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).tsum_eq, tsum_prod']
  simp only [Fin.consEquiv_apply, Fin.cons_zero, ENNReal.tsum_mul_left, ht _]
  rw [pow_add, mul_assoc (r L b ^ n), mul_assoc (r L b ^ n), bm h,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun c => by ac_rfl

theorem avg_mul (g : V) :
    susceptibility L b * avg L b g = ∑' a, rootedMass L b a * g a :=
  ENNReal.mul_div_cancel (zero_lt_one.trans_le (one_le_susceptibility L b)).ne'
    (susceptibility_lt_top h.hb).ne

theorem total_even (he : Eval L b n u f) :
    total L b n false u = r L b ^ n * (susceptibility L b * avg L b (1 * f)) := by
  rw [total, ← (Fin.consEquiv (fun _ : Fin (n+1) => X)).tsum_eq, tsum_prod', one_mul, avg_mul h,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  simp only [Fin.consEquiv_apply, Fin.cons_zero, rootedMass, rootProb, rootProb_eq]
  by_cases ha : 0 ∈ a
  · simp only [ha, ite_true, he a]; ac_rfl
  · simp [ha]

theorem total_odd (hj : u 0 ≤ 1) (he : Eval L b n (tailU u) f) (hf : InvF f) :
    total L b (n+1) true u =
      r L b ^ (n+1) * (susceptibility L b * avg L b (D L b (u 0) * f)) := by
  let H (e a : X) := shapeProb L b ∅ a * shapeProb L b a e * mergeRate L a e *
    z L b e ^ u 0 * r L b ^ n * f a
  have hr := reroot_pair_ennreal H (by
    intro e a x
    have hp := shapeProb_shift L b ∅ a x
    simp only [Finset.image_empty] at hp
    have hz : z L b (e.image (· + x)) ^ u 0 = z L b e ^ u 0 := zi h (u 0) e x
    simp only [H, hp, hz, hf _ _, shapeProb_shift, Finset.coe_image, Auxiliary45.mergeRate_shift])
  refine Eq.trans ?_ (hr.trans ?_)
  · rw [total, ← (Fin.consEquiv (fun _ : Fin (n+2) => X)).tsum_eq, tsum_prod']
    refine tsum_congr fun e => ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero]
    by_cases he0 : 0 ∈ e
    · simp only [he0, ite_true]
      change (∑' A : Tup n, W L b true u (push e A)) = _
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).tsum_eq, tsum_prod']
      refine tsum_congr fun a => ?_
      simp only [W_odd, Fin.consEquiv_apply, Fin.cons_zero, ENNReal.tsum_mul_left, he a, H]
      ac_rfl
    · simp [he0]
  rw [avg_mul h, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  simp only [rootedMass, rootProb, rootProb_eq, Pi.mul_apply]
  by_cases ha : 0 ∈ a
  · simp only [ha, ite_true]
    rw [pow_succ, ← Dr h hj, show ∀ t s p x y q : ℝ≥0∞,
      t * s * (p * x * (y * q)) = t * p * q * (s * x * y) from fun _ _ _ _ _ _ => by ac_rfl,
      tm h, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun e => by simp only [H, edge, Pi.pow_apply]; ac_rfl
  · simp [ha]

omit h in
theorem degree (l : List (Fin (n+1))) (t : Fin (n+1) → ℝ≥0∞) :
    (∏ i, t i ^ markVector (0 :: Fin.last n :: l) i) =
      t 0 * t (Fin.last n) * ∏ i, t i ^ markVector l i := by
  have he (x : Fin (n+1)) (s : List (Fin (n+1))) :
      (∏ i, t i ^ markVector (x :: s) i) = t x * ∏ i, t i ^ markVector s i := by
    have hh (i) : t i ^ markVector (x :: s) i =
        (if i = x then t i else 1) * t i ^ markVector s i := by
      by_cases hx : i = x
      · simp [hx, markVector, pow_succ']
      · simp [markVector, hx, Ne.symm hx]
    simp only [hh, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [he, he, mul_assoc]

omit h in
def score (L : ℕ) (a : Fin (n+1) → ℕ) (A : Tup n) :=
  (∏ i : Fin n, mergeRate L (A i.castSucc) (A i.succ)) *
    (∏ i, ((A i).card : ℝ≥0∞) ^ a i) / (A 0).card

omit h in
theorem integrate_path (o : Bool) (a : Fin (n+1) → ℕ) :
    exposureIe L b (ContactGraph.path n o) ⟨0, Nat.zero_lt_succ n⟩ a (fun _ _ _ _ => 1) =
      (∑' A : Tup n, if 0 ∈ A 0 then score L a A *
        ∏ i, shapeProb L b (zone o A i) (A i) else 0).toReal /
        exposureUnit L b (ContactGraph.path n o) a := by
  let μ := percolationMeasure L b
  let N := Measure.pi fun _ : Option (Fin (n+1)) => μ
  let Q (A : Tup n) (i : Fin (n+1)) :=
    {ω : Config | (A i : Set Site) ∈ clustersOff (zone o A i) ω}
  let v A i := (Q A i).indicator (fun _ => (1 : ℝ≥0∞))
  have mq A i : MeasurableSet (Q A i) := Auxiliary45.measurableSet_mem_clustersOff _ _
  have mv A i : Measurable (v A i) := measurable_const.indicator (mq _ _)
  let c (A : Tup n) := if 0 ∈ A 0 then score L a A else 0
  let p (A : Tup n) (ω : Option (Fin (n+1)) → Config) := ∏ i, v A i (ω (some i))
  have mp A : Measurable (p A) :=
    Finset.measurable_prod _ fun i _ => (mv A i).comp (measurable_pi_apply _)
  unfold exposureIe exposureSum
  congr 2
  trans (∫⁻ ω, ∑' A, c A * p A ω ∂N)
  · apply lintegral_congr
    intro ω
    apply tsum_congr
    intro A
    have iffQ : ((∀ i, (ContactGraph.path n o).odd i = false →
        (A i : Set Site) ∈ clusters (ω (some i))) ∧
        ∀ i, (ContactGraph.path n o).odd i = true → (A i : Set Site) ∈
          clustersOff ((ContactGraph.path n o).evenNeighbourUnion A i) (ω (some i))) ↔
        ∀ i, ω (some i) ∈ Q A i := by
      constructor
      · intro H i
        simp only [Q, Set.mem_ofPred_eq, zone]
        split
        · exact H.2 i ‹_›
        · rw [Auxiliary170.clustersOff_empty]; exact H.1 i (by simp_all only [Bool.not_eq_true])
      · intro H
        constructor <;> intro i hi <;>
          simpa only [Q, Set.mem_ofPred_eq, zone, hi, Bool.false_eq_true, ite_false, ite_true,
            Auxiliary170.clustersOff_empty] using H i
    rw [Auxiliary164.label_identity L (ContactGraph.path n o) a _ A (fun _ => 1), mul_one]
    simp only [iffQ, p, v, Set.indicator_apply, Fintype.prod_ite_zero, Finset.prod_const_one, c]
    change (if (∀ i : Fin (n+1), ω (some i) ∈ Q A i) ∧ 0 ∈ A (0 : Fin (n+1)) then score L a A else 0) =
      (if 0 ∈ A (0 : Fin (n+1)) then score L a A else 0) * (if ∀ i, ω (some i) ∈ Q A i then 1 else 0)
    split_ifs <;> simp <;> tauto
  rw [lintegral_tsum (fun A => ((mp A).const_mul _).aemeasurable)]
  refine tsum_congr fun A => ?_
  rw [lintegral_const_mul _ (mp _), show (∫⁻ ω, p A ω ∂N) = _ from
    Auxiliary170.lintegral_independent μ (v A) (mv A)]
  have he (i) : (∫⁻ ω, v A i ω ∂μ) = shapeProb L b (zone o A i) (A i) :=
    lintegral_indicator_one (mq A i)
  simp only [he, c, ite_mul, zero_mul]

theorem normalized (o : Bool) (l : List (Fin (n+1)))
    (hu : ∀ i : Fin (n+1), u i = markVector l i)
    (ht : total L b n o u = r L b ^ n * (susceptibility L b * avg L b f)) :
    exposureIe L b (ContactGraph.path n o) ⟨0, Nat.zero_lt_succ n⟩
      (markVector ((0 : Fin (n+1)) :: Fin.last n :: l)) (fun _ _ _ _ => 1) = (avg L b f).toReal := by
  refine (integrate_path o (markVector (0 :: Fin.last n :: l))).trans ?_
  let Z := ENNReal.ofReal (zetaReal L b)
  have hz : Z ≠ 0 := (ENNReal.ofReal_pos.mpr (zp h)).ne'
  have hz' : Z ≠ ⊤ := ENNReal.ofReal_ne_top
  have hw (A : Tup n) (ha : 0 ∈ A 0) :
      score L (markVector (0 :: Fin.last n :: l)) A * (∏ i, shapeProb L b (zone o A i) (A i)) =
        W L b o u A * Z ^ l.length := by
    have hc : ((A 0).card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_,ha⟩)
    have hd (i : Fin (n+1)) : ((A i).card : ℝ≥0∞) ^ markVector l i =
        (z L b (A i)) ^ u i * Z ^ markVector l i := by
      rw [hu, ← mul_pow, nz h, ENNReal.div_mul_cancel hz hz']
    rw [score, degree l (fun i => ((A i).card : ℝ≥0∞))]
    simp only [hd, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_markVector, W]
    apply (ENNReal.mul_right_inj hc (ENNReal.natCast_ne_top _)).mp
    rw [← mul_assoc, ENNReal.mul_div_cancel hc (ENNReal.natCast_ne_top _)]
    ac_rfl
  have eq : (∑' A : Tup n, if 0 ∈ A 0 then score L (markVector (0 :: Fin.last n :: l)) A *
        ∏ i, shapeProb L b (zone o A i) (A i) else 0) = total L b n o u * Z ^ l.length := by
    rw [total, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun A => by by_cases ha : 0 ∈ A 0 <;> simp [ha, hw]
  rw [eq, ht]
  unfold exposureUnit
  change _ / (cycleUnitT L b n * zetaReal L b ^ (((∑ i, markVector ((0 : Fin (n+1)) :: Fin.last n :: l) i : ℕ) : ℤ) - 2)) = _
  rw [sum_markVector]
  have et : (((0 : Fin (n+1)) :: Fin.last n :: l).length : ℤ) - 2 = (l.length : ℤ) := by simp; omega
  rw [et, zpow_natCast]
  have hg := gp h
  have hx := cp h
  have hv := zp h
  simp only [cycleUnitT,
    ENNReal.toReal_mul, ENNReal.toReal_pow, r, Z, ENNReal.toReal_ofReal hv.le,
    ENNReal.toReal_ofReal (mul_pos hg hx).le, ← chiReal_coe]
  rw [div_eq_iff (by positivity)]
  ring

theorem run (k m : ℕ) (hl : n = 2*k + m) (hz : ∀ i < 2*k, u i = 0)
    (ht : Eval L b m (fun i => u (i+2*k)) f) :
    Eval L b n u ((B L b 0)^[k] f) := by
  induction k generalizing n u with
  | zero =>
    simp only [mul_zero, zero_add] at hl
    subst n
    simpa using ht
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ t, n = t+2 := ⟨n-2, by omega⟩
    have hp : Eval L b n (tailU (tailU u)) ((B L b 0)^[k] f) := by
      apply ih (by omega) (fun i hi => hz (i+1+1) (by omega))
      convert ht using 1
    rw [Function.iterate_succ_apply']
    simpa only [hz 1 (by omega)] using ev2 h (hz 0 (by omega)) hp

theorem run_zero (k m : ℕ) (hl : n = 2*k + m) (hz : ∀ i ≤ n, u i = 0)
    (ht : Eval L b m (fun i => u (i+2*k)) f) :
    Eval L b n u ((B L b 0)^[k] f) :=
  run h k m hl (fun i hi => hz i (by omega)) ht

theorem run_even (k : ℕ) (hl : n = 2*k) (hz : ∀ i ≤ n, u i = 0) :
    Eval L b n u ((B L b 0)^[k] 1) :=
  run_zero h k 0 hl hz (ev0 (hz _ (by omega)))

theorem run_end (k j : ℕ) (hl : n = 2*k+1) (hz : ∀ i < n, u i = 0)
    (hj : u n = j) (hj1 : j ≤ 1) :
    Eval L b n u ((B L b 0)^[k] (D L b j)) := by
  apply run h k 1 hl (fun i hi => hz i (by omega))
  have he : u (1+2*k) = j := by rwa [show 1+2*k = n by omega]
  simpa only [he] using ev1 h (u := fun i => u (i+2*k)) (hz _ (by omega)) (he.trans_le hj1)

theorem run_mark (k m : ℕ) (hl : n = 2*k + (m+2)) (hz : ∀ i ≤ 2*k, u i = 0)
    (hj : u (2*k+1) = 1) (ht : Eval L b m (fun i => u (i+1+1+2*k)) f) :
    Eval L b n u ((B L b 0)^[k] (B L b 1 f)) := by
  apply run h k (m+2) hl (fun i hi => hz i hi.le)
  simpa only [add_comm 1 (2*k), hj] using
    ev2 h (u := fun i => u (i+2*k)) (hz _ (by omega)) ht

omit h in
abbrev pathMass (L : ℕ) (b : ℝ≥0) (n : ℕ) (o : Bool) (l : List (Fin (n+1))) :=
  exposureIe L b (ContactGraph.path n o) ⟨0, Nat.zero_lt_succ n⟩
    (markVector ((0 : Fin (n+1)) :: Fin.last n :: l)) (fun _ _ _ _ => 1)

omit h in
theorem single_mark (j i : Fin (n+1)) :
    (if i.val = j.val then 1 else 0) = markVector [j] i := by
  by_cases he : i = j
  · simp [he, markVector]
  · simp [markVector, ← Fin.ext_iff, he, Ne.symm he]

theorem even_alt (hn : n % 2 = 0) :
    pathMass L b n false [] = (avg L b (1 * ((B L b 0)^[n/2] 1))).toReal :=
  normalized h false [] (u := fun _ => 0) (fun i => by simp [markVector])
    (total_even h (run_even h (n/2) (by omega) (fun _ _ => rfl)))

theorem even_mark (hn : n % 2 = 0) (j : Fin (n+1)) (hj : j.val % 2 = 1) :
    pathMass L b n false [j] =
      (avg L b (1 * (B L b 0)^[j.val/2] (B L b 1 ((B L b 0)^[(n-j.val)/2] 1)))).toReal := by
  apply normalized h false [j] (u := fun i => if i = j.val then 1 else 0) (single_mark j)
  apply total_even h
  apply run_mark h _ (n-j.val-1) (by omega)
  · intro i hi
    simp [show i ≠ j.val by omega]
  · simp [show 2*(j.val/2)+1 = j.val by omega]
  apply run_even h _ (by omega)
  intro i hi
  simp [show i+1+1+2*(j.val/2) ≠ j.val by omega]

theorem odd_alt (hn : n % 2 = 0) (hn' : 2 ≤ n) :
    pathMass L b n true [] =
      (avg L b (D L b 0 * (B L b 0)^[n/2-1] (D L b 0))).toReal := by
  obtain ⟨n,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  apply normalized h true [] (u := fun _ => 0) (fun i => by simp [markVector])
  exact total_odd h (Nat.zero_le _) (run_end h _ _ (by omega) (fun _ _ => rfl)
    rfl (Nat.zero_le 1)) (iter_inv (Di h (Nat.zero_le _)) _)

theorem odd_end (hn : n % 2 = 0) (hn' : 2 ≤ n)
    (j : Fin (n+1)) (hj : j = 0 ∨ j = Fin.last n) :
    pathMass L b n true [j] =
      (avg L b (D L b 1 * (B L b 0)^[n/2-1] (D L b 0))).toReal := by
  obtain ⟨n,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  let u (i : ℕ) := if i = j.val then 1 else 0
  apply normalized h true [j] (u := u) (single_mark j)
  have hz (i : ℕ) (hi : i < n) : tailU u i = 0 := by
    simp only [tailU, u]
    rcases hj with rfl|rfl <;> simp; omega
  have he := total_odd h (u := u) (by unfold u; split <;> omega)
    (run_end h ((n+1)/2-1) (tailU u n) (by omega) hz rfl
      (by unfold tailU u; split <;> omega))
    (iter_inv (Di h (by unfold tailU u; split <;> omega)) _)
  rw [he]
  rcases hj with rfl|rfl
  · simp [u, tailU]
  · simp only [tailU, u, Fin.val_last, Ne.symm (Nat.succ_ne_zero n),
      ite_false, ite_true]
    rw [iter_flip h (Di h (Nat.zero_le 1)) (Di h le_rfl), mul_comm _ (D L b 1)]

theorem odd_mark (hn : n % 2 = 0) (j : Fin (n+1)) (hj : j.val % 2 = 0)
    (hj0 : j.val ≠ 0) (hjn : j.val ≠ n) :
    pathMass L b n true [j] = (avg L b (D L b 0 * (B L b 0)^[j.val/2-1]
      (B L b 1 ((B L b 0)^[(n-j.val)/2-1] (D L b 0))))).toReal := by
  obtain ⟨n,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  let u (i : ℕ) := if i = j.val then 1 else 0
  apply normalized h true [j] (u := u) (single_mark j)
  have hz : u 0 = 0 := by simp [u, Ne.symm hj0]
  have ev : Eval L b n (tailU u) ((B L b 0)^[j.val/2-1]
      (B L b 1 ((B L b 0)^[(n+1-j.val)/2-1] (D L b 0)))) := by
    apply run_mark h _ (n-j.val) (by omega)
    · intro i hi
      simp [tailU, u, show i+1 ≠ j.val by omega]
    · simp [tailU, u, show 2*(j.val/2-1)+1+1 = j.val by omega]
    apply run_end h _ _ (by omega) _ _ (Nat.zero_le _)
    · intro i hi
      simp [tailU, u, show i+1+1+2*(j.val/2-1)+1 ≠ j.val by omega]
    · simp [tailU, u, show n-j.val+1+1+2*(j.val/2-1)+1 ≠ j.val by omega]
  simpa only [hz] using total_odd h (u := u) (hz.trans_le (Nat.zero_le _)) ev
    (iter_inv (Bi _ (iter_inv (Di h (Nat.zero_le 1)) _)) _)

end Z6.Auxiliary2985.AlternatingOpenPathMassUpper

namespace Z6.Auxiliary2985.AlternatingOpenPathMassUpper

variable {L : ℕ} {b : ℝ≥0} {n : ℕ} {f g : V}

variable {q : ℝ≥0∞} (h : Valid L b)
include h
variable (H : Control L b q)
include H

theorem block_slack (j : ℕ) (hj : j ≤ 1) :
    B L b j (slack L b) ≤ q • D L b j := by
  intro A
  refine (bcap h hj (inv_slack h) A).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_left H.row _

theorem bEnv : B L b 0 (env L b) ≤ (1 + q) • env L b := by
  have hb : B L b 0 1 ≤ env L b := by
    have hm := major h 0
    rw [pow_zero, one_mul] at hm
    refine hm.trans ((tmono de).trans ?_)
    have ht : T L b 1 = D L b 0 := by simpa only [pow_zero] using funext (Dr h (Nat.zero_le 1))
    rw [tadd, ht, env, slack, ← add_assoc]
    exact add_le_add de le_rfl
  rw [add_smul, one_smul]
  nth_rw 1 [env]
  rw [badd]
  exact add_le_add hb ((block_slack h H 0 (Nat.zero_le 1)).trans fun A => mul_le_mul_right (dEnv A) q)

theorem vec (hf : f ≤ env L b) (k : ℕ) :
    (B L b 0)^[k] f ≤ (1 + q)^k • env L b := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_smul]
    refine (bmono _ ih).trans ?_
    rw [bscale]
    exact fun A => mul_le_mul_right (bEnv h H A) _

theorem endEnv (j : ℕ) (hj : j ≤ 1) :
    avg L b (D L b j * env L b) ≤ 1 + q := by
  rw [env, mul_add, mul_one, aadd]
  refine add_le_add ?_ (le_trans (amono (g := invG L b • slack L b) fun A =>
    mul_le_mul_left (Dle h j A) _) ?_)
  · interval_cases j
    · exact H.d0
    · exact H.d1
  rw [ascale]
  exact H.row

theorem marked_one : avg L b (B L b 1 1) ≤ 1 + q := by
  refine (amono (major h 1)).trans ?_
  rw [meanT h (by
    intro A x
    simp only [Pi.mul_apply, zi h 1 A x, Di h (Nat.zero_le 1) A x]), pow_one]
  have hp : z L b * D L b 0 * D L b 0 ≤ z L b * D L b 0 +
      invG L b • (z L b * err L b) := by
    refine (mul_le_mul_right de (z L b * D L b 0)).trans ?_
    rw [mul_add, mul_one]
    refine add_le_add le_rfl fun A => ?_
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm (z L b A), mul_assoc]
    exact mul_le_mul_left (Dle h 0 A) _
  refine (amono hp).trans ?_
  have he := meanT h (zi h 1)
  rw [show T L b (z L b ^ 1) = D L b 1 from funext (Dr h le_rfl), pow_one] at he
  rw [aadd, ascale, ← he]
  exact add_le_add H.d1 H.vol

theorem markEnv : avg L b (env L b * B L b 1 (env L b)) ≤ (1+q)^3 := by
  have hs := block_slack h H 1 le_rfl
  have hx : avg L b (slack L b * B L b 1 1) ≤ q := by
    rw [flip h (inv_slack h) inv_one, one_mul]
    refine (amono hs).trans ?_
    rw [ascale]
    exact mul_le_of_le_one_right' H.d1
  have hy : avg L b (env L b * B L b 1 (slack L b)) ≤ q * (1+q) := by
    refine (amono (mul_le_mul_right hs (env L b))).trans ?_
    rw [mul_comm, smul_mul_assoc, ascale]
    exact mul_le_mul_right (endEnv h H 1 le_rfl) _
  nth_rw 2 [env]
  rw [badd, mul_add, aadd]
  refine (add_le_add (b := 1+q+q) ?_ hy).trans ?_
  · rw [env, add_mul, one_mul, aadd]
    exact add_le_add (marked_one h H) hx
  calc
    _ ≤ 1 + q + q + q * (1 + q) + (2*q^2 + q^3) := le_self_add
    _ = _ := by ring

theorem plain_bound (hf : f ≤ env L b) (hg : avg L b (g * env L b) ≤ 1 + q)
    (k : ℕ) : avg L b (g * (B L b 0)^[k] f) ≤ (1+q)^(k+1) := by
  refine (amono (mul_le_mul_right (vec h H hf k) g)).trans ?_
  rw [mul_comm, smul_mul_assoc, ascale, mul_comm (env L b), pow_succ]
  exact mul_le_mul_right hg _

theorem mark_bound (hf : f ≤ env L b) (hi : InvF f) (k m : ℕ) :
    avg L b (f * (B L b 0)^[k] (B L b 1 ((B L b 0)^[m] f))) ≤ (1+q)^(k+m+3) := by
  rw [iter_flip h hi (Bi _ (iter_inv hi m))]
  refine (amono (mul_le_mul' (vec h H hf k) (bmono 1 (vec h H hf m)))).trans ?_
  rw [bscale, smul_mul_assoc, mul_smul_comm, ascale, ascale, pow_add, pow_add, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (markEnv h H) _) _

theorem finish_paths (hn : 2 ≤ n) (heven : Even n) (R : ℝ)
    (hr : ∀ (a : ℝ≥0∞) (i : ℕ), i ≤ n+3 → a ≤ (1+q)^i → a.toReal ≤ R) :
        ∀ oddStart : Bool,
        let g := ContactGraph.path n oddStart
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let one := fun _ : Set (Fin 6 → ℤ) => (1 : ℂ)
        let D₁ := finLift (fun A => ((attachRate L b 1 A : ℝ) : ℂ))
        let D₂ := finLift (fun A => ((attachRate L b 2 A : ℝ) : ℂ))
        let B := markedBlock L b (fun _ _ _ _ => 1)
        let BZ := markedBlock L b (fun _ A _ _ => (normalizedVolume L b A : ℂ))
        let innerB := fun f h => (clusterInner L b f h).re
        let plain := exposureIe L b g root baseMarks (fun _ _ _ _ => 1)
        plain = (if oddStart then innerB D₁ ((B^[n / 2 - 1]) D₁)
          else innerB one ((B^[n / 2]) one)) ∧
        plain ≤ R ∧
        ∀ j : Fin g.n, g.odd j = true →
          let marked := exposureIe L b g root (marks (some j)) (fun _ _ _ _ => 1)
          marked = (if oddStart then
            if j = root ∨ j = Fin.last n then innerB D₂ ((B^[n / 2 - 1]) D₁)
            else innerB D₁ ((B^[j.val / 2 - 1]) (BZ ((B^[(n - j.val) / 2 - 1]) D₁)))
          else innerB one ((B^[j.val / 2]) (BZ ((B^[(n - j.val) / 2]) one)))) ∧
          marked ≤ R := by
  have hn2 := Nat.even_iff.mp heven
  have hd := endpoint h (Nat.zero_le 1)
  have h1 := endpoint h (j := 1) le_rfl
  intro o
  cases o
  · refine ⟨(even_alt h hn2).trans (coeff h ones (iter h ones _)), ?_, ?_⟩
    · have he : avg L b (1 * env L b) ≤ 1 + q := by
        rw [one_mul, env, aadd, mass h]
        exact add_le_add le_rfl H.small
      exact (even_alt h hn2).trans_le (hr _ (n/2+1) (by omega)
        (plain_bound h H oneEnv he (n/2)))
    · intro j hj
      have hj' : j.val % 2 = 1 := by simpa [ContactGraph.path] using hj
      have hjn : j.val < n + 1 := j.isLt
      have hm := even_mark h hn2 j hj'
      exact ⟨hm.trans (coeff h ones (iter h (marked h (iter h ones _)) _)),
        hm.trans_le (hr _ (j.val/2 + (n-j.val)/2 + 3) (by omega)
          (mark_bound h H oneEnv inv_one _ _))⟩
  · have hp := odd_alt h hn2 hn
    refine ⟨hp.trans (coeff h hd (iter h hd _)), hp.trans_le (hr _ (n/2-1+1) (by omega)
      (plain_bound h H dEnv (endEnv h H 0 (Nat.zero_le 1)) _)), ?_⟩
    intro j hj
    have hj' : j.val % 2 = 0 := by
      have : j.val % 2 ≠ 1 := by simpa [ContactGraph.path] using hj
      omega
    have hjn : j.val < n + 1 := j.isLt
    simp only [ite_true]
    split
    · rename_i he
      have hm := odd_end h hn2 hn j he
      exact ⟨hm.trans (coeff h h1 (iter h hd _)), hm.trans_le
        (hr _ (n/2-1+1) (by omega) (plain_bound h H dEnv (endEnv h H 1 le_rfl) _))⟩
    · rename_i he
      have hm := odd_mark h hn2 j hj' (fun e => he (.inl (Fin.ext e)))
        (fun e => he (.inr (Fin.ext e)))
      exact ⟨hm.trans (coeff h hd (iter h (marked h (iter h hd _)) _)),
        hm.trans_le (hr _ (j.val/2-1 + ((n-j.val)/2-1) + 3) (by omega)
          (mark_bound h H dEnv hd.inv _ _))⟩

end Z6.Auxiliary2985.AlternatingOpenPathMassUpper
