module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
public import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAltAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Trace identity and volume truncation on the history window: helper lemmas -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

open Auxiliary170

namespace OnHistoryTrace

open Auxiliary2985.EvenCycleTraceAndVolumeTruncation

noncomputable abbrev massOf {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (f : Fin (2*m) → Finset Site → ℝ≥0∞) (t : Fin m → ℕ → ℝ≥0) :=
  raw L β (fun _ => 0) f t / ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))
theorem reconstruct {m : ℕ} (d : Fin (2*m) → ℕ) :
    degrees (d ∘ even) (d ∘ odd) = d := by
  funext i
  simp only [degrees, ContactGraph.cycle, beq_iff_eq, Function.comp_apply]
  split_ifs <;> congr 1 <;> apply Fin.ext <;> dsimp [even, odd, half] <;> omega

@[expose] def bump {m : ℕ} (d : Fin (2*m) → ℕ) (Q : ℕ) (i j : Fin (2*m)) :=
  d j + if j = i ∧ d j ≠ 0 then Q else 0

theorem atom_tail {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    (d : ι → ℕ) (Q : ℕ) {x ν : ℝ} (hx : 0 < x) :
    (∏ i, ENNReal.ofReal (z i ^ d i)) ≤
      (∏ i, if d i = 0 ∨ z i ≤ x ^ (-ν) then ENNReal.ofReal (z i ^ d i) else 0) +
      ENNReal.ofReal (x ^ (ν * Q)) * ∑ i, ∏ j, ENNReal.ofReal (z j ^ (d j +
        if j = i ∧ d j ≠ 0 then Q else 0)) := by
  classical
  by_cases h : ∀ i, d i = 0 ∨ z i ≤ x ^ (-ν)
  · simp [h]
  push Not at h
  obtain ⟨i,hd,hgt⟩ := h
  have he j : ENNReal.ofReal (z j ^ (d j + if j = i ∧ d j ≠ 0 then Q else 0)) =
      ENNReal.ofReal (z j ^ d j) * (if j = i then ENNReal.ofReal (z j ^ Q) else 1) := by
    by_cases hj : j = i <;> simp [hj, hd, pow_add, ENNReal.ofReal_mul (pow_nonneg (hz _) _)]
  have hcost : 1 ≤ x ^ (ν * Q) * z i ^ Q := by
    rw [Real.rpow_mul_natCast hx.le, ← mul_pow]
    apply one_le_pow₀
    rw [← inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hx _), ← Real.rpow_neg hx.le]
    exact hgt.le
  apply le_add_left
  refine le_trans ?_ (mul_le_mul_right (Finset.single_le_sum (f := fun i => ∏ j,
    ENNReal.ofReal (z j ^ (d j + if j = i ∧ d j ≠ 0 then Q else 0))) (fun _ _ => zero_le) (Finset.mem_univ i)) _)
  simp_rw [he, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
  exact le_mul_of_one_le_right' (by simpa using ENNReal.ofReal_le_ofReal hcost)

noncomputable abbrev cutMark {m : ℕ} (L : ℕ) (β : ℝ≥0) (x ν : ℝ)
    (d : Fin (2*m) → ℕ) (i : Fin (2*m)) (A : Finset Site) :=
  if d i = 0 ∨ normalizedVolume L β A ≤ x ^ (-ν) then volumeMark L β (d i) A else 0
theorem mass_tail {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (x : ℝ) (hx : 0 < x)
    (d : Fin (2*m) → ℕ) (ν : ℝ) (Q : ℕ) (t : Fin m → ℕ → ℝ≥0) :
    massOf L β (fun i => volumeMark L β (d i)) t - massOf L β (cutMark L β x ν d) t ≤
      ENNReal.ofReal (x ^ (ν * Q)) * ∑ i, massOf L β (fun j => volumeMark L β (bump d Q i j)) t := by
  classical
  let w (A : Tuple m) := atomWeight L β t A / ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))
  let F (f : Fin (2*m) → Finset Site → ℝ≥0∞) (A : Tuple m) := w A * ∏ i, f i (A i)
  have hF f : massOf L β f t = ∑' A, F f A := by
    simp only [massOf, raw_atomic, pow_zero, one_mul, div_eq_mul_inv, ← ENNReal.tsum_mul_right, F, w]
    exact tsum_congr fun A => mul_right_comm .. 
  let U := fun i => volumeMark L β (d i)
  let C := cutMark L β x ν d
  let V := fun i j => volumeMark L β (bump d Q i j)
  let c := ENNReal.ofReal (x ^ (ν * Q))
  have hpoint (A : Tuple m) : F U A ≤ F C A + c * ∑ i, F (V i) A := by
    dsimp only [F]
    rw [← Finset.mul_sum, mul_left_comm c, ← mul_add]
    apply mul_le_mul_right
    let z (i : Fin (2*m)) := normalizedVolume L β (A i)
    have hz (i) : 0 ≤ z i := div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    simpa only [U, C, V, c, cutMark, volumeMark, bump, z] using atom_tail z hz d Q (ν := ν) hx
  apply tsub_le_iff_left.mpr
  change massOf L β U t ≤ massOf L β C t + c * ∑ i, massOf L β (V i) t
  simpa only [hF, tsum_add, ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)] using tsum_le_tsum hpoint

/-- The conclusion of the history Hilbert-Schmidt bound at one marked pair (pa, pb, pc), as one
closed proposition about a fixed intensity. -/
@[expose] def HSOut (L : ℕ) (β : ℝ≥0) (pa pb pc : ℕ) (C : ℝ) : Prop :=
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let G := flowG L β
        let χ := chiReal L β
        let f := fun A : Finset (Fin 6 → ℤ) => (Z A : ℂ) ^ pb
        let vb := volumeBiased L β
        let z := fun A => normalizedVolume L β A
        let R := fun A : Sh => attachmentRow L β (fun _ C => ENNReal.ofReal (z C ^ pb)) A.val
        let pair := rootBracket L β (fun ω A =>
          ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C *
              ENNReal.ofReal (z A ^ (2 * pa) * z C ^ (2 * pb))) / ENNReal.ofReal (G * χ ^ 2)
        let first := ENNReal.ofReal (G ^ (-(2 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * pc))) *
          ∑' A, prob A * ENNReal.ofReal (Z A ^ (2 * pa)) * R A ^ 2
        let second := ENNReal.ofReal (G ^ (-(3 : ℤ))) * vb (fun A => ENNReal.ofReal (z A ^ (2 * pc))) * pair
        (∀ A C, ‖block 0 f (fun _ => 1) A C‖ₑ ≤ ENNReal.ofReal G⁻¹ * R A) ∧
        ∀ (θ : UnitAddTorus (Fin 6)) (test : ℕ → ℝ≥0), (∀ n, test n ≤ 1) →
          (∀ A C, Summable (term θ f test A C) ∧
            ‖block θ f test A C‖ ≤ ‖block 0 f (fun _ => 1) A C‖) ∧
          (∑' (A : Sh) (C : Sh), prob A * prob C *
            ‖(Z A : ℂ) ^ pa * block θ f test A C * (Z C : ℂ) ^ pc‖ₑ ^ 2) ≤ first ∧
          first ≤ second ∧ second ≤ ENNReal.ofReal (C * G ^ (-(3 : ℤ)))

/-- The six facts about a cycle trace used in the truncation estimates. -/
structure Est {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (a b : Fin m → ℕ)
    (t : Fin m → ℕ → ℝ≥0) (K j D : ℝ) : Prop where
  series : ∀ θ k A B, Summable (term L β θ (b k) (t k) A B)
  words : ∀ θ, Summable (word L β a b t θ)
  integrable : Integrable (fun θ => ∑' A, word L β a b t θ A) (nuMeasure L β)
  finite : volumeMass L β a b t < ⊤
  trace : (alternatingCycleMeasure L β m (degrees a b) (fun i n => t (half i) n) : ℂ) =
    (∫ θ, ∑' A, word L β a b t θ A ∂nuMeasure L β) / (continuumC4 : ℂ)
  bound : ∀ i k, i ≠ k → (a i = 0 ∧ b i = 0 ∧ ∀ n, t i n = 1) →
    (a k = 0 ∧ b k = 0 ∧ ∀ n, t k n = 1) → volumeMass L β a b t ≤ ENNReal.ofReal (K * j ^ (-D))

theorem hist_core {m : ℕ} [NeZero m] {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hβ : (1 / 2 : ℝ) ≤ β)
    (a b : Fin m → ℕ) (test : Fin m → ℕ → ℝ≥0) (htest : ∀ k n, test k n ≤ 1)
    {c₀ j U V : ℝ} (hc₀ : 0 < c₀) (hj : 0 < j) (hlam : c₀ * j ≤ flowLambda L β)
    (hlam1 : flowLambda L β ≤ 1) (hG : c₀ ≤ flowG L β)
    (hunit : volumeBiased L β (fun _ => 1) = 1) (hU : 0 < U) (hV : 0 < V)
    (Ck : Fin m → ℝ) (hCk : ∀ k, Ck k ≤ U)
    (hh : ∀ k, HSOut L β (a k) (b k) 0 (Ck k))
    (hglob : (∫⁻ θ, bareEnergy L β θ ∂nuMeasure L β) ≤ ENNReal.ofReal (V / flowG L β ^ 4)) :
    Est L β a b test ((U ^ (1 / 2 : ℝ)) ^ (m - 2) * V / continuumC4 * c₀ ^ (-rankExponent m) *
      c₀ ^ (-(0.287 * rankExponent m))) j (0.287 * rankExponent m) := by
  classical
  let p := prob L β
  let Z := fun A : Finset Site => normalizedVolume L β A
  let H := fun θ k => kernel L β (a k) (b k) (test k) θ
  let R := fun k (A : Shape) => attachmentRow L β
    (fun _ E => ENNReal.ofReal (normalizedVolume L β E ^ b k)) A.val
  let r := fun k (A : Shape) => ENNReal.ofReal (Z A ^ a k) * ENNReal.ofReal (flowG L β)⁻¹ * R k A
  have hZ (A : Shape) : 0 ≤ Z A :=
    div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hg := (Auxiliary243.flowG_pos hL1 hb).le
  have hr (k : Fin m) : (∑' A, p A * (r k A)^2) < ⊤ := by
    have hbnd := ((hh k).2 0 (test k) (htest k)).2.2
    have h := hbnd.1.trans_lt (hbnd.2.trans_lt ENNReal.ofReal_lt_top)
    have heq (A : Shape) : p A * (r k A)^2 =
        ENNReal.ofReal (flowG L β ^ (-(2 : ℤ))) *
          (p A * ENNReal.ofReal (Z A ^ (2 * a k)) * R k A ^ 2) := by
      simp only [r, mul_pow, zpow_neg]
      change _ = ENNReal.ofReal ((flowG L β ^ (2 : ℕ))⁻¹) * _
      rw [← inv_pow]
      rw [mul_comm 2 (a k), pow_mul, ENNReal.ofReal_pow (pow_nonneg (hZ A) _),
        ENNReal.ofReal_pow (inv_nonneg.mpr hg)]
      ring
    simp_rw [heq, ENNReal.tsum_mul_left]
    simpa only [Nat.mul_zero, pow_zero, ENNReal.ofReal_one, hunit, mul_one] using h
  have hbound θ k (A B : Shape) : ‖H θ k A B‖ₑ ≤ r k A := by
    rw [show H θ k A B = _ from rfl, eNorm_mul, norm_volume]
    dsimp only [r]
    rw [mul_assoc]
    refine mul_le_mul_right (le_trans ?_ ((hh k).1 A B)) _
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (((hh k).2 θ (test k) (htest k)).1 A B).2
  have hs θ k (A B : Shape) := (((hh k).2 θ (test k) (htest k)).1 A B).1
  have hcont k (A B : Shape) : Continuous fun θ => H θ k A B := by
    apply continuous_const.mul
    simp only [term, mul_div_assoc]
    apply continuous_block (fun z => markedContactKernel L β
      (fun η E x y => finLift (fun E => (Z E : ℂ) ^ b k) E * (test k (pivotalDist η x y) : ℂ))
      A.val (z +ᵥ B.val) / ((flowG L β ^ 2 * chiReal L β * A.val.card * B.val.card : ℝ) : ℂ))
    simpa only [mul_div_assoc] using hs 0 k A B
  have hprob : ∑' A, p A = 1 := by simpa only [prob_eval hb, mul_one] using hunit
  have hword := continuous_cycle_word hprob hcont r hr hbound
  obtain ⟨hfin, hord, hid⟩ := fixed_trace hL1 hb hβ a b test htest (hs 0) (hword.1 0)
  have hx : 0 < flowLambda L β := (Auxiliary269.stopped_facts hL1 hb hβ).2.1
  have hcl : c₀ * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β :=
    (mul_le_of_le_one_right hc₀.le (Real.rpow_le_one hx.le hlam1 (by norm_num))).trans hG
  refine ⟨hs, hword.1, hword.2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    hfin, (congrArg Complex.ofReal hord).trans hid, ?_⟩
  intro i k hik hi hk
  have hpow := mass_power hb a b test i k hik hi hk hU hV hc₀ hx hcl hglob (U := U) (V := V)
    (fun θ k' => by
      obtain ⟨h₁, h₂, h₃⟩ := ((hh k').2 θ (test k') (htest k')).2
      have he := h₁.trans (h₂.trans h₃)
      simp only [pow_zero, mul_one] at he
      exact he.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hCk k') (zpow_nonneg hg _)))) hfin hid
  refine hpow.trans (ENNReal.ofReal_le_ofReal ?_)
  set e : ℝ := 0.287 * rankExponent m
  have he : 0 ≤ e := by unfold e rankExponent; positivity
  have hbase : 0 ≤ (U ^ (1 / 2 : ℝ)) ^ (m - 2) * V / continuumC4 * c₀ ^ (-rankExponent m) := by
    have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
    positivity
  have h1 : flowLambda L β ^ (-e) ≤ (c₀ * j) ^ (-e) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ hj) hlam (neg_nonpos.mpr he)
  rw [Real.mul_rpow hc₀.le hj.le] at h1
  calc _ ≤ ((U ^ (1 / 2 : ℝ)) ^ (m - 2) * V / continuumC4 * c₀ ^ (-rankExponent m)) *
        (c₀ ^ (-e) * j ^ (-e)) := mul_le_mul_of_nonneg_left h1 hbase
    _ = _ := by ring

theorem hist_tail {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) {j : ℝ} (hj : 0 < j) (hj1 : j ≤ 1)
    {ν D P K : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (Q : ℕ) (hQ : (P + D) / ν ≤ Q)
    (d : Fin (2 * m) → ℕ) (t : Fin m → ℕ → ℝ≥0)
    (hboost : ∀ i, massOf L β (fun k => volumeMark L β (bump d Q i k)) t ≤
      ENNReal.ofReal (K * j ^ (-D))) :
    massOf L β (fun i => volumeMark L β (d i)) t - massOf L β (cutMark L β j ν d) t ≤
      ENNReal.ofReal ((2 * m) * K * j ^ P) := by
  apply (mass_tail L β j hj d ν Q t).trans
  apply (mul_le_mul_right (Finset.sum_le_sum (fun p _ => hboost p)) _).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hj0 : 0 ≤ j := hj.le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hexp : P ≤ ν * Q - D := by
    have := (div_le_iff₀ hν).mp hQ
    linarith [mul_comm ν (Q : ℝ)]
  have h2 : j ^ (ν * Q) * (K * j ^ (-D)) ≤ K * j ^ P := by
    rw [mul_left_comm, ← Real.rpow_add hj]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hj hj1 (by linarith)) hK
  push_cast
  calc j ^ (ν * Q) * ((2 * (m : ℝ)) * (K * j ^ (-D))) =
      (2 * m) * (j ^ (ν * Q) * (K * j ^ (-D))) := by ring
    _ ≤ (2 * m) * (K * j ^ P) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end OnHistoryTrace

end Z6

end
