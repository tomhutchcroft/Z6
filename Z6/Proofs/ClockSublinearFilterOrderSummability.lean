module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems

/-! # Summability with a sublinear filter order -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace Auxiliary734

/-- The tail bound making the exponential-in-order error summable. -/
private lemma eventually_le (L lam δ : ℝ) (hL : 0 ≤ L) (hδ : 0 < δ) (a : ℝ)
    (ha : a < 1) :
    ∀ᶠ j : ℕ in atTop, lam + L * ((j : ℝ) + 1) ^ a ≤ δ * j / 2 := by
  set η := δ / (8 * (L + 1)) with hη
  have hηpos : 0 < η := by positivity
  have h1 : Tendsto (fun y : ℝ => y ^ (a - 1)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (y := 1 - a) (by linarith)).congr (fun y => by ring_nf)
  have h2 : Tendsto (fun j : ℕ => ((j : ℝ) + 1) ^ (a - 1)) atTop (𝓝 0) :=
    h1.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h3 := (h2.eventually (gt_mem_nhds hηpos))
  have h4 : ∀ᶠ j : ℕ in atTop, 4 * lam / δ ≤ (j : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have h5 : ∀ᶠ j : ℕ in atTop, 1 ≤ (j : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h3, h4, h5] with j hj3 hj4 hj5
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hpow : ((j : ℝ) + 1) ^ a = ((j : ℝ) + 1) ^ (a - 1) * ((j : ℝ) + 1) := by
    rw [← Real.rpow_add_one hpos.ne']; ring_nf
  have hLη : L * η ≤ δ / 8 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hA : L * ((j : ℝ) + 1) ^ a ≤ δ / 8 * ((j : ℝ) + 1) := by
    rw [hpow]
    calc L * (((j : ℝ) + 1) ^ (a - 1) * ((j : ℝ) + 1))
        ≤ L * η * ((j : ℝ) + 1) := by
          rw [← mul_assoc]; gcongr
      _ ≤ δ / 8 * ((j : ℝ) + 1) := by gcongr
  have hB : lam ≤ δ * j / 4 := by
    rw [div_le_iff₀ hδ] at hj4; linarith
  nlinarith

private lemma summable_u (m : ℕ → ℕ) (K : ℕ) (a : ℝ) (ha : a < 1) (hm1 : ∀ j, 1 ≤ m j)
    (hm2 : ∀ j, (m j : ℝ) ≤ (K : ℝ) * ((j : ℝ) + 1) ^ a + 1)
    (p : ℝ) (hp : 0 ≤ p) (b : ℝ) (hb : 1 ≤ b) (e : ℝ) (he : 0 < e) :
    Summable (fun j : ℕ => (m j : ℝ) ^ p * b ^ (m j) * ((2 : ℝ) ^ (-(j : ℝ))) ^ e) := by
  have hb0 : 0 < b := by linarith
  have hlam : 0 ≤ p + Real.log b := add_nonneg hp (Real.log_nonneg hb)
  have hδ : 0 < e * Real.log 2 := mul_pos he (Real.log_pos (by norm_num))
  set lam := p + Real.log b with hlamdef
  set δ := e * Real.log 2 with hδdef
  have key : ∀ j : ℕ, (m j : ℝ) ^ p * b ^ (m j) * ((2 : ℝ) ^ (-(j : ℝ))) ^ e
      ≤ Real.exp (lam * (m j : ℝ) - δ * j) := by
    intro j
    have hmpos : (0 : ℝ) < (m j : ℝ) := by exact_mod_cast hm1 j
    have e1 : (m j : ℝ) ^ p ≤ Real.exp ((m j : ℝ) * p) := by
      rw [Real.rpow_def_of_pos hmpos]
      apply Real.exp_le_exp.2
      exact mul_le_mul_of_nonneg_right (Real.log_le_self hmpos.le) hp
    have e2 : b ^ (m j) = Real.exp ((m j : ℝ) * Real.log b) := by
      rw [Real.exp_nat_mul, Real.exp_log hb0]
    have e3 : ((2 : ℝ) ^ (-(j : ℝ))) ^ e = Real.exp (-(δ * j)) := by
      rw [← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
      congr 1; rw [hδdef]; ring
    rw [e2, e3]
    calc (m j : ℝ) ^ p * Real.exp ((m j : ℝ) * Real.log b) * Real.exp (-(δ * j))
        ≤ Real.exp ((m j : ℝ) * p) * Real.exp ((m j : ℝ) * Real.log b) * Real.exp (-(δ * j)) := by
          gcongr
      _ = Real.exp (lam * (m j : ℝ) - δ * j) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hlamdef]; ring
  have hev := eventually_le (lam * K) lam δ (by positivity) hδ a ha
  have hgeo : Summable (fun j : ℕ => (Real.exp (-(δ / 2))) ^ j) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))
  refine Summable.of_norm_bounded_eventually_nat hgeo ?_
  filter_upwards [hev] with j hj
  have hnn : 0 ≤ (m j : ℝ) ^ p * b ^ (m j) * ((2 : ℝ) ^ (-(j : ℝ))) ^ e := by positivity
  rw [Real.norm_of_nonneg hnn, ← Real.exp_nat_mul]
  refine (key j).trans (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left (hm2 j) hlam
  nlinarith

private lemma list_part (m : ℕ → ℕ) (K : ℕ) (a : ℝ) (ha : a < 1) (hm1 : ∀ j, 1 ≤ m j)
    (hm2 : ∀ j, (m j : ℝ) ≤ (K : ℝ) * ((j : ℝ) + 1) ^ a + 1) (terms : List ClockErrorTerm) :
    (∀ x > (0 : ℝ), Summable (fun j : ℕ =>
        clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * x))) ∧
      Tendsto (fun x : ℝ => ∑' j : ℕ,
        clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * x)) (𝓝[>] 0) (𝓝 0) := by
  induction terms with
  | nil =>
    simp [clockAdmissibleError]
  | cons t ts ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hcons : ∀ n : ℕ, ∀ y : ℝ, clockAdmissibleError (t :: ts) n y =
        t.coefficient * (n : ℝ) ^ (t.power : ℝ) * (t.base : ℝ) ^ n * y ^ (t.exponent : ℝ)
          + clockAdmissibleError ts n y := by
      intro n y; simp [clockAdmissibleError]
    have hb : (1 : ℝ) ≤ (t.base : ℝ) := t.base.2
    have he : (0 : ℝ) < (t.exponent : ℝ) := t.exponent.2
    have hu := summable_u m K a ha hm1 hm2 (t.power : ℝ) t.power.2 (t.base : ℝ) hb
      (t.exponent : ℝ) he
    have hu' := hu.mul_left t.coefficient
    have hterm : ∀ x : ℝ, 0 < x → ∀ j : ℕ,
        t.coefficient * (m j : ℝ) ^ (t.power : ℝ) * (t.base : ℝ) ^ (m j) *
          ((2 : ℝ) ^ (-(j : ℝ)) * x) ^ (t.exponent : ℝ) =
        x ^ (t.exponent : ℝ) * (t.coefficient * ((m j : ℝ) ^ (t.power : ℝ) *
          (t.base : ℝ) ^ (m j) * ((2 : ℝ) ^ (-(j : ℝ))) ^ (t.exponent : ℝ))) := by
      intro x hx j
      rw [Real.mul_rpow (by positivity) hx.le]; ring
    have hs : ∀ x > (0 : ℝ), Summable (fun j : ℕ => t.coefficient * (m j : ℝ) ^ (t.power : ℝ) *
        (t.base : ℝ) ^ (m j) * ((2 : ℝ) ^ (-(j : ℝ)) * x) ^ (t.exponent : ℝ)) := by
      intro x hx
      simp_rw [hterm x hx]
      exact hu'.mul_left _
    have htsum : ∀ x > (0 : ℝ), ∑' j : ℕ, t.coefficient * (m j : ℝ) ^ (t.power : ℝ) *
        (t.base : ℝ) ^ (m j) * ((2 : ℝ) ^ (-(j : ℝ)) * x) ^ (t.exponent : ℝ) =
        x ^ (t.exponent : ℝ) * ∑' j : ℕ, t.coefficient * ((m j : ℝ) ^ (t.power : ℝ) *
          (t.base : ℝ) ^ (m j) * ((2 : ℝ) ^ (-(j : ℝ))) ^ (t.exponent : ℝ)) := by
      intro x hx
      simp_rw [hterm x hx]
      exact tsum_mul_left
    refine ⟨fun x hx => ?_, ?_⟩
    · simp_rw [hcons]
      exact (hs x hx).add (ih1 x hx)
    · have hlim : Tendsto (fun x : ℝ => x ^ (t.exponent : ℝ) *
          ∑' j : ℕ, t.coefficient * ((m j : ℝ) ^ (t.power : ℝ) *
            (t.base : ℝ) ^ (m j) * ((2 : ℝ) ^ (-(j : ℝ))) ^ (t.exponent : ℝ)))
          (𝓝[>] 0) (𝓝 0) := by
        have h0 : ContinuousAt (fun x : ℝ => x ^ (t.exponent : ℝ)) 0 :=
          Real.continuousAt_rpow_const _ _ (Or.inr he.le)
        have h1 := (h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const
          (∑' j : ℕ, t.coefficient * ((m j : ℝ) ^ (t.power : ℝ) *
            (t.base : ℝ) ^ (m j) * ((2 : ℝ) ^ (-(j : ℝ))) ^ (t.exponent : ℝ)))
        simpa [Real.zero_rpow he.ne'] using h1
      have hsum := hlim.add ih2
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : (0 : ℝ) < x := hx
      simp_rw [hcons]
      rw [(hs x hx').tsum_add (ih1 x hx'), htsum x hx']

private lemma sum_bound (m : ℕ → ℕ) (K : ℕ) (hK : 1 ≤ K) (a : ℝ) (ha0 : 0 < a)
    (hmK : ∀ j : ℕ, (K : ℝ) * ((j : ℝ) + 1) ^ a ≤ (m j : ℝ)) (s : ℝ) (hs : 1 < a * s) :
    Summable (fun j => (m j : ℝ) ^ (-s)) ∧
      ∑' j, (m j : ℝ) ^ (-s) ≤
        (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(a * s))) * (K : ℝ) ^ (-s) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hs0 : 0 < s := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  have hsum : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(a * s))) := by
    have := (Real.summable_nat_rpow (p := -(a * s))).2 (by linarith)
    have h2 := (summable_nat_add_iff 1).2 this
    simpa using h2
  have hb : ∀ j : ℕ, (m j : ℝ) ^ (-s) ≤ ((j : ℝ) + 1) ^ (-(a * s)) * (K : ℝ) ^ (-s) := by
    intro j
    have hp : (0 : ℝ) < ((j : ℝ) + 1) ^ a := by positivity
    calc (m j : ℝ) ^ (-s) ≤ ((K : ℝ) * ((j : ℝ) + 1) ^ a) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (hmK j) (by linarith)
      _ = ((j : ℝ) + 1) ^ (-(a * s)) * (K : ℝ) ^ (-s) := by
          rw [Real.mul_rpow hKpos.le hp.le, ← Real.rpow_mul (by positivity), mul_comm,
            show a * -s = -(a * s) by ring]
  have hsm : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(a * s)) * (K : ℝ) ^ (-s)) :=
    hsum.mul_right _
  have hnn : ∀ j, 0 ≤ (m j : ℝ) ^ (-s) := fun j => by positivity
  refine ⟨Summable.of_nonneg_of_le hnn hb hsm, ?_⟩
  calc ∑' j, (m j : ℝ) ^ (-s) ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(a * s)) * (K : ℝ) ^ (-s) :=
        Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le hnn hb hsm) hsm
    _ = _ := tsum_mul_right

end Auxiliary734

/-- Use the natural ceiling for the integer order. The two power series and each admissible-error
series are asserted summable. The limit is from positive scales with the base order and the error
list fixed. -/
theorem clock_sublinear_filter_order_summability
    (a : ℝ) (ha : 2 / 3 < a) (ha₁ : a < 1) :
    ∃ C_a > (0 : ℝ), ∀ mBase : ℕ, 1 ≤ mBase →
      let m (j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
      (⨆ j, (m j : ℝ)⁻¹) ≤ (mBase : ℝ)⁻¹ ∧
      Summable (fun j => (m j : ℝ) ^ (-3 / 2 : ℝ)) ∧
      (∑' j, (m j : ℝ) ^ (-3 / 2 : ℝ)) ≤ C_a * (mBase : ℝ) ^ (-3 / 2 : ℝ) ∧
      Summable (fun j => (m j : ℝ) ^ (-2 : ℝ)) ∧
      (∑' j, (m j : ℝ) ^ (-2 : ℝ)) ≤ C_a * (mBase : ℝ) ^ (-2 : ℝ) ∧
      ∀ terms : List ClockErrorTerm,
        (∀ x > (0 : ℝ), Summable (fun j : ℕ =>
          clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * x))) ∧
        Tendsto (fun x : ℝ => ∑' j : ℕ,
          clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * x)) (𝓝[>] 0) (𝓝 0) := by
  have ha0 : 0 < a := by linarith
  refine ⟨1 + (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(a * (3 / 2 : ℝ)))) +
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(a * 2))), ?_, ?_⟩
  · have h1 : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(a * (3 / 2 : ℝ))) :=
      tsum_nonneg fun j => by positivity
    have h2 : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(a * 2)) :=
      tsum_nonneg fun j => by positivity
    linarith
  intro mBase hmB m
  have hKpos : (0 : ℝ) < mBase := by exact_mod_cast hmB
  have hge : ∀ j : ℕ, (mBase : ℝ) * ((j : ℝ) + 1) ^ a ≤ (m j : ℝ) := fun j =>
    Nat.le_ceil _
  have hone : ∀ j : ℕ, (1 : ℝ) ≤ ((j : ℝ) + 1) ^ a := fun j =>
    Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) ha0.le
  have hm1 : ∀ j, 1 ≤ m j := by
    intro j
    have : (1 : ℝ) ≤ (m j : ℝ) := by
      have h1 : (1 : ℝ) ≤ mBase := by exact_mod_cast hmB
      nlinarith [hge j, hone j]
    exact_mod_cast this
  have hm2 : ∀ j, (m j : ℝ) ≤ (mBase : ℝ) * ((j : ℝ) + 1) ^ a + 1 := fun j =>
    (Nat.ceil_lt_add_one (by positivity)).le
  have hb1 := Auxiliary734.sum_bound m mBase hmB a ha0 hge (3 / 2) (by linarith)
  have hb2 := Auxiliary734.sum_bound m mBase hmB a ha0 hge 2 (by linarith)
  have e1 : (-(3 / 2 : ℝ)) = -3 / 2 := by ring
  rw [e1] at hb1
  refine ⟨?_, hb1.1, ?_, hb2.1, ?_, fun terms => Auxiliary734.list_part m mBase a ha₁ hm1 hm2 terms⟩
  · refine ciSup_le fun j => ?_
    apply inv_anti₀ hKpos
    nlinarith [hge j, hone j]
  · refine hb1.2.trans ?_
    have h2 : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(a * 2)) :=
      tsum_nonneg fun j => by positivity
    have : 0 ≤ (mBase : ℝ) ^ (-3 / 2 : ℝ) := by positivity
    have e2 : (-(a * (3 / 2 : ℝ))) = -(a * (3 / 2 : ℝ)) := rfl
    nlinarith
  · refine hb2.2.trans ?_
    have h1 : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(a * (3 / 2 : ℝ))) :=
      tsum_nonneg fun j => by positivity
    have : 0 ≤ (mBase : ℝ) ^ (-2 : ℝ) := by positivity
    nlinarith

end Z6
