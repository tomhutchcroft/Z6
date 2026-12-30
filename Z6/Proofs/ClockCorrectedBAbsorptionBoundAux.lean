module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Model.CriticalFinite
import Z6.Proofs.CriticalDistanceIntegralInLogTime

/-! Auxiliary lemmas for the conditional form of `clock_corrected_B_absorption_bound`. -/

public section

open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped BigOperators ComplexConjugate

namespace Z6

namespace ClockCorrectedBAbsorptionBound

theorem fixedRank_mono {Cboundary : ℝ} {rankMax R : ℕ} {ν γ c : ℝ} {order : ℕ} {C : ℝ} {L : ℕ}
    (h : EntryFixedRank Cboundary rankMax ν γ c order C L) (hR : R ≤ rankMax) :
    EntryFixedRank Cboundary R ν γ c order C L := by
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  refine ⟨h1, h2, h3, h4, fun β hβ hs1 hs2 => ?_⟩
  obtain ⟨a, b, d⟩ := h β hβ hs1 hs2
  refine ⟨?_, ?_, ?_⟩
  · intro k _ hk1 hk2
    exact a k hk1 (hk2.trans hR)
  · refine ⟨b.1, fun r _ hr1 hr2 => b.2 r hr1 (hr2.trans hR)⟩
  · intro n _ hn
    exact d n (hn.trans hR)

theorem filter_sup {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    {mBase : ℕ} (hmBase : 1 ≤ mBase) :
    (⨆ j : ℕ, C / (⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊ : ℝ)) = C / (mBase : ℝ) := by
  have hpos : (0 : ℝ) < mBase := by exact_mod_cast (show 0 < mBase by omega)
  have hle (j : ℕ) : C / (⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊ : ℝ) ≤ C / (mBase : ℝ) := by
    apply div_le_div_of_nonneg_left hC hpos
    calc
      (mBase : ℝ) = (mBase : ℝ) * 1 := (mul_one _).symm
      _ ≤ (mBase : ℝ) * ((j : ℝ) + 1) ^ a := by
        exact mul_le_mul_of_nonneg_left
          (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg j)) ha) hpos.le
      _ ≤ _ := Nat.le_ceil _
  refine le_antisymm (ciSup_le hle) ?_
  have hzero := le_ciSup (f := fun j : ℕ => C / (⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊ : ℝ))
    ⟨_, Set.forall_mem_range.mpr hle⟩ 0
  simpa using hzero

theorem weighted_eq_interval {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hst : s ≤ t) (f : ℝ≥0 → ℝ) :
    F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) f =
      ∫ x in (s : ℝ)..(t : ℝ), flowLambda L x * (flowG L x * chiReal L x) * f x.toNNReal := by
  have hfin := (criticalIntensity_lt_top L hL).ne
  have hmono := (Auxiliary745.flowTime_strictMonoOn hL).1
  have hs' := Auxiliary745.coe_mem hL hs
  have ht' := Auxiliary745.coe_mem hL ht
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have htime := hmono.monotoneOn hs' ht' hst'
  have hset : {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L ∧
      flowTime L x ∈ Set.Ioc (flowTime L s) (flowTime L t)} = Set.Ioc (s : ℝ) (t : ℝ) := by
    ext x
    constructor
    · rintro ⟨hx0, hxc, hx⟩
      have hx' := (Auxiliary745.mem_iff hfin).2 ⟨hx0, hxc⟩
      exact ⟨(hmono.lt_iff_lt hs' hx').1 hx.1, (hmono.le_iff_le hx' ht').1 hx.2⟩
    · intro hx
      have hx' : x ∈ Set.Ico 0 (criticalIntensity L).toReal :=
        ⟨hs'.1.trans hx.1.le, hx.2.trans_lt ht'.2⟩
      have hsub := (Auxiliary745.mem_iff hfin).1 hx'
      exact ⟨hsub.1, hsub.2, hmono hs' hx' hx.1, hmono.monotoneOn hx' ht' hx.2⟩
  have hempty : {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L ∧
      flowTime L x ∈ Set.Ioc (flowTime L t) (flowTime L s)} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    exact fun x hx => hx.2.2.1.not_ge (hx.2.2.2.trans htime)
  unfold F18.weightedTimeIntegral
  dsimp only
  rw [hset, hempty, setIntegral_empty, sub_zero, intervalIntegral.integral_of_le hst']
  simp only [mul_right_comm]

theorem window_time {L : ℕ} (hL : 1 ≤ L) {β₀ β βt : ℝ≥0} (h0 : β₀ ≤ β) (h1 : β ≤ βt)
    (hc : (βt : ℝ≥0∞) < criticalIntensity L) :
    flowTime L β₀ ≤ flowTime L β ∧ flowTime L β ≤ flowTime L βt := by
  have hmono := (Auxiliary745.flowTime_strictMonoOn hL).1.monotoneOn
  have hβt := Auxiliary745.coe_mem hL hc
  have hβ : (β : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (ENNReal.coe_le_coe.2 h1) hc
  have hβ0 : (β₀ : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (h0.trans h1)) hc
  exact ⟨hmono (Auxiliary745.coe_mem hL hβ0) (Auxiliary745.coe_mem hL hβ) (NNReal.coe_le_coe.2 h0),
    hmono (Auxiliary745.coe_mem hL hβ) hβt (NNReal.coe_le_coe.2 h1)⟩

theorem block_sum {a b : ℝ} (n : ℕ) (p : ℕ → ℝ) (hp0 : p 0 = a) (hpn : p n = b)
    (hmono : ∀ k < n, p k ≤ p (k + 1)) (hmem : ∀ k ≤ n, p k ∈ Set.Icc a b)
    (Fh Fd : ℝ → ℝ)
    (hFh : IntervalIntegrable Fh volume a b) (hFd : IntervalIntegrable Fd volume a b)
    (ε δ : ℕ → ℝ) (eps : ℝ) (hε : ∀ k < n, ε k ≤ eps)
    (hblock : ∀ k < n, |∫ x in p k..p (k + 1), Fd x| ≤
      ε k * (∫ x in p k..p (k + 1), |Fh x|) + δ k) :
    |∫ x in a..b, Fd x| ≤ eps * (∫ x in a..b, |Fh x|) + ∑ k ∈ Finset.range n, δ k := by
  have hab : a ≤ b := hp0 ▸ hpn ▸ (hmem 0 (Nat.zero_le _)).2
  have hsub (k : ℕ) (hk : k < n) : Set.uIcc (p k) (p (k + 1)) ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le (hmono k hk), Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc (hmem k hk.le).1 (hmem (k + 1) hk).2
  have hFd' (k : ℕ) (hk : k < n) : IntervalIntegrable Fd volume (p k) (p (k + 1)) :=
    hFd.mono_set (hsub k hk)
  have hFh' (k : ℕ) (hk : k < n) : IntervalIntegrable (fun x => |Fh x|) volume (p k) (p (k + 1)) :=
    (hFh.abs).mono_set (hsub k hk)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := Fd) (μ := volume) (a := p)
    (n := n) hFd'
  have hsum2 := intervalIntegral.sum_integral_adjacent_intervals (f := fun x => |Fh x|)
    (μ := volume) (a := p) (n := n) hFh'
  rw [hp0, hpn] at hsum hsum2
  rw [← hsum, ← hsum2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' := Finset.mem_range.1 hk
  refine (hblock k hk').trans ?_
  have hnn : 0 ≤ ∫ x in p k..p (k + 1), |Fh x| :=
    intervalIntegral.integral_nonneg (hmono k hk') fun x _ => abs_nonneg _
  have := mul_le_mul_of_nonneg_right (hε k hk') hnn
  linarith only [this]

theorem ii_congr {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ x ∈ Set.Icc a b, f x = g x) : IntervalIntegrable g volume a b := by
  refine hf.congr ?_
  rw [Set.uIoc_of_le hab]
  exact fun x hx => h x ⟨hx.1.le, hx.2⟩

theorem pos_neg {a b : ℝ} (hab : a ≤ b) (lam Hh G : ℝ → ℝ)
    (hw : ∀ x ∈ Set.Icc a b, 0 ≤ lam x * G x)
    (hF : IntervalIntegrable (fun x => lam x * Hh x * G x) volume a b) :
    IntervalIntegrable (fun x => lam x * max (Hh x) 0 * G x) volume a b ∧
    IntervalIntegrable (fun x => lam x * max (-Hh x) 0 * G x) volume a b ∧
    (∫ x in a..b, lam x * Hh x * G x) =
      (∫ x in a..b, lam x * max (Hh x) 0 * G x) - ∫ x in a..b, lam x * max (-Hh x) 0 * G x ∧
    (∫ x in a..b, |lam x * Hh x * G x|) =
      (∫ x in a..b, lam x * max (Hh x) 0 * G x) + ∫ x in a..b, lam x * max (-Hh x) 0 * G x := by
  have hpos : ∀ x ∈ Set.Icc a b, lam x * max (Hh x) 0 * G x =
      (|lam x * Hh x * G x| + lam x * Hh x * G x) / 2 := by
    intro x hx
    have h0 := hw x hx
    have : lam x * Hh x * G x = Hh x * (lam x * G x) := by ring
    rw [this, abs_mul, abs_of_nonneg h0]
    rcases le_total (Hh x) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have hneg : ∀ x ∈ Set.Icc a b, lam x * max (-Hh x) 0 * G x =
      (|lam x * Hh x * G x| - lam x * Hh x * G x) / 2 := by
    intro x hx
    have h0 := hw x hx
    have : lam x * Hh x * G x = Hh x * (lam x * G x) := by ring
    rw [this, abs_mul, abs_of_nonneg h0]
    rcases le_total (Hh x) 0 with h | h
    · rw [max_eq_left (neg_nonneg.2 h), abs_of_nonpos h]; ring
    · rw [max_eq_right (neg_nonpos.2 h), abs_of_nonneg h]; ring
  have hI1 : IntervalIntegrable (fun x => (|lam x * Hh x * G x| + lam x * Hh x * G x) / 2)
      volume a b := (hF.abs.add hF).div_const 2
  have hI2 : IntervalIntegrable (fun x => (|lam x * Hh x * G x| - lam x * Hh x * G x) / 2)
      volume a b := (hF.abs.sub hF).div_const 2
  have e1 : (∫ x in a..b, lam x * max (Hh x) 0 * G x) =
      ((∫ x in a..b, |lam x * Hh x * G x|) + ∫ x in a..b, lam x * Hh x * G x) / 2 := by
    rw [intervalIntegral.integral_congr (g := fun x => (|lam x * Hh x * G x| +
      lam x * Hh x * G x) / 2) (fun x hx => hpos x (by rwa [Set.uIcc_of_le hab] at hx)),
      intervalIntegral.integral_div, intervalIntegral.integral_add hF.abs hF]
  have e2 : (∫ x in a..b, lam x * max (-Hh x) 0 * G x) =
      ((∫ x in a..b, |lam x * Hh x * G x|) - ∫ x in a..b, lam x * Hh x * G x) / 2 := by
    rw [intervalIntegral.integral_congr (g := fun x => (|lam x * Hh x * G x| -
      lam x * Hh x * G x) / 2) (fun x hx => hneg x (by rwa [Set.uIcc_of_le hab] at hx)),
      intervalIntegral.integral_div, intervalIntegral.integral_sub hF.abs hF]
  refine ⟨(ii_congr hab hI1 fun x hx => (hpos x hx).symm), (ii_congr hab hI2 fun x hx =>
    (hneg x hx).symm), ?_, ?_⟩ <;> linarith only [e1, e2]

theorem ftc_Q {L : ℕ} {a b : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a)
    (hcrit : ∀ x ∈ Set.Icc a b, ENNReal.ofReal x < criticalIntensity L)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < flowG L x * chiReal L x)
    (Q : ℝ → ℝ) (rB : ℝ≥0 → ℝ)
    (hQ : ∀ x ∈ Set.Icc a b, DifferentiableWithinAt ℝ Q (Set.Ici 0) x)
    (htd : ∀ x ∈ Set.Icc a b, timeDeriv L Q x =
      -2 * flowLambda L x * clockDiscrepancyH L x.toNNReal -
        6 * flowLambda L x * clockDiscrepancyD L x.toNNReal + rB x.toNNReal)
    (hFh : IntervalIntegrable (fun x => flowLambda L x * clockDiscrepancyH L x.toNNReal *
      (flowG L x * chiReal L x)) volume a b)
    (hFd : IntervalIntegrable (fun x => flowLambda L x * clockDiscrepancyD L x.toNNReal *
      (flowG L x * chiReal L x)) volume a b)
    (hrho : IntervalIntegrable (fun x => |rB x.toNNReal| * (flowG L x * chiReal L x))
      volume a b) :
    IntervalIntegrable (fun x => rB x.toNNReal * (flowG L x * chiReal L x)) volume a b ∧
    Q b - Q a =
      -2 * (∫ x in a..b, flowLambda L x * clockDiscrepancyH L x.toNNReal *
          (flowG L x * chiReal L x)) -
        6 * (∫ x in a..b, flowLambda L x * clockDiscrepancyD L x.toNNReal *
          (flowG L x * chiReal L x)) +
        ∫ x in a..b, rB x.toNNReal * (flowG L x * chiReal L x) := by
  set Fh : ℝ → ℝ := fun x => flowLambda L x * clockDiscrepancyH L x.toNNReal *
    (flowG L x * chiReal L x) with hFhdef
  set Fd : ℝ → ℝ := fun x => flowLambda L x * clockDiscrepancyD L x.toNNReal *
    (flowG L x * chiReal L x) with hFddef
  set R : ℝ → ℝ := fun x => rB x.toNNReal * (flowG L x * chiReal L x) with hRdef
  set g : ℝ → ℝ := fun x => -2 * Fh x - 6 * Fd x + R x with hg
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt Q (g x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt ha0 hx.1
    have hxI : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx
    have hdiff : DifferentiableAt ℝ Q x := (hQ x hxI).differentiableAt (Ici_mem_nhds hx0)
    have hft : derivWithin (flowTime L) (Set.Ici 0) x = flowG L x * chiReal L x :=
      derivWithin_flowTime hx0.le (hcrit x hxI)
    have hne : flowG L x * chiReal L x ≠ 0 := (hpos x hxI).ne'
    have hdw : derivWithin Q (Set.Ici 0) x = deriv Q x :=
      derivWithin_of_mem_nhds (Ici_mem_nhds hx0)
    have h1 : deriv Q x = timeDeriv L Q x * (flowG L x * chiReal L x) := by
      rw [timeDeriv, hft, hdw, div_mul_cancel₀ _ hne]
    have hg' : g x = deriv Q x := by
      rw [h1, htd x hxI]
      simp only [hg, hFhdef, hFddef, hRdef]
      ring
    rw [hg']
    exact hdiff.hasDerivAt
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), deriv Q x = g x := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    have hb : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b :=
      (Set.countable_singleton b).ae_notMem _
    filter_upwards [hb] with x hxb hx
    exact (hderiv x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩).deriv
  have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioc a b)) :=
    ((measurable_deriv Q).aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr hae
  have hgint : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hbound : IntegrableOn (fun x => 2 * |Fh x| + 6 * |Fd x| +
        |rB x.toNNReal| * (flowG L x * chiReal L x)) (Set.Ioc a b) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
        (((hFh.abs.const_mul 2).add (hFd.abs.const_mul 6)).add hrho)
    refine Integrable.mono' hbound hmeas ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
    have hxI : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
    have hRabs : |R x| = |rB x.toNNReal| * (flowG L x * chiReal L x) := by
      simp only [hRdef]
      rw [abs_mul, abs_of_pos (hpos x hxI)]
    rw [Real.norm_eq_abs, ← hRabs]
    refine abs_le.2 ⟨?_, ?_⟩
    · simp only [hg]
      linarith only [le_abs_self (Fh x), neg_abs_le (Fh x), le_abs_self (Fd x),
        neg_abs_le (Fd x), neg_abs_le (R x), le_abs_self (R x)]
    · simp only [hg]
      linarith only [le_abs_self (Fh x), neg_abs_le (Fh x), le_abs_self (Fd x),
        neg_abs_le (Fd x), neg_abs_le (R x), le_abs_self (R x)]
  have hRint : IntervalIntegrable R volume a b :=
    ii_congr hab ((hgint.add (hFh.const_mul 2)).add (hFd.const_mul 6)) fun x _ => by
      simp only [hg]; ring
  have hcont : ContinuousOn Q (Set.Icc a b) := fun x hx =>
    ((hQ x hx).continuousWithinAt).mono fun y hy => ha0.trans hy.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont
    (fun x hx => (hderiv x hx).hasDerivWithinAt) hgint
  refine ⟨hRint, ?_⟩
  rw [← hftc]
  simp only [hg]
  rw [intervalIntegral.integral_add ((hFh.const_mul (-2)).sub (hFd.const_mul 6)) hRint,
    intervalIntegral.integral_sub (hFh.const_mul (-2)) (hFd.const_mul 6),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem weighted_eq_interval' {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hst : s ≤ t) (f : ℝ≥0 → ℝ) :
    F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) f =
      ∫ x in (s : ℝ)..(t : ℝ), flowLambda L x * f x.toNNReal * (flowG L x * chiReal L x) := by
  rw [weighted_eq_interval hL hs ht hst f]
  exact intervalIntegral.integral_congr fun x _ => by ring

theorem assemble {L : ℕ} (hL : 1 ≤ L) {β₀ βt : ℝ≥0} (hβ : β₀ ≤ βt)
    (hcr : (βt : ℝ≥0∞) < criticalIntensity L) (Q : ℝ → ℝ) (rB : ℝ≥0 → ℝ)
    (hwin : ∀ β : ℝ≥0, β₀ ≤ β → β ≤ βt →
      0 < flowLambda L β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
      DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
      timeDeriv L Q β = -2 * flowLambda L β * clockDiscrepancyH L β -
        6 * flowLambda L β * clockDiscrepancyD L β + rB β)
    (hrho : IntervalIntegrable (fun x : ℝ => |rB x.toNNReal| * (flowG L x * chiReal L x))
      volume β₀ βt)
    (n : ℕ) (b : Fin (n + 1) → ℝ≥0) (hb0 : b 0 = β₀) (hbl : b (Fin.last n) = βt)
    (hbm : Monotone b) (Ch C eps : ℝ) (m : ℕ → ℕ) (error : ℕ → ℝ)
    (hCh0 : 0 ≤ Ch) (hCh : Ch ≤ C)
    (hε : ∀ j, Ch / (m j : ℝ) ≤ eps)
    (hhal : ∀ i : Fin n,
      IntervalIntegrable (fun x : ℝ => flowLambda L x * clockDiscrepancyH L x.toNNReal *
        (flowG L x * chiReal L x)) volume (b i.castSucc) (b i.succ) ∧
      IntervalIntegrable (fun x : ℝ => flowLambda L x * clockDiscrepancyD L x.toNNReal *
        (flowG L x * chiReal L x)) volume (b i.castSucc) (b i.succ) ∧
      |clockIntegralD L (flowTime L (b i.castSucc)) (flowTime L (b i.succ))| ≤
        Ch / (m i.val : ℝ) * |clockIntegralH L (flowTime L (b i.castSucc))
          (flowTime L (b i.succ))| +
        (Ch * (Real.log 2 / 10) * (m i.val : ℝ) ^ (-3 / 2 : ℝ) + error i.val)) :
    IntervalIntegrable (fun x : ℝ => flowLambda L x * max (clockDiscrepancyH L x.toNNReal) 0 *
      (flowG L x * chiReal L x)) volume β₀ βt ∧
    IntervalIntegrable (fun x : ℝ => flowLambda L x * max (-clockDiscrepancyH L x.toNNReal) 0 *
      (flowG L x * chiReal L x)) volume β₀ βt ∧
    0 ≤ (∫ x in (β₀ : ℝ)..(βt : ℝ), flowLambda L x * max (clockDiscrepancyH L x.toNNReal) 0 *
      (flowG L x * chiReal L x)) ∧
    0 ≤ (∫ x in (β₀ : ℝ)..(βt : ℝ), flowLambda L x * max (-clockDiscrepancyH L x.toNNReal) 0 *
      (flowG L x * chiReal L x)) ∧
    Q βt - Q β₀ ≤
      -(2 - 6 * eps) * (∫ x in (β₀ : ℝ)..(βt : ℝ), flowLambda L x *
        max (clockDiscrepancyH L x.toNNReal) 0 * (flowG L x * chiReal L x)) +
      (2 + 6 * eps) * (∫ x in (β₀ : ℝ)..(βt : ℝ), flowLambda L x *
        max (-clockDiscrepancyH L x.toNNReal) 0 * (flowG L x * chiReal L x)) +
      6 * (∑ k ∈ Finset.range n,
        (C * (Real.log 2 / 10) * (m k : ℝ) ^ (-3 / 2 : ℝ) + error k)) +
      ∫ x in (β₀ : ℝ)..(βt : ℝ), |rB x.toNNReal| * (flowG L x * chiReal L x) := by
  have hβR : (β₀ : ℝ) ≤ βt := NNReal.coe_le_coe.2 hβ
  have hxw : ∀ x ∈ Set.Icc (β₀ : ℝ) βt, β₀ ≤ x.toNNReal ∧ x.toNNReal ≤ βt ∧
      ((x.toNNReal : ℝ≥0) : ℝ) = x := by
    intro x hx
    have hx0 : 0 ≤ x := (NNReal.coe_nonneg β₀).trans hx.1
    refine ⟨?_, ?_, Real.coe_toNNReal x hx0⟩
    · simpa using Real.toNNReal_le_toNNReal hx.1
    · simpa using Real.toNNReal_le_toNNReal hx.2
  have hcrit : ∀ x ∈ Set.Icc (β₀ : ℝ) βt, ENNReal.ofReal x < criticalIntensity L := by
    intro x hx
    have hx0 : 0 ≤ x := (NNReal.coe_nonneg β₀).trans hx.1
    refine lt_of_le_of_lt ?_ hcr
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hx.2
  have hwx : ∀ x ∈ Set.Icc (β₀ : ℝ) βt, 0 < flowLambda L x ∧ 0 < flowG L x ∧ 0 < chiReal L x ∧
      DifferentiableWithinAt ℝ Q (Set.Ici 0) x ∧
      timeDeriv L Q x = -2 * flowLambda L x * clockDiscrepancyH L x.toNNReal -
        6 * flowLambda L x * clockDiscrepancyD L x.toNNReal + rB x.toNNReal := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hxw x hx
    have := hwin x.toNNReal h1 h2
    rwa [h3] at this
  have hGχ : ∀ x ∈ Set.Icc (β₀ : ℝ) βt, 0 < flowG L x * chiReal L x := fun x hx =>
    mul_pos (hwx x hx).2.1 (hwx x hx).2.2.1
  have hw0 : ∀ x ∈ Set.Icc (β₀ : ℝ) βt, 0 ≤ flowLambda L x * (flowG L x * chiReal L x) :=
    fun x hx => (mul_pos (hwx x hx).1 (hGχ x hx)).le
  -- the partition as a sequence of reals
  let p : ℕ → ℝ := fun k => ((b ⟨min k n, by omega⟩ : ℝ≥0) : ℝ)
  have hp : ∀ k (hk : k < n + 1), p k = ((b ⟨k, hk⟩ : ℝ≥0) : ℝ) := by
    intro k hk
    simp only [p, Nat.min_eq_left (Nat.lt_succ_iff.1 hk)]
  have hp0 : p 0 = β₀ := by
    rw [hp 0 (Nat.succ_pos n)]
    exact congrArg _ (by rw [← hb0]; rfl)
  have hpn : p n = βt := by
    rw [hp n (Nat.lt_succ_self n)]
    exact congrArg _ (by rw [← hbl]; rfl)
  have hpmono : ∀ k < n, p k ≤ p (k + 1) := by
    intro k hk
    rw [hp k (by omega), hp (k + 1) (by omega)]
    exact NNReal.coe_le_coe.2 (hbm (Fin.mk_le_mk.2 (Nat.le_succ k)))
  have hpmem : ∀ k ≤ n, p k ∈ Set.Icc (β₀ : ℝ) βt := by
    intro k hk
    rw [hp k (by omega)]
    refine ⟨NNReal.coe_le_coe.2 ?_, NNReal.coe_le_coe.2 ?_⟩
    · rw [← hb0]; exact hbm (Fin.mk_le_mk.2 (Nat.zero_le k))
    · rw [← hbl]; exact hbm (Fin.mk_le_mk.2 hk)
  have hpb : ∀ k (hk : k < n), p k = ((b (Fin.castSucc ⟨k, hk⟩) : ℝ≥0) : ℝ) ∧
      p (k + 1) = ((b (Fin.succ ⟨k, hk⟩) : ℝ≥0) : ℝ) := by
    intro k hk
    exact ⟨hp k (by omega), hp (k + 1) (by omega)⟩
  have hFh : IntervalIntegrable (fun x : ℝ => flowLambda L x * clockDiscrepancyH L x.toNNReal *
      (flowG L x * chiReal L x)) volume β₀ βt := by
    have := IntervalIntegrable.trans_iterate (f := fun x : ℝ => flowLambda L x *
      clockDiscrepancyH L x.toNNReal * (flowG L x * chiReal L x)) (μ := volume) (a := p) (n := n)
      (fun k hk => by rw [(hpb k hk).1, (hpb k hk).2]; exact (hhal ⟨k, hk⟩).1)
    rwa [hp0, hpn] at this
  have hFd : IntervalIntegrable (fun x : ℝ => flowLambda L x * clockDiscrepancyD L x.toNNReal *
      (flowG L x * chiReal L x)) volume β₀ βt := by
    have := IntervalIntegrable.trans_iterate (f := fun x : ℝ => flowLambda L x *
      clockDiscrepancyD L x.toNNReal * (flowG L x * chiReal L x)) (μ := volume) (a := p) (n := n)
      (fun k hk => by rw [(hpb k hk).1, (hpb k hk).2]; exact (hhal ⟨k, hk⟩).2.1)
    rwa [hp0, hpn] at this
  obtain ⟨hI1, hI2, hE1, hE2⟩ := pos_neg hβR (flowLambda L) (fun x => clockDiscrepancyH L x.toNNReal)
    (fun x => flowG L x * chiReal L x) hw0 hFh
  obtain ⟨hRint, hQeq⟩ := ftc_Q hβR (NNReal.coe_nonneg _) hcrit hGχ Q rB
    (fun x hx => (hwx x hx).2.2.2.1) (fun x hx => (hwx x hx).2.2.2.2) hFh hFd hrho
  have hblock : ∀ k < n, |∫ x in p k..p (k + 1), flowLambda L x * clockDiscrepancyD L x.toNNReal *
      (flowG L x * chiReal L x)| ≤ Ch / (m k : ℝ) *
        (∫ x in p k..p (k + 1), |flowLambda L x * clockDiscrepancyH L x.toNNReal *
          (flowG L x * chiReal L x)|) +
      (C * (Real.log 2 / 10) * (m k : ℝ) ^ (-3 / 2 : ℝ) + error k) := by
    intro k hk
    obtain ⟨_, _, hb⟩ := hhal ⟨k, hk⟩
    have hs : ((b (Fin.castSucc ⟨k, hk⟩) : ℝ≥0) : ℝ≥0∞) < criticalIntensity L :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 ((hbm (Fin.castSucc_le_succ _)).trans
        (hbl ▸ hbm (Fin.le_last _)))) hcr
    have ht : ((b (Fin.succ ⟨k, hk⟩) : ℝ≥0) : ℝ≥0∞) < criticalIntensity L :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hbl ▸ hbm (Fin.le_last _))) hcr
    have hst : b (Fin.castSucc ⟨k, hk⟩) ≤ b (Fin.succ ⟨k, hk⟩) := hbm (Fin.castSucc_le_succ _)
    unfold clockIntegralD clockIntegralH at hb
    rw [weighted_eq_interval' hL hs ht hst, weighted_eq_interval' hL hs ht hst] at hb
    rw [(hpb k hk).1, (hpb k hk).2]
    have hle : (b (Fin.castSucc ⟨k, hk⟩) : ℝ) ≤ (b (Fin.succ ⟨k, hk⟩) : ℝ) :=
      NNReal.coe_le_coe.2 hst
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun x : ℝ => flowLambda L x *
      clockDiscrepancyH L x.toNNReal * (flowG L x * chiReal L x)) hle
    have h2 : Ch / (m k : ℝ) * |∫ x in (b (Fin.castSucc ⟨k, hk⟩) : ℝ)..(b (Fin.succ ⟨k, hk⟩) : ℝ),
        flowLambda L x * clockDiscrepancyH L x.toNNReal * (flowG L x * chiReal L x)| ≤
        Ch / (m k : ℝ) * ∫ x in (b (Fin.castSucc ⟨k, hk⟩) : ℝ)..(b (Fin.succ ⟨k, hk⟩) : ℝ),
        |flowLambda L x * clockDiscrepancyH L x.toNNReal * (flowG L x * chiReal L x)| :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg hCh0 (Nat.cast_nonneg _))
    have h3 : Ch * (Real.log 2 / 10) * (m k : ℝ) ^ (-3 / 2 : ℝ) ≤
        C * (Real.log 2 / 10) * (m k : ℝ) ^ (-3 / 2 : ℝ) := by
      have hl : 0 ≤ Real.log 2 / 10 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCh hl)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith only [hb, h2, h3]
  have hsum := block_sum n p hp0 hpn hpmono hpmem
    (fun x => flowLambda L x * clockDiscrepancyH L x.toNNReal * (flowG L x * chiReal L x))
    (fun x => flowLambda L x * clockDiscrepancyD L x.toNNReal * (flowG L x * chiReal L x))
    hFh hFd (fun k => Ch / (m k : ℝ))
    (fun k => C * (Real.log 2 / 10) * (m k : ℝ) ^ (-3 / 2 : ℝ) + error k) eps
    (fun k _ => hε k) hblock
  have hRle : (∫ x in (β₀ : ℝ)..(βt : ℝ), rB x.toNNReal * (flowG L x * chiReal L x)) ≤
      ∫ x in (β₀ : ℝ)..(βt : ℝ), |rB x.toNNReal| * (flowG L x * chiReal L x) :=
    intervalIntegral.integral_mono_on hβR hRint hrho fun x hx =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (hGχ x hx).le
  refine ⟨hI1, hI2, ?_, ?_, ?_⟩
  · exact intervalIntegral.integral_nonneg hβR fun x hx => mul_nonneg
      (mul_nonneg (hwx x hx).1.le (le_max_right _ _)) (hGχ x hx).le
  · exact intervalIntegral.integral_nonneg hβR fun x hx => mul_nonneg
      (mul_nonneg (hwx x hx).1.le (le_max_right _ _)) (hGχ x hx).le
  · beta_reduce at hsum hE1 hE2 hQeq
    have hneg := neg_abs_le (∫ x in (β₀ : ℝ)..(βt : ℝ), flowLambda L x *
      clockDiscrepancyD L x.toNNReal * (flowG L x * chiReal L x))
    rw [hE2] at hsum
    linarith only [hsum, hE1, hQeq, hRle, hneg]

theorem filter_le {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) {mBase : ℕ} (hmBase : 1 ≤ mBase) (j : ℕ) :
    C / (⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊ : ℝ) ≤ C / (mBase : ℝ) := by
  have hpos : (0 : ℝ) < mBase := by exact_mod_cast (show 0 < mBase by omega)
  apply div_le_div_of_nonneg_left hC hpos
  calc
    (mBase : ℝ) = (mBase : ℝ) * 1 := (mul_one _).symm
    _ ≤ (mBase : ℝ) * ((j : ℝ) + 1) ^ a := by
      exact mul_le_mul_of_nonneg_left
        (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg j)) ha) hpos.le
    _ ≤ _ := Nat.le_ceil _

theorem err_nonneg {terms : List ClockErrorTerm} (hcoef : ∀ e ∈ terms, 0 ≤ e.coefficient)
    (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ clockAdmissibleError terms m x := by
  unfold clockAdmissibleError
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  have hb : 0 ≤ (e.base : ℝ) := zero_le_one.trans e.base.2
  have := hcoef e he
  positivity

end ClockCorrectedBAbsorptionBound

end Z6

end
