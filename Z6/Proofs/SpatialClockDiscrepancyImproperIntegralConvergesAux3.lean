module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux
public import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-!
# Spatial clock discrepancy improper integral: assembly at a fixed range (auxiliary)

At a fixed range the halving partition, the block bound and the stopped window facts give
integrability and the Cauchy estimate for the tail of the weighted time integral.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary774

theorem errorSum_nonneg (terms : List ClockErrorTerm) (hnn : ∀ e ∈ terms, 0 ≤ e.coefficient)
    (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ clockAdmissibleError terms m x := by
  unfold clockAdmissibleError
  apply List.sum_nonneg
  intro y hy
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  have h1 : (0 : ℝ) < (e.base : ℝ) := lt_of_lt_of_le one_pos e.base.2
  have := hnn e he
  positivity

theorem errorSum_mono (terms : List ClockErrorTerm) (hnn : ∀ e ∈ terms, 0 ≤ e.coefficient)
    (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    clockAdmissibleError terms m x ≤ clockAdmissibleError terms m y := by
  unfold clockAdmissibleError
  apply List.sum_le_sum
  intro e he
  have h1 : (0 : ℝ) < (e.base : ℝ) := lt_of_lt_of_le one_pos e.base.2
  have h2 := hnn e he
  have h3 : x ^ (e.exponent : ℝ) ≤ y ^ (e.exponent : ℝ) :=
    Real.rpow_le_rpow hx hxy (le_of_lt e.exponent.2)
  have h4 : 0 ≤ e.coefficient * (m : ℝ) ^ (e.power : ℝ) * (e.base : ℝ) ^ m := by positivity
  nlinarith

/-- The facts at one fixed range that the assembly consumes: the stopped window, the halving
partition and the admissible block bound, each at every finite end time. -/
structure Ctx (L : ℕ) (terms : List ClockErrorTerm) (C : ℝ) (m₀ : ℕ) (mseq : ℕ → ℕ) : Prop where
  hL : 1 ≤ L
  hC : 0 < C
  hnn : ∀ e ∈ terms, 0 ≤ e.coefficient
  hm : ∀ k, m₀ ≤ mseq k
  hsum2 : Summable (fun k => ((mseq k : ℕ) : ℝ) ^ (-2 : ℝ))
  hsumE : ∀ x : ℝ, 0 < x →
    Summable (fun k : ℕ => clockAdmissibleError terms (mseq k) ((2 : ℝ) ^ (-(k : ℝ)) * x))
  hwin : ∀ T : ℝ, entryS0 L ≤ T → ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < criticalIntensity L →
    entryS0 L ≤ flowTime L x → flowTime L x ≤ T →
      0 < flowLambda L x ∧ 10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x
  hpart : ∀ T : ℝ, entryS0 L ≤ T → ∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
    flowTime L β₀ = entryS0 L → flowTime L βt ≤ T →
    let lamStar := flowLambda L β₀
    0 < lamStar ∧
    ∃ n : ℕ, ∃ b : Fin (n + 1) → ℝ≥0,
      b 0 = β₀ ∧ b (Fin.last n) = βt ∧ StrictMono b ∧
      ∀ i : Fin n,
        let s := b i.castSucc
        let t := b i.succ
        let level := (2 : ℝ) ^ (- (i.val : ℝ)) * lamStar
        flowLambda L s = level ∧ level / 2 ≤ flowLambda L t ∧
        (i.val + 1 < n → flowLambda L t = level / 2) ∧
        IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
          volume (s : ℝ) (t : ℝ) ∧
        F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun _ => 1) ≤
          Real.log 2 / 10
  hblk : ∀ T : ℝ, entryS0 L ≤ T → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
    F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt) (fun _ => 1) ≤ Real.log 2 / 10 →
    IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
      volume (βs : ℝ) (βt : ℝ) ∧
    IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b) *
      spatialClockDiscrepancy L b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
    ∀ m ≥ m₀,
      |F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt) (spatialClockDiscrepancy L)| ≤
        C * F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt) (fun _ => 1) *
          (m : ℝ) ^ (-(2 : ℤ)) + clockAdmissibleError terms m (flowLambda L βs)

theorem datum {L : ℕ} {terms : List ClockErrorTerm} {C : ℝ} {m₀ : ℕ} {mseq : ℕ → ℕ}
    (H : Ctx L terms C m₀ mseq) {β₀ y : ℝ≥0} (hle : β₀ ≤ y)
    (hy : (y : ℝ≥0∞) < criticalIntensity L) (hs0 : flowTime L β₀ = entryS0 L)
    (u : ℕ → ℝ) (hu : ∀ k, u k = C * (Real.log 2 / 10) * ((mseq k : ℝ) ^ (-(2 : ℤ))) +
        clockAdmissibleError terms (mseq k) ((2 : ℝ) ^ (-(k : ℝ)) * flowLambda L β₀)) :
    ∃ (n : ℕ) (a : ℕ → ℝ), a 0 = β₀ ∧ a n = y ∧ (∀ k < n, a k ≤ a (k + 1)) ∧
      (∀ k < n, flowLambda L (a k) = (2 : ℝ) ^ (-(k : ℝ)) * flowLambda L β₀ ∧
        (2 : ℝ) ^ (-(k : ℝ)) * flowLambda L β₀ / 2 ≤ flowLambda L (a (k + 1))) ∧
      (∀ k < n, IntervalIntegrable (fun v : ℝ => flowLambda L v * spatialClockDiscrepancy L v.toNNReal *
        (flowG L v * chiReal L v)) volume (a k) (a (k + 1))) ∧
      (∀ k < n, ∀ x ∈ Icc (a k) (a (k + 1)),
        |∫ v in x..a (k + 1), flowLambda L v * spatialClockDiscrepancy L v.toNNReal *
          (flowG L v * chiReal L v)| ≤ u k) ∧
      AntitoneOn (flowLambda L) (Icc (β₀ : ℝ) y) ∧
      1 / flowLambda L β₀ + 10 * (flowTime L y - entryS0 L) ≤ 1 / flowLambda L y := by
  have hL := H.hL
  have hyR : ENNReal.ofReal (y : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hcrit : ∀ z : ℝ≥0, z ≤ y → (z : ℝ≥0∞) < criticalIntensity L := fun z hz =>
    lt_of_le_of_lt (by exact_mod_cast hz) hy
  have hle' : (β₀ : ℝ) ≤ y := by exact_mod_cast hle
  have hft : ∀ z w : ℝ, 0 ≤ z → z ≤ w → ENNReal.ofReal w < criticalIntensity L →
      flowTime L z ≤ flowTime L w := fun z w hz hzw hw => flowTime_le_of_le hL hz hzw hw
  set T : ℝ := flowTime L y + 1 with hT
  have hTs : entryS0 L ≤ T := by
    have := hft β₀ y β₀.2 hle' hyR
    rw [hs0] at this
    linarith
  obtain ⟨hlamStar, n, b, hb0, hbl, hbm, hb⟩ := H.hpart T hTs β₀ y hle hy hs0 (by linarith)
  let a : ℕ → ℝ := fun k => if hk : k ≤ n then ((b ⟨k, by omega⟩ : ℝ≥0) : ℝ) else (y : ℝ)
  have ha0 : a 0 = β₀ := by
    simp only [a, Nat.zero_le n, ↓reduceDIte]
    exact congrArg (fun z : ℝ≥0 => (z : ℝ)) hb0
  have han : a n = y := by
    simp only [a, le_refl, ↓reduceDIte]
    exact congrArg (fun z : ℝ≥0 => (z : ℝ)) hbl
  have hak : ∀ (k : ℕ) (hk : k < n), a k = (b (Fin.castSucc ⟨k, hk⟩) : ℝ) := by
    intro k hk
    simp only [a, hk.le, ↓reduceDIte]
    rfl
  have hak1 : ∀ (k : ℕ) (hk : k < n), a (k + 1) = (b (Fin.succ ⟨k, hk⟩) : ℝ) := by
    intro k hk
    simp only [a, Nat.succ_le_of_lt hk, ↓reduceDIte]
    rfl
  have hk_data : ∀ (k : ℕ) (hk : k < n), β₀ ≤ b (Fin.castSucc ⟨k, hk⟩) ∧
      b (Fin.castSucc ⟨k, hk⟩) ≤ b (Fin.succ ⟨k, hk⟩) ∧ b (Fin.succ ⟨k, hk⟩) ≤ y := by
    intro k hk
    refine ⟨?_, (hbm (Fin.castSucc_lt_succ (i := ⟨k, hk⟩))).le, ?_⟩
    · rw [← hb0]; exact hbm.monotone (Fin.zero_le _)
    · rw [← hbl]; exact hbm.monotone (Fin.le_last _)
  have hmono : ∀ k < n, a k ≤ a (k + 1) := by
    intro k hk
    rw [hak k hk, hak1 k hk]
    exact_mod_cast (hk_data k hk).2.1
  have hcx : ∀ x : ℝ, x ≤ y → ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx).trans_lt hyR
  have hwin' : ∀ x ∈ Icc (β₀ : ℝ) y, 0 < flowLambda L x ∧
      10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x := by
    intro x hx
    have hx0 : 0 ≤ x := β₀.coe_nonneg.trans hx.1
    refine H.hwin T hTs x hx0 (hcx x hx.2) ?_ ?_
    · rw [← hs0]; exact hft β₀ x β₀.coe_nonneg hx.1 (hcx x hx.2)
    · linarith [hft x y hx0 hx.2 hyR]
  have hLW := lam_window hL β₀.coe_nonneg hle' hyR (fun x hx => (hwin' x hx).1)
    (fun x hx => (hwin' x hx).2)
  have hh : (fun v : ℝ => flowLambda L v * spatialClockDiscrepancy L v.toNNReal *
      (flowG L v * chiReal L v)) = fun v => flowLambda L v * (flowG L v * chiReal L v) *
        spatialClockDiscrepancy L v.toNNReal := by
    funext v; ring
  have hft1 : ∀ z : ℝ≥0, z ≤ y → flowTime L z ≤ flowTime L y := fun z hz =>
    hft z y z.coe_nonneg (by exact_mod_cast hz) hyR
  have hs0le : ∀ z : ℝ≥0, β₀ ≤ z → z ≤ y → entryS0 L ≤ flowTime L z := fun z hz hzy => by
    rw [← hs0]
    exact hft β₀ z β₀.coe_nonneg (by exact_mod_cast hz) (hcx z (by exact_mod_cast hzy))
  have hTy : flowTime L y = T - 1 := by rw [hT]; ring
  refine ⟨n, a, ha0, han, hmono, ?_, ?_, ?_, hLW.1.antitoneOn, ?_⟩
  · intro k hk
    obtain ⟨e1, e2, -, -, -⟩ := hb ⟨k, hk⟩
    rw [hak k hk, hak1 k hk]
    exact ⟨e1, e2⟩
  · intro k hk
    obtain ⟨hsb, hst, hty⟩ := hk_data k hk
    obtain ⟨-, -, -, -, e5⟩ := hb ⟨k, hk⟩
    obtain ⟨-, hint, -⟩ := H.hblk T hTs _ _ hst (hcrit _ hty) (hs0le _ hsb (hst.trans hty))
      (by rw [← hTy]; exact hft1 _ hty) e5
    rw [hak k hk, hak1 k hk, hh]
    exact hint
  · intro k hk x hx
    obtain ⟨hsb, hst, hty⟩ := hk_data k hk
    obtain ⟨e1, -, -, e4, e5⟩ := hb ⟨k, hk⟩
    rw [hak k hk, hak1 k hk] at hx
    rw [hak1 k hk]
    have hx0 : 0 ≤ x := (b (Fin.castSucc ⟨k, hk⟩)).coe_nonneg.trans hx.1
    have hxN : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx0
    have hxt : x.toNNReal ≤ b (Fin.succ ⟨k, hk⟩) := Real.toNNReal_le_iff_le_coe.2 hx.2
    have htc := hcrit _ hty
    have htR : ENNReal.ofReal ((b (Fin.succ ⟨k, hk⟩) : ℝ≥0) : ℝ) < criticalIntensity L := by
      rwa [ENNReal.ofReal_coe_nnreal]
    have hsx : β₀ ≤ x.toNNReal := by
      refine hsb.trans ?_
      rw [Real.le_toNNReal_iff_coe_le hx0]
      exact hx.1
    have hell : F18.weightedTimeIntegral L (flowTime L x.toNNReal) (flowTime L (b (Fin.succ ⟨k, hk⟩)))
        (fun _ => 1) ≤ Real.log 2 / 10 := by
      rw [hxN, wti_one_eq_integral hL hx0 hx.2 htR]
      refine le_trans ?_ e5
      rw [wti_one_eq_integral hL (b (Fin.castSucc ⟨k, hk⟩)).coe_nonneg
        (by exact_mod_cast hst) htR]
      refine intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl ?_ e4
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun v hv => ?_)
      have hvI : v ∈ Icc (β₀ : ℝ) y := ⟨le_trans (by exact_mod_cast hsb) hv.1.le,
        hv.2.trans (by exact_mod_cast hty)⟩
      have hv0 : 0 ≤ v := β₀.coe_nonneg.trans hvI.1
      have hl := (hwin' v hvI).1
      have hG := flowG_pos' hL hv0 (hcx v hvI.2)
      have hχ := chiReal_pos (hcx v hvI.2)
      exact (mul_pos hl (mul_pos hG hχ)).le
    obtain ⟨-, -, hm⟩ := H.hblk T hTs x.toNNReal _ hxt htc (hs0le _ hsx (hxt.trans hty))
      (by rw [← hTy]; exact hft1 _ hty) hell
    have h1 := hm (mseq k) (H.hm k)
    rw [hxN, wti_eq_integral hL (spatialClockDiscrepancy L) hx0 hx.2 htR] at h1
    have hsI : ((b (Fin.castSucc ⟨k, hk⟩) : ℝ≥0) : ℝ) ∈ Icc (β₀ : ℝ) y :=
      ⟨by exact_mod_cast hsb, by exact_mod_cast hst.trans hty⟩
    have hxI : x ∈ Icc (β₀ : ℝ) y :=
      ⟨(by exact_mod_cast hsb : (β₀ : ℝ) ≤ _).trans hx.1,
        hx.2.trans (by exact_mod_cast hty)⟩
    have hlx : flowLambda L x ≤ (2 : ℝ) ^ (-(k : ℝ)) * flowLambda L β₀ := by
      rw [← e1]; exact hLW.1.antitoneOn hsI hxI hx.1
    have hE := errorSum_mono terms H.hnn (mseq k) (hwin' x hxI).1.le hlx
    rw [hu k]
    rw [hxN] at hell
    refine h1.trans (add_le_add ?_ hE)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hell H.hC.le)
      (zpow_nonneg (Nat.cast_nonneg _) _)
  · have := hLW.2 y ⟨hle', le_rfl⟩
    rwa [hs0] at this

theorem wti_const_of_bounded {L : ℕ} (f : ℝ≥0 → ℝ) {M t : ℝ}
    (hM : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < criticalIntensity L → flowTime L x ≤ M)
    (hs : entryS0 L ≤ M) (ht : M ≤ t) :
    F18.weightedTimeIntegral L (entryS0 L) t f = F18.weightedTimeIntegral L (entryS0 L) M f := by
  unfold F18.weightedTimeIntegral
  dsimp only
  have h1 : {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
      flowTime L v ∈ Ioc (entryS0 L) t} = {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
      flowTime L v ∈ Ioc (entryS0 L) M} := by
    ext v
    simp only [mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨h0, hc, h2, h3⟩
      exact ⟨h0, hc, h2, hM v h0 hc⟩
    · rintro ⟨h0, hc, h2, h3⟩
      exact ⟨h0, hc, h2, h3.trans ht⟩
  have h2 : ∀ r : ℝ, entryS0 L ≤ r → {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
      flowTime L v ∈ Ioc r (entryS0 L)} = ∅ := by
    intro r hr
    rw [Ioc_eq_empty (not_lt.2 hr)]
    simp
  rw [h1, h2 t (hs.trans ht), h2 M hs]

/-- The tail integrals of the spatial discrepancy are Cauchy and locally integrable. -/
theorem final_of_ctx {L : ℕ} {terms : List ClockErrorTerm} {C : ℝ} {m₀ : ℕ} {mseq : ℕ → ℕ}
    (H : Ctx L terms C m₀ mseq) :
    (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
      IntervalIntegrable (fun b : ℝ => flowLambda L b * spatialClockDiscrepancy L b.toNNReal *
        (flowG L b * chiReal L b)) volume (β₀ : ℝ) (βt : ℝ)) ∧
    ∃ Jx : ℝ, Tendsto (fun t => F18.weightedTimeIntegral L (entryS0 L) t
      (spatialClockDiscrepancy L)) atTop (𝓝 Jx) := by
  have hL := H.hL
  -- the integrability and Cauchy estimate at a fixed start
  have K : ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
      (∀ y : ℝ, (β₀ : ℝ) ≤ y → 0 ≤ y → ENNReal.ofReal y < criticalIntensity L →
        IntervalIntegrable (fun b : ℝ => flowLambda L b * spatialClockDiscrepancy L b.toNNReal *
          (flowG L b * chiReal L b)) volume (β₀ : ℝ) y) ∧
      (∀ ε > 0, ∃ η > 0, ∀ x : ℝ, (β₀ : ℝ) ≤ x → 0 ≤ x → ENNReal.ofReal x < criticalIntensity L →
        ∀ y : ℝ, 0 ≤ y → ENNReal.ofReal y < criticalIntensity L → x ≤ y → flowLambda L x ≤ η →
          |∫ v in x..y, flowLambda L v * spatialClockDiscrepancy L v.toNNReal *
            (flowG L v * chiReal L v)| ≤ ε) ∧
      (∀ y : ℝ, (β₀ : ℝ) ≤ y → 0 ≤ y → ENNReal.ofReal y < criticalIntensity L →
        1 / flowLambda L β₀ + 10 * (flowTime L y - entryS0 L) ≤ 1 / flowLambda L y) := by
    intro β₀ hβ₀ hs0
    have hlamStar : 0 < flowLambda L β₀ := by
      have := H.hpart (entryS0 L) (by rw [← hs0]) β₀ β₀ le_rfl hβ₀ hs0 hs0.le
      exact this.1
    set lamStar := flowLambda L β₀ with hlsdef
    let u : ℕ → ℝ := fun k => C * (Real.log 2 / 10) * ((mseq k : ℝ) ^ (-(2 : ℤ))) +
        clockAdmissibleError terms (mseq k) ((2 : ℝ) ^ (-(k : ℝ)) * lamStar)
    have hu0 : ∀ k, 0 ≤ u k := fun k => by
      have h1 : 0 < Real.log 2 / 10 := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        positivity
      have h2 := H.hC
      have h3 : 0 ≤ ((mseq k : ℝ) ^ (-(2 : ℤ))) := zpow_nonneg (Nat.cast_nonneg _) _
      have h4 := errorSum_nonneg terms H.hnn (mseq k)
        (show 0 ≤ (2 : ℝ) ^ (-(k : ℝ)) * lamStar by positivity)
      simp only [u]
      positivity
    have hu : Summable u := by
      have h1 : Summable (fun k => C * (Real.log 2 / 10) * ((mseq k : ℝ) ^ (-(2 : ℤ)))) := by
        refine (H.hsum2.mul_left (C * (Real.log 2 / 10))).congr fun k => ?_
        congr 1
        rw [← Real.rpow_intCast]
        norm_num
      exact h1.add (H.hsumE lamStar hlamStar)
    have hD := cauchy_abstract (fun v : ℝ => flowLambda L v * spatialClockDiscrepancy L v.toNNReal *
        (flowG L v * chiReal L v)) (flowLambda L) u lamStar (β₀ : ℝ)
      {y : ℝ | (β₀ : ℝ) ≤ y ∧ 0 ≤ y ∧ ENNReal.ofReal y < criticalIntensity L} hu0 hu hlamStar
      (fun y hy => hy.1) (by
        intro y hy
        have e := Real.coe_toNNReal y hy.2.1
        have hyc : (y.toNNReal : ℝ≥0∞) < criticalIntensity L := by
          rw [← ENNReal.ofReal_coe_nnreal, e]; exact hy.2.2
        have hle : β₀ ≤ y.toNNReal := by
          rw [Real.le_toNNReal_iff_coe_le hy.2.1]; exact hy.1
        obtain ⟨n, a, h0, hn, hm, hl, hi, hb, hA, -⟩ := datum H hle hyc hs0 u (fun k => rfl)
        rw [e] at hn hA
        exact ⟨n, a, h0, hn, hm, hl, hi, hb, hA⟩)
    refine ⟨fun y h1 h2 h3 => hD.1 y ⟨h1, h2, h3⟩, fun ε hε => ?_, ?_⟩
    · obtain ⟨η, hη, h⟩ := hD.2 ε hε
      exact ⟨η, hη, fun x h1 h2 h3 y h4 h5 h6 h7 => h x ⟨h1, h2, h3⟩ y ⟨h1.trans h6, h4, h5⟩ h6 h7⟩
    · intro y h1 h2 h3
      have e := Real.coe_toNNReal y h2
      have hyc : (y.toNNReal : ℝ≥0∞) < criticalIntensity L := by
        rw [← ENNReal.ofReal_coe_nnreal, e]; exact h3
      have hle : β₀ ≤ y.toNNReal := by
        rw [Real.le_toNNReal_iff_coe_le h2]; exact h1
      obtain ⟨-, -, -, -, -, -, -, -, -, hdec⟩ := datum H hle hyc hs0 u (fun k => rfl)
      rw [e] at hdec
      exact hdec
  refine ⟨fun β₀ βt hle hβt hs0 => ?_, ?_⟩
  · refine (K β₀ (lt_of_le_of_lt (by exact_mod_cast hle) hβt) hs0).1 βt (by exact_mod_cast hle)
      βt.coe_nonneg (by rwa [ENNReal.ofReal_coe_nnreal])
  by_cases hB : ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < criticalIntensity L → flowTime L x ≤ M
  · obtain ⟨M, hM⟩ := hB
    refine ⟨F18.weightedTimeIntegral L (entryS0 L) (max M (entryS0 L)) (spatialClockDiscrepancy L), ?_⟩
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨max M (entryS0 L), fun t ht => ?_⟩)
    exact (wti_const_of_bounded (spatialClockDiscrepancy L)
      (fun x h0 hc => (hM x h0 hc).trans (le_max_left _ _)) (le_max_right _ _) ht).symm
  · push Not at hB
    obtain ⟨x₁, hx₁0, hx₁c, hx₁⟩ := hB (entryS0 L)
    obtain ⟨y₀, hy₀, hy₀s⟩ := exists_start hL hx₁0 hx₁c hx₁.le
    have hy₀c : ENNReal.ofReal y₀ < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hy₀.2).trans_lt hx₁c
    set β₀ : ℝ≥0 := y₀.toNNReal with hβ₀def
    have hβ₀R : (β₀ : ℝ) = y₀ := Real.coe_toNNReal y₀ hy₀.1
    have hβ₀c : (β₀ : ℝ≥0∞) < criticalIntensity L := by
      rw [← ENNReal.ofReal_coe_nnreal, hβ₀R]; exact hy₀c
    have hs0 : flowTime L β₀ = entryS0 L := by rw [hβ₀R]; exact hy₀s
    obtain ⟨K1, K2, K3⟩ := K β₀ hβ₀c hs0
    have hlamStar : 0 < flowLambda L β₀ := by
      have := H.hpart (entryS0 L) (by rw [← hs0]) β₀ β₀ le_rfl hβ₀c hs0 hs0.le
      exact this.1
    -- every later time is attained
    have attain : ∀ t : ℝ, entryS0 L ≤ t → ∃ y : ℝ, (β₀ : ℝ) ≤ y ∧ 0 ≤ y ∧
        ENNReal.ofReal y < criticalIntensity L ∧ flowTime L y = t := by
      intro t ht
      obtain ⟨x₂, hx₂0, hx₂c, hx₂⟩ := hB t
      have hβx₂ : (β₀ : ℝ) ≤ x₂ := by
        refine le_of_flowTime_le hL (by rwa [ENNReal.ofReal_coe_nnreal]) hx₂0 ?_
        rw [hs0]; linarith
      obtain ⟨y, hy, hyt⟩ := exists_time hL β₀.coe_nonneg hβx₂ hx₂c (by rw [hs0]; exact ht) hx₂.le
      exact ⟨y, hy.1, β₀.coe_nonneg.trans hy.1, (ENNReal.ofReal_le_ofReal hy.2).trans_lt hx₂c, hyt⟩
    have hF : ∀ y : ℝ, (β₀ : ℝ) ≤ y → ENNReal.ofReal y < criticalIntensity L →
        F18.weightedTimeIntegral L (entryS0 L) (flowTime L y) (spatialClockDiscrepancy L) =
          ∫ v in (β₀ : ℝ)..y, flowLambda L v * spatialClockDiscrepancy L v.toNNReal *
            (flowG L v * chiReal L v) := by
      intro y hy hyc
      rw [← hs0]
      exact wti_eq_integral hL _ β₀.coe_nonneg hy hyc
    have hcau : CauchySeq (fun t : ℝ => F18.weightedTimeIntegral L (entryS0 L) t
        (spatialClockDiscrepancy L)) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨η, hη, hC2⟩ := K2 (ε / 2) (by positivity)
      refine ⟨entryS0 L + 1 / (10 * η), fun n hn => ?_⟩
      have hN0 : entryS0 L ≤ entryS0 L + 1 / (10 * η) := by
        have : 0 < 1 / (10 * η) := by positivity
        linarith
      have hn0 : entryS0 L ≤ n := hN0.trans hn
      obtain ⟨yN, hN1, hN2, hN3, hN4⟩ := attain _ hN0
      obtain ⟨yn, hn1, hn2, hn3, hn4⟩ := attain n hn0
      have hyy : yN ≤ yn := le_of_flowTime_le hL hN3 hn2 (by rw [hN4, hn4]; exact hn)
      have hdec := K3 yN hN1 hN2 hN3
      have hlam : flowLambda L yN ≤ η := by
        have hpos : 0 < 1 / flowLambda L yN := by
          have : 0 < 1 / flowLambda L β₀ := by positivity
          have h10 : 0 ≤ 10 * (flowTime L yN - entryS0 L) := by
            rw [hN4]; linarith
          linarith
        have hlp : 0 < flowLambda L yN := one_div_pos.1 hpos
        refine le_of_one_div_le_one_div hη ?_
        have h1 : 1 / η ≤ 10 * (flowTime L yN - entryS0 L) := by
          rw [hN4]
          have : 1 / (10 * η) * 10 = 1 / η := by field_simp
          nlinarith [this]
        have : 0 < 1 / flowLambda L β₀ := by positivity
        linarith
      have hI1 := K1 yn hn1 hn2 hn3
      have hI2 := K1 yN hN1 hN2 hN3
      have hdist : dist (F18.weightedTimeIntegral L (entryS0 L) n (spatialClockDiscrepancy L))
          (F18.weightedTimeIntegral L (entryS0 L) (entryS0 L + 1 / (10 * η))
            (spatialClockDiscrepancy L)) =
          |∫ v in yN..yn, flowLambda L v * spatialClockDiscrepancy L v.toNNReal *
            (flowG L v * chiReal L v)| := by
        rw [Real.dist_eq, ← hn4, ← hN4, hF yn hn1 hn3, hF yN hN1 hN3,
          intervalIntegral.integral_interval_sub_left hI1 hI2]
      rw [hdist]
      exact lt_of_le_of_lt (hC2 yN hN1 hN2 hN3 yn hn2 hn3 hyy hlam) (by linarith)
    exact cauchySeq_tendsto_of_complete hcau

end Auxiliary774

end Z6
