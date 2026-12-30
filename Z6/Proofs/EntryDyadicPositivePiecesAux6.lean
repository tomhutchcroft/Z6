module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryDyadicPositivePiecesAux
public import Z6.Proofs.EntryDyadicPositivePiecesAux2
public import Z6.Proofs.EntryDyadicPositivePiecesAux3
public import Z6.Proofs.EntryDyadicPositivePiecesAux4
public import Z6.Proofs.EntryDyadicPositivePiecesAux5
import Z6.Proofs.TwoPointDerivPivotalAux
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint

/-! # The iterated mean-value bound along the dyadic grid -/

@[expose] public section

open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

namespace Auxiliary523

/-- The real two-point function as a function of a real intensity. -/
noncomputable def τR (L : ℕ) (b : ℝ) : (Fin 6 → ℤ) → ℝ := fun w => (twoPoint L b.toNNReal w).toReal

noncomputable def fR (L a r : ℕ) (z : Fin 6 → ℤ) (b : ℝ) : ℝ :=
  (cpR (interaction L) a ⋆ᵣ₊ cpR (τR L b) r) z

/-- The pointwise hypotheses at an intensity. -/
def PtPkg (L : ℕ) (b : ℝ) : Prop :=
  (∀ n, Summable (cpR (interaction L) n) ∧ Summable (cpR (τR L b) n)) ∧
  DifferentiableWithinAt ℝ (chiReal L) (Ici 0) b ∧
  ∀ a r : ℕ, 1 ≤ r → ∀ z, DifferentiableWithinAt ℝ (fR L a r z) (Ici 0) b ∧
    derivWithin (fR L a r z) (Ici 0) b ≤ r * fR L (a + 1) (r + 1) z b

theorem τR_nonneg (L : ℕ) (b : ℝ) (w : Fin 6 → ℤ) : 0 ≤ τR L b w := ENNReal.toReal_nonneg

theorem ofReal_τR (L : ℕ) (b : ℝ) (w : Fin 6 → ℤ) :
    ENNReal.ofReal (τR L b w) = twoPoint L b.toNNReal w :=
  ENNReal.ofReal_toReal (twoPoint_ne_top L _ w)

/-- The real convolution agrees with the `ℝ≥0∞` one. -/
theorem fR_bridge {L : ℕ} {b : ℝ} (h : PtPkg L b) (a r : ℕ) (z : Fin 6 → ℤ) :
    0 ≤ fR L a r z b ∧ ENNReal.ofReal (fR L a r z b) =
      (cp (JE L) a ⋆ᵣ₊ cp (twoPoint L b.toNNReal) r) z := by
  have hJ := cpR_bridge (K := interaction L) (Bridge.interaction_nonneg L)
    (Bridge.summable_interaction L) (fun n => (h.1 n).1) a
  have hT := cpR_bridge (K := τR L b) (τR_nonneg L b) ?_ (fun n => (h.1 n).2) r
  · refine ⟨conv_nonnegR hJ.1 hT.1 z, ?_⟩
    unfold fR
    rw [ofReal_conv hJ.1 hT.1 (h.1 a).1 (h.1 r).2]
    have e1 : (fun y => ENNReal.ofReal (cpR (interaction L) a y)) = cp (JE L) a :=
      funext hJ.2
    have e2 : (fun y => ENNReal.ofReal (cpR (τR L b) r y)) = cp (twoPoint L b.toNNReal) r := by
      funext y
      rw [hT.2, show (fun y => ENNReal.ofReal (τR L b y)) = twoPoint L b.toNNReal from
        funext (ofReal_τR L b)]
    rw [e1, e2]
  · exact (h.1 1).2

theorem fR_mono {L : ℕ} {x y : ℝ} (hx : PtPkg L x) (hy : PtPkg L y) (hxy : x ≤ y)
    (a r : ℕ) (z : Fin 6 → ℤ) : fR L a r z x ≤ fR L a r z y := by
  obtain ⟨h1, h2⟩ := fR_bridge hx a r z
  obtain ⟨h3, h4⟩ := fR_bridge hy a r z
  rw [← ENNReal.ofReal_le_ofReal_iff h3, h4, h2] 
  exact conv_mono (fun _ => le_rfl) (cp_mono (fun w => Auxiliary817.twoPoint_mono_intensity L
    (Real.toNNReal_le_toNNReal hxy) w) r) z

theorem chain_main {L : ℕ} {β : ℝ≥0} {c : ℝ} (hc : 0 < c)
    (hcrit : (β : ℝ≥0∞) < criticalIntensity L)
    (hP : ∀ b ∈ Icc (0 : ℝ) β, PtPkg L b)
    (hG : ∀ b ∈ Icc (0 : ℝ) β, c ≤ flowG L b)
    (a r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 3) :
    ∃ (N : ℕ) (t : ℕ → ℝ), (2 : ℝ) ^ N ≤ chiReal L β ∧ chiReal L β < 2 ^ (N + 1) ∧
      (∀ n ≤ N, t (n + 1) ∈ Icc (0 : ℝ) β ∧ 1 ≤ chiReal L (t (n + 1)) ∧
        chiReal L (t (n + 1)) ≤ 2 ^ (n + 1)) ∧
      ∀ z, (cp (JE L) a ⋆ᵣ₊ cp (twoPoint L β) r) z ≤
        cp (JE L) a z + nuS (3 / c).toNNReal (3 - r) * (∑ s ∈ Finset.Icc 1 3, cp (JE L) (a + s) z) +
        kaS (3 / c).toNNReal (3 - r) * ∑ n ∈ Finset.range (N + 1), (2⁻¹ : ℝ≥0∞) ^ ((4 - r) * n) *
          (cp (JE L) (a + (4 - r)) ⋆ᵣ₊ cp (twoPoint L (t (n + 1)).toNNReal) 4) z := by
  have hβ0 : (0 : ℝ) ≤ β := β.coe_nonneg
  have hcrit' : ∀ x ∈ Icc (0 : ℝ) β, (x.toNNReal : ℝ≥0∞) < criticalIntensity L := fun x hx =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hx.2)) hcrit
  have hχmono : ∀ x ∈ Icc (0 : ℝ) β, ∀ y ∈ Icc (0 : ℝ) β, x ≤ y → chiReal L x ≤ chiReal L y := by
    intro x hx y hy hxy
    exact ENNReal.toReal_mono (susceptibility_lt_top (hcrit' y hy)).ne
      (susceptibility_mono L (Real.toNNReal_le_toNNReal hxy))
  have hχ1 : ∀ x ∈ Icc (0 : ℝ) β, 1 ≤ chiReal L x := fun x hx => one_le_chiReal (L := L) (hcrit' x hx)
  have hχpos : ∀ x ∈ Icc (0 : ℝ) β, 0 < chiReal L x := fun x hx => zero_lt_one.trans_le (hχ1 x hx)
  have hbβ : (β : ℝ) ∈ Icc (0 : ℝ) β := ⟨hβ0, le_rfl⟩
  have hχc : ContinuousOn (chiReal L) (Icc 0 β) := fun x hx =>
    ((hP x hx).2.1.continuousWithinAt).mono (fun y hy => hy.1)
  obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near (hχ1 _ hbβ) (one_lt_two (α := ℝ))
  obtain ⟨t, ht0, htN, htm, htmono, hlo, hhi, hge⟩ :=
    exists_grid hβ0 hχc hχmono (chiReal_zero L) N hN1 hN2
  have hΔ : ∀ k, t (k + 1) - t k ≤ c⁻¹ * (2⁻¹ : ℝ) ^ k := by
    intro k
    by_cases hk : k ≤ N
    · have h := window_len (L := L) (c := c) (β := β) (fun x hx => (hP x hx).2.1)
        (fun x hx => hχpos x hx) hG (htm k).1 (htmono k) (htm (k + 1)).2
      have h1 : (chiReal L (t k))⁻¹ ≤ (2⁻¹ : ℝ) ^ k := by
        rw [inv_pow]
        exact inv_anti₀ (by positivity) (hlo k hk)
      have h2 : 0 ≤ (chiReal L (t (k + 1)))⁻¹ := inv_nonneg.2 (hχpos _ (htm _)).le
      rw [le_inv_mul_iff₀ hc]
      linarith
    · rw [hge (k + 1) (by omega), hge k (by omega), sub_self]
      positivity
  refine ⟨N, t, hN1, hN2, fun n hn => ⟨(htm _), hχ1 _ (htm _), hhi n hn⟩, fun z => ?_⟩
  set θ : ℝ≥0 := (3 / c).toNNReal with hθ
  set S : ℕ := 4 - r with hSdef
  let u : ℕ → ℕ → ℝ≥0∞ := fun s m => ENNReal.ofReal (fR L (a + s) (r + s) z (t m))
  have hu : ∀ s m, u s m =
      (cp (JE L) (a + s) ⋆ᵣ₊ cp (twoPoint L (t m).toNNReal) (r + s)) z := fun s m =>
    (fR_bridge (hP (t m) (htm m)) (a + s) (r + s) z).2
  have hu0 : ∀ s, u s 0 = cp (JE L) (a + s) z := by
    intro s
    rw [hu, ht0, Real.toNNReal_zero, twoPoint_zero]
    obtain ⟨q, hq⟩ : ∃ q, r + s = q + 1 := ⟨r + s - 1, by omega⟩
    rw [hq, cp_atm, conv_atm]
  have hstep : ∀ s < S, ∀ m, u s m ≤ u s 0 +
      θ * ∑ k ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ k * u (s + 1) (k + 1) := by
    intro s hs m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmem : ∀ x ∈ Icc (t m) (t (m + 1)), x ∈ Icc (0 : ℝ) β := fun x hx =>
        ⟨(htm m).1.trans hx.1, hx.2.trans (htm (m + 1)).2⟩
      have hmvt := mvt_step (f := fR L (a + s) (r + s) z) (M := ((r + s : ℕ) : ℝ) *
          fR L (a + s + 1) (r + s + 1) z (t (m + 1))) (htmono m) (htm m).1
        (fun x hx => ((hP x (hmem x hx)).2.2 (a + s) (r + s) (by omega) z).1)
        (fun x hx => by
          have hxm := hmem x (Ioo_subset_Icc_self hx)
          have h1 := ((hP x hxm).2.2 (a + s) (r + s) (by omega) z).2
          refine h1.trans ?_
          exact mul_le_mul_of_nonneg_left (fR_mono (hP x hxm) (hP _ (htm (m + 1)))
            hx.2.le _ _ z) (Nat.cast_nonneg _))
      have hK0 := (fR_bridge (hP _ (htm (m + 1))) (a + s + 1) (r + s + 1) z).1
      have hf0 := (fR_bridge (hP _ (htm m)) (a + s) (r + s) z).1
      have hf1 := (fR_bridge (hP _ (htm (m + 1))) (a + s) (r + s) z).1
      have hrs : ((r + s : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : r + s ≤ 3)
      have hMΔ : ((r + s : ℕ) : ℝ) * fR L (a + s + 1) (r + s + 1) z (t (m + 1)) *
          (t (m + 1) - t m) ≤ (3 / c) * fR L (a + s + 1) (r + s + 1) z (t (m + 1)) *
          (2⁻¹ : ℝ) ^ m := by
        have hd := hΔ m
        have e : (3 / c) * fR L (a + s + 1) (r + s + 1) z (t (m + 1)) * (2⁻¹ : ℝ) ^ m =
            3 * fR L (a + s + 1) (r + s + 1) z (t (m + 1)) * (c⁻¹ * (2⁻¹ : ℝ) ^ m) := by ring
        rw [e]
        have hdn : 0 ≤ t (m + 1) - t m := sub_nonneg.2 (htmono m)
        calc _ ≤ 3 * fR L (a + s + 1) (r + s + 1) z (t (m + 1)) * (t (m + 1) - t m) := by
              gcongr
          _ ≤ _ := by gcongr
      have hstep1 : u s (m + 1) ≤ u s m + θ * ((2⁻¹ : ℝ≥0∞) ^ m * u (s + 1) (m + 1)) := by
        have h1 : fR L (a + s) (r + s) z (t (m + 1)) ≤ fR L (a + s) (r + s) z (t m) +
            (3 / c) * fR L (a + s + 1) (r + s + 1) z (t (m + 1)) * (2⁻¹ : ℝ) ^ m := by
          linarith
        have hpos : 0 ≤ (3 / c) * fR L (a + s + 1) (r + s + 1) z (t (m + 1)) * (2⁻¹ : ℝ) ^ m := by
          positivity
        calc u s (m + 1) ≤ ENNReal.ofReal (fR L (a + s) (r + s) z (t m) +
              (3 / c) * fR L (a + s + 1) (r + s + 1) z (t (m + 1)) * (2⁻¹ : ℝ) ^ m) :=
              ENNReal.ofReal_le_ofReal h1
          _ ≤ u s m + ENNReal.ofReal ((3 / c) * fR L (a + s + 1) (r + s + 1) z (t (m + 1)) *
              (2⁻¹ : ℝ) ^ m) := ENNReal.ofReal_add_le
          _ = _ := by
              congr 1
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_pow (by norm_num)]
              have : ENNReal.ofReal (2⁻¹ : ℝ) = 2⁻¹ := by
                rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
              rw [this]
              show _ = (ENNReal.ofReal (3 / c)) * ((2⁻¹) ^ m * ENNReal.ofReal (fR L (a + s + 1)
                (r + s + 1) z (t (m + 1))))
              ring
      rw [Finset.sum_range_succ, mul_add, ← add_assoc]
      exact hstep1.trans (by gcongr)
  have hSS : r + S = 4 := by omega
  have hS : ∀ m, u S m = (cp (JE L) (a + S) ⋆ᵣ₊ cp (twoPoint L (t m).toNNReal) 4) z := by
    intro m; rw [hu, hSS]
  have hZ : ∀ s, 1 ≤ s → s < S → u s 0 ≤ ∑ s ∈ Finset.Icc 1 3, cp (JE L) (a + s) z := by
    intro s hs1 hs2
    rw [hu0]
    exact Finset.single_le_sum (f := fun s => cp (JE L) (a + s) z) (fun _ _ => zero_le)
      (Finset.mem_Icc.2 ⟨hs1, by omega⟩)
  have hch := chain θ (∑ s ∈ Finset.Icc 1 3, cp (JE L) (a + s) z)
    (fun n => (cp (JE L) (a + S) ⋆ᵣ₊ cp (twoPoint L (t n).toNNReal) 4) z) S u hS hstep hZ
    (3 - r) (by omega) (N + 1)
  have e0 : S - (3 - r + 1) = 0 := by omega
  have e1 : 3 - r + 1 = S := by omega
  rw [e0] at hch
  rw [e1] at hch
  have hfin : u 0 (N + 1) = (cp (JE L) a ⋆ᵣ₊ cp (twoPoint L β) r) z := by
    rw [hu, htN, Real.toNNReal_coe]
    rfl
  rw [hfin, hu0] at hch
  simpa using hch

end Auxiliary523

end Z6

end
