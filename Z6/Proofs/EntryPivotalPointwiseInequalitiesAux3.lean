module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryPivotalPointwiseInequalitiesAux
public import Z6.Proofs.EntryPivotalPointwiseInequalitiesAux2
import Z6.Model.Monotonicity
import Z6.Bridge.Critical
import Z6.Bridge.Law
import Z6.Foundations.FlowVariables

/-! # Derivatives of convolution powers of the two-point function -/

@[expose] public section

open Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6
namespace Auxiliary527

open DiscreteConvolution

private theorem twoPoint_mono (L : ℕ) {β γ : ℝ≥0} (h : β ≤ γ) (x : Pt) :
    twoPoint L β x ≤ twoPoint L γ x := by
  classical
  rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
  refine lintegral_cluster_mono L h (measurable_one.indicator (measurableSet_mem x)) ?_
  intro A B hAB
  by_cases hx : x ∈ A
  · simp [hx, hAB hx]
  · simp [Set.indicator_apply, hx]

/-- The two-point function at a real intensity. -/
noncomputable def tauE (L : ℕ) (c : ℝ) : Pt → ℝ≥0∞ := twoPoint L c.toNNReal

/-- The interaction in `ℝ≥0∞`. -/
noncomputable def jE (L : ℕ) : Pt → ℝ≥0∞ := fun z => ENNReal.ofReal (interaction L z)

/-- The right intensity derivative of the two-point function. -/
noncomputable def dtau (L : ℕ) (c : ℝ) (w : Pt) : ℝ :=
  derivWithin (fun b : ℝ => (twoPoint L b.toNNReal w).toReal) (Ici 0) c

theorem tauE_mono (L : ℕ) {b c : ℝ} (h : b ≤ c) (x : Pt) : tauE L b x ≤ tauE L c x :=
  twoPoint_mono L (Real.toNNReal_le_toNNReal h) x

theorem tauE_ne_top (L : ℕ) (c : ℝ) (x : Pt) : tauE L c x ≠ ⊤ := twoPoint_ne_top L _ x

theorem dtau_nonneg (L : ℕ) (c : ℝ) (w : Pt) : 0 ≤ dtau L c w := by
  have hm : Monotone fun b : ℝ => (twoPoint L b.toNNReal w).toReal := fun b b' h =>
    ENNReal.toReal_mono (twoPoint_ne_top L _ w) (twoPoint_mono L (Real.toNNReal_le_toNNReal h) w)
  exact (hm.monotoneOn (Ici 0)).derivWithin_nonneg

/-- The derivative of `cpE (τ_c) (n + 1)`, as an `ℝ≥0∞` kernel. -/
noncomputable def dE (L : ℕ) (c : ℝ) : ℕ → Pt → ℝ≥0∞
  | 0 => fun w => ENNReal.ofReal (dtau L c w)
  | n + 1 => fun z =>
      ((fun w => ENNReal.ofReal (dtau L c w)) ⋆ᵣ₊ cpE (tauE L c) (n + 1)) z +
        (tauE L c ⋆ᵣ₊ dE L c n) z

theorem dE_le (L : ℕ) (c : ℝ)
    (hK : ∀ w, ENNReal.ofReal (dtau L c w) ≤ (jE L ⋆ᵣ₊ (tauE L c ⋆ᵣ₊ tauE L c)) w)
    (n : ℕ) (z : Pt) :
    dE L c n z ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (jE L ⋆ᵣ₊ cpE (tauE L c) (n + 2)) z := by
  induction n generalizing z with
  | zero =>
    simp only [dE, zero_add, Nat.cast_one, one_mul]
    rw [cpE_succ_succ, cpE_one]
    exact hK z
  | succ n ih =>
    have h1 : ((fun w => ENNReal.ofReal (dtau L c w)) ⋆ᵣ₊ cpE (tauE L c) (n + 1)) z ≤
        (jE L ⋆ᵣ₊ cpE (tauE L c) (n + 3)) z := by
      refine (conv_mono hK (fun _ => le_rfl) z).trans_eq ?_
      rw [conv_assoc, conv_assoc, ← cpE_succ, ← cpE_succ]
    have h2 : (tauE L c ⋆ᵣ₊ dE L c n) z ≤
        ((n + 1 : ℕ) : ℝ≥0∞) * (jE L ⋆ᵣ₊ cpE (tauE L c) (n + 3)) z := by
      refine (conv_mono (fun _ => le_rfl) (fun x => ih x) z).trans_eq ?_
      rw [conv_smul_right, ← conv_assoc, conv_comm (tauE L c) (jE L), conv_assoc,
        ← cpE_succ (tauE L c) (n + 2)]
    simp only [dE]
    calc _ ≤ (jE L ⋆ᵣ₊ cpE (tauE L c) (n + 3)) z +
          ((n + 1 : ℕ) : ℝ≥0∞) * (jE L ⋆ᵣ₊ cpE (tauE L c) (n + 3)) z := add_le_add h1 h2
      _ = _ := by push_cast; ring

theorem exists_gt_crit {L : ℕ} {b : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L) :
    ∃ b₁ : ℝ, b < b₁ ∧ ENNReal.ofReal b₁ < criticalIntensity L := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hb
  have hrt : r ≠ ⊤ := (hr2.trans_le le_top).ne
  have hr0 : 0 < r := (bot_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal b).trans_lt hr1
  refine ⟨r.toReal, ?_, by rwa [ENNReal.ofReal_toReal hrt]⟩
  have h : ENNReal.ofReal b < ENNReal.ofReal r.toReal := by rwa [ENNReal.ofReal_toReal hrt]
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hr0.ne' hrt)).1 h

theorem tsum_jE_ne_top (L : ℕ) : ∑' x, jE L x ≠ ⊤ := by
  unfold jE
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => Bridge.interaction_nonneg L x)
    (Bridge.summable_interaction L)]
  exact ENNReal.ofReal_ne_top

theorem tsum_tauE_ne_top {L : ℕ} {c : ℝ} (hc : ENNReal.ofReal c < criticalIntensity L) :
    ∑' x, tauE L c x ≠ ⊤ := by
  unfold tauE
  rw [tsum_twoPoint]
  exact (susceptibility_lt_top hc).ne

section Deriv

variable {L : ℕ}
  (hFL : ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal c < criticalIntensity L → ∀ z : Pt,
    DifferentiableWithinAt ℝ (fun b : ℝ => (twoPoint L b.toNNReal z).toReal) (Set.Ici 0) c ∧
      dtau L c z ≤ ((jE L ⋆ᵣ₊ (tauE L c ⋆ᵣ₊ tauE L c)) z).toReal)

include hFL

theorem dtau_le_K2 {c : ℝ} (hc0 : 0 ≤ c) (hc : ENNReal.ofReal c < criticalIntensity L) (w : Pt) :
    ENNReal.ofReal (dtau L c w) ≤ (jE L ⋆ᵣ₊ (tauE L c ⋆ᵣ₊ tauE L c)) w := by
  have h1 := (hFL c hc0 hc w).2
  have hne := conv_ne_top (tsum_jE_ne_top L)
    (tsum_conv_ne_top (tsum_tauE_ne_top hc) (tsum_tauE_ne_top hc)) w
  calc _ ≤ ENNReal.ofReal (((jE L ⋆ᵣ₊ (tauE L c ⋆ᵣ₊ tauE L c)) w).toReal) :=
        ENNReal.ofReal_le_ofReal h1
    _ = _ := ENNReal.ofReal_toReal hne

theorem tsum_dtau_ne_top {c : ℝ} (hc0 : 0 ≤ c) (hc : ENNReal.ofReal c < criticalIntensity L) :
    ∑' w, ENNReal.ofReal (dtau L c w) ≠ ⊤ :=
  ne_top_of_le_ne_top (tsum_conv_ne_top (tsum_jE_ne_top L)
    (tsum_conv_ne_top (tsum_tauE_ne_top hc) (tsum_tauE_ne_top hc)))
    (tsum_le_tsum (dtau_le_K2 hFL hc0 hc))

theorem tsum_dE_ne_top {c : ℝ} (hc0 : 0 ≤ c) (hc : ENNReal.ofReal c < criticalIntensity L)
    (n : ℕ) : ∑' w, dE L c n w ≠ ⊤ := by
  have hP : ∑' x, (jE L ⋆ᵣ₊ cpE (tauE L c) (n + 2)) x ≠ ⊤ := by
    refine tsum_conv_ne_top (tsum_jE_ne_top L) ?_
    rw [tsum_cpE]; exact ENNReal.pow_ne_top (tsum_tauE_ne_top hc)
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (dE_le L c (dtau_le_K2 hFL hc0 hc) n))
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hP

theorem hasDerivWithinAt_cpE (n : ℕ) : ∀ b : ℝ, 0 ≤ b → ENNReal.ofReal b < criticalIntensity L →
    ∀ z : Pt, HasDerivWithinAt (fun c : ℝ => (cpE (tauE L c) (n + 1) z).toReal)
      (dE L b n z).toReal (Set.Ici 0) b := by
  induction n with
  | zero =>
    intro b hb0 hb z
    have h := (hFL b hb0 hb z).1.hasDerivWithinAt
    have e : ∀ c : ℝ, cpE (tauE L c) (0 + 1) = tauE L c := fun c => cpE_one _
    simp only [dE, e]
    rw [ENNReal.toReal_ofReal (dtau_nonneg L b z)]
    exact h
  | succ n ih =>
    intro b hb0 hb z
    obtain ⟨b₁, hbb₁, hb₁⟩ := exists_gt_crit hb
    have hb₁0 : 0 ≤ b₁ := hb0.trans hbb₁.le
    have hcc : ∀ c ∈ Set.Icc (0 : ℝ) b₁, ENNReal.ofReal c < criticalIntensity L := fun c hc =>
      (ENNReal.ofReal_le_ofReal hc.2).trans_lt hb₁
    have hτ := fun c (hc : c ∈ Set.Icc (0 : ℝ) b₁) => tsum_tauE_ne_top (hcc c hc)
    have hP : ∀ c ∈ Set.Icc (0 : ℝ) b₁, ∀ m, ∑' x, cpE (tauE L c) m x ≠ ⊤ := by
      intro c hc m; rw [tsum_cpE]; exact ENNReal.pow_ne_top (hτ c hc)
    have hPx : ∀ c ∈ Set.Icc (0 : ℝ) b₁, ∀ m x, cpE (tauE L c) m x ≠ ⊤ := fun c hc m x =>
      ne_top_of_tsum (hP c hc m) x
    have hK2 : ∀ c ∈ Set.Icc (0 : ℝ) b₁, ∑' x, (jE L ⋆ᵣ₊ (tauE L c ⋆ᵣ₊ tauE L c)) x ≠ ⊤ :=
      fun c hc => tsum_conv_ne_top (tsum_jE_ne_top L) (tsum_conv_ne_top (hτ c hc) (hτ c hc))
    have hJP : ∀ c ∈ Set.Icc (0 : ℝ) b₁, ∀ m,
        ∑' x, (((n + 1 : ℕ) : ℝ≥0∞) * (jE L ⋆ᵣ₊ cpE (tauE L c) m) x) ≠ ⊤ := by
      intro c hc m
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (tsum_conv_ne_top (tsum_jE_ne_top L) (hP c hc m))
    have hdt := fun c (hc : c ∈ Set.Icc (0 : ℝ) b₁) =>
      tsum_dtau_ne_top hFL hc.1 (hcc c hc)
    have hdE := fun c (hc : c ∈ Set.Icc (0 : ℝ) b₁) =>
      tsum_dE_ne_top hFL hc.1 (hcc c hc) n
    have hb' : b ∈ Set.Icc (0 : ℝ) b₁ := ⟨hb0, hbb₁.le⟩
    have key := hasDerivWithinAt_tsum_Ici
      (g := fun w c => (tauE L c w).toReal * (cpE (tauE L c) (n + 1) (z - w)).toReal)
      (g' := fun w c => dtau L c w * (cpE (tauE L c) (n + 1) (z - w)).toReal +
        (tauE L c w).toReal * (dE L c n (z - w)).toReal)
      (u := fun w => ((jE L ⋆ᵣ₊ (tauE L b₁ ⋆ᵣ₊ tauE L b₁)) w).toReal *
          (cpE (tauE L b₁) (n + 1) (z - w)).toReal +
        (tauE L b₁ w).toReal * ((((n + 1 : ℕ) : ℝ≥0∞) *
          (jE L ⋆ᵣ₊ cpE (tauE L b₁) (n + 2)) (z - w))).toReal)
      hb0 hbb₁ ?_ ?_ ?_ ?_
    · refine (key.congr_of_eventuallyEq ?_ ?_).congr_deriv ?_
      · have : Set.Icc (0 : ℝ) b₁ ∈ 𝓝[Set.Ici 0] b := by
          rw [mem_nhdsWithin]
          exact ⟨Set.Iio b₁, isOpen_Iio, hbb₁, fun x hx => ⟨hx.2, hx.1.le⟩⟩
        filter_upwards [this] with c hc
        rw [cpE_succ _ (n + 1), conv_toReal_tsum (tauE_ne_top L c)
          (ne_top_of_tsum (hP c hc (n + 1)))]
      · rw [cpE_succ _ (n + 1), conv_toReal_tsum (tauE_ne_top L b)
          (ne_top_of_tsum (hP b hb' (n + 1)))]
      · simp only [dE]
        have hD1 : (((fun w => ENNReal.ofReal (dtau L b w)) ⋆ᵣ₊ cpE (tauE L b) (n + 1)) z) ≠ ⊤ :=
          conv_ne_top (hdt b hb') (hP b hb' _) z
        have hD2 : (tauE L b ⋆ᵣ₊ dE L b n) z ≠ ⊤ := conv_ne_top (hτ b hb') (hdE b hb') z
        rw [ENNReal.toReal_add hD1 hD2,
          conv_toReal_tsum (fun w => ne_top_of_tsum (hdt b hb') w) (hPx b hb' _),
          conv_toReal_tsum (tauE_ne_top L b) (ne_top_of_tsum (hdE b hb'))]
        rw [← Summable.tsum_add]
        · refine tsum_congr fun w => ?_
          rw [ENNReal.toReal_ofReal (dtau_nonneg L b w)]
        · have := summable_conv_term (hdt b hb') (hP b hb' (n + 1)) z
          simpa only [ENNReal.toReal_ofReal (dtau_nonneg L b _)] using this
        · exact summable_conv_term (hτ b hb') (hdE b hb') z
    · intro w c hc
      have h1 := (hFL c hc.1 (hcc c hc) w).1.hasDerivWithinAt
      exact h1.mul (ih c hc.1 (hcc c hc) (z - w))
    · exact summable_conv_term (hK2 b₁ ⟨hb₁0, le_rfl⟩) (hP b₁ ⟨hb₁0, le_rfl⟩ (n + 1)) z |>.add
        (summable_conv_term (hτ b₁ ⟨hb₁0, le_rfl⟩) (hJP b₁ ⟨hb₁0, le_rfl⟩ (n + 2)) z)
    · intro w c hc
      have hcb : c ≤ b₁ := hc.2
      have hb1 : b₁ ∈ Set.Icc (0 : ℝ) b₁ := ⟨hb₁0, le_rfl⟩
      have n1 : 0 ≤ dtau L c w * (cpE (tauE L c) (n + 1) (z - w)).toReal +
          (tauE L c w).toReal * (dE L c n (z - w)).toReal := by
        have := dtau_nonneg L c w
        positivity
      show ‖dtau L c w * (cpE (tauE L c) (n + 1) (z - w)).toReal +
          (tauE L c w).toReal * (dE L c n (z - w)).toReal‖ ≤ _
      rw [Real.norm_of_nonneg n1]
      have a1 : dtau L c w ≤ ((jE L ⋆ᵣ₊ (tauE L b₁ ⋆ᵣ₊ tauE L b₁)) w).toReal :=
        calc dtau L c w ≤ ((jE L ⋆ᵣ₊ (tauE L c ⋆ᵣ₊ tauE L c)) w).toReal :=
              (hFL c hc.1 (hcc c hc) w).2
          _ ≤ _ := ENNReal.toReal_mono (conv_ne_top (tsum_jE_ne_top L)
              (tsum_conv_ne_top (hτ b₁ hb1) (hτ b₁ hb1)) w)
              (conv_mono (fun _ => le_rfl)
                (fun x => conv_mono (tauE_mono L hcb) (tauE_mono L hcb) x) w)
      have a2 : (cpE (tauE L c) (n + 1) (z - w)).toReal ≤
          (cpE (tauE L b₁) (n + 1) (z - w)).toReal :=
        ENNReal.toReal_mono (hPx b₁ hb1 _ _) (cpE_mono (tauE_mono L hcb) _ _)
      have a3 : (tauE L c w).toReal ≤ (tauE L b₁ w).toReal :=
        ENNReal.toReal_mono (tauE_ne_top L _ _) (tauE_mono L hcb w)
      have a4 : (dE L c n (z - w)).toReal ≤ ((((n + 1 : ℕ) : ℝ≥0∞) *
          (jE L ⋆ᵣ₊ cpE (tauE L b₁) (n + 2)) (z - w))).toReal :=
        ENNReal.toReal_mono (ne_top_of_tsum (hJP b₁ hb1 (n + 2)) (z - w))
          ((dE_le L c (dtau_le_K2 hFL hc.1 (hcc c hc)) n (z - w)).trans
            (mul_le_mul_right (conv_mono (fun _ => le_rfl)
              (fun x => cpE_mono (tauE_mono L hcb) _ x) _) _))
      exact add_le_add (mul_le_mul a1 a2 ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (mul_le_mul a3 a4 ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    · exact summable_conv_term (hτ b hb') (hP b hb' (n + 1)) z

end Deriv

end Auxiliary527
end Z6
