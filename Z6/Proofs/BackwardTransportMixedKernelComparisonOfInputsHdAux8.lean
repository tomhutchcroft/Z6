module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux7
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.ClockConstantBLastUnitImprovementAux

/-!
# The Hilbert-Schmidt conjunct on the stopped history, from the plain mean

On the stopped history the provisional bound gives `η₁ ≤ d` (boot:provisional) and the scale
window gives `G ≥ c d^0.287` (base:window). So a bound `T ≤ C' e^(4h) (G^(3/2) √d + G² ε)` on the
plain mean `T = ∑ w w diff₀` gives the target's Hilbert-Schmidt bound.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary2341

set_option linter.unusedVariables false in
/-- The Hilbert-Schmidt conjunct on the stopped history from a bound on the plain mean. -/
theorem hsSq_of_mean_bound_history (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ c > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    ∀ Cst : ℝ, 0 ≤ Cst →
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
    let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
    let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
    let coeff (s t : ℝ≥0) (A D : Shape) :=
      D.1.card / (A.1.card : ℝ) *
      ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
      ((percolationMeasure L t) {ω | occurs A ω}).toReal
    let back (s t : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff s t A D : ℂ) * f D
    let hsSq (s t : ℝ≥0) (J : Shape → Shape → ℂ) := ∑' A, ∑' B,
      ENNReal.ofReal (w s A * w t B) * ‖J A B‖ₑ ^ 2
    let diff k A C := back βs β (fun E => mixed β k E C) A - mixed β k A C
    let G := flowG L β
    let ε := (boundaryMass L β).toReal
    (∑' A, ∑' C, ENNReal.ofReal (w β A * w β C * (diff 0 A C).re)) ≤
      ENNReal.ofReal (Cst * Real.exp (4 * h) * (G * Real.sqrt G * Real.sqrt d + G ^ 2 * ε)) →
    ∀ k, hsSq β β (diff k) ≤ ENNReal.ofReal (G ^ 4 * (2 * Cst + 2 / Real.sqrt c) *
      Real.exp (4 * h) * (Real.sqrt (d / G ^ 3) + ε / G)) := by
  obtain ⟨c, hc, Ct, -, Cw, -, Ca, -, L₀, hwin⟩ := stopped_scale_window 0 1 le_rfl one_pos
    δ M c₀ K K' hc₀ hc₀₁
  refine ⟨c, hc, max L₀ 1, fun L hL T hT βs β hst hβ hs0 hsT => ?_⟩
  intro h d hlog Cst hC
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hS0 : 0 ≤ entryS0 L := by unfold entryS0; positivity
  have hwβ := (hwin L (le_trans (le_max_left _ _) hL) T hT).2.2 β hβ (by linarith) hsT
  have hcG : c * d ^ (0.287 : ℝ) ≤ flowG L β := hwβ.2.2.2.1
  have hβpos : 0 < (β : ℝ) := lt_of_le_of_lt (NNReal.coe_nonneg βs) (by exact_mod_cast hst)
  have hd : 0 < d := flowLambda_pos hL1 hβpos (by simpa using hβ)
  have hh : 0 ≤ h := by
    have := Auxiliary755.flowTime_mono (L := L) (NNReal.coe_nonneg βs)
      (show (βs : ℝ) ≤ β by exact_mod_cast hst.le) (by simpa using hβ)
    show 0 ≤ flowTime L β - flowTime L βs
    linarith
  have hd1 : d ≤ 1 := by
    have h0 : 0 ≤ Real.log (1 / d) := by linarith
    have : 1 ≤ 1 / d := by
      by_contra hlt
      have hlt : 1 / d < 1 := lt_of_not_ge hlt
      have := Real.log_neg (by positivity) hlt
      linarith
    rwa [le_div_iff₀ hd, one_mul] at this
  have hη : eta1 L β ≤ ENNReal.ofReal d := by
    have hP := (hT.1.2.2.2 (β : ℝ) (NNReal.coe_nonneg β) (by simpa using hβ) (by linarith)
      hsT).2.2.2.1
    simp only [Real.toNNReal_coe] at hP
    exact le_trans (le_trans le_self_add le_self_add) hP
  exact hsSq_of_mean_bound hL1 hst hβ hd hd1 hc hcG hh hC hη

end Z6.Auxiliary2341

/-!
# The rerooted mean bound, abstractly

After rerooting, the mean `∑ w_t w_t diff₀` is the covariance `∑ w_s w_t K (F - 1)` plus the mass
increment `S(s,t) - S(t,t)`. Splitting `K = K⁺ + K⁻`, the plus part is bounded by its row bound
times `Ê_s|F - 1|`, and the minus part by Cauchy-Schwarz against `Ê_s (F - 1)²`.
-/

namespace Z6.Auxiliary2341

open scoped NNReal ENNReal

private theorem amgm_le {x P : ℝ} (hP : 0 < P) : x ≤ x ^ 2 / (2 * P) + P / 2 := by
  have h : 0 ≤ (x - P) ^ 2 / (2 * P) := by positivity
  have e : (x - P) ^ 2 / (2 * P) = x ^ 2 / (2 * P) + P / 2 - x := by field_simp; ring
  linarith

private theorem amgm_mul_le {x y l : ℝ} (hl : 0 < l) : x * y ≤ l / 2 * x ^ 2 + y ^ 2 / (2 * l) := by
  have h : 0 ≤ (l * x - y) ^ 2 / (2 * l) := by positivity
  have e : (l * x - y) ^ 2 / (2 * l) = l / 2 * x ^ 2 + y ^ 2 / (2 * l) - x * y := by
    field_simp; ring
  linarith

private theorem pointwise_split {ws wt p q f P l : ℝ} (hws : 0 ≤ ws) (hwt : 0 ≤ wt)
    (hf : 0 ≤ f) (hP : 0 < P) (hl : 0 < l) :
    wt * (ws * (p + q) * f) ≤
      ws * f * (1 / (2 * P) * (wt * p ^ 2) + P / 2 * wt) +
        (l / 2 * (ws * wt * q ^ 2) + 1 / (2 * l) * (ws * f ^ 2 * wt)) := by
  have h1 := mul_le_mul_of_nonneg_left (amgm_le (x := p) hP) (mul_nonneg (mul_nonneg hws hwt) hf)
  have h2 := mul_le_mul_of_nonneg_left (amgm_mul_le (x := q) (y := f) hl) (mul_nonneg hws hwt)
  have e1 : ws * f * (1 / (2 * P) * (wt * p ^ 2) + P / 2 * wt) =
      ws * wt * f * (p ^ 2 / (2 * P) + P / 2) := by ring
  have e2 : l / 2 * (ws * wt * q ^ 2) + 1 / (2 * l) * (ws * f ^ 2 * wt) =
      ws * wt * (l / 2 * q ^ 2 + f ^ 2 / (2 * l)) := by ring
  rw [e1, e2]
  nlinarith [h1, h2]

/-- The covariance bound in extended reals. -/
theorem covariance_bound {ι : Type*} (ws wt : ι → ℝ) (p q : ι → ι → ℝ) (F : ι → ℝ)
    (P Q a b : ℝ) (hP : 0 < P) (hQ : 0 < Q) (ha : 0 ≤ a) (hb : 0 < b)
    (hws : ∀ D, 0 ≤ ws D) (hwt : ∀ C, 0 ≤ wt C)
    (hwt1 : ∑' C, ENNReal.ofReal (wt C) ≤ 1)
    (hp : ∀ D C, 0 ≤ p D C) (hq : ∀ D C, 0 ≤ q D C)
    (hplus : ∀ D, 0 < ws D →
      ∑' C, ENNReal.ofReal (wt C) * ENNReal.ofReal (p D C) ^ 2 ≤ ENNReal.ofReal (P ^ 2))
    (hminus : ∑' D, ∑' C, ENNReal.ofReal (ws D * wt C) * ENNReal.ofReal (q D C) ^ 2 ≤
      ENNReal.ofReal Q)
    (hF1 : ∑' D, ENNReal.ofReal (ws D) * ENNReal.ofReal |F D - 1| ≤ ENNReal.ofReal a)
    (hF2 : ∑' D, ENNReal.ofReal (ws D) * ENNReal.ofReal ((F D - 1) ^ 2) ≤
      ENNReal.ofReal (b ^ 2)) :
    ∑' C, ∑' D, ENNReal.ofReal (wt C * (ws D * (p D C + q D C) * |F D - 1|)) ≤
      ENNReal.ofReal (P * a + Real.sqrt Q * b) := by
  set l := b / Real.sqrt Q with hl
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hl0 : 0 < l := div_pos hb hsQ
  have hpt : ∀ D C, ENNReal.ofReal (wt C * (ws D * (p D C + q D C) * |F D - 1|)) ≤
      ENNReal.ofReal (ws D) * ENNReal.ofReal |F D - 1| *
        (ENNReal.ofReal (1 / (2 * P)) * (ENNReal.ofReal (wt C) * ENNReal.ofReal (p D C) ^ 2) +
          ENNReal.ofReal (P / 2) * ENNReal.ofReal (wt C)) +
      (ENNReal.ofReal (l / 2) * (ENNReal.ofReal (ws D * wt C) * ENNReal.ofReal (q D C) ^ 2) +
        ENNReal.ofReal (1 / (2 * l)) *
          (ENNReal.ofReal (ws D) * ENNReal.ofReal ((F D - 1) ^ 2) * ENNReal.ofReal (wt C))) := by
    intro D C
    have h0 := hws D; have h1 := hwt C; have h2 := hp D C; have h3 := hq D C
    have hf := abs_nonneg (F D - 1)
    have hc1 : (0 : ℝ) ≤ 1 / (2 * P) := by positivity
    have hc2 : (0 : ℝ) ≤ P / 2 := by positivity
    have hc3 : (0 : ℝ) ≤ l / 2 := by positivity
    have hc4 : (0 : ℝ) ≤ 1 / (2 * l) := by positivity
    rw [← ENNReal.ofReal_pow h2, ← ENNReal.ofReal_pow h3, ← ENNReal.ofReal_mul h0,
      ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul hc1,
      ← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg h0 hf), ← ENNReal.ofReal_mul (mul_nonneg h0 h1),
      ← ENNReal.ofReal_mul hc3, ← ENNReal.ofReal_mul (mul_nonneg h0 (sq_nonneg _)),
      ← ENNReal.ofReal_mul hc4, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := pointwise_split (p := p D C) (q := q D C) h0 h1 hf hP hl0
    rwa [sq_abs] at this
  have hc1 : (0 : ℝ) ≤ 1 / (2 * P) := by positivity
  have hc2 : (0 : ℝ) ≤ P / 2 := by positivity
  have hc3 : (0 : ℝ) ≤ l / 2 := by positivity
  have hc4 : (0 : ℝ) ≤ 1 / (2 * l) := by positivity
  have hrow : ∀ D, ENNReal.ofReal (ws D) * ENNReal.ofReal |F D - 1| *
      (∑' C, (ENNReal.ofReal (1 / (2 * P)) * (ENNReal.ofReal (wt C) * ENNReal.ofReal (p D C) ^ 2) +
          ENNReal.ofReal (P / 2) * ENNReal.ofReal (wt C))) ≤
      ENNReal.ofReal (ws D) * ENNReal.ofReal |F D - 1| * ENNReal.ofReal P := by
    intro D
    rcases (hws D).eq_or_lt with h | h
    · rw [← h, ENNReal.ofReal_zero, zero_mul, zero_mul, zero_mul]
    · gcongr
      rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      calc _ ≤ ENNReal.ofReal (1 / (2 * P)) * ENNReal.ofReal (P ^ 2) + ENNReal.ofReal (P / 2) * 1 := by
            gcongr
            exact hplus D h
        _ = ENNReal.ofReal P := by
            rw [mul_one, ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_add (by positivity) hc2]
            congr 1
            field_simp
            ring
  have hX : ∑' D, ∑' C, ENNReal.ofReal (ws D) * ENNReal.ofReal |F D - 1| *
        (ENNReal.ofReal (1 / (2 * P)) * (ENNReal.ofReal (wt C) * ENNReal.ofReal (p D C) ^ 2) +
          ENNReal.ofReal (P / 2) * ENNReal.ofReal (wt C)) ≤ ENNReal.ofReal a * ENNReal.ofReal P := by
    calc _ = ∑' D, ENNReal.ofReal (ws D) * ENNReal.ofReal |F D - 1| *
          (∑' C, (ENNReal.ofReal (1 / (2 * P)) * (ENNReal.ofReal (wt C) * ENNReal.ofReal (p D C) ^ 2) +
            ENNReal.ofReal (P / 2) * ENNReal.ofReal (wt C))) :=
          tsum_congr fun D => ENNReal.tsum_mul_left
      _ ≤ ∑' D, ENNReal.ofReal (ws D) * ENNReal.ofReal |F D - 1| * ENNReal.ofReal P :=
          tsum_le_tsum hrow
      _ = (∑' D, ENNReal.ofReal (ws D) * ENNReal.ofReal |F D - 1|) * ENNReal.ofReal P :=
          ENNReal.tsum_mul_right
      _ ≤ _ := by gcongr
  have hY : ∑' D, ∑' C, (ENNReal.ofReal (l / 2) *
        (ENNReal.ofReal (ws D * wt C) * ENNReal.ofReal (q D C) ^ 2) +
      ENNReal.ofReal (1 / (2 * l)) *
        (ENNReal.ofReal (ws D) * ENNReal.ofReal ((F D - 1) ^ 2) * ENNReal.ofReal (wt C))) ≤
      ENNReal.ofReal (l / 2) * ENNReal.ofReal Q + ENNReal.ofReal (1 / (2 * l)) * ENNReal.ofReal (b ^ 2) := by
    simp_rw [tsum_add, ENNReal.tsum_mul_left]
    gcongr
    calc _ ≤ ∑' D, ENNReal.ofReal (ws D) * ENNReal.ofReal ((F D - 1) ^ 2) * 1 := by gcongr
      _ ≤ _ := by simpa using hF2
  calc _ ≤ ∑' C, ∑' D, _ := tsum_le_tsum fun C => tsum_le_tsum fun D => hpt D C
    _ = _ := tsum_comm
    _ = _ := by simp_rw [tsum_add]
    _ ≤ _ := add_le_add hX hY
    _ = ENNReal.ofReal (P * a + Real.sqrt Q * b) := by
      rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hc3, ← ENNReal.ofReal_mul hc4,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      have hQs : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
      rw [hl]
      have e1 : b / Real.sqrt Q / 2 * Q = Real.sqrt Q * b / 2 := by
        set r := Real.sqrt Q
        have hQ' : Q = r ^ 2 := hQs.symm
        rw [hQ']; field_simp
      have e2 : 1 / (2 * (b / Real.sqrt Q)) * b ^ 2 = Real.sqrt Q * b / 2 := by
        field_simp
      rw [e1, e2]; ring

/-- The column inequality behind the rerooted mean: for a fixed right shape, the mean of the
nonnegative difference plus the present mass is at most the covariance majorant plus the earlier
mass. -/
private theorem column_le {ι : Type*} (ws wt : ι → ℝ) (m dif : ι → ι → ℝ) (F : ι → ℝ) (C : ι)
    (hws : ∀ D, 0 ≤ ws D) (hwt : ∀ C, 0 ≤ wt C) (hm : ∀ D C, 0 ≤ m D C)
    (hdif : ∀ A C, 0 ≤ wt A * wt C * dif A C)
    (hsumS : 0 < wt C → Summable (fun D => ws D * m D C))
    (hsumT : 0 < wt C → Summable (fun A => wt A * m A C))
    (hreroot : 0 < wt C → Summable (fun D => ws D * m D C * F D) ∧
       HasSum (fun A => wt A * dif A C) ((∑' D, ws D * m D C * F D) - ∑' A, wt A * m A C)) :
    ∑' A, ENNReal.ofReal (wt A * wt C * dif A C) +
        ∑' A, ENNReal.ofReal (wt A * wt C * m A C) ≤
      ∑' D, ENNReal.ofReal (wt C * (ws D * m D C * |F D - 1|)) +
        ∑' D, ENNReal.ofReal (ws D * wt C * m D C) := by
  rcases (hwt C).eq_or_lt with h | h
  · simp [← h]
  obtain ⟨hsF, hR⟩ := hreroot h
  have hsS := hsumS h
  have hsT := hsumT h
  set R := (∑' D, ws D * m D C * F D) - ∑' A, wt A * m A C
  have hRn : 0 ≤ R := hR.nonneg fun A => by
    have := hdif A C
    rw [mul_right_comm] at this
    exact nonneg_of_mul_nonneg_left (by linarith) h
  -- the three columns as extended reals
  have e1 : ∑' A, ENNReal.ofReal (wt A * wt C * dif A C) = ENNReal.ofReal (wt C * R) := by
    rw [← (hR.mul_left (wt C)).tsum_eq, ENNReal.ofReal_tsum_of_nonneg]
    · exact tsum_congr fun A => by ring_nf
    · intro A; have := hdif A C; nlinarith
    · exact (hR.mul_left (wt C)).summable
  have e2 : ∑' A, ENNReal.ofReal (wt A * wt C * m A C) =
      ENNReal.ofReal (wt C * ∑' A, wt A * m A C) := by
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg]
    · exact tsum_congr fun A => by ring_nf
    · intro A; have := hm A C; have := hws A; have := hwt A; positivity
    · exact hsT.mul_left _
  have e3 : ∑' D, ENNReal.ofReal (ws D * wt C * m D C) =
      ENNReal.ofReal (wt C * ∑' D, ws D * m D C) := by
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg]
    · exact tsum_congr fun A => by ring_nf
    · intro A; have := hm A C; have := hws A; positivity
    · exact hsS.mul_left _
  set u := ∑' D, ws D * m D C * (F D - 1)
  have hu : u = (∑' D, ws D * m D C * F D) - ∑' D, ws D * m D C := by
    rw [← hsF.tsum_sub hsS]
    exact tsum_congr fun D => by ring
  have hcov : ENNReal.ofReal (wt C * |u|) ≤
      ∑' D, ENNReal.ofReal (wt C * (ws D * m D C * |F D - 1|)) := by
    by_cases hs : Summable (fun D => ws D * m D C * (F D - 1))
    · have habs : ∀ D, |ws D * m D C * (F D - 1)| = ws D * m D C * |F D - 1| := fun D => by
        rw [abs_mul, abs_mul, abs_of_nonneg (hws D), abs_of_nonneg (hm D C)]
      have hsa : Summable (fun D => ws D * m D C * |F D - 1|) := by
        simpa only [habs] using hs.abs
      calc ENNReal.ofReal (wt C * |u|) ≤ ENNReal.ofReal (wt C * ∑' D, ws D * m D C * |F D - 1|) := by
            apply ENNReal.ofReal_le_ofReal
            apply mul_le_mul_of_nonneg_left _ h.le
            simpa only [habs, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
        _ = _ := by
            rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg]
            · intro D; have := hm D C; have := hws D; positivity
            · exact hsa.mul_left _
    · have : u = 0 := tsum_eq_zero_of_not_summable hs
      rw [this, abs_zero, mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  rw [e1, e2, e3]
  have hy : 0 ≤ wt C * ∑' A, wt A * m A C :=
    mul_nonneg h.le (tsum_nonneg fun A => mul_nonneg (hwt A) (hm A C))
  have hz : 0 ≤ wt C * ∑' D, ws D * m D C :=
    mul_nonneg h.le (tsum_nonneg fun A => mul_nonneg (hws A) (hm A C))
  calc ENNReal.ofReal (wt C * R) + ENNReal.ofReal (wt C * ∑' A, wt A * m A C)
      = ENNReal.ofReal (wt C * u + wt C * ∑' D, ws D * m D C) := by
        rw [← ENNReal.ofReal_add (mul_nonneg h.le hRn) hy]
        congr 1
        rw [hu]; ring
    _ ≤ ENNReal.ofReal (wt C * |u| + wt C * ∑' D, ws D * m D C) := by
        apply ENNReal.ofReal_le_ofReal
        gcongr
        exact le_abs_self u
    _ = ENNReal.ofReal (wt C * |u|) + ENNReal.ofReal (wt C * ∑' D, ws D * m D C) :=
        ENNReal.ofReal_add (by positivity) hz
    _ ≤ _ := by gcongr

/-- The rerooted mean bound: the mean of the nonnegative kernel difference is at most the
covariance bound plus the positive part of the mass increment. -/
theorem mean_bound_abstract {ι : Type*} (ws wt : ι → ℝ) (m p q dif : ι → ι → ℝ) (F : ι → ℝ)
    (P Q a b : ℝ) (hP : 0 < P) (hQ : 0 < Q) (ha : 0 ≤ a) (hb : 0 < b)
    (hws : ∀ D, 0 ≤ ws D) (hwt : ∀ C, 0 ≤ wt C)
    (hwt1 : ∑' C, ENNReal.ofReal (wt C) ≤ 1)
    (hp : ∀ D C, 0 ≤ p D C) (hq : ∀ D C, 0 ≤ q D C) (hm : ∀ D C, m D C = p D C + q D C)
    (hdif : ∀ A C, 0 ≤ wt A * wt C * dif A C)
    (hsumS : ∀ C, 0 < wt C → Summable (fun D => ws D * m D C))
    (hsumT : ∀ C, 0 < wt C → Summable (fun A => wt A * m A C))
    (hreroot : ∀ C, 0 < wt C → Summable (fun D => ws D * m D C * F D) ∧
       HasSum (fun A => wt A * dif A C) ((∑' D, ws D * m D C * F D) - ∑' A, wt A * m A C))
    (hSs : (∑' D, ∑' C, ENNReal.ofReal (ws D * wt C * m D C)) ≠ ⊤)
    (hSt : (∑' A, ∑' C, ENNReal.ofReal (wt A * wt C * m A C)) ≠ ⊤)
    (hplus : ∀ D, 0 < ws D →
      ∑' C, ENNReal.ofReal (wt C) * ENNReal.ofReal (p D C) ^ 2 ≤ ENNReal.ofReal (P ^ 2))
    (hminus : ∑' D, ∑' C, ENNReal.ofReal (ws D * wt C) * ENNReal.ofReal (q D C) ^ 2 ≤
      ENNReal.ofReal Q)
    (hF1 : ∑' D, ENNReal.ofReal (ws D) * ENNReal.ofReal |F D - 1| ≤ ENNReal.ofReal a)
    (hF2 : ∑' D, ENNReal.ofReal (ws D) * ENNReal.ofReal ((F D - 1) ^ 2) ≤
      ENNReal.ofReal (b ^ 2)) :
    ∑' A, ∑' C, ENNReal.ofReal (wt A * wt C * dif A C) ≤
      ENNReal.ofReal (P * a + Real.sqrt Q * b +
        max ((∑' D, ∑' C, ENNReal.ofReal (ws D * wt C * m D C)).toReal -
          (∑' A, ∑' C, ENNReal.ofReal (wt A * wt C * m A C)).toReal) 0) := by
  have hm0 : ∀ D C, 0 ≤ m D C := fun D C => by rw [hm]; exact add_nonneg (hp D C) (hq D C)
  have hE := covariance_bound ws wt p q F P Q a b hP hQ ha hb hws hwt hwt1 hp hq hplus hminus hF1 hF2
  simp only [← hm] at hE
  set Ss := ∑' D, ∑' C, ENNReal.ofReal (ws D * wt C * m D C)
  set St := ∑' A, ∑' C, ENNReal.ofReal (wt A * wt C * m A C)
  set X := ∑' A, ∑' C, ENNReal.ofReal (wt A * wt C * dif A C)
  have hcol := fun C => column_le ws wt m dif F C hws hwt hm0 hdif (hsumS C) (hsumT C) (hreroot C)
  have hsum : X + St ≤ ENNReal.ofReal (P * a + Real.sqrt Q * b) + Ss := by
    calc X + St = ∑' C, (∑' A, ENNReal.ofReal (wt A * wt C * dif A C) +
          ∑' A, ENNReal.ofReal (wt A * wt C * m A C)) := by
          rw [tsum_add]
          congr 1 <;> exact tsum_comm
      _ ≤ ∑' C, (∑' D, ENNReal.ofReal (wt C * (ws D * m D C * |F D - 1|)) +
          ∑' D, ENNReal.ofReal (ws D * wt C * m D C)) := tsum_le_tsum hcol
      _ = (∑' C, ∑' D, ENNReal.ofReal (wt C * (ws D * m D C * |F D - 1|))) + Ss := by
          rw [tsum_add]
          congr 1
          exact tsum_comm
      _ ≤ _ := by gcongr
  have hXtop : X ≠ ⊤ := by
    intro hX
    rw [hX, top_add] at hsum
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hSs⟩ (top_le_iff.mp hsum)
  have hreal := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hXtop, hSt⟩)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hSs⟩)).mpr hsum
  rw [ENNReal.toReal_add hXtop hSt, ENNReal.toReal_add ENNReal.ofReal_ne_top hSs,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  rw [← ENNReal.ofReal_toReal hXtop]
  apply ENNReal.ofReal_le_ofReal
  have := le_max_left (Ss.toReal - St.toReal) 0
  linarith

end Z6.Auxiliary2341
