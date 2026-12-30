module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux3
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux8
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux9

/-! # Backward transport of the mixed kernel, conditional on op:mixed and eq:mixed-mass -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary2341

private theorem scalar_T1 {C₁ s r E h : ℝ} (hC₁ : 0 < C₁) (hs : 0 < s) (hr : 0 < r)
    (hE : 1 + h ≤ E) (hh : 0 < h) :
    C₁ * s ^ 3 * (2 * r * h) ≤ 2 * C₁ * (E ^ 4 * s ^ 3 * r) := by
  have hE1 : 1 ≤ E := by linarith
  have h4 : h ≤ E ^ 4 := (show h ≤ E by linarith).trans (le_self_pow₀ hE1 (by norm_num))
  have e : C₁ * s ^ 3 * (2 * r * h) = 2 * C₁ * (s ^ 3 * r) * h := by ring
  have e2 : 2 * C₁ * (E ^ 4 * s ^ 3 * r) = 2 * C₁ * (s ^ 3 * r) * E ^ 4 := by ring
  rw [e, e2]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

private theorem scalar_T2 {C₁ N γ s r E h g : ℝ} (hC₁ : 0 < C₁) (hN : 0 < N)
    (hγ : 0 < γ) (hs : 0 < s) (hr : 0 < r) (hE : 1 + h ≤ E) (hh : 0 < h)
    (hγr : γ * r ≤ s ^ 3) (hg : 0 < g) (hsg : s ≤ 3 / 2 * g) :
    (Real.sqrt C₁ * E ^ 2 * s * r) * (N * (2 * r * h) / g) ≤
      3 * N * Real.sqrt C₁ / γ * (E ^ 4 * s ^ 3 * r) := by
  have hE1 : 1 ≤ E := by linarith
  have hE2h : E ^ 2 * h ≤ E ^ 4 := by
    calc E ^ 2 * h ≤ E ^ 2 * E := by gcongr; linarith
      _ = E ^ 3 := by ring
      _ ≤ E ^ 4 := pow_le_pow_right₀ hE1 (by norm_num)
  have e : (Real.sqrt C₁ * E ^ 2 * s * r) * (N * (2 * r * h) / g) =
      2 * N * Real.sqrt C₁ * (E ^ 2 * h) * r ^ 2 * (s / g) := by
    field_simp
  rw [e]
  have hsg' : s / g ≤ 3 / 2 := by rw [div_le_iff₀ hg]; linarith
  have hr2 : r ^ 2 ≤ s ^ 3 * r / γ := by
    rw [le_div_iff₀ hγ]
    calc r ^ 2 * γ = (γ * r) * r := by ring
      _ ≤ s ^ 3 * r := mul_le_mul_of_nonneg_right hγr hr.le
  have hsq : 0 < Real.sqrt C₁ := Real.sqrt_pos.2 hC₁
  calc 2 * N * Real.sqrt C₁ * (E ^ 2 * h) * r ^ 2 * (s / g)
      ≤ 2 * N * Real.sqrt C₁ * E ^ 4 * (s ^ 3 * r / γ) * (3 / 2) := by
        gcongr
    _ = 3 * N * Real.sqrt C₁ / γ * (E ^ 4 * s ^ 3 * r) := by field_simp

private theorem scalar_T3 {C₁ γ s r E h ε : ℝ} (hC₁ : 0 < C₁)
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1) (hr : 0 < r) (hE : 1 + h ≤ E) (hh : 0 < h)
    (hε : 0 ≤ ε) (hγr : γ * r ≤ s ^ 3) :
    C₁ * (s ^ 4 * ε + s ^ 4 * (1 + h) * r * E + s ^ 2 * r ^ 2 * E ^ 3 +
      s * h * r ^ 2 * E ^ 2) ≤
      C₁ * (E ^ 4 * s ^ 4 * ε) + 3 * C₁ * (1 + 1 / γ) * (E ^ 4 * s ^ 3 * r) := by
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hr2 : r ^ 2 ≤ s ^ 3 * r / γ := by
    rw [le_div_iff₀ hγ]
    calc r ^ 2 * γ = (γ * r) * r := by ring
      _ ≤ s ^ 3 * r := mul_le_mul_of_nonneg_right hγr hr.le
  have hs4 : s ^ 4 ≤ s ^ 3 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
  have hs5 : s ^ 5 ≤ s ^ 3 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
  have hE24 : E ^ 2 ≤ E ^ 4 := pow_le_pow_right₀ hE1 (by norm_num)
  have hE34 : E ^ 3 ≤ E ^ 4 := pow_le_pow_right₀ hE1 (by norm_num)
  have hE2h : E ^ 2 * h ≤ E ^ 3 := by
    calc E ^ 2 * h ≤ E ^ 2 * E := by gcongr; linarith
      _ = E ^ 3 := by ring
  set A := E ^ 4 * s ^ 3 * r with hA
  set B := E ^ 4 * s ^ 4 * ε with hB
  have a1 : s ^ 4 * ε ≤ B := by
    rw [hB, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hE1)
  have a2 : s ^ 4 * (1 + h) * r * E ≤ A := by
    rw [hA]
    calc s ^ 4 * (1 + h) * r * E ≤ s ^ 3 * E * r * E := by gcongr
      _ = E ^ 2 * s ^ 3 * r := by ring
      _ ≤ E ^ 4 * s ^ 3 * r := by gcongr
  have a3 : s ^ 2 * r ^ 2 * E ^ 3 ≤ A / γ := by
    rw [hA]
    calc s ^ 2 * r ^ 2 * E ^ 3 ≤ s ^ 2 * (s ^ 3 * r / γ) * E ^ 4 := by gcongr
      _ = s ^ 5 * r * E ^ 4 / γ := by ring
      _ ≤ s ^ 3 * r * E ^ 4 / γ := by gcongr
      _ = E ^ 4 * s ^ 3 * r / γ := by ring
  have a4 : s * h * r ^ 2 * E ^ 2 ≤ A / γ := by
    rw [hA]
    calc s * h * r ^ 2 * E ^ 2 = s * r ^ 2 * (E ^ 2 * h) := by ring
      _ ≤ s * (s ^ 3 * r / γ) * E ^ 3 := by gcongr
      _ ≤ s * (s ^ 3 * r / γ) * E ^ 4 := by gcongr
      _ = s ^ 4 * r * E ^ 4 / γ := by ring
      _ ≤ s ^ 3 * r * E ^ 4 / γ := by gcongr
      _ = E ^ 4 * s ^ 3 * r / γ := by ring
  have hA0 : 0 ≤ A := by positivity
  calc C₁ * (s ^ 4 * ε + s ^ 4 * (1 + h) * r * E + s ^ 2 * r ^ 2 * E ^ 3 +
      s * h * r ^ 2 * E ^ 2) ≤ C₁ * (B + A + A / γ + A / γ) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₁.le
    _ ≤ C₁ * B + 3 * C₁ * (1 + 1 / γ) * A := by
        have e : C₁ * B + 3 * C₁ * (1 + 1 / γ) * A =
            C₁ * (B + A + A / γ + A / γ) + (2 * (C₁ * A) + C₁ * (A / γ)) := by ring
        rw [e]
        have : 0 ≤ C₁ * A := by positivity
        have : 0 ≤ C₁ * (A / γ) := by positivity
        linarith

private theorem scalar_inner {C₁ N γ s r E h ε M g : ℝ} (hC₁ : 0 < C₁) (hN : 0 < N)
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1) (hr : 0 < r) (hE : 1 + h ≤ E) (hh : 0 < h)
    (hε : 0 ≤ ε) (hγr : γ * r ≤ s ^ 3) (hg : 0 < g) (hsg : s ≤ 3 / 2 * g)
    (hM : M ≤ C₁ * (s ^ 4 * ε + s ^ 4 * (1 + h) * r * E + s ^ 2 * r ^ 2 * E ^ 3 +
      s * h * r ^ 2 * E ^ 2)) :
    C₁ * s ^ 3 * (2 * r * h) + (Real.sqrt C₁ * E ^ 2 * s * r) * (N * (2 * r * h) / g) + M ≤
      ((5 * C₁ + 3 * N * Real.sqrt C₁) * (1 + 1 / γ)) * E ^ 4 * (s ^ 3 * r + s ^ 4 * ε) := by
  have h1 := scalar_T1 hC₁ hs hr hE hh
  have h2 := scalar_T2 hC₁ hN hγ hs hr hE hh hγr hg hsg
  have h3 := hM.trans (scalar_T3 hC₁ hγ hs hs1 hr hE hh hε hγr)
  set A := E ^ 4 * s ^ 3 * r with hA
  set B := E ^ 4 * s ^ 4 * ε with hB
  set u := 1 / γ with hu
  set v := N * Real.sqrt C₁ with hv
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have e1 : ((5 * C₁ + 3 * N * Real.sqrt C₁) * (1 + 1 / γ)) * E ^ 4 * (s ^ 3 * r + s ^ 4 * ε) =
      (5 * C₁ + 3 * v) * (1 + u) * A + (5 * C₁ + 3 * v) * (1 + u) * B := by
    rw [hA, hB, hu, hv]; ring
  have e2 : 3 * N * Real.sqrt C₁ / γ * A = 3 * v * u * A := by rw [hu, hv]; ring
  rw [e1]
  rw [e2] at h2
  have k1 : C₁ * B ≤ (5 * C₁ + 3 * v) * (1 + u) * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB0
    have : (5 * C₁ + 3 * v) * (1 + u) = C₁ + (4 * C₁ + 3 * v + 5 * C₁ * u + 3 * v * u) := by
      ring
    rw [this]
    have : 0 ≤ 4 * C₁ + 3 * v + 5 * C₁ * u + 3 * v * u := by positivity
    linarith
  have k2 : 2 * C₁ * A + 3 * v * u * A + 3 * C₁ * (1 + u) * A ≤ (5 * C₁ + 3 * v) * (1 + u) * A := by
    have : (5 * C₁ + 3 * v) * (1 + u) * A =
        2 * C₁ * A + 3 * v * u * A + 3 * C₁ * (1 + u) * A + (2 * C₁ * u + 3 * v) * A := by ring
    rw [this]
    have : 0 ≤ (2 * C₁ * u + 3 * v) * A := by positivity
    linarith
  linarith

private theorem scalar_gamma {c G d : ℝ} (hc : 0 < c) (hcd : c * d ^ (0.287 : ℝ) ≤ G)
    (hd : 0 < d) (hd1 : d ≤ 1) :
    c * Real.sqrt c * Real.sqrt d ≤ G * Real.sqrt G := by
  set u := d ^ (0.287 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hd _
  have hd3 : d ≤ u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
      _ ≤ d ^ ((0.287 : ℝ) * ((3 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  have hsu : Real.sqrt (u ^ 3) = u * Real.sqrt u := by
    rw [show u ^ 3 = u ^ 2 * u by ring, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu0.le]
  have h1 : Real.sqrt d ≤ u * Real.sqrt u := hsu ▸ Real.sqrt_le_sqrt hd3
  calc c * Real.sqrt c * Real.sqrt d ≤ c * Real.sqrt c * (u * Real.sqrt u) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (c * u) * Real.sqrt (c * u) := by rw [Real.sqrt_mul hc.le]; ring
    _ ≤ G * Real.sqrt G :=
        mul_le_mul hcd (Real.sqrt_le_sqrt hcd) (Real.sqrt_nonneg _)
          ((mul_pos hc hu0).le.trans hcd)

/-- The scalar step: the rerooted mean bound, with the plus row bound
`P = C₁ G^(3/2)`, the minus Hilbert-Schmidt bound `Q = C₁ e^(4h) G d`, the window bounds
`a = 2 √d h`, `b = N 2 √d h / √G_s` and the mass increment bound, is at most
`Cst e^(4h) (G^(3/2) √d + G² ε)`. -/
theorem scalar_step {C₁ N c G Gs d h ε M : ℝ} (hC₁ : 0 < C₁) (hN : 0 < N) (hc : 0 < c)
    (hG1 : G ≤ 1) (hGs : 0 < Gs) (hGGs : G ≤ 2 * Gs) (hcd : c * d ^ (0.287 : ℝ) ≤ G)
    (hd : 0 < d) (hd1 : d ≤ 1) (hh : 0 < h) (hε : 0 ≤ ε)
    (hM : M / G ^ 3 ≤ C₁ * (ε / G + (1 + h) * Real.sqrt d / (G * Real.exp (-h)) +
      d / (G ^ 2 * Real.exp (-h) ^ 3) + h * d / (G ^ (5 / 2 : ℝ) * Real.exp (-h) ^ 2))) :
    C₁ * G ^ (3 / 2 : ℝ) * (2 * Real.sqrt d * h) +
        Real.sqrt (C₁ * Real.exp (4 * h) * G * d) * (N * (2 * Real.sqrt d * h) / Real.sqrt Gs) +
        M ≤
      ((5 * C₁ + 3 * N * Real.sqrt C₁) * (1 + 1 / (c * Real.sqrt c))) * Real.exp (4 * h) *
        (G * Real.sqrt G * Real.sqrt d + G ^ 2 * ε) := by
  have hG0 : 0 < G := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hd _)) hcd
  have hγ := scalar_gamma hc hcd hd hd1
  have hγ0 : 0 < c * Real.sqrt c := mul_pos hc (Real.sqrt_pos.2 hc)
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ G = s ^ 2 :=
    ⟨Real.sqrt G, Real.sqrt_pos.2 hG0, (Real.sq_sqrt hG0.le).symm⟩
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ d = r ^ 2 :=
    ⟨Real.sqrt d, Real.sqrt_pos.2 hd, (Real.sq_sqrt hd.le).symm⟩
  rw [Real.sqrt_sq hs.le, Real.sqrt_sq hr.le] at hγ
  rw [Real.sqrt_sq hr.le] at hM
  rw [Real.sqrt_sq hs.le, Real.sqrt_sq hr.le]
  set E := Real.exp h with hE
  have hE1 : 1 + h ≤ E := by linarith [Real.add_one_le_exp h]
  have hE0 : 0 < E := Real.exp_pos h
  have hneg : Real.exp (-h) = E⁻¹ := Real.exp_neg h
  have h4 : Real.exp (4 * h) = E ^ 4 := by
    rw [hE, ← Real.exp_nat_mul]; norm_num
  have hp3 : (s ^ 2) ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]; norm_num
  have hp5 : (s ^ 2) ^ (5 / 2 : ℝ) = s ^ 5 := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]; norm_num
  have hsqQ : Real.sqrt (C₁ * E ^ 4 * s ^ 2 * r ^ 2) = Real.sqrt C₁ * E ^ 2 * s * r := by
    rw [show C₁ * E ^ 4 * s ^ 2 * r ^ 2 = (Real.sqrt C₁ * E ^ 2 * s * r) ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₁.le]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hneg, hp5] at hM
  rw [h4, hp3, hsqQ]
  have hs1 : s ≤ 1 :=
    (pow_le_pow_iff_left₀ hs.le zero_le_one two_ne_zero).1 (by rw [one_pow]; exact hG1)
  have hg : 0 < Real.sqrt Gs := Real.sqrt_pos.2 hGs
  have hsg : s ≤ 3 / 2 * Real.sqrt Gs := by
    refine (pow_le_pow_iff_left₀ hs.le (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hGs.le]
    linarith
  have hM' : M ≤ C₁ * (s ^ 4 * ε + s ^ 4 * (1 + h) * r * E + s ^ 2 * r ^ 2 * E ^ 3 +
      s * h * r ^ 2 * E ^ 2) := by
    have := (div_le_iff₀ (by positivity)).1 hM
    refine this.trans (le_of_eq ?_)
    field_simp
  calc _ ≤ ((5 * C₁ + 3 * N * Real.sqrt C₁) * (1 + 1 / (c * Real.sqrt c))) * E ^ 4 *
        (s ^ 3 * r + s ^ 4 * ε) := scalar_inner hC₁ hN hγ0 hs hs1 hr hE1 hh hε
          (by linarith) hg hsg hM'
    _ = _ := by ring

end Z6.Auxiliary2341

namespace Z6

set_option linter.unusedVariables false in
/-- The conditional form: the premises are the statements of op:mixed and eq:mixed-mass, in this
order. The first premise is used at the target's `δ M c₀ K K'` (its frequency-zero decomposition
and its mass conjunct); the second premise is not needed, since the first already carries the mass
increment. -/
theorem backward_transport_mixed_kernel_comparison_of_inputs
    (h_mixed_attachment_kernel_decomposition : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let h := flowTime L β - flowTime L βs
        let d := flowLambda L β
        h ≤ Real.log (1 / d) / 2 →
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
        let ϑ := Real.exp (-h)
        let D (A : Shape) := attachRate L βs 1 A.1
        let U (A : Shape) := ((seedSpatialMoment L βs β 0 A.1).toReal - ϑ) / (1 - ϑ)
        let q := 1 + ϑ / 4
        let law := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
        let good (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
          let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B ≤ q
          let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
            p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
          ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ U E ≤ 2 ∧ Relation.ReflTransGen edge B E
        let plusContact (A C : Shape) :=
          if D A ≤ 2 ∧ D C ≤ 2 ∧ attachRate L β 1 C.1 ≤ 2 then
            ∑' u : Site, ∑' v : Site, attachWeight L A.1 u * (law {p | good A C u v p}).toReal * attachWeight L C.1 v
          else 0
        let plus (k : UnitAddTorus (Fin 6)) (A C : Shape) :=
          (∑' z : Site, mFourier z k * (plusContact A (shift C z) : ℂ)) /
            ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)
        let minus k (A B : Shape) := mixed β k A B - plus k A B
        let nrm (b : ℝ≥0) (f : Shape →₀ ℂ) := Real.sqrt (f.sum fun A z => w b A * ‖z‖ ^ 2)
        let op (s t : ℝ≥0) (J : Shape → Shape → ℂ) : ℝ≥0∞ := ⨆ f : Shape →₀ ℂ, ⨆ g : Shape →₀ ℂ,
          ‖f.sum (fun A z => g.sum fun B y => (w s A * w t B : ℝ) • (conj z * J A B * y))‖ₑ /
            ENNReal.ofReal (nrm s f * nrm t g)
        let hsSq (s t : ℝ≥0) (J : Shape → Shape → ℂ) := ∑' A, ∑' B,
          ENNReal.ofReal (w s A * w t B) * ‖J A B‖ₑ ^ 2
        let S (s t : ℝ≥0) := ∑' A, ∑' B, ENNReal.ofReal (w s A * w t B * (mixed t 0 A B).re)
        (∀ k, (∀ A B, mixed β k A B = plus k A B + minus k A B ∧
                 ‖plus k A B‖ ≤ (plus 0 A B).re ∧ ‖minus k A B‖ ≤ (minus 0 A B).re) ∧
           op βs β (plus k) ≤ ENNReal.ofReal (C * flowG L β ^ 2) ∧
           (∀ A, 0 < w βs A → (∑' B, ENNReal.ofReal (w β B) * ‖plus k A B‖ₑ ^ 2) ≤
              ENNReal.ofReal ((C * flowG L β ^ (3 / 2 : ℝ)) ^ 2)) ∧
           hsSq βs β (minus k) ≤ ENNReal.ofReal (C * Real.exp (4 * h) * flowG L β * d)) ∧
        let G := flowG L β
        S βs β < ⊤ ∧ S β β < ⊤ ∧ boundaryMass L β < ⊤ ∧
        max ((S βs β).toReal - (S β β).toReal) 0 / G ^ 3 ≤
          C * ((boundaryMass L β).toReal / G + (1 + h) * Real.sqrt d / (G * ϑ) +
            d / (G ^ 2 * ϑ ^ 3) + h * d / (G ^ (5 / 2 : ℝ) * ϑ ^ 2)))
    (h_mixed_contact_mass_increment : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let h := flowTime L β - flowTime L βs
        let d := flowLambda L β
        h ≤ Real.log (1 / d) / 2 →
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
        let S (s t : ℝ≥0) := ∑' A, ∑' B, ENNReal.ofReal (w s A * w t B * (mixed t 0 A B).re)
        let ϑ := Real.exp (-h)
        let G := flowG L β
        S βs β < ⊤ ∧ S β β < ⊤ ∧ boundaryMass L β < ⊤ ∧
        max ((S βs β).toReal - (S β β).toReal) 0 / G ^ 3 ≤
          C * ((boundaryMass L β).toReal / G + (1 + h) * Real.sqrt d / (G * ϑ) +
            d / (G ^ 2 * ϑ ^ 3) + h * d / (G ^ (5 / 2 : ℝ) * ϑ ^ 2)))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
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
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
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
    ∀ k, ((∃ c > (0 : ℝ), ∀ b ∈ Set.Icc βs β, c ≤ phi L b k ∧ op b k (both b k) ≤ 1 / 16) ∨
      (∀ b ∈ Set.Icc βs β, op b k (B b) ≤ 1 / 16)) →
    boundaryMass L β < ⊤ ∧ (∀ A C, 0 < w β A → 0 < w β C →
      ‖diff k A C‖ ≤ (diff 0 A C).re ∧ (diff 0 A C).re ≤ flowG L β * attachRate L β 1 C.1) ∧
      hsSq β β (diff k) ≤ ENNReal.ofReal (flowG L β ^ 4 * C * Real.exp (4 * h) *
        (Real.sqrt (d / flowG L β ^ 3) + (boundaryMass L β).toReal / flowG L β)) := by
  obtain ⟨C₁, hC₁, L₁, H1⟩ := h_mixed_attachment_kernel_decomposition δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨N, hN, c, hc, L₂, W⟩ := Auxiliary2341.window_facts δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨c', hc', L₃, Hs⟩ := Auxiliary2341.hsSq_of_mean_bound_history δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = (5 * C₁ + 3 * N * Real.sqrt C₁) * (1 + 1 / (c * Real.sqrt c)) :=
    ⟨_, rfl⟩
  have hCst0 : 0 ≤ Cst := by rw [hCst]; positivity
  refine ⟨2 * Cst + 2 / Real.sqrt c', by positivity, max L₁ (max L₂ (max L₃ 1)), ?_⟩
  intro L hL T hT βs β hst hβ hs0 hsT h d hlog Site Shape shift term mixed anchor hanchor w Mark
    size op B perp left both law present occurs coeff back hsSq diff k _hk
  have hL₁ : L ≥ L₁ := le_trans (le_max_left _ _) hL
  have hL₂ : L ≥ L₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL₃ : L ≥ L₃ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hL
  have hL1 : 1 ≤ L :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hL
  obtain ⟨hk0, hSs, hSt, hbm, hmass⟩ := H1 L hL₁ T hT βs β hst hβ hs0 hsT hlog anchor hanchor
  obtain ⟨hdec, -, hrow, hhs⟩ := hk0 0
  obtain ⟨hd, -, hh, hcd, hGs, hGGs, hfin, hF1, hF2⟩ := W L hL₂ T hT βs β hst hβ hs0 hsT hlog
  have hG := flowG_flowV_bounds hL1 hβ
  refine ⟨hbm, fun A C hA hC => Auxiliary2341.pointwise_diff_bound hL1 hst hβ anchor hanchor k A C hA hC,
    ?_⟩
  have hd1 : d ≤ 1 := by
    have h0 : 0 ≤ Real.log (1 / d) := by linarith
    have : 1 ≤ 1 / d := by
      by_contra hlt
      have := Real.log_neg (by positivity) (lt_of_not_ge hlt)
      linarith
    rwa [le_div_iff₀ hd, one_mul] at this
  have hmean := Auxiliary2341.mean_bound_mixed hL1 hst hβ anchor hanchor _ _
    (C₁ * flowG L β ^ (3 / 2 : ℝ)) (C₁ * Real.exp (4 * h) * flowG L β * d)
    (2 * Real.sqrt d * h) (N * (2 * Real.sqrt d * h) / Real.sqrt (flowG L βs))
    (by have := hG.1; positivity) (by have := hG.1; positivity) (by positivity)
    (by have := Real.sqrt_pos.2 hd; have := Real.sqrt_pos.2 hGs; positivity)
    hdec hrow hhs hSs hSt hfin hF1 hF2
  have hscalar := Auxiliary2341.scalar_step hC₁ hN hc hG.2.1 hGs hGGs hcd hd hd1 hh
    ENNReal.toReal_nonneg hmass
  rw [← hCst] at hscalar
  exact Hs L hL₃ T hT βs β hst hβ hs0 hsT hlog Cst hCst0 anchor hanchor
    (hmean.trans (ENNReal.ofReal_le_ofReal hscalar)) k

end Z6
