module

public import Mathlib
public import Z6.Proofs.AlternatingOpenPathMassUpperAux
public import Z6.Proofs.AlternatingOpenPathMassUpperAux2
public import Z6.Proofs.AlternatingOpenPathMassUpper
public import Z6.Proofs.IndividualOpenPathLawsOnHistoryUpAux

/-!
# Alternating open-path masses at a history window point

Helper module of cyc:open-path#on-history.

The proof on the stopped history bounds the mean of the second attachment rate by one, using the
sign of `vRate` on the stopped history. On the history window only `|vRate| ≤ C₀ j` is available, so
the envelope bounds are proved with that mean at most `1 + q` (structure `CtrlH`), at the cost of
one more power of `1 + q`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2787
noncomputable section

open Auxiliary2985.AlternatingOpenPathMassUpper Auxiliary93

section Envelope

variable {L : ℕ} {b : ℝ≥0} {n : ℕ} {f g : V} {q : ℝ≥0∞}

/-- The envelope controls of `Control`, with the mean of the second rate at most `1 + q`. -/
structure CtrlH (L : ℕ) (b : ℝ≥0) (q : ℝ≥0∞) : Prop where
  d0 : avg L b (D L b 0) ≤ 1
  d1 : avg L b (D L b 1) ≤ 1 + q
  small : avg L b (slack L b) ≤ q
  row : invG L b * avg L b (slack L b) ≤ q
  vol : invG L b * avg L b (z L b * err L b) ≤ q

theorem one_add_sq_ge (q : ℝ≥0∞) : 1 + q + q ≤ (1 + q) ^ 2 :=
  le_self_add.trans_eq (by ring : 1 + q + q + q ^ 2 = (1 + q) ^ 2)

theorem one_add_le_sq (q : ℝ≥0∞) : 1 + q ≤ (1 + q) ^ 2 :=
  le_self_add.trans (one_add_sq_ge q)

variable (h : Valid L b) (H : CtrlH L b q)
include h H

theorem block_slack_h (j : ℕ) (hj : j ≤ 1) :
    B L b j (slack L b) ≤ q • D L b j := by
  intro A
  refine (bcap h hj (inv_slack h) A).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_left H.row _

theorem bEnv_h : B L b 0 (env L b) ≤ (1 + q) • env L b := by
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
  exact add_le_add hb ((block_slack_h h H 0 (Nat.zero_le 1)).trans
    fun A => mul_le_mul_right (dEnv A) q)

theorem vec_h (hf : f ≤ env L b) (k : ℕ) :
    (B L b 0)^[k] f ≤ (1 + q)^k • env L b := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_smul]
    refine (bmono _ ih).trans ?_
    rw [bscale]
    exact fun A => mul_le_mul_right (bEnv_h h H A) _

theorem endEnv_h (j : ℕ) (hj : j ≤ 1) :
    avg L b (D L b j * env L b) ≤ (1 + q) ^ 2 := by
  rw [env, mul_add, mul_one, aadd]
  refine (add_le_add (b := 1 + q) ?_ (le_trans (amono (g := invG L b • slack L b) fun A =>
    mul_le_mul_left (Dle h j A) _) ?_)).trans (one_add_sq_ge q)
  · interval_cases j
    · exact H.d0.trans le_self_add
    · exact H.d1
  rw [ascale]
  exact H.row

theorem marked_one_h : avg L b (B L b 1 1) ≤ (1 + q) ^ 2 := by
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
  exact (add_le_add H.d1 H.vol).trans (one_add_sq_ge q)

theorem markEnv_h : avg L b (env L b * B L b 1 (env L b)) ≤ (1 + q) ^ 4 := by
  have hs := block_slack_h h H 1 le_rfl
  have hx : avg L b (slack L b * B L b 1 1) ≤ q * (1 + q) := by
    rw [flip h (inv_slack h) inv_one, one_mul]
    refine (amono hs).trans ?_
    rw [ascale]
    exact mul_le_mul_right H.d1 q
  have hy : avg L b (env L b * B L b 1 (slack L b)) ≤ q * (1 + q) ^ 2 := by
    refine (amono (mul_le_mul_right hs (env L b))).trans ?_
    rw [mul_comm, smul_mul_assoc, ascale]
    exact mul_le_mul_right (endEnv_h h H 1 le_rfl) _
  nth_rw 2 [env]
  rw [badd, mul_add, aadd]
  refine (add_le_add (b := (1 + q) ^ 2 + q * (1 + q)) ?_ hy).trans ?_
  · rw [env, add_mul, one_mul, aadd]
    exact add_le_add (marked_one_h h H) hx
  calc
    _ ≤ (1 + q) ^ 2 + q * (1 + q) + q * (1 + q) ^ 2 + (q + q ^ 2) * (2 * q + q ^ 2) :=
      le_self_add
    _ = _ := by ring

theorem plain_bound_h (hf : f ≤ env L b) (hg : avg L b (g * env L b) ≤ (1 + q) ^ 2)
    (k : ℕ) : avg L b (g * (B L b 0)^[k] f) ≤ (1 + q) ^ (k + 2) := by
  refine (amono (mul_le_mul_right (vec_h h H hf k) g)).trans ?_
  rw [mul_comm, smul_mul_assoc, ascale, mul_comm (env L b), pow_add]
  exact mul_le_mul_right hg _

theorem mark_bound_h (hf : f ≤ env L b) (hi : InvF f) (k m : ℕ) :
    avg L b (f * (B L b 0)^[k] (B L b 1 ((B L b 0)^[m] f))) ≤ (1 + q) ^ (k + m + 4) := by
  rw [iter_flip h hi (Bi _ (iter_inv hi m))]
  refine (amono (mul_le_mul' (vec_h h H hf k) (bmono 1 (vec_h h H hf m)))).trans ?_
  rw [bscale, smul_mul_assoc, mul_smul_comm, ascale, ascale, pow_add, pow_add, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (markEnv_h h H) _) _

theorem finish_paths_h (hn : 2 ≤ n) (heven : Even n) (R : ℝ)
    (hr : ∀ (a : ℝ≥0∞) (i : ℕ), i ≤ n + 4 → a ≤ (1 + q) ^ i → a.toReal ≤ R) :
    ∀ oddStart : Bool,
    let g := ContactGraph.path n oddStart
    let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
    let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
    exposureIe L b g root baseMarks (fun _ _ _ _ => 1) ≤ R ∧
    ∀ jp : Fin g.n, g.odd jp = true →
      exposureIe L b g root (markVector [root, Fin.last n, jp]) (fun _ _ _ _ => 1) ≤ R := by
  have hn2 := Nat.even_iff.mp heven
  have hd := endpoint h (Nat.zero_le 1)
  have h1 := endpoint h (j := 1) le_rfl
  intro o
  cases o
  · refine ⟨?_, ?_⟩
    · have he : avg L b (1 * env L b) ≤ (1 + q) ^ 2 := by
        rw [one_mul, env, aadd, mass h]
        exact (add_le_add le_rfl H.small).trans (one_add_le_sq q)
      exact (even_alt h hn2).trans_le (hr _ (n / 2 + 2) (by omega)
        (plain_bound_h h H oneEnv he (n / 2)))
    · intro j hj
      have hj' : j.val % 2 = 1 := by simpa [ContactGraph.path] using hj
      have hjn : j.val < n + 1 := j.isLt
      have hm := even_mark h hn2 j hj'
      exact hm.trans_le (hr _ (j.val / 2 + (n - j.val) / 2 + 4) (by omega)
        (mark_bound_h h H oneEnv inv_one _ _))
  · have hp := odd_alt h hn2 hn
    refine ⟨hp.trans_le (hr _ (n / 2 - 1 + 2) (by omega)
      (plain_bound_h h H dEnv (endEnv_h h H 0 (Nat.zero_le 1)) _)), ?_⟩
    intro j hj
    have hj' : j.val % 2 = 0 := by
      have : j.val % 2 ≠ 1 := by simpa [ContactGraph.path] using hj
      omega
    have hjn : j.val < n + 1 := j.isLt
    by_cases he : j = ⟨0, Nat.zero_lt_succ n⟩ ∨ j = Fin.last n
    · have hm := odd_end h hn2 hn j he
      exact hm.trans_le
        (hr _ (n / 2 - 1 + 2) (by omega) (plain_bound_h h H dEnv (endEnv_h h H 1 le_rfl) _))
    · have hm := odd_mark h hn2 j hj' (fun e => he (.inl (Fin.ext e)))
        (fun e => he (.inr (Fin.ext e)))
      exact hm.trans_le (hr _ (j.val / 2 - 1 + ((n - j.val) / 2 - 1) + 4) (by omega)
        (mark_bound_h h H dEnv hd.inv _ _))

end Envelope

section Point

variable {L : ℕ} {b : ℝ≥0}

/-- `control` of the plain proof with a free scale `d` in place of `lam`, and the mean of the
second rate at most `1 + d`. -/
theorem control_h (h : Valid L b) {c C d : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hd : 0 < d) (hd1 : d ≤ 1)
    (hg : c * d ^ (0.287 : ℝ) ≤ flowG L b)
    (hv : avg L b (z L b ^ 2) ≤ ENNReal.ofReal C)
    (he : eta1 L b ≤ ENNReal.ofReal d)
    (hm : volumeBiasedReal L b (finLift (attachRate L b 1)) = 1)
    (hm' : volumeBiasedReal L b (finLift (attachRate L b 2)) ≤ 1 + d) :
    CtrlH L b (ENNReal.ofReal ((6 + C) * (1 + c⁻¹) * d ^ (2e-5 / 4 : ℝ))) := by
  let s := ENNReal.ofReal (Real.sqrt d)
  have hs : s ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hd)).ne'
  have hs' : s ≠ ⊤ := ENNReal.ofReal_ne_top
  have hs1 : s ≤ 1 := ENNReal.ofReal_le_one.mpr (Real.sqrt_le_one.mpr hd1)
  have hsq : avg L b (err L b ^ 2) ≤ s ^ 2 := by
    unfold s
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hd.le]
    exact (err_sq h hm).trans he
  have hsla := slack_le h hs hs' hs1 hsq
  obtain ⟨h₁, h₂, h₃⟩ := scale_est hd hd1 hc hC hg
  have hdq : d ≤ (6 + C) * (1 + c⁻¹) * d ^ (2e-5 / 4 : ℝ) := by
    have h1 : d ≤ d ^ (2e-5 / 4 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hd hd1 (show (2e-5 / 4 : ℝ) ≤ 1 by norm_num)
    have h2 : (1 : ℝ) ≤ (6 + C) * (1 + c⁻¹) := by
      have : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
      nlinarith
    exact h1.trans (le_mul_of_one_le_left (by positivity) h2)
  refine ⟨?_, ?_, hsla.trans h₁, (mul_le_mul_right hsla _).trans h₂, ?_⟩
  · rw [avgD h]
    exact ENNReal.ofReal_le_one.mpr hm.le
  · rw [avgD h]
    refine (ENNReal.ofReal_le_ofReal hm').trans ?_
    rw [ENNReal.ofReal_add zero_le_one hd.le, ENNReal.ofReal_one]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hdq)
  exact (mul_le_mul_right ((young hs hs' hsq (z L b)).trans
    (mul_le_mul_right (add_le_add hv le_rfl) _)) _).trans h₃

/-- The alternating open-path masses at one history window point, with `j` in place of `lam`: the body
of the plain proof, with the block clauses `c₀ ≤ G`, `eta1 ≤ C₀ j` and `|vRate| ≤ C₀ j` in place
of the stopped entry history. -/
theorem alt_point (h_moment_generator : MomentGenPrem)
    (h_marked_attachment_means : MarkedMeansPrem)
    (n : ℕ) (hn : 2 ≤ n) (heven : Even n) {L : ℕ} {β : ℝ≥0} {j c₀ C₀ CH : ℝ}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hCH : 0 < CH) (hj : 0 < j) (hj1 : j ≤ 1 / (C₀ + 1))
    (hG : c₀ ≤ flowG L β) (heta : eta1 L β ≤ ENNReal.ofReal (C₀ * j))
    (hvr : |vRate L β| ≤ C₀ * j)
    (hs : ENNReal.ofReal (flowG L β ^ (-(3 : ℤ))) *
          volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2)) *
          (rootBracket L β (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * 1) /
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2)) ≤
          ENNReal.ofReal (CH * flowG L β ^ (-(3 : ℤ)))) :
    AltQ n ((1 + (6 + CH) * (1 + c₀⁻¹)) ^ (n + 4) * (C₀ + 1) ^ (2e-5 / 4 : ℝ)) L j β := by
  have h : Valid L β := ⟨hL, hβ⟩
  set d := (C₀ + 1) * j with hd_def
  have hd : 0 < d := by positivity
  have hd1 : d ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hj1
    calc d = j * (C₀ + 1) := mul_comm _ _
      _ ≤ 1 := hj1
  have hCd : C₀ * j ≤ d := by
    rw [hd_def, add_mul, one_mul]
    linarith
  have hg : c₀ * d ^ (0.287 : ℝ) ≤ flowG L β :=
    le_trans (mul_le_of_le_one_right hc₀.le (Real.rpow_le_one hd.le hd1 (by norm_num))) hG
  have he : eta1 L β ≤ ENNReal.ofReal d := heta.trans (ENNReal.ofReal_le_ofReal hCd)
  obtain ⟨-, hm₂, hm⟩ := h_marked_attachment_means L hL β hβ
  have hm' : volumeBiasedReal L β (finLift (attachRate L β 2)) ≤ 1 + d := by
    rw [hm₂]
    have := (abs_le.mp hvr).2
    linarith
  have hv₂ : avg L β (z L β ^ 2) ≤ ENNReal.ofReal CH :=
    moment_from_pair h hCH hm ((h_moment_generator L hL β hβ).2.2.1 (fun _ => 1)) hs
  have H := control_h h hc₀ hCH hd hd1 hg hv₂ he hm hm'
  set A := (6 + CH) * (1 + c₀⁻¹) with hA_def
  have hA : 0 < A := by positivity
  have hdp : d ^ (2e-5 / 4 : ℝ) = (C₀ + 1) ^ (2e-5 / 4 : ℝ) * j ^ (2e-5 / 4 : ℝ) :=
    Real.mul_rpow (by positivity) hj.le
  have hfin := finish_paths_h h H hn heven
    (1 + (1 + A) ^ (n + 4) * ((C₀ + 1) ^ (2e-5 / 4 : ℝ) * j ^ (2e-5 / 4 : ℝ)))
    (fun a i hi hle => by
      have := final_pow (n := n + 1) hA.le (Real.rpow_nonneg hd.le _)
        (Real.rpow_le_one hd.le hd1 (by norm_num)) a i (by omega) hle
      rw [hdp] at this
      exact this)
  intro oddStart g root baseMarks
  obtain ⟨hp, hmk⟩ := hfin oddStart
  exact ⟨hp.trans_eq (by ring), fun jp hjp => (hmk jp hjp).trans_eq (by ring)⟩

end Point

end
end Auxiliary2787
end Z6
