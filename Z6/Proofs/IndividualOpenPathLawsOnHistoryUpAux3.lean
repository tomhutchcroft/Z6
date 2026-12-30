module

public import Mathlib
public import Z6.Proofs.IndividualOpenPathLawsOnHistoryUpAux
import Z6.Proofs.IndividualGenuineMarkedPathBoundsOfInputsAux
import all Z6.Proofs.IndividualOpenPathLaws

/-!
# Upper bound of each marked path at a history window point

Helper module of cyc:open-path#on-history. At one window point: the genuine marked-path mass is its
cutoff version plus the small-piece part (`SmallPrem` at `Γ = gam n`), the cutoff version is at most
the alternating cutoff mass plus the boundary error (the positive sandwich), the alternating cutoff
mass is at most the alternating mass (`AltQ`), and the boundary error is bounded by the
shared-boundary bound. The cutoff exponent is `Γ log j / log lam`, so `lam` to it is `j ^ Γ`.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2787
noncomputable section

/-- The conclusion of `odd_first_path_shared_boundary_bound_on_history` at
`Γ = gam n`, at one window point. -/
abbrev BdQ (n : ℕ) (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
  let lam := flowLambda L β
  let G := flowG L β
  let cut := Auxiliary2762.gam n * Real.log j / Real.log lam
  ∀ oddStart : Bool,
  let g := ContactGraph.path n oddStart
  let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
  let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
  let marks : Option (Fin g.n) → Fin g.n → ℕ :=
    fun jp => jp.elim baseMarks (fun i => markVector [root, Fin.last n, i])
  ∀ jp : Option (Fin g.n),
    boundaryError L β g root (marks jp) cut ≤
      C * j ^ (1 - (30 * (n : ℝ) + 35) * Auxiliary2762.gam n) / Real.sqrt G

/-- The upper bound of each marked path at one window point. -/
theorem up_point (h_cutoff_cycle_positive_sandwich : SandwichPrem) (n : ℕ)
    {L : ℕ} {j : ℝ} {β : ℝ≥0} {c₀ Ca Cb Cs : ℝ} (hL : 1 ≤ L)
    (hc₀ : 0 < c₀) (hCa : 0 < Ca) (hCb : 0 < Cb) (hCs : 0 < Cs)
    (hj : 0 < j) (hj1 : j < 1) (hl : 0 < flowLambda L β) (hl1 : flowLambda L β < 1)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : c₀ ≤ flowG L β)
    (halt : AltQ n Ca L j β) (hbd : BdQ n Cb L j β)
    (hsmall : Auxiliary2762.SmallQ 3 n (Auxiliary2762.gam n) Cs L j β) :
    Auxiliary2762.UpQ n (Cs + Ca + Cb / Real.sqrt c₀) L j β := by
  classical
  let Γ : ℝ := Auxiliary2762.gam n
  let c : ℝ := Auxiliary2762.expo n
  let cut : ℝ := Γ * Real.log j / Real.log (flowLambda L β)
  have hlamcut : flowLambda L β ^ cut = j ^ Γ := Auxiliary2762.lam_pow_cut hl hl1 hj
  have hcut : 0 < cut := div_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (Auxiliary2762.gam_pos n) (Real.log_neg hj hj1)) (Real.log_neg hl hl1)
  let p := j ^ c
  have hp : 0 ≤ p := Real.rpow_nonneg hj.le _
  have hsmallPow32 : j ^ (Γ / 32) ≤ p := Auxiliary2762.pow_le_expo n hj hj1 (Auxiliary2762.expo_le_gam n)
  have hpa : j ^ (2e-5 / 4 : ℝ) ≤ p := Auxiliary2762.pow_le_expo n hj hj1 (min_le_right _ _)
  have hpb : j ^ (1 - (30 * (n : ℝ) + 35) * Γ) ≤ p := by
    refine Auxiliary2762.pow_le_expo n hj hj1 ?_
    have hb : (30 * (n : ℝ) + 35) * Γ ≤ 0.035 := by
      change (30 * (n : ℝ) + 35) * (1 / (1000 * ((n : ℝ) + 1))) ≤ 0.035
      rw [mul_one_div]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1000 * ((n : ℝ) + 1))).2
      linarith
    have hc : Auxiliary2762.expo n ≤ 2e-5 / 4 := min_le_right _ _
    linarith
  let r0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let g0 := ContactGraph.path n false
  have hunit (b : Bool) (a : Fin (n + 1) → ℕ) :
      0 < exposureUnit L β (ContactGraph.path n b) a := by
    have hχ := Auxiliary214.chiReal_pos' hβ
    have hζ := Auxiliary214.zetaReal_pos' hβ
    have hGp : 0 < flowG L β := lt_of_lt_of_le hc₀ hG
    change 0 < cycleUnitT L β n * zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2)
    unfold cycleUnitT
    positivity
  intro jp
  change Fin (n + 1) at jp
  let a : Fin (n + 1) → ℕ := markVector [r0, Fin.last n, jp]
  -- The small-piece part.
  have hdeg3 : ∑ i, a i = 3 := by simp [a, sum_markVector]
  have hfirst3 : 0 < a 0 := by simp [a, r0, markVector]
  have hlast3 : 0 < a (Fin.last n) := by simp [a, r0, markVector]
  have hsplitPart :
      exposureG L β g0 r0 a (fun _ _ _ _ => 1) =
        exposureG L β g0 r0 a (withCutoff L β g0 a cut (fun _ _ _ _ => 1)) +
          exposureG L β g0 r0 a (fun _ A _ _ =>
            if ∃ i, normalizedVolume L β (A i) < j ^ Γ then 1 else 0) ∧
      exposureG L β g0 r0 a (fun _ A _ _ =>
            if ∃ i, normalizedVolume L β (A i) < j ^ Γ then 1 else 0) ≤
        Cs * j ^ (Γ / (if (∑ i, a i) = 2 then 16 else 32)) := by
    obtain ⟨hfinite, hsmallENN⟩ := hsmall.2 a (Or.inr hdeg3) hfirst3 hlast3
    have hsplit := aux23_genuine_path_cutoff_split L n β a cut hfinite
    simp only [hlamcut] at hsplit
    have hnn : 0 ≤ exposureG L β g0 r0 a (fun _ A _ _ =>
        if ∃ i, normalizedVolume L β (A i) < j ^ Γ then 1 else 0) :=
      div_nonneg ENNReal.toReal_nonneg (hunit false a).le
    refine ⟨hsplit, ?_⟩
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmallENN
    rw [ENNReal.toReal_ofReal (mul_nonneg hCs.le (Real.rpow_nonneg hj.le _))] at hreal
    exact le_trans (ENNReal.toReal_ofReal hnn).symm.le hreal
  obtain ⟨hsp, hsb⟩ := hsplitPart
  rw [hdeg3, ite_eq_right (by norm_num)] at hsb
  -- The sandwich in the colouring where `jp` is odd.
  let b := !(jp.val % 2 == 1)
  let gb := ContactGraph.path n b
  have hjodd : gb.odd jp = true := by
    change ((jp.val % 2 == 1) != !(jp.val % 2 == 1)) = true
    cases (jp.val % 2 == 1) <;> rfl
  have halt' : exposureIe L β gb r0 a (fun _ _ _ _ => 1) ≤ 1 + Ca * j ^ (2e-5 / 4 : ℝ) :=
    (halt b).2 jp hjodd
  have hcutle : exposureIe L β gb r0 a (withCutoff L β gb a cut (fun _ _ _ _ => 1)) ≤
      exposureIe L β gb r0 a (fun _ _ _ _ => 1) :=
    Auxiliary2670.aux9_alternating_cutoff_le L β n b a cut hβ hL (hunit b a).le
  have hsand := (h_cutoff_cycle_positive_sandwich L hL β hβ cut hcut gb
    (Or.inr ⟨n, b, rfl⟩) r0 a (fun _ => 1) (fun _ => le_rfl)
    (fun _ _ _ => 1) (fun _ _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl)).2.1
    (Or.inr fun _ _ _ _ _ => rfl)
  have hcompare : exposureG L β g0 r0 a (withCutoff L β g0 a cut (fun _ _ _ _ => 1)) ≤
      exposureIe L β gb r0 a (withCutoff L β gb a cut (fun _ _ _ _ => 1)) +
        boundaryError L β gb r0 a cut := by
    have hh : exposureG L β gb r0 a (withCutoff L β gb a cut (fun _ _ _ _ => 1)) ≤
        exposureIe L β gb r0 a (withCutoff L β gb a cut (fun _ _ _ _ => 1)) +
          boundaryError L β gb r0 a cut := by
      simpa only [Finset.prod_const_one, mul_one] using hsand
    exact hh
  -- The boundary error.
  have hb0 : boundaryError L β gb r0 a cut ≤
      Cb * j ^ (1 - (30 * (n : ℝ) + 35) * Γ) / Real.sqrt (flowG L β) := hbd b (some jp)
  have hb1 : boundaryError L β gb r0 a cut ≤ Cb / Real.sqrt c₀ * p := by
    have hsc : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
    refine hb0.trans ?_
    calc Cb * j ^ (1 - (30 * (n : ℝ) + 35) * Γ) / Real.sqrt (flowG L β)
        ≤ Cb * j ^ (1 - (30 * (n : ℝ) + 35) * Γ) / Real.sqrt c₀ :=
          div_le_div_of_nonneg_left (by positivity) hsc (Real.sqrt_le_sqrt hG)
      _ = Cb / Real.sqrt c₀ * j ^ (1 - (30 * (n : ℝ) + 35) * Γ) := by ring
      _ ≤ Cb / Real.sqrt c₀ * p := mul_le_mul_of_nonneg_left hpb (by positivity)
  have hsm : Cs * j ^ (Γ / 32) ≤ Cs * p := mul_le_mul_of_nonneg_left hsmallPow32 hCs.le
  have hal : Ca * j ^ (2e-5 / 4 : ℝ) ≤ Ca * p := mul_le_mul_of_nonneg_left hpa hCa.le
  show exposureG L β g0 r0 a (fun _ _ _ _ => 1) ≤ 1 + (Cs + Ca + Cb / Real.sqrt c₀) * p
  have hexp : (Cs + Ca + Cb / Real.sqrt c₀) * p = Cs * p + Ca * p + Cb / Real.sqrt c₀ * p := by
    ring
  rw [hexp]
  linarith only [hsp, hsb, hsm, hcompare, hcutle, halt', hal, hb1]

end
end Auxiliary2787
end Z6
