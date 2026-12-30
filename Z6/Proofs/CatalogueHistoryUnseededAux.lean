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
import all Z6.Proofs.SmallClosingClusterShells
import all Z6.Proofs.SmallClosingClusterShellsAux
import all Z6.Evolution.StoppedPositiveLossBounds
public import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.PairNormalizedContactMomentAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Assembly.ExplorationScore
import Z6.Assembly.MomentGenerator
import Z6.Proofs.PivotalTruncatedExponentialBoundAlt
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.LastVisitExitWeightBounds
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.DeletedPivotalScaledShellMomentsAux

/-! # Shells of the closing cluster on a coarse history -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

namespace Auxiliary2836

open Auxiliary1297

private theorem marked_bound' {L : ℕ} {b : ℝ≥0} {h p D E K : ℝ} {k m : ℕ}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hz : 0 < zetaReal L b)
    (hG : 0 < flowG L b) (hB : 1/2 ≤ flowB L b) (hn : 0 < clockScale L b)
    (hs : 0 < scale L b h) (hd : 0 < flowLambda L b) (hp : 1 ≤ p) (hm : 4*p ≤ m)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hE : 0 < E)
    (hY : Auxiliary415.pairNum L b (Y L b) / ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤
      ENNReal.ofReal (K * flowLambda L b))
    (hc : Auxiliary415.pairNum L b (cost L b m) / ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤
      ENNReal.ofReal D)
    (hw : S L b (W L b h (4*p*k)) ≤ ENNReal.ofReal (E * (flowG L b)⁻¹)) :
    S L b (fun ω A H x v => Y L b A H * mark L b h k ω A H x v) ≤
      ENNReal.ofReal (factor (flowLambda L b) (flowG L b) (flowB L b) p *
        (flowLambda L b * (K + D + E))) := by
  let d := flowLambda L b
  let G := flowG L b
  let U := factor d G (flowB L b) p
  have hB' : 0 < flowB L b := by linarith
  have hU : 0 < U := by unfold U d G factor; positivity
  let f := fun A H => Y L b A H + ENNReal.ofReal d * cost L b m A H
  let g := fun ω A H x v => ENNReal.ofReal (d*G) * W L b h (4*p*k) ω A H x v
  refine (S_mono (g := fun ω A H x v => ENNReal.ofReal U * (f A H + g ω A H x v))
    (marked_point hz hG hB hn hs hd hp hm)).trans ?_
  rw [S_mul, S_add hb f g]
  unfold f g
  rw [S_mul, Auxiliary415.pairNum_add hb, Auxiliary415.pairNum_const_mul ENNReal.ofReal_ne_top,
    ENNReal.add_div, mul_div_assoc]
  refine (mul_le_mul_right (add_le_add (add_le_add hY (mul_le_mul_right hc _))
    (mul_le_mul_right hw _)) _).trans_eq ?_
  have hd' : 0 < d := hd
  have hG' : 0 < G := hG
  rw [← ENNReal.ofReal_mul hd'.le, ← ENNReal.ofReal_mul (mul_pos hd' hG').le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hU.le]
  congr 1
  unfold U d G
  field_simp

/-- The two-contact mass `E_p Y` at a history point, from the block clause on `P` and `Q`. -/
private theorem pairY_le {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) {K : ℝ}
    (hG : 0 < flowG L b) (hχ : 0 < chiReal L b) (hP : lossP L b < ⊤)
    (hQ : ((lossP L b).toReal + lossQ L b) / (flowG L b ^ 2 * chiReal L b ^ 3) ≤ K) :
    Auxiliary415.pairNum L b (Y L b) / ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤
      ENNReal.ofReal K := by
  have hq : 0 ≤ lossQ L b := Auxiliary47.lossQ_nonneg_of_boundary L b fun A k l hk hl =>
    Auxiliary47.boundaryDeficit_nonneg_of_off L b
      (fun U k l hk hl x y => Auxiliary47.offDeficit_nonneg hb U k l hk hl x y) A k l hk hl
  have hc : ENNReal.ofReal (flowG L b * chiReal L b) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  have e : Auxiliary415.pairNum L b (Y L b) = lossP L b / ENNReal.ofReal (flowG L b * chiReal L b) :=
    pair_loss_bracket_div L b _ hc
  rw [e, ← ENNReal.ofReal_toReal hP.ne, ← ENNReal.ofReal_div_of_pos (mul_pos hG hχ),
    ← ENNReal.ofReal_div_of_pos (mul_pos hG (pow_pos hχ 2))]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_)
    ((div_le_div_of_nonneg_right (le_add_of_nonneg_right hq) (by positivity)).trans hQ))
  field_simp

/-- The pair cost `E_p [Y² + 1 + Z_A ^ m]` from the two supplied pair moments. -/
private theorem cost_le {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {m : ℕ} {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hY2 : Auxiliary415.pairNum L b (fun A C => Y L b A C ^ 2) /
      ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤ ENNReal.ofReal D₁)
    (hZ : Auxiliary415.pairNum L b (fun A C => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ (m : ℝ) +
        ((C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ (m : ℝ)) /
      ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤ ENNReal.ofReal D₂) :
    Auxiliary415.pairNum L b (cost L b m) / ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤
      ENNReal.ofReal (D₁ + (1 + D₂)) := by
  have hG := Auxiliary226.flow_pos hL hb
  have hχ := Auxiliary214.chiReal_pos' hb
  have hζ := Auxiliary214.zetaReal_pos' hb
  obtain ⟨_, hm, hl, _⟩ := moment_generator hL hb
  obtain ⟨hmean, _⟩ := Auxiliary84.attachment_marginal_bounds hb hG hL hm
  have hN := (ENNReal.ofReal_pos.mpr (mul_pos hG (pow_pos hχ 2))).ne'
  have hone : Auxiliary415.pairNum L b (fun _ _ => 1) / ENNReal.ofReal (flowG L b * chiReal L b ^ 2) = 1 := by
    refine ((congrArg (· / ENNReal.ofReal (flowG L b * chiReal L b ^ 2)) (hl (fun _ => 1))).trans
      (Auxiliary415.mul_div_cancel_left_ennreal _ hN ENNReal.ofReal_ne_top)).trans ?_
    simpa only [mul_one] using hmean
  have hpt (A C : Set X) : ENNReal.ofReal (normalizedVolume L b A) ^ m ≤
      ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ (m : ℝ) +
        ((C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ (m : ℝ) := by
    refine le_trans ?_ le_self_add
    rw [ENNReal.rpow_natCast]
    refine pow_le_pow_left₀ zero_le ?_ m
    rw [normalizedVolume, ENNReal.ofReal_div_of_pos hζ]
    exact ENNReal.div_le_div_right ENNReal.ofReal_toReal_le _
  unfold cost
  rw [Auxiliary415.pairNum_add hb, Auxiliary415.pairNum_add hb, ENNReal.add_div, ENNReal.add_div, hone,
    ENNReal.ofReal_add hD₁ (by positivity), ENNReal.ofReal_add zero_le_one hD₂, ENNReal.ofReal_one]
  exact add_le_add hY2 (add_le_add le_rfl ((ENNReal.div_le_div_right
    (Auxiliary415.pairNum_mono_on fun ω C _ _ => hpt _ C) _).trans hZ))

/-- The dyadic shells of the closing cluster below `j ^ ν`, at one point of the coarse history. -/
theorem shell_sum (r : ℕ) (hr : 6 ≤ r) (p ν K M c₀ D₁ D₂ : ℝ) (m : ℕ) (hp : 1 ≤ p)
    (hm : 4 * p ≤ m) (hpν : 2 / ν ≤ p) (hν : 0 < ν) (hK : 0 ≤ K) (hc₀ : 0 < c₀)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    ∃ C > (0 : ℝ), ∀ (L : ℕ), 1 ≤ L → ∀ (b : ℝ≥0), (b : ℝ≥0∞) < criticalIntensity L →
      ∀ j : ℝ, 0 < j → j ≤ 1 → 1 / 2 ≤ (b : ℝ) → c₀ * j ≤ flowLambda L b →
      c₀ ≤ flowG L b → flowB L b ≤ M → lossP L b < ⊤ →
      ((lossP L b).toReal + lossQ L b) / (flowG L b ^ 2 * chiReal L b ^ 3) ≤ K * j →
      Auxiliary415.pairNum L b (fun A C =>
          (mergeRate L A C / ENNReal.ofReal (flowG L b * chiReal L b)) ^ 2) /
        ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤ ENNReal.ofReal D₁ →
      Auxiliary415.pairNum L b (fun A C =>
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ (m : ℝ) +
          ((C.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)) ^ (m : ℝ)) /
        ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤ ENNReal.ofReal D₂ →
      (∑' i : ℕ,
        (rootBracket L b (fun ω A =>
          ∑' H : {H : Set (Fin 6 → ℤ) // H ∈ clusters ω ∧ H ≠ A},
            ∑' (_ : A) (_ : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
              (∏ jj, ENNReal.ofReal (interaction L ((y jj).val - (x jj).val))) *
                (if (2 : ℝ) ^ (-(i : ℤ)) * j ^ ν / 2 < normalizedVolume L b H ∧
                    normalizedVolume L b H ≤ (2 : ℝ) ^ (-(i : ℤ)) * j ^ ν then
                  ((pivotalDist ω (y 0) (y 1)).choose (r - 2) : ℝ≥0∞) *
                    ENNReal.ofReal (normalizedVolume L b A / normalizedVolume L b H) else 0)) /
          ENNReal.ofReal (flowG L b ^ 2 * chiReal L b ^ 3)) /
          ENNReal.ofReal (flowLambda L b * clockScale L b ^ (r - 2))) ≤
        ENNReal.ofReal (C * j ^ (ν / 2)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨E, hE, hhigh⟩ := single_bound (4 * p * ((r - 2 : ℕ) : ℝ)) (by positivity)
  let M' := max M 1
  have hM' : 0 < M' := zero_lt_one.trans_le (le_max_right _ _)
  let U := coeff (r - 2) p (K / c₀ + (D₁ + (1 + D₂)) + E)
  have hU : 0 < U := by unfold U coeff; positivity
  let Kc := U * c₀ ^ (-1 / p) * (M' * c₀ ^ (-1 / 4 : ℝ)) ^ (1 / p) * M' ^ (r - 2)
  have hKc : 0 < Kc := by unfold Kc; positivity
  refine ⟨2 * Kc, by positivity, ?_⟩
  intro L hL b hb j hj hj1 hb1 hlo hG0 hM hP hQ hY2 hZ
  have hG : 0 < flowG L b := hc₀.trans_le hG0
  have hχ := Auxiliary214.chiReal_pos' hb
  have hz := Auxiliary214.zetaReal_pos' hb
  have hd : 0 < flowLambda L b := (mul_pos hc₀ hj).trans_le hlo
  have hb0 : 0 < (b : ℝ) := by linarith
  have hn : 0 < clockScale L b :=
    div_pos (mul_pos hG hχ) (Auxiliary529.switchingFactor_pos L b hL hb0)
  have hB : 1 / 2 ≤ flowB L b := hb1.trans ((exploration_score hL).2 b hb)
  have hB' : 0 < flowB L b := by linarith
  have hBM : flowB L b ≤ M' := hM.trans (le_max_left _ _)
  have hY : Auxiliary415.pairNum L b (Y L b) / ENNReal.ofReal (flowG L b * chiReal L b ^ 2) ≤
      ENNReal.ofReal (K / c₀ * flowLambda L b) := by
    refine pairY_le hb hG hχ hP (hQ.trans ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
    nlinarith
  have hcst := cost_le hL hb hD₁ hD₂ hY2 hZ
  have pivot := pivotal_truncated_exponential_bound L hL b (by exact_mod_cast hb0)
  have bound (h : ℝ) (hh : 0 < h) :=
    shell_le hr hh hG hχ hz hn hB' hd (marked_bound' hb hz hG hB hn
      (mul_pos hB' (Real.sqrt_pos.mpr hh)) hd hp hm (by positivity) (by positivity) hE hY hcst
      (hhigh hL hb hb1 (fun A E hE => cluster_conditioning_indep L b A 0 hE) pivot h hh))
  have hpν' : 1 / p ≤ ν / 2 := by
    have h2 := (div_le_iff₀ hν).mp hpν
    rw [div_le_iff₀ hp0]
    linarith
  have hR : 1 ≤ ((r : ℝ) - 4) / 2 := by
    have : (6 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have e1 : flowLambda L b ^ (-1 / p) ≤ (c₀ * j) ^ (-1 / p) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ hj) hlo (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have e2 : flowG L b ^ (-1 / 4 : ℝ) ≤ c₀ ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hc₀ hG0 (by norm_num)
  have e3 : (flowB L b * flowG L b ^ (-1 / 4 : ℝ)) ^ (1 / p) ≤ (M' * c₀ ^ (-1 / 4 : ℝ)) ^ (1 / p) :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul hBM e2 (by positivity) hM'.le) (by positivity)
  have e4 : flowB L b ^ (r - 2) ≤ M' ^ (r - 2) := pow_le_pow_left₀ hB'.le hBM _
  have term (i : ℕ) :
      (rootBracket L b (fun ω A =>
          ∑' H : {H : Set (Fin 6 → ℤ) // H ∈ clusters ω ∧ H ≠ A},
            ∑' (_ : A) (_ : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
              (∏ jj, ENNReal.ofReal (interaction L ((y jj).val - (x jj).val))) *
                (if (2 : ℝ) ^ (-(i : ℤ)) * j ^ ν / 2 < normalizedVolume L b H ∧
                    normalizedVolume L b H ≤ (2 : ℝ) ^ (-(i : ℤ)) * j ^ ν then
                  ((pivotalDist ω (y 0) (y 1)).choose (r - 2) : ℝ≥0∞) *
                    ENNReal.ofReal (normalizedVolume L b A / normalizedVolume L b H) else 0)) /
          ENNReal.ofReal (flowG L b ^ 2 * chiReal L b ^ 3)) /
          ENNReal.ofReal (flowLambda L b * clockScale L b ^ (r - 2)) ≤
        ENNReal.ofReal ((Kc * j ^ (ν / 2)) * (1 / 2 : ℝ) ^ i) := by
    have ht : 0 < (1 / 2 : ℝ) ^ i := by positivity
    have hh : 0 < (2 : ℝ) ^ (-(i : ℤ)) * j ^ ν := by positivity
    have he : (2 : ℝ) ^ (-(i : ℤ)) = (1 / 2 : ℝ) ^ i := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    have ht1 : (2 : ℝ) ^ (-(i : ℤ)) * j ^ ν ≤ 1 := by
      rw [he]
      exact (mul_le_of_le_one_right ht.le (Real.rpow_le_one hj.le hj1 hν.le)).trans
        (pow_le_one₀ (by norm_num) (by norm_num))
    have e5 : ((2 : ℝ) ^ (-(i : ℤ)) * j ^ ν) ^ (((r : ℝ) - 4) / 2) ≤
        (2 : ℝ) ^ (-(i : ℤ)) * j ^ ν := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hh ht1 hR
    refine (bound _ hh).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ U * (c₀ * j) ^ (-1 / p) * (M' * c₀ ^ (-1 / 4 : ℝ)) ^ (1 / p) * M' ^ (r - 2) *
          ((2 : ℝ) ^ (-(i : ℤ)) * j ^ ν) :=
        mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left e1 hU.le) e3
          (by positivity) (by positivity)) e4 (by positivity) (by positivity)) e5
          (by positivity) (by positivity)
      _ = Kc * (j ^ (-1 / p) * j ^ ν) * (1 / 2 : ℝ) ^ i := by
        rw [Real.mul_rpow hc₀.le hj.le, he]
        unfold Kc
        ring
      _ ≤ Kc * j ^ (ν / 2) * (1 / 2 : ℝ) ^ i := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hKc.le) ht.le
        rw [← Real.rpow_add hj]
        exact Real.rpow_le_rpow_of_exponent_ge hj hj1 (by rw [neg_div]; linarith)
  refine (tsum_le_tsum term).trans_eq ?_
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
    ((summable_geometric_of_lt_one h0 h1).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one h0 h1]
  congr 1
  ring

end Auxiliary2836

end Z6
