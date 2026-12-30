module

public import Z6.TwoPoint.Exit.Drow
public import Z6.TwoPoint.Exit.Limit

/-!
# The propagation criterion
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Exit

theorem error_finite {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hs : Subcritical L β) (i : Fin 6)
    (b : ℝ) {g : ℝ}
    (hg : 0 ≤ g) (hM : Summable (tilted L β i b)) : positiveError L β i b g < ⊤ := by
  have hT : tE L β i b ≠ ⊤ := by rw [tE_eq hs i b hM]; exact ENNReal.ofReal_ne_top
  have h := err_mass_ne_top hL hs i b hg hT
  rw [err_mass hs] at h
  refine lt_top_iff_ne_top.2 fun ht => h ?_
  rw [ht]
  exact ENNReal.mul_top (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'

/-- Source: `tp:exit`. No hypothesis at the later intensity `γ`. -/
theorem criterion {L : ℕ} (hL : 1 ≤ L) {β γ : ℝ≥0} (hs : Subcritical L β) (hle : β ≤ γ) (i : Fin 6)
    (b : ℝ) {g : ℝ} (hg : 0 ≤ g) (hM : Summable (tilted L β i b)) {p d : ℝ}
    (hp : p = kappa L β γ * flowG L β * chiReal L β)
    (hd : d = 1 - p * g - p * kappa L β γ * stepTilt L i b * chiReal L β *
      (positiveError L β i b g).toReal) (hpos : 0 < d) :
    Summable (fun x => expWeight i b x * tau L γ x) ∧ (∑' x, expWeight i b x * tau L γ x) ≤
      chiReal L β * ((∑' x, tilted L β i b x) + p * (positiveError L β i b g).toReal) / d := by
  have hTe := tE_eq hs i b hM
  have hT : tE L β i b ≠ ⊤ := by rw [hTe]; exact ENNReal.ofReal_ne_top
  have hT' : tE L β i (-b) ≠ ⊤ := by rwa [tE_neg]
  have hN := err_mass_ne_top hL hs i b hg hT
  have hχ : 0 < chiReal L β := chiReal_pos (by rw [ENNReal.ofReal_coe_nnreal]; exact hs)
  have hG := scale_pos hL hs
  have hκ := kappa_nonneg L hle
  have hJ : 0 ≤ stepTilt L i b :=
    tsum_nonneg fun v => mul_nonneg (Bridge.interaction_nonneg L v) (expWeight_pos i b v).le
  have hm : 0 ≤ ∑' x, tilted L β i b x :=
    tsum_nonneg fun x => mul_nonneg (normalizedTwoPoint_nonneg L β x) (expWeight_pos i b x).le
  have hp0 : 0 ≤ p := by
    rw [hp, mul_assoc]
    exact mul_nonneg hκ hG.le
  have hNr : (∑' C, Auxiliary93.rootedMass L β C * (xS i b C * errE L β i b g C)).toReal =
      chiReal L β * (positiveError L β i b g).toReal := by
    rw [err_mass hs, ENNReal.toReal_mul, chiReal_coe]
  set M := chiReal L β * ((∑' x, tilted L β i b x) + p * (positiveError L β i b g).toReal) / d
    with hMdef
  have hM0 : 0 ≤ M := div_nonneg (mul_nonneg hχ.le (add_nonneg hm
    (mul_nonneg hp0 ENNReal.toReal_nonneg))) hpos.le
  have hK : (kE L β γ).toReal = kappa L β γ := ENNReal.toReal_ofReal hκ
  have hc : (ENNReal.ofReal (flowG L β * chiReal L β)).toReal = flowG L β * chiReal L β :=
    ENNReal.toReal_ofReal hG.le
  have hj : (jE L i b).toReal = stepTilt L i b := by rw [jE_eq, ENNReal.toReal_ofReal hJ]
  have hde : 1 - kappa L β γ * (flowG L β * chiReal L β) * g -
      kappa L β γ * (flowG L β * chiReal L β) * kappa L β γ * stepTilt L i b *
        (chiReal L β * (positiveError L β i b g).toReal) = d := by
    rw [hd, hp]
    ring
  have hbox (R : ℕ) : uE L γ R i b ∅ 0 ≤ ENNReal.ofReal M := by
    have hU := uE_ne_top L γ R i b
    have h := absorb hT (show kE L β γ ≠ ⊤ from ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_ne_top (r := flowG L β * chiReal L β)) (ENNReal.ofReal_ne_top (r := g))
      (jE_ne_top L i b) hU hN (qE_le R i b hs) (uE_le_qE R i b hL hs hle)
      (self_bound R i b hL hs hle _ _ (errE L β i b g) (row_err hL hs i b hg hT'))
    rw [hK, hc, hj, hNr, ENNReal.toReal_ofReal hg, hde, hTe,
      ENNReal.toReal_ofReal (mul_nonneg hχ.le hm)] at h
    rw [← ENNReal.ofReal_toReal hU]
    refine ENNReal.ofReal_le_ofReal ((h hpos).trans (le_of_eq ?_))
    rw [hMdef, hp]
    ring
  have hlim := box_limit L γ i b _ hbox
  have hfin : (∑' y, wE i b y * twoPoint L γ y) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlim
  have hterm (y : Pt) : (wE i b y * twoPoint L γ y).toReal = expWeight i b y * tau L γ y := by
    rw [ENNReal.toReal_mul, wE, ENNReal.toReal_ofReal (expWeight_pos i b y).le, tau]
  constructor
  · exact (ENNReal.summable_toReal hfin).congr hterm
  · calc _ = (∑' y, wE i b y * twoPoint L γ y).toReal := by
          rw [ENNReal.tsum_toReal_eq fun y =>
            ENNReal.mul_ne_top (wE_ne_top i b y) (twoPoint_ne_top L γ y)]
          exact tsum_congr fun y => (hterm y).symm
      _ ≤ _ := ENNReal.toReal_le_of_le_ofReal hM0 hlim

end Z6.TwoPoint.Exit
end
