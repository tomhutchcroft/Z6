module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Proofs.FixedRankScalarCycleLawsOnHistoryV2OfInputsAux
import Z6.Proofs.FixedRankScalarCycleLawsOnHistoryV2OfInputsAux2
public import Z6.Proofs.FixedRankCrudeCycleBoundAux
public import Z6.Proofs.FixedRankCrudeCycleBound
import all Z6.Proofs.FixedRankCrudeCycleBound
import Z6.Proofs.SeparatedTripleContactInitialValue
import all Z6.Evolution.StoppedPositiveLossBounds
import Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import Z6.Proofs.TwoSeededCycleSwitching
import Z6.Assembly.SwitchingLemma
import Z6.Assembly.ResolvedTwoContactMassAndMarginal
import Z6.Assembly.DeficitPositivity
import Z6.Combinatorics.PivotalOrder

/-!
# Crude two- and three-mark cycle bounds at a point of a coarse history

The collapse formula and the capped contact bound are those of the stopped proof; the two-contact
mass is bounded by the history clause on `(P + Q)/(G^2 χ^3)` instead of the stopped `6 λ`.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2751
noncomputable section
open Auxiliary2654

variable {L r : ℕ} {β : ℝ≥0}

theorem scalar_boundK {K C D c d G a : ℝ} (hK : 0 < K) (hC : 0 < C) (hD : 0 < D) (hc : 0 < c)
    (hd : 0 < d) (hd1 : d ≤ 1) (hG : c*d ≤ G) (ha : 1 ≤ a) :
    (ENNReal.ofReal d)⁻¹ * (ENNReal.ofReal (K*d) * ENNReal.ofReal a +
        (ENNReal.ofReal C + ENNReal.ofReal D * 4) * ENNReal.ofReal (d^2) +
        ENNReal.ofReal (C/G) * (2 * ENNReal.ofReal (d^2))) ≤
      ENNReal.ofReal ((K+C+4*D+2*C/c) * a) := by
  have hGp := (mul_pos hc hd).trans_le hG
  have hdiv : C/G * (2*d^2) ≤ 2*C/c * d := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hGp hc]
    nlinarith [mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 2*C*d)]
  have hreal : d⁻¹ * (K*d*a + (C+D*4)*d^2 + C/G*(2*d^2)) ≤ (K+C+4*D+2*C/c)*a := by
    rw [inv_mul_le_iff₀ hd]
    have hu : (C+D*4)*d^2 ≤ (C+D*4)*(d*a) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*C/c*d)]
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hd,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (show 0 ≤ K*d by positivity),
    ENNReal.ofReal_mul (show 0 ≤ C+D*4 by positivity),
    ENNReal.ofReal_add hC.le (by positivity), ENNReal.ofReal_mul hD.le,
    ENNReal.ofReal_mul (show 0 ≤ C/G by positivity),
    ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num)] at h
  norm_num only [ENNReal.ofReal_ofNat] at h
  exact h

theorem raw_boundK [NeZero r] (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {K ν c C D n : ℝ} (hK : 0 < K) (hν : 0 < ν) (hc : 0 < c) (hC : 0 < C) (hD : 0 < D)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1) (hG : c * flowLambda L β ≤ flowG L β)
    (hn : 0 < n) {m : ℕ} (hm : 2 ≤ ν / r * m) {i : Fin r} (hi : i ≠ 0)
    (z : ℝ≥0∞)
    (hswitch : Auxiliary372.raw L β i z / ENNReal.ofReal (cycleUnitU L β r) =
      (ENNReal.ofReal (flowLambda L β))⁻¹ * Auxiliary372.M2 L β (Auxiliary372.cost i n z))
    (hvol : Auxiliary372.pair L β (fun A B => Auxiliary372.Z z A ^ ((r+m)*2) + Auxiliary372.Z z B ^ ((r+m)*2)) ≤
      ENNReal.ofReal C)
    (hpiv : Auxiliary372.E L β (fun ω _ _ x w => Auxiliary372.dist n ω x w ^ ((r+m)*2)) ≤
      ENNReal.ofReal (C / flowG L β))
    (hmass : Auxiliary372.pair L β (Auxiliary372.Y L (ENNReal.ofReal (flowG L β * chiReal L β))) ≤
      ENNReal.ofReal (K * flowLambda L β))
    (hrate : Auxiliary372.pair L β (fun A B => Auxiliary372.Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A B ^ 2) ≤
      ENNReal.ofReal D) :
    Auxiliary372.raw L β i z / ENNReal.ofReal (cycleUnitU L β r) ≤
      ENNReal.ofReal ((K+C+4*D+2*C/c) * flowLambda L β ^ (-ν)) := by
  obtain ⟨R,hR,hRf,ht,he⟩ := Auxiliary372.cutoff_real hν hd hd1 hm
  have ha := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (neg_nonpos.mpr hν.le)
  rw [hswitch]
  refine le_trans (mul_le_mul_right ?_ _) (scalar_boundK hK hC hD hc hd hd1 hG ha)
  have h := Auxiliary372.contact_bound hβ ((mul_pos hc hd).trans_le hG) hi hn z R _ hR m ht hRf
    ENNReal.ofReal_ne_top
  dsimp only at h
  rw [he] at h
  exact h.trans (add_le_add (add_le_add (mul_le_mul_left hmass _)
    (mul_le_mul_left (add_le_add hvol (mul_le_mul_left hrate _)) _)) (mul_le_mul_left hpiv _))

/-- The two-contact mass is the normalized positive loss, bounded by the history clause on `P + Q`. -/
theorem mass_le (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {B : ℝ}
    (hP : lossP L β < ⊤)
    (hl : ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ B) :
    Auxiliary372.pair L β (Auxiliary372.Y L (ENNReal.ofReal (flowG L β * chiReal L β))) ≤ ENNReal.ofReal B := by
  have hG := Auxiliary243.flowG_pos hL hb
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hs : ENNReal.ofReal (flowG L β * chiReal L β) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos hG hχ)).ne'
  have hQ : 0 ≤ lossQ L β := (deficit_positivity hL hb).2.2.2.2.2.2.2.2
  rw [Auxiliary372.pair_eq]
  simp only [Auxiliary372.Y]
  rw [pair_loss_bracket_div L β _ hs, ← ENNReal.ofReal_toReal hP.ne,
    ← ENNReal.ofReal_div_of_pos (mul_pos hG hχ),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ hl
  rw [div_div, show flowG L β * chiReal L β * (flowG L β * chiReal L β ^ 2) =
    flowG L β ^ 2 * chiReal L β ^ 3 by ring]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hQ) (by positivity)

/-- Crude bounds `c_(r,i) + c_(r;a) ≤ C j^(-ν)` at a point of the coarse history. -/
theorem crude_nu (r : ℕ) [NeZero r] (hr : 2 ≤ r) (ν : ℝ) (hν : 0 < ν)
    (M c₀ C₀ : ℝ) (hc : 0 < c₀) (hC₀ : 0 < C₀) (Cmom Cpiv : ℕ → ℝ) :
    ∃ N : ℕ, ∃ D > (0:ℝ), ∀ {L β Nm j}, Moments L β M Cmom Cpiv Nm → N ≤ Nm →
    0 < j → c₀ ≤ flowG L β → c₀ * j ≤ flowLambda L β → flowLambda L β ≤ 1 →
    lossP L β < ⊤ →
    ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C₀ * j →
    (∀ i : Fin r, i ≠ 0 → |normalizedCycleSum L β r (markVector [0,i])| ≤ D * j ^ (-ν)) ∧
    (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
      |normalizedCycleSum L β r (markVector (List.ofFn m))| ≤ D * j ^ (-ν)) := by
  have hrr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  obtain ⟨m, hm⟩ := exists_nat_ge (2 / (ν / r))
  have hm' : 2 ≤ ν / r * m := by
    rw [mul_comm]; exact (div_le_iff₀ (div_pos hν hrr)).mp hm
  obtain ⟨C, hC, hv⟩ := pair_moments ((r+m)*2) (by omega) M Cmom Cpiv
  obtain ⟨B, hB, hb⟩ := rate_bound 2 (by decide) M Cmom
  have hK : 0 < C₀ / c₀ := div_pos hC₀ hc
  let W := C₀ / c₀ + C + 4*B + 2*C/c₀
  have hW : 0 < W := by unfold W; positivity
  refine ⟨2*((r+m)*2)+2, W * c₀ ^ (-ν) + W * c₀ ^ (-ν), by positivity, ?_⟩
  intro L β Nm j H hN hj hG hl hl1 hP hloss
  have hg := hc.trans_le hG
  have hd := (mul_pos hc hj).trans_le hl
  have hsub : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using H.sub
  have hχ := chiReal_pos hsub
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hsub)
  have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  have hβ₀ : 0 < β := NNReal.coe_pos.mp (by linarith only [H.half])
  have hn := Auxiliary372.scale_pos H.large hβ₀ hg hχ
  have hGl : c₀ * flowLambda L β ≤ flowG L β := (mul_le_of_le_one_right hc.le hl1).trans hG
  have hCj : C₀ * j ≤ C₀ / c₀ * flowLambda L β := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hl]) hC₀.le
  have hmass := mass_le H.large H.sub hP (hloss.trans hCj)
  obtain ⟨hvol, hpiv⟩ := hv H (by omega)
  have hrate := hb H (by omega)
  have hpow : flowLambda L β ^ (-ν) ≤ c₀ ^ (-ν) * j ^ (-ν) := by
    rw [← Real.mul_rpow hc.le hj.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hl (by linarith)
  have raw (i : Fin r) (hi : i ≠ 0) :
      Auxiliary372.raw L β i (ENNReal.ofReal (zetaReal L β)) / ENNReal.ofReal (cycleUnitU L β r) ≤
        ENNReal.ofReal (W * c₀ ^ (-ν) * j ^ (-ν)) := by
    have hs := Auxiliary372.switched
      (fun L hL β hβ hs r _ hr =>
        two_seeded_cycle_switching_of_inputs @switching_lemma
          resolved_two_contact_mass_and_marginal @pivotal_path_order L hL β hβ hs r hr)
      H.large hβ₀ H.sub hg hr hi (ENNReal.ofReal (zetaReal L β))
    refine (raw_boundK H.sub hK hν hc hC hB hd hl1 hGl hn hm' hi _ hs
      (by rw [Auxiliary372.pair_eq]; exact hvol) hpiv hmass (by rw [Auxiliary372.pair_eq]; exact hrate)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow hW.le
  have hnonneg (a : Fin r → ℕ) : 0 ≤ normalizedCycleSum L β r a := by
    unfold normalizedCycleSum
    positivity
  rw [add_mul]
  constructor
  · intro i hi
    rw [abs_of_nonneg (hnonneg _)]
    exact (Auxiliary372.rooted_bound (a := markVector [0,i]) hi
      (by simp [markVector, hi]) (by simp [markVector, hi.symm])
      (by simp [sum_markVector]) (by simp [sum_markVector]) hζ hu (by positivity)
      (raw i hi)).2.trans (le_add_of_nonneg_right (by positivity))
  · intro m hm
    obtain ⟨u,hu',v,hv',hne⟩ := Auxiliary155.spread_of_image m hm
    let i : Fin r := ⟨1, by omega⟩
    have hi : i ≠ 0 := by simp [i, Fin.ext_iff]
    have h := Auxiliary372.result H.sub hu (by positivity) raw i (markVector (List.ofFn m)) hi
      (by simp [sum_markVector]) ⟨u,v,hne,List.count_pos_iff.mpr hu',List.count_pos_iff.mpr hv'⟩
    rw [abs_of_nonneg (hnonneg _)]
    exact (le_add_of_nonneg_left (hnonneg _)).trans h.2.2

end
end Z6.Auxiliary2751
