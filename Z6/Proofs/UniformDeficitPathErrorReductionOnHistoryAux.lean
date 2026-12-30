module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Proofs.PathErrorMajorantsAfterTruncationChoiceAltAux6
public import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import all Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
import all Z6.Proofs.PolynomialTestsOfOneAndTwoContactsOnHistory
import all Z6.Proofs.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import all Z6.Proofs.FiniteDeficitPathPairTestSum
import all Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import all Z6.Proofs.PairForcingControlsVarianceDeletionTerms
import all Z6.Proofs.TruncatePairContactLossVolumeMarks
import all Z6.Proofs.PathErrorMajorantsAfterTruncationChoiceAltAux2
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# Local history estimates for path errors

Use only the history at the evaluation point and the upper time bound. Rescale the polynomial
contact bounds from j into the units of the pivotal tail estimates.
-/

@[expose] public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2991.UniformDeficitPathErrorReductionOnHistory
noncomputable section

open Auxiliary2977.PathErrorMajorantsAfterTruncationChoice
abbrev Site := Fin 6 → ℤ

structure Params where
  K₀ : ℝ
  c₀ : ℝ
  C₀ : ℝ
  M : ℝ
  Cmom : ℕ → ℝ
  Cpiv : ℕ → ℝ
  Cpair : ℝ → ℝ
  hK : 1 ≤ K₀
  hc : 0 < c₀
  hC : 0 < C₀

structure Data (d : Params) (J L : ℕ) (β : ℝ≥0) (j : ℝ) : Prop where
  hL : 1 ≤ L
  hb : (β : ℝ≥0∞) < criticalIntensity L
  hj : 0 < j
  hj1 : j ≤ 1
  time : 1 + flowTime L β ≤ j ^ (-d.K₀)
  low : d.c₀ * j ≤ flowLambda L β
  high : flowLambda L β ≤ d.C₀ * j
  small : flowLambda L β ≤ 1
  lower : d.c₀ ≤ flowG L β
  hB : flowB L β ≤ d.M
  variance : eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (d.C₀ * j)
  finite : lossP L β < ⊤
  losses : ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ d.C₀ * j
  half : 1 / 2 ≤ (β : ℝ)
  vol : ∀ k : ℕ, 1 ≤ k → k ≤ J →
    volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal /
      (chiReal L β * zetaReal L β ^ (k - 1)) ≤ d.Cmom k ∧
    volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
      ENNReal.ofReal (d.Cmom k)
  sq : Auxiliary1304.pair L β (fun A D => Y L β A D ^ 2) ≤ ENNReal.ofReal (d.C₀ * j ^ (1 + 1 / 250 : ℝ))
  forcing :
    let P := Auxiliary1304.pair L β
    let G := flowG L β
    let Y := Y L β
    let loss := Auxiliary1304.loss L β
    let mark (i l : ℕ) (A D : Set Site) := zz L β A ^ i * zz L β D ^ l
    ∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
          (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
          volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
          ∀ i l : ℕ, i + l ≤ 2 → ∀ m m' : ℕ, (m = 1 ∨ m = 2) → (m' = 1 ∨ m' = 2) →
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          let cap := ENNReal.ofReal (d.Cpair C_f * j ^ (1 + ca))
          P (fun A D => mark i l A D * Y A D * (finLift f A + loss m A D)) ≤ cap ∧
          P (fun A D => mark i l A D * finLift f D * loss m A D) ≤
            ENNReal.ofReal (d.Cpair C_f * j ^ (1 + 1 / 200 : ℝ)) ∧
          P (fun A D => mark i l A D * ratio A D * loss m A D ^ 2) ≤ cap ∧
          P (fun A D => mark i l A D * loss m D A * loss m' A D) ≤ cap ∧
          P (fun A D => mark i l A D * ratio A D * loss m A D * loss m' A D) ≤ cap
  piv :
    let Z := zz L β
    let ζ := zetaReal L β
    ∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (d.Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)
  expo :
    ∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u

variable {d : Params} {L J : ℕ} {β : ℝ≥0} {j : ℝ}

namespace Data
variable (h : Data d J L β j)
include h
theorem hg : 0 < flowG L β := d.hc.trans_le h.lower
theorem hl : 0 < flowLambda L β := (mul_pos d.hc h.hj).trans_le h.low
theorem hx : 0 < chiReal L β := chiReal_pos (by simpa using h.hb)
theorem hz : 0 < zetaReal L β := Auxiliary1100.zpos h.hb
theorem hb0 : 0 < β := NNReal.coe_pos.mp (by linarith [h.half])
theorem hs : 0 < switchingFactor L β := Auxiliary631.switchingFactor_pos h.hL h.hb0
theorem hclock : 0 < clockScale L β := div_pos (mul_pos h.hg h.hx) h.hs
theorem growth : d.c₀ * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β :=
  (mul_le_of_le_one_right d.hc.le (Real.rpow_le_one h.hl.le h.small (by norm_num))).trans h.lower

theorem convertPower {e : ℝ} (he : 0 ≤ e) :
    j ^ e ≤ (d.c₀⁻¹) ^ e * flowLambda L β ^ e := by
  rw [← Real.mul_rpow (inv_nonneg.mpr d.hc.le) h.hl.le]
  exact Real.rpow_le_rpow h.hj.le ((le_inv_mul_iff₀ d.hc).mpr h.low) he

-- Specialize the pointwise argument of AttachmentRowMarginalAndLossBounds.
theorem row : Auxiliary541.Row L β 1 := by
  have hL := h.hL
  have hβ := h.hb
  have hG := h.hg
  have hχ := h.hx
  have hζ := h.hz
  let G := flowG L β
  intro A B m hA hAB hm
  have hm1 : 1 ≤ m := by rcases hm with rfl | rfl <;> norm_num
  have h := exterior_deletion_loss_nonneg hL hβ A B hAB m hm1
  dsimp only at h
  obtain ⟨_, _, _, hℓeq, hℓnn, -⟩ := h
  have hnum : (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ B) m x)).toReal =
      contactLossNum L β m A B := hℓeq
  have hnn : 0 ≤ contactLossNum L β m A B := hnum ▸ hℓnn
  have hD := Auxiliary1004.denominator_eq hβ m hm A
  have hDnn : 0 ≤ flowG L β * chiReal L β * zetaReal L β ^ (m - 1) * A.card := by positivity
  have hle := Auxiliary1004.num_le hL hβ A B m hm1 hnum
  have hrate := Auxiliary1004.attachRate_le_inv hL hβ hG m A
  refine ⟨hrate, div_nonneg hnn hDnn, ?_⟩
  have h1 : contactLoss L β m A B ≤ attachRate L β m A := by
    rw [attachRate, contactLoss, hD]
    rw [hD] at hDnn
    exact div_le_div_of_nonneg_right hle hDnn
  calc contactLoss L β m A B ≤ attachRate L β m A := h1
    _ ≤ G⁻¹ := hrate
    _ = 1 / G := one_div G |>.symm

end Data

open Auxiliary2991.PolynomialTestsOfOneAndTwoContactsOnHistory

/-- Both contact estimates, with the power needed by the pivotal tails. -/
theorem polynomial (d : Params) (j₁ j₃ j₄ : ℕ) :
    ∃ J₀ : ℕ, ∃ P > (0 : ℝ), ∀ {J L : ℕ} {β : ℝ≥0} {j : ℝ}, J₀ ≤ J → Data d J L β j →
      let G := flowG L β
      let χ := chiReal L β
      let g := Auxiliary530.gfull L β j₁ 0 j₃ j₄
      let bound := ENNReal.ofReal (P * flowLambda L β ^ (1 - 1 / 2 : ℝ))
      Auxiliary536.twoBracket L β (fun ω A F _ _ _ y => g ω A F (y 0) (y 1)) ≤ bound ∧
      rootBracket L β (fun ω A =>
        ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
          (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
            ENNReal.ofReal (interaction L ((c : Site) - b)) *
              ∑' y : F.val, Y L β A F * g ω A F c y) / ENNReal.ofReal (G * χ ^ 2) ≤ bound := by
  let ε := (1/2 : ℝ)
  have hε : 0 < ε := by norm_num [ε]
  let j₂ := 0
  let K₀ := d.K₀
  let C₀ := d.C₀
  let c₀ := d.c₀
  have hC₀ : 0 < C₀ := d.hC
  have hc₀ : 0 < c₀ := d.hc
  have hK₀ : 1 ≤ K₀ := d.hK
  let Cmom := d.Cmom
  let Cpiv := d.Cpiv
  let M := d.M
  obtain ⟨s, hs⟩ := exists_nat_ge ((K₀ + 1) / ε)
  have horder : K₀ + 1 ≤ s * ε := (div_le_iff₀ hε).mp hs
  let n := 2 * s + 2
  let r := n * j₄
  let p := n * j₃
  let J := max (n * j₁ + n * j₂ + 2) (2 * r + 2 * p + 2)
  have hroot : n * j₁ + n * j₂ + 2 ≤ J := le_max_left _ _
  have hext : 2 * r + 2 * p + 2 ≤ J := le_max_right _ _
  let Cv := 1 + ∑ k ∈ Finset.range (J + 1), |Cmom k|
  have hCv : 0 < Cv := by unfold Cv; positivity
  have hdom (k : ℕ) (hk : k ≤ J) : Cmom k ≤ Cv := by
    have he := Finset.single_le_sum (f := fun i => |Cmom i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact (le_abs_self _).trans (he.trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨Cs, hsh⟩ := shell r p Cv (Cpiv (2 * r)) hCv
  let D := max Cs 1 * (2 ^ (n * j₁ + n * j₂ + 2) * (2 * Cv + max Cv 0)) *
    c₀⁻¹ * (max M 1) ^ r
  have hD : 0 < D := by unfold D; positivity
  let C := C₀ + C₀ / 2 + D / 2
  have hC : 0 < C := by unfold C; positivity

  let a := 2 ^ (j₄ + 1) * C
  have ha : 0 < a := by unfold a; positivity
  refine ⟨J, a * c₀⁻¹ ^ (1 - ε), by positivity, ?_⟩
  intro J' L β j hJ h G χ g bound
  have hL := h.hL
  have hβ := h.hb
  have hj := h.hj
  have hj1 := h.hj1
  have hg := h.lower
  have hb := h.hB
  have hP := h.finite
  have hloss := h.losses
  have hhalf := h.half
  have hm (k) (hk : 1 ≤ k) (hk' : k ≤ J) := h.vol k hk (hk'.trans hJ)
  have hsq := h.sq
  have hp (q) (hq : 1 ≤ q) (hq' : q ≤ J) := h.piv q hq (hq'.trans hJ)
  have he := h.expo
  have ht := h.time
  have hG := h.hg
  have hχ := h.hx
  have hκ := h.hclock.le
  let Y := Y L β
  let one (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
    rootBracket L β (fun ω A =>
      ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
        (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
          ENNReal.ofReal (interaction L ((c : Site) - b)) *
            ∑' y : F.val, f ω A F c y) / ENNReal.ofReal (G * χ ^ 2)
  have hshell := hsh L β hL hβ hhalf (fun k hk hk' =>
    ⟨(hm k hk (hk'.trans hext)).1,
     (hm k hk (hk'.trans hext)).2.1.trans (hdom k (hk'.trans hext))⟩) he
    (fun hr => hp (2 * r) (by omega) (by omega))
  have hmoment : one (fun ω A F c y => g ω A F c y ^ (2 * s + 2)) ≤
      ENNReal.ofReal (D * j ^ (-K₀)) := by
    refine highMoment hL hβ n j₁ j₂ j₃ j₄ Cv Cs c₀ M _ hCv hc₀ hg hb ht hκ ?_ hshell
    intro k hk hk'
    have hkj := hk'.trans hroot
    obtain ⟨-, hv, hsp⟩ := hm k hk hkj
    exact ⟨hv.trans (hdom k hkj), hsp.trans (ENNReal.ofReal_le_ofReal (hdom k hkj))⟩
  have hY : one (fun _ A F _ _ => Y A F) ≤ ENNReal.ofReal (C₀ * j) :=
    (congrArg (· / ENNReal.ofReal (G * χ ^ 2)) (Auxiliary530.one_const_eq_pair L β Y)).le.trans
      (firstMoment hL hβ hG hP hloss)
  have hY2 : one (fun _ A F _ _ => Y A F ^ 2) ≤ ENNReal.ofReal C₀ := by
    refine (congrArg (· / ENNReal.ofReal (G * χ ^ 2))
      (Auxiliary530.one_const_eq_pair L β (fun A F => Y A F ^ 2))).le.trans
      (hsq.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_of_le_one_right hC₀.le
      (Real.rpow_le_one hj.le hj1 (by norm_num))
  have hOne : one (fun ω A F c y => Y A F * g ω A F c y) ≤ ENNReal.ofReal (C * j ^ (1 - ε)) :=
    threshold hβ hj hj1 hε hK₀ horder hC₀ hD g hY hY2 hmoment
  have hTwo := reduction j₁ j₂ j₃ j₄ hG hχ hκ
  have hscale : (2 : ℝ≥0∞) ^ (j₄ + 1) * ENNReal.ofReal (C * j ^ (1 - ε)) =
      ENNReal.ofReal (2 ^ (j₄ + 1) * C * j ^ (1 - ε)) := by
    rw [mul_assoc (2 ^ (j₄ + 1) : ℝ),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ (j₄ + 1)),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

  have hu : ENNReal.ofReal (a * j ^ (1 - ε)) ≤ bound := by
    unfold bound
    rw [mul_assoc a]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (h.convertPower (e := 1 - ε) (by norm_num [ε])) ha.le)
  exact ⟨hTwo.trans ((mul_le_mul' le_rfl hOne).trans (hscale.le.trans hu)),
    hOne.trans ((le_mul_of_one_le_left bot_le (one_le_pow₀ (by norm_num :
      (1 : ℝ≥0∞) ≤ 2))).trans (hscale.le.trans hu))⟩

end
end Auxiliary2991.UniformDeficitPathErrorReductionOnHistory
end Z6

/-!
# Pair tests in the history units

Adapt the finite test argument of FiniteDeficitPathPairTestSum, normalizing the test function
by a fixed factor to meet the second moment threshold on the history.
-/

namespace Z6
namespace Auxiliary2991.UniformDeficitPathErrorReductionOnHistory
noncomputable section

open Auxiliary2977.PathErrorMajorantsAfterTruncationChoice
open FiniteDeficitPathPairTestSumAlt (lift_abs_sq order_one_or_two)
open Auxiliary1304 (pair loss)

variable {d : Params} {L J : ℕ} {β : ℝ≥0} {j : ℝ}

private theorem scaled (h : Data d J L β j) (f : Finset Site → ℝ≥0∞)
    (hf : ∀ A : Set Site, ∀ x, finLift f ((fun a : Site => x + a) '' A) = finLift f A)
    (hb : ∀ A, f A ≤ ENNReal.ofReal (3 / flowG L β))
    (hv : volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal (d.C₀ * j)) :
    let R := 1 + d.C₀
    ∃ g : Finset Site → ℝ≥0∞,
      (∀ A, finLift f A = ENNReal.ofReal R * finLift g A) ∧
      (∀ A : Set Site, ∀ x, finLift g ((fun a : Site => x + a) '' A) = finLift g A) ∧
      (∀ A, g A ≤ ENNReal.ofReal (3 / flowG L β)) ∧
      volumeBiased L β (fun A => finLift g A ^ 2) ≤ ENNReal.ofReal j := by
  intro R
  have hC := d.hC
  have hR : 1 ≤ R := le_add_of_nonneg_right hC.le
  have hr : 0 < R := one_pos.trans_le hR
  let a := ENNReal.ofReal R⁻¹
  let g := fun A => a * f A
  have hg (A) : finLift g A = a * finLift f A := by
    by_cases ha : A.Finite
    · obtain ⟨F, rfl⟩ := ha.exists_finset_coe
      rw [finLift_coe, finLift_coe]
    · simp [finLift, ha]
  refine ⟨g, fun A => ?_, fun A x => ?_, fun A => ?_, ?_⟩
  · rw [hg, ← mul_assoc, show ENNReal.ofReal R * a = 1 by
      unfold a
      rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one], one_mul]
  · rw [hg, hf, hg]
  · exact (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ hR))).trans (hb A)
  · simp_rw [hg, mul_pow]
    rw [Auxiliary214.volumeBiased_const_mul' _ _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine (mul_le_mul_right hv _).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_right (by unfold R; nlinarith) h.hj.le

private theorem term_bound (h : Data d J L β j) (k : Auxiliary541.Vec)
    (i l : Fin 3) (hil : i.val + l.val ≤ 2) (p p' : Fin 2) (q : Fin 3)
    (f : Finset Site → ℝ≥0∞) (heq : ∀ A, finLift f A = probe L β q k A)
    (hf : ∀ A : Set Site, ∀ x, finLift f ((fun a : Site => x + a) '' A) = finLift f A)
    (hb : ∀ A, f A ≤ ENNReal.ofReal (3 / flowG L β))
    (hv : volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal (d.C₀ * j)) :
    pair L β (summand L β k i l p p' q) ≤
      4 * ENNReal.ofReal ((1 + d.C₀) * |d.Cpair 3| * j ^ (1 + ca)) := by
  obtain ⟨g, hg, ht, hu, hz⟩ := scaled h f hf hb hv
  let m := p.val + 1
  let m' := p'.val + 1
  have hm := order_one_or_two p
  have hm' := order_one_or_two p'
  let W (A F : Set Site) := zz L β A ^ i.val * zz L β F ^ l.val
  let near : Auxiliary1304.Test := fun A F => W A F * Y L β A F * (finLift g A + loss L β m A F)
  let far : Auxiliary1304.Test := fun A F => W A F * finLift g F * loss L β m' A F
  let cross : Auxiliary1304.Test := fun A F => W A F * loss L β m F A * loss L β m' A F
  let edge : Auxiliary1304.Test := fun A F => W A F * ratio A F * loss L β m A F * loss L β m' A F
  let sum : Auxiliary1304.Test := fun A F => near A F + far A F + cross A F + edge A F
  let R := ENNReal.ofReal (1 + d.C₀)
  have hr : 1 ≤ R := ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_right d.hC.le)
  let b := ENNReal.ofReal (|d.Cpair 3| * j ^ (1 + ca))
  have hforce := h.forcing 3 (by norm_num) g ht (fun A _ => hu A) hz i.val l.val hil
  have hcap : ENNReal.ofReal (d.Cpair 3 * j ^ (1 + ca)) ≤ b :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg h.hj.le _))
  have hmix : ENNReal.ofReal (d.Cpair 3 * j ^ (1 + 1 / 200 : ℝ)) ≤ b := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_ge h.hj h.hj1
      (by norm_num [ca])) (Real.rpow_nonneg h.hj.le _) (abs_nonneg _)
  have hnear : pair L β near ≤ b := (hforce m m' hm hm').1.trans hcap
  have hfar : pair L β far ≤ b := (hforce m' m hm' hm).2.1.trans hmix
  have hcross : pair L β cross ≤ b := (hforce m m' hm hm').2.2.2.1.trans hcap
  have hedge : pair L β edge ≤ b := (hforce m m' hm hm').2.2.2.2.trans hcap
  have hsum : pair L β sum ≤ 4 * b := by
    unfold sum
    rw [pair_plus h.hb, pair_plus h.hb, pair_plus h.hb]
    exact (add_le_add (add_le_add (add_le_add hnear hfar) hcross) hedge).trans_eq (by ring)
  have hle (A F : Set Site) : summand L β k i l p p' q A F ≤ R * sum A F := by
    unfold summand
    rw [← heq, ← heq, hg, hg]
    change W A F * (Y L β A F * (R * finLift g A + loss L β m A F) +
      (R * finLift g F + loss L β m F A) * loss L β m' A F +
      ratio A F * loss L β m A F * loss L β m' A F) ≤ _
    have hs (x : ℝ≥0∞) : x ≤ R * x := le_mul_of_one_le_left bot_le hr
    refine le_trans (mul_le_mul_right (add_le_add (add_le_add
      (mul_le_mul_right (add_le_add le_rfl (hs _)) _)
      (mul_le_mul_left (add_le_add le_rfl (hs _)) _)) (hs _)) _) ?_
    exact le_of_eq (by unfold sum near far cross edge; ring)
  have hmul : pair L β (fun A F => R * sum A F) = R * pair L β sum :=
    Auxiliary282.pairE_const_mul R ENNReal.ofReal_ne_top sum
  refine (pair_mono hle).trans (hmul.le.trans ((mul_le_mul_right hsum _).trans_eq ?_))
  have hC := d.hC
  unfold R b
  rw [mul_assoc (1 + d.C₀), ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + d.C₀)]
  ring

theorem test_bounds (h : Data d J L β j) :
    PairBounds L β (testsBound L β (432 * ((1 + d.C₀) * |d.Cpair 3|) * d.c₀⁻¹ ^ (1 + ca))) := by
  apply pair_bounds h.hb
  have hL := h.hL
  have hβ := h.hb
  let G := flowG L β
  have hG : 0 < G := h.hg
  have hvar := h.variance
  have hη₁ : eta1 L β ≤ ENNReal.ofReal (d.C₀ * j) :=
    le_trans le_self_add (le_trans le_self_add hvar)
  have hη₂ : eta2 L β ≤ ENNReal.ofReal (d.C₀ * j) :=
    le_trans le_add_self (le_trans le_self_add hvar)
  have hmark_var (θ : UnitAddTorus (Fin 6)) :
      markVariance L β θ ≤ ENNReal.ofReal (d.C₀ * j) :=
    (le_iSup (markVariance L β) θ).trans (le_trans le_add_self hvar)
  have hrate (m : ℕ) (hm : m = 1 ∨ m = 2) (A : Finset Site) :
      attachRate L β m A ∈ Set.Icc 0 G⁻¹ := by
    refine ⟨div_nonneg ENNReal.toReal_nonneg (by positivity), ?_⟩
    by_cases hA : A.Nonempty
    · exact (h.row A ∅ m hA (by simp) hm).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      simpa [attachRate] using inv_nonneg.mpr hG.le
  have hlift_rate (m : ℕ) (hm : m = 1 ∨ m = 2) (A : Set Site) :
      finLift (attachRate L β m) A ∈ Set.Icc 0 G⁻¹ := by
    by_cases hA : A.Finite
    · obtain ⟨F, rfl⟩ := hA.exists_finset_coe
      simpa only [finLift_coe] using hrate m hm F
    · simp [finLift, hA, inv_nonneg.mpr hG.le]
  have hmean₁ := Auxiliary154.attach_mean hL hβ
  have hinv : 1 ≤ G⁻¹ := by
    have h := (Auxiliary1046.mean_mem_Icc hβ _ (hlift_rate 1 (Or.inl rfl))).2
    rwa [hmean₁] at h
  have hmean₂ := Auxiliary1046.mean_mem_Icc hβ _ (hlift_rate 2 (Or.inr rfl))

  refine iSup_le fun k => ?_
  let θ := Auxiliary541.angle k.val
  let f (q : Fin 3) : Finset Site → ℝ≥0∞ :=
    if q = 0 then fun A => ENNReal.ofReal |attachRate L β 1 A - 1|
    else if q = 1 then fun A => ENNReal.ofReal |centredD2 L β A|
    else fun A => ‖markResidual L β θ (A : Set Site)‖ₑ
  have hf_eq (q : Fin 3) (A : Set Site) : finLift (f q) A = probe L β q k.val A := by
    by_cases hq₀ : q = 0
    · simp only [f, probe, Auxiliary1304.D₁, Auxiliary1304.D₂, ite_eq_left hq₀]
    · by_cases hq₁ : q = 1
      · simp only [f, probe, Auxiliary1304.D₁, Auxiliary1304.D₂, ite_eq_right hq₀, ite_eq_left hq₁]
        rfl
      · simp only [f, probe, Auxiliary1304.D₁, Auxiliary1304.D₂, ite_eq_right hq₀, ite_eq_right hq₁]
        exact Auxiliary1046.finLift_residual_norm θ A
  have hf_trans (q : Fin 3) (A : Set Site) (x : Site) :
      finLift (f q) ((fun a : Site => x + a) '' A) = finLift (f q) A := by
    simpa only [add_comm x] using Auxiliary227.finLift_image (f q) (fun F z => by
      by_cases hq₀ : q = 0
      · simp only [f, ite_eq_left hq₀, Auxiliary1046.attachRate_translate]
      · by_cases hq₁ : q = 1
        · simp only [f, ite_eq_right hq₀, ite_eq_left hq₁, centredD2, Auxiliary1046.attachRate_translate]
        · simpa only [f, ite_eq_right hq₀, ite_eq_right hq₁] using Auxiliary1046.residual_norm_translate hL hβ θ F z)
      A x
  have hf_bound (q : Fin 3) (A : Finset Site) :
      f q A ≤ ENNReal.ofReal (3 / G) := by
    by_cases hq₀ : q = 0
    · simp only [f, ite_eq_left hq₀]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_le, div_eq_mul_inv]
      have ⟨hlo, hhi⟩ := hrate 1 (Or.inl rfl) A
      constructor <;> linarith
    · by_cases hq₁ : q = 1
      · simp only [f, ite_eq_right hq₀, ite_eq_left hq₁, centredD2]
        apply ENNReal.ofReal_le_ofReal
        rw [abs_le, div_eq_mul_inv]
        have ⟨hlo, hhi⟩ := hrate 2 (Or.inr rfl) A
        have ⟨hlo', hhi'⟩ := hmean₂
        constructor <;> linarith
      · simp only [f, ite_eq_right hq₀, ite_eq_right hq₁, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (Auxiliary541.mark hL hβ hG k.val k.property A)
  have hf_var (q : Fin 3) : volumeBiased L β (fun A => finLift (f q) A ^ 2) ≤
      ENNReal.ofReal (d.C₀ * j) := by
    by_cases hq₀ : q = 0
    · simpa only [f, ite_eq_left hq₀, lift_abs_sq, eta1, hmean₁] using hη₁
    · by_cases hq₁ : q = 1
      · simpa only [f, ite_eq_right hq₀, ite_eq_left hq₁, lift_abs_sq, eta2] using hη₂
      · simp only [f, ite_eq_right hq₀, ite_eq_right hq₁]
        simp_rw [Auxiliary1046.finLift_residual_norm θ]
        exact hmark_var θ

  let a := (1 + d.C₀) * |d.Cpair 3|
  let b := ENNReal.ofReal (a * j ^ (1 + ca))
  have hterm (i l : Fin 3) (hil : i.val + l.val ≤ 2) (p p' : Fin 2) (q : Fin 3) :
      pair L β (summand L β k.val i l p p' q) ≤ 4 * b :=
    term_bound h k.val i l hil p p' q (f q) (hf_eq q) (hf_trans q) (hf_bound q) (hf_var q)
  let Tsum := fun x => ∑ i : Fin 3, ∑ l ∈ Finset.univ.filter (fun l : Fin 3 => i.val + l.val ≤ 2),
      ∑ p : Fin 2, ∑ p' : Fin 2, ∑ q : Fin 3, pair L β (summand L β x i l p p' q)
  have hsum : Tsum k.val ≤
      ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _p : Fin 2, ∑ _p' : Fin 2, ∑ _q : Fin 3, 4 * b := by
    dsimp only [Tsum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (Finset.sum_le_sum (fun j hj => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => bot_le))
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ =>
      Finset.sum_le_sum fun q _ => hterm i j (Finset.mem_filter.mp hj).2 p p' q
  calc
    Tsum k.val ≤ _ := hsum
    _ = (432 : ℝ≥0∞) * b := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      norm_num [← mul_assoc]

    _ ≤ _ := by
      have hC := d.hC
      have ha : 0 ≤ a := by unfold a; positivity
      unfold b
      rw [show (432 : ℝ≥0∞) = ENNReal.ofReal 432 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 432), ← mul_assoc]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc (432 * _)]
      exact mul_le_mul_of_nonneg_left (h.convertPower (by norm_num [ca])) (by positivity)

end
end Auxiliary2991.UniformDeficitPathErrorReductionOnHistory
end Z6
