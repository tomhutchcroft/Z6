module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux3
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux5
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux6
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux7
import all Z6.Proofs.PhasedPathRemainderCurvatureBoundAux
import all Z6.Proofs.PathAndAttachmentSpatialMomentBounds
import all Z6.Proofs.PathAndAttachmentSpatialMomentBoundsAux
import all Z6.Proofs.CycleGeneratorChordBoundAux
import Z6.Proofs.PathErrorMajorantsAfterTruncationChoiceAltAux5
import Z6.Assembly.SwitchingLemma
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux

/-!
# High directional derivatives on a coarse history

The four positive measures and the Rayleigh factor are estimated before taking the signed
remainder.
-/

public section

open Classical MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Topology BigOperators

namespace Z6.Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory
noncomputable section

private abbrev Site := Fin 6 → ℤ

private theorem aux36_jet_mono {m : ℕ} {ξ B C : ℝ} {k : Space} {f : Space → ℂ}
    (hξ : 0 ≤ ξ) (h : Jet m ξ k f B) (hBC : B ≤ C) : Jet m ξ k f C :=
  ⟨h.hd, fun e i hi => (h.bd e i hi).trans (mul_le_mul_of_nonneg_right hBC (pow_nonneg hξ _))⟩

private theorem aux36_plain_coefficients {n : ℕ} [NeZero n] {G χ : ℝ}
    (S D R : ℝ) :
    (S * χ) ^ 2 * D ^ 2 * ((G * χ) ^ (n - 1) * (R * χ)) =
        (S ^ 2 * D ^ 2 * R) * G ^ (n - 1) * χ ^ (n + 2) ∧
    ((S * χ) ^ 3 * D) * D ^ 2 * ((G * χ) ^ (n - 1) * (R * χ)) =
        (S ^ 3 * D ^ 3 * R) * G ^ (n - 1) * χ ^ (n + 3) := by
  have hn : 1 ≤ n := NeZero.one_le
  constructor
  · have he : n + 2 = (n - 1) + 2 + 1 := by omega
    rw [he, pow_succ χ ((n - 1) + 2), pow_add χ (n - 1) 2]
    simp only [mul_pow]
    ring
  · have he : n + 3 = (n - 1) + 3 + 1 := by omega
    rw [he, pow_succ χ ((n - 1) + 3), pow_add χ (n - 1) 3]
    simp only [mul_pow]
    ring

private theorem aux36_high_on_history (n j : ℕ) [NeZero n] (hj : 1 ≤ j)
    (c₀ C₀ M : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (Cmom Cpiv : ℕ → ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ D > (0 : ℝ),
    ∀ (L : ℕ) (β : ℝ≥0) (jₕ : ℝ), 1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L →
      (1 / 2 : ℝ) ≤ (β : ℝ) → c₀ ≤ flowG L β → flowB L β ≤ M →
      0 < jₕ → jₕ ≤ 1 → c₀ * jₕ ≤ flowLambda L β →
      (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) →
      Chord.MomentBounds L β J Cmom Cpiv →
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * corrLength L β ^ (2 * k)) →
      Auxiliary367.pairs L β (fun A F => (mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β)) ^ 2) ≤
        ENNReal.ofReal C₀ →
      ∀ (w : Auxiliary580.Config → Auxiliary659.Weight n), (∀ ω A b c, w ω A b c ≤ 1) →
        (∀ A b c, Measurable (fun ω => w ω A b c)) → ∀ k, ‖k‖ * corrLength L β ≤ 1 →
        Jet (2 * j) (corrLength L β) k (Auxiliary659.err L β w)
          (D * (flowG L β * chiReal L β * cycleUnitU L β (n + 1)) * jₕ ^ (-(2 : ℤ))) := by
  let m := 2 * j
  let p := 2 * (n - 1 + 2)
  let J := max (p + 2) (j * p)
  let Q (l : ℕ) := 1 + |(|Cpiv l| * (2 * |M|) ^ l * (1 + Cmom (l + 2)) ^ (1 / 2 : ℝ))|
  let S (l : ℕ) := 2 ^ (2 * l) * (1 + |Cmom l|)
  let d : ℝ := 2 ^ m
  let R := Q (2 * (n - 1)) + S (j * 2)
  let E := C₀ + 2 * Q p + 2 * S (j * p)
  let DH := S j ^ 2 * d ^ 2 * R
  let DX := S j ^ 3 * d ^ 3 * R
  let DC := (n : ℝ) ^ 2 * d ^ 3 * S j ^ 2 * E
  let DD := 2 * d ^ 2 * S j * E
  let A := amp m (1 + |Cmom j|) ^ (m + 1)
  let B := 2 * DX * c₀ ^ (-(3 : ℝ)) + 2 * A * DH * c₀ ^ (-(2 : ℝ)) +
    DC * c₀ ^ (-(5 / 2 : ℝ)) + DD * c₀ ^ (-(3 / 2 : ℝ))
  have hQ (l : ℕ) : 1 ≤ Q l := le_add_of_nonneg_right (abs_nonneg _)
  have hS (l : ℕ) : 0 < S l := by unfold S; positivity
  have hd : 0 < d := by unfold d; positivity
  have hR : 0 < R := add_pos_of_nonneg_of_pos (zero_le_one.trans (hQ _)) (hS _)
  have hE : 0 < E := by
    have := hQ p
    have := hS (j * p)
    unfold E
    linarith
  have hA : 0 < A := by unfold A amp; positivity
  have hB : 0 < B := by unfold B DX DH DC DD; positivity
  refine ⟨J, le_trans (by omega : 1 ≤ p + 2) (le_max_left _ _), B / c₀, by positivity, ?_⟩
  intro L β jₕ hL hb hhalf hg hM hjₕ hj₁ hlam hbond hm hs hY w hw hwm k hk
  let G := flowG L β
  let χ := chiReal L β
  let ξ := corrLength L β
  let U := G * χ * cycleUnitU L β (n + 1)
  let N := G ^ (n + 2) * χ ^ (n + 3)
  have hG : 0 < G := hc₀.trans_le hg
  have hχ : 0 < χ := chiReal_pos (by simpa using hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hb₀ : 0 < (β : ℝ) := by linarith
  have hb₀' : 0 < β := NNReal.coe_pos.mp hb₀
  have hξ : 0 < ξ := Auxiliary92.corrLength_pos hL hb₀ hb
  have hsW := Auxiliary631.switchingFactor_pos hL hb₀'
  have hClock : 0 < clockScale L β := div_pos (mul_pos hG hχ) hsW
  have hJp : p + 2 ≤ J := le_max_left _ _
  have hJm (i : ℕ) (hi : i ≤ p) : j * i ≤ J :=
    (Nat.mul_le_mul_left j hi).trans (le_max_right _ _)
  have hoff (l : ℕ) (hl : l ≤ p) (F : Finset Site) (u : Site) :
      (∫⁻ ω, ∑' v : clusterOff F ω u, Auxiliary367.dist (clockScale L β) (closeAt F ω) u v ^ l
        ∂percolationMeasure L β) ≤ susceptibility L β * ENNReal.ofReal (Q l) := by
    by_cases h : l = 0
    · subst l
      simp only [pow_zero, ENNReal.tsum_set_const, mul_one]
      have he := Auxiliary47.offMoment_one_le_susceptibility L β F u
      simp only [offMoment, pow_one] at he
      exact he.trans (le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.mpr (hQ _)))
    · refine (Chord.pivotal_clock hb hhalf hG hM hm l (by omega) (by omega) F u).trans ?_
      apply mul_le_mul_right
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  have hsp (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ J) :
      (∑' z, twoPoint L β z * aux36_weight (2 * i) ξ z) ≤ ENNReal.ofReal (S i * χ) := by
    exact aux36_weight_mass hL hb hξ le_rfl (abs_nonneg _)
      ((hs i hi hij).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  have hJ : (∑' z, ENNReal.ofReal (interaction L z) * aux36_weight m ξ z) ≤ ENNReal.ofReal d :=
    Auxiliary581.weighted_interaction_mass hL _ _ (aux36_weight_bond hξ hbond)
  have hS₁ := hsp j hj (by simpa only [Nat.mul_one] using hJm 1 (by unfold p; omega))
  have hS₂ : (∑' z, twoPoint L β z * ENNReal.ofReal (((1 + ‖latticeEuclid z‖ / ξ) ^ m) ^ 2)) ≤
      ENNReal.ofReal (S (j * 2) * χ) := by
    simpa only [aux36_weight, m, pow_mul, Nat.mul_assoc] using
      hsp (j * 2) (by omega) (hJm 2 (by unfold p; omega))
  have hSp : (∑' z, twoPoint L β z * aux36_weight (m * p) ξ z) ≤ ENNReal.ofReal (S (j * p) * χ) := by
    simpa only [m, Nat.mul_assoc] using hsp (j * p) (Nat.mul_pos hj (by unfold p; omega)) (hJm p le_rfl)
  have hp := aux36_pair_budget (n := n) (m := m) hL hb hb₀' hξ le_rfl hd hC₀.le
    (zero_le_one.trans (hQ p)) (hS (j * p)).le hG (aux36_weight_bond hξ hbond)
    (hoff p le_rfl) hSp hY
  have hraw := hoff (2 * (n - 1)) (by unfold p; omega) ∅ (0 : Site)
  have hEmpty (ω : Auxiliary580.Config) : clusterOff ∅ ω (0 : Site) = cluster ω 0 := by
    rw [clusterOff_of_notMem (Finset.notMem_empty _), Auxiliary271.closeAt_empty]
  have he : susceptibility L β = ENNReal.ofReal χ := by
    unfold χ
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  simp only [Auxiliary271.closeAt_empty, he, ← ENNReal.ofReal_mul hχ.le, ← ENNReal.ofReal_pow
    (div_nonneg (Nat.cast_nonneg _) hClock.le), Auxiliary367.dist] at hraw
  have hroot := (Auxiliary581.lintegral_pivotal_weight L β (n - 1) (fun z => (1 + ‖latticeEuclid z‖ / ξ) ^ m)
      (b := 1) one_pos (D := χ * Q (2 * (n - 1))) (by positivity [zero_le_one.trans (hQ (2 * (n - 1)))])
      (by positivity [hS (j * 2)]) (fun _ => by positivity)
      (by
        simp only [one_pow, mul_one]
        refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) hraw
        exact tsum_congr_set_coe
          (fun x : Site => ENNReal.ofReal (((pivotalDist ω 0 x : ℝ) / clockScale L β) ^ (2 * (n - 1))))
          (hEmpty ω).symm) hS₂ hClock).2.2
  have hend := aux36_end_mass (n := n) (m := m) hL hb hb₀' hG (R := R * χ) (by
    simpa only [one_pow, mul_one, R, add_mul, mul_comm χ] using hroot)
  let H := fun k => Auxiliary659.path L β w (fun F u v => Auxiliary580.vol L β (pathUnion F) u v k)
  let X := fun k => Auxiliary659.path L β w (fun F u v => Auxiliary580.att L β k u v)
  let Y := fun k => Auxiliary659.path L β w (fun F u v =>
    ∫ ω, labelledRootAttachment L β (pathUnion F) ω v u (fun z => F16.latticePhase k (-z))
      ∂percolationMeasure L β)
  let Ch := fun k => Auxiliary659.path L β w (fun F u v => Auxiliary580.vol L β (pathUnion F) u v k *
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), ((mergeRate L (F i) (F j)).toReal : ℂ)))
  let Del := fun k => Auxiliary659.path L β w (fun F u v => Auxiliary659.loss L β k (pathUnion F) u v)
  have hHraw := aux36_path_ctrl hξ hb w hw hwm _ (fun F => aux36_deficit_cost L β m ξ (pathUnion F))
    (fun F u v => aux36_deficit_form hξ hb (pathUnion F) u v)
  have hHbudget := aux36_plain_mass (n := n) hξ hb (fun F => aux36_deficit_cost L β m ξ (pathUnion F))
    (A := (S j * χ) ^ 2) hd.le (sq_nonneg _) (by positivity) hJ
    (fun F u v => by
      rw [ENNReal.ofReal_pow (mul_nonneg (hS j).le hχ.le)]
      exact aux36_deficit_budget hξ (pathUnion F) u v hS₁) hend
  have hHs := (aux36_plain_coefficients (n := n) (G := G) (χ := χ) (S j) d R).1
  have hXs := (aux36_plain_coefficients (n := n) (G := G) (χ := χ) (S j) d R).2
  have hH : Ctrl m ξ H (ENNReal.ofReal (DH * G ^ (n-1) * χ ^ (n+2))) :=
    hHraw.mono (hHbudget.trans_eq (congrArg ENNReal.ofReal hHs))
  have hAtt (rev : Bool) :
      Ctrl m ξ (fun k => Auxiliary659.path L β w (fun F u v =>
        ∫ ω, labelledRootAttachment L β (pathUnion F) ω (if rev then v else u) (if rev then u else v)
          (fun z => F16.latticePhase k (if rev then -z else z)) ∂percolationMeasure L β))
        (ENNReal.ofReal (DX * G ^ (n-1) * χ ^ (n+3))) := by
    let f := fun (F : Auxiliary580.T n) (u v : Site) =>
      if u ∉ pathUnion F ∧ v ∉ pathUnion F then
        if rev then aux36_attach_cost L β m ξ (pathUnion F) v u else aux36_attach_cost L β m ξ (pathUnion F) u v
      else 0
    have hb' : ∀ F u v, f F u v ≤ ENNReal.ofReal ((S j * χ) ^ 3 * d) * aux36_weight m ξ (v - u) := by
      intro F u v
      unfold f
      split
      next h =>
        rw [ENNReal.ofReal_mul (by positivity [hS j]), ENNReal.ofReal_pow (by positivity [hS j])]
        cases rev
        · exact aux36_attach_mass hξ (pathUnion F) ⟨u, h.1⟩ ⟨v, h.2⟩ hS₁ hJ ENNReal.ofReal_ne_top
        · rw [← neg_sub u v, aux36_weight_neg]
          exact aux36_attach_mass hξ (pathUnion F) ⟨v, h.2⟩ ⟨u, h.1⟩ hS₁ hJ ENNReal.ofReal_ne_top
      · exact zero_le
    have hu := aux36_path_ctrl (m := m) hξ hb w hw hwm (fun F u v k =>
      ∫ ω, labelledRootAttachment L β (pathUnion F) ω (if rev then v else u) (if rev then u else v)
        (fun z => F16.latticePhase k (if rev then -z else z)) ∂percolationMeasure L β) f (fun F u v => by
      have hp : u.val ∉ pathUnion F ∧ v.val ∉ pathUnion F := ⟨u.property, v.property⟩
      dsimp only [f]
      simp only [ite_eq_left hp]
      cases rev
      · simpa using aux36_attach_form (L := L) (m := m) (β := β) hξ (pathUnion F) u v false
      · simpa using aux36_attach_form (L := L) (m := m) (β := β) hξ (pathUnion F) v u true)
    exact hu.mono ((aux36_plain_mass hξ hb f hd.le (by positivity [hS j])
      (by positivity) hJ hb' hend).trans_eq (congrArg ENNReal.ofReal hXs))
  have hX : Ctrl m ξ X (ENNReal.ofReal (DX * G ^ (n-1) * χ ^ (n+3))) := hAtt false
  have hY' : Ctrl m ξ Y (ENNReal.ofReal (DX * G ^ (n-1) * χ ^ (n+3))) := hAtt true
  have hChraw := aux36_path_ctrl (m := m) hξ hb w hw hwm
    (fun F u v k => Auxiliary580.vol L β (pathUnion F) u v k *
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), ((mergeRate L (F i) (F j)).toReal : ℂ)))
    (fun F u v => aux36_deficit_cost L β m ξ (pathUnion F) u v * Auxiliary1100.chords L F) (fun F u v => by
      let r : ℝ := ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (mergeRate L (F i) (F j)).toReal
      have hr : 0 ≤ r := by unfold r; positivity
      have he : ENNReal.ofReal r ≤ Auxiliary1100.chords L F := by
        unfold r Auxiliary1100.chords
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
        exact Finset.sum_le_sum fun _ _ => ENNReal.ofReal_toReal_le
      have h := (aux36_deficit_form (m := m) hξ hb (pathUnion F) u v).cast_mul
        (d := fun _ => ENNReal.ofReal r) measurable_const
      have h' := h.mono (b := fun _ =>
        aux36_deficit_cost L β m ξ (pathUnion F) u v * Auxiliary1100.chords L F) (fun _ => by
          rw [mul_comm (ENNReal.ofReal r)]
          exact mul_le_mul_right he _)
      have e (k : Space) : (r : ℂ) * Auxiliary580.vol L β (pathUnion F) u v k =
          Auxiliary580.vol L β (pathUnion F) u v k *
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), ((mergeRate L (F i) (F j)).toReal : ℂ)) := by
        rw [mul_comm (r : ℂ)]
        simp only [r, Complex.ofReal_sum]
      change aux36_Form m ξ (fun _ : Unit => fun k =>
        ((ENNReal.ofReal r).toReal : ℂ) * Auxiliary580.vol L β (pathUnion F) u v k)
        (fun _ => aux36_deficit_cost L β m ξ (pathUnion F) u v * Auxiliary1100.chords L F) at h'
      simpa only [ENNReal.toReal_ofReal hr, e] using h')
  have hCh : Ctrl m ξ Ch (ENNReal.ofReal (DC * χ ^ (n+3) * G ^ ((n : ℝ) - 1 / 2))) := by
    apply hChraw.mono
    exact aux36_chord_mass hξ hb (fun R hR F hF => ((switching_lemma hL hb₀' hb).1 R hR F hF).2)
      hsW hd (hS j).le hG hχ hJ hS₁ hp
  have hDelraw := aux36_path_ctrl (m := m) hξ hb w hw hwm
    (fun F u v k => Auxiliary659.loss L β k (pathUnion F) u v)
    (fun F => aux36_domain_cost L β m ξ (pathUnion F))
    (fun F u v => aux36_domain_form hb hξ (pathUnion F) u v)
  have hDel : Ctrl m ξ Del (ENNReal.ofReal (DD * χ ^ (n+3) * G ^ ((n : ℝ) + 1 / 2))) :=
    hDelraw.mono (aux36_domain_mass hL hb hb₀' hξ hd (hS j).le hG hχ hJ hS₁ hp)
  have jX := hX.jet (by positivity [show 0 < DX by unfold DX; positivity [hS j]]) hξ (w := k)
  have jY := hY'.jet (by positivity [show 0 < DX by unfold DX; positivity [hS j]]) hξ (w := k)
  have hDC : 0 ≤ DC := by unfold DC; positivity
  have jC := hCh.jet (by positivity) hξ (w := k)
  have jD := hDel.jet (by positivity [show 0 < DD by unfold DD; positivity [hS j]]) hξ (w := k)
  have jH := hH.jet (by positivity [show 0 < DH by unfold DH; positivity [hS j]]) hξ (w := k)
  have hMom := (hs j hj (by simpa only [Nat.mul_one] using hJm 1 (by unfold p; omega))).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hξ.le _))
  have jR := rayleigh_mul hL hb hG hξ (by positivity [show 0 < DH by unfold DH; positivity [hS j]])
    (abs_nonneg _) hk hMom jH
  let RTerm := fun x => markRayleigh L β (F19.rescaledTorusFrequency 1 x) * H x
  have hRTerm : Jet m ξ k RTerm (A * (DH * G ^ (n-1) * χ ^ (n+2))) := jR
  have hcomb := ((((jX.plus jY 1).plus hRTerm (-(2 * G * χ : ℝ) : ℂ)).plus jC (-1)).plus jD (-1))
  have heF : (fun x => (((X x + (1 : ℂ) * Y x) + (-(2 * G * χ : ℝ) : ℂ) * RTerm x)
      + (-1 : ℂ) * Ch x) + (-1 : ℂ) * Del x) = Auxiliary659.err L β w := by
    funext x
    have hfreq : F19.rescaledTorusFrequency 1 x = Auxiliary580.θ x := by
      funext i
      simp [F19.rescaledTorusFrequency, Auxiliary580.θ]
    simp only [Auxiliary659.err, Auxiliary659.center, RTerm, hfreq, H, X, Y, Ch, Del, one_mul,
      neg_mul, sub_eq_add_neg, mul_assoc]
    ring
  rw [heF] at hcomb
  refine aux36_jet_mono hξ.le hcomb ?_
  have hbase (s : ℝ) (hs : s ≤ (n + 2 : ℕ)) :
      G ^ s ≤ G ^ (n + 2) * c₀ ^ (s - ((n+2 : ℕ) : ℝ)) := by
    calc
      G ^ s = G ^ (n + 2) * G ^ (s - ((n+2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hG]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hc₀ hg (sub_nonpos.mpr hs)) (by positivity)
  have hG3 : G ^ (n - 1) ≤ G ^ (n + 2) * c₀ ^ (-(3 : ℝ)) := by
    have h := hbase ((n - 1 : ℕ) : ℝ) (by exact_mod_cast (show n - 1 ≤ n + 2 by omega))
    have eq : ((n - 1 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ) = -(3 : ℝ) := by
      rw [Nat.cast_sub NeZero.one_le]
      push_cast
      ring
    simpa only [eq, Real.rpow_natCast] using h
  have hG2 : G ^ n ≤ G ^ (n + 2) * c₀ ^ (-(2 : ℝ)) := by
    have h := hbase (n : ℝ) (by exact_mod_cast Nat.le_add_right n 2)
    have eq : (n : ℝ) - ((n + 2 : ℕ) : ℝ) = -(2 : ℝ) := by push_cast; ring
    simpa only [eq, Real.rpow_natCast] using h
  have hc : G ^ ((n : ℝ) - 1 / 2) ≤ G ^ (n + 2) * c₀ ^ (-(5 / 2 : ℝ)) := by
    have h := hbase ((n : ℝ) - 1 / 2) (by push_cast; linarith)
    have eq : (n : ℝ) - 1 / 2 - ((n + 2 : ℕ) : ℝ) = -(5 / 2 : ℝ) := by push_cast; ring
    rwa [eq] at h
  have hd' : G ^ ((n : ℝ) + 1 / 2) ≤ G ^ (n + 2) * c₀ ^ (-(3 / 2 : ℝ)) := by
    have h := hbase ((n : ℝ) + 1 / 2) (by push_cast; linarith)
    have eq : (n : ℝ) + 1 / 2 - ((n + 2 : ℕ) : ℝ) = -(3 / 2 : ℝ) := by push_cast; ring
    rwa [eq] at h
  have hN : 0 < N := by unfold N; positivity
  have hReduction : N ≤ (U / c₀) * jₕ ^ (-(2 : ℤ)) := by
    have hUL : U = flowLambda L β * N := Auxiliary2977.PathErrorMajorantsAfterTruncationChoice.unit_eq n L β
    have hy : jₕ ≤ flowLambda L β / c₀ := (le_div_iff₀ hc₀).mpr (by simpa only [mul_comm] using hlam)
    have h1 : 1 ≤ (flowLambda L β / c₀) * jₕ ^ (-(2 : ℤ)) := by
      calc
        _ ≤ jₕ⁻¹ := one_le_inv₀ hjₕ |>.2 hj₁
        _ = jₕ * jₕ ^ (-(2 : ℤ)) := by rw [zpow_neg, zpow_ofNat]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hy (by positivity)
    calc
      _ ≤ N * ((flowLambda L β / c₀) * jₕ ^ (-(2 : ℤ))) := le_mul_of_one_le_right hN.le h1
      _ = _ := by rw [hUL]; ring
  have hGpow : G * G ^ (n - 1) = G ^ n := by rw [← pow_succ', Nat.sub_add_cancel NeZero.one_le]
  have hχpow : χ * χ ^ (n + 2) = χ ^ (n+3) := by rw [← pow_succ']
  simp only [norm_one, norm_neg, one_mul, Complex.norm_real, Real.norm_of_nonneg
    (show 0 ≤ 2 * G * χ by positivity)]
  calc
    _ = 2 * DX * G ^ (n - 1) * χ ^ (n+3) + 2 * A * DH * (G * G ^ (n - 1)) *
        (χ * χ ^ (n+2)) + DC * χ ^ (n+3) * G ^ ((n : ℝ) - 1 / 2) +
        DD * χ ^ (n+3) * G ^ ((n : ℝ) + 1 / 2) := by ring
    _ ≤ B * N := by
      rw [hGpow, hχpow]
      unfold B N
      rw [add_mul, add_mul, add_mul]
      refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
      · exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hG3 (by positivity [show 0 < DX by unfold DX; positivity [hS j]]))
          (by positivity)).trans_eq (by ring)
      · exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hG2 (by positivity [show 0 < DH by unfold DH; positivity [hS j]]))
          (by positivity)).trans_eq (by ring)
      · exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq
          (by ring)
      · exact (mul_le_mul_of_nonneg_left hd' (by positivity [show 0 < DD by unfold DD; positivity [hS j]])).trans_eq
          (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hReduction hB.le).trans_eq (by ring)

end
end Z6.Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory
