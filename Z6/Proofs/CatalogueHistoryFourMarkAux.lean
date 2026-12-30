module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Proofs.DecoratedCycleFourMarkCapAndTailAux3
public import Z6.Proofs.OddFirstCycleSmallRateBoundaryAux
import all Z6.Proofs.GenuineGraphLeafSumsAndTruncation
import Z6.Proofs.JoiningPairMomentsAndPowerTails
import Z6.Proofs.PivotalPairAllPowerTail
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import all Z6.Proofs.TwoSeededCycleSwitching
import Z6.Combinatorics.PivotalOrder
import Z6.Assembly.SwitchingLemma
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Assembly.MomentGenerator
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Proofs.GenuineParityIdentificationMass
import Z6.Proofs.DecoratedCycleFourMarkCapAndTailAux
import Z6.Proofs.DecoratedCycleFourMarkCapAndTailAux2
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux

/-! # Four-mark reduction on a coarse history: pointwise estimates -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

namespace Auxiliary2839

open Auxiliary1457 in
/-- The two-contact tail bound uses only local moments and a uniform positive lower flow bound. -/
theorem tail_hist (r : ℕ) (hr : 2 ≤ r) (ν Q : ℝ)
    (hν : 0 < ν) (hQ : 0 < Q) (c₀ M : ℝ) (hc₀ : 0 < c₀) (Cmom Cpiv : ℕ → ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ C > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0},
      1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L → 1 / 2 ≤ (β : ℝ) →
      c₀ ≤ flowG L β → flowB L β ≤ M → 0 < flowLambda L β → flowLambda L β ≤ 1 →
      (∀ k : ℕ, 1 ≤ k → k ≤ J →
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom k) →
      (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
        (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
          ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * zetaReal L β ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A =>
              ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (q + 1))) ^ (1 / 2 : ℝ)) →
      ∀ m : ℕ, m ≤ 1 →
        Auxiliary366.contactBracket L β (tailTest L β r (flowLambda L β ^ (-ν)) m) ≤
          ENNReal.ofReal (C * flowLambda L β ^ Q) := by
  let p : ℝ := (Q + 1) / ν
  have hp : 0 ≤ p := by unfold p; positivity
  have hνp : ν * p = Q + 1 := by unfold p; field_simp [hν.ne']
  obtain ⟨k, hk⟩ := exists_nat_ge ((r : ℝ) + 1 + p)
  let n := k + 1
  let j := 2 * n
  have hn : 1 ≤ n := by unfold n; omega
  have hj : 1 ≤ j := by unfold j; omega
  have hnj : n ≤ j := by unfold j; omega
  have hjr : (r : ℝ) + 1 + p ≤ j := hk.trans (by exact_mod_cast (show k ≤ j by unfold j n; omega))
  let B := 1 + ∑ i ∈ Finset.range (j + 3), |Cmom i|
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hBC (i : ℕ) (hi : i ≤ j + 2) : Cmom i ≤ B := by
    have hh := Finset.single_le_sum (f := fun i => |Cmom i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (show i < j + 3 by omega))
    unfold B
    linarith [le_abs_self (Cmom i)]
  let Cp := max 1 (Cpiv j)
  have hCp : 0 < Cp := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨Kr, hKr, hrate⟩ := Auxiliary1205.pair_score n hn
  let V := Kr * B * M ^ j
  let H := (2 * |M|) ^ j * Cp * (1 + B) ^ (1 / 2 : ℝ)
  let S := (5 : ℝ) ^ ((j : ℝ) - 1) * (1 + B + B + V + H)
  have hV : 0 ≤ V := by unfold V j; rw [pow_mul]; positivity
  have hS : 0 < S := by unfold S H; positivity
  let C := (2 : ℝ) ^ (r - 2) * 2 * (S / c₀)
  refine ⟨j+2, by omega, C, by unfold C; positivity, ?_⟩
  intro L β hL₁ hβ hhalf hGlow hBM hl hl₁ hvol hpiv m hm
  let lam := flowLambda L β
  let G := flowG L β
  let χ := chiReal L β
  let ζ := zetaReal L β
  let μ := Auxiliary366.marksLaw L β (clockScale L β)
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG : 0 < G := hc₀.trans_le hGlow
  have hχ : 0 < χ := chiReal_pos hβ'
  have hζ : 0 < ζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hclock : 0 ≤ clockScale L β := by
    unfold clockScale switchingFactor
    have hβpos : 0 < (β : ℝ) := by linarith
    exact (div_pos (mul_pos hG hχ) (div_pos (entryJ_pos hL₁)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβpos (entryJ_pos hL₁)))))).le
  have hglo : c₀ * lam ≤ G := (mul_le_of_le_one_right hc₀.le hl₁).trans hGlow
  have hM : 0 < M := (show 0 < flowB L β by
    unfold flowB flowV
    exact div_pos (Real.sqrt_pos.mpr (div_pos hζ (pow_pos hχ 2))) hG).trans_le hBM
  have hscale : ζ ≤ (M * (G * χ))^2 := by
    unfold flowB flowV at hBM
    rw [Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le, div_le_iff₀ hG, div_le_iff₀ hχ, mul_assoc] at hBM
    exact (Real.sqrt_le_iff.mp hBM).2
  have vol (i : ℕ) (hi : i ≤ j+1) :
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)^i) ≤ ENNReal.ofReal B := by
    rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hβ i]
    exact ENNReal.ofReal_le_ofReal
      ((hvol (i+1) (by omega) (by omega)).trans (hBC _ (by omega)))
  have rate := Auxiliary1205.rate_moment hL₁ hβ hG hM hKr hB hscale n (hrate hL₁ hhalf hβ)
    ((hvol (n+1) (by omega) (by omega)).trans (hBC _ (by omega)))
  have clock := pivotal_mark_moment hL₁ hβ hhalf hG hχ hζ hB hBM j hCp
    (vol _ le_rfl) (fun U u => (hpiv j hj (by omega) U u).trans
      (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) le_rfl) le_rfl))
  have sreal : susceptibility L β = ENNReal.ofReal χ := by
    rw [show χ = _ from chiReal_coe L β, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have norm_bound (X : ℝ≥0∞) (D : ℝ) (hD : 0 ≤ D)
      (h : X ≤ susceptibility L β ^ 2 * ENNReal.ofReal D) :
      X / ENNReal.ofReal (G * χ ^ 2) ≤ ENNReal.ofReal (D / G) := by
    refine (ENNReal.div_le_div_right h _).trans_eq ?_
    rw [sreal, ← ENNReal.ofReal_pow hχ.le, ← ENNReal.ofReal_mul (pow_nonneg hχ.le _),
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    exact (div_eq_div_iff (mul_ne_zero hG.ne' (pow_ne_zero _ hχ.ne')) hG.ne').2 (by ring)
  have shape (F : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ z, F (z.1, z.2.1, z.2.2.1) ∂μ) =
        Auxiliary1205.pair L β (fun A B => F (ENNReal.ofReal (Auxiliary1205.Z L β A),
          ENNReal.ofReal (Auxiliary1205.Z L β B), ENNReal.ofReal (Auxiliary1205.Y L β A B))) /
          ENNReal.ofReal (G * χ ^ 2) := by
    let F' (A B : Set Site) := F ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ,
      (B.encard : ℝ≥0∞) / ENNReal.ofReal ζ, mergeRate L A B / ENNReal.ofReal (G * χ))
    have hf : Measurable (fun z : Auxiliary366.Marks => F (z.1, z.2.1, z.2.2.1)) :=
      hF.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
    change (∫⁻ z, F (z.1,z.2.1,z.2.2.1) ∂Auxiliary366.marksLaw L β (clockScale L β)) = _
    rw [Auxiliary366.marks_integral hβ (clockScale L β) (fun z => F (z.1,z.2.1,z.2.2.1)) hf]
    change Auxiliary366.oneContact L β (fun _ A B _ _ => F' A B) = _
    rw [Auxiliary366.oneContact_base, ← shape_pair_eq hβ F']
    congr 1
    apply congrArg (Auxiliary1205.pair L β)
    funext A B
    simp only [F', Auxiliary1205.Z, Auxiliary1205.Y, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    rw [ENNReal.ofReal_div_of_pos (show 0 < flowG L β * chiReal L β from mul_pos hG hχ),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
        (Auxiliary243.mergeRate_le_card hL₁ A B))]
    rw [ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_div_of_pos hζ,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have h₀ : (∫⁻ _ : Auxiliary366.Marks, (1 : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (1 / G) := by
    rw [show (∫⁻ _ : Auxiliary366.Marks, (1 : ℝ≥0∞) ∂μ) =
        (∫⁻ z, (fun _ : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => (1 : ℝ≥0∞)) (z.1,z.2.1,z.2.2.1) ∂μ) from rfl,
      shape _ measurable_const]
    apply norm_bound _ 1 (by norm_num)
    rw [ENNReal.ofReal_one, mul_one, pow_two]
    exact (Auxiliary1205.first hL₁ β (fun _ => 1)).trans
      (by simp [Auxiliary1205.avg, Auxiliary93.root_mass_total hβ])
  let W (A : Finset Site) := ENNReal.ofReal (Auxiliary1205.Z L β A) ^ j
  have hW : Auxiliary1205.avg L β W ≤ susceptibility L β * ENNReal.ofReal B :=
    Auxiliary1205.avg_vol hβ (vol _ (by omega))
  have h₁ : (∫⁻ z, z.1 ^ (j : ℝ) ∂μ) ≤ ENNReal.ofReal (B / G) := by
    simp only [ENNReal.rpow_natCast]
    rw [shape (fun x => x.1 ^ j) (by fun_prop)]
    exact norm_bound _ B hB.le ((Auxiliary1205.first hL₁ β W).trans (by rw [pow_two, mul_assoc]; gcongr))
  have h₁' : (∫⁻ z, z.2.1 ^ (j : ℝ) ∂μ) ≤ ENNReal.ofReal (B / G) := by
    simp only [ENNReal.rpow_natCast]
    rw [shape (fun x => x.2.1 ^ j) (by fun_prop)]
    have h := Auxiliary1205.second hL₁ β W (fun A z => by
      simp only [W, Auxiliary1205.Z, Finset.card_image_of_injective _ (add_left_injective z)])
    exact norm_bound _ B hB.le (h.trans (by rw [pow_two, mul_assoc]; gcongr))
  have h₂ : (∫⁻ z, z.2.2.1 ^ (j : ℝ) ∂μ) ≤ ENNReal.ofReal (V / G) := by
    simp only [ENNReal.rpow_natCast]
    rw [shape (fun x => x.2.2 ^ j) (by fun_prop)]
    exact norm_bound _ V hV rate
  have h₃ (i : Fin 1) : (∫⁻ z, z.2.2.2 i ^ (j : ℝ) ∂μ) ≤ ENNReal.ofReal (H / G) := by
    rw [Auxiliary366.marks_integral hβ _ _ (by fun_prop)]
    simpa only [Auxiliary366.marks, ENNReal.rpow_natCast] using clock
  have htail := Auxiliary1006.tail_bound 1 (μ.map Auxiliary1197.regroup) lam ν (r + 1) 0 p j G 0 hl
    (by positivity) le_rfl hp (by simpa using hjr) (by exact_mod_cast hj) _ _ _ _
    ((Auxiliary1197.group_pair μ (f := fun _ => 1) measurable_const).trans_le h₀)
    ((Auxiliary1197.group_pair μ (f := fun x => x.1 ^ (j : ℝ)) (by fun_prop)).trans_le h₁)
    ((Auxiliary1197.group_pair μ (f := fun x => x.2.1 ^ (j : ℝ)) (by fun_prop)).trans_le h₁')
    ((Auxiliary1197.group_pair μ (f := fun x => x.2.2 ^ (j : ℝ)) (by fun_prop)).trans_le h₂)
    (fun i => (Auxiliary1197.group_single μ i (f := fun x => x ^ (j : ℝ)) (by fun_prop)).trans_le (h₃ i))
  have hH : 0 ≤ H := by unfold H; positivity
  have htail' : (∫⁻ z in {z | ENNReal.ofReal (lam ^ (-ν)) < Auxiliary366.markSize z},
      Auxiliary366.markSize z ^ r * z.2.2.1 ∂μ) ≤ ENNReal.ofReal ((S / c₀) * lam ^ Q) := by
    have ht := Auxiliary1197.tail_transport μ G r 1 0 hG.le (by positivity) zero_le_one
      (ENNReal.ofReal (lam ^ (-ν)))
    have he := Auxiliary1006.assemble 1 (lam ^ (ν*p)) 1 j (1/G) (B/G) (V/G) (H/G)
      (Real.rpow_nonneg hl.le _) zero_le_one (by exact_mod_cast hj)
      (by positivity) (by positivity) (div_nonneg hV hG.le) (div_nonneg hH hG.le)
    simp only [ENNReal.rpow_natCast, ENNReal.rpow_one, Real.rpow_zero,
      ENNReal.ofReal_one, mul_one, ENNReal.rpow_zero] at ht
    simp only [Real.rpow_zero, ENNReal.rpow_zero, ENNReal.ofReal_one, mul_one] at htail
    have hscalar : lam ^ (ν * p) * 1 * (((1 + 4 : ℕ) : ℝ) ^ ((j : ℝ)-1) *
        (1/G + B/G + B/G + V/G + (1 : ℕ) * (H/G))) ≤ (S / c₀) * lam ^ Q := by
      norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, one_mul]
      rw [hνp, Real.rpow_add hl, Real.rpow_one]
      calc
        _ = (lam * (S / G)) * lam ^ Q := by unfold S; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hl.le _)
          rw [show lam * (S / G) = (lam * S) / G by ring, div_le_div_iff₀ hG hc₀]
          nlinarith [mul_le_mul_of_nonneg_right hglo hS.le]
    have hfirst := ht.trans (htail.trans ((by simpa only [ENNReal.ofReal_one, mul_one] using he :
      _ = _).trans_le (ENNReal.ofReal_le_ofReal hscalar)))
    simpa only [Auxiliary366.markSize, ENNReal.rpow_natCast, ENNReal.rpow_one, neg_zero, Real.rpow_zero, ENNReal.ofReal_one,
      mul_one] using hfirst
  refine (tail_reduction hr (hm.trans (by decide)) hζ hclock hG hχ _
    (Real.rpow_nonneg hl.le _) htail' hβ).trans_eq ?_
  unfold C
  rw [mul_assoc, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

open Auxiliary1457 in
/-- Retain the two contacts at the large cluster and bound the genuine exposure by the polynomial
two-contact tail. -/
theorem large_hist {L k : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hk : 0 < k) (ν : ℝ) (root : Fin (2*k))
    (a : Fin (2*k) → ℕ) (ha : ∑ i, a i = 3) (j : Fin (2*k)) (haj : a j < 2)
    (F : LabelledTest (ContactGraph.cycle k) a) (hF : ∀ η A ℓ v, F η A ℓ v ≤ 1) :
    let g := ContactGraph.cycle k
    let lam := flowLambda L β
    let cap := lam ^ (-ν)
    let large : LabelledTest g a := fun η A ℓ v =>
      if cap < normalizedVolume L β (A j) then ENNReal.ofReal (normalizedVolume L β (A j)) * F η A ℓ v
      else 0
    let tail := Auxiliary366.contactBracket L β (tailTest L β (2*k) cap (a j))
    tail < ⊤ →
    exposureG L β g root a large ≤ lam⁻¹ * tail.toReal := by
  intro g lam cap large tail htailfinite
  have : NeZero (2 * k) := ⟨by omega⟩
  have hr : 2 ≤ 2 * k := by omega
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hsub)
  have hχ : 0 < chiReal L β := chiReal_pos hsub
  have hG : 0 < flowG L β := (Auxiliary1033.scales hL hβ).1
  have hl : 0 < lam := flowLambda_pos hL (NNReal.coe_pos.mpr hβ₀) hsub
  have haβ : 0 < switchingFactor L β := div_pos (entryJ_pos hL)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hβ₀) (entryJ_pos hL))))
  have hn : 0 < clockScale L β := div_pos (mul_pos hG hχ) haβ
  let b (i : Fin (2 * k)) := a (i + j)
  have hb₀ : b 0 = a j := by simp [b]
  have hb : ∑ i, b i = 3 := (Equiv.sum_comp (Equiv.addRight j) a).trans ha
  obtain ⟨i, hi, hbi⟩ : ∃ i, i ≠ 0 ∧ 0 < b i := by
    by_contra! hh
    have ht : ∑ i, b i = b 0 := Finset.sum_eq_single 0
      (fun i _ hi => Nat.eq_zero_of_le_zero (hh i hi)) (by simp)
    omega
  have hraw := raw_collapse b hb (show b 0 < 2 by simpa only [hb₀] using haj) i hi hbi hζ cap
  let φ : (Fin (2 * k) → Set (Fin 6 → ℤ)) → ℝ≥0∞ := fun q => largeVolume L β cap (q j)
  have hh := cycle_rotated_mass (L := L) (β := β) root j a (largeVolume L β cap)
    (largeVolume_translate L β cap)
  let raw := exposureSum L β g root
    (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) a large
  have hmono : raw ≤ exposureSum L β g root
    (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) a (fun _ A _ _ => φ (fun i => A i)) := by
    apply Auxiliary164.exposure_mono
    intro e A l v
    simp only [large, φ, largeVolume]
    split_ifs
    · exact mul_le_of_le_one_right' (hF e A l v)
    · exact le_rfl
  have hs : Auxiliary1017.Switch L β := fun R hR T hT => ((switching_lemma hL hβ₀ hβ).1 R hR T hT).2
  have hp : Auxiliary1017.Paths := fun _ _ _ h => (pivotal_path_order h).1
  have hsw := Auxiliary1017.formula hL hβ₀ hβ hr hs hp
    (g := fun _ A H _ _ _ _ => collapsedVolume L β cap (b 0) A H)
    (fun _ _ _ _ _ _ => measurable_const) 0 0 i le_rfl (Fin.pos_iff_ne_zero.mpr hi)
  simp only [Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hsw
  have hbound : switchedCycleIntegral L β i cap (b 0) / ENNReal.ofReal (cycleUnitU L β (2 * k)) ≤
      (ENNReal.ofReal lam)⁻¹ * tail := by
    refine le_trans (le_of_eq hsw) (mul_le_mul_right ?_ _)
    rw [show tail = Auxiliary366.contactBracket L β (tailTest L β (2 * k) cap (b 0)) by simp [tail, hb₀],
      Auxiliary366.contact_eq_arrows]
    apply ENNReal.div_le_div_right
    apply lintegral_mono
    intro ω
    apply ENNReal.div_le_div_right
    refine tsum_le_tsum fun H => tsum_le_tsum fun v => tsum_le_tsum fun w =>
      tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
    exact mul_le_mul_right (switch_polynomial hr i hi hn hζ cap (b 0) ω (cluster ω 0) H (y 0) (y 1) w) _
  have hunit : exposureUnit L β g a = cycleUnitU L β (2 * k) * zetaReal L β := by
    change cycleUnitU L β (2 * k) * zetaReal L β ^ (((∑ i : Fin (2*k), a i : ℕ) : ℤ) - 2) = _
    rw [ha]
    norm_num
  have hle : raw / ENNReal.ofReal (exposureUnit L β g a) ≤
      (ENNReal.ofReal lam)⁻¹ * tail := by
    have huU : 0 < cycleUnitU L β (2 * k) := by unfold cycleUnitU; positivity
    rw [hunit, mul_comm, ENNReal.ofReal_mul hζ.le, div_eq_mul_inv, ENNReal.mul_inv
      (Or.inr ENNReal.ofReal_ne_top) (Or.inr (ENNReal.ofReal_pos.mpr huU).ne'), ← mul_assoc,
      ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact (ENNReal.div_le_div_right ((ENNReal.div_le_div_right (hmono.trans hh.le) _).trans hraw) _).trans hbound
  have hU := Auxiliary164.exposureUnit_nonneg hβ g a
  change raw.toReal / exposureUnit L β g a ≤ _
  simpa only [max_eq_left hU] using normalized_comparison hl htailfinite hle

/-- The history cutoff `γ log j / log λ` turns `λ` powers into `j` powers. -/
theorem cutoff_pow {j lam γ : ℝ} (hj : 0 < j) (hlam : 0 < lam) (hlam₁ : lam < 1) :
    lam ^ (γ * Real.log j / Real.log lam) = j ^ γ := by
  rw [Real.rpow_def_of_pos hlam, Real.rpow_def_of_pos hj]
  congr 1
  calc
    _ = (γ * Real.log j) * (Real.log lam / Real.log lam) := by ring
    _ = _ := by rw [div_self (Real.log_neg hlam hlam₁).ne, mul_one, mul_comm]

/-- Range of the history cutoff for small `j`. -/
theorem cutoff_range {j lam γ c₀ C₀ : ℝ}
    (hj : 0 < j) (hj₁ : j < 1) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hjc : j ≤ c₀ ^ 2) (hjC : j < C₀⁻¹ ^ 2)
    (hlo : c₀ * j ≤ lam) (hhi : lam ≤ C₀ * j) (hγ : 0 < γ) :
    0 < lam ∧ lam < 1 ∧ γ / 2 ≤ γ * Real.log j / Real.log lam ∧
      γ * Real.log j / Real.log lam ≤ 2 * γ := by
  have hc : Real.sqrt j ≤ c₀ := (Real.sqrt_le_iff).mpr ⟨hc₀.le, hjc⟩
  have hC : Real.sqrt j < C₀⁻¹ := (Real.sqrt_lt' (inv_pos.mpr hC₀)).mpr hjC
  have hs := Real.sqrt_pos.mpr hj
  have hsq := Real.sq_sqrt hj.le
  have hs₁ : Real.sqrt j < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hj₁)
  have hx := (mul_pos hc₀ hj).trans_le hlo
  have hjc' : j ≤ c₀ := (show j ≤ Real.sqrt j by
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs₁.le)]).trans hc
  have hlow : j ^ 2 ≤ lam := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_right hjc' hj.le).trans hlo
  have hupp : lam ≤ Real.sqrt j := by
    have hh := (lt_div_iff₀ hC₀).mp (show Real.sqrt j < 1 / C₀ by simpa [one_div] using hC)
    calc
      lam ≤ C₀ * j := hhi
      _ = C₀ * (Real.sqrt j ^ 2) := congrArg (C₀ * ·) hsq.symm
      _ = (Real.sqrt j * C₀) * Real.sqrt j := by ring
      _ ≤ 1 * Real.sqrt j := mul_le_mul_of_nonneg_right hh.le hs.le
      _ = _ := one_mul _
  have hy := hupp.trans_lt hs₁
  have hlog := Real.log_neg hx hy
  have hl₁ := Real.log_le_log (sq_pos_of_pos hj) hlow
  rw [← Real.rpow_natCast, Real.log_rpow hj] at hl₁
  norm_num at hl₁
  have hl₂ := Real.log_le_log hx hupp
  rw [Real.sqrt_eq_rpow, Real.log_rpow hj] at hl₂
  refine ⟨hx, hy, (le_div_iff_of_neg hlog).mpr ?_, (div_le_iff_of_neg hlog).mpr ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hl₁ hγ.le]
  · nlinarith [mul_le_mul_of_nonneg_left hl₂ hγ.le]

theorem bad_iff {L : ℕ} {β : ℝ≥0} {v s : ℕ} (u w : Fin s → Fin v) (odd : Fin v → Bool)
    {j γ : ℝ} (hj : 0 < j) (hl : 0 < flowLambda L β)
    (hpow : flowLambda L β ^ (γ * Real.log j / Real.log (flowLambda L β)) = j ^ γ)
    (A : Fin v → Finset (Fin 6 → ℤ)) :
    ((∃ i, j ^ (-γ) < normalizedVolume L β (A i)) ∨
      (∃ i, j ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
      ∃ jp, ENNReal.ofReal (flowG L β * chiReal L β * j ^ (-γ)) <
        mergeRate L (A (u jp)) (A (w jp))) ↔
    Auxiliary1033.badShape L β (⟨v, s, fun jp => (u jp, w jp), odd, false⟩ : ContactGraph)
      (γ * Real.log j / Real.log (flowLambda L β)) A := by
  have h1 : flowLambda L β ^ (-(γ * Real.log j / Real.log (flowLambda L β))) = j ^ (-γ) := by
    rw [Real.rpow_neg hl.le, hpow, ← Real.rpow_neg hj.le]
  have h3 : flowLambda L β ^ (-3 * (γ * Real.log j / Real.log (flowLambda L β))) =
      j ^ (-3 * γ) := by
    rw [show -3 * (γ * Real.log j / Real.log (flowLambda L β)) =
      (γ * Real.log j / Real.log (flowLambda L β)) * (-3) by ring, Real.rpow_mul hl.le, hpow,
      ← Real.rpow_mul hj.le, mul_comm]
  rw [Auxiliary1033.badShape, h1, h3]

theorem J_eq {L : ℕ} {β : ℝ≥0} {v s : ℕ} (u w : Fin s → Fin v) (odd : Fin v → Bool)
    (root : Fin v) (deg : Fin v → ℕ) {j γ : ℝ} (hj : 0 < j) (hl : 0 < flowLambda L β)
    (hpow : flowLambda L β ^ (γ * Real.log j / Real.log (flowLambda L β)) = j ^ γ) :
    Auxiliary1033.J L β (γ * Real.log j / Real.log (flowLambda L β))
        (⟨v, s, fun jp => (u jp, w jp), odd, false⟩ : ContactGraph) root deg
        (Auxiliary1033.badTest L β (⟨v, s, fun jp => (u jp, w jp), odd, false⟩ : ContactGraph)
          (γ * Real.log j / Real.log (flowLambda L β))) =
      exposureJo L β (⟨v, s, fun jp => (u jp, w jp), odd, false⟩ : ContactGraph) root deg
        (withCutoff L β (⟨v, s, fun jp => (u jp, w jp), odd, false⟩ : ContactGraph) deg
          (γ * Real.log j / Real.log (flowLambda L β)) fun _ A _ _ =>
          if (∃ i, j ^ (-γ) < normalizedVolume L β (A i)) ∨
            (∃ i, j ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
            ∃ jp, ENNReal.ofReal (flowG L β * chiReal L β * j ^ (-γ)) <
              mergeRate L (A (u jp)) (A (w jp)) then 1 else 0) := by
  unfold Auxiliary1033.J
  congr 2
  funext η A ℓ x
  exact (if_congr (bad_iff u w odd hj hl hpow A) rfl rfl).symm

theorem G_eq {L : ℕ} {β : ℝ≥0} {v s : ℕ} (u w : Fin s → Fin v)
    (root : Fin v) (deg : Fin v → ℕ) {j γ : ℝ} (hj : 0 < j) (hl : 0 < flowLambda L β)
    (hpow : flowLambda L β ^ (γ * Real.log j / Real.log (flowLambda L β)) = j ^ γ) :
    exposureG L β (⟨v, s, fun jp => (u jp, w jp), fun _ => false, false⟩ : ContactGraph) root deg
        (withCutoff L β (⟨v, s, fun jp => (u jp, w jp), fun _ => false, false⟩ : ContactGraph) deg
          (γ * Real.log j / Real.log (flowLambda L β)) fun _ A _ _ =>
          Auxiliary1033.badTest L β (⟨v, s, fun jp => (u jp, w jp), fun _ => false, false⟩ : ContactGraph)
            (γ * Real.log j / Real.log (flowLambda L β)) A) =
      exposureG L β (⟨v, s, fun jp => (u jp, w jp), fun _ => false, false⟩ : ContactGraph) root deg
        (withCutoff L β (⟨v, s, fun jp => (u jp, w jp), fun _ => false, false⟩ : ContactGraph) deg
          (γ * Real.log j / Real.log (flowLambda L β)) fun _ A _ _ =>
          if (∃ i, j ^ (-γ) < normalizedVolume L β (A i)) ∨
            (∃ i, j ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
            ∃ jp, ENNReal.ofReal (flowG L β * chiReal L β * j ^ (-γ)) <
              mergeRate L (A (u jp)) (A (w jp)) then 1 else 0) := by
  congr 2
  funext η A ℓ x
  exact (if_congr (bad_iff u w (fun _ => false) hj hl hpow A) rfl rfl).symm

open Auxiliary1457 in
/-- Volume tail of an inserted four-mark odd-first exposure of the cycle at a cutoff `u`: bad shapes
by the given truncation bound, good shapes by the volume moment of order `n`. -/
theorem odd_point {L m : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hm : 0 < m) (b : Fin (2 * m) → ℕ) (hb : ∑ i, b i = 4) (t : Fin (2 * m))
    {u ν P c₀ D Cv : ℝ} (hu : 0 < u) (hν : 0 < ν) (hc₀ : 0 < c₀) (hCv : 0 < Cv)
    (n : ℕ) (hn : P + ((2 * m - 1 : ℕ) : ℝ) ≤ ν * n - 7 * u - 1)
    (hG : c₀ ≤ flowG L β) (hl : 0 < flowLambda L β) (hl₁ : flowLambda L β ≤ 1)
    (hvol : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) ≤
      ENNReal.ofReal Cv)
    (hbad : Auxiliary1033.J L β u (Auxiliary1033.flat (ContactGraph.cycle m)) ⟨0, by change 0 < 2 * m; omega⟩ b
      (Auxiliary1033.badTest L β (Auxiliary1033.flat (ContactGraph.cycle m)) u) ≤
        D * flowLambda L β ^ (P + 1)) :
    exposureJo L β (ContactGraph.cycle m) ⟨0, by change 0 < 2 * m; omega⟩ b
      (withCutoff L β (ContactGraph.cycle m) b u fun _ A _ _ =>
        if flowLambda L β ^ (-ν) < normalizedVolume L β (A t) then 1 else 0) ≤
      (D + Cv / c₀ ^ (2 * m - 1)) * flowLambda L β ^ P := by
  let gf := ContactGraph.cycle m
  let rt : Fin gf.n := ⟨0, by change 0 < 2 * m; omega⟩
  let lam := flowLambda L β
  have hG' : 0 < flowG L β := hc₀.trans_le hG
  have hglo : c₀ * lam ≤ flowG L β := (mul_le_of_le_one_right hc₀.le hl₁).trans hG
  have hfin := Auxiliary164.jo_finite hβ gf (.inl ⟨m, rfl⟩) rt b _ (fun _ _ _ _ => le_rfl)
  have hsplit := volume_split hβ rt t b u ν (Auxiliary164.joLaw gf) (Auxiliary164.joEta gf) Auxiliary457.meas_jo hfin
  refine hsplit.trans ?_
  rw [add_mul]
  apply add_le_add
  · change Auxiliary1033.J L β u gf rt b (Auxiliary1033.badTest L β gf u) ≤ D * lam ^ P
    rw [Auxiliary1033.cycle_tail gf rfl rt b]
    refine (div_le_div_of_nonneg_right hbad hl.le).trans_eq ?_
    rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hl, add_neg_cancel_right]
  · refine (odd_good_volume_tail hL hβ m hm b hb t ν u hν hu n hCv hG' hl hl₁ hvol).trans ?_
    exact absorb_volume hl hl₁ hG' hc₀ hglo hCv.le hn

open Auxiliary1457 in
/-- Volume tail of a genuine four-mark exposure of a connected loopless graph at a cutoff `γ`: bad
shapes by the given truncation bound, good shapes by the volume moment of order `n`. -/
theorem id_point {L v s : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u w : Fin s → Fin v) (root t : Fin v) (a : Fin v → ℕ) (ha : ∑ i, a i = 4)
    (hloop : ∀ e, u e ≠ w e)
    (hconn : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ e, (u e = a ∧ w e = b) ∨ (u e = b ∧ w e = a)) i j)
    {γ ν P c₀ D Cv : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (hc₀ : 0 < c₀) (hCv : 0 < Cv)
    (n : ℕ) (hn : P + (s : ℝ) ≤ (4 + 2 * (s : ℝ)) * (-γ) + ν * n)
    (hG : c₀ ≤ flowG L β) (hl : 0 < flowLambda L β) (hl₁ : flowLambda L β ≤ 1)
    (hvol : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) ≤
      ENNReal.ofReal Cv) :
    let g : ContactGraph := ⟨v, s, fun e => (u e, w e), fun _ => false, false⟩
    exposureSum L β g root
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a (fun _ _ _ _ => 1) < ⊤ →
    exposureG L β g root a (withCutoff L β g a γ fun _ A _ _ => Auxiliary1033.badTest L β g γ A) ≤
      D * flowLambda L β ^ P →
    exposureG L β g root a (withCutoff L β g a γ fun _ A _ _ =>
      if flowLambda L β ^ (-ν) < normalizedVolume L β (A t) then 1 else 0) ≤
      (D + Cv / c₀ ^ s) * flowLambda L β ^ P := by
  intro g hraw hbad
  have hG' : 0 < flowG L β := hc₀.trans_le hG
  have hG₁ := Auxiliary103.flowG_le_one hL hβ hG' (moment_generator hL hβ).2.1
  have hglo : c₀ * flowLambda L β ≤ flowG L β := (mul_le_of_le_one_right hc₀.le hl₁).trans hG
  have hsplit := volume_split (g := g) hβ root t a γ ν
    (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) (Auxiliary457.meas_common Function.Injective) hraw
  refine hsplit.trans ?_
  rw [add_mul]
  apply add_le_add hbad
  refine (graph_good_volume_tail hL hβ u w root t a ha hloop hconn γ ν hγ hν n hCv hG' hG₁ hl
    hl₁ hvol).trans ?_
  exact absorb_volume (s := s) hl hl₁ hG' hc₀ hglo hCv.le hn

end Auxiliary2839

end Z6
