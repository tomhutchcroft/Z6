module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Proofs.EntryDyadicPositivePiecesAux
public import Z6.Proofs.EntryDyadicPositivePiecesAux4
import Z6.Proofs.EntryDyadicPositivePiecesAux6
import Z6.Proofs.EntryDyadicPositivePiecesAux8
import all Z6.Proofs.EntryDyadicWeightedLoop
import Z6.Proofs.EntryDyadicKernelNormsAux
import Z6.Proofs.EntryPivotalPointwiseInequalities
import Z6.Foundations.EntryParameters

/-!
# Quantitative dyadic estimates for the stopped history

The fourth convolution controls the height of a dyadic piece. Its mass and weighted moments use
only the susceptibility and the fourth spatial moment, leaving the square stop constant out of
those two estimates.
-/

public section

open Filter MeasureTheory Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6.Auxiliary1318

open Auxiliary523

abbrev Site := Fin 6 → ℤ

/-- A positive dyadic majorant and its three bounds, with a separate height parameter. -/
structure DyadicPieces (f : Site → ℝ≥0∞) (a r : ℕ) (χ C j q : ℝ) where
  pieces : ℕ → Site → ℝ≥0∞
  majorizes : ∀ z, f z ≤ (if a = 0 then atm z else 0) +
    ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z
  mass : ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
    (∑' z, pieces n z) ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ r)
  height : ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
    (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * j * ((2 : ℝ) ^ n) ^ r / ((2 : ℝ) ^ n) ^ 3)
  moment : ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ → ∀ m : ℕ, 1 ≤ m → m ≤ 2 →
    mom m (pieces n) ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ r * (q * (2 : ℝ) ^ n) ^ m)

def DyadicPieces.mono_const {f : Site → ℝ≥0∞} {a r : ℕ} {χ C C' j q : ℝ}
    (P : DyadicPieces f a r χ C j q) (h : C ≤ C') (hj : 0 ≤ j) (hq : 0 ≤ q) :
    DyadicPieces f a r χ C' j q where
  pieces := P.pieces
  majorizes := P.majorizes
  mass n hn := (P.mass n hn).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  height n hn := (P.height n hn).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  moment n hn m hm hm' := (P.moment n hn m hm hm').trans (ENNReal.ofReal_le_ofReal (by gcongr))

theorem cp_four (f : Site → ℝ≥0∞) : cp f 4 = (f ⋆ᵣ₊ f) ⋆ᵣ₊ (f ⋆ᵣ₊ f) := by
  rw [show f ⋆ᵣ₊ f = cp f 2 by rw [cp_succ, cp_one], cp_add]

theorem cp_three (f : Site → ℝ≥0∞) : cp f 3 = f ⋆ᵣ₊ (f ⋆ᵣ₊ f) := by
  rw [cp_succ f 2, cp_succ f 1, cp_one]

private theorem fourfold_moment {L : ℕ} (hL : 1 ≤ L) {γ : ℝ≥0}
    (hγ : (γ : ℝ≥0∞) < criticalIntensity L) {D : ℝ} (hD : 0 < D)
    (k : ℕ) (hk : 1 ≤ k) (hχ1 : 1 ≤ chiReal L γ)
    (hm : mom 2 (twoPoint L γ) ≤ ENNReal.ofReal (D * entryQJ L ^ 2 * chiReal L γ ^ 3)) :
    mom 2 (cp (JE L) k ⋆ᵣ₊ cp (twoPoint L γ) 4) ≤
      ENNReal.ofReal ((8 * (16 ^ k * 6 + 16 ^ 4 * D)) * entryQJ L ^ 2 * chiReal L γ ^ 6) := by
  have hJ1 := tsum_JE hL
  have hT1 := tsum_twoPoint_ofReal hγ
  have hχ0 : 0 ≤ chiReal L γ := by linarith
  have hJk : ∑' z, cp (JE L) k z = 1 := by rw [tsum_cp, hJ1, one_pow]
  have hTm : ∑' z, cp (twoPoint L γ) 4 z = ENNReal.ofReal (chiReal L γ ^ 4) := by
    rw [tsum_cp, hT1, ENNReal.ofReal_pow hχ0]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine (mom_conv_le 2 (by norm_num) le_rfl _ _).trans ?_
  rw [hJk, hTm, one_mul]
  have h1 : mom 2 (cp (JE L) (k' + 1)) ≤ ENNReal.ofReal (16 ^ (k' + 1) * (6 * entryQJ L ^ 2)) := by
    have h := mom_cp_le (JE L) k'
    rw [hJ1, one_pow, mul_one, ofReal_16_pow] at h
    rw [ENNReal.ofReal_mul (by positivity)]
    exact h.trans (mul_le_mul_right (mom_JE hL) _)
  have h2 : mom 2 (cp (twoPoint L γ) 4) ≤
      ENNReal.ofReal (16 ^ 4 * (D * entryQJ L ^ 2 * chiReal L γ ^ 3) * chiReal L γ ^ 3) := by
    have h := mom_cp_le (twoPoint L γ) 3
    rw [hT1, ← ENNReal.ofReal_pow hχ0, ofReal_16_pow] at h
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    norm_num
    gcongr
  have h3 : 8 * (mom 2 (cp (JE L) (k' + 1)) * ENNReal.ofReal (chiReal L γ ^ 4) +
      mom 2 (cp (twoPoint L γ) 4)) ≤ ENNReal.ofReal (8 * (16 ^ (k' + 1) * (6 * entryQJ L ^ 2) *
        chiReal L γ ^ 4 + 16 ^ 4 * (D * entryQJ L ^ 2 * chiReal L γ ^ 3) * chiReal L γ ^ 3)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_ofNat]
    gcongr
  refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hp : chiReal L γ ^ 4 ≤ chiReal L γ ^ 6 := pow_le_pow_right₀ hχ1 (by norm_num)
  have hs : chiReal L γ ^ 3 * chiReal L γ ^ 3 = chiReal L γ ^ 6 := by ring
  have hj : (0 : ℝ) ≤ 16 ^ (k' + 1) * (6 * entryQJ L ^ 2) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hp hj, hs]

private theorem piece_estimates {L a r S n : ℕ} (hL : 1 ≤ L) (hrS : r + S = 4)
    (ν κ : ℝ≥0) {D Cm F χ : ℝ} (hD : 0 < D) (hCm : 0 ≤ Cm) (hF : 1 ≤ F)
    (Bk : Site → ℝ≥0∞) (hχ1 : 1 ≤ χ) (hχ2 : χ ≤ 2 * (2 : ℝ) ^ n)
    (hm : ∑' z, Bk z = ENNReal.ofReal (χ ^ 4))
    (hs : (⨆ z, Bk z) ≤ ENNReal.ofReal (D * F * entryJ L * χ))
    (hq' : mom 2 Bk ≤ ENNReal.ofReal (Cm * entryQJ L ^ 2 * χ ^ 6)) :
    let Y : ℝ := 2 ^ n
    let C := Cconst a ν κ D Cm
    let P := piece L a S ν κ n Bk
    (∑' z, P z ≤ ENNReal.ofReal (C * Y ^ r)) ∧
    (⨆ z, P z) ≤ ENNReal.ofReal (C * (F * entryJ L) * Y ^ r / Y ^ 3) ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ 2 →
      mom m P ≤ ENNReal.ofReal (C * Y ^ r * (entryQJ L * Y) ^ m) := by
  intro Y C P
  have hY : 1 ≤ Y := one_le_pow₀ (by norm_num)
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hYr : 1 ≤ Y ^ r := one_le_pow₀ hY
  have hj := entryJ_pos hL
  have hq := Auxiliary523.entryQJ_nonneg L
  have hqY : 0 < entryQJ L * Y := by
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    exact mul_pos (lt_of_lt_of_le (by positivity : (0 : ℝ) < (L : ℝ) ^ 2)
      (sq_le_entryQJ hL)) hY0
  have hF0 : 0 ≤ F := zero_le_one.trans hF
  have hν := ν.coe_nonneg
  have hκ := κ.coe_nonneg
  obtain ⟨hB1, hB2, hB3⟩ := Bpiece (Y := Y) (C₀ := D * F) (j := entryJ L) (q := entryQJ L)
    hrS hκ (by positivity) hj.le hq hCm hY hχ1 hχ2 hm hs hq'
  obtain ⟨hX1, hX2, hX3⟩ := Xinit_bounds hL a ν
  let M : ℝ := 1 + 3 * ν
  let Q : ℝ := M * (16 ^ (a + 3) * 6)
  have hM : 0 ≤ M := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hMc : ENNReal.ofReal M = 1 + 3 * (ν : ℝ≥0∞) := by
    unfold M
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_coe_nnreal]
    simp
  have hCs : M + 2 * (κ : ℝ) * D ≤ C := by
    have h₁ : 0 ≤ M + 16 * (κ : ℝ) := by positivity
    have h₂ : 0 ≤ Q + 64 * (κ : ℝ) * Cm := by positivity
    have h₃ : 0 ≤ M + 2 * (κ : ℝ) * D := by positivity
    change _ ≤ 2 * ((M + 16 * (κ : ℝ)) + (M + 2 * (κ : ℝ) * D) + (Q + 64 * (κ : ℝ) * Cm)) + 1
    linarith
  have hCsum : M + 16 * (κ : ℝ) + (Q + 64 * (κ : ℝ) * Cm) ≤ C := by
    have h₁ : 0 ≤ M + 16 * (κ : ℝ) := by positivity
    have h₂ : 0 ≤ Q + 64 * (κ : ℝ) * Cm := by positivity
    have h₃ : 0 ≤ M + 2 * (κ : ℝ) * D := by positivity
    change _ ≤ 2 * ((M + 16 * (κ : ℝ)) + (M + 2 * (κ : ℝ) * D) + (Q + 64 * (κ : ℝ) * Cm)) + 1
    linarith
  let X := fun z => if n = 0 then Xinit L a ν z else 0
  have hXm : ∑' z, X z ≤ ENNReal.ofReal (M * Y ^ r) := by
    by_cases hn : n = 0
    · simpa [X, Y, hn, hMc] using hX1
    · simp [X, hn]
  have hXs : (⨆ z, X z) ≤ ENNReal.ofReal (M * F * entryJ L * Y ^ r / Y ^ 3) := by
    by_cases hn : n = 0
    · have h₁ : M * entryJ L ≤ M * F * entryJ L := by
        gcongr
        simpa using mul_le_mul_of_nonneg_left hF hM
      have h₂ := hX2.trans (show _ ≤ ENNReal.ofReal (M * F * entryJ L) by
        rw [← hMc, ← ENNReal.ofReal_mul hM]
        exact ENNReal.ofReal_le_ofReal h₁)
      simpa [X, Y, hn] using h₂
    · simp [X, hn]
  have hXq : mom 2 X ≤ ENNReal.ofReal (Q * Y ^ r * (entryQJ L * Y) ^ 2) := by
    by_cases hn : n = 0
    · rw [← hMc, ← ENNReal.ofReal_mul hM] at hX3
      simpa [X, Y, hn, Q, mul_assoc] using hX3
    · simp [X, hn, mom]
  have hmass : ∑' z, P z ≤ ENNReal.ofReal ((M + 16 * κ) * Y ^ r) := by
    unfold P piece
    rw [tsum_add]
    refine (add_le_add hXm hB1).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  have hmom : mom 2 P ≤ ENNReal.ofReal ((Q + 64 * κ * Cm) * Y ^ r * (entryQJ L * Y) ^ 2) := by
    unfold P piece
    rw [mom_add_le]
    refine (add_le_add hXq hB3).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, ← add_mul]
  have hmassC : M + 16 * (κ : ℝ) ≤ C := by linarith [show 0 ≤ Q + 64 * (κ : ℝ) * Cm by positivity]
  have hmomC : Q + 64 * (κ : ℝ) * Cm ≤ C := by
    linarith [show 0 ≤ M + 16 * (κ : ℝ) by positivity]
  refine ⟨hmass.trans (ENNReal.ofReal_le_ofReal (by gcongr)), ?_, ?_⟩
  · refine iSup_le fun z => ?_
    refine (add_le_add ((le_iSup X z).trans hXs)
      ((le_iSup (fun z => ENNReal.ofReal ((κ : ℝ) / Y ^ S) * Bk z) z).trans hB2)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (M + 2 * (κ : ℝ) * D) * (F * entryJ L) * Y ^ r / Y ^ 3 := by ring
      _ ≤ _ := by gcongr
  · intro m hm1 hm2
    interval_cases m
    · refine (mom_one_le P hqY).trans ((add_le_add (mul_le_mul_right hmass _)
        (mul_le_mul_right hmom _)).trans ?_)
      rw [← ENNReal.ofReal_mul hqY.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hqY.le),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (M + 16 * (κ : ℝ) + (Q + 64 * (κ : ℝ) * Cm)) * Y ^ r * (entryQJ L * Y) ^ 1 := by
          field_simp
        _ ≤ _ := by gcongr
    · exact hmom.trans (ENNReal.ofReal_le_ofReal (by gcongr))

/-- The coefficients in the mass and moment bounds are uniform in the stop threshold. -/
theorem quantitative_pieces
    (hfirst : ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let τ := twoPoint L β
      let K2 := JE L ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
      let upper := (τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (fun z => τ z * K2 z)
      ∀ z, let f := fun b : ℝ => (twoPoint L b.toNNReal z).toReal
        let loss := (K2 z).toReal - derivWithin f (Set.Ici 0) β
        DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧ K2 z < ⊤ ∧ upper z < ⊤ ∧
          0 ≤ loss ∧ loss ≤ (upper z).toReal)
    (D : ℝ) (hD : 0 < D) (a r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 3) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
    ∀ F : ℝ, 1 ≤ F →
    (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
      1 ≤ chiReal L γ → chiReal L γ ≤ chiReal L β →
      1 / 2 ≤ flowG L γ ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
      twoPointMoment L γ 4 ≤ D * (entryQJ L * chiReal L γ) ^ 2 ∧
      (⨆ z, (JE L ⋆ᵣ₊ cp (twoPoint L γ) 4) z) ≤ ENNReal.ofReal (D * F * entryJ L * chiReal L γ)) →
    Nonempty (DyadicPieces (cp (JE L) a ⋆ᵣ₊ cp (twoPoint L β) r) a r
      (chiReal L β) C (F * entryJ L) (entryQJ L)) := by
  classical
  let c : ℝ := 1 / 2
  have hc : 0 < c := by norm_num [c]
  let ν := nuS (3 / c).toNNReal (3 - r)
  let κ := kaS (3 / c).toNNReal (3 - r)
  let Cm : ℝ := 8 * (16 ^ (a + (4 - r)) * 6 + 16 ^ 4 * D)
  have hCm : 0 ≤ Cm := by positivity
  refine ⟨Cconst a ν κ D Cm, by unfold Cconst; positivity, ?_⟩
  intro L hL β hβ F hF H
  have hsub (x : ℝ) (hx : x ∈ Icc (0 : ℝ) β) : (x.toNNReal : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hx.2)).trans_lt hβ
  have hh (x : ℝ) (hx : x ∈ Icc (0 : ℝ) β) :
      c ≤ flowG L x ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L x.toNNReal z) ∧
      twoPointMoment L x.toNNReal 4 ≤ D * (entryQJ L * chiReal L x) ^ 2 ∧
      (⨆ z, (JE L ⋆ᵣ₊ cp (twoPoint L x.toNNReal) 4) z) ≤
        ENNReal.ofReal (D * F * entryJ L * chiReal L x) := by
    have hxχ : chiReal L x.toNNReal ≤ chiReal L β := by
      rw [chiReal_coe, chiReal_coe]
      exact ENNReal.toReal_mono (susceptibility_lt_top hβ).ne
        (susceptibility_mono L (Real.toNNReal_le_iff_le_coe.mpr hx.2))
    have hx1 : 1 ≤ chiReal L x.toNNReal := one_le_chiReal (by simpa only [ENNReal.ofReal_coe_nnreal] using hsub x hx)
    simpa only [Real.coe_toNNReal x hx.1] using H x.toNNReal (hsub x hx) hx1 hxχ
  have hP : ∀ x ∈ Icc (0 : ℝ) β, PtPkg L x := by
    intro x hx
    have e := Real.coe_toNNReal x hx.1
    have hpk := entry_pivotal_pointwise_inequalities_of_inputs hfirst hL (hsub x hx)
    rw [e] at hpk
    obtain ⟨hG0, hχd, -, hsum, -, hrec⟩ := hpk
    refine ⟨hsum, hχd, fun a' r' hr1 z => ?_⟩
    obtain ⟨hfd, -, hd⟩ := hrec a' r' hr1 z
    refine ⟨hfd, ?_⟩
    have hχp : 0 < chiReal L x := chiReal_pos (hsub x hx)
    rw [div_le_iff₀ (mul_pos hG0 (sq_pos_of_pos hχp))] at hd
    refine hd.trans (le_of_eq ?_)
    show (r' : ℝ) / flowG L x * (chiReal L x ^ 2)⁻¹ *
      (cpR (interaction L) (a' + 1) ⋆ᵣ₊ cpR (τR L x) (r' + 1)) z *
        (flowG L x * chiReal L x ^ 2) = r' * fR L (a' + 1) (r' + 1) z x
    unfold fR
    field_simp
  obtain ⟨N, t, hN1, hN2, ht, hmain⟩ := chain_main hc hβ hP (fun x hx => (hh x hx).1) a r hr hr'
  have hS : r + (4 - r) = 4 := by omega
  let Bk : ℕ → Site → ℝ≥0∞ := fun n =>
    cp (JE L) (a + (4 - r)) ⋆ᵣ₊ cp (twoPoint L (t (n + 1)).toNNReal) 4
  have hsubtype (n : ℕ) : (2 : ℝ) ^ n ≤ chiReal L β ↔ n ≤ N := by
    constructor
    · intro h
      by_contra hn
      have h1 : N + 1 ≤ n := by omega
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
      linarith
    · intro h
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h).trans hN1
  let pieces := fun n => piece L a (4 - r) ν κ n (Bk n)
  have hmajor : ∀ z, (cp (JE L) a ⋆ᵣ₊ cp (twoPoint L β) r) z ≤
      (if a = 0 then atm z else 0) + ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ chiReal L β}, pieces n z := by
    intro z
    refine (hmain z).trans (le_of_eq ?_)
    have hpiece : ∀ n z, Auxiliary523.piece L a (4 - r) ν κ n (Bk n) z =
        (if n = 0 then Auxiliary523.Xinit L a ν z else 0) +
          (κ : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ ((4 - r) * n) * Bk n z) := by
      intro n z
      unfold Auxiliary523.piece
      congr 1
      rw [← mul_assoc]
      congr 1
      rw [div_eq_mul_inv, ENNReal.ofReal_mul κ.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← pow_mul,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.inv_pow, mul_comm n (4 - r)]
    have e1 : ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ chiReal L β},
        Auxiliary523.piece L a (4 - r) ν κ n.1 (Bk n.1) z =
        ∑ n ∈ Finset.range (N + 1), Auxiliary523.piece L a (4 - r) ν κ n (Bk n) z := by
      calc _ = ∑' n : {n : ℕ // n ∈ Finset.range (N + 1)},
            Auxiliary523.piece L a (4 - r) ν κ n.1 (Bk n.1) z :=
            (Equiv.subtypeEquivRight (fun n => by rw [hsubtype, Finset.mem_range]; omega)).tsum_eq
              (fun n => Auxiliary523.piece L a (4 - r) ν κ n.1 (Bk n.1) z)
        _ = _ := Finset.tsum_subtype (Finset.range (N + 1))
              (fun n => Auxiliary523.piece L a (4 - r) ν κ n (Bk n) z)
    have hX : Auxiliary523.cp (Auxiliary523.JE L) a z + ν * ∑ s ∈ Finset.Icc 1 3, Auxiliary523.cp (Auxiliary523.JE L) (a + s) z =
        (if a = 0 then Auxiliary523.atm z else 0) + Auxiliary523.Xinit L a ν z := by
      unfold Auxiliary523.Xinit
      by_cases ha : a = 0
      · subst ha
        simp only [ite_true, zero_add]
        rfl
      · simp [ha]
    change _ = _ + ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ chiReal L β},
      piece L a (4 - r) ν κ n.1 (Bk n.1) z
    rw [e1]
    simp only [hpiece]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : ∑ n ∈ Finset.range (N + 1), (if n = 0 then Auxiliary523.Xinit L a ν z else 0) =
        Auxiliary523.Xinit L a ν z := by
      rw [Finset.sum_ite_eq']
      simp
    rw [h0, ← add_assoc _ (Auxiliary523.Xinit L a ν z), ← hX]
  have hbounds (n : ℕ) (hn : (2 : ℝ) ^ n ≤ chiReal L β) := by
    obtain ⟨hmem, hc1, hc2⟩ := ht n ((hsubtype n).1 hn)
    obtain ⟨-, hsm, hM4, hsup⟩ := hh _ hmem
    have e := Real.coe_toNNReal _ hmem.1
    have hγ := hsub _ hmem
    have hc1' : 1 ≤ chiReal L ((t (n + 1)).toNNReal : ℝ) := by rwa [e]
    have hm2 : mom 2 (twoPoint L (t (n + 1)).toNNReal) ≤
        ENNReal.ofReal (D * entryQJ L ^ 2 * chiReal L ((t (n + 1)).toNNReal : ℝ) ^ 3) := by
      rw [mom_twoPoint hγ hsm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [e]
      have := mul_le_mul_of_nonneg_left hM4 (by linarith : (0 : ℝ) ≤ chiReal L (t (n + 1)))
      nlinarith
    have hsup' : (⨆ z, (JE L ⋆ᵣ₊ cp (twoPoint L (t (n + 1)).toNNReal) 4) z) ≤
        ENNReal.ofReal (D * F * entryJ L * chiReal L ((t (n + 1)).toNNReal : ℝ)) := by
      rwa [e]
    have hDF : 0 < D * F := mul_pos hD (zero_lt_one.trans_le hF)
    have hm2' := hm2.trans (ENNReal.ofReal_le_ofReal (show
        D * entryQJ L ^ 2 * chiReal L ((t (n + 1)).toNNReal : ℝ) ^ 3 ≤
        (D * F) * entryQJ L ^ 2 * chiReal L ((t (n + 1)).toNNReal : ℝ) ^ 3 by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left hF hD.le) (sq_nonneg _)) (by positivity)))
    obtain ⟨hB1, hB2, -⟩ := B_bounds hL hγ hDF (a + (4 - r)) (by omega) hc1' hm2' hsup'
    have hB3 := fourfold_moment hL hγ hD (a + (4 - r)) (by omega) hc1' hm2
    have hc2' : chiReal L ((t (n + 1)).toNNReal : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
      rw [e]
      rw [pow_succ] at hc2
      linarith
    exact piece_estimates (a := a) hL hS ν κ hD hCm hF (Bk n) hc1' hc2' hB1 hB2 hB3
  exact ⟨⟨pieces, hmajor, fun n hn => (hbounds n hn).1,
    fun n hn => (hbounds n hn).2.1, fun n hn => (hbounds n hn).2.2⟩⟩

/-- The ordered two-scale sum uses one height and one weighted moment. -/
theorem weighted_loop {f g : Site → ℝ≥0∞} {a b r s m : ℕ} {χ C1 C2 j q : ℝ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hm : 1 ≤ m) (hm' : m ≤ 2) (horder : 3 < r + s + m)
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hj : 0 ≤ j) (hq : 0 ≤ q)
    (P : DyadicPieces f a r χ C1 j q) (Q : DyadicPieces g b s χ C2 j q) :
    (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) * f z * g z) ≤
      ENNReal.ofReal ((8 * C1 * C2) * j * q ^ m * χ ^ (r + s + m - 3)) := by
  set w : Site → ℝ≥0∞ := fun z => ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) with hw
  have hw0 : w 0 = 0 := by
    simp only [hw]
    have : latticeEuclid (0 : Fin 6 → ℤ) = 0 := by
      ext i; simp [latticeEuclid]
    rw [this, norm_zero, zero_pow (by omega), ENNReal.ofReal_zero]
  have hA : ∀ (t : ℕ) (z : Fin 6 → ℤ), w z * (if t = 0 then atm z else 0) = 0 := by
    intro t z
    by_cases hz : z = 0
    · subst hz; rw [hw0, zero_mul]
    · simp [atm, hz]
  set K : ℝ := C1 * C2 * j * q ^ m with hK
  have hK0 : 0 ≤ K := by positivity
  let term : ℕ → ℕ → ℝ := fun n k =>
    if n ≤ k then Auxiliary524.hh (r + m) s n k else Auxiliary524.hh (s + m) r k n
  have hg0 : ∀ n k, 0 ≤ term n k := by
    intro n k; simp only [term]; split_ifs <;> exact Auxiliary524.hh_nonneg _ _ _ _
  have hT : ∀ n k : ℕ, (2 : ℝ) ^ n ≤ χ → (2 : ℝ) ^ k ≤ χ →
      ∑' z, w z * P.pieces n z * Q.pieces k z ≤ ENNReal.ofReal (K * term n k) := by
    intro n k hn hk
    obtain hPi := P.height n hn
    obtain hQi := Q.height k hk
    have hPm' := P.moment n hn m hm hm'
    have hQm' := Q.moment k hk m hm hm'
    by_cases hnk : n ≤ k
    · have hgn : term n k = Auxiliary524.hh (r + m) s n k := by simp [term, hnk]
      rw [hgn]
      calc ∑' z, w z * P.pieces n z * Q.pieces k z ≤ (∑' z, w z * P.pieces n z) * ⨆ z, Q.pieces k z := by
            rw [← ENNReal.tsum_mul_right]
            exact tsum_le_tsum fun z => mul_le_mul_right (le_iSup (fun z => Q.pieces k z) z) _
        _ ≤ ENNReal.ofReal (C1 * ((2 : ℝ) ^ n) ^ r * (q * (2 : ℝ) ^ n) ^ m) *
            ENNReal.ofReal (C2 * j * ((2 : ℝ) ^ k) ^ s / ((2 : ℝ) ^ k) ^ 3) :=
            mul_le_mul' hPm' hQi
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            simp only [hK, Auxiliary524.hh]
            field_simp
            ring
    · have hgn : term n k = Auxiliary524.hh (s + m) r k n := by simp [term, hnk]
      rw [hgn]
      calc ∑' z, w z * P.pieces n z * Q.pieces k z = ∑' z, w z * Q.pieces k z * P.pieces n z := by
            refine tsum_congr fun z => ?_; rw [mul_right_comm]
        _ ≤ (∑' z, w z * Q.pieces k z) * ⨆ z, P.pieces n z := by
            rw [← ENNReal.tsum_mul_right]
            exact tsum_le_tsum fun z => mul_le_mul_right (le_iSup (fun z => P.pieces n z) z) _
        _ ≤ ENNReal.ofReal (C2 * ((2 : ℝ) ^ k) ^ s * (q * (2 : ℝ) ^ k) ^ m) *
            ENNReal.ofReal (C1 * j * ((2 : ℝ) ^ n) ^ r / ((2 : ℝ) ^ n) ^ 3) :=
            mul_le_mul' hQm' hPi
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            simp only [hK, Auxiliary524.hh]
            field_simp
            ring
  have hcore := Auxiliary524.core (fun n => (2 : ℝ) ^ n ≤ χ) w
    f g
    (fun z => if a = 0 then atm z else 0) (fun z => if b = 0 then atm z else 0) P.pieces Q.pieces
    (fun n k => ENNReal.ofReal (K * term n k)) P.majorizes Q.majorizes (hA a) (hA b) hT
  refine hcore.trans ?_
  have hprod : ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, ∑' k : {n : ℕ // (2 : ℝ) ^ n ≤ χ},
      ENNReal.ofReal (K * term n k) =
      ∑' pr : {n : ℕ // (2 : ℝ) ^ n ≤ χ} × {n : ℕ // (2 : ℝ) ^ n ≤ χ},
        ENNReal.ofReal (K * term pr.1 pr.2) :=
    (tsum_prod' (f := fun pr : {n : ℕ // (2 : ℝ) ^ n ≤ χ} × {n : ℕ // (2 : ℝ) ^ n ≤ χ} =>
      ENNReal.ofReal (K * term pr.1 pr.2))).symm
  rw [hprod]
  refine CompleteLattice.summable.tsum_le_of_sum_le fun I => ?_
  by_cases hχ : 0 ≤ χ
  · rw [← ENNReal.ofReal_sum_of_nonneg fun pr _ => mul_nonneg hK0 (hg0 _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hinj : Set.InjOn (fun pr : {n : ℕ // (2 : ℝ) ^ n ≤ χ} × {n : ℕ // (2 : ℝ) ^ n ≤ χ} =>
        ((pr.1 : ℕ), (pr.2 : ℕ))) (I : Set _) := by
      intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext (Subtype.ext hxy.1) (Subtype.ext hxy.2)
    have hfin := Auxiliary524.finset_pairs (r + m) s (s + m) r (by omega) (by omega) (by omega) (by omega)
      χ hχ (I.image fun pr => ((pr.1 : ℕ), (pr.2 : ℕ)))
      (by
        intro pr hpr
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hpr
        exact ⟨y.1.2, y.2.2⟩)
    rw [Finset.sum_image hinj] at hfin
    have hE : r + m + s - 3 = r + s + m - 3 := by omega
    rw [hE] at hfin
    calc ∑ pr ∈ I, K * term pr.1 pr.2 = K * ∑ pr ∈ I, term pr.1 pr.2 := by rw [Finset.mul_sum]
      _ ≤ K * (8 * χ ^ (r + s + m - 3)) := mul_le_mul_of_nonneg_left hfin hK0
      _ = _ := by rw [hK]; ring
  · have : I = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun pr _ => hχ ?_
      exact le_trans (by positivity) pr.1.2
    simp [this]

/-- Sum the three dyadic majorants with their common height parameter. -/
theorem kernel_norms {Cp : ℝ} (hCp0 : 0 < Cp) :
    ∃ Cnorm : ℝ, 0 < Cnorm ∧
    ∀ (K1 K2 K3 : Site → ℝ≥0∞) (χ j q : ℝ), 1 ≤ χ → 0 < j →
    DyadicPieces K1 1 1 χ Cp j q → DyadicPieces K2 1 2 χ Cp j q →
    DyadicPieces K3 1 3 χ Cp j q →
    (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (Cnorm * j) ∧
    (⨆ z, K3 z) ≤ ENNReal.ofReal (Cnorm * j * (1 + Real.log χ)) ∧
    (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal (Cnorm * (j * χ) ^ (3 / 4 : ℝ)) ∧
    (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * j ^ 2 * χ) ∧
    (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (Cnorm * j ^ 2 * χ ^ 2) := by
  obtain ⟨q1, hq1, hq13⟩ := Auxiliary525.exists_root 3 (by norm_num) ((2 : ℝ) ^ 1) (by norm_num)
  obtain ⟨q2, hq2, hq23⟩ := Auxiliary525.exists_root 3 (by norm_num) ((2 : ℝ) ^ 2) (by norm_num)
  obtain ⟨q4, hq4, hq44⟩ := Auxiliary525.exists_root 4 (by norm_num) (8 : ℝ) (by norm_num)
  have hq1' : 0 < q1 - 1 := by linarith
  have hq2' : 0 < q2 - 1 := by linarith
  have hq4' : 0 < q4 - 1 := by linarith
  have hq40 : 0 < q4 := by linarith
  set D1 : ℝ := Cp ^ 3 * 2 ^ 1 / (q1 - 1) ^ 3 with hD1
  set D2 : ℝ := Cp ^ 3 * 2 ^ 2 / (q2 - 1) ^ 3 with hD2
  set D4 : ℝ := Cp * q4 / (q4 - 1) with hD4
  have hD1p : 0 < D1 := by positivity
  have hD2p : 0 < D2 := by positivity
  have hD4p : 0 < D4 := by positivity
  refine ⟨4 * Cp + 2 * Cp + D4 + D1 + D2, by positivity, ?_⟩
  intro K1 K2 K3 χ j q hχ1 hj P1 P2 P3
  obtain ⟨M, hS, hM⟩ := Auxiliary525.exists_M χ
  have hK1 : ∀ z, K1 z ≤ ∑ n ∈ Finset.range M, P1.pieces n z := by
    intro z
    refine (P1.majorizes z).trans (le_of_eq ?_)
    simp only [one_ne_zero, ↓reduceIte, zero_add]
    exact Auxiliary525.tsum_sub_range (fun n => P1.pieces n z) M (fun n => (2 : ℝ) ^ n ≤ χ) hS
  have hK2 : ∀ z, K2 z ≤ ∑ n ∈ Finset.range M, P2.pieces n z := by
    intro z
    refine (P2.majorizes z).trans (le_of_eq ?_)
    simp only [one_ne_zero, ↓reduceIte, zero_add]
    exact Auxiliary525.tsum_sub_range (fun n => P2.pieces n z) M (fun n => (2 : ℝ) ^ n ≤ χ) hS
  have hK3 : ∀ z, K3 z ≤ ∑ n ∈ Finset.range M, P3.pieces n z := by
    intro z
    refine (P3.majorizes z).trans (le_of_eq ?_)
    simp only [one_ne_zero, ↓reduceIte, zero_add]
    exact Auxiliary525.tsum_sub_range (fun n => P3.pieces n z) M (fun n => (2 : ℝ) ^ n ≤ χ) hS
  have hMpos : 0 < M := (hS 0).mp (by simpa using hχ1)
  obtain ⟨h2M, -, hMlog⟩ := hM hMpos
  have hlog : 0 ≤ Real.log χ := Real.log_nonneg hχ1
  have hχ0 : 0 < χ := by linarith
  have hs3' : ∀ n < M, ⨆ z, P3.pieces n z ≤ ENNReal.ofReal (Cp * j) := by
    intro n hn
    refine ((fun n hn => P3.height n ((hS n).mpr hn)) n hn).trans (le_of_eq ?_)
    congr 1
    exact mul_div_cancel_right₀ _ (by positivity)
  -- sup bounds for K1, K2
  have hsup : ∀ (K : (Fin 6 → ℤ) → ℝ≥0∞) (P : ℕ → (Fin 6 → ℤ) → ℝ≥0∞) (r : ℕ), r ≤ 2 →
      (∀ z, K z ≤ ∑ n ∈ Finset.range M, P n z) →
      (∀ n < M, ⨆ z, P n z ≤
        ENNReal.ofReal (Cp * j * ((2 : ℝ) ^ n) ^ r / ((2 : ℝ) ^ n) ^ 3)) →
      ⨆ z, K z ≤ ENNReal.ofReal (2 * Cp * j) := by
    intro K P r hr hK hs
    have h := Auxiliary525.sup_bound K P M (fun n => Cp * j * (1 / 2 : ℝ) ^ n)
      (fun n => by positivity) hK (fun n hn => (hs n hn).trans (ENNReal.ofReal_le_ofReal (by
        calc Cp * j * ((2 : ℝ) ^ n) ^ r / ((2 : ℝ) ^ n) ^ 3
            = Cp * j * (((2 : ℝ) ^ n) ^ r / ((2 : ℝ) ^ n) ^ 3) := by ring
          _ ≤ _ := by gcongr; exact Auxiliary525.ratio_le n r hr)))
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Finset.mul_sum]
    have := sum_geometric_two_le M
    calc Cp * j * ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i ≤ Cp * j * 2 := by gcongr
      _ = _ := by ring
  have hK1s := hsup K1 P1.pieces 1 (by norm_num) hK1 (fun n hn => P1.height n ((hS n).mpr hn))
  have hK2s := hsup K2 P2.pieces 2 le_rfl hK2 (fun n hn => P2.height n ((hS n).mpr hn))
  have hK3s := Auxiliary525.sup_bound K3 P3.pieces M (fun _ => Cp * j) (fun _ => by positivity) hK3 hs3'
  have h4 := Auxiliary525.l4_bound K3 P3.pieces M Cp j q4 hCp0 hj hq4 hq44 hK3 (fun n hn => P3.mass n ((hS n).mpr hn)) hs3'
  have h5 := Auxiliary525.triple_bound K1 K3 P1.pieces P3.pieces M 1 (by norm_num) Cp j q1 hCp0 hj hq1
    hq13 hK1 hK3 (fun n hn => P1.mass n ((hS n).mpr hn)) (fun n hn => P1.height n ((hS n).mpr hn)) (fun n hn => P3.mass n ((hS n).mpr hn)) (fun n hn => P3.height n ((hS n).mpr hn))
  have h6 := Auxiliary525.triple_bound K2 K3 P2.pieces P3.pieces M 2 (by norm_num) Cp j q2 hCp0 hj hq2
    hq23 hK2 hK3 (fun n hn => P2.mass n ((hS n).mpr hn)) (fun n hn => P2.height n ((hS n).mpr hn)) (fun n hn => P3.mass n ((hS n).mpr hn)) (fun n hn => P3.height n ((hS n).mpr hn))
  have g1 := Auxiliary525.geo_final q1 hq1 1 M hq13 hMpos χ h2M
  have g2 := Auxiliary525.geo_final q2 hq2 2 M hq23 hMpos χ h2M
  have g4 := Auxiliary525.geo4_final q4 hq4 hq44 M hMpos χ h2M
  have hE : 0 ≤ D4 + D1 + D2 := by positivity
  have hX1 : 0 < j ^ (3 / 4 : ℝ) * χ ^ (3 / 4 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hj _) (Real.rpow_pos_of_pos hχ0 _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (add_le_add hK1s hK2s).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_nonneg hE hj.le
    have := mul_pos hCp0 hj
    linarith
  · refine hK3s.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h0 : 0 ≤ Cp * j := by positivity
    have h1 := mul_le_mul_of_nonneg_right hMlog h0
    have h2 := mul_nonneg h0 hlog
    have h3 := mul_nonneg hE (mul_nonneg hj.le (add_nonneg zero_le_one hlog))
    linarith
  · refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.mul_rpow hj.le hχ0.le]
    calc Cp * j ^ (3 / 4 : ℝ) * (q4 ^ M / (q4 - 1))
        ≤ Cp * j ^ (3 / 4 : ℝ) * (q4 * χ ^ (3 / 4 : ℝ) / (q4 - 1)) := by gcongr
      _ = D4 * (j ^ (3 / 4 : ℝ) * χ ^ (3 / 4 : ℝ)) := by rw [hD4]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX1.le
        linarith
  · refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
    calc Cp ^ 3 * j ^ 2 * (q1 ^ M / (q1 - 1)) ^ 3
        ≤ Cp ^ 3 * j ^ 2 * (2 ^ 1 * χ ^ 1 / (q1 - 1) ^ 3) := by gcongr
      _ = D1 * j ^ 2 * χ := by rw [hD1]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          hχ0.le
        linarith
  · refine h6.trans (ENNReal.ofReal_le_ofReal ?_)
    calc Cp ^ 3 * j ^ 2 * (q2 ^ M / (q2 - 1)) ^ 3
        ≤ Cp ^ 3 * j ^ 2 * (2 ^ 2 * χ ^ 2 / (q2 - 1) ^ 3) := by gcongr
      _ = D2 * j ^ 2 * χ ^ 2 := by rw [hD2]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (by positivity)
        linarith

end Z6.Auxiliary1318

end
